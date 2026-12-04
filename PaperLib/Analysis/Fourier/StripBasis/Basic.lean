module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fourier-Trigonometric Strip Basis on a Horizontally Periodic Strip

This module defines the domain, product measure, frequencies, vertical Dirichlet and Neumann
trigonometric eigenmodes, tensor-product strip modes, and modal coefficient transforms on the
horizontally periodic strip $\Omega_k = \mathbb{T}^k \times [-1, 1]$ (with $\mathbb{T}^k$
realized as `UnitAddTorus (Fin k)` equipped with Haar probability measure and $[-1, 1]$ equipped
with restricted Lebesgue measure of total mass $2$).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `StripFourier.StripDomain`, `StripFourier.DirichletMode`, `StripFourier.NeumannMode`:
  the strip carrier and modal index sets.
* `StripFourier.stripMeasure`, `StripFourier.stripIntegral`, `StripFourier.horizIntegral`,
  `StripFourier.horizFluct`: product measure, integration, horizontal averaging, and fluctuation.
* `StripFourier.horizFreq`, `StripFourier.vertFreq`, `StripFourier.horizFreqSq`,
  `StripFourier.modeFreqSq`, `StripFourier.modeFreqNorm`: horizontal, vertical, and total modal
  frequencies and norms.
* `StripFourier.dirichletMode`, `StripFourier.neumannMode`, `StripFourier.neumannWeight`:
  vertical Dirichlet and Neumann eigenmodes on $[-1, 1]$, their derivatives, higher-order
  boundary vanishing, and $L^2([-1, 1])$ orthogonality.
* `StripFourier.stripDirichletMode`, `StripFourier.stripNeumannMode`:
  tensor-product Fourier-trigonometric modes on the strip and their $L^2(\Omega_k)$ orthogonality.
* `StripFourier.dirichletCoeff`, `StripFourier.neumannRawCoeff`, `StripFourier.neumannCoeff`:
  modal coefficient transforms, linearity, biorthogonality, and term-by-term extraction from
  absolutely summable modal series.
-/

open MeasureTheory Complex
open scoped BigOperators ENNReal ContDiff

public section

namespace StripFourier

/-! ### Section 1: Domain and Measure -/

/-- The horizontally periodic strip domain $\mathbb{T}^k \times \mathbb{R}$, integrated over
$\mathbb{T}^k \times [-1, 1]$ via `stripMeasure`. -/
abbrev StripDomain (k : ℕ) := UnitAddTorus (Fin k) × ℝ

/-- Modal index set $\mathbb{Z}^k \times \mathbb{N}_+$ for vertical Dirichlet modes. -/
abbrev DirichletMode (k : ℕ) := (Fin k → ℤ) × ℕ+

/-- Modal index set $\mathbb{Z}^k \times \mathbb{N}$ for vertical Neumann modes. -/
abbrev NeumannMode (k : ℕ) := (Fin k → ℤ) × ℕ

/-- The product measure on `StripDomain k` given by Haar probability measure on
`UnitAddTorus (Fin k)` and Lebesgue measure restricted to $[-1, 1]$. -/
noncomputable def stripMeasure (k : ℕ) : Measure (StripDomain k) :=
  (volume : Measure (UnitAddTorus (Fin k))).prod (volume.restrict (Set.Icc (-1 : ℝ) 1))

theorem stripMeasure_def (k : ℕ) :
    stripMeasure k =
      (volume : Measure (UnitAddTorus (Fin k))).prod (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  rfl

/-- The total mass of `stripMeasure k` is $2$. -/
theorem stripMeasure_univ (k : ℕ) : stripMeasure k Set.univ = 2 := by
  rw [stripMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : (volume : Measure (UnitAddTorus (Fin k))) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin k ↦ (volume : Measure UnitAddCircle)) Set.univ = 1
    rw [Measure.pi_univ]
    simp
  have h2 : (volume.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ = 2 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  rw [h1, h2, one_mul]

/-- The strip measure `stripMeasure k` is a finite measure. -/
theorem isFiniteMeasure_stripMeasure (k : ℕ) : IsFiniteMeasure (stripMeasure k) := by
  constructor
  rw [stripMeasure_univ]
  simp

/-- Finite-measure instance for `stripMeasure k`. -/
instance instIsFiniteMeasureStripMeasure (k : ℕ) : IsFiniteMeasure (stripMeasure k) :=
  isFiniteMeasure_stripMeasure k

/-- Bochner integral over the strip $\mathbb{T}^k \times [-1, 1]$ with respect to
`stripMeasure k`. -/
noncomputable def stripIntegral {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) : E :=
  ∫ x, f x ∂(stripMeasure k)

theorem stripIntegral_def {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) :
    stripIntegral f = ∫ x, f x ∂(stripMeasure k) := by
  rfl

/-- Fubini's theorem on the strip: the strip integral of an integrable function equals the
iterated integral over the horizontal torus and the vertical interval $[-1, 1]$. -/
theorem stripIntegral_eq_iterated {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : StripDomain k → E} (hf : Integrable f (stripMeasure k)) :
    stripIntegral f = ∫ xh : UnitAddTorus (Fin k), ∫ z in (-1 : ℝ)..1, f (xh, z) := by
  rw [stripMeasure_def] at hf
  rw [stripIntegral_def, stripMeasure_def, MeasureTheory.integral_prod _ hf]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun xh ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

theorem stripIntegral_add {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : StripDomain k → E} (hf : Integrable f (stripMeasure k))
    (hg : Integrable g (stripMeasure k)) :
    stripIntegral (fun x ↦ f x + g x) = stripIntegral f + stripIntegral g := by
  rw [stripIntegral_def, stripIntegral_def, stripIntegral_def]
  exact MeasureTheory.integral_add hf hg

theorem stripIntegral_smul {k : ℕ} {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) (f : StripDomain k → E) :
    stripIntegral (fun x ↦ c • f x) = c • stripIntegral f := by
  rw [stripIntegral_def, stripIntegral_def]
  exact MeasureTheory.integral_smul c f

@[simp]
theorem stripIntegral_zero {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    stripIntegral (0 : StripDomain k → E) = 0 := by
  rw [stripIntegral_def]
  exact MeasureTheory.integral_zero (StripDomain k) E

/-- Horizontal average of $f$ at vertical height $z$ over the unit torus $\mathbb{T}^k$. -/
noncomputable def horizIntegral {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) (z : ℝ) : E :=
  ∫ xh : UnitAddTorus (Fin k), f (xh, z)

theorem horizIntegral_def {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) (z : ℝ) :
    horizIntegral f z = ∫ xh : UnitAddTorus (Fin k), f (xh, z) := by
  rfl

/-- Horizontal fluctuation $f(x_h, z) - \int_{\mathbb{T}^k} f(y_h, z)\,dy_h$. -/
noncomputable def horizFluct {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) (x : StripDomain k) : E :=
  f x - horizIntegral f x.2

theorem horizFluct_def {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : StripDomain k → E) (x : StripDomain k) :
    horizFluct f x = f x - horizIntegral f x.2 := by
  rfl

/-! ### Section 2: Frequencies -/

/-- Horizontal wave-number component $2\pi n_j$ for $n \in \mathbb{Z}^k$. -/
noncomputable def horizFreq {k : ℕ} (n : Fin k → ℤ) (j : Fin k) : ℝ :=
  2 * Real.pi * (n j : ℝ)

theorem horizFreq_def {k : ℕ} (n : Fin k → ℤ) (j : Fin k) :
    horizFreq n j = 2 * Real.pi * (n j : ℝ) := by
  rfl

@[simp]
theorem horizFreq_zero {k : ℕ} (j : Fin k) : horizFreq (0 : Fin k → ℤ) j = 0 := by
  simp [horizFreq_def]

@[simp]
theorem horizFreq_neg {k : ℕ} (n : Fin k → ℤ) (j : Fin k) :
    horizFreq (-n) j = -horizFreq n j := by
  simp [horizFreq_def]

theorem horizFreq_add {k : ℕ} (n m : Fin k → ℤ) (j : Fin k) :
    horizFreq (n + m) j = horizFreq n j + horizFreq m j := by
  simp only [horizFreq_def, Pi.add_apply, Int.cast_add]
  ring

/-- Vertical wave number $\frac{\pi}{2} q$ for mode index $q \in \mathbb{N}$ on $[-1, 1]$. -/
noncomputable def vertFreq (q : ℕ) : ℝ :=
  Real.pi / 2 * (q : ℝ)

theorem vertFreq_def (q : ℕ) : vertFreq q = Real.pi / 2 * (q : ℝ) := by
  rfl

@[simp]
theorem vertFreq_zero : vertFreq 0 = 0 := by
  simp [vertFreq_def]

theorem vertFreq_nonneg (q : ℕ) : 0 ≤ vertFreq q := by
  rw [vertFreq_def]
  exact mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num)) (Nat.cast_nonneg q)

theorem vertFreq_pos {q : ℕ} (hq : 0 < q) : 0 < vertFreq q := by
  rw [vertFreq_def]
  exact mul_pos (div_pos Real.pi_pos (by norm_num)) (Nat.cast_pos.mpr hq)

/-- Squared Euclidean norm of the horizontal frequency vector $\sum_{j} (2\pi n_j)^2$. -/
noncomputable def horizFreqSq {k : ℕ} (n : Fin k → ℤ) : ℝ :=
  ∑ j : Fin k, horizFreq n j ^ 2

theorem horizFreqSq_def {k : ℕ} (n : Fin k → ℤ) :
    horizFreqSq n = ∑ j : Fin k, horizFreq n j ^ 2 := by
  rfl

theorem horizFreqSq_nonneg {k : ℕ} (n : Fin k → ℤ) : 0 ≤ horizFreqSq n := by
  rw [horizFreqSq_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (horizFreq n j)

@[simp]
theorem horizFreqSq_zero {k : ℕ} : horizFreqSq (0 : Fin k → ℤ) = 0 := by
  simp [horizFreqSq_def]

@[simp]
theorem horizFreqSq_neg {k : ℕ} (n : Fin k → ℤ) : horizFreqSq (-n) = horizFreqSq n := by
  simp [horizFreqSq_def]

/-- Squared modal frequency $|2\pi n|^2 + (\frac{\pi}{2} q)^2$, equal to the eigenvalue of $-\Delta$
on the strip mode $(n, q)$. -/
noncomputable def modeFreqSq {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  horizFreqSq n + vertFreq q ^ 2

theorem modeFreqSq_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modeFreqSq n q = horizFreqSq n + vertFreq q ^ 2 := by
  rfl

theorem modeFreqSq_nonneg {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : 0 ≤ modeFreqSq n q := by
  rw [modeFreqSq_def]
  exact add_nonneg (horizFreqSq_nonneg n) (sq_nonneg _)

@[simp]
theorem modeFreqSq_neg_left {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modeFreqSq (-n) q = modeFreqSq n q := by
  simp [modeFreqSq_def]

/-- Spectral gap lower bound: every mode with $q > 0$ satisfies
$\frac{\pi^2}{4} \le \lambda_{n, q}^2$. -/
theorem pi_sq_div_four_le_modeFreqSq {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    Real.pi ^ 2 / 4 ≤ modeFreqSq n q := by
  rw [modeFreqSq_def]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hv : Real.pi / 2 ≤ vertFreq q := by
    rw [vertFreq_def]
    nlinarith [Real.pi_pos]
  have hvsq : Real.pi ^ 2 / 4 ≤ vertFreq q ^ 2 := by
    have h0 : 0 ≤ Real.pi / 2 := by positivity
    nlinarith
  linarith [horizFreqSq_nonneg n]

theorem modeFreqSq_pos_of_vert_pos {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    0 < modeFreqSq n q := by
  have hpi : 0 < Real.pi ^ 2 / 4 := by positivity
  exact lt_of_lt_of_le hpi (pi_sq_div_four_le_modeFreqSq n hq)

theorem modeFreqSq_pos_of_ne_zero {k : ℕ} {n : Fin k → ℤ} {q : ℕ} (h : n ≠ 0 ∨ q ≠ 0) :
    0 < modeFreqSq n q := by
  rcases h with hn | hq
  · rw [modeFreqSq_def]
    have hex : ∃ j : Fin k, n j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hn (funext hall)
    rcases hex with ⟨j, hj⟩
    have hjpos : 0 < horizFreq n j ^ 2 := by
      rw [horizFreq_def]
      have hnz : (n j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj
      have hmul : 2 * Real.pi * (n j : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnz
      exact sq_pos_of_ne_zero hmul
    have hsum : horizFreq n j ^ 2 ≤ horizFreqSq n := by
      rw [horizFreqSq_def]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (horizFreq n i)) (Finset.mem_univ j)
    linarith [sq_nonneg (vertFreq q)]
  · exact modeFreqSq_pos_of_vert_pos n (Nat.pos_of_ne_zero hq)

/-- Euclidean norm of the modal frequency vector $\sqrt{|2\pi n|^2 + (\frac{\pi}{2} q)^2}$. -/
noncomputable def modeFreqNorm {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : ℝ :=
  Real.sqrt (modeFreqSq n q)

theorem modeFreqNorm_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modeFreqNorm n q = Real.sqrt (modeFreqSq n q) := by
  rfl

theorem modeFreqNorm_nonneg {k : ℕ} (n : Fin k → ℤ) (q : ℕ) : 0 ≤ modeFreqNorm n q := by
  rw [modeFreqNorm_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem modeFreqNorm_sq {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    modeFreqNorm n q ^ 2 = modeFreqSq n q := by
  rw [modeFreqNorm_def]
  exact Real.sq_sqrt (modeFreqSq_nonneg n q)

theorem modeFreqNorm_pos_of_vert_pos {k : ℕ} (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    0 < modeFreqNorm n q := by
  rw [modeFreqNorm_def]
  exact Real.sqrt_pos.mpr (modeFreqSq_pos_of_vert_pos n hq)

/-! ### Section 3: 1D Vertical Dirichlet and Neumann Modes -/

/-- The $q$-th vertical Dirichlet eigenmode on $[-1, 1]$: $\sin(\frac{\pi}{2} q z)$ for even $q$
and $\cos(\frac{\pi}{2} q z)$ for odd $q$. -/
noncomputable def dirichletMode (q : ℕ) (z : ℝ) : ℝ :=
  if Even q then Real.sin (vertFreq q * z) else Real.cos (vertFreq q * z)

theorem dirichletMode_def (q : ℕ) (z : ℝ) :
    dirichletMode q z =
      if Even q then Real.sin (vertFreq q * z) else Real.cos (vertFreq q * z) := by
  rfl

theorem dirichletMode_even {q : ℕ} (hq : Even q) (z : ℝ) :
    dirichletMode q z = Real.sin (vertFreq q * z) := by
  rw [dirichletMode_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq))]

theorem dirichletMode_odd {q : ℕ} (hq : Odd q) (z : ℝ) :
    dirichletMode q z = Real.cos (vertFreq q * z) := by
  rw [dirichletMode_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hq h))]

@[simp]
theorem dirichletMode_zero (z : ℝ) : dirichletMode 0 z = 0 := by
  rw [dirichletMode_even Even.zero, vertFreq_zero, zero_mul, Real.sin_zero]

@[simp]
theorem dirichletMode_neg_one (q : ℕ) : dirichletMode q (-1) = 0 := by
  rcases Nat.even_or_odd q with hq | hq
  · rw [dirichletMode_even hq, vertFreq_def]
    rcases hq with ⟨m, rfl⟩
    have harg : Real.pi / 2 * ((m + m : ℕ) : ℝ) * (-1) = -((m : ℝ) * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  · rw [dirichletMode_odd hq, vertFreq_def]
    rcases hq with ⟨m, rfl⟩
    have harg : Real.pi / 2 * ((2 * m + 1 : ℕ) : ℝ) * (-1) =
        -((m : ℝ) * Real.pi + Real.pi / 2) := by
      push_cast; ring
    rw [harg, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

@[simp]
theorem dirichletMode_one (q : ℕ) : dirichletMode q 1 = 0 := by
  rcases Nat.even_or_odd q with hq | hq
  · rw [dirichletMode_even hq, vertFreq_def]
    rcases hq with ⟨m, rfl⟩
    have harg : Real.pi / 2 * ((m + m : ℕ) : ℝ) * 1 = (m : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, Real.sin_nat_mul_pi]
  · rw [dirichletMode_odd hq, vertFreq_def]
    rcases hq with ⟨m, rfl⟩
    have harg : Real.pi / 2 * ((2 * m + 1 : ℕ) : ℝ) * 1 =
        (m : ℝ) * Real.pi + Real.pi / 2 := by
      push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

theorem abs_dirichletMode_le_one (q : ℕ) (z : ℝ) : |dirichletMode q z| ≤ 1 := by
  rw [dirichletMode_def]
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

theorem contDiff_dirichletMode (q : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (dirichletMode q) := by
  have hfn : dirichletMode q =
      if Even q then fun z ↦ Real.sin (vertFreq q * z)
      else fun z ↦ Real.cos (vertFreq q * z) := by
    ext z
    split_ifs <;> simp [dirichletMode_def, *]
  rw [hfn]
  split_ifs
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem continuous_dirichletMode (q : ℕ) : Continuous (dirichletMode q) :=
  (contDiff_dirichletMode q (m := (0 : ℕ))).continuous

/-- The $q$-th vertical Neumann eigenmode on $[-1, 1]$: $\cos(\frac{\pi}{2} q z)$ for even $q$
and $-\sin(\frac{\pi}{2} q z)$ for odd $q$. -/
noncomputable def neumannMode (q : ℕ) (z : ℝ) : ℝ :=
  if Even q then Real.cos (vertFreq q * z) else -Real.sin (vertFreq q * z)

theorem neumannMode_def (q : ℕ) (z : ℝ) :
    neumannMode q z =
      if Even q then Real.cos (vertFreq q * z) else -Real.sin (vertFreq q * z) := by
  rfl

theorem neumannMode_even {q : ℕ} (hq : Even q) (z : ℝ) :
    neumannMode q z = Real.cos (vertFreq q * z) := by
  rw [neumannMode_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq))]

theorem neumannMode_odd {q : ℕ} (hq : Odd q) (z : ℝ) :
    neumannMode q z = -Real.sin (vertFreq q * z) := by
  rw [neumannMode_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hq h))]

@[simp]
theorem neumannMode_zero (z : ℝ) : neumannMode 0 z = 1 := by
  rw [neumannMode_even Even.zero, vertFreq_zero, zero_mul, Real.cos_zero]

theorem abs_neumannMode_le_one (q : ℕ) (z : ℝ) : |neumannMode q z| ≤ 1 := by
  rw [neumannMode_def]
  split_ifs
  · exact Real.abs_cos_le_one _
  · rw [abs_neg]
    exact Real.abs_sin_le_one _

theorem contDiff_neumannMode (q : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (neumannMode q) := by
  have hfn : neumannMode q =
      if Even q then fun z ↦ Real.cos (vertFreq q * z)
      else fun z ↦ -Real.sin (vertFreq q * z) := by
    ext z
    split_ifs <;> simp [neumannMode_def, *]
  rw [hfn]
  split_ifs
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg

theorem continuous_neumannMode (q : ℕ) : Continuous (neumannMode q) :=
  (contDiff_neumannMode q (m := (0 : ℕ))).continuous

/-- The $L^2([-1, 1])$ squared-norm weight of `neumannMode q`: $2$ for $q = 0$ and $1$ for
$q > 0$. -/
def neumannWeight (q : ℕ) : ℝ :=
  if q = 0 then 2 else 1

theorem neumannWeight_def (q : ℕ) : neumannWeight q = if q = 0 then 2 else 1 := by
  rfl

@[simp]
theorem neumannWeight_zero : neumannWeight 0 = 2 := by
  simp [neumannWeight_def]

theorem neumannWeight_of_pos {q : ℕ} (hq : 0 < q) : neumannWeight q = 1 := by
  rw [neumannWeight_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.ne_of_gt hq h))]

theorem neumannWeight_pos (q : ℕ) : 0 < neumannWeight q := by
  rw [neumannWeight_def]
  split_ifs <;> norm_num

theorem one_le_neumannWeight (q : ℕ) : 1 ≤ neumannWeight q := by
  rw [neumannWeight_def]
  split_ifs <;> norm_num

theorem neumannWeight_le_two (q : ℕ) : neumannWeight q ≤ 2 := by
  rw [neumannWeight_def]
  split_ifs <;> norm_num

/-- First derivative of the vertical Dirichlet mode:
$\frac{d}{dz}\phi_q^D(z) = \frac{\pi}{2} q \, \phi_q^N(z)$. -/
theorem hasDerivAt_dirichletMode (q : ℕ) (z : ℝ) :
    HasDerivAt (dirichletMode q) (vertFreq q * neumannMode q z) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ vertFreq q * t) (vertFreq q) z := by
    simpa using (hasDerivAt_id z).const_mul (vertFreq q)
  rcases Nat.even_or_odd q with hq | hq
  · have hfn : dirichletMode q = fun t ↦ Real.sin (vertFreq q * t) :=
      funext (dirichletMode_even hq)
    rw [hfn, neumannMode_even hq]
    have h := hlin.sin
    have hmul : Real.cos (vertFreq q * z) * vertFreq q = vertFreq q * Real.cos (vertFreq q * z) :=
      mul_comm _ _
    rwa [hmul] at h
  · have hfn : dirichletMode q = fun t ↦ Real.cos (vertFreq q * t) :=
      funext (dirichletMode_odd hq)
    rw [hfn, neumannMode_odd hq]
    have h := hlin.cos
    have hmul : -Real.sin (vertFreq q * z) * vertFreq q =
        vertFreq q * -Real.sin (vertFreq q * z) := by ring
    rwa [hmul] at h

/-- First derivative of the vertical Neumann mode:
$\frac{d}{dz}\phi_q^N(z) = -\frac{\pi}{2} q \, \phi_q^D(z)$. -/
theorem hasDerivAt_neumannMode (q : ℕ) (z : ℝ) :
    HasDerivAt (neumannMode q) (-vertFreq q * dirichletMode q z) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ vertFreq q * t) (vertFreq q) z := by
    simpa using (hasDerivAt_id z).const_mul (vertFreq q)
  rcases Nat.even_or_odd q with hq | hq
  · have hfn : neumannMode q = fun t ↦ Real.cos (vertFreq q * t) :=
      funext (neumannMode_even hq)
    rw [hfn, dirichletMode_even hq]
    have h := hlin.cos
    have hmul : -Real.sin (vertFreq q * z) * vertFreq q =
        -vertFreq q * Real.sin (vertFreq q * z) := by ring
    rwa [hmul] at h
  · have hfn : neumannMode q = fun t ↦ -Real.sin (vertFreq q * t) :=
      funext (neumannMode_odd hq)
    rw [hfn, dirichletMode_odd hq]
    have h := hlin.sin.neg
    have hmul : -(Real.cos (vertFreq q * z) * vertFreq q) =
        -vertFreq q * Real.cos (vertFreq q * z) := by ring
    rwa [hmul] at h

private lemma deriv_neumannMode_eq (q : ℕ) :
    deriv (neumannMode q) = fun z ↦ -vertFreq q * dirichletMode q z :=
  funext fun z ↦ (hasDerivAt_neumannMode q z).deriv

/-- Even-order iterated derivatives of the vertical Dirichlet mode satisfy
$\partial_z^{2j}\phi_q^D(z) = (-1)^j (\frac{\pi}{2} q)^{2j} \phi_q^D(z)$. -/
theorem iteratedDeriv_dirichletMode_even (q j : ℕ) (z : ℝ) :
    iteratedDeriv (2 * j) (dirichletMode q) z =
      (-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j) * dirichletMode q z := by
  induction j generalizing z with
  | zero => simp [iteratedDeriv_zero]
  | succ j ih =>
    have hstep : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [hstep, iteratedDeriv_succ, iteratedDeriv_succ]
    have hih : iteratedDeriv (2 * j) (dirichletMode q) =
        fun t ↦ ((-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j)) * dirichletMode q t :=
      funext ih
    rw [hih]
    have hd1 : deriv (fun t ↦ ((-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j)) * dirichletMode q t) =
        fun t ↦ ((-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j) * vertFreq q) * neumannMode q t := by
      ext t
      have h := ((hasDerivAt_dirichletMode q t).const_mul
        ((-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j))).deriv
      simpa [mul_assoc] using h
    rw [hd1]
    have h2 := ((hasDerivAt_neumannMode q z).const_mul
      ((-1 : ℝ) ^ j * (vertFreq q) ^ (2 * j) * vertFreq q)).deriv
    rw [h2]
    ring

/-- All even-order vertical derivatives of `dirichletMode q` vanish at $z = \pm 1$. -/
theorem iteratedDeriv_dirichletMode_even_boundary (q j : ℕ) :
    iteratedDeriv (2 * j) (dirichletMode q) (-1) = 0 ∧
      iteratedDeriv (2 * j) (dirichletMode q) 1 = 0 := by
  constructor <;> simp [iteratedDeriv_dirichletMode_even]

/-- Odd-order iterated derivatives of the vertical Neumann mode satisfy
$\partial_z^{2j+1}\phi_q^N(z) = (-1)^{j+1} (\frac{\pi}{2} q)^{2j+1} \phi_q^D(z)$. -/
theorem iteratedDeriv_neumannMode_odd (q j : ℕ) (z : ℝ) :
    iteratedDeriv (2 * j + 1) (neumannMode q) z =
      (-1 : ℝ) ^ (j + 1) * (vertFreq q) ^ (2 * j + 1) * dirichletMode q z := by
  rw [iteratedDeriv_succ', deriv_neumannMode_eq]
  have hconst : iteratedDeriv (2 * j) (fun t ↦ (-vertFreq q) * dirichletMode q t) z =
      (-vertFreq q) * iteratedDeriv (2 * j) (dirichletMode q) z :=
    iteratedDeriv_const_mul_field (-vertFreq q) (dirichletMode q)
  rw [hconst, iteratedDeriv_dirichletMode_even]
  ring

/-- All odd-order vertical derivatives of `neumannMode q` vanish at $z = \pm 1$. -/
theorem iteratedDeriv_neumannMode_odd_boundary (q j : ℕ) :
    iteratedDeriv (2 * j + 1) (neumannMode q) (-1) = 0 ∧
      iteratedDeriv (2 * j + 1) (neumannMode q) 1 = 0 := by
  constructor <;> simp [iteratedDeriv_neumannMode_odd]

private lemma integral_sin_mul_symm (c : ℝ) :
    ∫ z in (-1 : ℝ)..1, Real.sin (c * z) = 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t ↦ -Real.cos (c * t) / c) (Real.sin (c * z)) z := by
      intro z _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      have h1 := hlin.cos.neg.div_const c
      have hval : -(-Real.sin (c * z) * c) / c = Real.sin (c * z) := by
        field_simp [hc]
      rwa [hval] at h1
    have hint : IntervalIntegrable (fun z ↦ Real.sin (c * z)) volume (-1) 1 :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.cos_neg]

private lemma integral_cos_int_mul_pi (m : ℤ) :
    ∫ z in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * z) = if m = 0 then 2 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm h))]
    set c : ℝ := (m : ℝ) * Real.pi
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
    have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * z)) z := by
      intro z _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      have h1 := hlin.sin.div_const c
      have hval : Real.cos (c * z) * c / c = Real.cos (c * z) := by
        field_simp [hc]
      rwa [hval] at h1
    have hint : IntervalIntegrable (fun z ↦ Real.cos (c * z)) volume (-1) 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin1 : Real.sin (c * 1) = 0 := by
      simp [c, Real.sin_int_mul_pi]
    have hsin2 : Real.sin (c * (-1)) = 0 := by
      simp [c, Real.sin_neg, Real.sin_int_mul_pi]
    rw [hsin1, hsin2]
    ring

private lemma vertFreq_add_sub_int {p q : ℕ} (hpq : Even p ↔ Even q) :
    ∃ s d : ℤ,
      vertFreq p + vertFreq q = (s : ℝ) * Real.pi ∧
      vertFreq p - vertFreq q = (d : ℝ) * Real.pi ∧
      (s = 0 ↔ p = 0 ∧ q = 0) ∧
      (d = 0 ↔ p = q) := by
  rcases Nat.even_or_odd p with hp | hp
  · have hq : Even q := hpq.mp hp
    rcases hp with ⟨a, rfl⟩
    rcases hq with ⟨b, rfl⟩
    refine ⟨(a : ℤ) + (b : ℤ), (a : ℤ) - (b : ℤ), ?_, ?_, by omega, by omega⟩
    · rw [vertFreq_def, vertFreq_def]; push_cast; ring
    · rw [vertFreq_def, vertFreq_def]; push_cast; ring
  · have hq : Odd q :=
      Nat.not_even_iff_odd.mp (fun h ↦ (Nat.not_even_iff_odd.mpr hp) (hpq.mpr h))
    rcases hp with ⟨a, rfl⟩
    rcases hq with ⟨b, rfl⟩
    refine ⟨(a : ℤ) + (b : ℤ) + 1, (a : ℤ) - (b : ℤ), ?_, ?_, by omega, by omega⟩
    · rw [vertFreq_def, vertFreq_def]; push_cast; ring
    · rw [vertFreq_def, vertFreq_def]; push_cast; ring

private lemma integral_sin_mul_sin_same_parity {p q : ℕ} (hpq : Even p ↔ Even q)
    (hpos : 0 < p + q) :
    ∫ z in (-1 : ℝ)..1, Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z) =
      if p = q then 1 else 0 := by
  have heq : (fun z : ℝ ↦ Real.sin (vertFreq p * z) * Real.sin (vertFreq q * z)) =
      fun z ↦ (Real.cos ((vertFreq p - vertFreq q) * z) -
        Real.cos ((vertFreq p + vertFreq q) * z)) / 2 := by
    ext z
    have h1 := Real.cos_sub (vertFreq p * z) (vertFreq q * z)
    have h2 := Real.cos_add (vertFreq p * z) (vertFreq q * z)
    have hsub : vertFreq p * z - vertFreq q * z = (vertFreq p - vertFreq q) * z := by ring
    have hadd : vertFreq p * z + vertFreq q * z = (vertFreq p + vertFreq q) * z := by ring
    rw [hsub] at h1
    rw [hadd] at h2
    linarith
  rw [heq]
  have hint1 : IntervalIntegrable (fun z ↦ Real.cos ((vertFreq p - vertFreq q) * z))
      volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z ↦ Real.cos ((vertFreq p + vertFreq q) * z))
      volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint2]
  rcases vertFreq_add_sub_int hpq with ⟨s, d, hadd_eq, hsub_eq, hs_iff, hd_iff⟩
  have hs_nz : s ≠ 0 := fun h ↦ by
    have ⟨hp0, hq0⟩ := hs_iff.mp h
    omega
  rw [hsub_eq, hadd_eq, integral_cos_int_mul_pi d, integral_cos_int_mul_pi s]
  by_cases hpq_eq : p = q
  · subst hpq_eq
    have hd0 : d = 0 := hd_iff.mpr rfl
    simp [hd0, hs_nz]
  · have hd_nz : d ≠ 0 := fun h ↦ hpq_eq (hd_iff.mp h)
    simp [hpq_eq, hd_nz, hs_nz]

private lemma integral_cos_mul_cos_same_parity {p q : ℕ} (hpq : Even p ↔ Even q) :
    ∫ z in (-1 : ℝ)..1, Real.cos (vertFreq p * z) * Real.cos (vertFreq q * z) =
      if p = q then neumannWeight q else 0 := by
  have heq : (fun z : ℝ ↦ Real.cos (vertFreq p * z) * Real.cos (vertFreq q * z)) =
      fun z ↦ (Real.cos ((vertFreq p - vertFreq q) * z) +
        Real.cos ((vertFreq p + vertFreq q) * z)) / 2 := by
    ext z
    have h1 := Real.cos_sub (vertFreq p * z) (vertFreq q * z)
    have h2 := Real.cos_add (vertFreq p * z) (vertFreq q * z)
    have hsub : vertFreq p * z - vertFreq q * z = (vertFreq p - vertFreq q) * z := by ring
    have hadd : vertFreq p * z + vertFreq q * z = (vertFreq p + vertFreq q) * z := by ring
    rw [hsub] at h1
    rw [hadd] at h2
    linarith
  rw [heq]
  have hint1 : IntervalIntegrable (fun z ↦ Real.cos ((vertFreq p - vertFreq q) * z))
      volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z ↦ Real.cos ((vertFreq p + vertFreq q) * z))
      volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2]
  rcases vertFreq_add_sub_int hpq with ⟨s, d, hadd_eq, hsub_eq, hs_iff, hd_iff⟩
  rw [hsub_eq, hadd_eq, integral_cos_int_mul_pi d, integral_cos_int_mul_pi s]
  by_cases hpq_eq : p = q
  · subst hpq_eq
    have hd0 : d = 0 := hd_iff.mpr rfl
    by_cases hp0 : p = 0
    · subst hp0
      have hs0 : s = 0 := hs_iff.mpr ⟨rfl, rfl⟩
      simp [hd0, hs0]
    · have hs_nz : s ≠ 0 := fun h ↦ hp0 (hs_iff.mp h).1
      simp [hd0, hs_nz, neumannWeight_of_pos (Nat.pos_of_ne_zero hp0)]
  · have hd_nz : d ≠ 0 := fun h ↦ hpq_eq (hd_iff.mp h)
    have hs_nz : s ≠ 0 := fun h ↦ by
      have ⟨hp0, hq0⟩ := hs_iff.mp h
      exact hpq_eq (hp0.trans hq0.symm)
    simp [hpq_eq, hd_nz, hs_nz]

private lemma integral_sin_mul_cos_symm (a b : ℝ) :
    ∫ z in (-1 : ℝ)..1, Real.sin (a * z) * Real.cos (b * z) = 0 := by
  have heq : (fun z : ℝ ↦ Real.sin (a * z) * Real.cos (b * z)) =
      fun z ↦ (Real.sin ((a + b) * z) + Real.sin ((a - b) * z)) / 2 := by
    ext z
    have h1 := Real.sin_add (a * z) (b * z)
    have h2 := Real.sin_sub (a * z) (b * z)
    have hadd : a * z + b * z = (a + b) * z := by ring
    have hsub : a * z - b * z = (a - b) * z := by ring
    rw [hadd] at h1
    rw [hsub] at h2
    linarith
  rw [heq]
  have hint1 : IntervalIntegrable (fun z ↦ Real.sin ((a + b) * z)) volume (-1) 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun z ↦ Real.sin ((a - b) * z)) volume (-1) 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
    integral_sin_mul_symm, integral_sin_mul_symm]
  norm_num

/-- $L^2([-1, 1])$ orthonormality of the vertical Dirichlet eigenmodes for $p, q > 0$. -/
theorem integral_dirichletMode_mul {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∫ z in (-1 : ℝ)..1, dirichletMode p z * dirichletMode q z = if p = q then 1 else 0 := by
  rcases Nat.even_or_odd p with hp_par | hp_par <;>
    rcases Nat.even_or_odd q with hq_par | hq_par
  · simp_rw [dirichletMode_even hp_par, dirichletMode_even hq_par]
    exact integral_sin_mul_sin_same_parity (by simp [hp_par, hq_par]) (by omega)
  · have hne : p ≠ q := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hq_par) hp_par
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    simp_rw [dirichletMode_even hp_par, dirichletMode_odd hq_par]
    exact integral_sin_mul_cos_symm (vertFreq p) (vertFreq q)
  · have hne : p ≠ q := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hp_par) hq_par
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    simp_rw [dirichletMode_odd hp_par, dirichletMode_even hq_par]
    simp_rw [mul_comm (Real.cos _)]
    exact integral_sin_mul_cos_symm (vertFreq q) (vertFreq p)
  · simp_rw [dirichletMode_odd hp_par, dirichletMode_odd hq_par]
    have hpar : Even p ↔ Even q := by
      simp [Nat.not_even_iff_odd.mpr hp_par, Nat.not_even_iff_odd.mpr hq_par]
    rw [integral_cos_mul_cos_same_parity hpar, neumannWeight_of_pos hq]

/-- $L^2([-1, 1])$ orthogonality of the vertical Neumann eigenmodes for all
$p, q \in \mathbb{N}$. -/
theorem integral_neumannMode_mul (p q : ℕ) :
    ∫ z in (-1 : ℝ)..1, neumannMode p z * neumannMode q z =
      if p = q then neumannWeight q else 0 := by
  rcases Nat.even_or_odd p with hp_par | hp_par <;>
    rcases Nat.even_or_odd q with hq_par | hq_par
  · simp_rw [neumannMode_even hp_par, neumannMode_even hq_par]
    exact integral_cos_mul_cos_same_parity (by simp [hp_par, hq_par])
  · have hne : p ≠ q := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hq_par) hp_par
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    simp_rw [neumannMode_even hp_par, neumannMode_odd hq_par, mul_neg]
    rw [intervalIntegral.integral_neg]
    simp_rw [mul_comm (Real.cos _)]
    rw [integral_sin_mul_cos_symm, neg_zero]
  · have hne : p ≠ q := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hp_par) hq_par
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
    simp_rw [neumannMode_odd hp_par, neumannMode_even hq_par, neg_mul]
    rw [intervalIntegral.integral_neg, integral_sin_mul_cos_symm, neg_zero]
  · simp_rw [neumannMode_odd hp_par, neumannMode_odd hq_par, neg_mul_neg]
    have hq_pos : 0 < q := by
      rcases hq_par with ⟨b, rfl⟩
      omega
    have hpar : Even p ↔ Even q := by
      simp [Nat.not_even_iff_odd.mpr hp_par, Nat.not_even_iff_odd.mpr hq_par]
    rw [integral_sin_mul_sin_same_parity hpar (by omega), neumannWeight_of_pos hq_pos]

/-! ### Section 4: Strip Modes and Modal Coefficient Transforms -/

/-- Tensor-product Dirichlet eigenmode on the strip:
$E_{n, q}^D(x_h, z) = e^{2\pi i n \cdot x_h} \phi_q^D(z)$. -/
noncomputable def stripDirichletMode {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) : ℂ :=
  UnitAddTorus.mFourier n x.1 * (dirichletMode q x.2 : ℂ)

theorem stripDirichletMode_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    stripDirichletMode n q x = UnitAddTorus.mFourier n x.1 * (dirichletMode q x.2 : ℂ) := by
  rfl

theorem continuous_stripDirichletMode {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Continuous (stripDirichletMode n q) := by
  have h1 : Continuous (fun x : StripDomain k ↦ UnitAddTorus.mFourier n x.1) :=
    (UnitAddTorus.mFourier n).continuous.comp continuous_fst
  have h2 : Continuous (fun x : StripDomain k ↦ (dirichletMode q x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_dirichletMode q).comp continuous_snd)
  exact h1.mul h2

theorem norm_stripDirichletMode_le_one {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    ‖stripDirichletMode n q x‖ ≤ 1 := by
  rw [stripDirichletMode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖UnitAddTorus.mFourier n x.1‖ ≤ 1 := by
    calc ‖UnitAddTorus.mFourier n x.1‖
      _ ≤ ‖UnitAddTorus.mFourier n‖ := ContinuousMap.norm_coe_le_norm _ _
      _ = 1 := UnitAddTorus.mFourier_norm
  have h2 : |dirichletMode q x.2| ≤ 1 := abs_dirichletMode_le_one q x.2
  nlinarith [norm_nonneg (UnitAddTorus.mFourier n x.1), abs_nonneg (dirichletMode q x.2)]

/-- Tensor-product Neumann eigenmode on the strip:
$E_{n, q}^N(x_h, z) = e^{2\pi i n \cdot x_h} \phi_q^N(z)$. -/
noncomputable def stripNeumannMode {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) : ℂ :=
  UnitAddTorus.mFourier n x.1 * (neumannMode q x.2 : ℂ)

theorem stripNeumannMode_def {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    stripNeumannMode n q x = UnitAddTorus.mFourier n x.1 * (neumannMode q x.2 : ℂ) := by
  rfl

theorem continuous_stripNeumannMode {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    Continuous (stripNeumannMode n q) := by
  have h1 : Continuous (fun x : StripDomain k ↦ UnitAddTorus.mFourier n x.1) :=
    (UnitAddTorus.mFourier n).continuous.comp continuous_fst
  have h2 : Continuous (fun x : StripDomain k ↦ (neumannMode q x.2 : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_neumannMode q).comp continuous_snd)
  exact h1.mul h2

theorem norm_stripNeumannMode_le_one {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    ‖stripNeumannMode n q x‖ ≤ 1 := by
  rw [stripNeumannMode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖UnitAddTorus.mFourier n x.1‖ ≤ 1 := by
    calc ‖UnitAddTorus.mFourier n x.1‖
      _ ≤ ‖UnitAddTorus.mFourier n‖ := ContinuousMap.norm_coe_le_norm _ _
      _ = 1 := UnitAddTorus.mFourier_norm
  have h2 : |neumannMode q x.2| ≤ 1 := abs_neumannMode_le_one q x.2
  nlinarith [norm_nonneg (UnitAddTorus.mFourier n x.1), abs_nonneg (neumannMode q x.2)]

/-- Vertical derivative of `stripDirichletMode`. -/
theorem hasDerivAt_stripDirichletMode_vert {k : ℕ} (n : Fin k → ℤ) (q : ℕ)
    (xh : UnitAddTorus (Fin k)) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stripDirichletMode n q (xh, t))
      ((vertFreq q : ℂ) * stripNeumannMode n q (xh, z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (dirichletMode q t : ℂ))
      ((vertFreq q * neumannMode q z : ℝ) : ℂ) z :=
    (hasDerivAt_dirichletMode q z).ofReal_comp
  have h2 := h1.const_mul (UnitAddTorus.mFourier n xh)
  convert h2 using 1
  · ext t
    rfl
  · rw [stripNeumannMode_def]
    push_cast
    ring

/-- Vertical derivative of `stripNeumannMode`. -/
theorem hasDerivAt_stripNeumannMode_vert {k : ℕ} (n : Fin k → ℤ) (q : ℕ)
    (xh : UnitAddTorus (Fin k)) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stripNeumannMode n q (xh, t))
      (-(vertFreq q : ℂ) * stripDirichletMode n q (xh, z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (neumannMode q t : ℂ))
      ((-vertFreq q * dirichletMode q z : ℝ) : ℂ) z :=
    (hasDerivAt_neumannMode q z).ofReal_comp
  have h2 := h1.const_mul (UnitAddTorus.mFourier n xh)
  convert h2 using 1
  · ext t
    rfl
  · rw [stripDirichletMode_def]
    push_cast
    ring

@[simp]
theorem stripDirichletMode_conj {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    star (stripDirichletMode n q x) = stripDirichletMode (-n) q x := by
  rw [stripDirichletMode_def, stripDirichletMode_def, star_mul, mul_comm]
  congr 1
  · exact (UnitAddTorus.mFourier_neg (n := n) (x := x.1)).symm
  · rw [Complex.star_def, Complex.conj_ofReal]

@[simp]
theorem stripNeumannMode_conj {k : ℕ} (n : Fin k → ℤ) (q : ℕ) (x : StripDomain k) :
    star (stripNeumannMode n q x) = stripNeumannMode (-n) q x := by
  rw [stripNeumannMode_def, stripNeumannMode_def, star_mul, mul_comm]
  congr 1
  · exact (UnitAddTorus.mFourier_neg (n := n) (x := x.1)).symm
  · rw [Complex.star_def, Complex.conj_ofReal]

private lemma integral_mFourier_mul_conj {k : ℕ} (n m : Fin k → ℤ) :
    ∫ xh : UnitAddTorus (Fin k),
      UnitAddTorus.mFourier n xh * star (UnitAddTorus.mFourier m xh) =
        if n = m then 1 else 0 := by
  have h := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin k)) m n
  rw [UnitAddTorus.mFourierLp, UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp] at h
  have hvol : (volume : Measure (UnitAddTorus (Fin k))) =
      @volume (UnitAddTorus (Fin k))
        (@MeasureSpace.pi (Fin k) _ _ fun _ ↦ instMeasureSpaceUnitAddCircle) := by
    change Measure.pi (fun _ : Fin k ↦ (volume : Measure (AddCircle (1 : ℝ)))) =
      Measure.pi (fun _ : Fin k ↦ AddCircle.haarAddCircle)
    congr 1
    funext _
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  simp_rw [Complex.star_def]
  rw [hvol, h]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [hnm, Ne.symm hnm]

private lemma stripIntegral_prod_mul_continuous {k : ℕ}
    (f : UnitAddTorus (Fin k) → ℂ) (hf : Continuous f)
    (g : ℝ → ℂ) (hg : Continuous g) :
    stripIntegral (fun x : StripDomain k ↦ f x.1 * g x.2) =
      (∫ xh : UnitAddTorus (Fin k), f xh) * (∫ z in (-1 : ℝ)..1, g z) := by
  have hf_int : Integrable f (volume : Measure (UnitAddTorus (Fin k))) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hg_int : Integrable g (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    hg.continuousOn.integrableOn_Icc
  have hprod : Integrable (fun x : StripDomain k ↦ f x.1 * g x.2) (stripMeasure k) := by
    rw [stripMeasure_def]
    exact hf_int.mul_prod hg_int
  rw [stripIntegral_eq_iterated hprod]
  have h1 : ∀ xh : UnitAddTorus (Fin k),
      (∫ z in (-1 : ℝ)..1, f xh * g z) = f xh * (∫ z in (-1 : ℝ)..1, g z) := fun xh ↦
    intervalIntegral.integral_const_mul _ _
  simp_rw [h1]
  exact MeasureTheory.integral_mul_const _ _

/-- $L^2(\Omega_k)$ orthonormality of the tensor-product strip Dirichlet modes for $p, q > 0$. -/
theorem stripIntegral_stripDirichletMode_mul_conj {k : ℕ} (n m : Fin k → ℤ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    stripIntegral (fun x ↦ stripDirichletMode n p x * star (stripDirichletMode m q x)) =
      if n = m ∧ p = q then 1 else 0 := by
  have hfun : (fun x : StripDomain k ↦
      stripDirichletMode n p x * star (stripDirichletMode m q x)) =
      fun x ↦ (UnitAddTorus.mFourier n x.1 * star (UnitAddTorus.mFourier m x.1)) *
        ((dirichletMode p x.2 * dirichletMode q x.2 : ℝ) : ℂ) := by
    ext x
    rw [stripDirichletMode_def, stripDirichletMode_def, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [hfun]
  have hf : Continuous (fun xh : UnitAddTorus (Fin k) ↦
      UnitAddTorus.mFourier n xh * star (UnitAddTorus.mFourier m xh)) :=
    (UnitAddTorus.mFourier n).continuous.mul
      (continuous_star.comp (UnitAddTorus.mFourier m).continuous)
  have hg : Continuous (fun z : ℝ ↦ ((dirichletMode p z * dirichletMode q z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_dirichletMode p).mul (continuous_dirichletMode q))
  rw [stripIntegral_prod_mul_continuous _ hf _ hg, integral_mFourier_mul_conj]
  have hv : (∫ z in (-1 : ℝ)..1, ((dirichletMode p z * dirichletMode q z : ℝ) : ℂ)) =
      ((∫ z in (-1 : ℝ)..1, dirichletMode p z * dirichletMode q z : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hv, integral_dirichletMode_mul hp hq]
  by_cases hnm : n = m <;> by_cases hpq : p = q <;> simp [hnm, hpq]

/-- $L^2(\Omega_k)$ orthogonality of the tensor-product strip Neumann modes. -/
theorem stripIntegral_stripNeumannMode_mul_conj {k : ℕ} (n m : Fin k → ℤ) (p q : ℕ) :
    stripIntegral (fun x ↦ stripNeumannMode n p x * star (stripNeumannMode m q x)) =
      if n = m ∧ p = q then (neumannWeight q : ℂ) else 0 := by
  have hfun : (fun x : StripDomain k ↦
      stripNeumannMode n p x * star (stripNeumannMode m q x)) =
      fun x ↦ (UnitAddTorus.mFourier n x.1 * star (UnitAddTorus.mFourier m x.1)) *
        ((neumannMode p x.2 * neumannMode q x.2 : ℝ) : ℂ) := by
    ext x
    rw [stripNeumannMode_def, stripNeumannMode_def, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    push_cast
    ring
  rw [hfun]
  have hf : Continuous (fun xh : UnitAddTorus (Fin k) ↦
      UnitAddTorus.mFourier n xh * star (UnitAddTorus.mFourier m xh)) :=
    (UnitAddTorus.mFourier n).continuous.mul
      (continuous_star.comp (UnitAddTorus.mFourier m).continuous)
  have hg : Continuous (fun z : ℝ ↦ ((neumannMode p z * neumannMode q z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_neumannMode p).mul (continuous_neumannMode q))
  rw [stripIntegral_prod_mul_continuous _ hf _ hg, integral_mFourier_mul_conj]
  have hv : (∫ z in (-1 : ℝ)..1, ((neumannMode p z * neumannMode q z : ℝ) : ℂ)) =
      ((∫ z in (-1 : ℝ)..1, neumannMode p z * neumannMode q z : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  rw [hv, integral_neumannMode_mul p q]
  by_cases hnm : n = m <;> by_cases hpq : p = q <;> simp [hnm, hpq]

/-- Dirichlet modal coefficient of $f$ at frequency $(n, q)$. -/
noncomputable def dirichletCoeff {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  stripIntegral (fun x ↦ f x * star (stripDirichletMode n q x))

theorem dirichletCoeff_def {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    dirichletCoeff f n q = stripIntegral (fun x ↦ f x * star (stripDirichletMode n q x)) := by
  rfl

/-- Unnormalized Neumann modal inner product of $f$ against `stripNeumannMode n q`. -/
noncomputable def neumannRawCoeff {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  stripIntegral (fun x ↦ f x * star (stripNeumannMode n q x))

theorem neumannRawCoeff_def {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    neumannRawCoeff f n q = stripIntegral (fun x ↦ f x * star (stripNeumannMode n q x)) := by
  rfl

/-- Normalized Neumann modal coefficient of $f$ at frequency $(n, q)$, dividing the raw inner
product by `neumannWeight q`. -/
noncomputable def neumannCoeff {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) : ℂ :=
  (neumannWeight q : ℂ)⁻¹ * neumannRawCoeff f n q

theorem neumannCoeff_def {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff f n q = (neumannWeight q : ℂ)⁻¹ * neumannRawCoeff f n q := by
  rfl

theorem neumannCoeff_of_pos {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) {q : ℕ}
    (hq : 0 < q) :
    neumannCoeff f n q = neumannRawCoeff f n q := by
  rw [neumannCoeff_def, neumannWeight_of_pos hq]
  simp

theorem neumannCoeff_zero {k : ℕ} (f : StripDomain k → ℂ) (n : Fin k → ℤ) :
    neumannCoeff f n 0 = (2 : ℂ)⁻¹ * neumannRawCoeff f n 0 := by
  rw [neumannCoeff_def, neumannWeight_zero]
  norm_num

theorem dirichletCoeff_stripDirichletMode {k : ℕ} (n m : Fin k → ℤ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    dirichletCoeff (stripDirichletMode n p) m q = if n = m ∧ p = q then 1 else 0 := by
  rw [dirichletCoeff_def]
  exact stripIntegral_stripDirichletMode_mul_conj n m hp hq

theorem neumannRawCoeff_stripNeumannMode {k : ℕ} (n m : Fin k → ℤ) (p q : ℕ) :
    neumannRawCoeff (stripNeumannMode n p) m q =
      if n = m ∧ p = q then (neumannWeight q : ℂ) else 0 := by
  rw [neumannRawCoeff_def]
  exact stripIntegral_stripNeumannMode_mul_conj n m p q

theorem neumannCoeff_stripNeumannMode {k : ℕ} (n m : Fin k → ℤ) (p q : ℕ) :
    neumannCoeff (stripNeumannMode n p) m q = if n = m ∧ p = q then 1 else 0 := by
  rw [neumannCoeff_def, neumannRawCoeff_stripNeumannMode]
  split_ifs
  · have hne : (neumannWeight q : ℂ) ≠ 0 := by
      exact_mod_cast (neumannWeight_pos q).ne'
    exact inv_mul_cancel₀ hne
  · simp

private lemma integrable_mul_star_bounded {k : ℕ} {f g : StripDomain k → ℂ}
    (hf : Integrable f (stripMeasure k)) (hg_cont : Continuous g)
    (hg_le : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x ↦ f x * star (g x)) (stripMeasure k) := by
  refine hf.norm.mono' ?_ ?_
  · exact hf.aestronglyMeasurable.mul (continuous_star.comp hg_cont).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, norm_star]
    calc ‖f x‖ * ‖g x‖
      _ ≤ ‖f x‖ * 1 := mul_le_mul_of_nonneg_left (hg_le x) (norm_nonneg _)
      _ = ‖f x‖ := mul_one _

@[simp]
theorem dirichletCoeff_zero {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    dirichletCoeff (0 : StripDomain k → ℂ) n q = 0 := by
  rw [dirichletCoeff_def]
  simp only [Pi.zero_apply, zero_mul]
  exact stripIntegral_zero

theorem dirichletCoeff_add {k : ℕ} {f g : StripDomain k → ℂ}
    (hf : Integrable f (stripMeasure k)) (hg : Integrable g (stripMeasure k))
    (n : Fin k → ℤ) (q : ℕ) :
    dirichletCoeff (fun x ↦ f x + g x) n q = dirichletCoeff f n q + dirichletCoeff g n q := by
  rw [dirichletCoeff_def, dirichletCoeff_def, dirichletCoeff_def]
  simp_rw [add_mul]
  exact stripIntegral_add
    (integrable_mul_star_bounded hf (continuous_stripDirichletMode n q)
      (norm_stripDirichletMode_le_one n q))
    (integrable_mul_star_bounded hg (continuous_stripDirichletMode n q)
      (norm_stripDirichletMode_le_one n q))

theorem dirichletCoeff_smul {k : ℕ} (c : ℂ) (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    dirichletCoeff (fun x ↦ c * f x) n q = c * dirichletCoeff f n q := by
  rw [dirichletCoeff_def, dirichletCoeff_def]
  have h : (fun x ↦ c * f x * star (stripDirichletMode n q x)) =
      fun x ↦ c • (f x * star (stripDirichletMode n q x)) := by
    ext x
    simp [smul_eq_mul, mul_assoc]
  rw [h, stripIntegral_smul, smul_eq_mul]

@[simp]
theorem neumannRawCoeff_zero {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    neumannRawCoeff (0 : StripDomain k → ℂ) n q = 0 := by
  rw [neumannRawCoeff_def]
  simp only [Pi.zero_apply, zero_mul]
  exact stripIntegral_zero

theorem neumannRawCoeff_add {k : ℕ} {f g : StripDomain k → ℂ}
    (hf : Integrable f (stripMeasure k)) (hg : Integrable g (stripMeasure k))
    (n : Fin k → ℤ) (q : ℕ) :
    neumannRawCoeff (fun x ↦ f x + g x) n q = neumannRawCoeff f n q + neumannRawCoeff g n q := by
  rw [neumannRawCoeff_def, neumannRawCoeff_def, neumannRawCoeff_def]
  simp_rw [add_mul]
  exact stripIntegral_add
    (integrable_mul_star_bounded hf (continuous_stripNeumannMode n q)
      (norm_stripNeumannMode_le_one n q))
    (integrable_mul_star_bounded hg (continuous_stripNeumannMode n q)
      (norm_stripNeumannMode_le_one n q))

theorem neumannRawCoeff_smul {k : ℕ} (c : ℂ) (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    neumannRawCoeff (fun x ↦ c * f x) n q = c * neumannRawCoeff f n q := by
  rw [neumannRawCoeff_def, neumannRawCoeff_def]
  have h : (fun x ↦ c * f x * star (stripNeumannMode n q x)) =
      fun x ↦ c • (f x * star (stripNeumannMode n q x)) := by
    ext x
    simp [smul_eq_mul, mul_assoc]
  rw [h, stripIntegral_smul, smul_eq_mul]

@[simp]
theorem neumannCoeff_zero_fun {k : ℕ} (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff (0 : StripDomain k → ℂ) n q = 0 := by
  rw [neumannCoeff_def, neumannRawCoeff_zero, mul_zero]

theorem neumannCoeff_add {k : ℕ} {f g : StripDomain k → ℂ}
    (hf : Integrable f (stripMeasure k)) (hg : Integrable g (stripMeasure k))
    (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff (fun x ↦ f x + g x) n q = neumannCoeff f n q + neumannCoeff g n q := by
  rw [neumannCoeff_def, neumannCoeff_def, neumannCoeff_def, neumannRawCoeff_add hf hg, mul_add]

theorem neumannCoeff_smul {k : ℕ} (c : ℂ) (f : StripDomain k → ℂ) (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff (fun x ↦ c * f x) n q = c * neumannCoeff f n q := by
  rw [neumannCoeff_def, neumannCoeff_def, neumannRawCoeff_smul]
  ring

private lemma stripIntegral_tsum_mul_star {k : ℕ} {ι : Type*} [Countable ι]
    {a : ι → ℂ} (ha : Summable (fun η : ι ↦ ‖a η‖))
    {φ : ι → StripDomain k → ℂ} (hφ_cont : ∀ η, Continuous (φ η))
    (hφ_le : ∀ η x, ‖φ η x‖ ≤ 1)
    {ψ : StripDomain k → ℂ} (hψ_cont : Continuous ψ) (hψ_le : ∀ x, ‖ψ x‖ ≤ 1) :
    stripIntegral (fun x ↦ (∑' η : ι, a η * φ η x) * star (ψ x)) =
      ∑' η : ι, a η * stripIntegral (fun x ↦ φ η x * star (ψ x)) := by
  rw [stripIntegral_def]
  have hsum_pt : ∀ x : StripDomain k, Summable (fun η : ι ↦ a η * φ η x) := fun x ↦ by
    refine Summable.of_norm_bounded ha fun η ↦ ?_
    rw [norm_mul]
    calc ‖a η‖ * ‖φ η x‖
      _ ≤ ‖a η‖ * 1 := mul_le_mul_of_nonneg_left (hφ_le η x) (norm_nonneg _)
      _ = ‖a η‖ := mul_one _
  have hmul : (fun x : StripDomain k ↦ (∑' η : ι, a η * φ η x) * star (ψ x)) =
      fun x ↦ ∑' η : ι, a η * φ η x * star (ψ x) := by
    ext x
    exact ((hsum_pt x).tsum_mul_right (star (ψ x))).symm
  rw [hmul]
  have hmeas : ∀ η : ι,
      AEStronglyMeasurable (fun x ↦ a η * φ η x * star (ψ x)) (stripMeasure k) := fun η ↦
    ((continuous_const.mul (hφ_cont η)).mul (continuous_star.comp hψ_cont)).aestronglyMeasurable
  have hbound : ∀ (η : ι) (x : StripDomain k), ‖a η * φ η x * star (ψ x)‖ ≤ ‖a η‖ := by
    intro η x
    rw [norm_mul, norm_mul, norm_star]
    have h1 := hφ_le η x
    have h2 := hψ_le x
    calc ‖a η‖ * ‖φ η x‖ * ‖ψ x‖
      _ ≤ ‖a η‖ * 1 * 1 := by gcongr
      _ = ‖a η‖ := by ring
  have hlint : (∑' η : ι, ∫⁻ x, ‖a η * φ η x * star (ψ x)‖ₑ ∂(stripMeasure k)) ≠ ⊤ := by
    have hle : ∀ η : ι,
        ∫⁻ x, ‖a η * φ η x * star (ψ x)‖ₑ ∂(stripMeasure k) ≤ ‖a η‖ₑ * 2 := fun η ↦ by
      calc ∫⁻ x, ‖a η * φ η x * star (ψ x)‖ₑ ∂(stripMeasure k)
        _ ≤ ∫⁻ _x, ‖a η‖ₑ ∂(stripMeasure k) := by
            refine lintegral_mono fun x ↦ ?_
            simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hbound η x)
        _ = ‖a η‖ₑ * stripMeasure k Set.univ := lintegral_const _
        _ = ‖a η‖ₑ * 2 := by rw [stripMeasure_univ]
    have hsum_le : (∑' η : ι, ∫⁻ x, ‖a η * φ η x * star (ψ x)‖ₑ ∂(stripMeasure k)) ≤
        (∑' η : ι, ‖a η‖ₑ) * 2 := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle
    have hfin : (∑' η : ι, ‖a η‖ₑ) ≠ ⊤ := by
      have hnn : Summable (fun η : ι ↦ ‖a η‖₊) := by rwa [← NNReal.summable_coe]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (by simp)) hsum_le
  rw [MeasureTheory.integral_tsum hmeas hlint]
  refine tsum_congr fun η ↦ ?_
  have hre : (fun x ↦ a η * φ η x * star (ψ x)) = fun x ↦ a η • (φ η x * star (ψ x)) := by
    ext x
    simp [smul_eq_mul, mul_assoc]
  rw [hre, MeasureTheory.integral_smul, smul_eq_mul, ← stripIntegral_def]

/-- Term-by-term extraction of Dirichlet modal coefficients from an absolutely summable
Dirichlet series on the strip. -/
theorem dirichletCoeff_tsum_dirichlet {k : ℕ} {a : DirichletMode k → ℂ}
    (ha : Summable (fun η : DirichletMode k ↦ ‖a η‖)) (n : Fin k → ℤ) {q : ℕ} (hq : 0 < q) :
    dirichletCoeff (fun x ↦ ∑' η : DirichletMode k, a η * stripDirichletMode η.1 η.2.1 x) n q =
      a (n, ⟨q, hq⟩) := by
  rw [dirichletCoeff_def, stripIntegral_tsum_mul_star ha
    (fun η ↦ continuous_stripDirichletMode η.1 η.2.1)
    (fun η x ↦ norm_stripDirichletMode_le_one η.1 η.2.1 x)
    (continuous_stripDirichletMode n q)
    (norm_stripDirichletMode_le_one n q)]
  have hterm : ∀ η : DirichletMode k,
      a η * stripIntegral (fun x ↦ stripDirichletMode η.1 η.2.1 x *
        star (stripDirichletMode n q x)) = if η = (n, ⟨q, hq⟩) then a η else 0 := fun η ↦ by
    rw [stripIntegral_stripDirichletMode_mul_conj η.1 n η.2.2 hq]
    by_cases hη : η = (n, ⟨q, hq⟩)
    · subst hη; simp
    · have hne : ¬(η.1 = n ∧ η.2.1 = q) := by
        rintro ⟨h1, h2⟩
        apply hη
        rcases η with ⟨n', ⟨q', hq'⟩⟩
        simp only at h1 h2
        subst h1; subst h2; rfl
      simp [hne, hη]
  simp_rw [hterm]
  exact tsum_ite_eq (n, ⟨q, hq⟩) a

/-- Term-by-term extraction of normalized Neumann modal coefficients from an absolutely summable
Neumann series on the strip. -/
theorem neumannCoeff_tsum_neumann {k : ℕ} {b : NeumannMode k → ℂ}
    (hb : Summable (fun η : NeumannMode k ↦ ‖b η‖)) (n : Fin k → ℤ) (q : ℕ) :
    neumannCoeff (fun x ↦ ∑' η : NeumannMode k, b η * stripNeumannMode η.1 η.2 x) n q =
      b (n, q) := by
  rw [neumannCoeff_def, neumannRawCoeff_def, stripIntegral_tsum_mul_star hb
    (fun η ↦ continuous_stripNeumannMode η.1 η.2)
    (fun η x ↦ norm_stripNeumannMode_le_one η.1 η.2 x)
    (continuous_stripNeumannMode n q)
    (norm_stripNeumannMode_le_one n q)]
  have hterm : ∀ η : NeumannMode k,
      b η * stripIntegral (fun x ↦ stripNeumannMode η.1 η.2 x *
        star (stripNeumannMode n q x)) =
        if η = (n, q) then b η * (neumannWeight q : ℂ) else 0 := fun η ↦ by
    rw [stripIntegral_stripNeumannMode_mul_conj η.1 n η.2 q]
    by_cases hη : η = (n, q)
    · subst hη; simp
    · have hne : ¬(η.1 = n ∧ η.2 = q) := by
        rintro ⟨h1, h2⟩
        exact hη (Prod.ext h1 h2)
      simp [hne, hη]
  simp_rw [hterm]
  rw [tsum_ite_eq (n, q) (fun η ↦ b η * (neumannWeight q : ℂ))]
  have hne : (neumannWeight q : ℂ) ≠ 0 := by
    exact_mod_cast (neumannWeight_pos q).ne'
  rw [← mul_assoc, mul_comm ((neumannWeight q : ℂ)⁻¹) (b (n, q)), mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

end StripFourier
