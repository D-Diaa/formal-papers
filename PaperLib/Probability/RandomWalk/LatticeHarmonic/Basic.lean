module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive Harmonic Characters and Exponential Moment Sets on Integer Lattices

This module defines positive multiplicative characters on `Fin d → ℤ` and `ℤ`, nonnegative
harmonic functions relative to a lattice step measure `μ`, and the associated exponential
integrability domain `E_μ` and harmonic character locus `E_μ^1`.

## Main declarations

- `ProbabilityTheory.latticePositiveChar`, `ProbabilityTheory.intPositiveChar`: positive
  characters `x ↦ Real.exp (∑ i, (x i : ℝ) * s i)` on `Fin d → ℤ` and `x ↦ Real.exp ((x : ℝ) * s)`
  on `ℤ`, with algebraic, positivity, continuity, and convergence APIs
  (`latticePositiveChar_def`, `tendsto_latticePositiveChar_iff`, `intPositiveChar_def`,
  `tendsto_intPositiveChar_iff`, `intPositiveChar_funUnique`, `latticePositiveChar_funUnique_symm`).
- `ProbabilityTheory.IsLatticeNonnegHarmonic`, `ProbabilityTheory.IsIntNonnegHarmonic`:
  nonnegative `μ`-harmonicity on `Fin d → ℤ` and `ℤ`, with `ℝ≥0∞`-valued `lintegral`
  characterizations (`isLatticeNonnegHarmonic_iff_lintegral`,
  `isIntNonnegHarmonic_iff_lintegral`) and cone closure lemmas.
- `ProbabilityTheory.latticeExpMomentSet`, `ProbabilityTheory.latticeExpHarmonicSet`,
  `ProbabilityTheory.intExpMomentSet`, `ProbabilityTheory.intExpHarmonicSet`: the sets `E_μ` and
  `E_μ^1`, Borel measurability (`measurableSet_latticeExpMomentSet`,
  `measurableSet_latticeExpHarmonicSet`, `measurableSet_intExpMomentSet`,
  `measurableSet_intExpHarmonicSet`), character harmonicity characterizations
  (`isLatticeNonnegHarmonic_latticePositiveChar_iff`,
  `isIntNonnegHarmonic_intPositiveChar_iff`), `Measure.dirac 0` evaluations
  (`latticeExpHarmonicSet_dirac_zero`, `intExpHarmonicSet_dirac_zero`), and
  `MeasurableEquiv.funUnique (Fin 1) ℤ` bridges.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Positive characters on `ℤ^d` and `ℤ` -/

section Characters

/-- Positive multiplicative character `x ↦ exp (x ⬝ s)` on `Fin d → ℤ` parametrized by
`s : Fin d → ℝ`. -/
noncomputable def latticePositiveChar {d : ℕ} (s : Fin d → ℝ) (x : Fin d → ℤ) : ℝ :=
  Real.exp (∑ i : Fin d, (x i : ℝ) * s i)

/-- Definitional expansion of `latticePositiveChar`. -/
theorem latticePositiveChar_def {d : ℕ} (s : Fin d → ℝ) (x : Fin d → ℤ) :
    latticePositiveChar s x = Real.exp (∑ i : Fin d, (x i : ℝ) * s i) := (rfl)

/-- `latticePositiveChar s` evaluates to `1` at `0 : Fin d → ℤ`. -/
@[simp, grind =]
theorem latticePositiveChar_zero_right {d : ℕ} (s : Fin d → ℝ) :
    latticePositiveChar s 0 = 1 := by
  simp [latticePositiveChar_def]

/-- The trivial parameter `0 : Fin d → ℝ` yields the constant `1` character. -/
@[simp, grind =]
theorem latticePositiveChar_zero_left {d : ℕ} (x : Fin d → ℤ) :
    latticePositiveChar 0 x = 1 := by
  simp [latticePositiveChar_def]

/-- `latticePositiveChar s` turns vector addition on `Fin d → ℤ` into multiplication. -/
@[simp, grind =]
theorem latticePositiveChar_add {d : ℕ} (s : Fin d → ℝ) (x y : Fin d → ℤ) :
    latticePositiveChar s (x + y) = latticePositiveChar s x * latticePositiveChar s y := by
  simp only [latticePositiveChar_def, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Real.exp_add]

/-- `latticePositiveChar s` sends negation on `Fin d → ℤ` to multiplicative inverse. -/
@[simp, grind =]
theorem latticePositiveChar_neg {d : ℕ} (s : Fin d → ℝ) (x : Fin d → ℤ) :
    latticePositiveChar s (-x) = (latticePositiveChar s x)⁻¹ := by
  simp only [latticePositiveChar_def, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Real.exp_neg]

/-- `latticePositiveChar s` sends subtraction on `Fin d → ℤ` to division. -/
@[simp, grind =]
theorem latticePositiveChar_sub {d : ℕ} (s : Fin d → ℝ) (x y : Fin d → ℤ) :
    latticePositiveChar s (x - y) = latticePositiveChar s x / latticePositiveChar s y := by
  rw [sub_eq_add_neg, latticePositiveChar_add, latticePositiveChar_neg, div_eq_mul_inv]

/-- Evaluation of `latticePositiveChar s` on a standard unit coordinate vector `Pi.single i 1`. -/
@[simp, grind =]
theorem latticePositiveChar_single {d : ℕ} (s : Fin d → ℝ) (i : Fin d) :
    latticePositiveChar s (Pi.single i 1) = Real.exp (s i) := by
  classical
  simp [latticePositiveChar_def, Pi.single_apply]

/-- Evaluation of `latticePositiveChar s` on `-Pi.single i 1`. -/
theorem latticePositiveChar_neg_single {d : ℕ} (s : Fin d → ℝ) (i : Fin d) :
    latticePositiveChar s (-Pi.single i 1) = Real.exp (-s i) := by
  rw [latticePositiveChar_neg, latticePositiveChar_single, Real.exp_neg]

/-- `latticePositiveChar s x` is strictly positive everywhere. -/
theorem latticePositiveChar_pos {d : ℕ} (s : Fin d → ℝ) (x : Fin d → ℤ) :
    0 < latticePositiveChar s x :=
  Real.exp_pos _

/-- `latticePositiveChar s x` is nonnegative everywhere. -/
theorem latticePositiveChar_nonneg {d : ℕ} (s : Fin d → ℝ) (x : Fin d → ℤ) :
    0 ≤ latticePositiveChar s x :=
  (latticePositiveChar_pos s x).le

/-- For each fixed lattice point `x`, `s ↦ latticePositiveChar s x` is continuous. -/
theorem continuous_latticePositiveChar {d : ℕ} (x : Fin d → ℤ) :
    Continuous (fun s : Fin d → ℝ ↦ latticePositiveChar s x) := by
  simp only [latticePositiveChar_def]
  exact Real.continuous_exp.comp
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i))

/-- Pointwise convergence of `latticePositiveChar (s n)` on `Fin d → ℤ` is equivalent to
convergence of the parameter sequence `s n` in `Fin d → ℝ`. -/
theorem tendsto_latticePositiveChar_iff {d : ℕ} {s : ℕ → Fin d → ℝ} {t : Fin d → ℝ} :
    (∀ x : Fin d → ℤ,
      Tendsto (fun n ↦ latticePositiveChar (s n) x) atTop (𝓝 (latticePositiveChar t x))) ↔
      Tendsto s atTop (𝓝 t) := by
  refine ⟨fun h ↦ tendsto_pi_nhds.mpr fun i ↦ ?_, fun ht x ↦
    (continuous_latticePositiveChar x).tendsto t |>.comp ht⟩
  have hi := h (Pi.single i 1)
  simp only [latticePositiveChar_single] at hi
  have hlog := (Real.continuousAt_log (Real.exp_pos (t i)).ne').tendsto.comp hi
  simpa [Function.comp_def, Real.log_exp] using hlog

/-- Positive multiplicative character `x ↦ exp (x * s)` on `ℤ` parametrized by `s : ℝ`. -/
noncomputable def intPositiveChar (s : ℝ) (x : ℤ) : ℝ :=
  Real.exp ((x : ℝ) * s)

/-- Definitional expansion of `intPositiveChar`. -/
theorem intPositiveChar_def (s : ℝ) (x : ℤ) :
    intPositiveChar s x = Real.exp ((x : ℝ) * s) := (rfl)

/-- `intPositiveChar s` evaluates to `1` at `0 : ℤ`. -/
@[simp, grind =]
theorem intPositiveChar_zero_right (s : ℝ) : intPositiveChar s 0 = 1 := by
  simp [intPositiveChar_def]

/-- The trivial parameter `0 : ℝ` yields the constant `1` character on `ℤ`. -/
@[simp, grind =]
theorem intPositiveChar_zero_left (x : ℤ) : intPositiveChar 0 x = 1 := by
  simp [intPositiveChar_def]

/-- `intPositiveChar s` turns addition on `ℤ` into multiplication. -/
@[simp, grind =]
theorem intPositiveChar_add (s : ℝ) (x y : ℤ) :
    intPositiveChar s (x + y) = intPositiveChar s x * intPositiveChar s y := by
  simp [intPositiveChar_def, add_mul, Real.exp_add]

/-- `intPositiveChar s` sends negation on `ℤ` to multiplicative inverse. -/
@[simp, grind =]
theorem intPositiveChar_neg (s : ℝ) (x : ℤ) :
    intPositiveChar s (-x) = (intPositiveChar s x)⁻¹ := by
  simp [intPositiveChar_def, Real.exp_neg]

/-- `intPositiveChar s` sends subtraction on `ℤ` to division. -/
@[simp, grind =]
theorem intPositiveChar_sub (s : ℝ) (x y : ℤ) :
    intPositiveChar s (x - y) = intPositiveChar s x / intPositiveChar s y := by
  rw [sub_eq_add_neg, intPositiveChar_add, intPositiveChar_neg, div_eq_mul_inv]

/-- Evaluation of `intPositiveChar s` at `1 : ℤ`. -/
@[simp, grind =]
theorem intPositiveChar_one (s : ℝ) : intPositiveChar s 1 = Real.exp s := by
  simp [intPositiveChar_def]

/-- Evaluation of `intPositiveChar s` at `-1 : ℤ`. -/
theorem intPositiveChar_neg_one (s : ℝ) : intPositiveChar s (-1) = Real.exp (-s) := by
  simp [intPositiveChar_def]

/-- `intPositiveChar s x` is strictly positive everywhere. -/
theorem intPositiveChar_pos (s : ℝ) (x : ℤ) : 0 < intPositiveChar s x :=
  Real.exp_pos _

/-- `intPositiveChar s x` is nonnegative everywhere. -/
theorem intPositiveChar_nonneg (s : ℝ) (x : ℤ) : 0 ≤ intPositiveChar s x :=
  (intPositiveChar_pos s x).le

/-- For each fixed `x : ℤ`, `s ↦ intPositiveChar s x` is continuous. -/
theorem continuous_intPositiveChar (x : ℤ) : Continuous (fun s : ℝ ↦ intPositiveChar s x) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- Pointwise convergence of `intPositiveChar (s n)` on `ℤ` is equivalent to convergence of `s n`
in `ℝ`. -/
theorem tendsto_intPositiveChar_iff {s : ℕ → ℝ} {t : ℝ} :
    (∀ x : ℤ, Tendsto (fun n ↦ intPositiveChar (s n) x) atTop (𝓝 (intPositiveChar t x))) ↔
      Tendsto s atTop (𝓝 t) := by
  refine ⟨fun h ↦ ?_, fun ht x ↦ (continuous_intPositiveChar x).tendsto t |>.comp ht⟩
  have h1 := h 1
  simp only [intPositiveChar_one] at h1
  have hlog := (Real.continuousAt_log (Real.exp_pos t).ne').tendsto.comp h1
  simpa [Function.comp_def, Real.log_exp] using hlog

/-- Equivalence bridge between `intPositiveChar` and 1D `latticePositiveChar`. -/
theorem intPositiveChar_funUnique (s : Fin 1 → ℝ) (x : Fin 1 → ℤ) :
    intPositiveChar (Equiv.funUnique (Fin 1) ℝ s) (Equiv.funUnique (Fin 1) ℤ x) =
      latticePositiveChar s x := by
  simp [intPositiveChar_def, latticePositiveChar_def]

/-- Symmetric equivalence bridge from `latticePositiveChar` on `Fin 1 → ℤ` to `intPositiveChar`. -/
theorem latticePositiveChar_funUnique_symm (s : ℝ) (x : ℤ) :
    latticePositiveChar ((Equiv.funUnique (Fin 1) ℝ).symm s)
        ((Equiv.funUnique (Fin 1) ℤ).symm x) =
      intPositiveChar s x := by
  simp [intPositiveChar_def, latticePositiveChar_def]

end Characters

/-! ### 2. Nonnegative harmonic functions and exponential moment sets -/

section HarmonicSets

/-- A function `f : (Fin d → ℤ) → ℝ` is nonnegative harmonic relative to `μ : Measure (Fin d → ℤ)`
if it is everywhere nonnegative and `f(x₀) = ∫ x, f(x₀ + x) dμ(x)` with integrability for every
`x₀ : Fin d → ℤ`. -/
def IsLatticeNonnegHarmonic {d : ℕ} (μ : Measure (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ

/-- Definitional expansion of `IsLatticeNonnegHarmonic`. -/
theorem isLatticeNonnegHarmonic_def {d : ℕ} (μ : Measure (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    IsLatticeNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ :=
  Iff.rfl

/-- Characterization of `IsLatticeNonnegHarmonic` in terms of `ℝ≥0∞`-valued Lebesgue integrals. -/
theorem isLatticeNonnegHarmonic_iff_lintegral {d : ℕ} (μ : Measure (Fin d → ℤ))
    (f : (Fin d → ℤ) → ℝ) :
    IsLatticeNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧
        ∀ x₀, ∫⁻ x, ENNReal.ofReal (f (x₀ + x)) ∂μ = ENNReal.ofReal (f x₀) := by
  refine ⟨fun ⟨hnn, hharm⟩ ↦ ⟨hnn, fun x₀ ↦ ?_⟩, fun ⟨hnn, hlint⟩ ↦ ⟨hnn, fun x₀ ↦ ?_⟩⟩
  · obtain ⟨hint, heq⟩ := hharm x₀
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ hnn (x₀ + x))]
  · have hfin : ∫⁻ x, ‖f (x₀ + x)‖ₑ ∂μ < ⊤ := by
      have hen : (fun x ↦ ‖f (x₀ + x)‖ₑ) = fun x ↦ ENNReal.ofReal (f (x₀ + x)) := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn (x₀ + x))]
      rw [hen, hlint x₀]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨Measurable.of_discrete.aestronglyMeasurable, hfin⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hnn (x₀ + x))
      Measurable.of_discrete.aestronglyMeasurable, hlint x₀, ENNReal.toReal_ofReal (hnn x₀)]

/-- Nonnegative scaling preserves `IsLatticeNonnegHarmonic`. -/
theorem IsLatticeNonnegHarmonic.const_mul {d : ℕ} {μ : Measure (Fin d → ℤ)}
    {f : (Fin d → ℤ) → ℝ} (hf : IsLatticeNonnegHarmonic μ f) {c : ℝ} (hc : 0 ≤ c) :
    IsLatticeNonnegHarmonic μ (fun x ↦ c * f x) := by
  refine ⟨fun x ↦ mul_nonneg hc (hf.1 x), fun x₀ ↦ ?_⟩
  obtain ⟨hint, heq⟩ := hf.2 x₀
  exact ⟨hint.const_mul c, by rw [integral_const_mul, ← heq]⟩

/-- Pointwise sums preserve `IsLatticeNonnegHarmonic`. -/
theorem IsLatticeNonnegHarmonic.add {d : ℕ} {μ : Measure (Fin d → ℤ)}
    {f g : (Fin d → ℤ) → ℝ} (hf : IsLatticeNonnegHarmonic μ f)
    (hg : IsLatticeNonnegHarmonic μ g) :
    IsLatticeNonnegHarmonic μ (fun x ↦ f x + g x) := by
  refine ⟨fun x ↦ add_nonneg (hf.1 x) (hg.1 x), fun x₀ ↦ ?_⟩
  obtain ⟨hf_int, hf_eq⟩ := hf.2 x₀
  obtain ⟨hg_int, hg_eq⟩ := hg.2 x₀
  exact ⟨hf_int.add hg_int, by rw [integral_add hf_int hg_int, ← hf_eq, ← hg_eq]⟩

/-- Nonnegative constants are harmonic for every probability measure on `Fin d → ℤ`. -/
theorem isLatticeNonnegHarmonic_const {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    IsLatticeNonnegHarmonic μ (fun _ ↦ c) :=
  ⟨fun _ ↦ hc, fun _ ↦ ⟨integrable_const c, by simp⟩⟩

/-- Set `E_μ ⊆ Fin d → ℝ` of parameters `s` whose positive character `latticePositiveChar s` is
`μ`-integrable. -/
def latticeExpMomentSet {d : ℕ} (μ : Measure (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {s | Integrable (fun x ↦ latticePositiveChar s x) μ}

/-- Definitional expansion of `latticeExpMomentSet`. -/
theorem latticeExpMomentSet_def {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    latticeExpMomentSet μ = {s | Integrable (fun x ↦ latticePositiveChar s x) μ} := (rfl)

/-- Membership criterion for `latticeExpMomentSet`. -/
@[simp, grind =]
theorem mem_latticeExpMomentSet_iff {d : ℕ} (μ : Measure (Fin d → ℤ)) (s : Fin d → ℝ) :
    s ∈ latticeExpMomentSet μ ↔ Integrable (fun x ↦ latticePositiveChar s x) μ :=
  Iff.rfl

/-- Extended-nonnegative integral criterion for membership in `latticeExpMomentSet`. -/
theorem mem_latticeExpMomentSet_iff_lintegral {d : ℕ} (μ : Measure (Fin d → ℤ)) (s : Fin d → ℝ) :
    s ∈ latticeExpMomentSet μ ↔ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ < ⊤ := by
  have hen : (fun x ↦ ‖latticePositiveChar s x‖ₑ) =
      fun x ↦ ENNReal.ofReal (latticePositiveChar s x) := by
    ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (latticePositiveChar_nonneg s x)]
  rw [mem_latticeExpMomentSet_iff, Integrable, HasFiniteIntegral, hen]
  exact and_iff_right Measurable.of_discrete.aestronglyMeasurable

/-- Set `E_μ^1 ⊆ Fin d → ℝ` of parameters `s` whose positive character `latticePositiveChar s` is
`μ`-integrable with integral equal to `1`. -/
def latticeExpHarmonicSet {d : ℕ} (μ : Measure (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {s | Integrable (fun x ↦ latticePositiveChar s x) μ ∧ ∫ x, latticePositiveChar s x ∂μ = 1}

/-- Definitional expansion of `latticeExpHarmonicSet`. -/
theorem latticeExpHarmonicSet_def {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    latticeExpHarmonicSet μ =
      {s | Integrable (fun x ↦ latticePositiveChar s x) μ ∧ ∫ x, latticePositiveChar s x ∂μ = 1} :=
  (rfl)

/-- Membership criterion for `latticeExpHarmonicSet`. -/
@[simp, grind =]
theorem mem_latticeExpHarmonicSet_iff {d : ℕ} (μ : Measure (Fin d → ℤ)) (s : Fin d → ℝ) :
    s ∈ latticeExpHarmonicSet μ ↔
      Integrable (fun x ↦ latticePositiveChar s x) μ ∧ ∫ x, latticePositiveChar s x ∂μ = 1 :=
  Iff.rfl

/-- Extended-nonnegative integral criterion for membership in `latticeExpHarmonicSet`. -/
theorem mem_latticeExpHarmonicSet_iff_lintegral {d : ℕ} (μ : Measure (Fin d → ℤ))
    (s : Fin d → ℝ) :
    s ∈ latticeExpHarmonicSet μ ↔ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ = 1 := by
  constructor
  · rintro ⟨hint, heq⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (latticePositiveChar_nonneg s)), heq, ENNReal.ofReal_one]
  · intro hlint
    refine ⟨(mem_latticeExpMomentSet_iff_lintegral μ s).mpr
      (by rw [hlint]; exact ENNReal.one_lt_top), ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (latticePositiveChar_nonneg s))
      Measurable.of_discrete.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- Every harmonic character parameter belongs to `latticeExpMomentSet`. -/
theorem latticeExpHarmonicSet_subset_latticeExpMomentSet {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    latticeExpHarmonicSet μ ⊆ latticeExpMomentSet μ :=
  fun _ hs ↦ hs.1

/-- The origin `0 : Fin d → ℝ` belongs to `latticeExpMomentSet μ` for any finite measure `μ`. -/
theorem zero_mem_latticeExpMomentSet {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    0 ∈ latticeExpMomentSet μ := by
  simp

/-- The origin `0 : Fin d → ℝ` belongs to `latticeExpHarmonicSet μ` for a probability measure
`μ`. -/
theorem zero_mem_latticeExpHarmonicSet {d : ℕ} (μ : Measure (Fin d → ℤ))
    [IsProbabilityMeasure μ] :
    0 ∈ latticeExpHarmonicSet μ := by
  rw [mem_latticeExpHarmonicSet_iff]
  simp only [latticePositiveChar_zero_left]
  exact ⟨integrable_const 1, by simp⟩

/-- A positive character `latticePositiveChar s` is `μ`-harmonic if and only if `s ∈ E_μ^1`. -/
@[simp, grind =]
theorem isLatticeNonnegHarmonic_latticePositiveChar_iff {d : ℕ} (μ : Measure (Fin d → ℤ))
    (s : Fin d → ℝ) :
    IsLatticeNonnegHarmonic μ (latticePositiveChar s) ↔ s ∈ latticeExpHarmonicSet μ := by
  constructor
  · intro h
    obtain ⟨hint, heq⟩ := h.2 0
    exact ⟨by simpa using hint, by simpa using heq.symm⟩
  · rintro ⟨hint, heq⟩
    refine ⟨latticePositiveChar_nonneg s, fun x₀ ↦ ?_⟩
    have hm : (fun x ↦ latticePositiveChar s (x₀ + x)) =
        fun x ↦ latticePositiveChar s x₀ * latticePositiveChar s x := by
      ext x; exact latticePositiveChar_add s x₀ x
    exact ⟨hm ▸ hint.const_mul _, by rw [hm, integral_const_mul, heq, mul_one]⟩

/-- The map `s ↦ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ` is Borel measurable. -/
theorem measurable_lintegral_latticePositiveChar {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    Measurable fun s : Fin d → ℝ ↦ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ := by
  have hfun : (fun s : Fin d → ℝ ↦ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ) =
      fun s ↦ ∑' x : Fin d → ℤ, ENNReal.ofReal (latticePositiveChar s x) * μ {x} := by
    ext s; exact lintegral_countable' (fun x ↦ ENNReal.ofReal (latticePositiveChar s x))
  rw [hfun]
  exact Measurable.tsum fun x ↦
    ((ENNReal.continuous_ofReal.comp (continuous_latticePositiveChar x)).measurable).mul_const
      (μ {x})

/-- The exponential moment set `latticeExpMomentSet μ` is Borel measurable. -/
theorem measurableSet_latticeExpMomentSet {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    MeasurableSet (latticeExpMomentSet μ) := by
  have hpre : latticeExpMomentSet μ =
      (fun s : Fin d → ℝ ↦ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ) ⁻¹' Set.Iio ⊤ := by
    ext s; exact mem_latticeExpMomentSet_iff_lintegral μ s
  rw [hpre]
  exact measurableSet_Iio.preimage (measurable_lintegral_latticePositiveChar μ)

/-- The exponential harmonic locus `latticeExpHarmonicSet μ` is Borel measurable. -/
theorem measurableSet_latticeExpHarmonicSet {d : ℕ} (μ : Measure (Fin d → ℤ)) :
    MeasurableSet (latticeExpHarmonicSet μ) := by
  have hpre : latticeExpHarmonicSet μ =
      (fun s : Fin d → ℝ ↦ ∫⁻ x, ENNReal.ofReal (latticePositiveChar s x) ∂μ) ⁻¹' {1} := by
    ext s; exact mem_latticeExpHarmonicSet_iff_lintegral μ s
  rw [hpre]
  exact (measurableSet_singleton 1).preimage (measurable_lintegral_latticePositiveChar μ)

/-- For the point mass `Measure.dirac 0` on `Fin d → ℤ`, every parameter `s` is harmonic. -/
theorem latticeExpHarmonicSet_dirac_zero {d : ℕ} :
    latticeExpHarmonicSet (Measure.dirac (0 : Fin d → ℤ)) = Set.univ := by
  ext s
  simp only [mem_latticeExpHarmonicSet_iff, Set.mem_univ, iff_true]
  refine ⟨integrable_dirac (by simp), ?_⟩
  rw [integral_dirac]
  simp

/-- A function `f : ℤ → ℝ` is nonnegative harmonic relative to `μ : Measure ℤ` if it is
everywhere nonnegative and `f(x₀) = ∫ x, f(x₀ + x) dμ(x)` with integrability for every `x₀ : ℤ`. -/
def IsIntNonnegHarmonic (μ : Measure ℤ) (f : ℤ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ

/-- Definitional expansion of `IsIntNonnegHarmonic`. -/
theorem isIntNonnegHarmonic_def (μ : Measure ℤ) (f : ℤ → ℝ) :
    IsIntNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧ ∀ x₀, Integrable (fun x ↦ f (x₀ + x)) μ ∧ f x₀ = ∫ x, f (x₀ + x) ∂μ :=
  Iff.rfl

/-- Characterization of `IsIntNonnegHarmonic` via `ℝ≥0∞`-valued Lebesgue integrals. -/
theorem isIntNonnegHarmonic_iff_lintegral (μ : Measure ℤ) (f : ℤ → ℝ) :
    IsIntNonnegHarmonic μ f ↔
      (∀ x, 0 ≤ f x) ∧
        ∀ x₀, ∫⁻ x, ENNReal.ofReal (f (x₀ + x)) ∂μ = ENNReal.ofReal (f x₀) := by
  refine ⟨fun ⟨hnn, hharm⟩ ↦ ⟨hnn, fun x₀ ↦ ?_⟩, fun ⟨hnn, hlint⟩ ↦ ⟨hnn, fun x₀ ↦ ?_⟩⟩
  · obtain ⟨hint, heq⟩ := hharm x₀
    rw [heq, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ hnn (x₀ + x))]
  · have hfin : ∫⁻ x, ‖f (x₀ + x)‖ₑ ∂μ < ⊤ := by
      have hen : (fun x ↦ ‖f (x₀ + x)‖ₑ) = fun x ↦ ENNReal.ofReal (f (x₀ + x)) := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn (x₀ + x))]
      rw [hen, hlint x₀]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨Measurable.of_discrete.aestronglyMeasurable, hfin⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ hnn (x₀ + x))
      Measurable.of_discrete.aestronglyMeasurable, hlint x₀, ENNReal.toReal_ofReal (hnn x₀)]

/-- Set `E_μ ⊆ ℝ` of parameters `s` whose positive character `intPositiveChar s` is
`μ`-integrable. -/
def intExpMomentSet (μ : Measure ℤ) : Set ℝ :=
  {s | Integrable (fun x ↦ intPositiveChar s x) μ}

/-- Definitional expansion of `intExpMomentSet`. -/
theorem intExpMomentSet_def (μ : Measure ℤ) :
    intExpMomentSet μ = {s | Integrable (fun x ↦ intPositiveChar s x) μ} := (rfl)

/-- Membership criterion for `intExpMomentSet`. -/
@[simp, grind =]
theorem mem_intExpMomentSet_iff (μ : Measure ℤ) (s : ℝ) :
    s ∈ intExpMomentSet μ ↔ Integrable (fun x ↦ intPositiveChar s x) μ :=
  Iff.rfl

/-- Extended-nonnegative integral criterion for membership in `intExpMomentSet`. -/
theorem mem_intExpMomentSet_iff_lintegral (μ : Measure ℤ) (s : ℝ) :
    s ∈ intExpMomentSet μ ↔ ∫⁻ x, ENNReal.ofReal (intPositiveChar s x) ∂μ < ⊤ := by
  have hen : (fun x ↦ ‖intPositiveChar s x‖ₑ) = fun x ↦ ENNReal.ofReal (intPositiveChar s x) := by
    ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (intPositiveChar_nonneg s x)]
  rw [mem_intExpMomentSet_iff, Integrable, HasFiniteIntegral, hen]
  exact and_iff_right Measurable.of_discrete.aestronglyMeasurable

/-- Set `E_μ^1 ⊆ ℝ` of parameters `s` whose positive character `intPositiveChar s` is
`μ`-integrable with integral equal to `1`. -/
def intExpHarmonicSet (μ : Measure ℤ) : Set ℝ :=
  {s | Integrable (fun x ↦ intPositiveChar s x) μ ∧ ∫ x, intPositiveChar s x ∂μ = 1}

/-- Definitional expansion of `intExpHarmonicSet`. -/
theorem intExpHarmonicSet_def (μ : Measure ℤ) :
    intExpHarmonicSet μ =
      {s | Integrable (fun x ↦ intPositiveChar s x) μ ∧ ∫ x, intPositiveChar s x ∂μ = 1} :=
  (rfl)

/-- Membership criterion for `intExpHarmonicSet`. -/
@[simp, grind =]
theorem mem_intExpHarmonicSet_iff (μ : Measure ℤ) (s : ℝ) :
    s ∈ intExpHarmonicSet μ ↔
      Integrable (fun x ↦ intPositiveChar s x) μ ∧ ∫ x, intPositiveChar s x ∂μ = 1 :=
  Iff.rfl

/-- Extended-nonnegative integral criterion for membership in `intExpHarmonicSet`. -/
theorem mem_intExpHarmonicSet_iff_lintegral (μ : Measure ℤ) (s : ℝ) :
    s ∈ intExpHarmonicSet μ ↔ ∫⁻ x, ENNReal.ofReal (intPositiveChar s x) ∂μ = 1 := by
  constructor
  · rintro ⟨hint, heq⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (intPositiveChar_nonneg s)), heq, ENNReal.ofReal_one]
  · intro hlint
    refine ⟨(mem_intExpMomentSet_iff_lintegral μ s).mpr (by rw [hlint]; exact ENNReal.one_lt_top),
      ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (intPositiveChar_nonneg s))
      Measurable.of_discrete.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-- `intExpHarmonicSet μ` is a subset of `intExpMomentSet μ`. -/
theorem intExpHarmonicSet_subset_intExpMomentSet (μ : Measure ℤ) :
    intExpHarmonicSet μ ⊆ intExpMomentSet μ :=
  fun _ hs ↦ hs.1

/-- For `Measure.dirac 0` on `ℤ`, every `s : ℝ` belongs to `intExpHarmonicSet (Measure.dirac 0)`. -/
theorem intExpHarmonicSet_dirac_zero : intExpHarmonicSet (Measure.dirac (0 : ℤ)) = Set.univ := by
  ext s
  simp only [mem_intExpHarmonicSet_iff, Set.mem_univ, iff_true]
  exact ⟨integrable_dirac (by simp), by rw [integral_dirac]; simp⟩

/-- A 1D positive character `intPositiveChar s` is `μ`-harmonic iff `s ∈ intExpHarmonicSet μ`. -/
@[simp, grind =]
theorem isIntNonnegHarmonic_intPositiveChar_iff (μ : Measure ℤ) (s : ℝ) :
    IsIntNonnegHarmonic μ (intPositiveChar s) ↔ s ∈ intExpHarmonicSet μ := by
  constructor
  · intro h
    obtain ⟨hint, heq⟩ := h.2 0
    exact ⟨by simpa using hint, by simpa using heq.symm⟩
  · rintro ⟨hint, heq⟩
    refine ⟨intPositiveChar_nonneg s, fun x₀ ↦ ?_⟩
    have hm : (fun x ↦ intPositiveChar s (x₀ + x)) =
        fun x ↦ intPositiveChar s x₀ * intPositiveChar s x := by
      ext x; exact intPositiveChar_add s x₀ x
    exact ⟨hm ▸ hint.const_mul _, by rw [hm, integral_const_mul, heq, mul_one]⟩

/-- Equivalence bridge identifying `IsIntNonnegHarmonic μ f` with `IsLatticeNonnegHarmonic` on
`Fin 1 → ℤ` via `MeasurableEquiv.funUnique (Fin 1) ℤ`. -/
theorem isIntNonnegHarmonic_iff_isLatticeNonnegHarmonic (μ : Measure ℤ) (f : ℤ → ℝ) :
    IsIntNonnegHarmonic μ f ↔
      IsLatticeNonnegHarmonic (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ).symm)
        (f ∘ Equiv.funUnique (Fin 1) ℤ) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  have he_symm : ∀ y : ℤ, eℤ (eℤ.symm y) = y := eℤ.apply_symm_apply
  have hcomp_add : ∀ (x₀ : Fin 1 → ℤ) (y : ℤ),
      ((f ∘ Equiv.funUnique (Fin 1) ℤ) (x₀ + eℤ.symm y)) = f (eℤ x₀ + y) := fun _ _ ↦ rfl
  constructor
  · rintro ⟨hnn, hharm⟩
    refine ⟨fun x ↦ hnn (eℤ x), fun x₀ ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hharm (eℤ x₀)
    have hcomp : (fun y ↦ (f ∘ Equiv.funUnique (Fin 1) ℤ) (x₀ + eℤ.symm y)) =
        fun y ↦ f (eℤ x₀ + y) := funext (hcomp_add x₀)
    have hint' : Integrable (fun x ↦ (f ∘ Equiv.funUnique (Fin 1) ℤ) (x₀ + x)) (μ.map eℤ.symm) := by
      rw [eℤ.symm.measurableEmbedding.integrable_map_iff]
      change Integrable (fun y ↦ (f ∘ Equiv.funUnique (Fin 1) ℤ) (x₀ + eℤ.symm y)) μ
      rw [hcomp]
      exact hint
    refine ⟨hint', ?_⟩
    rw [eℤ.symm.measurableEmbedding.integral_map]
    change f (eℤ x₀) = ∫ x, (f ∘ Equiv.funUnique (Fin 1) ℤ) (x₀ + eℤ.symm x) ∂μ
    rw [hcomp]
    exact heq
  · rintro ⟨hnn, hharm⟩
    refine ⟨fun y ↦ (he_symm y) ▸ hnn (eℤ.symm y), fun y₀ ↦ ?_⟩
    obtain ⟨hint, heq⟩ := hharm (eℤ.symm y₀)
    have hcomp : (fun y ↦ (f ∘ Equiv.funUnique (Fin 1) ℤ) (eℤ.symm y₀ + eℤ.symm y)) =
        fun y ↦ f (y₀ + y) := by
      ext y; exact hcomp_add (eℤ.symm y₀) y
    have hint' : Integrable (fun y ↦ f (y₀ + y)) μ := by
      rw [← hcomp]; exact eℤ.symm.measurableEmbedding.integrable_map_iff.mp hint
    refine ⟨hint', ?_⟩
    rw [← hcomp]
    have heq' : (f ∘ Equiv.funUnique (Fin 1) ℤ) (eℤ.symm y₀) = f y₀ := congrArg f (he_symm y₀)
    rw [← heq', heq, eℤ.symm.measurableEmbedding.integral_map]

/-- Equivalence bridge identifying `IsLatticeNonnegHarmonic μ f` on `Fin 1 → ℤ` with
`IsIntNonnegHarmonic` on `ℤ` via `MeasurableEquiv.funUnique (Fin 1) ℤ`. -/
theorem isLatticeNonnegHarmonic_iff_isIntNonnegHarmonic (μ : Measure (Fin 1 → ℤ))
    (f : (Fin 1 → ℤ) → ℝ) :
    IsLatticeNonnegHarmonic μ f ↔
      IsIntNonnegHarmonic (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ))
        (f ∘ (Equiv.funUnique (Fin 1) ℤ).symm) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  have hmap : (μ.map eℤ).map eℤ.symm = μ := by
    rw [Measure.map_map eℤ.symm.measurable eℤ.measurable]
    have hid : (⇑eℤ.symm ∘ ⇑eℤ) = id := funext eℤ.symm_apply_apply
    rw [hid, Measure.map_id]
  have hf : (f ∘ (Equiv.funUnique (Fin 1) ℤ).symm) ∘ Equiv.funUnique (Fin 1) ℤ = f :=
    funext fun x ↦ congrArg f ((Equiv.funUnique (Fin 1) ℤ).symm_apply_apply x)
  rw [isIntNonnegHarmonic_iff_isLatticeNonnegHarmonic, hmap, hf]

/-- Bridge identifying `intExpMomentSet μ` with the preimage of `latticeExpMomentSet` on
`Fin 1 → ℤ`. -/
theorem intExpMomentSet_eq_preimage_latticeExpMomentSet (μ : Measure ℤ) :
    intExpMomentSet μ =
      (Equiv.funUnique (Fin 1) ℝ).symm ⁻¹'
        latticeExpMomentSet (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ).symm) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  ext s
  simp only [mem_intExpMomentSet_iff, Set.mem_preimage, mem_latticeExpMomentSet_iff]
  rw [eℤ.symm.measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def, show ⇑eℤ.symm = ⇑(Equiv.funUnique (Fin 1) ℤ).symm from rfl,
    latticePositiveChar_funUnique_symm]

/-- Bridge identifying `latticeExpMomentSet μ` on `Fin 1 → ℤ` with the preimage of
`intExpMomentSet`. -/
theorem latticeExpMomentSet_one_eq_preimage_intExpMomentSet (μ : Measure (Fin 1 → ℤ)) :
    latticeExpMomentSet μ =
      Equiv.funUnique (Fin 1) ℝ ⁻¹'
        intExpMomentSet (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ)) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  ext s
  simp only [mem_latticeExpMomentSet_iff, Set.mem_preimage, mem_intExpMomentSet_iff]
  rw [eℤ.measurableEmbedding.integrable_map_iff]
  simp only [Function.comp_def, show ⇑eℤ = ⇑(Equiv.funUnique (Fin 1) ℤ) from rfl,
    intPositiveChar_funUnique]

/-- Bridge identifying `intExpHarmonicSet μ` with the preimage of `latticeExpHarmonicSet` on
`Fin 1 → ℤ`. -/
theorem intExpHarmonicSet_eq_preimage_latticeExpHarmonicSet (μ : Measure ℤ) :
    intExpHarmonicSet μ =
      (Equiv.funUnique (Fin 1) ℝ).symm ⁻¹'
        latticeExpHarmonicSet (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ).symm) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  ext s
  simp only [mem_intExpHarmonicSet_iff, Set.mem_preimage, mem_latticeExpHarmonicSet_iff]
  rw [eℤ.symm.measurableEmbedding.integrable_map_iff, eℤ.symm.measurableEmbedding.integral_map]
  simp only [Function.comp_def, show ⇑eℤ.symm = ⇑(Equiv.funUnique (Fin 1) ℤ).symm from rfl,
    latticePositiveChar_funUnique_symm]

/-- Bridge identifying `latticeExpHarmonicSet μ` on `Fin 1 → ℤ` with the preimage of
`intExpHarmonicSet`. -/
theorem latticeExpHarmonicSet_one_eq_preimage_intExpHarmonicSet (μ : Measure (Fin 1 → ℤ)) :
    latticeExpHarmonicSet μ =
      Equiv.funUnique (Fin 1) ℝ ⁻¹'
        intExpHarmonicSet (μ.map (MeasurableEquiv.funUnique (Fin 1) ℤ)) := by
  let eℤ := MeasurableEquiv.funUnique (Fin 1) ℤ
  ext s
  simp only [mem_latticeExpHarmonicSet_iff, Set.mem_preimage, mem_intExpHarmonicSet_iff]
  rw [eℤ.measurableEmbedding.integrable_map_iff, eℤ.measurableEmbedding.integral_map]
  simp only [Function.comp_def, show ⇑eℤ = ⇑(Equiv.funUnique (Fin 1) ℤ) from rfl,
    intPositiveChar_funUnique]

/-- Borel measurability of `intExpMomentSet μ`. -/
theorem measurableSet_intExpMomentSet (μ : Measure ℤ) : MeasurableSet (intExpMomentSet μ) := by
  rw [intExpMomentSet_eq_preimage_latticeExpMomentSet]
  exact (measurableSet_latticeExpMomentSet _).preimage
    (continuous_pi fun _ ↦ continuous_id).measurable

/-- Borel measurability of `intExpHarmonicSet μ`. -/
theorem measurableSet_intExpHarmonicSet (μ : Measure ℤ) : MeasurableSet (intExpHarmonicSet μ) := by
  rw [intExpHarmonicSet_eq_preimage_latticeExpHarmonicSet]
  exact (measurableSet_latticeExpHarmonicSet _).preimage
    (continuous_pi fun _ ↦ continuous_id).measurable

end HarmonicSets

end ProbabilityTheory
