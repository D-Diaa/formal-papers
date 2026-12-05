module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Random-Environment Super-Brownian Motion Martingale Problem

This module defines the analytic building blocks, test-function martingale functionals,
martingale-problem and Perkins–Walsh calculus predicates, finite-dimensional law equivalence,
and (under standard Lean axioms) moment identities for random-environment super-Brownian motion on
$\mathbb{R}^d$.

## Main declarations

* **Analytic blocks**: `measurePairing`, `heatSemigroupApply`, `IsBoundedC2`,
  `IsSpaceTimeBoundedC12`, `IsEnvironmentCovariance`.
* **Process functionals**: `superprocessTestMartingale`, `superprocessQuadVar`,
  `superprocessTimeTestMartingale`, `superprocessTimeQuadVar`, `walshGreenQuadVar`,
  `bilinearItoIntegrand`.
* **Predicates & laws**: `IsSuperprocessMartingaleSolution`, `SatisfiesTimeDependentMP`,
  `HasWalshGreenRepresentation`, `SatisfiesBilinearItoProduct`, `HasSameFiniteDimLaws`.
* **Under standard Lean axioms, moment identities**:
  `integral_measurePairing_eq_of_hasSameFiniteDimLaws`,
  `IsSuperprocessMartingaleSolution.integral_measurePairing_eq_of_isBoundedC2`,
  `IsSuperprocessMartingaleSolution.integral_totalMass_eq`,
  `HasWalshGreenRepresentation.integral_measurePairing`,
  `HasWalshGreenRepresentation.integral_measurePairing_heatSemigroup_sq`,
  `SatisfiesBilinearItoProduct.diagonal`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Canonical Analytic Building Blocks (under standard Lean axioms) -/

section MeasurePairing

variable {α : Type*} [MeasurableSpace α]

/-- Integral pairing $\langle f, \nu \rangle = \int f(x)\,\nu(\mathrm{d}x)$. -/
noncomputable def measurePairing (f : α → ℝ) (ν : Measure α) : ℝ := ∫ x, f x ∂ν

/-- Definitional equation for `ProbabilityTheory.measurePairing`. -/
lemma measurePairing_def :
    (measurePairing : (α → ℝ) → Measure α → ℝ) = fun f ν ↦ ∫ x, f x ∂ν := rfl

/-- Evaluation equation for `ProbabilityTheory.measurePairing`. -/
lemma measurePairing_apply (f : α → ℝ) (ν : Measure α) : measurePairing f ν = ∫ x, f x ∂ν := rfl

/-- Pairing any function against the zero measure vanishes. -/
@[simp, grind =] lemma measurePairing_zero_measure (f : α → ℝ) :
    measurePairing f (0 : Measure α) = 0 := by simp [measurePairing_apply]

/-- Pairing the zero function against any measure vanishes. -/
@[simp, grind =] lemma measurePairing_zero_fun (ν : Measure α) :
    measurePairing (0 : α → ℝ) ν = 0 := by simp [measurePairing_apply]

/-- Pairing the constant function $1$ against a measure yields its real total mass. -/
@[simp, grind =] lemma measurePairing_const_one (ν : Measure α) :
    measurePairing (fun _ ↦ (1 : ℝ)) ν = ν.real Set.univ := by simp [measurePairing_apply]

/-- Pairing a function against a Dirac measure evaluates the function at the atom. -/
@[simp, grind =] lemma measurePairing_dirac [MeasurableSingletonClass α] (f : α → ℝ) (x : α) :
    measurePairing f (Measure.dirac x) = f x := by simp [measurePairing_apply]

end MeasurePairing

section AnalyticBlocks

variable {d : ℕ}

/-- Euclidean heat semigroup $(P_t f)(x) = \int K_t(x - y) f(y)\,\mathrm{d}y$ for $t > 0$. -/
noncomputable def heatSemigroupApply (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (t : ℝ) (x - y) * f y else f x

/-- Definitional equation for `ProbabilityTheory.heatSemigroupApply`. -/
lemma heatSemigroupApply_def (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    heatSemigroupApply t f = fun x ↦ if 0 < t then
      ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (t : ℝ) (x - y) * f y else f x := rfl

/-- Explicit convolution formula for `ProbabilityTheory.heatSemigroupApply` at positive times. -/
lemma heatSemigroupApply_of_pos {t : ℝ≥0} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t f x =
      ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel (t : ℝ) (x - y) * f y := ite_eq_left ht

/-- At time $t = 0$, the heat semigroup is the identity operator. -/
@[simp, grind =] lemma heatSemigroupApply_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatSemigroupApply 0 f x = f x := by simp [heatSemigroupApply]

/-- The heat semigroup preserves the zero function. -/
@[simp, grind =] lemma heatSemigroupApply_zero_fun (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  by_cases ht : 0 < t <;> simp [heatSemigroupApply, ht]

/-- The heat semigroup fixes every constant function on $\mathbb{R}^d$. -/
@[simp] theorem heatSemigroupApply_const (t : ℝ≥0) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    heatSemigroupApply t (fun _ ↦ c) x = c := by
  by_cases ht : 0 < t
  · rw [heatSemigroupApply_of_pos ht, integral_mul_const,
      MeasureTheory.integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel (t : ℝ) y) volume x,
      TauCeti.integral_heatKernel (NNReal.coe_pos.mpr ht), one_mul]
  · simp [heatSemigroupApply, ht]

/-- Class $C^2_b(\mathbb{R}^d)$ with uniformly bounded value, Fréchet gradient, and $\Delta f$. -/
def IsBoundedC2 (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧ (∃ C, ∀ x, |Δ f x| ≤ C)

/-- Definitional unfolding of `ProbabilityTheory.IsBoundedC2`. -/
@[grind =] lemma isBoundedC2_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsBoundedC2 f ↔ ContDiff ℝ 2 f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ (∃ C, ∀ x, ‖fderiv ℝ f x‖ ≤ C) ∧
      (∃ C, ∀ x, |Δ f x| ≤ C) := Iff.rfl

/-- Every constant function on $\mathbb{R}^d$ belongs to $C^2_b(\mathbb{R}^d)$. -/
theorem isBoundedC2_const (c : ℝ) : IsBoundedC2 (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  ⟨contDiff_const, ⟨|c|, fun _ ↦ le_rfl⟩, ⟨0, fun _ ↦ by simp⟩, ⟨0, fun _ ↦ by simp⟩⟩

/-- The zero function on $\mathbb{R}^d$ belongs to $C^2_b(\mathbb{R}^d)$. -/
theorem isBoundedC2_zero (d : ℕ) : IsBoundedC2 (0 : EuclideanSpace ℝ (Fin d) → ℝ) :=
  isBoundedC2_const 0

/-- The constant function $1$ on $\mathbb{R}^d$ belongs to $C^2_b(\mathbb{R}^d)$. -/
theorem isBoundedC2_one (d : ℕ) : IsBoundedC2 (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) :=
  isBoundedC2_const 1

/-- Every function in $C^2_b(\mathbb{R}^d)$ is continuous. -/
theorem IsBoundedC2.continuous {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    Continuous f := hf.1.continuous

/-- Every function in $C^2_b(\mathbb{R}^d)$ is Borel measurable. -/
theorem IsBoundedC2.measurable {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsBoundedC2 f) :
    Measurable f := hf.continuous.measurable

/-- Non-tautology witness: $x \mapsto \|x\|^2$ on $\mathbb{R}^1$ is not in $C^2_b(\mathbb{R}^1)$. -/
theorem not_isBoundedC2_norm_sq : ¬ IsBoundedC2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2) := by
  intro hf; rcases hf.2.1 with ⟨C, hC⟩
  let M : ℝ := max C 0 + 1; have hM : 0 < M := by positivity
  have h := hC (M • PiLp.single 2 (0 : Fin 1) (1 : ℝ)); dsimp only at h
  rw [norm_smul, Real.norm_of_nonneg hM.le, PiLp.norm_single, norm_one, mul_one,
    abs_of_nonneg (sq_nonneg M)] at h
  nlinarith [le_max_left C 0, le_max_right C 0]

/-- Parabolic class $C^{1,2}_b(\mathbb{R} \times \mathbb{R}^d)$ with bounded $\phi, \partial_t \phi,
\nabla \phi, \Delta \phi$. -/
def IsSpaceTimeBoundedC12 (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry φ) ∧ (∃ C, ∀ t x, |φ t x| ≤ C) ∧
    (∃ C, ∀ t x, |deriv (fun r ↦ φ r x) t| ≤ C) ∧
    (∃ C, ∀ t x, ‖fderiv ℝ (φ t) x‖ ≤ C) ∧ (∃ C, ∀ t x, |Δ (φ t) x| ≤ C)

/-- Definitional unfolding of `ProbabilityTheory.IsSpaceTimeBoundedC12`. -/
@[grind =] lemma isSpaceTimeBoundedC12_iff {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSpaceTimeBoundedC12 φ ↔ ContDiff ℝ 2 (Function.uncurry φ) ∧ (∃ C, ∀ t x, |φ t x| ≤ C) ∧
      (∃ C, ∀ t x, |deriv (fun r ↦ φ r x) t| ≤ C) ∧
      (∃ C, ∀ t x, ‖fderiv ℝ (φ t) x‖ ≤ C) ∧ (∃ C, ∀ t x, |Δ (φ t) x| ≤ C) := Iff.rfl

/-- Every constant space-time function belongs to `ProbabilityTheory.IsSpaceTimeBoundedC12`. -/
theorem isSpaceTimeBoundedC12_const (c : ℝ) :
    IsSpaceTimeBoundedC12 (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin d)) ↦ c) :=
  ⟨contDiff_const, ⟨|c|, fun _ _ ↦ le_rfl⟩, ⟨0, fun _ _ ↦ by simp⟩,
    ⟨0, fun _ _ ↦ by simp⟩, ⟨0, fun _ _ ↦ by simp⟩⟩

/-- Any time-independent $f \in C^2_b(\mathbb{R}^d)$ belongs to `IsSpaceTimeBoundedC12`. -/
theorem isSpaceTimeBoundedC12_of_isBoundedC2 {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsBoundedC2 f) :
    IsSpaceTimeBoundedC12 (fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ f x) :=
  ⟨hf.1.comp contDiff_snd, let ⟨C, hC⟩ := hf.2.1; ⟨C, fun _ x ↦ hC x⟩, ⟨0, fun _ _ ↦ by simp⟩,
    let ⟨C, hC⟩ := hf.2.2.1; ⟨C, fun _ x ↦ hC x⟩, let ⟨C, hC⟩ := hf.2.2.2; ⟨C, fun _ x ↦ hC x⟩⟩

/-- Non-tautology witness: $(t, x) \mapsto t$ is unbounded and fails `IsSpaceTimeBoundedC12`. -/
theorem not_isSpaceTimeBoundedC12_time_id (d : ℕ) :
    ¬ IsSpaceTimeBoundedC12 (fun (t : ℝ) (_ : EuclideanSpace ℝ (Fin d)) ↦ t) := by
  intro h; rcases h.2.1 with ⟨C, hC⟩
  have h1 := hC (max C 0 + 1) 0; rw [abs_of_pos (by positivity)] at h1; linarith [le_max_left C 0]

/-- Admissible random-environment covariance kernel $g$: continuous, bounded, symmetric, PSD. -/
def IsEnvironmentCovariance
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous g ∧ (∃ C, ∀ p, |g p| ≤ C) ∧ (∀ x y, g (x, y) = g (y, x)) ∧
    ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * g (x i, x j)

/-- Definitional unfolding of `ProbabilityTheory.IsEnvironmentCovariance`. -/
@[grind =] lemma isEnvironmentCovariance_iff
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsEnvironmentCovariance g ↔ Continuous g ∧ (∃ C, ∀ p, |g p| ≤ C) ∧
      (∀ x y, g (x, y) = g (y, x)) ∧
      ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * g (x i, x j) := Iff.rfl

/-- Every nonnegative constant kernel $g \equiv c \ge 0$ is an admissible covariance kernel. -/
theorem isEnvironmentCovariance_const {c : ℝ} (hc : 0 ≤ c) :
    IsEnvironmentCovariance (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ c) := by
  refine ⟨continuous_const, ⟨|c|, fun _ ↦ le_rfl⟩, fun _ _ ↦ rfl, fun n _ a ↦ ?_⟩
  have hsq : ∑ i : Fin n, ∑ j : Fin n, a i * a j * c = c * (∑ i : Fin n, a i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]; exact mul_nonneg hc (sq_nonneg _)

/-- The zero covariance kernel $g \equiv 0$ (classical Dawson–Watanabe branching) is admissible. -/
theorem isEnvironmentCovariance_zero (d : ℕ) :
    IsEnvironmentCovariance (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) :=
  isEnvironmentCovariance_const le_rfl

/-- Sharpness counterexample: $g \equiv -1$ fails positive semidefiniteness. -/
theorem not_isEnvironmentCovariance_const_neg_one (d : ℕ) :
    ¬ IsEnvironmentCovariance
      (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (-1 : ℝ)) := by
  intro hg; have hpsd := hg.2.2.2 1 (fun _ ↦ 0) (fun _ ↦ 1); norm_num at hpsd

end AnalyticBlocks

/-! ### 2. Martingale Problem and Walsh–Perkins Calculus Predicates (under standard Lean axioms)
-/

section ProcessFunctionals

variable {d : ℕ} {Ω : Type*}
  (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
  (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
  (f : EuclideanSpace ℝ (Fin d) → ℝ) (φ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Test-function martingale $M^f_t(\omega)$ associated with the martingale problem (MP). -/
noncomputable def superprocessTestMartingale (t : ℝ≥0) (ω : Ω) : ℝ :=
  measurePairing f (X t ω) - measurePairing f (X 0 ω) -
    ∫ s in Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (X s ω) ∂nnvolume

/-- Definitional equation for `ProbabilityTheory.superprocessTestMartingale`. -/
lemma superprocessTestMartingale_def (t : ℝ≥0) (ω : Ω) :
    superprocessTestMartingale X f t ω = measurePairing f (X t ω) - measurePairing f (X 0 ω) -
      ∫ s in Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (X s ω) ∂nnvolume := rfl

/-- At time $t = 0$, the test-function martingale vanishes identically. -/
@[simp, grind =] lemma superprocessTestMartingale_zero (ω : Ω) :
    superprocessTestMartingale X f 0 ω = 0 := by simp [superprocessTestMartingale_def]

/-- Predictable quadratic variation functional $\langle M^f \rangle_t(\omega)$ for (MP). -/
noncomputable def superprocessQuadVar (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc (0 : ℝ≥0) t, (measurePairing (fun x ↦ (f x) ^ 2) (X s ω) +
    ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume

/-- Definitional equation for `ProbabilityTheory.superprocessQuadVar`. -/
lemma superprocessQuadVar_def (t : ℝ≥0) (ω : Ω) :
    superprocessQuadVar g X f t ω = ∫ s in Ioc (0 : ℝ≥0) t,
      (measurePairing (fun x ↦ (f x) ^ 2) (X s ω) +
        ∫ x, (∫ y, g (x, y) * f x * f y ∂(X s ω)) ∂(X s ω)) ∂nnvolume := rfl

/-- At time $t = 0$, the predictable quadratic variation vanishes identically. -/
@[simp, grind =] lemma superprocessQuadVar_zero (ω : Ω) :
    superprocessQuadVar g X f 0 ω = 0 := by simp [superprocessQuadVar_def]

/-- Time-dependent test-function martingale functional $M^\phi_t(\omega)$. -/
noncomputable def superprocessTimeTestMartingale (t : ℝ≥0) (ω : Ω) : ℝ :=
  measurePairing (φ (t : ℝ)) (X t ω) - measurePairing (φ 0) (X 0 ω) -
    ∫ s in Ioc (0 : ℝ≥0) t,
      measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω) ∂nnvolume

/-- Definitional equation for `ProbabilityTheory.superprocessTimeTestMartingale`. -/
lemma superprocessTimeTestMartingale_def (t : ℝ≥0) (ω : Ω) :
    superprocessTimeTestMartingale X φ t ω = measurePairing (φ (t : ℝ)) (X t ω) -
      measurePairing (φ 0) (X 0 ω) - ∫ s in Ioc (0 : ℝ≥0) t,
        measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x)
          (X s ω) ∂nnvolume := rfl

/-- At time $t = 0$, the time-dependent test-function martingale vanishes identically. -/
@[simp, grind =] lemma superprocessTimeTestMartingale_zero (ω : Ω) :
    superprocessTimeTestMartingale X φ 0 ω = 0 := by simp [superprocessTimeTestMartingale_def]

/-- Predictable quadratic variation of `ProbabilityTheory.superprocessTimeTestMartingale`. -/
noncomputable def superprocessTimeQuadVar (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc (0 : ℝ≥0) t, (measurePairing (fun x ↦ (φ (s : ℝ) x) ^ 2) (X s ω) +
    ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume

/-- Definitional equation for `ProbabilityTheory.superprocessTimeQuadVar`. -/
lemma superprocessTimeQuadVar_def (t : ℝ≥0) (ω : Ω) :
    superprocessTimeQuadVar g X φ t ω = ∫ s in Ioc (0 : ℝ≥0) t,
      (measurePairing (fun x ↦ (φ (s : ℝ) x) ^ 2) (X s ω) +
        ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume := rfl

/-- At time $t = 0$, the time-dependent quadratic variation vanishes identically. -/
@[simp, grind =] lemma superprocessTimeQuadVar_zero (ω : Ω) :
    superprocessTimeQuadVar g X φ 0 ω = 0 := by simp [superprocessTimeQuadVar_def]

/-- Predictable quadratic variation up to $\min(s, t)$ of the Walsh Green stochastic integral. -/
noncomputable def walshGreenQuadVar (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in Ioc (0 : ℝ≥0) (min s t),
    (measurePairing (fun x ↦ (heatSemigroupApply (t - r) f x) ^ 2) (X r ω) +
      ∫ x, (∫ y, g (x, y) * heatSemigroupApply (t - r) f x *
        heatSemigroupApply (t - r) f y ∂(X r ω)) ∂(X r ω)) ∂nnvolume

/-- Definitional equation for `ProbabilityTheory.walshGreenQuadVar`. -/
lemma walshGreenQuadVar_def (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ≥0) (ω : Ω) :
    walshGreenQuadVar g X t f s ω = ∫ r in Ioc (0 : ℝ≥0) (min s t),
      (measurePairing (fun x ↦ (heatSemigroupApply (t - r) f x) ^ 2) (X r ω) +
        ∫ x, (∫ y, g (x, y) * heatSemigroupApply (t - r) f x *
          heatSemigroupApply (t - r) f y ∂(X r ω)) ∂(X r ω)) ∂nnvolume := rfl

/-- At running time $s = 0$, the Walsh Green-kernel quadratic variation vanishes identically. -/
@[simp, grind =] lemma walshGreenQuadVar_zero (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : Ω) : walshGreenQuadVar g X t f 0 ω = 0 := by simp [walshGreenQuadVar_def]

/-- Drift-plus-covariation integrand in the bilinear semimartingale Itô product formula. -/
noncomputable def bilinearItoIntegrand (s : ℝ≥0) (ω : Ω) : ℝ :=
  measurePairing (φ (s : ℝ)) (X s ω) *
      measurePairing (fun x ↦ deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) (X s ω) +
    measurePairing (ψ (s : ℝ)) (X s ω) *
      measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω) +
    measurePairing (fun x ↦ φ (s : ℝ) x * ψ (s : ℝ) x) (X s ω) +
    ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω)

/-- Definitional equation for `ProbabilityTheory.bilinearItoIntegrand`. -/
lemma bilinearItoIntegrand_def (s : ℝ≥0) (ω : Ω) :
    bilinearItoIntegrand g X φ ψ s ω = measurePairing (φ (s : ℝ)) (X s ω) *
        measurePairing (fun x ↦ deriv (fun r ↦ ψ r x) (s : ℝ) + Δ (ψ (s : ℝ)) x) (X s ω) +
      measurePairing (ψ (s : ℝ)) (X s ω) *
        measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω) +
      measurePairing (fun x ↦ φ (s : ℝ) x * ψ (s : ℝ) x) (X s ω) +
      ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * ψ (s : ℝ) y ∂(X s ω)) ∂(X s ω) := rfl

end ProcessFunctionals

section MartingaleProblemPredicates

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Random-environment super-Brownian motion martingale problem (MP) predicate. -/
def IsSuperprocessMartingaleSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure P ∧ IsFiniteMeasure μ ∧ (∀ t ω, IsFiniteMeasure (X t ω)) ∧
    (∀ᵐ ω ∂P, X 0 ω = μ) ∧
    (∀ f, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Adapted ℱ (fun t ω ↦ measurePairing f (X t ω)) ∧
      ∀ t : ℝ≥0, MemLp (fun ω ↦ measurePairing f (X t ω)) 2 P) ∧
    (∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
      ∀ ω, Continuous (fun t : ℝ≥0 ↦ measurePairing f (X t ω))) ∧
    ∀ f, IsBoundedC2 f → Martingale (superprocessTestMartingale X f) ℱ P ∧
      (∀ t : ℝ≥0, MemLp (superprocessTestMartingale X f t) 2 P ∧
        Integrable (superprocessQuadVar g X f t) P) ∧
      Martingale (fun t ω ↦ (superprocessTestMartingale X f t ω) ^ 2 -
        superprocessQuadVar g X f t ω) ℱ P

/-- Time-dependent $C^{1,2}_b$ martingale problem predicate for $X$ with covariance kernel $g$. -/
def SatisfiesTimeDependentMP (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ, IsSpaceTimeBoundedC12 φ → Martingale (superprocessTimeTestMartingale X φ) ℱ P ∧
    (∀ t : ℝ≥0, MemLp (superprocessTimeTestMartingale X φ t) 2 P ∧
      Integrable (superprocessTimeQuadVar g X φ t) P) ∧
    Martingale (fun t ω ↦ (superprocessTimeTestMartingale X φ t ω) ^ 2 -
      superprocessTimeQuadVar g X φ t ω) ℱ P

/-- Walsh Green-kernel stochastic integral representation predicate for $X$. -/
def HasWalshGreenRepresentation (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d)))
    (I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ ∀ (t : ℝ≥0) f, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
    Martingale (I t f) ℱ P ∧ (∀ᵐ ω ∂P, I t f 0 ω = 0) ∧ (∀ s : ℝ≥0, t ≤ s → I t f s = I t f t) ∧
    (∀ s : ℝ≥0, MemLp (I t f s) 2 P ∧ Integrable (walshGreenQuadVar g X t f s) P) ∧
    Martingale (fun s ω ↦ (I t f s ω) ^ 2 - walshGreenQuadVar g X t f s ω) ℱ P ∧
    ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P, measurePairing (heatSemigroupApply (t - s) f) (X s ω) =
      measurePairing (heatSemigroupApply t f) μ + I t f s ω

/-- Bilinear semimartingale Itô product expectation identity along $X$ with covariance $g$. -/
def SatisfiesBilinearItoProduct (P : Measure Ω)
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ φ ψ, IsSpaceTimeBoundedC12 φ → IsSpaceTimeBoundedC12 ψ → ∀ t : ℝ≥0,
    Integrable (fun ω ↦ measurePairing (φ (t : ℝ)) (X t ω) *
      measurePairing (ψ (t : ℝ)) (X t ω)) P ∧
    Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, bilinearItoIntegrand g X φ ψ s ω ∂nnvolume) P ∧
    ∫ ω, measurePairing (φ (t : ℝ)) (X t ω) * measurePairing (ψ (t : ℝ)) (X t ω) ∂P =
      ∫ ω, measurePairing (φ 0) (X 0 ω) * measurePairing (ψ 0) (X 0 ω) ∂P +
        ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, bilinearItoIntegrand g X φ ψ s ω ∂nnvolume) ∂P

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}

/-- Definitional unfolding of `ProbabilityTheory.IsSuperprocessMartingaleSolution`. -/
@[grind =] lemma isSuperprocessMartingaleSolution_iff :
    IsSuperprocessMartingaleSolution ℱ P μ g X ↔
      IsProbabilityMeasure P ∧ IsFiniteMeasure μ ∧ (∀ t ω, IsFiniteMeasure (X t ω)) ∧
      (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ f, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        Adapted ℱ (fun t ω ↦ measurePairing f (X t ω)) ∧
        ∀ t : ℝ≥0, MemLp (fun ω ↦ measurePairing f (X t ω)) 2 P) ∧
      (∀ f, Continuous f → (∃ C, ∀ x, |f x| ≤ C) →
        ∀ ω, Continuous (fun t : ℝ≥0 ↦ measurePairing f (X t ω))) ∧
      ∀ f, IsBoundedC2 f → Martingale (superprocessTestMartingale X f) ℱ P ∧
        (∀ t : ℝ≥0, MemLp (superprocessTestMartingale X f t) 2 P ∧
          Integrable (superprocessQuadVar g X f t) P) ∧
        Martingale (fun t ω ↦ (superprocessTestMartingale X f t ω) ^ 2 -
          superprocessQuadVar g X f t ω) ℱ P := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesTimeDependentMP`. -/
@[grind =] lemma satisfiesTimeDependentMP_iff :
    SatisfiesTimeDependentMP ℱ P g X ↔
      ∀ φ, IsSpaceTimeBoundedC12 φ → Martingale (superprocessTimeTestMartingale X φ) ℱ P ∧
        (∀ t : ℝ≥0, MemLp (superprocessTimeTestMartingale X φ t) 2 P ∧
          Integrable (superprocessTimeQuadVar g X φ t) P) ∧
        Martingale (fun t ω ↦ (superprocessTimeTestMartingale X φ t ω) ^ 2 -
          superprocessTimeQuadVar g X φ t ω) ℱ P := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.HasWalshGreenRepresentation`. -/
@[grind =] lemma hasWalshGreenRepresentation_iff :
    HasWalshGreenRepresentation ℱ P μ g X I ↔
      IsProbabilityMeasure P ∧ ∀ (t : ℝ≥0) f, Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
        Martingale (I t f) ℱ P ∧ (∀ᵐ ω ∂P, I t f 0 ω = 0) ∧
        (∀ s : ℝ≥0, t ≤ s → I t f s = I t f t) ∧
        (∀ s : ℝ≥0, MemLp (I t f s) 2 P ∧ Integrable (walshGreenQuadVar g X t f s) P) ∧
        Martingale (fun s ω ↦ (I t f s ω) ^ 2 - walshGreenQuadVar g X t f s ω) ℱ P ∧
        ∀ s : ℝ≥0, s ≤ t → ∀ᵐ ω ∂P, measurePairing (heatSemigroupApply (t - s) f) (X s ω) =
          measurePairing (heatSemigroupApply t f) μ + I t f s ω := Iff.rfl

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesBilinearItoProduct`. -/
@[grind =] lemma satisfiesBilinearItoProduct_iff :
    SatisfiesBilinearItoProduct P g X ↔
      ∀ φ ψ, IsSpaceTimeBoundedC12 φ → IsSpaceTimeBoundedC12 ψ → ∀ t : ℝ≥0,
        Integrable (fun ω ↦ measurePairing (φ (t : ℝ)) (X t ω) *
          measurePairing (ψ (t : ℝ)) (X t ω)) P ∧
        Integrable (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t,
          bilinearItoIntegrand g X φ ψ s ω ∂nnvolume) P ∧
        ∫ ω, measurePairing (φ (t : ℝ)) (X t ω) * measurePairing (ψ (t : ℝ)) (X t ω) ∂P =
          ∫ ω, measurePairing (φ 0) (X 0 ω) * measurePairing (ψ 0) (X 0 ω) ∂P +
            ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t,
              bilinearItoIntegrand g X φ ψ s ω ∂nnvolume) ∂P := Iff.rfl

end MartingaleProblemPredicates

section FiniteDimLaws

variable {d : ℕ} {Ω₁ Ω₂ Ω₃ : Type*}
  [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]

/-- Equality of finite-dimensional bounded Borel pairing laws between $X_1$ and $X_2$. -/
def HasSameFiniteDimLaws (P₁ : Measure Ω₁) (P₂ : Measure Ω₂)
    (X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d)))
    (X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℝ≥0) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ i, Measurable (f i)) → (∀ i, ∃ C, ∀ x, |f i x| ≤ C) →
    P₁.map (fun ω i ↦ measurePairing (f i) (X₁ (t i) ω)) =
      P₂.map (fun ω i ↦ measurePairing (f i) (X₂ (t i) ω))

variable {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {P₃ : Measure Ω₃}
  {X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))}
  {X₂ : ℝ≥0 → Ω₂ → Measure (EuclideanSpace ℝ (Fin d))}
  {X₃ : ℝ≥0 → Ω₃ → Measure (EuclideanSpace ℝ (Fin d))}

/-- Definitional unfolding of `ProbabilityTheory.HasSameFiniteDimLaws`. -/
@[grind =] lemma hasSameFiniteDimLaws_iff :
    HasSameFiniteDimLaws P₁ P₂ X₁ X₂ ↔
      ∀ (n : ℕ) (t : Fin n → ℝ≥0) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, Measurable (f i)) → (∀ i, ∃ C, ∀ x, |f i x| ≤ C) →
        P₁.map (fun ω i ↦ measurePairing (f i) (X₁ (t i) ω)) =
          P₂.map (fun ω i ↦ measurePairing (f i) (X₂ (t i) ω)) := Iff.rfl

/-- Reflexivity of `ProbabilityTheory.HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.refl (P₁ : Measure Ω₁)
    (X₁ : ℝ≥0 → Ω₁ → Measure (EuclideanSpace ℝ (Fin d))) : HasSameFiniteDimLaws P₁ P₁ X₁ X₁ :=
  fun _ _ _ _ _ ↦ rfl

/-- Symmetry of `ProbabilityTheory.HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.symm (h : HasSameFiniteDimLaws P₁ P₂ X₁ X₂) :
    HasSameFiniteDimLaws P₂ P₁ X₂ X₁ := fun n t f hfm hfb ↦ (h n t f hfm hfb).symm

/-- Transitivity of `ProbabilityTheory.HasSameFiniteDimLaws`. -/
theorem HasSameFiniteDimLaws.trans (h₁₂ : HasSameFiniteDimLaws P₁ P₂ X₁ X₂)
    (h₂₃ : HasSameFiniteDimLaws P₂ P₃ X₂ X₃) : HasSameFiniteDimLaws P₁ P₃ X₁ X₃ :=
  fun n t f hfm hfb ↦ (h₁₂ n t f hfm hfb).trans (h₂₃ n t f hfm hfb)

/-- Equality of finite-dimensional bounded Borel laws implies equal one-time expectations. -/
theorem integral_measurePairing_eq_of_hasSameFiniteDimLaws
    (hsame : HasSameFiniteDimLaws P₁ P₂ X₁ X₂) {t : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C)
    (h₁ : AEMeasurable (fun ω ↦ measurePairing f (X₁ t ω)) P₁)
    (h₂ : AEMeasurable (fun ω ↦ measurePairing f (X₂ t ω)) P₂) :
    ∫ ω, measurePairing f (X₁ t ω) ∂P₁ = ∫ ω, measurePairing f (X₂ t ω) ∂P₂ := by
  have hmap := hsame 1 (fun _ ↦ t) (fun _ ↦ f) (fun _ ↦ hf_meas) (fun _ ↦ hf_bdd)
  have hφ₁ : AEMeasurable (fun ω (_ : Fin 1) ↦ measurePairing f (X₁ t ω)) P₁ :=
    AEMeasurable.of_eval fun _ ↦ h₁
  have hφ₂ : AEMeasurable (fun ω (_ : Fin 1) ↦ measurePairing f (X₂ t ω)) P₂ :=
    AEMeasurable.of_eval fun _ ↦ h₂
  calc ∫ ω, measurePairing f (X₁ t ω) ∂P₁
      = ∫ v, v 0 ∂(P₁.map (fun ω (_ : Fin 1) ↦ measurePairing f (X₁ t ω))) :=
        (integral_map hφ₁ (continuous_apply (0 : Fin 1)).aestronglyMeasurable).symm
    _ = ∫ v, v 0 ∂(P₂.map (fun ω (_ : Fin 1) ↦ measurePairing f (X₂ t ω))) := by rw [hmap]
    _ = ∫ ω, measurePairing f (X₂ t ω) ∂P₂ :=
        integral_map hφ₂ (continuous_apply (0 : Fin 1)).aestronglyMeasurable

end FiniteDimLaws

/-! ### 3. standard Lean axioms Moment Identities (Unmarked) -/

section StandardAxiomsMomentIdentities

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {I : ℝ≥0 → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Every test-function martingale of a superprocess martingale-problem solution has mean zero. -/
theorem IsSuperprocessMartingaleSolution.integral_testMartingale_eq_zero
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hf : IsBoundedC2 f) (t : ℝ≥0) :
    ∫ ω, superprocessTestMartingale X f t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hX.1
  have heq := (hX.2.2.2.2.2.2 f hf).1.setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
    (@MeasurableSet.univ Ω (ℱ 0))
  rw [setIntegral_univ, setIntegral_univ] at heq
  simpa [superprocessTestMartingale_zero] using heq.symm

/-- standard Lean axioms Dynkin expectation identity for any solution of (MP). -/
theorem IsSuperprocessMartingaleSolution.integral_measurePairing_eq_of_isBoundedC2
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hf : IsBoundedC2 f) (t : ℝ≥0) :
    ∫ ω, measurePairing f (X t ω) ∂P = measurePairing f μ +
      ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (X s ω) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hX.1; have hmem := (hX.2.2.2.2.1 f hf.measurable hf.2.1).2
  have hXt : Integrable (fun ω ↦ measurePairing f (X t ω)) P := (hmem t).integrable one_le_two
  have hX0 : Integrable (fun ω ↦ measurePairing f (X 0 ω)) P := (hmem 0).integrable one_le_two
  have hsub : Integrable (fun ω ↦ measurePairing f (X t ω) - measurePairing f (X 0 ω)) P :=
    hXt.sub hX0
  have hdrift_int : Integrable
      (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (X s ω) ∂nnvolume) P := by
    have hEq : (fun ω ↦ ∫ s in Ioc (0 : ℝ≥0) t, measurePairing (Δ f) (X s ω) ∂nnvolume) =
        fun ω ↦ (measurePairing f (X t ω) - measurePairing f (X 0 ω)) -
          superprocessTestMartingale X f t ω := by ext ω; rw [superprocessTestMartingale_def]; ring
    rw [hEq]; exact hsub.sub ((hX.2.2.2.2.2.2 f hf).1.integrable t)
  have h0 := hX.integral_testMartingale_eq_zero hf t
  have hinit : ∫ ω, measurePairing f (X 0 ω) ∂P = measurePairing f μ := by
    have hae : (fun ω ↦ measurePairing f (X 0 ω)) =ᵐ[P] fun _ ↦ measurePairing f μ := by
      filter_upwards [hX.2.2.2.1] with ω hω; rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  simp_rw [superprocessTestMartingale_def] at h0
  rw [integral_sub hsub hdrift_int, integral_sub hXt hX0, hinit] at h0; linarith

/-- Under standard Lean axioms, conservation of expected total mass:
$\mathbb{E}[X_t(\mathbb{R}^d)] =
\mu(\mathbb{R}^d)$. -/
theorem IsSuperprocessMartingaleSolution.integral_totalMass_eq
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (t : ℝ≥0) :
    ∫ ω, (X t ω).real Set.univ ∂P = μ.real Set.univ := by
  simpa [measurePairing_const_one] using
    hX.integral_measurePairing_eq_of_isBoundedC2 (isBoundedC2_one d) t

/-- Every Walsh Green-kernel stochastic integral $I(t, f, s)$ has expectation zero. -/
theorem HasWalshGreenRepresentation.integral_eq_zero (hI : HasWalshGreenRepresentation ℱ P μ g X I)
    {t : ℝ≥0} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (s : ℝ≥0) :
    ∫ ω, I t f s ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hI.1; rcases hI.2 t f hf_meas hf_bdd with ⟨hM, h0, _, _, _, _⟩
  have heq := hM.setIntegral_eq (show (0 : ℝ≥0) ≤ s from bot_le) (@MeasurableSet.univ Ω (ℱ 0))
  rw [setIntegral_univ, setIntegral_univ] at heq; rw [← heq, integral_eq_zero_of_ae h0]

/-- Second-moment isometry $\mathbb{E}[I(t, f, s)^2] = \mathbb{E}[\mathrm{walshGreenQuadVar}]$. -/
theorem HasWalshGreenRepresentation.integral_sq_eq (hI : HasWalshGreenRepresentation ℱ P μ g X I)
    {t : ℝ≥0} (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) (s : ℝ≥0) :
    ∫ ω, (I t f s ω) ^ 2 ∂P = ∫ ω, walshGreenQuadVar g X t f s ω ∂P := by
  have : IsProbabilityMeasure P := hI.1
  rcases hI.2 t f hf_meas hf_bdd with ⟨_, h0, _, hint, hbr, _⟩
  have heq := hbr.setIntegral_eq (show (0 : ℝ≥0) ≤ s from bot_le) (@MeasurableSet.univ Ω (ℱ 0))
  rw [setIntegral_univ, setIntegral_univ] at heq
  have hzero : ∫ ω, ((I t f 0 ω) ^ 2 - walshGreenQuadVar g X t f 0 ω) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_; filter_upwards [h0] with ω hω; simp [hω]
  rw [hzero, integral_sub (hint s).1.integrable_sq (hint s).2] at heq; linarith

/-- First-moment heat-semigroup identity along a Walsh Green representation for $s \le t$. -/
theorem HasWalshGreenRepresentation.integral_measurePairing_heatSemigroup
    (hI : HasWalshGreenRepresentation ℱ P μ g X I) {s t : ℝ≥0} (hst : s ≤ t)
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, measurePairing (heatSemigroupApply (t - s) f) (X s ω) ∂P =
      measurePairing (heatSemigroupApply t f) μ := by
  have : IsProbabilityMeasure P := hI.1; rcases hI.2 t f hf_meas hf_bdd with ⟨hM, _, _, _, _, hvoc⟩
  rw [integral_congr_ae (hvoc s hst), integral_add (integrable_const _) (hM.integrable s),
    integral_const, probReal_univ, one_smul, hI.integral_eq_zero hf_meas hf_bdd s, add_zero]

/-- Terminal-time first-moment identity $\mathbb{E}[\langle f, X_t \rangle] =
\langle P_t f, \mu \rangle$. -/
theorem HasWalshGreenRepresentation.integral_measurePairing
    (hI : HasWalshGreenRepresentation ℱ P μ g X I) (t : ℝ≥0)
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, measurePairing f (X t ω) ∂P = measurePairing (heatSemigroupApply t f) μ := by
  have h := hI.integral_measurePairing_heatSemigroup (le_refl t) hf_meas hf_bdd
  have h0 : heatSemigroupApply (t - t) f = f := by ext x; simp
  rwa [h0] at h

/-- Second-moment heat-semigroup expansion along a Walsh Green representation for $s \le t$. -/
theorem HasWalshGreenRepresentation.integral_measurePairing_heatSemigroup_sq
    (hI : HasWalshGreenRepresentation ℱ P μ g X I) {s t : ℝ≥0} (hst : s ≤ t)
    (hf_meas : Measurable f) (hf_bdd : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ ω, (measurePairing (heatSemigroupApply (t - s) f) (X s ω)) ^ 2 ∂P =
      (measurePairing (heatSemigroupApply t f) μ) ^ 2 +
        ∫ ω, walshGreenQuadVar g X t f s ω ∂P := by
  have : IsProbabilityMeasure P := hI.1
  rcases hI.2 t f hf_meas hf_bdd with ⟨hM, _, _, hint, _, hvoc⟩
  set c : ℝ := measurePairing (heatSemigroupApply t f) μ
  have hae : (fun ω ↦ (measurePairing (heatSemigroupApply (t - s) f) (X s ω)) ^ 2) =ᵐ[P]
      fun ω ↦ (c ^ 2 + 2 * c * I t f s ω) + (I t f s ω) ^ 2 := by
    filter_upwards [hvoc s hst] with ω hω; rw [hω]; ring
  have hlin : Integrable (fun ω ↦ c ^ 2 + 2 * c * I t f s ω) P :=
    (integrable_const (c ^ 2)).add ((hM.integrable s).const_mul (2 * c))
  rw [integral_congr_ae hae, integral_add hlin (hint s).1.integrable_sq,
    integral_add (integrable_const (c ^ 2)) ((hM.integrable s).const_mul (2 * c)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    hI.integral_eq_zero hf_meas hf_bdd s, mul_zero, add_zero, hI.integral_sq_eq hf_meas hf_bdd s]

/-- Diagonal specialization ($\psi = \phi$) of the bilinear Itô product expectation identity. -/
theorem SatisfiesBilinearItoProduct.diagonal (hprod : SatisfiesBilinearItoProduct P g X)
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsSpaceTimeBoundedC12 φ) (t : ℝ≥0) :
    ∫ ω, (measurePairing (φ (t : ℝ)) (X t ω)) ^ 2 ∂P =
      ∫ ω, (measurePairing (φ 0) (X 0 ω)) ^ 2 ∂P + ∫ ω, (∫ s in Ioc (0 : ℝ≥0) t,
        (2 * (measurePairing (φ (s : ℝ)) (X s ω) *
            measurePairing (fun x ↦ deriv (fun r ↦ φ r x) (s : ℝ) + Δ (φ (s : ℝ)) x) (X s ω)) +
          measurePairing (fun x ↦ (φ (s : ℝ) x) ^ 2) (X s ω) +
          ∫ x, (∫ y, g (x, y) * φ (s : ℝ) x * φ (s : ℝ) y ∂(X s ω)) ∂(X s ω)) ∂nnvolume) ∂P := by
  have h := (hprod φ φ hφ hφ t).2.2; simp only [← sq] at h ⊢; rw [h]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_)
  rw [bilinearItoIntegrand_def]
  have hsq : measurePairing (fun x ↦ φ (s : ℝ) x * φ (s : ℝ) x) (X s ω) =
      measurePairing (fun x ↦ (φ (s : ℝ) x) ^ 2) (X s ω) := by simp only [sq]
  rw [hsq]; ring

end StandardAxiomsMomentIdentities

end ProbabilityTheory
