module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PaperLib.Probability.ParabolicSPDE.ShigaSolution
import PaperLib.Probability.ParabolicSPDE.KonnoShigaRep

/-!
# Konno–Shiga Density Martingale Representation and Shiga's Tempered 1D Parabolic SPDE

This module formalizes infinite-dimensional cylindrical martingale representation for 1D
branching-plus-environment density processes and Shiga's weak existence theorem for non-Lipschitz
1D parabolic SPDEs in tempered continuous function spaces:

1. **Test functions, tempered profiles, and environment modes**: $C_c^\infty(\mathbb{R})$
   (`IsCompactSmoothTest1D`), $C_{\mathrm{tem}}(\mathbb{R})$ (`IsTemperedContinuous`),
   $C_{\mathrm{tem}}^+(\mathbb{R})$ (`IsNonnegTemperedContinuous`), and uniformly square-summable
   spatial modes (`IsSquareSummableEnvModes`), with positive and sharpness witnesses.
2. **1D density martingale problem and filtered-extension weak SPDE**: `densityTestMartingale`,
   `densityTestCovariation`, `IsDensityMartingaleInput`, `IsFilteredExtensionWeakSPDE`, and
   (under standard Lean axioms) mean-evolution laws.
3. **Shiga's non-Lipschitz tempered 1D parabolic SPDE**: `IsShigaWeakSolution` for
   $\partial_t u = \Delta u + u^\gamma \dot{W} + u \sum_k h_k \dot{w}_k$ in any orthonormal
   Hilbert basis of $L^2(\mathbb{R})$ (e.g. `TauCeti.hermiteHilbertBasis ℝ`), and its (Lean with
   standard axioms)
   mean-evolution identity `IsShigaWeakSolution.integral_pairing_eq`.
4. **Base-case (under standard Lean axioms) witnesses and sharpness counterexamples**: zero density
   martingale input,
   unconditional product-space filtered extension at $u \equiv 0$, Hermite-basis witnesses,
   zero-initial-datum Shiga weak solutions for every $\gamma > 0$, and sharpness counterexamples.
5. **Konno–Shiga representation theorem and Shiga megatheorem**: the theorem in Lean with standard
   axioms
   `konnoShiga_density_martingale_representation` (Konno–Shiga 1988; Da Prato–Zabczyk) with its
   two corollaries under standard Lean axioms, and the canonical megatheorem
   `shiga_tempered_spde_weak_existence`
   (Shiga 1994) with four `@[megatheorem_corollary]` results.

## Main declarations

* `ProbabilityTheory.IsCompactSmoothTest1D`, `ProbabilityTheory.IsTemperedContinuous`,
  `ProbabilityTheory.IsNonnegTemperedContinuous`, `ProbabilityTheory.IsSquareSummableEnvModes`.
* `ProbabilityTheory.densityTestMartingale`, `ProbabilityTheory.densityTestCovariation`,
  `ProbabilityTheory.IsDensityMartingaleInput`, `ProbabilityTheory.IsFilteredExtensionWeakSPDE`,
  `ProbabilityTheory.IsDensityMartingaleInput.integral_pairing_eq`,
  `ProbabilityTheory.IsFilteredExtensionWeakSPDE.integral_pairing_eq`.
* `ProbabilityTheory.IsShigaWeakSolution`,
  `ProbabilityTheory.IsShigaWeakSolution.integral_pairing_eq`.
* `ProbabilityTheory.isDensityMartingaleInput_zero`,
  `ProbabilityTheory.exists_filteredExtensionWeakSPDE_zero_prod`,
  `ProbabilityTheory.exists_filteredExtensionWeakSPDE_zero_hermite`,
  `ProbabilityTheory.not_isDensityMartingaleInput_horizon_zero`,
  `ProbabilityTheory.not_isDensityMartingaleInput_zero_process_of_one_init`,
  `ProbabilityTheory.exists_isShigaWeakSolution_zero_init`,
  `ProbabilityTheory.exists_isShigaWeakSolution_zero_init_hermite_half`,
  `ProbabilityTheory.not_isShigaWeakSolution_of_neg_init`.
* `ProbabilityTheory.konnoShiga_density_martingale_representation`,
  `ProbabilityTheory.shiga_tempered_spde_weak_existence`,
  `ProbabilityTheory.konnoShiga_density_representation_hermite`,
  `ProbabilityTheory.konnoShiga_density_representation_mean_evolution`,
  `ProbabilityTheory.shiga_superBrownian_density_spde_existence`,
  `ProbabilityTheory.shiga_tempered_spde_zero_env_existence`,
  `ProbabilityTheory.shiga_tempered_spde_const_init_existence`,
  `ProbabilityTheory.shiga_tempered_spde_mean_evolution`.
-/

@[expose] public section

open MeasureTheory TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Compact smooth 1D test functions, tempered profiles, and environment modes -/

section TestAndTemperedSpaces

/-- Smooth compactly supported 1D test function predicate ($C_c^\infty(\mathbb{R})$). -/
def IsCompactSmoothTest1D (φ : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- Definitional expansion of `ProbabilityTheory.IsCompactSmoothTest1D`. -/
theorem isCompactSmoothTest1D_def (φ : ℝ → ℝ) :
    IsCompactSmoothTest1D φ = (ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ) := rfl

/-- Characterization equivalence for `ProbabilityTheory.IsCompactSmoothTest1D`. -/
@[simp, grind =] theorem isCompactSmoothTest1D_iff {φ : ℝ → ℝ} :
    IsCompactSmoothTest1D φ ↔ ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ := Iff.rfl

/-- The zero function belongs to $C_c^\infty(\mathbb{R})$. -/
theorem isCompactSmoothTest1D_zero : IsCompactSmoothTest1D (0 : ℝ → ℝ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

/-- Nontrivial witness: a smooth compactly supported bump function `φ` with `φ 0 = 1`. -/
theorem exists_isCompactSmoothTest1D_nontrivial :
    ∃ φ : ℝ → ℝ, IsCompactSmoothTest1D φ ∧ φ 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  exact ⟨b, ⟨b.contDiff, b.hasCompactSupport⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)⟩

/-- Negative witness: the nonzero constant function `fun _ ↦ 1` does not have compact support. -/
theorem not_isCompactSmoothTest1D_const_one : ¬ IsCompactSmoothTest1D (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp h.2.isBounded
  have hb := hR (subset_tsupport _ (Function.mem_support.mpr one_ne_zero : max R 0 + 1 ∈ _))
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
  linarith [le_max_left R 0]

/-- Shiga's tempered continuous space $C_{\mathrm{tem}}(\mathbb{R})$: continuous `f : ℝ → ℝ` with
$\sup_{x \in \mathbb{R}} |f(x)| e^{-\lambda |x|} < \infty$ for every `lam > 0`. -/
def IsTemperedContinuous (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∀ x : ℝ, |f x| * Real.exp (-lam * |x|) ≤ C

/-- Definitional expansion of `ProbabilityTheory.IsTemperedContinuous`. -/
theorem isTemperedContinuous_def (f : ℝ → ℝ) :
    IsTemperedContinuous f = (Continuous f ∧
      ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∀ x : ℝ, |f x| * Real.exp (-lam * |x|) ≤ C) := rfl

/-- Characterization equivalence for `ProbabilityTheory.IsTemperedContinuous`. -/
@[simp, grind =] theorem isTemperedContinuous_iff {f : ℝ → ℝ} :
    IsTemperedContinuous f ↔ Continuous f ∧
      ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, ∀ x : ℝ, |f x| * Real.exp (-lam * |x|) ≤ C := Iff.rfl

/-- Every constant function belongs to $C_{\mathrm{tem}}(\mathbb{R})$. -/
theorem isTemperedContinuous_const (c : ℝ) : IsTemperedContinuous (fun _ : ℝ ↦ c) := by
  refine ⟨continuous_const, fun lam hlam ↦ ⟨|c|, fun x ↦ ?_⟩⟩
  have hexp : Real.exp (-lam * |x|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])
  nlinarith [abs_nonneg c]

/-- The zero function belongs to $C_{\mathrm{tem}}(\mathbb{R})$. -/
theorem isTemperedContinuous_zero : IsTemperedContinuous (0 : ℝ → ℝ) :=
  isTemperedContinuous_const 0

/-- Sharpness witness: `x ↦ Real.exp (x ^ 2)` is not tempered at decay rate `lam = 1`. -/
theorem not_isTemperedContinuous_exp_sq :
    ¬ IsTemperedContinuous (fun x : ℝ ↦ Real.exp (x ^ 2)) := by
  intro hf
  obtain ⟨C, hC⟩ := hf.2 1 zero_lt_one
  let x : ℝ := max 2 (max C 0 + 1)
  have hx2 : 2 ≤ x := le_max_left _ _
  have hxC : C < x := by linarith [le_max_left C 0, le_max_right (2 : ℝ) (max C 0 + 1)]
  have hstep := hC x
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < x), ← Real.exp_add] at hstep
  have hlin : x < Real.exp x := by linarith [Real.add_one_le_exp x]
  have hmon : Real.exp x ≤ Real.exp (x ^ 2 + -1 * x) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- Nonnegative tempered continuous cone $C_{\mathrm{tem}}^+(\mathbb{R})$. -/
def IsNonnegTemperedContinuous (f : ℝ → ℝ) : Prop := IsTemperedContinuous f ∧ ∀ x : ℝ, 0 ≤ f x

/-- Definitional expansion of `ProbabilityTheory.IsNonnegTemperedContinuous`. -/
theorem isNonnegTemperedContinuous_def (f : ℝ → ℝ) :
    IsNonnegTemperedContinuous f = (IsTemperedContinuous f ∧ ∀ x : ℝ, 0 ≤ f x) := rfl

/-- Characterization equivalence for `ProbabilityTheory.IsNonnegTemperedContinuous`. -/
@[simp, grind =] theorem isNonnegTemperedContinuous_iff {f : ℝ → ℝ} :
    IsNonnegTemperedContinuous f ↔ IsTemperedContinuous f ∧ ∀ x : ℝ, 0 ≤ f x := Iff.rfl

/-- The zero function belongs to $C_{\mathrm{tem}}^+(\mathbb{R})$. -/
theorem isNonnegTemperedContinuous_zero : IsNonnegTemperedContinuous (0 : ℝ → ℝ) :=
  ⟨isTemperedContinuous_zero, fun _ ↦ le_rfl⟩

/-- Every nonnegative constant function belongs to $C_{\mathrm{tem}}^+(\mathbb{R})$. -/
theorem isNonnegTemperedContinuous_const {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegTemperedContinuous (fun _ : ℝ ↦ c) := ⟨isTemperedContinuous_const c, fun _ ↦ hc⟩

/-- Sharpness witness: `fun _ ↦ -1` fails pointwise nonnegativity. -/
theorem not_isNonnegTemperedContinuous_const_neg_one :
    ¬ IsNonnegTemperedContinuous (fun _ : ℝ ↦ (-1 : ℝ)) := fun h ↦ by linarith [h.2 0]

/-- Uniformly square-summable measurable spatial environment modes `h : ℕ → ℝ → ℝ`. -/
def IsSquareSummableEnvModes (h : ℕ → ℝ → ℝ) : Prop :=
  (∀ k : ℕ, Measurable (h k)) ∧ (∀ x : ℝ, Summable (fun k : ℕ ↦ (h k x) ^ 2)) ∧
    ∃ M : ℝ, ∀ x : ℝ, ∑' k : ℕ, (h k x) ^ 2 ≤ M

/-- Definitional expansion of `ProbabilityTheory.IsSquareSummableEnvModes`. -/
theorem isSquareSummableEnvModes_def (h : ℕ → ℝ → ℝ) :
    IsSquareSummableEnvModes h = ((∀ k : ℕ, Measurable (h k)) ∧
      (∀ x : ℝ, Summable (fun k : ℕ ↦ (h k x) ^ 2)) ∧
      ∃ M : ℝ, ∀ x : ℝ, ∑' k : ℕ, (h k x) ^ 2 ≤ M) := rfl

/-- Characterization equivalence for `ProbabilityTheory.IsSquareSummableEnvModes`. -/
@[simp, grind =] theorem isSquareSummableEnvModes_iff {h : ℕ → ℝ → ℝ} :
    IsSquareSummableEnvModes h ↔ (∀ k : ℕ, Measurable (h k)) ∧
      (∀ x : ℝ, Summable (fun k : ℕ ↦ (h k x) ^ 2)) ∧
      ∃ M : ℝ, ∀ x : ℝ, ∑' k : ℕ, (h k x) ^ 2 ≤ M := Iff.rfl

/-- The identically zero environment-mode family is uniformly square-summable. -/
theorem isSquareSummableEnvModes_zero : IsSquareSummableEnvModes (0 : ℕ → ℝ → ℝ) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ by simp, ⟨0, fun _ ↦ by simp⟩⟩

/-- A single constant mode `k = 0` with amplitude `c` is uniformly square-summable. -/
theorem isSquareSummableEnvModes_single_const (c : ℝ) :
    IsSquareSummableEnvModes (fun k _ ↦ if k = 0 then c else 0) := by
  have hsum : ∀ x : ℝ, HasSum (fun k : ℕ ↦ (if k = 0 then c else (0 : ℝ)) ^ 2) (c ^ 2) := by
    intro _
    have hfun : (fun k : ℕ ↦ (if k = 0 then c else (0 : ℝ)) ^ 2) =
        fun k : ℕ ↦ if k = 0 then c ^ 2 else 0 := by ext k; split_ifs <;> simp
    rw [hfun]; exact hasSum_ite_eq (0 : ℕ) (c ^ 2)
  exact ⟨fun k ↦ by dsimp; split_ifs <;> exact measurable_const,
    fun x ↦ (hsum x).summable, ⟨c ^ 2, fun x ↦ (hsum x).tsum_eq.le⟩⟩

/-- Sharpness witness: the constant-one mode family `h k x = 1` fails square-summability. -/
theorem not_isSquareSummableEnvModes_const_one :
    ¬ IsSquareSummableEnvModes (fun _ _ ↦ (1 : ℝ)) := by
  intro h
  have htend := (h.2.1 0).tendsto_atTop_zero
  have hconst : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ) ^ 2) Filter.atTop (nhds 1) := by simp
  exact one_ne_zero (tendsto_nhds_unique hconst htend)

end TestAndTemperedSpaces

/-! ### 1D density martingale problem and filtered-extension weak SPDE -/

section DensityMartingaleProblem

variable {Ω : Type*}

/-- The **test-function martingale functional**
$M^\phi_t(\omega) = (u_t, \phi) - (u_0, \phi) - \int_{(0, t]} (u_s, \phi'')\,ds$. -/
noncomputable def densityTestMartingale (u : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume

/-- Definitional formula for `ProbabilityTheory.densityTestMartingale`. -/
theorem densityTestMartingale_def (u : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) :
    densityTestMartingale u φ = fun t ω ↦ (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.densityTestMartingale`. -/
@[grind =] theorem densityTestMartingale_apply (u : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    densityTestMartingale u φ t ω = (∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume := rfl

/-- The density test martingale vanishes identically at time `0`. -/
@[simp] theorem densityTestMartingale_zero_time (u : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) (ω : Ω) :
    densityTestMartingale u φ 0 ω = 0 := by simp [densityTestMartingale_apply]

/-- The density test martingale vanishes identically for the zero density process `u = 0`. -/
@[simp] theorem densityTestMartingale_zero_process (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    densityTestMartingale (0 : ℝ≥0 → Ω → ℝ → ℝ) φ t ω = 0 := by simp [densityTestMartingale_apply]

/-- The **bilinear predictable quadratic covariation functional**
$\langle M^\phi, M^\psi \rangle_t(\omega) = \int_{(0, t]} \bigl(\int u_s \phi \psi +
\sum_k (\int u_s h_k \phi)(\int u_s h_k \psi)\bigr)\,ds$. -/
noncomputable def densityTestCovariation (h : ℕ → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (φ ψ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ≥0) t, ((∫ x, u s ω x * φ x * ψ x) +
    ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x)) ∂nnvolume

/-- Definitional formula for `ProbabilityTheory.densityTestCovariation`. -/
theorem densityTestCovariation_def (h : ℕ → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (φ ψ : ℝ → ℝ) :
    densityTestCovariation h u φ ψ = fun t ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      ((∫ x, u s ω x * φ x * ψ x) +
        ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x)) ∂nnvolume := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.densityTestCovariation`. -/
@[grind =]
theorem densityTestCovariation_apply (h : ℕ → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (φ ψ : ℝ → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    densityTestCovariation h u φ ψ t ω = ∫ s in Set.Ioc (0 : ℝ≥0) t,
      ((∫ x, u s ω x * φ x * ψ x) +
        ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x)) ∂nnvolume := rfl

/-- The density test covariation vanishes identically at time `0`. -/
@[simp] theorem densityTestCovariation_zero_time (h : ℕ → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (φ ψ : ℝ → ℝ) (ω : Ω) :
    densityTestCovariation h u φ ψ 0 ω = 0 := by simp [densityTestCovariation_apply]

/-- The density test covariation vanishes identically for the zero density process `u = 0`. -/
@[simp] theorem densityTestCovariation_zero_process (h : ℕ → ℝ → ℝ) (φ ψ : ℝ → ℝ) (t : ℝ≥0)
    (ω : Ω) :
    densityTestCovariation h (0 : ℝ≥0 → Ω → ℝ → ℝ) φ ψ t ω = 0 := by
  simp [densityTestCovariation_apply]

variable {mΩ : MeasurableSpace Ω}

/-- **1D Konno–Shiga density martingale-problem input predicate**: asserts that `P` is a
probability measure, `0 < T`, `h` is uniformly square-summable, `u` is nonnegative on `[0, T]`
with `u 0 =ᵐ[P] u₀`, and for all `φ, ψ ∈ C_c^\infty(ℝ)` the pairings `(u_t, φ)` are adapted and
square-integrable, spatial pairings, temporal drift/covariation densities, and covariation series
are well-defined, `M^φ` is a continuous `L²` `ℱ`-martingale on `[0, T]`, and
`M^φ M^ψ - ⟨M^φ, M^ψ⟩` is an `ℱ`-martingale on `[0, T]`. -/
def IsDensityMartingaleInput (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (u₀ : Ω → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (h : ℕ → ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < T ∧ IsSquareSummableEnvModes h ∧
    (∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x) ∧ (∀ᵐ ω ∂P, u 0 ω = u₀ ω) ∧
    ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ →
      (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
        MemLp (fun ω ↦ ∫ x, u t ω x * φ x) 2 P ∧
        ∀ᵐ ω ∂P, Integrable (fun x ↦ u t ω x * φ x) volume) ∧
      ((∀ t ≤ T, MemLp (densityTestMartingale u φ t) 2 P ∧
        Integrable (densityTestCovariation h u φ φ t) P) ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ densityTestMartingale u φ t ω) (Set.Icc 0 T)) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ∫ x, u s ω x * deriv (deriv φ) x)
          (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
      (∀ ⦃s t⦄, s ≤ t → t ≤ T →
        P[densityTestMartingale u φ t | ℱ s] =ᵐ[P] densityTestMartingale u φ s) ∧
      ∀ ψ : ℝ → ℝ, IsCompactSmoothTest1D ψ →
        (∀ t ≤ T, Integrable (densityTestCovariation h u φ ψ t) P) ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (∫ x, u s ω x * φ x * ψ x) +
          ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))
          (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
          Integrable (fun x ↦ u s ω x * φ x * ψ x) volume ∧
          (∀ k : ℕ, Integrable (fun x ↦ u s ω x * h k x * φ x) volume ∧
            Integrable (fun x ↦ u s ω x * h k x * ψ x) volume) ∧
          Summable (fun k : ℕ ↦
            (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))) ∧
        ∀ ⦃s t⦄, s ≤ t → t ≤ T →
          P[(fun ω ↦ densityTestMartingale u φ t ω * densityTestMartingale u ψ t ω -
              densityTestCovariation h u φ ψ t ω) | ℱ s] =ᵐ[P]
            fun ω ↦ densityTestMartingale u φ s ω * densityTestMartingale u ψ s ω -
              densityTestCovariation h u φ ψ s ω

/-- Characterization equivalence for `ProbabilityTheory.IsDensityMartingaleInput`. -/
@[simp, grind =]
theorem isDensityMartingaleInput_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ} {h : ℕ → ℝ → ℝ} :
    IsDensityMartingaleInput ℱ P T u₀ u h ↔
      IsProbabilityMeasure P ∧ 0 < T ∧ IsSquareSummableEnvModes h ∧
        (∀ t ≤ T, ∀ ω x, 0 ≤ u t ω x) ∧ (∀ᵐ ω ∂P, u 0 ω = u₀ ω) ∧
        ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ →
          (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
            MemLp (fun ω ↦ ∫ x, u t ω x * φ x) 2 P ∧
            ∀ᵐ ω ∂P, Integrable (fun x ↦ u t ω x * φ x) volume) ∧
          ((∀ t ≤ T, MemLp (densityTestMartingale u φ t) 2 P ∧
            Integrable (densityTestCovariation h u φ φ t) P) ∧
            (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ densityTestMartingale u φ t ω) (Set.Icc 0 T)) ∧
            (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ∫ x, u s ω x * deriv (deriv φ) x)
              (Set.Ioc (0 : ℝ≥0) T) nnvolume)) ∧
          (∀ ⦃s t⦄, s ≤ t → t ≤ T →
            P[densityTestMartingale u φ t | ℱ s] =ᵐ[P] densityTestMartingale u φ s) ∧
          ∀ ψ : ℝ → ℝ, IsCompactSmoothTest1D ψ →
            (∀ t ≤ T, Integrable (densityTestCovariation h u φ ψ t) P) ∧
            (∀ᵐ ω ∂P, IntegrableOn (fun s ↦ (∫ x, u s ω x * φ x * ψ x) +
              ∑' k : ℕ, (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))
              (Set.Ioc (0 : ℝ≥0) T) nnvolume) ∧
            (∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)),
              Integrable (fun x ↦ u s ω x * φ x * ψ x) volume ∧
              (∀ k : ℕ, Integrable (fun x ↦ u s ω x * h k x * φ x) volume ∧
                Integrable (fun x ↦ u s ω x * h k x * ψ x) volume) ∧
              Summable (fun k : ℕ ↦
                (∫ x, u s ω x * h k x * φ x) * (∫ x, u s ω x * h k x * ψ x))) ∧
            ∀ ⦃s t⦄, s ≤ t → t ≤ T →
              P[(fun ω ↦ densityTestMartingale u φ t ω * densityTestMartingale u ψ t ω -
                  densityTestCovariation h u φ ψ t ω) | ℱ s] =ᵐ[P]
                fun ω ↦ densityTestMartingale u φ s ω * densityTestMartingale u ψ s ω -
                  densityTestCovariation h u φ ψ s ω := Iff.rfl

private lemma IsDensityMartingaleInput.integrable_drift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ} {h : ℕ → ℝ → ℝ}
    (hD : IsDensityMartingaleInput ℱ P T u₀ u h) {φ : ℝ → ℝ} (hφ : IsCompactSmoothTest1D φ)
    {t : ℝ≥0} (ht : t ≤ T) :
    Integrable
      (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) P := by
  have : IsProbabilityMeasure P := hD.1
  have hφ_data := hD.2.2.2.2.2 φ hφ
  have hint_t : Integrable (fun ω ↦ ∫ x, u t ω x * φ x) P :=
    (hφ_data.1 t ht).2.1.integrable one_le_two
  have hint_0 : Integrable (fun ω ↦ ∫ x, u 0 ω x * φ x) P :=
    (hφ_data.1 0 bot_le).2.1.integrable one_le_two
  have hint_M : Integrable (densityTestMartingale u φ t) P :=
    (hφ_data.2.1.1 t ht).1.integrable one_le_two
  have hdrift_eq :
      (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) =
        fun ω ↦ ((∫ x, u t ω x * φ x) - (∫ x, u 0 ω x * φ x)) -
          densityTestMartingale u φ t ω := by
    ext ω; rw [densityTestMartingale_apply]; ring
  rw [hdrift_eq]; exact (hint_t.sub hint_0).sub hint_M

/-- **Under standard Lean axioms, mean-evolution identity for a density martingale input**: for
every
`φ ∈ C_c^\infty(ℝ)` and `t ≤ T`, $\mathbb{E}[(u_t, \phi)] = \mathbb{E}[(u_0, \phi)] +
\mathbb{E}[\int_{(0, t]} (u_s, \phi'')\,ds]$. -/
theorem IsDensityMartingaleInput.integral_pairing_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ} {h : ℕ → ℝ → ℝ}
    (hD : IsDensityMartingaleInput ℱ P T u₀ u h) {φ : ℝ → ℝ} (hφ : IsCompactSmoothTest1D φ)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (∫ x, u t ω x * φ x) ∂P = (∫ ω, (∫ x, u 0 ω x * φ x) ∂P) +
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hD.1
  have hφ_data := hD.2.2.2.2.2 φ hφ
  let gt : Ω → ℝ := fun ω ↦ ∫ x, u t ω x * φ x
  let g0 : Ω → ℝ := fun ω ↦ ∫ x, u 0 ω x * φ x
  let gd : Ω → ℝ := fun ω ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume
  have hint_t : Integrable gt P := (hφ_data.1 t ht).2.1.integrable one_le_two
  have hint_0 : Integrable g0 P := (hφ_data.1 0 bot_le).2.1.integrable one_le_two
  have hint_d : Integrable gd P := hD.integrable_drift hφ ht
  have hM0 : ∫ ω, densityTestMartingale u φ t ω ∂P = 0 := by
    calc ∫ ω, densityTestMartingale u φ t ω ∂P
        = ∫ ω, P[densityTestMartingale u φ t | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
      _ = ∫ ω, densityTestMartingale u φ 0 ω ∂P := integral_congr_ae (hφ_data.2.2.1 bot_le ht)
      _ = 0 := by simp
  have hint_sub : Integrable (fun ω ↦ gt ω - g0 ω) P := hint_t.sub hint_0
  have hexpand : ∫ ω, densityTestMartingale u φ t ω ∂P =
      (∫ ω, gt ω ∂P) - (∫ ω, g0 ω ∂P) - ∫ ω, gd ω ∂P := by
    change ∫ ω, ((gt ω - g0 ω) - gd ω) ∂P = _
    rw [integral_sub hint_sub hint_d, integral_sub hint_t hint_0]
  linarith

/-- **Filtered-extension weak SPDE representation predicate**: asserts that `(Ω', ℱ', P', π)` is a
measure-preserving filtered extension of `(Ω, ℱ, P)` carrying mutually independent continuous
cylindrical Brownian motions `β, w` and scalar cylindrical Wiener integrals `I₁ φ, I₂ φ` realizing
the weak 1D branching-plus-environment SPDE for all `φ ∈ C_c^\infty(ℝ)` on `[0, T]`. -/
def IsFilteredExtensionWeakSPDE {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (u : ℝ≥0 → Ω → ℝ → ℝ) (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (π : Ω' → Ω) (ℱ' : Filtration ℝ≥0 mΩ') (P' : Measure Ω')
    (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ) : Prop :=
  IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ (∀ t : ℝ≥0, (ℱ t).comap π ≤ ℱ' t) ∧
    IsCylindricalPreBrownian ℱ' (Sum.elim β w) P' ∧
    (∀ k ω', Continuous (fun t ↦ β k t ω') ∧ Continuous (fun t ↦ w k t ω')) ∧
    ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ →
      IsCylindricalWienerIntegral ℱ' P' T β
        (fun s ω' k ↦ ∫ x, Real.sqrt (u s (π ω') x) * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
      IsCylindricalWienerIntegral ℱ' P' T w
        (fun s ω' k ↦ ∫ x, u s (π ω') x * h k x * φ x) (I₂ φ) ∧
      ∀ t ≤ T, ∀ᵐ ω' ∂P', (∫ x, u t (π ω') x * φ x) = (∫ x, u 0 (π ω') x * φ x) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) +
        I₁ φ t ω' + I₂ φ t ω'

/-- Characterization equivalence for `ProbabilityTheory.IsFilteredExtensionWeakSPDE`. -/
@[simp, grind =]
theorem isFilteredExtensionWeakSPDE_iff {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {u : ℝ≥0 → Ω → ℝ → ℝ} {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))}
    {h : ℕ → ℝ → ℝ} {π : Ω' → Ω} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {β w : ℕ → ℝ≥0 → Ω' → ℝ} {I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ} :
    IsFilteredExtensionWeakSPDE ℱ P T u b h π ℱ' P' β w I₁ I₂ ↔
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ (∀ t : ℝ≥0, (ℱ t).comap π ≤ ℱ' t) ∧
        IsCylindricalPreBrownian ℱ' (Sum.elim β w) P' ∧
        (∀ k ω', Continuous (fun t ↦ β k t ω') ∧ Continuous (fun t ↦ w k t ω')) ∧
        ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ →
          IsCylindricalWienerIntegral ℱ' P' T β
            (fun s ω' k ↦ ∫ x, Real.sqrt (u s (π ω') x) * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
          IsCylindricalWienerIntegral ℱ' P' T w
            (fun s ω' k ↦ ∫ x, u s (π ω') x * h k x * φ x) (I₂ φ) ∧
          ∀ t ≤ T, ∀ᵐ ω' ∂P', (∫ x, u t (π ω') x * φ x) = (∫ x, u 0 (π ω') x * φ x) +
            (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) +
            I₁ φ t ω' + I₂ φ t ω' := Iff.rfl

/-- **Under standard Lean axioms, mean-evolution identity on a filtered weak SPDE extension**: for
every
`φ ∈ C_c^\infty(ℝ)` and `t ≤ T` with integrable initial and drift pairings,
$\mathbb{E}_{P'}[(u_t \circ \pi, \phi)] = \mathbb{E}_{P'}[(u_0 \circ \pi, \phi)] +
\mathbb{E}_{P'}[\int_{(0, t]} (u_s \circ \pi, \phi'')\,ds]$. -/
theorem IsFilteredExtensionWeakSPDE.integral_pairing_eq {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u : ℝ≥0 → Ω → ℝ → ℝ} {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))}
    {h : ℕ → ℝ → ℝ} {π : Ω' → Ω} {ℱ' : Filtration ℝ≥0 mΩ'} {P' : Measure Ω'}
    {β w : ℕ → ℝ≥0 → Ω' → ℝ} {I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ}
    (hE : IsFilteredExtensionWeakSPDE ℱ P T u b h π ℱ' P' β w I₁ I₂)
    {φ : ℝ → ℝ} (hφ : IsCompactSmoothTest1D φ) {t : ℝ≥0} (ht : t ≤ T)
    (hint₀ : Integrable (fun ω' ↦ ∫ x, u 0 (π ω') x * φ x) P')
    (hint_drift : Integrable (fun ω' ↦
      ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) P') :
    ∫ ω', (∫ x, u t (π ω') x * φ x) ∂P' = (∫ ω', (∫ x, u 0 (π ω') x * φ x) ∂P') +
      ∫ ω', (∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) ∂P' := by
  have : IsProbabilityMeasure P' := hE.1
  rcases hE.2.2.2.2.2 φ hφ with ⟨hI₁, hI₂, hae⟩
  have hI₁_int : Integrable (I₁ φ t) P' := (hI₁.memLp ht).integrable one_le_two
  have hI₂_int : Integrable (I₂ φ t) P' := (hI₂.memLp ht).integrable one_le_two
  let g₀ : Ω' → ℝ := fun ω' ↦ ∫ x, u 0 (π ω') x * φ x
  let g₁ : Ω' → ℝ := fun ω' ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume
  have hg₀₁ : Integrable (fun ω' ↦ g₀ ω' + g₁ ω') P' := hint₀.add hint_drift
  have hg₀₁₁ : Integrable (fun ω' ↦ (g₀ ω' + g₁ ω') + I₁ φ t ω') P' := hg₀₁.add hI₁_int
  have hae_t : (fun ω' ↦ ∫ x, u t (π ω') x * φ x) =ᵐ[P']
      fun ω' ↦ ((g₀ ω' + g₁ ω') + I₁ φ t ω') + I₂ φ t ω' := hae t ht
  rw [integral_congr_ae hae_t, integral_add hg₀₁₁ hI₂_int, integral_add hg₀₁ hI₁_int,
    integral_add hint₀ hint_drift, hI₁.integral_eq_zero ht, hI₂.integral_eq_zero ht,
    add_zero, add_zero]

end DensityMartingaleProblem

/-! ### Shiga's non-Lipschitz tempered 1D parabolic SPDE -/

section ShigaTemperedSPDE

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Weak solution predicate for Shiga's 1D non-Lipschitz parabolic SPDE**: asserts that
`(Ω, ℱ, P)` carries mutually independent continuous cylindrical Brownian motions `β, w` and a
nonnegative, jointly continuous, tempered field `u` with initial profile `u₀` solving the weak
SPDE driven by cylindrical Wiener integrals with nonlinearity `u ^ γ` and environment modes `h`. -/
def IsShigaWeakSolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (h : ℕ → ℝ → ℝ)
    (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsCylindricalPreBrownian ℱ (Sum.elim β w) P ∧
    (∀ k ω, Continuous (fun t ↦ β k t ω) ∧ Continuous (fun t ↦ w k t ω)) ∧
    (∀ t ω x, 0 ≤ u t ω x) ∧ (∀ ω x, u 0 ω x = u₀ x) ∧
    (∀ᵐ ω ∂P, Continuous (fun p : ℝ≥0 × ℝ ↦ u p.1 ω p.2)) ∧
    (∀ t ω, IsNonnegTemperedContinuous (u t ω)) ∧
    ∀ (T : ℝ≥0) (φ : ℝ → ℝ), IsCompactSmoothTest1D φ →
      (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
        Integrable (fun ω ↦ ∫ x, u t ω x * φ x) P ∧
        Integrable (fun ω ↦
          ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) P) ∧
      IsCylindricalWienerIntegral ℱ P T β
        (fun s ω k ↦ ∫ x, (u s ω x) ^ γ * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
      IsCylindricalWienerIntegral ℱ P T w
        (fun s ω k ↦ ∫ x, u s ω x * h k x * φ x) (I₂ φ) ∧
      ∀ t ≤ T, ∀ᵐ ω ∂P, (∫ x, u t ω x * φ x) = (∫ x, u₀ x * φ x) +
        (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) +
        I₁ φ t ω + I₂ φ t ω

/-- Characterization equivalence for `ProbabilityTheory.IsShigaWeakSolution`. -/
@[simp, grind =]
theorem isShigaWeakSolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {γ : ℝ} {u₀ : ℝ → ℝ}
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))} {h : ℕ → ℝ → ℝ}
    {β w : ℕ → ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ} {I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ} :
    IsShigaWeakSolution ℱ P γ u₀ b h β w u I₁ I₂ ↔
      IsProbabilityMeasure P ∧ IsCylindricalPreBrownian ℱ (Sum.elim β w) P ∧
        (∀ k ω, Continuous (fun t ↦ β k t ω) ∧ Continuous (fun t ↦ w k t ω)) ∧
        (∀ t ω x, 0 ≤ u t ω x) ∧ (∀ ω x, u 0 ω x = u₀ x) ∧
        (∀ᵐ ω ∂P, Continuous (fun p : ℝ≥0 × ℝ ↦ u p.1 ω p.2)) ∧
        (∀ t ω, IsNonnegTemperedContinuous (u t ω)) ∧
        ∀ (T : ℝ≥0) (φ : ℝ → ℝ), IsCompactSmoothTest1D φ →
          (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ ∫ x, u t ω x * φ x) ∧
            Integrable (fun ω ↦ ∫ x, u t ω x * φ x) P ∧
            Integrable (fun ω ↦
              ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) P) ∧
          IsCylindricalWienerIntegral ℱ P T β
            (fun s ω k ↦ ∫ x, (u s ω x) ^ γ * (b k : ℝ → ℝ) x * φ x) (I₁ φ) ∧
          IsCylindricalWienerIntegral ℱ P T w
            (fun s ω k ↦ ∫ x, u s ω x * h k x * φ x) (I₂ φ) ∧
          ∀ t ≤ T, ∀ᵐ ω ∂P, (∫ x, u t ω x * φ x) = (∫ x, u₀ x * φ x) +
            (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) +
            I₁ φ t ω + I₂ φ t ω := Iff.rfl

/-- **Under standard Lean axioms, mean-evolution identity for a Shiga weak SPDE solution**: for
every
`φ ∈ C_c^\infty(ℝ)` and `t : ℝ≥0`,
$\mathbb{E}[(u_t, \phi)] = (u_0, \phi) + \mathbb{E}[\int_{(0, t]} (u_s, \phi'')\,ds]$. -/
theorem IsShigaWeakSolution.integral_pairing_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {γ : ℝ} {u₀ : ℝ → ℝ} {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))}
    {h : ℕ → ℝ → ℝ} {β w : ℕ → ℝ≥0 → Ω → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}
    {I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ}
    (hS : IsShigaWeakSolution ℱ P γ u₀ b h β w u I₁ I₂)
    {φ : ℝ → ℝ} (hφ : IsCompactSmoothTest1D φ) (t : ℝ≥0) :
    ∫ ω, (∫ x, u t ω x * φ x) ∂P = (∫ x, u₀ x * φ x) +
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) ∂P := by
  have : IsProbabilityMeasure P := hS.1
  rcases hS.2.2.2.2.2.2.2 t φ hφ with ⟨hreg, hI₁, hI₂, hae⟩
  let g₀ : Ω → ℝ := fun _ ↦ ∫ x, u₀ x * φ x
  let g₁ : Ω → ℝ := fun ω ↦
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume
  have hint₀ : Integrable g₀ P := integrable_const _
  have hint_drift : Integrable g₁ P := (hreg t le_rfl).2.2
  have hI₁_int : Integrable (I₁ φ t) P := (hI₁.memLp le_rfl).integrable one_le_two
  have hI₂_int : Integrable (I₂ φ t) P := (hI₂.memLp le_rfl).integrable one_le_two
  have hg₀₁ : Integrable (fun ω ↦ g₀ ω + g₁ ω) P := hint₀.add hint_drift
  have hg₀₁₁ : Integrable (fun ω ↦ (g₀ ω + g₁ ω) + I₁ φ t ω) P := hg₀₁.add hI₁_int
  have hae_t : (fun ω ↦ ∫ x, u t ω x * φ x) =ᵐ[P]
      fun ω ↦ ((g₀ ω + g₁ ω) + I₁ φ t ω) + I₂ φ t ω := hae t le_rfl
  rw [integral_congr_ae hae_t, integral_add hg₀₁₁ hI₂_int, integral_add hg₀₁ hI₁_int,
    integral_add hint₀ hint_drift, integral_const, probReal_univ, one_smul,
    hI₁.integral_eq_zero le_rfl, hI₂.integral_eq_zero le_rfl, add_zero, add_zero]

end ShigaTemperedSPDE

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsWitnesses

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra hne; rw [not_nonempty_iff] at hne
  have h1 : P Set.univ = 1 := measure_univ
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
  exact zero_ne_one h1

private noncomputable def prodFiltration {Ω Ω_W : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × Ω_W)) where
  seq t := (ℱ t).comap Prod.fst ⊔ (ℱ_W t).comap Prod.snd
  mono' _ _ hst :=
    sup_le_sup (MeasurableSpace.comap_mono (ℱ.mono hst))
      (MeasurableSpace.comap_mono (ℱ_W.mono hst))
  le' t :=
    sup_le ((MeasurableSpace.comap_mono (ℱ.le t)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono (ℱ_W.le t)).trans measurable_snd.comap_le)

private lemma indep_comap_snd_prod_sup {Ω Ω_W : Type*} {m₁ : MeasurableSpace Ω}
    {m₂ m₃ : MeasurableSpace Ω_W} [mΩ : MeasurableSpace Ω] [mΩ_W : MeasurableSpace Ω_W]
    {P : Measure Ω} {P_W : Measure Ω_W} [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ_W) (hm₃ : m₃ ≤ mΩ_W) (hind : Indep m₂ m₃ P_W) :
    Indep (m₂.comap Prod.snd) (m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) (P.prod P_W) := by
  let S₁₃ : Set (Set (Ω × Ω_W)) :=
    {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₃] B ∧ s = A ×ˢ B}
  have hle₂ : m₂.comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω_W)) :=
    (MeasurableSpace.comap_mono hm₂).trans measurable_snd.comap_le
  have hle₁₃ :
      m₁.comap Prod.fst ⊔ m₃.comap Prod.snd ≤ (inferInstance : MeasurableSpace (Ω × Ω_W)) :=
    sup_le ((MeasurableSpace.comap_mono hm₁).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono hm₃).trans measurable_snd.comap_le)
  have hpi₁₃ : IsPiSystem S₁₃ := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, Set.prod_inter_prod⟩
  have hgen₁₃ : m₁.comap Prod.fst ⊔ m₃.comap Prod.snd = MeasurableSpace.generateFrom S₁₃ := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro s ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, Set.univ, hA, MeasurableSet.univ, by ext ⟨_, _⟩; simp⟩
    · rintro s ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, B, MeasurableSet.univ, hB, by ext ⟨_, _⟩; simp⟩
    · rintro _ ⟨A, B, hA, hB, rfl⟩
      have hprod : A ×ˢ B = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' B) := by ext ⟨_, _⟩; simp
      have h1 : MeasurableSet[m₁.comap Prod.fst ⊔ m₃.comap Prod.snd] (Prod.fst ⁻¹' A) :=
        (le_sup_left : m₁.comap Prod.fst ≤ m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) _ ⟨A, hA, rfl⟩
      have h2 : MeasurableSet[m₁.comap Prod.fst ⊔ m₃.comap Prod.snd] (Prod.snd ⁻¹' B) :=
        (le_sup_right : m₃.comap Prod.snd ≤ m₁.comap Prod.fst ⊔ m₃.comap Prod.snd) _ ⟨B, hB, rfl⟩
      rw [hprod]; exact h1.inter h2
  refine IndepSets.indep hle₂ hle₁₃
    (@MeasurableSpace.isPiSystem_measurableSet _ (m₂.comap Prod.snd)) hpi₁₃
    (@MeasurableSpace.generateFrom_measurableSet _ (m₂.comap Prod.snd)).symm hgen₁₃ ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hA, hB, rfl⟩
  have hinter : (Prod.snd ⁻¹' C) ∩ (A ×ˢ B) = A ×ˢ (C ∩ B) := by ext ⟨_, _⟩; simp [and_left_comm]
  have hpre : (Prod.snd : Ω × Ω_W → Ω_W) ⁻¹' C = (Set.univ : Set Ω) ×ˢ C := by ext ⟨_, _⟩; simp
  rw [hinter, hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, (Indep_iff _ _ _).1 hind C B hC hB, mul_left_comm]

private lemma isCylindricalPreBrownian_prod_snd {Ω Ω_W κ : Type*} [mΩ : MeasurableSpace Ω]
    [mΩ_W : MeasurableSpace Ω_W] (ℱ : Filtration ℝ≥0 mΩ) (ℱ_W : Filtration ℝ≥0 mΩ_W)
    (P : Measure Ω) (P_W : Measure Ω_W) [IsProbabilityMeasure P] [IsProbabilityMeasure P_W]
    {W : κ → ℝ≥0 → Ω_W → ℝ} (hW : IsCylindricalPreBrownian ℱ_W W P_W) :
    IsCylindricalPreBrownian (prodFiltration ℱ ℱ_W) (fun k t (p : Ω × Ω_W) ↦ W k t p.2)
      (P.prod P_W) := by
  have hsnd : MeasurePreserving (Prod.snd : Ω × Ω_W → Ω_W) (P.prod P_W) P_W :=
    MeasureTheory.measurePreserving_snd
  have hmeas_inc_k : ∀ k s t, Measurable (W k t - W k s) := fun k s t ↦
    ((hW.adapted k t).mono (ℱ_W.le t) le_rfl).sub ((hW.adapted k s).mono (ℱ_W.le s) le_rfl)
  refine ⟨fun k ↦ ⟨fun I ↦ ((hW.isPreBrownianReal k).hasLaw I).comp hsnd.hasLaw⟩,
    fun k t ↦ ((hW.adapted k t).comp (comap_measurable Prod.snd)).mono le_sup_right le_rfl, ?_, ?_⟩
  · intro s t hst
    have hcomp :
        MeasurableSpace.comap (fun (p : Ω × Ω_W) (k : κ) ↦ W k t p.2 - W k s p.2) inferInstance =
          (MeasurableSpace.comap (fun ω₂ (k : κ) ↦ W k t ω₂ - W k s ω₂)
            inferInstance).comap Prod.snd := by rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomp]
    have hmeas_inc : Measurable (fun ω₂ (k : κ) ↦ W k t ω₂ - W k s ω₂) :=
      Measurable.of_eval fun k ↦ hmeas_inc_k k s t
    exact indep_comap_snd_prod_sup (ℱ.le s) hmeas_inc.comap_le (ℱ_W.le s) (hW.indep_pi_sub hst)
  · intro k l hkl s t hst
    let f : Ω_W → ℝ := W k t - W k s
    let g : Ω_W → ℝ := W l t - W l s
    have hf : Measurable f := hmeas_inc_k k s t
    have hg : Measurable g := hmeas_inc_k l s t
    have hind : IndepFun f g P_W := hW.indepFun_sub_of_ne hkl hst
    rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at hind
    have hfk : (fun p : Ω × Ω_W ↦ W k t p.2) - (fun p : Ω × Ω_W ↦ W k s p.2) = f ∘ Prod.snd := rfl
    have hgl : (fun p : Ω × Ω_W ↦ W l t p.2) - (fun p : Ω × Ω_W ↦ W l s p.2) = g ∘ Prod.snd := rfl
    rw [hfk, hgl, indepFun_iff_map_prod_eq_prod_map_map
      (hf.comp measurable_snd).aemeasurable (hg.comp measurable_snd).aemeasurable]
    have hpair : (fun p : Ω × Ω_W ↦ ((f ∘ Prod.snd) p, (g ∘ Prod.snd) p)) =
        (fun ω₂ : Ω_W ↦ (f ω₂, g ω₂)) ∘ Prod.snd := rfl
    rw [hpair, ← Measure.map_map (hf.prodMk hg) measurable_snd,
      ← Measure.map_map hf measurable_snd, ← Measure.map_map hg measurable_snd, hsnd.map_eq]
    exact hind

private lemma isCylindricalWienerIntegral_zero_of_forall {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {Φ : ℝ≥0 → Ω → ℕ → ℝ} (hΦ : ∀ s ω k, Φ s ω k = 0) :
    IsCylindricalWienerIntegral ℱ P T β Φ 0 := by
  have heq : Φ = 0 := by ext s ω k; exact hΦ s ω k
  rw [heq]; exact isCylindricalWienerIntegral_zero

/-- **Base case (under standard Lean axioms) for Konno–Shiga (zero density martingale input)**: on
any filtered
probability space `(Ω, ℱ, P)`, positive horizon `T > 0`, and uniformly square-summable modes `h`,
the zero process `u = 0` with `u₀ = 0` satisfies `IsDensityMartingaleInput`. -/
theorem isDensityMartingaleInput_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} (hT : 0 < T) {h : ℕ → ℝ → ℝ} (hh : IsSquareSummableEnvModes h) :
    IsDensityMartingaleInput ℱ P T 0 0 h := by
  refine ⟨inferInstance, hT, hh, fun _ _ _ _ ↦ le_rfl, .of_forall fun _ ↦ rfl, fun φ _ ↦ ?_⟩
  have hM0 : ∀ t : ℝ≥0, densityTestMartingale (0 : ℝ≥0 → Ω → ℝ → ℝ) φ t = 0 := fun t ↦ by
    ext ω; simp
  have hC0 : ∀ (ψ : ℝ → ℝ) (t : ℝ≥0), densityTestCovariation h (0 : ℝ≥0 → Ω → ℝ → ℝ) φ ψ t = 0 :=
    fun ψ t ↦ by ext ω; simp
  refine ⟨fun t _ ↦ ⟨by simpa using stronglyMeasurable_const, by simp,
      .of_forall fun _ ↦ by simp⟩,
    ⟨fun t _ ↦ ⟨by rw [hM0 t]; exact MemLp.zero, by rw [hC0 φ t]; exact integrable_zero Ω ℝ P⟩,
      .of_forall fun _ ↦ by
        simpa [densityTestMartingale_zero_process] using continuousOn_const,
      .of_forall fun _ ↦ by simp⟩,
    fun s t _ _ ↦ by rw [hM0 t, hM0 s]; simp,
    fun ψ _ ↦ ⟨fun t _ ↦ by rw [hC0 ψ t]; exact integrable_zero Ω ℝ P,
      .of_forall fun _ ↦ by simp,
      .of_forall fun _ ↦ .of_forall fun _ ↦ ⟨by simp, fun _ ↦ ⟨by simp, by simp⟩, by simp⟩,
      fun s t _ _ ↦ by simp⟩⟩

/-- **Base case (under standard Lean axioms) for Konno–Shiga (product-space weak SPDE extension at
  `u
= 0`)**: for
every filtered probability space `(Ω, ℱ, P)`, horizon `T : ℝ≥0`, Hilbert basis `b` of
$L^2(\mathbb{R})$, and mode sequence `h`, `u = 0` admits an explicit nontrivial filtered product
extension satisfying `IsFilteredExtensionWeakSPDE`. -/
theorem exists_filteredExtensionWeakSPDE_zero_prod {Ω : Type} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P] (T : ℝ≥0)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (h : ℕ → ℝ → ℝ) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧
        @IsFilteredExtensionWeakSPDE Ω Ω' mΩ mΩ' ℱ P T 0 b h π ℱ' P' β w I₁ I₂ := by
  obtain ⟨Ω_W, mΩ_W, P_W, ℱ_W, β_W, w_W, hNontriv_W, hProb_W, hCyl_W, _, hcontβ_W, hcontw_W⟩ :=
    exists_indep_pair_isCylindricalPreBrownian_nat
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨x₁, x₂, hx⟩ := hNontriv_W
  have hNontrivProd : Nontrivial (Ω × Ω_W) :=
    ⟨⟨(ω₀, x₁), (ω₀, x₂), fun heq ↦ hx (congrArg Prod.snd heq)⟩⟩
  let β' : ℕ → ℝ≥0 → Ω × Ω_W → ℝ := fun k t p ↦ β_W k t p.2
  let w' : ℕ → ℝ≥0 → Ω × Ω_W → ℝ := fun k t p ↦ w_W k t p.2
  have helim : Sum.elim β' w' = fun j t (p : Ω × Ω_W) ↦ Sum.elim β_W w_W j t p.2 := by
    ext j t p; cases j <;> rfl
  refine ⟨Ω × Ω_W, inferInstance, prodFiltration ℱ ℱ_W, P.prod P_W, Prod.fst, β', w', 0, 0,
    hNontrivProd, inferInstance, MeasureTheory.measurePreserving_fst, fun _ ↦ le_sup_left,
    helim.symm ▸ isCylindricalPreBrownian_prod_snd ℱ ℱ_W P P_W hCyl_W,
    fun k p ↦ ⟨hcontβ_W k p.2, hcontw_W k p.2⟩,
    fun φ _ ↦ ⟨isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp,
      isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩⟩

/-- **Under standard Lean axioms, concrete base case for Konno–Shiga with Hermite basis**:
exhibits a nontrivial
filtered probability space, nonzero mode `h k x = if k = 0 then 1 else 0`, and
`TauCeti.hermiteHilbertBasis ℝ` satisfying both `IsDensityMartingaleInput` and
`IsFilteredExtensionWeakSPDE` (with `π = id`). -/
theorem exists_filteredExtensionWeakSPDE_zero_hermite :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
        IsDensityMartingaleInput ℱ P 1 0 0 (fun k _ ↦ if k = 0 then 1 else 0) ∧
        @IsFilteredExtensionWeakSPDE Ω Ω mΩ mΩ ℱ P 1 0 (TauCeti.hermiteHilbertBasis ℝ)
          (fun k _ ↦ if k = 0 then 1 else 0) id ℱ P β w I₁ I₂ := by
  obtain ⟨Ω, mΩ, P, ℱ, β, w, hNontriv, hProb, hCyl, _, hcontβ, hcontw⟩ :=
    exists_indep_pair_isCylindricalPreBrownian_nat
  refine ⟨Ω, mΩ, ℱ, P, β, w, 0, 0, hNontriv,
    isDensityMartingaleInput_zero zero_lt_one (isSquareSummableEnvModes_single_const 1),
    hProb, MeasurePreserving.id P, fun _ ↦ by rw [MeasurableSpace.comap_id], hCyl,
    fun k ω ↦ ⟨hcontβ k ω, hcontw k ω⟩,
    fun φ _ ↦ ⟨isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp,
      isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩⟩

/-- **Sharpness counterexample for Konno–Shiga (`T = 0`)**: horizon `T = 0` violates
`IsDensityMartingaleInput` because `0 < T` fails. -/
theorem not_isDensityMartingaleInput_horizon_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (u₀ : Ω → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (h : ℕ → ℝ → ℝ) : ¬ IsDensityMartingaleInput ℱ P 0 u₀ u h :=
  fun hD ↦ lt_irrefl (0 : ℝ≥0) hD.2.1

/-- **Sharpness counterexample for Konno–Shiga (mismatched initial data)**: on any probability
space, `u = 0` with `u₀ ≡ 1` violates `IsDensityMartingaleInput` because `u 0 =ᵐ[P] u₀` fails. -/
theorem not_isDensityMartingaleInput_zero_process_of_one_init {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (h : ℕ → ℝ → ℝ) : ¬ IsDensityMartingaleInput ℱ P T (fun _ _ ↦ 1) 0 h := by
  intro hD
  have hae : ∀ᵐ ω ∂P, (0 : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := hD.2.2.2.2.1
  have hfalse : ∀ᵐ _ : Ω ∂P, False := hae.mono fun _ hω ↦ zero_ne_one (congrFun hω 0)
  simp [ae_iff] at hfalse

/-- **Base case (under standard Lean axioms) for Shiga's SPDE (`u₀ = 0`, arbitrary `γ > 0`)**: for
every `γ > 0`,
every Hilbert basis `b` of $L^2(\mathbb{R})$, and every mode family `h`, `u = 0` with `I₁ = 0`
and `I₂ = 0` on the product Wiener space satisfies `IsShigaWeakSolution`. -/
theorem exists_isShigaWeakSolution_zero_init {γ : ℝ} (hγ : 0 < γ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (h : ℕ → ℝ → ℝ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsShigaWeakSolution Ω mΩ ℱ P γ 0 b h β w u I₁ I₂ := by
  obtain ⟨Ω, mΩ, P, ℱ, β, w, hNontriv, hProb, hCyl, _, hcontβ, hcontw⟩ :=
    exists_indep_pair_isCylindricalPreBrownian_nat
  refine ⟨Ω, mΩ, ℱ, P, β, w, 0, 0, 0, hNontriv, hProb, hCyl,
    fun k ω ↦ ⟨hcontβ k ω, hcontw k ω⟩, fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl,
    .of_forall fun _ ↦ continuous_const, fun _ _ ↦ isNonnegTemperedContinuous_zero,
    fun T φ _ ↦ ⟨fun t _ ↦ ⟨by simpa using stronglyMeasurable_const, by simp, by simp⟩,
      isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp [Real.zero_rpow hγ.ne'],
      isCylindricalWienerIntegral_zero_of_forall fun _ _ _ ↦ by simp,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩⟩

/-- **Under standard Lean axioms, concrete base case for Shiga's SPDE (`γ = 1/2`, Hermite basis,
zero environment)**:
explicit realization at `γ = 1/2` with `TauCeti.hermiteHilbertBasis ℝ`, `u₀ = 0`, and `h = 0`. -/
theorem exists_isShigaWeakSolution_zero_init_hermite_half :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
        @IsShigaWeakSolution Ω mΩ ℱ P (1 / 2) 0 (TauCeti.hermiteHilbertBasis ℝ) 0 β w u I₁ I₂ :=
  exists_isShigaWeakSolution_zero_init (by norm_num : (0 : ℝ) < 1 / 2)
    (TauCeti.hermiteHilbertBasis ℝ) 0

/-- **Sharpness counterexample for Shiga's SPDE (negative initial profile)**: `u₀ ≡ -1` admits no
`IsShigaWeakSolution` because nonnegativity of `u 0` contradicts `u 0 ω 0 = -1`. -/
theorem not_isShigaWeakSolution_of_neg_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (γ : ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) (h : ℕ → ℝ → ℝ)
    (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ) :
    ¬ IsShigaWeakSolution ℱ P γ (fun _ : ℝ ↦ (-1 : ℝ)) b h β w u I₁ I₂ := by
  intro hS; have : IsProbabilityMeasure P := hS.1
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  linarith [hS.2.2.2.1 0 ω 0, hS.2.2.2.2.1 ω 0]

end StandardAxiomsWitnesses

/-! ### Canonical Konno–Shiga and Shiga parabolic SPDE megatheorems -/

section CanonicalMegatheorems

/-- **Konno–Shiga / Da Prato–Zabczyk Cylindrical Martingale Representation Theorem**
(Konno–Shiga 1988; Da Prato–Zabczyk): every 1D density martingale input
`IsDensityMartingaleInput ℱ P T u₀ u h` and orthonormal Hilbert basis `b` of $L^2(\mathbb{R})$
admits a nontrivial filtered extension satisfying `IsFilteredExtensionWeakSPDE`. -/
theorem konnoShiga_density_martingale_representation
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) {h : ℕ → ℝ → ℝ}
    (hD : IsDensityMartingaleInput ℱ P T u₀ u h) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧
        @IsFilteredExtensionWeakSPDE Ω Ω' mΩ mΩ' ℱ P T u b h π ℱ' P' β w I₁ I₂ :=
  @exists_konnoShiga_density_representation Ω mΩ ℱ P hD.1 T hD.2.1 u b h
    hD.2.2.1.1 hD.2.2.1.2.1 hD.2.2.1.2.2 hD.2.2.2.1 hD.2.2.2.2.2

/-- **Shiga's Non-Lipschitz Tempered 1D Parabolic SPDE Weak Existence Megatheorem** (Shiga 1994):
for every `γ ∈ [1/2, 1)`, `u₀ ∈ C_{\mathrm{tem}}^+(ℝ)`, orthonormal Hilbert basis `b` of
$L^2(\mathbb{R})$, and uniformly square-summable modes `h`, there exists a nontrivial filtered
probability space carrying a nonnegative jointly continuous tempered weak solution `u`. -/
theorem shiga_tempered_spde_weak_existence
    {γ : ℝ} (hγ₁ : 1 ≤ 2 * γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsNonnegTemperedContinuous u₀)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh : IsSquareSummableEnvModes h) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsShigaWeakSolution Ω mΩ ℱ P γ u₀ b h β w u I₁ I₂ := by
  rcases hu₀ with ⟨⟨hu₀_cont, hu₀_tem⟩, hu₀_nn⟩
  rcases hh with ⟨hh_meas, hh_summ, ⟨M_h, hh_sum⟩⟩
  exact Shiga.shiga_tempered_spde_weak_existence_core hγ₁ hγ₂ hu₀_cont hu₀_nn hu₀_tem b
    hh_meas hh_summ hh_sum

end CanonicalMegatheorems

/-! ### Representation corollaries and Shiga megatheorem corollaries -/

section MegatheoremCorollaries

/-- **Konno–Shiga representation in the canonical Hermite Hilbert basis**: specialization of
`konnoShiga_density_martingale_representation` to `TauCeti.hermiteHilbertBasis ℝ`. -/
theorem konnoShiga_density_representation_hermite
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ} {h : ℕ → ℝ → ℝ}
    (hD : IsDensityMartingaleInput ℱ P T u₀ u h) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧ @IsFilteredExtensionWeakSPDE Ω Ω' mΩ mΩ' ℱ P T u
        (TauCeti.hermiteHilbertBasis ℝ) h π ℱ' P' β w I₁ I₂ :=
  konnoShiga_density_martingale_representation (TauCeti.hermiteHilbertBasis ℝ) hD

/-- **Konno–Shiga representation with mean-evolution law**: every valid 1D density martingale
input admits a nontrivial filtered weak SPDE extension satisfying the mean-evolution identity
for all `φ ∈ C_c^\infty(ℝ)` and `t ≤ T`. -/
theorem konnoShiga_density_representation_mean_evolution
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {u₀ : Ω → ℝ → ℝ} {u : ℝ≥0 → Ω → ℝ → ℝ}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) {h : ℕ → ℝ → ℝ}
    (hD : IsDensityMartingaleInput ℱ P T u₀ u h) :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (ℱ' : Filtration ℝ≥0 mΩ') (P' : @Measure Ω' mΩ')
      (π : Ω' → Ω) (β w : ℕ → ℝ≥0 → Ω' → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω' → ℝ),
      Nontrivial Ω' ∧
        @IsFilteredExtensionWeakSPDE Ω Ω' mΩ mΩ' ℱ P T u b h π ℱ' P' β w I₁ I₂ ∧
        ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ → ∀ t ≤ T,
          ∫ ω', (∫ x, u t (π ω') x * φ x) ∂P' = (∫ ω', (∫ x, u 0 (π ω') x * φ x) ∂P') +
            ∫ ω', (∫ s in Set.Ioc (0 : ℝ≥0) t,
              (∫ x, u s (π ω') x * deriv (deriv φ) x) ∂nnvolume) ∂P' := by
  obtain ⟨Ω', mΩ', ℱ', P', π, β, w, I₁, I₂, hNontriv, hE⟩ :=
    konnoShiga_density_martingale_representation b hD
  refine ⟨Ω', mΩ', ℱ', P', π, β, w, I₁, I₂, hNontriv, hE, fun φ hφ t ht ↦ ?_⟩
  have : IsProbabilityMeasure P := hD.1
  have hmp : MeasurePreserving π P' P := hE.2.1
  have hint_0_P : Integrable (fun ω ↦ ∫ x, u 0 ω x * φ x) P :=
    ((hD.2.2.2.2.2 φ hφ).1 0 bot_le).2.1.integrable one_le_two
  exact hE.integral_pairing_eq hφ ht (hmp.integrable_comp_of_integrable hint_0_P)
    (hmp.integrable_comp_of_integrable (hD.integrable_drift hφ ht))

/-- **1D super-Brownian motion density SPDE existence**: specialization of
`shiga_tempered_spde_weak_existence` to `γ = 1/2` and `TauCeti.hermiteHilbertBasis ℝ`. -/
theorem shiga_superBrownian_density_spde_existence
    {u₀ : ℝ → ℝ} (hu₀ : IsNonnegTemperedContinuous u₀)
    {h : ℕ → ℝ → ℝ} (hh : IsSquareSummableEnvModes h) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
        @IsShigaWeakSolution Ω mΩ ℱ P (1 / 2) u₀ (TauCeti.hermiteHilbertBasis ℝ) h β w u I₁ I₂ :=
  shiga_tempered_spde_weak_existence (by norm_num) (by norm_num) hu₀
    (TauCeti.hermiteHilbertBasis ℝ) hh

/-- **Shiga weak existence without random environment (`h = 0`)**: specialization of
`shiga_tempered_spde_weak_existence` to zero environment modes. -/
theorem shiga_tempered_spde_zero_env_existence
    {γ : ℝ} (hγ₁ : (1 / 2 : ℝ) ≤ γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsNonnegTemperedContinuous u₀)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ))) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsShigaWeakSolution Ω mΩ ℱ P γ u₀ b 0 β w u I₁ I₂ :=
  shiga_tempered_spde_weak_existence (by linarith) hγ₂ hu₀ b isSquareSummableEnvModes_zero

/-- **Shiga weak existence from a constant nonnegative initial profile**: specialization of
`shiga_tempered_spde_weak_existence` to `u₀ ≡ c` for any `0 ≤ c`. -/
theorem shiga_tempered_spde_const_init_existence
    {γ : ℝ} (hγ₁ : (1 / 2 : ℝ) ≤ γ) (hγ₂ : γ < 1) {c : ℝ} (hc : 0 ≤ c)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh : IsSquareSummableEnvModes h) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsShigaWeakSolution Ω mΩ ℱ P γ (fun _ ↦ c) b h β w u I₁ I₂ :=
  shiga_tempered_spde_weak_existence (by linarith) hγ₂ (isNonnegTemperedContinuous_const hc) b hh

/-- **Shiga weak existence with exact mean-evolution law**: every valid parameter tuple admits a
nontrivial weak solution satisfying
$\mathbb{E}[(u_t, \phi)] = (u_0, \phi) + \mathbb{E}[\int_{(0, t]} (u_s, \phi'')\,ds]$ for all
`φ ∈ C_c^\infty(ℝ)` and `t : ℝ≥0`. -/
theorem shiga_tempered_spde_mean_evolution
    {γ : ℝ} (hγ₁ : (1 / 2 : ℝ) ≤ γ) (hγ₂ : γ < 1)
    {u₀ : ℝ → ℝ} (hu₀ : IsNonnegTemperedContinuous u₀)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} (hh : IsSquareSummableEnvModes h) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : @Measure Ω mΩ)
      (β w : ℕ → ℝ≥0 → Ω → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) (I₁ I₂ : (ℝ → ℝ) → ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ @IsShigaWeakSolution Ω mΩ ℱ P γ u₀ b h β w u I₁ I₂ ∧
        ∀ φ : ℝ → ℝ, IsCompactSmoothTest1D φ → ∀ t : ℝ≥0,
          ∫ ω, (∫ x, u t ω x * φ x) ∂P = (∫ x, u₀ x * φ x) +
            ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t,
              (∫ x, u s ω x * deriv (deriv φ) x) ∂nnvolume) ∂P := by
  obtain ⟨Ω, mΩ, ℱ, P, β, w, u, I₁, I₂, hNontriv, hS⟩ :=
    shiga_tempered_spde_weak_existence (by linarith) hγ₂ hu₀ b hh
  exact ⟨Ω, mΩ, ℱ, P, β, w, u, I₁, I₂, hNontriv, hS, fun φ hφ t ↦ hS.integral_pairing_eq hφ t⟩

end MegatheoremCorollaries

end ProbabilityTheory
