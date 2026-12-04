module

public import PaperLib.Analysis.ODE.ComplexLinear.Cauchy
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Global Entire Linear ODE Systems, Parametric Analyticity, and Universal-Cover Descent

This module extends `PaperLib.Analysis.ODE.ComplexLinear.Cauchy` from local disks and germs to
connected domains, global entire Cauchy problems on `ℂ`, parametric regularity, Lebesgue-a.e.
nonvanishing, and logarithmic universal-cover descent along `Complex.exp`:

1. **Preconnected-domain and global entire uniqueness**: connectedness propagation of radial
   Grönwall uniqueness for `n × n` complex linear systems and scalar `n`-th order linear
   differential equations under merely continuous coefficients.
2. **Global entire Cauchy existence and linear solution-space equivalences**: all-radius majorant
   existence on `ℂ`, complex solution submodules, initial-value and jet linear equivalences, and
   finite rank `n`.
3. **Parametric continuity, parametric holomorphy, and Lebesgue-a.e. nonvanishing**: continuous and
   complex-differentiable dependence of entire initial-value solutions for finite entire-coefficient
   expansions `A(p, z) = ∑ l, g_l(z) • c_l(p)`, together with univariate and trivariate
   Lebesgue-almost-everywhere nonvanishing.
4. **Logarithmic universal-cover `exp` pullback, `Complex.slitPlane` sheet equivalence, and
   `2π i`-periodic descent to `{0}ᶜ`**: the exponential pullback matrix, the principal-sheet
   solution submodule, the linear isomorphism, second-order logarithmic chain-rule identities, and
   two-chart descent of `2π i`-periodic entire functions to holomorphic functions on `ℂ \ {0}`.
5. **Domain-authentic examples and monodromy sharpness**: the harmonic fundamental pair
   `(Complex.cos, Complex.sin)` and the half-exponential antiperiodic solution `g(τ) = exp(τ / 2)`.

## Main definitions

- `PaperLib.ODE.IsScalarLinearODESolOn`: scalar `n`-th order holomorphic linear ODE predicate.
- `PaperLib.ODE.entireSystemSolSubmodule`, `PaperLib.ODE.entireSystemEvalEquiv`,
  `PaperLib.ODE.entireScalarSolSubmodule`, `PaperLib.ODE.entireScalarJetEquiv`: entire solution
  submodules and initial-value/jet linear equivalences.
- `PaperLib.ODE.pullbackExpMatrix`, `PaperLib.ODE.extendZeroOn`,
  `PaperLib.ODE.slitSystemSolSubmodule`, `PaperLib.ODE.entireToSlitSystemEquiv`,
  `PaperLib.ODE.slitScalarSolSubmodule`: logarithmic universal-cover pullback and principal-sheet
  solution spaces.

## Main results

- `PaperLib.ODE.eqOn_of_isPreconnected_complex_linear_system`,
  `PaperLib.ODE.eq_of_entire_complex_linear_system`,
  `PaperLib.ODE.eqOn_of_isPreconnected_scalar_linear_ode`,
  `PaperLib.ODE.eq_of_entire_scalar_linear_ode`
- `PaperLib.ODE.exists_entire_complex_linear_system`,
  `PaperLib.ODE.analyticOnNhd_of_mem_entireSystemSolSubmodule`,
  `PaperLib.ODE.finrank_entireSystemSolSubmodule`,
  `PaperLib.ODE.exists_entire_scalar_linear_ode`,
  `PaperLib.ODE.finrank_entireScalarSolSubmodule`
- `PaperLib.ODE.continuous_eval_of_param_entire_complex_linear_system`,
  `PaperLib.ODE.differentiable_eval_of_entire_param_complex_linear_system`,
  `PaperLib.ODE.ae_ne_zero_of_differentiable_complex`,
  `PaperLib.ODE.ae_ne_zero_of_separately_differentiable_complex3`
- `PaperLib.ODE.finrank_slitSystemSolSubmodule`, `PaperLib.ODE.iteratedDeriv_two_comp_cexp`,
  `PaperLib.ODE.exists_analyticOnNhd_compl_zero_of_periodic_exp`
- `PaperLib.ODE.cos_mem_entireScalarSolSubmodule_harmonic`,
  `PaperLib.ODE.sin_mem_entireScalarSolSubmodule_harmonic`,
  `PaperLib.ODE.mem_entireScalarSolSubmodule_harmonic_iff`,
  `PaperLib.ODE.eq_cos_sin_of_entire_second_order_harmonic`,
  `PaperLib.ODE.entire_half_exp_no_compl_zero_descent`

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics 86, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999.
  DOI: `10.1007/978-1-4612-1506-6`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Springer,
  1988. DOI: `10.1007/978-1-4612-1037-5`.
-/

public section

namespace PaperLib.ODE

open Filter MeasureTheory Metric Set
open scoped Matrix Topology NNReal

/-! ### 1. Connected-Domain and Global Uniqueness -/

section ConnectedUniqueness

/-- Connected-domain uniqueness for `n × n` complex linear differential systems: on any open
preconnected subset `U ⊆ ℂ` where `A` is entrywise continuous, two solutions `y₁, y₂` of
`y'(z) = A(z) *ᵥ y(z)` on `U` that agree at a single point `z₀ ∈ U` coincide throughout `U`. -/
theorem eqOn_of_isPreconnected_complex_linear_system {n : ℕ} {U : Set ℂ}
    (hUo : IsOpen U) (hUp : IsPreconnected U) {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) U) {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : IsComplexLinearSystemSolOn n A y₁ U) (hy₂ : IsComplexLinearSystemSolOn n A y₂ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : y₁ z₀ = y₂ z₀) : EqOn y₁ y₂ U := by
  have hd₁ := (isComplexLinearSystemSolOn_of_isOpen_iff hUo).mp hy₁
  have hd₂ := (isComplexLinearSystemSolOn_of_isOpen_iff hUo).mp hy₂
  let V₁ : Set ℂ := {z ∈ U | y₁ z = y₂ z}
  let V₂ : Set ℂ := {z ∈ U | y₁ z ≠ y₂ z}
  have hV₁_open : IsOpen V₁ := by
    rw [Metric.isOpen_iff]; rintro z ⟨hzU, hzeq⟩
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hUo z hzU
    exact ⟨δ, hδ_pos, fun w hw ↦ ⟨hδU hw, eqOn_ball_of_complex_linear_system hδ_pos
      (fun i j ↦ (hA i j).mono hδU) (fun ζ hζ i ↦ hd₁ ζ (hδU hζ) i)
      (fun ζ hζ i ↦ hd₂ ζ (hδU hζ) i) hzeq hw⟩⟩
  have hV₂_open : IsOpen V₂ := by
    rw [isOpen_iff_mem_nhds]; rintro z ⟨hzU, hzne⟩
    have hc₁ : ContinuousAt y₁ z := continuousAt_pi.mpr fun i ↦ (hd₁ z hzU i).continuousAt
    have hc₂ : ContinuousAt y₂ z := continuousAt_pi.mpr fun i ↦ (hd₂ z hzU i).continuousAt
    filter_upwards [hUo.mem_nhds hzU, (hc₁.ne_iff_eventually_ne hc₂).mp hzne] with w hwU hwne
      using ⟨hwU, hwne⟩
  intro z hz; by_contra hne
  have hcov : U ⊆ V₁ ∪ V₂ := fun w hw ↦
    if h : y₁ w = y₂ w then Or.inl ⟨hw, h⟩ else Or.inr ⟨hw, h⟩
  obtain ⟨_, -, ⟨-, hw₁⟩, ⟨-, hw₂⟩⟩ :=
    hUp V₁ V₂ hV₁_open hV₂_open hcov ⟨z₀, hz₀, hz₀, h0⟩ ⟨z, hz, hz, hne⟩
  exact hw₂ hw₁

/-- Global entire uniqueness for `n × n` complex linear differential systems on `ℂ`: if `A` is
entrywise continuous on `ℂ` and `y₁, y₂` solve `y'(z) = A(z) *ᵥ y(z)` on `Set.univ` with
`y₁ z₀ = y₂ z₀` at some `z₀ : ℂ`, then `y₁ = y₂`. -/
theorem eq_of_entire_complex_linear_system {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, Continuous (fun z ↦ A z i j)) {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : IsComplexLinearSystemSolOn n A y₁ univ)
    (hy₂ : IsComplexLinearSystemSolOn n A y₂ univ) {z₀ : ℂ} (h0 : y₁ z₀ = y₂ z₀) : y₁ = y₂ :=
  funext fun z ↦ eqOn_of_isPreconnected_complex_linear_system isOpen_univ isPreconnected_univ
    (fun i j ↦ (hA i j).continuousOn) hy₁ hy₂ (mem_univ z₀) h0 (mem_univ z)

/-- `ψ : ℂ → ℂ` solves the scalar `n`-th order linear differential equation
`ψ^{(n)}(z) + ∑ j : Fin n, a j z * ψ^{(j)}(z) = 0` complex-analytically on `U ⊆ ℂ`. -/
def IsScalarLinearODESolOn (n : ℕ) (a : Fin n → ℂ → ℂ) (ψ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  AnalyticOnNhd ℂ ψ U ∧
    ∀ z ∈ U, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z = 0

/-- Definitional unfolding of `PaperLib.ODE.IsScalarLinearODESolOn`. -/
theorem isScalarLinearODESolOn_def (n : ℕ) (a : Fin n → ℂ → ℂ) (ψ : ℂ → ℂ) (U : Set ℂ) :
    IsScalarLinearODESolOn n a ψ U = (AnalyticOnNhd ℂ ψ U ∧
      ∀ z ∈ U, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z = 0) := by rfl

@[grind =]
theorem isScalarLinearODESolOn_iff {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ : ℂ → ℂ} {U : Set ℂ} :
    IsScalarLinearODESolOn n a ψ U ↔ AnalyticOnNhd ℂ ψ U ∧
      ∀ z ∈ U, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z = 0 := by rfl

/-- Subset restriction for solutions of a scalar `n`-th order complex linear ODE. -/
theorem IsScalarLinearODESolOn.mono {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ : ℂ → ℂ} {S T : Set ℂ}
    (hψ : IsScalarLinearODESolOn n a ψ S) (hTS : T ⊆ S) : IsScalarLinearODESolOn n a ψ T :=
  ⟨hψ.1.mono hTS, fun z hz ↦ hψ.2 z (hTS hz)⟩

/-- The zero function solves every homogeneous scalar `n`-th order complex linear ODE on `U`. -/
theorem IsScalarLinearODESolOn.zero (n : ℕ) (a : Fin n → ℂ → ℂ) (U : Set ℂ) :
    IsScalarLinearODESolOn n a 0 U :=
  ⟨analyticOnNhd_const, fun _ _ ↦ by simp [iteratedDeriv_const_zero]⟩

/-- Pointwise sum of two solutions of a scalar `n`-th order complex linear ODE on `U`. -/
theorem IsScalarLinearODESolOn.add {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ₁ ψ₂ : ℂ → ℂ} {U : Set ℂ}
    (hψ₁ : IsScalarLinearODESolOn n a ψ₁ U) (hψ₂ : IsScalarLinearODESolOn n a ψ₂ U) :
    IsScalarLinearODESolOn n a (ψ₁ + ψ₂) U := by
  refine ⟨hψ₁.1.add hψ₂.1, fun z hz ↦ ?_⟩
  have h1 : ∀ k : ℕ, iteratedDeriv k (ψ₁ + ψ₂) z = iteratedDeriv k ψ₁ z + iteratedDeriv k ψ₂ z :=
    fun k ↦ iteratedDeriv_add ((hψ₁.1 z hz).contDiffAt (n := k)) ((hψ₂.1 z hz).contDiffAt (n := k))
  simp_rw [h1, mul_add, Finset.sum_add_distrib]
  linear_combination hψ₁.2 z hz + hψ₂.2 z hz

/-- Pointwise negation of a solution of a scalar `n`-th order complex linear ODE on `U`. -/
theorem IsScalarLinearODESolOn.neg {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ : ℂ → ℂ} {U : Set ℂ}
    (hψ : IsScalarLinearODESolOn n a ψ U) : IsScalarLinearODESolOn n a (-ψ) U := by
  refine ⟨hψ.1.neg, fun z hz ↦ ?_⟩
  simp_rw [iteratedDeriv_neg, mul_neg, Finset.sum_neg_distrib]
  linear_combination -(hψ.2 z hz)

/-- Pointwise difference of two solutions of a scalar `n`-th order complex linear ODE on `U`. -/
theorem IsScalarLinearODESolOn.sub {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ₁ ψ₂ : ℂ → ℂ} {U : Set ℂ}
    (hψ₁ : IsScalarLinearODESolOn n a ψ₁ U) (hψ₂ : IsScalarLinearODESolOn n a ψ₂ U) :
    IsScalarLinearODESolOn n a (ψ₁ - ψ₂) U := by
  simpa [sub_eq_add_neg] using hψ₁.add hψ₂.neg

/-- Complex scalar multiplication of a solution of a scalar `n`-th order complex linear ODE. -/
theorem IsScalarLinearODESolOn.smul {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ : ℂ → ℂ} {U : Set ℂ}
    (c : ℂ) (hψ : IsScalarLinearODESolOn n a ψ U) : IsScalarLinearODESolOn n a (c • ψ) U := by
  refine ⟨fun z hz ↦ analyticAt_const.smul (hψ.1 z hz), fun z hz ↦ ?_⟩
  simp_rw [iteratedDeriv_const_smul_field, smul_eq_mul,
    show ∀ j : Fin n, a j z * (c * iteratedDeriv j.1 ψ z) = c * (a j z * iteratedDeriv j.1 ψ z)
      from fun _ ↦ by ring, ← Finset.mul_sum]
  linear_combination c * hψ.2 z hz

/-- Connected-domain uniqueness for scalar `n`-th order complex linear differential equations on an
open preconnected set `U ⊆ ℂ` with continuous coefficients `a j`. -/
theorem eqOn_of_isPreconnected_scalar_linear_ode {n : ℕ} {U : Set ℂ}
    (hUo : IsOpen U) (hUp : IsPreconnected U) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, ContinuousOn (a j) U) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsScalarLinearODESolOn n a ψ₁ U) (hψ₂ : IsScalarLinearODESolOn n a ψ₂ U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : ∀ j : Fin n, iteratedDeriv j.1 ψ₁ z₀ = iteratedDeriv j.1 ψ₂ z₀) :
    EqOn ψ₁ ψ₂ U := by
  cases n with
  | zero =>
    exact fun z hz ↦ (by simpa using hψ₁.2 z hz : ψ₁ z = 0).trans
      (by simpa using hψ₂.2 z hz : ψ₂ z = 0).symm
  | succ m =>
    have hcomp_cont : ∀ i j : Fin (m + 1),
        ContinuousOn (fun z ↦ companionMatrix (m + 1) a z i j) U := fun i j ↦ by
      by_cases hi : i.1 + 1 < m + 1 <;> simp only [companionMatrix_apply, hi, ↓reduceIte]
      · exact continuousOn_const
      · exact (ha j).neg
    have heq_jet := eqOn_of_isPreconnected_complex_linear_system hUo hUp hcomp_cont
      ((isComplexLinearSystemSolOn_of_isOpen_iff hUo).mpr
        (hasDerivAt_jet_of_scalar_linear_ode hψ₁.1 hψ₁.2))
      ((isComplexLinearSystemSolOn_of_isOpen_iff hUo).mpr
        (hasDerivAt_jet_of_scalar_linear_ode hψ₂.1 hψ₂.2)) hz₀ (funext h0)
    exact fun z hz ↦ by simpa using congr_fun (heq_jet hz) ⟨0, Nat.succ_pos m⟩

/-- Global entire uniqueness for scalar `n`-th order complex linear differential equations on `ℂ`
with continuous coefficients `a j`. -/
theorem eq_of_entire_scalar_linear_ode {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, Continuous (a j)) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsScalarLinearODESolOn n a ψ₁ univ) (hψ₂ : IsScalarLinearODESolOn n a ψ₂ univ)
    {z₀ : ℂ} (h0 : ∀ j : Fin n, iteratedDeriv j.1 ψ₁ z₀ = iteratedDeriv j.1 ψ₂ z₀) : ψ₁ = ψ₂ :=
  funext fun z ↦ eqOn_of_isPreconnected_scalar_linear_ode isOpen_univ isPreconnected_univ
    (fun j ↦ (ha j).continuousOn) hψ₁ hψ₂ (mem_univ z₀) h0 (mem_univ z)

end ConnectedUniqueness

/-! ### 2. Global Entire Cauchy Existence and Solution-Space Equivalences -/

section EntireLinearSystems

/-- Formal Taylor coefficients of the entire vector solution `y(z) = ∑ k, (z - z₀)^k • yc k` of
`y'(z) = A(z) *ᵥ y(z)` with `y(z₀) = y₀` when `A(z) = ∑ k, (z - z₀)^k • Fc k`. -/
private noncomputable def entireVecCoeff {n : ℕ} (Fc : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (y₀ : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0 => y₀
  | k + 1 =>
    (((k + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (k + 1), Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)

private lemma sum_range_half_pow_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hmul : ∑ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ (j + 1) =
        (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range k, ((2 : ℝ)⁻¹) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _
    rw [hmul, pow_zero]; linarith

/-- All-radius Cauchy majorant estimate: if `‖Fc j i l‖ ≤ M * ((2 * r)⁻¹) ^ j` for `r > 0`, then
`‖entireVecCoeff Fc y₀ m i‖ ≤ B₀ * L ^ (min m K) * (r⁻¹) ^ m` where `K = ⌈2 n M r⌉₊` and
`L = max 1 (2 n M r)`. -/
private lemma entireVecCoeff_bound_min {n : ℕ} {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {y₀ : Fin n → ℂ} {r M B₀ : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hy₀ : ∀ i : Fin n, ‖y₀ i‖ ≤ B₀)
    (hFc : ∀ j : ℕ, ∀ i l : Fin n, ‖Fc j i l‖ ≤ M * ((2 * r)⁻¹) ^ j) :
    let C : ℝ := 2 * (n : ℝ) * M * r
    ∀ m : ℕ, ∀ i : Fin n,
      ‖entireVecCoeff Fc y₀ m i‖ ≤ B₀ * (max 1 C) ^ (min m ⌈C⌉₊) * (r⁻¹) ^ m := by
  intro C
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  let K : ℕ := ⌈C⌉₊
  let L : ℝ := max 1 C
  have hL1 : 1 ≤ L := le_max_left 1 C
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hr_inv0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => intro i; simpa [entireVecCoeff] using hy₀ i
    | succ k =>
      intro i
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ‖(Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)) i‖ ≤
            ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) * ((2 : ℝ)⁻¹) ^ j := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hL_mono : L ^ (min (k - j) K) ≤ L ^ (min k K) := pow_le_pow_right₀ hL1 (by omega)
        calc
          ‖(Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)) i‖
              ≤ ∑ l : Fin n, ‖Fc j i l‖ * ‖entireVecCoeff Fc y₀ (k - j) l‖ := by
                simpa [Matrix.mulVec, dotProduct] using
                  norm_sum_le Finset.univ fun l ↦ Fc j i l * entireVecCoeff Fc y₀ (k - j) l
          _ ≤ ∑ _l : Fin n, (M * ((2 * r)⁻¹) ^ j) * (B₀ * L ^ (min k K) * (r⁻¹) ^ (k - j)) := by
                refine Finset.sum_le_sum fun l _ ↦ mul_le_mul (hFc j i l) ?_ (norm_nonneg _)
                  (mul_nonneg hM (pow_nonneg (by positivity) j))
                exact (ih (k - j) (by omega) l).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hL_mono hB₀) (pow_nonneg hr_inv0 _))
          _ = ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) * ((2 : ℝ)⁻¹) ^ j := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have h2r : ((2 * r)⁻¹) ^ j * (r⁻¹) ^ (k - j) = (r⁻¹) ^ k * ((2 : ℝ)⁻¹) ^ j := by
                  rw [mul_inv, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hjk, mul_comm]
                calc
                  (n : ℝ) * (M * ((2 * r)⁻¹) ^ j * (B₀ * L ^ (min k K) * (r⁻¹) ^ (k - j)))
                      = (n : ℝ) * M * B₀ * L ^ (min k K) *
                          (((2 * r)⁻¹) ^ j * (r⁻¹) ^ (k - j)) := by ring
                  _ = ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) * ((2 : ℝ)⁻¹) ^ j := by
                        rw [h2r]; ring
      have hsum_le :
          ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)) i‖ ≤
            2 * ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) := by
        rw [Finset.sum_apply]
        calc
          ‖∑ j ∈ Finset.range (k + 1), (Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)) i‖
              ≤ ∑ j ∈ Finset.range (k + 1),
                  ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) * ((2 : ℝ)⁻¹) ^ j :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
          _ = ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) *
              ∑ j ∈ Finset.range (k + 1), ((2 : ℝ)⁻¹) ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k) := by
                have h2 := sum_range_half_pow_le_two (k + 1)
                nlinarith [show 0 ≤ (n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k by positivity]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hL_step : (C / ((k + 1 : ℕ) : ℝ)) * L ^ (min k K) ≤ L ^ (min (k + 1) K) := by
        by_cases hkK : k < K
        · rw [Nat.min_eq_left hkK.le, Nat.min_eq_left hkK, pow_succ']
          have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          exact mul_le_mul_of_nonneg_right
            ((div_le_self hC0 hk1_ge).trans (le_max_right 1 C)) (pow_nonneg hL0 k)
        · have hKk : K ≤ k := not_lt.mp hkK
          rw [Nat.min_eq_right hKk, Nat.min_eq_right (Nat.le_succ_of_le hKk)]
          have hCK : C ≤ ((k + 1 : ℕ) : ℝ) :=
            (Nat.le_ceil C).trans (by exact_mod_cast Nat.le_succ_of_le hKk)
          simpa using mul_le_mul_of_nonneg_right ((div_le_one hk1_pos).mpr hCK) (pow_nonneg hL0 K)
      calc
        ‖entireVecCoeff Fc y₀ (k + 1) i‖
            = (((k + 1 : ℕ) : ℝ)⁻¹) *
                ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ entireVecCoeff Fc y₀ (k - j)) i‖ := by
              rw [entireVecCoeff, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
                Complex.norm_natCast]
        _ ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (2 * ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k)) := by
              gcongr
        _ = B₀ * ((C / ((k + 1 : ℕ) : ℝ)) * L ^ (min k K)) * (r⁻¹) ^ (k + 1) := by
              have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
              dsimp [C]; rw [pow_succ']
              calc
                (((k + 1 : ℕ) : ℝ)⁻¹) * (2 * ((n : ℝ) * M * B₀ * L ^ (min k K) * (r⁻¹) ^ k))
                    = B₀ * (((2 * (n : ℝ) * M * (r * r⁻¹)) / ((k + 1 : ℕ) : ℝ)) * L ^ (min k K)) *
                        (r⁻¹) ^ k := by rw [hrr]; ring
                _ = B₀ * ((2 * (n : ℝ) * M * r / ((k + 1 : ℕ) : ℝ)) * L ^ (min k K)) *
                        (r⁻¹ * (r⁻¹) ^ k) := by ring
        _ ≤ B₀ * L ^ (min (k + 1) K) * (r⁻¹) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_step hB₀)
                (pow_nonneg hr_inv0 _)

/-- Uniform geometric bound on `entireVecCoeff` at radius `r > 0`. -/
private lemma entireVecCoeff_bound {n : ℕ} {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {y₀ : Fin n → ℂ} {r M B₀ : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hy₀ : ∀ i : Fin n, ‖y₀ i‖ ≤ B₀)
    (hFc : ∀ j : ℕ, ∀ i l : Fin n, ‖Fc j i l‖ ≤ M * ((2 * r)⁻¹) ^ j) :
    let C : ℝ := 2 * (n : ℝ) * M * r
    ∀ m : ℕ, ∀ i : Fin n,
      ‖entireVecCoeff Fc y₀ m i‖ ≤ (B₀ * (max 1 C) ^ ⌈C⌉₊) * (r⁻¹) ^ m := by
  intro C m i
  exact (entireVecCoeff_bound_min hr hM hB₀ hy₀ hFc m i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left 1 C) (Nat.min_le_right m ⌈C⌉₊)) hB₀)
    (pow_nonneg (inv_nonneg.mpr hr.le) m))

/-- Extracting a geometric Cauchy bound `‖c k‖ ≤ M * (R⁻¹) ^ k` from convergence of a scalar
power series `∑ k, R ^ k * c k`. -/
private lemma exists_geom_bound_of_hasSum_pow {c : ℕ → ℂ} {S : ℂ} {R : ℝ} (hR : 0 < R)
    (hs : HasSum (fun k : ℕ ↦ (R : ℂ) ^ k * c k) S) :
    ∃ M ≥ (0 : ℝ), ∀ k : ℕ, ‖c k‖ ≤ M * (R⁻¹) ^ k := by
  have htend : Tendsto (fun k : ℕ ↦ ‖(R : ℂ) ^ k * c k‖) atTop (𝓝 0) := by
    have h0 := hs.summable.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at h0; simpa using h0.norm
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let M : ℝ := 1 + ∑ k ∈ Finset.range K, ‖(R : ℂ) ^ k * c k‖
  refine ⟨M, by positivity, fun k ↦ ?_⟩
  have hterm : ‖(R : ℂ) ^ k * c k‖ ≤ M := by
    by_cases hk : k < K
    · have hle := Finset.single_le_sum (f := fun l ↦ ‖(R : ℂ) ^ l * c l‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hk)
      dsimp [M]; linarith
    · have h1 := hK k (not_lt.mp hk)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.range K, ‖(R : ℂ) ^ l * c l‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      dsimp [M]; linarith
  have hRk_pos : (0 : ℝ) < R ^ k := pow_pos hR k
  have hnorm : R ^ k * ‖c k‖ ≤ M := by
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] using hterm
  calc
    ‖c k‖ = (R ^ k * ‖c k‖) * (R⁻¹) ^ k := by rw [inv_pow]; field_simp [hRk_pos.ne']
    _ ≤ M * (R⁻¹) ^ k := mul_le_mul_of_nonneg_right hnorm (pow_nonneg (inv_nonneg.mpr hR.le) k)

/-- Any global power-series expansion `A(z) = ∑ k, (z - z₀)^k • Fc k` on `ℂ` produces an entire
power-series solution `y(z) = ∑ k, (z - z₀)^k • entireVecCoeff Fc y₀ k` of `y'(z) = A(z) *ᵥ y(z)`
on `ℂ` with `y(z₀) = y₀`. -/
private lemma hasDerivAt_entireVecCoeff_tsum {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ} (y₀ : Fin n → ℂ)
    (hA_sum : ∀ z : ℂ, ∀ i j : Fin n, HasSum (fun k ↦ (z - z₀) ^ k * Fc k i j) (A z i j)) :
    let y : ℂ → Fin n → ℂ := fun z i ↦ ∑' k : ℕ, (z - z₀) ^ k * entireVecCoeff Fc y₀ k i
    y z₀ = y₀ ∧ ∀ z : ℂ, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  let yc := entireVecCoeff Fc y₀
  let y : ℂ → Fin n → ℂ := fun z i ↦ ∑' k : ℕ, (z - z₀) ^ k * yc k i
  have hy_z₀ : y z₀ = y₀ := funext fun i ↦ by
    have hsum : (∑' k : ℕ, (z₀ - z₀) ^ k * yc k i) = (z₀ - z₀) ^ 0 * yc 0 i :=
      tsum_eq_single 0 fun k hk ↦ by simp [zero_pow hk]
    simpa [y, yc, entireVecCoeff] using hsum
  refine ⟨hy_z₀, fun z i ↦ ?_⟩
  let r : ℝ := 2 * (‖z - z₀‖ + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2r_pos : 0 < 2 * r := by positivity
  choose Mij hMij0 hMij using fun i' j' : Fin n ↦ exists_geom_bound_of_hasSum_pow h2r_pos (by
    simpa [add_sub_cancel_left] using hA_sum (z₀ + ((2 * r : ℝ) : ℂ)) i' j')
  let M : ℝ := ∑ i' : Fin n, ∑ j' : Fin n, Mij i' j'
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun i' _ ↦ hMij0 _ i'
  have hFc_b : ∀ k : ℕ, ∀ i' j' : Fin n, ‖Fc k i' j'‖ ≤ M * ((2 * r)⁻¹) ^ k := fun k i' j' ↦ by
    have hle : Mij i' j' ≤ M :=
      (Finset.single_le_sum (fun l _ ↦ hMij0 i' l) (Finset.mem_univ j')).trans
        (Finset.single_le_sum (fun i'' _ ↦ Finset.sum_nonneg fun l _ ↦ hMij0 i'' l)
          (Finset.mem_univ i'))
    exact (hMij i' j' k).trans
      (mul_le_mul_of_nonneg_right hle (pow_nonneg (inv_nonneg.mpr h2r_pos.le) k))
  let B₀ : ℝ := ∑ j' : Fin n, ‖y₀ j'‖
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hy₀_b : ∀ j' : Fin n, ‖y₀ j'‖ ≤ B₀ := fun j' ↦
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j')
  let C : ℝ := 2 * (n : ℝ) * M * r
  let D : ℝ := B₀ * (max 1 C) ^ ⌈C⌉₊
  have hD0 : 0 ≤ D := mul_nonneg hB₀ (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _)
  have hyc_b : ∀ k : ℕ, ∀ j' : Fin n, ‖yc k j'‖ ≤ D * (r⁻¹) ^ k :=
    entireVecCoeff_bound hr_pos hM0 hB₀ hy₀_b hFc_b
  let r' : ℝ := ‖z - z₀‖ + 1 / 2
  have hr'_gt : ‖z - z₀‖ < r' := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := (norm_nonneg _).trans_lt hr'_gt
  let q : ℝ := r' * r⁻¹
  have hq0 : 0 ≤ q := mul_nonneg hr'_pos.le (inv_nonneg.mpr hr_pos.le)
  have hq_lt1 : q < 1 := by
    have h1 : r' < r := by dsimp [r', r]; linarith
    dsimp [q]; rwa [← div_eq_mul_inv, div_lt_one hr_pos]
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) * D * r⁻¹ * q ^ (k - 1)
  have hu_summ : Summable u := by
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).summable
    have h2 : Summable fun k : ℕ ↦ (D * r⁻¹) * ((k + 1 : ℝ) * q ^ k) :=
      ((h1.add (summable_geometric_of_lt_one hq0 hq_lt1)).congr fun k ↦ by ring).mul_left (D * r⁻¹)
    rw [← summable_nat_add_iff 1]; exact h2.congr fun k ↦ by simp [u]; ring
  have hterm_d : ∀ (k : ℕ) (w : ℂ), w ∈ ball z₀ r' → HasDerivAt (fun ζ : ℂ ↦ (ζ - z₀) ^ k * yc k i)
      ((k : ℂ) * (w - z₀) ^ (k - 1) * yc k i) w := fun k w _ ↦ by
    simpa [mul_assoc] using (((hasDerivAt_id w).sub_const z₀).pow k).mul_const (yc k i)
  have hterm_b : ∀ (k : ℕ) (w : ℂ), w ∈ ball z₀ r' →
      ‖(k : ℂ) * (w - z₀) ^ (k - 1) * yc k i‖ ≤ u k := by
    intro k w hw; cases k with
    | zero => simp [u]
    | succ l =>
      have hw_le : ‖w - z₀‖ ≤ r' := (by simpa [mem_ball, dist_eq_norm] using hw : ‖w - z₀‖ < r').le
      calc
        ‖((l + 1 : ℕ) : ℂ) * (w - z₀) ^ l * yc (l + 1) i‖
            = ((l + 1 : ℕ) : ℝ) * ‖w - z₀‖ ^ l * ‖yc (l + 1) i‖ := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ((l + 1 : ℕ) : ℝ) * r' ^ l * (D * (r⁻¹) ^ (l + 1)) := by
              have := hD0; gcongr; exact hyc_b (l + 1) i
        _ = u (l + 1) := by simp only [u, q, Nat.add_sub_cancel, mul_pow, pow_succ']; ring
  have hg0 : Summable fun k : ℕ ↦ (z₀ - z₀) ^ k * yc k i :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
    (convex_ball z₀ r').isPreconnected hterm_d hterm_b (Metric.mem_ball_self hr'_pos) hg0
    (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  have hz_q : ‖z - z₀‖ * r⁻¹ < 1 :=
    (mul_lt_mul_of_pos_right hr'_gt (inv_pos.mpr hr_pos)).trans hq_lt1
  have h2r_le : (2 * r)⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos (by linarith)
  have hA_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - z₀) ^ k * Fc k i l‖ := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc
        ‖(z - z₀) ^ k * Fc k i l‖ = ‖z - z₀‖ ^ k * ‖Fc k i l‖ := by simp
        _ ≤ ‖z - z₀‖ ^ k * (M * ((2 * r)⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (hFc_b k i l) (by positivity)
        _ ≤ ‖z - z₀‖ ^ k * (M * (r⁻¹) ^ k) := by gcongr
        _ = M * (‖z - z₀‖ * r⁻¹) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hz_q).mul_left M)
  have hyc_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - z₀) ^ k * yc k l‖ := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc
        ‖(z - z₀) ^ k * yc k l‖ = ‖z - z₀‖ ^ k * ‖yc k l‖ := by simp
        _ ≤ ‖z - z₀‖ ^ k * (D * (r⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (hyc_b k l) (by positivity)
        _ = D * (‖z - z₀‖ * r⁻¹) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hz_q).mul_left D)
  have hshift : (∑' k : ℕ, (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k * yc (k + 1) i := by
    have hsumm : Summable fun k : ℕ ↦ (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i :=
      Summable.of_norm_bounded hu_summ fun k ↦
        hterm_b k z (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    rw [hsumm.tsum_eq_zero_add]; simp
  have hterm_eq : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k * yc (k + 1) i =
      ∑ l : Fin n, ∑ j ∈ Finset.range (k + 1),
        ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l) := by
    intro k
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [yc, entireVecCoeff, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    have hcancel : ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k *
        (((k + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l) =
        (z - z₀) ^ k * ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l := by
      field_simp [hk1_ne]
    rw [hcancel, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (z - z₀) ^ k = (z - z₀) ^ j * (z - z₀) ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le hjk]]; ring
  have hcauchy : ∀ l : Fin n, (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l)) =
      A z i l * ∑' k : ℕ, (z - z₀) ^ k * yc k l := fun l ↦ by
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hA_abs l) (hyc_abs l),
      (hA_sum z i l).tsum_eq]
  have hsumm_c : ∀ l : Fin n, Summable fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
      ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l) :=
    fun l ↦ (hasSum_sum_range_mul_of_summable_norm (hA_abs l) (hyc_abs l)).summable
  have hderiv_eq : (∑' k : ℕ, (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i) = (A z *ᵥ y z) i := by
    rw [hshift]; simp_rw [hterm_eq]; rw [Summable.tsum_finsetSum (fun l _ ↦ hsumm_c l)]
    simp_rw [hcauchy]; simp [y, Matrix.mulVec, dotProduct]
  rwa [hderiv_eq] at hderiv_tsum

/-- Global entire Cauchy existence for `n × n` holomorphic linear differential systems: if `A` is
entrywise entire (`AnalyticOnNhd ℂ · Set.univ`), then for every base point `z₀ : ℂ` and initial
vector `y₀ : Fin n → ℂ` there exists an entire vector map `y : ℂ → Fin n → ℂ` solving
`y'(z) = A(z) *ᵥ y(z)` on `ℂ` with `y z₀ = y₀`. -/
theorem exists_entire_complex_linear_system {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) (z₀ : ℂ) (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) univ) ∧
      IsComplexLinearSystemSolOn n A y univ := by
  let Fc : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun k ↦ Matrix.of fun i j ↦ cauchyPowerSeries (fun z ↦ A z i j) z₀ 1 k (fun _ ↦ 1)
  have hA_sum : ∀ z : ℂ, ∀ i j : Fin n, HasSum (fun k ↦ (z - z₀) ^ k * Fc k i j) (A z i j) := by
    intro z i j
    have hd : Differentiable ℂ (fun w ↦ A w i j) :=
      Complex.analyticOnNhd_univ_iff_differentiable.mp (hA i j)
    convert (hd.hasFPowerSeriesOnBall z₀ (R := 1) zero_lt_one).hasSum_sub (by simp) using 1
    ext k
    have h1 : (fun _ : Fin k ↦ z - z₀) = fun _ : Fin k ↦ (z - z₀) • (1 : ℂ) := by ext _; simp
    simp [Fc, h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, smul_eq_mul]
  obtain ⟨hy₀, hy_deriv⟩ := hasDerivAt_entireVecCoeff_tsum y₀ hA_sum
  exact ⟨_, hy₀, fun i ↦ Complex.analyticOnNhd_univ_iff_differentiable.mpr fun z ↦
    (hy_deriv z i).differentiableAt,
    (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_univ).mpr fun z _ i ↦ hy_deriv z i⟩

/-- The `ℂ`-submodule of global solutions `y : ℂ → Fin n → ℂ` of `y'(z) = A(z) *ᵥ y(z)` on `ℂ`. -/
def entireSystemSolSubmodule (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (ℂ → Fin n → ℂ) where
  carrier := {y | IsComplexLinearSystemSolOn n A y univ}
  zero_mem' := by exact IsComplexLinearSystemSolOn.zero n A univ
  add_mem' hy₁ hy₂ := by exact hy₁.add hy₂
  smul_mem' c _ hy := by exact hy.smul c

/-- Carrier characterization of `PaperLib.ODE.entireSystemSolSubmodule`. -/
theorem entireSystemSolSubmodule_def (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    (entireSystemSolSubmodule n A : Set (ℂ → Fin n → ℂ)) =
      {y | IsComplexLinearSystemSolOn n A y univ} := by rfl

@[simp, grind =]
theorem mem_entireSystemSolSubmodule_iff {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} :
    y ∈ entireSystemSolSubmodule n A ↔ IsComplexLinearSystemSolOn n A y univ := by rfl

/-- Every global solution `y ∈ PaperLib.ODE.entireSystemSolSubmodule n A` is entrywise entire
on `ℂ`. -/
theorem analyticOnNhd_of_mem_entireSystemSolSubmodule {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} (hy : y ∈ entireSystemSolSubmodule n A) (i : Fin n) :
    AnalyticOnNhd ℂ (fun z ↦ y z i) univ := by
  have hd := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_univ).mp hy
  exact Complex.analyticOnNhd_univ_iff_differentiable.mpr fun z ↦
    (hd z (mem_univ z) i).differentiableAt

/-- Initial-value evaluation `y ↦ y z₀` is a `ℂ`-linear isomorphism from
`PaperLib.ODE.entireSystemSolSubmodule n A` onto `Fin n → ℂ` whenever `A` is entrywise entire. -/
noncomputable def entireSystemEvalEquiv (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) (z₀ : ℂ) :
    entireSystemSolSubmodule n A ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun y := y.1 z₀
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun y₀ := ⟨Classical.choose (exists_entire_complex_linear_system hA z₀ y₀),
    by exact (Classical.choose_spec (exists_entire_complex_linear_system hA z₀ y₀)).2.2⟩
  left_inv y := by
    apply Subtype.ext
    have hspec := Classical.choose_spec (exists_entire_complex_linear_system hA z₀ (y.1 z₀))
    exact eq_of_entire_complex_linear_system
      (fun i j ↦ (Complex.analyticOnNhd_univ_iff_differentiable.mp (hA i j)).continuous)
      hspec.2.2 y.2 hspec.1
  right_inv y₀ := by exact (Classical.choose_spec (exists_entire_complex_linear_system hA z₀ y₀)).1

@[simp, grind =]
theorem entireSystemEvalEquiv_apply {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) (z₀ : ℂ)
    (y : entireSystemSolSubmodule n A) : entireSystemEvalEquiv n A hA z₀ y = y.1 z₀ := by rfl

@[simp, grind =]
theorem entireSystemEvalEquiv_symm_apply_eval {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) (z₀ : ℂ) (y₀ : Fin n → ℂ) :
    ((entireSystemEvalEquiv n A hA z₀).symm y₀).1 z₀ = y₀ :=
  (entireSystemEvalEquiv n A hA z₀).apply_symm_apply y₀

/-- `PaperLib.ODE.entireSystemSolSubmodule n A` is a finitely generated `ℂ`-module when `A` is
entire. -/
theorem module_finite_entireSystemSolSubmodule {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) :
    Module.Finite ℂ (entireSystemSolSubmodule n A) :=
  Module.Finite.equiv (entireSystemEvalEquiv n A hA 0).symm

/-- `PaperLib.ODE.entireSystemSolSubmodule n A` is a free `ℂ`-module when `A` is entire. -/
theorem module_free_entireSystemSolSubmodule {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) :
    Module.Free ℂ (entireSystemSolSubmodule n A) :=
  Module.Free.of_equiv (entireSystemEvalEquiv n A hA 0).symm

/-- The complex solution space `PaperLib.ODE.entireSystemSolSubmodule n A` of an `n × n` entire
linear differential system has `ℂ`-dimension `n`. -/
theorem finrank_entireSystemSolSubmodule {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) univ) :
    Module.finrank ℂ (entireSystemSolSubmodule n A) = n := by
  rw [(entireSystemEvalEquiv n A hA 0).finrank_eq, Module.finrank_fin_fun]

/-- Global entire Cauchy existence for scalar `n`-th order linear differential equations (`1 ≤ n`)
with entire coefficients `a j`. -/
theorem exists_entire_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) (z₀ : ℂ) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ, IsScalarLinearODESolOn n a ψ univ ∧
      ∀ j : Fin n, iteratedDeriv j.1 ψ z₀ = v₀ j := by
  have hcomp_ana : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ companionMatrix n a z i j) univ :=
    fun i j ↦ by
      by_cases hi : i.1 + 1 < n <;> simp only [companionMatrix_apply, hi, ↓reduceIte]
      · exact analyticOnNhd_const
      · exact (ha j).neg
  obtain ⟨y, hy₀, hy_ana, hy_sol⟩ := exists_entire_complex_linear_system hcomp_ana z₀ v₀
  have hy_deriv := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_univ).mp hy_sol
  let ψ : ℂ → ℂ := fun z ↦ y z ⟨0, hn⟩
  have hjet : ∀ (k : ℕ) (hk : k < n), ∀ z : ℂ, iteratedDeriv k ψ z = y z ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _ z; simp [ψ]
    | succ k ih =>
      intro hk z
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [iteratedDeriv_succ, funext (ih hk'), (hy_deriv z (mem_univ z) ⟨k, hk'⟩).deriv,
        companionMatrix_mulVec_apply_of_lt a z (y z) hk]
  refine ⟨ψ, ⟨hy_ana ⟨0, hn⟩, ?_⟩, fun j ↦ by rw [hjet j.1 j.2 z₀, hy₀]⟩
  intro z _
  let m : ℕ := n - 1
  have hm_lt : m < n := Nat.sub_lt hn zero_lt_one
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  have hnot_lt : ¬ ((⟨m, hm_lt⟩ : Fin n).1 + 1 < n) := by simp [hm_succ]
  have hm_eq : iteratedDeriv (m + 1) ψ z = -∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z := by
    rw [iteratedDeriv_succ, funext (hjet m hm_lt), (hy_deriv z (mem_univ z) ⟨m, hm_lt⟩).deriv,
      companionMatrix_mulVec_apply_of_not_lt a z (y z) hnot_lt]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j.1 j.2 z]
  rw [hm_succ] at hm_eq; rw [hm_eq, neg_add_cancel]

/-- The `ℂ`-submodule of entire solutions `ψ : ℂ → ℂ` of the scalar `n`-th order linear ODE
`ψ^{(n)}(z) + ∑ j : Fin n, a j z * ψ^{(j)}(z) = 0` on `ℂ`. -/
def entireScalarSolSubmodule (n : ℕ) (a : Fin n → ℂ → ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {ψ | IsScalarLinearODESolOn n a ψ univ}
  zero_mem' := by exact IsScalarLinearODESolOn.zero n a univ
  add_mem' hψ₁ hψ₂ := by exact hψ₁.add hψ₂
  smul_mem' c _ hψ := by exact hψ.smul c

/-- Carrier characterization of `PaperLib.ODE.entireScalarSolSubmodule`. -/
theorem entireScalarSolSubmodule_def (n : ℕ) (a : Fin n → ℂ → ℂ) :
    (entireScalarSolSubmodule n a : Set (ℂ → ℂ)) = {ψ | IsScalarLinearODESolOn n a ψ univ} := by rfl

@[simp, grind =]
theorem mem_entireScalarSolSubmodule_iff {n : ℕ} {a : Fin n → ℂ → ℂ} {ψ : ℂ → ℂ} :
    ψ ∈ entireScalarSolSubmodule n a ↔ IsScalarLinearODESolOn n a ψ univ := by rfl

/-- Jet evaluation `ψ ↦ (ψ(z₀), ψ'(z₀), ..., ψ^{(n-1)}(z₀))` is a `ℂ`-linear isomorphism from
`PaperLib.ODE.entireScalarSolSubmodule n a` onto `Fin n → ℂ` for all `n : ℕ` when `a` is entire. -/
noncomputable def entireScalarJetEquiv (n : ℕ) (a : Fin n → ℂ → ℂ)
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) (z₀ : ℂ) :
    entireScalarSolSubmodule n a ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun ψ j := iteratedDeriv j.1 ψ.1 z₀
  map_add' ψ₁ ψ₂ := by
    exact funext fun j ↦ iteratedDeriv_add
      ((ψ₁.2.1 z₀ (mem_univ z₀)).contDiffAt (n := j.1))
      ((ψ₂.2.1 z₀ (mem_univ z₀)).contDiffAt (n := j.1))
  map_smul' c ψ := by exact funext fun j ↦ by simp [iteratedDeriv_const_smul_field]
  invFun v₀ := if hn : 1 ≤ n then
    ⟨Classical.choose (exists_entire_scalar_linear_ode hn ha z₀ v₀),
      by exact (Classical.choose_spec (exists_entire_scalar_linear_ode hn ha z₀ v₀)).1⟩ else 0
  left_inv ψ := by
    apply Subtype.ext
    have ha_cont : ∀ j : Fin n, Continuous (a j) := fun j ↦
      (Complex.analyticOnNhd_univ_iff_differentiable.mp (ha j)).continuous
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      have hspec := Classical.choose_spec
        (exists_entire_scalar_linear_ode hn ha z₀ (fun j ↦ iteratedDeriv j.1 ψ.1 z₀))
      exact eq_of_entire_scalar_linear_ode ha_cont hspec.1 ψ.2 hspec.2
    · simp only [hn, ↓reduceDIte, Submodule.coe_zero]
      exact eq_of_entire_scalar_linear_ode (z₀ := z₀) ha_cont (IsScalarLinearODESolOn.zero n a univ)
        ψ.2 fun j ↦ (hn (Nat.one_le_of_lt j.2)).elim
  right_inv v₀ := by
    by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact funext (Classical.choose_spec (exists_entire_scalar_linear_ode hn ha z₀ v₀)).2
    · ext j; exact (hn (Nat.one_le_of_lt j.2)).elim

@[simp, grind =]
theorem entireScalarJetEquiv_apply {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) (z₀ : ℂ)
    (ψ : entireScalarSolSubmodule n a) (j : Fin n) :
    entireScalarJetEquiv n a ha z₀ ψ j = iteratedDeriv j.1 ψ.1 z₀ := by rfl

@[simp, grind =]
theorem entireScalarJetEquiv_symm_iteratedDeriv {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) (z₀ : ℂ) (v₀ : Fin n → ℂ) (j : Fin n) :
    iteratedDeriv j.1 ((entireScalarJetEquiv n a ha z₀).symm v₀).1 z₀ = v₀ j :=
  congr_fun ((entireScalarJetEquiv n a ha z₀).apply_symm_apply v₀) j

/-- `PaperLib.ODE.entireScalarSolSubmodule n a` is a finitely generated `ℂ`-module when `a` is
entire. -/
theorem module_finite_entireScalarSolSubmodule {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) :
    Module.Finite ℂ (entireScalarSolSubmodule n a) :=
  Module.Finite.equiv (entireScalarJetEquiv n a ha 0).symm

/-- `PaperLib.ODE.entireScalarSolSubmodule n a` is a free `ℂ`-module when `a` is entire. -/
theorem module_free_entireScalarSolSubmodule {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) :
    Module.Free ℂ (entireScalarSolSubmodule n a) :=
  Module.Free.of_equiv (entireScalarJetEquiv n a ha 0).symm

/-- The entire solution space `PaperLib.ODE.entireScalarSolSubmodule n a` of a scalar `n`-th
order linear differential equation with entire coefficients has `ℂ`-dimension `n`. -/
theorem finrank_entireScalarSolSubmodule {n : ℕ} {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) univ) :
    Module.finrank ℂ (entireScalarSolSubmodule n a) = n := by
  rw [(entireScalarJetEquiv n a ha 0).finrank_eq, Module.finrank_fin_fun]

end EntireLinearSystems

/-! ### 3. Parametric Regularity and Lebesgue-a.e. Nonvanishing -/

section ParametricRegularity

/-- Taylor coefficient of an entire scalar function `g : ℂ → ℂ` at `z₀`. -/
private noncomputable def entireScalarTaylorCoeff (g : ℂ → ℂ) (z₀ : ℂ) (k : ℕ) : ℂ :=
  cauchyPowerSeries g z₀ 1 k (fun _ ↦ 1)

private lemma hasSum_entireScalarTaylorCoeff {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    (z₀ z : ℂ) : HasSum (fun k : ℕ ↦ (z - z₀) ^ k * entireScalarTaylorCoeff g z₀ k) (g z) := by
  have hd : Differentiable ℂ g := Complex.analyticOnNhd_univ_iff_differentiable.mp hg
  convert (hd.hasFPowerSeriesOnBall z₀ (R := 1) zero_lt_one).hasSum_sub (by simp) using 1
  ext k
  have h1 : (fun _ : Fin k ↦ z - z₀) = fun _ : Fin k ↦ (z - z₀) • (1 : ℂ) := by ext _; simp
  simp [entireScalarTaylorCoeff, h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
    smul_eq_mul]

/-- Identification of `(entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)` with the explicit
parametric power series at `z₁` when `A p z = ∑ l, g l z • c l p`. -/
private lemma param_entireSystemEvalEquiv_symm_eq_tsum {P : Type*} {n m : ℕ}
    {A : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ p : P, ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A p z i j) univ)
    {g : Fin m → ℂ → ℂ} {c : Fin m → P → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ l : Fin m, AnalyticOnNhd ℂ (g l) univ)
    (hA_decomp : ∀ p : P, ∀ z : ℂ, A p z = ∑ l : Fin m, g l z • c l p)
    (y₀ : P → Fin n → ℂ) (z₀ z₁ : ℂ) (p : P) (i : Fin n) :
    ((entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)).1 z₁ i =
      ∑' k : ℕ, (z₁ - z₀) ^ k *
        entireVecCoeff (fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l p)
          (y₀ p) k i := by
  let Fc : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l p
  have hA_sum : ∀ z : ℂ, ∀ i' j' : Fin n,
      HasSum (fun k ↦ (z - z₀) ^ k * Fc k i' j') (A p z i' j') := by
    intro z i' j'; rw [hA_decomp p z, Matrix.sum_apply]
    have hterm : ∀ l : Fin m,
        HasSum (fun k ↦ (z - z₀) ^ k * (entireScalarTaylorCoeff (g l) z₀ k * c l p i' j'))
          (g l z * c l p i' j') := fun l ↦ by
      simpa [mul_assoc] using (hasSum_entireScalarTaylorCoeff (hg l) z₀ z).mul_right (c l p i' j')
    convert hasSum_sum (s := Finset.univ) (fun l _ ↦ hterm l) using 1
    ext k; simp [Fc, Matrix.sum_apply, Finset.mul_sum]
  obtain ⟨hy₀_eq, hy_deriv⟩ := hasDerivAt_entireVecCoeff_tsum (y₀ p) hA_sum
  have heq := eq_of_entire_complex_linear_system
    (fun i' j' ↦ (Complex.analyticOnNhd_univ_iff_differentiable.mp (hA p i' j')).continuous)
    ((entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)).2
    ((isComplexLinearSystemSolOn_of_isOpen_iff isOpen_univ).mpr fun z _ j ↦ hy_deriv z j)
    ((entireSystemEvalEquiv_symm_apply_eval (hA p) z₀ (y₀ p)).trans hy₀_eq.symm)
  exact congr_fun (congr_fun heq z₁) i

/-- Uniform geometric domination on a parameter subset `V ⊆ P` where `c` and `y₀` are bounded. -/
private lemma exists_uniform_geom_bound_param {P : Type*} {n m : ℕ}
    {g : Fin m → ℂ → ℂ} {c : Fin m → P → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ l : Fin m, AnalyticOnNhd ℂ (g l) univ) {y₀ : P → Fin n → ℂ} {V : Set P} {Cc B₀ : ℝ}
    (hCc0 : 0 ≤ Cc) (hB₀ : 0 ≤ B₀)
    (hc_b : ∀ p ∈ V, ∀ l : Fin m, ∀ i' j' : Fin n, ‖c l p i' j'‖ ≤ Cc)
    (hy₀_b : ∀ p ∈ V, ∀ j' : Fin n, ‖y₀ p j'‖ ≤ B₀) (z₀ z₁ : ℂ) (i : Fin n) :
    ∃ D ≥ (0 : ℝ), ∀ k : ℕ, ∀ p ∈ V,
      ‖(z₁ - z₀) ^ k *
        entireVecCoeff (fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l p)
          (y₀ p) k i‖ ≤ D * ((2 : ℝ)⁻¹) ^ k := by
  let r : ℝ := 2 * (‖z₁ - z₀‖ + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2r_pos : 0 < 2 * r := by positivity
  choose Mg hMg0 hMg using fun l : Fin m ↦ exists_geom_bound_of_hasSum_pow h2r_pos (by
    simpa [add_sub_cancel_left] using
      hasSum_entireScalarTaylorCoeff (hg l) z₀ (z₀ + ((2 * r : ℝ) : ℂ)))
  let M : ℝ := ∑ l : Fin m, Mg l * Cc
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun l _ ↦ mul_nonneg (hMg0 l) hCc0
  let C : ℝ := 2 * (n : ℝ) * M * r
  let D : ℝ := B₀ * (max 1 C) ^ ⌈C⌉₊
  have hD0 : 0 ≤ D := mul_nonneg hB₀ (pow_nonneg (zero_le_one.trans (le_max_left 1 C)) _)
  refine ⟨D, hD0, fun k p hp ↦ ?_⟩
  have hFc_p : ∀ j : ℕ, ∀ i' j' : Fin n,
      ‖(∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ j • c l p) i' j'‖ ≤
        M * ((2 * r)⁻¹) ^ j := fun j i' j' ↦ by
    rw [Matrix.sum_apply]
    calc
      ‖∑ l : Fin m, (entireScalarTaylorCoeff (g l) z₀ j • c l p) i' j'‖
          ≤ ∑ l : Fin m, ‖entireScalarTaylorCoeff (g l) z₀ j‖ * ‖c l p i' j'‖ := by
            simpa [Matrix.smul_apply, smul_eq_mul] using norm_sum_le Finset.univ
              fun l ↦ entireScalarTaylorCoeff (g l) z₀ j * c l p i' j'
      _ ≤ ∑ l : Fin m, (Mg l * ((2 * r)⁻¹) ^ j) * Cc :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul (hMg l j) (hc_b p hp l i' j') (norm_nonneg _)
              (mul_nonneg (hMg0 l) (pow_nonneg (inv_nonneg.mpr h2r_pos.le) j))
      _ = M * ((2 * r)⁻¹) ^ j := by
            dsimp [M]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hyc_k := entireVecCoeff_bound hr_pos hM0 hB₀ (hy₀_b p hp) hFc_p k i
  have hzr : ‖z₁ - z₀‖ * r⁻¹ ≤ (2 : ℝ)⁻¹ := by
    have h1 : ‖z₁ - z₀‖ ≤ r / 2 := by dsimp [r]; linarith
    have h2 : (r / 2) * r⁻¹ = (2 : ℝ)⁻¹ := by field_simp [hr_pos.ne']
    exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr_pos.le)).trans_eq h2
  calc
    ‖(z₁ - z₀) ^ k *
        entireVecCoeff (fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l p)
          (y₀ p) k i‖
        ≤ ‖z₁ - z₀‖ ^ k * (D * (r⁻¹) ^ k) := by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left hyc_k (pow_nonneg (norm_nonneg _) k)
    _ = D * (‖z₁ - z₀‖ * r⁻¹) ^ k := by rw [mul_pow]; ring
    _ ≤ D * ((2 : ℝ)⁻¹) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hzr k) hD0

/-- Parametric continuity of global entire solutions: if `A p z = ∑ l : Fin m, g l z • c l p`
with `g l` entire on `ℂ` and `c l`, `y₀` entrywise continuous on a topological space `P`, then
`p ↦ ((entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)).1 z₁ i` is continuous on `P`. -/
theorem continuous_eval_of_param_entire_complex_linear_system
    {P : Type*} [TopologicalSpace P] {n m : ℕ} {A : P → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ p : P, ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A p z i j) univ)
    {g : Fin m → ℂ → ℂ} {c : Fin m → P → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ l : Fin m, AnalyticOnNhd ℂ (g l) univ)
    (hc : ∀ l : Fin m, ∀ i j : Fin n, Continuous (fun p ↦ c l p i j))
    (hA_decomp : ∀ p : P, ∀ z : ℂ, A p z = ∑ l : Fin m, g l z • c l p)
    {y₀ : P → Fin n → ℂ} (hy₀ : ∀ i : Fin n, Continuous (fun p ↦ y₀ p i))
    (z₀ z₁ : ℂ) (i : Fin n) :
    Continuous (fun p ↦ ((entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)).1 z₁ i) := by
  let coeff (p : P) (k : ℕ) : Fin n → ℂ :=
    entireVecCoeff (fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l p) (y₀ p) k
  have hcoeff_cont : ∀ k : ℕ, ∀ j : Fin n, Continuous (fun p ↦ coeff p k j) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => intro j; simpa [coeff, entireVecCoeff] using hy₀ j
      | succ s =>
        intro j
        simp only [coeff, entireVecCoeff, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec,
          dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine continuous_const.mul (continuous_finsetSum _ fun r _hr ↦ ?_)
        refine continuous_finsetSum _ fun j' _ ↦ ?_
        exact (continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hc l j j')).mul
          (ih (s - r) (by omega) j')
  rw [show (fun p ↦ ((entireSystemEvalEquiv n (A p) (hA p) z₀).symm (y₀ p)).1 z₁ i) =
      fun p ↦ ∑' k : ℕ, (z₁ - z₀) ^ k * coeff p k i from
      funext fun p ↦ param_entireSystemEvalEquiv_symm_eq_tsum hA hg hA_decomp y₀ z₀ z₁ p i,
    continuous_iff_continuousAt]
  intro p₀
  let Vc : Set P := ⋂ l : Fin m, ⋂ i' : Fin n, ⋂ j' : Fin n,
    (fun p ↦ c l p i' j') ⁻¹' ball (c l p₀ i' j') 1
  let Vy : Set P := ⋂ j' : Fin n, (fun p ↦ y₀ p j') ⁻¹' ball (y₀ p₀ j') 1
  let V : Set P := Vc ∩ Vy
  have hV_open : IsOpen V :=
    (isOpen_iInter_of_finite fun l ↦ isOpen_iInter_of_finite fun i' ↦
      isOpen_iInter_of_finite fun j' ↦ isOpen_ball.preimage (hc l i' j')).inter
      (isOpen_iInter_of_finite fun j' ↦ isOpen_ball.preimage (hy₀ j'))
  have hp₀ : p₀ ∈ V := ⟨by simp [Vc], by simp [Vy]⟩
  let fc : Fin m → Fin n → Fin n → ℝ := fun l i' j' ↦ ‖c l p₀ i' j'‖ + 1
  have hfc0 : ∀ l i' j', 0 ≤ fc l i' j' := fun _ _ _ ↦ by dsimp [fc]; positivity
  let Cc : ℝ := ∑ l : Fin m, ∑ i' : Fin n, ∑ j' : Fin n, fc l i' j'
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun l _ ↦
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hfc0 l i' j'
  have hc_b : ∀ p ∈ V, ∀ l : Fin m, ∀ i' j' : Fin n, ‖c l p i' j'‖ ≤ Cc := fun p hp l i' j' ↦ by
    have hmem : c l p i' j' ∈ ball (c l p₀ i' j') 1 := by
      have h1 := hp.1; simp only [Vc, mem_iInter, mem_preimage] at h1; exact h1 l i' j'
    rw [mem_ball, dist_eq_norm] at hmem
    have hloc : ‖c l p i' j'‖ ≤ fc l i' j' := by
      dsimp [fc]; linarith [norm_sub_norm_le (c l p i' j') (c l p₀ i' j')]
    exact hloc.trans ((Finset.single_le_sum (f := fun j'' ↦ fc l i' j'')
        (fun j'' _ ↦ hfc0 l i' j'') (Finset.mem_univ j')).trans
      ((Finset.single_le_sum (f := fun i'' ↦ ∑ j'' : Fin n, fc l i'' j'')
        (fun i'' _ ↦ Finset.sum_nonneg fun j'' _ ↦ hfc0 l i'' j'') (Finset.mem_univ i')).trans
        (Finset.single_le_sum (f := fun l' ↦ ∑ i'' : Fin n, ∑ j'' : Fin n, fc l' i'' j'')
          (fun l' _ ↦ Finset.sum_nonneg fun i'' _ ↦ Finset.sum_nonneg fun j'' _ ↦ hfc0 l' i'' j'')
          (Finset.mem_univ l))))
  let fy : Fin n → ℝ := fun j' ↦ ‖y₀ p₀ j'‖ + 1
  have hfy0 : ∀ j', 0 ≤ fy j' := fun _ ↦ by dsimp [fy]; positivity
  let B₀ : ℝ := ∑ j' : Fin n, fy j'
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j' _ ↦ hfy0 j'
  have hy₀_b : ∀ p ∈ V, ∀ j' : Fin n, ‖y₀ p j'‖ ≤ B₀ := fun p hp j' ↦ by
    have hmem : y₀ p j' ∈ ball (y₀ p₀ j') 1 := by
      have h2 := hp.2; simp only [Vy, mem_iInter, mem_preimage] at h2; exact h2 j'
    rw [mem_ball, dist_eq_norm] at hmem
    have hloc : ‖y₀ p j'‖ ≤ fy j' := by
      dsimp [fy]; linarith [norm_sub_norm_le (y₀ p j') (y₀ p₀ j')]
    exact hloc.trans (Finset.single_le_sum (f := fy) (fun j'' _ ↦ hfy0 j'') (Finset.mem_univ j'))
  obtain ⟨D, _, hD_bound⟩ := exists_uniform_geom_bound_param hg hCc0 hB₀ hc_b hy₀_b z₀ z₁ i
  exact (continuousOn_tsum (fun k ↦ (continuous_const.mul (hcoeff_cont k i)).continuousOn)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left D)
    hD_bound).continuousAt (hV_open.mem_nhds hp₀)

/-- Parametric holomorphy of global entire solutions: if `A w z = ∑ l : Fin m, g l z • c l w`
with `g l` entire in `z` and `c l`, `y₀` complex-differentiable in `w ∈ ℂ`, then
`w ↦ ((entireSystemEvalEquiv n (A w) (hA w) z₀).symm (y₀ w)).1 z₁ i` is entire (`Differentiable ℂ`)
on `ℂ`. -/
theorem differentiable_eval_of_entire_param_complex_linear_system {n m : ℕ}
    {A : ℂ → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ w : ℂ, ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A w z i j) univ)
    {g : Fin m → ℂ → ℂ} {c : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ l : Fin m, AnalyticOnNhd ℂ (g l) univ)
    (hc : ∀ l : Fin m, ∀ i j : Fin n, Differentiable ℂ (fun w ↦ c l w i j))
    (hA_decomp : ∀ w z : ℂ, A w z = ∑ l : Fin m, g l z • c l w)
    {y₀ : ℂ → Fin n → ℂ} (hy₀ : ∀ i : Fin n, Differentiable ℂ (fun w ↦ y₀ w i))
    (z₀ z₁ : ℂ) (i : Fin n) :
    Differentiable ℂ (fun w ↦ ((entireSystemEvalEquiv n (A w) (hA w) z₀).symm (y₀ w)).1 z₁ i) := by
  let coeff (w : ℂ) (k : ℕ) : Fin n → ℂ :=
    entireVecCoeff (fun k ↦ ∑ l : Fin m, entireScalarTaylorCoeff (g l) z₀ k • c l w) (y₀ w) k
  have hcoeff_diff : ∀ k : ℕ, ∀ j : Fin n, Differentiable ℂ (fun w ↦ coeff w k j) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => intro j; simpa [coeff, entireVecCoeff] using hy₀ j
      | succ s =>
        intro j
        simp only [coeff, entireVecCoeff, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec,
          dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Differentiable.const_mul (Differentiable.fun_sum fun r _hr ↦ ?_) _
        refine Differentiable.fun_sum fun j' _ ↦ ?_
        exact (Differentiable.fun_sum fun l _ ↦ Differentiable.const_mul (hc l j j') _).mul
          (ih (s - r) (by omega) j')
  rw [show (fun w ↦ ((entireSystemEvalEquiv n (A w) (hA w) z₀).symm (y₀ w)).1 z₁ i) =
      fun w ↦ ∑' k : ℕ, (z₁ - z₀) ^ k * coeff w k i from
      funext fun w ↦ param_entireSystemEvalEquiv_symm_eq_tsum hA hg hA_decomp y₀ z₀ z₁ w i]
  intro w₀
  have hK : IsCompact (closedBall w₀ 1) := isCompact_closedBall w₀ 1
  choose C_lij hC_lij using fun (l : Fin m) (i' j' : Fin n) ↦
    hK.exists_bound_of_continuousOn ((hc l i' j').continuous.norm.continuousOn)
  choose B_j hB_j using fun (j' : Fin n) ↦
    hK.exists_bound_of_continuousOn ((hy₀ j').continuous.norm.continuousOn)
  let Cc : ℝ := ∑ l : Fin m, ∑ i' : Fin n, ∑ j' : Fin n, max 0 (C_lij l i' j')
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hc_b : ∀ w ∈ ball w₀ 1, ∀ l : Fin m, ∀ i' j' : Fin n, ‖c l w i' j'‖ ≤ Cc :=
    fun w hw l i' j' ↦ by
      have h1 := hC_lij l i' j' w (ball_subset_closedBall hw)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact (h1.trans (le_max_right 0 _)).trans
        ((Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ j')).trans
          ((Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
            (Finset.mem_univ i')).trans
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ l))))
  let B₀ : ℝ := ∑ j' : Fin n, max 0 (B_j j')
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hy₀_b : ∀ w ∈ ball w₀ 1, ∀ j' : Fin n, ‖y₀ w j'‖ ≤ B₀ := fun w hw j' ↦ by
    have h1 := hB_j j' w (ball_subset_closedBall hw)
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact (h1.trans (le_max_right 0 _)).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left 0 _) (Finset.mem_univ j'))
  obtain ⟨D, _, hD_bound⟩ := exists_uniform_geom_bound_param hg hCc0 hB₀ hc_b hy₀_b z₀ z₁ i
  exact (Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left D)
    (fun k ↦ ((hcoeff_diff k i).const_mul ((z₁ - z₀) ^ k)).differentiableOn)
    isOpen_ball hD_bound).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

/-- Any entire (`Differentiable ℂ`) function `f : ℂ → ℂ` that is not identically zero is nonzero
Lebesgue-almost-everywhere on `ℂ`. -/
theorem ae_ne_zero_of_differentiable_complex {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ z₀ : ℂ, f z₀ ≠ 0) : ∀ᵐ z : ℂ ∂volume, f z ≠ 0 := by
  have hana : AnalyticOnNhd ℂ f univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  rcases hana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hzero | hcod
  · obtain ⟨z₀, hz₀⟩ := hne; exact (hz₀ (hzero (mem_univ z₀))).elim
  · have hcount : ({z : ℂ | f z = 0}).Countable := by
      have hunion : {z : ℂ | f z = 0} = ⋃ k : ℕ, closedBall (0 : ℂ) k \ {z : ℂ | f z ≠ 0} := by
        ext z; simp only [mem_ofPred_eq, mem_iUnion, Set.mem_sdiff, mem_closedBall, dist_zero_right,
          not_ne_iff]
        exact ⟨fun hz ↦ ⟨⌈‖z‖⌉₊, Nat.le_ceil ‖z‖, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
      rw [hunion]; refine countable_iUnion fun k ↦ ?_
      exact ((isCompact_closedBall (0 : ℂ) k).finite_sdiff_of_mem_codiscreteWithin
        (Filter.codiscreteWithin_mono (subset_univ _) hcod)).countable
    rw [ae_iff]; simpa [not_ne_iff] using hcount.measure_zero volume

/-- A continuous function `F : ℂ × ℂ × ℂ → ℂ` that is separately complex-differentiable in each of
its three complex arguments and nonzero at some point `p₀` is nonzero Lebesgue-almost-everywhere on
`ℂ × ℂ × ℂ`. -/
theorem ae_ne_zero_of_separately_differentiable_complex3 {F : ℂ × ℂ × ℂ → ℂ}
    (hcont : Continuous F)
    (hd₁ : ∀ z₂ z₃ : ℂ, Differentiable ℂ (fun z₁ ↦ F (z₁, z₂, z₃)))
    (hd₂ : ∀ z₁ z₃ : ℂ, Differentiable ℂ (fun z₂ ↦ F (z₁, z₂, z₃)))
    (hd₃ : ∀ z₁ z₂ : ℂ, Differentiable ℂ (fun z₃ ↦ F (z₁, z₂, z₃)))
    (hne : ∃ p₀ : ℂ × ℂ × ℂ, F p₀ ≠ 0) : ∀ᵐ p : ℂ × ℂ × ℂ ∂volume, F p ≠ 0 := by
  obtain ⟨⟨w₁, w₂, w₃⟩, hw⟩ := hne
  have hae₁₂ : ∀ᵐ z₁ : ℂ ∂volume, ∀ᵐ q : ℂ × ℂ ∂volume, F (z₁, q) ≠ 0 := by
    refine (ae_ne_zero_of_differentiable_complex (hd₁ w₂ w₃) ⟨w₁, hw⟩).mono fun z₁ hz₁ ↦ ?_
    have hmeas_q : MeasurableSet {q : ℂ × ℂ | F (z₁, q) ≠ 0} :=
      (isOpen_ne_fun (hcont.comp (continuous_const.prodMk continuous_id))
        continuous_const).measurableSet
    rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl,
      Measure.ae_prod_iff_ae_ae hmeas_q]
    exact (ae_ne_zero_of_differentiable_complex (hd₂ z₁ w₃) ⟨w₂, hz₁⟩).mono fun z₂ hz₂ ↦
      ae_ne_zero_of_differentiable_complex (hd₃ z₁ z₂) ⟨w₃, hz₂⟩
  rw [show (volume : Measure (ℂ × ℂ × ℂ)) = volume.prod volume from rfl,
    Measure.ae_prod_iff_ae_ae (isOpen_ne_fun hcont continuous_const).measurableSet]
  exact hae₁₂

end ParametricRegularity

/-! ### 4. Logarithmic Universal-Cover `exp` Pullback and `2π i`-Periodic Descent -/

section ExpPullbackAndDescent

/-- Exponential universal-cover pullback `τ ↦ exp(τ) • B(exp(τ))` transforming the linear system
`Y'(z) = B(z) *ᵥ Y(z)` on `ℂ \ {0}` into `y'(τ) = pullbackExpMatrix n B τ *ᵥ y(τ)` on `ℂ`. -/
noncomputable def pullbackExpMatrix (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Complex.exp τ • B (Complex.exp τ)

/-- Definitional unfolding of `PaperLib.ODE.pullbackExpMatrix`. -/
theorem pullbackExpMatrix_def (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) :
    pullbackExpMatrix n B τ = Complex.exp τ • B (Complex.exp τ) := by rfl

@[simp, grind =]
theorem pullbackExpMatrix_apply (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ) (τ : ℂ) (i j : Fin n) :
    pullbackExpMatrix n B τ i j = Complex.exp τ * B (Complex.exp τ) i j := by rfl

/-- If `B` is entrywise complex-analytic on `ℂ \ {0}`, then `PaperLib.ODE.pullbackExpMatrix n B` is
entrywise entire on `ℂ`. -/
theorem analyticOnNhd_pullbackExpMatrix {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ) (i j : Fin n) :
    AnalyticOnNhd ℂ (fun τ ↦ pullbackExpMatrix n B τ i j) univ := fun τ _ ↦
  analyticAt_id.cexp.mul ((hB i j (Complex.exp τ) (Complex.exp_ne_zero τ)).comp analyticAt_id.cexp)

/-- Extension of a function `Y : U → α` on `U ⊆ ℂ` by `0` outside `U`, defined via
`Function.extend Subtype.val Y 0`. -/
noncomputable def extendZeroOn (U : Set ℂ) {α : Type*} [Zero α] (Y : U → α) (w : ℂ) : α :=
  Function.extend Subtype.val Y 0 w

/-- Definitional unfolding of `PaperLib.ODE.extendZeroOn`. -/
theorem extendZeroOn_def (U : Set ℂ) {α : Type*} [Zero α] (Y : U → α) (w : ℂ) :
    extendZeroOn U Y w = Function.extend Subtype.val Y 0 w := by rfl

@[simp, grind =]
theorem extendZeroOn_of_mem {U : Set ℂ} {α : Type*} [Zero α] (Y : U → α) {w : ℂ} (hw : w ∈ U) :
    extendZeroOn U Y w = Y ⟨w, hw⟩ :=
  Subtype.val_injective.extend_apply Y 0 ⟨w, hw⟩

@[simp, grind =]
theorem extendZeroOn_of_notMem {U : Set ℂ} {α : Type*} [Zero α] (Y : U → α) {w : ℂ} (hw : w ∉ U) :
    extendZeroOn U Y w = 0 :=
  Function.extend_apply' Y (0 : ℂ → α) w fun ⟨⟨_, hw'⟩, h⟩ ↦ hw (h ▸ hw')

private lemma extendZeroOn_zero (U : Set ℂ) {α : Type*} [Zero α] :
    extendZeroOn U (0 : U → α) = 0 := by
  ext w; by_cases hw : w ∈ U <;> simp [hw]

private lemma extendZeroOn_add (U : Set ℂ) {α : Type*} [AddZeroClass α] (Y₁ Y₂ : U → α) :
    extendZeroOn U (Y₁ + Y₂) = extendZeroOn U Y₁ + extendZeroOn U Y₂ := by
  ext w; by_cases hw : w ∈ U <;> simp [hw]

private lemma extendZeroOn_smul (U : Set ℂ) {R α : Type*} [Zero α] [SMulZeroClass R α]
    (c : R) (Y : U → α) : extendZeroOn U (c • Y) = c • extendZeroOn U Y := by
  ext w; by_cases hw : w ∈ U <;> simp [hw]

/-- `Complex.slitPlane` is preconnected, being the image of the convex horizontal strip
`{τ : ℂ | -π < τ.im ∧ τ.im < π}` under `Complex.exp`. -/
theorem isPreconnected_slitPlane : IsPreconnected Complex.slitPlane := by
  let S : Set ℂ := Complex.imCLM ⁻¹' Ioo (-Real.pi) Real.pi
  have hS_conv : Convex ℝ S :=
    (convex_Ioo (-Real.pi) Real.pi).linear_preimage Complex.imCLM.toLinearMap
  have himg : Complex.exp '' S = Complex.slitPlane := by
    ext z; constructor
    · rintro ⟨τ, hτ, rfl⟩
      simp only [S, mem_preimage, Complex.imCLM_apply, mem_Ioo] at hτ
      rw [Complex.mem_slitPlane_iff_arg]
      have harg : (Complex.exp τ).arg = τ.im := by
        rw [← Complex.log_im, Complex.log_exp hτ.1 hτ.2.le]
      exact ⟨harg ▸ hτ.2.ne, Complex.exp_ne_zero τ⟩
    · intro hz
      obtain ⟨harg_ne, hne0⟩ := Complex.mem_slitPlane_iff_arg.mp hz
      refine ⟨Complex.log z, ?_, Complex.exp_log hne0⟩
      simp only [S, mem_preimage, Complex.imCLM_apply, mem_Ioo, Complex.log_im]
      exact ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) harg_ne⟩
  rw [← himg]
  exact hS_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- The `ℂ`-submodule of solutions `Y : Complex.slitPlane → Fin n → ℂ` of `Y'(z) = B(z) *ᵥ Y(z)` on
the principal sheet `Complex.slitPlane`. -/
def slitSystemSolSubmodule (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ (Complex.slitPlane → Fin n → ℂ) where
  carrier := {Y | ∀ z : Complex.slitPlane, ∀ i : Fin n,
    HasDerivAt (fun w ↦ extendZeroOn Complex.slitPlane Y w i) ((B z.1 *ᵥ Y z) i) z.1}
  zero_mem' := by
    intro z i
    have heq : (fun w ↦ extendZeroOn Complex.slitPlane
        (0 : Complex.slitPlane → Fin n → ℂ) w i) = fun _ ↦ 0 := by rw [extendZeroOn_zero]; rfl
    rw [heq]; simpa using hasDerivAt_const z.1 (0 : ℂ)
  add_mem' {Y₁ Y₂} hY₁ hY₂ := by
    intro z i
    have heq : (fun w ↦ extendZeroOn Complex.slitPlane (Y₁ + Y₂) w i) =
        fun w ↦ extendZeroOn Complex.slitPlane Y₁ w i + extendZeroOn Complex.slitPlane Y₂ w i := by
      rw [extendZeroOn_add]; rfl
    rw [heq]; simpa [Pi.add_apply, Matrix.mulVec_add] using (hY₁ z i).fun_add (hY₂ z i)
  smul_mem' c {Y} hY := by
    intro z i
    have heq : (fun w ↦ extendZeroOn Complex.slitPlane (c • Y) w i) =
        fun w ↦ c * extendZeroOn Complex.slitPlane Y w i := by rw [extendZeroOn_smul]; rfl
    rw [heq]; simpa [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul] using (hY z i).const_mul c

/-- Carrier characterization of `PaperLib.ODE.slitSystemSolSubmodule`. -/
theorem slitSystemSolSubmodule_def (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ) :
    (slitSystemSolSubmodule n B : Set (Complex.slitPlane → Fin n → ℂ)) =
      {Y : Complex.slitPlane → Fin n → ℂ | ∀ z : Complex.slitPlane, ∀ i : Fin n,
        HasDerivAt (fun w ↦ extendZeroOn Complex.slitPlane Y w i) ((B z.1 *ᵥ Y z) i) z.1} := by rfl

@[grind =]
theorem mem_slitSystemSolSubmodule_iff {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Y : Complex.slitPlane → Fin n → ℂ} :
    Y ∈ slitSystemSolSubmodule n B ↔ ∀ z : Complex.slitPlane, ∀ i : Fin n,
      HasDerivAt (fun w ↦ extendZeroOn Complex.slitPlane Y w i) ((B z.1 *ᵥ Y z) i) z.1 := by rfl

private lemma isComplexLinearSystemSolOn_extendZeroOn_of_mem_slit {n : ℕ}
    {B : ℂ → Matrix (Fin n) (Fin n) ℂ} {Y : Complex.slitPlane → Fin n → ℂ}
    (hY : Y ∈ slitSystemSolSubmodule n B) :
    IsComplexLinearSystemSolOn n B (extendZeroOn Complex.slitPlane Y) Complex.slitPlane := by
  rw [isComplexLinearSystemSolOn_of_isOpen_iff Complex.isOpen_slitPlane]
  intro z hz i; rw [extendZeroOn_of_mem Y hz]; exact hY ⟨z, hz⟩ i

private lemma pullback_comp_log_mem_slitSystemSolSubmodule {n : ℕ}
    {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (y : entireSystemSolSubmodule n (pullbackExpMatrix n B)) :
    (fun z : Complex.slitPlane ↦ y.1 (Complex.log z.1)) ∈ slitSystemSolSubmodule n B := by
  intro z i
  have hd_y := (isComplexLinearSystemSolOn_of_isOpen_iff isOpen_univ).mp y.2
  have hz_ne : z.1 ≠ 0 := Complex.slitPlane_ne_zero z.2
  have hd_τ : HasDerivAt (fun ζ ↦ y.1 ζ i)
      (z.1 * ((B z.1 *ᵥ y.1 (Complex.log z.1)) i)) (Complex.log z.1) := by
    convert hd_y (Complex.log z.1) (mem_univ _) i using 1
    simp [pullbackExpMatrix, Complex.exp_log hz_ne, Matrix.smul_mulVec]
  have hd_comp : HasDerivAt (fun w ↦ y.1 (Complex.log w) i)
      ((B z.1 *ᵥ y.1 (Complex.log z.1)) i) z.1 :=
    (hd_τ.comp z.1 (Complex.hasDerivAt_log z.2)).congr_deriv (by field_simp [hz_ne])
  refine hd_comp.congr_of_eventuallyEq ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds z.2] with w hw
  rw [extendZeroOn_of_mem _ hw]

/-- Principal-branch composition `y ↦ (z ↦ y(log z))` is a `ℂ`-linear isomorphism from the entire
solution space of `PaperLib.ODE.pullbackExpMatrix n B` onto
`PaperLib.ODE.slitSystemSolSubmodule n B` whenever `B` is entrywise complex-analytic on
`ℂ \ {0}`. -/
noncomputable def entireToSlitSystemEquiv (n : ℕ) (B : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ) :
    entireSystemSolSubmodule n (pullbackExpMatrix n B) ≃ₗ[ℂ] slitSystemSolSubmodule n B where
  toFun y :=
    ⟨fun z ↦ y.1 (Complex.log z.1), by exact pullback_comp_log_mem_slitSystemSolSubmodule y⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun Y :=
    (entireSystemEvalEquiv n (pullbackExpMatrix n B) (analyticOnNhd_pullbackExpMatrix hB) 0).symm
      (Y.1 ⟨1, Complex.one_mem_slitPlane⟩)
  left_inv y := by
    set e := entireSystemEvalEquiv n (pullbackExpMatrix n B) (analyticOnNhd_pullbackExpMatrix hB) 0
    change e.symm (y.1 (Complex.log 1)) = y
    have hlog1 : y.1 (Complex.log (1 : ℂ)) = e y := by simp [e]
    rw [hlog1]; exact e.symm_apply_apply y
  right_inv Y := by
    apply Subtype.ext; ext ⟨z, hz⟩ i
    let y := (entireSystemEvalEquiv n (pullbackExpMatrix n B)
      (analyticOnNhd_pullbackExpMatrix hB) 0).symm (Y.1 ⟨1, Complex.one_mem_slitPlane⟩)
    let Y' : slitSystemSolSubmodule n B :=
      ⟨fun w ↦ y.1 (Complex.log w.1), pullback_comp_log_mem_slitSystemSolSubmodule y⟩
    have hB_cont : ∀ i' j' : Fin n, ContinuousOn (fun w ↦ B w i' j') Complex.slitPlane :=
      fun i' j' ↦ (hB i' j').continuousOn.mono fun w hw ↦ Complex.slitPlane_ne_zero hw
    have h1_eq : extendZeroOn Complex.slitPlane Y'.1 1 =
        extendZeroOn Complex.slitPlane Y.1 1 := by simp [Y', y, Complex.one_mem_slitPlane]
    have hi := congr_fun (eqOn_of_isPreconnected_complex_linear_system Complex.isOpen_slitPlane
      isPreconnected_slitPlane hB_cont
      (isComplexLinearSystemSolOn_extendZeroOn_of_mem_slit Y'.2)
      (isComplexLinearSystemSolOn_extendZeroOn_of_mem_slit Y.2)
      Complex.one_mem_slitPlane h1_eq hz) i
    rwa [extendZeroOn_of_mem _ hz, extendZeroOn_of_mem _ hz] at hi

@[simp, grind =]
theorem entireToSlitSystemEquiv_apply {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ)
    (y : entireSystemSolSubmodule n (pullbackExpMatrix n B)) (z : Complex.slitPlane) :
    (entireToSlitSystemEquiv n B hB y).1 z = y.1 (Complex.log z.1) := by rfl

/-- `PaperLib.ODE.slitSystemSolSubmodule n B` is a finitely generated `ℂ`-module when `B` is
analytic on `{0}ᶜ`. -/
theorem module_finite_slitSystemSolSubmodule {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ) :
    Module.Finite ℂ (slitSystemSolSubmodule n B) := by
  have := module_finite_entireSystemSolSubmodule (analyticOnNhd_pullbackExpMatrix hB)
  exact Module.Finite.equiv (entireToSlitSystemEquiv n B hB)

/-- `PaperLib.ODE.slitSystemSolSubmodule n B` is a free `ℂ`-module when `B` is analytic on
`{0}ᶜ`. -/
theorem module_free_slitSystemSolSubmodule {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ) :
    Module.Free ℂ (slitSystemSolSubmodule n B) := by
  have := module_free_entireSystemSolSubmodule (analyticOnNhd_pullbackExpMatrix hB)
  exact Module.Free.of_equiv (entireToSlitSystemEquiv n B hB)

/-- The solution space `PaperLib.ODE.slitSystemSolSubmodule n B` on `Complex.slitPlane` has
`ℂ`-dimension `n` whenever `B` is entrywise complex-analytic on `ℂ \ {0}`. -/
theorem finrank_slitSystemSolSubmodule {n : ℕ} {B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ B z i j) ({0} : Set ℂ)ᶜ) :
    Module.finrank ℂ (slitSystemSolSubmodule n B) = n := by
  rw [← (entireToSlitSystemEquiv n B hB).finrank_eq,
    finrank_entireSystemSolSubmodule (analyticOnNhd_pullbackExpMatrix hB)]

/-- The `ℂ`-submodule of scalar `n`-th order holomorphic ODE solutions on `Complex.slitPlane`. -/
def slitScalarSolSubmodule (n : ℕ) (b : Fin n → ℂ → ℂ) :
    Submodule ℂ (Complex.slitPlane → ℂ) where
  carrier := {Ψ | IsScalarLinearODESolOn n b (extendZeroOn Complex.slitPlane Ψ) Complex.slitPlane}
  zero_mem' := by
    rw [mem_ofPred_eq, extendZeroOn_zero]; exact IsScalarLinearODESolOn.zero n b Complex.slitPlane
  add_mem' {Ψ₁ Ψ₂} hΨ₁ hΨ₂ := by rw [mem_ofPred_eq, extendZeroOn_add]; exact hΨ₁.add hΨ₂
  smul_mem' c {Ψ} hΨ := by rw [mem_ofPred_eq, extendZeroOn_smul]; exact hΨ.smul c

/-- Carrier characterization of `PaperLib.ODE.slitScalarSolSubmodule`. -/
theorem slitScalarSolSubmodule_def (n : ℕ) (b : Fin n → ℂ → ℂ) :
    (slitScalarSolSubmodule n b : Set (Complex.slitPlane → ℂ)) =
      {Ψ | IsScalarLinearODESolOn n b (extendZeroOn Complex.slitPlane Ψ) Complex.slitPlane} := by
  rfl

@[simp, grind =]
theorem mem_slitScalarSolSubmodule_iff {n : ℕ} {b : Fin n → ℂ → ℂ} {Ψ : Complex.slitPlane → ℂ} :
    Ψ ∈ slitScalarSolSubmodule n b ↔
      IsScalarLinearODESolOn n b (extendZeroOn Complex.slitPlane Ψ) Complex.slitPlane := by rfl

/-- Second-order logarithmic chain rule under `Complex.exp`: if `Ψ` is complex-analytic on `U` and
`exp τ ∈ U`, then `(Ψ ∘ exp)''(τ) = exp(τ)^2 * Ψ''(exp τ) + exp(τ) * Ψ'(exp τ)`. -/
theorem iteratedDeriv_two_comp_cexp {U : Set ℂ} {Ψ : ℂ → ℂ} (hΨ : AnalyticOnNhd ℂ Ψ U)
    {τ : ℂ} (hτ : Complex.exp τ ∈ U) :
    iteratedDeriv 2 (fun ζ ↦ Ψ (Complex.exp ζ)) τ =
      Complex.exp τ ^ 2 * iteratedDeriv 2 Ψ (Complex.exp τ) +
        Complex.exp τ * deriv Ψ (Complex.exp τ) := by
  obtain ⟨r, hr_pos, hr_ana⟩ := (hΨ (Complex.exp τ) hτ).exists_ball_analyticOnNhd
  have hev_mem : ∀ᶠ ζ in 𝓝 τ, Complex.exp ζ ∈ ball (Complex.exp τ) r :=
    Complex.continuous_exp.continuousAt.tendsto (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
  have hev_d1 : deriv (fun ζ ↦ Ψ (Complex.exp ζ)) =ᶠ[𝓝 τ]
      fun ζ ↦ Complex.exp ζ * deriv Ψ (Complex.exp ζ) := by
    filter_upwards [hev_mem] with ζ hζ
    have hd : HasDerivAt (fun w ↦ Ψ (Complex.exp w))
        (deriv Ψ (Complex.exp ζ) * Complex.exp ζ) ζ :=
      ((hr_ana (Complex.exp ζ) hζ).differentiableAt.hasDerivAt).comp ζ (Complex.hasDerivAt_exp ζ)
    rw [hd.deriv, mul_comm]
  have hd_dΨ : HasDerivAt (deriv Ψ) (iteratedDeriv 2 Ψ (Complex.exp τ)) (Complex.exp τ) := by
    rw [show iteratedDeriv 2 Ψ (Complex.exp τ) = deriv (deriv Ψ) (Complex.exp τ) by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hr_ana.deriv (Complex.exp τ) (mem_ball_self hr_pos)).differentiableAt.hasDerivAt
  have hd_prod : HasDerivAt (fun ζ ↦ Complex.exp ζ * deriv Ψ (Complex.exp ζ))
      (Complex.exp τ * deriv Ψ (Complex.exp τ) +
        Complex.exp τ * (iteratedDeriv 2 Ψ (Complex.exp τ) * Complex.exp τ)) τ :=
    (Complex.hasDerivAt_exp τ).mul (hd_dΨ.comp τ (Complex.hasDerivAt_exp τ))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d1.deriv_eq, hd_prod.deriv]; ring

/-- Two-chart universal-cover descent along `Complex.exp`: every `2π i`-periodic entire function
`g : ℂ → ℂ` descends to a single-valued function `G : ℂ → ℂ` complex-analytic on `ℂ \ {0}` with
`G 0 = 0`, `G (exp τ) = g τ` for all `τ : ℂ`, and `G z = g (log z)` on `Complex.slitPlane`. -/
theorem exists_analyticOnNhd_compl_zero_of_periodic_exp {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) (hper : ∀ τ : ℂ, g (τ + 2 * Real.pi * Complex.I) = g τ) :
    ∃ G : ℂ → ℂ, G 0 = 0 ∧ AnalyticOnNhd ℂ G ({0} : Set ℂ)ᶜ ∧
      (∀ τ : ℂ, G (Complex.exp τ) = g τ) ∧
      ∀ z ∈ Complex.slitPlane, G z = g (Complex.log z) := by
  let P : ℂ := 2 * Real.pi * Complex.I
  have hper_nat : ∀ (m : ℕ) (τ : ℂ), g (τ + (m : ℂ) * P) = g τ := by
    intro m; induction m with
    | zero => intro τ; simp
    | succ m ih =>
      intro τ
      rw [show τ + ((m + 1 : ℕ) : ℂ) * P = (τ + (m : ℂ) * P) + P by push_cast; ring]
      exact (hper (τ + (m : ℂ) * P)).trans (ih τ)
  have hper_int : ∀ (k : ℤ) (τ : ℂ), g (τ + (k : ℂ) * P) = g τ := by
    intro k τ; cases k with
    | ofNat m => simpa using hper_nat m τ
    | negSucc m =>
      have h1 := hper_nat (m + 1) (τ + (Int.negSucc m : ℂ) * P)
      rw [show (τ + (Int.negSucc m : ℂ) * P) + ((m + 1 : ℕ) : ℂ) * P = τ by push_cast; ring] at h1
      exact h1.symm
  have hg_exp_eq : ∀ {τ₁ τ₂ : ℂ}, Complex.exp τ₁ = Complex.exp τ₂ → g τ₁ = g τ₂ := fun hexp ↦ by
    obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp; exact hper_int k _
  let G : ℂ → ℂ := fun z ↦ if z = 0 then 0 else g (Complex.log z)
  refine ⟨G, by simp [G], ?_, fun τ ↦ ?_, fun z hz ↦ by simp [G, Complex.slitPlane_ne_zero hz]⟩
  · intro z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := by simpa using hz₀
    by_cases hslit : z₀ ∈ Complex.slitPlane
    · refine ((hg (Complex.log z₀) (mem_univ _)).comp (analyticAt_id.clog hslit)).congr ?_
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit] with w hw
      simp [G, Complex.slitPlane_ne_zero hw]
    · have hneg_slit : -z₀ ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢; push Not at hslit; refine Or.inl ?_
        have hre_ne : z₀.re ≠ 0 := fun hre ↦ hz₀_ne (Complex.ext hre hslit.2)
        simpa using lt_of_le_of_ne hslit.1 hre_ne
      have hV_open : IsOpen {w : ℂ | -w ∈ Complex.slitPlane} :=
        Complex.isOpen_slitPlane.preimage continuous_neg
      let f_shift : ℂ → ℂ := fun w ↦ Complex.log (-w) + Real.pi * Complex.I
      have hshift_ana : AnalyticAt ℂ f_shift z₀ :=
        ((analyticAt_id (𝕜 := ℂ) (z := z₀)).fun_neg.clog hneg_slit).add analyticAt_const
      have hana : AnalyticAt ℂ (fun w ↦ g (f_shift w)) z₀ :=
        (hg (f_shift z₀) (mem_univ _)).comp hshift_ana
      refine hana.congr ?_
      filter_upwards [hV_open.mem_nhds hneg_slit] with w hw
      have hnw_ne : -w ≠ 0 := Complex.slitPlane_ne_zero hw
      have hw_ne : w ≠ 0 := neg_ne_zero.mp hnw_ne
      simp only [G, hw_ne, ↓reduceIte]; apply hg_exp_eq
      rw [Complex.exp_add, Complex.exp_log hnw_ne, Complex.exp_pi_mul_I, Complex.exp_log hw_ne]
      ring
  · simp only [G, Complex.exp_ne_zero τ, ↓reduceIte]
    exact hg_exp_eq (Complex.exp_log (Complex.exp_ne_zero τ))

end ExpPullbackAndDescent

/-! ### 5. Domain-Authentic Witnesses and Monodromy Sharpness -/

section GlobalWitnesses

/-- `Complex.cos` belongs to the entire scalar solution space of `ψ''(z) + ψ(z) = 0`. -/
theorem cos_mem_entireScalarSolSubmodule_harmonic :
    Complex.cos ∈ entireScalarSolSubmodule 2 ![fun _ ↦ (1 : ℂ), fun _ ↦ 0] := by
  refine ⟨Complex.analyticOnNhd_cos, fun z _ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hd2 : iteratedDeriv 2 Complex.cos z = -Complex.cos z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_cos', deriv.fun_neg,
      Complex.deriv_sin]
  simp [hd2]

/-- `Complex.sin` belongs to the entire scalar solution space of `ψ''(z) + ψ(z) = 0`. -/
theorem sin_mem_entireScalarSolSubmodule_harmonic :
    Complex.sin ∈ entireScalarSolSubmodule 2 ![fun _ ↦ (1 : ℂ), fun _ ↦ 0] := by
  refine ⟨Complex.analyticOnNhd_sin, fun z _ ↦ ?_⟩
  rw [Fin.sum_univ_two]
  have hd2 : iteratedDeriv 2 Complex.sin z = -Complex.sin z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Complex.deriv_sin, Complex.deriv_cos]
  simp [hd2]

/-- Every entire solution `ψ` of `ψ''(z) + ψ(z) = 0` on `ℂ` is uniquely determined by its initial
jet at `0` via `ψ(z) = ψ(0) * cos(z) + deriv ψ 0 * sin(z)`. -/
theorem eq_cos_sin_of_entire_second_order_harmonic {ψ : ℂ → ℂ}
    (hψ : AnalyticOnNhd ℂ ψ univ) (heq : ∀ z : ℂ, iteratedDeriv 2 ψ z + ψ z = 0) :
    ∀ z : ℂ, ψ z = ψ 0 * Complex.cos z + deriv ψ 0 * Complex.sin z := by
  let a : Fin 2 → ℂ → ℂ := ![fun _ ↦ (1 : ℂ), fun _ ↦ 0]
  have ha_cont : ∀ j : Fin 2, Continuous (a j) := fun j ↦ by fin_cases j <;> exact continuous_const
  have hψ_mem : ψ ∈ entireScalarSolSubmodule 2 a :=
    ⟨hψ, fun z _ ↦ by rw [Fin.sum_univ_two]; simpa [a] using heq z⟩
  let φ : entireScalarSolSubmodule 2 a :=
    ψ 0 • ⟨Complex.cos, cos_mem_entireScalarSolSubmodule_harmonic⟩ +
      deriv ψ 0 • ⟨Complex.sin, sin_mem_entireScalarSolSubmodule_harmonic⟩
  have hjet : ∀ j : Fin 2, iteratedDeriv j.1 ψ 0 = iteratedDeriv j.1 φ.1 0 := fun j ↦ by
    fin_cases j
    · simp [φ]
    · simp only [iteratedDeriv_one]
      have hd : HasDerivAt φ.1 (ψ 0 * (-Complex.sin 0) + deriv ψ 0 * Complex.cos 0) 0 :=
        ((Complex.hasDerivAt_cos 0).const_mul (ψ 0)).fun_add
          ((Complex.hasDerivAt_sin 0).const_mul (deriv ψ 0))
      rw [hd.deriv]; simp
  exact fun z ↦ congr_fun (eq_of_entire_scalar_linear_ode ha_cont hψ_mem φ.2 hjet) z

/-- The entire solution submodule `PaperLib.ODE.entireScalarSolSubmodule 2 ![1, 0]` of `ψ'' + ψ = 0`
consists precisely of `ℂ`-linear combinations `z ↦ c₁ * cos(z) + c₂ * sin(z)`. -/
theorem mem_entireScalarSolSubmodule_harmonic_iff (ψ : ℂ → ℂ) :
    ψ ∈ entireScalarSolSubmodule 2 ![fun _ ↦ (1 : ℂ), fun _ ↦ 0] ↔
      ∃ c₁ c₂ : ℂ, ∀ z : ℂ, ψ z = c₁ * Complex.cos z + c₂ * Complex.sin z := by
  refine ⟨fun hψ ↦ ⟨ψ 0, deriv ψ 0, eq_cos_sin_of_entire_second_order_harmonic hψ.1 fun z ↦ ?_⟩,
    fun ⟨c₁, c₂, h⟩ ↦ ?_⟩
  · have hz := hψ.2 z (mem_univ z); rw [Fin.sum_univ_two] at hz; simpa using hz
  · rw [show ψ = c₁ • Complex.cos + c₂ • Complex.sin from funext fun z ↦ by simpa using h z]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ cos_mem_entireScalarSolSubmodule_harmonic)
      (Submodule.smul_mem _ c₂ sin_mem_entireScalarSolSubmodule_harmonic)

/-- Sharpness of `2π i`-periodicity in
`PaperLib.ODE.exists_analyticOnNhd_compl_zero_of_periodic_exp`:
`g(τ) = exp(τ / 2)` is entire on `ℂ` and solves the autonomous first-order equation
`g'(τ) - (1 / 2) * g(τ) = 0` on `ℂ` (the `exp`-pullback of `z * G'(z) - (1 / 2) * G(z) = 0` on
`{0}ᶜ`), yet admits no single-valued function `G : ℂ → ℂ` satisfying `G (exp τ) = g τ` for all
`τ : ℂ`. -/
theorem entire_half_exp_no_compl_zero_descent :
    let g : ℂ → ℂ := fun τ ↦ Complex.exp (τ / 2)
    AnalyticOnNhd ℂ g univ ∧ IsScalarLinearODESolOn 1 ![fun _ ↦ -(2 : ℂ)⁻¹] g univ ∧
      ¬ ∃ G : ℂ → ℂ, ∀ τ : ℂ, G (Complex.exp τ) = g τ := by
  intro g
  have hg_ana : AnalyticOnNhd ℂ g univ := fun _ _ ↦
    (analyticAt_id.div analyticAt_const two_ne_zero).cexp
  refine ⟨hg_ana, ⟨hg_ana, fun τ _ ↦ ?_⟩, ?_⟩
  · rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Matrix.cons_val_zero, iteratedDeriv_one, iteratedDeriv_zero]
    have hd : HasDerivAt g (Complex.exp (τ / 2) * (1 / 2 : ℂ)) τ := by
      simpa [g, div_eq_mul_inv] using ((hasDerivAt_id τ).mul_const (2 : ℂ)⁻¹).cexp
    rw [hd.deriv]; dsimp [g]; ring
  · rintro ⟨G, hG⟩
    have h0 : G 1 = 1 := by simpa [g] using hG 0
    have h2pi := hG (2 * Real.pi * Complex.I)
    rw [Complex.exp_two_pi_mul_I,
      show g (2 * Real.pi * Complex.I) = Complex.exp (Real.pi * Complex.I) by
        dsimp [g]; congr 1; ring,
      Complex.exp_pi_mul_I] at h2pi
    have h1 : (1 : ℂ) = -1 := h0.symm.trans h2pi
    norm_num at h1

end GlobalWitnesses

end PaperLib.ODE
