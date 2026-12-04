module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity

import all PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Bernstein-Center Multiplier Transfer and Factorizable Product-Place Plancherel Equidistribution

This module develops the smooth multiplier transfer and multi-place tensor product machinery for
François Sauvageot's Plancherel density principle (*Principe de densité pour les groupes réductifs*,
Compositio Math. 108 (1997), 151–184, §§3–7) and Sug Woo Shin's automorphic Plancherel
equidistribution theory (*Automorphic Plancherel density theorem*, Israel J. Math. 192 (2012),
83–120, §§2–3), building directly on
`PaperLib.NumberTheory.Automorphic.SauvageotPlancherel.PlancherelDensity`. All results are proved
unconditionally under standard Lean axioms.

1. **Spectral multiplier intertwining and sandwich closure (`IsMultiplierIntertwining`)**:
   intertwining actions `transform (m • f) θ = symbol m θ * transform f θ` of continuous spectral
   multiplier algebras (modeling the non-archimedean Bernstein center `𝔵(G)`, unramified Satake
   polynomials, or archimedean central/Paley–Wiener multipliers), closure of `AdmissibleSandwich`
   under finite `Finset` sums (`AdmissibleSandwich.sum`), nonnegative bounded multiplier scaling
   (`AdmissibleSandwich.mulSymbolNonneg`), and Sauvageot's symmetrized signed-multiplier sandwich
   (`AdmissibleSandwich.mulSymbolBounded`) achieving exact gap `C * s.gap` without lattice closure.
2. **Stone–Weierstrass and cocompact barrier density**: smooth compactly supported division
   `compactlySupportedDivBarrier` against positive continuous barriers, Stone–Weierstrass uniform
   multiplier approximation on compactly supported Bernstein-component barriers and on compact
   unramified Satake duals (`hasBarrierUniformDensity_of_separatesPoints_compactSpace`,
   `isSandwichDense_of_separatesPoints_compactSpace`), and Sauvageot's two-barrier cocompact
   domination theorem (`exists_admissibleSandwich_of_cocompact_barriers`) for non-compact
   archimedean tempered duals.
3. **Product-place continuity sets and bilinear tensor sandwiches**: unconditional product closure
   `IsContinuitySet.prod` (`frontier (Ω₁ ×ˢ Ω₂) = closure Ω₁ ×ˢ frontier Ω₂ ∪ frontier Ω₁ ×ˢ
   closure Ω₂`), canonical factorizable transforms `tensorTransform` on `𝒜₁ ⊗[ℝ] 𝒜₂` and
   `prodCompactlySupported` on `C_c(Θ₁ × Θ₂, ℝ)`, and Sauvageot's bilinear tensor sandwich
   `AdmissibleSandwich.prodNonneg` (`lower = u₁ ⊗ l₂ + l₁ ⊗ u₂ - u₁ ⊗ u₂`, `upper = u₁ ⊗ u₂`) with
   its exact Fubini `L¹(μ₁.prod μ₂)` gap formula `AdmissibleSandwich.gap_prodNonneg`, avoiding any
   sign hypothesis on the factor minorants `l₁, l₂`.
4. **Multi-place product Sauvageot equidistribution**: `ε`-tight factorizable sandwiches for
   product continuity-set indicators `(Ω₁ ×ˢ Ω₂).indicator (w₁ ⊗ w₂)` and asymptotic
   equidistribution (`sauvageot_tendsto_prod_setIntegral_of_isContinuitySet`,
   `sauvageot_tendsto_prod_measureReal_of_isContinuitySet`) for general (not necessarily factored)
   measure sequences `ν : ℕ → Measure (Θ₁ × Θ₂)` converging on factorizable test transforms.
5. **Concrete Satake polynomial and product realizations, and tensor sharpness**: unconditional
   polynomial barrier density on `[-1, 1]` (`hasBarrierUniformDensity_polynomialSatakeTransform`),
   concrete two-place `C_c(ℝ, ℝ) ⊗[ℝ] C_c(ℝ, ℝ)` equidistribution on `[0, 1] ×ˢ [0, 1]`, and a
   sharpness counterexample (`not_forall_naive_tensor_lower_le`) refuting naive `l₁ ⊗ l₂` minorants
   when factor minorants take negative values off `Ωᵢ`.

## Main definitions

* `SauvageotPlancherel.IsMultiplierIntertwining`: intertwining relation
  `transform (m • f) θ = symbol m θ * transform f θ` between a multiplier action and its spectral
  symbol.
* `SauvageotPlancherel.AdmissibleSandwich.sum`,
  `SauvageotPlancherel.AdmissibleSandwich.mulSymbolNonneg`,
  `SauvageotPlancherel.AdmissibleSandwich.mulSymbolBounded`: finite-sum, nonnegative-multiplier,
  and signed-multiplier operations on `AdmissibleSandwich`.
* `SauvageotPlancherel.compactlySupportedDivBarrier`: smooth quotient `φ / B ∈ C_c(Θ, ℝ)` for
  `φ ∈ C_c(Θ, ℝ)` and continuous `B > 0` on `tsupport φ`.
* `SauvageotPlancherel.IsFactorizableTransform`, `SauvageotPlancherel.tensorTransform`,
  `SauvageotPlancherel.prodCompactlySupported`: factorizable product-place spectral transforms.
* `SauvageotPlancherel.AdmissibleSandwich.prodNonneg`,
  `SauvageotPlancherel.AdmissibleSandwich.prodOfLowerNonneg`: Sauvageot's general bilinear tensor
  sandwich and its nonnegative-minorant specialization.
* `SauvageotPlancherel.polynomialSatakeTransform`: polynomial spectral evaluation transform on the
  compact Satake interval `[-1, 1]`.

## Main results

* `SauvageotPlancherel.AdmissibleSandwich.gap_mulSymbolBounded`: exact `L¹(μ)` gap scaling
  `C * s.gap` for signed bounded spectral multipliers.
* `SauvageotPlancherel.hasBarrierUniformDensity_of_separatesPoints_compactSpace`,
  `SauvageotPlancherel.exists_admissibleSandwich_of_compactSupport_separatesPoints`,
  `SauvageotPlancherel.exists_admissibleSandwich_of_cocompact_barriers`: Stone–Weierstrass and
  two-barrier cocompact multiplier density theorems.
* `SauvageotPlancherel.IsContinuitySet.prod`,
  `SauvageotPlancherel.AdmissibleSandwich.gap_prodNonneg`: product continuity-set preservation and
  exact Fubini `L¹(μ₁.prod μ₂)` tensor sandwich gap identity.
* `SauvageotPlancherel.sauvageot_tendsto_prod_setIntegral_of_isContinuitySet`,
  `SauvageotPlancherel.sauvageot_tendsto_prod_measureReal_of_isContinuitySet`: multi-place
  Sauvageot Plancherel equidistribution on product continuity sets.
* `SauvageotPlancherel.hasBarrierUniformDensity_polynomialSatakeTransform`,
  `SauvageotPlancherel.exists_prod_unitSquare_sauvageot_equidistribution`,
  `SauvageotPlancherel.not_forall_naive_tensor_lower_le`: concrete Satake and product realizations
  and sharpness of Sauvageot's bilinear tensor minorant.

## References

* F. Sauvageot, *Principe de densité pour les groupes réductifs*, Compositio Mathematica 108
  (1997), no. 2, 151–184, Sections 3–7, doi:10.1023/A:1000216412619.
* S. W. Shin, *Automorphic Plancherel density theorem*, Israel Journal of Mathematics 192 (2012),
  no. 1, 83–120, Sections 2–3, doi:10.1007/s11856-012-0018-z.

## Tags

Bernstein center, Satake transform, Stone-Weierstrass theorem, Plancherel density, Sauvageot
sandwich, product measure, continuity set, factorizable test function
-/

public section

namespace PaperLib.NumberTheory.Automorphic.SauvageotPlancherel

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Polynomial TensorProduct

/-! ### 1. Spectral Multiplier Intertwining and Multiplier Sandwich Calculus -/

section MultiplierSandwichCalculus

/-- A scalar action of a multiplier type `ℳ` on an admissible test space `𝒜` **intertwines** the
spectral transform `transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)` with `symbol : ℳ → Θ → ℝ` if
`transform (m • f) θ = symbol m θ * transform f θ` pointwise across all `θ ∈ Θ`. -/
@[expose]
def IsMultiplierIntertwining {ℳ 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [SMul ℳ 𝒜]
    (symbol : ℳ → Θ → ℝ) (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) : Prop :=
  ∀ (m : ℳ) (f : 𝒜) (θ : Θ), transform (m • f) θ = symbol m θ * transform f θ

/-- Explicit pointwise characterization of `IsMultiplierIntertwining`. -/
theorem isMultiplierIntertwining_iff {ℳ 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [SMul ℳ 𝒜]
    {symbol : ℳ → Θ → ℝ} {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} :
    IsMultiplierIntertwining symbol transform ↔
      ∀ (m : ℳ) (f : 𝒜) (θ : Θ), transform (m • f) θ = symbol m θ * transform f θ :=
  Iff.rfl

/-- Pointwise multiplication of `C_c(Θ, ℝ)` by continuous functions `C(Θ, ℝ)` canonically
intertwines `compactlySupportedToFun Θ`. -/
theorem isMultiplierIntertwining_compactlySupported (Θ : Type*) [TopologicalSpace Θ] :
    IsMultiplierIntertwining (fun m : C(Θ, ℝ) ↦ ⇑m) (compactlySupportedToFun Θ) :=
  fun _ _ _ ↦ rfl

namespace AdmissibleSandwich

/-- Internal helper bridging `s.gap` to the single Bochner integral of
`transform s.upper - transform s.lower` without unfolding `AdmissibleSandwich.gap`. -/
private theorem gap_eq_integral_sub {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    (s : AdmissibleSandwich transform μ g) :
    s.gap = ∫ θ, (transform s.upper θ - transform s.lower θ) ∂μ := by
  rw [s.gap_eq_sub, ← integral_sub s.integrable_upper s.integrable_lower]

/-- Finite `Finset` sum `∑ i ∈ I, s i` of admissible spectral sandwiches, bracketing the pointwise
sum `fun θ ↦ ∑ i ∈ I, g i θ`. -/
@[expose, simps]
def sum {ι 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (I : Finset ι) {g : ι → Θ → ℝ}
    (s : ∀ i, AdmissibleSandwich transform μ (g i)) :
    AdmissibleSandwich transform μ (fun θ ↦ ∑ i ∈ I, g i θ) where
  lower := ∑ i ∈ I, (s i).lower
  upper := ∑ i ∈ I, (s i).upper
  lower_le θ := by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ ↦ (s i).lower_le θ
  le_upper θ := by
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ ↦ (s i).le_upper θ
  integrable_lower := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero]
      exact integrable_zero Θ ℝ μ
    | @insert a J ha ih =>
      rw [Finset.sum_insert ha, map_add]
      exact (s a).integrable_lower.add ih
  integrable_upper := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero]
      exact integrable_zero Θ ℝ μ
    | @insert a J ha ih =>
      rw [Finset.sum_insert ha, map_add]
      exact (s a).integrable_upper.add ih

/-- Additivity of the `L¹(μ)` defect across a finite `Finset` sum of admissible sandwiches. -/
theorem gap_sum {ι 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [MeasurableSpace Θ]
    (transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)) (μ : Measure Θ) (I : Finset ι) {g : ι → Θ → ℝ}
    (s : ∀ i, AdmissibleSandwich transform μ (g i)) :
    (sum transform μ I s).gap = ∑ i ∈ I, (s i).gap := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [gap_eq_integral_sub]
    simp only [sum_upper, sum_lower, Finset.sum_empty, map_zero, Pi.zero_apply, sub_self,
      integral_zero]
  | @insert a J ha ih =>
    have hfun : (fun θ ↦ transform (sum transform μ (insert a J) s).upper θ -
          transform (sum transform μ (insert a J) s).lower θ) =
        fun θ ↦ (transform (s a).upper θ - transform (s a).lower θ) +
          (transform (sum transform μ J s).upper θ -
            transform (sum transform μ J s).lower θ) := by
      ext θ
      simp only [sum_upper, sum_lower, Finset.sum_insert ha, map_add, Pi.add_apply]
      ring
    rw [gap_eq_integral_sub, hfun,
      integral_add (s a).integrable_sub (sum transform μ J s).integrable_sub,
      ← gap_eq_integral_sub (s a), ← gap_eq_integral_sub (sum transform μ J s),
      ih, Finset.sum_insert ha]

section MultiplierScaling

variable {ℳ 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [SMul ℳ 𝒜] [MeasurableSpace Θ]
  {symbol : ℳ → Θ → ℝ} {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}

/-- Scaling an admissible spectral sandwich `s` by a bounded nonnegative measurable spectral
multiplier `m ∈ ℳ` (`0 ≤ symbol m θ ≤ C`) produces the sandwich `(m • s.lower, m • s.upper)` for
`fun θ ↦ symbol m θ * g θ`. -/
@[expose, simps]
def mulSymbolNonneg (hinter : IsMultiplierIntertwining symbol transform) (m : ℳ)
    (hm_meas : AEStronglyMeasurable (symbol m) μ) (hm_nonneg : ∀ θ, 0 ≤ symbol m θ)
    {C : ℝ} (hm_bdd : ∀ θ, symbol m θ ≤ C) (s : AdmissibleSandwich transform μ g) :
    AdmissibleSandwich transform μ (fun θ ↦ symbol m θ * g θ) where
  lower := m • s.lower
  upper := m • s.upper
  lower_le θ := by
    rw [hinter m s.lower θ]
    exact mul_le_mul_of_nonneg_left (s.lower_le θ) (hm_nonneg θ)
  le_upper θ := by
    rw [hinter m s.upper θ]
    exact mul_le_mul_of_nonneg_left (s.le_upper θ) (hm_nonneg θ)
  integrable_lower := by
    have hnorm : ∀ᵐ θ ∂μ, ‖symbol m θ‖ ≤ C := Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm_nonneg θ)]
      exact hm_bdd θ
    refine (s.integrable_lower.bdd_mul hm_meas hnorm).congr (Eventually.of_forall fun θ ↦ ?_)
    exact (hinter m s.lower θ).symm
  integrable_upper := by
    have hnorm : ∀ᵐ θ ∂μ, ‖symbol m θ‖ ≤ C := Eventually.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm_nonneg θ)]
      exact hm_bdd θ
    refine (s.integrable_upper.bdd_mul hm_meas hnorm).congr (Eventually.of_forall fun θ ↦ ?_)
    exact (hinter m s.upper θ).symm

/-- For `0 ≤ symbol m θ ≤ C`, the `L¹(μ)` gap of `s.mulSymbolNonneg` is at most `C * s.gap`. -/
theorem gap_mulSymbolNonneg_le (hinter : IsMultiplierIntertwining symbol transform) (m : ℳ)
    (hm_meas : AEStronglyMeasurable (symbol m) μ) (hm_nonneg : ∀ θ, 0 ≤ symbol m θ)
    {C : ℝ} (hm_bdd : ∀ θ, symbol m θ ≤ C) (s : AdmissibleSandwich transform μ g) :
    (s.mulSymbolNonneg hinter m hm_meas hm_nonneg hm_bdd).gap ≤ C * s.gap := by
  let sm := s.mulSymbolNonneg hinter m hm_meas hm_nonneg hm_bdd
  have hpt : ∀ θ, transform sm.upper θ - transform sm.lower θ ≤
      C * (transform s.upper θ - transform s.lower θ) := by
    intro θ
    simp only [sm, mulSymbolNonneg_upper, mulSymbolNonneg_lower]
    rw [hinter m s.upper θ, hinter m s.lower θ]
    have hsub : 0 ≤ transform s.upper θ - transform s.lower θ := s.transform_sub_nonneg θ
    calc
      symbol m θ * transform s.upper θ - symbol m θ * transform s.lower θ
        = symbol m θ * (transform s.upper θ - transform s.lower θ) := by ring
      _ ≤ C * (transform s.upper θ - transform s.lower θ) :=
          mul_le_mul_of_nonneg_right (hm_bdd θ) hsub
  calc
    sm.gap = ∫ θ, (transform sm.upper θ - transform sm.lower θ) ∂μ := sm.gap_eq_integral_sub
    _ ≤ ∫ θ, C * (transform s.upper θ - transform s.lower θ) ∂μ :=
        integral_mono sm.integrable_sub (s.integrable_sub.const_mul C) hpt
    _ = C * s.gap := by rw [integral_const_mul, s.gap_eq_integral_sub]

/-- **Sauvageot's Symmetrized Signed-Multiplier Sandwich**: given any bounded measurable spectral
multiplier `m ∈ ℳ` (`|symbol m θ| ≤ C`, no nonnegativity or lattice closure needed) and any
`s : AdmissibleSandwich transform μ g`, the symmetrized pair brackets `symbol m * g`. -/
@[expose, simps]
noncomputable def mulSymbolBounded (hinter : IsMultiplierIntertwining symbol transform) (m : ℳ)
    (hm_meas : AEStronglyMeasurable (symbol m) μ) {C : ℝ}
    (hm_bdd : ∀ θ, |symbol m θ| ≤ C) (s : AdmissibleSandwich transform μ g) :
    AdmissibleSandwich transform μ (fun θ ↦ symbol m θ * g θ) where
  lower := (1 / 2 : ℝ) • (m • (s.upper + s.lower)) - (C / 2 : ℝ) • (s.upper - s.lower)
  upper := (1 / 2 : ℝ) • (m • (s.upper + s.lower)) + (C / 2 : ℝ) • (s.upper - s.lower)
  lower_le θ := by
    simp only [LinearMap.map_sub, LinearMap.map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hinter m (s.upper + s.lower) θ, LinearMap.map_add, Pi.add_apply]
    have ⟨hm_low, hm_upp⟩ := abs_le.mp (hm_bdd θ)
    have h₁ : 0 ≤ (C + symbol m θ) * (g θ - transform s.lower θ) :=
      mul_nonneg (by linarith [hm_low]) (sub_nonneg.mpr (s.lower_le θ))
    have h₂ : 0 ≤ (C - symbol m θ) * (transform s.upper θ - g θ) :=
      mul_nonneg (by linarith [hm_upp]) (sub_nonneg.mpr (s.le_upper θ))
    have hexp : (C + symbol m θ) * (g θ - transform s.lower θ) +
        (C - symbol m θ) * (transform s.upper θ - g θ) =
        2 * (symbol m θ * g θ) - symbol m θ * (transform s.upper θ + transform s.lower θ) +
          C * (transform s.upper θ - transform s.lower θ) := by ring
    linarith [h₁, h₂, hexp]
  le_upper θ := by
    simp only [LinearMap.map_add, LinearMap.map_sub, LinearMap.map_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hinter m (s.upper + s.lower) θ, LinearMap.map_add, Pi.add_apply]
    have ⟨hm_low, hm_upp⟩ := abs_le.mp (hm_bdd θ)
    have h₁ : 0 ≤ (C - symbol m θ) * (g θ - transform s.lower θ) :=
      mul_nonneg (by linarith [hm_upp]) (sub_nonneg.mpr (s.lower_le θ))
    have h₂ : 0 ≤ (C + symbol m θ) * (transform s.upper θ - g θ) :=
      mul_nonneg (by linarith [hm_low]) (sub_nonneg.mpr (s.le_upper θ))
    have hexp : (C - symbol m θ) * (g θ - transform s.lower θ) +
        (C + symbol m θ) * (transform s.upper θ - g θ) =
        symbol m θ * (transform s.upper θ + transform s.lower θ) +
          C * (transform s.upper θ - transform s.lower θ) - 2 * (symbol m θ * g θ) := by ring
    linarith [h₁, h₂, hexp]
  integrable_lower := by
    have hnorm : ∀ᵐ θ ∂μ, ‖symbol m θ‖ ≤ C := Eventually.of_forall fun θ ↦ by
      simpa only [Real.norm_eq_abs] using hm_bdd θ
    have hsum_int : Integrable (transform (m • (s.upper + s.lower))) μ := by
      refine ((s.integrable_upper.add s.integrable_lower).bdd_mul hm_meas hnorm).congr
        (Eventually.of_forall fun θ ↦ ?_)
      rw [hinter m (s.upper + s.lower) θ, LinearMap.map_add]
    simp only [LinearMap.map_sub, LinearMap.map_smul]
    exact (hsum_int.smul (1 / 2 : ℝ)).sub (s.integrable_sub.smul (C / 2 : ℝ))
  integrable_upper := by
    have hnorm : ∀ᵐ θ ∂μ, ‖symbol m θ‖ ≤ C := Eventually.of_forall fun θ ↦ by
      simpa only [Real.norm_eq_abs] using hm_bdd θ
    have hsum_int : Integrable (transform (m • (s.upper + s.lower))) μ := by
      refine ((s.integrable_upper.add s.integrable_lower).bdd_mul hm_meas hnorm).congr
        (Eventually.of_forall fun θ ↦ ?_)
      rw [hinter m (s.upper + s.lower) θ, LinearMap.map_add]
    simp only [LinearMap.map_add, LinearMap.map_sub, LinearMap.map_smul]
    exact (hsum_int.smul (1 / 2 : ℝ)).add (s.integrable_sub.smul (C / 2 : ℝ))

/-- Exact `L¹(μ)` gap identity `(s.mulSymbolBounded ...).gap = C * s.gap` for Sauvageot's
symmetrized signed-multiplier sandwich. -/
theorem gap_mulSymbolBounded (hinter : IsMultiplierIntertwining symbol transform) (m : ℳ)
    (hm_meas : AEStronglyMeasurable (symbol m) μ) {C : ℝ}
    (hm_bdd : ∀ θ, |symbol m θ| ≤ C) (s : AdmissibleSandwich transform μ g) :
    (s.mulSymbolBounded hinter m hm_meas hm_bdd).gap = C * s.gap := by
  let sm := s.mulSymbolBounded hinter m hm_meas hm_bdd
  have hfun : (fun θ ↦ transform sm.upper θ - transform sm.lower θ) =
      fun θ ↦ C * (transform s.upper θ - transform s.lower θ) := by
    ext θ
    simp only [sm, mulSymbolBounded_upper, mulSymbolBounded_lower, LinearMap.map_add,
      LinearMap.map_sub, LinearMap.map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [sm.gap_eq_integral_sub, hfun, integral_const_mul, s.gap_eq_integral_sub]

end MultiplierScaling

end AdmissibleSandwich

end MultiplierSandwichCalculus

/-! ### 2. Bernstein-Center, Stone–Weierstrass, and Cocompact Barrier Density -/

section BernsteinBarrierDensity

/-- Given `φ ∈ C_c(Θ, ℝ)` and a continuous barrier function `B : Θ → ℝ` strictly positive on
`tsupport φ`, the pointwise quotient `θ ↦ φ θ / B θ` belongs to `C_c(Θ, ℝ)` with compact support
contained in `tsupport φ`. -/
noncomputable def compactlySupportedDivBarrier {Θ : Type*} [TopologicalSpace Θ]
    (φ : CompactlySupportedContinuousMap Θ ℝ) {B : Θ → ℝ} (hB_cont : Continuous B)
    (hB_pos : ∀ θ ∈ tsupport φ, 0 < B θ) :
    CompactlySupportedContinuousMap Θ ℝ where
  toFun θ := φ θ / B θ
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    by_cases hθ₀ : θ₀ ∈ tsupport φ
    · have hne : B θ₀ ≠ 0 := (hB_pos θ₀ hθ₀).ne'
      exact (φ.toContinuousMap.continuous.continuousAt).div hB_cont.continuousAt hne
    · have hzero : (fun θ ↦ φ θ / B θ) =ᶠ[𝓝 θ₀] 0 := by
        have hnhds : (tsupport φ)ᶜ ∈ 𝓝 θ₀ :=
          (isClosed_tsupport φ).isOpen_compl.mem_nhds hθ₀
        filter_upwards [hnhds] with θ hθ
        have hφ0 : φ θ = 0 := image_eq_zero_of_notMem_tsupport hθ
        simp only [hφ0, zero_div, Pi.zero_apply]
      exact continuousAt_const.congr hzero.symm
  hasCompactSupport' := by
    refine φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
    intro θ hθ hφ0
    exact hθ (by simp only [hφ0, zero_div])

/-- Exact pointwise recovery `(compactlySupportedDivBarrier φ hB_cont hB_pos θ) * B θ = φ θ` across
all `θ ∈ Θ` (both inside and outside `tsupport φ`). -/
@[simp]
theorem compactlySupportedDivBarrier_mul {Θ : Type*} [TopologicalSpace Θ]
    (φ : CompactlySupportedContinuousMap Θ ℝ) {B : Θ → ℝ} (hB_cont : Continuous B)
    (hB_pos : ∀ θ ∈ tsupport φ, 0 < B θ) (θ : Θ) :
    compactlySupportedDivBarrier φ hB_cont hB_pos θ * B θ = φ θ := by
  change (φ θ / B θ) * B θ = φ θ
  by_cases hθ : θ ∈ tsupport φ
  · exact div_mul_cancel₀ (φ θ) (hB_pos θ hθ).ne'
  · have hφ0 : φ θ = 0 := image_eq_zero_of_notMem_tsupport hθ
    simp only [hφ0, zero_div, zero_mul]

/-- Support containment `tsupport (compactlySupportedDivBarrier φ hB_cont hB_pos) ⊆ tsupport φ`. -/
theorem tsupport_compactlySupportedDivBarrier_subset {Θ : Type*} [TopologicalSpace Θ]
    (φ : CompactlySupportedContinuousMap Θ ℝ) {B : Θ → ℝ} (hB_cont : Continuous B)
    (hB_pos : ∀ θ ∈ tsupport φ, 0 < B θ) :
    tsupport (compactlySupportedDivBarrier φ hB_cont hB_pos) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro θ hθ
  refine subset_tsupport φ ?_
  intro hφ0
  have hval : compactlySupportedDivBarrier φ hB_cont hB_pos θ = φ θ / B θ := rfl
  exact hθ (by rw [hval, hφ0, zero_div])

/-- Internal helper turning a barrier-weighted uniform approximation `|g θ - transform f₀ θ| ≤
δ * transform b θ` into an explicit `AdmissibleSandwich` with `gap < ε`. -/
private theorem exists_sandwich_of_barrier_approx {𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜]
    [MeasurableSpace Θ] {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ} {g : Θ → ℝ}
    {b : 𝒜} (hb_nonneg : ∀ θ, 0 ≤ transform b θ) (hb_int : Integrable (transform b) μ)
    (happrox : ∀ {δ : ℝ}, 0 < δ → ∃ f₀ : 𝒜, Integrable (transform f₀) μ ∧
      ∀ θ : Θ, |g θ - transform f₀ θ| ≤ δ * transform b θ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ g, s.gap < ε := by
  set B : ℝ := ∫ θ, transform b θ ∂μ
  have hB_nonneg : 0 ≤ B := integral_nonneg hb_nonneg
  have hB1_pos : 0 < 2 * (B + 1) := by linarith [hB_nonneg]
  set δ : ℝ := ε / (2 * (B + 1))
  have hδ_pos : 0 < δ := div_pos hε hB1_pos
  obtain ⟨f₀, hf₀_int, hf₀_bd⟩ := happrox hδ_pos
  let s : AdmissibleSandwich transform μ g :=
    { lower := f₀ - δ • b
      upper := f₀ + δ • b
      lower_le := fun θ ↦ by
        have ⟨h₁, _⟩ := abs_le.mp (hf₀_bd θ)
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [h₁]
      le_upper := fun θ ↦ by
        have ⟨_, h₂⟩ := abs_le.mp (hf₀_bd θ)
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [h₂]
      integrable_lower := by
        rw [map_sub, map_smul]
        exact hf₀_int.sub (hb_int.smul δ)
      integrable_upper := by
        rw [map_add, map_smul]
        exact hf₀_int.add (hb_int.smul δ) }
  refine ⟨s, ?_⟩
  have hdiff : (fun θ ↦ transform s.upper θ - transform s.lower θ) =
      fun θ ↦ (2 * δ) * transform b θ := by
    ext θ
    simp only [s, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [s.gap_eq_sub, ← integral_sub s.integrable_upper s.integrable_lower, hdiff,
    integral_const_mul]
  change (2 * δ) * B < ε
  have hlt : (2 * δ) * B < (2 * δ) * (B + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have heq : (2 * δ) * (B + 1) = ε := by
    simp only [δ]
    field_simp [hB1_pos.ne']
  linarith [hlt, heq]

section MultiplierDensityTheorems

variable {ℳ 𝒜 Θ : Type*} [AddCommGroup 𝒜] [Module ℝ 𝒜] [SMul ℳ 𝒜]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
  {symbol : ℳ → C(Θ, ℝ)} {transform : 𝒜 →ₗ[ℝ] (Θ → ℝ)} {μ : Measure Θ}

/-- **Unramified Satake / Compact Bernstein-Component Barrier Density Theorem**: on a compact
topological measurable space `(Θ, μ)` (`[CompactSpace Θ] [IsFiniteMeasure μ]`), suppose `𝒜`
contains an element `b` whose spectral transform is continuous and strictly positive everywhere on
`Θ`, and `ℳ` acts on `𝒜` intertwining `symbol : ℳ → C(Θ, ℝ)` whose range contains a
point-separating subalgebra `A : Subalgebra ℝ C(Θ, ℝ)` (`A.SeparatesPoints`). Then
`HasBarrierUniformDensity transform μ` holds. -/
theorem hasBarrierUniformDensity_of_separatesPoints_compactSpace [CompactSpace Θ]
    [IsFiniteMeasure μ] (hinter : IsMultiplierIntertwining (fun m ↦ ⇑(symbol m)) transform)
    {b : 𝒜} (hb_cont : Continuous (transform b)) (hb_pos : ∀ θ : Θ, 0 < transform b θ)
    {A : Subalgebra ℝ C(Θ, ℝ)} (hsep : A.SeparatesPoints)
    (hsurj : ∀ a ∈ A, ∃ m : ℳ, symbol m = a) :
    HasBarrierUniformDensity transform μ := by
  intro φ
  refine ⟨b, fun θ ↦ (hb_pos θ).le,
    hb_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun {δ} hδ ↦ ?_⟩
  let q := compactlySupportedDivBarrier φ hb_cont (fun θ _ ↦ hb_pos θ)
  obtain ⟨⟨a, ha_mem⟩, ha_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
      (⇑q) q.toContinuousMap.continuous δ hδ
  obtain ⟨m, hm_eq⟩ := hsurj a ha_mem
  have hm_cont : Continuous (transform (m • b)) := by
    have hfun : transform (m • b) = fun θ ↦ symbol m θ * transform b θ :=
      funext fun θ ↦ hinter m b θ
    rw [hfun]
    exact (symbol m).continuous.mul hb_cont
  refine ⟨m • b, hm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun θ ↦ ?_⟩
  have hq_mul : q θ * transform b θ = φ θ :=
    compactlySupportedDivBarrier_mul φ hb_cont (fun x _ ↦ hb_pos x) θ
  have hlt : |a θ - q θ| < δ := by simpa only [Real.norm_eq_abs] using ha_approx θ
  have hqa : |q θ - symbol m θ| ≤ δ := by
    rw [hm_eq, abs_sub_comm]
    exact hlt.le
  calc
    |φ θ - transform (m • b) θ|
      = |q θ - symbol m θ| * transform b θ := by
          rw [hinter m b θ, ← hq_mul, ← sub_mul, abs_mul, abs_of_nonneg (hb_pos θ).le]
    _ ≤ δ * transform b θ := mul_le_mul_of_nonneg_right hqa (hb_pos θ).le

/-- Corollary of `hasBarrierUniformDensity_of_separatesPoints_compactSpace`: under the same
hypotheses on a compact finite-measure space `(Θ, μ)`, `IsSandwichDense transform μ` holds. -/
theorem isSandwichDense_of_separatesPoints_compactSpace [CompactSpace Θ] [IsFiniteMeasure μ]
    (hinter : IsMultiplierIntertwining (fun m ↦ ⇑(symbol m)) transform)
    {b : 𝒜} (hb_cont : Continuous (transform b)) (hb_pos : ∀ θ : Θ, 0 < transform b θ)
    {A : Subalgebra ℝ C(Θ, ℝ)} (hsep : A.SeparatesPoints)
    (hsurj : ∀ a ∈ A, ∃ m : ℳ, symbol m = a) :
    IsSandwichDense transform μ :=
  (hasBarrierUniformDensity_of_separatesPoints_compactSpace hinter hb_cont hb_pos
    hsep hsurj).isSandwichDense

/-- **Bernstein-Center Compact-Support Barrier Sandwich Theorem** (Sauvageot 1997, §§3–5): on an
arbitrary (not necessarily compact) topological measurable space `(Θ, μ)` with
`[OpensMeasurableSpace Θ]`, suppose every compact subset `K ⊆ Θ` admits a compactly supported
continuous `L¹(μ)` barrier `b ∈ 𝒜` (`0 ≤ transform b`, `HasCompactSupport (transform b)`,
`∀ θ ∈ K, 0 < transform b θ`), and `symbol : ℳ → C(Θ, ℝ)` intertwines `transform` and covers a
point-separating subalgebra `A : Subalgebra ℝ C(Θ, ℝ)`. Then every `φ ∈ C_c(Θ, ℝ)` admits
`ε`-tight admissible sandwiches in `𝒜` for every `ε > 0`. -/
theorem exists_admissibleSandwich_of_compactSupport_separatesPoints
    (hinter : IsMultiplierIntertwining (fun m ↦ ⇑(symbol m)) transform)
    (hbarrier : ∀ K : Set Θ, IsCompact K → ∃ b : 𝒜,
      (∀ θ, 0 ≤ transform b θ) ∧ Continuous (transform b) ∧
      HasCompactSupport (transform b) ∧ Integrable (transform b) μ ∧
      ∀ θ ∈ K, 0 < transform b θ)
    {A : Subalgebra ℝ C(Θ, ℝ)} (hsep : A.SeparatesPoints)
    (hsurj : ∀ a ∈ A, ∃ m : ℳ, symbol m = a)
    (φ : CompactlySupportedContinuousMap Θ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ φ, s.gap < ε := by
  obtain ⟨b, hb_nonneg, hb_cont, hb_supp, hb_int, hb_pos⟩ :=
    hbarrier (tsupport φ) φ.hasCompactSupport
  refine exists_sandwich_of_barrier_approx hb_nonneg hb_int (fun {δ} hδ ↦ ?_) hε
  let q := compactlySupportedDivBarrier φ hb_cont hb_pos
  obtain ⟨a, ha_mem, ha_approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hsep
      q.toContinuousMap hb_supp hδ
  obtain ⟨m, hm_eq⟩ := hsurj a ha_mem
  obtain ⟨C₀, hC₀⟩ := hb_supp.exists_bound_of_continuousOn (symbol m).continuous.continuousOn
  set C : ℝ := max C₀ 0
  have hmb_int : Integrable (transform (m • b)) μ := by
    have hmeas : AEStronglyMeasurable (transform (m • b)) μ := by
      have hfun : transform (m • b) = fun θ ↦ symbol m θ * transform b θ :=
        funext fun θ ↦ hinter m b θ
      rw [hfun]
      exact ((symbol m).continuous.mul hb_cont).aestronglyMeasurable
    refine (hb_int.const_mul C).mono' hmeas (Eventually.of_forall fun θ ↦ ?_)
    rw [hinter m b θ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg θ)]
    by_cases hθ : θ ∈ tsupport (transform b)
    · have hmC₀ : |symbol m θ| ≤ C₀ := by simpa only [Real.norm_eq_abs] using hC₀ θ hθ
      exact mul_le_mul_of_nonneg_right (hmC₀.trans (le_max_left C₀ 0)) (hb_nonneg θ)
    · have hb0 : transform b θ = 0 := image_eq_zero_of_notMem_tsupport hθ
      simp only [hb0, mul_zero, le_refl]
  refine ⟨m • b, hmb_int, fun θ ↦ ?_⟩
  by_cases hθ : θ ∈ tsupport (transform b)
  · have hq_mul : q θ * transform b θ = φ θ :=
      compactlySupportedDivBarrier_mul φ hb_cont hb_pos θ
    have hlt : |a θ - q θ| < δ := by
      simpa only [Real.norm_eq_abs, CompactlySupportedContinuousMap.coe_toContinuousMap]
        using ha_approx θ hθ
    have hdiff : |q θ - symbol m θ| ≤ δ := by
      rw [hm_eq, abs_sub_comm]
      exact hlt.le
    calc
      |φ θ - transform (m • b) θ|
        = |q θ - symbol m θ| * transform b θ := by
            rw [hinter m b θ, ← hq_mul, ← sub_mul, abs_mul, abs_of_nonneg (hb_nonneg θ)]
      _ ≤ δ * transform b θ := mul_le_mul_of_nonneg_right hdiff (hb_nonneg θ)
  · have hb0 : transform b θ = 0 := image_eq_zero_of_notMem_tsupport hθ
    have hθ_not_φ : θ ∉ tsupport φ := fun hmem ↦ by linarith [hb_pos θ hmem, hb0]
    have hφ0 : φ θ = 0 := image_eq_zero_of_notMem_tsupport hθ_not_φ
    rw [hinter m b θ, hb0, hφ0]
    simp only [mul_zero, sub_self, abs_zero, le_refl]

/-- **Sauvageot's Cocompact Two-Barrier Multiplier Sandwich Theorem** (Sauvageot 1997, §6 and
Lemme 7.1): on a non-compact space `(Θ, μ)` where spectral barriers do not have compact support
(such as archimedean Harish-Chandra / Paley–Wiener / Gaussian transforms), suppose `b₀, b_dom ∈ 𝒜`
are nonnegative `L¹(μ)` barriers such that `b₀` is continuous and strictly positive on `tsupport φ`,
`transform b₀ θ ≤ η * transform b_dom θ` outside a compact superset `K_η ⊇ tsupport φ` for every
`η > 0`, and bounded continuous multipliers in `ℳ` approximate `C_c(Θ, ℝ)` uniformly on compact
sets while remaining globally bounded. Then `φ` admits `ε`-tight admissible sandwiches in `𝒜`
relative to the combined barrier `b₀ + b_dom`. -/
theorem exists_admissibleSandwich_of_cocompact_barriers
    (hinter : IsMultiplierIntertwining (fun m ↦ ⇑(symbol m)) transform)
    (φ : CompactlySupportedContinuousMap Θ ℝ)
    {b₀ b_dom : 𝒜}
    (hb₀_nonneg : ∀ θ, 0 ≤ transform b₀ θ) (hb₀_cont : Continuous (transform b₀))
    (hb₀_int : Integrable (transform b₀) μ) (hb₀_pos : ∀ θ ∈ tsupport φ, 0 < transform b₀ θ)
    (hb_dom_nonneg : ∀ θ, 0 ≤ transform b_dom θ) (hb_dom_int : Integrable (transform b_dom) μ)
    (hcocompact : ∀ {η : ℝ}, 0 < η → ∃ K : Set Θ, IsCompact K ∧ tsupport φ ⊆ K ∧
      ∀ θ, θ ∉ K → transform b₀ θ ≤ η * transform b_dom θ)
    (happrox_bdd : ∀ q : CompactlySupportedContinuousMap Θ ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ K : Set Θ, IsCompact K →
        ∃ m : ℳ, (∀ θ, |symbol m θ| ≤ M) ∧ ∀ θ ∈ K, |q θ - symbol m θ| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform μ φ, s.gap < ε := by
  let q := compactlySupportedDivBarrier φ hb₀_cont hb₀_pos
  obtain ⟨M, hM_nonneg, hM_approx⟩ := happrox_bdd q
  have hb_sum_nonneg : ∀ θ, 0 ≤ transform (b₀ + b_dom) θ := fun θ ↦ by
    rw [map_add, Pi.add_apply]
    exact add_nonneg (hb₀_nonneg θ) (hb_dom_nonneg θ)
  have hb_sum_int : Integrable (transform (b₀ + b_dom)) μ := by
    rw [map_add]
    exact hb₀_int.add hb_dom_int
  refine exists_sandwich_of_barrier_approx hb_sum_nonneg hb_sum_int (fun {δ} hδ ↦ ?_) hε
  have hM1_pos : 0 < M + 1 := by linarith [hM_nonneg]
  set η : ℝ := δ / (M + 1)
  have hη_pos : 0 < η := div_pos hδ hM1_pos
  obtain ⟨K, hK_compact, hsupp_sub_K, htail⟩ := hcocompact hη_pos
  obtain ⟨m, hm_bdd, hm_K⟩ := hM_approx hδ K hK_compact
  have hmb₀_int : Integrable (transform (m • b₀)) μ := by
    have hnorm : ∀ᵐ θ ∂μ, ‖(symbol m : Θ → ℝ) θ‖ ≤ M := Eventually.of_forall fun θ ↦ by
      simpa only [Real.norm_eq_abs] using hm_bdd θ
    refine (hb₀_int.bdd_mul (symbol m).continuous.aestronglyMeasurable hnorm).congr
      (Eventually.of_forall fun θ ↦ (hinter m b₀ θ).symm)
  refine ⟨m • b₀, hmb₀_int, fun θ ↦ ?_⟩
  rw [map_add, Pi.add_apply]
  by_cases hθ : θ ∈ K
  · have hq_mul : q θ * transform b₀ θ = φ θ :=
      compactlySupportedDivBarrier_mul φ hb₀_cont hb₀_pos θ
    calc
      |φ θ - transform (m • b₀) θ|
        = |q θ - symbol m θ| * transform b₀ θ := by
            rw [hinter m b₀ θ, ← hq_mul, ← sub_mul, abs_mul, abs_of_nonneg (hb₀_nonneg θ)]
      _ ≤ δ * transform b₀ θ := mul_le_mul_of_nonneg_right (hm_K θ hθ) (hb₀_nonneg θ)
      _ ≤ δ * (transform b₀ θ + transform b_dom θ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb_dom_nonneg θ)) hδ.le
  · have hnot_supp : θ ∉ tsupport φ := fun hmem ↦ hθ (hsupp_sub_K hmem)
    have hφ0 : φ θ = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
    have hM_le : M ≤ M + 1 := by linarith
    have hηM : (M + 1) * η = δ := mul_div_cancel₀ δ hM1_pos.ne'
    calc
      |φ θ - transform (m • b₀) θ|
        = |symbol m θ| * transform b₀ θ := by
            rw [hφ0, zero_sub, abs_neg, hinter m b₀ θ, abs_mul, abs_of_nonneg (hb₀_nonneg θ)]
      _ ≤ (M + 1) * (η * transform b_dom θ) :=
          mul_le_mul ((hm_bdd θ).trans hM_le) (htail θ hθ) (hb₀_nonneg θ) hM1_pos.le
      _ = δ * transform b_dom θ := by rw [← mul_assoc, hηM]
      _ ≤ δ * (transform b₀ θ + transform b_dom θ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hb₀_nonneg θ)) hδ.le

end MultiplierDensityTheorems

end BernsteinBarrierDensity

/-! ### 3. Product-Place Continuity Sets and Bilinear Tensor Sandwiches -/

section ProductContinuityAndTensor

/-- **Product Preservation of Continuity Sets (`IsContinuitySet.prod`)**: for any topological
measurable spaces `Θ₁, Θ₂` and measures `μ₁ : Measure Θ₁`, `μ₂ : Measure Θ₂`, if `Ω₁ ⊆ Θ₁` is a
`μ₁`-continuity set and `Ω₂ ⊆ Θ₂` is a `μ₂`-continuity set, then the Cartesian product
`Ω₁ ×ˢ Ω₂ ⊆ Θ₁ × Θ₂` is a `(μ₁.prod μ₂)`-continuity set. -/
theorem IsContinuitySet.prod {Θ₁ Θ₂ : Type*} [TopologicalSpace Θ₁] [TopologicalSpace Θ₂]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂}
    {Ω₁ : Set Θ₁} {Ω₂ : Set Θ₂}
    (h₁ : IsContinuitySet μ₁ Ω₁) (h₂ : IsContinuitySet μ₂ Ω₂) :
    IsContinuitySet (μ₁.prod μ₂) (Ω₁ ×ˢ Ω₂) := by
  rw [isContinuitySet_iff] at h₁ h₂ ⊢
  by_cases hS : SFinite μ₂
  · rw [frontier_prod_eq]
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, h₂, mul_zero]
    · rw [Measure.prod_prod, h₁, zero_mul]
  · rw [Measure.prod_eq_zero_of_not_sfinite hS]
    rfl

/-- Right-universal cylinder continuity set: if `Ω₁ ⊆ Θ₁` is a `μ₁`-continuity set, then
`Ω₁ ×ˢ Set.univ` is a `(μ₁.prod μ₂)`-continuity set. -/
theorem IsContinuitySet.prod_univ {Θ₁ Θ₂ : Type*} [TopologicalSpace Θ₁] [TopologicalSpace Θ₂]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {μ₁ : Measure Θ₁} (μ₂ : Measure Θ₂)
    {Ω₁ : Set Θ₁} (h₁ : IsContinuitySet μ₁ Ω₁) :
    IsContinuitySet (μ₁.prod μ₂) (Ω₁ ×ˢ (Set.univ : Set Θ₂)) :=
  h₁.prod (isContinuitySet_univ μ₂)

/-- Left-universal cylinder continuity set: if `Ω₂ ⊆ Θ₂` is a `μ₂`-continuity set, then
`Set.univ ×ˢ Ω₂` is a `(μ₁.prod μ₂)`-continuity set. -/
theorem IsContinuitySet.univ_prod {Θ₁ Θ₂ : Type*} [TopologicalSpace Θ₁] [TopologicalSpace Θ₂]
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] (μ₁ : Measure Θ₁) {μ₂ : Measure Θ₂}
    {Ω₂ : Set Θ₂} (h₂ : IsContinuitySet μ₂ Ω₂) :
    IsContinuitySet (μ₁.prod μ₂) ((Set.univ : Set Θ₁) ×ˢ Ω₂) :=
  (isContinuitySet_univ μ₁).prod h₂

/-- Product interior-closure measure identity for continuity sets `Ω₁, Ω₂`. -/
theorem IsContinuitySet.measure_prod_closure_eq_interior {Θ₁ Θ₂ : Type*}
    [TopologicalSpace Θ₁] [TopologicalSpace Θ₂] [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} {Ω₁ : Set Θ₁} {Ω₂ : Set Θ₂}
    (h₁ : IsContinuitySet μ₁ Ω₁) (h₂ : IsContinuitySet μ₂ Ω₂) :
    (μ₁.prod μ₂) (closure (Ω₁ ×ˢ Ω₂)) = (μ₁.prod μ₂) (interior (Ω₁ ×ˢ Ω₂)) :=
  (h₁.prod h₂).measure_closure_eq_interior

/-- A bilinear map `tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂` realizes a **factorizable two-place spectral
transform** if `transform₁₂ (tensor f₁ f₂) (θ₁, θ₂) = transform₁ f₁ θ₁ * transform₂ f₂ θ₂` for all
`f₁ ∈ 𝒜₁`, `f₂ ∈ 𝒜₂`, and `(θ₁, θ₂) ∈ Θ₁ × Θ₂`. -/
@[expose]
def IsFactorizableTransform {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂]
    (tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂)
    (transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)) (transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ))
    (transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)) : Prop :=
  ∀ (f₁ : 𝒜₁) (f₂ : 𝒜₂) (p : Θ₁ × Θ₂),
    transform₁₂ (tensor f₁ f₂) p = transform₁ f₁ p.1 * transform₂ f₂ p.2

/-- Explicit quantifier characterization of `IsFactorizableTransform`. -/
theorem isFactorizableTransform_iff {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂]
    {tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂}
    {transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)} {transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)}
    {transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)} :
    IsFactorizableTransform tensor transform₁ transform₂ transform₁₂ ↔
      ∀ (f₁ : 𝒜₁) (f₂ : 𝒜₂) (p : Θ₁ × Θ₂),
        transform₁₂ (tensor f₁ f₂) p = transform₁ f₁ p.1 * transform₂ f₂ p.2 :=
  Iff.rfl

/-- Canonical algebraic tensor-product spectral transform `(𝒜₁ ⊗[ℝ] 𝒜₂) →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)`
induced by `transform₁` and `transform₂` via `TensorProduct.lift`. -/
@[expose]
def tensorTransform {𝒜₁ 𝒜₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    (transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)) (transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)) :
    (𝒜₁ ⊗[ℝ] 𝒜₂) →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ) :=
  TensorProduct.lift
    { toFun := fun f₁ ↦
        { toFun := fun f₂ p ↦ transform₁ f₁ p.1 * transform₂ f₂ p.2
          map_add' := fun g₁ g₂ ↦ by
            ext p
            simp only [map_add, Pi.add_apply]
            ring
          map_smul' := fun c g ↦ by
            ext p
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun f₁ f₂ ↦ by
        ext g p
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        ext g p
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }

/-- Evaluation of `tensorTransform` on a pure tensor `f₁ ⊗ₜ[ℝ] f₂`. -/
@[simp]
theorem tensorTransform_tmul {𝒜₁ 𝒜₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    (transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)) (transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ))
    (f₁ : 𝒜₁) (f₂ : 𝒜₂) (p : Θ₁ × Θ₂) :
    tensorTransform transform₁ transform₂ (f₁ ⊗ₜ[ℝ] f₂) p =
      transform₁ f₁ p.1 * transform₂ f₂ p.2 :=
  rfl

/-- `TensorProduct.mk ℝ 𝒜₁ 𝒜₂` satisfies `IsFactorizableTransform` with respect to
`tensorTransform transform₁ transform₂`. -/
theorem isFactorizableTransform_tensorTransform {𝒜₁ 𝒜₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    (transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)) (transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)) :
    IsFactorizableTransform (TensorProduct.mk ℝ 𝒜₁ 𝒜₂) transform₁ transform₂
      (tensorTransform transform₁ transform₂) := fun _ _ _ ↦ rfl

/-- Canonical ℝ-bilinear pure-tensor map `C_c(Θ₁, ℝ) →ₗ[ℝ] C_c(Θ₂, ℝ) →ₗ[ℝ] C_c(Θ₁ × Θ₂, ℝ)`
sending `(φ₁, φ₂)` to `p ↦ φ₁ p.1 * φ₂ p.2`. -/
def prodCompactlySupported (Θ₁ Θ₂ : Type*) [TopologicalSpace Θ₁] [TopologicalSpace Θ₂] :
    CompactlySupportedContinuousMap Θ₁ ℝ →ₗ[ℝ]
      CompactlySupportedContinuousMap Θ₂ ℝ →ₗ[ℝ]
        CompactlySupportedContinuousMap (Θ₁ × Θ₂) ℝ where
  toFun φ₁ :=
    { toFun := fun φ₂ ↦
        { toFun := fun p ↦ φ₁ p.1 * φ₂ p.2
          continuous_toFun :=
            (φ₁.toContinuousMap.continuous.comp continuous_fst).mul
              (φ₂.toContinuousMap.continuous.comp continuous_snd)
          hasCompactSupport' := by
            have hcompact : IsCompact (tsupport φ₁ ×ˢ tsupport φ₂) :=
              φ₁.hasCompactSupport.prod φ₂.hasCompactSupport
            refine hcompact.of_isClosed_subset (isClosed_tsupport _) ?_
            change closure (support _) ⊆ closure (support φ₁) ×ˢ closure (support φ₂)
            rw [← closure_prod_eq]
            refine closure_mono fun p hp ↦ ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩ }
      map_add' := fun ψ₁ ψ₂ ↦ CompactlySupportedContinuousMap.ext fun p ↦ by
        change φ₁ p.1 * (ψ₁ p.2 + ψ₂ p.2) = φ₁ p.1 * ψ₁ p.2 + φ₁ p.1 * ψ₂ p.2
        ring
      map_smul' := fun c ψ ↦ CompactlySupportedContinuousMap.ext fun p ↦ by
        change φ₁ p.1 * (c * ψ p.2) = c * (φ₁ p.1 * ψ p.2)
        ring }
  map_add' φ₁ φ₂ := LinearMap.ext fun ψ ↦ CompactlySupportedContinuousMap.ext fun p ↦ by
    change (φ₁ p.1 + φ₂ p.1) * ψ p.2 = φ₁ p.1 * ψ p.2 + φ₂ p.1 * ψ p.2
    ring
  map_smul' c φ := LinearMap.ext fun ψ ↦ CompactlySupportedContinuousMap.ext fun p ↦ by
    change (c * φ p.1) * ψ p.2 = c * (φ p.1 * ψ p.2)
    ring

/-- `prodCompactlySupported Θ₁ Θ₂` satisfies `IsFactorizableTransform` with respect to
`compactlySupportedToFun`. -/
theorem isFactorizableTransform_prodCompactlySupported (Θ₁ Θ₂ : Type*)
    [TopologicalSpace Θ₁] [TopologicalSpace Θ₂] :
    IsFactorizableTransform (prodCompactlySupported Θ₁ Θ₂)
      (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂)
      (compactlySupportedToFun (Θ₁ × Θ₂)) := fun _ _ _ ↦ rfl

/-- Product `L¹(μ₁.prod μ₂)` integrability of a pure tensor `tensor f₁ f₂` under a factorizable
spectral transform. -/
theorem integrable_tensor_of_factorizable {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
    [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
    [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂] [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
    {tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂}
    {transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)} {transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)}
    {transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)}
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} {f₁ : 𝒜₁} {f₂ : 𝒜₂}
    (hf₁ : Integrable (transform₁ f₁) μ₁) (hf₂ : Integrable (transform₂ f₂) μ₂) :
    Integrable (transform₁₂ (tensor f₁ f₂)) (μ₁.prod μ₂) :=
  (Integrable.mul_prod hf₁ hf₂).congr (Eventually.of_forall fun p ↦ (hfac f₁ f₂ p).symm)

namespace AdmissibleSandwich

section FactorizableTensor

variable {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
  [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
  [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂] [MeasurableSpace Θ₁] [MeasurableSpace Θ₂]
  {tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂}
  {transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)} {transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)}
  {transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)}
  {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} {g₁ : Θ₁ → ℝ} {g₂ : Θ₂ → ℝ}

/-- **Sauvageot's Bilinear Tensor Sandwich (`prodNonneg`)** (Sauvageot 1997, §7.3; Shin 2012,
Lemma 2.7): given admissible sandwiches `s₁` for `g₁ ≥ 0` on `(Θ₁, μ₁)` and `s₂` for `g₂ ≥ 0` on
`(Θ₂, μ₂)` (with **no** sign restriction on `transform₁ s₁.lower` or `transform₂ s₂.lower`), the
pair `lower = tensor s₁.upper s₂.lower + tensor s₁.lower s₂.upper - tensor s₁.upper s₂.upper`,
`upper = tensor s₁.upper s₂.upper` brackets `p ↦ g₁ p.1 * g₂ p.2` on `(Θ₁ × Θ₂, μ₁.prod μ₂)`. -/
@[expose, simps]
def prodNonneg (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hg₁ : ∀ θ₁, 0 ≤ g₁ θ₁) (hg₂ : ∀ θ₂, 0 ≤ g₂ θ₂)
    (s₁ : AdmissibleSandwich transform₁ μ₁ g₁) (s₂ : AdmissibleSandwich transform₂ μ₂ g₂) :
    AdmissibleSandwich transform₁₂ (μ₁.prod μ₂) (fun p : Θ₁ × Θ₂ ↦ g₁ p.1 * g₂ p.2) where
  lower := tensor s₁.upper s₂.lower + tensor s₁.lower s₂.upper - tensor s₁.upper s₂.upper
  upper := tensor s₁.upper s₂.upper
  lower_le p := by
    simp only [map_sub, map_add, Pi.sub_apply, Pi.add_apply]
    rw [hfac s₁.upper s₂.lower p, hfac s₁.lower s₂.upper p, hfac s₁.upper s₂.upper p]
    have hu₁_nonneg : 0 ≤ transform₁ s₁.upper p.1 := (hg₁ p.1).trans (s₁.le_upper p.1)
    have hu₂_nonneg : 0 ≤ transform₂ s₂.upper p.2 := (hg₂ p.2).trans (s₂.le_upper p.2)
    have h₁ : 0 ≤ transform₁ s₁.upper p.1 * (g₂ p.2 - transform₂ s₂.lower p.2) :=
      mul_nonneg hu₁_nonneg (sub_nonneg.mpr (s₂.lower_le p.2))
    have h₂ : 0 ≤ (g₁ p.1 - transform₁ s₁.lower p.1) * transform₂ s₂.upper p.2 :=
      mul_nonneg (sub_nonneg.mpr (s₁.lower_le p.1)) hu₂_nonneg
    have h₃ : 0 ≤ (transform₁ s₁.upper p.1 - g₁ p.1) * (transform₂ s₂.upper p.2 - g₂ p.2) :=
      mul_nonneg (sub_nonneg.mpr (s₁.le_upper p.1)) (sub_nonneg.mpr (s₂.le_upper p.2))
    have hexp : transform₁ s₁.upper p.1 * (g₂ p.2 - transform₂ s₂.lower p.2) +
        (g₁ p.1 - transform₁ s₁.lower p.1) * transform₂ s₂.upper p.2 +
        (transform₁ s₁.upper p.1 - g₁ p.1) * (transform₂ s₂.upper p.2 - g₂ p.2) =
        g₁ p.1 * g₂ p.2 -
          (transform₁ s₁.upper p.1 * transform₂ s₂.lower p.2 +
            transform₁ s₁.lower p.1 * transform₂ s₂.upper p.2 -
            transform₁ s₁.upper p.1 * transform₂ s₂.upper p.2) := by ring
    linarith [h₁, h₂, h₃, hexp]
  le_upper p := by
    rw [hfac]
    exact mul_le_mul (s₁.le_upper p.1) (s₂.le_upper p.2) (hg₂ p.2)
      ((hg₁ p.1).trans (s₁.le_upper p.1))
  integrable_lower := by
    rw [map_sub, map_add]
    exact ((integrable_tensor_of_factorizable hfac s₁.integrable_upper s₂.integrable_lower).add
      (integrable_tensor_of_factorizable hfac s₁.integrable_lower s₂.integrable_upper)).sub
        (integrable_tensor_of_factorizable hfac s₁.integrable_upper s₂.integrable_upper)
  integrable_upper :=
    integrable_tensor_of_factorizable hfac s₁.integrable_upper s₂.integrable_upper

/-- **Exact Fubini `L¹(μ₁.prod μ₂)` Gap Identity for `AdmissibleSandwich.prodNonneg`**: for
`s`-finite measures `μ₁, μ₂`, `(prodNonneg hfac hg₁ hg₂ s₁ s₂).gap =
(∫ transform₁ s₁.upper dμ₁) * s₂.gap + s₁.gap * (∫ transform₂ s₂.upper dμ₂)`. -/
theorem gap_prodNonneg [SFinite μ₁] [SFinite μ₂]
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hg₁ : ∀ θ₁, 0 ≤ g₁ θ₁) (hg₂ : ∀ θ₂, 0 ≤ g₂ θ₂)
    (s₁ : AdmissibleSandwich transform₁ μ₁ g₁) (s₂ : AdmissibleSandwich transform₂ μ₂ g₂) :
    (prodNonneg hfac hg₁ hg₂ s₁ s₂).gap =
      (∫ θ₁, transform₁ s₁.upper θ₁ ∂μ₁) * s₂.gap +
        s₁.gap * (∫ θ₂, transform₂ s₂.upper θ₂ ∂μ₂) := by
  let sp := prodNonneg hfac hg₁ hg₂ s₁ s₂
  have hfun : (fun p : Θ₁ × Θ₂ ↦ transform₁₂ sp.upper p - transform₁₂ sp.lower p) =
      fun p : Θ₁ × Θ₂ ↦
        transform₁ s₁.upper p.1 * (transform₂ s₂.upper p.2 - transform₂ s₂.lower p.2) +
          (transform₁ s₁.upper p.1 - transform₁ s₁.lower p.1) * transform₂ s₂.upper p.2 := by
    ext p
    simp only [sp, prodNonneg_upper, prodNonneg_lower, map_sub, map_add, Pi.sub_apply,
      Pi.add_apply]
    rw [hfac s₁.upper s₂.upper p, hfac s₁.upper s₂.lower p, hfac s₁.lower s₂.upper p]
    ring
  have hint₁ : Integrable (fun p : Θ₁ × Θ₂ ↦
      transform₁ s₁.upper p.1 * (transform₂ s₂.upper p.2 - transform₂ s₂.lower p.2))
      (μ₁.prod μ₂) := Integrable.mul_prod s₁.integrable_upper s₂.integrable_sub
  have hint₂ : Integrable (fun p : Θ₁ × Θ₂ ↦
      (transform₁ s₁.upper p.1 - transform₁ s₁.lower p.1) * transform₂ s₂.upper p.2)
      (μ₁.prod μ₂) := Integrable.mul_prod s₁.integrable_sub s₂.integrable_upper
  let hsub₂ : Θ₂ → ℝ := fun θ₂ ↦ transform₂ s₂.upper θ₂ - transform₂ s₂.lower θ₂
  let hsub₁ : Θ₁ → ℝ := fun θ₁ ↦ transform₁ s₁.upper θ₁ - transform₁ s₁.lower θ₁
  rw [sp.gap_eq_integral_sub, hfun, integral_add hint₁ hint₂,
    integral_prod_mul (transform₁ s₁.upper) hsub₂,
    integral_prod_mul hsub₁ (transform₂ s₂.upper),
    ← s₁.gap_eq_integral_sub, ← s₂.gap_eq_integral_sub]

/-- Quantitative upper bound on `(prodNonneg hfac hg₁ hg₂ s₁ s₂).gap` purely in terms of the
target `L¹` integrals `∫ g₁ dμ₁`, `∫ g₂ dμ₂` and the factor gaps `s₁.gap, s₂.gap`. -/
theorem gap_prodNonneg_le [SFinite μ₁] [SFinite μ₂]
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hg₁ : ∀ θ₁, 0 ≤ g₁ θ₁) (hg₂ : ∀ θ₂, 0 ≤ g₂ θ₂)
    (hg₁_meas : AEStronglyMeasurable g₁ μ₁) (hg₂_meas : AEStronglyMeasurable g₂ μ₂)
    (s₁ : AdmissibleSandwich transform₁ μ₁ g₁) (s₂ : AdmissibleSandwich transform₂ μ₂ g₂) :
    (prodNonneg hfac hg₁ hg₂ s₁ s₂).gap ≤
      ((∫ θ₁, g₁ θ₁ ∂μ₁) + s₁.gap) * s₂.gap +
        s₁.gap * ((∫ θ₂, g₂ θ₂ ∂μ₂) + s₂.gap) := by
  rw [gap_prodNonneg hfac hg₁ hg₂ s₁ s₂]
  have hu₁ : (∫ θ₁, transform₁ s₁.upper θ₁ ∂μ₁) ≤ (∫ θ₁, g₁ θ₁ ∂μ₁) + s₁.gap := by
    have hlow := s₁.integral_lower_le hg₁_meas
    have hsub := s₁.gap_eq_sub
    linarith [hlow, hsub]
  have hu₂ : (∫ θ₂, transform₂ s₂.upper θ₂ ∂μ₂) ≤ (∫ θ₂, g₂ θ₂ ∂μ₂) + s₂.gap := by
    have hlow := s₂.integral_lower_le hg₂_meas
    have hsub := s₂.gap_eq_sub
    linarith [hlow, hsub]
  exact add_le_add (mul_le_mul_of_nonneg_right hu₁ s₂.gap_nonneg)
    (mul_le_mul_of_nonneg_left hu₂ s₁.gap_nonneg)

/-- Pure-tensor specialization `(tensor s₁.lower s₂.lower, tensor s₁.upper s₂.upper)` when both
lower transforms `transform₁ s₁.lower` and `transform₂ s₂.lower` are already nonnegative. -/
@[expose, simps]
def prodOfLowerNonneg (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (s₁ : AdmissibleSandwich transform₁ μ₁ g₁) (s₂ : AdmissibleSandwich transform₂ μ₂ g₂)
    (hl₁ : ∀ θ₁, 0 ≤ transform₁ s₁.lower θ₁) (hl₂ : ∀ θ₂, 0 ≤ transform₂ s₂.lower θ₂) :
    AdmissibleSandwich transform₁₂ (μ₁.prod μ₂) (fun p : Θ₁ × Θ₂ ↦ g₁ p.1 * g₂ p.2) where
  lower := tensor s₁.lower s₂.lower
  upper := tensor s₁.upper s₂.upper
  lower_le p := by
    rw [hfac]
    exact mul_le_mul (s₁.lower_le p.1) (s₂.lower_le p.2) (hl₂ p.2)
      ((hl₁ p.1).trans (s₁.lower_le p.1))
  le_upper p := by
    rw [hfac]
    exact mul_le_mul (s₁.le_upper p.1) (s₂.le_upper p.2)
      ((hl₂ p.2).trans (s₂.lower_le p.2))
      (((hl₁ p.1).trans (s₁.lower_le p.1)).trans (s₁.le_upper p.1))
  integrable_lower :=
    integrable_tensor_of_factorizable hfac s₁.integrable_lower s₂.integrable_lower
  integrable_upper :=
    integrable_tensor_of_factorizable hfac s₁.integrable_upper s₂.integrable_upper

/-- Exact Fubini `L¹(μ₁.prod μ₂)` gap formula for `AdmissibleSandwich.prodOfLowerNonneg`. -/
theorem gap_prodOfLowerNonneg [SFinite μ₁] [SFinite μ₂]
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (s₁ : AdmissibleSandwich transform₁ μ₁ g₁) (s₂ : AdmissibleSandwich transform₂ μ₂ g₂)
    (hl₁ : ∀ θ₁, 0 ≤ transform₁ s₁.lower θ₁) (hl₂ : ∀ θ₂, 0 ≤ transform₂ s₂.lower θ₂) :
    (prodOfLowerNonneg hfac s₁ s₂ hl₁ hl₂).gap =
      (∫ θ₁, transform₁ s₁.upper θ₁ ∂μ₁) * (∫ θ₂, transform₂ s₂.upper θ₂ ∂μ₂) -
        (∫ θ₁, transform₁ s₁.lower θ₁ ∂μ₁) * (∫ θ₂, transform₂ s₂.lower θ₂ ∂μ₂) := by
  let sp := prodOfLowerNonneg hfac s₁ s₂ hl₁ hl₂
  rw [sp.gap_eq_sub]
  have hu : transform₁₂ sp.upper = fun p : Θ₁ × Θ₂ ↦
      transform₁ s₁.upper p.1 * transform₂ s₂.upper p.2 := funext fun p ↦ hfac _ _ p
  have hl : transform₁₂ sp.lower = fun p : Θ₁ × Θ₂ ↦
      transform₁ s₁.lower p.1 * transform₂ s₂.lower p.2 := funext fun p ↦ hfac _ _ p
  rw [hu, hl, integral_prod_mul, integral_prod_mul]

end FactorizableTensor

end AdmissibleSandwich

end ProductContinuityAndTensor

/-! ### 4. Multi-Place Product Sauvageot Plancherel Equidistribution -/

section ProductSauvageotEquidistribution

variable {𝒜₁ 𝒜₂ 𝒜₁₂ Θ₁ Θ₂ : Type*}
  [AddCommGroup 𝒜₁] [Module ℝ 𝒜₁] [AddCommGroup 𝒜₂] [Module ℝ 𝒜₂]
  [AddCommGroup 𝒜₁₂] [Module ℝ 𝒜₁₂]
  [TopologicalSpace Θ₁] [T2Space Θ₁] [LocallyCompactSpace Θ₁] [MeasurableSpace Θ₁] [BorelSpace Θ₁]
  [TopologicalSpace Θ₂] [T2Space Θ₂] [LocallyCompactSpace Θ₂] [MeasurableSpace Θ₂] [BorelSpace Θ₂]
  {tensor : 𝒜₁ →ₗ[ℝ] 𝒜₂ →ₗ[ℝ] 𝒜₁₂}
  {transform₁ : 𝒜₁ →ₗ[ℝ] (Θ₁ → ℝ)} {transform₂ : 𝒜₂ →ₗ[ℝ] (Θ₂ → ℝ)}
  {transform₁₂ : 𝒜₁₂ →ₗ[ℝ] (Θ₁ × Θ₂ → ℝ)}
  {μ₁ : Measure Θ₁} {μ₂ : Measure Θ₂} [SFinite μ₁] [SFinite μ₂]
  [IsFiniteMeasureOnCompacts μ₁] [μ₁.OuterRegular] [μ₁.InnerRegularCompactLTTop]
  [IsFiniteMeasureOnCompacts μ₂] [μ₂.OuterRegular] [μ₂.InnerRegularCompactLTTop]

/-- Internal helper producing `ε`-tight factorizable sandwiches on `Θ₁ × Θ₂` for nonnegative
factorized continuous weights `w₁ ≥ 0`, `w₂ ≥ 0` on a product continuity set `Ω₁ ×ˢ Ω₂`. -/
private theorem exists_admissibleSandwich_prod_indicator_nonneg
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_cont : IsContinuitySet μ₁ Ω₁)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_cont : IsContinuitySet μ₂ Ω₂)
    {w₁ : Θ₁ → ℝ} (hw₁_cont : Continuous w₁) (hw₁_nonneg : ∀ θ₁, 0 ≤ w₁ θ₁)
    {w₂ : Θ₂ → ℝ} (hw₂_cont : Continuous w₂) (hw₂_nonneg : ∀ θ₂, 0 ≤ w₂ θ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform₁₂ (μ₁.prod μ₂)
        ((Ω₁ ×ˢ Ω₂).indicator (fun p : Θ₁ × Θ₂ ↦ w₁ p.1 * w₂ p.2)),
      s.gap < ε := by
  let g₁ : Θ₁ → ℝ := Ω₁.indicator w₁
  let g₂ : Θ₂ → ℝ := Ω₂.indicator w₂
  have hg₁_nonneg : ∀ θ₁, 0 ≤ g₁ θ₁ := fun θ₁ ↦ Set.indicator_nonneg (fun x _ ↦ hw₁_nonneg x) θ₁
  have hg₂_nonneg : ∀ θ₂, 0 ≤ g₂ θ₂ := fun θ₂ ↦ Set.indicator_nonneg (fun y _ ↦ hw₂_nonneg y) θ₂
  have hg₁_meas : AEStronglyMeasurable g₁ μ₁ := hw₁_cont.aestronglyMeasurable.indicator hΩ₁_meas
  have hg₂_meas : AEStronglyMeasurable g₂ μ₂ := hw₂_cont.aestronglyMeasurable.indicator hΩ₂_meas
  set I₁ : ℝ := ∫ θ₁, g₁ θ₁ ∂μ₁
  set I₂ : ℝ := ∫ θ₂, g₂ θ₂ ∂μ₂
  have hI₁_nonneg : 0 ≤ I₁ := integral_nonneg hg₁_nonneg
  have hI₂_nonneg : 0 ≤ I₂ := integral_nonneg hg₂_nonneg
  set M : ℝ := I₁ + I₂ + 2
  have h2M_pos : 0 < 2 * M := by linarith [hI₁_nonneg, hI₂_nonneg]
  set δ : ℝ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε h2M_pos)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_div : δ ≤ ε / (2 * M) := min_le_right _ _
  obtain ⟨s₁, hs₁⟩ :=
    hdense₁.exists_admissibleSandwich_indicator_continuous hΩ₁_compact hΩ₁_cont hw₁_cont hδ_pos
  obtain ⟨s₂, hs₂⟩ :=
    hdense₂.exists_admissibleSandwich_indicator_continuous hΩ₂_compact hΩ₂_cont hw₂_cont hδ_pos
  have hind_eq : (Ω₁ ×ˢ Ω₂).indicator (fun p : Θ₁ × Θ₂ ↦ w₁ p.1 * w₂ p.2) =
      fun p : Θ₁ × Θ₂ ↦ g₁ p.1 * g₂ p.2 := by
    ext ⟨θ₁, θ₂⟩
    by_cases h₁ : θ₁ ∈ Ω₁ <;> by_cases h₂ : θ₂ ∈ Ω₂
    · have hmem : (θ₁, θ₂) ∈ Ω₁ ×ˢ Ω₂ := ⟨h₁, h₂⟩
      simp only [g₁, g₂, Set.indicator_of_mem hmem, Set.indicator_of_mem h₁,
        Set.indicator_of_mem h₂]
    · have hnot : (θ₁, θ₂) ∉ Ω₁ ×ˢ Ω₂ := fun hm ↦ h₂ hm.2
      simp only [g₁, g₂, Set.indicator_of_notMem hnot, Set.indicator_of_notMem h₂, mul_zero]
    · have hnot : (θ₁, θ₂) ∉ Ω₁ ×ˢ Ω₂ := fun hm ↦ h₁ hm.1
      simp only [g₁, g₂, Set.indicator_of_notMem hnot, Set.indicator_of_notMem h₁, zero_mul]
    · have hnot : (θ₁, θ₂) ∉ Ω₁ ×ˢ Ω₂ := fun hm ↦ h₁ hm.1
      simp only [g₁, g₂, Set.indicator_of_notMem hnot, Set.indicator_of_notMem h₁, zero_mul]
  rw [hind_eq]
  refine ⟨AdmissibleSandwich.prodNonneg hfac hg₁_nonneg hg₂_nonneg s₁ s₂, ?_⟩
  have hgap_le := AdmissibleSandwich.gap_prodNonneg_le hfac hg₁_nonneg hg₂_nonneg
    hg₁_meas hg₂_meas s₁ s₂
  have hs₁_lt_one : s₁.gap < 1 := hs₁.trans_le hδ_le_one
  have hs₂_lt_one : s₂.gap < 1 := hs₂.trans_le hδ_le_one
  have hterm₁ : (I₁ + s₁.gap) * s₂.gap < (I₁ + 1) * δ := by
    by_cases hs₂0 : s₂.gap = 0
    · rw [hs₂0, mul_zero]
      exact mul_pos (by linarith [hI₁_nonneg]) hδ_pos
    · have hs₂_pos : 0 < s₂.gap := lt_of_le_of_ne s₂.gap_nonneg (Ne.symm hs₂0)
      calc
        (I₁ + s₁.gap) * s₂.gap < (I₁ + 1) * s₂.gap :=
          mul_lt_mul_of_pos_right (by linarith [hs₁_lt_one]) hs₂_pos
        _ < (I₁ + 1) * δ :=
          mul_lt_mul_of_pos_left hs₂ (by linarith [hI₁_nonneg])
  have hterm₂ : s₁.gap * (I₂ + s₂.gap) < δ * (I₂ + 1) := by
    by_cases hs₁0 : s₁.gap = 0
    · rw [hs₁0, zero_mul]
      exact mul_pos hδ_pos (by linarith [hI₂_nonneg])
    · have hs₁_pos : 0 < s₁.gap := lt_of_le_of_ne s₁.gap_nonneg (Ne.symm hs₁0)
      calc
        s₁.gap * (I₂ + s₂.gap) < s₁.gap * (I₂ + 1) :=
          mul_lt_mul_of_pos_left (by linarith [hs₂_lt_one]) hs₁_pos
        _ < δ * (I₂ + 1) :=
          mul_lt_mul_of_pos_right hs₁ (by linarith [hI₂_nonneg])
  have hsum_M : (I₁ + 1) * δ + δ * (I₂ + 1) ≤ (2 * M) * δ := by
    have hM_def : M = I₁ + I₂ + 2 := rfl
    nlinarith [hI₁_nonneg, hI₂_nonneg, hδ_pos, hM_def]
  have hMδ_le : (2 * M) * δ ≤ ε := by
    have h1 : (2 * M) * δ ≤ (2 * M) * (ε / (2 * M)) :=
      mul_le_mul_of_nonneg_left hδ_le_div h2M_pos.le
    have h2 : (2 * M) * (ε / (2 * M)) = ε := mul_div_cancel₀ ε h2M_pos.ne'
    linarith [h1, h2]
  linarith [hgap_le, hterm₁, hterm₂, hsum_M, hMδ_le]

/-- **Factorizable Product Continuity-Set Sandwich Theorem (Weighted Form)**: if `transform₁` and
`transform₂` are `L¹`-sandwich-dense on locally compact Hausdorff Borel Radon spaces `(Θ₁, μ₁)` and
`(Θ₂, μ₂)` (`[SFinite μ₁] [SFinite μ₂]`), then for every pair of relatively compact measurable
continuity sets `Ω₁ ⊆ Θ₁`, `Ω₂ ⊆ Θ₂` and continuous weights `w₁ : Θ₁ → ℝ`, `w₂ : Θ₂ → ℝ`, the
product-window weighted indicator `(Ω₁ ×ˢ Ω₂).indicator (p ↦ w₁ p.1 * w₂ p.2)` admits `ε`-tight
admissible sandwiches in `𝒜₁₂`. -/
theorem exists_admissibleSandwich_prod_indicator_continuous
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_cont : IsContinuitySet μ₁ Ω₁)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_cont : IsContinuitySet μ₂ Ω₂)
    {w₁ : Θ₁ → ℝ} (hw₁ : Continuous w₁) {w₂ : Θ₂ → ℝ} (hw₂ : Continuous w₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform₁₂ (μ₁.prod μ₂)
        ((Ω₁ ×ˢ Ω₂).indicator (fun p : Θ₁ × Θ₂ ↦ w₁ p.1 * w₂ p.2)),
      s.gap < ε := by
  let w₁_pos : Θ₁ → ℝ := fun x ↦ max (w₁ x) 0
  let w₁_neg : Θ₁ → ℝ := fun x ↦ max (-w₁ x) 0
  let w₂_pos : Θ₂ → ℝ := fun y ↦ max (w₂ y) 0
  let w₂_neg : Θ₂ → ℝ := fun y ↦ max (-w₂ y) 0
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨s_pp, h_pp⟩ := exists_admissibleSandwich_prod_indicator_nonneg hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (hw₁.max continuous_const) (fun _ ↦ le_max_right _ _)
    (hw₂.max continuous_const) (fun _ ↦ le_max_right _ _) hε4
  obtain ⟨s_nn, h_nn⟩ := exists_admissibleSandwich_prod_indicator_nonneg hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (hw₁.neg.max continuous_const) (fun _ ↦ le_max_right _ _)
    (hw₂.neg.max continuous_const) (fun _ ↦ le_max_right _ _) hε4
  obtain ⟨s_pn, h_pn⟩ := exists_admissibleSandwich_prod_indicator_nonneg hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (hw₁.max continuous_const) (fun _ ↦ le_max_right _ _)
    (hw₂.neg.max continuous_const) (fun _ ↦ le_max_right _ _) hε4
  obtain ⟨s_np, h_np⟩ := exists_admissibleSandwich_prod_indicator_nonneg hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (hw₁.neg.max continuous_const) (fun _ ↦ le_max_right _ _)
    (hw₂.max continuous_const) (fun _ ↦ le_max_right _ _) hε4
  have h_w₁ : ∀ x, w₁ x = w₁_pos x - w₁_neg x := fun x ↦ by
    simp only [w₁_pos, w₁_neg]
    rcases le_total 0 (w₁ x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  have h_w₂ : ∀ y, w₂ y = w₂_pos y - w₂_neg y := fun y ↦ by
    simp only [w₂_pos, w₂_neg]
    rcases le_total 0 (w₂ y) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  have hdecomp : (Ω₁ ×ˢ Ω₂).indicator (fun p : Θ₁ × Θ₂ ↦ w₁ p.1 * w₂ p.2) =
      ((Ω₁ ×ˢ Ω₂).indicator (fun p ↦ w₁_pos p.1 * w₂_pos p.2) +
        (Ω₁ ×ˢ Ω₂).indicator (fun p ↦ w₁_neg p.1 * w₂_neg p.2)) -
      ((Ω₁ ×ˢ Ω₂).indicator (fun p ↦ w₁_pos p.1 * w₂_neg p.2) +
        (Ω₁ ×ˢ Ω₂).indicator (fun p ↦ w₁_neg p.1 * w₂_pos p.2)) := by
    ext p
    by_cases hp : p ∈ Ω₁ ×ˢ Ω₂
    · simp only [Set.indicator_of_mem hp, Pi.sub_apply, Pi.add_apply]
      rw [h_w₁ p.1, h_w₂ p.2]
      ring
    · simp only [Set.indicator_of_notMem hp, Pi.sub_apply, Pi.add_apply, add_zero, sub_zero]
  rw [hdecomp]
  refine ⟨(s_pp.add s_nn).sub (s_pn.add s_np), ?_⟩
  rw [AdmissibleSandwich.gap_sub, AdmissibleSandwich.gap_add, AdmissibleSandwich.gap_add]
  linarith [h_pp, h_nn, h_pn, h_np]

/-- **Factorizable Product Continuity-Set Sandwich Theorem (Characteristic Indicator Form)**: under
the hypotheses of `exists_admissibleSandwich_prod_indicator_continuous`, `(Ω₁ ×ˢ Ω₂).indicator 1`
admits `ε`-tight factorizable admissible sandwiches in `𝒜₁₂`. -/
theorem exists_admissibleSandwich_prod_indicator_one
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_cont : IsContinuitySet μ₁ Ω₁)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_cont : IsContinuitySet μ₂ Ω₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : AdmissibleSandwich transform₁₂ (μ₁.prod μ₂) ((Ω₁ ×ˢ Ω₂).indicator 1), s.gap < ε := by
  have h1 : (fun _ : Θ₁ × Θ₂ ↦ (1 : ℝ) * 1) = (1 : Θ₁ × Θ₂ → ℝ) := by
    ext _
    simp only [mul_one, Pi.one_apply]
  rw [← h1]
  exact exists_admissibleSandwich_prod_indicator_nonneg hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (w₁ := (1 : Θ₁ → ℝ)) continuous_const (fun _ ↦ zero_le_one)
    (w₂ := (1 : Θ₂ → ℝ)) continuous_const (fun _ ↦ zero_le_one) hε

/-- **Multi-Place Sauvageot Plancherel Equidistribution (Weighted Set-Integral Form)** (Sauvageot
1997, Corollaire 7.4; Shin 2012, Theorem 3.2): let `ν : ℕ → Measure (Θ₁ × Θ₂)` be any sequence of
measures (including entangled global automorphic spectral measures across two places) converging on
admissible transforms `transform₁₂ f` to `∫ transform₁₂ f d(μ₁.prod μ₂)`. If `transform₁` and
`transform₂` are `L¹`-sandwich-dense, then for all relatively compact measurable continuity sets
`Ω₁ ⊆ Θ₁`, `Ω₂ ⊆ Θ₂` and continuous weights `w₁ : Θ₁ → ℝ`, `w₂ : Θ₂ → ℝ`,
`∫_{Ω₁ ×ˢ Ω₂} w₁(p.1) * w₂(p.2) d(ν n) → (∫_{Ω₁} w₁ dμ₁) * (∫_{Ω₂} w₂ dμ₂)`. -/
theorem sauvageot_tendsto_prod_setIntegral_of_isContinuitySet
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_cont : IsContinuitySet μ₁ Ω₁)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_cont : IsContinuitySet μ₂ Ω₂)
    {w₁ : Θ₁ → ℝ} (hw₁ : Continuous w₁) {w₂ : Θ₂ → ℝ} (hw₂ : Continuous w₂)
    {ν : ℕ → Measure (Θ₁ × Θ₂)}
    (hint : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      ∀ᶠ n in atTop, Integrable (transform₁₂ f) (ν n))
    (htrace : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      Tendsto (fun n ↦ ∫ p, transform₁₂ f p ∂(ν n)) atTop
        (𝓝 (∫ p, transform₁₂ f p ∂(μ₁.prod μ₂)))) :
    Tendsto (fun n ↦ ∫ p in Ω₁ ×ˢ Ω₂, w₁ p.1 * w₂ p.2 ∂(ν n)) atTop
      (𝓝 ((∫ θ₁ in Ω₁, w₁ θ₁ ∂μ₁) * (∫ θ₂ in Ω₂, w₂ θ₂ ∂μ₂))) := by
  have hΩ_prod_meas : MeasurableSet (Ω₁ ×ˢ Ω₂) := hΩ₁_meas.prod hΩ₂_meas
  let w_prod : Θ₁ × Θ₂ → ℝ := fun p ↦ w₁ p.1 * w₂ p.2
  have hw_prod_meas : Measurable w_prod :=
    (hw₁.measurable.comp measurable_fst).mul (hw₂.measurable.comp measurable_snd)
  rw [← setIntegral_prod_mul w₁ w₂ Ω₁ Ω₂, ← integral_indicator hΩ_prod_meas, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s, hs_gap⟩ := exists_admissibleSandwich_prod_indicator_continuous hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont hw₁ hw₂ hε2
  have hg_meas : AEStronglyMeasurable ((Ω₁ ×ˢ Ω₂).indicator w_prod) (μ₁.prod μ₂) :=
    hw_prod_meas.aestronglyMeasurable.indicator hΩ_prod_meas
  have hIl := s.integral_lower_le hg_meas
  have hIu := s.integral_le_upper hg_meas
  have hgap_sub := s.gap_eq_sub
  have hlim_low : ∀ᶠ n in atTop,
      dist (∫ p, transform₁₂ s.lower p ∂(ν n)) (∫ p, transform₁₂ s.lower p ∂(μ₁.prod μ₂)) <
        ε / 2 :=
    Metric.tendsto_nhds.mp (htrace s.lower s.integrable_lower) (ε / 2) hε2
  have hlim_upp : ∀ᶠ n in atTop,
      dist (∫ p, transform₁₂ s.upper p ∂(ν n)) (∫ p, transform₁₂ s.upper p ∂(μ₁.prod μ₂)) <
        ε / 2 :=
    Metric.tendsto_nhds.mp (htrace s.upper s.integrable_upper) (ε / 2) hε2
  filter_upwards [hint s.lower s.integrable_lower, hint s.upper s.integrable_upper,
    hlim_low, hlim_upp] with n hlow_int hupp_int hlow hupp
  have hbds := setIntegral_bounds_of_admissibleSandwich hΩ_prod_meas
    hw_prod_meas.aestronglyMeasurable s hlow_int hupp_int
  rw [Real.dist_eq] at hlow hupp ⊢
  have hlow' := (abs_lt.mp hlow).1
  have hupp' := (abs_lt.mp hupp).2
  refine abs_lt.mpr ⟨?_, ?_⟩ <;>
    linarith [hbds.1, hbds.2, hIl, hIu, hgap_sub, hs_gap, hlow', hupp']

/-- **Multi-Place Sauvageot Plancherel Equidistribution (Product Continuity-Set Measure Form)**:
under the hypotheses of `sauvageot_tendsto_prod_setIntegral_of_isContinuitySet`,
`(ν n).real (Ω₁ ×ˢ Ω₂) → μ₁.real Ω₁ * μ₂.real Ω₂`. -/
theorem sauvageot_tendsto_prod_measureReal_of_isContinuitySet
    (hfac : IsFactorizableTransform tensor transform₁ transform₂ transform₁₂)
    (hdense₁ : IsSandwichDense transform₁ μ₁) (hdense₂ : IsSandwichDense transform₂ μ₂)
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_cont : IsContinuitySet μ₁ Ω₁)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_cont : IsContinuitySet μ₂ Ω₂)
    {ν : ℕ → Measure (Θ₁ × Θ₂)}
    (hint : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      ∀ᶠ n in atTop, Integrable (transform₁₂ f) (ν n))
    (htrace : ∀ f : 𝒜₁₂, Integrable (transform₁₂ f) (μ₁.prod μ₂) →
      Tendsto (fun n ↦ ∫ p, transform₁₂ f p ∂(ν n)) atTop
        (𝓝 (∫ p, transform₁₂ f p ∂(μ₁.prod μ₂)))) :
    Tendsto (fun n ↦ (ν n).real (Ω₁ ×ˢ Ω₂)) atTop (𝓝 (μ₁.real Ω₁ * μ₂.real Ω₂)) := by
  have h := sauvageot_tendsto_prod_setIntegral_of_isContinuitySet hfac hdense₁ hdense₂
    hΩ₁_meas hΩ₁_compact hΩ₁_cont hΩ₂_meas hΩ₂_compact hΩ₂_cont
    (w₁ := (1 : Θ₁ → ℝ)) continuous_const (w₂ := (1 : Θ₂ → ℝ)) continuous_const hint htrace
  have hΩ_prod_meas : MeasurableSet (Ω₁ ×ˢ Ω₂) := hΩ₁_meas.prod hΩ₂_meas
  have hfun : (fun n ↦ ∫ p in Ω₁ ×ˢ Ω₂, (1 : Θ₁ → ℝ) p.1 * (1 : Θ₂ → ℝ) p.2 ∂(ν n)) =
      fun n ↦ (ν n).real (Ω₁ ×ˢ Ω₂) := by
    ext n
    have hp1 : (fun p : Θ₁ × Θ₂ ↦ (1 : Θ₁ → ℝ) p.1 * (1 : Θ₂ → ℝ) p.2) = (1 : Θ₁ × Θ₂ → ℝ) :=
      funext fun _ ↦ mul_one 1
    rw [hp1, ← integral_indicator hΩ_prod_meas, integral_indicator_one hΩ_prod_meas]
  have hrhs₁ : (∫ θ₁ in Ω₁, (1 : Θ₁ → ℝ) θ₁ ∂μ₁) = μ₁.real Ω₁ := by
    rw [← integral_indicator hΩ₁_meas, integral_indicator_one hΩ₁_meas]
  have hrhs₂ : (∫ θ₂ in Ω₂, (1 : Θ₂ → ℝ) θ₂ ∂μ₂) = μ₂.real Ω₂ := by
    rw [← integral_indicator hΩ₂_meas, integral_indicator_one hΩ₂_meas]
  rwa [hfun, hrhs₁, hrhs₂] at h

/-- **Unconditional `C_c` Two-Place Product Sauvageot Equidistribution** (Sauvageot 1997, Corollaire
7.4; Shin 2012, Theorem 3.2): if `ν : ℕ → Measure (Θ₁ × Θ₂)` converges to `μ₁.prod μ₂` on the
algebraic tensor product `C_c(Θ₁, ℝ) ⊗[ℝ] C_c(Θ₂, ℝ)`, then `(ν n).real (Ω₁ ×ˢ Ω₂) →
μ₁.real Ω₁ * μ₂.real Ω₂` whenever `μ₁ (frontier Ω₁) = 0` and `μ₂ (frontier Ω₂) = 0`. -/
theorem sauvageot_tendsto_prod_measureReal_compactlySupported
    {Ω₁ : Set Θ₁} (hΩ₁_meas : MeasurableSet Ω₁) (hΩ₁_compact : IsCompact (closure Ω₁))
    (hΩ₁_frontier : μ₁ (frontier Ω₁) = 0)
    {Ω₂ : Set Θ₂} (hΩ₂_meas : MeasurableSet Ω₂) (hΩ₂_compact : IsCompact (closure Ω₂))
    (hΩ₂_frontier : μ₂ (frontier Ω₂) = 0) {ν : ℕ → Measure (Θ₁ × Θ₂)}
    (hint : ∀ f : CompactlySupportedContinuousMap Θ₁ ℝ ⊗[ℝ] CompactlySupportedContinuousMap Θ₂ ℝ,
      Integrable (tensorTransform (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂) f)
        (μ₁.prod μ₂) →
      ∀ᶠ n in atTop, Integrable
        (tensorTransform (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂) f) (ν n))
    (htrace : ∀ f : CompactlySupportedContinuousMap Θ₁ ℝ ⊗[ℝ] CompactlySupportedContinuousMap Θ₂ ℝ,
      Integrable (tensorTransform (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂) f)
        (μ₁.prod μ₂) →
      Tendsto (fun n ↦ ∫ p,
        tensorTransform (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂) f p ∂(ν n))
        atTop (𝓝 (∫ p,
          tensorTransform (compactlySupportedToFun Θ₁) (compactlySupportedToFun Θ₂) f p
            ∂(μ₁.prod μ₂)))) :
    Tendsto (fun n ↦ (ν n).real (Ω₁ ×ˢ Ω₂)) atTop (𝓝 (μ₁.real Ω₁ * μ₂.real Ω₂)) :=
  sauvageot_tendsto_prod_measureReal_of_isContinuitySet
    (isFactorizableTransform_tensorTransform _ _)
    (isSandwichDense_compactlySupported μ₁) (isSandwichDense_compactlySupported μ₂)
    hΩ₁_meas hΩ₁_compact hΩ₁_frontier hΩ₂_meas hΩ₂_compact hΩ₂_frontier hint htrace

end ProductSauvageotEquidistribution

/-! ### 5. Concrete Satake Polynomial & Product Realizations and Tensor Sharpness -/

section ConcreteRealizationsAndSharpness

/-- ℝ-linear unramified Satake polynomial transform sending `p ∈ ℝ[X]` to its evaluation function
`x ↦ p.eval (x : ℝ)` on the compact Satake parameter interval `Set.Icc (-1 : ℝ) 1`. -/
@[expose, simps]
noncomputable def polynomialSatakeTransform :
    ℝ[X] →ₗ[ℝ] (Set.Icc (-1 : ℝ) 1 → ℝ) where
  toFun p x := p.eval (x : ℝ)
  map_add' p q := by
    ext x
    exact Polynomial.eval_add
  map_smul' c p := by
    ext x
    simp only [Polynomial.eval_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- **Concrete Polynomial Satake Barrier Density**: for every finite Borel measure `μ` on the
compact Satake parameter interval `Set.Icc (-1 : ℝ) 1`, the polynomial evaluation transform
`polynomialSatakeTransform` satisfies `HasBarrierUniformDensity`. -/
theorem hasBarrierUniformDensity_polynomialSatakeTransform
    (μ : Measure (Set.Icc (-1 : ℝ) 1)) [IsFiniteMeasure μ] :
    HasBarrierUniformDensity polynomialSatakeTransform μ := by
  let S : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hb_cont : Continuous (polynomialSatakeTransform 1) := by
    have h1 : polynomialSatakeTransform 1 = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ Polynomial.eval_one
    rw [h1]
    exact continuous_const
  have hb_pos : ∀ x : S, 0 < polynomialSatakeTransform 1 x := fun x ↦ by
    change 0 < (1 : ℝ[X]).eval (x : ℝ)
    rw [Polynomial.eval_one]
    exact zero_lt_one
  have hinter : IsMultiplierIntertwining
      (fun p : ℝ[X] ↦ ⇑(Polynomial.toContinuousMapOnAlgHom S p))
      polynomialSatakeTransform := by
    intro p q x
    change (p * q).eval (x : ℝ) = p.eval (x : ℝ) * q.eval (x : ℝ)
    exact Polynomial.eval_mul
  refine hasBarrierUniformDensity_of_separatesPoints_compactSpace
    (symbol := fun p : ℝ[X] ↦ Polynomial.toContinuousMapOnAlgHom S p)
    hinter hb_cont hb_pos (polynomialFunctions_separatesPoints S) ?_
  intro a ha_mem
  rw [← SetLike.mem_coe, polynomialFunctions_coe] at ha_mem
  obtain ⟨p, hp⟩ := ha_mem
  exact ⟨p, hp⟩

/-- Corollary: `polynomialSatakeTransform` is `L¹(μ)`-sandwich-dense for every finite measure `μ`
on `Set.Icc (-1 : ℝ) 1`. -/
theorem isSandwichDense_polynomialSatakeTransform
    (μ : Measure (Set.Icc (-1 : ℝ) 1)) [IsFiniteMeasure μ] :
    IsSandwichDense polynomialSatakeTransform μ :=
  (hasBarrierUniformDensity_polynomialSatakeTransform μ).isSandwichDense

/-- **Concrete Two-Place Product Equidistribution Realization on `ℝ × ℝ`**: over the algebraic
tensor product `C_c(ℝ, ℝ) ⊗[ℝ] C_c(ℝ, ℝ)` equipped with `tensorTransform`, the unit square
`[0, 1] ×ˢ [0, 1] ⊆ ℝ × ℝ` is a `(volume.prod volume)`-continuity set of real measure `1`, admits
`ε`-tight factorizable sandwiches for every `ε > 0`, and satisfies Sauvageot product
equidistribution along the non-stationary Radon sequence
`ν n = (1 + (n + 1)⁻¹) • (volume.prod volume)`. -/
theorem exists_prod_unitSquare_sauvageot_equidistribution :
    let Ω₁ : Set ℝ := Set.Icc 0 1
    let μ₂d : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let T₁₂ := tensorTransform (compactlySupportedToFun ℝ) (compactlySupportedToFun ℝ)
    ∃ ν : ℕ → Measure (ℝ × ℝ),
      IsContinuitySet μ₂d (Ω₁ ×ˢ Ω₁) ∧
      μ₂d.real (Ω₁ ×ˢ Ω₁) = 1 ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ s : AdmissibleSandwich T₁₂ μ₂d ((Ω₁ ×ˢ Ω₁).indicator 1), s.gap < ε) ∧
      (∀ n : ℕ, (ν n).real (Ω₁ ×ˢ Ω₁) ≠ μ₂d.real (Ω₁ ×ˢ Ω₁)) ∧
      Tendsto (fun n ↦ (ν n).real (Ω₁ ×ˢ Ω₁)) atTop (𝓝 (μ₂d.real (Ω₁ ×ˢ Ω₁))) := by
  dsimp only
  let Ω₁ : Set ℝ := Set.Icc (0 : ℝ) 1; let μ₁ : Measure ℝ := volume
  let μ₂d : Measure (ℝ × ℝ) := μ₁.prod μ₁
  let T₁₂ := tensorTransform (compactlySupportedToFun ℝ) (compactlySupportedToFun ℝ)
  let c : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  let ν : ℕ → Measure (ℝ × ℝ) := fun n ↦ ENNReal.ofReal (c n) • μ₂d
  have hΩ₁_compact : IsCompact (closure Ω₁) := by rw [closure_Icc]; exact isCompact_Icc
  have hΩ₁_cont : IsContinuitySet μ₁ Ω₁ := by
    rw [isContinuitySet_iff, frontier_Icc zero_le_one]
    exact measure_union_null (s := {0}) (t := {1}) Real.volume_singleton Real.volume_singleton
  have hΩ₁_vol : μ₁.real Ω₁ = 1 := by simp only [Ω₁, μ₁, Measure.real, Real.volume_Icc]; norm_num
  have hprod_vol : μ₂d.real (Ω₁ ×ˢ Ω₁) = 1 := by rw [measureReal_prod_prod, hΩ₁_vol, mul_one]
  have hdense₁ := isSandwichDense_compactlySupported μ₁
  have hfac := isFactorizableTransform_tensorTransform
    (compactlySupportedToFun ℝ) (compactlySupportedToFun ℝ)
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by positivity
  have hc_lim : Tendsto c atTop (𝓝 1) := by
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨ν, hΩ₁_cont.prod hΩ₁_cont, hprod_vol,
    fun {ε} hε ↦ exists_admissibleSandwich_prod_indicator_one hfac hdense₁ hdense₁
      measurableSet_Icc hΩ₁_compact hΩ₁_cont measurableSet_Icc hΩ₁_compact hΩ₁_cont hε,
    fun n ↦ ?_, ?_⟩
  · have hval : (ν n).real (Ω₁ ×ˢ Ω₁) = c n := by
      change (ENNReal.ofReal (c n) • μ₂d).real (Ω₁ ×ˢ Ω₁) = c n
      rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hc_nonneg n), ← Measure.real, hprod_vol, mul_one]
    rw [hval, hprod_vol]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hpos, show c n = 1 + 1 / ((n : ℝ) + 1) from rfl]
  · rw [measureReal_prod_prod Ω₁ Ω₁]
    refine sauvageot_tendsto_prod_measureReal_compactlySupported measurableSet_Icc hΩ₁_compact
      hΩ₁_cont measurableSet_Icc hΩ₁_compact hΩ₁_cont
      (fun _ hf ↦ Eventually.of_forall fun _ ↦ hf.smul_measure ENNReal.ofReal_ne_top)
      fun f _ ↦ ?_
    have hfun : (fun n ↦ ∫ p, T₁₂ f p ∂(ν n)) = fun n ↦ c n * ∫ p, T₁₂ f p ∂μ₂d := by
      ext n; rw [integral_smul_measure, ENNReal.toReal_ofReal (hc_nonneg n), smul_eq_mul]
    rw [hfun]; simpa only [one_mul] using hc_lim.mul tendsto_const_nhds

/-- **Sharpness of Sauvageot's Bilinear Tensor Minorant (`not_forall_naive_tensor_lower_le`)**:
when factor admissible sandwiches `s₁, s₂` for nonnegative indicators have lower minorants taking
negative values outside `Ω₁, Ω₂`, the naive pure-tensor product `T s₁.lower * T s₂.lower` strictly
violates `lower_le` outside `Ω₁ ×ˢ Ω₂` even for arbitrarily small sandwich gap `ε > 0`, whereas
`AdmissibleSandwich.prodNonneg` remains valid unconditionally. -/
theorem not_forall_naive_tensor_lower_le {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure Bool := Measure.dirac true
    let T : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) := LinearMap.id
    let g : Bool → ℝ := ({true} : Set Bool).indicator 1
    ∃ s : AdmissibleSandwich T μ g,
      s.gap < ε ∧
      (¬ ∀ p : Bool × Bool, T s.lower p.1 * T s.lower p.2 ≤ g p.1 * g p.2) ∧
      ∀ p : Bool × Bool,
        tensorTransform T T
          (AdmissibleSandwich.prodNonneg (isFactorizableTransform_tensorTransform T T)
            (fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b)
            (fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b) s s).lower p ≤
          g p.1 * g p.2 := by
  dsimp only
  let μ : Measure Bool := Measure.dirac true
  let T : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) := LinearMap.id
  let g : Bool → ℝ := ({true} : Set Bool).indicator 1
  let s : AdmissibleSandwich T μ g :=
    { lower := fun b ↦ if b then 1 else -1
      upper := fun b ↦ if b then 1 else 0
      lower_le := fun b ↦ by
        cases b
        · simp only [T, LinearMap.id_apply, Bool.false_eq_true, ↓reduceIte, g,
            Set.mem_singleton_iff, not_false_eq_true, Set.indicator_of_notMem]
          norm_num
        · simp only [T, LinearMap.id_apply, ↓reduceIte, g, Set.mem_singleton_iff,
            Set.indicator_of_mem, Pi.one_apply, le_refl]
      le_upper := fun b ↦ by
        cases b
        · simp only [T, LinearMap.id_apply, Bool.false_eq_true, ↓reduceIte, g,
            Set.mem_singleton_iff, not_false_eq_true, Set.indicator_of_notMem, le_refl]
        · simp only [T, LinearMap.id_apply, ↓reduceIte, g, Set.mem_singleton_iff,
            Set.indicator_of_mem, Pi.one_apply, le_refl]
      integrable_lower := integrable_dirac (by simp [T])
      integrable_upper := integrable_dirac (by simp [T]) }
  have hgap0 : s.gap = 0 := by
    rw [s.gap_eq_sub, integral_dirac, integral_dirac]
    simp only [T, LinearMap.id_apply, s, ↓reduceIte, sub_self]
  refine ⟨s, by linarith [hgap0, hε], ?_, fun p ↦
    (AdmissibleSandwich.prodNonneg (isFactorizableTransform_tensorTransform T T)
      (fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b)
      (fun b ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) b) s s).lower_le p⟩
  intro hall
  have hff := hall (false, false)
  simp only [LinearMap.id_apply, s, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, neg_neg,
    Set.mem_singleton_iff, not_false_eq_true, Set.indicator_of_notMem, mul_zero] at hff
  linarith [hff]

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SauvageotPlancherel
