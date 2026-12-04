module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Sub-Gaussian Tail Bounds from Polynomial Moment Growth

Proves Tropp's polynomial-moment-to-tail inequality (Proposition 10 of Tropp, *On the conditioning
of random subdictionaries*, Appl. Comput. Harmon. Anal. 25 (2008), 1–24): if a nonnegative random
variable `X` on a probability space `(Ω, μ)` satisfies `(𝔼[X^p])^{1/p} ≤ α √p + β` for all
`p ≥ D`, then `ℙ(X ≥ exp(1 / 4) (α u + β)) ≤ exp(-u² / 4)` for every `u ≥ √D`.

## Main declarations

- `ProbabilityTheory.measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le`: sub-Gaussian tail bound
  from polynomial moment growth.
- `ProbabilityTheory.subgaussianMoments_dirac_witness`: non-vacuity witness on a Dirac probability
  space.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

section MomentToTail

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Sub-Gaussian tail bound from polynomial moment growth** (Tropp 2008, Proposition 10): if a
nonnegative random variable `X` on a probability space `(Ω, μ)` satisfies
`(∫ ω, X ω ^ p ∂μ) ^ (1 / p) ≤ α * √p + β` for all `p ≥ D` with `α, β, D > 0`, then for all
`u ≥ √D`,
`μ.real {ω | exp (1 / 4) * (α * u + β) ≤ X ω} ≤ exp (-(u ^ 2 / 4))`. -/
theorem measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    {α β D : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D)
    (hmom : ∀ p : ℝ, D ≤ p →
      Integrable (fun ω ↦ X ω ^ p) μ ∧ (∫ ω, X ω ^ p ∂μ) ^ (1 / p) ≤ α * Real.sqrt p + β)
    {u : ℝ} (hu : Real.sqrt D ≤ u) :
    μ.real {ω | Real.exp (1 / 4 : ℝ) * (α * u + β) ≤ X ω} ≤ Real.exp (-(u ^ 2 / 4)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.sqrt_pos.mpr hD) hu
  set p : ℝ := u ^ 2
  have hp_ge_D : D ≤ p := by
    calc D = Real.sqrt D ^ 2 := (Real.sq_sqrt hD.le).symm
      _ ≤ u ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg D) hu 2
  have hp_pos : 0 < p := lt_of_lt_of_le hD hp_ge_D
  have hsqrt_p : Real.sqrt p = u := Real.sqrt_sq hu_pos.le
  obtain ⟨hint, hbound⟩ := hmom p hp_ge_D
  rw [hsqrt_p] at hbound
  set c : ℝ := Real.exp (1 / 4 : ℝ) * (α * u + β)
  have hc_pos : 0 < c := mul_pos (Real.exp_pos _) (by nlinarith)
  have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc_pos p
  have hsub : {ω | c ≤ X ω} ⊆ {ω | c ^ p ≤ X ω ^ p} := by
    intro ω hω
    exact Real.rpow_le_rpow hc_pos.le hω hp_pos.le
  have hmarkov : c ^ p * μ.real {ω | c ^ p ≤ X ω ^ p} ≤ ∫ ω, X ω ^ p ∂μ := by
    refine mul_meas_ge_le_integral_of_nonneg ?_ hint (c ^ p)
    filter_upwards [hX_nonneg] with ω hω
    exact Real.rpow_nonneg hω p
  have hint_nonneg : 0 ≤ ∫ ω, X ω ^ p ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hX_nonneg] with ω hω
    exact Real.rpow_nonneg hω p
  have hint_le : ∫ ω, X ω ^ p ∂μ ≤ (α * u + β) ^ p := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nonneg (1 / p)) hbound hp_pos.le
    rw [← Real.rpow_mul hint_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hcp_eq : c ^ p = Real.exp (p / 4) * (α * u + β) ^ p := by
    dsimp [c]
    rw [Real.mul_rpow (Real.exp_pos _).le (by nlinarith), ← Real.exp_mul]
    ring_nf
  have hmeas_le : μ.real {ω | c ≤ X ω} ≤ (∫ ω, X ω ^ p ∂μ) / c ^ p := by
    rw [le_div_iff₀ hcp_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hcp_pos.le).trans hmarkov
  calc μ.real {ω | c ≤ X ω}
      ≤ (∫ ω, X ω ^ p ∂μ) / c ^ p := hmeas_le
    _ ≤ (α * u + β) ^ p / (Real.exp (p / 4) * (α * u + β) ^ p) := by
        rw [hcp_eq]
        exact div_le_div_of_nonneg_right hint_le (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (by nlinarith) p))
    _ = Real.exp (-(u ^ 2 / 4)) := by
        have hbase_pos : 0 < (α * u + β) ^ p := Real.rpow_pos_of_pos (by nlinarith) p
        rw [mul_comm (Real.exp (p / 4)), div_mul_eq_div_div, div_self hbase_pos.ne', one_div,
          ← Real.exp_neg]

end MomentToTail

section Witnesses

/-- Non-vacuity witness: a deterministic constant random variable `X = 1` on `Measure.dirac ()`
satisfies the polynomial moment hypothesis with `α = 1`, `β = 1`, `D = 1`, and gives the expected
tail bound at `u = 1`. -/
theorem subgaussianMoments_dirac_witness :
    (Measure.dirac ()).real {ω : Unit | Real.exp (1 / 4 : ℝ) * (1 * 1 + 1) ≤ (fun _ ↦ (1 : ℝ)) ω} ≤
      Real.exp (-((1 : ℝ) ^ 2 / 4)) := by
  refine measureReal_ge_exp_quarter_mul_le_of_rpow_integral_le
    (ae_of_all _ fun _ ↦ zero_le_one) zero_lt_one zero_lt_one zero_lt_one (fun p hp ↦ ?_)
    (by simp)
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine ⟨integrable_const _, ?_⟩
  simp only [Real.one_rpow, integral_const, probReal_univ, one_smul]
  have h1 : (1 : ℝ) ≤ 1 * Real.sqrt p := by
    rw [one_mul, Real.le_sqrt zero_le_one hp_pos.le]
    linarith
  linarith

end Witnesses

end ProbabilityTheory
