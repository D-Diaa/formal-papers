module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroBox
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# Guth--Maynard Zero-Density Hypothesis

States the Guth--Maynard zero-density hypothesis `RiemannZeta.GuthMaynardZeroDensityHypothesis`
($N(\sigma, T) \ll_\varepsilon T^{(30/13)(1-\sigma) + \varepsilon}$ for $1/2 \le \sigma \le 1$ and
$T \ge 2$, from L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*,
`arXiv:2405.20552`, Theorem 1.2) as a named `Prop` predicate under standard Lean axioms, derives its
conditional extension `RiemannZeta.guth_maynard_zero_density_nonneg` to all $\sigma \ge 0$ and
$T \ge 0$, and proves an unconditional base-range theorem on $0 \le \sigma \le 17/30$ and a
sharpness counterexample for omitting $\varepsilon > 0$.

## Main declarations

- `RiemannZeta.GuthMaynardZeroDensityHypothesis`,
  `RiemannZeta.guthMaynardZeroDensityHypothesis_def`,
  `RiemannZeta.guthMaynardZeroDensityHypothesis_iff`:
  named `Prop` predicate for the Guth--Maynard zero-density estimate (`arXiv:2405.20552`,
  Theorem 1.2) on `1 / 2 ≤ σ ≤ 1` and `2 ≤ T`.
- `RiemannZeta.guth_maynard_zero_density_nonneg`: conditional extension of
  `RiemannZeta.GuthMaynardZeroDensityHypothesis` to all `0 ≤ σ` and `0 ≤ T`.
- `RiemannZeta.exists_guth_maynard_bound_of_le_seventeen_thirtieths`: unconditional proof on
  `0 ≤ σ ≤ 17 / 30` and `2 ≤ T` under standard Lean axioms.
- `RiemannZeta.not_forall_eps_guth_maynard_zero_density`: sharpness counterexample under standard
  Lean axioms refuting the bound when `0 < ε` is omitted.

## Source correspondence

- Preprint reference: L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*,
  `arXiv:2405.20552`, Theorem 1.2.
-/

public section

open Real

namespace RiemannZeta

/-- The Guth--Maynard zero-density hypothesis for `riemannZeta` (L. Guth and J. Maynard,
*New large value estimates for Dirichlet polynomials*, `arXiv:2405.20552`, Theorem 1.2): for
every `ε > 0`, there exists `C > 0` such that
`N(σ, T) ≤ C * T ^ ((30 / 13) * (1 - σ) + ε)` for all `1 / 2 ≤ σ ≤ 1` and `2 ≤ T`. -/
@[expose]
def GuthMaynardZeroDensityHypothesis : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
    (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε)

/-- Definitional equality for `RiemannZeta.GuthMaynardZeroDensityHypothesis`. -/
theorem guthMaynardZeroDensityHypothesis_def :
    GuthMaynardZeroDensityHypothesis =
      ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
  rfl

/-- Unfolding characterization of `RiemannZeta.GuthMaynardZeroDensityHypothesis`. -/
@[simp]
theorem guthMaynardZeroDensityHypothesis_iff :
    GuthMaynardZeroDensityHypothesis ↔
      ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
        (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
  Iff.rfl

private lemma log_le_inv_mul_rpow {T ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε) :
    Real.log T ≤ ε⁻¹ * T ^ ε := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hlog : Real.log (T ^ ε) ≤ T ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos ε)
  have hlog_eq : Real.log (T ^ ε) = ε * Real.log T := Real.log_rpow hT_pos ε
  have hle : ε * Real.log T ≤ T ^ ε := by linarith
  calc Real.log T = ε⁻¹ * (ε * Real.log T) := by field_simp [hε.ne']
    _ ≤ ε⁻¹ * T ^ ε := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hε).le

/-- Unconditional zero-density bound with exponent `(30 / 13) * (1 - σ) + ε` on the range
`0 ≤ σ ≤ 17 / 30` and `2 ≤ T`: since `(30 / 13) * (1 - σ) ≥ 1`, the global `O(T log T)`
zero-counting bound implies the estimate under standard Lean axioms. -/
theorem exists_guth_maynard_bound_of_le_seventeen_thirtieths {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 0 ≤ σ → σ ≤ 17 / 30 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := by
  obtain ⟨C₀, hC₀, hzero⟩ := exists_zetaZeroCount_zero_le
  refine ⟨C₀ / ε, div_pos hC₀ hε, fun σ T hσ0 hσ_hi hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hanti : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount 0 T : ℝ) := by
    exact_mod_cast zetaZeroCount_anti_left hσ0
  have hcnt := hzero T hT
  have hlog := log_le_inv_mul_rpow hT1 hε
  have hexp : 1 + ε ≤ (30 / 13 : ℝ) * (1 - σ) + ε := by linarith
  have hrpow_mono : T ^ (1 + ε) ≤ T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hpow_eq : T * T ^ ε = T ^ (1 + ε) := by
    rw [Real.rpow_add hT0, Real.rpow_one]
  calc (zetaZeroCount σ T : ℝ)
      ≤ (zetaZeroCount 0 T : ℝ) := hanti
    _ ≤ C₀ * T * Real.log T := hcnt
    _ ≤ C₀ * T * (ε⁻¹ * T ^ ε) :=
        mul_le_mul_of_nonneg_left hlog (mul_nonneg hC₀.le hT0.le)
    _ = (C₀ / ε) * (T * T ^ ε) := by rw [div_eq_mul_inv]; ring
    _ = (C₀ / ε) * T ^ (1 + ε) := by rw [hpow_eq]
    _ ≤ (C₀ / ε) * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
        mul_le_mul_of_nonneg_left hrpow_mono (div_nonneg hC₀.le hε.le)

/-- Conditional extension of `RiemannZeta.GuthMaynardZeroDensityHypothesis` from
`1 / 2 ≤ σ ≤ 1`, `2 ≤ T` to all `0 ≤ σ` and `0 ≤ T`. -/
theorem guth_maynard_zero_density_nonneg (hgm : GuthMaynardZeroDensityHypothesis)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 0 ≤ σ → 0 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := by
  obtain ⟨C₁, hC₁, hgm_bd⟩ := guthMaynardZeroDensityHypothesis_iff.mp hgm hε
  obtain ⟨C₂, hC₂, hlo⟩ := exists_guth_maynard_bound_of_le_seventeen_thirtieths hε
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun σ T hσ hT ↦ ?_⟩
  have hC_pos : 0 < max C₁ C₂ := lt_of_lt_of_le hC₁ (le_max_left _ _)
  rcases lt_or_ge T 2 with hT_lt | hT_ge
  · rw [zetaZeroCount_eq_zero_of_le_twenty_seven_halves hσ (by linarith), Nat.cast_zero]
    exact mul_nonneg hC_pos.le (Real.rpow_nonneg hT _)
  · rcases le_or_gt 1 σ with hσ1 | hσ_lt1
    · rw [zetaZeroCount_of_one_le hσ1, Nat.cast_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg hT _)
    · rcases le_or_gt (1 / 2) σ with hσ_half | hσ_lt_half
      · calc (zetaZeroCount σ T : ℝ)
            ≤ C₁ * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := hgm_bd σ T hσ_half hσ_lt1.le hT_ge
          _ ≤ max C₁ C₂ * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT _)
      · calc (zetaZeroCount σ T : ℝ)
            ≤ C₂ * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := hlo σ T hσ (by linarith) hT_ge
          _ ≤ max C₁ C₂ * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT _)

/-- Hypothesis-sharpness counterexample under standard Lean axioms: omitting the positivity
hypothesis `0 < ε` in `RiemannZeta.GuthMaynardZeroDensityHypothesis` is false, as witnessed at
`ε = -2` and `σ = 1 / 2`. -/
theorem not_forall_eps_guth_maynard_zero_density :
    ¬ ∀ ε : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zetaZeroCount σ T : ℝ) ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε) := by
  intro hall
  obtain ⟨C, hC, hbd⟩ := hall (-2)
  set T : ℝ := max (4005 / 2) ((C + 1) ^ 2)
  have hT_top : (4005 / 2 : ℝ) ≤ T := le_max_left _ _
  have hT_sq : (C + 1) ^ 2 ≤ T := le_max_right _ _
  have hT_ge2 : 2 ≤ T := by linarith
  have hT_ge1 : 1 ≤ T := by linarith
  have hcnt_lo : (3038 : ℝ) ≤ (zetaZeroCount (1 / 2) T : ℝ) := by
    have h1 : 3038 ≤ zetaZeroCount (1 / 2) (4005 / 2) := zetaZeroCount_half_top_ge_two_mul
    have h2 : zetaZeroCount (1 / 2) (4005 / 2) ≤ zetaZeroCount (1 / 2) T :=
      zetaZeroCount_mono_right hT_top
    exact_mod_cast h1.trans h2
  have hcnt_hi := hbd (1 / 2) T le_rfl (by norm_num) hT_ge2
  have hexp_eq : (30 / 13 : ℝ) * (1 - 1 / 2) + (-2) = -11 / 13 := by norm_num
  rw [hexp_eq] at hcnt_hi
  have hrpow_le1 : T ^ (-11 / 13 : ℝ) ≤ T ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
  have hCp1_pos : 0 < C + 1 := by linarith
  have hrpow_le2 : T ^ (-1 / 2 : ℝ) ≤ ((C + 1) ^ 2) ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hCp1_pos) hT_sq (by norm_num)
  have hrpow_sq : ((C + 1) ^ 2) ^ (-1 / 2 : ℝ) = (C + 1)⁻¹ := by
    rw [← Real.rpow_natCast (C + 1) 2, ← Real.rpow_mul hCp1_pos.le]
    have hmul : ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 := by norm_num
    rw [hmul, Real.rpow_neg_one]
  have hprod_lt : C * T ^ (-11 / 13 : ℝ) < 1 := by
    have hle : C * T ^ (-11 / 13 : ℝ) ≤ C * (C + 1)⁻¹ := by
      have h := hrpow_le1.trans (hrpow_le2.trans_eq hrpow_sq)
      exact mul_le_mul_of_nonneg_left h hC.le
    have hlt : C * (C + 1)⁻¹ < (C + 1) * (C + 1)⁻¹ :=
      mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hCp1_pos)
    rw [mul_inv_cancel₀ hCp1_pos.ne'] at hlt
    exact hle.trans_lt hlt
  linarith

end RiemannZeta

end
