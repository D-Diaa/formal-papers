module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LimitProcess

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Martingale.Convergence

/-!
# Discrete Quasimartingales and Fisk–Orey–Métivier Convergence

This module develops discrete-time Banach-valued quasimartingales, their predictable drift
variation decomposition, and the Fisk–Orey–Métivier almost-everywhere convergence theorem on `ℝ`
and `EuclideanSpace ℝ ι`:

1. **Discrete quasimartingales and vector-space closure** (`MeasureTheory.IsQuasimartingale`):
   strong adaptedness, slicewise integrability, uniform $L^1(\mu)$ boundedness, and summable
   $L^1(\mu)$ conditional drift `Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ`,
   with a.e. congruence, vector-space closure (`0`, `-X`, `X + Y`, `X - Y`, `c • X`),
   continuous linear map functoriality, $L^1$-bounded martingale embedding, and an essential-norm
   constructor on finite measure spaces.
2. **Predictable drift decomposition and Fisk–Orey–Métivier convergence**:
   splitting $d_k = \mathbb{E}_\mu[X_{k+1} \mid \mathcal{F}_k] - X_k$ into positive and negative
   parts expresses any real quasimartingale on a finite measure space as $M + (A^+ - A^-)$ for an
   $L^1(\mu)$-bounded martingale $M$ and nonnegative $L^1(\mu)$-bounded submartingales $A^\pm$,
   giving a.e. convergence to the integrable limit `ℱ.limitProcess X μ` and lifting via
   `EuclideanSpace.proj` to `EuclideanSpace ℝ ι` (`[Fintype ι]`).
3. **Non-vacuity and sharpness witnesses**: a filtered random coin-plus-reciprocal witness for
   `IsQuasimartingale ∧ ¬ Martingale`, alongside `(-1) ^ n` and harmonic-phase `cos` witnesses
   showing that dropping drift summability allows bounded adapted processes in `[-1, 1]` to diverge.

## Main declarations

* `MeasureTheory.IsQuasimartingale`, `MeasureTheory.isQuasimartingale_def`,
  `MeasureTheory.isQuasimartingale_iff`, `MeasureTheory.IsQuasimartingale.stronglyAdapted`,
  `MeasureTheory.IsQuasimartingale.stronglyMeasurable`,
  `MeasureTheory.IsQuasimartingale.integrable`,
  `MeasureTheory.IsQuasimartingale.bddAbove_integral_norm`,
  `MeasureTheory.IsQuasimartingale.summable_drift`,
  `MeasureTheory.IsQuasimartingale.exists_eLpNorm_one_le`,
  `MeasureTheory.IsQuasimartingale.integrable_limitProcess`,
  `MeasureTheory.IsQuasimartingale.congr`.
* `MeasureTheory.IsQuasimartingale.zero`, `MeasureTheory.IsQuasimartingale.smul`,
  `MeasureTheory.IsQuasimartingale.neg`, `MeasureTheory.IsQuasimartingale.add`,
  `MeasureTheory.IsQuasimartingale.sub`, `MeasureTheory.IsQuasimartingale.continuousLinearMap_comp`,
  `MeasureTheory.Martingale.isQuasimartingale_of_bdd`,
  `MeasureTheory.Martingale.isQuasimartingale_of_bddAbove`,
  `MeasureTheory.isQuasimartingale_of_ae_norm_le`.
* `MeasureTheory.IsQuasimartingale.ae_summable_norm_condExp_sub`,
  `MeasureTheory.IsQuasimartingale.hasLimitProcess_real`,
  `MeasureTheory.IsQuasimartingale.ae_tendsto_limitProcess_real`,
  `MeasureTheory.IsQuasimartingale.ae_exists_tendsto_real`,
  `MeasureTheory.IsQuasimartingale.hasLimitProcess`,
  `MeasureTheory.IsQuasimartingale.ae_tendsto_limitProcess`,
  `MeasureTheory.IsQuasimartingale.ae_exists_tendsto`,
  `MeasureTheory.ae_exists_tendsto_of_ae_norm_le_of_summable_condExp_sub`.
* `MeasureTheory.exists_isQuasimartingale_not_martingale`,
  `MeasureTheory.not_isQuasimartingale_neg_one_pow_and_not_tendsto`,
  `MeasureTheory.exists_adapted_bdd_tendsto_zero_drift_not_convergent`.
-/

public section

open Filter Finset Set
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### Discrete Banach-valued quasimartingales and vector-space closure -/

section NormBounds

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]

private lemma exists_eLpNorm_one_le_of_bddAbove {X : ℕ → Ω → E} {μ : Measure Ω}
    (hint : ∀ n, Integrable (X n) μ)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ)) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ R := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨Real.toNNReal M, fun n ↦ ?_⟩
  have hle : ∫ ω, ‖X n ω‖ ∂μ ≤ (Real.toNNReal M : ℝ) :=
    (hM ⟨n, rfl⟩).trans (Real.le_coe_toNNReal M)
  rw [eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable, ← ENNReal.ofReal_coe_nnreal]
  have hlint : (∫⁻ ω, ‖X n ω‖ₑ ∂μ) = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun ω ↦ (ofReal_norm (X n ω)).symm
  exact hlint ▸ ENNReal.ofReal_le_ofReal hle

private lemma bddAbove_integral_norm_of_eLpNorm_one_le {X : ℕ → Ω → E} {μ : Measure Ω} {R : ℝ≥0}
    (hint : ∀ n, Integrable (X n) μ) (hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ R) :
    BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ) := by
  refine ⟨(R : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩; dsimp only
  have hle := hbdd n
  rw [eLpNorm_one_eq_lintegral_eNorm (hint n).aestronglyMeasurable] at hle
  rw [integral_norm_eq_lintegral_eNorm (hint n).aestronglyMeasurable]
  exact ENNReal.toReal_le_coe_of_le_coe hle

end NormBounds

section DefAndProjections

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A discrete-time `E`-valued stochastic process `X : ℕ → Ω → E` is a **quasimartingale** with
respect to a filtration `ℱ` and a measure `μ` if `X` is strongly adapted to `ℱ`, each `X n` is
`μ`-integrable, the first-moment norms `∫ ω, ‖X n ω‖ ∂μ` are bounded above in `ℝ`, and the
one-step `L¹(μ)` conditional drift series `∑ n, ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ` is
summable. -/
@[expose]
def IsQuasimartingale (X : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop :=
  StronglyAdapted ℱ X ∧
    (∀ n, Integrable (X n) μ) ∧
    BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ) ∧
    Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ

/-- Definitional unfolding of `MeasureTheory.IsQuasimartingale`. -/
theorem isQuasimartingale_def (X : ℕ → Ω → E) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    IsQuasimartingale X ℱ μ =
      (StronglyAdapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧
        BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ) ∧
        Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ) := rfl

/-- Characterization of `MeasureTheory.IsQuasimartingale` via strong adaptedness, slicewise
integrability, uniform `L¹(μ)` norm boundedness, and summable `L¹(μ)` conditional drift. -/
@[simp, grind =]
theorem isQuasimartingale_iff {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} :
    IsQuasimartingale X ℱ μ ↔
      StronglyAdapted ℱ X ∧ (∀ n, Integrable (X n) μ) ∧
        BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ) ∧
        Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ := Iff.rfl

namespace IsQuasimartingale

variable {X Y : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- A quasimartingale is strongly adapted to the filtration `ℱ`. -/
protected theorem stronglyAdapted (hX : IsQuasimartingale X ℱ μ) : StronglyAdapted ℱ X := hX.1

/-- Each slice `X n` of a quasimartingale is strongly measurable with respect to `ℱ n`. -/
protected theorem stronglyMeasurable (hX : IsQuasimartingale X ℱ μ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (X n) := hX.1 n

/-- Each slice `X n` of a quasimartingale is `μ`-integrable. -/
protected theorem integrable (hX : IsQuasimartingale X ℱ μ) (n : ℕ) : Integrable (X n) μ :=
  hX.2.1 n

/-- The `L¹(μ)` norms `∫ ω, ‖X n ω‖ ∂μ` of a quasimartingale are bounded above in `ℝ`. -/
theorem bddAbove_integral_norm (hX : IsQuasimartingale X ℱ μ) :
    BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ) := hX.2.2.1

/-- The one-step `L¹(μ)` conditional drift series of a quasimartingale is summable. -/
theorem summable_drift (hX : IsQuasimartingale X ℱ μ) :
    Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ := hX.2.2.2

/-- Every quasimartingale is uniformly bounded in `eLpNorm · 1 μ` by a finite constant `R : ℝ≥0`. -/
theorem exists_eLpNorm_one_le (hX : IsQuasimartingale X ℱ μ) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ R :=
  exists_eLpNorm_one_le_of_bddAbove hX.integrable hX.bddAbove_integral_norm

/-- The filtration limit process `ℱ.limitProcess X μ` of any quasimartingale is `μ`-integrable. -/
theorem integrable_limitProcess (hX : IsQuasimartingale X ℱ μ) :
    Integrable (ℱ.limitProcess X μ) μ := by
  obtain ⟨R, hR⟩ := hX.exists_eLpNorm_one_le
  exact memLp_one_iff_integrable.mp (ℱ.memLp_limitProcess_of_eLpNorm_bdd
    (fun n ↦ (hX.integrable n).aestronglyMeasurable) ((iSup_le hR).trans_lt ENNReal.coe_lt_top))

/-- The zero process is a quasimartingale with respect to any filtration and measure. -/
theorem zero : IsQuasimartingale (0 : ℕ → Ω → E) ℱ μ := by
  refine ⟨stronglyAdapted_zero E ℱ, fun _ ↦ integrable_zero _ _ _, ⟨0, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩; simp
  · convert summable_zero with n
    change ∫ ω, ‖(μ[(0 : Ω → E) | ℱ n]) ω - 0‖ ∂μ = 0
    simp [condExp_zero]

section CompleteSpace

variable [CompleteSpace E]

/-- Almost-everywhere modification of a strongly adapted process preserves the quasimartingale
property. -/
theorem congr (hX : IsQuasimartingale X ℱ μ) (hY_adp : StronglyAdapted ℱ Y)
    (hXY : ∀ n, X n =ᵐ[μ] Y n) : IsQuasimartingale Y ℱ μ := by
  refine ⟨hY_adp, fun n ↦ (integrable_congr (hXY n)).mp (hX.integrable n), ?_, ?_⟩
  · have h_eq : (fun n ↦ ∫ ω, ‖Y n ω‖ ∂μ) = fun n ↦ ∫ ω, ‖X n ω‖ ∂μ :=
      funext fun n ↦ integral_congr_ae ((hXY n).symm.fun_comp norm)
    exact h_eq ▸ hX.bddAbove_integral_norm
  · have h_eq : (fun n ↦ ∫ ω, ‖(μ[Y (n + 1) | ℱ n]) ω - Y n ω‖ ∂μ) =
        fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ := funext fun n ↦
      integral_congr_ae (((condExp_congr_ae (hXY (n + 1))).symm.sub (hXY n).symm).fun_comp norm)
    exact h_eq ▸ hX.summable_drift

/-- Scalar multiplication preserves the quasimartingale property. -/
theorem smul (c : ℝ) (hX : IsQuasimartingale X ℱ μ) : IsQuasimartingale (c • X) ℱ μ := by
  obtain ⟨M, hM⟩ := hX.bddAbove_integral_norm
  refine ⟨hX.stronglyAdapted.smul c, fun n ↦ (hX.integrable n).smul c, ⟨|c| * M, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (abs_nonneg c)
  · have h_eq : (fun n ↦ ∫ ω, ‖(μ[(c • X) (n + 1) | ℱ n]) ω - (c • X) n ω‖ ∂μ) =
        fun n ↦ |c| * ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ := funext fun n ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [condExp_smul c (X (n + 1)) (ℱ n)] with ω hω
      simp only [Pi.smul_apply] at hω ⊢
      rw [hω, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact h_eq ▸ hX.summable_drift.mul_left |c|

/-- Negation preserves the quasimartingale property. -/
theorem neg (hX : IsQuasimartingale X ℱ μ) : IsQuasimartingale (-X) ℱ μ :=
  neg_one_smul ℝ X ▸ hX.smul (-1)

/-- Pointwise addition of two quasimartingales yields a quasimartingale. -/
theorem add (hX : IsQuasimartingale X ℱ μ) (hY : IsQuasimartingale Y ℱ μ) :
    IsQuasimartingale (X + Y) ℱ μ := by
  obtain ⟨MX, hMX⟩ := hX.bddAbove_integral_norm
  obtain ⟨MY, hMY⟩ := hY.bddAbove_integral_norm
  refine ⟨hX.stronglyAdapted.add hY.stronglyAdapted,
    fun n ↦ (hX.integrable n).add (hY.integrable n), ⟨MX + MY, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    calc ∫ ω, ‖(X + Y) n ω‖ ∂μ
        ≤ ∫ ω, (‖X n ω‖ + ‖Y n ω‖) ∂μ :=
          integral_mono (((hX.integrable n).add (hY.integrable n)).norm)
            ((hX.integrable n).norm.add (hY.integrable n).norm)
            fun ω ↦ norm_add_le (X n ω) (Y n ω)
      _ = (∫ ω, ‖X n ω‖ ∂μ) + ∫ ω, ‖Y n ω‖ ∂μ :=
          integral_add (hX.integrable n).norm (hY.integrable n).norm
      _ ≤ MX + MY := add_le_add (hMX ⟨n, rfl⟩) (hMY ⟨n, rfl⟩)
  · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hX.summable_drift.add hY.summable_drift)
    have hdX : Integrable (fun ω ↦ ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖) μ :=
      (integrable_condExp.sub (hX.integrable n)).norm
    have hdY : Integrable (fun ω ↦ ‖(μ[Y (n + 1) | ℱ n]) ω - Y n ω‖) μ :=
      (integrable_condExp.sub (hY.integrable n)).norm
    have hdXY : Integrable (fun ω ↦ ‖(μ[(X + Y) (n + 1) | ℱ n]) ω - (X + Y) n ω‖) μ :=
      (integrable_condExp.sub ((hX.integrable n).add (hY.integrable n))).norm
    rw [← integral_add hdX hdY]
    refine integral_mono_ae hdXY (hdX.add hdY) ?_
    filter_upwards [condExp_add (hX.integrable (n + 1)) (hY.integrable (n + 1)) (ℱ n)] with ω hω
    simp only [Pi.add_apply] at hω ⊢
    rw [hω, add_sub_add_comm]; exact norm_add_le _ _

/-- Pointwise subtraction of two quasimartingales yields a quasimartingale. -/
theorem sub (hX : IsQuasimartingale X ℱ μ) (hY : IsQuasimartingale Y ℱ μ) :
    IsQuasimartingale (X - Y) ℱ μ :=
  sub_eq_add_neg (a := X) (b := Y) ▸ hX.add hY.neg

/-- Post-composing a Banach-valued quasimartingale with a continuous `ℝ`-linear map `L : E →L[ℝ] F`
into a Banach space `F` yields an `F`-valued quasimartingale. -/
theorem continuousLinearMap_comp [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hX : IsQuasimartingale X ℱ μ) (L : E →L[ℝ] F) :
    IsQuasimartingale (fun n ω ↦ L (X n ω)) ℱ μ := by
  obtain ⟨M, hM⟩ := hX.bddAbove_integral_norm
  refine ⟨fun n ↦ L.continuous.comp_stronglyMeasurable (hX.stronglyAdapted n),
    fun n ↦ L.integrable_comp (hX.integrable n), ⟨‖L‖ * M, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    calc ∫ ω, ‖L (X n ω)‖ ∂μ
        ≤ ∫ ω, ‖L‖ * ‖X n ω‖ ∂μ :=
          integral_mono (L.integrable_comp (hX.integrable n)).norm
            ((hX.integrable n).norm.const_mul ‖L‖) fun ω ↦ L.le_opNorm (X n ω)
      _ = ‖L‖ * ∫ ω, ‖X n ω‖ ∂μ := integral_const_mul ‖L‖ _
      _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) (norm_nonneg L)
  · refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hX.summable_drift.mul_left ‖L‖)
    have hdX : Integrable (fun ω ↦ ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖) μ :=
      (integrable_condExp.sub (hX.integrable n)).norm
    have hdL : Integrable
        (fun ω ↦ ‖(μ[fun ω' ↦ L (X (n + 1) ω') | ℱ n]) ω - L (X n ω)‖) μ :=
      (integrable_condExp.sub (L.integrable_comp (hX.integrable n))).norm
    rw [← integral_const_mul]
    refine integral_mono_ae hdL (hdX.const_mul ‖L‖) ?_
    filter_upwards [L.comp_condExp_comm (m := ℱ n) (hX.integrable (n + 1))] with ω hω
    change ‖(μ[L ∘ X (n + 1) | ℱ n]) ω - L (X n ω)‖ ≤ _
    rw [← hω]
    simpa only [Function.comp_apply, ← map_sub] using
      L.le_opNorm ((μ[X (n + 1) | ℱ n]) ω - X n ω)

/-- For any Banach-valued quasimartingale `X`, the pathwise conditional drift norms
`n ↦ ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖` form a summable series for `μ`-almost every `ω`. -/
theorem ae_summable_norm_condExp_sub (hX : IsQuasimartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, Summable fun n ↦ ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ :=
  ae_summable_of_nonneg_of_summable_integral
    (fun n ↦ (integrable_condExp.sub (hX.integrable n)).norm)
    (fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _) hX.summable_drift

end CompleteSpace

end IsQuasimartingale

/-- Every Banach-valued martingale whose first moments `∫ ω, ‖X n ω‖ ∂μ` are bounded above in `ℝ`
is a quasimartingale. -/
theorem Martingale.isQuasimartingale_of_bddAbove [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    (hX : Martingale X ℱ μ) (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, ‖X n ω‖ ∂μ)) :
    IsQuasimartingale X ℱ μ := by
  refine ⟨hX.stronglyAdapted, hX.integrable, hbdd, ?_⟩
  convert summable_zero with n
  have h0 : (fun ω ↦ ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖) =ᵐ[μ] 0 := by
    filter_upwards [hX.condExp_ae_eq (Nat.le_succ n)] with ω hω; simp [hω]
  simpa using integral_congr_ae h0

/-- Every Banach-valued martingale uniformly bounded in `eLpNorm · 1 μ` is a quasimartingale. -/
theorem Martingale.isQuasimartingale_of_bdd [CompleteSpace E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {R : ℝ≥0}
    (hX : Martingale X ℱ μ) (hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ R) :
    IsQuasimartingale X ℱ μ :=
  hX.isQuasimartingale_of_bddAbove (bddAbove_integral_norm_of_eLpNorm_one_le hX.integrable hbdd)

/-- On a finite measure space, any strongly adapted process `X : ℕ → Ω → E` that is uniformly
essentially bounded (`∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ M`) and has summable `L¹(μ)` conditional drift
variation is a quasimartingale. -/
theorem isQuasimartingale_of_ae_norm_le
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hX_bdd : ∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ M)
    (hX_sum : Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ) :
    IsQuasimartingale X ℱ μ := by
  have hint : ∀ n, Integrable (X n) μ := fun n ↦ memLp_one_iff_integrable.mp
    ((memLp_top_of_bound ((hX_adp n).mono (ℱ.le n)).aestronglyMeasurable M
      (hX_bdd n)).mono_exponent le_top)
  refine ⟨hX_adp, hint, ⟨∫ _ : Ω, max M 0 ∂μ, ?_⟩, hX_sum⟩
  rintro _ ⟨n, rfl⟩
  refine integral_mono_ae (hint n).norm (integrable_const (max M 0)) ?_
  filter_upwards [hX_bdd n] with ω hω using hω.trans (le_max_left M 0)

end DefAndProjections

/-! ### Predictable drift variation and Fisk–Orey–Métivier convergence -/

section FiskOreyConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private lemma hasLimitProcess_sum_range_of_nonneg [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ}
    (hg_adp : StronglyAdapted ℱ g) (hg_int : ∀ k, Integrable (g k) μ)
    (hg_nonneg : ∀ k ω, 0 ≤ g k ω) (hg_sum : Summable fun k ↦ ∫ ω, g k ω ∂μ) :
    ℱ.HasLimitProcess (fun n ω ↦ ∑ k ∈ Finset.range n, g k ω) μ := by
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, g k ω
  have hS_adp : StronglyAdapted ℱ S := fun n ↦ by
    have hSn : S n = ∑ k ∈ Finset.range n, g k := by ext ω; simp [S]
    rw [hSn]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hg_adp k).mono (ℱ.mono (Finset.mem_range.mp hk).le)
  have hS_int : ∀ n, Integrable (S n) μ := fun _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int k
  have hS_sub : Submartingale S ℱ μ := by
    refine submartingale_of_condExp_sub_nonneg_nat hS_adp hS_int fun n ↦ ?_
    have hdiff : S (n + 1) - S n = g n := by ext ω; simp [S, Finset.sum_range_succ]
    rw [hdiff, condExp_of_stronglyMeasurable (ℱ.le n) (hg_adp n) (hg_int n)]
    exact ae_of_all _ (hg_nonneg n)
  have hS_bdd : BddAbove (Set.range fun n ↦ ∫ ω, ‖S n ω‖ ∂μ) := by
    refine ⟨∑' k, ∫ ω, g k ω ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hS_nonneg : ∀ ω, 0 ≤ S n ω := fun ω ↦ Finset.sum_nonneg fun k _ ↦ hg_nonneg k ω
    calc ∫ ω, ‖S n ω‖ ∂μ
        = ∫ ω, S n ω ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (hS_nonneg ω))
      _ = ∑ k ∈ Finset.range n, ∫ ω, g k ω ∂μ := integral_finsetSum _ fun k _ ↦ hg_int k
      _ ≤ ∑' k, ∫ ω, g k ω ∂μ :=
          hg_sum.sum_le_tsum (Finset.range n) fun k _ ↦ integral_nonneg fun ω ↦ hg_nonneg k ω
  obtain ⟨R, hR⟩ := exists_eLpNorm_one_le_of_bddAbove hS_int hS_bdd
  exact ⟨ℱ.limitProcess S μ, ℱ.stronglyMeasurable_limitProcess,
    hS_sub.ae_tendsto_limitProcess ((iSup_le hR).trans_lt ENNReal.coe_lt_top)⟩

/-- **Scalar Fisk–Orey–Métivier quasimartingale convergence (`HasLimitProcess` form)**: every
real-valued quasimartingale on a finite measure space converges `μ`-almost everywhere to an
`⨆ n, ℱ n`-strongly measurable random variable. -/
theorem IsQuasimartingale.hasLimitProcess_real [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsQuasimartingale X ℱ μ) :
    ℱ.HasLimitProcess X μ := by
  let d : ℕ → Ω → ℝ := fun k ω ↦ (μ[X (k + 1) | ℱ k]) ω - X k ω
  let dPos : ℕ → Ω → ℝ := fun k ω ↦ max (d k ω) 0
  let dNeg : ℕ → Ω → ℝ := fun k ω ↦ max (-d k ω) 0
  have hd_sm : StronglyAdapted ℱ d := fun k ↦
    stronglyMeasurable_condExp.sub (hX.stronglyAdapted k)
  have hd_int : ∀ k, Integrable (d k) μ := fun k ↦ integrable_condExp.sub (hX.integrable k)
  have hdPos_adp : StronglyAdapted ℱ dPos := fun k ↦
    @StronglyMeasurable.sup _ _ _ _ (ℱ k) _ _ _ (hd_sm k) stronglyMeasurable_const
  have hdNeg_adp : StronglyAdapted ℱ dNeg := fun k ↦
    @StronglyMeasurable.sup _ _ _ _ (ℱ k) _ _ _ (hd_sm k).neg stronglyMeasurable_const
  have hdPos_int : ∀ k, Integrable (dPos k) μ := fun k ↦ (hd_int k).sup (integrable_zero _ _ _)
  have hdNeg_int : ∀ k, Integrable (dNeg k) μ := fun k ↦
    (hd_int k).neg.sup (integrable_zero _ _ _)
  have hdPos_sum : Summable fun k ↦ ∫ ω, dPos k ω ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ le_max_right _ _)
      (fun k ↦ integral_mono (hdPos_int k) (hd_int k).norm fun _ ↦
        max_le (le_abs_self _) (norm_nonneg _)) hX.summable_drift
  have hdNeg_sum : Summable fun k ↦ ∫ ω, dNeg k ω ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ le_max_right _ _)
      (fun k ↦ integral_mono (hdNeg_int k) (hd_int k).norm fun _ ↦
        max_le (neg_le_abs _) (norm_nonneg _)) hX.summable_drift
  let Apos : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, dPos k ω
  let Aneg : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, dNeg k ω
  let A : ℕ → Ω → ℝ := Apos - Aneg
  let M : ℕ → Ω → ℝ := X - A
  have hA_eq : ∀ n ω, A n ω = ∑ k ∈ Finset.range n, d k ω := fun n ω ↦ by
    simp only [A, Apos, Aneg, Pi.sub_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [dPos, dNeg]
    rcases le_total 0 (d k ω) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
  have hA_adp : StronglyAdapted ℱ A := fun n ↦ by
    have hfn : A n = ∑ k ∈ Finset.range n, d k := by ext ω; simp [hA_eq n ω]
    rw [hfn]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (hd_sm k).mono (ℱ.mono (Finset.mem_range.mp hk).le)
  have hA_int : ∀ n, Integrable (A n) μ := fun _ ↦
    (integrable_finsetSum _ fun k _ ↦ hdPos_int k).sub
      (integrable_finsetSum _ fun k _ ↦ hdNeg_int k)
  have hM_int : ∀ n, Integrable (M n) μ := fun n ↦ (hX.integrable n).sub (hA_int n)
  have hM_mart : Martingale M ℱ μ := by
    refine martingale_of_condExp_sub_eq_zero_nat (hX.stronglyAdapted.sub hA_adp) hM_int fun n ↦ ?_
    have hstep : M (n + 1) - M n = X (n + 1) - μ[X (n + 1) | ℱ n] := by
      ext ω
      simp only [M, Pi.sub_apply, hA_eq (n + 1) ω, hA_eq n ω, Finset.sum_range_succ, d]; ring
    rw [hstep]
    refine (condExp_sub (hX.integrable (n + 1)) integrable_condExp (ℱ n)).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp]
    exact ae_of_all _ fun _ ↦ sub_self _
  obtain ⟨MX, hMX⟩ := hX.bddAbove_integral_norm
  have hM_bdd : BddAbove (Set.range fun n ↦ ∫ ω, ‖(-M) n ω‖ ∂μ) := by
    refine ⟨MX + ∑' k, ∫ ω, ‖d k ω‖ ∂μ, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc ∫ ω, ‖(-M) n ω‖ ∂μ
        = ∫ ω, ‖M n ω‖ ∂μ := by simp only [Pi.neg_apply, norm_neg]
      _ ≤ ∫ ω, (‖X n ω‖ + ∑ k ∈ Finset.range n, ‖d k ω‖) ∂μ := by
          refine integral_mono (hM_int n).norm
            ((hX.integrable n).norm.add (integrable_finsetSum _ fun k _ ↦ (hd_int k).norm))
            fun ω ↦ (norm_sub_le (X n ω) (A n ω)).trans ?_
          rw [hA_eq n ω]
          exact add_le_add le_rfl (norm_sum_le (Finset.range n) (d · ω))
      _ = (∫ ω, ‖X n ω‖ ∂μ) + ∑ k ∈ Finset.range n, ∫ ω, ‖d k ω‖ ∂μ := by
          rw [integral_add (hX.integrable n).norm
            (integrable_finsetSum _ fun k _ ↦ (hd_int k).norm),
            integral_finsetSum _ fun k _ ↦ (hd_int k).norm]
      _ ≤ MX + ∑' k, ∫ ω, ‖d k ω‖ ∂μ :=
          add_le_add (hMX ⟨n, rfl⟩)
            (hX.summable_drift.sum_le_tsum (Finset.range n) fun _ _ ↦
              integral_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨RM, hRM⟩ := exists_eLpNorm_one_le_of_bddAbove (fun n ↦ (hM_int n).neg) hM_bdd
  have hnegM_lim : ℱ.HasLimitProcess (-M) μ :=
    ⟨ℱ.limitProcess (-M) μ, ℱ.stronglyMeasurable_limitProcess,
      hM_mart.neg.submartingale.ae_tendsto_limitProcess
        ((iSup_le hRM).trans_lt ENNReal.coe_lt_top)⟩
  have hM_lim : ℱ.HasLimitProcess M μ := by simpa only [neg_neg] using hnegM_lim.neg
  have hApos_lim : ℱ.HasLimitProcess Apos μ :=
    hasLimitProcess_sum_range_of_nonneg hdPos_adp hdPos_int (fun _ _ ↦ le_max_right _ _) hdPos_sum
  have hAneg_lim : ℱ.HasLimitProcess Aneg μ :=
    hasLimitProcess_sum_range_of_nonneg hdNeg_adp hdNeg_int (fun _ _ ↦ le_max_right _ _) hdNeg_sum
  have hX_eq : X = M + (Apos - Aneg) := by ext n ω; simp [M, A]
  exact hX_eq ▸ hM_lim.add (hApos_lim.sub hAneg_lim)

/-- **Scalar Fisk–Orey–Métivier quasimartingale convergence (`limitProcess` form)**: every
real-valued quasimartingale on a finite measure space converges `μ`-almost everywhere to its
integrable limit process `ℱ.limitProcess X μ`. -/
theorem IsQuasimartingale.ae_tendsto_limitProcess_real [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsQuasimartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
  hX.hasLimitProcess_real.ae_tendsto_limitProcess

/-- **Scalar Fisk–Orey–Métivier quasimartingale convergence theorem**: for every real-valued
quasimartingale `X : ℕ → Ω → ℝ` on a finite measure space, `n ↦ X n ω` converges in `ℝ` as
`n → ∞` for `μ`-almost every `ω`. -/
theorem IsQuasimartingale.ae_exists_tendsto_real [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsQuasimartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, ∃ z : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 z) := by
  filter_upwards [hX.ae_tendsto_limitProcess_real] with ω hω
  exact ⟨ℱ.limitProcess X μ ω, hω⟩

/-- **Euclidean Fisk–Orey–Métivier quasimartingale convergence (`HasLimitProcess` form)**: for any
finite index type `ι`, every `EuclideanSpace ℝ ι`-valued quasimartingale on a finite measure space
converges `μ`-almost everywhere to an `⨆ n, ℱ n`-strongly measurable random vector. -/
theorem IsQuasimartingale.hasLimitProcess {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : IsQuasimartingale X ℱ μ) :
    ℱ.HasLimitProcess X μ := by
  have hcoord : ∀ i : ι, ℱ.HasLimitProcess (fun n ω ↦ X n ω i) μ := fun i ↦
    (hX.continuousLinearMap_comp (EuclideanSpace.proj i)).hasLimitProcess_real
  classical
  let g : Ω → EuclideanSpace ℝ ι := fun ω ↦
    WithLp.toLp 2 (fun i ↦ ℱ.limitProcess (fun n ω' ↦ X n ω' i) μ ω)
  have hg_eq : g = ∑ i : ι, fun ω ↦
      ℱ.limitProcess (fun n ω' ↦ X n ω' i) μ ω • EuclideanSpace.single i (1 : ℝ) := by
    ext ω j; simp [g, Finset.sum_apply, Pi.single_apply]
  have hg_sm : StronglyMeasurable[⨆ n, ℱ n] g := hg_eq ▸ Finset.stronglyMeasurable_sum Finset.univ
    fun i _ ↦ (ℱ.stronglyMeasurable_limitProcess (X := fun n ω' ↦ X n ω' i) (P := μ)).smul
      stronglyMeasurable_const
  refine ⟨g, hg_sm, ?_⟩
  have hae : ∀ᵐ ω ∂μ, ∀ i : ι,
      Tendsto (fun n ↦ X n ω i) atTop (𝓝 (ℱ.limitProcess (fun n ω' ↦ X n ω' i) μ ω)) :=
    ae_all_iff.mpr fun i ↦ (hcoord i).ae_tendsto_limitProcess
  filter_upwards [hae] with ω hω
  exact ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hω)

/-- **Euclidean Fisk–Orey–Métivier quasimartingale convergence (`limitProcess` form)**: for any
finite index type `ι`, every `EuclideanSpace ℝ ι`-valued quasimartingale on a finite measure space
converges `μ`-almost everywhere to `ℱ.limitProcess X μ`. -/
theorem IsQuasimartingale.ae_tendsto_limitProcess {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : IsQuasimartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
  hX.hasLimitProcess.ae_tendsto_limitProcess

/-- **Euclidean Fisk–Orey–Métivier quasimartingale convergence theorem**: for any finite index
type `ι`, every `EuclideanSpace ℝ ι`-valued quasimartingale on a finite measure space converges
`μ`-almost everywhere in `EuclideanSpace ℝ ι` as `n → ∞`. -/
theorem IsQuasimartingale.ae_exists_tendsto {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} (hX : IsQuasimartingale X ℱ μ) :
    ∀ᵐ ω ∂μ, ∃ z : EuclideanSpace ℝ ι, Tendsto (fun n ↦ X n ω) atTop (𝓝 z) := by
  filter_upwards [hX.ae_tendsto_limitProcess] with ω hω
  exact ⟨ℱ.limitProcess X μ ω, hω⟩

/-- **Almost-sure convergence for essentially bounded Euclidean processes with summable drift**:
on a probability space, any strongly adapted process `X : ℕ → Ω → EuclideanSpace ℝ ι`
(`[Fintype ι]`) with uniformly essentially bounded norms `∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ M` and summable
`L¹(μ)` conditional drift variation `Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ`
converges `μ`-almost surely in `EuclideanSpace ℝ ι`. -/
theorem ae_exists_tendsto_of_ae_norm_le_of_summable_condExp_sub
    {ι : Type*} [Fintype ι] [IsProbabilityMeasure μ]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {M : ℝ}
    (hX_adp : StronglyAdapted ℱ X) (hX_bdd : ∀ n, ∀ᵐ ω ∂μ, ‖X n ω‖ ≤ M)
    (hX_sum : Summable fun n ↦ ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ) :
    ∀ᵐ ω ∂μ, ∃ z : EuclideanSpace ℝ ι, Tendsto (fun n ↦ X n ω) atTop (𝓝 z) :=
  (isQuasimartingale_of_ae_norm_le hX_adp hX_bdd hX_sum).ae_exists_tendsto

end FiskOreyConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

private instance isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := ⟨by
  simp only [fairCoinMeasure, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

private def coinFiltration : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp; split_ifs with hi hj
    exacts [le_rfl, bot_le, absurd hij (by omega), le_rfl]
  le' _ := le_top

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂fairCoinMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  have hm : Measurable f := @Measurable.of_discrete Bool ℝ ⊤ _ _ _
  rw [fairCoinMeasure, integral_smul_measure,
    integral_add_measure (Integrable.of_finite (μ := Measure.dirac false))
      (Integrable.of_finite (μ := Measure.dirac true)),
    integral_dirac' f false hm.stronglyMeasurable, integral_dirac' f true hm.stronglyMeasurable,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]

/-- **Nontrivial non-martingale quasimartingale witness**: on `Bool` equipped with the fair-coin
probability measure and the genuinely growing filtration `ℱ 0 = ⊥ < ⊤ = ℱ (n + 1)`, the random
coin-plus-reciprocal process `X n ω = (if n = 0 then 0 else if ω then 1 else -1) + (n + 1)⁻¹`
is genuinely random (`X 1 true ≠ X 1 false`), has exact one-step `L¹` conditional drift
`1 / ((n + 1) * (n + 2))`, satisfies `IsQuasimartingale X ℱ μ` and `¬ Martingale X ℱ μ`, and
converges at every sample point `ω` to `if ω then 1 else -1`. -/
theorem exists_isQuasimartingale_not_martingale :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ ℱ 0 ≠ ℱ 1 ∧ X 1 true ≠ X 1 false ∧
      (∀ n, ∫ ω, ‖(μ[X (n + 1) | ℱ n]) ω - X n ω‖ ∂μ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) ∧
      IsQuasimartingale X ℱ μ ∧ ¬ Martingale X ℱ μ ∧
      ∀ ω, Tendsto (fun n ↦ X n ω) atTop (𝓝 (if ω then 1 else -1)) := by
  let coin : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then 0 else if ω then 1 else -1
  let recSeq : ℕ → Bool → ℝ := fun n _ ↦ ((n : ℝ) + 1)⁻¹
  let X : ℕ → Bool → ℝ := coin + recSeq
  have hcoin_adp : StronglyAdapted coinFiltration coin := fun n ↦ by
    rcases n with _ | k
    · change StronglyMeasurable[⊥] (fun _ : Bool ↦ (0 : ℝ)); exact stronglyMeasurable_const
    · exact (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable
  have hcoin_mart : Martingale coin coinFiltration fairCoinMeasure := by
    refine martingale_of_setIntegral_eq_succ hcoin_adp (fun _ ↦ .of_finite) fun i s hs ↦ ?_
    rcases i with _ | k
    · rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
      · simp
      · rw [Measure.restrict_univ, integral_fairCoinMeasure, integral_fairCoinMeasure]
        norm_num [coin]
    · rfl
  have hdrift_int : ∀ n,
      ∫ ω, ‖(fairCoinMeasure[X (n + 1) | coinFiltration n]) ω - X n ω‖ ∂fairCoinMeasure =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hadd := condExp_add (μ := fairCoinMeasure) (Integrable.of_finite (f := coin (n + 1)))
      (Integrable.of_finite (f := recSeq (n + 1))) (coinFiltration n)
    have hrec : fairCoinMeasure[recSeq (n + 1) | coinFiltration n] = fun _ ↦ ((n : ℝ) + 2)⁻¹ := by
      change fairCoinMeasure[fun _ : Bool ↦ ((((n + 1 : ℕ) : ℝ) + 1)⁻¹) | coinFiltration n] = _
      rw [condExp_const (coinFiltration.le n)]; ext _; push_cast; ring_nf
    have hval : ‖((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 1)⁻¹‖ = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      have hsub : ((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 1)⁻¹ = -(1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        field_simp; ring
      rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    have hcongr :
        (fun ω ↦ ‖(fairCoinMeasure[X (n + 1) | coinFiltration n]) ω - X n ω‖) =ᵐ[fairCoinMeasure]
          fun _ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      filter_upwards [hadd, hcoin_mart.condExp_ae_eq (Nat.le_succ n)] with ω hω hcm
      have hpt : (fairCoinMeasure[X (n + 1) | coinFiltration n]) ω - X n ω =
          ((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 1)⁻¹ := by
        simp only [X, Pi.add_apply] at hω ⊢; rw [hω, hcm, hrec]; dsimp [recSeq]; ring
      rw [hpt, hval]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum : Summable fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have htel : (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ := funext fun n ↦ by
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp; ring
    rw [htel]
    refine ⟨1, (hasSum_iff_tendsto_nat_of_nonneg
      (fun n ↦ sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))) 1).mpr ?_⟩
    have hsum_eq : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹)) =
        fun N : ℕ ↦ 1 - ((N : ℝ) + 1)⁻¹ := funext fun N ↦ by
      induction N with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum_eq]; simpa using tendsto_const_nhds.sub hinv
  have hF_ne : coinFiltration 0 ≠ coinFiltration 1 := fun h_eq ↦ by
    have htrue : MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool) := by
      change MeasurableSet[coinFiltration 0] {true}; rw [h_eq]; trivial
    rcases MeasurableSpace.measurableSet_bot_iff.mp htrue with h0 | h1
    · exact Set.singleton_ne_empty true h0
    · have hf : false ∈ ({true} : Set Bool) := h1.symm ▸ Set.mem_univ false; simp at hf
  have hX_qm : IsQuasimartingale X coinFiltration fairCoinMeasure := by
    refine isQuasimartingale_of_ae_norm_le (M := 2)
      (hcoin_adp.add fun _ ↦ stronglyMeasurable_const) (fun n ↦ ae_of_all _ fun ω ↦ ?_)
      (by simpa only [hdrift_int] using hsum)
    have h1 : ‖coin n ω‖ ≤ 1 := by dsimp [coin]; split_ifs <;> norm_num
    have h2 : ‖recSeq n ω‖ ≤ 1 := by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (by dsimp [recSeq]; positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (norm_add_le _ _).trans (by linarith)
  have hX_not_mart : ¬ Martingale X coinFiltration fairCoinMeasure := fun hmart ↦ by
    have heq := hmart.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    simp only [Measure.restrict_univ, integral_fairCoinMeasure, X, coin, recSeq,
      Pi.add_apply] at heq
    norm_num at heq
  refine ⟨fairCoinMeasure, coinFiltration, X, inferInstance, hF_ne, by norm_num [X, coin, recSeq],
    hdrift_int, hX_qm, hX_not_mart, fun ω ↦ ?_⟩
  have hcoin_tend : Tendsto (fun n : ℕ ↦ coin n ω) atTop (𝓝 (if ω then 1 else -1)) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      dsimp [coin]; rw [ite_eq_right (by omega)]
  simpa [X] using hcoin_tend.add hinv

/-- **Alternating bounded sharpness witness**: on any probability space and filtration, the
adapted bounded process `Y n ω = (-1 : ℝ) ^ n` satisfies `‖Y n ω‖ = 1` everywhere and uniform
`L¹` norm boundedness, yet fails drift summability, fails `IsQuasimartingale`, and diverges at
every sample point `ω`. -/
theorem not_isQuasimartingale_neg_one_pow_and_not_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    let Y : ℕ → Ω → ℝ := fun n _ ↦ (-1 : ℝ) ^ n
    StronglyAdapted ℱ Y ∧ (∀ n ω, ‖Y n ω‖ = 1) ∧
      BddAbove (Set.range fun n ↦ ∫ ω, ‖Y n ω‖ ∂μ) ∧
      ¬ Summable (fun n ↦ ∫ ω, ‖(μ[Y (n + 1) | ℱ n]) ω - Y n ω‖ ∂μ) ∧
      ¬ IsQuasimartingale Y ℱ μ ∧ ∀ ω, ¬ ∃ z : ℝ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 z) := by
  intro Y
  have hY_adp : StronglyAdapted ℱ Y := fun _ ↦ stronglyMeasurable_const
  have hY_norm : ∀ n ω, ‖Y n ω‖ = 1 := fun n _ ↦ by simp [Y]
  have hY_bdd : BddAbove (Set.range fun n ↦ ∫ ω, ‖Y n ω‖ ∂μ) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; simp [hY_norm]⟩
  have hY_div : ∀ ω : Ω, ¬ ∃ z : ℝ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 z) := fun ω ⟨z, hz⟩ ↦ by
    have heven : Tendsto (fun k : ℕ ↦ Y (2 * k) ω) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
    have hodd : Tendsto (fun k : ℕ ↦ Y (2 * k + 1) ω) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_mono (fun k ↦ by dsimp; omega) tendsto_id)
    linarith [show 1 = z by simpa [Y, pow_mul] using heven,
      show -1 = z by simpa [Y, pow_add, pow_mul] using hodd]
  have hnot_sum : ¬ Summable (fun n ↦ ∫ ω, ‖(μ[Y (n + 1) | ℱ n]) ω - Y n ω‖ ∂μ) := fun hsum ↦ by
    have hqm : IsQuasimartingale Y ℱ μ :=
      isQuasimartingale_of_ae_norm_le hY_adp (fun n ↦ ae_of_all _ fun ω ↦ (hY_norm n ω).le) hsum
    obtain ⟨ω, hω⟩ := hqm.ae_exists_tendsto_real.exists
    exact hY_div ω hω
  exact ⟨hY_adp, hY_norm, hY_bdd, hnot_sum, fun hqm ↦ hnot_sum hqm.summable_drift, hY_div⟩

private lemma exists_ge_and_mem_Icc_of_step_le_one {H : ℕ → ℝ} (hstep1 : ∀ n, H (n + 1) ≤ H n + 1)
    (htend : Tendsto H atTop atTop) {N : ℕ} {a : ℝ} (ha : H N ≤ a) :
    ∃ k ≥ N, H k ∈ Set.Icc a (a + 1) := by
  classical
  obtain ⟨M, haM, hMN⟩ := ((tendsto_atTop.mp htend (a + 1)).and (eventually_ge_atTop N)).exists
  have hex : ∃ m, a ≤ H (N + m) := ⟨M - N, by rw [Nat.add_sub_cancel' hMN]; linarith⟩
  let m₀ := Nat.find hex
  have hm₀ : a ≤ H (N + m₀) := Nat.find_spec hex
  rcases eq_or_ne m₀ 0 with hm0 | hne
  · exact ⟨N, le_rfl, by simpa [hm0] using hm₀, by linarith⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hlt : H (N + j) < a := not_le.mp (Nat.find_min hex (by dsimp [m₀] at hj; omega))
    have hm₀_j : a ≤ H (N + (j + 1)) := by simpa [hj] using hm₀
    refine ⟨N + (j + 1), Nat.le_add_right N (j + 1), hm₀_j, ?_⟩
    have hstep := hstep1 (N + j); rw [Nat.add_succ]; linarith

/-- **Harmonic-phase sharpness witness**: even when a strongly adapted process is uniformly bounded
in `[-1, 1]` and its one-step `L¹` conditional drift tends to `0` at rate `(n + 1)⁻¹`, dropping
summability of the predictable drift variation allows persistent oscillation without convergence. -/
theorem exists_adapted_bdd_tendsto_zero_drift_not_convergent :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (Z : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ (∀ n ω, ‖Z n ω‖ ≤ 1) ∧
      Tendsto (fun n ↦ ∫ ω, ‖(μ[Z (n + 1) | ℱ n]) ω - Z n ω‖ ∂μ) atTop (𝓝 0) ∧
      ¬ Summable (fun n ↦ ∫ ω, ‖(μ[Z (n + 1) | ℱ n]) ω - Z n ω‖ ∂μ) ∧
      ¬ IsQuasimartingale Z ℱ μ ∧ ∀ ω, ¬ ∃ z : ℝ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z) := by
  let H : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)
  let Z : ℕ → Bool → ℝ := fun n _ ↦ Real.cos (H n)
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := coinFiltration
  have hZ_adp : StronglyAdapted ℱ Z := fun _ ↦ stronglyMeasurable_const
  have hZ_bdd : ∀ n ω, ‖Z n ω‖ ≤ 1 := fun n _ ↦ by
    simpa [Z, Real.norm_eq_abs] using Real.abs_cos_le_one (H n)
  have hH_step : ∀ n, H (n + 1) ≤ H n + 1 := fun n ↦ by
    simp only [H, Finset.sum_range_succ, one_div]
    linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ n + 1)]
  have hdr_le : ∀ n,
      ∫ ω, ‖(fairCoinMeasure[Z (n + 1) | ℱ n]) ω - Z n ω‖ ∂fairCoinMeasure ≤
        ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    rw [condExp_const (ℱ.le n) (Real.cos (H (n + 1)))]
    simp only [Z, integral_const, probReal_univ, one_smul, Real.norm_eq_abs]
    calc |Real.cos (H (n + 1)) - Real.cos (H n)|
        ≤ |H (n + 1) - H n| := Real.abs_cos_sub_cos_le _ _
      _ = ((n : ℝ) + 1)⁻¹ := by
          simp only [H, Finset.sum_range_succ, add_sub_cancel_left, one_div,
            abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
  have hdr_tend : Tendsto
      (fun n ↦ ∫ ω, ‖(fairCoinMeasure[Z (n + 1) | ℱ n]) ω - Z n ω‖ ∂fairCoinMeasure)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hdr_le
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hZ_div : ∀ ω : Bool, ¬ ∃ z : ℝ, Tendsto (fun n ↦ Z n ω) atTop (𝓝 z) := by
    rintro _ ⟨z, hz⟩
    have hpi_pos : 0 < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    have hone_lt_pi3 : 1 < Real.pi / 3 := by linarith [Real.pi_gt_three]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (1 / 4) (by norm_num)
    obtain ⟨m, hm⟩ := exists_nat_ge (H N / (2 * Real.pi))
    have hm_le : H N ≤ (m : ℝ) * (2 * Real.pi) := (div_le_iff₀ (by positivity)).mp hm
    have hhit : ∀ a : ℝ, H N ≤ a → ∃ k ≥ N, 1 / 2 ≤ Real.cos (H k - a) := fun a ha ↦ by
      obtain ⟨k, hkN, hk_lo, hk_hi⟩ := exists_ge_and_mem_Icc_of_step_le_one
        hH_step Real.tendsto_sum_range_one_div_nat_succ_atTop ha
      refine ⟨k, hkN, ?_⟩
      rw [← Real.cos_pi_div_three]
      exact Real.antitoneOn_cos ⟨sub_nonneg.mpr hk_lo, by linarith⟩
        ⟨by positivity, by linarith⟩ (by linarith)
    rcases le_or_gt 0 z with hz0 | hz0
    · obtain ⟨k, hkN, hcos⟩ :=
        hhit (((2 * m + 1 : ℕ) : ℝ) * Real.pi) (by push_cast; linarith)
      let u : ℝ := H k - ((2 * m + 1 : ℕ) : ℝ) * Real.pi
      have hcos_Hk : Real.cos (H k) = -Real.cos u := by
        have heq : H k = (u + m * (2 * Real.pi)) + Real.pi := by dsimp [u]; push_cast; ring
        rw [heq, Real.cos_add_pi, Real.cos_periodic.nat_mul m]
      have hdist := Real.dist_eq (Z k false) z ▸ hN k hkN
      dsimp [Z] at hdist; rw [hcos_Hk, abs_lt] at hdist
      change 1 / 2 ≤ Real.cos u at hcos; linarith
    · obtain ⟨k, hkN, hcos⟩ := hhit ((m : ℝ) * (2 * Real.pi)) hm_le
      let u : ℝ := H k - (m : ℝ) * (2 * Real.pi)
      have hcos_Hk : Real.cos (H k) = Real.cos u := by
        have heq : H k = u + m * (2 * Real.pi) := by dsimp [u]; ring
        rw [heq, Real.cos_periodic.nat_mul m]
      have hdist := Real.dist_eq (Z k false) z ▸ hN k hkN
      dsimp [Z] at hdist; rw [hcos_Hk, abs_lt] at hdist
      change 1 / 2 ≤ Real.cos u at hcos; linarith
  have hnot_sum : ¬ Summable
      (fun n ↦ ∫ ω, ‖(fairCoinMeasure[Z (n + 1) | ℱ n]) ω - Z n ω‖ ∂fairCoinMeasure) := by
    intro hsum
    have hqm : IsQuasimartingale Z ℱ fairCoinMeasure :=
      isQuasimartingale_of_ae_norm_le hZ_adp (fun n ↦ ae_of_all _ (hZ_bdd n)) hsum
    obtain ⟨ω, hω⟩ := hqm.ae_exists_tendsto_real.exists
    exact hZ_div ω hω
  exact ⟨fairCoinMeasure, ℱ, Z, inferInstance, hZ_adp, hZ_bdd, hdr_tend, hnot_sum,
    fun hqm ↦ hnot_sum hqm.summable_drift, hZ_div⟩

end Witnesses

end MeasureTheory
