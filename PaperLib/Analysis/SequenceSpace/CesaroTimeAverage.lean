module

public import PaperLib.Analysis.SequenceSpace.BanachLimit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Generalized Cesàro–Banach Time Averages

This module develops continuous-time generalized Cesàro–Banach time averages of functions
`f : ℝ → ℝ` built directly on `SequenceSpace.IsBanachLimit`
(`PaperLib.Analysis.SequenceSpace.BanachLimit`). For a function `f` that is interval integrable
on `[0, n + 1]` for every `n : ℕ` and whose sequence of Cesàro means
`n ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ` is uniformly bounded
(`SequenceSpace.HasBoundedCesaroAvg f`), the sequence belongs to `ℓ^∞(ℕ, ℝ)`
(`SequenceSpace.cesaroAvgSeq f hf`), and any Banach limit `Λ` assigns a well-defined linear,
positive, normalized generalized time average `SequenceSpace.cesaroTimeAvg Λ f hf`.

## Main declarations

* **Bounded Cesàro averages on `[0, ∞)`**:
  `SequenceSpace.HasBoundedCesaroAvg`, `SequenceSpace.hasBoundedCesaroAvg_def`,
  `SequenceSpace.hasBoundedCesaroAvg_iff`, `SequenceSpace.HasBoundedCesaroAvg.intervalIntegrable`,
  `SequenceSpace.HasBoundedCesaroAvg.exists_bound`, `SequenceSpace.HasBoundedCesaroAvg.congr`,
  `SequenceSpace.HasBoundedCesaroAvg.of_bounded`,
  `SequenceSpace.HasBoundedCesaroAvg.of_bounded_integral`,
  `SequenceSpace.HasBoundedCesaroAvg.of_bounded_integral_nonneg`,
  `SequenceSpace.HasBoundedCesaroAvg.of_deriv_bounded`,
  `SequenceSpace.HasBoundedCesaroAvg.of_tendsto_nat`,
  `SequenceSpace.HasBoundedCesaroAvg.const`, `SequenceSpace.HasBoundedCesaroAvg.zero`,
  `SequenceSpace.HasBoundedCesaroAvg.neg`, `SequenceSpace.HasBoundedCesaroAvg.add`,
  `SequenceSpace.HasBoundedCesaroAvg.sub`, `SequenceSpace.HasBoundedCesaroAvg.smul`,
  `SequenceSpace.HasBoundedCesaroAvg.of_abs_le`,
  `SequenceSpace.HasBoundedCesaroAvg.of_nonneg_le`,
  `SequenceSpace.HasBoundedCesaroAvg.mul_of_sq`.
* **Cesàro average sequences in `ℓ^∞(ℕ, ℝ)`**:
  `SequenceSpace.cesaroAvgSeq`, `SequenceSpace.cesaroAvgSeq_def`,
  `SequenceSpace.cesaroAvgSeq_apply`, `SequenceSpace.cesaroAvgSeq_congr_proof`,
  `SequenceSpace.cesaroAvgSeq_congr`, `SequenceSpace.cesaroAvgSeq_const`,
  `SequenceSpace.cesaroAvgSeq_zero`, `SequenceSpace.cesaroAvgSeq_neg`,
  `SequenceSpace.cesaroAvgSeq_add`, `SequenceSpace.cesaroAvgSeq_sub`,
  `SequenceSpace.cesaroAvgSeq_smul`, `SequenceSpace.cesaroAvgSeq_nonneg`,
  `SequenceSpace.cesaroAvgSeq_le`.
* **Generalized Cesàro–Banach time averages and inequalities**:
  `SequenceSpace.cesaroTimeAvg`, `SequenceSpace.cesaroTimeAvg_def`,
  `SequenceSpace.cesaroTimeAvg_congr_proof`, `SequenceSpace.cesaroTimeAvg_congr`,
  `SequenceSpace.cesaroTimeAvg_const`, `SequenceSpace.cesaroTimeAvg_zero`,
  `SequenceSpace.cesaroTimeAvg_neg`, `SequenceSpace.cesaroTimeAvg_add`,
  `SequenceSpace.cesaroTimeAvg_sub`, `SequenceSpace.cesaroTimeAvg_smul`,
  `SequenceSpace.cesaroTimeAvg_nonneg`, `SequenceSpace.cesaroTimeAvg_mono`,
  `SequenceSpace.cesaroTimeAvg_eq_of_tendsto_nat`, `SequenceSpace.cesaroTimeAvg_eq_of_tendsto`,
  `SequenceSpace.cesaroTimeAvg_eq_zero_of_bounded_integral`,
  `SequenceSpace.cesaroTimeAvg_eq_zero_of_bounded_integral_nonneg`,
  `SequenceSpace.cesaroTimeAvg_deriv_eq_zero_of_bounded`,
  `SequenceSpace.cesaroTimeAvg_mul_sq_le`, `SequenceSpace.cesaroTimeAvg_sq_le`,
  `SequenceSpace.abs_cesaroTimeAvg_le_sqrt_sq`.
* **Concrete examples**:
  `SequenceSpace.hasBoundedCesaroAvg_cos`, `SequenceSpace.hasBoundedCesaroAvg_cos_sq`,
  `SequenceSpace.cesaroTimeAvg_cos_eq_zero`, `SequenceSpace.cesaroTimeAvg_cos_sq_eq_half`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace SequenceSpace

/-! ### Section 1: Bounded Cesàro Averages on `[0, ∞)` -/

section BoundedCesaroAvg

/-- A function `f : ℝ → ℝ` has *bounded Cesàro averages* on `[0, ∞)` if it is interval
integrable on `[0, n + 1]` for every `n : ℕ` and the sequence of Cesàro means
`((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ` is uniformly bounded. -/
def HasBoundedCesaroAvg (f : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1)) ∧
    ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ C

/-- Definitional unfolding of `HasBoundedCesaroAvg`. -/
theorem hasBoundedCesaroAvg_def (f : ℝ → ℝ) :
    HasBoundedCesaroAvg f =
      ((∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1)) ∧
        ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ C) :=
  (rfl)

/-- Equivalence characterizing `HasBoundedCesaroAvg`. -/
theorem hasBoundedCesaroAvg_iff (f : ℝ → ℝ) :
    HasBoundedCesaroAvg f ↔
      (∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1)) ∧
        ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ C :=
  Iff.rfl

/-- Extract interval integrability on `[0, n + 1]` from `HasBoundedCesaroAvg`. -/
theorem HasBoundedCesaroAvg.intervalIntegrable {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (n : ℕ) :
    IntervalIntegrable f volume 0 ((n : ℝ) + 1) :=
  hf.1 n

/-- Extract a uniform bound on the Cesàro mean sequence from `HasBoundedCesaroAvg`. -/
theorem HasBoundedCesaroAvg.exists_bound {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    ∃ C : ℝ, ∀ n : ℕ, |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ C :=
  hf.2

/-- Congruence on `[0, ∞)` preserves `HasBoundedCesaroAvg`. -/
theorem HasBoundedCesaroAvg.congr {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hfg : ∀ t ≥ (0 : ℝ), f t = g t) :
    HasBoundedCesaroAvg g := by
  refine ⟨fun n ↦ (hf.intervalIntegrable n).congr fun t ht ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t := by
      rw [Set.uIoc_of_le (by positivity)] at ht
      exact ht.1.le
    exact hfg t ht0
  · obtain ⟨C, hC⟩ := hf.exists_bound
    refine ⟨C, fun n ↦ ?_⟩
    have heq : ∫ τ in (0 : ℝ)..((n : ℝ) + 1), g τ = ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le (by positivity)] at hτ
        exact (hfg τ hτ.1).symm
    rw [heq]
    exact hC n

/-- Every function interval integrable on `[0, n + 1]` for all `n : ℕ` and uniformly bounded on
`[0, ∞)` has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_bounded {f : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hbdd : ∃ C : ℝ, ∀ t ≥ (0 : ℝ), |f t| ≤ C) :
    HasBoundedCesaroAvg f := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨hint, C, fun n ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_le : |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ C * |(n : ℝ) + 1 - 0| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (n : ℝ) + 1)
        (C := C) (f := f) fun τ hτ ↦ by
          rw [Set.uIoc_of_le hpos.le] at hτ
          simpa only [Real.norm_eq_abs] using hC τ hτ.1.le
  rw [sub_zero, abs_of_pos hpos] at hint_le
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((n : ℝ) + 1)⁻¹ * |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ|
      ≤ ((n : ℝ) + 1)⁻¹ * (C * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
    _ = C := by field_simp

/-- Every function interval integrable on `[0, n + 1]` whose cumulative integrals on `[0, n + 1]`
are uniformly bounded has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_bounded_integral {f : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ M) :
    HasBoundedCesaroAvg f := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨hint, M, fun n ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((n : ℝ) + 1)⁻¹ * |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ|
      ≤ 1 * M := mul_le_mul hinv_le (hM n) (abs_nonneg _) zero_le_one
    _ = M := one_mul M

/-- Every function interval integrable on `[0, n + 1]` whose integrals `∫ τ in 0..t, f τ` are
uniformly bounded for all `t ≥ 0` has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_bounded_integral_nonneg {f : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hbdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |∫ τ in (0 : ℝ)..t, f τ| ≤ M) :
    HasBoundedCesaroAvg f := by
  obtain ⟨M, hM⟩ := hbdd
  exact HasBoundedCesaroAvg.of_bounded_integral hint ⟨M, fun n ↦ hM _ (by positivity)⟩

private lemma intervalIntegral_eq_sub_of_hasDerivWithinAt {F f : ℝ → ℝ}
    (hF : ∀ t ≥ (0 : ℝ), HasDerivWithinAt F (f t) (Set.Ici 0) t)
    {b : ℝ} (hb : 0 ≤ b) (hint : IntervalIntegrable f volume 0 b) :
    ∫ τ in (0 : ℝ)..b, f τ = F b - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (fun t ht ↦ (hF t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun t ht ↦ (hF t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1))
    hint

/-- If `f` is interval integrable on `[0, n + 1]` for all `n : ℕ` and admits a bounded
antiderivative `F` on `[0, ∞)`, then `f` has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_deriv_bounded {F f : ℝ → ℝ}
    (hF : ∀ t ≥ (0 : ℝ), HasDerivWithinAt F (f t) (Set.Ici 0) t)
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hbdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |F t| ≤ M) :
    HasBoundedCesaroAvg f := by
  obtain ⟨M, hM⟩ := hbdd
  refine HasBoundedCesaroAvg.of_bounded_integral hint ⟨M + M, fun n ↦ ?_⟩
  rw [intervalIntegral_eq_sub_of_hasDerivWithinAt hF (by positivity) (hint n)]
  exact (abs_sub _ _).trans (add_le_add (hM _ (by positivity)) (hM 0 le_rfl))

/-- Any function interval integrable on `[0, n + 1]` whose discrete Cesàro means converge
has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_tendsto_nat {f : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1)) {l : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ)
      atTop (𝓝 l)) :
    HasBoundedCesaroAvg f := by
  obtain ⟨C, hC⟩ := hlim.abs.bddAbove_range
  exact ⟨hint, C, fun n ↦ hC ⟨n, rfl⟩⟩

/-- Every constant function has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.const (c : ℝ) : HasBoundedCesaroAvg (fun _ ↦ c) :=
  HasBoundedCesaroAvg.of_bounded (fun _ ↦ intervalIntegrable_const)
    ⟨|c|, fun _ _ ↦ le_rfl⟩

/-- The zero function has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.zero : HasBoundedCesaroAvg (0 : ℝ → ℝ) :=
  HasBoundedCesaroAvg.const 0

/-- Negation preserves bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.neg {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    HasBoundedCesaroAvg (-f) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  refine ⟨fun n ↦ (hf.intervalIntegrable n).neg, C, fun n ↦ ?_⟩
  change |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), -f τ| ≤ C
  rw [intervalIntegral.integral_neg, mul_neg, abs_neg]
  exact hC n

/-- Addition preserves bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.add {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hg : HasBoundedCesaroAvg g) :
    HasBoundedCesaroAvg (f + g) := by
  obtain ⟨C₁, hC₁⟩ := hf.exists_bound
  obtain ⟨C₂, hC₂⟩ := hg.exists_bound
  refine ⟨fun n ↦ (hf.intervalIntegrable n).add (hg.intervalIntegrable n), C₁ + C₂, fun n ↦ ?_⟩
  change |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ + g τ| ≤ C₁ + C₂
  rw [intervalIntegral.integral_add (hf.intervalIntegrable n) (hg.intervalIntegrable n), mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hC₁ n) (hC₂ n))

/-- Subtraction preserves bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.sub {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hg : HasBoundedCesaroAvg g) :
    HasBoundedCesaroAvg (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Scalar multiplication preserves bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.smul {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (c : ℝ) :
    HasBoundedCesaroAvg (c • f) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  refine ⟨fun n ↦ (hf.intervalIntegrable n).smul c, |c| * C, fun n ↦ ?_⟩
  change |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), c * f τ| ≤ |c| * C
  rw [intervalIntegral.integral_const_mul, mul_left_comm, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg c)

/-- Domination by a function with bounded Cesàro averages: if `f` is interval integrable on
every `[0, n + 1]` and `|f t| ≤ g t` for all `t ≥ 0`, then `f` has bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_abs_le {f g : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hle : ∀ t ≥ (0 : ℝ), |f t| ≤ g t) (hg : HasBoundedCesaroAvg g) :
    HasBoundedCesaroAvg f := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  refine ⟨hint, C, fun n ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint_le : |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤
      ∫ τ in (0 : ℝ)..((n : ℝ) + 1), g τ := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hpos.le
      (Eventually.of_forall fun τ hτ ↦ ?_) (hg.intervalIntegrable n)
    rw [Real.norm_eq_abs]
    exact hle τ hτ.1.le
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((n : ℝ) + 1)⁻¹ * |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ|
      ≤ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), g τ :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)
    _ ≤ |((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), g τ| := le_abs_self _
    _ ≤ C := hC n

/-- Nonnegative domination preserves bounded Cesàro averages. -/
theorem HasBoundedCesaroAvg.of_nonneg_le {f g : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable f volume 0 ((n : ℝ) + 1))
    (hf0 : ∀ t ≥ (0 : ℝ), 0 ≤ f t) (hle : ∀ t ≥ (0 : ℝ), f t ≤ g t)
    (hg : HasBoundedCesaroAvg g) :
    HasBoundedCesaroAvg f :=
  HasBoundedCesaroAvg.of_abs_le hint
    (fun t ht ↦ by rw [abs_of_nonneg (hf0 t ht)]; exact hle t ht) hg

/-- Product closure for square-Cesàro-bounded functions via
`|f t * g t| ≤ (f t ^ 2 + g t ^ 2) / 2`. -/
theorem HasBoundedCesaroAvg.mul_of_sq {f g : ℝ → ℝ}
    (hint : ∀ n : ℕ, IntervalIntegrable (fun t ↦ f t * g t) volume 0 ((n : ℝ) + 1))
    (hf : HasBoundedCesaroAvg (fun t ↦ f t ^ 2))
    (hg : HasBoundedCesaroAvg (fun t ↦ g t ^ 2)) :
    HasBoundedCesaroAvg (fun t ↦ f t * g t) := by
  refine HasBoundedCesaroAvg.of_abs_le hint
    (g := (1 / 2 : ℝ) • ((fun t ↦ f t ^ 2) + (fun t ↦ g t ^ 2)))
    (fun t _ ↦ ?_) ((hf.add hg).smul (1 / 2))
  change |f t * g t| ≤ (1 / 2 : ℝ) * (f t ^ 2 + g t ^ 2)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (f t + g t), sq_nonneg (f t - g t)]

end BoundedCesaroAvg

/-! ### Section 2: Cesàro Average Sequences in `ℓ^∞(ℕ, ℝ)` -/

section CesaroAvgSeq

/-- The bounded sequence of Cesàro means
`n ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ` in `lp (fun _ : ℕ ↦ ℝ) ∞` associated
with `f` satisfying `HasBoundedCesaroAvg f`. -/
noncomputable def cesaroAvgSeq (f : ℝ → ℝ) (hf : HasBoundedCesaroAvg f) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ,
    memℓp_infty <| by
      obtain ⟨C, hC⟩ := hf.exists_bound
      exact ⟨C, by rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.norm_eq_abs]; exact hC n⟩⟩

/-- Definitional unfolding of `cesaroAvgSeq` as a sequence. -/
theorem cesaroAvgSeq_def (f : ℝ → ℝ) (hf : HasBoundedCesaroAvg f) :
    ⇑(cesaroAvgSeq f hf) =
      fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ :=
  (rfl)

/-- Coordinate evaluation of `cesaroAvgSeq`. -/
@[simp, grind =]
theorem cesaroAvgSeq_apply (f : ℝ → ℝ) (hf : HasBoundedCesaroAvg f) (n : ℕ) :
    cesaroAvgSeq f hf n = ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ :=
  (rfl)

/-- `cesaroAvgSeq` does not depend on the proof of `HasBoundedCesaroAvg f`. -/
theorem cesaroAvgSeq_congr_proof (f : ℝ → ℝ) (hf₁ hf₂ : HasBoundedCesaroAvg f) :
    cesaroAvgSeq f hf₁ = cesaroAvgSeq f hf₂ :=
  (rfl)

/-- Functions agreeing on `[0, ∞)` determine the same Cesàro average sequence. -/
theorem cesaroAvgSeq_congr {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g)
    (hfg : ∀ t ≥ (0 : ℝ), f t = g t) :
    cesaroAvgSeq f hf = cesaroAvgSeq g hg := by
  ext n
  simp only [cesaroAvgSeq_apply]
  congr 1
  exact intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [Set.uIcc_of_le (by positivity)] at hτ
    exact hfg τ hτ.1

/-- The Cesàro average sequence of a constant function `c` is `c • 1`. -/
theorem cesaroAvgSeq_const (c : ℝ) :
    cesaroAvgSeq (fun _ ↦ c) (HasBoundedCesaroAvg.const c) =
      c • (1 : lp (fun _ : ℕ ↦ ℝ) ∞) := by
  ext n
  simp only [cesaroAvgSeq_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    lp.coeFn_smul, lp.infty_coeFn_one, Pi.smul_apply, Pi.one_apply, mul_one]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The Cesàro average sequence of the zero function is `0`. -/
theorem cesaroAvgSeq_zero :
    cesaroAvgSeq (0 : ℝ → ℝ) HasBoundedCesaroAvg.zero = 0 := by
  ext n
  simp [cesaroAvgSeq_apply]

/-- Negation commutes with `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_neg {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    cesaroAvgSeq (-f) hf.neg = -cesaroAvgSeq f hf := by
  ext n
  change ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), -f τ = -cesaroAvgSeq f hf n
  rw [intervalIntegral.integral_neg, mul_neg, cesaroAvgSeq_apply]

/-- Addition commutes with `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_add {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g) :
    cesaroAvgSeq (f + g) (hf.add hg) = cesaroAvgSeq f hf + cesaroAvgSeq g hg := by
  ext n
  change ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ + g τ =
    cesaroAvgSeq f hf n + cesaroAvgSeq g hg n
  rw [intervalIntegral.integral_add (hf.intervalIntegrable n) (hg.intervalIntegrable n), mul_add,
    cesaroAvgSeq_apply, cesaroAvgSeq_apply]

/-- Subtraction commutes with `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_sub {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g) :
    cesaroAvgSeq (f - g) (hf.sub hg) = cesaroAvgSeq f hf - cesaroAvgSeq g hg := by
  ext n
  change ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ - g τ =
    cesaroAvgSeq f hf n - cesaroAvgSeq g hg n
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable n) (hg.intervalIntegrable n), mul_sub,
    cesaroAvgSeq_apply, cesaroAvgSeq_apply]

/-- Scalar multiplication commutes with `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_smul (c : ℝ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    cesaroAvgSeq (c • f) (hf.smul c) = c • cesaroAvgSeq f hf := by
  ext n
  change ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), c * f τ = c * cesaroAvgSeq f hf n
  rw [intervalIntegral.integral_const_mul, mul_left_comm, cesaroAvgSeq_apply]

/-- Nonnegativity on `[0, ∞)` implies coordinatewise nonnegativity of `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_nonneg {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (h0 : ∀ t ≥ (0 : ℝ), 0 ≤ f t) :
    0 ≤ cesaroAvgSeq f hf := by
  refine lp.nonneg_iff.mpr fun n ↦ ?_
  rw [cesaroAvgSeq_apply]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg (by positivity) fun τ hτ ↦ h0 τ hτ.1

/-- Pointwise dominance on `[0, ∞)` implies coordinatewise dominance of `cesaroAvgSeq`. -/
theorem cesaroAvgSeq_le {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g)
    (hle : ∀ t ≥ (0 : ℝ), f t ≤ g t) :
    cesaroAvgSeq f hf ≤ cesaroAvgSeq g hg := by
  refine lp.le_def.mpr fun n ↦ ?_
  rw [cesaroAvgSeq_apply, cesaroAvgSeq_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact intervalIntegral.integral_mono_on (by positivity)
    (hf.intervalIntegrable n) (hg.intervalIntegrable n) fun τ hτ ↦ hle τ hτ.1

end CesaroAvgSeq

/-! ### Section 3: Generalized Cesàro–Banach Time Averages and Inequalities -/

section CesaroTimeAvg

/-- Continuous-time generalized Cesàro–Banach time average of `f : ℝ → ℝ` with respect to a
continuous linear functional `Λ` on `ℓ^∞(ℕ, ℝ)`, defined by `Λ (cesaroAvgSeq f hf)`. -/
noncomputable def cesaroTimeAvg (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (f : ℝ → ℝ) (hf : HasBoundedCesaroAvg f) : ℝ :=
  Λ (cesaroAvgSeq f hf)

/-- Definitional unfolding of `cesaroTimeAvg`. -/
theorem cesaroTimeAvg_def (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (f : ℝ → ℝ) (hf : HasBoundedCesaroAvg f) :
    cesaroTimeAvg Λ f hf = Λ (cesaroAvgSeq f hf) :=
  (rfl)

/-- `cesaroTimeAvg` is independent of the proof of `HasBoundedCesaroAvg f`. -/
theorem cesaroTimeAvg_congr_proof (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    (f : ℝ → ℝ) (hf₁ hf₂ : HasBoundedCesaroAvg f) :
    cesaroTimeAvg Λ f hf₁ = cesaroTimeAvg Λ f hf₂ :=
  (rfl)

/-- Functions agreeing on `[0, ∞)` have equal generalized Cesàro–Banach time averages. -/
theorem cesaroTimeAvg_congr (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g)
    (hfg : ∀ t ≥ (0 : ℝ), f t = g t) :
    cesaroTimeAvg Λ f hf = cesaroTimeAvg Λ g hg := by
  rw [cesaroTimeAvg_def, cesaroTimeAvg_def, cesaroAvgSeq_congr hf hg hfg]

/-- Any Banach limit evaluates the constant function `c` to `c`. -/
theorem cesaroTimeAvg_const {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) (c : ℝ) :
    cesaroTimeAvg Λ (fun _ ↦ c) (HasBoundedCesaroAvg.const c) = c := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_const, map_smul, hΛ.map_one, smul_eq_mul, mul_one]

/-- The generalized Cesàro–Banach time average of the zero function is `0`. -/
theorem cesaroTimeAvg_zero (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) :
    cesaroTimeAvg Λ (0 : ℝ → ℝ) HasBoundedCesaroAvg.zero = 0 := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_zero, map_zero]

/-- Negation commutes with `cesaroTimeAvg`. -/
theorem cesaroTimeAvg_neg (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    cesaroTimeAvg Λ (-f) hf.neg = -cesaroTimeAvg Λ f hf := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_neg, map_neg, cesaroTimeAvg_def]

/-- Additivity of `cesaroTimeAvg`. -/
theorem cesaroTimeAvg_add (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g) :
    cesaroTimeAvg Λ (f + g) (hf.add hg) = cesaroTimeAvg Λ f hf + cesaroTimeAvg Λ g hg := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_add, map_add, cesaroTimeAvg_def, cesaroTimeAvg_def]

/-- Linearity with respect to subtraction for `cesaroTimeAvg`. -/
theorem cesaroTimeAvg_sub (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞))
    {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) (hg : HasBoundedCesaroAvg g) :
    cesaroTimeAvg Λ (f - g) (hf.sub hg) = cesaroTimeAvg Λ f hf - cesaroTimeAvg Λ g hg := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_sub, map_sub, cesaroTimeAvg_def, cesaroTimeAvg_def]

/-- Homogeneity of `cesaroTimeAvg`. -/
theorem cesaroTimeAvg_smul (Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (c : ℝ)
    {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) :
    cesaroTimeAvg Λ (c • f) (hf.smul c) = c * cesaroTimeAvg Λ f hf := by
  rw [cesaroTimeAvg_def, cesaroAvgSeq_smul, map_smul, smul_eq_mul, cesaroTimeAvg_def]

/-- Positivity of `cesaroTimeAvg` for any Banach limit. -/
theorem cesaroTimeAvg_nonneg {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (h0 : ∀ t ≥ (0 : ℝ), 0 ≤ f t) :
    0 ≤ cesaroTimeAvg Λ f hf :=
  hΛ.map_nonneg (cesaroAvgSeq_nonneg hf h0)

/-- Monotonicity of `cesaroTimeAvg` for any Banach limit. -/
theorem cesaroTimeAvg_mono {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f g : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hg : HasBoundedCesaroAvg g) (hle : ∀ t ≥ (0 : ℝ), f t ≤ g t) :
    cesaroTimeAvg Λ f hf ≤ cesaroTimeAvg Λ g hg :=
  hΛ.mono (cesaroAvgSeq_le hf hg hle)

/-- Compatibility with classical discrete-time Cesàro limits. -/
theorem cesaroTimeAvg_eq_of_tendsto_nat {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) {l : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ)
      atTop (𝓝 l)) :
    cesaroTimeAvg Λ f hf = l :=
  hΛ.apply_eq_of_tendsto (by simpa only [cesaroAvgSeq_def] using hlim)

/-- Compatibility with classical continuous-time Cesàro limits. -/
theorem cesaroTimeAvg_eq_of_tendsto {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f) {l : ℝ}
    (hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 l)) :
    cesaroTimeAvg Λ f hf = l := by
  refine cesaroTimeAvg_eq_of_tendsto_nat hΛ hf ?_
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact hlim.comp hnat

/-- Any function whose integrals on `[0, n + 1]` are uniformly bounded has zero generalized
Cesàro–Banach time average. -/
theorem cesaroTimeAvg_eq_zero_of_bounded_integral
    {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : IsBanachLimit Λ)
    {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, |∫ τ in (0 : ℝ)..((n : ℝ) + 1), f τ| ≤ M) :
    cesaroTimeAvg Λ f hf = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  refine cesaroTimeAvg_eq_of_tendsto_nat hΛ hf ?_
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * M) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul] using h0.mul_const M
  refine squeeze_zero_norm (fun n ↦ ?_) hinv
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  exact mul_le_mul_of_nonneg_left (hM n) (by positivity)

/-- Any function whose integrals `∫ τ in 0..t, f τ` are uniformly bounded for `t ≥ 0` has zero
generalized Cesàro–Banach time average. -/
theorem cesaroTimeAvg_eq_zero_of_bounded_integral_nonneg
    {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : IsBanachLimit Λ)
    {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hbdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |∫ τ in (0 : ℝ)..t, f τ| ≤ M) :
    cesaroTimeAvg Λ f hf = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  exact cesaroTimeAvg_eq_zero_of_bounded_integral hΛ hf ⟨M, fun n ↦ hM _ (by positivity)⟩

/-- Any function admitting a uniformly bounded antiderivative on `[0, ∞)` has zero generalized
Cesàro–Banach time average. -/
theorem cesaroTimeAvg_deriv_eq_zero_of_bounded
    {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (hΛ : IsBanachLimit Λ)
    {F f : ℝ → ℝ} (hF : ∀ t ≥ (0 : ℝ), HasDerivWithinAt F (f t) (Set.Ici 0) t)
    (hf : HasBoundedCesaroAvg f) (hbdd : ∃ M : ℝ, ∀ t ≥ (0 : ℝ), |F t| ≤ M) :
    cesaroTimeAvg Λ f hf = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  refine cesaroTimeAvg_eq_zero_of_bounded_integral hΛ hf ⟨M + M, fun n ↦ ?_⟩
  rw [intervalIntegral_eq_sub_of_hasDerivWithinAt hF (by positivity) (hf.intervalIntegrable n)]
  exact (abs_sub _ _).trans (add_le_add (hM _ (by positivity)) (hM 0 le_rfl))

private lemma hasBoundedCesaroAvg_sub_smul_sq {f g : ℝ → ℝ}
    (hf2 : HasBoundedCesaroAvg (fun t ↦ f t ^ 2))
    (hg2 : HasBoundedCesaroAvg (fun t ↦ g t ^ 2))
    (hfg : HasBoundedCesaroAvg (fun t ↦ f t * g t)) (c : ℝ) :
    HasBoundedCesaroAvg (fun t ↦ (f t - c * g t) ^ 2) := by
  have heq : (fun t ↦ f t ^ 2) - (2 * c) • (fun t ↦ f t * g t) +
      (c ^ 2) • (fun t ↦ g t ^ 2) = fun t ↦ (f t - c * g t) ^ 2 := by
    ext t; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← heq]
  exact (hf2.sub (hfg.smul (2 * c))).add (hg2.smul (c ^ 2))

/-- **Cauchy–Schwarz inequality** for continuous-time generalized Cesàro–Banach time averages. -/
theorem cesaroTimeAvg_mul_sq_le {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f g : ℝ → ℝ}
    (hf2 : HasBoundedCesaroAvg (fun t ↦ f t ^ 2))
    (hg2 : HasBoundedCesaroAvg (fun t ↦ g t ^ 2))
    (hfg : HasBoundedCesaroAvg (fun t ↦ f t * g t)) :
    (cesaroTimeAvg Λ (fun t ↦ f t * g t) hfg) ^ 2 ≤
      cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2 * cesaroTimeAvg Λ (fun t ↦ g t ^ 2) hg2 := by
  set A : ℝ := cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2
  set B : ℝ := cesaroTimeAvg Λ (fun t ↦ f t * g t) hfg
  set D : ℝ := cesaroTimeAvg Λ (fun t ↦ g t ^ 2) hg2
  have hD0 : 0 ≤ D := cesaroTimeAvg_nonneg hΛ hg2 fun t _ ↦ sq_nonneg (g t)
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * B + c ^ 2 * D := fun c ↦ by
    have hc := hasBoundedCesaroAvg_sub_smul_sq hf2 hg2 hfg c
    have hnonneg : 0 ≤ cesaroTimeAvg Λ (fun t ↦ (f t - c * g t) ^ 2) hc :=
      cesaroTimeAvg_nonneg hΛ hc fun t _ ↦ sq_nonneg _
    have hcomb : ∀ t : ℝ, (f t - c * g t) ^ 2 =
        (((fun t ↦ f t ^ 2) - (2 * c) • (fun t ↦ f t * g t)) +
          (c ^ 2) • (fun t ↦ g t ^ 2)) t := fun t ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h1 := hfg.smul (2 * c)
    have h2 := hf2.sub h1
    have h3 := hg2.smul (c ^ 2)
    have hcomb_avg := h2.add h3
    have hlin : cesaroTimeAvg Λ (fun t ↦ (f t - c * g t) ^ 2) hc =
        A - 2 * c * B + c ^ 2 * D := by
      rw [cesaroTimeAvg_congr Λ hc hcomb_avg (fun t _ ↦ hcomb t),
        cesaroTimeAvg_add Λ h2 h3, cesaroTimeAvg_sub Λ hf2 h1,
        cesaroTimeAvg_smul Λ (2 * c) hfg, cesaroTimeAvg_smul Λ (c ^ 2) hg2]
    linarith
  rcases eq_or_lt_of_le hD0 with hDeq | hDpos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hlin := hquad ((A + 1) / (2 * B))
      rw [← hDeq, mul_zero, add_zero] at hlin
      have hcalc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
    rw [hB0, ← hDeq]
    norm_num
  · have hmin := hquad (B / D)
    have hcalc : A - 2 * (B / D) * B + (B / D) ^ 2 * D = (A * D - B ^ 2) / D := by
      field_simp; ring
    rw [hcalc] at hmin
    have hnum : 0 ≤ A * D - B ^ 2 := by
      have := mul_nonneg hmin hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    linarith

/-- **Quadratic Jensen inequality** for generalized Cesàro–Banach time averages:
`(cesaroTimeAvg Λ f hf) ^ 2 ≤ cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2`. -/
theorem cesaroTimeAvg_sq_le {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hf2 : HasBoundedCesaroAvg (fun t ↦ f t ^ 2)) :
    (cesaroTimeAvg Λ f hf) ^ 2 ≤ cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2 := by
  have hg2 : HasBoundedCesaroAvg (fun _ : ℝ ↦ (1 : ℝ) ^ 2) := by
    simpa only [one_pow] using HasBoundedCesaroAvg.const (1 : ℝ)
  have hfg : HasBoundedCesaroAvg (fun t ↦ f t * (1 : ℝ)) :=
    hf.congr fun t _ ↦ (mul_one (f t)).symm
  have hcs := cesaroTimeAvg_mul_sq_le hΛ hf2 hg2 hfg
  have heq1 : cesaroTimeAvg Λ (fun t ↦ f t * (1 : ℝ)) hfg = cesaroTimeAvg Λ f hf :=
    cesaroTimeAvg_congr Λ hfg hf fun t _ ↦ mul_one (f t)
  have heq2 : cesaroTimeAvg Λ (fun _ : ℝ ↦ (1 : ℝ) ^ 2) hg2 = 1 := by
    rw [cesaroTimeAvg_congr Λ hg2 (HasBoundedCesaroAvg.const 1) (fun _ _ ↦ one_pow 2),
      cesaroTimeAvg_const hΛ 1]
  rw [heq1, heq2, mul_one] at hcs
  exact hcs

/-- **RMS (Jensen) bound** for generalized Cesàro–Banach time averages:
`|cesaroTimeAvg Λ f hf| ≤ Real.sqrt (cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2)`. -/
theorem abs_cesaroTimeAvg_le_sqrt_sq {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) {f : ℝ → ℝ} (hf : HasBoundedCesaroAvg f)
    (hf2 : HasBoundedCesaroAvg (fun t ↦ f t ^ 2)) :
    |cesaroTimeAvg Λ f hf| ≤ Real.sqrt (cesaroTimeAvg Λ (fun t ↦ f t ^ 2) hf2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cesaroTimeAvg_sq_le hΛ hf hf2)

end CesaroTimeAvg

/-! ### Section 4: Concrete Examples -/

section Examples

/-- `Real.cos` has bounded Cesàro averages on `[0, ∞)`. -/
theorem hasBoundedCesaroAvg_cos : HasBoundedCesaroAvg Real.cos :=
  HasBoundedCesaroAvg.of_bounded
    (fun _ ↦ Real.continuous_cos.intervalIntegrable _ _)
    ⟨1, fun t _ ↦ Real.abs_cos_le_one t⟩

/-- `fun t ↦ Real.cos t ^ 2` has bounded Cesàro averages on `[0, ∞)`. -/
theorem hasBoundedCesaroAvg_cos_sq : HasBoundedCesaroAvg (fun t ↦ Real.cos t ^ 2) :=
  HasBoundedCesaroAvg.of_bounded
    (fun _ ↦ (Real.continuous_cos.pow 2).intervalIntegrable _ _)
    ⟨1, fun t _ ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]⟩

/-- Every Banach limit evaluates the Cesàro–Banach time average of `Real.cos` to `0`. -/
theorem cesaroTimeAvg_cos_eq_zero {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) :
    cesaroTimeAvg Λ Real.cos hasBoundedCesaroAvg_cos = 0 :=
  cesaroTimeAvg_deriv_eq_zero_of_bounded hΛ
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
    hasBoundedCesaroAvg_cos ⟨1, fun t _ ↦ Real.abs_sin_le_one t⟩

/-- Every Banach limit evaluates the Cesàro–Banach time average of `fun t ↦ Real.cos t ^ 2`
to `1 / 2`. -/
theorem cesaroTimeAvg_cos_sq_eq_half {Λ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hΛ : IsBanachLimit Λ) :
    cesaroTimeAvg Λ (fun t ↦ Real.cos t ^ 2) hasBoundedCesaroAvg_cos_sq = 1 / 2 := by
  refine cesaroTimeAvg_eq_of_tendsto_nat hΛ hasBoundedCesaroAvg_cos_sq ?_
  have heq : (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * ∫ τ in (0 : ℝ)..((n : ℝ) + 1), Real.cos τ ^ 2) =
      fun n : ℕ ↦ 1 / 2 +
        ((n : ℝ) + 1)⁻¹ * (Real.cos ((n : ℝ) + 1) * Real.sin ((n : ℝ) + 1) / 2) := by
    ext n
    rw [integral_cos_sq, Real.sin_zero, mul_zero, sub_zero, sub_zero]
    have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  have hosc : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ *
      (Real.cos ((n : ℝ) + 1) * Real.sin ((n : ℝ) + 1) / 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_mul] using h0.mul_const (1 / 2 : ℝ)
    refine squeeze_zero_norm (fun n ↦ ?_) hinv
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    have hcs : |Real.cos ((n : ℝ) + 1)| * |Real.sin ((n : ℝ) + 1)| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
    linarith
  simpa only [add_zero] using tendsto_const_nhds.add hosc

end Examples

end SequenceSpace

end
