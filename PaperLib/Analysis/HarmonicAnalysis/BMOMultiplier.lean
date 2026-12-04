module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact

/-!
# Real-Line BMO Multipliers and Interval Oscillation Estimates

This module develops real-line `BMO`/`VMO` interval inequalities, logarithmic drift of `BMO`
averages on nested balls, and boundedness of multiplication by compactly supported `C¹` cutoffs
on `BMO(ℝ)`, together with positive and negative nontrivial witnesses.

## Main declarations

* Real-line `BMO`/`VMO` interval helpers:
  `MeasureTheory.setAverage_abs_sub_setAverage_le_two_mul`,
  `MeasureTheory.setAverage_abs_sub_setAverage_le_sqrt_sq`,
  `MeasureTheory.setLAverage_enorm_sub_setAverage_le_ofReal_sqrt_sq`,
  `MeasureTheory.abs_setAverage_ball_sub_setAverage_ball_le_log`,
  `MeasureTheory.vmoModulus_ge_of_Ioo`.
* Compactly supported `C¹` BMO multipliers:
  `MeasureTheory.exists_bmoSeminorm_mul_le_of_contDiff`.
* Nontrivial witnesses:
  `MeasureTheory.exists_nontrivial_bmo_multiplier`,
  `MeasureTheory.not_memBMO_id`,
  `MeasureTheory.exists_contDiff_mul_not_memBMO`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Real-Line BMO and VMO Interval Helpers -/

section RealLineBMO

private lemma setAverage_nonneg_of_nonneg {f : ℝ → ℝ} {s : Set ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ⨍ x in s, f x := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def]
  exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hf)

/-- Real Bochner integral version of the mean-oscillation comparison with any constant `m`. -/
theorem setAverage_abs_sub_setAverage_le_two_mul {f : ℝ → ℝ} {s : Set ℝ}
    (hs : volume s ≠ ∞) (hf : IntegrableOn f s volume) (m : ℝ) :
    ⨍ y in s, |f y - ⨍ z in s, f z| ≤ 2 * ⨍ y in s, |f y - m| := by
  have h1 : IntegrableOn (fun y ↦ f y - ⨍ z in s, f z) s volume := hf.sub (integrableOn_const hs)
  have h2 : IntegrableOn (fun y ↦ f y - m) s volume := hf.sub (integrableOn_const hs)
  have hle := TauCeti.setLAverage_enorm_sub_setAverage_le hf m
  rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm h1,
    TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm h2] at hle
  have hnn : 0 ≤ ⨍ y in s, |f y - m| := setAverage_nonneg_of_nonneg fun _ ↦ abs_nonneg _
  simp only [Real.norm_eq_abs] at hle
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hle

private lemma setAverage_abs_le_sqrt_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg1 : IntegrableOn g (Set.Ioo a b) volume)
    (hg2 : IntegrableOn (fun y ↦ (g y) ^ 2) (Set.Ioo a b) volume) :
    ⨍ y in Set.Ioo a b, |g y| ≤ Real.sqrt (⨍ y in Set.Ioo a b, (g y) ^ 2) := by
  set I := Set.Ioo a b
  have hlen : 0 < b - a := sub_pos.2 hab
  have hvr : (volume I).toReal = b - a := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le]
  have hvtop : volume I ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hquad : ∀ t : ℝ, 0 ≤ (⨍ y in I, (g y) ^ 2) - 2 * t * (⨍ y in I, |g y|) + t ^ 2 := by
    intro t
    have hnn : 0 ≤ ⨍ y in I, (|g y| - t) ^ 2 := setAverage_nonneg_of_nonneg fun _ ↦ sq_nonneg _
    have hpt : (fun y ↦ (|g y| - t) ^ 2) = fun y ↦ (g y) ^ 2 - 2 * t * |g y| + t ^ 2 := by
      ext y; rw [sub_sq, sq_abs]; ring
    have hmul : IntegrableOn (fun y ↦ 2 * t * |g y|) I volume := hg1.abs.const_mul (2 * t)
    have hsub : IntegrableOn (fun y ↦ (g y) ^ 2 - 2 * t * |g y|) I volume := hg2.sub hmul
    rw [hpt, setAverage_eq, integral_add hsub (integrableOn_const hvtop),
      integral_sub hg2 hmul, integral_const_mul, setIntegral_const] at hnn
    simp only [setAverage_eq, smul_eq_mul, measureReal_def, hvr] at hnn ⊢
    have heq : (b - a)⁻¹ * ((∫ y in I, (g y) ^ 2) - 2 * t * (∫ y in I, |g y|) + (b - a) * t ^ 2) =
        (b - a)⁻¹ * (∫ y in I, (g y) ^ 2) - 2 * t * ((b - a)⁻¹ * ∫ y in I, |g y|) + t ^ 2 := by
      field_simp [hlen.ne']
    linarith
  have h1_nn : 0 ≤ ⨍ y in I, |g y| := setAverage_nonneg_of_nonneg fun _ ↦ abs_nonneg _
  have hle : (⨍ y in I, |g y|) ^ 2 ≤ ⨍ y in I, (g y) ^ 2 := by
    have := hquad (⨍ y in I, |g y|); linarith
  simpa [Real.sqrt_sq h1_nn] using Real.sqrt_le_sqrt hle

/-- On an open interval `Set.Ioo a b`, the mean oscillation of `f` is bounded by the `L²` root mean
square deviation from any constant `m`:
`⨍ y in Set.Ioo a b, |f y - ⨍ z in Set.Ioo a b, f z| ≤ √(⨍ y in Set.Ioo a b, (f y - m) ^ 2)`. -/
theorem setAverage_abs_sub_setAverage_le_sqrt_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (m : ℝ)
    (hf1 : IntegrableOn f (Set.Ioo a b) volume)
    (hf2 : IntegrableOn (fun y ↦ (f y - m) ^ 2) (Set.Ioo a b) volume) :
    ⨍ y in Set.Ioo a b, |f y - ⨍ z in Set.Ioo a b, f z| ≤
      Real.sqrt (⨍ y in Set.Ioo a b, (f y - m) ^ 2) := by
  set I := Set.Ioo a b
  have hlen : 0 < b - a := sub_pos.2 hab
  have hvr : (volume I).toReal = b - a := by rw [Real.volume_Ioo, ENNReal.toReal_ofReal hlen.le]
  have hvtop : volume I ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  set g := fun y ↦ f y - m
  have hg1 : IntegrableOn g I volume := hf1.sub (integrableOn_const hvtop)
  set gI := ⨍ z in I, g z
  have hgI_eq : gI = (⨍ z in I, f z) - m := by
    simp only [gI, g, setAverage_eq, smul_eq_mul, measureReal_def, hvr]
    rw [integral_sub hf1 (integrableOn_const hvtop), setIntegral_const, smul_eq_mul,
      measureReal_def, hvr]
    field_simp [hlen.ne']
  have hsub : ∀ y, f y - ⨍ z in I, f z = g y - gI := fun y ↦ by rw [hgI_eq]; dsimp [g]; ring
  have hpt : (fun y ↦ (g y - gI) ^ 2) = fun y ↦ (g y) ^ 2 - 2 * gI * g y + gI ^ 2 := by
    ext y; ring
  have hmul : IntegrableOn (fun y ↦ 2 * gI * g y) I volume := hg1.const_mul (2 * gI)
  have hsub2 : IntegrableOn (fun y ↦ (g y) ^ 2 - 2 * gI * g y) I volume := hf2.sub hmul
  have hvar_int : IntegrableOn (fun y ↦ (g y - gI) ^ 2) I volume := by
    rw [hpt]; exact hsub2.add (integrableOn_const hvtop)
  have hvar_le : ⨍ y in I, (g y - gI) ^ 2 ≤ ⨍ y in I, (g y) ^ 2 := by
    rw [hpt, setAverage_eq, integral_add hsub2 (integrableOn_const hvtop),
      integral_sub hf2 hmul, integral_const_mul, setIntegral_const]
    have hg_int : ∫ y in I, g y = (b - a) * gI := by
      simp only [gI, setAverage_eq, smul_eq_mul, measureReal_def, hvr]; field_simp [hlen.ne']
    rw [hg_int]
    simp only [setAverage_eq, smul_eq_mul, measureReal_def, hvr]
    have hval : (b - a)⁻¹ * ((∫ y in I, (g y) ^ 2) - 2 * gI * ((b - a) * gI) +
        (b - a) * gI ^ 2) = (b - a)⁻¹ * (∫ y in I, (g y) ^ 2) - gI ^ 2 := by
      field_simp [hlen.ne']; ring
    rw [hval]; nlinarith [sq_nonneg gI]
  simp_rw [hsub]
  exact (setAverage_abs_le_sqrt_sq hab (hg1.sub (integrableOn_const hvtop)) hvar_int).trans
    (Real.sqrt_le_sqrt hvar_le)

/-- `ℝ≥0∞` version of `setAverage_abs_sub_setAverage_le_sqrt_sq` for bounding `TauCeti.bmoSeminorm`
via `L²` deviations. -/
theorem setLAverage_enorm_sub_setAverage_le_ofReal_sqrt_sq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (m : ℝ) (hf1 : IntegrableOn f (Set.Ioo a b) volume)
    (hf2 : IntegrableOn (fun y ↦ (f y - m) ^ 2) (Set.Ioo a b) volume) :
    ⨍⁻ y in Set.Ioo a b, ‖f y - ⨍ z in Set.Ioo a b, f z ∂volume‖ₑ ∂volume ≤
      ENNReal.ofReal (Real.sqrt (⨍ y in Set.Ioo a b, (f y - m) ^ 2)) := by
  have hvtop : volume (Set.Ioo a b) ≠ ∞ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h1 : IntegrableOn (fun y ↦ f y - ⨍ z in Set.Ioo a b, f z) (Set.Ioo a b) volume :=
    hf1.sub (integrableOn_const hvtop)
  rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm h1]
  simpa only [Real.norm_eq_abs] using
    ENNReal.ofReal_le_ofReal (setAverage_abs_sub_setAverage_le_sqrt_sq hab m hf1 hf2)

private lemma exists_ball_double_between {c₁ c₂ r₁ r₂ : ℝ}
    (hsub : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂) (hr₁ : 0 < r₁) (h2 : 2 * r₁ ≤ r₂) :
    ∃ c' : ℝ, Metric.ball c₁ r₁ ⊆ Metric.ball c' (2 * r₁) ∧
      Metric.ball c' (2 * r₁) ⊆ Metric.ball c₂ r₂ := by
  rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hsub
  obtain ⟨hl, hr⟩ := (Set.Ioo_subset_Ioo_iff (by linarith : c₁ - r₁ < c₁ + r₁)).1 hsub
  set a := max (c₂ - r₂) (min (c₁ - r₁) (c₂ + r₂ - 4 * r₁))
  have ha_ge : c₂ - r₂ ≤ a := le_max_left _ _
  have ha_le1 : a ≤ c₁ - r₁ := max_le hl (min_le_left _ _)
  have ha_ge2 : c₁ - 3 * r₁ ≤ a :=
    le_max_of_le_right (le_min (by linarith) (by linarith))
  have ha_le2 : a ≤ c₂ + r₂ - 4 * r₁ := max_le (by linarith) (min_le_right _ _)
  refine ⟨a + 2 * r₁, ?_, ?_⟩
  · rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact Set.Ioo_subset_Ioo (by linarith) (by linarith)
  · rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo]
    exact Set.Ioo_subset_Ioo (by linarith) (by linarith)

private lemma enorm_setAverage_ball_sub_of_ratio_le_two {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) {c₁ c₂ r₁ r₂ : ℝ}
    (hsub : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂) (hr₁ : 0 < r₁) (hle : r₂ ≤ 2 * r₁) :
    ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ ≤
      2 * TauCeti.bmoSeminorm u volume := by
  have h0 : volume (Metric.ball c₁ r₁) ≠ 0 := by
    rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have htop1 : volume (Metric.ball c₁ r₁) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have htop2 : volume (Metric.ball c₂ r₂) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  refine (TauCeti.enorm_setAverage_sub_le_of_subset hsub h0 htop2 hu.restrict _).trans ?_
  have hratio : volume (Metric.ball c₂ r₂) / volume (Metric.ball c₁ r₁) ≤ 2 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl h0) (Or.inl htop1),
      Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact mul_le_mul' hratio (TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm u volume c₂ r₂)

private lemma enorm_setAverage_ball_sub_ball_le_dyadic {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    ∀ k : ℕ, ∀ {c₁ c₂ r₁ r₂ : ℝ},
      Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂ → 0 < r₁ → r₂ < 2 ^ (k + 1) * r₁ →
      ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ ≤
        2 * (k + 1 : ℕ) * TauCeti.bmoSeminorm u volume := by
  intro k
  induction k with
  | zero =>
    intro c₁ c₂ r₁ r₂ hsub hr₁ hlt
    simpa using enorm_setAverage_ball_sub_of_ratio_le_two hu hsub hr₁ (by simp at hlt; linarith)
  | succ k ih =>
    intro c₁ c₂ r₁ r₂ hsub hr₁ hlt
    by_cases h2 : 2 * r₁ ≤ r₂
    · obtain ⟨c', hsub₁, hsub₂⟩ := exists_ball_double_between hsub hr₁ h2
      have h1 := enorm_setAverage_ball_sub_of_ratio_le_two hu hsub₁ hr₁ le_rfl
      have h2' := ih hsub₂ (by positivity) (by rw [pow_succ] at hlt; linarith)
      have htri : ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ ≤
          ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c' (2 * r₁), u x‖ₑ +
            ‖(⨍ x in Metric.ball c' (2 * r₁), u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ := by
        simpa only [eDist_eq_eNorm_sub] using
          edist_triangle (⨍ x in Metric.ball c₁ r₁, u x)
            (⨍ x in Metric.ball c' (2 * r₁), u x) (⨍ x in Metric.ball c₂ r₂, u x)
      calc ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ
          ≤ 2 * TauCeti.bmoSeminorm u volume + 2 * (k + 1 : ℕ) * TauCeti.bmoSeminorm u volume :=
            htri.trans (add_le_add h1 h2')
        _ = 2 * (k + 1 + 1 : ℕ) * TauCeti.bmoSeminorm u volume := by push_cast; ring
    · push Not at h2
      calc ‖(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x‖ₑ
          ≤ 2 * 1 * TauCeti.bmoSeminorm u volume := by
            simpa using enorm_setAverage_ball_sub_of_ratio_le_two hu hsub hr₁ h2.le
        _ ≤ 2 * (k + 1 + 1 : ℕ) * TauCeti.bmoSeminorm u volume := by
            gcongr; exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k + 1))

/-- **Logarithmic drift of BMO averages on nested real balls.** If `u ∈ BMO(ℝ)` and
`Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂` with `0 < r₁`, then
`|(⨍_{B(c₁, r₁)} u) - (⨍_{B(c₂, r₂)} u)| ≤ 4 * (1 + log(r₂ / r₁) / log 2) * ‖u‖_{BMO}`. -/
theorem abs_setAverage_ball_sub_setAverage_ball_le_log {u : ℝ → ℝ} (hu : TauCeti.MemBMO u volume)
    {c₁ c₂ r₁ r₂ : ℝ} (hsub : Metric.ball c₁ r₁ ⊆ Metric.ball c₂ r₂) (hr₁ : 0 < r₁) :
    |(⨍ x in Metric.ball c₁ r₁, u x) - ⨍ x in Metric.ball c₂ r₂, u x| ≤
      4 * (1 + Real.log (r₂ / r₁) / Real.log 2) * (TauCeti.bmoSeminorm u volume).toReal := by
  have hr₁₂ : r₁ ≤ r₂ := by
    have h1 := Real.ball_eq_Ioo c₁ r₁ ▸ Real.ball_eq_Ioo c₂ r₂ ▸ hsub
    obtain ⟨hl, hr⟩ := (Set.Ioo_subset_Ioo_iff (by linarith : c₁ - r₁ < c₁ + r₁)).1 h1
    linarith
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (r₂ / r₁) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hr₁).2 hr₁₂)) hlog2.le
  set k : ℕ := Nat.floor (Real.log (r₂ / r₁) / Real.log 2)
  have hk_le : (k : ℝ) ≤ Real.log (r₂ / r₁) / Real.log 2 := Nat.floor_le hlog_nn
  have hlt : r₂ < 2 ^ (k + 1) * r₁ := by
    have hk_lt : Real.log (r₂ / r₁) / Real.log 2 < ((k + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    have h2 : Real.log (r₂ / r₁) < Real.log ((2 : ℝ) ^ (k + 1)) := by
      rw [Real.log_pow]; exact (div_lt_iff₀ hlog2).1 hk_lt
    exact (div_lt_iff₀ hr₁).1 ((Real.log_lt_log_iff (by positivity) (by positivity)).1 h2)
  have hen := enorm_setAverage_ball_sub_ball_le_dyadic hu.locallyIntegrable.aestronglyMeasurable
    k hsub hr₁ hlt
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _))
      hu.bmoSeminorm_ne_top) hen
  rw [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) ENNReal.toReal_nonneg)

/-- The mean oscillation of `f` over an open interval `Set.Ioo a b` is at most its VMO modulus at
radius `(b - a) / 2`. -/
theorem vmoModulus_ge_of_Ioo (f : ℝ → ℝ) (a b : ℝ) :
    ⨍⁻ y in Set.Ioo a b, ‖f y - ⨍ z in Set.Ioo a b, f z ∂volume‖ₑ ∂volume ≤
      TauCeti.vmoModulus f volume ((b - a) / 2) := by
  have heq : Metric.ball ((a + b) / 2) ((b - a) / 2) = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  rw [← heq]
  exact TauCeti.setLAverage_enorm_sub_setAverage_le_vmoModulus f volume ((a + b) / 2) le_rfl

end RealLineBMO

/-! ### 2. Smooth Compactly Supported BMO Multipliers -/

section BMOMultiplier

/-- **BMO multiplier theorem for compactly supported `C¹` functions.**
If `φ : ℝ → ℝ` is `C¹` with `tsupport φ ⊆ Set.Icc a b` (`a < b`), then there exists a constant
`C ≥ 0` depending only on `φ`, `a`, `b` such that for every `u ∈ BMO(ℝ)`, `φ * u ∈ BMO(ℝ)` and
`‖φ u‖_{BMO} ≤ C (‖u‖_{BMO} + ⨍_{Ioo a b} |u|)`. -/
theorem exists_bmoSeminorm_mul_le_of_contDiff {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ : ContDiff ℝ 1 φ) (hsupp : tsupport φ ⊆ Set.Icc a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → ℝ, TauCeti.MemBMO u volume →
      TauCeti.MemBMO (fun x ↦ φ x * u x) volume ∧
      TauCeti.bmoSeminorm (fun x ↦ φ x * u x) volume ≤
        ENNReal.ofReal (C * ((TauCeti.bmoSeminorm u volume).toReal +
          ⨍ x in Set.Ioo a b, |u x|)) := by
  have hcont : Continuous φ := hφ.continuous
  have hderiv_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  obtain ⟨M₀, hM₀_ge⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨M₁, hM₁_ge⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont.continuousOn
  set M₀' : ℝ := max M₀ 0
  set M₁' : ℝ := max M₁ 0
  have hM₀_nn : 0 ≤ M₀' := le_max_right _ _
  have hM₁_nn : 0 ≤ M₁' := le_max_right _ _
  have hφ_zero : ∀ x, x ∉ Set.Icc a b → φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)
  have hφ_bound : ∀ x : ℝ, |φ x| ≤ M₀' := fun x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · exact (by simpa [Real.norm_eq_abs] using hM₀_ge x hx : |φ x| ≤ M₀).trans (le_max_left _ _)
    · rw [hφ_zero x hx, abs_zero]; exact hM₀_nn
  have hderiv_bound : ∀ x : ℝ, |deriv φ x| ≤ M₁' := fun x ↦ by
    by_cases hx : x ∈ Set.Icc a b
    · exact (by simpa [Real.norm_eq_abs] using hM₁_ge x hx : |deriv φ x| ≤ M₁).trans
        (le_max_left _ _)
    · have hzero : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds hx) fun y hy ↦ hφ_zero y hy
      rw [hzero.deriv_eq, deriv_const, abs_zero]; exact hM₁_nn
  have hφ_lip : ∀ x y : ℝ, |φ x - φ y| ≤ M₁' * |x - y| := fun x y ↦ by
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hdiff z)
        (fun z _ ↦ by simpa [Real.norm_eq_abs] using hderiv_bound z) convex_univ
        (Set.mem_univ y) (Set.mem_univ x)
  set L : ℝ := b - a
  have hL_pos : 0 < L := sub_pos.2 hab
  set cJ : ℝ := (a + b) / 2
  set rJ : ℝ := L / 2
  have hJ_eq : Metric.ball cJ rJ = Set.Ioo a b := by
    rw [Real.ball_eq_Ioo]; congr 1 <;> dsimp [cJ, rJ, L] <;> ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_log : ℝ := 4 * (1 + Real.log 10 / Real.log 2) + 4 * (1 + 5 / Real.log 2)
  have hK_log_nn : 0 ≤ K_log := by
    have : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num); positivity
  set C : ℝ := 2 * M₀' + 2 * M₁' * L * (1 + K_log)
  refine ⟨C, by positivity, fun u hu ↦ ?_⟩
  have hloc : LocallyIntegrable (fun x ↦ φ x * u x) volume :=
    hu.locallyIntegrable.continuous_mul hcont
  set B : ℝ := (TauCeti.bmoSeminorm u volume).toReal
  set A : ℝ := ⨍ x in Set.Ioo a b, |u x|
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  have hA_nn : 0 ≤ A := setAverage_nonneg_of_nonneg fun _ ↦ abs_nonneg _
  have hbmo_le : TauCeti.bmoSeminorm (fun x ↦ φ x * u x) volume ≤
      ENNReal.ofReal (C * (B + A)) := by
    refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
    rcases le_or_gt r 0 with hr | hr
    · simp [Metric.ball_eq_empty.2 hr]
    by_cases hdisj : Disjoint (Metric.ball c r) (tsupport φ)
    · have hz : ∀ x ∈ Metric.ball c r, φ x * u x = 0 := fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (Set.disjoint_left.1 hdisj hx), zero_mul]
      have havg0 : ⨍ z in Metric.ball c r, φ z * u z = 0 := by
        rw [setAverage_eq, setIntegral_congr_fun measurableSet_ball hz, integral_zero, smul_zero]
      rw [havg0]
      have hae : (fun y ↦ ‖φ y * u y - 0‖ₑ) =ᵐ[volume.restrict (Metric.ball c r)] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy; simp [hz y hy]
      rw [laverage_congr hae]; simp
    have hint_φu : IntegrableOn (fun x ↦ φ x * u x) (Metric.ball c r) volume :=
      (hloc.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
    have hvol_ne_top : volume (Metric.ball c r) ≠ ∞ := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
    have hvol_pos : volume (Metric.ball c r) ≠ 0 := by
      rw [Real.volume_ball]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hint_uJ : IntegrableOn u (Set.Ioo a b) volume :=
      (hu.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
    by_cases hrL : r ≤ L
    · -- Case 1: `r ≤ L`, i.e., `|I| ≤ 2|J|`.
      obtain ⟨x₀, hx₀I, hx₀supp⟩ := Set.not_disjoint_iff.1 hdisj
      have hx₀Icc : x₀ ∈ Set.Icc a b := hsupp hx₀supp
      have hsub_star : Metric.ball c r ⊆ Metric.ball cJ (5 * L) := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hy hx₀I ⊢
        have hx₀cJ : |x₀ - cJ| ≤ L / 2 := by
          rw [abs_le]; dsimp [cJ, L]; constructor <;> linarith [hx₀Icc.1, hx₀Icc.2]
        have h1 : |y - cJ| ≤ |y - c| + |x₀ - c| + |x₀ - cJ| := by
          have ha := abs_add_le (y - c) (c - x₀)
          have hb := abs_add_le ((y - c) + (c - x₀)) (x₀ - cJ)
          rw [abs_sub_comm c x₀] at ha
          rw [show (y - c) + (c - x₀) + (x₀ - cJ) = y - cJ by ring] at hb
          linarith
        linarith
      have hJ_sub_star : Metric.ball cJ rJ ⊆ Metric.ball cJ (5 * L) :=
        Metric.ball_subset_ball (by dsimp [rJ]; linarith)
      set uI := ⨍ z in Metric.ball c r, u z
      set uJ := ⨍ z in Metric.ball cJ rJ, u z
      set uS := ⨍ z in Metric.ball cJ (5 * L), u z
      have hdrift_I : |uI - uS| ≤ 4 * (1 + Real.log (5 * L / r) / Real.log 2) * B :=
        abs_setAverage_ball_sub_setAverage_ball_le_log hu hsub_star hr
      have hdrift_J : |uJ - uS| ≤ 4 * (1 + Real.log 10 / Real.log 2) * B := by
        have h := abs_setAverage_ball_sub_setAverage_ball_le_log hu hJ_sub_star
          (by dsimp [rJ]; positivity)
        have hratio : 5 * L / rJ = 10 := by dsimp [rJ]; field_simp [hL_pos.ne']; ring
        rwa [hratio] at h
      have huJ_le : |uJ| ≤ A := by
        have hen : ‖uJ‖ₑ ≤ ENNReal.ofReal A := by
          have h1 := TauCeti.enorm_setAverage_le_setLAverage volume u (Set.Ioo a b)
          rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint_uJ] at h1
          simpa [uJ, hJ_eq, A, Real.norm_eq_abs] using h1
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
        rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_ofReal hA_nn] at h2
      have hrlog : r * Real.log (5 * L / r) ≤ 5 * L := by
        have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 5 * L / r)
        calc r * Real.log (5 * L / r) ≤ r * (5 * L / r) :=
              mul_le_mul_of_nonneg_left (by linarith) hr.le
          _ = 5 * L := mul_div_cancel₀ _ hr.ne'
      have hruI : r * |uI| ≤ L * A + L * K_log * B := by
        have huI_tri : |uI| ≤ |uJ| + |uI - uS| + |uJ - uS| := by
          have ha := abs_sub (uJ + (uI - uS)) (uJ - uS)
          have hb := abs_add_le uJ (uI - uS)
          rw [show uJ + (uI - uS) - (uJ - uS) = uI by ring] at ha
          linarith
        have h2 : r + r * Real.log (5 * L / r) / Real.log 2 ≤ L * (1 + 5 / Real.log 2) := by
          have hdiv : r * Real.log (5 * L / r) / Real.log 2 ≤ 5 * L / Real.log 2 :=
            div_le_div_of_nonneg_right hrlog hlog2.le
          have : L * (1 + 5 / Real.log 2) = L + 5 * L / Real.log 2 := by ring
          linarith
        have hrI : r * |uI - uS| ≤ L * (4 * (1 + 5 / Real.log 2)) * B := by
          calc r * |uI - uS|
              ≤ r * (4 * (1 + Real.log (5 * L / r) / Real.log 2) * B) :=
                mul_le_mul_of_nonneg_left hdrift_I hr.le
            _ = 4 * (r + r * Real.log (5 * L / r) / Real.log 2) * B := by ring
            _ ≤ 4 * (L * (1 + 5 / Real.log 2)) * B := by gcongr
            _ = L * (4 * (1 + 5 / Real.log 2)) * B := by ring
        have hrJ : r * |uJ - uS| ≤ L * (4 * (1 + Real.log 10 / Real.log 2)) * B := by
          calc r * |uJ - uS| ≤ L * |uJ - uS| := mul_le_mul_of_nonneg_right hrL (abs_nonneg _)
            _ ≤ L * (4 * (1 + Real.log 10 / Real.log 2) * B) :=
                mul_le_mul_of_nonneg_left hdrift_J hL_pos.le
            _ = L * (4 * (1 + Real.log 10 / Real.log 2)) * B := by ring
        have hrA : r * |uJ| ≤ L * A :=
          (mul_le_mul_of_nonneg_right hrL (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_left huJ_le hL_pos.le)
        calc r * |uI| ≤ r * (|uJ| + |uI - uS| + |uJ - uS|) :=
              mul_le_mul_of_nonneg_left huI_tri hr.le
          _ = r * |uJ| + r * |uI - uS| + r * |uJ - uS| := by ring
          _ ≤ L * A + L * (4 * (1 + 5 / Real.log 2)) * B +
                L * (4 * (1 + Real.log 10 / Real.log 2)) * B := by linarith
          _ = L * A + L * K_log * B := by dsimp [K_log]; ring
      refine (TauCeti.setLAverage_enorm_sub_setAverage_le hint_φu (φ c * uI)).trans ?_
      have hpt : ∀ y ∈ Metric.ball c r,
          ‖φ y * u y - φ c * uI‖ₑ ≤
            ENNReal.ofReal M₀' * ‖u y - uI‖ₑ + ENNReal.ofReal (M₁' * r * |uI|) := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have hreal : |φ y * u y - φ c * uI| ≤ M₀' * |u y - uI| + M₁' * r * |uI| := by
          rw [show φ y * u y - φ c * uI = φ y * (u y - uI) + (φ y - φ c) * uI by ring]
          calc |φ y * (u y - uI) + (φ y - φ c) * uI|
              ≤ |φ y| * |u y - uI| + |φ y - φ c| * |uI| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ M₀' * |u y - uI| + M₁' * r * |uI| :=
                add_le_add (mul_le_mul_of_nonneg_right (hφ_bound y) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right ((hφ_lip y c).trans
                    (mul_le_mul_of_nonneg_left hy.le hM₁_nn)) (abs_nonneg _))
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          ← ENNReal.ofReal_mul hM₀_nn, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hreal
      have havg_le : ⨍⁻ y in Metric.ball c r, ‖φ y * u y - φ c * uI‖ₑ ∂volume ≤
          ENNReal.ofReal M₀' * TauCeti.bmoSeminorm u volume + ENNReal.ofReal (M₁' * r * |uI|) := by
        calc ⨍⁻ y in Metric.ball c r, ‖φ y * u y - φ c * uI‖ₑ ∂volume
            ≤ ⨍⁻ y in Metric.ball c r,
                (ENNReal.ofReal M₀' * ‖u y - uI‖ₑ + ENNReal.ofReal (M₁' * r * |uI|)) ∂volume :=
              laverage_mono_ae ((ae_restrict_mem measurableSet_ball).mono hpt)
          _ = ENNReal.ofReal M₀' * (⨍⁻ y in Metric.ball c r, ‖u y - uI‖ₑ ∂volume) +
                ENNReal.ofReal (M₁' * r * |uI|) := by
              rw [setLAverage_eq, lintegral_add_right _ measurable_const,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
                ENNReal.add_div, ENNReal.mul_div_cancel_right hvol_pos hvol_ne_top,
                setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
              ring
          _ ≤ ENNReal.ofReal M₀' * TauCeti.bmoSeminorm u volume +
                ENNReal.ofReal (M₁' * r * |uI|) := by
              gcongr
              exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm u volume c r
      calc 2 * ⨍⁻ y in Metric.ball c r, ‖φ y * u y - φ c * uI‖ₑ ∂volume
          ≤ 2 * (ENNReal.ofReal M₀' * TauCeti.bmoSeminorm u volume +
              ENNReal.ofReal (M₁' * r * |uI|)) := mul_le_mul_right havg_le 2
        _ = ENNReal.ofReal (2 * M₀' * B + 2 * M₁' * (r * |uI|)) := by
            rw [← ENNReal.ofReal_toReal hu.bmoSeminorm_ne_top, ← ENNReal.ofReal_mul hM₀_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul zero_le_two]
            congr 1; ring
        _ ≤ ENNReal.ofReal (C * (B + A)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : 2 * M₁' * (r * |uI|) ≤ 2 * M₁' * (L * A + L * K_log * B) :=
              mul_le_mul_of_nonneg_left hruI (by positivity)
            have h2 : 0 ≤ 2 * M₀' * A + 2 * M₁' * L * B + 2 * M₁' * L * K_log * A := by positivity
            have h3 : C * (B + A) = 2 * M₀' * B + 2 * M₁' * (L * A + L * K_log * B) +
                (2 * M₀' * A + 2 * M₁' * L * B + 2 * M₁' * L * K_log * A) := by dsimp [C]; ring
            linarith
    · -- Case 2: `r > L`, i.e., `|I| > 2|J|`.
      push Not at hrL
      refine (TauCeti.setLAverage_enorm_sub_setAverage_le hint_φu 0).trans ?_
      simp only [sub_zero]
      have hlint : ∫⁻ y in Metric.ball c r, ‖φ y * u y‖ₑ ∂volume ≤
          ENNReal.ofReal M₀' * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume := by
        calc ∫⁻ y in Metric.ball c r, ‖φ y * u y‖ₑ ∂volume
            ≤ ∫⁻ y, ‖φ y * u y‖ₑ ∂volume := setLIntegral_le_lintegral _ _
          _ = ∫⁻ y in Set.Icc a b, ‖φ y * u y‖ₑ ∂volume := by
              rw [← lintegral_indicator measurableSet_Icc]
              congr 1; ext y
              by_cases hy : y ∈ Set.Icc a b <;> simp [hy, hφ_zero]
          _ = ∫⁻ y in Set.Ioo a b, ‖φ y * u y‖ₑ ∂volume :=
              setLIntegral_congr Ioo_ae_eq_Icc.symm
          _ ≤ ∫⁻ y in Set.Ioo a b, ENNReal.ofReal M₀' * ‖u y‖ₑ ∂volume :=
              setLIntegral_mono' measurableSet_Ioo fun y _ ↦ by
                rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
                  ← ENNReal.ofReal_mul hM₀_nn, abs_mul]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (hφ_bound y) (abs_nonneg _))
          _ = ENNReal.ofReal M₀' * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hvol_le : 2 * volume (Set.Ioo a b) ≤ volume (Metric.ball c r) := by
        rw [Real.volume_Ioo, Real.volume_ball, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul zero_le_two]
        exact ENNReal.ofReal_le_ofReal (by dsimp [L] at hrL; linarith)
      have havg_J : ⨍⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume = ENNReal.ofReal A := by
        rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint_uJ]
        simp [A, Real.norm_eq_abs]
      calc 2 * ⨍⁻ y in Metric.ball c r, ‖φ y * u y‖ₑ ∂volume
          = 2 * ((∫⁻ y in Metric.ball c r, ‖φ y * u y‖ₑ ∂volume) / volume (Metric.ball c r)) := by
            rw [setLAverage_eq]
        _ ≤ 2 * ((ENNReal.ofReal M₀' * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume) /
              (2 * volume (Set.Ioo a b))) := by gcongr
        _ = ENNReal.ofReal M₀' * ⨍⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume := by
            rw [setLAverage_eq, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
              ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
            calc 2 * ((2⁻¹ * (volume (Set.Ioo a b))⁻¹) *
                    (ENNReal.ofReal M₀' * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume))
                = (2 * 2⁻¹) * (ENNReal.ofReal M₀' *
                    ((volume (Set.Ioo a b))⁻¹ * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume)) := by ring
              _ = ENNReal.ofReal M₀' *
                    ((volume (Set.Ioo a b))⁻¹ * ∫⁻ y in Set.Ioo a b, ‖u y‖ₑ ∂volume) := by
                  rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        _ = ENNReal.ofReal (M₀' * A) := by rw [havg_J, ← ENNReal.ofReal_mul hM₀_nn]
        _ ≤ ENNReal.ofReal (C * (B + A)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrem : 0 ≤ M₀' * A + 2 * M₀' * B + 2 * M₁' * L * (1 + K_log) * (B + A) := by
              positivity
            have hCeq : C * (B + A) = M₀' * A +
                (M₀' * A + 2 * M₀' * B + 2 * M₁' * L * (1 + K_log) * (B + A)) := by
              dsimp [C]; ring
            linarith
  exact ⟨TauCeti.memBMO_iff.2 ⟨hloc, hbmo_le.trans_lt ENNReal.ofReal_lt_top⟩, hbmo_le⟩

end BMOMultiplier

/-! ### 3. Positive and Negative Nontrivial Witnesses -/

section Witnesses

/-- Positive witness for `exists_bmoSeminorm_mul_le_of_contDiff`: there exists a nontrivial `C¹`
cutoff `φ` supported in `[-1, 1]` with `φ 0 = 1` that acts as a bounded multiplier on `BMO(ℝ)`. -/
theorem exists_nontrivial_bmo_multiplier :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ tsupport φ ⊆ Set.Icc (-1) 1 ∧ φ 0 = 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ → ℝ, TauCeti.MemBMO u volume →
        TauCeti.MemBMO (fun x ↦ φ x * u x) volume ∧
        TauCeti.bmoSeminorm (fun x ↦ φ x * u x) volume ≤
          ENNReal.ofReal (C * ((TauCeti.bmoSeminorm u volume).toReal +
            ⨍ x in Set.Ioo (-1) 1, |u x|)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hsupp : tsupport (b : ℝ → ℝ) ⊆ Set.Icc (-1) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]; norm_num
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  exact ⟨b, b.contDiff, hsupp, h0,
    exists_bmoSeminorm_mul_le_of_contDiff (by norm_num : (-1 : ℝ) < 1) b.contDiff hsupp⟩

/-- Negative witness on `ℝ`: the identity function `id : ℝ → ℝ` does not belong to `BMO(ℝ)`. -/
theorem not_memBMO_id : ¬ TauCeti.MemBMO (id : ℝ → ℝ) volume := by
  intro h
  obtain ⟨r, hr0, hrgt⟩ :
      ∃ r : ℝ, 0 < r ∧ (TauCeti.bmoSeminorm (id : ℝ → ℝ) volume).toReal < r / 2 :=
    ⟨2 * (TauCeti.bmoSeminorm (id : ℝ → ℝ) volume).toReal + 2,
      by linarith [ENNReal.toReal_nonneg (a := TauCeti.bmoSeminorm (id : ℝ → ℝ) volume)],
      by linarith⟩
  have hle := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm (id : ℝ → ℝ) volume 0 r
  have hball : Metric.ball (0 : ℝ) r = Set.Ioo (-r) r := by rw [Real.ball_eq_Ioo]; simp
  have hint_id : IntegrableOn (id : ℝ → ℝ) (Set.Ioo (-r) r) volume :=
    continuous_id.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have havg0 : ⨍ z in Set.Ioo (-r) r, (id : ℝ → ℝ) z = 0 := by
    rw [setAverage_eq, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
    simp [integral_id]
  have habs_int : ∫ y in Set.Ioo (-r) r, |y| = r ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_abs.intervalIntegrable (-r) 0) (continuous_abs.intervalIntegrable 0 r)]
    have hneg : ∫ y in (-r)..0, |y| = r ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun y : ℝ ↦ |y|) (fun y ↦ -y) (Set.uIcc (-r) 0) := fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith : -r ≤ 0)] at hy; exact abs_of_nonpos hy.2
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_id]
      ring
    have hpos : ∫ y in (0 : ℝ)..r, |y| = r ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun y : ℝ ↦ |y|) (fun y ↦ y) (Set.uIcc 0 r) := fun y hy ↦ by
        rw [Set.uIcc_of_le hr0.le] at hy; exact abs_of_nonneg hy.1
      rw [intervalIntegral.integral_congr hcongr, integral_id]
      ring
    linarith
  have hvr : (volume (Set.Ioo (-r) r)).toReal = 2 * r := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have hosc : ⨍⁻ y in Metric.ball (0 : ℝ) r,
      ‖(id : ℝ → ℝ) y - ⨍ z in Metric.ball (0 : ℝ) r, (id : ℝ → ℝ) z ∂volume‖ₑ ∂volume =
      ENNReal.ofReal (r / 2) := by
    rw [hball, havg0]
    have hint_sub : IntegrableOn (fun y ↦ (id : ℝ → ℝ) y - 0) (Set.Ioo (-r) r) volume := by
      simpa only [sub_zero] using hint_id
    rw [TauCeti.setLAverage_enorm_eq_ofReal_setAverage_norm hint_sub]
    congr 1
    simp only [sub_zero, id_eq, Real.norm_eq_abs, setAverage_eq, smul_eq_mul, measureReal_def,
      hvr, habs_int]
    field_simp [hr0.ne']
  rw [hosc] at hle
  have hreal := ENNReal.toReal_mono h.bmoSeminorm_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- Sharpness witness for `exists_bmoSeminorm_mul_le_of_contDiff`: dropping compact support fails,
as the `C¹` function `φ = id` maps the constant `1 ∈ BMO(ℝ)` outside `BMO(ℝ)`. -/
theorem exists_contDiff_mul_not_memBMO :
    ∃ (φ u : ℝ → ℝ), ContDiff ℝ 1 φ ∧ TauCeti.MemBMO u volume ∧
      ¬ TauCeti.MemBMO (fun x ↦ φ x * u x) volume :=
  ⟨id, fun _ ↦ 1, contDiff_id, TauCeti.memBMO_const 1, by
    simpa only [mul_one, show (fun x : ℝ ↦ id x) = id from rfl] using not_memBMO_id⟩

end Witnesses

end MeasureTheory
