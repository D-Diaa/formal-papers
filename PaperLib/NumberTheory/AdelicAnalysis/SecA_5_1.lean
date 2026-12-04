module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_1.LebesgueDiff
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_1.VitaliOneDim
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_1.ZygmundLocal
public import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# One-Dimensional Hardy–Littlewood Maximal Theorem and Lebesgue Differentiation

This module assembles the one-dimensional Hardy–Littlewood maximal theory and Lebesgue
differentiation theorem on `ℝ` with respect to Lebesgue measure `volume`, unifying the sharp
Vitali maximal estimates (`VitaliOneDim`), Zygmund's `L log⁺ L` local integrability estimates
(`ZygmundLocal`), and symmetric interval differentiation (`LebesgueDiff`).

## Mathematical summary

For a measurable function `f : ℝ → F` (in particular `F = ℂ` or `F = ℝ`), the centred
Hardy–Littlewood maximal function `TauCeti.maximalFunction volume f` coincides for locally
integrable `f` with the supremum over `r > 0` of the symmetric interval averages
`(2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y‖`. We establish:

1. **Sharp Zygmund `L log⁺ L` local integrability (constant `3` on `ℝ`)**:
   * For every `0 < δ < 1` and every `S : Set ℝ`,
     `∫⁻ x in S, M f x ≤ δ⁻¹ * volume S + (3 / (1 - δ)) * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖`,
     specialized also to `S = Set.Icc (-r) r` (`volume S = 2 * r`).
   * For `f` with `∫⁻ x, ‖f x‖ * log⁺ ‖f x‖ < ∞` (or globally `L¹` and locally `L log⁺ L`),
     `M f` is measurable, locally integrable, and finite almost everywhere.
   * For purely locally integrable `f` with `‖f‖ * log⁺ ‖f‖` locally integrable, the
     radius-truncated maximal function `localMaximalFunction volume R₀ f` is measurable, locally
     integrable, and finite almost everywhere for every `R₀ > 0`; conversely, `y ↦ Real.exp |y|`
     satisfies both local integrability conditions yet has un-truncated maximal function
     identically `∞` (`maximalFunction_exp_abs_eq_top`).
2. **Sharp weak-type `(1, 1)` maximal inequality on `ℝ` (constant `3`)**:
   * For every `f : ℝ → F` and `α > 0`,
     `volume {x | ofReal α < M f x} ≤ (3 / α) * ∫⁻ x, ‖f x‖ₑ`
     (and `volume.real {x | ofReal α < M f x} ≤ (3 / α) * ∫ x, ‖f x‖` for `Integrable f volume`).
3. **Sharp strong-type `(p, p)` maximal inequality on `ℝ` (`1 < p < ∞`)**:
   * `∫⁻ x, (M f x) ^ p ≤ (2 ^ p * 3 * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p`,
     together with the `2 ^ p * 3 ^ p * p / (p - 1)` bound, the `eLpNorm` bound, and `MemLp`
     preservation (`MemLp.maximalFunction_toReal_real`).
4. **One-dimensional Lebesgue differentiation theorem**:
   * Elementary continuous case (`Continuous.tendsto_symmIntervalAvg`),
   * Oscillation control `symmIntervalOsc g x ≤ 2 * M g x` and sharp weak-type `(1, 1)` bound
     `volume {x | ofReal α < symmIntervalOsc g x} ≤ (6 / α) * ∫⁻ x, ‖g x‖ₑ`,
   * `L¹`-convergence `∫ x, ‖symmIntervalAvg f r x - f x‖ → 0` as `r → 0⁺`,
   * Almost-everywhere differentiation `symmIntervalAvg f r x → f x` as `r → 0⁺` for locally
     integrable `f : ℝ → E` into any real Banach space `E` (including `ℝ` and `ℂ`).

## Main declarations

* `MeasureTheory.setLIntegral_maximalFunction_real_le_posLog`,
  `MeasureTheory.setLIntegral_Icc_maximalFunction_real_le_posLog`: sharp 1D Zygmund `L log⁺ L`
  inequalities on `ℝ` with constant `3`.
* `MeasureTheory.ae_maximalFunction_real_lt_top_of_locallyIntegrable_mul_posLog`: a.e. finiteness
  and measurability of `M f` on `ℝ` for globally `L¹` and locally `L log⁺ L` functions.
* `MeasureTheory.volume_lt_symmIntervalOsc_le_six_div`: sharp `6 / α` weak-type bound on the
  oscillation `symmIntervalOsc`.
* `MeasureTheory.MemLp.maximalFunction_toReal_real`: `Lᵖ(ℝ)` boundedness of
  `x ↦ (TauCeti.maximalFunction volume f x).toReal` for `1 < p < ∞` with explicit constant
  `(2 ^ p * 3 * p / (p - 1)) ^ (1 / p)`.
* `MeasureTheory.hardyLittlewoodMaximal_real_complex`: unified statement of the 1D
  Hardy–Littlewood maximal theorem for `f : ℝ → ℂ` (Zygmund local integrability and a.e.
  finiteness, sharp weak-type `(1, 1)` with constant `3`, and sharp strong-type `(p, p)` for
  `1 < p`).
* `MeasureTheory.lebesgueDifferentiation_real_complex`: 1D Lebesgue differentiation theorem for
  locally integrable `f : ℝ → ℂ`.
* `MeasureTheory.maximalFunction_indicator_unitInterval_at_zero`,
  `MeasureTheory.symmIntervalAvg_indicator_unitInterval_at_half`: explicit evaluations on the
  indicator of `[0, 1]`.
-/

public section

namespace MeasureTheory

open Filter Metric Set TauCeti
open scoped ENNReal Topology

section SharpZygmundOneDim

variable {F : Type*} [SeminormedAddCommGroup F]

/-- **Sharp one-dimensional Zygmund `L log⁺ L` inequality** on `ℝ` with Vitali constant `3`:
for every `0 < δ < 1`, every `S : Set ℝ`, and every `f : ℝ → F` with a.e. measurable norm,

`∫⁻ x in S, M f x ≤ δ⁻¹ * volume S + (3 / (1 - δ)) * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖`. -/
theorem setLIntegral_maximalFunction_real_le_posLog {f : ℝ → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (S : Set ℝ) :
    ∫⁻ x in S, maximalFunction volume f x ∂volume ≤
      ENNReal.ofReal δ⁻¹ * volume S +
        ENNReal.ofReal (3 / (1 - δ)) *
          ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂volume := by
  have h := setLIntegral_maximalFunction_le_posLog_of_weakType (μ := volume) hf
    (measurable_maximalFunction volume f).aemeasurable
    (C₀ := 3)
    (fun g _ s ↦ by simpa only [eNorm_eq_self] using mul_volume_lt_maximalFunction_le_three g s)
    hδ₀ hδ₁ S
  have hconst : ENNReal.ofReal (1 - δ)⁻¹ * (3 : ℝ≥0∞) = ENNReal.ofReal (3 / (1 - δ)) := by
    rw [mul_comm, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv]
  rwa [hconst] at h

/-- **Sharp one-dimensional Zygmund `L log⁺ L` inequality on symmetric intervals `[-r, r]`**:
for `r : ℝ` and `0 < δ < 1`,

`∫⁻ x in [-r, r], M f x ≤ (2 * r / δ) + (3 / (1 - δ)) * ∫⁻ x, ‖f x‖ * log⁺ ‖f x‖`. -/
theorem setLIntegral_Icc_maximalFunction_real_le_posLog {f : ℝ → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) {r δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∫⁻ x in Set.Icc (-r) r, maximalFunction volume f x ∂volume ≤
      ENNReal.ofReal (2 * r / δ) +
        ENNReal.ofReal (3 / (1 - δ)) *
          ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂volume := by
  have h := setLIntegral_maximalFunction_real_le_posLog hf hδ₀ hδ₁ (Set.Icc (-r) r)
  have hvol : ENNReal.ofReal δ⁻¹ * volume (Set.Icc (-r) r) = ENNReal.ofReal (2 * r / δ) := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ₀.le)]
    congr 1
    ring
  rwa [hvol] at h

/-- On `ℝ`, if `f` is globally in `L¹` and `‖f‖ * log⁺ ‖f‖` is locally integrable, then
`maximalFunction volume f` is Borel measurable, locally integrable (in `toReal`), and finite
almost everywhere. -/
theorem ae_maximalFunction_real_lt_top_of_locallyIntegrable_mul_posLog {f : ℝ → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume) (hf1 : ∫⁻ x, ‖f x‖ₑ ∂volume < ∞)
    (hlog : LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) volume) :
    Measurable (maximalFunction volume f) ∧
      LocallyIntegrable (fun x ↦ (maximalFunction volume f x).toReal) volume ∧
      ∀ᵐ x ∂volume, maximalFunction volume f x < ∞ :=
  ⟨measurable_maximalFunction volume f,
    locallyIntegrable_maximalFunction_toReal_of_locallyIntegrable_mul_posLog volume hf hf1 hlog,
    ae_maximalFunction_lt_top volume f hf1.ne⟩

end SharpZygmundOneDim

section SharpOscillationAndLp

/-- **Sharp weak-type `(1, 1)` bound on the symmetric interval oscillation** with constant `6`:
for any `g : ℝ → E` and `α > 0`,
`volume {x | ENNReal.ofReal α < symmIntervalOsc g x} ≤ (6 / α) * ∫⁻ x, ‖g x‖ₑ`. -/
theorem volume_lt_symmIntervalOsc_le_six_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {α : ℝ} (hα : 0 < α) :
    volume {x : ℝ | ENNReal.ofReal α < symmIntervalOsc g x} ≤
      ENNReal.ofReal (6 / α) * ∫⁻ x, ‖g x‖ₑ ∂volume := by
  have hsub : {x : ℝ | ENNReal.ofReal α < symmIntervalOsc g x} ⊆
      {x : ℝ | ENNReal.ofReal (α / 2) < maximalFunction volume g x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h2 : ENNReal.ofReal α = 2 * ENNReal.ofReal (α / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    have hlt := hx.trans_le (symmIntervalOsc_le_two_mul_maximalFunction g x)
    rw [h2] at hlt
    by_contra! hle
    exact hlt.not_ge (mul_le_mul_right hle 2)
  have hhalf : ENNReal.ofReal (α / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hα)).ne'
  calc volume {x : ℝ | ENNReal.ofReal α < symmIntervalOsc g x}
      ≤ volume {x : ℝ | ENNReal.ofReal (α / 2) < maximalFunction volume g x} := measure_mono hsub
    _ ≤ 3 * (∫⁻ x, ‖g x‖ₑ ∂volume) / ENNReal.ofReal (α / 2) :=
        volume_lt_maximalFunction_le_three_div g hhalf
    _ = ENNReal.ofReal (6 / α) * ∫⁻ x, ‖g x‖ₑ ∂volume := by
        rw [div_eq_mul_inv, mul_right_comm, ← ENNReal.ofReal_inv_of_pos (half_pos hα),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 2; field_simp [hα.ne']; ring

/-- **Strong-type `(p, p)` membership and norm bound for `(M f).toReal` on `ℝ`**: for
`1 < p < ∞`, if `f ∈ Lᵖ(ℝ)` then `x ↦ (maximalFunction volume f x).toReal` belongs to `Lᵖ(ℝ)`
with `eLpNorm` bounded by `(2 ^ p * 3 * p / (p - 1)) ^ (1 / p) * eLpNorm f p volume`. -/
theorem MemLp.maximalFunction_toReal_real {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    {p : ℝ≥0∞} (hf : MemLp f p volume) (hp : 1 < p) (hp_top : p ≠ ∞) :
    MemLp (fun x ↦ (maximalFunction volume f x).toReal) p volume ∧
      eLpNorm (fun x ↦ (maximalFunction volume f x).toReal) p volume ≤
        ENNReal.ofReal ((2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1)) ^ (1 / p.toReal)) *
          eLpNorm f p volume := by
  have hmeas : Measurable (fun x ↦ (maximalFunction volume f x).toReal) :=
    (measurable_maximalFunction volume f).ennreal_toReal
  have hle_M : eLpNorm (fun x ↦ (maximalFunction volume f x).toReal) p volume ≤
      eLpNorm (maximalFunction volume f) p volume :=
    eLpNorm_mono_eNorm (f := fun x ↦ (maximalFunction volume f x).toReal)
      (g := maximalFunction volume f) hmeas.aestronglyMeasurable fun x ↦ by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self]
      exact ENNReal.ofReal_toReal_le
  have hbound : eLpNorm (fun x ↦ (maximalFunction volume f x).toReal) p volume ≤
      ENNReal.ofReal ((2 ^ p.toReal * 3 * p.toReal / (p.toReal - 1)) ^ (1 / p.toReal)) *
        eLpNorm f p volume :=
    hle_M.trans (eLpNorm_maximalFunction_real_le hf.aestronglyMeasurable.eNorm hp hp_top)
  have hlt : eLpNorm (fun x ↦ (maximalFunction volume f x).toReal) p volume < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨hlt, hbound⟩

end SharpOscillationAndLp

section ComplexSpecializations

/-- **One-dimensional Hardy–Littlewood Maximal Theorem for complex-valued functions on `ℝ`**:
for any measurable `f : ℝ → ℂ`:
1. (Zygmund `L log⁺ L`) `M f` is measurable; if `∫⁻ ‖f‖ₑ < ∞` and `‖f‖ * log⁺ ‖f‖` is locally
   integrable, then `(M f).toReal` is locally integrable and `M f < ∞` a.e.; for any `0 < δ < 1`
   and `r : ℝ`, `∫⁻ x in [-r, r], M f x ≤ 2r/δ + (3/(1-δ)) ∫⁻ ‖f‖ * log⁺ ‖f‖`.
2. (Weak-type `(1, 1)`) For `Integrable f volume` and `α > 0`,
   `volume.real {x | ofReal α < M f x} ≤ (3 / α) * ∫ x, ‖f x‖`.
3. (Strong-type `(p, p)`) For `1 < p`,
   `∫⁻ x, (M f x) ^ p ≤ (2 ^ p * 3 * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p`
   (and hence also `≤ (2 ^ p * 3 ^ p * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p`). -/
theorem hardyLittlewoodMaximal_real_complex {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (maximalFunction volume f) ∧
      (∀ {r δ : ℝ}, 0 < δ → δ < 1 →
        ∫⁻ x in Set.Icc (-r) r, maximalFunction volume f x ∂volume ≤
          ENNReal.ofReal (2 * r / δ) +
            ENNReal.ofReal (3 / (1 - δ)) *
              ∫⁻ x, ENNReal.ofReal (‖f x‖ * Real.posLog ‖f x‖) ∂volume) ∧
      (∫⁻ x, ‖f x‖ₑ ∂volume < ∞ →
        LocallyIntegrable (fun x ↦ ‖f x‖ * Real.posLog ‖f x‖) volume →
        LocallyIntegrable (fun x ↦ (maximalFunction volume f x).toReal) volume ∧
          ∀ᵐ x ∂volume, maximalFunction volume f x < ∞) ∧
      (Integrable f volume → ∀ {α : ℝ}, 0 < α →
        volume.real {x : ℝ | ENNReal.ofReal α < maximalFunction volume f x} ≤
          3 / α * ∫ x, ‖f x‖) ∧
      (∀ {p : ℝ}, 1 < p →
        ∫⁻ x, maximalFunction volume f x ^ p ∂volume ≤
          ENNReal.ofReal (2 ^ p * 3 * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂volume ∧
        ∫⁻ x, maximalFunction volume f x ^ p ∂volume ≤
          ENNReal.ofReal (2 ^ p * 3 ^ p * p / (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂volume) :=
  ⟨measurable_maximalFunction volume f,
    fun hδ₀ hδ₁ ↦ setLIntegral_Icc_maximalFunction_real_le_posLog hf.eNorm.aemeasurable hδ₀ hδ₁,
    fun hf1 hlog ↦
      ⟨locallyIntegrable_maximalFunction_toReal_of_locallyIntegrable_mul_posLog volume
          hf.eNorm.aemeasurable hf1 hlog,
        ae_maximalFunction_lt_top volume f hf1.ne⟩,
    fun hint {_} hα ↦ volume_real_ofReal_lt_maximalFunction_le_three_div hint hα,
    fun {_} hp ↦
      ⟨lintegral_rpow_maximalFunction_real_le hf.eNorm.aemeasurable hp,
        lintegral_rpow_maximalFunction_real_le_three_rpow hf.eNorm.aemeasurable hp⟩⟩

/-- **One-dimensional Lebesgue Differentiation Theorem for complex-valued functions on `ℝ`**:
if `f : ℝ → ℂ` is locally integrable with respect to Lebesgue measure, then for almost every
`x : ℝ`, `(2 * r)⁻¹ • ∫ y in (x - r)..(x + r), f y → f x` and
`(2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y - f x‖ → 0` as `r → 0⁺`. -/
theorem lebesgueDifferentiation_real_complex {f : ℝ → ℂ} (hf : LocallyIntegrable f volume) :
    (∀ᵐ x ∂volume, Tendsto (fun r ↦ symmIntervalAvg f r x) (𝓝[>] 0) (𝓝 (f x))) ∧
      (∀ᵐ x ∂volume,
        Tendsto (fun r ↦ (2 * r)⁻¹ * ∫ y in (x - r)..(x + r), ‖f y - f x‖) (𝓝[>] 0) (𝓝 0)) :=
  ⟨hf.ae_tendsto_symmIntervalAvg, hf.ae_tendsto_symmIntervalAvg_norm_sub⟩

end ComplexSpecializations

section IndicatorExamples

/-- The centred Hardy–Littlewood maximal function of the indicator of `[0, 1]` at the boundary
point `0` equals `1 / 2` (every interval `(-r, r)` with `0 < r ≤ 1` has half its measure inside
`[0, 1]`, and larger radii have smaller average). -/
theorem maximalFunction_indicator_unitInterval_at_zero :
    maximalFunction volume ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) 0 = 2⁻¹ := by
  let g : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))
  have havg : ∀ r : ℝ, 0 < r →
      ⨍⁻ y in Metric.ball (0 : ℝ) r, ‖g y‖ₑ ∂volume =
        ENNReal.ofReal (min r 1) / ENNReal.ofReal (2 * r) := fun r hr ↦ by
    have hnorm : (fun y ↦ ‖g y‖ₑ) = (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [g, hy]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Metric.ball (0 : ℝ) r = Set.Ico 0 (min r 1) ∪
        if 1 < r then ({1} : Set ℝ) else ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Icc, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt,
        mem_union, mem_Ico, lt_min_iff]
      split_ifs with h1
      · simp only [mem_singleton_iff]
        constructor
        · rintro ⟨⟨hy0, hy1⟩, _, hyr⟩
          rcases eq_or_lt_of_le hy1 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨hy0, hyr, hlt⟩
        · rintro (⟨hy0, hyr, hy1⟩ | rfl)
          · exact ⟨⟨hy0, hy1.le⟩, by linarith, hyr⟩
          · exact ⟨⟨zero_le_one, le_rfl⟩, by linarith, h1⟩
      · simp only [mem_empty_iff_false, or_false]
        push Not at h1
        exact ⟨fun ⟨⟨hy0, hy1⟩, _, hyr⟩ ↦ ⟨hy0, hyr, hyr.trans_le h1⟩,
          fun ⟨hy0, hyr, hy1⟩ ↦ ⟨⟨hy0, hy1.le⟩, by linarith, hyr⟩⟩
    have hnull : volume (if 1 < r then ({1} : Set ℝ) else ∅) = 0 := by
      split_ifs <;> simp
    have hmeas_inter : volume (Set.Icc (0 : ℝ) 1 ∩ Metric.ball (0 : ℝ) r) =
        ENNReal.ofReal (min r 1) := by
      rw [hinter]
      refine le_antisymm ?_ ?_
      · calc volume (Set.Ico 0 (min r 1) ∪ if 1 < r then ({1} : Set ℝ) else ∅)
            ≤ volume (Set.Ico 0 (min r 1)) + volume (if 1 < r then ({1} : Set ℝ) else ∅) :=
              measure_union_le _ _
          _ = ENNReal.ofReal (min r 1) := by rw [hnull, add_zero, Real.volume_Ico, sub_zero]
      · exact (by rw [Real.volume_Ico, sub_zero] : ENNReal.ofReal (min r 1) = _).trans_le
          (measure_mono subset_union_left)
    rw [setLAverage_eq, Real.volume_ball, hnorm, lintegral_indicator measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, setLIntegral_one, hmeas_inter]
  refine le_antisymm (maximalFunction_le fun r hr ↦ ?_) ?_
  · rw [havg r hr]
    refine (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (min_le_left r 1)) _).trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc (2 : ℝ≥0∞)⁻¹,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, mul_one]
  · calc (2 : ℝ≥0∞)⁻¹
        = ENNReal.ofReal (min (1 : ℝ) 1) / ENNReal.ofReal (2 * 1) := by
          rw [min_self, ENNReal.ofReal_one, mul_one, ENNReal.ofReal_ofNat, one_div]
      _ = ⨍⁻ y in Metric.ball (0 : ℝ) 1, ‖g y‖ₑ ∂volume := (havg 1 one_pos).symm
      _ ≤ maximalFunction volume g 0 := setLAverage_le_maximalFunction volume g 0 one_pos

/-- At the interior point `1 / 2` of `[0, 1]`, the symmetric interval average of the indicator of
`[0, 1]` equals `1` for every `r ∈ (0, 1 / 2)`. -/
theorem symmIntervalAvg_indicator_unitInterval_at_half {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 2⁻¹) :
    symmIntervalAvg ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) r (2⁻¹) = 1 := by
  have heq : EqOn ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ))) (fun _ ↦ (1 : ℂ))
      (Set.uIcc (2⁻¹ - r) (2⁻¹ + r)) := fun y hy ↦ by
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact indicator_of_mem hyIcc _
  rw [symmIntervalAvg_def, intervalIntegral.integral_congr heq, ← symmIntervalAvg_def,
    symmIntervalAvg_const hr₀.ne' (1 : ℂ) (2⁻¹)]

end IndicatorExamples

end MeasureTheory
