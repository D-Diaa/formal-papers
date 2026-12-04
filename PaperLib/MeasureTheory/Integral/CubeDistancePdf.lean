module

public import PaperLib.MeasureTheory.Integral.IntervalDifferencePdf
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.OrthantSpherical.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Piecewise Euclidean Distance Density on the Unit Cube

This module evaluates the unit-cube pairwise Euclidean distance cumulative distribution function
in closed polynomial form on `[0, 1]` via positive-orthant spherical coordinates and establishes
the exact three-regime piecewise analytic probability density function on `[0, √3]`, proved under
standard Lean axioms:

1. **Small-radius polynomial CDF evaluation**:
   * `MeasureTheory.unitCubeDistanceCdf_of_mem_unitInterval` and
     `MeasureTheory.integral_unitIntervalDiffPdf_ball`: for `0 ≤ r ≤ 1`,
     `unitCubeDistanceCdf r = (4 / 3) * π * r^3 - (3 / 2) * π * r^4 + (8 / 5) * r^5 - r^6 / 6`.
2. **Exact piecewise unit-cube distance PDF (`Robbins` cube line-picking density)**:
   * `MeasureTheory.unitCubePdfInner`, `MeasureTheory.unitCubePdfMid`,
     `MeasureTheory.unitCubePdfOuter`, and `MeasureTheory.unitCubeDistancePdf`: the three analytic
     regime formulas on `[0, 1]`, `(1, √2]`, and `(√2, √3]`, together with boundary evaluations at
     `r = 0, 1, √2, √3`, nonnegativity `MeasureTheory.unitCubePdfInner_nonneg` on `[0, 1]`,
     derivative agreement `MeasureTheory.hasDerivAt_unitCubeDistanceCdf` on `(0, 1)`, and unit
     total probability mass (`MeasureTheory.integral_unitCubeDistancePdf`,
     `MeasureTheory.integral_unitCubeDistancePdf_univ`).

## Main declarations

* `MeasureTheory.unitCubeDistanceCdf_of_mem_unitInterval`,
  `MeasureTheory.integral_unitIntervalDiffPdf_ball`
* `MeasureTheory.unitCubePdfInner`, `MeasureTheory.unitCubePdfInner_def`,
  `MeasureTheory.unitCubePdfInner_zero`, `MeasureTheory.unitCubePdfInner_one`,
  `MeasureTheory.unitCubePdfInner_nonneg`
* `MeasureTheory.unitCubePdfMid`, `MeasureTheory.unitCubePdfMid_def`,
  `MeasureTheory.unitCubePdfMid_one`, `MeasureTheory.unitCubePdfMid_sqrt_two`
* `MeasureTheory.unitCubePdfOuter`, `MeasureTheory.unitCubePdfOuter_def`,
  `MeasureTheory.unitCubePdfOuter_sqrt_three`
* `MeasureTheory.unitCubeDistancePdf`, `MeasureTheory.unitCubeDistancePdf_def`,
  `MeasureTheory.unitCubeDistancePdf_of_neg`, `MeasureTheory.unitCubeDistancePdf_of_le_one`,
  `MeasureTheory.unitCubeDistancePdf_of_le_sqrt_two`,
  `MeasureTheory.unitCubeDistancePdf_of_le_sqrt_three`,
  `MeasureTheory.unitCubeDistancePdf_of_gt_sqrt_three`,
  `MeasureTheory.measurable_unitCubeDistancePdf`,
  `MeasureTheory.hasDerivAt_unitCubeDistanceCdf`,
  `MeasureTheory.integral_unitCubeDistancePdf`,
  `MeasureTheory.integral_unitCubeDistancePdf_univ`
-/

public section

open scoped ENNReal Real Topology
open MeasureTheory Set

noncomputable section

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### 1. Small-Radius Polynomial Evaluation via Positive-Orthant Spherical Coordinates -/

private lemma restrict_preimage_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    {t : Set β} (ht : MeasurableSet t) :
    μ.restrict (e ⁻¹' t) = (ν.restrict t).map e.symm := by
  have hmap : (μ.restrict (e ⁻¹' t)).map e = ν.restrict t := by
    ext u hu
    rw [Measure.map_apply e.measurable hu, Measure.restrict_apply (e.measurable hu),
      Measure.restrict_apply hu, ← Set.preimage_inter,
      ← Measure.map_apply e.measurable (hu.inter ht), he.map_eq]
  rw [← hmap, Measure.map_map e.symm.measurable e.measurable]
  simp

private lemma integral_sep_orthant {r : ℝ} (hr : 0 ≤ r) (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2,
      f₀ p.1 * f₁ (p.2 0) * f₂ (p.2 1) =
    (∫ ρ in (0 : ℝ)..r, f₀ ρ) *
      (∫ θ₀ in (0 : ℝ)..(Real.pi / 2), f₁ θ₀) *
      (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), f₂ θ₁) := by
  have hpi : ∀ (g : ℝ → ℝ),
      ∫ θ in orthantAngleBox 2, g (θ 0) * f₂ (θ 1) =
      (∫ θ₀ in (0 : ℝ)..(Real.pi / 2), g θ₀) *
        (∫ θ₁ in (0 : ℝ)..(Real.pi / 2), f₂ θ₁) := by
    intro g
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
    have he2 : MeasurePreserving e2 volume volume := volume_preserving_piFinSuccAbove _ 0
    have hpre2 : e2 ⁻¹' (Set.Ioo (0 : ℝ) (Real.pi / 2) ×ˢ orthantAngleBox 1) =
        orthantAngleBox 2 := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_prod, mem_orthantAngleBox, e2,
        MeasurableEquiv.piFinSuccAbove_apply]
      exact ⟨fun ⟨h0, h1⟩ j ↦ Fin.cases h0 (fun k ↦ h1 k) j, fun h ↦ ⟨h 0, fun k ↦ h k.succ⟩⟩
    rw [← hpre2, restrict_preimage_equiv e2 he2
      (measurableSet_Ioo.prod (measurableSet_orthantAngleBox 1)),
      e2.symm.measurableEmbedding.integral_map]
    have hmap2 : (fun x : ℝ × (Fin 1 → ℝ) ↦ g ((e2.symm x) 0) * f₂ ((e2.symm x) 1)) =
        fun x : ℝ × (Fin 1 → ℝ) ↦ g x.1 * f₂ (x.2 0) := by ext ⟨a, u⟩; rfl
    rw [hmap2, Measure.volume_eq_prod, setIntegral_prod_mul g (fun u : Fin 1 → ℝ ↦ f₂ (u 0))]
    congr 1
    · rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    · let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
      have he1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
      have hpre1 : e1 ⁻¹' Set.Ioo (0 : ℝ) (Real.pi / 2) = orthantAngleBox 1 := by
        ext u
        simp only [Set.mem_preimage, mem_orthantAngleBox, e1, MeasurableEquiv.funUnique_apply]
        exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
      rw [← hpre1, restrict_preimage_equiv e1 he1 measurableSet_Ioo,
        e1.symm.measurableEmbedding.integral_map]
      have h1eq : (fun x : ℝ ↦ f₂ ((e1.symm x) 0)) = f₂ := by ext x; rfl
      rw [h1eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hassoc : (fun p : ℝ × (Fin 2 → ℝ) ↦ f₀ p.1 * f₁ (p.2 0) * f₂ (p.2 1)) =
      fun p : ℝ × (Fin 2 → ℝ) ↦ f₀ p.1 * (f₁ (p.2 0) * f₂ (p.2 1)) := by ext p; ring
  rw [hassoc, Measure.volume_eq_prod,
    setIntegral_prod_mul f₀ (fun θ : Fin 2 → ℝ ↦ f₁ (θ 0) * f₂ (θ 1)),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr, hpi f₁,
    mul_assoc]

private lemma integral_orthant_trig_term {r : ℝ} (hr : 0 ≤ r) (m : ℕ)
    {f₁ f₂ F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ θ, HasDerivAt F₁ (f₁ θ) θ) (hf₁ : Continuous f₁)
    (hF₂ : ∀ θ, HasDerivAt F₂ (f₂ θ) θ) (hf₂ : Continuous f₂) :
    ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2,
      p.1 ^ m * f₁ (p.2 0) * f₂ (p.2 1) =
    (r ^ (m + 1) / (m + 1)) * (F₁ (Real.pi / 2) - F₁ 0) * (F₂ (Real.pi / 2) - F₂ 0) := by
  have hpow : ∫ ρ in (0 : ℝ)..r, ρ ^ m = r ^ (m + 1) / (m + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t ^ (m + 1) / (m + 1))
      (fun t _ ↦ ((hasDerivAt_pow (m + 1) t).div_const (m + 1 : ℝ)).congr_deriv
        (by push_cast; field_simp))
      ((continuous_pow m).intervalIntegrable 0 r)]
    simp
  rw [integral_sep_orthant hr (fun ρ ↦ ρ ^ m) f₁ f₂, hpow,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF₁ θ) (hf₁.intervalIntegrable 0 _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hF₂ θ) (hf₂.intervalIntegrable 0 _)]

private lemma volume_coord_eq_zero (j : Fin 3) :
    volume {x : Fin 3 → ℝ | x j = 0} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ j
  have hpre : {x : Fin 3 → ℝ | x j = 0} = e ⁻¹' ({(0 : ℝ)} ×ˢ Set.univ) := by
    ext x; simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  have hnull : NullMeasurableSet ({(0 : ℝ)} ×ˢ (Set.univ : Set (Fin 2 → ℝ))) volume :=
    (measurableSet_singleton 0 |>.prod MeasurableSet.univ).nullMeasurableSet
  rw [hpre, he.measure_preimage hnull, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_singleton, zero_mul]

private lemma integrableOn_orthantBox_continuous (r : ℝ)
    (h : ℝ × (Fin 2 → ℝ) → ℝ) (hh : Continuous h) :
    IntegrableOn h (Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2) := by
  let K : Set (ℝ × (Fin 2 → ℝ)) :=
    Set.Icc 0 r ×ˢ Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc 0 (Real.pi / 2))
  have hK_compact : IsCompact K :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hsub : Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2 ⊆ K := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    refine ⟨⟨hρ.1.le, hρ.2.le⟩, fun i _ ↦ ⟨(hθ i).1.le, (hθ i).2.le⟩⟩
  exact (hh.continuousOn.integrableOn_compact hK_compact).mono_set hsub

/-- Exact closed-form evaluation of `unitCubeDistanceCdf r` for `0 ≤ r ≤ 1`:
`unitCubeDistanceCdf r = (4 / 3) * π * r^3 - (3 / 2) * π * r^4 + (8 / 5) * r^5 - (1 / 6) * r^6`. -/
theorem unitCubeDistanceCdf_of_mem_unitInterval {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitCubeDistanceCdf r =
      (4 / 3) * Real.pi * r ^ 3 - (3 / 2) * Real.pi * r ^ 4 +
        (8 / 5) * r ^ 5 - (1 / 6) * r ^ 6 := by
  rcases eq_or_lt_of_le hr0 with rfl | _hr_pos
  · have hsub : {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ 0} ⊆ {0} := by
      intro x hx; rw [Set.mem_ofPred_eq] at hx
      have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 0 := by
        by_contra hpos; push Not at hpos; linarith [Real.sqrt_pos.mpr hpos]
      have hx0 : x 0 = 0 := by nlinarith
      have hx1 : x 1 = 0 := by nlinarith
      have hx2 : x 2 = 0 := by nlinarith
      ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    have hzero : volume {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ 0} = 0 :=
      measure_mono_null hsub (measure_singleton 0)
    rw [unitCubeDistanceCdf_def, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure]; ring
  · set B : Set (Fin 3 → ℝ) := {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r}
    have hB_meas : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    let F : (Fin 3 → ℝ) → ℝ := fun x ↦
      unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) * unitIntervalDiffPdf (x 2)
    have hae_pos : B.indicator F =ᵐ[volume] (posOrthant 3).indicator (B.indicator F) := by
      have hnull : volume (⋃ j : Fin 3, {x : Fin 3 → ℝ | x j = 0}) = 0 :=
        measure_iUnion_null volume_coord_eq_zero
      change ∀ᵐ x ∂volume, B.indicator F x = (posOrthant 3).indicator (B.indicator F) x
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hx ⊢
      by_cases hpos : x ∈ posOrthant 3
      · exact False.elim (hx (by simp [hpos]))
      · rw [mem_posOrthant, not_forall] at hpos
        rcases hpos with ⟨j, hj⟩; push Not at hj
        rcases eq_or_lt_of_le hj with hj0 | hjlt
        · exact ⟨j, hj0⟩
        · have hj_zero : unitIntervalDiffPdf (x j) = 0 :=
            unitIntervalDiffPdf_of_not_mem fun ⟨h0, _⟩ ↦ hjlt.not_ge h0
          have hFx : F x = 0 := by
            fin_cases j
            · exact mul_eq_zero_of_left (mul_eq_zero_of_left hj_zero _) _
            · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ hj_zero) _
            · exact mul_eq_zero_of_right _ hj_zero
          have hind : B.indicator F x = 0 := by by_cases hxB : x ∈ B <;> simp [hxB, hFx]
          exact False.elim (hx (by by_cases hmem : x ∈ posOrthant 3 <;> simp [hmem, hind]))
    rw [unitCubeDistanceCdf_def, ← integral_indicator hB_meas, integral_congr_ae hae_pos,
      integral_indicator (measurableSet_posOrthant 3), integral_posOrthant_eq_orthantSpherical 2]
    let H : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦
      p.1 ^ 2 * Real.cos (p.2 0) * (2 - 2 * (p.1 * Real.sin (p.2 0))) *
        (2 - 2 * (p.1 * Real.cos (p.2 0) * Real.sin (p.2 1))) *
        (2 - 2 * (p.1 * Real.cos (p.2 0) * Real.cos (p.2 1)))
    have hdom_eq : ∫ p in orthantSphericalDomain 2,
        orthantSphericalJacobian 2 p.1 p.2 • B.indicator F (orthantSpherical 2 p.1 p.2) =
        ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, H p := by
      have hsub : Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2 ⊆ orthantSphericalDomain 2 :=
        Set.prod_mono (fun ρ hρ ↦ hρ.1) Subset.rfl
      rw [← integral_indicator (measurableSet_orthantSphericalDomain 2),
        ← integral_indicator (measurableSet_Ioo.prod (measurableSet_orthantAngleBox 2))]
      refine integral_congr_ae ?_
      have hnull_slice : volume ({r} ×ˢ orthantAngleBox 2) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      change ∀ᵐ p ∂volume,
        (orthantSphericalDomain 2).indicator
          (fun p ↦ orthantSphericalJacobian 2 p.1 p.2 •
            B.indicator F (orthantSpherical 2 p.1 p.2)) p =
        (Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2).indicator H p
      rw [ae_iff]
      refine measure_mono_null (fun p hp ↦ ?_) hnull_slice
      rcases p with ⟨ρ, θ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff] at hp ⊢
      by_cases hp_in : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2
      · have hp_dom : (ρ, θ) ∈ orthantSphericalDomain 2 := hsub hp_in
        have hρ0 : 0 < ρ := hp_in.1.1
        have hρr : ρ < r := hp_in.1.2
        have hθ : θ ∈ orthantAngleBox 2 := hp_in.2
        have hsum : (orthantSpherical 2 ρ θ 0) ^ 2 + (orthantSpherical 2 ρ θ 1) ^ 2 +
            (orthantSpherical 2 ρ θ 2) ^ 2 = ρ ^ 2 := by
          have hs := sum_sq_orthantSpherical 2 ρ θ; rwa [Fin.sum_univ_three] at hs
        have hxB : orthantSpherical 2 ρ θ ∈ B := by
          rw [Set.mem_ofPred_eq, hsum, Real.sqrt_sq hρ0.le]; exact hρr.le
        have hx_mem : ∀ j : Fin 3,
            0 ≤ orthantSpherical 2 ρ θ j ∧ orthantSpherical 2 ρ θ j ≤ 1 := fun j ↦ by
          have hj_pos : 0 < orthantSpherical 2 ρ θ j := orthantSpherical_pos hρ0 hθ j
          have hj_sq : (orthantSpherical 2 ρ θ j) ^ 2 ≤ ρ ^ 2 :=
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg (orthantSpherical 2 ρ θ i))
              (Finset.mem_univ j)).trans_eq (sum_sq_orthantSpherical 2 ρ θ)
          have hj_le : orthantSpherical 2 ρ θ j ≤ ρ :=
            (le_abs_self _).trans ((sq_le_sq.mp hj_sq).trans_eq (abs_of_pos hρ0))
          exact ⟨hj_pos.le, hj_le.trans (hρr.le.trans hr1)⟩
        have hval : orthantSphericalJacobian 2 ρ θ •
            B.indicator F (orthantSpherical 2 ρ θ) = H (ρ, θ) := by
          rw [Set.indicator_of_mem hxB]; dsimp only [F]
          rw [unitIntervalDiffPdf_of_mem (hx_mem 0), unitIntervalDiffPdf_of_mem (hx_mem 1),
            unitIntervalDiffPdf_of_mem (hx_mem 2), orthantSphericalJacobian_succ,
            orthantSphericalJacobian_succ, orthantSphericalJacobian_zero]
          change ρ * (ρ * Real.cos (θ 0) * 1) *
            ((2 - 2 * (ρ * Real.sin (θ 0))) * (2 - 2 * (ρ * Real.cos (θ 0) * Real.sin (θ 1))) *
              (2 - 2 * (ρ * Real.cos (θ 0) * Real.cos (θ 1)))) = H (ρ, θ)
          dsimp only [H]; ring
        exact False.elim
          (hp (by rw [Set.indicator_of_mem hp_in, Set.indicator_of_mem hp_dom, hval]))
      · by_cases hp_dom : (ρ, θ) ∈ orthantSphericalDomain 2
        · have hnot_lt : ¬ (ρ < r) := fun hlt ↦ hp_in ⟨⟨hp_dom.1, hlt⟩, hp_dom.2⟩
          rcases eq_or_lt_of_le (not_lt.mp hnot_lt) with rfl | hr_lt
          · exact ⟨rfl, hp_dom.2⟩
          · have hsum : (orthantSpherical 2 ρ θ 0) ^ 2 + (orthantSpherical 2 ρ θ 1) ^ 2 +
                (orthantSpherical 2 ρ θ 2) ^ 2 = ρ ^ 2 := by
              have hs := sum_sq_orthantSpherical 2 ρ θ; rwa [Fin.sum_univ_three] at hs
            have hxB : orthantSpherical 2 ρ θ ∉ B := by
              rw [Set.mem_ofPred_eq, hsum, Real.sqrt_sq hp_dom.1.le]; exact not_le_of_gt hr_lt
            exact False.elim (hp (by simp [hp_in, hp_dom, hxB]))
        · exact False.elim (hp (by simp [hp_in, hp_dom]))
    rw [hdom_eq]
    let t0 : ℝ × (Fin 2 → ℝ) → ℝ := fun p ↦ 8 * (p.1 ^ 2 * Real.cos (p.2 0) * 1)
    let t1 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 3 * (Real.sin (p.2 0) * Real.cos (p.2 0)) * 1)
    let t2 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 3 * (Real.cos (p.2 0) ^ 2) * Real.sin (p.2 1))
    let t3 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 3 * (Real.cos (p.2 0) ^ 2) * Real.cos (p.2 1))
    let t4 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 4 * (Real.sin (p.2 0) * Real.cos (p.2 0) ^ 2) * Real.sin (p.2 1))
    let t5 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 4 * (Real.sin (p.2 0) * Real.cos (p.2 0) ^ 2) * Real.cos (p.2 1))
    let t6 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 4 * (Real.cos (p.2 0) ^ 3) * (Real.sin (p.2 1) * Real.cos (p.2 1)))
    let t7 : ℝ × (Fin 2 → ℝ) → ℝ :=
      fun p ↦ 8 * (p.1 ^ 5 * (Real.sin (p.2 0) * Real.cos (p.2 0) ^ 3) *
        (Real.sin (p.2 1) * Real.cos (p.2 1)))
    have hH_eq : ∀ p, H p = t0 p - t1 p - t2 p - t3 p + t4 p + t5 p + t6 p - t7 p := fun p ↦ by
      simp only [H, t0, t1, t2, t3, t4, t5, t6, t7]; ring
    have sub_eq : ∀ (f g : ℝ × (Fin 2 → ℝ) → ℝ), Continuous f → Continuous g →
        ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, (f p - g p) =
          (∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, f p) -
            ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, g p :=
      fun _ _ hf hg ↦ integral_sub (integrableOn_orthantBox_continuous r _ hf)
        (integrableOn_orthantBox_continuous r _ hg)
    have add_eq : ∀ (f g : ℝ × (Fin 2 → ℝ) → ℝ), Continuous f → Continuous g →
        ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, (f p + g p) =
          (∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, f p) +
            ∫ p in Set.Ioo (0 : ℝ) r ×ˢ orthantAngleBox 2, g p :=
      fun _ _ hf hg ↦ integral_add (integrableOn_orthantBox_continuous r _ hf)
        (integrableOn_orthantBox_continuous r _ hg)
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_orthantAngleBox 2))
      (fun p _ ↦ hH_eq p),
      sub_eq _ t7 (by fun_prop) (by fun_prop), add_eq _ t6 (by fun_prop) (by fun_prop),
      add_eq _ t5 (by fun_prop) (by fun_prop), add_eq _ t4 (by fun_prop) (by fun_prop),
      sub_eq _ t3 (by fun_prop) (by fun_prop), sub_eq _ t2 (by fun_prop) (by fun_prop),
      sub_eq t0 t1 (by fun_prop) (by fun_prop)]
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, integral_const_mul]
    have d1 : ∀ θ, HasDerivAt (fun t : ℝ ↦ t) 1 θ := hasDerivAt_id'
    have d_sin : ∀ θ, HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin
    have d_negcos : ∀ θ, HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin θ) θ := by
      intro θ; convert (Real.hasDerivAt_cos θ).neg; ring
    have d_sincos : ∀ θ, HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2 / 2)
        (Real.sin θ * Real.cos θ) θ :=
      fun θ ↦ ((Real.hasDerivAt_sin θ).fun_pow 2).div_const 2 |>.congr_deriv (by ring)
    have d_cos2 : ∀ θ, HasDerivAt (fun t : ℝ ↦ (t + Real.sin t * Real.cos t) / 2)
        (Real.cos θ ^ 2) θ :=
      fun θ ↦ ((hasDerivAt_id' θ).add ((Real.hasDerivAt_sin θ).mul
        (Real.hasDerivAt_cos θ))).div_const 2 |>.congr_deriv
          (by have := Real.sin_sq_add_cos_sq θ; linarith)
    have d_sincos2 : ∀ θ, HasDerivAt (fun t : ℝ ↦ -Real.cos t ^ 3 / 3)
        (Real.sin θ * Real.cos θ ^ 2) θ :=
      fun θ ↦ ((Real.hasDerivAt_cos θ).fun_pow 3).neg.div_const 3 |>.congr_deriv (by ring)
    have d_cos3 : ∀ θ, HasDerivAt (fun t : ℝ ↦ Real.sin t - Real.sin t ^ 3 / 3)
        (Real.cos θ ^ 3) θ :=
      fun θ ↦ ((Real.hasDerivAt_sin θ).sub
        (((Real.hasDerivAt_sin θ).fun_pow 3).div_const 3)).congr_deriv
          (by norm_num; rw [Real.sin_sq θ]; ring)
    have d_sincos3 : ∀ θ, HasDerivAt (fun t : ℝ ↦ -Real.cos t ^ 4 / 4)
        (Real.sin θ * Real.cos θ ^ 3) θ :=
      fun θ ↦ ((Real.hasDerivAt_cos θ).fun_pow 4).neg.div_const 4 |>.congr_deriv (by ring)
    rw [integral_orthant_trig_term hr0 2 d_sin Real.continuous_cos d1 continuous_const,
      integral_orthant_trig_term hr0 3 d_sincos (by fun_prop) d1 continuous_const,
      integral_orthant_trig_term hr0 3 d_cos2 (by fun_prop) d_negcos Real.continuous_sin,
      integral_orthant_trig_term hr0 3 d_cos2 (by fun_prop) d_sin Real.continuous_cos,
      integral_orthant_trig_term hr0 4 d_sincos2 (by fun_prop) d_negcos Real.continuous_sin,
      integral_orthant_trig_term hr0 4 d_sincos2 (by fun_prop) d_sin Real.continuous_cos,
      integral_orthant_trig_term hr0 4 d_cos3 (by fun_prop) d_sincos (by fun_prop),
      integral_orthant_trig_term hr0 5 d_sincos3 (by fun_prop) d_sincos (by fun_prop)]
    simp only [Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

/-- Direct ball-integral evaluation of the three-dimensional `unitIntervalDiffPdf` product on
`[0, 1]`. -/
theorem integral_unitIntervalDiffPdf_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in {x : Fin 3 → ℝ | √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≤ r},
      unitIntervalDiffPdf (x 0) * unitIntervalDiffPdf (x 1) *
        unitIntervalDiffPdf (x 2) ∂volume =
      (4 / 3) * Real.pi * r ^ 3 - (3 / 2) * Real.pi * r ^ 4 +
        (8 / 5) * r ^ 5 - (1 / 6) * r ^ 6 :=
  (unitCubeDistanceCdf_def r).symm.trans (unitCubeDistanceCdf_of_mem_unitInterval hr0 hr1)

/-! ### 2. Exact Piecewise Unit-Cube Distance PDF -/

/-- Inner regime (`0 ≤ r ≤ 1`) of the unit-cube `[0, 1]^3` Euclidean distance probability density
function. -/
def unitCubePdfInner (r : ℝ) : ℝ :=
  -6 * Real.pi * r ^ 3 - r ^ 5 + 8 * r ^ 4 + 4 * Real.pi * r ^ 2

theorem unitCubePdfInner_def (r : ℝ) :
    unitCubePdfInner r = -6 * Real.pi * r ^ 3 - r ^ 5 + 8 * r ^ 4 + 4 * Real.pi * r ^ 2 := by rfl

@[simp]
theorem unitCubePdfInner_zero : unitCubePdfInner 0 = 0 := by simp [unitCubePdfInner_def]

@[simp]
theorem unitCubePdfInner_one : unitCubePdfInner 1 = 7 - 2 * Real.pi := by
  rw [unitCubePdfInner_def]; ring

/-- Nonnegativity of `unitCubePdfInner` on `[0, 1]`. -/
theorem unitCubePdfInner_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ unitCubePdfInner r := by
  rw [unitCubePdfInner_def]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hrem : 0 ≤ r ^ 2 * (1 - r) := mul_nonneg (pow_nonneg hr0 2) (sub_nonneg.mpr hr1)
  have hquad : 0 ≤ 4 * Real.pi - 6 * Real.pi * r + 8 * r ^ 2 - r ^ 3 := by
    rcases le_or_gt r (2 / 3) with hle | hgt
    · have h1 : 0 ≤ 4 * Real.pi - 6 * Real.pi * r := by nlinarith [Real.pi_pos]
      have h2 : 0 ≤ 8 * r ^ 2 - r ^ 3 := by nlinarith [sq_nonneg r]
      linarith
    · have h1 : 4 * 3.15 * (1 - 3 / 2 * r) ≤ 4 * Real.pi - 6 * Real.pi * r := by nlinarith
      have h2 : 0 ≤ 4 * 3.15 * (1 - 3 / 2 * r) + 7 * r ^ 2 := by
        nlinarith [sq_nonneg (7 * r - 9.45)]
      linarith
  have hfac : -6 * Real.pi * r ^ 3 - r ^ 5 + 8 * r ^ 4 + 4 * Real.pi * r ^ 2 =
      r ^ 2 * (4 * Real.pi - 6 * Real.pi * r + 8 * r ^ 2 - r ^ 3) := by ring
  rw [hfac]; exact mul_nonneg (sq_nonneg r) hquad

/-- Middle regime (`1 ≤ r ≤ √2`) of the unit-cube `[0, 1]^3` Euclidean distance probability
density function. -/
def unitCubePdfMid (r : ℝ) : ℝ :=
  2 * r ^ 5 + 6 * r ^ 3 - 8 * Real.pi * r ^ 2 + (6 * Real.pi - 1) * r +
    24 * r ^ 3 * Real.arctan (√(r ^ 2 - 1)) - 16 * r ^ 3 * √(r ^ 2 - 1) -
    8 * r * √(r ^ 2 - 1)

theorem unitCubePdfMid_def (r : ℝ) :
    unitCubePdfMid r =
      2 * r ^ 5 + 6 * r ^ 3 - 8 * Real.pi * r ^ 2 + (6 * Real.pi - 1) * r +
        24 * r ^ 3 * Real.arctan (√(r ^ 2 - 1)) - 16 * r ^ 3 * √(r ^ 2 - 1) -
        8 * r * √(r ^ 2 - 1) := by rfl

@[simp]
theorem unitCubePdfMid_one : unitCubePdfMid 1 = 7 - 2 * Real.pi := by
  rw [unitCubePdfMid_def]; norm_num; ring

private lemma sqrt_two_pows :
    √2 ^ 2 = (2 : ℝ) ∧ √2 ^ 3 = 2 * √2 ∧ √2 ^ 4 = 4 ∧ √2 ^ 5 = 4 * √2 ∧ √2 ^ 6 = 8 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  exact ⟨h2, by linear_combination √2 * h2, by nlinarith,
    by linear_combination (√2 ^ 2 + 2) * √2 * h2,
    by linear_combination (√2 ^ 4 + 2 * √2 ^ 2 + 4) * h2⟩

private lemma sqrt_three_pows :
    √3 ^ 2 = (3 : ℝ) ∧ √3 ^ 3 = 3 * √3 ∧ √3 ^ 4 = 9 ∧ √3 ^ 6 = 27 := by
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  exact ⟨h3, by linear_combination √3 * h3, by nlinarith,
    by linear_combination (√3 ^ 4 + 3 * √3 ^ 2 + 9) * h3⟩

@[simp]
theorem unitCubePdfMid_sqrt_two :
    unitCubePdfMid (√2) = √2 * (18 * Real.pi - 8 * Real.pi * √2 - 21) := by
  rw [unitCubePdfMid_def]
  rcases sqrt_two_pows with ⟨h2, h3, _, h5, _⟩
  rw [h2, h3, h5, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, Real.arctan_one]
  ring_nf; rw [h2]; ring

/-- Outer regime (`√2 ≤ r ≤ √3`) of the unit-cube `[0, 1]^3` Euclidean distance probability
density function. -/
def unitCubePdfOuter (r : ℝ) : ℝ :=
  let s := √(r ^ 2 - 2)
  r * (6 * Real.pi * (r ^ 2 + 1) - r ^ 4 - 6 * r ^ 2 - 5 +
    8 * (r ^ 2 + 1) * s - 24 * (r ^ 2 + 1) * Real.arctan s -
    16 * r * (Real.arctan (1 / (r * s)) - Real.arctan (s / r)))

theorem unitCubePdfOuter_def (r : ℝ) :
    unitCubePdfOuter r =
      let s := √(r ^ 2 - 2)
      r * (6 * Real.pi * (r ^ 2 + 1) - r ^ 4 - 6 * r ^ 2 - 5 +
        8 * (r ^ 2 + 1) * s - 24 * (r ^ 2 + 1) * Real.arctan s -
        16 * r * (Real.arctan (1 / (r * s)) - Real.arctan (s / r))) := by rfl

@[simp]
theorem unitCubePdfOuter_sqrt_three : unitCubePdfOuter (√3) = 0 := by
  rw [unitCubePdfOuter_def]
  rcases sqrt_three_pows with ⟨h2, _, h4, _⟩
  dsimp only
  rw [h2, h4, show (3 : ℝ) - 2 = 1 by norm_num, Real.sqrt_one, Real.arctan_one]
  simp only [mul_one, sub_self, mul_zero, sub_zero]; ring

/-- Exact piecewise Euclidean distance probability density function on `[0, √3]` for two
independent uniform points in the unit cube `[0, 1]^3`. -/
def unitCubeDistancePdf (r : ℝ) : ℝ :=
  if r < 0 then 0
  else if r ≤ 1 then unitCubePdfInner r
  else if r ≤ √2 then unitCubePdfMid r
  else if r ≤ √3 then unitCubePdfOuter r
  else 0

theorem unitCubeDistancePdf_def (r : ℝ) :
    unitCubeDistancePdf r =
      if r < 0 then 0
      else if r ≤ 1 then unitCubePdfInner r
      else if r ≤ √2 then unitCubePdfMid r
      else if r ≤ √3 then unitCubePdfOuter r
      else 0 := by rfl

@[simp]
theorem unitCubeDistancePdf_of_neg {r : ℝ} (hr : r < 0) : unitCubeDistancePdf r = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hr h

@[simp]
theorem unitCubeDistancePdf_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitCubeDistancePdf r = unitCubePdfInner r :=
  by rw [unitCubeDistancePdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd hr0 (not_le.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h)]

@[simp]
theorem unitCubeDistancePdf_of_le_sqrt_two {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ √2) :
    unitCubeDistancePdf r = unitCubePdfMid r := by
  have hr0 : ¬ (r < 0) := by linarith
  rw [unitCubeDistancePdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
    ite_eq_right_iff.mpr (fun h ↦ absurd hr1 (not_lt.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h)]

@[simp]
theorem unitCubeDistancePdf_of_le_sqrt_three {r : ℝ} (hr2 : √2 < r) (hr3 : r ≤ √3) :
    unitCubeDistancePdf r = unitCubePdfOuter r := by
  have h1_lt_2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hr0 : ¬ (r < 0) := by linarith
  have hr1 : ¬ (r ≤ 1) := by linarith
  rw [unitCubeDistancePdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr1),
    ite_eq_right_iff.mpr (fun h ↦ absurd hr2 (not_lt.mpr h)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hr3 h)]

@[simp]
theorem unitCubeDistancePdf_of_gt_sqrt_three {r : ℝ} (hr3 : √3 < r) :
    unitCubeDistancePdf r = 0 := by
  have h1_lt_2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h2_lt_3 : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr0 : ¬ (r < 0) := by linarith
  have hr1 : ¬ (r ≤ 1) := by linarith
  have hr2 : ¬ (r ≤ √2) := by linarith
  rw [unitCubeDistancePdf_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hr2),
    ite_eq_right_iff.mpr (fun h ↦ absurd hr3 (not_lt.mpr h))]

/-- Borel measurability of `unitCubeDistancePdf`. -/
@[fun_prop]
theorem measurable_unitCubeDistancePdf : Measurable unitCubeDistancePdf := by
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  refine Measurable.ite measurableSet_Iic
    (by unfold unitCubePdfInner; fun_prop : Continuous unitCubePdfInner).measurable ?_
  refine Measurable.ite measurableSet_Iic
    (by unfold unitCubePdfMid; fun_prop : Continuous unitCubePdfMid).measurable ?_
  exact Measurable.ite measurableSet_Iic
    (by unfold unitCubePdfOuter; fun_prop : Measurable unitCubePdfOuter) measurable_const

private def unitCubeAntiderivInner (r : ℝ) : ℝ :=
  (4 / 3) * Real.pi * r ^ 3 - (3 / 2) * Real.pi * r ^ 4 + (8 / 5) * r ^ 5 - (1 / 6) * r ^ 6

private lemma hasDerivAt_unitCubeAntiderivInner (r : ℝ) :
    HasDerivAt unitCubeAntiderivInner (unitCubePdfInner r) r := by
  have h : HasDerivAt (fun t : ℝ ↦ (4 / 3) * Real.pi * t ^ 3 - (3 / 2) * Real.pi * t ^ 4 +
      (8 / 5) * t ^ 5 - (1 / 6) * t ^ 6)
      (((4 / 3) * Real.pi * (3 * r ^ 2) - (3 / 2) * Real.pi * (4 * r ^ 3) +
        (8 / 5) * (5 * r ^ 4)) - (1 / 6) * (6 * r ^ 5)) r :=
    ((((hasDerivAt_pow 3 r).const_mul ((4 / 3) * Real.pi)).sub
      ((hasDerivAt_pow 4 r).const_mul ((3 / 2) * Real.pi))).add
      ((hasDerivAt_pow 5 r).const_mul (8 / 5 : ℝ))).sub
      ((hasDerivAt_pow 6 r).const_mul (1 / 6 : ℝ))
  exact h.congr_deriv (by rw [unitCubePdfInner_def]; ring)

/-- Derivative of `unitCubeDistanceCdf` on `(0, 1)` matches `unitCubeDistancePdf`. -/
theorem hasDerivAt_unitCubeDistanceCdf {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt unitCubeDistanceCdf (unitCubeDistancePdf r) r := by
  rw [unitCubeDistancePdf_of_le_one hr0.le hr1.le]
  refine (hasDerivAt_unitCubeAntiderivInner r).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr0 hr1] with t ht
  exact unitCubeDistanceCdf_of_mem_unitInterval ht.1.le ht.2.le

private def unitCubeAntiderivMid (r : ℝ) : ℝ :=
  (1 / 3) * r ^ 6 + (3 / 2) * r ^ 4 - (8 / 3) * Real.pi * r ^ 3 +
    (3 * Real.pi - 1 / 2) * r ^ 2 + 6 * r ^ 4 * Real.arctan (√(r ^ 2 - 1)) -
    (16 / 5) * √(r ^ 2 - 1) ^ 5 - 10 * √(r ^ 2 - 1) ^ 3 - 6 * √(r ^ 2 - 1)

private lemma hasDerivAt_unitCubeAntiderivMid {r : ℝ} (hr1 : 1 < r) :
    HasDerivAt unitCubeAntiderivMid (unitCubePdfMid r) r := by
  let u : ℝ → ℝ := fun t ↦ √(t ^ 2 - 1)
  have hu_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hu_ne : u r ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hu_sq : u r ^ 2 = r ^ 2 - 1 := Real.sq_sqrt hu_pos.le
  have hr_ne : r ≠ 0 := by linarith
  have hu : HasDerivAt u (r / u r) r := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).sub_const (1 : ℝ)
    exact (hinner.sqrt hu_pos.ne').congr_deriv (by dsimp [u]; field_simp)
  have harctan : HasDerivAt (fun t : ℝ ↦ Real.arctan (u t)) (1 / (r * u r)) r := by
    have h1u : 1 + u r ^ 2 = r ^ 2 := by linarith
    exact hu.arctan.congr_deriv (by rw [h1u]; field_simp)
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ (1 / 3) * t ^ 6 + (3 / 2) * t ^ 4 - (8 / 3) * Real.pi * t ^ 3 +
        (3 * Real.pi - 1 / 2) * t ^ 2)
      (2 * r ^ 5 + 6 * r ^ 3 - 8 * Real.pi * r ^ 2 + (6 * Real.pi - 1) * r) r :=
    ((((hasDerivAt_pow 6 r).const_mul (1 / 3 : ℝ)).add
      ((hasDerivAt_pow 4 r).const_mul (3 / 2 : ℝ))).sub
      ((hasDerivAt_pow 3 r).const_mul ((8 / 3) * Real.pi))).add
      ((hasDerivAt_pow 2 r).const_mul (3 * Real.pi - 1 / 2)) |>.congr_deriv (by ring)
  have hprod : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 4 * Real.arctan (u t))
      (24 * r ^ 3 * Real.arctan (u r) + 6 * r ^ 4 * (1 / (r * u r))) r :=
    (((hasDerivAt_pow 4 r).const_mul (6 : ℝ)).mul harctan).congr_deriv (by ring)
  have hu5 : HasDerivAt (fun t : ℝ ↦ (16 / 5 : ℝ) * u t ^ 5) (16 * u r ^ 4 * (r / u r)) r :=
    ((hu.fun_pow 5).const_mul (16 / 5 : ℝ)).congr_deriv (by norm_num; ring)
  have hu3 : HasDerivAt (fun t : ℝ ↦ (10 : ℝ) * u t ^ 3) (30 * u r ^ 2 * (r / u r)) r :=
    ((hu.fun_pow 3).const_mul (10 : ℝ)).congr_deriv (by norm_num; ring)
  refine ((((hpoly.add hprod).sub hu5).sub hu3).sub (hu.const_mul (6 : ℝ))).congr_deriv ?_
  rw [unitCubePdfMid_def]
  change _ = 2 * r ^ 5 + 6 * r ^ 3 - 8 * Real.pi * r ^ 2 + (6 * Real.pi - 1) * r +
    24 * r ^ 3 * Real.arctan (u r) - 16 * r ^ 3 * u r - 8 * r * u r
  field_simp; nlinarith [hu_sq]

private def unitCubeAntiderivOuter (r : ℝ) : ℝ :=
  -(1 / 6) * r ^ 6 + (3 / 2) * (Real.pi - 1) * r ^ 4 -
    (8 / 3) * Real.pi * r ^ 3 + (3 * Real.pi - 5 / 2) * r ^ 2 +
    (-6 * (r ^ 2 + 1) ^ 2 + 8) * Real.arctan (√(r ^ 2 - 2)) +
    (16 / 3) * r ^ 3 * (Real.arctan (r * √(r ^ 2 - 2)) + Real.arctan (√(r ^ 2 - 2) / r)) +
    (8 / 5) * √(r ^ 2 - 2) ^ 5 + 10 * √(r ^ 2 - 2) ^ 3 + 14 * √(r ^ 2 - 2)

private lemma hasDerivAt_unitCubeAntiderivOuter {r : ℝ} (hr2 : √2 < r) :
    HasDerivAt unitCubeAntiderivOuter (unitCubePdfOuter r) r := by
  let s : ℝ → ℝ := fun t ↦ √(t ^ 2 - 2)
  have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr2
  have hs_sq_pos : 0 < r ^ 2 - 2 := by
    have h2 : (2 : ℝ) < r ^ 2 := by
      calc (2 : ℝ) = √2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
        _ < r ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hr2
    linarith
  have hs_pos : 0 < s r := Real.sqrt_pos.mpr hs_sq_pos
  have hs_ne : s r ≠ 0 := hs_pos.ne'
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hs_sq : s r ^ 2 = r ^ 2 - 2 := Real.sq_sqrt hs_sq_pos.le
  have hs_sq4 : s r ^ 4 = (r ^ 2 - 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hs_sq]
  have hr2m1_ne : r ^ 2 - 1 ≠ 0 := by linarith
  have hs : HasDerivAt s (r / s r) r := by
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).sub_const (2 : ℝ)
    exact (hinner.sqrt hs_sq_pos.ne').congr_deriv (by dsimp [s]; field_simp)
  have harctan_s : HasDerivAt (fun t : ℝ ↦ Real.arctan (s t))
      (r / (s r * (r ^ 2 - 1))) r := by
    have h1s : 1 + s r ^ 2 = r ^ 2 - 1 := by linarith
    exact hs.arctan.congr_deriv (by rw [h1s]; field_simp)
  have harctan_rs : HasDerivAt (fun t : ℝ ↦ Real.arctan (t * s t))
      (2 / (s r * (r ^ 2 - 1))) r := by
    refine ((hasDerivAt_id' r).mul hs).arctan.congr_deriv ?_
    simp only [Pi.mul_apply]
    have h1rs : 1 + (r * s r) ^ 2 = (r ^ 2 - 1) ^ 2 := by
      calc 1 + (r * s r) ^ 2 = 1 + r ^ 2 * s r ^ 2 := by ring
        _ = 1 + r ^ 2 * (r ^ 2 - 2) := by rw [hs_sq]
        _ = (r ^ 2 - 1) ^ 2 := by ring
    rw [h1rs]; field_simp; nlinarith [hs_sq]
  have harctan_sr : HasDerivAt (fun t : ℝ ↦ Real.arctan (s t / t))
      (1 / (s r * (r ^ 2 - 1))) r := by
    refine (hs.div (hasDerivAt_id' r) hr_ne).arctan.congr_deriv ?_
    simp only [Pi.div_apply]
    have h1sr : 1 + (s r / r) ^ 2 = 2 * (r ^ 2 - 1) / r ^ 2 := by field_simp; linarith [hs_sq]
    rw [h1sr]; field_simp; nlinarith [hs_sq]
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ -(1 / 6) * t ^ 6 + (3 / 2) * (Real.pi - 1) * t ^ 4 -
        (8 / 3) * Real.pi * t ^ 3 + (3 * Real.pi - 5 / 2) * t ^ 2)
      (-r ^ 5 + 6 * (Real.pi - 1) * r ^ 3 - 8 * Real.pi * r ^ 2 +
        (6 * Real.pi - 5) * r) r :=
    ((((hasDerivAt_pow 6 r).const_mul (-(1 / 6 : ℝ))).add
      ((hasDerivAt_pow 4 r).const_mul ((3 / 2) * (Real.pi - 1)))).sub
      ((hasDerivAt_pow 3 r).const_mul ((8 / 3) * Real.pi))).add
      ((hasDerivAt_pow 2 r).const_mul (3 * Real.pi - 5 / 2)) |>.congr_deriv (by ring)
  have hterm1 : HasDerivAt
      (fun t : ℝ ↦ (-6 * (t ^ 2 + 1) ^ 2 + 8) * Real.arctan (s t))
      (-24 * r * (r ^ 2 + 1) * Real.arctan (s r) +
        (-6 * (r ^ 2 + 1) ^ 2 + 8) * (r / (s r * (r ^ 2 - 1)))) r :=
    (((((hasDerivAt_pow 2 r).add_const (1 : ℝ)).fun_pow 2).const_mul (-6 : ℝ)).add_const
      (8 : ℝ) |>.congr_deriv (by ring)).mul harctan_s
  have hterm2 : HasDerivAt
      (fun t : ℝ ↦ (16 / 3) * t ^ 3 * (Real.arctan (t * s t) + Real.arctan (s t / t)))
      (16 * r ^ 2 * (Real.arctan (r * s r) + Real.arctan (s r / r)) +
        16 * r ^ 3 / (s r * (r ^ 2 - 1))) r :=
    (((hasDerivAt_pow 3 r).const_mul (16 / 3 : ℝ)).mul
      (harctan_rs.add harctan_sr)).congr_deriv (by simp only [Pi.add_apply]; field_simp; ring)
  have hs5 : HasDerivAt (fun t : ℝ ↦ (8 / 5 : ℝ) * s t ^ 5) (8 * s r ^ 4 * (r / s r)) r :=
    ((hs.fun_pow 5).const_mul (8 / 5 : ℝ)).congr_deriv (by norm_num; ring)
  have hs3 : HasDerivAt (fun t : ℝ ↦ (10 : ℝ) * s t ^ 3) (30 * s r ^ 2 * (r / s r)) r :=
    ((hs.fun_pow 3).const_mul (10 : ℝ)).congr_deriv (by norm_num; ring)
  refine ((((((hpoly.add hterm1).add hterm2).add hs5).add hs3).add
    (hs.const_mul (14 : ℝ)))).congr_deriv ?_
  rw [unitCubePdfOuter_def]
  change _ = r * (6 * Real.pi * (r ^ 2 + 1) - r ^ 4 - 6 * r ^ 2 - 5 +
    8 * (r ^ 2 + 1) * s r - 24 * (r ^ 2 + 1) * Real.arctan (s r) -
    16 * r * (Real.arctan (1 / (r * s r)) - Real.arctan (s r / r)))
  have hinv : Real.arctan (1 / (r * s r)) = Real.pi / 2 - Real.arctan (r * s r) := by
    rw [one_div]; exact Real.arctan_inv_of_pos (mul_pos hr_pos hs_pos)
  rw [hinv]; field_simp; nlinarith [hs_sq, hs_sq4]

private lemma norm_unitCubePdfOuter_le {r : ℝ} (hr0 : 0 ≤ r) (hr3 : r ≤ √3) :
    ‖unitCubePdfOuter r‖ ≤ 5000 := by
  have hr2_ub : r ≤ 2 :=
    hr3.trans ((Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two))
  have hs0 : 0 ≤ √(r ^ 2 - 2) := Real.sqrt_nonneg _
  have hs2 : √(r ^ 2 - 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq zero_le_two)
  have harctan_bd : ∀ x : ℝ, |Real.arctan x| ≤ 2 := fun x ↦
    (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩).trans
      (by linarith [Real.pi_lt_d2])
  have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
  rw [unitCubePdfOuter_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr0]
  rcases abs_le.mp (harctan_bd (√(r ^ 2 - 2))) with ⟨a1l, a1u⟩
  rcases abs_le.mp (harctan_bd (1 / (r * √(r ^ 2 - 2)))) with ⟨a2l, a2u⟩
  rcases abs_le.mp (harctan_bd (√(r ^ 2 - 2) / r)) with ⟨a3l, a3u⟩
  have hr2_sq : r ^ 2 ≤ 4 := by nlinarith
  have _hr4_sq : r ^ 4 ≤ 16 := by nlinarith
  set inner : ℝ := 6 * Real.pi * (r ^ 2 + 1) - r ^ 4 - 6 * r ^ 2 - 5 +
    8 * (r ^ 2 + 1) * √(r ^ 2 - 2) - 24 * (r ^ 2 + 1) * Real.arctan (√(r ^ 2 - 2)) -
    16 * r * (Real.arctan (1 / (r * √(r ^ 2 - 2))) - Real.arctan (√(r ^ 2 - 2) / r))
  have hinner_bd : |inner| ≤ 2500 := by rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
  nlinarith [abs_nonneg inner]

private lemma norm_unitCubeDistancePdf_le (r : ℝ) : ‖unitCubeDistancePdf r‖ ≤ 5000 := by
  by_cases hr0 : r < 0
  · rw [unitCubeDistancePdf_of_neg hr0]; norm_num
  · push Not at hr0
    by_cases hr1 : r ≤ 1
    · rw [unitCubeDistancePdf_of_le_one hr0 hr1, unitCubePdfInner_def, Real.norm_eq_abs, abs_le]
      have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      have r2 : r ^ 2 ≤ 1 := by nlinarith
      have r3 : r ^ 3 ≤ 1 := by nlinarith
      have r4 : r ^ 4 ≤ 1 := by nlinarith
      have r5 : r ^ 5 ≤ 1 := by nlinarith
      constructor <;> nlinarith [Real.pi_pos]
    · push Not at hr1
      by_cases hr2 : r ≤ √2
      · rw [unitCubeDistancePdf_of_le_sqrt_two hr1 hr2, unitCubePdfMid_def, Real.norm_eq_abs]
        have hr2_ub : r ≤ 2 :=
          hr2.trans ((Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq zero_le_two))
        have hu0 : 0 ≤ √(r ^ 2 - 1) := Real.sqrt_nonneg _
        have hu2 : √(r ^ 2 - 1) ≤ 2 :=
          (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq zero_le_two)
        have harctan_bd : |Real.arctan (√(r ^ 2 - 1))| ≤ 2 :=
          (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,
            (Real.arctan_lt_pi_div_two _).le⟩).trans (by linarith [Real.pi_lt_d2])
        rcases abs_le.mp harctan_bd with ⟨al, au⟩
        have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
        have r2 : r ^ 2 ≤ 4 := by nlinarith
        have r3 : r ^ 3 ≤ 8 := by nlinarith
        have r5 : r ^ 5 ≤ 32 := by nlinarith
        rw [abs_le]; constructor <;> nlinarith [Real.pi_pos]
      · push Not at hr2
        by_cases hr3 : r ≤ √3
        · rw [unitCubeDistancePdf_of_le_sqrt_three hr2 hr3]
          exact norm_unitCubePdfOuter_le hr0 hr3
        · push Not at hr3
          rw [unitCubeDistancePdf_of_gt_sqrt_three hr3]; norm_num

private lemma intervalIntegral_unitCubePdfInner :
    ∫ r in (0 : ℝ)..1, unitCubeDistancePdf r = 43 / 30 - Real.pi / 6 := by
  have hcongr : Set.EqOn unitCubeDistancePdf unitCubePdfInner (Set.uIcc 0 1) := by
    intro r hr; rw [Set.uIcc_of_le zero_le_one] at hr
    exact unitCubeDistancePdf_of_le_one hr.1 hr.2
  rw [intervalIntegral.integral_congr hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_unitCubeAntiderivInner r)
    ((by unfold unitCubePdfInner; fun_prop : Continuous unitCubePdfInner).intervalIntegrable 0 1)
  rw [hftc, unitCubeAntiderivInner, unitCubeAntiderivInner]; ring

private lemma intervalIntegral_unitCubePdfMid :
    ∫ r in (1 : ℝ)..(√2), unitCubeDistancePdf r =
      -386 / 30 + (35 / 3 - 16 * √2 / 3) * Real.pi := by
  have h1_le_2 : (1 : ℝ) ≤ √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcongr : Set.EqOn unitCubeDistancePdf unitCubePdfMid (Set.Ioc 1 (√2)) :=
    fun _ hr ↦ unitCubeDistancePdf_of_le_sqrt_two hr.1 hr.2
  have hint_mid : IntervalIntegrable unitCubePdfMid volume 1 (√2) :=
    (by unfold unitCubePdfMid; fun_prop : Continuous unitCubePdfMid).intervalIntegrable 1 (√2)
  have heq : ∫ r in (1 : ℝ)..(√2), unitCubeDistancePdf r =
      ∫ r in (1 : ℝ)..(√2), unitCubePdfMid r := by
    rw [intervalIntegral.integral_of_le h1_le_2, intervalIntegral.integral_of_le h1_le_2]
    exact setIntegral_congr_fun measurableSet_Ioc hcongr
  rw [heq]
  have hcont : ContinuousOn unitCubeAntiderivMid (Set.Icc 1 (√2)) :=
    (by unfold unitCubeAntiderivMid; fun_prop : Continuous unitCubeAntiderivMid).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1_le_2 hcont
    (fun r hr ↦ hasDerivAt_unitCubeAntiderivMid hr.1) hint_mid
  rw [hftc]; unfold unitCubeAntiderivMid
  rcases sqrt_two_pows with ⟨h2, h3, h4, _, h6⟩
  rw [show (1 : ℝ) ^ 2 - 1 = 0 by norm_num, Real.sqrt_zero, Real.arctan_zero,
    h2, h3, h4, h6, show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, Real.arctan_one]
  ring

private lemma intervalIntegral_unitCubePdfOuter :
    ∫ r in (√2)..(√3), unitCubeDistancePdf r =
      373 / 30 + (-23 / 2 + 16 * √2 / 3) * Real.pi := by
  have h2_le_3 : √2 ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
  have hcongr : Set.EqOn unitCubeDistancePdf unitCubePdfOuter (Set.Ioc (√2) (√3)) :=
    fun _ hr ↦ unitCubeDistancePdf_of_le_sqrt_three hr.1 hr.2
  have hint_outer : IntervalIntegrable unitCubePdfOuter volume (√2) (√3) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h2_le_3]
    have hcont_ioo : ContinuousOn unitCubePdfOuter (Set.Ioo (√2) (√3)) := by
      unfold unitCubePdfOuter
      refine ContinuousOn.mul continuousOn_id ?_
      have h_ne1 : ∀ r ∈ Set.Ioo (√2) (√3), r * √(r ^ 2 - 2) ≠ 0 := by
        intro r hr
        have hr_pos : 0 < r := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr.1
        have h2 : (2 : ℝ) < r ^ 2 := by
          calc (2 : ℝ) = √2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
            _ < r ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hr.1
        exact mul_ne_zero hr_pos.ne' (Real.sqrt_pos.mpr (by linarith)).ne'
      have h_ne2 : ∀ r ∈ Set.Ioo (√2) (√3), r ≠ 0 :=
        fun r hr ↦ (lt_trans (Real.sqrt_pos.mpr (by norm_num)) hr.1).ne'
      fun_prop (disch := assumption)
    have hae_meas :
        AEStronglyMeasurable unitCubePdfOuter (volume.restrict (Set.Ioc (√2) (√3))) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont_ioo.aestronglyMeasurable measurableSet_Ioo
    refine IntegrableOn.of_bound (μ := volume) measure_Ioc_lt_top hae_meas 5000 ?_
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
      norm_unitCubePdfOuter_le (le_trans (Real.sqrt_nonneg 2) hr.1.le) hr.2
  have heq : ∫ r in (√2)..(√3), unitCubeDistancePdf r =
      ∫ r in (√2)..(√3), unitCubePdfOuter r := by
    rw [intervalIntegral.integral_of_le h2_le_3, intervalIntegral.integral_of_le h2_le_3]
    exact setIntegral_congr_fun measurableSet_Ioc hcongr
  rw [heq]
  have hcont : ContinuousOn unitCubeAntiderivOuter (Set.Icc (√2) (√3)) := by
    unfold unitCubeAntiderivOuter
    have hr_ne : ∀ r ∈ Set.Icc (√2) (√3), r ≠ 0 :=
      fun r hr ↦ (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hr.1).ne'
    fun_prop (disch := assumption)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2_le_3 hcont
    (fun r hr ↦ hasDerivAt_unitCubeAntiderivOuter hr.1) hint_outer
  rw [hftc]; unfold unitCubeAntiderivOuter
  rcases sqrt_two_pows with ⟨h2_2, h2_3, h2_4, _, h2_6⟩
  rcases sqrt_three_pows with ⟨h3_2, h3_3, h3_4, h3_6⟩
  have hinv3 : Real.arctan (1 / √3) = Real.pi / 2 - Real.arctan (√3) := by
    rw [one_div]; exact Real.arctan_inv_of_pos (Real.sqrt_pos.mpr (by norm_num))
  rw [h3_2, h3_3, h3_4, h3_6, show (3 : ℝ) - 2 = 1 by norm_num,
    h2_2, h2_3, h2_4, h2_6, show (2 : ℝ) - 2 = 0 by norm_num]
  simp only [Real.sqrt_zero, Real.sqrt_one, Real.arctan_zero, Real.arctan_one,
    mul_one, mul_zero, zero_div, hinv3]
  ring

private lemma intervalIntegrable_unitCubeDistancePdf (a b : ℝ) :
    IntervalIntegrable unitCubeDistancePdf volume a b := by
  have hint : IntegrableOn unitCubeDistancePdf (Set.uIcc a b) volume := by
    change IntegrableOn unitCubeDistancePdf (Set.Icc (min a b) (max a b)) volume
    exact IntegrableOn.of_bound (μ := volume) measure_Icc_lt_top
      measurable_unitCubeDistancePdf.aestronglyMeasurable 5000
      (ae_of_all _ norm_unitCubeDistancePdf_le)
  exact hint.intervalIntegrable

/-- Total probability mass of `unitCubeDistancePdf` over `[0, √3]` equals `1`. -/
theorem integral_unitCubeDistancePdf :
    ∫ r in Set.Icc (0 : ℝ) (√3), unitCubeDistancePdf r ∂volume = 1 := by
  have h03 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  have h012 : ∫ r in (0 : ℝ)..(√2), unitCubeDistancePdf r =
      (∫ r in (0 : ℝ)..1, unitCubeDistancePdf r) +
        ∫ r in (1 : ℝ)..(√2), unitCubeDistancePdf r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_unitCubeDistancePdf 0 1)
      (intervalIntegrable_unitCubeDistancePdf 1 (√2))).symm
  have h023 : ∫ r in (0 : ℝ)..(√3), unitCubeDistancePdf r =
      (∫ r in (0 : ℝ)..(√2), unitCubeDistancePdf r) +
        ∫ r in (√2)..(√3), unitCubeDistancePdf r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_unitCubeDistancePdf 0 (√2))
      (intervalIntegrable_unitCubeDistancePdf (√2) (√3))).symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h03, h023, h012,
    intervalIntegral_unitCubePdfInner, intervalIntegral_unitCubePdfMid,
    intervalIntegral_unitCubePdfOuter]
  ring

/-- Total integral of `unitCubeDistancePdf` over `ℝ` equals `1`. -/
theorem integral_unitCubeDistancePdf_univ :
    ∫ r, unitCubeDistancePdf r ∂volume = 1 := by
  have h_ind : unitCubeDistancePdf =
      (Set.Icc (0 : ℝ) (√3)).indicator unitCubeDistancePdf := by
    ext r
    by_cases hr : r ∈ Set.Icc (0 : ℝ) (√3)
    · simp [hr]
    · rw [Set.indicator_of_notMem hr]
      rcases lt_or_ge r 0 with hlt | hge
      · exact unitCubeDistancePdf_of_neg hlt
      · have hgt : √3 < r := by by_contra hle; exact hr ⟨hge, not_lt.mp hle⟩
        exact unitCubeDistancePdf_of_gt_sqrt_three hgt
  rw [h_ind, integral_indicator measurableSet_Icc, integral_unitCubeDistancePdf]

end MeasureTheory

end
