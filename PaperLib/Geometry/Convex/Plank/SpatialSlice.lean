module

public import PaperLib.Geometry.Convex.Plank.CubeSlice

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Keith Ball's 3D Cube-Plank Volume Bound and Diagonal Sharpness

Pure-formalization under standard Lean axioms of Keith Ball's (1986) sharp spatial cube-plank
volume inequality: for every
Euclidean plank $P \subset \mathbb{R}^3$ of width $w$,
\[
  \mathrm{vol}_3([0, 1]^3 \cap \overline{P})
  = \mathrm{vol}_3([0, 1]^3 \cap P^\circ)
  \le \sqrt{2}\, w(P),
\]
together with real-valued and finite-union corollaries for subsets of $[0, 1]^3$, exact evaluation
$\mathrm{vol}_3([0, 1]^3 \cap \overline{P_w}) = \sqrt{2}\, w - w^2 / 2$ on the centered diagonal
plank $P_w$ of width $w \in (0, \sqrt{2}]$, and the asymptotic sharpness limit
$\lim_{w \to 0^+} \mathrm{vol}_3([0, 1]^3 \cap \overline{P_w}) / w = \sqrt{2}$.

## Main declarations

- `Convex.Plank.volume_unitCube_inter_openSet_eq_closedSet`
- `Convex.Plank.volume_unitCube_inter_closedSet_le_sqrt_two`
- `Convex.Plank.volume_unitCube_inter_openSet_le_sqrt_two`
- `Convex.Plank.volume_real_unitCube_inter_closedSet_le_sqrt_two`
- `Convex.Plank.volume_real_unitCube_inter_openSet_le_sqrt_two`
- `Convex.Plank.volume_real_subset_unitCube_inter_closedUnion_le_sqrt_two`
- `Convex.Plank.volume_real_subset_unitCube_inter_openUnion_le_sqrt_two`
- `Convex.Plank.diagPlank3`
- `Convex.Plank.volume_real_unitCube_inter_closedSet_diagPlank3`
- `Convex.Plank.tendsto_volume_real_unitCube_inter_closedSet_diagPlank3_div`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace Convex

section Ball3D

private lemma lintegral_indicator_slice_ball {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {I : Set ℝ} (hI : MeasurableSet I) {P : ℝ → β → Prop} {T : Set (ℝ × β)}
    (hT : ∀ r y, (r, y) ∈ T ↔ r ∈ I ∧ P r y) :
    ∫⁻ r, μ (Prod.mk r ⁻¹' T) = ∫⁻ r in I, μ {y | P r y} := by
  rw [show (fun r : ℝ ↦ μ (Prod.mk r ⁻¹' T)) = I.indicator (fun r ↦ μ {y | P r y}) by
    funext r; by_cases hr : r ∈ I
    · rw [Set.indicator_of_mem hr]; congr 1; ext y; simp [hT, hr]
    · rw [Set.indicator_of_notMem hr, show Prod.mk r ⁻¹' T = ∅ by ext y; simp [hT, hr],
        measure_empty], lintegral_indicator hI]

private noncomputable def trapDensity (u₁ u₂ t : ℝ) : ℝ :=
  max 0 (min (1 / u₁) (min (t / (u₁ * u₂)) ((u₁ + u₂ - t) / (u₁ * u₂))))

private lemma trapDensity_nonneg (u₁ u₂ t : ℝ) : 0 ≤ trapDensity u₁ u₂ t := le_max_left _ _

private lemma continuous_trapDensity (u₁ u₂ : ℝ) : Continuous (trapDensity u₁ u₂) := by
  unfold trapDensity; fun_prop

private lemma trapDensity_of_mem_Icc_left {u₁ u₂ t : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (ht0 : 0 ≤ t) (ht2 : t ≤ u₂) : trapDensity u₁ u₂ t = t / (u₁ * u₂) := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  rw [trapDensity, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity)),
    min_eq_right (by rw [div_le_div_iff₀ (by positivity) hu₁]; nlinarith),
    max_eq_right (div_nonneg ht0 (by positivity))]

private lemma trapDensity_of_mem_Icc_mid {u₁ u₂ t : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (ht2 : u₂ ≤ t) (ht1 : t ≤ u₁) : trapDensity u₁ u₂ t = 1 / u₁ := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  rw [trapDensity, min_eq_left (le_min
      (by rw [div_le_div_iff₀ hu₁ (by positivity)]; nlinarith)
      (by rw [div_le_div_iff₀ hu₁ (by positivity)]; nlinarith)),
    max_eq_right (by positivity)]

private lemma trapDensity_of_mem_Icc_right {u₁ u₂ t : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (ht1 : u₁ ≤ t) (htsum : t ≤ u₁ + u₂) :
    trapDensity u₁ u₂ t = (u₁ + u₂ - t) / (u₁ * u₂) := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  rw [trapDensity, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity)),
    min_eq_right (by rw [div_le_div_iff₀ (by positivity) hu₁]; nlinarith),
    max_eq_right (div_nonneg (by linarith) (by positivity))]

private lemma ofReal_trapDensity_eq_volume {u₁ u₂ : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁) (t : ℝ) :
    ENNReal.ofReal (u₁ * trapDensity u₁ u₂ t) =
      volume {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ t - u₂ * y ∈ Set.Icc (0 : ℝ) u₁} := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  have hset : {y : ℝ | y ∈ Set.Icc (0 : ℝ) 1 ∧ t - u₂ * y ∈ Set.Icc (0 : ℝ) u₁} =
      Set.Icc (max 0 ((t - u₁) / u₂)) (min 1 (t / u₂)) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff, div_le_iff₀ hu₂,
      le_div_iff₀ hu₂]
    exact ⟨fun ⟨⟨hy0, hy1⟩, hlo, hhi⟩ ↦ ⟨⟨hy0, by linarith⟩, ⟨hy1, by linarith⟩⟩,
      fun ⟨⟨hy0, hlo⟩, ⟨hy1, hhi⟩⟩ ↦ ⟨⟨hy0, hy1⟩, by linarith, by linarith⟩⟩
  rw [hset, Real.volume_Icc]
  by_cases h1 : t ≤ 0
  · rw [show trapDensity u₁ u₂ t = 0 from max_eq_left (le_trans (min_le_right _ _)
        (le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg h1 (by positivity)))),
      mul_zero, ENNReal.ofReal_zero, eq_comm, ENNReal.ofReal_eq_zero]
    linarith [le_max_left (0 : ℝ) ((t - u₁) / u₂), min_le_right (1 : ℝ) (t / u₂),
      div_nonpos_of_nonpos_of_nonneg h1 hu₂.le]
  · by_cases h2 : t ≤ u₂
    · rw [trapDensity_of_mem_Icc_left hu₂ h12 (by linarith) h2,
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hu₂.le),
        min_eq_right ((div_le_one hu₂).mpr h2), sub_zero]; congr 1; field_simp [hu₁.ne', hu₂.ne']
    · by_cases h3 : t ≤ u₁
      · rw [trapDensity_of_mem_Icc_mid hu₂ h12 (by linarith) h3,
          max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hu₂.le),
          min_eq_left ((one_le_div hu₂).mpr (by linarith)), sub_zero]; congr 1; field_simp [hu₁.ne']
      · by_cases h4 : t ≤ u₁ + u₂
        · rw [trapDensity_of_mem_Icc_right hu₂ h12 (by linarith) h4,
            max_eq_right (div_nonneg (by linarith) hu₂.le),
            min_eq_left ((one_le_div hu₂).mpr (by linarith))]
          congr 1; field_simp [hu₁.ne', hu₂.ne']; ring
        · rw [show trapDensity u₁ u₂ t = 0 from max_eq_left (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _)
                (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))),
            mul_zero, ENNReal.ofReal_zero, eq_comm, ENNReal.ofReal_eq_zero]
          linarith [le_max_right (0 : ℝ) ((t - u₁) / u₂), min_le_left (1 : ℝ) (t / u₂),
            (one_le_div hu₂).mpr (by linarith : u₂ ≤ t - u₁)]

private lemma volume_preimage_affine_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ ↦ a * x + b) ⁻¹' s) = (ENNReal.ofReal a)⁻¹ * volume s := by
  change volume ((fun x : ℝ ↦ a * x) ⁻¹' ((fun z : ℝ ↦ z + b) ⁻¹' s)) = _
  rw [Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right,
    abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha]

private lemma volume_shear_prod_eq_lintegral {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [SFinite μ] {a : ℝ} (ha : 0 < a) {f : β → ℝ} (hf : Measurable f)
    {B : Set β} (hB : MeasurableSet B) (lo hi : ℝ) :
    ((volume : Measure ℝ).prod μ)
        {q : ℝ × β | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ B ∧ a * q.1 + f q.2 ∈ Set.Icc lo hi} =
      (ENNReal.ofReal a)⁻¹ *
        ∫⁻ r in Set.Icc lo hi, μ {y : β | y ∈ B ∧ r - f y ∈ Set.Icc (0 : ℝ) a} := by
  let S : Set (ℝ × β) :=
    {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ B ∧ a * q.1 + f q.2 ∈ Set.Icc lo hi}
  have hS_meas : MeasurableSet S := (measurableSet_Icc.preimage measurable_fst).inter
    ((hB.preimage measurable_snd).inter (measurableSet_Icc.preimage
      ((measurable_const.mul measurable_fst).add (hf.comp measurable_snd))))
  rw [Measure.prod_apply_symm hS_meas]
  have hslice_y : ∀ y : β, volume ((fun x ↦ (x, y)) ⁻¹' S) = (ENNReal.ofReal a)⁻¹ *
      volume {r : ℝ | r ∈ Set.Icc lo hi ∧ y ∈ B ∧ r - f y ∈ Set.Icc (0 : ℝ) a} := fun y ↦ by
    rw [show (fun x ↦ (x, y)) ⁻¹' S = (fun x : ℝ ↦ a * x + f y) ⁻¹'
        {r : ℝ | r ∈ Set.Icc lo hi ∧ y ∈ B ∧ r - f y ∈ Set.Icc (0 : ℝ) a} by
      ext x; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨fun ⟨⟨hx0, hx1⟩, hy, hab⟩ ↦ ⟨hab, hy, by nlinarith, by nlinarith⟩,
        fun ⟨hab, hy, h0, h1⟩ ↦ ⟨⟨by nlinarith, by nlinarith⟩, hy, hab⟩⟩,
      volume_preimage_affine_pos ha]
  simp_rw [hslice_y]; rw [lintegral_const_mul' _ _ (by simp [ha])]
  let T : Set (ℝ × β) := {q | q.1 ∈ Set.Icc lo hi ∧ q.2 ∈ B ∧ q.1 - f q.2 ∈ Set.Icc (0 : ℝ) a}
  have hT_meas : MeasurableSet T := (measurableSet_Icc.preimage measurable_fst).inter
    ((hB.preimage measurable_snd).inter
      (measurableSet_Icc.preimage (measurable_fst.sub (hf.comp measurable_snd))))
  change (ENNReal.ofReal a)⁻¹ * ∫⁻ y : β, volume ((fun r ↦ (r, y)) ⁻¹' T) ∂μ = _
  rw [(Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := μ) hT_meas).symm.trans
      (Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := μ) hT_meas),
    lintegral_indicator_slice_ball μ measurableSet_Icc (fun r y ↦ Iff.rfl)]

private lemma volume_strip2_eq_lintegral_trapDensity {u₁ u₂ : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (a b : ℝ) : volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        u₁ * p.1 + u₂ * p.2 ∈ Set.Icc a b} =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (trapDensity u₁ u₂ t) := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  rw [Measure.volume_eq_prod,
    volume_shear_prod_eq_lintegral volume hu₁ (by fun_prop) measurableSet_Icc a b,
    ← lintegral_const_mul' _ _ (by simp [hu₁])]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [← ofReal_trapDensity_eq_volume hu₂ h12 t, ENNReal.ofReal_mul hu₁.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [hu₁]) ENNReal.ofReal_ne_top, one_mul]

private lemma integral_trapDensity_center {u₁ u₂ Δ : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (hΔ0 : 0 ≤ Δ) (hΔ2 : Δ ≤ u₂) :
    ∫ t in Set.Icc Δ (u₁ + u₂ - Δ), trapDensity u₁ u₂ t = 1 - Δ ^ 2 / (u₁ * u₂) := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  have hcont := continuous_trapDensity u₁ u₂
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable Δ u₂)
      ((hcont.intervalIntegrable u₂ u₁).trans (hcont.intervalIntegrable u₁ (u₁ + u₂ - Δ))),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable u₂ u₁)
      (hcont.intervalIntegrable u₁ (u₁ + u₂ - Δ))]
  have hp1 : ∫ t in Δ..u₂, trapDensity u₁ u₂ t = (u₂ ^ 2 - Δ ^ 2) / (2 * u₁ * u₂) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ t / (u₁ * u₂)) (fun t ht ↦ by
        rw [Set.uIcc_of_le hΔ2] at ht
        exact trapDensity_of_mem_Icc_left hu₂ h12 (hΔ0.trans ht.1) ht.2),
      intervalIntegral.integral_div, integral_id]; field_simp [hu₁.ne', hu₂.ne']
  have hp2 : ∫ t in u₂..u₁, trapDensity u₁ u₂ t = (u₁ - u₂) / u₁ := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 1 / u₁) (fun t ht ↦ by
        rw [Set.uIcc_of_le h12] at ht; exact trapDensity_of_mem_Icc_mid hu₂ h12 ht.1 ht.2),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hp3 : ∫ t in u₁..(u₁ + u₂ - Δ), trapDensity u₁ u₂ t =
      (u₂ ^ 2 - Δ ^ 2) / (2 * u₁ * u₂) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ (u₁ + u₂) / (u₁ * u₂) - t / (u₁ * u₂))
        (fun t ht ↦ by
          rw [Set.uIcc_of_le (by linarith)] at ht
          rw [trapDensity_of_mem_Icc_right hu₂ h12 ht.1 (by linarith [ht.2])]; ring),
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_id'.div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_id]
    field_simp [hu₁.ne', hu₂.ne']; ring
  rw [hp1, hp2, hp3]; field_simp [hu₁.ne', hu₂.ne']; ring

private lemma lintegral_trapDensity_le_center {u₀ u₁ u₂ : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁)
    (h10 : u₁ ≤ u₀) (hsum : u₀ < u₁ + u₂) (r : ℝ) :
    ∫⁻ t in Set.Icc (r - u₀) r, ENNReal.ofReal (trapDensity u₁ u₂ t) ≤
      ENNReal.ofReal (1 - (u₁ + u₂ - u₀) ^ 2 / (4 * u₁ * u₂)) := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  have hu₀ : 0 < u₀ := lt_of_lt_of_le hu₁ h10
  set Δ : ℝ := (u₁ + u₂ - u₀) / 2; set H : ℝ := Δ / (u₁ * u₂)
  have hΔ0 : 0 < Δ := by dsimp [Δ]; linarith
  have hΔ2 : Δ ≤ u₂ := by dsimp [Δ]; linarith
  set I : Set ℝ := Set.Icc (r - u₀) r; set I₀ : Set ℝ := Set.Icc Δ (u₁ + u₂ - Δ)
  have hI : IntegrableOn (trapDensity u₁ u₂) I volume :=
    (continuous_trapDensity u₁ u₂).continuousOn.integrableOn_Icc
  have hI₀ : IntegrableOn (trapDensity u₁ u₂) I₀ volume :=
    (continuous_trapDensity u₁ u₂).continuousOn.integrableOn_Icc
  have hpw : ∀ t, I.indicator (trapDensity u₁ u₂) t - I₀.indicator (trapDensity u₁ u₂) t ≤
      H * (I.indicator (fun _ ↦ (1 : ℝ)) t - I₀.indicator (fun _ ↦ (1 : ℝ)) t) := fun t ↦ by
    by_cases htI : t ∈ I <;> by_cases htI₀ : t ∈ I₀ <;> simp only [Set.indicator_of_mem,
      Set.indicator_of_notMem, htI, htI₀, not_false_eq_true, sub_self, mul_zero, le_rfl,
      sub_zero, mul_one, zero_sub, mul_neg, neg_le_neg_iff]
    · rcases (show t < Δ ∨ u₁ + u₂ - Δ < t by by_contra h; push Not at h; exact htI₀ ⟨h.1, h.2⟩)
        with hlt | hgt
      · exact max_le (by positivity) (le_trans (min_le_right _ _)
          (le_trans (min_le_left _ _) (div_le_div_of_nonneg_right hlt.le (by positivity))))
      · exact max_le (by positivity) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (div_le_div_of_nonneg_right (by linarith) (by positivity))))
    · exact le_trans (le_min (by dsimp [H]; rw [div_le_div_iff₀ (by positivity) hu₁]; nlinarith)
        (le_min (div_le_div_of_nonneg_right htI₀.1 (by positivity))
          (div_le_div_of_nonneg_right (by linarith [htI₀.2]) (by positivity)))) (le_max_right _ _)
  have h1_I : Integrable (I.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (by simp [I])).integrable_indicator measurableSet_Icc
  have h1_I₀ : Integrable (I₀.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const (by simp [I₀])).integrable_indicator measurableSet_Icc
  have hle_int := integral_mono_ae ((hI.integrable_indicator measurableSet_Icc).sub
    (hI₀.integrable_indicator measurableSet_Icc)) ((h1_I.sub h1_I₀).const_mul H)
    (Filter.Eventually.of_forall hpw)
  simp only [Pi.sub_apply] at hle_int
  rw [integral_sub (hI.integrable_indicator measurableSet_Icc)
      (hI₀.integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_const_mul, integral_sub h1_I h1_I₀, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, setIntegral_const, setIntegral_const, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one,
    show volume.real I = u₀ by
      simp [I, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hu₀.le],
    show volume.real I₀ = u₀ by
      simp [I₀, Measure.real, Real.volume_Icc, show u₁ + u₂ - Δ - Δ = u₀ by dsimp [Δ]; ring,
        ENNReal.toReal_ofReal hu₀.le], sub_self, mul_zero] at hle_int
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun t ↦ trapDensity_nonneg u₁ u₂ t)]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [integral_trapDensity_center hu₂ h12 hΔ0.le hΔ2,
      show 1 - Δ ^ 2 / (u₁ * u₂) = 1 - (u₁ + u₂ - u₀) ^ 2 / (4 * u₁ * u₂) by dsimp [Δ]; ring])

private lemma ball3D_algebraic_bound {u₀ u₁ u₂ : ℝ} (hu₂ : 0 < u₂) (h12 : u₂ ≤ u₁) (h01 : u₁ ≤ u₀)
    (hnorm : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) :
    1 - (u₁ + u₂ - u₀) ^ 2 / (4 * u₁ * u₂) ≤ Real.sqrt 2 * u₀ := by
  have hu₁ : 0 < u₁ := lt_of_lt_of_le hu₂ h12
  have hu₀ : 0 < u₀ := lt_of_lt_of_le hu₁ h01
  set s : ℝ := u₁ + u₂; set y : ℝ := Real.sqrt 2 * u₀
  have hy_sq : y ^ 2 = 2 * u₀ ^ 2 := by dsimp [y]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hy_pos : 0 < y := by positivity
  have h2y_pos : 0 < 2 * y - 1 := by nlinarith
  have hQ_mul : (2 * y - 1) * (2 * y * (s ^ 2 + u₀ ^ 2 - 1) - ((s + u₀) ^ 2 - 2)) =
      ((2 * y - 1) * s - u₀) ^ 2 + 2 * (y - 1) ^ 2 * (y ^ 2 + y - 1) := by nlinarith [hy_sq]
  have hQ_nn : 0 ≤ 2 * y * (s ^ 2 + u₀ ^ 2 - 1) - ((s + u₀) ^ 2 - 2) := by
    have h1 : 0 ≤ (2 * y - 1) * (2 * y * (s ^ 2 + u₀ ^ 2 - 1) - ((s + u₀) ^ 2 - 2)) := by
      rw [hQ_mul]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by nlinarith))
    nlinarith
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  have hnum : 1 - y ≤ (s - u₀) ^ 2 / (4 * u₁ * u₂) := by
    rw [le_div_iff₀ (by positivity),
      show 4 * u₁ * u₂ = 2 * (s ^ 2 + u₀ ^ 2 - 1) by dsimp [s]; linarith]
    nlinarith [show (s - u₀) ^ 2 = 2 * (s ^ 2 + u₀ ^ 2 - 1) - ((s + u₀) ^ 2 - 2) by ring]
  simpa [s, y] using hnum

private lemma volume_strip2_le_sqrt_two_mul {u₀ u₁ u₂ : ℝ} (hu₂ : 0 ≤ u₂) (h12 : u₂ ≤ u₁)
    (h01 : u₁ ≤ u₀) (hnorm : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1) (r : ℝ) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        u₁ * p.1 + u₂ * p.2 ∈ Set.Icc (r - u₀) r} ≤ ENNReal.ofReal (Real.sqrt 2 * u₀) := by
  have hu₀_pos : 0 < u₀ := by nlinarith
  by_cases hbig : 1 ≤ Real.sqrt 2 * u₀
  · have hsub : {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        u₁ * p.1 + u₂ * p.2 ∈ Set.Icc (r - u₀) r} ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
      fun p hp ↦ ⟨hp.1, hp.2.1⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simpa using ENNReal.ofReal_le_ofReal hbig
  · push Not at hbig
    have hu₀_sq_lt : u₀ ^ 2 < 1 / 2 := by
      have hnn : 0 ≤ Real.sqrt 2 * u₀ := by positivity
      have hsq : (Real.sqrt 2 * u₀) ^ 2 < 1 ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq; linarith
    have hu₂_pos : 0 < u₂ := by nlinarith
    rw [volume_strip2_eq_lintegral_trapDensity hu₂_pos h12]
    exact (lintegral_trapDensity_le_center hu₂_pos h12 h01 (by nlinarith) r).trans
      (ENNReal.ofReal_le_ofReal (ball3D_algebraic_bound hu₂_pos h12 h01 hnorm))

private def split3ToProd (k : Fin 3) : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (coordSplit3Equiv k).trans ((MeasurableEquiv.refl ℝ).prodCongr
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow))

private lemma measurePreserving_split3ToProd (k : Fin 3) : MeasurePreserving (split3ToProd k) :=
  (measurePreserving_coordSplit3Equiv k).trans ((MeasurePreserving.id volume).prod
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)))

private lemma split3ToProd_preimage_unitCube_inter_closedSet (k : Fin 3)
    (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    (split3ToProd k).symm ⁻¹' (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) =
      {q : ℝ × (ℝ × ℝ) | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
        q.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧ P.unitNormal k * q.1 +
          (P.unitNormal (k.succAbove 0) * q.2.1 + P.unitNormal (k.succAbove 1) * q.2.2) ∈
          Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2)} := by
  ext ⟨z, p⟩; let q2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]
  have heq : (split3ToProd k).symm (z, p) = insertCoord3 k z q2 := rfl
  have hinner : ⟪insertCoord3 k z q2, P.unitNormal⟫ = P.unitNormal k * z +
      (P.unitNormal (k.succAbove 0) * p.1 + P.unitNormal (k.succAbove 1) * p.2) := by
    rw [inner_insertCoord3]; simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, removeCoord3_apply, q2, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hcube : insertCoord3 k z q2 ∈ MeasureTheory.unitCubeIcc 3 ↔
      z ∈ Set.Icc (0 : ℝ) 1 ∧ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [MeasureTheory.mem_unitCubeIcc_iff, Fin.forall_iff_succAbove k]
    simp only [insertCoord3_apply_self, Fin.forall_fin_two, insertCoord3_apply_succAbove, q2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_prod]
  simp only [Set.mem_preimage, Set.mem_inter_iff, heq, hcube, Plank.mem_closedSet_iff, hinner,
    abs_le, Set.mem_ofPred_eq, Set.mem_Icc]
  exact ⟨fun ⟨⟨hz, hp⟩, h1, h2⟩ ↦ ⟨hz, hp, by linarith, by linarith⟩,
    fun ⟨hz, hp, h1, h2⟩ ↦ ⟨⟨hz, hp⟩, by linarith, by linarith⟩⟩

private lemma volume_unitCube_inter_closedSet_le_of_ordered (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (hu₂ : 0 ≤ P.unitNormal 2) (h12 : P.unitNormal 2 ≤ P.unitNormal 1)
    (h01 : P.unitNormal 1 ≤ P.unitNormal 0) :
    volume (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) ≤
      ENNReal.ofReal (Real.sqrt 2 * P.width) := by
  set u₀ := P.unitNormal 0; set u₁ := P.unitNormal 1; set u₂ := P.unitNormal 2
  have hnorm : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) P.norm_unitNormal
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [u₀, u₁, u₂, Real.norm_eq_abs, sq_abs] using h
  have hu₀_pos : 0 < u₀ := by nlinarith
  rw [← ((measurePreserving_split3ToProd 0).symm _).measure_preimage
      ((MeasureTheory.measurableSet_unitCubeIcc 3).inter
        P.measurableSet_closedSet).nullMeasurableSet,
    split3ToProd_preimage_unitCube_inter_closedSet 0 P, Measure.volume_eq_prod]
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ)))
      {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
        u₀ * q.1 + (u₁ * q.2.1 + u₂ * q.2.2) ∈
          Set.Icc (P.shift - P.width / 2) (P.shift + P.width / 2)} ≤ _
  rw [volume_shear_prod_eq_lintegral (volume : Measure (ℝ × ℝ)) hu₀_pos
    (f := fun p : ℝ × ℝ ↦ u₁ * p.1 + u₂ * p.2) (by fun_prop)
    (measurableSet_Icc.prod measurableSet_Icc)]
  refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Icc
    (g := fun _ ↦ ENNReal.ofReal (Real.sqrt 2 * u₀)) fun r _ ↦ ?_) _).trans ?_
  · rw [show {p : ℝ × ℝ | p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ∧
          r - (u₁ * p.1 + u₂ * p.2) ∈ Set.Icc (0 : ℝ) u₀} =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
          u₁ * p.1 + u₂ * p.2 ∈ Set.Icc (r - u₀) r} by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, by linarith, by linarith⟩⟩]
    exact volume_strip2_le_sqrt_two_mul hu₂ h12 h01 hnorm r
  · rw [setLIntegral_const, Real.volume_Icc,
      show P.shift + P.width / 2 - (P.shift - P.width / 2) = P.width by ring,
      ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ← mul_assoc, mul_comm (ENNReal.ofReal u₀)⁻¹,
      mul_assoc (ENNReal.ofReal (Real.sqrt 2)), mul_comm (ENNReal.ofReal u₀),
      ENNReal.inv_mul_cancel (by simp [hu₀_pos]) ENNReal.ofReal_ne_top, mul_one,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]

private noncomputable def signFlipEquiv (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 fun i ↦ s i * x i
  invFun x := WithLp.toLp 2 fun i ↦ s i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by ext i; rcases hs i with h | h <;> simp [h]
  right_inv x := by ext i; rcases hs i with h | h <;> simp [h]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin 3 ↦ s i * x i)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ s i * x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rcases hs i with h | h <;> simp [h]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 ↦ s i * x i)), norm_nonneg x]

private noncomputable def coordPermEquiv (σ : Equiv.Perm (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 fun i ↦ x (σ i)
  invFun x := WithLp.toLp 2 fun i ↦ x (σ.symm i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i : Fin 3 ↦ x (σ i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 3 ↦ x (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]; exact Equiv.sum_comp σ (fun i ↦ ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin 3 ↦ x (σ i))), norm_nonneg x]

private lemma exists_perm_antitone3 (a : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3), a (σ 2) ≤ a (σ 1) ∧ a (σ 1) ≤ a (σ 0) := by
  have hperm : ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → a k ≤ a j → a j ≤ a i →
      ∃ σ : Equiv.Perm (Fin 3), a (σ 2) ≤ a (σ 1) ∧ a (σ 1) ≤ a (σ 0) :=
    fun i j k hij hjk hik hkj hji ↦ ⟨Equiv.ofBijective ![i, j, k]
      (Finite.injective_iff_bijective.mp fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all),
      hkj, hji⟩
  by_cases h01 : a 1 ≤ a 0 <;> by_cases h12 : a 2 ≤ a 1 <;> by_cases h02 : a 2 ≤ a 0
  · exact hperm 0 1 2 (by decide) (by decide) (by decide) h12 h01
  · exact hperm 0 1 2 (by decide) (by decide) (by decide) h12 h01
  · exact hperm 0 2 1 (by decide) (by decide) (by decide) (le_of_not_ge h12) h02
  · exact hperm 2 0 1 (by decide) (by decide) (by decide) h01 (le_of_not_ge h02)
  · exact hperm 1 0 2 (by decide) (by decide) (by decide) h02 (le_of_not_ge h01)
  · exact hperm 1 2 0 (by decide) (by decide) (by decide) (le_of_not_ge h02) h12
  · exact hperm 1 0 2 (by decide) (by decide) (by decide) h02 (le_of_not_ge h01)
  · exact hperm 2 1 0 (by decide) (by decide) (by decide) (le_of_not_ge h01) (le_of_not_ge h12)

private lemma volume_inter_closedSet_affineIsometry (P : Plank (EuclideanSpace ℝ (Fin 3)))
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (c : EuclideanSpace ℝ (Fin 3))
    (hQ : MeasureTheory.unitCubeIcc 3 = (fun x ↦ c + U x) '' MeasureTheory.unitCubeIcc 3) :
    volume (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) =
      volume (MeasureTheory.unitCubeIcc 3 ∩
        ((P.mapLinearIsometryEquiv U).translate c).closedSet) := by
  let P' := (P.mapLinearIsometryEquiv U).translate c
  have hP_set : P'.closedSet = (fun x ↦ c + U x) '' P.closedSet := by
    rw [Plank.closedSet_translate, Plank.closedSet_mapLinearIsometryEquiv]
    ext y; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x, hx, by rw [hfx]; abel⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by rw [← h]; abel⟩⟩
  have hinj : Function.Injective (fun x ↦ c + U x) := fun x y h ↦ U.injective (add_left_cancel h)
  have himg : MeasureTheory.unitCubeIcc 3 ∩ P'.closedSet =
      c +ᵥ (U.symm ⁻¹' (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet)) := by
    rw [show MeasureTheory.unitCubeIcc 3 ∩ P'.closedSet =
        (fun x ↦ c + U x) '' (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) by
      rw [Set.image_inter hinj, ← hQ, ← hP_set]]
    ext y; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image,
      Set.mem_preimage]
    exact ⟨fun ⟨x, hx, h⟩ ↦ by rw [← h, neg_add_cancel_left, U.symm_apply_apply]; exact hx,
      fun hy ↦ ⟨U.symm (-c + y), hy, by rw [U.apply_symm_apply]; abel⟩⟩
  rw [himg, measure_vadd, U.symm.measurePreserving.measure_preimage
    ((MeasureTheory.measurableSet_unitCubeIcc 3).inter P.measurableSet_closedSet).nullMeasurableSet]

namespace Plank

/-- Open-vs-closed volume equality on $[0, 1]^3$: every spatial plank `P` satisfies
$\mathrm{vol}_3([0, 1]^3 \cap P^\circ) = \mathrm{vol}_3([0, 1]^3 \cap \overline{P})$. -/
theorem volume_unitCube_inter_openSet_eq_closedSet (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    volume (MeasureTheory.unitCubeIcc 3 ∩ P.openSet) =
      volume (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) := by
  have htube : MeasureTheory.unitCubeIcc 3 = coordTube3 0 (MeasureTheory.unitCubeIcc 2) := by
    ext x
    rw [MeasureTheory.mem_unitCubeIcc_iff, mem_coordTube3_iff, MeasureTheory.mem_unitCubeIcc_iff,
      Fin.forall_iff_succAbove 0]; simp
  rw [htube]
  exact P.volume_coordTube_inter_openSet_eq_closedSet 0 (MeasureTheory.measurableSet_unitCubeIcc 2)

/-- Keith Ball's (1986) 3D cube-slicing theorem for planks: every closed plank
$P \subset \mathbb{R}^3$ of width $w$ meets the unit cube $[0, 1]^3$ in Lebesgue volume at most
$\sqrt{2}\, w$. -/
theorem volume_unitCube_inter_closedSet_le_sqrt_two (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    volume (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) ≤
      ENNReal.ofReal (Real.sqrt 2 * P.width) := by
  let s : Fin 3 → ℝ := fun i ↦ if 0 ≤ P.unitNormal i then 1 else -1
  have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by dsimp [s]; split_ifs <;> simp
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ if 0 ≤ P.unitNormal i then 0 else 1
  let F := signFlipEquiv s hs
  let P₁ : Plank (EuclideanSpace ℝ (Fin 3)) := (P.mapLinearIsometryEquiv F).translate c
  have hQ_sign :
      MeasureTheory.unitCubeIcc 3 = (fun x ↦ c + F x) '' MeasureTheory.unitCubeIcc 3 := by
    ext y; refine ⟨fun hy ↦ ⟨F.symm (y - c), fun i ↦ ?_, by simp⟩, fun ⟨x, hx, h⟩ i ↦ ?_⟩
    · have hyi := (MeasureTheory.mem_unitCubeIcc_iff.mp hy) i
      change s i * (y i - c i) ∈ Set.Icc (0 : ℝ) 1; dsimp [s, c]; split_ifs
      · simpa using hyi
      · exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
    · subst h; have hxi := (MeasureTheory.mem_unitCubeIcc_iff.mp hx) i
      change c i + s i * x i ∈ Set.Icc (0 : ℝ) 1; dsimp [s, c]; split_ifs
      · simpa using hxi
      · exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
  have hu1_nonneg : ∀ i : Fin 3, 0 ≤ P₁.unitNormal i := fun i ↦ by
    rw [Plank.unitNormal_translate, Plank.unitNormal_mapLinearIsometryEquiv]
    change 0 ≤ s i * P.unitNormal i; dsimp [s]; split_ifs with h <;> linarith
  rcases exists_perm_antitone3 (fun i ↦ P₁.unitNormal i) with ⟨σ, h12, h01⟩
  let G := coordPermEquiv σ
  let P₂ : Plank (EuclideanSpace ℝ (Fin 3)) := (P₁.mapLinearIsometryEquiv G).translate 0
  have hQ_perm :
      MeasureTheory.unitCubeIcc 3 = (fun x ↦ 0 + G x) '' MeasureTheory.unitCubeIcc 3 := by
    ext y; simp only [zero_add]; exact ⟨fun hy ↦ ⟨G.symm y,
      fun i ↦ (MeasureTheory.mem_unitCubeIcc_iff.mp hy) (σ.symm i), G.apply_symm_apply y⟩,
      fun ⟨x, hx, h⟩ i ↦ by subst h; exact (MeasureTheory.mem_unitCubeIcc_iff.mp hx) (σ i)⟩
  have hP2_u : ∀ i : Fin 3, P₂.unitNormal i = P₁.unitNormal (σ i) := fun i ↦ by
    rw [Plank.unitNormal_translate, Plank.unitNormal_mapLinearIsometryEquiv]; rfl
  rw [volume_inter_closedSet_affineIsometry P F c hQ_sign,
    volume_inter_closedSet_affineIsometry P₁ G 0 hQ_perm, show P.width = P₂.width by simp [P₂, P₁]]
  exact volume_unitCube_inter_closedSet_le_of_ordered P₂
    (by rw [hP2_u]; exact hu1_nonneg (σ 2))
    (by rw [hP2_u, hP2_u]; exact h12) (by rw [hP2_u, hP2_u]; exact h01)

/-- Keith Ball's (1986) 3D cube-slicing bound for an open plank `P.openSet`. -/
theorem volume_unitCube_inter_openSet_le_sqrt_two (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    volume (MeasureTheory.unitCubeIcc 3 ∩ P.openSet) ≤
      ENNReal.ofReal (Real.sqrt 2 * P.width) :=
  P.volume_unitCube_inter_openSet_eq_closedSet.trans_le
    P.volume_unitCube_inter_closedSet_le_sqrt_two

/-- Real-valued Keith Ball (1986) 3D cube-slicing bound for a single closed plank. -/
theorem volume_real_unitCube_inter_closedSet_le_sqrt_two (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    volume.real (MeasureTheory.unitCubeIcc 3 ∩ P.closedSet) ≤ Real.sqrt 2 * P.width := by
  rw [Measure.real, ← ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg 2) P.width_nonneg)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top P.volume_unitCube_inter_closedSet_le_sqrt_two

/-- Real-valued Keith Ball (1986) 3D cube-slicing bound for a single open plank. -/
theorem volume_real_unitCube_inter_openSet_le_sqrt_two (P : Plank (EuclideanSpace ℝ (Fin 3))) :
    volume.real (MeasureTheory.unitCubeIcc 3 ∩ P.openSet) ≤ Real.sqrt 2 * P.width := by
  rw [Measure.real, P.volume_unitCube_inter_openSet_eq_closedSet, ← Measure.real]
  exact P.volume_real_unitCube_inter_closedSet_le_sqrt_two

/-- Real-valued Keith Ball (1986) 3D cube-slicing bound for a finite union of closed planks
intersecting any subset `S ⊆ [0, 1]^3`. -/
theorem volume_real_subset_unitCube_inter_closedUnion_le_sqrt_two
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ MeasureTheory.unitCubeIcc 3)
    (C : Finset (Plank (EuclideanSpace ℝ (Fin 3)))) :
    volume.real (S ∩ closedUnion C) ≤ Real.sqrt 2 * totalWidth C := by
  rw [show S ∩ closedUnion C = ⋃ P ∈ C, (S ∩ P.closedSet) by ext; simp [Plank.mem_closedUnion_iff],
    Plank.totalWidth_def, Finset.mul_sum]
  exact (measureReal_biUnion_finset_le C (fun P ↦ S ∩ P.closedSet)).trans
    (Finset.sum_le_sum fun P _ ↦ (measureReal_mono (Set.inter_subset_inter_left P.closedSet hS)
      (ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left))).trans
      P.volume_real_unitCube_inter_closedSet_le_sqrt_two)

/-- Real-valued Keith Ball (1986) 3D cube-slicing bound for a finite union of open planks
intersecting any subset `S ⊆ [0, 1]^3`. -/
theorem volume_real_subset_unitCube_inter_openUnion_le_sqrt_two
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : S ⊆ MeasureTheory.unitCubeIcc 3)
    (C : Finset (Plank (EuclideanSpace ℝ (Fin 3)))) :
    volume.real (S ∩ openUnion C) ≤ Real.sqrt 2 * totalWidth C :=
  (measureReal_mono (Set.inter_subset_inter_right S (openUnion_subset_closedUnion C))
    (ne_top_of_le_ne_top (by simp) (measure_mono (Set.inter_subset_left.trans hS)))).trans
    (volume_real_subset_unitCube_inter_closedUnion_le_sqrt_two hS C)

/-- The centered diagonal 3D plank with unit normal $(1/\sqrt{2}, 1/\sqrt{2}, 0)$, shift
$1/\sqrt{2}$, and positive width `w`. -/
noncomputable def diagPlank3 (w : ℝ) (hw : 0 < w) : Plank (EuclideanSpace ℝ (Fin 3)) :=
  Plank.ofUnitNormal (WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0])
    (by
      have hsq : ‖WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, (0 : ℝ)]‖ ^ 2 = 1 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, (0 : ℝ)])])
    w hw (1 / Real.sqrt 2)

@[simp] lemma width_diagPlank3 (w : ℝ) (hw : 0 < w) : (diagPlank3 w hw).width = w :=
  Plank.width_ofUnitNormal _ _ _ _ _

@[simp] lemma unitNormal_diagPlank3 (w : ℝ) (hw : 0 < w) :
    (diagPlank3 w hw).unitNormal = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] :=
  Plank.unitNormal_ofUnitNormal _ _ _ _ _

@[simp] lemma shift_diagPlank3 (w : ℝ) (hw : 0 < w) : (diagPlank3 w hw).shift = 1 / Real.sqrt 2 :=
  Plank.shift_ofUnitNormal _ _ _ _ _

/-- Sharpness of Keith Ball's 3D constant $\sqrt{2}$: the centered diagonal plank `diagPlank3 w hw`
of width $w \in (0, \sqrt{2}]$ meets $[0, 1]^3$ in exact volume $\sqrt{2}\, w - w^2 / 2$. -/
theorem volume_real_unitCube_inter_closedSet_diagPlank3 {w : ℝ} (hw : 0 < w)
    (hw_le : w ≤ Real.sqrt 2) :
    volume.real (MeasureTheory.unitCubeIcc 3 ∩ (diagPlank3 w hw).closedSet) =
      Real.sqrt 2 * w - w ^ 2 / 2 := by
  set u : ℝ := 1 / Real.sqrt 2
  have hu_pos : 0 < u := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let S2 : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    u * p.1 + u * p.2 ∈ Set.Icc (u - w / 2) (u + w / 2)}
  have hA_eq : (split3ToProd 2).symm ⁻¹'
      (MeasureTheory.unitCubeIcc 3 ∩ (diagPlank3 w hw).closedSet) = Set.Icc (0 : ℝ) 1 ×ˢ S2 := by
    rw [split3ToProd_preimage_unitCube_inter_closedSet 2]
    ext ⟨z, p⟩; simp only [unitNormal_diagPlank3, shift_diagPlank3, width_diagPlank3,
      S2, Set.mem_ofPred_eq, Set.mem_prod]
    change (z ∈ Set.Icc (0 : ℝ) 1 ∧ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) ∧
      0 * z + (u * p.1 + u * p.2) ∈ Set.Icc (u - w / 2) (u + w / 2)) ↔ _
    rw [zero_mul, zero_add]; tauto
  have hvol_S2 : volume S2 = ENNReal.ofReal (Real.sqrt 2 * w - w ^ 2 / 2) := by
    rw [volume_strip2_eq_lintegral_trapDensity hu_pos le_rfl]
    set Δ : ℝ := u - w / 2
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h2u : 2 * u = Real.sqrt 2 := by dsimp [u]; field_simp [hne]; nlinarith [hsq2]
    rw [show u + w / 2 = u + u - Δ by dsimp [Δ]; ring, ← ofReal_integral_eq_lintegral_ofReal
      (continuous_trapDensity u u).continuousOn.integrableOn_Icc
      (Filter.Eventually.of_forall fun t ↦ trapDensity_nonneg u u t),
      integral_trapDensity_center hu_pos le_rfl (by dsimp [Δ]; linarith) (by dsimp [Δ]; linarith)]
    congr 1; dsimp [Δ]; rw [show u * u = 1 / 2 by dsimp [u]; field_simp [hne]; nlinarith [hsq2]]
    nlinarith [h2u, hsq2]
  rw [Measure.real, ← ((measurePreserving_split3ToProd 2).symm _).measure_preimage
      ((MeasureTheory.measurableSet_unitCubeIcc 3).inter
        (diagPlank3 w hw).measurableSet_closedSet).nullMeasurableSet,
    hA_eq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp [hvol_S2, ENNReal.toReal_ofReal (show 0 ≤ Real.sqrt 2 * w - w ^ 2 / 2 by nlinarith)]

/-- Asymptotic sharpness limit as $w \to 0^+$: the normalized intersection volume
$\mathrm{vol}_3([0, 1]^3 \cap \overline{P_w}) / w$ for `diagPlank3` converges to $\sqrt{2}$ along
`𝓝[>] 0`. -/
theorem tendsto_volume_real_unitCube_inter_closedSet_diagPlank3_div :
    Filter.Tendsto
      (fun w : ℝ ↦ if hw : 0 < w then
        volume.real (MeasureTheory.unitCubeIcc 3 ∩ (diagPlank3 w hw).closedSet) / w else 0)
      (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  have hev : (fun w : ℝ ↦ if hw : 0 < w then
        volume.real (MeasureTheory.unitCubeIcc 3 ∩ (diagPlank3 w hw).closedSet) / w
      else 0) =ᶠ[𝓝[>] 0]
      fun w : ℝ ↦ Real.sqrt 2 - w / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] with w hw
    rcases hw with ⟨hw0, hw2⟩
    simp only [hw0, ↓reduceDIte, volume_real_unitCube_inter_closedSet_diagPlank3 hw0 hw2.le]
    field_simp [hw0.ne']
  refine Filter.Tendsto.congr' hev.symm ?_
  have hcont : Continuous fun w : ℝ ↦ Real.sqrt 2 - w / 2 := by fun_prop
  simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds

end Plank
end Ball3D
end Convex
