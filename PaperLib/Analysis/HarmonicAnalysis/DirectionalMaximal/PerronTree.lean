module

public import PaperLib.Analysis.DirectionalMaximal.Defs
public import PaperLib.Analysis.DirectionalMaximal.Lacunary
public import PaperLib.Analysis.DirectionalMaximal.PerronCapacity
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.HarmonicAnalysis.DirectionalMaximal.Bateman
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generalized Perron Trees and Hare–Rönning $L^p$ Unboundedness

This module formalizes the Hare–Rönning generalized Perron tree level-set estimate (1998) and
derives its consequences for directional maximal operators associated with slope sets of finite
Perron capacity or uniformly bounded Perron ratios:

* `PaperLib.MeasureTheory.isDirectionalMaximalBounded_top_slopes`,
  `PaperLib.MeasureTheory.not_isDirectionalMaximalBounded_singleton_one`: endpoint sharpness
  results showing `L^∞(ℝ²)` boundedness for arbitrary slope sets and failure of `L¹(ℝ²)`
  boundedness even for singletons.
* `PaperLib.MeasureTheory.hareRonning_perronTree_levelSet`: generalized Perron tree level-set
  measure estimate `|X| ≤ C * (α ^ (2 * N) + G_U * (1 - α)) * |{M_U 1_X > 1 / 4}|` for
  `2 ^ N`-element finite slope sets (`N ≥ 1`) and `α ∈ [1 - ε₀, 1)`.
* `PaperLib.MeasureTheory.hareRonning_lp_lower_bound`,
  `PaperLib.MeasureTheory.hareRonning_not_isDirectionalMaximalBounded_of_perronCapacity_lt_top`,
  `PaperLib.MeasureTheory.hareRonning_not_isDirectionalMaximalBounded_of_seq`: quantitative
  `L^p(ℝ²)` lower bounds and `L^p(ℝ²)` unboundedness (`1 < p < ∞`).
* `PaperLib.MeasureTheory.hareRonning_not_isFinitelyLacunary_of_perronCapacity_lt_top`,
  `PaperLib.MeasureTheory.hareRonning_hasKakeyaBlow_of_perronCapacity_lt_top`: corollaries (via
  Bateman's characterization) showing that `perronCapacity Ω < ⊤` precludes finite lacunarity and
  produces Kakeya blows.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Endpoint sharpness results -/

/-- Sharpness of `p < ⊤`: for every slope set `Ω ⊆ ℝ` (including `Set.univ`), the slope-based
directional maximal operator is bounded on `L^∞(ℝ²)`. -/
theorem isDirectionalMaximalBounded_top_slopes (Ω : Set ℝ) :
    IsDirectionalMaximalBounded Ω ⊤ := by
  rw [isDirectionalMaximalBounded_iff_angleBounded]
  exact isDirectionalMaximalAngleBounded_top (slopeToAngle '' Ω)

/-- Sharpness of `1 < p`: for every real slope `s : ℝ`, the singleton directional maximal operator
`directionalMaximalOp {s}` is unbounded on `L¹(ℝ²)`. -/
theorem not_isDirectionalMaximalBounded_singleton_one (s : ℝ) :
    ¬ IsDirectionalMaximalBounded {s} 1 := by
  rw [isDirectionalMaximalBounded_iff_angleBounded, Set.image_singleton]
  exact not_isDirectionalMaximalAngleBounded_singleton_one (slopeToAngle s)
    (slopeToAngle_nonneg s) (slopeToAngle_lt_pi s)

/-! ### Coordinate equivalence and planar area helpers on `ℝ × ℝ` -/

private noncomputable def prodToE2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodToE2_apply_zero (p : ℝ × ℝ) : prodToE2 p 0 = p.1 := by rfl

private lemma prodToE2_apply_one (p : ℝ × ℝ) : prodToE2 p 1 = p.2 := by rfl

private lemma measurePreserving_prodToE2 :
    MeasurePreserving prodToE2 volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

private lemma measurableSet_prodToE2_image {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (prodToE2 '' S) := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact hS.preimage prodToE2.symm.measurable

private lemma volume_prodToE2_image {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume (prodToE2 '' S) = volume S := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  exact measurePreserving_prodToE2.symm.measure_preimage hS.nullMeasurableSet

private lemma measurableSet_trapezoid (a b m₁ m₂ q₁ q₂ : ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (m₁ * p.1 + q₁) (m₂ * p.1 + q₂)} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | a ≤ p.1} :=
    measurableSet_le measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × ℝ | m₁ * p.1 + q₁ ≤ p.2} :=
    measurableSet_le ((measurable_const.mul measurable_fst).add measurable_const) measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ m₂ * p.1 + q₂} :=
    measurableSet_le measurable_snd ((measurable_const.mul measurable_fst).add measurable_const)
  have heq : {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (m₁ * p.1 + q₁) (m₂ * p.1 + q₂)} =
      ({p : ℝ × ℝ | a ≤ p.1} ∩ {p | p.1 ≤ b}) ∩
        ({p | m₁ * p.1 + q₁ ≤ p.2} ∩ {p | p.2 ≤ m₂ * p.1 + q₂}) := by
    ext p
    simp [Set.mem_Icc, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private lemma volume_trapezoid {a b m₁ m₂ q₁ q₂ : ℝ} (hab : a ≤ b)
    (hle : ∀ t ∈ Set.Icc a b, m₁ * t + q₁ ≤ m₂ * t + q₂) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (m₁ * p.1 + q₁) (m₂ * p.1 + q₂)} =
      ENNReal.ofReal ((b - a) * (((m₂ * a + q₂) - (m₁ * a + q₁)) +
        ((m₂ * b + q₂) - (m₁ * b + q₁))) / 2) := by
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (m₁ * p.1 + q₁) (m₂ * p.1 + q₂)}
  set f : ℝ → ℝ := fun t ↦ (m₂ - m₁) * t + (q₂ - q₁)
  have hprod : volume S = ∫⁻ t in Set.Icc a b, ENNReal.ofReal (f t) ∂volume := by
    rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_trapezoid a b m₁ m₂ q₁ q₂),
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Icc a b
    · rw [indicator_of_mem ht]
      have hpre : Prod.mk t ⁻¹' S = Set.Icc (m₁ * t + q₁) (m₂ * t + q₂) := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_Icc]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
      rw [hpre, Real.volume_Icc]
      congr 1
      dsimp only [f]
      ring
    · rw [indicator_of_notMem ht]
      have hpre : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1
      rw [hpre, measure_empty]
  have hf_cont : Continuous f := (continuous_const.mul continuous_id).add continuous_const
  have hf_int : IntegrableOn f (Set.Icc a b) volume := hf_cont.integrableOn_Icc
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] f :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      change 0 ≤ (m₂ - m₁) * t + (q₂ - q₁)
      linarith [hle t ht]
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (m₂ - m₁) * t) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ q₂ - q₁) volume a b :=
    continuous_const.intervalIntegrable a b
  change (∫ t in a..b, (m₂ - m₁) * t + (q₂ - q₁)) = _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma measurableSet_openParallelogram (a b s q₁ q₂ : ℝ) :
    MeasurableSet {p : ℝ × ℝ |
      p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (s * p.1 + q₁) (s * p.1 + q₂)} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | a < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < b} :=
    measurableSet_lt measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × ℝ | s * p.1 + q₁ < p.2} :=
    measurableSet_lt ((measurable_const.mul measurable_fst).add measurable_const) measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 < s * p.1 + q₂} :=
    measurableSet_lt measurable_snd ((measurable_const.mul measurable_fst).add measurable_const)
  have heq : {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (s * p.1 + q₁) (s * p.1 + q₂)} =
      ({p : ℝ × ℝ | a < p.1} ∩ {p | p.1 < b}) ∩
        ({p | s * p.1 + q₁ < p.2} ∩ {p | p.2 < s * p.1 + q₂}) := by
    ext p
    simp [Set.mem_Ioo, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private lemma volume_openParallelogram {a b s q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (s * p.1 + q₁) (s * p.1 + q₂)} =
      ENNReal.ofReal ((b - a) * (q₂ - q₁)) := by
  set S : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo (s * p.1 + q₁) (s * p.1 + q₂)}
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_openParallelogram a b s q₁ q₂)]
  have hcongr : ∫⁻ t, volume (Prod.mk t ⁻¹' S) ∂volume =
      ∫⁻ t, (Set.Ioo a b).indicator (fun _ ↦ ENNReal.ofReal (q₂ - q₁)) t ∂volume := by
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioo a b
    · rw [indicator_of_mem ht]
      have hpre : Prod.mk t ⁻¹' S = Set.Ioo (s * t + q₁) (s * t + q₂) := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_Ioo]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
      rw [hpre, Real.volume_Ioo]
      congr 1
      ring
    · rw [indicator_of_notMem ht]
      have hpre : Prod.mk t ⁻¹' S = ∅ := by
        ext y
        simp only [S, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1
      rw [hpre, measure_empty]
  rw [hcongr, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hq)]
  congr 1
  ring

private lemma volume_closedParallelogram {a b s q₁ q₂ : ℝ} (hab : a ≤ b) (hq : q₁ ≤ q₂) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc (s * p.1 + q₁) (s * p.1 + q₂)} =
      ENNReal.ofReal ((b - a) * (q₂ - q₁)) := by
  rw [volume_trapezoid hab (fun _ _ ↦ by linarith)]
  congr 1
  ring

private noncomputable def perronScaleMap (α : ℝ) (hα : α ≠ 0) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (1 - α + α * p.1, α * p.2)
  invFun q := (α⁻¹ * (q.1 - (1 - α)), α⁻¹ * q.2)
  left_inv p := by
    ext <;> dsimp
    · field_simp [hα]; ring
    · field_simp [hα]
  right_inv q := by
    ext <;> dsimp
    · field_simp [hα]; ring
    · field_simp [hα]
  measurable_toFun :=
    (measurable_const.add (measurable_const.mul measurable_fst)).prodMk
      (measurable_const.mul measurable_snd)
  measurable_invFun :=
    (measurable_const.mul (measurable_fst.sub measurable_const)).prodMk
      (measurable_const.mul measurable_snd)

private lemma volume_perronScaleMap_image {α : ℝ} (hα : 0 < α) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) :
    volume (perronScaleMap α hα.ne' '' S) = ENNReal.ofReal (α ^ 2) * volume S := by
  let f : ℝ → ℝ := fun t ↦ α⁻¹ * (t + -(1 - α))
  let g : ℝ → ℝ := fun y ↦ α⁻¹ * y
  have hf_meas : Measurable f := measurable_const.mul (measurable_id.add_const _)
  have hg_meas : Measurable g := measurable_const.mul measurable_id
  have hsymm : (perronScaleMap α hα.ne').symm = Prod.map f g := by
    ext q <;> simp [perronScaleMap, f, g, sub_eq_add_neg]
  have hpre : perronScaleMap α hα.ne' '' S = Prod.map f g ⁻¹' S := by
    rw [MeasurableEquiv.image_eq_preimage_symm, hsymm]
  have hmap_f : Measure.map f volume = ENNReal.ofReal α • volume := by
    have hfm1 : Measurable (fun u : ℝ ↦ α⁻¹ * u) := measurable_const.mul measurable_id
    have hfm2 : Measurable (fun t : ℝ ↦ t + -(1 - α)) := measurable_id.add_const _
    have hcomp : f = (fun u ↦ α⁻¹ * u) ∘ (fun t ↦ t + -(1 - α)) := rfl
    rw [hcomp, ← Measure.map_map hfm1 hfm2]
    have h1 : Measure.map (fun t : ℝ ↦ t + -(1 - α)) volume = volume :=
      (MeasureTheory.measurePreserving_add_right volume (-(1 - α))).map_eq
    rw [h1]
    have h2 : Measure.map (fun u : ℝ ↦ α⁻¹ * u) volume = ENNReal.ofReal |α⁻¹⁻¹| • volume :=
      Real.map_volume_mul_left (inv_ne_zero hα.ne')
    rwa [inv_inv, abs_of_pos hα] at h2
  have hmap_g : Measure.map g volume = ENNReal.ofReal α • volume := by
    have h2 : Measure.map (fun y : ℝ ↦ α⁻¹ * y) volume = ENNReal.ofReal |α⁻¹⁻¹| • volume :=
      Real.map_volume_mul_left (inv_ne_zero hα.ne')
    rwa [inv_inv, abs_of_pos hα] at h2
  rw [hpre, ← Measure.map_apply (hf_meas.prodMap hg_meas) hS, Measure.volume_eq_prod,
    ← Measure.map_prod_map volume volume hf_meas hg_meas, hmap_f, hmap_g,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul hα.le, ← sq]
  rfl

/-! ### Recursive generalized Perron tree on `ℝ × ℝ` -/

private noncomputable def perronShift :
    (M : ℕ) → (Fin (2 ^ M + 1) → ℝ) → ℝ → (Fin (2 ^ M) → ℝ)
  | 0, _, _ => fun _ ↦ 0
  | M + 1, v, α =>
    let hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
    let v_even : Fin (2 ^ M + 1) → ℝ := fun i ↦ v ⟨2 * i.1, by omega⟩
    let c' := perronShift M v_even α
    fun j ↦
      let r : Fin (2 ^ M) := ⟨j.1 / 2, by omega⟩
      if j.1 % 2 = 0 then
        (1 - α) * v ⟨2 * r.1, by omega⟩ + α * c' r
      else
        (1 - α) * v ⟨2 * r.1 + 2, by omega⟩ + α * c' r

private lemma perronShift_even (M : ℕ) (v : Fin (2 ^ (M + 1) + 1) → ℝ) (α : ℝ)
    (r : Fin (2 ^ M)) :
    perronShift (M + 1) v α ⟨2 * r.1, by rw [pow_succ']; omega⟩ =
      (1 - α) * v ⟨2 * r.1, by rw [pow_succ']; omega⟩ +
        α * perronShift M (fun i ↦ v ⟨2 * i.1, by rw [pow_succ']; omega⟩) α r := by
  have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
  dsimp only [perronShift]
  have hmod : (2 * r.1) % 2 = 0 := by omega
  have hdiv : (⟨(2 * r.1) / 2, by omega⟩ : Fin (2 ^ M)) = r := Fin.ext (by dsimp; omega)
  simp only [hmod, ↓reduceIte, hdiv]
  congr 2
  exact congrArg v (Fin.ext (by dsimp; omega))

private lemma perronShift_odd (M : ℕ) (v : Fin (2 ^ (M + 1) + 1) → ℝ) (α : ℝ)
    (r : Fin (2 ^ M)) :
    perronShift (M + 1) v α ⟨2 * r.1 + 1, by rw [pow_succ']; omega⟩ =
      (1 - α) * v ⟨2 * r.1 + 2, by rw [pow_succ']; omega⟩ +
        α * perronShift M (fun i ↦ v ⟨2 * i.1, by rw [pow_succ']; omega⟩) α r := by
  have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
  dsimp only [perronShift]
  have hmod : (2 * r.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin (2 ^ M)) = r := Fin.ext (by dsimp; omega)
  simp only [hmod, ↓reduceIte, hdiv]
  congr 2
  exact congrArg v (Fin.ext (by dsimp; omega))

private lemma monotone_perronShift :
    ∀ (M : ℕ) (v : Fin (2 ^ M + 1) → ℝ) (α : ℝ),
      StrictMono v → 0 ≤ α → α ≤ 1 → Monotone (perronShift M v α)
  | 0, _, _, _, _, _ => fun _ _ _ ↦ le_rfl
  | M + 1, v, α, hv, hα0, hα1 => by
    intro i j hij
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
    let v_even : Fin (2 ^ M + 1) → ℝ := fun k ↦ v ⟨2 * k.1, by omega⟩
    have hv_even : StrictMono v_even := fun k₁ k₂ hk ↦
      hv (Fin.mk_lt_mk.2 (by omega))
    have hc' : Monotone (perronShift M v_even α) :=
      monotone_perronShift M v_even α hv_even hα0 hα1
    change (if i.1 % 2 = 0 then (1 - α) * v ⟨2 * (i.1 / 2), by omega⟩ +
        α * perronShift M v_even α ⟨i.1 / 2, by omega⟩
      else (1 - α) * v ⟨2 * (i.1 / 2) + 2, by omega⟩ +
        α * perronShift M v_even α ⟨i.1 / 2, by omega⟩) ≤
      (if j.1 % 2 = 0 then (1 - α) * v ⟨2 * (j.1 / 2), by omega⟩ +
        α * perronShift M v_even α ⟨j.1 / 2, by omega⟩
      else (1 - α) * v ⟨2 * (j.1 / 2) + 2, by omega⟩ +
        α * perronShift M v_even α ⟨j.1 / 2, by omega⟩)
    have hr : (⟨i.1 / 2, by omega⟩ : Fin (2 ^ M)) ≤ ⟨j.1 / 2, by omega⟩ :=
      Fin.mk_le_mk.2 (Nat.div_le_div_right (Fin.le_def.1 hij))
    have hc_le := hc' hr
    have hij_nat : i.1 ≤ j.1 := Fin.le_def.1 hij
    split_ifs with hi hj hj
    · have hv_le : v ⟨2 * (i.1 / 2), by omega⟩ ≤ v ⟨2 * (j.1 / 2), by omega⟩ :=
        hv.monotone (Fin.mk_le_mk.2 (by omega))
      nlinarith
    · have hv_le : v ⟨2 * (i.1 / 2), by omega⟩ ≤ v ⟨2 * (j.1 / 2) + 2, by omega⟩ :=
        hv.monotone (Fin.mk_le_mk.2 (by omega))
      nlinarith
    · have hv_le : v ⟨2 * (i.1 / 2) + 2, by omega⟩ ≤ v ⟨2 * (j.1 / 2), by omega⟩ :=
        hv.monotone (Fin.mk_le_mk.2 (by omega))
      nlinarith
    · have hv_le : v ⟨2 * (i.1 / 2) + 2, by omega⟩ ≤ v ⟨2 * (j.1 / 2) + 2, by omega⟩ :=
        hv.monotone (Fin.mk_le_mk.2 (by omega))
      nlinarith

private def perronTri (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc (a * p.1 - c) (b * p.1 - c)}

private noncomputable def perronTreeProd (M : ℕ) (v : Fin (2 ^ M + 1) → ℝ) (α : ℝ) :
    Set (ℝ × ℝ) :=
  ⋃ j : Fin (2 ^ M), perronTri (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (perronShift M v α j)

private lemma measurableSet_perronTri (a b c : ℝ) : MeasurableSet (perronTri a b c) := by
  simpa [perronTri, sub_eq_add_neg] using measurableSet_trapezoid 0 1 a b (-c) (-c)

private lemma measurableSet_perronTreeProd (M : ℕ) (v : Fin (2 ^ M + 1) → ℝ) (α : ℝ) :
    MeasurableSet (perronTreeProd M v α) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_perronTri _ _ _

private lemma perronTri_pair_excess {a m b c' α : ℝ} (ham : a < m) (hmb : m < b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    let cL := (1 - α) * a + α * c'
    let cR := (1 - α) * b + α * c'
    let C := perronScaleMap α hα0.ne' '' perronTri a b c'
    perronTri a m cL ⊆ C ∪
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (a * p.1 - cL) (m * p.1 - cL)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (b - m)) ∧
          p.2 ∈ Set.Icc (b * p.1 - cR) (m * p.1 - cL)}) ∧
    perronTri m b cR ⊆ C ∪
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (m * p.1 - cR) (b * p.1 - cR)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (m - a)) ∧
          p.2 ∈ Set.Icc (m * p.1 - cR) (a * p.1 - cL)}) ∧
    volume
      (({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (a * p.1 - cL) (m * p.1 - cL)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (b - m)) ∧
          p.2 ∈ Set.Icc (b * p.1 - cR) (m * p.1 - cL)}) ∪
       ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (m * p.1 - cR) (b * p.1 - cR)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (m - a)) ∧
          p.2 ∈ Set.Icc (m * p.1 - cR) (a * p.1 - cL)})) ≤
      ENNReal.ofReal ((1 - α) ^ 2 / 2 * ((m - a) / (b - m) + (b - m) / (m - a)) * (b - a)) := by
  intro cL cR C
  have hC_eq : C = {p : ℝ × ℝ |
      p.1 ∈ Set.Icc (1 - α) 1 ∧ p.2 ∈ Set.Icc (a * p.1 - cL) (b * p.1 - cR)} := by
    ext ⟨t, y⟩
    simp only [C, mem_image, perronScaleMap, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      perronTri, mem_Icc, Prod.mk.injEq, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨t', y'⟩, ⟨⟨ht0, ht1⟩, hy1, hy2⟩, rfl, rfl⟩
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩⟩
      · change a * (1 - α + α * t') - ((1 - α) * a + α * c') ≤ α * y'
        nlinarith
      · change α * y' ≤ b * (1 - α + α * t') - ((1 - α) * b + α * c')
        nlinarith
    · rintro ⟨⟨ht_lo, ht_hi⟩, hy_lo, hy_hi⟩
      refine ⟨(α⁻¹ * (t - (1 - α)), α⁻¹ * y), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
      · dsimp only
        exact mul_nonneg (inv_nonneg.mpr hα0.le) (by linarith)
      · dsimp only
        rw [← div_eq_inv_mul, div_le_one hα0]
        linarith
      · dsimp only
        refine le_of_mul_le_mul_left ?_ hα0
        have h1 : α * (a * (α⁻¹ * (t - (1 - α))) - c') = a * t - cL := by
          dsimp only [cL]; field_simp [hα0.ne']; ring
        have h2 : α * (α⁻¹ * y) = y := by field_simp [hα0.ne']
        rw [h1, h2]
        exact hy_lo
      · dsimp only
        refine le_of_mul_le_mul_left ?_ hα0
        have h1 : α * (α⁻¹ * y) = y := by field_simp [hα0.ne']
        have h2 : α * (b * (α⁻¹ * (t - (1 - α))) - c') = b * t - cR := by
          dsimp only [cR]; field_simp [hα0.ne']; ring
        rw [h1, h2]
        exact hy_hi
      · field_simp [hα0.ne']; ring
      · field_simp [hα0.ne']
  have hwm : 0 < m - a := sub_pos.mpr ham
  have hmw : 0 < b - m := sub_pos.mpr hmb
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hc_diff : cR - cL = (1 - α) * (b - a) := by dsimp only [cR, cL]; ring
  set tL : ℝ := (1 - α) * (b - a) / (b - m)
  set tR : ℝ := (1 - α) * (b - a) / (m - a)
  have htL_ge : 1 - α ≤ tL := by
    rw [le_div_iff₀ hmw]
    nlinarith
  have htR_ge : 1 - α ≤ tR := by
    rw [le_div_iff₀ hwm]
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, y⟩ ⟨⟨ht0, ht1⟩, hy_lo, hy_hi⟩
    by_cases ht_cut : t ≤ 1 - α
    · exact Or.inr (Or.inl ⟨⟨ht0, ht_cut⟩, hy_lo, hy_hi⟩)
    · have ht_gt : 1 - α < t := not_le.mp ht_cut
      by_cases hy_C : y ≤ b * t - cR
      · exact Or.inl (hC_eq.symm ▸ ⟨⟨ht_gt.le, ht1⟩, hy_lo, hy_C⟩)
      · have hy_gt : b * t - cR < y := not_le.mp hy_C
        have ht_le : t ≤ tL := by
          rw [le_div_iff₀ hmw]
          nlinarith
        exact Or.inr (Or.inr ⟨⟨ht_gt.le, ht_le⟩, hy_gt.le, hy_hi⟩)
  · rintro ⟨t, y⟩ ⟨⟨ht0, ht1⟩, hy_lo, hy_hi⟩
    by_cases ht_cut : t ≤ 1 - α
    · exact Or.inr (Or.inl ⟨⟨ht0, ht_cut⟩, hy_lo, hy_hi⟩)
    · have ht_gt : 1 - α < t := not_le.mp ht_cut
      by_cases hy_C : a * t - cL ≤ y
      · exact Or.inl (hC_eq.symm ▸ ⟨⟨ht_gt.le, ht1⟩, hy_C, hy_hi⟩)
      · have hy_lt : y < a * t - cL := not_le.mp hy_C
        have ht_le : t ≤ tR := by
          rw [le_div_iff₀ hwm]
          nlinarith
        exact Or.inr (Or.inr ⟨⟨ht_gt.le, ht_le⟩, hy_lo, hy_lt.le⟩)
  · set A₁ : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (a * p.1 - cL) (m * p.1 - cL)}
    set A₂ : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Set.Icc (1 - α) tL ∧ p.2 ∈ Set.Icc (b * p.1 - cR) (m * p.1 - cL)}
    set B₁ : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (m * p.1 - cR) (b * p.1 - cR)}
    set B₂ : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Set.Icc (1 - α) tR ∧ p.2 ∈ Set.Icc (m * p.1 - cR) (a * p.1 - cL)}
    have hA₁ : volume A₁ = ENNReal.ofReal ((1 - α) ^ 2 / 2 * (m - a)) := by
      have hA₁_eq : A₁ = {p : ℝ × ℝ |
          p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (a * p.1 + -cL) (m * p.1 + -cL)} := by
        ext p; simp only [A₁, sub_eq_add_neg]
      rw [hA₁_eq, volume_trapezoid h1α.le (fun t ht ↦ by nlinarith [ht.1])]
      congr 1; ring
    have hA₂ : volume A₂ = ENNReal.ofReal ((1 - α) ^ 2 / 2 * ((m - a) ^ 2 / (b - m))) := by
      have hA₂_eq : A₂ = {p : ℝ × ℝ |
          p.1 ∈ Set.Icc (1 - α) tL ∧ p.2 ∈ Set.Icc (b * p.1 + -cR) (m * p.1 + -cL)} := by
        ext p; simp only [A₂, sub_eq_add_neg]
      rw [hA₂_eq, volume_trapezoid htL_ge (fun t ht ↦ by
        have ht' : t * (b - m) ≤ (1 - α) * (b - a) := (le_div_iff₀ hmw).mp ht.2
        nlinarith)]
      congr 1
      dsimp only [tL, cL, cR]
      field_simp [hmw.ne']
      ring
    have hB₁ : volume B₁ = ENNReal.ofReal ((1 - α) ^ 2 / 2 * (b - m)) := by
      have hB₁_eq : B₁ = {p : ℝ × ℝ |
          p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (m * p.1 + -cR) (b * p.1 + -cR)} := by
        ext p; simp only [B₁, sub_eq_add_neg]
      rw [hB₁_eq, volume_trapezoid h1α.le (fun t ht ↦ by nlinarith [ht.1])]
      congr 1; ring
    have hB₂ : volume B₂ = ENNReal.ofReal ((1 - α) ^ 2 / 2 * ((b - m) ^ 2 / (m - a))) := by
      have hB₂_eq : B₂ = {p : ℝ × ℝ |
          p.1 ∈ Set.Icc (1 - α) tR ∧ p.2 ∈ Set.Icc (m * p.1 + -cR) (a * p.1 + -cL)} := by
        ext p; simp only [B₂, sub_eq_add_neg]
      rw [hB₂_eq, volume_trapezoid htR_ge (fun t ht ↦ by
        have ht' : t * (m - a) ≤ (1 - α) * (b - a) := (le_div_iff₀ hwm).mp ht.2
        nlinarith)]
      congr 1
      dsimp only [tR, cL, cR]
      field_simp [hwm.ne']
      ring
    have hsum :
        (1 - α) ^ 2 / 2 * (m - a) + (1 - α) ^ 2 / 2 * ((m - a) ^ 2 / (b - m)) +
          ((1 - α) ^ 2 / 2 * (b - m) + (1 - α) ^ 2 / 2 * ((b - m) ^ 2 / (m - a))) =
          (1 - α) ^ 2 / 2 * ((m - a) / (b - m) + (b - m) / (m - a)) * (b - a) := by
      field_simp [hmw.ne', hwm.ne']
      ring
    calc volume ((A₁ ∪ A₂) ∪ (B₁ ∪ B₂))
        ≤ volume (A₁ ∪ A₂) + volume (B₁ ∪ B₂) := measure_union_le _ _
      _ ≤ (volume A₁ + volume A₂) + (volume B₁ + volume B₂) :=
          add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ = ENNReal.ofReal ((1 - α) ^ 2 / 2 * ((m - a) / (b - m) + (b - m) / (m - a)) *
            (b - a)) := by
          rw [hA₁, hA₂, hB₁, hB₂, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), hsum]

private lemma sum_fin_sub {n : ℕ} (f : ℕ → ℝ) :
    ∑ r : Fin n, (f (r.1 + 1) - f r.1) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma volume_perronTreeProd_le :
    ∀ (M : ℕ) (v : Fin (2 ^ M + 1) → ℝ) (α G : ℝ),
      StrictMono v → 0 < α → α < 1 → 0 ≤ G →
      (∀ (k l : ℕ) (_ : 0 < l) (h : k + 2 * l ≤ 2 ^ M),
        (v ⟨k + 2 * l, by omega⟩ - v ⟨k + l, by omega⟩) /
            (v ⟨k + l, by omega⟩ - v ⟨k, by omega⟩) +
          (v ⟨k + l, by omega⟩ - v ⟨k, by omega⟩) /
            (v ⟨k + 2 * l, by omega⟩ - v ⟨k + l, by omega⟩) ≤ G) →
      volume (perronTreeProd M v α) ≤
        ENNReal.ofReal ((α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
          ((v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2))
  | 0, v, α, G, hv, hα0, hα1, hG, _ => by
    have heq : perronTreeProd 0 v α = perronTri (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) 0 := by
      ext p
      simp [perronTreeProd, perronShift]
    rw [heq]
    have hv01 : v ⟨0, by omega⟩ ≤ v ⟨1, by omega⟩ :=
      hv.monotone (Fin.mk_le_mk.2 (by omega))
    have hvol := volume_trapezoid (a := 0) (b := 1) (m₁ := v ⟨0, by omega⟩)
      (m₂ := v ⟨1, by omega⟩) (q₁ := 0) (q₂ := 0) zero_le_one (fun t ht ↦ by nlinarith [ht.1])
    have htri : perronTri (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) 0 =
        {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧
          p.2 ∈ Set.Icc (v ⟨0, by omega⟩ * p.1 + 0) (v ⟨1, by omega⟩ * p.1 + 0)} := by
      ext p; simp [perronTri]
    rw [htri, hvol]
    apply ENNReal.ofReal_le_ofReal
    have hdiff : 0 ≤ v ⟨1, by omega⟩ - v ⟨0, by omega⟩ := sub_nonneg.mpr hv01
    have hfrac : 0 ≤ G * ((1 - α) / (1 + α)) :=
      mul_nonneg hG (div_nonneg (sub_nonneg.mpr hα1.le) (by linarith))
    have h1 : (1 - 0) * (((v ⟨1, by omega⟩ * 0 + 0) - (v ⟨0, by omega⟩ * 0 + 0)) +
        ((v ⟨1, by omega⟩ * 1 + 0) - (v ⟨0, by omega⟩ * 1 + 0))) / 2 =
        (v ⟨1, by omega⟩ - v ⟨0, by omega⟩) / 2 := by ring
    rw [h1]
    simp only [mul_zero, pow_zero]
    nlinarith
  | M + 1, v, α, G, hv, hα0, hα1, hG, hratio => by
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
    let v_even : Fin (2 ^ M + 1) → ℝ := fun i ↦ v ⟨2 * i.1, by omega⟩
    have hv_even : StrictMono v_even := fun i j hij ↦
      hv (Fin.mk_lt_mk.2 (by omega))
    have hratio_even : ∀ (k l : ℕ) (_ : 0 < l) (h : k + 2 * l ≤ 2 ^ M),
        (v_even ⟨k + 2 * l, by omega⟩ - v_even ⟨k + l, by omega⟩) /
            (v_even ⟨k + l, by omega⟩ - v_even ⟨k, by omega⟩) +
          (v_even ⟨k + l, by omega⟩ - v_even ⟨k, by omega⟩) /
            (v_even ⟨k + 2 * l, by omega⟩ - v_even ⟨k + l, by omega⟩) ≤ G := by
      intro k l hl hkl
      have h1 := hratio (2 * k) (2 * l) (by omega) (by omega)
      have ha1 : (⟨2 * (k + 2 * l), by omega⟩ : Fin (2 ^ (M + 1) + 1)) =
          ⟨2 * k + 2 * (2 * l), by omega⟩ := Fin.ext (show 2 * (k + 2 * l) = 2 * k + 2 * (2 * l)
            by omega)
      have ha2 : (⟨2 * (k + l), by omega⟩ : Fin (2 ^ (M + 1) + 1)) =
          ⟨2 * k + 2 * l, by omega⟩ := Fin.ext (show 2 * (k + l) = 2 * k + 2 * l by omega)
      dsimp only [v_even]
      rw [ha1, ha2]
      exact h1
    have ih := volume_perronTreeProd_le M v_even α G hv_even hα0 hα1 hG hratio_even
    let Φ := perronScaleMap α hα0.ne'
    have hΦ_vol : volume (Φ '' perronTreeProd M v_even α) =
        ENNReal.ofReal (α ^ 2) * volume (perronTreeProd M v_even α) :=
      volume_perronScaleMap_image hα0 (measurableSet_perronTreeProd M v_even α)
    let c' := perronShift M v_even α
    let E : Fin (2 ^ M) → Set (ℝ × ℝ) := fun r ↦
      let a := v ⟨2 * r.1, by omega⟩
      let m := v ⟨2 * r.1 + 1, by omega⟩
      let b := v ⟨2 * r.1 + 2, by omega⟩
      let cL := (1 - α) * a + α * c' r
      let cR := (1 - α) * b + α * c' r
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (a * p.1 - cL) (m * p.1 - cL)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (b - m)) ∧
          p.2 ∈ Set.Icc (b * p.1 - cR) (m * p.1 - cL)}) ∪
      ({p : ℝ × ℝ | p.1 ∈ Set.Icc 0 (1 - α) ∧ p.2 ∈ Set.Icc (m * p.1 - cR) (b * p.1 - cR)} ∪
        {p : ℝ × ℝ | p.1 ∈ Set.Icc (1 - α) ((1 - α) * (b - a) / (m - a)) ∧
          p.2 ∈ Set.Icc (m * p.1 - cR) (a * p.1 - cL)})
    have hsub : perronTreeProd (M + 1) v α ⊆
        (Φ '' perronTreeProd M v_even α) ∪ ⋃ r : Fin (2 ^ M), E r := by
      intro p hp
      rw [perronTreeProd, mem_iUnion] at hp
      rcases hp with ⟨j, hj⟩
      let r : Fin (2 ^ M) := ⟨j.1 / 2, by omega⟩
      have ham : v ⟨2 * r.1, by omega⟩ < v ⟨2 * r.1 + 1, by omega⟩ :=
        hv (Fin.mk_lt_mk.2 (by omega))
      have hmb : v ⟨2 * r.1 + 1, by omega⟩ < v ⟨2 * r.1 + 2, by omega⟩ :=
        hv (Fin.mk_lt_mk.2 (by omega))
      obtain ⟨hL, hR, _⟩ := perronTri_pair_excess (c' := c' r) ham hmb hα0 hα1
      have hCr : Φ '' perronTri (v ⟨2 * r.1, by omega⟩) (v ⟨2 * r.1 + 2, by omega⟩) (c' r) ⊆
          Φ '' perronTreeProd M v_even α := by
        refine image_mono ?_
        refine subset_iUnion_of_subset r ?_
        have hb : v_even ⟨r.1 + 1, by omega⟩ = v ⟨2 * r.1 + 2, by omega⟩ := by
          dsimp only [v_even]
          exact congrArg v (Fin.ext (show 2 * (r.1 + 1) = 2 * r.1 + 2 by omega))
        rw [hb]
      by_cases hj_even : j.1 % 2 = 0
      · have hrj : (⟨2 * r.1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (M + 1))) = j :=
          Fin.ext (show 2 * (j.1 / 2) = j.1 by omega)
        have hj0 : (⟨j.1, by omega⟩ : Fin (2 ^ (M + 1) + 1)) = ⟨2 * r.1, by omega⟩ :=
          Fin.ext (show j.1 = 2 * (j.1 / 2) by omega)
        have hj1 : (⟨j.1 + 1, by omega⟩ : Fin (2 ^ (M + 1) + 1)) = ⟨2 * r.1 + 1, by omega⟩ :=
          Fin.ext (show j.1 + 1 = 2 * (j.1 / 2) + 1 by omega)
        have hc_eq : perronShift (M + 1) v α j =
            (1 - α) * v ⟨2 * r.1, by omega⟩ + α * c' r :=
          (congrArg (perronShift (M + 1) v α) hrj.symm).trans (perronShift_even M v α r)
        rw [hj0, hj1, hc_eq] at hj
        rcases hL hj with hC | hE
        · exact Or.inl (hCr hC)
        · exact Or.inr (mem_iUnion.mpr ⟨r, Or.inl hE⟩)
      · have hrj : (⟨2 * r.1 + 1, by rw [pow_succ']; omega⟩ : Fin (2 ^ (M + 1))) = j :=
          Fin.ext (show 2 * (j.1 / 2) + 1 = j.1 by omega)
        have hj0 : (⟨j.1, by omega⟩ : Fin (2 ^ (M + 1) + 1)) = ⟨2 * r.1 + 1, by omega⟩ :=
          Fin.ext (show j.1 = 2 * (j.1 / 2) + 1 by omega)
        have hj1 : (⟨j.1 + 1, by omega⟩ : Fin (2 ^ (M + 1) + 1)) = ⟨2 * r.1 + 2, by omega⟩ :=
          Fin.ext (show j.1 + 1 = 2 * (j.1 / 2) + 2 by omega)
        have hc_eq : perronShift (M + 1) v α j =
            (1 - α) * v ⟨2 * r.1 + 2, by omega⟩ + α * c' r :=
          (congrArg (perronShift (M + 1) v α) hrj.symm).trans (perronShift_odd M v α r)
        rw [hj0, hj1, hc_eq] at hj
        rcases hR hj with hC | hE
        · exact Or.inl (hCr hC)
        · exact Or.inr (mem_iUnion.mpr ⟨r, Or.inr hE⟩)
    have hE_vol : ∀ r : Fin (2 ^ M),
        volume (E r) ≤ ENNReal.ofReal ((1 - α) ^ 2 / 2 * G *
          (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩)) := by
      intro r
      have ham : v ⟨2 * r.1, by omega⟩ < v ⟨2 * r.1 + 1, by omega⟩ :=
        hv (Fin.mk_lt_mk.2 (by omega))
      have hmb : v ⟨2 * r.1 + 1, by omega⟩ < v ⟨2 * r.1 + 2, by omega⟩ :=
        hv (Fin.mk_lt_mk.2 (by omega))
      obtain ⟨_, _, hvol_E⟩ := perronTri_pair_excess (c' := c' r) ham hmb hα0 hα1
      have hrat := hratio (2 * r.1) 1 Nat.one_pos (by omega)
      have ha1 : (⟨2 * r.1 + 2 * 1, by omega⟩ : Fin (2 ^ (M + 1) + 1)) =
          ⟨2 * r.1 + 2, by omega⟩ := Fin.ext (show 2 * r.1 + 2 * 1 = 2 * r.1 + 2 by omega)
      rw [ha1] at hrat
      have hdiff_nonneg : 0 ≤ v ⟨2 * r.1 + 2, by omega⟩ - v ⟨2 * r.1, by omega⟩ :=
        sub_nonneg.mpr (lt_trans ham hmb).le
      have hb : (⟨2 * (r.1 + 1), by omega⟩ : Fin (2 ^ (M + 1) + 1)) =
          ⟨2 * r.1 + 2, by omega⟩ := Fin.ext (show 2 * (r.1 + 1) = 2 * r.1 + 2 by omega)
      have hle_real : (1 - α) ^ 2 / 2 *
            ((v ⟨2 * r.1 + 1, by omega⟩ - v ⟨2 * r.1, by omega⟩) /
                (v ⟨2 * r.1 + 2, by omega⟩ - v ⟨2 * r.1 + 1, by omega⟩) +
              (v ⟨2 * r.1 + 2, by omega⟩ - v ⟨2 * r.1 + 1, by omega⟩) /
                (v ⟨2 * r.1 + 1, by omega⟩ - v ⟨2 * r.1, by omega⟩)) *
            (v ⟨2 * r.1 + 2, by omega⟩ - v ⟨2 * r.1, by omega⟩) ≤
          (1 - α) ^ 2 / 2 * G * (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩) := by
        rw [hb]
        rw [add_comm] at hrat
        gcongr
      exact hvol_E.trans (ENNReal.ofReal_le_ofReal hle_real)
    have hsum_E : volume (⋃ r : Fin (2 ^ M), E r) ≤
        ENNReal.ofReal (G * (1 - α) ^ 2 *
          ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) := by
      have hle1 : volume (⋃ r : Fin (2 ^ M), E r) ≤ ∑ r : Fin (2 ^ M), volume (E r) :=
        measure_iUnion_fintype_le _ E
      have hle2 : ∑ r : Fin (2 ^ M), volume (E r) ≤
          ∑ r : Fin (2 ^ M), ENNReal.ofReal ((1 - α) ^ 2 / 2 * G *
            (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩)) :=
        Finset.sum_le_sum fun r _ ↦ hE_vol r
      have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ M))),
          0 ≤ (1 - α) ^ 2 / 2 * G * (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩) :=
        fun r _ ↦ mul_nonneg (mul_nonneg (by positivity) hG)
          (sub_nonneg.mpr (hv.monotone (Fin.mk_le_mk.2 (by omega))))
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg] at hle2
      have htele : ∑ r : Fin (2 ^ M), (1 - α) ^ 2 / 2 * G *
            (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩) =
          G * (1 - α) ^ 2 *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) := by
        rw [← Finset.mul_sum]
        let F : ℕ → ℝ := fun i ↦ if h : 2 * i < 2 ^ (M + 1) + 1 then v ⟨2 * i, h⟩ else 0
        have hF_eval : ∀ (i : ℕ) (hi : 2 * i < 2 ^ (M + 1) + 1), F i = v ⟨2 * i, hi⟩ := by
          intro i hi
          dsimp only [F]
          split_ifs
          rfl
        have hsum : ∑ r : Fin (2 ^ M), (v ⟨2 * (r.1 + 1), by omega⟩ - v ⟨2 * r.1, by omega⟩) =
            ∑ r : Fin (2 ^ M), (F (r.1 + 1) - F r.1) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hF_eval (r.1 + 1) (by omega), hF_eval r.1 (by omega)]
        rw [hsum, sum_fin_sub F]
        have hFtop : F (2 ^ M) = v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ := by
          rw [hF_eval (2 ^ M) (by omega)]
          exact congrArg v (Fin.ext (show 2 * 2 ^ M = 2 ^ (M + 1) by omega))
        have hFbot : F 0 = v ⟨0, Nat.zero_lt_succ _⟩ := hF_eval 0 (by omega)
        rw [hFtop, hFbot]
        ring
      rw [htele] at hle2
      exact hle1.trans hle2
    have hcore_le : volume (Φ '' perronTreeProd M v_even α) ≤
        ENNReal.ofReal (α ^ 2 * (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
          ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) := by
      have hv_end : v_even ⟨2 ^ M, Nat.lt_succ_self _⟩ - v_even ⟨0, Nat.zero_lt_succ _⟩ =
          v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩ := by
        have h1 : (⟨2 * 2 ^ M, by omega⟩ : Fin (2 ^ (M + 1) + 1)) =
            ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ := Fin.ext (show 2 * 2 ^ M = 2 ^ (M + 1) by omega)
        dsimp only [v_even]
        rw [h1]
      rw [hv_end] at ih
      calc volume (Φ '' perronTreeProd M v_even α)
          = ENNReal.ofReal (α ^ 2) * volume (perronTreeProd M v_even α) := hΦ_vol
        _ ≤ ENNReal.ofReal (α ^ 2) * ENNReal.ofReal ((α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal (α ^ 2 * (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg α)]
            congr 1; ring
    have hdiff_nonneg :
        0 ≤ (v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2 := by
      have hle : v ⟨0, Nat.zero_lt_succ _⟩ ≤ v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ :=
        hv.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))
      linarith
    have halg :
        α ^ 2 * (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) +
          G * (1 - α) ^ 2 *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) =
          (α ^ (2 * (M + 1)) + G * ((1 - α) / (1 + α))) *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) := by
      have h1α_pos : 1 + α ≠ 0 := by linarith
      have hid : α ^ 2 * ((1 - α) / (1 + α)) + (1 - α) ^ 2 = (1 - α) / (1 + α) := by
        field_simp [h1α_pos]
        ring
      have hpow2 : α ^ (2 * (M + 1)) = α ^ 2 * α ^ (2 * M) := by
        rw [show 2 * (M + 1) = 2 + 2 * M by omega, pow_add]
      calc α ^ 2 * (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) +
            G * (1 - α) ^ 2 *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)
          = (α ^ 2 * α ^ (2 * M) + G * (α ^ 2 * ((1 - α) / (1 + α)) + (1 - α) ^ 2)) *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) := by ring
        _ = (α ^ (2 * (M + 1)) + G * ((1 - α) / (1 + α))) *
              ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) := by
            rw [hpow2, hid]
    calc volume (perronTreeProd (M + 1) v α)
        ≤ volume ((Φ '' perronTreeProd M v_even α) ∪ ⋃ r : Fin (2 ^ M), E r) :=
          measure_mono hsub
      _ ≤ volume (Φ '' perronTreeProd M v_even α) + volume (⋃ r : Fin (2 ^ M), E r) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (α ^ 2 * (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) +
          ENNReal.ofReal (G * (1 - α) ^ 2 *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) :=
          add_le_add hcore_le hsum_E
      _ = ENNReal.ofReal ((α ^ (2 * (M + 1)) + G * ((1 - α) / (1 + α))) *
            ((v ⟨2 ^ (M + 1), Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg]

/-! ### Disjoint sprouts and `PlanarRect` covering -/

private def perronSprout (a b c : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo (-1) 0 ∧ p.2 ∈ Set.Ioo (b * p.1 - c) (a * p.1 - c)}

private lemma pairwise_disjoint_perronSprout (M : ℕ) (v : Fin (2 ^ M + 1) → ℝ) (α : ℝ)
    (hv : StrictMono v) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Pairwise fun i j : Fin (2 ^ M) ↦
      Disjoint
        (perronSprout (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) (perronShift M v α i))
        (perronSprout (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (perronShift M v α j)) := by
  have hc_mono := monotone_perronShift M v α hv hα0 hα1
  have hlt : ∀ {i j : Fin (2 ^ M)}, i < j →
      Disjoint
        (perronSprout (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩) (perronShift M v α i))
        (perronSprout (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (perronShift M v α j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨t, y⟩ ⟨⟨_, ht0⟩, hy_lo, _⟩ ⟨_, _, hy_hi⟩
    have hv_le : v ⟨i.1 + 1, by omega⟩ ≤ v ⟨j.1, by omega⟩ :=
      hv.monotone (Fin.mk_le_mk.2 (by omega))
    have hc_le : perronShift M v α i ≤ perronShift M v α j := hc_mono hij.le
    nlinarith
  intro i j hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hlt hij
  · exact (hlt hji).symm

private lemma abs_cos_slopeToAngle_pos (s : ℝ) :
    0 < |Real.cos (slopeToAngle s)| ∧
      Real.sin (slopeToAngle s) = s * Real.cos (slopeToAngle s) := by
  have hcos_eq : |Real.cos (slopeToAngle s)| = Real.cos (Real.arctan s) := by
    rw [slopeToAngle_def]
    split_ifs
    · exact abs_of_pos (Real.cos_arctan_pos s)
    · rw [Real.cos_add_pi, abs_neg, abs_of_pos (Real.cos_arctan_pos s)]
  have hcos_pos : 0 < |Real.cos (slopeToAngle s)| := by
    rw [hcos_eq]
    exact Real.cos_arctan_pos s
  have hcos_ne : Real.cos (slopeToAngle s) ≠ 0 := abs_pos.mp hcos_pos
  have htan := tan_slopeToAngle s
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos_ne] at htan
  exact ⟨hcos_pos, htan⟩

private lemma perron_slice_rect {a b c : ℝ} (hab : a < b) :
    let d := b - a
    ∃ R : PlanarRect,
      R.HasSlopeIn ({a, b} : Set ℝ) ∧
      volume R.toSet ≤ ENNReal.ofReal ((27 / 100 : ℝ) * d) ∧
      ∃ (Q_pos Q_neg : Set (ℝ × ℝ)),
        MeasurableSet Q_pos ∧ MeasurableSet Q_neg ∧
        Q_pos ⊆ (prodToE2 ⁻¹' R.toSet) ∩ perronTri a b c ∧
        Q_neg ⊆ (prodToE2 ⁻¹' R.toSet) ∩ perronSprout a b c ∧
        volume Q_pos = ENNReal.ofReal ((9 / 100 : ℝ) * d) ∧
        volume Q_neg = ENNReal.ofReal ((9 / 400 : ℝ) * d) := by
  intro d
  let s := if |a| ≤ |b| then b else a
  let θ := slopeToAngle s
  let r₀ := (if |a| ≤ |b| then -(1 / 40 : ℝ) else (1 / 40 : ℝ)) * d
  let x₀ := prodToE2 (1 / 4, s * (1 / 4) - c + r₀)
  let hW := (3 / 40 : ℝ) * d * |Real.cos θ|
  let hL := (3 / 4 : ℝ) / |Real.cos θ| + (3 / 40 : ℝ) * d * |Real.sin θ|
  have hd_pos : 0 < d := sub_pos.mpr hab
  obtain ⟨hcos_pos, hsin_eq⟩ := abs_cos_slopeToAngle_pos s
  have hW_pos : 0 < hW := mul_pos (mul_pos (by norm_num) hd_pos) hcos_pos
  have hd_le_2s : d ≤ 2 * |s| := by
    dsimp only [d, s]
    split_ifs with h
    · linarith [le_abs_self b, neg_le_abs a]
    · have hba : |b| < |a| := not_le.mp h
      linarith [le_abs_self b, neg_le_abs a]
  have hsin_abs : |Real.sin θ| = |s| * |Real.cos θ| := by
    rw [hsin_eq, abs_mul]
  have hcos_le : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsin_le : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hWL : hW ≤ hL := by
    have h1 : hW ≤ (3 / 20 : ℝ) * |Real.sin θ| := by
      dsimp only [hW]
      calc (3 / 40 : ℝ) * d * |Real.cos θ|
          ≤ (3 / 40 : ℝ) * (2 * |s|) * |Real.cos θ| := by gcongr
        _ = (3 / 20 : ℝ) * (|s| * |Real.cos θ|) := by ring
        _ = (3 / 20 : ℝ) * |Real.sin θ| := by rw [hsin_abs]
    have h2 : (3 / 20 : ℝ) ≤ (3 / 4 : ℝ) / |Real.cos θ| := by
      rw [le_div_iff₀ hcos_pos]
      nlinarith
    have h3 : 0 ≤ (3 / 40 : ℝ) * d * |Real.sin θ| := by positivity
    dsimp only [hL]
    nlinarith
  let R := PlanarRect.ofSlope x₀ s hL hW hW_pos hWL
  have hR_slope : R.HasSlopeIn ({a, b} : Set ℝ) :=
    PlanarRect.ofSlope_hasSlopeIn x₀ hL hW hW_pos hWL (by dsimp only [s]; split_ifs <;> simp)
  have hR_vol : volume R.toSet ≤ ENNReal.ofReal ((27 / 100 : ℝ) * d) := by
    rw [PlanarRect.volume_toSet]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [R]
    rw [PlanarRect.ofSlope_halfLength, PlanarRect.ofSlope_halfWidth]
    have hcalc : 4 * hL * hW =
        (9 / 40 : ℝ) * d + (9 / 400 : ℝ) * (d * (d * |Real.cos θ|)) * |Real.sin θ| := by
      dsimp only [hL, hW]
      calc 4 * ((3 / 4 : ℝ) / |Real.cos θ| + (3 / 40 : ℝ) * d * |Real.sin θ|) *
            ((3 / 40 : ℝ) * d * |Real.cos θ|)
          = (9 / 40 : ℝ) * d * (|Real.cos θ| / |Real.cos θ|) +
            (9 / 400 : ℝ) * (d * (d * |Real.cos θ|)) * |Real.sin θ| := by ring
        _ = (9 / 40 : ℝ) * d + (9 / 400 : ℝ) * (d * (d * |Real.cos θ|)) * |Real.sin θ| := by
            rw [div_self hcos_pos.ne', mul_one]
    have hbound : d * |Real.cos θ| ≤ 2 * |Real.sin θ| := by
      calc d * |Real.cos θ| ≤ (2 * |s|) * |Real.cos θ| := by gcongr
        _ = 2 * |Real.sin θ| := by rw [hsin_abs]; ring
    have hsin_sq : |Real.sin θ| * |Real.sin θ| ≤ 1 := by
      calc |Real.sin θ| * |Real.sin θ| ≤ 1 * 1 :=
        mul_le_mul hsin_le hsin_le (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [hcalc]
    calc (9 / 40 : ℝ) * d + (9 / 400 : ℝ) * (d * (d * |Real.cos θ|)) * |Real.sin θ|
        ≤ (9 / 40 : ℝ) * d + (9 / 400 : ℝ) * (d * (2 * |Real.sin θ|)) * |Real.sin θ| := by
          gcongr
      _ = (9 / 40 : ℝ) * d + (9 / 200 : ℝ) * d * (|Real.sin θ| * |Real.sin θ|) := by ring
      _ ≤ (9 / 40 : ℝ) * d + (9 / 200 : ℝ) * d * 1 := by gcongr
      _ = (27 / 100 : ℝ) * d := by ring
  have hmem_R : ∀ (t y : ℝ), t ∈ Set.Icc (-1 / 2 : ℝ) 1 →
      |y - (s * t - c) - r₀| ≤ (3 / 40 : ℝ) * d → prodToE2 (t, y) ∈ R.toSet := by
    intro t y ht hy
    dsimp only [R]
    rw [PlanarRect.mem_toSet_iff, PlanarRect.ofSlope_center, PlanarRect.ofSlope_angle,
      PlanarRect.ofSlope_halfLength, PlanarRect.ofSlope_halfWidth]
    have hdx0 : (prodToE2 (t, y) - x₀) 0 = t - 1 / 4 := by
      simp [PiLp.sub_apply, x₀, prodToE2_apply_zero]
    have hdx1 : (prodToE2 (t, y) - x₀) 1 = y - (s * (1 / 4) - c + r₀) := by
      simp [PiLp.sub_apply, x₀, prodToE2_apply_one]
    have hperp : inner ℝ (prodToE2 (t, y) - x₀) (PlanarRect.perpVec θ) =
        Real.cos θ * (y - (s * t - c) - r₀) := by
      rw [PlanarRect.inner_perpVec_eq, hdx0, hdx1, hsin_eq]
      ring
    have hdir : inner ℝ (prodToE2 (t, y) - x₀) (PlanarRect.dirVec θ) =
        (t - 1 / 4) / Real.cos θ + (y - (s * t - c) - r₀) * Real.sin θ := by
      rw [PlanarRect.inner_dirVec_eq, hdx0, hdx1]
      have hid : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hne : Real.cos θ ≠ 0 := abs_pos.mp hcos_pos
      field_simp [hne]
      have hLHS :
          Real.cos θ * ((t * 4 - 1) * Real.cos θ + (4 * y - (s - 4 * c + 4 * r₀)) * Real.sin θ) =
            (t * 4 - 1) * Real.cos θ ^ 2 +
              (4 * y - s + 4 * c - 4 * r₀) * Real.sin θ * Real.cos θ := by ring
      have hRHS :
          t * 4 - 1 + 4 * Real.cos θ * Real.sin θ * (y - (t * s - c) - r₀) =
            (t * 4 - 1) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
              4 * Real.cos θ * Real.sin θ * (y - (t * s - c) - r₀) := by
        rw [hid, mul_one]
      rw [hLHS, hRHS, hsin_eq]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdir]
      have ht_abs : |t - 1 / 4| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc |(t - 1 / 4) / Real.cos θ + (y - (s * t - c) - r₀) * Real.sin θ|
          ≤ |(t - 1 / 4) / Real.cos θ| + |(y - (s * t - c) - r₀) * Real.sin θ| := abs_add_le _ _
        _ = |t - 1 / 4| / |Real.cos θ| + |y - (s * t - c) - r₀| * |Real.sin θ| := by
          rw [abs_div, abs_mul]
        _ ≤ (3 / 4 : ℝ) / |Real.cos θ| + (3 / 40 : ℝ) * d * |Real.sin θ| := by
          gcongr
    · rw [hperp, abs_mul]
      calc |Real.cos θ| * |y - (s * t - c) - r₀|
          ≤ |Real.cos θ| * ((3 / 40 : ℝ) * d) := by gcongr
        _ = hW := by dsimp only [hW]; ring
  refine ⟨R, hR_slope, hR_vol, ?_⟩
  by_cases hcond : |a| ≤ |b|
  · have hs_eq : s = b := by dsimp only [s]; split_ifs; rfl
    have hr₀_eq : r₀ = -(1 / 40 : ℝ) * d := by dsimp only [r₀]; simp [hcond]
    let Q_pos : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc (1 / 10 : ℝ) 1 ∧
      p.2 ∈ Set.Icc (b * p.1 + (-c - (1 / 10 : ℝ) * d)) (b * p.1 + (-c))}
    let Q_neg : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 20 : ℝ) ∧
      p.2 ∈ Set.Ioo (b * p.1 + (-c)) (b * p.1 + (-c + (1 / 20 : ℝ) * d))}
    refine ⟨Q_pos, Q_neg,
      measurableSet_trapezoid _ _ _ _ _ _, measurableSet_openParallelogram _ _ _ _ _,
      ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · refine hmem_R t y ⟨by linarith [ht.1], ht.2⟩ ?_
        rw [hs_eq, hr₀_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith [ht.1], ht.2⟩, ?_, by linarith⟩
        have : a * t - c ≤ b * t - c - (1 / 10 : ℝ) * d := by
          have : (1 / 10 : ℝ) * d ≤ d * t := by nlinarith [ht.1]
          dsimp only [d] at this ⊢; linarith
        linarith
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · refine hmem_R t y ⟨ht.1.le, by linarith [ht.2]⟩ ?_
        rw [hs_eq, hr₀_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith, ?_⟩
        have : (1 / 20 : ℝ) * d < d * (-t) := by nlinarith [ht.2]
        dsimp only [d] at this ⊢; linarith
    · rw [volume_closedParallelogram (by norm_num) (by linarith)]
      congr 1; ring
    · rw [volume_openParallelogram (by linarith)]
      congr 1; ring
  · have hs_eq : s = a := by dsimp only [s]; split_ifs; rfl
    have hr₀_eq : r₀ = (1 / 40 : ℝ) * d := by dsimp only [r₀]; simp [hcond]
    let Q_pos : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc (1 / 10 : ℝ) 1 ∧
      p.2 ∈ Set.Icc (a * p.1 + (-c)) (a * p.1 + (-c + (1 / 10 : ℝ) * d))}
    let Q_neg : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioo (-1 / 2 : ℝ) (-1 / 20 : ℝ) ∧
      p.2 ∈ Set.Ioo (a * p.1 + (-c - (1 / 20 : ℝ) * d)) (a * p.1 + (-c))}
    refine ⟨Q_pos, Q_neg,
      measurableSet_trapezoid _ _ _ _ _ _, measurableSet_openParallelogram _ _ _ _ _,
      ?_, ?_, ?_, ?_⟩
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · refine hmem_R t y ⟨by linarith [ht.1], ht.2⟩ ?_
        rw [hs_eq, hr₀_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith [ht.1], ht.2⟩, by linarith, ?_⟩
        have : (1 / 10 : ℝ) * d ≤ d * t := by nlinarith [ht.1]
        dsimp only [d] at this ⊢; linarith
    · rintro ⟨t, y⟩ ⟨ht, hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · refine hmem_R t y ⟨ht.1.le, by linarith [ht.2]⟩ ?_
        rw [hs_eq, hr₀_eq]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, by linarith⟩
        have : (1 / 20 : ℝ) * d < d * (-t) := by nlinarith [ht.2]
        dsimp only [d] at this ⊢; linarith
    · rw [volume_closedParallelogram (by norm_num) (by linarith)]
      congr 1; ring
    · rw [volume_openParallelogram (by linarith)]
      congr 1; ring

/-! ### Hare–Rönning generalized Perron tree theorem and `L^p` unboundedness -/

/-- **Hare–Rönning generalized Perron tree level-set estimate** (1998): there exist uniform
constants `C > 0` and `ε₀ ∈ (0, 1)` such that for every `N ≥ 1`, every finite set of `2 ^ N`
slopes `U : Finset ℝ`, and every `α ∈ [1 - ε₀, 1)`, there exists a measurable set `X ⊆ ℝ²` of
positive finite Lebesgue measure satisfying
`|X| ≤ C * (α ^ (2 * N) + G_U * (1 - α)) * |{x : M_U 1_X(x) > 1 / 4}|`.

Reference: Kathryn E. Hare and Jan-Olav Rönning (1998), "Applications of generalized Perron trees
to maximal functions and density bases", *J. Fourier Anal. Appl.* 4(2), 215–227, Proposition 1. -/
theorem hareRonning_perronTree_levelSet :
    ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {U : Finset ℝ}, U.card = 2 ^ N →
        ∀ {α : ℝ}, α ∈ Set.Ico (1 - ε₀) 1 →
          ∃ X : Set (EuclideanSpace ℝ (Fin 2)),
            MeasurableSet X ∧ 0 < volume X ∧ volume X ≠ ⊤ ∧
            volume X ≤
              ENNReal.ofReal C *
                (ENNReal.ofReal (α ^ (2 * N)) + perronFactor U * ENNReal.ofReal (1 - α)) *
                volume {x | (1 / 4 : ℝ≥0∞) <
                  directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} := by
  refine ⟨100, by norm_num, 1 / 2, by norm_num, by norm_num, fun {N} hN {U} hcard {α} hα ↦ ?_⟩
  have hα_lo : (1 / 2 : ℝ) ≤ α := by linarith [hα.1]
  have hα_pos : 0 < α := by linarith
  have hα_lt : α < 1 := hα.2
  let M : ℕ := N - 1
  have hMN : M + 1 = N := Nat.sub_add_cancel hN
  have hpow_le : 2 ^ M + 1 ≤ U.card := by
    rw [hcard, ← hMN, pow_succ']
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
    omega
  let e := U.orderEmbOfFin rfl
  let v : Fin (2 ^ M + 1) → ℝ := fun i ↦ e ⟨i.1, by omega⟩
  have hv_mono : StrictMono v := fun i j hij ↦ e.strictMono (Fin.mk_lt_mk.2 hij)
  let G : ℝ := (perronFactor U).toReal
  have hP_lt_top : perronFactor U < ⊤ := perronFactor_lt_top U
  have hG_nonneg : 0 ≤ G := ENNReal.toReal_nonneg
  have hG_ofReal : ENNReal.ofReal G = perronFactor U := ENNReal.ofReal_toReal hP_lt_top.ne
  have hratio : ∀ (k l : ℕ) (_ : 0 < l) (h : k + 2 * l ≤ 2 ^ M),
      (v ⟨k + 2 * l, by omega⟩ - v ⟨k + l, by omega⟩) /
          (v ⟨k + l, by omega⟩ - v ⟨k, by omega⟩) +
        (v ⟨k + l, by omega⟩ - v ⟨k, by omega⟩) /
          (v ⟨k + 2 * l, by omega⟩ - v ⟨k + l, by omega⟩) ≤ G := by
    intro k l hl hkl
    have hk2l : k + 2 * l < U.card := by omega
    have hle := ofReal_ratio_le_perronFactor hl hk2l
    have hd₁ : 0 < e ⟨k + l, by omega⟩ - e ⟨k, by omega⟩ :=
      sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have hd₂ : 0 < e ⟨k + 2 * l, hk2l⟩ - e ⟨k + l, by omega⟩ :=
      sub_pos.2 (e.strictMono (Fin.mk_lt_mk.2 (by omega)))
    have htoReal := ENNReal.toReal_mono hP_lt_top.ne hle
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    exact htoReal
  let P_prod : Set (ℝ × ℝ) := perronTreeProd M v α
  let X : Set (EuclideanSpace ℝ (Fin 2)) := prodToE2 '' P_prod
  have hP_meas : MeasurableSet P_prod := measurableSet_perronTreeProd M v α
  have hX_meas : MeasurableSet X := measurableSet_prodToE2_image hP_meas
  have hX_vol : volume X = volume P_prod := volume_prodToE2_image hP_meas
  have hP_le := volume_perronTreeProd_le M v α G hv_mono hα_pos hα_lt hG_nonneg hratio
  have hX_ne_top : volume X ≠ ⊤ := by
    rw [hX_vol]
    exact (lt_of_le_of_lt hP_le ENNReal.ofReal_lt_top).ne
  let c := perronShift M v α
  have hslice : ∀ j : Fin (2 ^ M),
      ∃ Q_neg : Set (ℝ × ℝ),
        MeasurableSet Q_neg ∧
        Q_neg ⊆ perronSprout (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (c j) ∧
        volume Q_neg = ENNReal.ofReal ((9 / 400 : ℝ) *
          (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) ∧
        prodToE2 '' Q_neg ⊆ {x | (1 / 4 : ℝ≥0∞) <
          directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} ∧
        0 < ENNReal.ofReal ((9 / 100 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) ∧
        ENNReal.ofReal ((9 / 100 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) ≤
          volume X := by
    intro j
    have hab : v ⟨j.1, by omega⟩ < v ⟨j.1 + 1, by omega⟩ :=
      hv_mono (Fin.mk_lt_mk.2 (by omega))
    obtain ⟨R, hR_ab, hR_vol, Q_pos, Q_neg, hQp_meas, hQn_meas, hQp_sub, hQn_sub,
      hQp_vol, hQn_vol⟩ := perron_slice_rect (c := c j) hab
    have hR_slope : R.HasSlopeIn (U : Set ℝ) := by
      rw [PlanarRect.hasSlopeIn_iff] at hR_ab ⊢
      refine ⟨hR_ab.1, ?_⟩
      rcases hR_ab.2 with h | h <;> rw [h] <;> exact Finset.orderEmbOfFin_mem U rfl _
    have hQp_X : prodToE2 '' Q_pos ⊆ R.toSet ∩ X := by
      rintro _ ⟨p, hp, rfl⟩
      have hp' := hQp_sub hp
      refine ⟨hp'.1, ?_⟩
      refine mem_image_of_mem prodToE2 ?_
      exact mem_iUnion.mpr ⟨j, hp'.2⟩
    have hQp_img_vol : volume (prodToE2 '' Q_pos) =
        ENNReal.ofReal ((9 / 100 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) := by
      rw [volume_prodToE2_image hQp_meas, hQp_vol]
    have hQp_le_X :
        ENNReal.ofReal ((9 / 100 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) ≤
          volume X := by
      rw [← hQp_img_vol]
      exact measure_mono (hQp_X.trans inter_subset_right)
    have havg : (1 / 4 : ℝ≥0∞) < (volume R.toSet)⁻¹ *
        ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
      have hint_ge : volume (prodToE2 '' Q_pos) ≤
          ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
        calc volume (prodToE2 '' Q_pos)
            = ∫⁻ _ in prodToE2 '' Q_pos, (1 : ℝ≥0∞) := by simp
          _ = ∫⁻ y in prodToE2 '' Q_pos,
                ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
              refine setLIntegral_congr_fun (measurableSet_prodToE2_image hQp_meas) fun y hy ↦ ?_
              simp [(hQp_X.trans inter_subset_right) hy]
          _ ≤ ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ :=
              lintegral_mono_set (hQp_X.trans inter_subset_left)
      have hratio_ge : (1 / 3 : ℝ≥0∞) ≤ (volume R.toSet)⁻¹ *
          ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ := by
        set d := v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩
        have hd_pos : 0 < d := sub_pos.mpr hab
        have hinv_le : (ENNReal.ofReal ((27 / 100 : ℝ) * d))⁻¹ ≤ (volume R.toSet)⁻¹ :=
          ENNReal.inv_le_inv' hR_vol
        have hnum_eq : ENNReal.ofReal ((9 / 100 : ℝ) * d) =
            (1 / 3 : ℝ≥0∞) * ENNReal.ofReal ((27 / 100 : ℝ) * d) := by
          have h3 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3 : ℝ) := by
            rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
          rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        have hpos27 : (0 : ℝ≥0∞) < ENNReal.ofReal ((27 / 100 : ℝ) * d) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        calc (1 / 3 : ℝ≥0∞)
            = (ENNReal.ofReal ((27 / 100 : ℝ) * d))⁻¹ *
                ((1 / 3 : ℝ≥0∞) * ENNReal.ofReal ((27 / 100 : ℝ) * d)) := by
              rw [← mul_assoc, mul_comm (ENNReal.ofReal _)⁻¹ (1 / 3 : ℝ≥0∞), mul_assoc,
                ENNReal.inv_mul_cancel hpos27.ne' ENNReal.ofReal_ne_top, mul_one]
          _ = (ENNReal.ofReal ((27 / 100 : ℝ) * d))⁻¹ * volume (prodToE2 '' Q_pos) := by
              rw [hQp_img_vol, hnum_eq]
          _ ≤ (volume R.toSet)⁻¹ *
                ∫⁻ y in R.toSet, ‖X.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) y‖ₑ :=
              mul_le_mul' hinv_le hint_ge
      exact lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ≥0∞) < 1 / 3) hratio_ge
    refine ⟨Q_neg, hQn_meas, hQn_sub.trans inter_subset_right, hQn_vol, ?_, ?_, hQp_le_X⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hxR : prodToE2 p ∈ R.toSet := (hQn_sub hp).1
      exact lt_of_lt_of_le havg (avg_le_directionalMaximalOp hR_slope hxR)
    · rw [ENNReal.ofReal_pos]
      linarith [sub_pos.mpr hab]
  choose Q_neg hQn_meas hQn_sprout hQn_vol hQn_lvl hQp_pos hQp_le using hslice
  have hX_pos : 0 < volume X :=
    lt_of_lt_of_le (hQp_pos ⟨0, by positivity⟩) (hQp_le ⟨0, by positivity⟩)
  have hdisj_Qn : Pairwise fun i j : Fin (2 ^ M) ↦
      Disjoint (prodToE2 '' Q_neg i) (prodToE2 '' Q_neg j) := by
    have hdisj_sp := pairwise_disjoint_perronSprout M v α hv_mono hα_pos.le hα_lt.le
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    exact Set.disjoint_left.mp (hdisj_sp hij) (hQn_sprout i hp)
      ((prodToE2.injective hpq) ▸ hQn_sprout j hq)
  have hlvl_ge :
      ENNReal.ofReal ((9 / 400 : ℝ) *
          (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩)) ≤
        volume {x | (1 / 4 : ℝ≥0∞) < directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} := by
    have hsub_lvl : (⋃ j : Fin (2 ^ M), prodToE2 '' Q_neg j) ⊆
        {x | (1 / 4 : ℝ≥0∞) < directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} :=
      iUnion_subset hQn_lvl
    have hunion_vol :
        volume (⋃ j : Fin (2 ^ M), prodToE2 '' Q_neg j) =
          ∑ j : Fin (2 ^ M), volume (prodToE2 '' Q_neg j) := by
      rw [measure_iUnion hdisj_Qn fun j ↦ measurableSet_prodToE2_image (hQn_meas j), tsum_fintype]
    have hsum_eq :
        ∑ j : Fin (2 ^ M), volume (prodToE2 '' Q_neg j) =
          ENNReal.ofReal ((9 / 400 : ℝ) *
            (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩)) := by
      have hterm : ∀ j : Fin (2 ^ M), volume (prodToE2 '' Q_neg j) =
          ENNReal.ofReal ((9 / 400 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩)) :=
        fun j ↦ (volume_prodToE2_image (hQn_meas j)).trans (hQn_vol j)
      simp_rw [hterm]
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ M))),
          0 ≤ (9 / 400 : ℝ) * (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) :=
        fun j _ ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (hv_mono.monotone (Fin.mk_le_mk.2
          (by omega))))
      rw [← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
      congr 2
      let F : ℕ → ℝ := fun i ↦ if h : i < 2 ^ M + 1 then v ⟨i, h⟩ else 0
      have hF_eval : ∀ (i : ℕ) (hi : i < 2 ^ M + 1), F i = v ⟨i, hi⟩ := by
        intro i hi
        dsimp only [F]
        split_ifs
        rfl
      have hsum_F : ∑ j : Fin (2 ^ M), (v ⟨j.1 + 1, by omega⟩ - v ⟨j.1, by omega⟩) =
          ∑ j : Fin (2 ^ M), (F (j.1 + 1) - F j.1) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hF_eval (j.1 + 1) (by omega), hF_eval j.1 (by omega)]
      rw [hsum_F, sum_fin_sub F, hF_eval (2 ^ M) (Nat.lt_succ_self _),
        hF_eval 0 (Nat.zero_lt_succ _)]
    calc ENNReal.ofReal ((9 / 400 : ℝ) *
            (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩))
        = volume (⋃ j : Fin (2 ^ M), prodToE2 '' Q_neg j) := (hsum_eq ▸ hunion_vol).symm
      _ ≤ volume {x | (1 / 4 : ℝ≥0∞) <
            directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} := measure_mono hsub_lvl
  refine ⟨X, hX_meas, hX_pos, hX_ne_top, ?_⟩
  have hv_diff_nonneg : 0 ≤ v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩ :=
    sub_nonneg.mpr (hv_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _)))
  have hpow_α : α ^ (2 * M) ≤ 4 * α ^ (2 * N) := by
    have h2N : 2 * N = 2 * M + 2 := by omega
    rw [h2N, pow_add]
    have hsq : (1 / 4 : ℝ) ≤ α ^ 2 := by nlinarith
    have hpow_nn : 0 ≤ α ^ (2 * M) := pow_nonneg hα_pos.le _
    nlinarith
  have hfrac_α : (1 - α) / (1 + α) ≤ 4 * (1 - α) := by
    have h1 : 1 ≤ 1 + α := by linarith
    have h2 : (1 - α) / (1 + α) ≤ 1 - α := div_le_self (sub_nonneg.mpr hα_lt.le) h1
    linarith [sub_nonneg.mpr hα_lt.le]
  have hreal_ineq :
      (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
          ((v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) ≤
        100 * (α ^ (2 * N) + G * (1 - α)) *
          ((9 / 400 : ℝ) * (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩)) := by
    have hterm : α ^ (2 * M) + G * ((1 - α) / (1 + α)) ≤ 4 * (α ^ (2 * N) + G * (1 - α)) := by
      nlinarith
    calc (α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
            ((v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)
        ≤ (4 * (α ^ (2 * N) + G * (1 - α))) *
            ((v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2) := by
          gcongr
      _ = 2 * (α ^ (2 * N) + G * (1 - α)) *
            (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) := by ring
      _ ≤ 100 * (α ^ (2 * N) + G * (1 - α)) *
            ((9 / 400 : ℝ) * (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩)) := by
          have hpos_mid : 0 ≤ α ^ (2 * N) + G * (1 - α) :=
            add_nonneg (pow_nonneg hα_pos.le _) (mul_nonneg hG_nonneg (sub_nonneg.mpr hα_lt.le))
          nlinarith
  calc volume X
      = volume P_prod := hX_vol
    _ ≤ ENNReal.ofReal ((α ^ (2 * M) + G * ((1 - α) / (1 + α))) *
          ((v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩) / 2)) := hP_le
    _ ≤ ENNReal.ofReal (100 * (α ^ (2 * N) + G * (1 - α)) *
          ((9 / 400 : ℝ) * (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩))) :=
        ENNReal.ofReal_le_ofReal hreal_ineq
    _ = ENNReal.ofReal 100 *
          (ENNReal.ofReal (α ^ (2 * N)) + perronFactor U * ENNReal.ofReal (1 - α)) *
          ENNReal.ofReal ((9 / 400 : ℝ) *
            (v ⟨2 ^ M, Nat.lt_succ_self _⟩ - v ⟨0, Nat.zero_lt_succ _⟩)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (pow_nonneg hα_pos.le _)
            (mul_nonneg hG_nonneg (sub_nonneg.mpr hα_lt.le)),
          ENNReal.ofReal_mul hG_nonneg, hG_ofReal]
    _ ≤ ENNReal.ofReal 100 *
          (ENNReal.ofReal (α ^ (2 * N)) + perronFactor U * ENNReal.ofReal (1 - α)) *
          volume {x | (1 / 4 : ℝ≥0∞) < directionalMaximalOp (U : Set ℝ) (X.indicator 1) x} :=
        mul_le_mul_right hlvl_ge _

/-- Quantitative `L^p(ℝ²)` operator-norm lower bound on a `2 ^ N`-element finite slope set `U`
obtained by combining `hareRonning_perronTree_levelSet` with Chebyshev's inequality at `t = 1/4`. -/
theorem hareRonning_lp_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {U : Finset ℝ}, U.card = 2 ^ N →
        ∀ {α : ℝ}, α ∈ Set.Ico (1 - ε₀) 1 →
        ∀ {p : ℝ≥0∞}, 1 < p → p < ⊤ →
          (ENNReal.ofReal (1 / 4 : ℝ)) ^ p.toReal ≤
            ENNReal.ofReal C *
              (ENNReal.ofReal (α ^ (2 * N)) + perronFactor U * ENNReal.ofReal (1 - α)) *
              (directionalMaximalLpNorm (U : Set ℝ) p) ^ p.toReal := by
  obtain ⟨C, hC_pos, ε₀, hε₀_pos, hε₀_lt, htree⟩ := hareRonning_perronTree_levelSet
  refine ⟨C, hC_pos, ε₀, hε₀_pos, hε₀_lt, fun {N} hN {U} hcard {α} hα {p} hp1 hp_top ↦ ?_⟩
  obtain ⟨X, hX_meas, hX_pos, hX_ne_top, hX_le⟩ := htree hN hcard hα
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  set t : ℝ≥0∞ := ENNReal.ofReal (1 / 4 : ℝ)
  have ht_eq : t = (1 / 4 : ℝ≥0∞) := by
    dsimp only [t]
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hcheb := le_directionalMaximalLpNorm_pow_of_levelSet (Ω := (U : Set ℝ))
    hp0 hp_ne_top hX_meas hX_pos hX_ne_top t
  rw [ht_eq] at hcheb
  set K : ℝ≥0∞ := ENNReal.ofReal C *
    (ENNReal.ofReal (α ^ (2 * N)) + perronFactor U * ENNReal.ofReal (1 - α))
  set S : ℝ≥0∞ := volume {x | (1 / 4 : ℝ≥0∞) < directionalMaximalOp (U : Set ℝ) (X.indicator 1) x}
  have hS_eq : t ^ p.toReal * S = (t ^ p.toReal * (S / volume X)) * volume X := by
    rw [ENNReal.div_eq_inv_mul]
    calc t ^ p.toReal * S
        = t ^ p.toReal * S * ((volume X)⁻¹ * volume X) := by
          rw [ENNReal.inv_mul_cancel hX_pos.ne' hX_ne_top, mul_one]
      _ = (t ^ p.toReal * ((volume X)⁻¹ * S)) * volume X := by ring
  have hmul_cheb : t ^ p.toReal * S ≤
      (directionalMaximalLpNorm (U : Set ℝ) p) ^ p.toReal * volume X := by
    rw [hS_eq, ht_eq]
    gcongr
  have htot : t ^ p.toReal * volume X ≤
      (K * (directionalMaximalLpNorm (U : Set ℝ) p) ^ p.toReal) * volume X := by
    calc t ^ p.toReal * volume X
        ≤ t ^ p.toReal * (K * S) := by gcongr
      _ = K * (t ^ p.toReal * S) := by ring
      _ ≤ K * ((directionalMaximalLpNorm (U : Set ℝ) p) ^ p.toReal * volume X) := by gcongr
      _ = (K * (directionalMaximalLpNorm (U : Set ℝ) p) ^ p.toReal) * volume X := by ring
  exact (ENNReal.mul_le_mul_iff_left hX_pos.ne' hX_ne_top).mp htot

/-- **Finite Perron capacity implies $L^p$ unboundedness**: if `perronCapacity Ω < ⊤`, then
`directionalMaximalOp Ω` is not bounded on `L^p(ℝ²)` for any `1 < p < ∞`. -/
theorem hareRonning_not_isDirectionalMaximalBounded_of_perronCapacity_lt_top {Ω : Set ℝ}
    (hP : perronCapacity Ω < ⊤) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalBounded Ω p := by
  intro hB
  obtain ⟨C, hC_pos, ε₀, hε₀_pos, hε₀_lt, hlow_all⟩ := hareRonning_lp_lower_bound
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hp_ne_top : p ≠ ⊤ := hp_top.ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  set M : ℝ≥0∞ := directionalMaximalLpNorm Ω p
  have hM_ne_top : M ≠ ⊤ := ((isDirectionalMaximalBounded_iff Ω p).mp hB).ne
  have hMpow_ne_top : M ^ p.toReal ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg hp_pos.le hM_ne_top).ne
  set P : ℝ≥0∞ := 2 * perronCapacity Ω
  have hP_ne_top : P ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hP.ne
  obtain ⟨N, U, hN_mono, hN_pos, hU_spec⟩ := exists_strictMono_perronFactor_lt_two_mul hP
  set c : ℝ := (1 / 4 : ℝ) ^ p.toReal
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) p.toReal
  set M_real : ℝ := (M ^ p.toReal).toReal
  have hM_nonneg : 0 ≤ M_real := ENNReal.toReal_nonneg
  set P_real : ℝ := P.toReal
  have hP_nonneg : 0 ≤ P_real := ENNReal.toReal_nonneg
  have hbound_real : ∀ (k : ℕ) {α : ℝ}, α ∈ Set.Ico (1 - ε₀) 1 →
      c ≤ C * (α ^ (2 * N k) + P_real * (1 - α)) * M_real := by
    intro k α hα
    have hα_nonneg : 0 ≤ α := by linarith [hα.1]
    have hlow := hlow_all (hN_pos k) (hU_spec k).2.1 hα hp1 hp_top
    have hmono : (directionalMaximalLpNorm (U k : Set ℝ) p) ^ p.toReal ≤ M ^ p.toReal :=
      ENNReal.rpow_le_rpow (directionalMaximalLpNorm_mono_slopes (hU_spec k).1 p) hp_pos.le
    have hpf : perronFactor (U k) ≤ P := (hU_spec k).2.2.le
    have h1 : (ENNReal.ofReal (1 / 4 : ℝ)) ^ p.toReal ≤
        ENNReal.ofReal C * (ENNReal.ofReal (α ^ (2 * N k)) + P * ENNReal.ofReal (1 - α)) *
          M ^ p.toReal := by
      calc (ENNReal.ofReal (1 / 4 : ℝ)) ^ p.toReal
          ≤ ENNReal.ofReal C *
              (ENNReal.ofReal (α ^ (2 * N k)) + perronFactor (U k) * ENNReal.ofReal (1 - α)) *
              (directionalMaximalLpNorm (U k : Set ℝ) p) ^ p.toReal := hlow
        _ ≤ ENNReal.ofReal C *
              (ENNReal.ofReal (α ^ (2 * N k)) + P * ENNReal.ofReal (1 - α)) *
              M ^ p.toReal := by gcongr
    have hfin_rhs :
        ENNReal.ofReal C * (ENNReal.ofReal (α ^ (2 * N k)) + P * ENNReal.ofReal (1 - α)) *
            M ^ p.toReal ≠ ⊤ :=
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr
            ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hP_ne_top ENNReal.ofReal_ne_top⟩))
        hMpow_ne_top
    have h2 := ENNReal.toReal_mono hfin_rhs h1
    have h4 : (ENNReal.ofReal (1 / 4 : ℝ) ^ p.toReal).toReal = c := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by norm_num)]
    rw [h4, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le,
      ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top hP_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (pow_nonneg hα_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith [hα.2])] at h2
    exact h2
  have hM_pos : 0 < M_real := by
    by_contra hle
    have h0 : M_real = 0 := le_antisymm (not_lt.mp hle) hM_nonneg
    have hcontra := hbound_real 0 (α := 1 - ε₀) ⟨le_rfl, by linarith⟩
    rw [h0, mul_zero] at hcontra
    linarith
  obtain ⟨m, hm⟩ :=
    exists_nat_gt (max (2 * C * (P_real + 1) * M_real / c) (1 / ε₀))
  have hm_bound : 2 * C * (P_real + 1) * M_real / c < (m : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hm
  have hm_eps : 1 / ε₀ < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  let α : ℝ := 1 - 1 / ((m : ℝ) + 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hα_lo : 1 - ε₀ ≤ α := by
    dsimp only [α]
    have h1 : 1 / ((m : ℝ) + 2) ≤ ε₀ := by
      rw [div_le_iff₀ hm_pos]
      have h2 : 1 < (m : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hm_eps
      nlinarith
    linarith
  have hα_hi : α < 1 := by
    dsimp only [α]
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  have hα_nonneg : 0 ≤ α := by linarith
  have hsecond : C * P_real * (1 - α) * M_real < c / 2 := by
    have hsub : 1 - α = 1 / ((m : ℝ) + 2) := by dsimp only [α]; ring
    rw [hsub]
    have hgt : 2 * C * (P_real + 1) * M_real / c < (m : ℝ) + 2 := by linarith
    have hmul_c : 2 * C * (P_real + 1) * M_real < ((m : ℝ) + 2) * c :=
      (div_lt_iff₀ hc_pos).mp hgt
    have heq : C * P_real * (1 / ((m : ℝ) + 2)) * M_real =
        (C * P_real * M_real) / ((m : ℝ) + 2) := by ring
    rw [heq, div_lt_iff₀ hm_pos]
    nlinarith
  have hα_sq_lt : α ^ 2 < 1 := by nlinarith
  have htend : Tendsto (fun k : ℕ ↦ α ^ (2 * k)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg α) hα_sq_lt
    simpa only [← pow_mul] using h
  have hpos_eps : 0 < c / (2 * C * M_real) := by positivity
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htend (c / (2 * C * M_real)) hpos_eps
  have hk_self := hk k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα_nonneg _)] at hk_self
  have hk_le : k ≤ N k := hN_mono.id_le k
  have hpow_le : α ^ (2 * N k) ≤ α ^ (2 * k) :=
    pow_le_pow_of_le_one hα_nonneg hα_hi.le (by omega)
  have hfirst : C * α ^ (2 * N k) * M_real < c / 2 := by
    have h1 : C * α ^ (2 * k) * M_real < C * (c / (2 * C * M_real)) * M_real := by
      have hC_pos' : 0 < C * M_real := mul_pos hC_pos hM_pos
      nlinarith
    have h2 : C * (c / (2 * C * M_real)) * M_real = c / 2 := by
      field_simp [hC_pos.ne', hM_pos.ne']
    nlinarith
  have htot := hbound_real k ⟨hα_lo, hα_hi⟩
  linarith

/-- Any set of slopes `Ω ⊆ ℝ` with finite Perron capacity (`perronCapacity Ω < ⊤`) is not
finitely lacunary. -/
@[megatheorem_corollary]
theorem hareRonning_not_isFinitelyLacunary_of_perronCapacity_lt_top {Ω : Set ℝ}
    (hP : perronCapacity Ω < ⊤) : ¬ IsFinitelyLacunary Ω :=
  bateman_not_isFinitelyLacunary_of_unbounded_slope (p := 2) (by norm_num) (by norm_num)
    (hareRonning_not_isDirectionalMaximalBounded_of_perronCapacity_lt_top hP
      (by norm_num) (by norm_num))

/-- Any set of slopes `Ω ⊆ ℝ` with finite Perron capacity (`perronCapacity Ω < ⊤`) admits Kakeya
blows. -/
@[megatheorem_corollary]
theorem hareRonning_hasKakeyaBlow_of_perronCapacity_lt_top {Ω : Set ℝ}
    (hP : perronCapacity Ω < ⊤) : HasKakeyaBlow Ω :=
  bateman_hasKakeyaBlow_of_unbounded_slope (p := 2) (by norm_num) (by norm_num)
    (hareRonning_not_isDirectionalMaximalBounded_of_perronCapacity_lt_top hP
      (by norm_num) (by norm_num))

private lemma perronCapacity_range_le_of_strictMono_le {u : ℕ → ℝ} (hu : StrictMono u) {C : ℝ}
    (hC : ∀ (k l : ℕ), 0 < l → l ≤ k →
      (u (k + 2 * l) - u (k + l)) / (u (k + l) - u k) +
        (u (k + l) - u k) / (u (k + 2 * l) - u (k + l)) ≤ C) :
    perronCapacity (Set.range u) ≤ ENNReal.ofReal (max 2 C) := by
  refine perronCapacity_le_of_forall_pos_exists fun N _ ↦ ?_
  let v : ℕ → ℝ := fun j ↦ u (2 ^ N + j)
  have hv : StrictMono v := fun i j hij ↦ hu (by omega)
  let U : Finset ℝ := (Finset.range (2 ^ N)).image v
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
    exact ⟨2 ^ N + j, rfl⟩
  · rw [Finset.card_image_of_injective _ hv.injective, Finset.card_range]
  · refine perronFactor_le_of_strictMono (hv.strictMonoOn _) (le_max_left 2 C)
      fun k l hl hkl ↦ ?_
    have hle : l ≤ 2 ^ N + k := by omega
    have h1 := hC (2 ^ N + k) l hl hle
    have ha1 : 2 ^ N + k + l = 2 ^ N + (k + l) := by omega
    have ha2 : 2 ^ N + k + 2 * l = 2 ^ N + (k + 2 * l) := by omega
    rw [ha1, ha2] at h1
    exact h1.trans (le_max_right 2 C)

/-- **Hare–Rönning sequence criterion** (1998): if `u : ℕ → ℝ` is strictly increasing with
uniformly bounded Perron ratios for `0 < l ≤ k`, then `directionalMaximalOp (Set.range u)` is
unbounded on `L^p(ℝ²)` for every `1 < p < ∞`. -/
theorem hareRonning_not_isDirectionalMaximalBounded_of_seq {u : ℕ → ℝ} (hu : StrictMono u)
    {C : ℝ} (hC : ∀ (k l : ℕ), 0 < l → l ≤ k →
      (u (k + 2 * l) - u (k + l)) / (u (k + l) - u k) +
        (u (k + l) - u k) / (u (k + 2 * l) - u (k + l)) ≤ C)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p < ⊤) :
    ¬ IsDirectionalMaximalBounded (Set.range u) p :=
  hareRonning_not_isDirectionalMaximalBounded_of_perronCapacity_lt_top
    (lt_of_le_of_lt (perronCapacity_range_le_of_strictMono_le hu hC) ENNReal.ofReal_lt_top)
    hp1 hp_top

end PaperLib.MeasureTheory
