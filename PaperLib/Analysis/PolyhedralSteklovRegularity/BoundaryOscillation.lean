/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Constant Boundary-Face Oscillation Inequalities

Integral averages, elementwise Lipschitz oscillation estimates, exact face variance identities,
and unconditional piecewise-constant boundary-face oscillation inequalities in the fractional
boundary Sobolev scale `H^\sigma(\partial\Omega)` with respect to
`PaperLib.frontierSurfaceMeasure`.

## Main declarations
* `setIntegralMean`, `setIntegralMean_def`, `setIntegralMean_const`,
  `setIntegralMean_congr_ae`, `setIntegralMean_eq_zero_of_measure_zero`,
  `abs_sub_setIntegralMean_le`.
* `piecewiseBoundaryConst`, `piecewiseBoundaryConst_def`,
  `piecewiseBoundaryConst_apply_of_pairwiseDisjoint`, `piecewiseBoundaryConst_ae_eq_on_face`.
* `setIntegral_sq_sub_setIntegralMean_eq_double_integral`,
  `setIntegral_sq_sub_setIntegralMean_le_lintegral`,
  `sum_setIntegral_sq_sub_mean_le_boundarySlobodeckijEnergy`,
  `sum_setIntegral_sq_sub_mean_le_sSup_boundarySlobodeckijEnergy`.
* `sum_setIntegral_sq_sub_mean_le_of_shape_regular`,
  `setIntegral_biUnion_sq_sub_piecewiseBoundaryConst`,
  `sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le_seminorm`,
  `sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le`.
* `setIntegralMean_Ioo_zero_one_id`, `setIntegral_sq_sub_setIntegralMean_Ioo_zero_one_id`,
  `exists_shape_regular_witness_unitSquareOpens`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal

open PaperLib

namespace TauCeti

/-! ### Integral mean and elementwise Lipschitz oscillation -/

section IntegralMean
variable {Y : Type*} [MeasurableSpace Y]
/-- Integral average `\mu(s)^{-1} \int_s f\,d\mu` on a subset `s`, defaulting to `0` when
`\mu(s) = 0` or `\mu(s) = \infty`. -/
def setIntegralMean (μ : Measure Y) (s : Set Y) (f : Y → ℝ) : ℝ :=
  (μ s).toReal⁻¹ * ∫ x in s, f x ∂μ

/-- Explicit definitional formula for `TauCeti.setIntegralMean`. -/
theorem setIntegralMean_def (μ : Measure Y) (s : Set Y) (f : Y → ℝ) :
    setIntegralMean μ s f = (μ s).toReal⁻¹ * ∫ x in s, f x ∂μ := by rfl

/-- The integral mean of the zero function is `0`. -/
@[simp] theorem setIntegralMean_zero (μ : Measure Y) (s : Set Y) :
    setIntegralMean μ s 0 = 0 := by simp [setIntegralMean_def]

/-- The integral mean on the empty set is `0`. -/
@[simp] theorem setIntegralMean_empty (μ : Measure Y) (f : Y → ℝ) :
    setIntegralMean μ ∅ f = 0 := by simp [setIntegralMean_def]

/-- The integral mean vanishes on any set of measure zero. -/
theorem setIntegralMean_eq_zero_of_measure_zero {μ : Measure Y} {s : Set Y}
    (hs : μ s = 0) (f : Y → ℝ) : setIntegralMean μ s f = 0 := by simp [setIntegralMean_def, hs]

/-- Almost-everywhere congruence of `TauCeti.setIntegralMean` on `s`. -/
theorem setIntegralMean_congr_ae {μ : Measure Y} {s : Set Y} {f g : Y → ℝ}
    (h : f =ᵐ[μ.restrict s] g) : setIntegralMean μ s f = setIntegralMean μ s g := by
  rw [setIntegralMean_def, setIntegralMean_def, integral_congr_ae h]

/-- The integral mean of a constant function `c` on a set `s` with `0 < \mu(s) < \infty` is `c`. -/
theorem setIntegralMean_const {μ : Measure Y} {s : Set Y}
    (hpos : 0 < μ s) (hfin : μ s ≠ ⊤) (c : ℝ) : setIntegralMean μ s (fun _ ↦ c) = c := by
  have hreal : 0 < (μ s).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [setIntegralMean_def, setIntegral_const, smul_eq_mul, Measure.real,
    ← mul_assoc, inv_mul_cancel₀ hreal.ne', one_mul]

/-- Elementwise Lipschitz oscillation bound: if `\alpha` is `L_\alpha`-Lipschitz and integrable on a
measurable set `s` with `0 < \mu(s) < \infty` and pairwise distances bounded by `h_\kappa`, then
`|\alpha(x) - \mathrm{avg}_{\mu, s}(\alpha)| \le L_\alpha h_\kappa` for every `x \in s`. -/
theorem abs_sub_setIntegralMean_le {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    {μ : Measure X} {s : Set X} {α : X → ℝ} {Lα hκ : ℝ} (hL : 0 ≤ Lα)
    (hpos : 0 < μ s) (hfin : μ s ≠ ⊤) (hs : MeasurableSet s) (hα_int : IntegrableOn α s μ)
    (hα_lip : ∀ x ∈ s, ∀ y ∈ s, |α x - α y| ≤ Lα * ‖x - y‖)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ hκ) {x : X} (hx : x ∈ s) :
    |α x - setIntegralMean μ s α| ≤ Lα * hκ := by
  have hreal : 0 < (μ s).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have hint_c : IntegrableOn (fun _ : X ↦ α x) s μ := integrableOn_const hfin
  have hdiff : α x - setIntegralMean μ s α = (μ s).toReal⁻¹ * ∫ y in s, (α x - α y) ∂μ := by
    rw [setIntegralMean_def, integral_sub hint_c hα_int, setIntegral_const, smul_eq_mul,
      Measure.real]
    field_simp [hreal.ne']
  have hbound : ∀ y ∈ s, ‖α x - α y‖ ≤ Lα * hκ := fun y hy ↦ by
    rw [Real.norm_eq_abs]
    exact (hα_lip x hx y hy).trans (mul_le_mul_of_nonneg_left (hdiam x hx y hy) hL)
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hreal), ← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hint_c.sub hα_int).norm (integrableOn_const hfin) hs hbound))
    (inv_nonneg.mpr hreal.le)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc, inv_mul_cancel₀ hreal.ne', one_mul]
end IntegralMean

/-! ### Exact face variance identity -/

section FaceVariance
variable {Y : Type*} [MeasurableSpace Y]
private lemma integrableOn_sq_sub_const {μ : Measure Y} {e : Set Y}
    (hfin : μ e ≠ ⊤) {g : Y → ℝ} (hg : MemLp g 2 (μ.restrict e)) (m : ℝ) :
    IntegrableOn (fun y ↦ (g y - m) ^ 2) e μ := by
  have : IsFiniteMeasure (μ.restrict e) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have heq : (fun y ↦ (g y - m) ^ 2) = fun y ↦ g y ^ 2 - 2 * m * g y + m ^ 2 := by ext y; ring
  rw [heq]
  exact (hg.integrable_sq.sub ((hg.integrable one_le_two).const_mul (2 * m))).add
    (integrableOn_const hfin)

private lemma inner_setIntegral_sq_sub_eq {μ : Measure Y} {e : Set Y}
    (hpos : 0 < μ e) (hfin : μ e ≠ ⊤) {g : Y → ℝ} (hg : MemLp g 2 (μ.restrict e)) (x : Y) :
    ∫ y in e, (g x - g y) ^ 2 ∂μ = (μ e).toReal * (g x - setIntegralMean μ e g) ^ 2 +
      ∫ y in e, (g y - setIntegralMean μ e g) ^ 2 ∂μ := by
  let m := setIntegralMean μ e g
  have hreal : 0 < (μ e).toReal := ENNReal.toReal_pos hpos.ne' hfin
  have : IsFiniteMeasure (μ.restrict e) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  have hint_g : IntegrableOn g e μ := hg.integrable one_le_two
  have hint_c : IntegrableOn (fun _ : Y ↦ m) e μ := integrableOn_const hfin
  have hmean_zero : ∫ y in e, (g y - m) ∂μ = 0 := by
    rw [integral_sub hint_g hint_c, setIntegral_const, smul_eq_mul, Measure.real]
    dsimp only [m]
    rw [setIntegralMean_def, ← mul_assoc, mul_inv_cancel₀ hreal.ne', one_mul, sub_self]
  have hexp : (fun y ↦ (g x - g y) ^ 2) =
      fun y ↦ ((g x - m) ^ 2 - 2 * (g x - m) * (g y - m)) + (g y - m) ^ 2 := by ext y; ring
  have hint1 : IntegrableOn (fun _ : Y ↦ (g x - m) ^ 2) e μ := integrableOn_const hfin
  have hint2 : IntegrableOn (fun y ↦ 2 * (g x - m) * (g y - m)) e μ :=
    (hint_g.sub hint_c).const_mul (2 * (g x - m))
  have hint12 : IntegrableOn (fun y ↦ (g x - m) ^ 2 - 2 * (g x - m) * (g y - m)) e μ :=
    hint1.sub hint2
  rw [hexp, integral_add hint12 (integrableOn_sq_sub_const hfin hg m), integral_sub hint1 hint2,
    setIntegral_const, smul_eq_mul, Measure.real, integral_const_mul, hmean_zero, mul_zero,
    sub_zero]

/-- Exact variance identity `2 \mu(e) \int_e (g - \mathrm{avg}_{\mu, e}(g))^2\,d\mu =
\int_e \int_e (g(x) - g(y))^2\,d\mu(y)\,d\mu(x)` on any finite-measure subset `e` with
`0 < \mu(e) < \infty` and `g \in L^2(\mu|_e)`. -/
theorem setIntegral_sq_sub_setIntegralMean_eq_double_integral {μ : Measure Y} {e : Set Y}
    (hpos : 0 < μ e) (hfin : μ e ≠ ⊤) {g : Y → ℝ} (hg : MemLp g 2 (μ.restrict e)) :
    2 * (μ e).toReal * ∫ x in e, (g x - setIntegralMean μ e g) ^ 2 ∂μ =
      ∫ x in e, (∫ y in e, (g x - g y) ^ 2 ∂μ) ∂μ := by
  have hinner : (fun x ↦ ∫ y in e, (g x - g y) ^ 2 ∂μ) =
      fun x ↦ (μ e).toReal * (g x - setIntegralMean μ e g) ^ 2 +
        ∫ y in e, (g y - setIntegralMean μ e g) ^ 2 ∂μ :=
    funext (inner_setIntegral_sq_sub_eq hpos hfin hg)
  rw [hinner, integral_add ((integrableOn_sq_sub_const hfin hg _).const_mul _)
    (integrableOn_const hfin), integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]
  ring
end FaceVariance

/-! ### Piecewise-constant boundary-face interpolant and oscillation inequalities -/

section BoundaryFaceOscillation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*}
/-- Piecewise-constant boundary-face interpolant
`I_0^b g(x) = \sum_{k \in F} \mathbf{1}_{e_k}(x)\,\mathrm{avg}_{\sigma_\Omega, e_k}(g)`. -/
def piecewiseBoundaryConst (Ω : Set (WithLp 2 (ℝ × E))) (F : Finset ι)
    (e : ι → Set (WithLp 2 (ℝ × E))) (g : WithLp 2 (ℝ × E) → ℝ) (x : WithLp 2 (ℝ × E)) : ℝ :=
  ∑ k ∈ F, (e k).indicator (fun _ ↦ setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) x

/-- Explicit definitional formula for `TauCeti.piecewiseBoundaryConst`. -/
theorem piecewiseBoundaryConst_def (Ω : Set (WithLp 2 (ℝ × E))) (F : Finset ι)
    (e : ι → Set (WithLp 2 (ℝ × E))) (g : WithLp 2 (ℝ × E) → ℝ) (x : WithLp 2 (ℝ × E)) :
    piecewiseBoundaryConst Ω F e g x =
      ∑ k ∈ F, (e k).indicator (fun _ ↦ setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) x := by
  rfl

/-- On an empty face index set, `TauCeti.piecewiseBoundaryConst` vanishes identically. -/
@[simp] theorem piecewiseBoundaryConst_empty (Ω : Set (WithLp 2 (ℝ × E)))
    (e : ι → Set (WithLp 2 (ℝ × E))) (g : WithLp 2 (ℝ × E) → ℝ) (x : WithLp 2 (ℝ × E)) :
    piecewiseBoundaryConst Ω (∅ : Finset ι) e g x = 0 := by simp [piecewiseBoundaryConst_def]

/-- `TauCeti.piecewiseBoundaryConst` of the zero function vanishes identically. -/
@[simp] theorem piecewiseBoundaryConst_zero (Ω : Set (WithLp 2 (ℝ × E))) (F : Finset ι)
    (e : ι → Set (WithLp 2 (ℝ × E))) (x : WithLp 2 (ℝ × E)) :
    piecewiseBoundaryConst Ω F e 0 x = 0 := by simp [piecewiseBoundaryConst_def]

/-- On a pairwise disjoint family of faces, `TauCeti.piecewiseBoundaryConst` evaluates to the
face integral mean on each face `e_k`. -/
theorem piecewiseBoundaryConst_apply_of_pairwiseDisjoint {Ω : Set (WithLp 2 (ℝ × E))}
    {F : Finset ι} {e : ι → Set (WithLp 2 (ℝ × E))}
    (hdisj : (F : Set ι).PairwiseDisjoint e) {k : ι} (hk : k ∈ F)
    (g : WithLp 2 (ℝ × E) → ℝ) {x : WithLp 2 (ℝ × E)} (hx : x ∈ e k) :
    piecewiseBoundaryConst Ω F e g x = setIntegralMean (frontierSurfaceMeasure Ω) (e k) g := by
  classical
  rw [piecewiseBoundaryConst_def, ← Finset.insert_erase hk,
    Finset.sum_insert (Finset.notMem_erase k F), indicator_of_mem hx,
    Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
      (Set.disjoint_left.mp (hdisj hk (Finset.mem_of_mem_erase hj)
        (Finset.ne_of_mem_erase hj).symm) hx) _, add_zero]

/-- On a `\sigma_\Omega`-almost-disjoint family of faces, `TauCeti.piecewiseBoundaryConst` agrees
almost everywhere on each measurable face `e_k` with the constant face mean
`\mathrm{avg}_{\sigma_\Omega, e_k}(g)`. -/
theorem piecewiseBoundaryConst_ae_eq_on_face {Ω : Set (WithLp 2 (ℝ × E))} {F : Finset ι}
    {e : ι → Set (WithLp 2 (ℝ × E))}
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    {k : ι} (hk : k ∈ F) (hmeas : MeasurableSet (e k)) (g : WithLp 2 (ℝ × E) → ℝ) :
    piecewiseBoundaryConst Ω F e g =ᵐ[(frontierSurfaceMeasure Ω).restrict (e k)]
      fun _ ↦ setIntegralMean (frontierSurfaceMeasure Ω) (e k) g := by
  classical
  let μ := frontierSurfaceMeasure Ω
  have hnull : μ (⋃ j ∈ F.erase k, e k ∩ e j) = 0 := nonpos_iff_eq_zero.mp <|
    (measure_biUnion_finset_le (F.erase k) fun j ↦ e k ∩ e j).trans_eq <|
      Finset.sum_eq_zero fun j hj ↦
        hdisj k hk j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  have hae_not : ∀ᵐ x ∂μ.restrict (e k), x ∉ ⋃ j ∈ F.erase k, e j := by
    rw [ae_restrict_iff' hmeas, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    push Not at hx; rcases mem_iUnion₂.mp hx.2 with ⟨j, hj, hxj⟩
    exact mem_iUnion₂.mpr ⟨j, hj, hx.1, hxj⟩
  filter_upwards [ae_restrict_mem hmeas, hae_not] with x hxk hxnot
  rw [piecewiseBoundaryConst_def, ← Finset.insert_erase hk,
    Finset.sum_insert (Finset.notMem_erase k F), indicator_of_mem hxk,
    Finset.sum_eq_zero fun j hj ↦ indicator_of_notMem
      (fun hxj ↦ hxnot (mem_iUnion₂.mpr ⟨j, hj, hxj⟩)) _, add_zero]

/-- Single-face oscillation bound relating the `L^2` variance on `e` to the local double
Slobodeckij lintegral over `e \times e`. -/
theorem setIntegral_sq_sub_setIntegralMean_le_lintegral {Ω e : Set (WithLp 2 (ℝ × E))}
    {σ h : ℝ} (hσ : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * σ)
    (he_meas : MeasurableSet e) (hpos : 0 < frontierSurfaceMeasure Ω e)
    (hfin : frontierSurfaceMeasure Ω e ≠ ⊤) (hh0 : 0 ≤ h)
    (hdiam : ∀ x ∈ e, ∀ y ∈ e, ‖x - y‖ ≤ h) {g : WithLp 2 (ℝ × E) → ℝ}
    (hg_lp : MemLp g 2 ((frontierSurfaceMeasure Ω).restrict e))
    (hE_fin : (∫⁻ x in e, ∫⁻ y in e,
      ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))
      ∂frontierSurfaceMeasure Ω ∂frontierSurfaceMeasure Ω) ≠ ⊤) :
    ∫ x in e, (g x - setIntegralMean (frontierSurfaceMeasure Ω) e g) ^ 2
        ∂frontierSurfaceMeasure Ω ≤
      (h ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) / (2 * (frontierSurfaceMeasure Ω e).toReal)) *
        (∫⁻ x in e, ∫⁻ y in e,
          ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ))
          ∂frontierSurfaceMeasure Ω ∂frontierSurfaceMeasure Ω).toReal := by
  let μ := frontierSurfaceMeasure Ω; let α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * σ
  have hreal : 0 < (μ e).toReal := ENNReal.toReal_pos hpos.ne' hfin
  by_cases hh_zero : h = 0
  · have hdouble0 : ∫ x in e, (∫ y in e, (g x - g y) ^ 2 ∂μ) ∂μ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
          simp [sub_eq_zero.mp (norm_le_zero_iff.mp (hh_zero ▸ hdiam x hx y hy))]
    have hvar0 := setIntegral_sq_sub_setIntegralMean_eq_double_integral hpos hfin hg_lp
    rw [hdouble0] at hvar0; rw [(mul_eq_zero.mp hvar0).resolve_left (by positivity)]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hh0 α) (by positivity)) ENNReal.toReal_nonneg
  · have hh_pos : 0 < h := lt_of_le_of_ne hh0 (Ne.symm hh_zero)
    have hpw : ∀ x ∈ e, ∀ y ∈ e, ENNReal.ofReal ((g x - g y) ^ 2) ≤
        ENNReal.ofReal (h ^ α) * ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ α) :=
      fun x hx y hy ↦ by
        by_cases hgxy : g x = g y; · simp [hgxy]
        have hd_pos : 0 < ‖x - y‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun h0 ↦ hgxy (congrArg g h0))
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hh0 α)]
        refine ENNReal.ofReal_le_ofReal ?_; rw [mul_div_left_comm]
        exact le_mul_of_one_le_right (sq_nonneg _)
          ((one_le_div (Real.rpow_pos_of_pos hd_pos α)).mpr
            (Real.rpow_le_rpow hd_pos.le (hdiam x hx y hy) hσ))
    have hint_inner : ∀ x : WithLp 2 (ℝ × E), IntegrableOn (fun y ↦ (g x - g y) ^ 2) e μ :=
      fun x ↦ (integrableOn_sq_sub_const hfin hg_lp (g x)).congr_fun
        (fun _ _ ↦ by dsimp only; ring) he_meas
    have hlin_y : ∀ x ∈ e, ENNReal.ofReal (∫ y in e, (g x - g y) ^ 2 ∂μ) ≤
        ENNReal.ofReal (h ^ α) *
          ∫⁻ y in e, ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ α) ∂μ := fun x hx ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal (hint_inner x) (.of_forall fun _ ↦ sq_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' he_meas (hpw x hx)
    have hint_outer : IntegrableOn (fun x ↦ ∫ y in e, (g x - g y) ^ 2 ∂μ) e μ := by
      rw [show (fun x ↦ ∫ y in e, (g x - g y) ^ 2 ∂μ) = fun x ↦ (μ e).toReal *
          (g x - setIntegralMean μ e g) ^ 2 + ∫ y in e, (g y - setIntegralMean μ e g) ^ 2 ∂μ from
        funext (inner_setIntegral_sq_sub_eq hpos hfin hg_lp)]
      exact ((integrableOn_sq_sub_const hfin hg_lp _).const_mul _).add (integrableOn_const hfin)
    have hlin_x : ENNReal.ofReal (∫ x in e, (∫ y in e, (g x - g y) ^ 2 ∂μ) ∂μ) ≤
        ENNReal.ofReal (h ^ α) *
          ∫⁻ x in e, ∫⁻ y in e, ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ α) ∂μ ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_outer
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact setLIntegral_mono' he_meas hlin_y
    have hvar_nn : 0 ≤ ∫ x in e, (g x - setIntegralMean μ e g) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE_fin)
      (setIntegral_sq_sub_setIntegralMean_eq_double_integral hpos hfin hg_lp ▸ hlin_x)
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hh_pos.le α)] at hto
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- General boundary-face oscillation inequality: for any `g \in H^\sigma(\partial\Omega)` with
`0 < \sigma < 1` and any finite `\sigma_\Omega`-almost-disjoint family `{e_k}_{k \in F}` of
measurable faces with `0 < \sigma_\Omega(e_k) < \infty`, pairwise distances `\le h_k`, and
uniform ratio bound `h_k^{\dim E + 2\sigma} / (2 \sigma_\Omega(e_k)) \le C`,
`\sum_{k \in F} \int_{e_k} (g - \mathrm{avg}_{\sigma_\Omega, e_k}(g))^2\,d\sigma_\Omega
\le C |g|_{H^\sigma(\partial\Omega)}^2`. -/
theorem sum_setIntegral_sq_sub_mean_le_boundarySlobodeckijEnergy
    {Ω : Set (WithLp 2 (ℝ × E))} {σ C : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {g : Lp ℝ 2 (frontierSurfaceMeasure Ω)} (hg : MemBoundaryHsScale Ω σ hσ0 hσ1 g)
    (F : Finset ι) {e : ι → Set (WithLp 2 (ℝ × E))} {h : ι → ℝ}
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k)) (hpos : ∀ k ∈ F, 0 < frontierSurfaceMeasure Ω (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤) (hh0 : ∀ k ∈ F, 0 ≤ h k)
    (hdiam : ∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k) (hC0 : 0 ≤ C)
    (hC : ∀ k ∈ F, h k ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) /
      (2 * (frontierSurfaceMeasure Ω (e k)).toReal) ≤ C) :
    ∑ k ∈ F, ∫ x in e k, (g x - setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) ^ 2
        ∂frontierSurfaceMeasure Ω ≤ C * boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g ^ 2 := by
  let μ := frontierSurfaceMeasure Ω; let α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * σ
  have hexp_nn : 0 ≤ (Module.finrank ℝ E : ℝ) + 2 * σ := by positivity
  let K : WithLp 2 (ℝ × E) → ℝ≥0∞ :=
    fun x ↦ ∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ α) ∂μ
  have hE_ne_top : (∫⁻ x, K x ∂μ) ≠ ⊤ := by
    rw [memBoundaryHsScale_iff, boundarySlobodeckijEnergy_def] at hg; exact hg
  have hface : ∀ k ∈ F, ∫ x in e k, (g x - setIntegralMean μ (e k) g) ^ 2 ∂μ ≤
      C * (∫⁻ x in e k, K x ∂μ).toReal := fun k hk ↦ by
    have hK_ne_top : (∫⁻ x in e k, K x ∂μ) ≠ ⊤ :=
      ne_top_of_le_ne_top hE_ne_top (setLIntegral_le_lintegral _ _)
    have hloc_le : (∫⁻ x in e k, ∫⁻ y in e k,
        ENNReal.ofReal ((g x - g y) ^ 2 / ‖x - y‖ ^ α) ∂μ ∂μ) ≤ ∫⁻ x in e k, K x ∂μ :=
      lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _
    have h1 := setIntegral_sq_sub_setIntegralMean_le_lintegral hexp_nn (hmeas k hk) (hpos k hk)
      (hfin k hk) (hh0 k hk) (hdiam k hk) ((Lp.memLp g).restrict (e k))
      (ne_top_of_le_ne_top hK_ne_top hloc_le)
    exact h1.trans <| (mul_le_mul_of_nonneg_right (hC k hk) ENNReal.toReal_nonneg).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hK_ne_top hloc_le) hC0)
  have hpw_disj : (F : Set ι).Pairwise (AEDisjoint μ on e) :=
    fun i hi j hj hij ↦ hdisj i hi j hj hij
  have hsum_real : (∑ k ∈ F, (∫⁻ x in e k, K x ∂μ).toReal) ≤
      (boundarySlobodeckijEnergy Ω σ hσ0 hσ1 g).toReal := by
    rw [← ENNReal.toReal_sum fun k _ ↦
      ne_top_of_le_ne_top hE_ne_top (setLIntegral_le_lintegral _ _), boundarySlobodeckijEnergy_def]
    exact ENNReal.toReal_mono hE_ne_top <| (lintegral_biUnion_finset₀ hpw_disj
      (fun k hk ↦ (hmeas k hk).nullMeasurableSet) K).symm.le.trans (setLIntegral_le_lintegral _ _)
  rw [boundaryHsScaleSeminorm_sq]
  exact (Finset.sum_le_sum hface).trans <|
    (Finset.mul_sum F _ C).symm ▸ mul_le_mul_of_nonneg_left hsum_real hC0

/-- Supremum form of the general boundary-face oscillation inequality over a finite
`\sigma_\Omega`-almost-disjoint face family `F`. -/
theorem sum_setIntegral_sq_sub_mean_le_sSup_boundarySlobodeckijEnergy
    {Ω : Set (WithLp 2 (ℝ × E))} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {g : Lp ℝ 2 (frontierSurfaceMeasure Ω)} (hg : MemBoundaryHsScale Ω σ hσ0 hσ1 g)
    (F : Finset ι) {e : ι → Set (WithLp 2 (ℝ × E))} {h : ι → ℝ}
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k)) (hpos : ∀ k ∈ F, 0 < frontierSurfaceMeasure Ω (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤) (hh0 : ∀ k ∈ F, 0 ≤ h k)
    (hdiam : ∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k) :
    ∑ k ∈ F, ∫ x in e k, (g x - setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) ^ 2
        ∂frontierSurfaceMeasure Ω ≤
      sSup ((fun k ↦ h k ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) /
        (2 * (frontierSurfaceMeasure Ω (e k)).toReal)) '' (F : Set ι)) *
        boundaryHsScaleSeminorm Ω σ hσ0 hσ1 g ^ 2 := by
  let ratio : ι → ℝ := fun k ↦ h k ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) /
    (2 * (frontierSurfaceMeasure Ω (e k)).toReal)
  have hbnd : BddAbove (ratio '' (F : Set ι)) := (F.finite_toSet.image ratio).bddAbove
  have hC0 : 0 ≤ sSup (ratio '' (F : Set ι)) := F.eq_empty_or_nonempty.elim
    (fun h0 ↦ by simp [h0]) fun ⟨k₀, hk₀⟩ ↦
      (div_nonneg (Real.rpow_nonneg (hh0 k₀ hk₀) _)
        (mul_nonneg zero_le_two ENNReal.toReal_nonneg)).trans (le_csSup hbnd ⟨k₀, hk₀, rfl⟩)
  exact sum_setIntegral_sq_sub_mean_le_boundarySlobodeckijEnergy hσ0 hσ1 hg F hdisj hmeas hpos
    hfin hh0 hdiam hC0 fun k hk ↦ le_csSup hbnd ⟨k, hk, rfl⟩

/-- Exact splitting of the squared `L^2` error of `TauCeti.piecewiseBoundaryConst` over a finite
`\sigma_\Omega`-almost-disjoint union of measurable finite-measure faces. -/
theorem setIntegral_biUnion_sq_sub_piecewiseBoundaryConst
    {Ω : Set (WithLp 2 (ℝ × E))} (F : Finset ι) {e : ι → Set (WithLp 2 (ℝ × E))}
    (g : Lp ℝ 2 (frontierSurfaceMeasure Ω))
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤) :
    ∫ x in ⋃ k ∈ F, e k, (g x - piecewiseBoundaryConst Ω F e g x) ^ 2 ∂frontierSurfaceMeasure Ω =
      ∑ k ∈ F, ∫ x in e k, (g x - setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) ^ 2
        ∂frontierSurfaceMeasure Ω := by
  let μ := frontierSurfaceMeasure Ω
  have hmeas_p : Measurable (piecewiseBoundaryConst Ω F e g) := by
    rw [show piecewiseBoundaryConst Ω F e g = fun x ↦
        ∑ k ∈ F, (e k).indicator (fun _ ↦ setIntegralMean μ (e k) g) x from
      funext (piecewiseBoundaryConst_def Ω F e g)]
    exact Finset.measurable_sum F fun k hk ↦ measurable_const.indicator (hmeas k hk)
  have haesm_sq : AEStronglyMeasurable (fun x ↦ (g x - piecewiseBoundaryConst Ω F e g x) ^ 2)
      (μ.restrict (⋃ k ∈ F, e k)) :=
    (((Lp.aestronglyMeasurable g).sub hmeas_p.aestronglyMeasurable).pow 2).restrict
  have hpw_disj : (F : Set ι).Pairwise (AEDisjoint μ on e) :=
    fun i hi j hj hij ↦ hdisj i hi j hj hij
  have hae_face : ∀ k ∈ F,
      (fun x ↦ ENNReal.ofReal ((g x - piecewiseBoundaryConst Ω F e g x) ^ 2)) =ᵐ[μ.restrict (e k)]
        fun x ↦ ENNReal.ofReal ((g x - setIntegralMean μ (e k) g) ^ 2) := fun k hk ↦ by
    filter_upwards [piecewiseBoundaryConst_ae_eq_on_face hdisj hk (hmeas k hk) g] with x hx
    exact congrArg (fun t ↦ ENNReal.ofReal ((g x - t) ^ 2)) hx
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) haesm_sq,
    lintegral_biUnion_finset₀ hpw_disj (fun k hk ↦ (hmeas k hk).nullMeasurableSet),
    Finset.sum_congr rfl fun k hk ↦ (lintegral_congr_ae (hae_face k hk)).trans
      (ofReal_integral_eq_lintegral_ofReal
        (integrableOn_sq_sub_const (hfin k hk) ((Lp.memLp g).restrict (e k)) _)
        (.of_forall fun _ ↦ sq_nonneg _)).symm,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)

section ShapeRegular
variable {Ω : Set (WithLp 2 (ℝ × E))} {σ Cshape hmesh : ℝ}
  {g : Lp ℝ 2 (frontierSurfaceMeasure Ω)} {e : ι → Set (WithLp 2 (ℝ × E))} {h : ι → ℝ}

/-- Shape-regular boundary-face oscillation bound: for `0 < \sigma < 1`,
`0 \le h_k \le h_{\mathrm{mesh}}`, and `h_k^{\dim E} \le C_{\mathrm{shape}} \sigma_\Omega(e_k)`,
`\sum_{k \in F} \int_{e_k} (g - \mathrm{avg}_{\sigma_\Omega, e_k}(g))^2\,d\sigma_\Omega
\le \frac{C_{\mathrm{shape}}}{2} h_{\mathrm{mesh}}^{2\sigma} |g|_{H^\sigma(\partial\Omega)}^2`. -/
theorem sum_setIntegral_sq_sub_mean_le_of_shape_regular (hσ : 0 < σ) (hσ1 : σ < 1)
    (hCshape : 0 ≤ Cshape) (hhmesh : 0 ≤ hmesh) (hg : MemBoundaryHsScale Ω σ hσ hσ1 g)
    (F : Finset ι)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k)) (hpos : ∀ k ∈ F, 0 < frontierSurfaceMeasure Ω (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤)
    (hh : ∀ k ∈ F, 0 ≤ h k ∧ h k ≤ hmesh)
    (hdiam : ∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k)
    (hshape : ∀ k ∈ F, h k ^ (Module.finrank ℝ E : ℝ) ≤
      Cshape * (frontierSurfaceMeasure Ω (e k)).toReal) :
    ∑ k ∈ F, ∫ x in e k, (g x - setIntegralMean (frontierSurfaceMeasure Ω) (e k) g) ^ 2
        ∂frontierSurfaceMeasure Ω ≤
      (Cshape / 2) * hmesh ^ (2 * σ) * boundaryHsScaleSeminorm Ω σ hσ hσ1 g ^ 2 := by
  have hexp_pos : 0 < (Module.finrank ℝ E : ℝ) + 2 * σ := by positivity
  have hC0 : 0 ≤ (Cshape / 2) * hmesh ^ (2 * σ) :=
    mul_nonneg (div_nonneg hCshape zero_le_two) (Real.rpow_nonneg hhmesh _)
  refine sum_setIntegral_sq_sub_mean_le_boundarySlobodeckijEnergy hσ hσ1 hg F hdisj hmeas
    hpos hfin (fun k hk ↦ (hh k hk).1) hdiam hC0 fun k hk ↦ ?_
  have hreal : 0 < (frontierSurfaceMeasure Ω (e k)).toReal :=
    ENNReal.toReal_pos (hpos k hk).ne' (hfin k hk)
  by_cases hh_zero : h k = 0
  · rw [hh_zero, Real.zero_rpow hexp_pos.ne', zero_div]; exact hC0
  · have hhk_pos : 0 < h k := lt_of_le_of_ne (hh k hk).1 (Ne.symm hh_zero)
    rw [Real.rpow_add hhk_pos, div_le_iff₀ (by positivity)]
    calc h k ^ (Module.finrank ℝ E : ℝ) * h k ^ (2 * σ)
      _ ≤ (Cshape * (frontierSurfaceMeasure Ω (e k)).toReal) * hmesh ^ (2 * σ) :=
          mul_le_mul (hshape k hk) (Real.rpow_le_rpow (hh k hk).1 (hh k hk).2 (by linarith))
            (Real.rpow_nonneg (hh k hk).1 _) (mul_nonneg hCshape hreal.le)
      _ = (Cshape / 2) * hmesh ^ (2 * σ) * (2 * (frontierSurfaceMeasure Ω (e k)).toReal) := by ring

/-- Sharp seminorm `L^2(\bigcup_{k \in F} e_k)` error bound for `TauCeti.piecewiseBoundaryConst`
under shape regularity:
`\bigl(\int_{\bigcup_{k \in F} e_k} (g - I_0^b g)^2\,d\sigma_\Omega\bigr)^{1/2}
\le \sqrt{C_{\mathrm{shape}} / 2}\,h_{\mathrm{mesh}}^\sigma\,|g|_{H^\sigma(\partial\Omega)}`. -/
theorem sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le_seminorm (hσ : 0 < σ) (hσ1 : σ < 1)
    (hCshape : 0 ≤ Cshape) (hhmesh : 0 ≤ hmesh) (hg : MemBoundaryHsScale Ω σ hσ hσ1 g)
    (F : Finset ι)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k)) (hpos : ∀ k ∈ F, 0 < frontierSurfaceMeasure Ω (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤)
    (hh : ∀ k ∈ F, 0 ≤ h k ∧ h k ≤ hmesh)
    (hdiam : ∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k)
    (hshape : ∀ k ∈ F, h k ^ (Module.finrank ℝ E : ℝ) ≤
      Cshape * (frontierSurfaceMeasure Ω (e k)).toReal) :
    Real.sqrt (∫ x in ⋃ k ∈ F, e k,
        (g x - piecewiseBoundaryConst Ω F e g x) ^ 2 ∂frontierSurfaceMeasure Ω) ≤
      Real.sqrt (Cshape / 2) * hmesh ^ σ * boundaryHsScaleSeminorm Ω σ hσ hσ1 g := by
  have hbound := sum_setIntegral_sq_sub_mean_le_of_shape_regular hσ hσ1 hCshape hhmesh hg F hdisj
    hmeas hpos hfin hh hdiam hshape
  have hrhs_sq : (Cshape / 2) * hmesh ^ (2 * σ) * boundaryHsScaleSeminorm Ω σ hσ hσ1 g ^ 2 =
      (Real.sqrt (Cshape / 2) * hmesh ^ σ * boundaryHsScaleSeminorm Ω σ hσ hσ1 g) ^ 2 := by
    rw [mul_comm 2 σ, Real.rpow_mul hhmesh, Real.rpow_two, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hCshape zero_le_two)]
  rw [setIntegral_biUnion_sq_sub_piecewiseBoundaryConst F g hdisj hmeas hfin]
  rw [hrhs_sq] at hbound
  exact (Real.sqrt_le_sqrt hbound).trans_eq <|
    Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hhmesh σ))
      (boundaryHsScaleSeminorm_nonneg Ω σ hσ hσ1 g))

/-- Full-norm `L^2(\bigcup_{k \in F} e_k)` error bound for `TauCeti.piecewiseBoundaryConst` under
shape regularity:
`\bigl(\int_{\bigcup_{k \in F} e_k} (g - I_0^b g)^2\,d\sigma_\Omega\bigr)^{1/2}
\le \sqrt{C_{\mathrm{shape}} / 2}\,h_{\mathrm{mesh}}^\sigma\,\|g\|_{H^\sigma(\partial\Omega)}`. -/
theorem sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le (hσ : 0 < σ) (hσ1 : σ < 1)
    (hCshape : 0 ≤ Cshape) (hhmesh : 0 ≤ hmesh) (hg : MemBoundaryHsScale Ω σ hσ hσ1 g)
    (F : Finset ι)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0)
    (hmeas : ∀ k ∈ F, MeasurableSet (e k)) (hpos : ∀ k ∈ F, 0 < frontierSurfaceMeasure Ω (e k))
    (hfin : ∀ k ∈ F, frontierSurfaceMeasure Ω (e k) ≠ ⊤)
    (hh : ∀ k ∈ F, 0 ≤ h k ∧ h k ≤ hmesh)
    (hdiam : ∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k)
    (hshape : ∀ k ∈ F, h k ^ (Module.finrank ℝ E : ℝ) ≤
      Cshape * (frontierSurfaceMeasure Ω (e k)).toReal) :
    Real.sqrt (∫ x in ⋃ k ∈ F, e k,
        (g x - piecewiseBoundaryConst Ω F e g x) ^ 2 ∂frontierSurfaceMeasure Ω) ≤
      Real.sqrt (Cshape / 2) * hmesh ^ σ * boundaryHsScaleNorm Ω σ hσ hσ1 g :=
  (sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le_seminorm hσ hσ1 hCshape hhmesh hg F hdisj
    hmeas hpos hfin hh hdiam hshape).trans <|
    mul_le_mul_of_nonneg_left (boundaryHsScaleSeminorm_le_boundaryHsScaleNorm Ω σ hσ hσ1 g)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hhmesh σ))
end ShapeRegular
end BoundaryFaceOscillation

/-! ### Concrete nontrivial witnesses -/

section ConcreteWitnesses

/-- Concrete 1D witness: the integral mean of `id` on `(0, 1)` is `1 / 2`. -/
theorem setIntegralMean_Ioo_zero_one_id :
    setIntegralMean (volume : Measure ℝ) (Ioo (0 : ℝ) 1) id = 1 / 2 := by
  rw [setIntegralMean_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, inv_one,
    one_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (id t) t := fun t _ ↦ by
    simpa [id_eq] using (hasDerivAt_pow 2 t).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- Concrete 1D variance witness: for `f(t) = t` on `(0, 1)`, the variance integral is `1 / 12`,
matching half of the double integral `1 / 6` in
`setIntegral_sq_sub_setIntegralMean_eq_double_integral`. -/
theorem setIntegral_sq_sub_setIntegralMean_Ioo_zero_one_id :
    (∫ t in Ioo (0 : ℝ) 1, (t - setIntegralMean volume (Ioo (0 : ℝ) 1) id) ^ 2) = 1 / 12 ∧
      (∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, (x - y) ^ 2) = 1 / 6 := by
  have hmean := setIntegralMean_Ioo_zero_one_id
  have hvar : (∫ t in Ioo (0 : ℝ) 1, (t - 1 / 2) ^ 2) = 1 / 12 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦ by
      have h1 := (hasDerivAt_pow 3 (t - 1 / 2)).comp t ((hasDerivAt_id t).sub_const (1 / 2 : ℝ))
      simpa [Function.comp_def] using h1.div_const 3
    have hint : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) ^ 2) volume 0 1 :=
      ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num
  have hmem : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
      Real.isFiniteMeasure_restrict_Ioo 0 1
    exact MemLp.of_bound continuous_id.aestronglyMeasurable 1 <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [id_eq, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le
  have hdouble := setIntegral_sq_sub_setIntegralMean_eq_double_integral
    (by rw [Real.volume_Ioo]; norm_num) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) hmem
  simp only [id_eq] at hdouble
  rw [hmean, hvar, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one] at hdouble
  exact ⟨hmean ▸ hvar, by linarith⟩

private lemma horizontal_edge_unitSquareOpens_props (c : ℝ) (hc : c = 0 ∨ c = 1) :
    let e := (fun t : ℝ ↦ WithLp.toLp 2 (t, c)) '' Ioo (0 : ℝ) 1
    MeasurableSet e ∧
      frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) e = 1 ∧
      ∀ x ∈ e, ∀ y ∈ e, ‖x - y‖ ≤ 1 := by
  let Ω : Set (WithLp 2 (ℝ × ℝ)) := unitSquareOpens
  let f : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (t, c)
  have hf_iso : Isometry f := Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp [f]
  have hf_emb : MeasurableEmbedding f := hf_iso.isClosedEmbedding.measurableEmbedding
  have he_meas : MeasurableSet (f '' Ioo (0 : ℝ) 1) :=
    hf_emb.measurableSet_image.2 measurableSet_Ioo
  have he_sub : f '' Ioo (0 : ℝ) 1 ⊆ frontier Ω := by
    rintro _ ⟨t, ht, rfl⟩
    rw [show Ω = openRect 0 1 0 1 from unitSquareOpens_coe, (isOpen_openRect 0 1 0 1).frontier_eq,
      closure_openRect zero_lt_one zero_lt_one]
    rcases hc with rfl | rfl
    · exact ⟨⟨ht.1.le, ht.2.le, le_rfl, zero_le_one⟩, by simp [f, mem_openRect_iff]⟩
    · exact ⟨⟨ht.1.le, ht.2.le, zero_le_one, le_rfl⟩, by simp [f, mem_openRect_iff]⟩
  have he_vol : frontierSurfaceMeasure Ω (f '' Ioo (0 : ℝ) 1) = 1 := by
    have hmap : (volume : Measure ℝ).map f =
        (μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))).restrict (range f) := by
      have hvol : (μHE[Module.finrank ℝ ℝ] : Measure ℝ) = volume :=
        InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      rw [← hvol, hf_iso.map_euclideanHausdorffMeasure]
    rw [Measure.restrict_apply he_meas, inter_eq_left.2 he_sub,
      show (μHE[Module.finrank ℝ ℝ] : Measure (WithLp 2 (ℝ × ℝ))) (f '' Ioo (0 : ℝ) 1) =
          ((volume : Measure ℝ).map f) (f '' Ioo (0 : ℝ) 1) by
        rw [hmap, Measure.restrict_apply he_meas, inter_eq_left.2 (image_subset_range f _)],
      hf_emb.map_apply, hf_iso.injective.preimage_image, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one]
  refine ⟨he_meas, he_vol, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  rw [← dist_eq_norm, hf_iso.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

/-- Concrete boundary-face witness on `PaperLib.unitSquareOpens`: the disjoint bottom and top open
edges `(0, 1) \times \{0\}` and `(0, 1) \times \{1\}` form a `Fin 2` shape-regular face family
with unit surface measure and unit diameter satisfying all hypotheses of
`sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le` with `C_{\mathrm{shape}} = 1` and
`h_{\mathrm{mesh}} = 1`. -/
theorem exists_shape_regular_witness_unitSquareOpens :
    ∃ (e : Fin 2 → Set (WithLp 2 (ℝ × ℝ))),
      (∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ k ∈ (Finset.univ : Finset (Fin 2)), j ≠ k →
        frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (e j ∩ e k) = 0) ∧
      (∀ k ∈ (Finset.univ : Finset (Fin 2)), MeasurableSet (e k)) ∧
      (∀ k ∈ (Finset.univ : Finset (Fin 2)),
        frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (e k) = 1) ∧
      (∀ k ∈ (Finset.univ : Finset (Fin 2)), ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ 1) ∧
      (∀ (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1),
        ∃ g : Lp ℝ 2 (frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))),
          g ≠ 0 ∧
          MemBoundaryHsScale (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) σ hσ0 hσ1 g ∧
          Real.sqrt (∫ x in ⋃ k ∈ (Finset.univ : Finset (Fin 2)), e k,
            (g x - piecewiseBoundaryConst (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))
              Finset.univ e g x) ^ 2
            ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) ≤
            Real.sqrt (1 / 2) * (1 : ℝ) ^ σ *
              boundaryHsScaleNorm (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) σ hσ0 hσ1 g) := by
  let Ω : Set (WithLp 2 (ℝ × ℝ)) := unitSquareOpens
  let e : Fin 2 → Set (WithLp 2 (ℝ × ℝ)) :=
    fun k ↦ (fun t : ℝ ↦ WithLp.toLp 2 (t, (k : ℝ))) '' Ioo (0 : ℝ) 1
  have hprop : ∀ k : Fin 2, MeasurableSet (e k) ∧ frontierSurfaceMeasure Ω (e k) = 1 ∧
      ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ 1 := fun k ↦ by
    fin_cases k
    · simpa only [e, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, Ω] using
        horizontal_edge_unitSquareOpens_props 0 (Or.inl rfl)
    · simpa only [e, Fin.mk_one, Fin.val_one, Nat.cast_one, Ω] using
        horizontal_edge_unitSquareOpens_props 1 (Or.inr rfl)
  have hdisj : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ∀ k ∈ (Finset.univ : Finset (Fin 2)),
      j ≠ k → frontierSurfaceMeasure Ω (e j ∩ e k) = 0 := by
    intro j _ k _ hjk
    have hempty : e j ∩ e k = ∅ := by
      ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨s, _, rfl⟩ ⟨t, _, hst⟩
      have hsnd := congrArg (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) hst
      simp only [WithLp.toLp_snd] at hsnd
      exact hjk (Fin.ext (by exact_mod_cast hsnd.symm))
    rw [hempty, measure_empty]
  refine ⟨e, hdisj, fun k _ ↦ (hprop k).1, fun k _ ↦ (hprop k).2.1, fun k _ ↦ (hprop k).2.2,
    fun σ hσ0 hσ1 ↦ ?_⟩
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩL⟩ := hsq.exists_isLipschitzDomainWith
  have : IsFiniteMeasure (frontierSurfaceMeasure Ω) :=
    isFiniteMeasure_restrict_frontier_of_isLipschitzDomainWith hΩL hsq.isBounded
  let g : Lp ℝ 2 (frontierSurfaceMeasure Ω) := Lp.const 2 (frontierSurfaceMeasure Ω) (1 : ℝ)
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hval : (fun _ : WithLp 2 (ℝ × ℝ) ↦ (1 : ℝ)) =ᵐ[frontierSurfaceMeasure Ω]
        (0 : WithLp 2 (ℝ × ℝ) → ℝ) :=
      (Lp.coeFn_const 2 (frontierSurfaceMeasure Ω) (1 : ℝ)).symm.trans
        (show (g : WithLp 2 (ℝ × ℝ) → ℝ) =ᵐ[frontierSurfaceMeasure Ω] 0 by
          rw [h0]; exact Lp.coeFn_zero ℝ 2 _)
    have hpos_univ : 0 < frontierSurfaceMeasure Ω univ :=
      lt_of_lt_of_le ((hprop 0).2.1 ▸ zero_lt_one) (measure_mono (subset_univ (e 0)))
    rw [EventuallyEq, ae_iff] at hval
    exact hpos_univ.ne' (by simpa using hval)
  have hg_mem : MemBoundaryHsScale Ω σ hσ0 hσ1 g :=
    memBoundaryHsScale_of_ae_eq_const (Lp.coeFn_const 2 (frontierSurfaceMeasure Ω) (1 : ℝ))
  exact ⟨g, hg_ne, hg_mem,
    sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le hσ0 hσ1 zero_le_one zero_le_one hg_mem
      Finset.univ (h := fun _ ↦ (1 : ℝ)) hdisj (fun k _ ↦ (hprop k).1)
      (fun k _ ↦ (hprop k).2.1 ▸ zero_lt_one) (fun k _ ↦ (hprop k).2.1 ▸ ENNReal.one_ne_top)
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun k _ ↦ (hprop k).2.2)
      (fun k _ ↦ by simp [(hprop k).2.1])⟩

end ConcreteWitnesses
end TauCeti
end
