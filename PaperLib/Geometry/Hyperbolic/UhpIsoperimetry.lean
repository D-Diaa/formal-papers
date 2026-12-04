/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.WeightedPerimeter.Basic

import PaperLib.Geometry.Hyperbolic.SuperlevelComponents
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.Quasiminimizer.SuperlevelCalibration
import PaperLib.Geometry.MeasureTheory.RectifiableBoundary
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.LevelSet
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Hyperbolic Isoperimetric Inequality in the Upper Half-Plane

Proves Erhard Schmidt's sharp hyperbolic isoperimetric inequality
$$4\pi A_{\mathbb{H}}(\Omega) + A_{\mathbb{H}}(\Omega)^2 \le L_{\mathbb{H}}(\Omega)^2$$
for regular compactly supported $C^2$ superlevel domains $\Omega = \{w \in \mathbb{H} : v(w) > 0\}$
in the constant-curvature-`-1` Poincaré upper half-plane $\mathbb{H} = \{w \in \mathbb{C} :
\mathrm{Im} w > 0\}$.

## Main declarations

* `HyperbolicGeometry.uhpOpen`, `HyperbolicGeometry.uhpArea`, `HyperbolicGeometry.uhpPerimeter`:
  the upper half-plane open set, hyperbolic area functional, and weighted hyperbolic perimeter.
* `HyperbolicGeometry.uhpHypIsoperimetric_of_contDiff_two`: Erhard Schmidt's hyperbolic
  isoperimetric inequality $4\pi A_{\mathbb{H}}(\Omega) + A_{\mathbb{H}}(\Omega)^2 \le
  L_{\mathbb{H}}(\Omega)^2$ for regular $C^2$ superlevel domains with compact closure in
  $\mathbb{H}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace Real RealInnerProductSpace

namespace HyperbolicGeometry

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Upper Half-Plane Hyperbolic Area and Weighted Perimeter -/

section Definitions

/-- The open upper half-plane $\mathbb{H} = \{w \in \mathbb{C} : \mathrm{Im} w > 0\}$ as
an `Opens ℂ`. -/
def uhpOpen : Opens ℂ :=
  ⟨{w : ℂ | 0 < w.im}, isOpen_lt continuous_const Complex.continuous_im⟩

/-- Definitional expansion of `HyperbolicGeometry.uhpOpen`. -/
theorem uhpOpen_def : (uhpOpen : Set ℂ) = {w : ℂ | 0 < w.im} := by rfl

/-- Membership characterization for `HyperbolicGeometry.uhpOpen`. -/
@[simp]
theorem mem_uhpOpen {w : ℂ} : w ∈ uhpOpen ↔ 0 < w.im := by rfl

/-- Hyperbolic area of `s ⊆ ℂ` in the upper half-plane curvature-`-1` metric
$\mathrm{d}A_{\mathbb{H}}(w) = (\mathrm{Im} w)^{-2}\,\mathrm{d}x\,\mathrm{d}y$. -/
def uhpArea (s : Set ℂ) : ℝ :=
  ∫ w in s ∩ (uhpOpen : Set ℂ), (w.im)⁻¹ ^ 2

/-- Definitional expansion of `HyperbolicGeometry.uhpArea`. -/
theorem uhpArea_def (s : Set ℂ) :
    uhpArea s = ∫ w in s ∩ (uhpOpen : Set ℂ), (w.im)⁻¹ ^ 2 := by rfl

/-- Hyperbolic perimeter of `s ⊆ ℂ` in the upper half-plane curvature-`-1` metric
$\mathrm{d}s_{\mathbb{H}}(w) = (\mathrm{Im} w)^{-1}\,|\mathrm{d}w|$, realized as
`PaperLib.Geometry.MeasureTheory.weightedPerimeter` on `uhpOpen`. -/
def uhpPerimeter (s : Set ℂ) : ℝ≥0∞ :=
  weightedPerimeter (fun w : ℂ ↦ ENNReal.ofReal (w.im)⁻¹) uhpOpen s

/-- Definitional expansion of `HyperbolicGeometry.uhpPerimeter`. -/
theorem uhpPerimeter_def (s : Set ℂ) :
    uhpPerimeter s =
      weightedPerimeter (fun w : ℂ ↦ ENNReal.ofReal (w.im)⁻¹) uhpOpen s := by rfl

/-- Nonnegativity of `HyperbolicGeometry.uhpArea`. -/
theorem uhpArea_nonneg (s : Set ℂ) : 0 ≤ uhpArea s := by
  rw [uhpArea_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end Definitions

/-! ### 2. Decomposition of Area and Weighted Perimeter over Connected Components -/

section ConnectedComponents

private lemma uhpArea_and_uhpPerimeter_finset_sum {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {w | -1 ≤ v w}) (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0)
    (hsub : closure {w | 0 < v w} ⊆ (uhpOpen : Set ℂ))
    {F : Finset (Set ℂ)}
    (hFC : ∀ C ∈ F, C.Nonempty ∧ IsOpen C ∧ IsPreconnected C ∧ Bornology.IsBounded C ∧
      C ⊆ {w | 0 < v w})
    (hFs : {w | 0 < v w} = ⋃ C ∈ F, C)
    (hdisj : ∀ C₁ ∈ F, ∀ C₂ ∈ F, C₁ ≠ C₂ → Disjoint (closure C₁) (closure C₂)) :
    uhpArea {w | 0 < v w} = ∑ C ∈ F, uhpArea C ∧
      uhpPerimeter {w | 0 < v w} = ∑ C ∈ F, uhpPerimeter C ∧
      ∀ C ∈ F, ∃ vC : ℂ → ℝ, ContDiff ℝ 2 vC ∧ IsCompact {w | -1 ≤ vC w} ∧
        (∀ w, vC w = 0 → fderiv ℝ vC w ≠ 0) ∧
        closure {w | 0 < vC w} ⊆ (uhpOpen : Set ℂ) ∧ C = {w | 0 < vC w} := by
  let s : Set ℂ := {w | 0 < v w}
  have hcl_comp : IsCompact (closure s) :=
    IsCompact.of_isClosed_subset hK isClosed_closure
      (by rw [hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg]
          exact fun w (hw : 0 ≤ v w) ↦ show -1 ≤ v w by linarith)
  have hC_sub_uhp : ∀ C ∈ F, C ⊆ (uhpOpen : Set ℂ) := fun C hC ↦
    (hFC C hC).2.2.2.2.trans (subset_closure.trans hsub)
  have hC_cl_sub : ∀ C ∈ F, closure C ⊆ (uhpOpen : Set ℂ) := fun C hC ↦
    (closure_mono (hFC C hC).2.2.2.2).trans hsub
  have hs_uhp : s ∩ (uhpOpen : Set ℂ) = s :=
    inter_eq_left.mpr (subset_closure.trans hsub)
  have hC_int : ∀ C ∈ F, IntegrableOn (fun w : ℂ ↦ (w.im)⁻¹ ^ 2) C volume := fun C hC ↦ by
    have hcl_c : IsCompact (closure C) :=
      IsCompact.of_isClosed_subset hcl_comp isClosed_closure (closure_mono (hFC C hC).2.2.2.2)
    have hcont : ContinuousOn (fun w : ℂ ↦ (w.im)⁻¹ ^ 2) (closure C) := fun w hw ↦ by
      have him : 0 < w.im := hC_cl_sub C hC hw
      exact ((Complex.continuous_im.continuousAt.inv₀ him.ne').pow 2).continuousWithinAt
    exact (hcont.integrableOn_compact hcl_c).mono_set subset_closure
  have harea : uhpArea s = ∑ C ∈ F, uhpArea C := by
    rw [uhpArea_def, hs_uhp, show s = {w | 0 < v w} from rfl, hFs,
      MeasureTheory.integral_biUnion_finset F (fun C hC ↦ (hFC C hC).2.1.measurableSet)
        (fun C₁ hC₁ C₂ hC₂ hne ↦ (hdisj C₁ hC₁ C₂ hC₂ hne).mono subset_closure subset_closure)
        hC_int]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [uhpArea_def, inter_eq_left.mpr (hC_sub_uhp C hC)]
  have hs_open : IsOpen s := isOpen_lt continuous_const hv.continuous
  have hs_cl : closure s = ⋃ C ∈ F, closure C := by
    dsimp only [s]; rw [hFs, Finset.closure_biUnion]
  have hfr_s : frontier s = ⋃ C ∈ F, frontier C := by
    ext w
    rw [frontier, hs_open.interior_eq, hs_cl, Set.mem_sdiff]
    simp only [show s = {x | 0 < v x} from rfl, hFs, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨C, hCF, hwC⟩, hns⟩
      refine ⟨C, hCF, ?_⟩
      rw [frontier, (hFC C hCF).2.1.interior_eq]
      exact ⟨hwC, fun hwC' ↦ hns ⟨C, hCF, hwC'⟩⟩
    · rintro ⟨C, hCF, hw_fr⟩
      rw [frontier, (hFC C hCF).2.1.interior_eq] at hw_fr
      refine ⟨⟨C, hCF, hw_fr.1⟩, ?_⟩
      rintro ⟨C', hC'F, hwC'⟩
      by_cases hcc : C' = C
      · subst hcc; exact hw_fr.2 hwC'
      · exact (Set.disjoint_left.mp (hdisj C hCF C' hC'F (Ne.symm hcc)) hw_fr.1)
          (subset_closure hwC')
  have hfr_disj : Set.PairwiseDisjoint (F : Set (Set ℂ)) frontier := fun C₁ hC₁ C₂ hC₂ hne ↦
    (hdisj C₁ hC₁ C₂ hC₂ hne).mono frontier_subset_closure frontier_subset_closure
  have hcomp_vC : ∀ C ∈ F, ∃ vC : ℂ → ℝ, ContDiff ℝ 2 vC ∧ IsCompact {w | -1 ≤ vC w} ∧
      (∀ w, vC w = 0 → fderiv ℝ vC w ≠ 0) ∧
      closure {w | 0 < vC w} ⊆ (uhpOpen : Set ℂ) ∧ C = {w | 0 < vC w} := fun C hC ↦
    exists_cutoff_connectedComponent_superlevel hv hK hreg uhpOpen.isOpen hsub
      (fun C' hC' ↦ (hFC C' hC').2.2.2.2) hFs hdisj hC
  have hlfp_s : HasLocallyFinitePerimeterOn volume ⊤ s :=
    (TauCeti.isC2BoundedDomain_setOf_pos hv hK hreg).2.2.1
  have hred_s : TauCeti.reducedBoundary volume ⊤ s = frontier s := by
    refine Subset.antisymm TauCeti.reducedBoundary_subset_frontier fun w hw ↦ ?_
    exact (TauCeti.outerNormal_setOf_pos (by simp [Complex.finrank_real_complex]) hv hK hreg hw).1
  have hred_uhp_s : TauCeti.reducedBoundary volume uhpOpen s = frontier s := by
    rw [hlfp_s.reducedBoundary_eq_inter_of_le le_top, hred_s,
      inter_eq_left.mpr (frontier_subset_closure.trans hsub)]
  have hper : uhpPerimeter s = ∑ C ∈ F, uhpPerimeter C := by
    rw [uhpPerimeter_def, weightedPerimeter_of_hasLocallyFinitePerimeterOn
      (hlfp_s.mono_opens le_top), hred_uhp_s, hfr_s,
      lintegral_biUnion_finset hfr_disj (fun C _ ↦ isClosed_frontier.measurableSet) _]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    obtain ⟨vC, hvC_cd, hvC_comp, hvC_reg, hvC_sub, hC_eq⟩ := hcomp_vC C hC
    have hlfp_C : HasLocallyFinitePerimeterOn volume ⊤ C := by
      rw [hC_eq]
      exact (TauCeti.isC2BoundedDomain_setOf_pos hvC_cd hvC_comp hvC_reg).2.2.1
    have hred_C : TauCeti.reducedBoundary volume ⊤ C = frontier C := by
      refine Subset.antisymm TauCeti.reducedBoundary_subset_frontier fun w hw ↦ ?_
      rw [hC_eq] at hw ⊢
      exact (TauCeti.outerNormal_setOf_pos
        (by simp [Complex.finrank_real_complex]) hvC_cd hvC_comp hvC_reg hw).1
    have hred_uhp_C : TauCeti.reducedBoundary volume uhpOpen C = frontier C := by
      rw [hlfp_C.reducedBoundary_eq_inter_of_le le_top, hred_C,
        inter_eq_left.mpr (frontier_subset_closure.trans (hC_cl_sub C hC))]
    rw [uhpPerimeter_def, weightedPerimeter_of_hasLocallyFinitePerimeterOn
      (hlfp_C.mono_opens le_top), hred_uhp_C]
  exact ⟨harea, hper, hcomp_vC⟩

end ConnectedComponents

/-! ### 3. Erhard Schmidt's Hyperbolic Isoperimetric Proof on Each Connected Component -/

section SchmidtProof

private lemma setIntegral_finset_sum_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {t : Set α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) t μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t μ ∧
      ∫ x in t, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x in t, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have ⟨his, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x from
        funext fun _ ↦ Finset.sum_insert ha]
      exact hfa.add his
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add hfa his, hsum]

private lemma intervalIntegral_sqrt_sub_sq_div {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    let y₀ := (a + b) / 2
    let R := (b - a) / 2
    let c := Real.sqrt (a * b)
    ∫ y in a..b, Real.sqrt (R ^ 2 - (y - y₀) ^ 2) / y = π * (y₀ - c) := by
  intro y₀ R c
  have hb : 0 < b := ha.trans hab
  have hR : 0 < R := by dsimp only [R]; linarith
  have hy₀ : 0 < y₀ := by dsimp only [y₀]; linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hc_sq : c ^ 2 = y₀ ^ 2 - R ^ 2 := by
    dsimp only [c, y₀, R]
    rw [Real.sq_sqrt (mul_pos ha hb).le]
    ring
  have hc_lt : c < y₀ := by
    have : c ^ 2 < y₀ ^ 2 := by linarith [sq_pos_of_pos hR]
    nlinarith
  have hx_deriv : ∀ θ ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun t ↦ y₀ - R * Real.cos t) (R * Real.sin θ) θ := fun θ _ ↦ by
    have := ((Real.hasDerivAt_cos θ).const_mul R).const_sub y₀
    exact this.congr_deriv (by ring)
  have hx_cont : ContinuousOn (fun θ ↦ R * Real.sin θ) (uIcc 0 π) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have himg_eq : (fun t ↦ y₀ - R * Real.cos t) '' uIcc 0 π = Icc a b := by
    rw [uIcc_of_le Real.pi_pos.le]
    ext y
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := Real.neg_one_le_cos θ
      have h2 := Real.cos_le_one θ
      refine ⟨by dsimp only [y₀, R]; nlinarith, by dsimp only [y₀, R]; nlinarith⟩
    · intro ⟨hya, hyb⟩
      let u : ℝ := (y₀ - y) / R
      have hu_mem : u ∈ Icc (-1 : ℝ) 1 := by
        dsimp only [u, y₀, R]
        refine ⟨(le_div_iff₀ hR).mpr (by dsimp only [R]; linarith),
          (div_le_iff₀ hR).mpr (by dsimp only [R]; linarith)⟩
      refine ⟨Real.arccos u, ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩, ?_⟩
      dsimp only
      rw [Real.cos_arccos hu_mem.1 hu_mem.2]
      dsimp only [u]
      field_simp [hR.ne']
      ring
  have hg_cont : ContinuousOn (fun y ↦ Real.sqrt (R ^ 2 - (y - y₀) ^ 2) / y)
      ((fun t ↦ y₀ - R * Real.cos t) '' uIcc 0 π) := by
    rw [himg_eq]
    refine ((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt
      ).continuousOn.div continuousOn_id fun y hy ↦ (ha.trans_le hy.1).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hx_deriv hx_cont hg_cont
  have hx0 : y₀ - R * Real.cos 0 = a := by
    rw [Real.cos_zero, mul_one]; dsimp only [y₀, R]; ring
  have hxpi : y₀ - R * Real.cos π = b := by
    rw [Real.cos_pi, mul_neg, mul_one, sub_neg_eq_add]; dsimp only [y₀, R]; ring
  rw [hx0, hxpi] at hcomp
  dsimp only [Function.comp_def] at hcomp
  rw [← hcomp]
  have hint_eq : ∫ θ in (0 : ℝ)..π,
      Real.sqrt (R ^ 2 - (y₀ - R * Real.cos θ - y₀) ^ 2) / (y₀ - R * Real.cos θ) *
        (R * Real.sin θ) =
      ∫ θ in (0 : ℝ)..π, R ^ 2 * Real.sin θ ^ 2 / (y₀ - R * Real.cos θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hsq : Real.sqrt (R ^ 2 - (y₀ - R * Real.cos θ - y₀) ^ 2) = R * Real.sin θ := by
      have hid : R ^ 2 - (y₀ - R * Real.cos θ - y₀) ^ 2 = (R * Real.sin θ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hid, Real.sqrt_sq (mul_nonneg hR.le hsin)]
    rw [hsq]
    ring
  rw [hint_eq]
  let u : ℝ → ℝ := fun θ ↦ (R - y₀ * Real.cos θ) / (y₀ - R * Real.cos θ)
  let F : ℝ → ℝ := fun θ ↦ y₀ * θ + R * Real.sin θ + c * Real.arccos (u θ)
  have hden_pos : ∀ θ : ℝ, 0 < y₀ - R * Real.cos θ := fun θ ↦ by
    have : R * Real.cos θ ≤ R := mul_le_of_le_one_right hR.le (Real.cos_le_one θ)
    dsimp only [y₀, R] at *
    linarith
  have hF_cont : ContinuousOn F (Icc 0 π) := by
    refine ((continuous_const.mul continuous_id).add
      (continuous_const.mul Real.continuous_sin)).continuousOn.add
      (continuousOn_const.mul (Real.continuous_arccos.continuousOn.comp ?_ (mapsTo_univ _ _)))
    exact ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).div
      (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      fun θ ↦ (hden_pos θ).ne').continuousOn
  have hF_deriv : ∀ θ ∈ Ioo (0 : ℝ) π,
      HasDerivAt F (R ^ 2 * Real.sin θ ^ 2 / (y₀ - R * Real.cos θ)) θ := fun θ hθ ↦ by
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hden : 0 < y₀ - R * Real.cos θ := hden_pos θ
    have hu_deriv : HasDerivAt u (c ^ 2 * Real.sin θ / (y₀ - R * Real.cos θ) ^ 2) θ := by
      have h1 : HasDerivAt (fun t ↦ R - y₀ * Real.cos t) (y₀ * Real.sin θ) θ := by
        simpa using ((Real.hasDerivAt_cos θ).const_mul y₀).const_sub R |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t ↦ y₀ - R * Real.cos t) (R * Real.sin θ) θ := by
        simpa using ((Real.hasDerivAt_cos θ).const_mul R).const_sub y₀ |>.congr_deriv (by ring)
      refine (h1.div h2 hden.ne').congr_deriv ?_
      rw [hc_sq]
      field_simp [hden.ne']
      ring
    have h1u : 1 - u θ ^ 2 = (c * Real.sin θ / (y₀ - R * Real.cos θ)) ^ 2 := by
      dsimp only [u]
      rw [div_pow, one_sub_div (pow_ne_zero 2 hden.ne'), div_pow]
      congr 1
      have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [mul_pow, hsin2, hc_sq]
      ring
    have hu_gt_neg1 : u θ ≠ -1 := by
      intro heq
      have h0 : 1 - u θ ^ 2 = 0 := by rw [heq]; ring
      rw [h1u] at h0
      have hpos_sq : 0 < c * Real.sin θ / (y₀ - R * Real.cos θ) :=
        div_pos (mul_pos hc_pos hsin_pos) hden
      exact (pow_ne_zero 2 hpos_sq.ne') h0
    have hu_lt_1 : u θ ≠ 1 := by
      intro heq
      have h0 : 1 - u θ ^ 2 = 0 := by rw [heq]; ring
      rw [h1u] at h0
      have hpos_sq : 0 < c * Real.sin θ / (y₀ - R * Real.cos θ) :=
        div_pos (mul_pos hc_pos hsin_pos) hden
      exact (pow_ne_zero 2 hpos_sq.ne') h0
    have harccos_deriv : HasDerivAt (fun t ↦ Real.arccos (u t))
        (-(c / (y₀ - R * Real.cos θ))) θ := by
      have hc0 := (Real.hasDerivAt_arccos hu_gt_neg1 hu_lt_1).comp θ hu_deriv
      refine hc0.congr_deriv ?_
      rw [h1u, Real.sqrt_sq (div_pos (mul_pos hc_pos hsin_pos) hden).le]
      field_simp [hc_pos.ne', hsin_pos.ne', hden.ne']
    have hlin : HasDerivAt (fun t ↦ y₀ * t + R * Real.sin t) (y₀ + R * Real.cos θ) θ :=
      ((hasDerivAt_id θ).const_mul y₀ |>.congr_deriv (by ring)).add
        ((Real.hasDerivAt_sin θ).const_mul R)
    refine (hlin.add (harccos_deriv.const_mul c)).congr_deriv ?_
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin2]
    field_simp [hden.ne']
    nlinarith [hc_sq]
  have hint_int : IntervalIntegrable (fun θ ↦ R ^ 2 * Real.sin θ ^ 2 / (y₀ - R * Real.cos θ))
      volume 0 π := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuous_const.mul (Real.continuous_sin.pow 2)).div
      (continuous_const.sub (continuous_const.mul Real.continuous_cos))
      fun θ ↦ (hden_pos θ).ne').continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont hF_deriv hint_int]
  have hu0 : u 0 = -1 := by
    dsimp only [u]; rw [Real.cos_zero, mul_one, mul_one]
    have hne : y₀ - R ≠ 0 := by dsimp only [y₀, R]; linarith
    field_simp [hne]; ring
  have hupi : u π = 1 := by
    dsimp only [u]
    rw [Real.cos_pi, show R - y₀ * (-1) = R + y₀ by ring, show y₀ - R * (-1) = y₀ + R by ring]
    have hne : y₀ + R ≠ 0 := by dsimp only [y₀, R]; linarith
    field_simp [hne]; ring
  have hF0 : F 0 = c * π := by
    dsimp only [F]; rw [hu0, Real.arccos_neg_one, Real.sin_zero]; ring
  have Fpi : F π = y₀ * π := by
    dsimp only [F]; rw [hupi, Real.arccos_one, Real.sin_pi]; ring
  rw [Fpi, hF0]
  ring

private lemma trace_fderiv_I_mul_ofReal {χ : ℂ → ℝ} {h : ℝ → ℝ} {w : ℂ}
    (hh : DifferentiableAt ℝ h w.im) (hχ : ∀ᶠ z in 𝓝 w, χ z = 1) :
    LinearMap.trace ℝ ℂ
        (fderiv ℝ (fun z : ℂ ↦ I * ((χ z * h z.im : ℝ) : ℂ)) w : ℂ →ₗ[ℝ] ℂ) =
      deriv h w.im := by
  let b : OrthonormalBasis (Fin 2) ℝ ℂ := Complex.orthonormalBasisOneI
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]
  have hb0 : b.toBasis 0 = 1 := by simp [b]
  have hb1 : b.toBasis 1 = I := by simp [b]
  have hev : (fun z : ℂ ↦ I * ((χ z * h z.im : ℝ) : ℂ)) =ᶠ[𝓝 w]
      fun z : ℂ ↦ I * ((h z.im : ℝ) : ℂ) := hχ.mono fun z hz ↦ by simp [hz]
  rw [hb0, hb1, hev.fderiv_eq]
  change (fderiv ℝ (fun z : ℂ ↦ I * ((h z.im : ℝ) : ℂ)) w 1).re +
      (fderiv ℝ (fun z : ℂ ↦ I * ((h z.im : ℝ) : ℂ)) w I).im = deriv h w.im
  have hd1 : HasFDerivAt (fun z : ℂ ↦ h z.im)
      (deriv h w.im • Complex.imCLM.toContinuousLinearMap) w :=
    hh.hasDerivAt.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
  have hd2 : HasFDerivAt (fun z : ℂ ↦ (h z.im : ℂ))
      (Complex.ofRealCLM.comp (deriv h w.im • Complex.imCLM.toContinuousLinearMap)) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hd1
  have hd3 : HasFDerivAt (fun z : ℂ ↦ I * ((h z.im : ℝ) : ℂ))
      ((ContinuousLinearMap.mul ℝ ℂ I).comp
        (Complex.ofRealCLM.comp (deriv h w.im • Complex.imCLM.toContinuousLinearMap))) w :=
    (ContinuousLinearMap.mul ℝ ℂ I).hasFDerivAt.comp w hd2
  rw [hd3.fderiv]
  simp [Complex.mul_im]

private lemma trace_fderiv_ofReal_mul {σ g : ℝ → ℝ} {w : ℂ}
    (hσ : DifferentiableAt ℝ σ w.re) (hg : DifferentiableAt ℝ g w.im) :
    LinearMap.trace ℝ ℂ
        (fderiv ℝ (fun z : ℂ ↦ ((σ z.re * g z.im : ℝ) : ℂ)) w : ℂ →ₗ[ℝ] ℂ) =
      deriv σ w.re * g w.im := by
  let b : OrthonormalBasis (Fin 2) ℝ ℂ := Complex.orthonormalBasisOneI
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, ContinuousLinearMap.coe_coe]
  have hb0 : b.toBasis 0 = 1 := by simp [b]
  have hb1 : b.toBasis 1 = I := by simp [b]
  rw [hb0, hb1]
  change (fderiv ℝ (fun z : ℂ ↦ ((σ z.re * g z.im : ℝ) : ℂ)) w 1).re +
      (fderiv ℝ (fun z : ℂ ↦ ((σ z.re * g z.im : ℝ) : ℂ)) w I).im = deriv σ w.re * g w.im
  have hσ_fd : HasFDerivAt (fun z : ℂ ↦ σ z.re)
      (deriv σ w.re • Complex.reCLM.toContinuousLinearMap) w :=
    hσ.hasDerivAt.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  have hg_fd : HasFDerivAt (fun z : ℂ ↦ g z.im)
      (deriv g w.im • Complex.imCLM.toContinuousLinearMap) w :=
    hg.hasDerivAt.comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
  have hmul : HasFDerivAt (fun z : ℂ ↦ σ z.re * g z.im)
      (σ w.re • (deriv g w.im • Complex.imCLM.toContinuousLinearMap) +
        g w.im • (deriv σ w.re • Complex.reCLM.toContinuousLinearMap)) w :=
    hσ_fd.mul hg_fd
  have hc : HasFDerivAt (fun z : ℂ ↦ ((σ z.re * g z.im : ℝ) : ℂ))
      (Complex.ofRealCLM.comp
        (σ w.re • (deriv g w.im • Complex.imCLM.toContinuousLinearMap) +
          g w.im • (deriv σ w.re • Complex.reCLM.toContinuousLinearMap))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w hmul
  rw [hc.fderiv]
  simp [mul_comm]

private lemma inner_I_mul_ofReal (c : ℝ) (ν : ℂ) : ⟪I * (c : ℂ), ν⟫_ℝ = c * ν.im := by
  rw [Complex.inner]
  simp only [map_mul, conj_I, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma inner_ofReal_complex (c : ℝ) (ν : ℂ) : ⟪(c : ℂ), ν⟫_ℝ = c * ν.re := by
  rw [Complex.inner]
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma im_image_eq_Ioo {C : Set ℂ} (hne : C.Nonempty) (hopen : IsOpen C)
    (hconn : IsPreconnected C) (hbdd : Bornology.IsBounded C) :
    ∃ a b : ℝ, a < b ∧ Complex.im '' C = Ioo a b ∧
      ∀ w ∈ closure C, w.im ∈ Icc a b := by
  let S : Set ℝ := Complex.im '' C
  have hS_ne : S.Nonempty := hne.image Complex.im
  have hS_conn : IsPreconnected S := hconn.image Complex.im Complex.continuous_im.continuousOn
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨w, hwC, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen w hwC
    refine ⟨r, hr, fun y' hy' ↦ ⟨w + ((y' - w.im : ℝ) : ℂ) * I, hball ?_, by simp⟩⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one]
    simpa [Real.dist_eq] using hy'
  have hS_bddB : BddBelow S := by
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    refine ⟨-M, ?_⟩
    rintro _ ⟨w, hwC, rfl⟩
    have hwM : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp (hM hwC)
    linarith [neg_le_abs w.im, Complex.abs_im_le_norm w]
  have hS_bddA : BddAbove S := by
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hwC, rfl⟩
    have hwM : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp (hM hwC)
    linarith [le_abs_self w.im, Complex.abs_im_le_norm w]
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  have hS_eq : S = Ioo a b := by
    ext y
    constructor
    · intro hyS
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open y hyS
      have hlo : a ≤ y - r / 2 := csInf_le hS_bddB (hball (by
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
        linarith))
      have hhi : y + r / 2 ≤ b := le_csSup hS_bddA (hball (by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        linarith))
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hya, hyb⟩
      obtain ⟨y₁, hy₁S, hy₁⟩ := exists_lt_of_csInf_lt hS_ne hya
      obtain ⟨y₂, hy₂S, hy₂⟩ := exists_lt_of_lt_csSup hS_ne hyb
      exact hS_conn.Icc_subset hy₁S hy₂S ⟨hy₁.le, hy₂.le⟩
  obtain ⟨y₀, hy₀⟩ := hS_ne
  have hy₀_mem : y₀ ∈ Ioo a b := hS_eq ▸ hy₀
  refine ⟨a, b, hy₀_mem.1.trans hy₀_mem.2, hS_eq, fun w hw ↦ ?_⟩
  have hsub : Complex.im '' closure C ⊆ Icc a b := by
    have h1 : Complex.im '' closure C ⊆ closure (Complex.im '' C) :=
      Complex.continuous_im.continuousOn.image_closure
    have h2 : closure S ⊆ Icc a b := closure_minimal (hS_eq ▸ Ioo_subset_Icc_self) isClosed_Icc
    exact h1.trans h2
  exact hsub ⟨w, hw, rfl⟩

private lemma uhpHypIsoperimetric_of_connected {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {w | -1 ≤ v w}) (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0)
    (hsub : closure {w | 0 < v w} ⊆ (uhpOpen : Set ℂ))
    (hne : {w | 0 < v w}.Nonempty) (hconn : IsPreconnected {w | 0 < v w}) :
    ENNReal.ofReal (4 * π * uhpArea {w | 0 < v w} + uhpArea {w | 0 < v w} ^ 2) ≤
      uhpPerimeter {w | 0 < v w} ^ 2 := by
  classical
  let C : Set ℂ := {w | 0 < v w}
  have hC_open : IsOpen C := isOpen_lt continuous_const hv.continuous
  have hC_bdd : Bornology.IsBounded C :=
    hK.isBounded.subset fun w (hw : 0 < v w) ↦ show -1 ≤ v w by linarith
  have hcl_comp : IsCompact (closure C) :=
    IsCompact.of_isClosed_subset hK isClosed_closure
      (by rw [hv.continuous.closure_setOf_lt_eq_of_fderiv_ne_zero hreg]
          exact fun w (hw : 0 ≤ v w) ↦ show -1 ≤ v w by linarith)
  obtain ⟨a, b, hab, him_eq, hcl_im⟩ := im_image_eq_Ioo hne hC_open hconn hC_bdd
  have ha_pos : 0 < a := by
    have hne_cl : (closure C).Nonempty := hne.closure
    obtain ⟨w₀, hw₀_cl, hw₀_min⟩ :=
      hcl_comp.exists_isMinOn hne_cl Complex.continuous_im.continuousOn
    have hw₀_pos : 0 < w₀.im := hsub hw₀_cl
    have hle : w₀.im ≤ a := by
      by_contra ha_lt
      push Not at ha_lt
      let y : ℝ := (a + min b w₀.im) / 2
      have hy_ab : y ∈ Ioo a b := by
        dsimp only [y]
        exact ⟨by linarith [lt_min hab ha_lt], by linarith [min_le_left b w₀.im]⟩
      have hy_lt : y < w₀.im := by
        dsimp only [y]
        linarith [min_le_right b w₀.im]
      obtain ⟨w, hwC, hwy⟩ := (him_eq ▸ hy_ab : y ∈ Complex.im '' C)
      have hmin : w₀.im ≤ w.im := hw₀_min (subset_closure hwC)
      linarith
    exact hw₀_pos.trans_le hle
  have hb_pos : 0 < b := ha_pos.trans hab
  let y₀ : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  let c : ℝ := Real.sqrt (a * b)
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  have hc_sq : c ^ 2 = y₀ ^ 2 - R ^ 2 := by
    dsimp only [c, y₀, R]; rw [Real.sq_sqrt (mul_pos ha_pos hb_pos).le]; ring
  have hc_lt : c < y₀ := by
    have : c ^ 2 < y₀ ^ 2 := by linarith [sq_pos_of_pos hR_pos]
    nlinarith
  have hlfp : HasLocallyFinitePerimeterOn volume ⊤ C :=
    (TauCeti.isC2BoundedDomain_setOf_pos hv hK hreg).2.2.1
  have hred : TauCeti.reducedBoundary volume ⊤ C = frontier C := by
    refine Subset.antisymm TauCeti.reducedBoundary_subset_frontier fun w hw ↦ ?_
    exact (TauCeti.outerNormal_setOf_pos (by simp [Complex.finrank_real_complex]) hv hK hreg hw).1
  have hred_uhp : TauCeti.reducedBoundary volume uhpOpen C = frontier C := by
    rw [hlfp.reducedBoundary_eq_inter_of_le le_top, hred,
      inter_eq_left.mpr (frontier_subset_closure.trans hsub)]
  have hfr_comp : IsCompact (frontier C) :=
    IsCompact.of_isClosed_subset hcl_comp isClosed_frontier frontier_subset_closure
  have hμfr_lt : μHE[1] (frontier C) < ⊤ := by
    have ht := TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := ⊤) C
      hfr_comp (subset_univ _)
    rwa [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl, hred, inter_self] at ht
  let μF : Measure ℂ := μHE[1].restrict (frontier C)
  have : IsFiniteMeasure μF := ⟨by rw [Measure.restrict_apply_univ]; exact hμfr_lt⟩
  have hper_lt : uhpPerimeter C < ⊤ := by
    rw [uhpPerimeter_def,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn (hlfp.mono_opens le_top),
      hred_uhp, Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl]
    refine (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal a⁻¹)
      isClosed_frontier.measurableSet fun w hw ↦ ?_).trans_lt ?_
    · exact ENNReal.ofReal_le_ofReal (inv_anti₀ ha_pos (hcl_im w (frontier_subset_closure hw)).1)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμfr_lt
  have hper_eq_int : (uhpPerimeter C).toReal = ∫ w in frontier C, (w.im)⁻¹ ∂μHE[1] := by
    rw [uhpPerimeter_def,
      weightedPerimeter_of_hasLocallyFinitePerimeterOn (hlfp.mono_opens le_top),
      hred_uhp, Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl]
    have hint : IntegrableOn (fun w : ℂ ↦ (w.im)⁻¹) (frontier C) μHE[1] :=
      Measure.integrableOn_of_bounded hμfr_lt.ne
        (Complex.continuous_im.measurable.inv).aestronglyMeasurable
        (M := a⁻¹) (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun w hw ↦ by
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (hsub (frontier_subset_closure hw)).le)]
          exact inv_anti₀ ha_pos (hcl_im w (frontier_subset_closure hw)).1)
    have hm : AEMeasurable (fun w : ℂ ↦ ENNReal.ofReal (w.im)⁻¹)
        (μHE[1].restrict (frontier C)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable
    rw [← integral_toReal hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae
      (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun w hw ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (hsub (frontier_subset_closure hw)).le)]
  let A : ℝ := uhpArea C
  let L : ℝ := (uhpPerimeter C).toReal
  have hA_nn : 0 ≤ A := uhpArea_nonneg C
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  let h : ℝ → ℝ := fun y ↦ (y - y₀) / (R * y)
  let g : ℝ → ℝ := fun y ↦ Real.sqrt (R ^ 2 - (y - y₀) ^ 2) / (R * y)
  let g_ext : ℝ → ℝ := fun y ↦ if y ∈ Ioo a b then g y else 0
  let ν : ℂ → ℂ := TauCeti.outerNormalBorel volume ⊤ C
  -- Identity 1: Horizontal Gauss-Green
  have h_horiz : (y₀ / R) * A = ∫ w in frontier C, h w.im * (ν w).im ∂μHE[1] := by
    obtain ⟨χ, hχ_cd, hχ_ran, hχ_one, hχ_hc, hχ_supp⟩ :=
      hcl_comp.exists_contDiff_cutoff uhpOpen.isOpen hsub
    let Φ : ℂ → ℂ := fun w ↦ if w ∈ (uhpOpen : Set ℂ) then I * ((χ w * h w.im : ℝ) : ℂ) else 0
    have hΦ_c1 : ContDiff ℝ 1 Φ := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w ∈ (uhpOpen : Set ℂ)
      · have hw_im : w.im ≠ 0 := (show 0 < w.im from hw).ne'
        have hh_at : ContDiffAt ℝ 1 h w.im :=
          ((contDiffAt_id.sub contDiffAt_const).div
            (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero hR_pos.ne' hw_im))
        have hcomp_at : ContDiffAt ℝ 1 (fun z : ℂ ↦ χ z * h z.im) w :=
          (hχ_cd.of_le (by norm_num)).contDiffAt.mul
            (hh_at.comp w Complex.imCLM.contDiff.contDiffAt)
        have hΦ_at : ContDiffAt ℝ 1 (fun z : ℂ ↦ I * ((χ z * h z.im : ℝ) : ℂ)) w :=
          contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp w hcomp_at)
        have hev : Φ =ᶠ[𝓝 w] fun z : ℂ ↦ I * ((χ z * h z.im : ℝ) : ℂ) :=
          eventually_nhds_iff.mpr ⟨uhpOpen, fun z hz ↦ by simp only [Φ, hz, ↓reduceIte],
            uhpOpen.isOpen, hw⟩
        exact hΦ_at.congr_of_eventuallyEq hev
      · have hw_nts : w ∉ tsupport χ := fun hts ↦ hw (hχ_supp hts)
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hw_nts] with z hz
        have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        by_cases hzu : z ∈ (uhpOpen : Set ℂ) <;> simp [Φ, hχ0]
    have hΦ_hc : HasCompactSupport Φ :=
      HasCompactSupport.of_support_subset_isCompact hχ_hc.isCompact fun w hw ↦ by
        by_contra hnts
        have hχ0 : χ w = 0 := image_eq_zero_of_notMem_tsupport hnts
        apply hw
        by_cases hwu : w ∈ (uhpOpen : Set ℂ) <;> simp [Φ, hχ0]
    have hGG := hlfp.integral_trace_fderiv_eq_integral_inner_outerNormal hΦ_c1 hΦ_hc (subset_univ _)
    have hlhs : ∫ w in C, LinearMap.trace ℝ ℂ (fderiv ℝ Φ w : ℂ →ₗ[ℝ] ℂ) = (y₀ / R) * A := by
      have hcongr : ∀ w ∈ C, LinearMap.trace ℝ ℂ (fderiv ℝ Φ w : ℂ →ₗ[ℝ] ℂ) =
          (y₀ / R) * (w.im)⁻¹ ^ 2 := fun w hwC ↦ by
        have hwU : w ∈ (uhpOpen : Set ℂ) := hsub (subset_closure hwC)
        have hw_im_ne : w.im ≠ 0 := (show 0 < w.im from hwU).ne'
        have hev_Φ : Φ =ᶠ[𝓝 w] fun z : ℂ ↦ I * ((χ z * h z.im : ℝ) : ℂ) :=
          eventually_nhds_iff.mpr ⟨uhpOpen, fun z hz ↦ by simp only [Φ, hz, ↓reduceIte],
            uhpOpen.isOpen, hwU⟩
        have hev_χ : ∀ᶠ z in 𝓝 w, χ z = 1 := by
          filter_upwards [isOpen_interior.mem_nhds (hχ_one (subset_closure hwC))] with _ hz
          exact interior_subset hz
        have hh_diff : DifferentiableAt ℝ h w.im :=
          ((hasDerivAt_id w.im).sub_const y₀).div
            ((hasDerivAt_id w.im).const_mul R |>.congr_deriv (mul_one R))
            (mul_ne_zero hR_pos.ne' hw_im_ne) |>.differentiableAt
        have hderiv_h : deriv h w.im = (y₀ / R) * (w.im)⁻¹ ^ 2 := by
          have hd : HasDerivAt h (y₀ / (R * w.im ^ 2)) w.im := by
            have h1 : HasDerivAt (fun y : ℝ ↦ y - y₀) 1 w.im := (hasDerivAt_id w.im).sub_const y₀
            have h2 : HasDerivAt (fun y : ℝ ↦ R * y) R w.im := by
              simpa using (hasDerivAt_id w.im).const_mul R
            exact (h1.div h2 (mul_ne_zero hR_pos.ne' hw_im_ne)).congr_deriv (by
              field_simp [hR_pos.ne', hw_im_ne]; ring)
          rw [hd.deriv]
          field_simp [hR_pos.ne', hw_im_ne]
        rw [hev_Φ.fderiv_eq, trace_fderiv_I_mul_ofReal hh_diff hev_χ, hderiv_h]
      rw [setIntegral_congr_fun hC_open.measurableSet hcongr, integral_const_mul]
      congr 1
      dsimp only [A]
      rw [uhpArea_def, inter_eq_left.mpr (subset_closure.trans hsub)]
    have hrhs : ∫ w in TauCeti.reducedBoundary volume ⊤ C,
          ⟪Φ w, TauCeti.outerNormal volume ⊤ C w⟫_ℝ ∂μHE[1] =
        ∫ w in frontier C, h w.im * (ν w).im ∂μHE[1] := by
      rw [hred]
      refine setIntegral_congr_fun isClosed_frontier.measurableSet fun w hw ↦ ?_
      have hw_cl : w ∈ closure C := frontier_subset_closure hw
      have hwU : w ∈ (uhpOpen : Set ℂ) := hsub hw_cl
      have hχ1 : χ w = 1 := hχ_one hw_cl |> interior_subset
      have hν_eq : ν w = TauCeti.outerNormal volume ⊤ C w :=
        TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)
      simp only [Φ, hwU, ↓reduceIte, hχ1, one_mul, ← hν_eq, inner_I_mul_ofReal]
    rw [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl] at hGG
    rw [hlhs, hrhs] at hGG
    exact hGG
  -- Identity 2: Vertical Gauss-Green + partition of unity + ε → 0⁺
  have h_vert : 2 * ∫ y in a..b, g y ≤
      ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1] := by
    have hν_int : IntegrableOn (fun w : ℂ ↦ g_ext w.im * |(ν w).re|) (frontier C) μHE[1] := by
      have hm : AEStronglyMeasurable (fun w : ℂ ↦ g_ext w.im * |(ν w).re|) μHE[1] := by
        have hm1 : Measurable (fun w : ℂ ↦ g_ext w.im) :=
          (((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt.measurable.div
            (continuous_const.mul continuous_id).measurable).ite measurableSet_Ioo measurable_const)
            |>.comp Complex.continuous_im.measurable
        have hm2 : Measurable (fun w : ℂ ↦ |(ν w).re|) :=
          continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
            (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C)))
        exact (hm1.mul hm2).aestronglyMeasurable
      refine Measure.integrableOn_of_bounded hμfr_lt.ne hm (M := R / (R * a)) ?_
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
      have hν1 : ‖ν w‖ = 1 := by
        rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
          TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
        exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
      have hre1 : |(ν w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hν1
      have hg_bd : |g_ext w.im| ≤ R / (R * a) := by
        by_cases hy : w.im ∈ Ioo a b
        · simp only [g_ext, hy, ↓reduceIte, g]
          have hpos : 0 ≤ Real.sqrt (R ^ 2 - (w.im - y₀) ^ 2) / (R * w.im) :=
            div_nonneg (Real.sqrt_nonneg _) (mul_pos hR_pos (ha_pos.trans hy.1)).le
          rw [abs_of_nonneg hpos]
          have hnum : Real.sqrt (R ^ 2 - (w.im - y₀) ^ 2) ≤ R :=
            Real.sqrt_le_iff.mpr ⟨hR_pos.le, sub_le_self _ (sq_nonneg _)⟩
          exact div_le_div₀ hR_pos.le hnum (mul_pos hR_pos ha_pos)
            (mul_le_mul_of_nonneg_left hy.1.le hR_pos.le)
        · simp only [g_ext, hy, ↓reduceIte, abs_zero]
          exact div_nonneg hR_pos.le (mul_pos hR_pos ha_pos).le
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact le_trans (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)) (by simpa using hg_bd)
    have hε_bound : ∀ ε : ℝ, 0 < ε → ε < (b - a) / 4 →
        2 * ∫ y in (a + ε)..(b - ε), g y ≤
          ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1] := by
      intro ε hε hε4
      let K_y : Set ℝ := Icc (a + ε) (b - ε)
      have hK_c : IsCompact K_y := isCompact_Icc
      have hK_sub : K_y ⊆ Ioo a b := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      obtain ⟨η, hη_cd, hη_ran, hη_one, hη_hc, hη_supp⟩ :=
        hK_c.exists_contDiff_cutoff isOpen_Ioo hK_sub
      let gε : ℝ → ℝ := fun y ↦ η y * g y
      have hgε_nn : ∀ y, 0 ≤ gε y := fun y ↦ by
        by_cases hy : y ∈ Ioo a b
        · exact mul_nonneg (hη_ran (mem_range_self y)).1
            (div_nonneg (Real.sqrt_nonneg _) (mul_pos hR_pos (ha_pos.trans hy.1)).le)
        · have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hη_supp hts)
          simp [gε, h0]
      have hgε_le : ∀ y, gε y ≤ g_ext y := fun y ↦ by
        by_cases hy : y ∈ Ioo a b
        · simp only [g_ext, hy, ↓reduceIte, gε]
          exact mul_le_of_le_one_left
            (div_nonneg (Real.sqrt_nonneg _) (mul_pos hR_pos (ha_pos.trans hy.1)).le)
            (hη_ran (mem_range_self y)).2
        · have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hts ↦ hy (hη_supp hts)
          simp only [g_ext, hy, ↓reduceIte, gε, h0, zero_mul]
          exact le_rfl
      have hgε_cd : ContDiff ℝ 1 gε := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ Ioo a b
        · have hpos_in : 0 < R ^ 2 - (y - y₀) ^ 2 := by
            have : (y - y₀) ^ 2 < R ^ 2 := by
              have h1 : -(R) < y - y₀ := by dsimp only [y₀, R]; linarith [hy.1]
              have h2 : y - y₀ < R := by dsimp only [y₀, R]; linarith [hy.2]
              nlinarith
            linarith
          have hg_at : ContDiffAt ℝ 1 g y :=
            ((contDiffAt_const.sub ((contDiffAt_id.sub contDiffAt_const).pow 2)).sqrt
              hpos_in.ne').div (contDiffAt_const.mul contDiffAt_id)
              (mul_pos hR_pos (ha_pos.trans hy.1)).ne'
          exact (hη_cd.of_le (by norm_num)).contDiffAt.mul hg_at
        · have hnts : y ∉ tsupport η := fun hts ↦ hy (hη_supp hts)
          refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnts] with z hz
          have h0 : η z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [gε, h0]
      -- Construct open cover of `tsupport η` indexed by `y : tsupport η`
      have hbox : ∀ y : tsupport η, ∃ x₀ r₀ δ₀ : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧
          Icc (x₀ - r₀) (x₀ + r₀) ×ˢ Ioo (y.1 - δ₀) (y.1 + δ₀) ⊆
            Complex.equivRealProdCLM '' C := by
        rintro ⟨y, hy⟩
        have hy_ab : y ∈ Ioo a b := hη_supp hy
        have hy_im : y ∈ Complex.im '' C := him_eq ▸ hy_ab
        obtain ⟨w, hwC, rfl⟩ := hy_im
        obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.mp hC_open w hwC
        refine ⟨w.re, ρ / 4, ρ / 4, by positivity, by positivity, ?_⟩
        rintro ⟨x, y'⟩ ⟨hx, hy'⟩
        refine ⟨x + y' * I, hρB ?_, by ext <;> simp⟩
        rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hρ.le,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hre : ((x + y' * I) - w).re = x - w.re := by simp
        have him : ((x + y' * I) - w).im = y' - w.im := by simp
        rw [hre, him]
        have h1 : |x - w.re| ≤ ρ / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h2 : |y' - w.im| < ρ / 4 := abs_lt.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
        have h1_sq : (x - w.re) ^ 2 ≤ ρ ^ 2 / 16 := by
          have : |x - w.re| ^ 2 ≤ (ρ / 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at this; linarith
        have h2_sq : (y' - w.im) ^ 2 < ρ ^ 2 / 16 := by
          have : |y' - w.im| ^ 2 < (ρ / 4) ^ 2 := pow_lt_pow_left₀ h2 (abs_nonneg _) two_ne_zero
          rw [sq_abs] at this; linarith
        linarith [sq_pos_of_pos hρ]
      choose x_pt r_pt d_pt hr_pt hd_pt hbox_sub using hbox
      let J_pt (y : tsupport η) : Set ℝ := Ioo (y.1 - d_pt y) (y.1 + d_pt y)
      have hJ_cov : tsupport η ⊆ ⋃ y : tsupport η, J_pt y := fun y hy ↦
        mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨by linarith [hd_pt ⟨y, hy⟩], by linarith [hd_pt ⟨y, hy⟩]⟩⟩
      obtain ⟨I_pts, ψ, hψ_props, hψ_sum_on, hψ_sum_le⟩ :=
        exists_smooth_partition_Icc hη_hc.isCompact J_pt (fun _ ↦ isOpen_Ioo) hJ_cov
      obtain ⟨M₀, hM₀⟩ := hC_bdd.subset_closedBall 0
      let M : ℝ := max M₀ 0 + 1
      have hM_C : ∀ w ∈ closure C, |w.re| < M := fun w hw ↦ by
        have hwM : ‖w‖ ≤ M₀ :=
          mem_closedBall_zero_iff.mp (closure_minimal hM₀ isClosed_closedBall hw)
        have hre_le : |w.re| ≤ M₀ := (Complex.abs_re_le_norm w).trans hwM
        linarith [le_max_left M₀ 0]
      have hpiece : ∀ y ∈ I_pts,
          2 * ∫ t, ψ y t * gε t ≤
            ∫ w in frontier C, (ψ y w.im * gε w.im) * |(ν w).re| ∂μHE[1] := fun y _ ↦ by
        have hbox_C : ∀ x y', x ∈ Icc (x_pt y - r_pt y) (x_pt y + r_pt y) → y' ∈ J_pt y →
            (x + y' * I : ℂ) ∈ C := fun x y' hx hy' ↦ by
          have hp : (x, y') ∈
              Icc (x_pt y - r_pt y) (x_pt y + r_pt y) ×ˢ Ioo (y.1 - d_pt y) (y.1 + d_pt y) :=
            ⟨hx, hy'⟩
          obtain ⟨w, hwC, hweq⟩ := hbox_sub y hp
          have h1 : w.re = x := by simpa using congrArg Prod.fst hweq
          have h2 : w.im = y' := by simpa using congrArg Prod.snd hweq
          have : w = x + y' * I := by apply Complex.ext <;> simp [h1, h2]
          rwa [← this]
        have hxr_M : x_pt y - r_pt y ∈ Ioo (-M) M ∧ x_pt y + r_pt y ∈ Ioo (-M) M := by
          have hy_mem : y.1 ∈ J_pt y := ⟨by linarith [hd_pt y], by linarith [hd_pt y]⟩
          have hw1 := hbox_C (x_pt y - r_pt y) y.1 ⟨le_rfl, by linarith [hr_pt y]⟩ hy_mem
          have hw2 := hbox_C (x_pt y + r_pt y) y.1 ⟨by linarith [hr_pt y], le_rfl⟩ hy_mem
          have hm1 := hM_C _ (subset_closure hw1)
          have hm2 := hM_C _ (subset_closure hw2)
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero] at hm1 hm2
          exact ⟨abs_lt.mp hm1, abs_lt.mp hm2⟩
        obtain ⟨α, hα_cd, hα_ran, hα_one, hα_hc, _⟩ :=
          (isCompact_Icc (a := -M) (b := M)).exists_contDiff_cutoff isOpen_Ioo
            (Icc_subset_Ioo (by linarith) (by linarith) : Icc (-M) M ⊆ Ioo (-M - 1) (M + 1))
        let τ : ℝ → ℝ := fun x ↦
          2 * Real.smoothTransition ((x - (x_pt y - r_pt y)) / (2 * r_pt y)) - 1
        let σ : ℝ → ℝ := fun x ↦ α x * τ x
        have hτ_cd : ContDiff ℝ 1 τ :=
          (contDiff_const.mul ((Real.smoothTransition.contDiff (n := 1)).comp
            ((contDiff_id.sub contDiff_const).div_const _))).sub contDiff_const
        have hσ_cd : ContDiff ℝ 1 σ := (hα_cd.of_le (by norm_num)).mul hτ_cd
        have hσ_abs : ∀ x, |σ x| ≤ 1 := fun x ↦ by
          have hτ1 : |τ x| ≤ 1 := by
            have h0 := Real.smoothTransition.nonneg ((x - (x_pt y - r_pt y)) / (2 * r_pt y))
            have h1 := Real.smoothTransition.le_one ((x - (x_pt y - r_pt y)) / (2 * r_pt y))
            exact abs_le.mpr ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith⟩
          have hα1 : |α x| ≤ 1 := by
            have ha := hα_ran (mem_range_self x)
            exact abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
          rw [show σ x = α x * τ x from rfl, abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_left hτ1 (abs_nonneg _)) (by simpa using hα1)
        have hσ_left : ∀ x, x ∈ Ioo (-M) (x_pt y - r_pt y) → σ x = -1 := fun x hx ↦ by
          have hα1 : α x = 1 := hα_one ⟨hx.1.le, (hx.2.trans hxr_M.1.2).le⟩ |> interior_subset
          have ht0 : Real.smoothTransition ((x - (x_pt y - r_pt y)) / (2 * r_pt y)) = 0 :=
            Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hr_pt y]))
          simp [σ, hα1, τ, ht0]
        have hσ_right : ∀ x, x ∈ Ioo (x_pt y + r_pt y) M → σ x = 1 := fun x hx ↦ by
          have hα1 : α x = 1 := hα_one ⟨(hxr_M.2.1.trans hx.1).le, hx.2.le⟩ |> interior_subset
          have ht1 : Real.smoothTransition ((x - (x_pt y - r_pt y)) / (2 * r_pt y)) = 1 :=
            Real.smoothTransition.one_of_one_le
              ((one_le_div (by have := hr_pt y; positivity : 0 < 2 * r_pt y)).mpr
                (by linarith [hx.1]))
          simp [σ, hα1, τ, ht1]; norm_num
        have hσ_deriv_zero : ∀ x, |x| < M →
            x ∉ Icc (x_pt y - r_pt y) (x_pt y + r_pt y) → deriv σ x = 0 := fun x hxM hx_out ↦ by
          have hlt_gt := not_and_or.mp hx_out
          rcases hlt_gt with hlt | hgt
          · have hx_lt : x < x_pt y - r_pt y := not_le.mp hlt
            have hev : σ =ᶠ[𝓝 x] fun _ ↦ (-1 : ℝ) := by
              filter_upwards [isOpen_Ioo.mem_nhds ⟨(abs_lt.mp hxM).1, hx_lt⟩] with z hz
              exact hσ_left z hz
            rw [hev.deriv_eq, deriv_const']
          · have hx_gt : x_pt y + r_pt y < x := not_le.mp hgt
            have hev : σ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
              filter_upwards [isOpen_Ioo.mem_nhds ⟨hx_gt, (abs_lt.mp hxM).2⟩] with z hz
              exact hσ_right z hz
            rw [hev.deriv_eq, deriv_const']
        let gy : ℝ → ℝ := fun t ↦ ψ y t * gε t
        have hgy_cd : ContDiff ℝ 1 gy :=
          ((hψ_props y).1.of_le (WithTop.coe_le_coe.mpr le_top)).mul hgε_cd
        have hgy_hc : HasCompactSupport gy := (hψ_props y).2.1.mul_right
        have hgy_supp : tsupport gy ⊆ J_pt y :=
          (tsupport_mul_subset_left (f := ψ y) (g := gε)).trans (hψ_props y).2.2.1
        let Φ : ℂ → ℂ := fun w ↦ ((σ w.re * gy w.im : ℝ) : ℂ)
        have hΦ_c1 : ContDiff ℝ 1 Φ :=
          Complex.ofRealCLM.contDiff.comp
            ((hσ_cd.comp Complex.reCLM.contDiff).mul (hgy_cd.comp Complex.imCLM.contDiff))
        have hΦ_hc : HasCompactSupport Φ := by
          have hKprod : IsCompact (tsupport α ×ˢ tsupport gy) :=
            hα_hc.isCompact.prod hgy_hc.isCompact
          have hKimg : IsCompact (Complex.equivRealProdCLM.symm '' (tsupport α ×ˢ tsupport gy)) :=
            hKprod.image Complex.equivRealProdCLM.symm.continuous
          refine HasCompactSupport.of_support_subset_isCompact hKimg fun w hw ↦ ?_
          refine ⟨(w.re, w.im), ⟨?_, ?_⟩, by apply Complex.ext <;> simp⟩
          · by_contra hna
            have h0 : α w.re = 0 := image_eq_zero_of_notMem_tsupport hna
            apply hw; simp [Φ, σ, h0]
          · by_contra hng
            have h0 : gy w.im = 0 := image_eq_zero_of_notMem_tsupport hng
            apply hw; simp [Φ, h0]
        have hGG :=
          hlfp.integral_trace_fderiv_eq_integral_inner_outerNormal hΦ_c1 hΦ_hc (subset_univ _)
        have hlhs_pt : ∀ w : ℂ, LinearMap.trace ℝ ℂ (fderiv ℝ Φ w : ℂ →ₗ[ℝ] ℂ) =
            deriv σ w.re * gy w.im := fun w ↦
          trace_fderiv_ofReal_mul (hσ_cd.differentiable one_ne_zero w.re)
            (hgy_cd.differentiable one_ne_zero w.im)
        have hbox_ind : ∀ p : ℝ × ℝ,
            C.indicator (fun w ↦ deriv σ w.re * gy w.im)
                (Complex.measurableEquivRealProd.symm p) =
              (Icc (x_pt y - r_pt y) (x_pt y + r_pt y)).indicator (deriv σ) p.1 *
                (J_pt y).indicator gy p.2 := fun ⟨x, y'⟩ ↦ by
          have heq_s : Complex.measurableEquivRealProd.symm (x, y') = x + y' * I := by
            apply Complex.ext <;> simp
          rw [heq_s]
          by_cases hyJ : y' ∈ J_pt y
          · rw [indicator_of_mem hyJ]
            by_cases hxI : x ∈ Icc (x_pt y - r_pt y) (x_pt y + r_pt y)
            · rw [indicator_of_mem hxI, indicator_of_mem (hbox_C x y' hxI hyJ)]
              simp
            · rw [indicator_of_notMem hxI, zero_mul]
              by_cases hC_mem : (x + y' * I : ℂ) ∈ C
              · have hM_x : |x| < M := by
                  simpa using hM_C (x + y' * I) (subset_closure hC_mem)
                rw [indicator_of_mem hC_mem]
                simp [hσ_deriv_zero x hM_x hxI]
              · rw [indicator_of_notMem hC_mem]
          · have hgy0 : gy y' = 0 :=
              image_eq_zero_of_notMem_tsupport fun hts ↦ hyJ (hgy_supp hts)
            rw [indicator_of_notMem hyJ, mul_zero]
            by_cases hC_mem : (x + y' * I : ℂ) ∈ C <;> simp [hC_mem, hgy0]
        have hvol := Complex.volume_preserving_equiv_real_prod.symm
        have hint_C : ∫ w in C, LinearMap.trace ℝ ℂ (fderiv ℝ Φ w : ℂ →ₗ[ℝ] ℂ) =
            2 * ∫ t, gy t := by
          simp_rw [hlhs_pt]
          rw [← integral_indicator hC_open.measurableSet,
            ← hvol.integral_comp' (C.indicator fun w ↦ deriv σ w.re * gy w.im)]
          simp_rw [hbox_ind]
          have hint1 : Integrable (fun x ↦ (Icc (x_pt y - r_pt y) (x_pt y + r_pt y)).indicator
              (deriv σ) x) :=
            ((hσ_cd.continuous_deriv le_rfl).continuousOn.integrableOn_Icc
              ).integrable_indicator isClosed_Icc.measurableSet
          have hint2 : Integrable (fun y' ↦ (J_pt y).indicator gy y') :=
            (hgy_cd.continuous.integrable_of_hasCompactSupport hgy_hc).indicator
              isOpen_Ioo.measurableSet
          rw [Measure.volume_eq_prod, integral_prod_mul (f := fun x ↦
            (Icc (x_pt y - r_pt y) (x_pt y + r_pt y)).indicator (deriv σ) x)
            (g := fun y' ↦ (J_pt y).indicator gy y')]
          have hI1 : ∫ x, (Icc (x_pt y - r_pt y) (x_pt y + r_pt y)).indicator (deriv σ) x = 2 := by
            rw [integral_indicator isClosed_Icc.measurableSet,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith [hr_pt y])]
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun x _ ↦ (hσ_cd.differentiable one_ne_zero x).hasDerivAt)
              ((hσ_cd.continuous_deriv le_rfl).intervalIntegrable _ _)]
            have hL1 : σ (x_pt y - r_pt y) = -1 := by
              have hα1 : α (x_pt y - r_pt y) = 1 :=
                hα_one ⟨hxr_M.1.1.le, hxr_M.1.2.le⟩ |> interior_subset
              simp [σ, hα1, τ]
            have hR1 : σ (x_pt y + r_pt y) = 1 := by
              have hα1 : α (x_pt y + r_pt y) = 1 :=
                hα_one ⟨hxr_M.2.1.le, hxr_M.2.2.le⟩ |> interior_subset
              have ht1 : Real.smoothTransition (((x_pt y + r_pt y) - (x_pt y - r_pt y)) /
                  (2 * r_pt y)) = 1 := by
                have : ((x_pt y + r_pt y) - (x_pt y - r_pt y)) / (2 * r_pt y) = 1 := by
                  field_simp [(hr_pt y).ne']; ring
                rw [this, Real.smoothTransition.one]
              simp only [σ, hα1, τ, ht1, one_mul, mul_one]
              norm_num
            rw [hR1, hL1]; norm_num
          have hI2 : ∫ t, (J_pt y).indicator gy t = ∫ t, gy t := by
            refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
            by_cases ht : t ∈ J_pt y
            · rw [indicator_of_mem ht]
            · have h0 : gy t = 0 :=
                image_eq_zero_of_notMem_tsupport fun hts ↦ ht (hgy_supp hts)
              rw [indicator_of_notMem ht, h0]
          rw [hI1, hI2]
        have hrhs_le : ∫ w in TauCeti.reducedBoundary volume ⊤ C,
              ⟪Φ w, TauCeti.outerNormal volume ⊤ C w⟫_ℝ ∂μHE[1] ≤
            ∫ w in frontier C, gy w.im * |(ν w).re| ∂μHE[1] := by
          rw [hred]
          have hint_L : IntegrableOn (fun w : ℂ ↦ ⟪Φ w, ν w⟫_ℝ) (frontier C) μHE[1] := by
            have hm : AEStronglyMeasurable (fun w : ℂ ↦ ⟪Φ w, ν w⟫_ℝ) μHE[1] :=
              (continuous_inner.measurable.comp
                (hΦ_c1.continuous.measurable.prodMk
                  (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C)))
                ).aestronglyMeasurable
            obtain ⟨B, hB⟩ := hΦ_hc.exists_bound_of_continuous hΦ_c1.continuous
            refine Measure.integrableOn_of_bounded hμfr_lt.ne hm (M := B) ?_
            filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
            have hν1 : ‖ν w‖ = 1 := by
              rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
                TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
              exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
            exact (abs_real_inner_le_norm _ _).trans (by rw [hν1, mul_one]; exact hB w)
          have hint_R : IntegrableOn (fun w : ℂ ↦ gy w.im * |(ν w).re|) (frontier C) μHE[1] := by
            have hm : AEStronglyMeasurable (fun w : ℂ ↦ gy w.im * |(ν w).re|) μHE[1] :=
              ((hgy_cd.continuous.comp Complex.continuous_im).measurable.mul
                (continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
                  (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C))))
                ).aestronglyMeasurable
            obtain ⟨B, hB⟩ := hgy_hc.exists_bound_of_continuous hgy_cd.continuous
            refine Measure.integrableOn_of_bounded hμfr_lt.ne hm (M := B) ?_
            filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
            have hν1 : ‖ν w‖ = 1 := by
              rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
                TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
              exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
            have hre1 : |(ν w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hν1
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
            exact le_trans (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)) (by simpa using hB w.im)
          have hcongr_L : ∫ w in frontier C, ⟪Φ w, TauCeti.outerNormal volume ⊤ C w⟫_ℝ ∂μHE[1] =
              ∫ w in frontier C, ⟪Φ w, ν w⟫_ℝ ∂μHE[1] :=
            setIntegral_congr_fun isClosed_frontier.measurableSet fun w hw ↦ by
              rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
                TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
          rw [hcongr_L]
          refine setIntegral_mono_on hint_L hint_R isClosed_frontier.measurableSet fun w _ ↦ ?_
          simp only [Φ, inner_ofReal_complex]
          rw [mul_assoc]
          have hgy_nn : 0 ≤ gy w.im := mul_nonneg ((hψ_props y).2.2.2 w.im) (hgε_nn w.im)
          calc σ w.re * (gy w.im * (ν w).re)
              ≤ |σ w.re * (gy w.im * (ν w).re)| := le_abs_self _
            _ = |σ w.re| * (gy w.im * |(ν w).re|) := by
                rw [abs_mul (σ w.re), abs_mul (gy w.im), abs_of_nonneg hgy_nn]
            _ ≤ 1 * (gy w.im * |(ν w).re|) :=
                mul_le_mul_of_nonneg_right (hσ_abs w.re) (mul_nonneg hgy_nn (abs_nonneg _))
            _ = gy w.im * |(ν w).re| := one_mul _
        rw [Complex.finrank_real_complex, show (2 : ℕ) - 1 = 1 from rfl] at hGG
        linarith [hGG, hint_C, hrhs_le]
      have hint_gy : ∀ y ∈ I_pts, Integrable (fun t ↦ ψ y t * gε t) := fun y _ ↦
        ((hψ_props y).1.continuous.mul hgε_cd.continuous).integrable_of_hasCompactSupport
          (hψ_props y).2.1.mul_right
      have hint_rhs : ∀ y ∈ I_pts,
          IntegrableOn (fun w : ℂ ↦ (ψ y w.im * gε w.im) * |(ν w).re|)
            (frontier C) μHE[1] := fun y _ ↦ by
        have hgy_cd : ContDiff ℝ 1 (fun t ↦ ψ y t * gε t) :=
          ((hψ_props y).1.of_le (WithTop.coe_le_coe.mpr le_top)).mul hgε_cd
        have hgy_hc : HasCompactSupport (fun t ↦ ψ y t * gε t) := (hψ_props y).2.1.mul_right
        have hm : AEStronglyMeasurable (fun w : ℂ ↦ (ψ y w.im * gε w.im) * |(ν w).re|) μHE[1] :=
          ((hgy_cd.continuous.comp Complex.continuous_im).measurable.mul
            (continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
              (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C))))
            ).aestronglyMeasurable
        obtain ⟨B, hB⟩ := hgy_hc.exists_bound_of_continuous hgy_cd.continuous
        refine Measure.integrableOn_of_bounded hμfr_lt.ne hm (M := B) ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
        have hν1 : ‖ν w‖ = 1 := by
          rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
            TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
          exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
        have hre1 : |(ν w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hν1
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        exact le_trans (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)) (by simpa using hB w.im)
      have hsum_le := Finset.sum_le_sum hpiece
      have hfin_gy := setIntegral_finset_sum_aux (μ := (volume : Measure ℝ)) I_pts (t := univ)
        (f := fun y t ↦ ψ y t * gε t) fun y hy ↦ (hint_gy y hy).integrableOn
      have hlhs_sum : ∑ y ∈ I_pts, 2 * ∫ t, ψ y t * gε t = 2 * ∫ t, gε t := by
        have hsum_eq : ∑ y ∈ I_pts, ∫ t, ψ y t * gε t = ∫ t, ∑ y ∈ I_pts, ψ y t * gε t := by
          simpa only [setIntegral_univ] using hfin_gy.2.symm
        rw [← Finset.mul_sum, hsum_eq]
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [← Finset.sum_mul]
        by_cases ht : t ∈ tsupport η
        · rw [hψ_sum_on t ht, one_mul]
        · have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport ht
          simp [gε, hη0]
      have hfin_rhs := setIntegral_finset_sum_aux (μ := μHE[1]) I_pts (t := frontier C)
        (f := fun y w ↦ (ψ y w.im * gε w.im) * |(ν w).re|) hint_rhs
      have hrhs_sum : ∑ y ∈ I_pts, ∫ w in frontier C, (ψ y w.im * gε w.im) * |(ν w).re| ∂μHE[1] ≤
          ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1] := by
        rw [← hfin_rhs.2]
        refine setIntegral_mono_on hfin_rhs.1 hν_int isClosed_frontier.measurableSet fun w _ ↦ ?_
        have hsum_fact : ∑ y ∈ I_pts, (ψ y w.im * gε w.im) * |(ν w).re| =
            (∑ y ∈ I_pts, ψ y w.im) * (gε w.im * |(ν w).re|) := by
          simp_rw [mul_assoc]; rw [← Finset.sum_mul]
        rw [hsum_fact]
        have hψ_sum_nn : 0 ≤ ∑ y ∈ I_pts, ψ y w.im :=
          Finset.sum_nonneg fun y _ ↦ (hψ_props y).2.2.2 w.im
        have hgν_nn : 0 ≤ gε w.im * |(ν w).re| := mul_nonneg (hgε_nn w.im) (abs_nonneg _)
        calc (∑ y ∈ I_pts, ψ y w.im) * (gε w.im * |(ν w).re|)
            ≤ 1 * (gε w.im * |(ν w).re|) := mul_le_mul_of_nonneg_right (hψ_sum_le w.im) hgν_nn
          _ = gε w.im * |(ν w).re| := one_mul _
          _ ≤ g_ext w.im * |(ν w).re| := mul_le_mul_of_nonneg_right (hgε_le w.im) (abs_nonneg _)
      have hint_gε : Integrable gε :=
        hgε_cd.continuous.integrable_of_hasCompactSupport hη_hc.mul_right
      have hsub_int : ∫ y in (a + ε)..(b - ε), g y ≤ ∫ t, gε t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hcongr_g : ∫ y in Ioc (a + ε) (b - ε), g y = ∫ y in Ioc (a + ε) (b - ε), gε y := by
          refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
          have h1 : η y = 1 := hη_one ⟨hy.1.le, hy.2⟩ |> interior_subset
          simp [gε, h1]
        rw [hcongr_g]
        exact setIntegral_le_integral hint_gε (ae_of_all _ hgε_nn)
      linarith [hsum_le, hlhs_sum, hrhs_sum, hsub_int]
    have hg_cont : ContinuousOn g (Icc a b) :=
      ((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt).continuousOn.div
        (continuous_const.mul continuous_id).continuousOn fun y hy ↦
          (mul_pos hR_pos (ha_pos.trans_le hy.1)).ne'
    have hg_bound : ∀ y ∈ Icc a b, ‖g y‖ ≤ a⁻¹ := fun y hy ↦ by
      have hnn : 0 ≤ g y :=
        div_nonneg (Real.sqrt_nonneg _) (mul_pos hR_pos (ha_pos.trans_le hy.1)).le
      rw [Real.norm_of_nonneg hnn]
      have hnum : Real.sqrt (R ^ 2 - (y - y₀) ^ 2) ≤ R :=
        Real.sqrt_le_iff.mpr ⟨hR_pos.le, sub_le_self _ (sq_nonneg _)⟩
      have hden : R * a ≤ R * y := mul_le_mul_of_nonneg_left hy.1 hR_pos.le
      calc Real.sqrt (R ^ 2 - (y - y₀) ^ 2) / (R * y)
          ≤ R / (R * a) := div_le_div₀ hR_pos.le hnum (mul_pos hR_pos ha_pos) hden
        _ = a⁻¹ := by field_simp [hR_pos.ne', ha_pos.ne']
    have hsplit_eps : ∀ ε : ℝ, 0 < ε → ε < (b - a) / 4 →
        2 * ∫ y in a..b, g y ≤
          ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1] + 4 * a⁻¹ * ε := by
      intro ε hε hε4
      have hi1 : IntervalIntegrable g volume a (a + ε) :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by linarith)]
          exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
      have hi2 : IntervalIntegrable g volume (a + ε) (b - ε) :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
      have hi3 : IntervalIntegrable g volume (b - ε) b :=
        (hg_cont.mono (by
          rw [uIcc_of_le (by linarith)]
          exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable
      have hsplit1 : ∫ y in a..(b - ε), g y =
          (∫ y in a..(a + ε), g y) + ∫ y in (a + ε)..(b - ε), g y :=
        (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hi12 : IntervalIntegrable g volume a (b - ε) := hi1.trans hi2
      have hsplit2 : ∫ y in a..b, g y = (∫ y in a..(b - ε), g y) + ∫ y in (b - ε)..b, g y :=
        (intervalIntegral.integral_add_adjacent_intervals hi12 hi3).symm
      have hleft_le : ∫ y in a..(a + ε), g y ≤ a⁻¹ * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := a⁻¹)
          (a := a) (b := a + ε) fun y hy ↦ by
            rw [uIoc_of_le (by linarith)] at hy
            exact hg_bound y ⟨hy.1.le, hy.2.trans (by linarith)⟩
        rw [show a + ε - a = ε by ring, abs_of_pos hε] at hb
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
      have hright_le : ∫ y in (b - ε)..b, g y ≤ a⁻¹ * ε := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := a⁻¹)
          (a := b - ε) (b := b) fun y hy ↦ by
            rw [uIoc_of_le (by linarith)] at hy
            exact hg_bound y ⟨(by linarith : a ≤ b - ε).trans hy.1.le, hy.2⟩
        rw [show b - (b - ε) = ε by ring, abs_of_pos hε] at hb
        exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hb)
      linarith [hε_bound ε hε hε4]
    by_contra hlt
    push Not at hlt
    let D : ℝ := 2 * ∫ y in a..b, g y
    let E : ℝ := ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1]
    let ε₀ : ℝ := min ((b - a) / 8) ((D - E) / (8 * a⁻¹))
    have hε₀_pos : 0 < ε₀ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hε₀_lt : ε₀ < (b - a) / 4 := (min_le_left _ _).trans_lt (by linarith)
    have h4ε : 4 * a⁻¹ * ε₀ ≤ (D - E) / 2 := by
      have hle : ε₀ ≤ (D - E) / (8 * a⁻¹) := min_le_right _ _
      calc 4 * a⁻¹ * ε₀ ≤ 4 * a⁻¹ * ((D - E) / (8 * a⁻¹)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (D - E) / 2 := by field_simp [ha_pos.ne']; ring
    linarith [hsplit_eps ε₀ hε₀_pos hε₀_lt]
  -- Combine Horizontal + Vertical via 2D Cauchy-Schwarz
  have hg_eval : 2 * ∫ y in a..b, g y = 2 * π * (y₀ - c) / R := by
    have heq : (fun y ↦ g y) = fun y ↦ R⁻¹ * (Real.sqrt (R ^ 2 - (y - y₀) ^ 2) / y) := by
      ext y; dsimp only [g]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral_sqrt_sub_sq_div ha_pos hab]
    ring
  have hint_horiz_abs : (y₀ / R) * A ≤ ∫ w in frontier C, |h w.im| * |(ν w).im| ∂μHE[1] := by
    have hL_int : IntegrableOn (fun w : ℂ ↦ h w.im * (ν w).im) (frontier C) μHE[1] := by
      have hm : AEStronglyMeasurable (fun w : ℂ ↦ h w.im * (ν w).im) μHE[1] :=
        (((Complex.continuous_im.measurable.sub measurable_const).div
          (measurable_const.mul Complex.continuous_im.measurable)).mul
          (Complex.continuous_im.measurable.comp
            (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C)))
          ).aestronglyMeasurable
      refine Measure.integrableOn_of_bounded hμfr_lt.ne hm (M := (b + y₀) / (R * a)) ?_
      filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
      have hw_im := hcl_im w (frontier_subset_closure hw)
      have hν1 : ‖ν w‖ = 1 := by
        rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
          TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
        exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
      have him1 : |(ν w).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hν1
      have hh_bd : |h w.im| ≤ (b + y₀) / (R * a) := by
        dsimp only [h]
        rw [abs_div, abs_of_pos (mul_pos hR_pos (ha_pos.trans_le hw_im.1))]
        exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by
          rw [abs_of_pos (ha_pos.trans_le hw_im.1), abs_of_pos hy₀_pos]; linarith [hw_im.2]))
          (mul_pos hR_pos ha_pos) (mul_le_mul_of_nonneg_left hw_im.1 hR_pos.le)
      rw [Real.norm_eq_abs, abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left him1 (abs_nonneg _)) (by simpa using hh_bd)
    have hR_int : IntegrableOn (fun w : ℂ ↦ |h w.im| * |(ν w).im|) (frontier C) μHE[1] :=
      IntegrableOn.congr_fun hL_int.norm (fun w _ ↦ by rw [Real.norm_eq_abs, abs_mul])
        isClosed_frontier.measurableSet
    rw [h_horiz]
    exact setIntegral_mono_on hL_int hR_int isClosed_frontier.measurableSet fun w _ ↦ by
      rw [← abs_mul]; exact le_abs_self _
  have hint_im_inv : IntegrableOn (fun w : ℂ ↦ (w.im)⁻¹) (frontier C) μHE[1] :=
    Measure.integrableOn_of_bounded hμfr_lt.ne
      (Complex.continuous_im.measurable.inv).aestronglyMeasurable
      (M := a⁻¹) (ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun w hw ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hsub (frontier_subset_closure hw)).le)]
        exact inv_anti₀ ha_pos (hcl_im w (frontier_subset_closure hw)).1)
  have hint_sum_le : (y₀ / R) * A + 2 * π * (y₀ - c) / R ≤ L := by
    have h_abs_int : IntegrableOn (fun w : ℂ ↦ |h w.im| * |(ν w).im|) (frontier C) μHE[1] := by
      refine Measure.integrableOn_of_bounded hμfr_lt.ne ?_ (M := (b + y₀) / (R * a)) ?_
      · exact ((continuous_abs.measurable.comp
          ((Complex.continuous_im.measurable.sub measurable_const).div
            (measurable_const.mul Complex.continuous_im.measurable))).mul
          (continuous_abs.measurable.comp (Complex.continuous_im.measurable.comp
            (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C))))
          ).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
        have hw_im := hcl_im w (frontier_subset_closure hw)
        have hν1 : ‖ν w‖ = 1 := by
          rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
            TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
          exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
        have him1 : |(ν w).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq hν1
        have hh_bd : |h w.im| ≤ (b + y₀) / (R * a) := by
          dsimp only [h]
          rw [abs_div, abs_of_pos (mul_pos hR_pos (ha_pos.trans_le hw_im.1))]
          exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by
            rw [abs_of_pos (ha_pos.trans_le hw_im.1), abs_of_pos hy₀_pos]; linarith [hw_im.2]))
            (mul_pos hR_pos ha_pos) (mul_le_mul_of_nonneg_left hw_im.1 hR_pos.le)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact le_trans (mul_le_mul_of_nonneg_left him1 (abs_nonneg _)) (by simpa using hh_bd)
    have hν_int2 : IntegrableOn (fun w : ℂ ↦ g_ext w.im * |(ν w).re|) (frontier C) μHE[1] := by
      refine Measure.integrableOn_of_bounded hμfr_lt.ne ?_ (M := R / (R * a)) ?_
      · have hm1 : Measurable (fun w : ℂ ↦ g_ext w.im) :=
          (((continuous_const.sub ((continuous_id.sub continuous_const).pow 2)).sqrt.measurable.div
            (continuous_const.mul continuous_id).measurable).ite measurableSet_Ioo measurable_const)
            |>.comp Complex.continuous_im.measurable
        have hm2 : Measurable (fun w : ℂ ↦ |(ν w).re|) :=
          continuous_abs.measurable.comp (Complex.continuous_re.measurable.comp
            (TauCeti.measurable_outerNormalBorel (μ := volume) (Ω := ⊤) (s := C)))
        exact (hm1.mul hm2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with w hw
        have hν1 : ‖ν w‖ = 1 := by
          rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
            TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
          exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
        have hre1 : |(ν w).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hν1
        have hg_bd : |g_ext w.im| ≤ R / (R * a) := by
          by_cases hy : w.im ∈ Ioo a b
          · simp only [g_ext, hy, ↓reduceIte, g]
            have hpos : 0 ≤ Real.sqrt (R ^ 2 - (w.im - y₀) ^ 2) / (R * w.im) :=
              div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR_pos.le (ha_pos.trans hy.1).le)
            rw [abs_of_nonneg hpos]
            have hnum : Real.sqrt (R ^ 2 - (w.im - y₀) ^ 2) ≤ R :=
              Real.sqrt_le_iff.mpr ⟨hR_pos.le, sub_le_self _ (sq_nonneg _)⟩
            exact div_le_div₀ hR_pos.le hnum (mul_pos hR_pos ha_pos)
              (mul_le_mul_of_nonneg_left hy.1.le hR_pos.le)
          · simp only [g_ext, hy, ↓reduceIte, abs_zero]
            exact div_nonneg hR_pos.le (mul_pos hR_pos ha_pos).le
        rw [Real.norm_eq_abs, abs_mul, abs_abs]
        exact le_trans (mul_le_mul_of_nonneg_left hre1 (abs_nonneg _)) (by simpa using hg_bd)
    have hcs_pt : ∀ w ∈ frontier C, |h w.im| * |(ν w).im| + g_ext w.im * |(ν w).re| ≤ (w.im)⁻¹ :=
      fun w hw ↦ by
        have hw_im := hcl_im w (frontier_subset_closure hw)
        have hw_pos : 0 < w.im := ha_pos.trans_le hw_im.1
        have hν1 : (ν w).re ^ 2 + (ν w).im ^ 2 = 1 := by
          have h1 : ‖ν w‖ = 1 := by
            rw [show ν w = TauCeti.outerNormal volume ⊤ C w from
              TauCeti.outerNormalBorel_of_mem (hred.symm ▸ hw)]
            exact TauCeti.norm_outerNormal (hred.symm ▸ hw)
          have h2 : ‖ν w‖ ^ 2 = 1 := by rw [h1, one_pow]
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h2
          linarith
        have hhg_sq : h w.im ^ 2 + g_ext w.im ^ 2 = (w.im)⁻¹ ^ 2 := by
          by_cases hy : w.im ∈ Ioo a b
          · simp only [g_ext, hy, ↓reduceIte, h, g]
            have hnonneg : 0 ≤ R ^ 2 - (w.im - y₀) ^ 2 := by
              have : (w.im - y₀) ^ 2 ≤ R ^ 2 := by
                have h1 : -R ≤ w.im - y₀ := by dsimp only [y₀, R]; linarith [hy.1]
                have h2 : w.im - y₀ ≤ R := by dsimp only [y₀, R]; linarith [hy.2]
                nlinarith
              linarith
            rw [div_pow, div_pow, Real.sq_sqrt hnonneg, ← add_div,
              show (w.im - y₀) ^ 2 + (R ^ 2 - (w.im - y₀) ^ 2) = R ^ 2 by ring, mul_pow]
            field_simp [hR_pos.ne', hw_pos.ne']
          · simp only [g_ext, hy, ↓reduceIte, h, zero_pow two_ne_zero, add_zero]
            have hbd : (w.im - y₀) ^ 2 = R ^ 2 := by
              rcases eq_or_lt_of_le hw_im.1 with rfl | hgt
              · dsimp only [y₀, R]; ring
              · have hge : b ≤ w.im := not_lt.mp fun hlt ↦ hy ⟨hgt, hlt⟩
                have heq : w.im = b := le_antisymm hw_im.2 hge
                rw [heq]; dsimp only [y₀, R]; ring
            rw [div_pow, hbd, mul_pow]
            field_simp [hR_pos.ne', hw_pos.ne']
        have hcs_sq : (|h w.im| * |(ν w).im| + g_ext w.im * |(ν w).re|) ^ 2 ≤ ((w.im)⁻¹) ^ 2 := by
          have hid : (|h w.im| * |(ν w).im| + g_ext w.im * |(ν w).re|) ^ 2 +
              (|h w.im| * |(ν w).re| - g_ext w.im * |(ν w).im|) ^ 2 =
              (h w.im ^ 2 + g_ext w.im ^ 2) * ((ν w).im ^ 2 + (ν w).re ^ 2) := by
            rw [← sq_abs (h w.im), ← sq_abs (ν w).im, ← sq_abs (ν w).re]
            ring
          nlinarith [sq_nonneg (|h w.im| * |(ν w).re| - g_ext w.im * |(ν w).im|), hhg_sq, hν1]
        have h_nn : 0 ≤ |h w.im| * |(ν w).im| + g_ext w.im * |(ν w).re| := by
          have hg_nn : 0 ≤ g_ext w.im := by
            by_cases hy : w.im ∈ Ioo a b
            · simp only [g_ext, hy, ↓reduceIte, g]
              exact div_nonneg (Real.sqrt_nonneg _) (mul_pos hR_pos hw_pos).le
            · simp only [g_ext, hy, ↓reduceIte, le_rfl]
          exact add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg hg_nn (abs_nonneg _))
        exact le_of_pow_le_pow_left₀ two_ne_zero (inv_nonneg.mpr hw_pos.le) hcs_sq
    calc (y₀ / R) * A + 2 * π * (y₀ - c) / R
        ≤ (∫ w in frontier C, |h w.im| * |(ν w).im| ∂μHE[1]) +
            ∫ w in frontier C, g_ext w.im * |(ν w).re| ∂μHE[1] := by
          linarith [hint_horiz_abs, h_vert, hg_eval]
      _ = ∫ w in frontier C, (|h w.im| * |(ν w).im| + g_ext w.im * |(ν w).re|) ∂μHE[1] :=
          (integral_add h_abs_int hν_int2).symm
      _ ≤ ∫ w in frontier C, (w.im)⁻¹ ∂μHE[1] :=
          setIntegral_mono_on (h_abs_int.add hν_int2) hint_im_inv isClosed_frontier.measurableSet
            hcs_pt
      _ = L := hper_eq_int.symm
  have hRL : y₀ * A + 2 * π * (y₀ - c) ≤ R * L := by
    have := mul_le_mul_of_nonneg_left hint_sum_le hR_pos.le
    calc y₀ * A + 2 * π * (y₀ - c)
        = R * ((y₀ / R) * A + 2 * π * (y₀ - c) / R) := by field_simp [hR_pos.ne']
      _ ≤ R * L := this
  have hlhs_nn : 0 ≤ y₀ * A + 2 * π * (y₀ - c) :=
    add_nonneg (mul_nonneg hy₀_pos.le hA_nn)
      (mul_nonneg (by positivity) (sub_nonneg.mpr hc_lt.le))
  have hRL_sq : (y₀ * A + 2 * π * (y₀ - c)) ^ 2 ≤ (R * L) ^ 2 :=
    pow_le_pow_left₀ hlhs_nn hRL 2
  have hid_sq : (y₀ * A + 2 * π * (y₀ - c)) ^ 2 - R ^ 2 * (4 * π * A + A ^ 2) =
      (c * A - 2 * π * (y₀ - c)) ^ 2 := by
    have hR2 : R ^ 2 = y₀ ^ 2 - c ^ 2 := by linarith [hc_sq]
    rw [hR2]
    ring
  have hR2_le : R ^ 2 * (4 * π * A + A ^ 2) ≤ R ^ 2 * L ^ 2 := by
    linarith [sq_nonneg (c * A - 2 * π * (y₀ - c)), hid_sq,
      show (R * L) ^ 2 = R ^ 2 * L ^ 2 from by ring]
  have hA_isop : 4 * π * A + A ^ 2 ≤ L ^ 2 :=
    le_of_mul_le_mul_left hR2_le (sq_pos_of_pos hR_pos)
  calc ENNReal.ofReal (4 * π * A + A ^ 2)
      ≤ ENNReal.ofReal (L ^ 2) := ENNReal.ofReal_le_ofReal hA_isop
    _ = (ENNReal.ofReal L) ^ 2 := by
        rw [sq, ENNReal.ofReal_mul hL_nn, sq]
    _ = uhpPerimeter C ^ 2 := by
        rw [ENNReal.ofReal_toReal hper_lt.ne]

private lemma sqrt_four_pi_mul_add_sq_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (4 * π * (x + y) + (x + y) ^ 2) ≤
      Real.sqrt (4 * π * x + x ^ 2) + Real.sqrt (4 * π * y + y ^ 2) := by
  have hpi : 0 ≤ π := Real.pi_pos.le
  have hpx : 0 ≤ 4 * π * x + x ^ 2 := by positivity
  have hpy : 0 ≤ 4 * π * y + y ^ 2 := by positivity
  have hsq : (Real.sqrt (4 * π * (x + y) + (x + y) ^ 2)) ^ 2 ≤
      (Real.sqrt (4 * π * x + x ^ 2) + Real.sqrt (4 * π * y + y ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have hrhs : (Real.sqrt (4 * π * x + x ^ 2) + Real.sqrt (4 * π * y + y ^ 2)) ^ 2 =
        4 * π * x + x ^ 2 + 2 * Real.sqrt ((4 * π * x + x ^ 2) * (4 * π * y + y ^ 2)) +
          (4 * π * y + y ^ 2) := by
      rw [add_sq, Real.sq_sqrt hpx, Real.sq_sqrt hpy, mul_assoc (2 : ℝ)]
      congr 1; congr 1
      rw [← Real.sqrt_mul hpx]
    rw [hrhs]
    have hxy_sq : (x * y) ^ 2 ≤ (4 * π * x + x ^ 2) * (4 * π * y + y ^ 2) := by
      nlinarith [mul_nonneg hpi hx, mul_nonneg hpi hy]
    have hxy_le : x * y ≤ Real.sqrt ((4 * π * x + x ^ 2) * (4 * π * y + y ^ 2)) :=
      Real.le_sqrt_of_sq_le hxy_sq
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Erhard Schmidt's hyperbolic isoperimetric inequality in the upper half-plane**:
for any $C^2$ function `v : ℂ → ℝ` with compact `{-1 ≤ v}`, nonvanishing derivative on `{v = 0}`,
and `closure {0 < v} ⊆ {w | 0 < w.im}`, the upper half-plane hyperbolic area and weighted
perimeter of `Ω = {w : ℂ | 0 < v w}` satisfy `4 * π * A + A ^ 2 ≤ L ^ 2`. -/
theorem uhpHypIsoperimetric_of_contDiff_two {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v)
    (hK : IsCompact {w | -1 ≤ v w}) (hreg : ∀ w, v w = 0 → fderiv ℝ v w ≠ 0)
    (hsub : closure {w | 0 < v w} ⊆ (uhpOpen : Set ℂ)) :
    ENNReal.ofReal (4 * π * uhpArea {w | 0 < v w} + uhpArea {w | 0 < v w} ^ 2) ≤
      uhpPerimeter {w | 0 < v w} ^ 2 := by
  classical
  obtain ⟨F, hFC, hFs, hdisj⟩ := finite_connectedComponents_superlevel hv hK hreg
  obtain ⟨harea, hper, hcomp_vC⟩ :=
    uhpArea_and_uhpPerimeter_finset_sum hv hK hreg hsub hFC hFs hdisj
  have hcomp_sqrt : ∀ C ∈ F,
      ENNReal.ofReal (Real.sqrt (4 * π * uhpArea C + uhpArea C ^ 2)) ≤ uhpPerimeter C := by
    intro C hC
    obtain ⟨vC, hvC_cd, hvC_comp, hvC_reg, hvC_sub, hC_eq⟩ := hcomp_vC C hC
    have h_isop := uhpHypIsoperimetric_of_connected hvC_cd hvC_comp hvC_reg hvC_sub
      (hC_eq ▸ (hFC C hC).1) (hC_eq ▸ (hFC C hC).2.2.1)
    rw [← hC_eq] at h_isop
    by_cases htop : uhpPerimeter C = ⊤
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      have hsq : 4 * π * uhpArea C + uhpArea C ^ 2 ≤ (uhpPerimeter C).toReal ^ 2 := by
        have h1 := ENNReal.ofReal_le_iff_le_toReal (ENNReal.pow_ne_top htop) |>.mp h_isop
        rwa [ENNReal.toReal_pow] at h1
      exact Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, hsq⟩
  have hfin_sqrt : ∀ S : Finset (Set ℂ),
      Real.sqrt (4 * π * (∑ C ∈ S, uhpArea C) + (∑ C ∈ S, uhpArea C) ^ 2) ≤
        ∑ C ∈ S, Real.sqrt (4 * π * uhpArea C + uhpArea C ^ 2) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert C S hCS ih =>
      rw [Finset.sum_insert hCS, Finset.sum_insert hCS]
      exact (sqrt_four_pi_mul_add_sq_add_le (uhpArea_nonneg C)
        (Finset.sum_nonneg fun C' _ ↦ uhpArea_nonneg C')).trans (add_le_add le_rfl ih)
  have h_enn : ENNReal.ofReal (Real.sqrt (4 * π * uhpArea {w | 0 < v w} +
      uhpArea {w | 0 < v w} ^ 2)) ≤ uhpPerimeter {w | 0 < v w} := by
    calc ENNReal.ofReal (Real.sqrt (4 * π * uhpArea {w | 0 < v w} +
            uhpArea {w | 0 < v w} ^ 2))
        ≤ ENNReal.ofReal (∑ C ∈ F, Real.sqrt (4 * π * uhpArea C + uhpArea C ^ 2)) := by
          rw [harea]; exact ENNReal.ofReal_le_ofReal (hfin_sqrt F)
      _ = ∑ C ∈ F, ENNReal.ofReal (Real.sqrt (4 * π * uhpArea C + uhpArea C ^ 2)) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _
      _ ≤ ∑ C ∈ F, uhpPerimeter C := Finset.sum_le_sum hcomp_sqrt
      _ = uhpPerimeter {w | 0 < v w} := hper.symm
  have hA_nn : 0 ≤ 4 * π * uhpArea {w | 0 < v w} + uhpArea {w | 0 < v w} ^ 2 := by
    have := uhpArea_nonneg {w | 0 < v w}; have := Real.pi_pos; positivity
  calc ENNReal.ofReal (4 * π * uhpArea {w | 0 < v w} + uhpArea {w | 0 < v w} ^ 2)
      = (ENNReal.ofReal (Real.sqrt (4 * π * uhpArea {w | 0 < v w} +
          uhpArea {w | 0 < v w} ^ 2))) ^ 2 := by
        conv_rhs =>
          rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt hA_nn]
    _ ≤ uhpPerimeter {w | 0 < v w} ^ 2 := pow_le_pow_left' h_enn 2

end SchmidtProof

end HyperbolicGeometry
