module

public import PaperLib.Analysis.PDE.LayerPotential.SingleLayer

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Sub-Extensive Three-Dimensional Periodic Capacity Cutoffs

Smooth compactly supported three-dimensional capacity cutoff test functions for $1 \le d \le 3$
periodic directions under invertible linear rectification, achieving asymptotically sub-extensive
Dirichlet energy $o((2M + 1)^d)$ across slab ($d = 3$), double-layer ($d = 2$), and logarithmic
wire ($d = 1$) geometries.

## Main declarations

* `LayerPotential.exists_pullback_capacity_cutoff`.
-/

@[expose] public section

noncomputable section

namespace LayerPotential

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

private lemma hasCompactSupport_fderiv_apply_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : HasCompactSupport g) (v : E) :
    HasCompactSupport fun x : E ↦ (fderiv ℝ g x v) ^ 2 := by
  refine HasCompactSupport.intro (hg.fderiv ℝ).isCompact fun x hx ↦ ?_
  have h0 : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [h0]

private lemma integral_mul_cons_fin_three (f : ℝ → ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 3), f (y 0) * g (((EuclideanSpace.consEquivL ℝ 2).symm y).2)) =
      (∫ t : ℝ, f t) * ∫ z : EuclideanSpace ℝ (Fin 2), g z := by
  have hmp := EuclideanSpace.measurePreserving_consEquivL 2
  have hemb := (EuclideanSpace.consEquivL ℝ 2).toHomeomorph.measurableEmbedding
  have hpull := hmp.integral_comp hemb
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ f (y 0) * g (((EuclideanSpace.consEquivL ℝ 2).symm y).2))
  rw [← hpull]
  have hcongr :
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        f (EuclideanSpace.consEquivL ℝ 2 p 0) *
          g (((EuclideanSpace.consEquivL ℝ 2).symm (EuclideanSpace.consEquivL ℝ 2 p)).2)) =
      fun p ↦ f p.1 * g p.2 := by
    ext p
    simp
  rw [hcongr]
  exact integral_prod_mul f g

private lemma integral_mul_fin_two (f₁ f₂ : ℝ → ℝ) :
    (∫ z : EuclideanSpace ℝ (Fin 2), f₁ (z 0) * f₂ (z 1)) =
      (∫ t : ℝ, f₁ t) * ∫ t : ℝ, f₂ t := by
  have hmp1 := EuclideanSpace.measurePreserving_consEquivL 1
  have hemb1 := (EuclideanSpace.consEquivL ℝ 1).toHomeomorph.measurableEmbedding
  rw [← hmp1.integral_comp hemb1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ f₁ (z 0) * f₂ (z 1))]
  have hcongr :
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        f₁ (EuclideanSpace.consEquivL ℝ 1 q 0) * f₂ (EuclideanSpace.consEquivL ℝ 1 q 1)) =
      fun q ↦ f₁ q.1 * f₂ (q.2 0) := by
    ext q
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [EuclideanSpace.consEquivL_apply_zero, h1, EuclideanSpace.consEquivL_apply_succ]
  rw [hcongr]
  refine (integral_prod_mul f₁ (fun u : EuclideanSpace ℝ (Fin 1) ↦ f₂ (u 0))).trans ?_
  congr 1
  exact (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integral_comp
    (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)) f₂

private lemma integral_prod_fin_three (f₀ f₁ f₂ : ℝ → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin 3), f₀ (y 0) * (f₁ (y 1) * f₂ (y 2))) =
      (∫ t : ℝ, f₀ t) * ((∫ t : ℝ, f₁ t) * ∫ t : ℝ, f₂ t) := by
  have hrew :
      (∫ y : EuclideanSpace ℝ (Fin 3), f₀ (y 0) * (f₁ (y 1) * f₂ (y 2))) =
      ∫ y : EuclideanSpace ℝ (Fin 3),
        f₀ (y 0) *
          ((fun z : EuclideanSpace ℝ (Fin 2) ↦ f₁ (z 0) * f₂ (z 1))
            (((EuclideanSpace.consEquivL ℝ 2).symm y).2)) := by
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [EuclideanSpace.consEquivL_symm_apply_snd y 0,
      EuclideanSpace.consEquivL_symm_apply_snd y 1]
    rfl
  rw [hrew]
  exact (integral_mul_cons_fin_three f₀
    (fun z : EuclideanSpace ℝ (Fin 2) ↦ f₁ (z 0) * f₂ (z 1))).trans
    (congrArg ((∫ t : ℝ, f₀ t) * ·) (integral_mul_fin_two f₁ f₂))

private def plateau1D (a b δ : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / δ) * Real.smoothTransition ((b - t) / δ)

private def transitionSlopeBound : ℝ :=
  max 1 Real.smoothTransition.exists_forall_norm_deriv_le.choose

private lemma transitionSlopeBound_pos : 0 < transitionSlopeBound :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma abs_deriv_smoothTransition_le (τ : ℝ) :
    |deriv Real.smoothTransition τ| ≤ transitionSlopeBound := by
  rw [← Real.norm_eq_abs]
  exact (Real.smoothTransition.exists_forall_norm_deriv_le.choose_spec τ).trans (le_max_right _ _)

private lemma contDiff_plateau1D (a b δ : ℝ) : ContDiff ℝ ∞ (plateau1D a b δ) := by
  unfold plateau1D
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma plateau1D_eq_zero_of_notMem_Ioo {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∉ Ioo a b) : plateau1D a b δ t = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with ht | ht
  · have h : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [plateau1D, Real.smoothTransition.zero_of_nonpos h]
  · have h : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [plateau1D, Real.smoothTransition.zero_of_nonpos h]

private lemma plateau1D_eq_one_of_mem_Icc {a b δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc (a + δ) (b - δ)) : plateau1D a b δ t = 1 := by
  have h1 : 1 ≤ (t - a) / δ := (one_le_div hδ).mpr (by linarith [ht.1])
  have h2 : 1 ≤ (b - t) / δ := (one_le_div hδ).mpr (by linarith [ht.2])
  simp [plateau1D, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

private lemma plateau1D_mem_Icc (a b δ t : ℝ) : plateau1D a b δ t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private lemma hasCompactSupport_plateau1D {a b δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (plateau1D a b δ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun t ht ↦ ?_
  exact plateau1D_eq_zero_of_notMem_Ioo hδ fun hmem ↦ ht (Ioo_subset_Icc_self hmem)

private lemma integral_plateau1D_sq_le {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    (∫ t : ℝ, (plateau1D a b δ t) ^ 2) ≤ b - a := by
  have hint : Integrable (fun t : ℝ ↦ (plateau1D a b δ t) ^ 2) :=
    ((contDiff_plateau1D a b δ).continuous.pow 2).integrable_of_hasCompactSupport
      ((hasCompactSupport_plateau1D hδ).comp_left (sq_eq_zero_iff.mpr rfl))
  have hdom_int : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) := by
    rw [integrable_indicator_iff measurableSet_Icc]
    refine integrableOn_const ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  calc (∫ t : ℝ, (plateau1D a b δ t) ^ 2)
      ≤ ∫ t : ℝ, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) t := by
        refine integral_mono hint hdom_int fun t ↦ ?_
        by_cases ht : t ∈ Icc a b
        · rw [indicator_of_mem ht]
          have hm := plateau1D_mem_Icc a b δ t
          nlinarith [hm.1, hm.2]
        · rw [indicator_of_notMem ht,
            plateau1D_eq_zero_of_notMem_Ioo hδ fun h ↦ ht (Ioo_subset_Icc_self h)]
          norm_num
    _ = b - a := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_deriv_plateau1D_sq_le {a b δ : ℝ} (_hab : a + 2 * δ ≤ b) (hδ : 0 < δ) :
    (∫ t : ℝ, (deriv (plateau1D a b δ) t) ^ 2) ≤ 8 * transitionSlopeBound ^ 2 / δ := by
  have hdiff_s : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have hderiv_pt (t : ℝ) :
      deriv (plateau1D a b δ) t =
        (deriv Real.smoothTransition ((t - a) / δ) * δ⁻¹) *
            Real.smoothTransition ((b - t) / δ) +
          Real.smoothTransition ((t - a) / δ) *
            (deriv Real.smoothTransition ((b - t) / δ) * (-δ⁻¹)) := by
    have hd1 : HasDerivAt (fun s ↦ Real.smoothTransition ((s - a) / δ))
        (deriv Real.smoothTransition ((t - a) / δ) * δ⁻¹) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - a) / δ) δ⁻¹ t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const δ⁻¹
      exact (hdiff_s ((t - a) / δ)).hasDerivAt.comp t hlin
    have hd2 : HasDerivAt (fun s ↦ Real.smoothTransition ((b - s) / δ))
        (deriv Real.smoothTransition ((b - t) / δ) * (-δ⁻¹)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (b - s) / δ) (-δ⁻¹) t := by
        simpa [div_eq_mul_inv, neg_mul] using ((hasDerivAt_id t).const_sub b).mul_const δ⁻¹
      exact (hdiff_s ((b - t) / δ)).hasDerivAt.comp t hlin
    exact (hd1.mul hd2).deriv
  have hderiv_bd (t : ℝ) : |deriv (plateau1D a b δ) t| ≤ 2 * transitionSlopeBound / δ := by
    rw [hderiv_pt]
    have h1 : |(deriv Real.smoothTransition ((t - a) / δ) * δ⁻¹) *
        Real.smoothTransition ((b - t) / δ)| ≤ transitionSlopeBound / δ := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hδ),
        abs_of_nonneg (Real.smoothTransition.nonneg _), ← div_eq_mul_inv]
      have hle1 : (|deriv Real.smoothTransition ((t - a) / δ)| / δ) *
          Real.smoothTransition ((b - t) / δ) ≤
            |deriv Real.smoothTransition ((t - a) / δ)| / δ :=
        mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)
      exact hle1.trans (div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le _) hδ.le)
    have h2 : |Real.smoothTransition ((t - a) / δ) *
        (deriv Real.smoothTransition ((b - t) / δ) * (-δ⁻¹))| ≤ transitionSlopeBound / δ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hδ),
        abs_of_nonneg (Real.smoothTransition.nonneg _), ← div_eq_mul_inv]
      have hle1 : Real.smoothTransition ((t - a) / δ) *
          (|deriv Real.smoothTransition ((b - t) / δ)| / δ) ≤
            |deriv Real.smoothTransition ((b - t) / δ)| / δ :=
        mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)
      exact hle1.trans (div_le_div_of_nonneg_right (abs_deriv_smoothTransition_le _) hδ.le)
    calc |(deriv Real.smoothTransition ((t - a) / δ) * δ⁻¹) *
            Real.smoothTransition ((b - t) / δ) +
          Real.smoothTransition ((t - a) / δ) *
            (deriv Real.smoothTransition ((b - t) / δ) * (-δ⁻¹))|
        ≤ |(deriv Real.smoothTransition ((t - a) / δ) * δ⁻¹) *
            Real.smoothTransition ((b - t) / δ)| +
          |Real.smoothTransition ((t - a) / δ) *
            (deriv Real.smoothTransition ((b - t) / δ) * (-δ⁻¹))| := abs_add_le _ _
      _ ≤ transitionSlopeBound / δ + transitionSlopeBound / δ := add_le_add h1 h2
      _ = 2 * transitionSlopeBound / δ := by ring
  let S : Set ℝ := Icc a (a + δ) ∪ Icc (b - δ) b
  have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hS_fin : volume S < ⊤ := by
    refine (measure_union_le (Icc a (a + δ)) (Icc (b - δ) b)).trans_lt ?_
    rw [Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hderiv_zero (t : ℝ) (ht : t ∉ S) : deriv (plateau1D a b δ) t = 0 := by
    dsimp [S] at ht
    rw [mem_union, not_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le,
      not_le, not_le] at ht
    rw [hderiv_pt]
    rcases ht.1 with hta | hta
    · have hlt : (t - a) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
      rw [Real.smoothTransition.deriv_of_neg hlt,
        Real.smoothTransition.zero_of_nonpos hlt.le]
      ring
    · rcases ht.2 with htb | htb
      · have hgt1 : 1 < (t - a) / δ := (one_lt_div hδ).mpr (by linarith)
        have hgt2 : 1 < (b - t) / δ := (one_lt_div hδ).mpr (by linarith)
        rw [Real.smoothTransition.deriv_of_one_lt hgt1,
          Real.smoothTransition.deriv_of_one_lt hgt2]
        ring
      · have hlt : (b - t) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
        rw [Real.smoothTransition.deriv_of_neg hlt,
          Real.smoothTransition.zero_of_nonpos hlt.le]
        ring
  have hint : Integrable (fun t : ℝ ↦ (deriv (plateau1D a b δ) t) ^ 2) := by
    have hcd : Continuous fun t : ℝ ↦ (deriv (plateau1D a b δ) t) ^ 2 :=
      (((contDiff_plateau1D a b δ).continuous_deriv (by simp)).pow 2)
    refine hcd.integrable_of_hasCompactSupport
      (HasCompactSupport.intro
        ((isCompact_Icc (a := a) (b := a + δ)).union (isCompact_Icc (a := b - δ) (b := b)))
        fun t ht ↦ ?_)
    rw [hderiv_zero t ht]
    norm_num
  let C_sq : ℝ := (2 * transitionSlopeBound / δ) ^ 2
  have hdom : Integrable (S.indicator (fun _ : ℝ ↦ C_sq)) := by
    rw [integrable_indicator_iff hS_meas]
    exact integrableOn_const hS_fin.ne
  calc (∫ t : ℝ, (deriv (plateau1D a b δ) t) ^ 2)
      ≤ ∫ t : ℝ, S.indicator (fun _ ↦ C_sq) t := by
        refine integral_mono hint hdom fun t ↦ ?_
        by_cases ht : t ∈ S
        · rw [indicator_of_mem ht, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hderiv_bd t) 2
        · rw [indicator_of_notMem ht, hderiv_zero t ht]
          norm_num
    _ = C_sq * (volume S).toReal := by
        rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    _ ≤ C_sq * (2 * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hv : volume S ≤ ENNReal.ofReal (2 * δ) := by
          refine (measure_union_le (Icc a (a + δ)) (Icc (b - δ) b)).trans_eq ?_
          rw [Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, sub_sub_cancel,
            ← ENNReal.ofReal_add hδ.le hδ.le]
          ring_nf
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    _ = 8 * transitionSlopeBound ^ 2 / δ := by
        dsimp [C_sq]
        field_simp [hδ.ne']
        ring

private def logCutoff2D (R : ℝ) (K : ℕ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)))

private lemma contDiff_logCutoff2D {R : ℝ} (hR : 1 ≤ R) (K : ℕ) :
    ContDiff ℝ ∞ (logCutoff2D R K) := by
  unfold logCutoff2D
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := p0.contDiff
  have hp1 : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := p1.contDiff
  have hpos : ∀ z : EuclideanSpace ℝ (Fin 2),
      ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2) ≠ 0 := fun z ↦ by
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    positivity
  have hinner : ContDiff ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) :=
    (((hp0.pow 2).add (hp1.pow 2)).add contDiff_const).div_const _
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (hinner.log hpos)))

private lemma logCutoff2D_eq_one {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK : 1 ≤ K)
    {z : EuclideanSpace ℝ (Fin 2)} (hz0 : |z 0| ≤ R) (hz1 : |z 1| ≤ R) :
    logCutoff2D R K z = 1 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsq0 : (z 0) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz0 2
  have hsq1 : (z 1) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz1 2
  have hquot_pos : 0 < ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2) := by positivity
  have hquot_le : ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hlog_nonpos : Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) ≤ 0 :=
    Real.log_nonpos hquot_pos.le hquot_le
  have hge1 :
      1 ≤ 1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) := by
    have hle0 : ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hK_pos.le) hlog_nonpos
    linarith
  exact Real.smoothTransition.one_of_one_le hge1

private lemma logCutoff2D_eq_zero_of_lt_norm {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK : 1 ≤ K)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : Real.sqrt 3 * R * Real.exp ((K : ℝ) / 2) < ‖z‖) :
    logCutoff2D R K z = 0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  let B : ℝ := Real.sqrt 3 * R * Real.exp ((K : ℝ) / 2)
  have hB_pos : 0 < B := by
    dsimp [B]
    positivity
  have hnorm_sq : B ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hz hB_pos.le two_ne_zero
  have hz_norm : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
  have hB_sq : B ^ 2 = 3 * R ^ 2 * Real.exp (K : ℝ) := by
    dsimp [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    ring_nf
  have hgt_exp : Real.exp (K : ℝ) < ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [sq_pos_of_pos hR_pos]
  have hlog_gt : (K : ℝ) < Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) := by
    rw [← Real.log_exp (K : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hgt_exp
  have hlt0 :
      1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) < 0 := by
    have h1 : 1 < ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2)) := by
      rw [lt_inv_mul_iff₀ hK_pos, mul_one]
      exact hlog_gt
    linarith
  exact Real.smoothTransition.zero_of_nonpos hlt0.le

private lemma hasCompactSupport_logCutoff2D {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK : 1 ≤ K) :
    HasCompactSupport (logCutoff2D R K) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      (Real.sqrt 3 * R * Real.exp ((K : ℝ) / 2)))
    fun z hz ↦ ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  exact logCutoff2D_eq_zero_of_lt_norm hR hK hz

private lemma fderiv_logCutoff2D_apply {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (_hK : 1 ≤ K)
    (z : EuclideanSpace ℝ (Fin 2)) (l : Fin 2) :
    fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single l (1 : ℝ)) =
      deriv Real.smoothTransition
          (1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2))) *
        (-((K : ℝ)⁻¹) * (2 * z l / ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2))) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsq0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ p0 w ^ 2)
      ((2 * p0 z) • p0) z := by
    simpa [pow_one] using (p0.hasFDerivAt (x := z)).pow 2
  have hsq1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ p1 w ^ 2)
      ((2 * p1 z) • p1) z := by
    simpa [pow_one] using (p1.hasFDerivAt (x := z)).pow 2
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ p0 w ^ 2 + p1 w ^ 2 + R ^ 2
  have hQ_pos : 0 < Q z := by
    dsimp [Q]
    positivity
  have hQ_fd : HasFDerivAt Q ((2 * p0 z) • p0 + (2 * p1 z) • p1) z :=
    (hsq0.add hsq1).add_const (R ^ 2)
  have hquot_pos : 0 < Q z / (3 * R ^ 2) := div_pos hQ_pos (by positivity)
  have hquot_fd : HasFDerivAt (fun w ↦ Q w / (3 * R ^ 2))
      ((3 * R ^ 2)⁻¹ • ((2 * p0 z) • p0 + (2 * p1 z) • p1)) z := by
    have h1 := hQ_fd.const_smul (3 * R ^ 2)⁻¹
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul]
      ring)
  have hlog_fd : HasFDerivAt (fun w ↦ Real.log (Q w / (3 * R ^ 2)))
      ((Q z / (3 * R ^ 2))⁻¹ • ((3 * R ^ 2)⁻¹ • ((2 * p0 z) • p0 + (2 * p1 z) • p1))) z :=
    hquot_fd.log hquot_pos.ne'
  have harg_fd : HasFDerivAt
      (fun w ↦ 1 - ((K : ℝ)⁻¹) * Real.log (Q w / (3 * R ^ 2)))
      (-(((K : ℝ)⁻¹) • ((Q z / (3 * R ^ 2))⁻¹ •
        ((3 * R ^ 2)⁻¹ • ((2 * p0 z) • p0 + (2 * p1 z) • p1))))) z := by
    have h1 := (hlog_fd.const_smul ((K : ℝ)⁻¹)).const_sub (1 : ℝ)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      dsimp only [Pi.smul_apply, smul_eq_mul])
  have hψ_diff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have htot : HasFDerivAt (logCutoff2D R K)
      ((deriv Real.smoothTransition (1 - ((K : ℝ)⁻¹) * Real.log (Q z / (3 * R ^ 2)))) •
        (-(((K : ℝ)⁻¹) • ((Q z / (3 * R ^ 2))⁻¹ •
          ((3 * R ^ 2)⁻¹ • ((2 * p0 z) • p0 + (2 * p1 z) • p1)))))) z := by
    have h1 :=
      (hψ_diff (1 - ((K : ℝ)⁻¹) * Real.log (Q z / (3 * R ^ 2)))).hasDerivAt.comp_hasFDerivAt
        z harg_fd
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ rfl)
  rw [htot.fderiv]
  simp only [smul_apply, neg_apply, add_apply, smul_eq_mul]
  have hel : (2 * p0 z * p0 (EuclideanSpace.single l (1 : ℝ)) +
      2 * p1 z * p1 (EuclideanSpace.single l (1 : ℝ))) = 2 * z l := by
    fin_cases l
    · simp [p0, p1, EuclideanSpace.single]
    · simp [p0, p1, EuclideanSpace.single]
  rw [hel]
  change deriv Real.smoothTransition
        (1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2))) *
      (-(((K : ℝ)⁻¹) *
        ((((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2))⁻¹ * ((3 * R ^ 2)⁻¹ * (2 * z l))))) =
    deriv Real.smoothTransition
        (1 - ((K : ℝ)⁻¹) * Real.log (((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2) / (3 * R ^ 2))) *
      (-((K : ℝ)⁻¹) * (2 * z l / ((z 0) ^ 2 + (z 1) ^ 2 + R ^ 2)))
  have hQ_ne : (z 0) ^ 2 + (z 1) ^ 2 + R ^ 2 ≠ 0 := hQ_pos.ne'
  field_simp [hQ_ne, hR_pos.ne']

private lemma sum_integral_fderiv_logCutoff2D_sq_le {R : ℝ} (hR : 1 ≤ R) {K : ℕ} (hK : 1 ≤ K) :
    (∑ l : Fin 2,
        ∫ z : EuclideanSpace ℝ (Fin 2),
          (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single l (1 : ℝ))) ^ 2) ≤
      16 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  let e2 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun l ↦ EuclideanSpace.single l (1 : ℝ)
  have hint_l (l : Fin 2) :
      Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2) := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2 :=
      ((((contDiff_logCutoff2D hR K).continuous_fderiv (by simp)).clm_apply
        continuous_const).pow 2)
    have hsupp : HasCompactSupport fun z : EuclideanSpace ℝ (Fin 2) ↦
        (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2 :=
      hasCompactSupport_fderiv_apply_sq (hasCompactSupport_logCutoff2D hR hK) (e2 l)
    exact hcont.integrable_of_hasCompactSupport hsupp
  rw [← integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
  let S0 : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 (Real.sqrt 3 * R)
  let Am : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦
    {z | 3 * R ^ 2 * Real.exp (m : ℝ) ≤ (z 0) ^ 2 + (z 1) ^ 2 + R ^ 2} ∩
      ball 0 (Real.sqrt 3 * R * Real.exp (((m : ℝ) + 1) / 2))
  let domFun : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    S0.indicator (fun _ ↦ 4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * R ^ 2)) z +
      ∑ m ∈ Finset.range K,
        (Am m).indicator
          (fun _ ↦ 4 * transitionSlopeBound ^ 2 /
            ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) z
  have hAm_meas (m : ℕ) : MeasurableSet (Am m) :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet.inter isOpen_ball.measurableSet
  have hdom_int : Integrable domFun := by
    have h0 : Integrable
        (S0.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦
          4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * R ^ 2)) := by
      rw [integrable_indicator_iff isOpen_ball.measurableSet]
      exact integrableOn_const (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))
        (r := Real.sqrt 3 * R)).ne
    have hm (m : ℕ) : Integrable
        ((Am m).indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦
          4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) := by
      rw [integrable_indicator_iff (hAm_meas m)]
      exact integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
    exact h0.add (integrable_finsetSum (Finset.range K) fun m _ ↦ hm m)
  have hpt_le (z : EuclideanSpace ℝ (Fin 2)) :
      (∑ l : Fin 2, (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2) ≤ domFun z := by
    let Qz : ℝ := (z 0) ^ 2 + (z 1) ^ 2 + R ^ 2
    have hQz_pos : 0 < Qz := by
      dsimp [Qz]
      positivity
    have hQz_ge_R2 : R ^ 2 ≤ Qz := by
      dsimp [Qz]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    let τ : ℝ := 1 - ((K : ℝ)⁻¹) * Real.log (Qz / (3 * R ^ 2))
    have hsum_eq :
        (∑ l : Fin 2, (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2) =
          (deriv Real.smoothTransition τ) ^ 2 *
            (4 * ((z 0) ^ 2 + (z 1) ^ 2) / ((K : ℝ) ^ 2 * Qz ^ 2)) := by
      rw [Fin.sum_univ_two]
      dsimp [e2]
      rw [fderiv_logCutoff2D_apply hR hK z 0, fderiv_logCutoff2D_apply hR hK z 1]
      dsimp [τ, Qz]
      field_simp [hK_pos.ne', hQz_pos.ne']
      ring
    have hdom_nonneg : 0 ≤ domFun z := by
      dsimp [domFun]
      refine add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) z)
        (Finset.sum_nonneg fun m _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) z)
    by_cases hτ : τ < 0
    · rw [hsum_eq, Real.smoothTransition.deriv_of_neg hτ]
      simpa using hdom_nonneg
    · rw [not_lt] at hτ
      have hψ_sq : (deriv Real.smoothTransition τ) ^ 2 ≤ transitionSlopeBound ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_smoothTransition_le τ) 2
      have hbase_le :
          (∑ l : Fin 2, (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2) ≤
            4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * Qz) := by
        rw [hsum_eq]
        have hfrac_le :
            4 * ((z 0) ^ 2 + (z 1) ^ 2) / ((K : ℝ) ^ 2 * Qz ^ 2) ≤
              4 / ((K : ℝ) ^ 2 * Qz) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hle_Qz : (z 0) ^ 2 + (z 1) ^ 2 ≤ Qz := by
            dsimp [Qz]
            linarith [sq_nonneg R]
          calc 4 * ((z 0) ^ 2 + (z 1) ^ 2) * ((K : ℝ) ^ 2 * Qz)
              ≤ 4 * Qz * ((K : ℝ) ^ 2 * Qz) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                linarith
            _ = 4 * ((K : ℝ) ^ 2 * Qz ^ 2) := by ring
        calc (deriv Real.smoothTransition τ) ^ 2 *
              (4 * ((z 0) ^ 2 + (z 1) ^ 2) / ((K : ℝ) ^ 2 * Qz ^ 2))
            ≤ transitionSlopeBound ^ 2 * (4 / ((K : ℝ) ^ 2 * Qz)) :=
              mul_le_mul hψ_sq hfrac_le (by positivity) (sq_nonneg _)
          _ = 4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * Qz) := by ring
      have hz_norm : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      by_cases hz_in0 : z ∈ S0
      · refine hbase_le.trans ?_
        have hle0 :
            4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * Qz) ≤
              4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * R ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hQz_ge_R2 (sq_nonneg _))
        dsimp [domFun]
        rw [indicator_of_mem hz_in0]
        exact hle0.trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun m _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) z))
      · have h3R2_le : 3 * R ^ 2 ≤ Qz := by
          dsimp [S0] at hz_in0
          rw [mem_ball, dist_zero_right, not_lt] at hz_in0
          have hsq : (Real.sqrt 3 * R) ^ 2 ≤ ‖z‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hz_in0 2
          rw [mul_pow, Real.sq_sqrt (by norm_num), hz_norm] at hsq
          dsimp [Qz]
          linarith [sq_nonneg R]
        let u : ℝ := Real.log (Qz / (3 * R ^ 2))
        have hu_nn : 0 ≤ u :=
          Real.log_nonneg ((one_le_div (by positivity)).mpr h3R2_le)
        have hu_le_K : u ≤ K := by
          dsimp [τ] at hτ
          have h1 : ((K : ℝ)⁻¹) * u ≤ 1 := by linarith
          rwa [inv_mul_le_iff₀ hK_pos, mul_one] at h1
        let m₀ : ℕ := min ⌊u⌋₊ (K - 1)
        have hm₀_lt : m₀ < K :=
          lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)
        have hm₀_le_u : (m₀ : ℝ) ≤ u := by
          rcases le_total ⌊u⌋₊ (K - 1) with hmin | hmin
          · rw [show m₀ = ⌊u⌋₊ from min_eq_left hmin]
            exact Nat.floor_le hu_nn
          · rw [show m₀ = K - 1 from min_eq_right hmin]
            have hfl : ((K - 1 : ℕ) : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hmin
            exact hfl.trans (Nat.floor_le hu_nn)
        have hu_le_m1 : u ≤ (m₀ : ℝ) + 1 := by
          rcases lt_or_ge u K with hltK | hgeK
          · have hfl_lt : ⌊u⌋₊ < K := (Nat.floor_lt hu_nn).mpr hltK
            have hle_sub : ⌊u⌋₊ ≤ K - 1 := by omega
            rw [show m₀ = ⌊u⌋₊ from min_eq_left hle_sub]
            exact (Nat.lt_floor_add_one u).le
          · have hmin : K - 1 ≤ ⌊u⌋₊ := by
              refine Nat.le_floor ?_
              rw [Nat.cast_sub hK]
              linarith
            rw [show m₀ = K - 1 from min_eq_right hmin, Nat.cast_sub hK, Nat.cast_one,
              sub_add_cancel]
            exact hu_le_K
        have hz_Am : z ∈ Am m₀ := by
          refine ⟨?_, ?_⟩
          · have hexp_le : Real.exp (m₀ : ℝ) ≤ Qz / (3 * R ^ 2) := by
              rw [← Real.exp_log (div_pos hQz_pos (by positivity))]
              exact Real.exp_le_exp.mpr hm₀_le_u
            rwa [le_div_iff₀ (by positivity), mul_comm] at hexp_le
          · rw [mem_ball, dist_zero_right]
            have hexp_ge : Qz / (3 * R ^ 2) ≤ Real.exp ((m₀ : ℝ) + 1) := by
              rw [← Real.exp_log (div_pos hQz_pos (by positivity))]
              exact Real.exp_le_exp.mpr hu_le_m1
            have hQz_le : Qz ≤ 3 * R ^ 2 * Real.exp ((m₀ : ℝ) + 1) := by
              rwa [div_le_iff₀ (by positivity), mul_comm] at hexp_ge
            have hnorm_lt : ‖z‖ ^ 2 < (Real.sqrt 3 * R * Real.exp (((m₀ : ℝ) + 1) / 2)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul, hz_norm]
              have hexp2 : Real.exp ((2 : ℕ) * (((m₀ : ℝ) + 1) / 2)) =
                  Real.exp ((m₀ : ℝ) + 1) := by
                congr 1
                push_cast
                ring
              rw [hexp2]
              dsimp [Qz] at hQz_le
              linarith [sq_pos_of_pos hR_pos]
            nlinarith [norm_nonneg z, show 0 < Real.sqrt 3 * R * Real.exp (((m₀ : ℝ) + 1) / 2)
              by positivity]
        have hterm_le :
            4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * Qz) ≤
              (Am m₀).indicator
                (fun _ ↦ 4 * transitionSlopeBound ^ 2 /
                  ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m₀ : ℝ)))) z := by
          rw [indicator_of_mem hz_Am]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hz_Am.1 (sq_nonneg _))
        refine hbase_le.trans (hterm_le.trans ?_)
        dsimp [domFun]
        refine (Finset.single_le_sum
          (f := fun m ↦ (Am m).indicator
            (fun _ ↦ 4 * transitionSlopeBound ^ 2 /
              ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) z)
          (fun m _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) z)
          (Finset.mem_range.mpr hm₀_lt)).trans ?_
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ by positivity) z)
  have hint_sum : Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ∑ l : Fin 2, (fderiv ℝ (logCutoff2D R K) z (e2 l)) ^ 2) :=
    integrable_finsetSum Finset.univ fun l _ ↦ hint_l l
  refine (integral_mono hint_sum hdom_int hpt_le).trans ?_
  dsimp [domFun]
  have h0_int : Integrable
      (S0.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦
        4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * R ^ 2)) := by
    rw [integrable_indicator_iff isOpen_ball.measurableSet]
    exact integrableOn_const (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := Real.sqrt 3 * R)).ne
  have hm_int (m : ℕ) : Integrable
      ((Am m).indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦
        4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) := by
    rw [integrable_indicator_iff (hAm_meas m)]
    exact integrableOn_const ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  rw [integral_add h0_int (integrable_finsetSum (Finset.range K) fun m _ ↦ hm_int m),
    integral_finsetSum (Finset.range K) fun m _ ↦ hm_int m]
  have hvol_S0 :
      (∫ z : EuclideanSpace ℝ (Fin 2),
          S0.indicator (fun _ ↦ 4 * transitionSlopeBound ^ 2 / ((K : ℝ) ^ 2 * R ^ 2)) z) =
        12 * Real.pi * transitionSlopeBound ^ 2 / (K : ℝ) ^ 2 := by
    rw [integral_indicator isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real, EuclideanSpace.volume_ball_fin_two,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hK_pos.ne', hR_pos.ne']
    ring
  have hvol_Am (m : ℕ) :
      (∫ z : EuclideanSpace ℝ (Fin 2),
          (Am m).indicator
            (fun _ ↦ 4 * transitionSlopeBound ^ 2 /
              ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) z) ≤
        4 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) ^ 2 := by
    rw [integral_indicator (hAm_meas m), setIntegral_const, smul_eq_mul, Measure.real]
    have hv_le : (volume (Am m)).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin 2))
          (Real.sqrt 3 * R * Real.exp (((m : ℝ) + 1) / 2)))).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right)
    refine (mul_le_mul_of_nonneg_right hv_le (by positivity)).trans_eq ?_
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal Real.pi_pos.le,
      mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]
    have hexp_eq : Real.exp ((2 : ℕ) * (((m : ℝ) + 1) / 2)) =
        Real.exp (m : ℝ) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_eq]
    have hexp_ne : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hK_pos.ne', hR_pos.ne', hexp_ne]
  rw [hvol_S0]
  have hsum_Am :
      (∑ m ∈ Finset.range K,
          ∫ z : EuclideanSpace ℝ (Fin 2),
            (Am m).indicator
              (fun _ ↦ 4 * transitionSlopeBound ^ 2 /
                ((K : ℝ) ^ 2 * (3 * R ^ 2 * Real.exp (m : ℝ)))) z) ≤
        (K : ℝ) * (4 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) ^ 2) := by
    refine (Finset.sum_le_sum fun m _ ↦ hvol_Am m).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1_le_exp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1_le_K : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hrew_rhs :
      (K : ℝ) * (4 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) ^ 2) =
        4 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) := by
    field_simp [hK_pos.ne']
  rw [hrew_rhs] at hsum_Am
  have hfirst_le :
      12 * Real.pi * transitionSlopeBound ^ 2 / (K : ℝ) ^ 2 ≤
        12 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / (K : ℝ) := by
    have hnum : 12 * Real.pi * transitionSlopeBound ^ 2 ≤
        12 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 := by
      calc 12 * Real.pi * transitionSlopeBound ^ 2
          = (12 * Real.pi * transitionSlopeBound ^ 2) * 1 := (mul_one _).symm
        _ ≤ (12 * Real.pi * transitionSlopeBound ^ 2) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left h1_le_exp (by positivity)
        _ = 12 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 := by ring
    have hden_le : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_left (by positivity) hK_pos hden_le).trans
      (div_le_div_of_nonneg_right hnum hK_pos.le)
  refine (add_le_add hfirst_le hsum_Am).trans_eq ?_
  ring

private lemma fderiv_prod3_apply {f₀ f₁ f₂ : ℝ → ℝ}
    (hf₀ : Differentiable ℝ f₀) (hf₁ : Differentiable ℝ f₁) (hf₂ : Differentiable ℝ f₂)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ f₀ (z 0) * (f₁ (z 1) * f₂ (z 2))
    fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ)) = deriv f₀ (y 0) * (f₁ (y 1) * f₂ (y 2)) ∧
      fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ)) = f₀ (y 0) * (deriv f₁ (y 1) * f₂ (y 2)) ∧
      fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ)) = f₀ (y 0) * (f₁ (y 1) * deriv f₂ (y 2)) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ f₀ (p0 z))
      (deriv f₀ (p0 y) • p0) y :=
    (hf₀ (p0 y)).hasDerivAt.comp_hasFDerivAt y p0.hasFDerivAt
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ f₁ (p1 z))
      (deriv f₁ (p1 y) • p1) y :=
    (hf₁ (p1 y)).hasDerivAt.comp_hasFDerivAt y p1.hasFDerivAt
  have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ f₂ (p2 z))
      (deriv f₂ (p2 y) • p2) y :=
    (hf₂ (p2 y)).hasDerivAt.comp_hasFDerivAt y p2.hasFDerivAt
  have hprod : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ f₀ (z 0) * (f₁ (z 1) * f₂ (z 2)))
      _ y :=
    (hd0.mul (hd1.mul hd2)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [hprod.fderiv]
  refine ⟨?_, ?_, ?_⟩
  · simp [p0, p1, p2, EuclideanSpace.single, mul_comm]
  · simp [p0, p1, p2, EuclideanSpace.single, mul_comm]
  · simp [p0, p1, p2, EuclideanSpace.single, mul_comm]

private lemma contDiff_prod3 {f₀ f₁ f₂ : ℝ → ℝ}
    (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0) * (f₁ (y 1) * f₂ (y 2))) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hc0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0)) :=
    hf₀.comp (p0.contDiff : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
  have hc1 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₁ (y 1)) :=
    hf₁.comp (p1.contDiff : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
  have hc2 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₂ (y 2)) :=
    hf₂.comp (p2.contDiff : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
  exact hc0.mul (hc1.mul hc2)

private lemma hasCompactSupport_prod3 {f₀ f₁ f₂ : ℝ → ℝ} {B₀ B₁ B₂ : ℝ}
    (h₀ : ∀ t, B₀ < |t| → f₀ t = 0) (h₁ : ∀ t, B₁ < |t| → f₁ t = 0)
    (h₂ : ∀ t, B₂ < |t| → f₂ t = 0) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin 3) ↦ f₀ (y 0) * (f₁ (y 1) * f₂ (y 2))) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (|B₀| + |B₁| + |B₂| + 1)) fun y hy ↦ ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hy
  by_cases c0 : B₀ < |y 0|
  · simp [h₀ _ c0]
  · by_cases c1 : B₁ < |y 1|
    · simp [h₁ _ c1]
    · by_cases c2 : B₂ < |y 2|
      · simp [h₂ _ c2]
      · have hi0 : |y 0| ≤ |B₀| := (not_lt.mp c0).trans (le_abs_self _)
        have hi1 : |y 1| ≤ |B₁| := (not_lt.mp c1).trans (le_abs_self _)
        have hi2 : |y 2| ≤ |B₂| := (not_lt.mp c2).trans (le_abs_self _)
        have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 + |y 1| ^ 2 + |y 2| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
            Real.norm_eq_abs, Real.norm_eq_abs]
        have hsq_le : ‖y‖ ^ 2 ≤ (|y 0| + |y 1| + |y 2|) ^ 2 := by
          rw [hsq]
          nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
        have hnorm_le := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
        linarith

private lemma exists_rectified_capacity_cutoff {d : ℕ} (hd₁ : 0 < d) (hd₃ : d ≤ 3)
    {δ R : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ w : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        (∀ y : EuclideanSpace ℝ (Fin 3),
          (∀ k : Fin 3, k.1 < d → y k ∈ Icc (-(M : ℝ) + δ) ((M : ℝ) + 1 - δ)) →
          (∀ k : Fin 3, d ≤ k.1 → |y k| ≤ R) →
          w y = 1) ∧
        (∀ y : EuclideanSpace ℝ (Fin 3),
          (∃ k : Fin 3, k.1 < d ∧ y k ∉ Ioo (-(M : ℝ)) ((M : ℝ) + 1)) →
          w y = 0) ∧
        (∑ k : Fin 3,
          ∫ y : EuclideanSpace ℝ (Fin 3),
            (fderiv ℝ w y (EuclideanSpace.single k (1 : ℝ))) ^ 2) ≤
          ε * (((2 * M + 1) ^ d : ℕ) : ℝ) := by
  have hL_pos : 0 < transitionSlopeBound := transitionSlopeBound_pos
  have h_eta_ab (M : ℕ) : (-(M : ℝ)) + 2 * δ ≤ (M : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have h_eta_le (M : ℕ) : -(M : ℝ) ≤ (M : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · -- Case `d = 1`: `w(y) = η_M(y 0) * logCutoff2D R K (tail y)`
    let K : ℕ := ⌈32 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / ε⌉₊ + 1
    have hK_ge1 : 1 ≤ K := by omega
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK_ge1
    have hgrad2D_le :
        (∑ l : Fin 2,
          ∫ z : EuclideanSpace ℝ (Fin 2),
            (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single l (1 : ℝ))) ^ 2) ≤ ε / 2 := by
      refine (sum_integral_fderiv_logCutoff2D_sq_le hR hK_ge1).trans ?_
      have hK_gt : 32 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / ε < K := by
        dsimp [K]
        push_cast
        linarith [Nat.le_ceil (32 * Real.pi * Real.exp 1 * transitionSlopeBound ^ 2 / ε)]
      rw [div_lt_iff₀ hε] at hK_gt
      rw [div_le_iff₀ hK_pos]
      linarith
    let I_g : ℝ := ∫ z : EuclideanSpace ℝ (Fin 2), (logCutoff2D R K z) ^ 2
    have hIg_nn : 0 ≤ I_g := integral_nonneg fun _ ↦ sq_nonneg _
    let M₀ : ℕ := ⌈(8 * transitionSlopeBound ^ 2 / δ) * I_g / (ε / 2)⌉₊
    refine ⟨M₀, fun M hM ↦ ?_⟩
    let η : ℝ → ℝ := plateau1D (-(M : ℝ)) ((M : ℝ) + 1) δ
    let tailMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
        (EuclideanSpace.consEquivL ℝ 2).symm.toContinuousLinearMap
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ η (y 0) * logCutoff2D R K (tailMap y)
    have htail_apply (y : EuclideanSpace ℝ (Fin 3)) :
        tailMap y = ((EuclideanSpace.consEquivL ℝ 2).symm y).2 := rfl
    have hw_smooth : ContDiff ℝ ∞ w := by
      let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
      have hp0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) := p0.contDiff
      have hc0 : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ η (y 0)) :=
        (contDiff_plateau1D _ _ _).comp hp0
      have hcg : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) ↦ logCutoff2D R K (tailMap y)) :=
        (contDiff_logCutoff2D hR K).comp tailMap.contDiff
      exact hc0.mul hcg
    have hw_supp : HasCompactSupport w := by
      let B2 : ℝ := Real.sqrt 3 * R * Real.exp ((K : ℝ) / 2)
      let Btot : ℝ := (M : ℝ) + 1 + B2
      refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) Btot)
        fun y hy ↦ ?_
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      by_cases hy0 : y 0 ∈ Ioo (-(M : ℝ)) ((M : ℝ) + 1)
      · have hy0_abs : |y 0| ≤ (M : ℝ) + 1 := abs_le.mpr ⟨by linarith [hy0.1], hy0.2.le⟩
        have htail_gt : B2 < ‖tailMap y‖ := by
          have hnorm3 : ‖y‖ ≤ |y 0| + ‖tailMap y‖ := by
            have hsq3 : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖tailMap y‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
                EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, htail_apply,
                EuclideanSpace.consEquivL_symm_apply_snd, EuclideanSpace.consEquivL_symm_apply_snd,
                Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, sq_abs, sq_abs]
              change y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)
              ring
            have hsq_le : ‖y‖ ^ 2 ≤ (|y 0| + ‖tailMap y‖) ^ 2 := by
              rw [hsq3, ← sq_abs (y 0)]
              nlinarith [abs_nonneg (y 0), norm_nonneg (tailMap y)]
            exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le
          dsimp [Btot] at hy
          linarith
        simp [w, logCutoff2D_eq_zero_of_lt_norm hR hK_ge1 htail_gt]
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy0]
    refine ⟨w, hw_smooth, hw_supp, fun y hy_in hy_tr ↦ ?_, fun y ⟨k, hk, hy_out⟩ ↦ ?_, ?_⟩
    · have hy0 := hy_in 0 (by omega)
      have hy1 := hy_tr 1 (by omega)
      have hy2 := hy_tr 2 (by omega)
      have hη1 : η (y 0) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ hy0
      have ht0 : (tailMap y) 0 = y 1 := EuclideanSpace.consEquivL_symm_apply_snd y 0
      have ht1 : (tailMap y) 1 = y 2 := EuclideanSpace.consEquivL_symm_apply_snd y 1
      have hg1 : logCutoff2D R K (tailMap y) = 1 :=
        logCutoff2D_eq_one hR hK_ge1 (ht0.symm ▸ hy1) (ht1.symm ▸ hy2)
      simp [w, hη1, hg1]
    · have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0
      simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
    · have hfd_w (y : EuclideanSpace ℝ (Fin 3)) :
          fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ)) =
              deriv η (y 0) * logCutoff2D R K (tailMap y) ∧
            fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ)) =
              η (y 0) * fderiv ℝ (logCutoff2D R K) (tailMap y) (EuclideanSpace.single 0 (1 : ℝ)) ∧
            fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ)) =
              η (y 0) *
                fderiv ℝ (logCutoff2D R K) (tailMap y) (EuclideanSpace.single 1 (1 : ℝ)) := by
        let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
        have hd_η : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ η (p0 z))
            (deriv η (p0 y) • p0) y :=
          (((contDiff_plateau1D _ _ _).differentiable (by simp)) (p0 y)).hasDerivAt.comp_hasFDerivAt
            y p0.hasFDerivAt
        have hd_g : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ logCutoff2D R K (tailMap z))
            ((fderiv ℝ (logCutoff2D R K) (tailMap y)).comp tailMap) y :=
          (((contDiff_logCutoff2D hR K).differentiable (by simp))
            (tailMap y)).hasFDerivAt.comp y tailMap.hasFDerivAt
        have hprod : HasFDerivAt w _ y :=
          (hd_η.mul hd_g).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        rw [hprod.fderiv]
        have ht_e0 : tailMap (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
          ext l
          rw [htail_apply, EuclideanSpace.consEquivL_symm_apply_snd]
          fin_cases l
          · simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single]
        have ht_e1 : tailMap (EuclideanSpace.single 1 (1 : ℝ)) =
            EuclideanSpace.single 0 (1 : ℝ) := by
          ext l
          rw [htail_apply, EuclideanSpace.consEquivL_symm_apply_snd]
          fin_cases l
          · simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single]
        have ht_e2 : tailMap (EuclideanSpace.single 2 (1 : ℝ)) =
            EuclideanSpace.single 1 (1 : ℝ) := by
          ext l
          rw [htail_apply, EuclideanSpace.consEquivL_symm_apply_snd]
          fin_cases l
          · simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single]
        refine ⟨?_, ?_, ?_⟩
        · simp [p0, EuclideanSpace.single, ht_e0, mul_comm]
        · simp [p0, EuclideanSpace.single, ht_e1, mul_comm]
        · simp [p0, EuclideanSpace.single, ht_e2, mul_comm]
      rw [Fin.sum_univ_three]
      have h0_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (deriv η t) ^ 2) * I_g := by
        have hcongr :
            (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            ∫ y : EuclideanSpace ℝ (Fin 3),
              (deriv η (y 0)) ^ 2 *
                (logCutoff2D R K (((EuclideanSpace.consEquivL ℝ 2).symm y).2)) ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [(hfd_w y).1, mul_pow, htail_apply]
        rw [hcongr]
        exact integral_mul_cons_fin_three (fun t ↦ (deriv η t) ^ 2)
          (fun z ↦ (logCutoff2D R K z) ^ 2)
      have h1_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) *
              ∫ z : EuclideanSpace ℝ (Fin 2),
                (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 := by
        have hcongr :
            (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            ∫ y : EuclideanSpace ℝ (Fin 3),
              (η (y 0)) ^ 2 *
                (fderiv ℝ (logCutoff2D R K) (((EuclideanSpace.consEquivL ℝ 2).symm y).2)
                  (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [(hfd_w y).2.1, mul_pow, htail_apply]
        rw [hcongr]
        exact integral_mul_cons_fin_three (fun t ↦ (η t) ^ 2)
          (fun z ↦ (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 0 (1 : ℝ))) ^ 2)
      have h2_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) *
              ∫ z : EuclideanSpace ℝ (Fin 2),
                (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := by
        have hcongr :
            (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            ∫ y : EuclideanSpace ℝ (Fin 3),
              (η (y 0)) ^ 2 *
                (fderiv ℝ (logCutoff2D R K) (((EuclideanSpace.consEquivL ℝ 2).symm y).2)
                  (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [(hfd_w y).2.2, mul_pow, htail_apply]
        rw [hcongr]
        exact integral_mul_cons_fin_three (fun t ↦ (η t) ^ 2)
          (fun z ↦ (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 1 (1 : ℝ))) ^ 2)
      rw [h0_eq, h1_eq, h2_eq, add_assoc, ← mul_add]
      have hη_sq_le : (∫ t : ℝ, (η t) ^ 2) ≤ 2 * (M : ℝ) + 1 := by
        refine (integral_plateau1D_sq_le (h_eta_le M) hδ₀).trans_eq ?_
        ring
      have hη_d_le : (∫ t : ℝ, (deriv η t) ^ 2) ≤ 8 * transitionSlopeBound ^ 2 / δ :=
        integral_deriv_plateau1D_sq_le (h_eta_ab M) hδ₀
      have h2M1_eq : (((2 * M + 1) ^ 1 : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
        push_cast
        ring
      rw [h2M1_eq]
      have hterm1 :
          (∫ t : ℝ, (deriv η t) ^ 2) * I_g ≤ (ε / 2) * (2 * (M : ℝ) + 1) := by
        have hM_real : (8 * transitionSlopeBound ^ 2 / δ) * I_g / (ε / 2) ≤ (M : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hM)
        rw [div_le_iff₀ (half_pos hε)] at hM_real
        have hmul_M : (8 * transitionSlopeBound ^ 2 / δ) * I_g ≤ (ε / 2) * (M : ℝ) := by
          linarith
        calc (∫ t : ℝ, (deriv η t) ^ 2) * I_g
            ≤ (8 * transitionSlopeBound ^ 2 / δ) * I_g :=
              mul_le_mul_of_nonneg_right hη_d_le hIg_nn
          _ ≤ (ε / 2) * (M : ℝ) := hmul_M
          _ ≤ (ε / 2) * (2 * (M : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity)
      have hsum2 :
          (∫ z : EuclideanSpace ℝ (Fin 2),
              (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) +
            (∫ z : EuclideanSpace ℝ (Fin 2),
              (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) ≤ ε / 2 := by
        simpa [Fin.sum_univ_two] using hgrad2D_le
      have hterm2 :
          (∫ t : ℝ, (η t) ^ 2) *
              ((∫ z : EuclideanSpace ℝ (Fin 2),
                  (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) +
                ∫ z : EuclideanSpace ℝ (Fin 2),
                  (fderiv ℝ (logCutoff2D R K) z (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) ≤
            (2 * (M : ℝ) + 1) * (ε / 2) :=
        mul_le_mul hη_sq_le hsum2
          (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
            (integral_nonneg fun _ ↦ sq_nonneg _))
          (by positivity)
      linarith
  · -- Case `d = 2`: `w(y) = η_M(y 0) * (η_M(y 1) * ζ_H(y 2))`
    let H : ℝ := max 1 (16 * transitionSlopeBound ^ 2 / ε) + 1
    have hH_pos : 0 < H := by
      dsimp [H]
      linarith [le_max_left (1 : ℝ) (16 * transitionSlopeBound ^ 2 / ε)]
    have hH_gt : 16 * transitionSlopeBound ^ 2 / ε < H := by
      dsimp [H]
      linarith [le_max_right (1 : ℝ) (16 * transitionSlopeBound ^ 2 / ε)]
    let ζ : ℝ → ℝ := plateau1D (-R - H) (R + H) H
    have hζ_ab : (-R - H) + 2 * H ≤ R + H := by linarith
    have hζ_le : -R - H ≤ R + H := by linarith
    have hζ_sq_le : (∫ t : ℝ, (ζ t) ^ 2) ≤ 2 * R + 2 * H := by
      refine (integral_plateau1D_sq_le hζ_le hH_pos).trans_eq ?_
      ring
    have hζ_d_le : (∫ t : ℝ, (deriv ζ t) ^ 2) ≤ ε / 2 := by
      refine (integral_deriv_plateau1D_sq_le hζ_ab hH_pos).trans ?_
      rw [div_lt_iff₀ hε] at hH_gt
      rw [div_le_iff₀ hH_pos]
      linarith
    let M₀ : ℕ := ⌈(16 * transitionSlopeBound ^ 2 / δ) * (2 * R + 2 * H) / (ε / 2)⌉₊
    refine ⟨M₀, fun M hM ↦ ?_⟩
    let η : ℝ → ℝ := plateau1D (-(M : ℝ)) ((M : ℝ) + 1) δ
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ η (y 0) * (η (y 1) * ζ (y 2))
    have hw_smooth : ContDiff ℝ ∞ w :=
      contDiff_prod3 (contDiff_plateau1D _ _ _) (contDiff_plateau1D _ _ _)
        (contDiff_plateau1D _ _ _)
    have hη_out (t : ℝ) (ht : (M : ℝ) + 1 < |t|) : η t = 0 :=
      plateau1D_eq_zero_of_notMem_Ioo hδ₀ fun hm ↦
        ht.not_ge (abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩)
    have hζ_out (t : ℝ) (ht : R + H < |t|) : ζ t = 0 :=
      plateau1D_eq_zero_of_notMem_Ioo hH_pos fun hm ↦
        ht.not_ge (abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩)
    have hw_supp : HasCompactSupport w := hasCompactSupport_prod3 hη_out hη_out hζ_out
    refine ⟨w, hw_smooth, hw_supp, fun y hy_in hy_tr ↦ ?_, fun y ⟨k, hk, hy_out⟩ ↦ ?_, ?_⟩
    · have hη0 : η (y 0) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ (hy_in 0 (by omega))
      have hη1 : η (y 1) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ (hy_in 1 (by omega))
      have hy2 := abs_le.mp (hy_tr 2 (by omega))
      have hζ2 : ζ (y 2) = 1 :=
        plateau1D_eq_one_of_mem_Icc hH_pos ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
      simp [w, hη0, hη1, hζ2]
    · have hk_cases : k = 0 ∨ k = 1 := by
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      rcases hk_cases with rfl | rfl
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
    · have hη_diff : Differentiable ℝ η := (contDiff_plateau1D _ _ _).differentiable (by simp)
      have hζ_diff : Differentiable ℝ ζ := (contDiff_plateau1D _ _ _).differentiable (by simp)
      rw [Fin.sum_univ_three]
      have h0_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            fun y ↦ (deriv η (y 0)) ^ 2 * ((η (y 1)) ^ 2 * (ζ (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hζ_diff y).1, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (deriv η t) ^ 2) (fun t ↦ (η t) ^ 2)
          (fun t ↦ (ζ t) ^ 2)
      have h1_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (deriv η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            fun y ↦ (η (y 0)) ^ 2 * ((deriv η (y 1)) ^ 2 * (ζ (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hζ_diff y).2.1, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (η t) ^ 2) (fun t ↦ (deriv η t) ^ 2)
          (fun t ↦ (ζ t) ^ 2)
      have h2_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv ζ t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            fun y ↦ (η (y 0)) ^ 2 * ((η (y 1)) ^ 2 * (deriv ζ (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hζ_diff y).2.2, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (η t) ^ 2) (fun t ↦ (η t) ^ 2)
          (fun t ↦ (deriv ζ t) ^ 2)
      rw [h0_eq, h1_eq, h2_eq]
      have hη_sq_le : (∫ t : ℝ, (η t) ^ 2) ≤ 2 * (M : ℝ) + 1 := by
        refine (integral_plateau1D_sq_le (h_eta_le M) hδ₀).trans_eq ?_
        ring
      have hη_sq_nn : 0 ≤ ∫ t : ℝ, (η t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hζ_sq_nn : 0 ≤ ∫ t : ℝ, (ζ t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hη_d_nn : 0 ≤ ∫ t : ℝ, (deriv η t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hζ_d_nn : 0 ≤ ∫ t : ℝ, (deriv ζ t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hη_d_le : (∫ t : ℝ, (deriv η t) ^ 2) ≤ 8 * transitionSlopeBound ^ 2 / δ :=
        integral_deriv_plateau1D_sq_le (h_eta_ab M) hδ₀
      have h2M1_eq : (((2 * M + 1) ^ 2 : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ 2 := by
        push_cast
        ring
      rw [h2M1_eq]
      have hb01 :
          (∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) +
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (deriv η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) ≤
          (ε / 2) * (2 * (M : ℝ) + 1) ^ 2 := by
        have hcomb :
            (∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) +
              (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (deriv η t) ^ 2) * ∫ t : ℝ, (ζ t) ^ 2) =
            (2 * ∫ t : ℝ, (deriv η t) ^ 2) * (∫ t : ℝ, (ζ t) ^ 2) * ∫ t : ℝ, (η t) ^ 2 := by ring
        rw [hcomb]
        have h1 :
            (2 * ∫ t : ℝ, (deriv η t) ^ 2) * (∫ t : ℝ, (ζ t) ^ 2) ≤
              (16 * transitionSlopeBound ^ 2 / δ) * (2 * R + 2 * H) := by
          have h2d : 2 * ∫ t : ℝ, (deriv η t) ^ 2 ≤ 16 * transitionSlopeBound ^ 2 / δ :=
            (mul_le_mul_of_nonneg_left hη_d_le zero_le_two).trans_eq (by ring)
          exact mul_le_mul h2d hζ_sq_le hζ_sq_nn (by positivity)
        have hM_real :
            (16 * transitionSlopeBound ^ 2 / δ) * (2 * R + 2 * H) / (ε / 2) ≤ (M : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hM)
        have hmul_M :
            (16 * transitionSlopeBound ^ 2 / δ) * (2 * R + 2 * H) ≤
              (ε / 2) * (2 * (M : ℝ) + 1) := by
          rw [div_le_iff₀ (half_pos hε)] at hM_real
          have hm1 : (16 * transitionSlopeBound ^ 2 / δ) * (2 * R + 2 * H) ≤
              (ε / 2) * (M : ℝ) := by linarith
          exact hm1.trans
            (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity))
        calc (2 * ∫ t : ℝ, (deriv η t) ^ 2) * (∫ t : ℝ, (ζ t) ^ 2) * ∫ t : ℝ, (η t) ^ 2
            ≤ ((ε / 2) * (2 * (M : ℝ) + 1)) * (2 * (M : ℝ) + 1) :=
              mul_le_mul (h1.trans hmul_M) hη_sq_le hη_sq_nn (by positivity)
          _ = (ε / 2) * (2 * (M : ℝ) + 1) ^ 2 := by ring
      have hb2 :
          (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv ζ t) ^ 2) ≤
            (ε / 2) * (2 * (M : ℝ) + 1) ^ 2 := by
        have hsq2 : (∫ t : ℝ, (η t) ^ 2) * (∫ t : ℝ, (η t) ^ 2) ≤ (2 * (M : ℝ) + 1) ^ 2 := by
          rw [sq]
          exact mul_le_mul hη_sq_le hη_sq_le hη_sq_nn (by positivity)
        calc (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv ζ t) ^ 2)
            = ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv ζ t) ^ 2 := by ring
          _ ≤ (2 * (M : ℝ) + 1) ^ 2 * (ε / 2) :=
              mul_le_mul hsq2 hζ_d_le hζ_d_nn (sq_nonneg _)
          _ = (ε / 2) * (2 * (M : ℝ) + 1) ^ 2 := by ring
      linarith
  · -- Case `d = 3`: `w(y) = η_M(y 0) * (η_M(y 1) * η_M(y 2))`
    let M₀ : ℕ := ⌈(24 * transitionSlopeBound ^ 2 / δ) / ε⌉₊
    refine ⟨M₀, fun M hM ↦ ?_⟩
    let η : ℝ → ℝ := plateau1D (-(M : ℝ)) ((M : ℝ) + 1) δ
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ η (y 0) * (η (y 1) * η (y 2))
    have hw_smooth : ContDiff ℝ ∞ w :=
      contDiff_prod3 (contDiff_plateau1D _ _ _) (contDiff_plateau1D _ _ _)
        (contDiff_plateau1D _ _ _)
    have hη_out (t : ℝ) (ht : (M : ℝ) + 1 < |t|) : η t = 0 :=
      plateau1D_eq_zero_of_notMem_Ioo hδ₀ fun hm ↦
        ht.not_ge (abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩)
    have hw_supp : HasCompactSupport w := hasCompactSupport_prod3 hη_out hη_out hη_out
    refine ⟨w, hw_smooth, hw_supp, fun y hy_in _ ↦ ?_, fun y ⟨k, _, hy_out⟩ ↦ ?_, ?_⟩
    · have hη0 : η (y 0) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ (hy_in 0 (by omega))
      have hη1 : η (y 1) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ (hy_in 1 (by omega))
      have hη2 : η (y 2) = 1 := plateau1D_eq_one_of_mem_Icc hδ₀ (hy_in 2 (by omega))
      simp [w, hη0, hη1, hη2]
    · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hk_cases with rfl | rfl | rfl
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
      · simp [w, η, plateau1D_eq_zero_of_notMem_Ioo hδ₀ hy_out]
    · have hη_diff : Differentiable ℝ η := (contDiff_plateau1D _ _ _).differentiable (by simp)
      rw [Fin.sum_univ_three]
      have h0_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 0 (1 : ℝ))) ^ 2) =
            fun y ↦ (deriv η (y 0)) ^ 2 * ((η (y 1)) ^ 2 * (η (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hη_diff y).1, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (deriv η t) ^ 2) (fun t ↦ (η t) ^ 2)
          (fun t ↦ (η t) ^ 2)
      have h1_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (deriv η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) =
            fun y ↦ (η (y 0)) ^ 2 * ((deriv η (y 1)) ^ 2 * (η (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hη_diff y).2.1, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (η t) ^ 2) (fun t ↦ (deriv η t) ^ 2)
          (fun t ↦ (η t) ^ 2)
      have h2_eq :
          (∫ y : EuclideanSpace ℝ (Fin 3),
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv η t) ^ 2) := by
        have hc :
            (fun y : EuclideanSpace ℝ (Fin 3) ↦
              (fderiv ℝ w y (EuclideanSpace.single 2 (1 : ℝ))) ^ 2) =
            fun y ↦ (η (y 0)) ^ 2 * ((η (y 1)) ^ 2 * (deriv η (y 2)) ^ 2) := by
          ext y
          rw [(fderiv_prod3_apply hη_diff hη_diff hη_diff y).2.2, mul_pow, mul_pow]
        rw [hc]
        exact integral_prod_fin_three (fun t ↦ (η t) ^ 2) (fun t ↦ (η t) ^ 2)
          (fun t ↦ (deriv η t) ^ 2)
      rw [h0_eq, h1_eq, h2_eq]
      have hη_sq_le : (∫ t : ℝ, (η t) ^ 2) ≤ 2 * (M : ℝ) + 1 := by
        refine (integral_plateau1D_sq_le (h_eta_le M) hδ₀).trans_eq ?_
        ring
      have hη_sq_nn : 0 ≤ ∫ t : ℝ, (η t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hη_d_nn : 0 ≤ ∫ t : ℝ, (deriv η t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hη_d_le : (∫ t : ℝ, (deriv η t) ^ 2) ≤ 8 * transitionSlopeBound ^ 2 / δ :=
        integral_deriv_plateau1D_sq_le (h_eta_ab M) hδ₀
      have h2M1_eq : (((2 * M + 1) ^ 3 : ℕ) : ℝ) = (2 * (M : ℝ) + 1) ^ 3 := by
        push_cast
        ring
      rw [h2M1_eq]
      have hcomb :
          (∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) +
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (deriv η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) +
            (∫ t : ℝ, (η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (deriv η t) ^ 2) =
          (3 * ∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2) := by ring
      rw [hcomb]
      have hsq2 : (∫ t : ℝ, (η t) ^ 2) * (∫ t : ℝ, (η t) ^ 2) ≤ (2 * (M : ℝ) + 1) ^ 2 := by
        rw [sq]
        exact mul_le_mul hη_sq_le hη_sq_le hη_sq_nn (by positivity)
      have h3d : 3 * ∫ t : ℝ, (deriv η t) ^ 2 ≤ 24 * transitionSlopeBound ^ 2 / δ :=
        (mul_le_mul_of_nonneg_left hη_d_le (by norm_num)).trans_eq (by ring)
      have hM_real : (24 * transitionSlopeBound ^ 2 / δ) / ε ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hM)
      have hmul_M : 24 * transitionSlopeBound ^ 2 / δ ≤ ε * (2 * (M : ℝ) + 1) := by
        rw [div_le_iff₀ hε] at hM_real
        have hm1 : 24 * transitionSlopeBound ^ 2 / δ ≤ ε * (M : ℝ) := by linarith
        exact hm1.trans
          (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) M]) hε.le)
      calc (3 * ∫ t : ℝ, (deriv η t) ^ 2) * ((∫ t : ℝ, (η t) ^ 2) * ∫ t : ℝ, (η t) ^ 2)
          ≤ (ε * (2 * (M : ℝ) + 1)) * (2 * (M : ℝ) + 1) ^ 2 :=
            mul_le_mul (h3d.trans hmul_M) hsq2 (mul_nonneg hη_sq_nn hη_sq_nn) (by positivity)
        _ = ε * (2 * (M : ℝ) + 1) ^ 3 := by ring

/-- **Smooth periodic capacity cutoff under invertible linear rectification**: for any $1 \le d \le
3$, invertible linear map $A : \mathbb{R}^3 \simeq_L \mathbb{R}^3$, margin $\delta \in (0, 1 / 4)$,
transverse bound $R \ge 1$, and $\varepsilon > 0$, for all sufficiently large $M \in \mathbb{N}$
there exists $v \in C_c^\infty(\mathbb{R}^3)$ equal to $1$ where $(A x)_k \in [-M + \delta, M + 1 -
\delta]$ ($k < d$) and $|(A x)_k| \le R$ ($k \ge d$), equal to $0$ wherever some $k < d$ has
$(A x)_k \notin (-M, M + 1)$, and with Dirichlet energy at most $\varepsilon (2M + 1)^d$. -/
theorem exists_pullback_capacity_cutoff {d : ℕ} (hd₁ : 0 < d) (hd₃ : d ≤ 3)
    (A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    {δ R : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 4) (hR : 1 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        (∀ x : EuclideanSpace ℝ (Fin 3),
          (∀ k : Fin 3, k.1 < d → A x k ∈ Icc (-(M : ℝ) + δ) ((M : ℝ) + 1 - δ)) →
          (∀ k : Fin 3, d ≤ k.1 → |A x k| ≤ R) →
          v x = 1) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3),
          (∃ k : Fin 3, k.1 < d ∧ A x k ∉ Ioo (-(M : ℝ)) ((M : ℝ) + 1)) →
          v x = 0) ∧
        (∑ k : Fin 3,
          ∫ x : EuclideanSpace ℝ (Fin 3),
            (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) ^ 2) ≤
          ε * (((2 * M + 1) ^ d : ℕ) : ℝ) := by
  let fA : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  have hdet_ne : LinearMap.det fA ≠ 0 := (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  let J_A : ℝ := |(LinearMap.det fA)⁻¹|
  let normA : ℝ := ‖(A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))‖
  let C_A : ℝ := 9 * normA ^ 2 * J_A + 1
  have hCA_pos : 0 < C_A := by
    dsimp [C_A, J_A]
    positivity
  obtain ⟨M₀, hM₀⟩ :=
    exists_rectified_capacity_cutoff hd₁ hd₃ hδ₀ hδ₁ hR (div_pos hε hCA_pos)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  obtain ⟨w, hw_smooth, hw_supp, hw_one, hw_zero, hw_en⟩ := hM₀ M hM
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ w (A x)
  have hv_smooth : ContDiff ℝ ∞ v := hw_smooth.comp A.contDiff
  have hv_supp : HasCompactSupport v := hw_supp.comp_homeomorph A.toHomeomorph
  refine ⟨v, hv_smooth, hv_supp, fun x hx_in hx_tr ↦ hw_one (A x) hx_in hx_tr,
    fun x hx_out ↦ hw_zero (A x) hx_out, ?_⟩
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hpt_bd (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
      (fderiv ℝ v x (e k)) ^ 2 ≤
        3 * normA ^ 2 * ∑ l : Fin 3, (fderiv ℝ w (A x) (e l)) ^ 2 := by
    have hfd_comp :
        fderiv ℝ v x =
          (fderiv ℝ w (A x)).comp
            (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      (((hw_smooth.differentiable (by simp)) (A x)).hasFDerivAt.comp x
        (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt).fderiv
    have hvec (u : EuclideanSpace ℝ (Fin 3)) : u = ∑ l : Fin 3, (u l) • e l := by
      ext m
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single m]
      · simp [e, PiLp.smul_apply, EuclideanSpace.single]
      · intro l _ hlm
        have hne : m ≠ l := hlm.symm
        simp [e, PiLp.smul_apply, EuclideanSpace.single, hne]
      · intro hm_not
        exact (hm_not (Finset.mem_univ m)).elim
    have happly :
        fderiv ℝ v x (e k) = ∑ l : Fin 3, (A (e k) l) * fderiv ℝ w (A x) (e l) := by
      rw [hfd_comp, ContinuousLinearMap.comp_apply]
      change fderiv ℝ w (A x) (A (e k)) = ∑ l : Fin 3, (A (e k) l) * fderiv ℝ w (A x) (e l)
      conv_lhs => rw [hvec (A (e k))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
    rw [happly]
    have hcs :
        (∑ l : Fin 3, (A (e k) l) * fderiv ℝ w (A x) (e l)) ^ 2 ≤
          3 * ∑ l : Fin 3, ((A (e k) l) * fderiv ℝ w (A x) (e l)) ^ 2 := by
      let c : Fin 3 → ℝ := fun l ↦ (A (e k) l) * fderiv ℝ w (A x) (e l)
      change (∑ l : Fin 3, c l) ^ 2 ≤ 3 * ∑ l : Fin 3, (c l) ^ 2
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [sq_nonneg (c 0 - c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 0)]
    refine hcs.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcoord_le : |A (e k) l| ≤ normA :=
      (PiLp.norm_apply_le (A (e k)) l).trans
        (((A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm (e k)).trans_eq
          (by simp [e, normA]))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcoord_le 2
  have hint_w (l : Fin 3) :
      Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦ (fderiv ℝ w y (e l)) ^ 2) :=
    (((hw_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow
      2).integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply_sq hw_supp (e l))
  have hint_v (k : Fin 3) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (fderiv ℝ v x (e k)) ^ 2) :=
    (((hv_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow
      2).integrable_of_hasCompactSupport (hasCompactSupport_fderiv_apply_sq hv_supp (e k))
  have hcomp_int :
      (∫ x : EuclideanSpace ℝ (Fin 3), ∑ l : Fin 3, (fderiv ℝ w (A x) (e l)) ^ 2) =
        J_A * ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 := by
    let G : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ∑ l : Fin 3, (fderiv ℝ w y (e l)) ^ 2
    have hcl (l : Fin 3) : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ (fderiv ℝ w y (e l)) ^ 2 :=
      (((hw_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
    have hG_cont : Continuous G := by
      have hG_eq : G = fun y ↦
          (fderiv ℝ w y (e 0)) ^ 2 + (fderiv ℝ w y (e 1)) ^ 2 + (fderiv ℝ w y (e 2)) ^ 2 := by
        ext y
        exact Fin.sum_univ_three _
      exact hG_eq ▸ (((hcl 0).add (hcl 1)).add (hcl 2))
    have hmap_eq : Measure.map (⇑A) (volume : Measure (EuclideanSpace ℝ (Fin 3))) =
        ENNReal.ofReal J_A • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne
    have h1 : (∫ x : EuclideanSpace ℝ (Fin 3), G (A x)) =
        ∫ y : EuclideanSpace ℝ (Fin 3), G y ∂(Measure.map (⇑A) volume) :=
      (integral_map A.continuous.aemeasurable (hmap_eq ▸ hG_cont.aestronglyMeasurable)).symm
    rw [h1, hmap_eq, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    exact congrArg (J_A * ·) (integral_finsetSum Finset.univ fun l _ ↦ hint_w l)
  have hG_A_int :
      Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
        3 * normA ^ 2 * ∑ l : Fin 3, (fderiv ℝ w (A x) (e l)) ^ 2) :=
    Integrable.const_mul (integrable_finsetSum Finset.univ fun l _ ↦
      ((((hw_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).comp
        A.continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_fderiv_apply_sq hw_supp (e l)).comp_homeomorph A.toHomeomorph)) _
  have hk_int_bd (k : Fin 3) :
      (∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (e k)) ^ 2) ≤
        3 * normA ^ 2 * J_A *
          ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 := by
    calc (∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (e k)) ^ 2)
        ≤ ∫ x : EuclideanSpace ℝ (Fin 3),
            3 * normA ^ 2 * ∑ l : Fin 3, (fderiv ℝ w (A x) (e l)) ^ 2 :=
          integral_mono (hint_v k) hG_A_int (hpt_bd k)
      _ = 3 * normA ^ 2 *
            ∫ x : EuclideanSpace ℝ (Fin 3), ∑ l : Fin 3, (fderiv ℝ w (A x) (e l)) ^ 2 :=
          integral_const_mul _ _
      _ = 3 * normA ^ 2 * J_A *
            ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 := by
          rw [hcomp_int]
          ring
  have hsum_w_nn :
      0 ≤ ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  calc (∑ k : Fin 3, ∫ x : EuclideanSpace ℝ (Fin 3), (fderiv ℝ v x (e k)) ^ 2)
      ≤ ∑ _k : Fin 3,
          (3 * normA ^ 2 * J_A *
            ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hk_int_bd k
    _ = (9 * normA ^ 2 * J_A) *
          ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ C_A * ∑ l : Fin 3, ∫ y : EuclideanSpace ℝ (Fin 3), (fderiv ℝ w y (e l)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ hsum_w_nn
        dsimp [C_A]
        linarith
    _ ≤ C_A * ((ε / C_A) * (((2 * M + 1) ^ d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hw_en hCA_pos.le
    _ = ε * (((2 * M + 1) ^ d : ℕ) : ℝ) := by
        field_simp [hCA_pos.ne']

end LayerPotential

end
