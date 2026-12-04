module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripTrace

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Helmholtz–Leray Orthogonality on the Infinite Channel Strip

This module proves Helmholtz–Leray orthogonality `∑ i, ⟪∂_i q, φ_i⟫ = 0` for homogeneous
pressures `q ∈ StripDotH1Quotient` and solenoidal velocities `φ ∈ StripH1Solenoidal`, via smooth
horizontal cutoffs and slicewise Poincaré–Wirtinger estimates combined with zero horizontal flux.

## Main declarations

* `sum_inner_gradCoordL_solenoidal`: Helmholtz–Leray orthogonality on `S`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace LineDeriv NNReal Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private lemma lp_norm_sq_eq_integral' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
    Nat.cast_ofNat, show (2 : ℝ)⁻¹ * 2 = 1 from by norm_num, Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.aestronglyMeasurable f).norm.pow 2)]
  congr 1
  refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [ENNReal.rpow_two, ← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma wkp_gradient_coords_ae' {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : Wkp volume Ω 2 1) :
    ((fun p ↦ (Wkp.iteratedGradient 0 u p) 0) =ᵐ[volume.restrict (Ω : Set _)] partXL 0 u) ∧
      ((fun p ↦ (Wkp.iteratedGradient 0 u p) 1) =ᵐ[volume.restrict (Ω : Set _)] partYL 0 u) := by
  have hcoord (i : Fin 2) (v : EuclideanSpace ℝ (Fin 2))
      (hvi : ∀ w : EuclideanSpace ℝ (Fin 2), ⟪w, v⟫_ℝ = w i) :
      (fun p ↦ (Wkp.iteratedGradient 0 u p) i) =ᵐ[volume.restrict (Ω : Set _)]
        wkpLineDerivL v 0 u := by
    have h1 : HasWeakLineDerivOn volume Ω (Wkp.value 1 u)
        (fun p ↦ (Wkp.iteratedGradient 0 u p) i) v := by
      have hfd := (Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v
      refine hfd.congr_ae_deriv (.of_forall fun p ↦ ?_)
      simp only [innerSL_apply_apply]
      exact hvi _
    have h2 := hasWeakLineDerivOn_wkpLineDerivL v 0 u
    rw [Wkp.value_zero] at h2
    exact h1.ae_eq h2
  refine ⟨?_, ?_⟩
  · rw [partXL_def]
    exact hcoord 0 eX fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]
  · rw [partYL_def]
    exact hcoord 1 eY fun w ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, conj_trivial]

private lemma deriv_smoothTransition_zero_outside {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases le_or_gt t 0 with hle | hgt
  · have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
        (fun s hs ↦ Real.smoothTransition.zero_of_nonpos (hs.trans hle))
        (Real.smoothTransition.zero_of_nonpos hle))
  · have hge : 1 ≤ t := by by_contra hlt; exact ht ⟨hgt, lt_of_not_ge hlt⟩
    have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
        (fun s hs ↦ Real.smoothTransition.one_of_one_le (hge.trans hs))
        (Real.smoothTransition.one_of_one_le hge))

private lemma exists_bound_deriv_smoothTransition' :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hMt : |deriv Real.smoothTransition t| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM t ht
    exact hMt.trans (le_max_left _ _)
  · rw [deriv_smoothTransition_zero_outside fun h ↦ ht ⟨h.1.le, h.2.le⟩, abs_zero]
    exact le_max_right _ _

private lemma abs_deriv_cutoffXFn_le (R : ℝ) {M : ℝ}
    (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) (x : ℝ) :
    |deriv (cutoffXFn R) x| ≤ 2 * M := by
  let g₁ : ℝ → ℝ := fun t ↦ Real.smoothTransition (R + 1 - t)
  let g₂ : ℝ → ℝ := fun t ↦ Real.smoothTransition (R + 1 + t)
  have hd1 : HasDerivAt g₁ (-deriv Real.smoothTransition (R + 1 - x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ R + 1 - t) (-1) x := by
      have h := ((hasDerivAt_id x).neg).add_const (R + 1)
      have hfun : (fun t : ℝ ↦ R + 1 - t) = fun t : ℝ ↦ -t + (R + 1) := funext fun t ↦ by ring
      rw [hfun]; exact h
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((Real.smoothTransition.contDiff (n :=
        1)).differentiable one_ne_zero _).hasDerivAt.comp x hlin
  have hd2 : HasDerivAt g₂ (deriv Real.smoothTransition (R + 1 + x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ R + 1 + t) 1 x := by
      have h := (hasDerivAt_id x).add_const (R + 1)
      have hfun : (fun t : ℝ ↦ R + 1 + t) = fun t : ℝ ↦ t + (R + 1) := funext fun t ↦ by ring
      rw [hfun]; exact h
    simpa only [Function.comp_def, mul_one] using
      ((Real.smoothTransition.contDiff (n :=
        1)).differentiable one_ne_zero _).hasDerivAt.comp x hlin
  have hprod : deriv (cutoffXFn R) x =
      (-deriv Real.smoothTransition (R + 1 - x)) * g₂ x +
        g₁ x * deriv Real.smoothTransition (R + 1 + x) := by
    have hfn : cutoffXFn R = g₁ * g₂ := funext fun t ↦ by rw [cutoffXFn_def]; rfl
    rw [hfn]; exact (hd1.mul hd2).deriv
  rw [hprod]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg1 : |g₁ x| ≤ 1 := abs_le.2
    ⟨by linarith [Real.smoothTransition.nonneg (R + 1 - x)], Real.smoothTransition.le_one _⟩
  have hg2 : |g₂ x| ≤ 1 := abs_le.2
    ⟨by linarith [Real.smoothTransition.nonneg (R + 1 + x)], Real.smoothTransition.le_one _⟩
  have ht1 : |(-deriv Real.smoothTransition (R + 1 - x)) * g₂ x| ≤ M := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul (hM _) hg2 (abs_nonneg _) hM0).trans_eq (mul_one M)
  have ht2 : |g₁ x * deriv Real.smoothTransition (R + 1 + x)| ≤ M := by
    rw [abs_mul]
    exact (mul_le_mul hg1 (hM _) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Section 3: Helmholtz–Leray Orthogonality for Homogeneous Pressures -/

section HelmholtzLerayOrthogonality

private lemma poincare_wirtinger_unit_slice :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (u : Wkp volume (channelSlice a (a + 1)) 2 1),
      (∫ p in (channelSlice a (a + 1) : Set _),
          (Wkp.value 1 u p - ⨍ q in (channelSlice a (a + 1) : Set _), Wkp.value 1 u q) ^ 2) ≤
        C ^ 2 * ∫ p in (channelSlice a (a + 1) : Set _), ‖W1p.gradient u p‖ ^ 2 := by
  have hconv : Convex ℝ (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx y hy a b ha hb hab
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlt : ∀ {c₀ s t : ℝ}, c₀ < s → c₀ < t → c₀ < a * s + b * t := fun {c₀ s t} hs ht ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1 := mul_lt_mul_of_pos_left hs ha'
        have h2 := mul_le_mul_of_nonneg_left ht.le hb
        have h3 : c₀ = a * c₀ + b * c₀ := by rw [← add_mul, hab, one_mul]
        linarith
    have hgt : ∀ {c₀ s t : ℝ}, s < c₀ → t < c₀ → a * s + b * t < c₀ := fun {c₀ s t} hs ht ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · have h1 := mul_lt_mul_of_pos_left hs ha'
        have h2 := mul_le_mul_of_nonneg_left ht.le hb
        have h3 : c₀ = a * c₀ + b * c₀ := by rw [← add_mul, hab, one_mul]
        linarith
    exact ⟨hlt hx.1 hy.1, hgt hx.2.1 hy.2.1, hlt hx.2.2.1 hy.2.2.1, hgt hx.2.2.2 hy.2.2.2⟩
  have hbdd : Bornology.IsBounded (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    nlinarith [norm_nonneg x]
  have hvol_pos : (0 : ℝ≥0∞) < volume (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    (channelSlice 0 1).isOpen.measure_pos volume ⟨pt2D (1 / 2) 0, by
      rw [SetLike.mem_coe, mem_channelSlice_iff]; norm_num [pt2D_zero, pt2D_one]⟩
  set C0 : ℝ :=
    volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) *
      diam (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) ^
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) /
      volume.real (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))
  refine ⟨max C0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun a u ↦ ?_⟩
  have htr : (channelSlice (0 : ℝ) 1 : Set _) =
      (· + horizShift a) ⁻¹' (channelSlice a (a + 1) : Set _) := by
    simpa only [zero_add, add_comm (1 : ℝ) a] using preimage_add_horizShift_channelSlice a 0 1
  let v : Wkp volume (channelSlice 0 1) 2 1 := wkpTranslateLIE htr 1 u
  have hv_val : (Wkp.value 1 v : _ → ℝ) =ᵐ[volume.restrict (channelSlice 0 1 : Set _)]
      fun p ↦ Wkp.value 1 u (p + horizShift a) := value_wkpTranslateLIE_ae htr 1 u
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (horizShift a))
      (volume.restrict (channelSlice 0 1 : Set _))
      (volume.restrict (channelSlice a (a + 1) : Set _)) := by
    have hcoe : (MeasurableEquiv.addRight (horizShift a) : _ → _) = (· + horizShift a) := by
      ext x; rfl
    rw [hcoe]
    simpa only [htr.symm] using
      (measurePreserving_add_right volume (horizShift a)).restrict_preimage
        (measurableSet_channelSlice a (a + 1))
  have hvol_eq : volume (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2))) =
      volume (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    calc volume (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))
        = (volume.restrict (channelSlice a (a + 1) : Set _)) univ :=
            (Measure.restrict_apply_univ _).symm
      _ = (Measure.map (MeasurableEquiv.addRight (horizShift a))
            (volume.restrict (channelSlice 0 1 : Set _))) univ := by rw [hmp.map_eq]
      _ = (volume.restrict (channelSlice 0 1 : Set _)) univ := by
            rw [Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.univ, preimage_univ]
      _ = volume (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
            MeasureTheory.Measure.restrict_apply_univ _
  have havg_eq : (⨍ q in (channelSlice a (a + 1) : Set _), Wkp.value 1 u q) =
      (⨍ q in (channelSlice 0 1 : Set _), Wkp.value 1 v q) := by
    rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def, hvol_eq]
    congr 1
    rw [← hmp.integral_comp' (g := fun q ↦ Wkp.value 1 u q)]
    exact integral_congr_ae hv_val.symm
  have hL_eq : (∫ p in (channelSlice a (a + 1) : Set _),
        (Wkp.value 1 u p - ⨍ q in (channelSlice a (a + 1) : Set _), Wkp.value 1 u q) ^ 2) =
      ∫ p in (channelSlice 0 1 : Set _),
        (Wkp.value 1 v p - ⨍ q in (channelSlice 0 1 : Set _), Wkp.value 1 v q) ^ 2 := by
    rw [havg_eq, ← hmp.integral_comp' (g := fun p ↦ (Wkp.value 1 u p - _) ^ 2)]
    exact integral_congr_ae (hv_val.symm.mono fun p hp ↦ by
      change (Wkp.value 1 u (p + horizShift a) - _) ^ 2 = _
      dsimp only at hp; rw [hp])
  have hR_eq : ∫ p in (channelSlice a (a + 1) : Set _), ‖W1p.gradient u p‖ ^ 2 =
      ∫ p in (channelSlice 0 1 : Set _), ‖W1p.gradient v p‖ ^ 2 := by
    have hv_grad : (W1p.gradient v : _ → _) =ᵐ[volume.restrict (channelSlice 0 1 : Set _)]
        fun p ↦ W1p.gradient u (p + horizShift a) := by
      simpa only [Wkp.iteratedGradient_zero] using iteratedGradient_wkpTranslateLIE_ae htr 0 u
    rw [← hmp.integral_comp' (g := fun p ↦ ‖W1p.gradient u p‖ ^ 2)]
    exact integral_congr_ae (hv_grad.symm.mono fun p hp ↦ by
      change ‖W1p.gradient u (p + horizShift a)‖ ^ 2 = _
      dsimp only at hp; rw [hp])
  rw [hL_eq, hR_eq]
  have hPW := W1p.eLpNorm_value_sub_setAverage_le_of_convex (p := 2) (by norm_num) hconv hbdd
    (measurableSet_channelSlice 0 1).nullMeasurableSet Subset.rfl hvol_pos.ne' v
  have hmem_sub : MemLp
      (fun p ↦ W1p.value v p - ⨍ q in (channelSlice (0 : ℝ) 1 : Set _), W1p.value v q) 2
      (volume.restrict (channelSlice (0 : ℝ) 1 : Set _)) := by
    have : IsFiniteMeasure
        (volume.restrict (channelSlice (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 2)))) := by
      refine ⟨?_⟩
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top
    exact (Lp.memLp (W1p.value v)).sub (memLp_const _)
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hnorm_le : ‖hmem_sub.toLp _‖ ≤ max C0 1 * ‖W1p.gradient v‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmem_sub.coeFn_toLp]
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (eNorm_ne_top)) hPW
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0_nn, toReal_eNorm] at htoReal
    exact htoReal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsq_le : ‖hmem_sub.toLp _‖ ^ 2 ≤ (max C0 1 * ‖W1p.gradient v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [lp_norm_sq_eq_integral', mul_pow, lp_norm_sq_eq_integral'] at hsq_le
  refine (le_of_eq ?_).trans hsq_le
  refine integral_congr_ae ?_
  filter_upwards [hmem_sub.coeFn_toLp] with p hp
  rw [hp, Wkp.value_one, Real.norm_eq_abs, sq_abs]

private lemma isFiniteMeasure_channelSlice (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hbdd : Bornology.IsBounded (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max |a| |b| + 2, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
    have hx0 : |x 0| ≤ max |a| |b| := abs_le.2
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
       by linarith [le_abs_self b, le_max_right |a| |b|]⟩
    have hx1 : |x 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    have hx0sq : x 0 ^ 2 ≤ (max |a| |b|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx0 2
    have hx1sq : x 1 ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hx1 2).trans_eq (one_pow 2)
    have hsq : ‖x‖ ^ 2 ≤ (max |a| |b| + 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [le_max_left |a| |b|, abs_nonneg a]
    nlinarith [norm_nonneg x, le_max_left |a| |b|, abs_nonneg a]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt hbdd.isCompact_closure.measure_lt_top

private lemma weakDivL_horizCutoff_solenoidal (φ : StripH1Solenoidal) {c d : ℝ}
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    (weakDivL (fun i : Fin 2 ↦
        horizCutoffSliceL 1 ζ hζ (Wkp.restrictL (channelSlice_le_channelStrip c d) 1 (φ.1 i))) :
        EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice c d : Set _)]
      fun p ↦ deriv ζ (p 0) * Wkp.value 1 (φ.1 0) p := by
  have hsub_cd := channelSlice_le_channelStrip c d
  let φ_cd (i : Fin 2) := Wkp.restrictL hsub_cd 1 (φ.1 i)
  let w (i : Fin 2) := horizCutoffSliceL 1 ζ hζ (φ_cd i)
  have h0 := (partX_partY_mul_sep hζ (contDiff_const (c := (1 : ℝ)))
    ((value_horizCutoffSliceL_ae 1 ζ hζ (φ_cd 0)).mono fun p hp ↦ by
      simpa only [mul_one] using hp)).1
  have h1 := (partX_partY_mul_sep hζ (contDiff_const (c := (1 : ℝ)))
    ((value_horizCutoffSliceL_ae 1 ζ hζ (φ_cd 1)).mono fun p hp ↦ by
      simpa only [mul_one] using hp)).2
  have hdiv_cd : weakDivL φ_cd = 0 := by
    rw [← restrictL_weakDivL hsub_cd φ.1, (mem_stripH1Solenoidal_iff.1 φ.2).2, map_zero]
  have hdiv_cd_ae : (weakDivL φ_cd : _ → ℝ) =ᵐ[volume.restrict (channelSlice c d : Set _)] 0 := by
    rw [hdiv_cd]; exact Lp.coeFn_zero _ _ _
  rw [weakDivL_def] at hdiv_cd_ae ⊢
  filter_upwards [Lp.coeFn_add (partXL 0 (w 0)) (partYL 0 (w 1)),
    Lp.coeFn_add (partXL 0 (φ_cd 0)) (partYL 0 (φ_cd 1)),
    h0, h1, hdiv_cd_ae, Wkp.value_restrictL_ae hsub_cd 1 (φ.1 0)] with p haw hap hpx hpy hd0 hv0
  rw [haw, Pi.add_apply, hpx, hpy, hv0]
  have hsum0 : partXL 0 (φ_cd 0) p + partYL 0 (φ_cd 1) p = 0 := by
    have h0' : (partXL 0 (φ_cd 0) + partYL 0 (φ_cd 1)) p = 0 := hd0
    rwa [hap, Pi.add_apply] at h0'
  simp only [deriv_const', mul_zero, zero_mul, add_zero, mul_one]
  linear_combination ζ (p 0) * hsum0

private lemma integral_deriv_horiz_solenoidal_eq_zero (φ : StripH1Solenoidal)
    {a b : ℝ} (hab : a ≤ b) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hleft : ∀ x ≤ a, ζ x = ζ a) (hright : ∀ x ≥ b, ζ x = ζ b) :
    ∫ p in (channelSlice a b : Set _), deriv ζ (p 0) * Wkp.value 1 (φ.1 0) p = 0 := by
  let c := a - 1; let d := b + 1
  have hsub_cd : channelSlice c d ≤ channelStrip := channelSlice_le_channelStrip c d
  have hsub_mid : channelSlice (a - 1 / 2) (b + 1 / 2) ≤ channelSlice c d :=
    channelSlice_mono (by linarith) (by linarith)
  let φ_cd (i : Fin 2) : Wkp volume (channelSlice c d) 2 1 :=
    Wkp.restrictL hsub_cd 1 (φ.1 i)
  let w (i : Fin 2) : Wkp volume (channelSlice c d) 2 1 :=
    horizCutoffSliceL 1 ζ hζ (φ_cd i)
  have hw1_trace : HasZeroWallTraceSlice c d (w 1) := by
    have hφ1_trace : HasZeroWallTraceSlice c d (φ_cd 1) :=
      hasZeroWallTraceSlice_of_mem_wkp0Strip ((mem_stripH1Solenoidal_iff.1 φ.2).1 1) c d
    refine (hasZeroWallTraceSlice_def c d (w 1)).2 fun α hα hα_supp hα_sub ↦ ?_
    have hmul_mem := (hasZeroWallTraceSlice_def c d (φ_cd 1)).1 hφ1_trace
      (fun x ↦ α x * ζ x) (hα.mul hζ) hα_supp.mul_right
      ((tsupport_mul_subset_left (f := α) (g := ζ)).trans hα_sub)
    have heq : horizCutoffSliceL 1 α hα (w 1) =
        horizCutoffSliceL 1 (fun x ↦ α x * ζ x) (hα.mul hζ) (φ_cd 1) := by
      apply Wkp.ext 1; apply Lp.ext
      filter_upwards [value_horizCutoffSliceL_ae 1 α hα (w 1),
        value_horizCutoffSliceL_ae 1 ζ hζ (φ_cd 1),
        value_horizCutoffSliceL_ae 1 (fun x ↦ α x * ζ x) (hα.mul hζ) (φ_cd 1)]
        with p h1 h2 h3
      rw [h1, h2, h3]; ring
    rwa [heq]
  have hflux := crossSectionFluxSliceL_sub (c := c) (d := d) (a := a - 1 / 2) (b := b + 1 / 2)
    (by linarith) (by linarith) (by linarith) w hw1_trace
  have hflux_right :
      crossSectionFluxSliceL (b + 1 / 2)
        (Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 1 (w 0)) = 0 := by
    have hsub1 : channelSlice ((b + 1 / 2) - 1 / 2) ((b + 1 / 2) + 1 / 2) ≤ channelSlice c d :=
      channelSlice_mono (by linarith) (by linarith)
    have hsub2 := channelSlice_le_channelStrip ((b + 1 / 2) - 1 / 2) ((b + 1 / 2) + 1 / 2)
    have hres_eq : Wkp.restrictL hsub1 1 (w 0) = ζ b • Wkp.restrictL hsub2 1 (φ.1 0) := by
      apply Wkp.ext 1; apply Lp.ext
      have hsmul : (Wkp.value 1 (ζ b • Wkp.restrictL hsub2 1 (φ.1 0)) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice ((b + 1 / 2) - 1 / 2) ((b + 1 / 2) + 1 / 2) : Set _)]
          fun p ↦ ζ b * Wkp.value 1 (Wkp.restrictL hsub2 1 (φ.1 0)) p := by
        rw [← Wkp.valueL_apply 1, map_smul]
        filter_upwards [Lp.coeFn_smul (ζ b) (Wkp.valueL 1 (Wkp.restrictL hsub2 1 (φ.1 0)))]
          with p hp
        rw [hp, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply]
      filter_upwards [Wkp.value_restrictL_ae hsub1 1 (w 0),
        ae_restrict_of_ae_restrict_of_subset hsub1 (value_horizCutoffSliceL_ae 1 ζ hζ (φ_cd 0)),
        ae_restrict_of_ae_restrict_of_subset hsub1 (Wkp.value_restrictL_ae hsub_cd 1 (φ.1 0)),
        hsmul, Wkp.value_restrictL_ae hsub2 1 (φ.1 0),
        ae_restrict_mem (measurableSet_channelSlice _ _)] with p h1 h2 h3 h4 h5 hp
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
      rw [h1, h2, h3, h4, h5, hright (p 0) (by linarith [hp.1])]
    rw [hres_eq, map_smul, ← ContinuousLinearMap.comp_apply,
      ← crossSectionFluxStripL_def (b + 1 / 2),
      crossSectionFluxStripL_eq_zero_of_solenoidal φ (b + 1 / 2), smul_zero]
  have hflux_left :
      crossSectionFluxSliceL (a - 1 / 2)
        (Wkp.restrictL (channelSlice_mono (by linarith) (by linarith)) 1 (w 0)) = 0 := by
    have hsub1 : channelSlice ((a - 1 / 2) - 1 / 2) ((a - 1 / 2) + 1 / 2) ≤ channelSlice c d :=
      channelSlice_mono (by linarith) (by linarith)
    have hsub2 := channelSlice_le_channelStrip ((a - 1 / 2) - 1 / 2) ((a - 1 / 2) + 1 / 2)
    have hres_eq : Wkp.restrictL hsub1 1 (w 0) = ζ a • Wkp.restrictL hsub2 1 (φ.1 0) := by
      apply Wkp.ext 1; apply Lp.ext
      have hsmul : (Wkp.value 1 (ζ a • Wkp.restrictL hsub2 1 (φ.1 0)) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice ((a - 1 / 2) - 1 / 2) ((a - 1 / 2) + 1 / 2) : Set _)]
          fun p ↦ ζ a * Wkp.value 1 (Wkp.restrictL hsub2 1 (φ.1 0)) p := by
        rw [← Wkp.valueL_apply 1, map_smul]
        filter_upwards [Lp.coeFn_smul (ζ a) (Wkp.valueL 1 (Wkp.restrictL hsub2 1 (φ.1 0)))]
          with p hp
        rw [hp, Pi.smul_apply, smul_eq_mul, Wkp.valueL_apply]
      filter_upwards [Wkp.value_restrictL_ae hsub1 1 (w 0),
        ae_restrict_of_ae_restrict_of_subset hsub1 (value_horizCutoffSliceL_ae 1 ζ hζ (φ_cd 0)),
        ae_restrict_of_ae_restrict_of_subset hsub1 (Wkp.value_restrictL_ae hsub_cd 1 (φ.1 0)),
        hsmul, Wkp.value_restrictL_ae hsub2 1 (φ.1 0),
        ae_restrict_mem (measurableSet_channelSlice _ _)] with p h1 h2 h3 h4 h5 hp
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
      rw [h1, h2, h3, h4, h5, hleft (p 0) (by linarith [hp.2.1])]
    rw [hres_eq, map_smul, ← ContinuousLinearMap.comp_apply,
      ← crossSectionFluxStripL_def (a - 1 / 2),
      crossSectionFluxStripL_eq_zero_of_solenoidal φ (a - 1 / 2), smul_zero]
  rw [hflux_right, hflux_left, sub_self] at hflux
  have hdiv_w := weakDivL_horizCutoff_solenoidal φ (c := c) (d := d) hζ
  have hzero_out : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ (channelSlice (a - 1 / 2) (b + 1 / 2) : Set _) →
      p ∉ (channelSlice a b : Set _) → deriv ζ (p 0) = 0 := by
    intro p hp hnot
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hp hnot
    have hnot_x : ¬ (a < p 0 ∧ p 0 < b) := fun hx ↦ hnot ⟨hx.1, hx.2, hp.2.2.1, hp.2.2.2⟩
    rcases le_or_gt (p 0) a with hle | hgt
    · exact (uniqueDiffWithinAt_Iic (p 0)).eq_deriv _
        (hζ.differentiable (by simp) (p 0)).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const (p 0) (Iic (p 0)) (ζ a)).congr
          (fun s hs ↦ hleft s (hs.trans hle)) (hleft (p 0) hle))
    · have hge : b ≤ p 0 := not_lt.1 fun hlt ↦ hnot_x ⟨hgt, hlt⟩
      exact (uniqueDiffWithinAt_Ici (p 0)).eq_deriv _
        (hζ.differentiable (by simp) (p 0)).hasDerivAt.hasDerivWithinAt
        ((hasDerivWithinAt_const (p 0) (Ici (p 0)) (ζ b)).congr
          (fun s hs ↦ hright s (hge.trans hs)) (hright (p 0) hge))
  have hint_eq : ∫ p in (channelSlice (a - 1 / 2) (b + 1 / 2) : Set _), weakDivL w p =
      ∫ p in (channelSlice a b : Set _), deriv ζ (p 0) * Wkp.value 1 (φ.1 0) p := by
    have h1 : ∫ p in (channelSlice (a - 1 / 2) (b + 1 / 2) : Set _), weakDivL w p =
        ∫ p in (channelSlice (a - 1 / 2) (b + 1 / 2) : Set _),
          deriv ζ (p 0) * Wkp.value 1 (φ.1 0) p :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub_mid hdiv_w)
    rw [h1, ← Measure.restrict_restrict_of_subset
        (channelSlice_mono (a₁ := a) (b₁ := b) (a₂ := a - 1 / 2) (b₂ := b + 1 / 2)
          (by linarith) (by linarith)),
      ← MeasureTheory.integral_indicator (measurableSet_channelSlice a b)]
    refine setIntegral_congr_fun (measurableSet_channelSlice (a - 1 / 2) (b + 1 / 2)) fun p hp ↦ ?_
    by_cases hmem : p ∈ (channelSlice a b : Set _)
    · simp [hmem]
    · simp [hmem, hzero_out p hp hmem]
  linarith

private lemma integral_wkpLineDerivL_mul_eq_neg {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (qR : Wkp volume Ω 2 1) (v : EuclideanSpace ℝ (Fin 2))
    (w : Wkp volume Ω 2 1) (hw0 : w ∈ wkp0Submodule volume Ω 2 1) :
    ∫ p in (Ω : Set _), (wkpLineDerivL v 0 qR p) * (Wkp.value 1 w p) =
      -∫ p in (Ω : Set _), (Wkp.value 1 qR p) * (wkpLineDerivL v 0 w p) := by
  have hcL : Continuous fun u : Wkp volume Ω 2 1 ↦
      ⟪wkpLineDerivL v 0 qR, Wkp.valueL 1 u⟫_ℝ :=
    (innerSL ℝ (wkpLineDerivL v 0 qR)).continuous.comp (Wkp.valueL 1).continuous
  have hcR : Continuous fun u : Wkp volume Ω 2 1 ↦
      -⟪Wkp.value 1 qR, wkpLineDerivL v 0 u⟫_ℝ :=
    ((innerSL ℝ (Wkp.value 1 qR)).continuous.comp (wkpLineDerivL v 0).continuous).neg
  have hinner_eq : ⟪wkpLineDerivL v 0 qR, Wkp.valueL 1 w⟫_ℝ =
      -⟪Wkp.value 1 qR, wkpLineDerivL v 0 w⟫_ℝ := by
    refine wkp0Submodule_subset_of_isClosed 1 (isClosed_eq hcL hcR) (fun ψ ↦ ?_) hw0
    rw [mem_ofPred_eq]
    rw [Wkp.valueL_apply]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hwl := hasWeakLineDerivOn_wkpLineDerivL v 0 qR
    rw [Wkp.value_zero] at hwl
    have hψ := hwl.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hψ_eq1 : ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p v • Wkp.value 1 qR p =
        ∫ p, lineDeriv ℝ (ψ : _ → ℝ) p v • Wkp.value 1 qR p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have h0 : (∂_{v} ψ : 𝓓(Ω, ℝ)) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hp ((∂_{v} ψ).tsupport_subset h)
        rw [← TestFunction.lineDerivOp_apply, h0, zero_smul]
    have hψ_eq2 : ∫ p in (Ω : Set _), (ψ : _ → ℝ) p • wkpLineDerivL v 0 qR p =
        ∫ p, (ψ : _ → ℝ) p • wkpLineDerivL v 0 qR p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        have h0 : (ψ : _ → ℝ) p = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hp (ψ.tsupport_subset h)
        rw [h0, zero_smul]
    have hv_ae : (Wkp.value 1 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] (ψ : _ → ℝ) := by
      rw [Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ]
      exact testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ
    have hd_ae : (wkpLineDerivL v 0 (Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ) : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] fun p ↦ lineDeriv ℝ (ψ : _ → ℝ) p v := by
      rw [wkpLineDerivL_ofTestFunctionₗ]
      have h0 := Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 0
        (TestFunction.lineDerivCLM ℝ v ψ)
      rw [Wkp.value_zero] at h0
      rw [h0]
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
        (TestFunction.lineDerivCLM ℝ v ψ)] with p hp
      simpa only [TestFunction.coe_lineDerivCLM] using hp
    have hL : ∫ p in (Ω : Set _),
          Wkp.value 1 (Wkp.ofTestFunctionₗ 1 ψ) p * wkpLineDerivL v 0 qR p =
        ∫ p in (Ω : Set _), ψ p * wkpLineDerivL v 0 qR p :=
      integral_congr_ae (hv_ae.mono fun p hp ↦ by dsimp only; rw [hp])
    have hR : ∫ p in (Ω : Set _),
          wkpLineDerivL v 0 (Wkp.ofTestFunctionₗ 1 ψ) p * Wkp.value 1 qR p =
        ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p v * Wkp.value 1 qR p :=
      integral_congr_ae (hd_ae.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [hL, hR]
    have hmul : ∫ p in (Ω : Set _), lineDeriv ℝ (ψ : _ → ℝ) p v * Wkp.value 1 qR p =
        -∫ p in (Ω : Set _), ψ p * wkpLineDerivL v 0 qR p := by
      simpa only [smul_eq_mul] using hψ_eq1.trans (hψ.trans (congrArg Neg.neg hψ_eq2.symm))
    linarith
  rw [Wkp.valueL_apply] at hinner_eq
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at hinner_eq
  have h1 : (∫ p in (Ω : Set _), Wkp.value 1 w p * wkpLineDerivL v 0 qR p) =
      ∫ p in (Ω : Set _), wkpLineDerivL v 0 qR p * Wkp.value 1 w p :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have h2 : (∫ p in (Ω : Set _), wkpLineDerivL v 0 w p * Wkp.value 1 qR p) =
      ∫ p in (Ω : Set _), Wkp.value 1 qR p * wkpLineDerivL v 0 w p :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  linarith

private lemma integral_cutoffXFn_eq_setIntegral_slice (n : ℕ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p, cutoffXFn (n + 1 : ℝ) (p 0) * g p ∂μStrip =
      ∫ p in (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _),
        cutoffXFn (n + 1 : ℝ) (p 0) * g p := by
  have hsubR := channelSlice_le_channelStrip (-(n + 3 : ℝ)) (n + 3 : ℝ)
  rw [← Measure.restrict_restrict_of_subset hsubR,
    ← MeasureTheory.integral_indicator (measurableSet_channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ))]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_channelStrip] with p hp
  by_cases hmem : p ∈ (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _)
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem]
    rw [SetLike.mem_coe, mem_channelStrip_iff] at hp
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hmem
    have hnot_x : ¬ (-(n + 3 : ℝ) < p 0 ∧ p 0 < (n + 3 : ℝ)) :=
      fun hx ↦ hmem ⟨hx.1, hx.2, hp.1, hp.2⟩
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have habs : (n + 1 : ℝ) + 1 ≤ |p 0| := by
      rcases le_or_gt (p 0) (-(n + 3 : ℝ)) with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · have h2 : (n + 3 : ℝ) ≤ p 0 := not_lt.1 fun hlt ↦ hnot_x ⟨h1, hlt⟩
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [cutoffXFn_eq_zero habs, zero_mul]

private lemma sliceWkp_part_ae_gradCoordL
    (q_rep : dotH1Submodule isOpenExhaustion_channelBox)
    (hq_loc : IsInLocalWkp 1 q_rep.1) (a b : ℝ) :
    ((partXL 0 (sliceWkp hq_loc a b) : _ → ℝ) =ᵐ[volume.restrict (channelSlice a b : Set _)]
      DotH1Quotient.gradCoordL 0
        (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
          isOpenExhaustion_channelBox q_rep)) ∧
    ((partYL 0 (sliceWkp hq_loc a b) : _ → ℝ) =ᵐ[volume.restrict (channelSlice a b : Set _)]
      DotH1Quotient.gradCoordL 1
        (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
          isOpenExhaustion_channelBox q_rep)) := by
  have hsub := channelSlice_le_channelStrip a b
  have hgrad_ae :
      (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
        (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
          isOpenExhaustion_channelBox q_rep) : _ → _) =ᵐ[μStrip]
        stripLocalGrad hq_loc := by
    rw [PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ_mk]
    exact coeFn_dotH1GradLinear q_rep (isInLocalWkp_toOn hq_loc)
  have hcoords := wkp_gradient_coords_ae' (sliceWkp hq_loc a b)
  constructor
  · have h0 := hcoords.1
    rw [Wkp.iteratedGradient_zero] at h0
    filter_upwards [localGrad_ae_slice hq_loc a b,
      ae_restrict_of_ae_restrict_of_subset hsub hgrad_ae,
      ae_restrict_of_ae_restrict_of_subset hsub
        (DotH1Quotient.coeFn_gradCoordL 0
          (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
            isOpenExhaustion_channelBox q_rep)), h0] with p h1 h2 h3 h4
    rw [← h4, ← h1, ← h2, h3]
  · have h1' := hcoords.2
    rw [Wkp.iteratedGradient_zero] at h1'
    filter_upwards [localGrad_ae_slice hq_loc a b,
      ae_restrict_of_ae_restrict_of_subset hsub hgrad_ae,
      ae_restrict_of_ae_restrict_of_subset hsub
        (DotH1Quotient.coeFn_gradCoordL 1
          (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
            isOpenExhaustion_channelBox q_rep)), h1'] with p h1 h2 h3 h4
    rw [← h4, ← h1, ← h2, h3]

private lemma integral_cutoffXFn_mul_grad_solenoidal
    (q_rep : dotH1Submodule isOpenExhaustion_channelBox)
    (hq_loc : IsInLocalWkp 1 q_rep.1) (φ : StripH1Solenoidal) (n : ℕ) :
    ∫ p, cutoffXFn (n + 1 : ℝ) (p 0) *
        ((DotH1Quotient.gradCoordL 0
            (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
              isOpenExhaustion_channelBox q_rep) p) * Wkp.value 1 (φ.1 0) p +
         (DotH1Quotient.gradCoordL 1
            (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
              isOpenExhaustion_channelBox q_rep) p) * Wkp.value 1 (φ.1 1) p)
        ∂μStrip =
      -∫ p in (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _),
        Wkp.value 1 (sliceWkp hq_loc (-(n + 3 : ℝ)) (n + 3 : ℝ)) p *
          (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) := by
  have hsubR := channelSlice_le_channelStrip (-(n + 3 : ℝ)) (n + 3 : ℝ)
  set qR : Wkp volume (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ)) 2 1 :=
    sliceWkp hq_loc (-(n + 3 : ℝ)) (n + 3 : ℝ)
  have hη_supp : HasCompactSupport (cutoffXFn (n + 1 : ℝ)) ∧
      tsupport (cutoffXFn (n + 1 : ℝ)) ⊆ Ioo (-(n + 3 : ℝ)) (n + 3 : ℝ) := by
    have hsub : Function.support (cutoffXFn (n + 1 : ℝ)) ⊆ Icc (-(n + 2 : ℝ)) (n + 2 : ℝ) :=
      fun x hx ↦ abs_le.1 (not_lt.1 fun hgt ↦ hx (cutoffXFn_eq_zero (by linarith)))
    refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub,
      (closure_minimal hsub isClosed_Icc).trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  set ηφ : Fin 2 → Wkp volume (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ)) 2 1 :=
    fun i ↦ horizCutoffSliceL 1 (cutoffXFn (n + 1 : ℝ)) (contDiff_cutoffXFn _)
      (Wkp.restrictL hsubR 1 (φ.1 i))
  have hηφ_mem (i : Fin 2) :
      ηφ i ∈ wkp0Submodule volume (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ)) 2 1 :=
    (hasZeroWallTraceSlice_def _ _ _).1
      (hasZeroWallTraceSlice_of_mem_wkp0Strip ((mem_stripH1Solenoidal_iff.1 φ.2).1 i) _ _)
      (cutoffXFn (n + 1 : ℝ)) (contDiff_cutoffXFn _) hη_supp.1 hη_supp.2
  have hpart := sliceWkp_part_ae_gradCoordL q_rep hq_loc (-(n + 3 : ℝ)) (n + 3 : ℝ)
  have hint0 : Integrable (fun p ↦ partXL 0 qR p * Wkp.value 1 (ηφ 0) p)
      (volume.restrict (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _)) :=
    (Lp.memLp (partXL 0 qR)).integrable_mul (Lp.memLp (Wkp.value 1 (ηφ 0)))
  have hint1 : Integrable (fun p ↦ partYL 0 qR p * Wkp.value 1 (ηφ 1) p)
      (volume.restrict (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _)) :=
    (Lp.memLp (partYL 0 qR)).integrable_mul (Lp.memLp (Wkp.value 1 (ηφ 1)))
  have hlhs_split : ∫ p in (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _),
        cutoffXFn (n + 1 : ℝ) (p 0) *
        ((DotH1Quotient.gradCoordL 0
            (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
              isOpenExhaustion_channelBox q_rep) p) * Wkp.value 1 (φ.1 0) p +
         (DotH1Quotient.gradCoordL 1
            (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
              isOpenExhaustion_channelBox q_rep) p) * Wkp.value 1 (φ.1 1) p) =
      (∫ p in (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _),
        partXL 0 qR p * Wkp.value 1 (ηφ 0) p) +
      (∫ p in (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _),
        partYL 0 qR p * Wkp.value 1 (ηφ 1) p) := by
    rw [← integral_add hint0 hint1]
    refine integral_congr_ae ?_
    filter_upwards [hpart.1, hpart.2,
      value_horizCutoffSliceL_ae 1 _ _ (Wkp.restrictL hsubR 1 (φ.1 0)),
      value_horizCutoffSliceL_ae 1 _ _ (Wkp.restrictL hsubR 1 (φ.1 1)),
      Wkp.value_restrictL_ae hsubR 1 (φ.1 0), Wkp.value_restrictL_ae hsubR 1 (φ.1 1)]
      with p hq0 hq1 hv0 hv1 hr0 hr1
    rw [hq0, hq1, hv0, hv1, hr0, hr1]; ring
  have hdiv_ηφ := weakDivL_horizCutoff_solenoidal φ (c := -(n + 3 : ℝ)) (d := (n + 3 : ℝ))
    (contDiff_cutoffXFn (n + 1 : ℝ))
  rw [weakDivL_def] at hdiv_ηφ
  have hq0 : Integrable (fun p ↦ Wkp.value 1 qR p * wkpLineDerivL eX 0 (ηφ 0) p)
      (volume.restrict (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _)) :=
    (Lp.memLp (Wkp.value 1 qR)).integrable_mul (Lp.memLp (wkpLineDerivL eX 0 (ηφ 0)))
  have hq1 : Integrable (fun p ↦ Wkp.value 1 qR p * wkpLineDerivL eY 0 (ηφ 1) p)
      (volume.restrict (channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ) : Set _)) :=
    (Lp.memLp (Wkp.value 1 qR)).integrable_mul (Lp.memLp (wkpLineDerivL eY 0 (ηφ 1)))
  rw [integral_cutoffXFn_eq_setIntegral_slice, hlhs_split, partXL_def, partYL_def,
    integral_wkpLineDerivL_mul_eq_neg qR eX (ηφ 0) (hηφ_mem 0),
    integral_wkpLineDerivL_mul_eq_neg qR eY (ηφ 1) (hηφ_mem 1), ← neg_add,
    ← integral_add hq0 hq1]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hdiv_ηφ, Lp.coeFn_add (partXL 0 (ηφ 0)) (partYL 0 (ηφ 1))] with p hp hadd
  rw [← mul_add, ← partXL_def, ← partYL_def, ← Pi.add_apply, ← hadd, hp]

private lemma volume_coord0_eq_zero (c : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = 0 := by
  have hmp' :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} :=
    (isClosed_eq ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous) continuous_const).measurableSet
  rw [← hmp'.measure_preimage hm.nullMeasurableSet]
  have hpre : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm ∘
      MeasurableEquiv.finTwoArrow.symm) ⁻¹' {p | p 0 = c} = {c} ×ˢ univ := by
    ext ⟨x, y⟩; simp
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma integral_split_transition_slices
    (q_rep : dotH1Submodule isOpenExhaustion_channelBox)
    (hq_loc : IsInLocalWkp 1 q_rep.1) (φ : StripH1Solenoidal) (n : ℕ)
    {M : ℝ} (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M) :
    let R : ℝ := n + 3
    let qR : Wkp volume (channelSlice (-R) R) 2 1 := sliceWkp hq_loc (-R) R
    ∫ p in (channelSlice (-R) R : Set _),
        Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) =
      (∫ p in (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _),
        Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)) +
      (∫ p in (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _),
        Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)) := by
  intro R qR
  have hsubR : channelSlice (-R) R ≤ channelStrip := channelSlice_le_channelStrip (-R) R
  let S_pos := channelSlice (n + 1 : ℝ) (n + 2 : ℝ)
  let S_neg := channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ))
  have hsub_pos : S_pos ≤ channelSlice (-R) R := channelSlice_mono (by linarith) (by linarith)
  have hsub_neg : S_neg ≤ channelSlice (-R) R := channelSlice_mono (by linarith) (by linarith)
  let F (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)
  have hF_int : Integrable F (volume.restrict (channelSlice (-R) R : Set _)) := by
    have h2 : MemLp (fun p ↦ deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) 2
        (volume.restrict (channelSlice (-R) R : Set _)) :=
      MemLp.mono' (((Lp.memLp (Wkp.value 1 (φ.1 0))).mono_measure
          (Measure.restrict_mono hsubR le_rfl)).norm.const_mul (2 * M))
        ((((contDiff_cutoffXFn (n + 1 : ℝ)).continuous_deriv (by simp)).comp
          (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hsubR le_rfl)))
        (.of_forall fun p ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_deriv_cutoffXFn_le _ hM _) (abs_nonneg _))
    exact (Lp.memLp (Wkp.value 1 qR)).integrable_mul h2
  have hdisj : Disjoint (S_pos : Set (EuclideanSpace ℝ (Fin 2))) (S_neg : Set _) :=
    Set.disjoint_left.2 fun p h1 h2 ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at h1 h2; linarith [h1.1, h2.2.1]
  have hzero_ae : ∀ᵐ p ∂volume.restrict (channelSlice (-R) R : Set _),
      p ∉ (S_pos : Set _) ∪ (S_neg : Set _) → F p = 0 := by
    refine (ae_restrict_iff' (measurableSet_channelSlice (-R) R)).2 ?_
    have hnull : volume {p : EuclideanSpace ℝ (Fin 2) |
        p 0 = (n + 1 : ℝ) ∨ p 0 = (n + 2 : ℝ) ∨ p 0 = -(n + 1 : ℝ) ∨ p 0 = -(n + 2 : ℝ)} = 0 := by
      have hun : {p : EuclideanSpace ℝ (Fin 2) |
          p 0 = (n + 1 : ℝ) ∨ p 0 = (n + 2 : ℝ) ∨ p 0 = -(n + 1 : ℝ) ∨ p 0 = -(n + 2 : ℝ)} =
          {p | p 0 = (n + 1 : ℝ)} ∪ ({p | p 0 = (n + 2 : ℝ)} ∪
            ({p | p 0 = -(n + 1 : ℝ)} ∪ {p | p 0 = -(n + 2 : ℝ)})) := by ext; simp
      rw [hun]
      exact measure_union_null (volume_coord0_eq_zero _)
        (measure_union_null (volume_coord0_eq_zero _)
          (measure_union_null (volume_coord0_eq_zero _) (volume_coord0_eq_zero _)))
    filter_upwards [compl_mem_ae_iff.2 hnull] with p hp_ne hpR hp_not
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hpR
    have hd0 : deriv (cutoffXFn (n + 1 : ℝ)) (p 0) = 0 := by
      have hne : p 0 ≠ n + 1 ∧ p 0 ≠ n + 2 ∧ p 0 ≠ -(n + 1) ∧ p 0 ≠ -(n + 2) := by
        simpa only [mem_compl_iff, mem_ofPred_eq, not_or] using hp_ne
      rcases lt_or_gt_of_ne hne.1 with hlt1 | hgt1
      · rcases lt_or_gt_of_ne hne.2.2.1 with hltm1 | hgtm1
        · rcases lt_or_gt_of_ne hne.2.2.2 with hltm2 | hgtm2
          · have heq : cutoffXFn (n + 1 : ℝ) =ᶠ[𝓝 (p 0)] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hltm2) fun t ht ↦ cutoffXFn_eq_zero (by
                rw [mem_Iio] at ht
                have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                rw [abs_of_neg (by linarith)]; linarith)
            rw [heq.deriv_eq]; simp
          · exfalso
            exact hp_not (Or.inr (SetLike.mem_coe.2
              (mem_channelSlice_iff.2 ⟨hgtm2, hltm1, hpR.2.2.1, hpR.2.2.2⟩)))
        · have heq : cutoffXFn (n + 1 : ℝ) =ᶠ[𝓝 (p 0)] fun _ ↦ (1 : ℝ) :=
            Filter.eventually_of_mem (Ioo_mem_nhds hgtm1 hlt1) fun t ht ↦
              cutoffXFn_eq_one (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          rw [heq.deriv_eq]; simp
      · rcases lt_or_gt_of_ne hne.2.1 with hlt2 | hgt2
        · exfalso
          exact hp_not (Or.inl (SetLike.mem_coe.2
            (mem_channelSlice_iff.2 ⟨hgt1, hlt2, hpR.2.2.1, hpR.2.2.2⟩)))
        · have heq : cutoffXFn (n + 1 : ℝ) =ᶠ[𝓝 (p 0)] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt2) fun t ht ↦ cutoffXFn_eq_zero (by
              rw [mem_Ioi] at ht
              have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              rw [abs_of_nonneg (by linarith)]; linarith)
          rw [heq.deriv_eq]; simp
    simp only [F, hd0, zero_mul, mul_zero]
  have hsubU : (S_pos : Set (EuclideanSpace ℝ (Fin 2))) ∪ (S_neg : Set _) ⊆
      (channelSlice (-R) R : Set _) :=
    union_subset (fun _ h ↦ hsub_pos h) (fun _ h ↦ hsub_neg h)
  have hres_union : ∫ p in (channelSlice (-R) R : Set _), F p =
      ∫ p in ((S_pos : Set _) ∪ (S_neg : Set _)), F p := by
    rw [← Measure.restrict_restrict_of_subset hsubU,
      ← MeasureTheory.integral_indicator
        ((measurableSet_channelSlice _ _).union (measurableSet_channelSlice _ _))]
    refine integral_congr_ae ?_
    filter_upwards [hzero_ae] with p hp
    by_cases hm : p ∈ (S_pos : Set _) ∪ (S_neg : Set _)
    · rw [indicator_of_mem hm]
    · rw [indicator_of_notMem hm, hp hm]
  rw [hres_union, setIntegral_union hdisj (measurableSet_channelSlice _ _)
    (IntegrableOn.mono_set hF_int hsub_pos) (IntegrableOn.mono_set hF_int hsub_neg)]

private lemma abs_integral_slice_cutoff_le
    (q_rep : dotH1Submodule isOpenExhaustion_channelBox)
    (hq_loc : IsInLocalWkp 1 q_rep.1) (φ : StripH1Solenoidal) (n : ℕ)
    {Cpw M : ℝ} (hCpw_pos : 0 < Cpw) (hM : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M)
    (hPW : ∀ (a : ℝ) (u : Wkp volume (channelSlice a (a + 1)) 2 1),
      (∫ p in (channelSlice a (a + 1) : Set _),
          (Wkp.value 1 u p - ⨍ q in (channelSlice a (a + 1) : Set _), Wkp.value 1 u q) ^ 2) ≤
        Cpw ^ 2 * ∫ p in (channelSlice a (a + 1) : Set _), ‖W1p.gradient u p‖ ^ 2)
    (a : ℝ) (ha_sub : channelSlice a (a + 1) ≤ channelSlice (-(n + 3 : ℝ)) (n + 3 : ℝ))
    (hflux0 : ∫ p in (channelSlice a (a + 1) : Set _),
      deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p = 0) :
    |∫ p in (channelSlice a (a + 1) : Set _),
        Wkp.value 1 (sliceWkp hq_loc (-(n + 3 : ℝ)) (n + 3 : ℝ)) p *
          (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)| ≤
      2 * M * Cpw *
        ‖PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
          (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk
            isOpenExhaustion_channelBox q_rep)‖ *
        (∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
          ((1 : ℝ) / 2) := by
  let R : ℝ := n + 3
  have hsubR : channelSlice (-R) R ≤ channelStrip := channelSlice_le_channelStrip (-R) R
  let qR : Wkp volume (channelSlice (-R) R) 2 1 := sliceWkp hq_loc (-R) R
  let g_q :=
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ isOpenExhaustion_channelBox
      (PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox q_rep)
  have hgrad_ae : (g_q : _ → _) =ᵐ[μStrip] stripLocalGrad hq_loc := by
    dsimp only [g_q]
    rw [PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ_mk]
    exact coeFn_dotH1GradLinear q_rep (isInLocalWkp_toOn hq_loc)
  let qa : Wkp volume (channelSlice a (a + 1)) 2 1 := Wkp.restrictL ha_sub 1 qR
  set ca : ℝ := ⨍ q in (channelSlice a (a + 1) : Set _), Wkp.value 1 qa q
  have hqa_ae : (Wkp.value 1 qR : _ → ℝ) =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)]
      Wkp.value 1 qa := (Wkp.value_restrictL_ae ha_sub 1 qR).symm
  have hmem_dφ : MemLp (fun p ↦ deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) 2
      (volume.restrict (channelSlice a (a + 1) : Set _)) :=
    MemLp.mono' (((Lp.memLp (Wkp.value 1 (φ.1 0))).mono_measure
        (Measure.restrict_mono (ha_sub.trans hsubR) le_rfl)).norm.const_mul (2 * M))
      ((((contDiff_cutoffXFn (n + 1 : ℝ)).continuous_deriv (by simp)).comp
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable _).mono_measure
          (Measure.restrict_mono (ha_sub.trans hsubR) le_rfl)))
      (.of_forall fun p ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_deriv_cutoffXFn_le _ hM _) (abs_nonneg _))
  have : IsFiniteMeasure (volume.restrict (channelSlice a (a + 1) :
      Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice a (a + 1)
  have hmem_sub : MemLp (fun p ↦ Wkp.value 1 qa p - ca) 2
      (volume.restrict (channelSlice a (a + 1) : Set _)) :=
    (Lp.memLp (Wkp.value 1 qa)).sub (memLp_const ca)
  have hsub_eq : ∫ p in (channelSlice a (a + 1) : Set _),
        Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) =
      ∫ p in (channelSlice a (a + 1) : Set _),
        (Wkp.value 1 qa p - ca) *
          (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) := by
    have h1 : ∫ p in (channelSlice a (a + 1) : Set _),
          Wkp.value 1 qR p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) =
        ∫ p in (channelSlice a (a + 1) : Set _),
          Wkp.value 1 qa p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) :=
      integral_congr_ae (hqa_ae.mono fun p hp ↦ by dsimp only; rw [hp])
    rw [h1]
    have hrw : (fun p ↦ (Wkp.value 1 qa p - ca) *
          (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)) =
        fun p ↦ Wkp.value 1 qa p *
            (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) -
          ca * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) := by
      ext p; ring
    have hqa_dφ : Integrable
        (fun p ↦ Wkp.value 1 qa p * (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p))
        (volume.restrict (channelSlice a (a + 1) : Set _)) :=
      (Lp.memLp (Wkp.value 1 qa)).integrable_mul hmem_dφ
    rw [hrw, integral_sub hqa_dφ ((hmem_dφ.integrable one_le_two).const_mul ca),
      MeasureTheory.integral_const_mul, hflux0, mul_zero, sub_zero]
  rw [hsub_eq]
  have hcs : |∫ p in (channelSlice a (a + 1) : Set _),
        (Wkp.value 1 qa p - ca) *
          (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)| ≤
      ‖hmem_sub.toLp _‖ * ‖hmem_dφ.toLp _‖ := by
    have hinner : ⟪hmem_sub.toLp _, hmem_dφ.toLp _⟫_ℝ =
        ∫ p in (channelSlice a (a + 1) : Set _),
          (Wkp.value 1 qa p - ca) *
            (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_sub.coeFn_toLp, hmem_dφ.coeFn_toLp] with p h1 h2
      rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
    rw [← hinner]
    exact abs_real_inner_le_norm _ _
  have hsub_bound : ‖hmem_sub.toLp _‖ ≤ Cpw * ‖g_q‖ := by
    have hsq : ‖hmem_sub.toLp _‖ ^ 2 ≤ (Cpw * ‖g_q‖) ^ 2 := by
      rw [lp_norm_sq_eq_integral', mul_pow]
      have hL : ∫ p in (channelSlice a (a + 1) : Set _), ‖hmem_sub.toLp _ p‖ ^ 2 =
          ∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 qa p - ca) ^ 2 :=
        integral_congr_ae
          (hmem_sub.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp, Real.norm_eq_abs, sq_abs])
      rw [hL]
      refine (hPW a qa).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Cpw))
      have hga_ae : (W1p.gradient qa : _ → _) =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)]
            g_q := by
        have hi := Wkp.iteratedGradient_restrictL ha_sub 0 qR
        rw [Wkp.iteratedGradient_zero, Wkp.iteratedGradient_zero] at hi
        filter_upwards [hi ▸ Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _
            (W1p.gradient qR),
          ae_restrict_of_ae_restrict_of_subset ha_sub (localGrad_ae_slice hq_loc (-R) R),
          ae_restrict_of_ae_restrict_of_subset (ha_sub.trans hsubR) hgrad_ae] with p h1 h2 h3
        rw [h1, ← h2, ← h3]
      rw [lp_norm_sq_eq_integral']
      have h1 : ∫ p in (channelSlice a (a + 1) : Set _), ‖W1p.gradient qa p‖ ^ 2 =
          ∫ p in (channelSlice a (a + 1) : Set _), ‖g_q p‖ ^ 2 :=
        integral_congr_ae (hga_ae.mono fun p hp ↦ by dsimp only; rw [hp])
      rw [h1]
      exact setIntegral_mono_set
        ((Lp.memLp g_q).integrable_norm_pow two_ne_zero)
        (.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun _ hp ↦ (ha_sub.trans hsubR) hp)
    nlinarith [norm_nonneg (hmem_sub.toLp _), mul_nonneg hCpw_pos.le (norm_nonneg g_q)]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hdφ_bound : ‖hmem_dφ.toLp _‖ ≤
      (2 * M) * (∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
        ((1 : ℝ) / 2) := by
    have hI_nn : 0 ≤ ∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq : ‖hmem_dφ.toLp _‖ ^ 2 ≤
        ((2 * M) * (∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
          ((1 : ℝ) / 2)) ^ 2 := by
      have hr : ((∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
            ((1 : ℝ) / 2)) ^ 2 =
          ∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hI_nn, Nat.cast_ofNat,
          show (1 : ℝ) / 2 * 2 = 1 from by norm_num, Real.rpow_one]
      rw [lp_norm_sq_eq_integral', mul_pow, hr, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
        ((IntegrableOn.mono_set ((Lp.memLp (Wkp.value 1 (φ.1 0))).integrable_sq)
          (ha_sub.trans hsubR)).const_mul _) ?_
      filter_upwards [hmem_dφ.coeFn_toLp] with p hp
      rw [hp, Real.norm_eq_abs, sq_abs, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_cutoffXFn_le _ hM _) 2
    nlinarith [norm_nonneg (hmem_dφ.toLp _), mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M)
      (Real.rpow_nonneg hI_nn ((1 : ℝ) / 2))]
  calc |∫ p in (channelSlice a (a + 1) : Set _),
          (Wkp.value 1 qa p - ca) *
            (deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p)|
      ≤ ‖hmem_sub.toLp _‖ * ‖hmem_dφ.toLp _‖ := hcs
    _ ≤ (Cpw * ‖g_q‖) *
          ((2 * M) * (∫ p in (channelSlice a (a + 1) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
            ((1 : ℝ) / 2)) :=
        mul_le_mul hsub_bound hdφ_bound (norm_nonneg _) (mul_nonneg hCpw_pos.le (norm_nonneg _))
    _ = _ := by ring

private lemma integral_deriv_cutoffXFn_pos_eq_zero (φ : StripH1Solenoidal) (n : ℕ) :
    ∫ p in (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _),
      deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p = 0 := by
  let ζp : ℝ → ℝ := fun x ↦ Real.smoothTransition ((n + 1 : ℝ) + 1 - x)
  have hζp : ContDiff ℝ ∞ ζp := by unfold ζp; fun_prop
  have hder_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _) →
      deriv (cutoffXFn (n + 1 : ℝ)) (p 0) = deriv ζp (p 0) := by
    intro p hp; rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    have heq : cutoffXFn (n + 1 : ℝ) =ᶠ[𝓝 (p 0)] ζp := by
      filter_upwards [Ioi_mem_nhds (show -(n + 1 : ℝ) < p 0 by linarith [hp.1])] with t ht
      rw [mem_Ioi] at ht
      rw [cutoffXFn_def,
        Real.smoothTransition.one_of_one_le (x := (n + 1 : ℝ) + 1 + t) (by linarith), mul_one]
    exact heq.deriv_eq
  rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) fun p hp ↦ by rw [hder_eq p hp]]
  exact integral_deriv_horiz_solenoidal_eq_zero φ (by linarith) hζp
    (fun x hx ↦ by
      dsimp only [ζp]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)])
    (fun x hx ↦ by
      dsimp only [ζp]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)])

private lemma integral_deriv_cutoffXFn_neg_eq_zero (φ : StripH1Solenoidal) (n : ℕ) :
    ∫ p in (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _),
      deriv (cutoffXFn (n + 1 : ℝ)) (p 0) * Wkp.value 1 (φ.1 0) p = 0 := by
  let ζm : ℝ → ℝ := fun x ↦ Real.smoothTransition ((n + 1 : ℝ) + 1 + x)
  have hζm : ContDiff ℝ ∞ ζm := by unfold ζm; fun_prop
  have hder_eq : ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _) →
      deriv (cutoffXFn (n + 1 : ℝ)) (p 0) = deriv ζm (p 0) := by
    intro p hp; rw [SetLike.mem_coe, mem_channelSlice_iff] at hp
    have heq : cutoffXFn (n + 1 : ℝ) =ᶠ[𝓝 (p 0)] ζm := by
      filter_upwards [Iio_mem_nhds (show p 0 < (n + 1 : ℝ) by linarith [hp.2.1])] with t ht
      rw [mem_Iio] at ht
      rw [cutoffXFn_def,
        Real.smoothTransition.one_of_one_le (x := (n + 1 : ℝ) + 1 - t) (by linarith), one_mul]
    exact heq.deriv_eq
  rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) fun p hp ↦ by rw [hder_eq p hp]]
  exact integral_deriv_horiz_solenoidal_eq_zero φ (by linarith) hζm
    (fun x hx ↦ by
      dsimp only [ζm]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)])
    (fun x hx ↦ by
      dsimp only [ζm]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)])

private lemma tendsto_integral_slice_tail_sq (f : Lp ℝ 2 μStrip)
    (k : ℕ → ℤ) (hk : Tendsto (fun n ↦ |((k n : ℤ) : ℝ)|) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      ∫ p in (channelSlice (k n : ℝ) ((k n : ℝ) + 1) : Set _), (f p) ^ 2) atTop (𝓝 0) := by
  rw [← MeasureTheory.integral_zero (μ := μStrip) (G := ℝ)]
  have heq : (fun n : ℕ ↦ ∫ p in (channelSlice (k n : ℝ) ((k n : ℝ) + 1) : Set _), (f p) ^ 2) =
      fun n : ℕ ↦ ∫ p, (channelSlice (k n : ℝ) ((k n : ℝ) + 1) : Set _).indicator
        (fun p ↦ (f p) ^ 2) p ∂μStrip := by
    funext n
    rw [MeasureTheory.integral_indicator (measurableSet_channelSlice _ _),
      Measure.restrict_restrict_of_subset (channelSlice_le_channelStrip _ _)]
  rw [heq]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ (f p) ^ 2)
    (fun n ↦ ((Lp.aestronglyMeasurable f).pow 2).indicator (measurableSet_channelSlice _ _))
    ((Lp.memLp f).integrable_sq)
    (fun n ↦ .of_forall fun p ↦ by
      by_cases hm : p ∈ (channelSlice (k n : ℝ) ((k n : ℝ) + 1) : Set _) <;> simp [hm, sq_nonneg])
    (.of_forall fun p ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk.eventually (Filter.eventually_gt_atTop (|p 0| + 1))] with n hn
      have hnot : p ∉ (channelSlice (k n : ℝ) ((k n : ℝ) + 1) : Set _) := by
        intro hmem; rw [SetLike.mem_coe, mem_channelSlice_iff] at hmem
        rcases le_or_gt 0 ((k n : ℤ) : ℝ) with h0 | h0
        · rw [abs_of_nonneg h0] at hn; linarith [le_abs_self (p 0), hmem.1]
        · rw [abs_of_neg h0] at hn; linarith [neg_abs_le (p 0), hmem.2.1]
      exact (indicator_of_notMem hnot _).symm)

/-- Helmholtz–Leray orthogonality on the planar channel strip: for any homogeneous pressure
`q ∈ StripDotH1Quotient` and any solenoidal velocity `φ ∈ StripH1Solenoidal`,
`∑ i : Fin 2, ⟪∂_i q, φ_i⟫_{L²(S)} = 0`. -/
theorem sum_inner_gradCoordL_solenoidal (q : StripDotH1Quotient) (φ : StripH1Solenoidal) :
    ∑ i : Fin 2, ⟪DotH1Quotient.gradCoordL i q, Wkp.value 1 (φ.1 i)⟫_ℝ = 0 := by
  obtain ⟨q_rep, rfl⟩ :=
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk_surjective
      isOpenExhaustion_channelBox q
  obtain ⟨hq_loc_on, _⟩ := (mem_dotH1Submodule_iff isOpenExhaustion_channelBox).1 q_rep.2
  have hq_loc : IsInLocalWkp 1 q_rep.1 := isInLocalWkp_iff_isInLocalWkpOn_channelBox.2 hq_loc_on
  obtain ⟨Cpw, hCpw_pos, hPW⟩ := poincare_wirtinger_unit_slice
  obtain ⟨M, _, hM⟩ := exists_bound_deriv_smoothTransition'
  let q_mk : StripDotH1Quotient :=
    PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.mk isOpenExhaustion_channelBox q_rep
  let g_int (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
    (DotH1Quotient.gradCoordL 0 q_mk p) * Wkp.value 1 (φ.1 0) p +
      (DotH1Quotient.gradCoordL 1 q_mk p) * Wkp.value 1 (φ.1 1) p
  have hsum_eq : ∑ i : Fin 2,
        ⟪DotH1Quotient.gradCoordL i q_mk, Wkp.value 1 (φ.1 i)⟫_ℝ =
      ∫ p, g_int p ∂μStrip := by
    rw [Fin.sum_univ_two, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [g_int, RCLike.inner_apply, conj_trivial]; ring
  rw [hsum_eq]
  have hg_int : Integrable g_int μStrip :=
    ((Lp.memLp _).integrable_mul (Lp.memLp _)).add ((Lp.memLp _).integrable_mul (Lp.memLp _))
  have htend_lhs : Tendsto (fun n : ℕ ↦ ∫ p, cutoffXFn (n + 1 : ℝ) (p 0) * g_int p ∂μStrip)
      atTop (𝓝 (∫ p, g_int p ∂μStrip)) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖g_int p‖)
      (fun n ↦ (((contDiff_cutoffXFn (n + 1 : ℝ)).continuous.comp
        (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable))
      hg_int.norm
      (fun n ↦ .of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (cutoffXFn_nonneg _ _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (cutoffXFn_le_one _ _))
      (.of_forall fun p ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |p 0|
        refine eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩
        have hle : |p 0| ≤ (n + 1 : ℝ) :=
          (hN.trans (by exact_mod_cast (by omega : N < n + 1))).le
        dsimp only; rw [cutoffXFn_eq_one hle, one_mul])
  have hbound_n (n : ℕ) :
      |∫ p, cutoffXFn (n + 1 : ℝ) (p 0) * g_int p ∂μStrip| ≤
        2 * M * Cpw *
          (‖PaperLib.Analysis.PDE.ChannelStokes.DotH1Quotient.gradₗᵢ
              isOpenExhaustion_channelBox q_mk‖ *
            ((∫ p in (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2)
              ^ ((1 : ℝ) / 2) +
            (∫ p in (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _),
              (Wkp.value 1 (φ.1 0) p) ^ 2) ^ ((1 : ℝ) / 2))) := by
    rw [integral_cutoffXFn_mul_grad_solenoidal q_rep hq_loc φ n, abs_neg,
      integral_split_transition_slices q_rep hq_loc φ n hM]
    have hpos_eq : (n + 1 : ℝ) + 1 = (n + 2 : ℝ) := by ring
    have hneg_eq : -(n + 2 : ℝ) + 1 = -(n + 1 : ℝ) := by ring
    have hpos_est := abs_integral_slice_cutoff_le q_rep hq_loc φ n hCpw_pos hM hPW (n + 1 : ℝ)
      (channelSlice_mono (by linarith) (by linarith))
      (by simpa only [hpos_eq] using integral_deriv_cutoffXFn_pos_eq_zero φ n)
    have hneg_est := abs_integral_slice_cutoff_le q_rep hq_loc φ n hCpw_pos hM hPW (-(n + 2 : ℝ))
      (channelSlice_mono (by linarith) (by linarith))
      (by simpa only [hneg_eq] using integral_deriv_cutoffXFn_neg_eq_zero φ n)
    rw [hpos_eq] at hpos_est
    rw [hneg_eq] at hneg_est
    exact (abs_add_le _ _).trans (by linarith)
  have htend_pos : Tendsto (fun n : ℕ ↦
      (∫ p in (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
        ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 := tendsto_integral_slice_tail_sq (Wkp.value 1 (φ.1 0)) (fun n ↦ (n + 1 : ℤ)) (by
      refine tendsto_atTop_mono (fun n ↦ le_abs_self _) ?_
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦
        ∫ p in (channelSlice (n + 1 : ℝ) (n + 2 : ℝ) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2)
        atTop (𝓝 0) := by
      refine h1.congr fun n ↦ ?_
      have hcast : ((n + 1 : ℤ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
      rw [hcast, show (n + 1 : ℝ) + 1 = (n + 2 : ℝ) by ring]
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp h2
  have htend_neg : Tendsto (fun n : ℕ ↦
      (∫ p in (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2) ^
        ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h1 := tendsto_integral_slice_tail_sq (Wkp.value 1 (φ.1 0))
      (fun n ↦ -((n + 2 : ℕ) : ℤ)) (by
        have heq : (fun n : ℕ ↦ |((-((n + 2 : ℕ) : ℤ) : ℤ) : ℝ)|) = fun n : ℕ ↦ (n : ℝ) + 2 := by
          funext n; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
        rw [heq]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ ↦
        ∫ p in (channelSlice (-(n + 2 : ℝ)) (-(n + 1 : ℝ)) : Set _), (Wkp.value 1 (φ.1 0) p) ^ 2)
        atTop (𝓝 0) := by
      refine h1.congr fun n ↦ ?_
      have hcast : ((-((n + 2 : ℕ) : ℤ) : ℤ) : ℝ) = -(n + 2 : ℝ) := by push_cast; ring
      rw [hcast, show -(n + 2 : ℝ) + 1 = -(n + 1 : ℝ) by ring]
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp h2
  have htend_rhs : Tendsto (fun n : ℕ ↦ |∫ p, cutoffXFn (n + 1 : ℝ) (p 0) * g_int p ∂μStrip|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) hbound_n (by
      simpa only [add_zero, mul_zero] using
        ((htend_pos.add htend_neg).const_mul _).const_mul (2 * M * Cpw))
  exact tendsto_nhds_unique htend_lhs ((tendsto_zero_iff_abs_tendsto_zero _).2 htend_rhs)

end HelmholtzLerayOrthogonality

end TauCeti.PDE.ChannelStokes
