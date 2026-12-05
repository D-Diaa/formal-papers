module

public import PaperLib.Analysis.PDE.ChannelStokes.FourierStripDeriv
public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokesCore
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Forward Cross-Sectional Sobolev Regularity in Fourier Space

This module proves that partial horizontal Fourier modes of channel-strip Sobolev functions inherit
vertical cross-sectional Sobolev regularity on `(-1, 1)`:
* `u ∈ W^{k+1, 2}(S)` implies almost every mode `stripRealFourierLI (Wkp.value (k + 1) u) ξ`
  belongs to `H¹(-1, 1; ℂ)` with classical derivative `stripRealFourierLI (partYL k u) ξ`;
* `u ∈ W₀^{k+1, 2}(S)` implies almost every mode belongs to `H1ZeroComplex` (`H₀¹(-1, 1; ℂ)`);
* `u ∈ W^{2, 2}(S)` with `u ∈ H₀¹(S)` and `∂_y u ∈ H₀¹(S)` implies almost every mode belongs to
  `H2ZeroComplex` (`H₀²(-1, 1; ℂ)`).

## Main Declarations

* `TauCeti.PDE.ChannelStokes.exists_h1_stripRealFourierLI_ae`: `H¹(-1, 1; ℂ)` cross-sectional
  representative for `u ∈ W^{k+1, 2}(S)`.
* `TauCeti.PDE.ChannelStokes.exists_h1Zero_stripRealFourierLI_ae`: `H1ZeroComplex` representative
  for `u ∈ W₀^{k+1, 2}(S)`.
* `TauCeti.PDE.ChannelStokes.exists_h2Zero_stripRealFourierLI_ae`: `H2ZeroComplex` representative
  when `u, ∂_y u ∈ H₀¹(S)`.
-/

public section
noncomputable section

open MeasureTheory Filter Set TopologicalSpace Complex
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Topology

namespace TauCeti.PDE.ChannelStokes

open PaperLib.Analysis.PDE.ChannelStokes

private abbrev μY : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private abbrev μStrip : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))

private abbrev Ioo1 : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩

private def prodToStripEquivF : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToStripEquivF_apply (q : ℝ × ℝ) : prodToStripEquivF q = pt2D q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToStripEquivF, pt2D_def]

private theorem measurePreserving_prodToStripEquivF :
    MeasurePreserving prodToStripEquivF (volume.prod μY) μStrip := by
  have hmp : MeasurePreserving prodToStripEquivF (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hpre : prodToStripEquivF ⁻¹' (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) =
      univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, y⟩; simp [prodToStripEquivF_apply, mem_channelStrip_iff]
  have hprod : (volume.prod μY : Measure (ℝ × ℝ)) =
      (volume.prod volume).restrict (univ ×ˢ Ioo (-1 : ℝ) 1) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  simpa only [hpre] using hmp.restrict_preimage measurableSet_channelStrip

private theorem measurePreserving_prodToStripEquivF_symm :
    MeasurePreserving prodToStripEquivF.symm μStrip (volume.prod μY) :=
  measurePreserving_prodToStripEquivF.symm prodToStripEquivF

section ForwardFourierRegularity

private theorem intervalIntegral_jacobiPoly_succ_eq_zero (n : ℕ) :
    ∫ y in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).eval y = 0 := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  let b := Polynomial.jacobiHilbertBasis ℝ h0 h0
  have hin : ⟪b 0, b (n + 1)⟫_ℝ = 0 := b.orthonormal.inner_eq_zero (Nat.zero_ne_add_one n)
  rw [L2.inner_def, Polynomial.integral_jacobiMeasure_eq_intervalIntegral] at hin
  have hcongr : ∫ y in (-1 : ℝ)..1, Polynomial.jacobiWeight 0 0 y * ⟪b 0 y, b (n + 1) y⟫_ℝ =
      (Real.sqrt (Polynomial.jacobiNormSq 0 0 0))⁻¹ *
        (Real.sqrt (Polynomial.jacobiNormSq 0 0 (n + 1)))⁻¹ *
        ∫ y in (-1 : ℝ)..1, (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).eval y := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have h1 := (Polynomial.ae_jacobiMeasure_iff_ae_Ioo 0 0).1
      (Polynomial.coeFn_jacobiHilbertBasis ℝ h0 h0 0)
    have h2 := (Polynomial.ae_jacobiMeasure_iff_ae_Ioo 0 0).1
      (Polynomial.coeFn_jacobiHilbertBasis ℝ h0 h0 (n + 1))
    filter_upwards [h1, h2] with y hy0 hyn
    rw [hy0, hyn, Polynomial.jacobiWeight_def]
    simp only [Real.rpow_zero, mul_one, one_mul, RCLike.inner_apply', conj_trivial,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.orthonormalJacobiPoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.jacobiPoly_zero]
    ring
  rw [hcongr] at hin
  have hc0 : (Real.sqrt (Polynomial.jacobiNormSq 0 0 0))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Polynomial.jacobiNormSq_pos h0 h0 0))
  have hcn : (Real.sqrt (Polynomial.jacobiNormSq 0 0 (n + 1)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (Polynomial.jacobiNormSq_pos h0 h0 (n + 1)))
  exact (mul_eq_zero.1 hin).resolve_left (mul_ne_zero hc0 hcn)

private noncomputable def bumpCutoffIoo (m : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4))) *
    Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))

private theorem contDiff_bumpCutoffIoo (m : ℕ) : ContDiff ℝ ∞ (bumpCutoffIoo m) := by
  unfold bumpCutoffIoo; fun_prop

private theorem bumpCutoffIoo_support_subset (m : ℕ) :
    Function.support (bumpCutoffIoo m) ⊆
      Icc (-1 + 1 / (m + 4 : ℝ)) (1 - 1 / (m + 4 : ℝ)) := by
  intro y hy
  rw [Function.mem_support] at hy
  refine ⟨?_, ?_⟩
  · by_contra hlt
    apply hy
    unfold bumpCutoffIoo
    rw [Real.smoothTransition.zero_of_nonpos (x := (m + 4 : ℝ) * (y + 1 - 1 / (m + 4))) (by
      have hm : (0 : ℝ) < m + 4 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith)), zero_mul]
  · by_contra hlt
    apply hy
    unfold bumpCutoffIoo
    rw [Real.smoothTransition.zero_of_nonpos (x := (m + 4 : ℝ) * (1 - 1 / (m + 4) - y)) (by
      have hm : (0 : ℝ) < m + 4 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hm.le (by linarith)), mul_zero]

private theorem bumpCutoffIoo_tsupport_subset (m : ℕ) :
    tsupport (bumpCutoffIoo m) ⊆ Ioo (-1 : ℝ) 1 := by
  refine (closure_minimal (bumpCutoffIoo_support_subset m) isClosed_Icc).trans fun y hy ↦ ?_
  have hm : (0 : ℝ) < 1 / (m + 4 : ℝ) := by positivity
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem bumpCutoffIoo_hasCompactSupport (m : ℕ) :
    HasCompactSupport (bumpCutoffIoo m) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bumpCutoffIoo_support_subset m)

private theorem deriv_smoothTransition_eq_zero_of_not_mem_Ioo {t : ℝ}
    (ht : t ∉ Ioo (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases le_or_gt t 0 with hle | hgt
  · have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have h1 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Iic t) t :=
      hd.hasDerivWithinAt
    have h2 : HasDerivWithinAt Real.smoothTransition 0 (Iic t) t :=
      (hasDerivWithinAt_const t (Iic t) (0 : ℝ)).congr
        (fun s hs ↦ Real.smoothTransition.zero_of_nonpos (hs.trans hle))
        (Real.smoothTransition.zero_of_nonpos hle)
    exact (uniqueDiffWithinAt_Iic t).eq_deriv _ h1 h2
  · have hge : 1 ≤ t := by by_contra hlt; exact ht ⟨hgt, lt_of_not_ge hlt⟩
    have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
    have h1 : HasDerivWithinAt Real.smoothTransition (deriv Real.smoothTransition t) (Ici t) t :=
      hd.hasDerivWithinAt
    have h2 : HasDerivWithinAt Real.smoothTransition 0 (Ici t) t :=
      (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr
        (fun s hs ↦ Real.smoothTransition.one_of_one_le (hge.trans hs))
        (Real.smoothTransition.one_of_one_le hge)
    exact (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2

private theorem exists_bound_deriv_smoothTransition :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hM t ht).trans (le_max_left _ _)
  · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo fun h ↦ ht ⟨h.1.le, h.2.le⟩, norm_zero]
    exact le_max_right _ _

private theorem bumpCutoffIoo_eq_one_eventually (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ m : ℕ in atTop, bumpCutoffIoo m y = 1 ∧ deriv (bumpCutoffIoo m) y = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / min (y + 1) (1 - y))
  have hmin_pos : 0 < min (y + 1) (1 - y) := lt_min (by linarith [hy.1]) (by linarith [hy.2])
  refine eventually_atTop.2 ⟨N + 1, fun m hm ↦ ?_⟩
  have hm4 : 2 / min (y + 1) (1 - y) < (m + 4 : ℝ) := by
    have : (N : ℝ) < m + 4 := by exact_mod_cast (by omega : N < m + 4)
    exact hN.trans this
  have hleft : (2 : ℝ) / (m + 4 : ℝ) < y + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := hm4
    rw [div_lt_iff₀ hmin_pos] at h1
    nlinarith [min_le_left (y + 1) (1 - y)]
  have hright : (2 : ℝ) / (m + 4 : ℝ) < 1 - y := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := hm4
    rw [div_lt_iff₀ hmin_pos] at h1
    nlinarith [min_le_right (y + 1) (1 - y)]
  have hm_pos : (0 : ℝ) < m + 4 := by positivity
  have hopen : Ioo (-1 + 2 / (m + 4 : ℝ)) (1 - 2 / (m + 4 : ℝ)) ∈ 𝓝 y :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have heq_nhds : bumpCutoffIoo m =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hopen] with s hs
    unfold bumpCutoffIoo
    have h21 : (2 : ℝ) / (m + 4 : ℝ) = 1 / (m + 4 : ℝ) + 1 / (m + 4 : ℝ) := by ring
    have h1 : 1 ≤ (m + 4 : ℝ) * (s + 1 - 1 / (m + 4)) := by
      have : 1 / (m + 4 : ℝ) ≤ s + 1 - 1 / (m + 4 : ℝ) := by linarith [hs.1, h21]
      calc (1 : ℝ) = (m + 4 : ℝ) * (1 / (m + 4 : ℝ)) := by field_simp
        _ ≤ (m + 4 : ℝ) * (s + 1 - 1 / (m + 4 : ℝ)) := mul_le_mul_of_nonneg_left this hm_pos.le
    have h2 : 1 ≤ (m + 4 : ℝ) * (1 - 1 / (m + 4) - s) := by
      have : 1 / (m + 4 : ℝ) ≤ 1 - 1 / (m + 4 : ℝ) - s := by linarith [hs.2, h21]
      calc (1 : ℝ) = (m + 4 : ℝ) * (1 / (m + 4 : ℝ)) := by field_simp
        _ ≤ (m + 4 : ℝ) * (1 - 1 / (m + 4 : ℝ) - s) := mul_le_mul_of_nonneg_left this hm_pos.le
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  exact ⟨heq_nhds.eq_of_nhds, (heq_nhds.deriv_eq).trans (by simp)⟩

private theorem norm_deriv_bumpCutoffIoo_mul_primitive_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) {y : ℝ}, y ∈ Ioo (-1 : ℝ) 1 →
      ‖deriv (bumpCutoffIoo m) y *
        ∫ t in (-1 : ℝ)..y, (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).eval t‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_deriv_smoothTransition
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
    (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨by norm_num, by norm_num⟩)
  refine ⟨4 * M * K, by positivity, fun m y hy ↦ ?_⟩
  let f₁ : ℝ → ℝ := fun z ↦ Real.smoothTransition ((m + 4 : ℝ) * (z + 1 - 1 / (m + 4)))
  let f₂ : ℝ → ℝ := fun z ↦ Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - z))
  have hd1 : HasDerivAt f₁
      ((m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4)))) y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ (m + 4 : ℝ) * (z + 1 - 1 / (m + 4))) (m + 4 : ℝ) y := by
      have h := ((hasDerivAt_id y).add_const (1 - 1 / (m + 4 : ℝ))).const_mul (m + 4 : ℝ)
      simpa only [add_sub_assoc, id_eq, mul_one] using h
    have hc :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
        y hlin
    simpa only [Function.comp_def, mul_comm] using hc
  have hd2 : HasDerivAt f₂
      (-(m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))) y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ (m + 4 : ℝ) * (1 - 1 / (m + 4) - z)) (-(m + 4 : ℝ)) y := by
      simpa using ((hasDerivAt_const y (1 - 1 / (m + 4 : ℝ))).sub (hasDerivAt_id y)).const_mul
        (m + 4 : ℝ)
    have hc :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
        y hlin
    simpa only [Function.comp_def, mul_comm, neg_mul] using hc
  have hdprod : deriv (bumpCutoffIoo m) y =
      ((m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4)))) * f₂ y +
      f₁ y *
        (-(m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))) := by
    change deriv (f₁ * f₂) y = _
    exact (hd1.mul hd2).deriv
  let qy : ℝ := ∫ t in (-1 : ℝ)..y, (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).eval t
  have hqy_left : ‖qy‖ ≤ K * (y + 1) := by
    have hsub := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := y)
      (C := K) fun t ht ↦ by
        rw [uIoc_of_le (by linarith [hy.1])] at ht
        exact hK t ⟨by linarith [ht.1], by linarith [ht.2, hy.2]⟩
    have hab : |y - (-1 : ℝ)| = y + 1 := by
      rw [sub_neg_eq_add]; exact abs_of_nonneg (by linarith [hy.1])
    change ‖qy‖ ≤ _
    rw [Real.norm_eq_abs] at hsub ⊢
    rw [hab] at hsub
    exact hsub
  have hqy_right : ‖qy‖ ≤ K * (1 - y) := by
    have hzero := intervalIntegral_jacobiPoly_succ_eq_zero n
    have hsplit : qy = -∫ t in y..1, (Polynomial.jacobiPoly ℝ 0 0 (n + 1)).eval t := by
      have had := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((Polynomial.jacobiPoly ℝ 0 0 (n + 1)).continuous.intervalIntegrable (-1) y)
        ((Polynomial.jacobiPoly ℝ 0 0 (n + 1)).continuous.intervalIntegrable y 1)
      linarith [hzero, had]
    rw [hsplit, norm_neg]
    have hsub := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := 1)
      (C := K) fun t ht ↦ by
        rw [uIoc_of_le (by linarith [hy.2])] at ht
        exact hK t ⟨by linarith [ht.1, hy.1], by linarith [ht.2]⟩
    have hab : |1 - y| = 1 - y := abs_of_nonneg (by linarith [hy.2])
    simpa only [Real.norm_eq_abs, hab, mul_comm K (1 - y)] using hsub
  have hm_pos : (0 : ℝ) < m + 4 := by positivity
  have ht1 : ‖(m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4))) *
      f₂ y * qy‖ ≤ 2 * M * K := by
    by_cases hwin : (m + 4 : ℝ) * (y + 1 - 1 / (m + 4)) ∈ Ioo (0 : ℝ) 1
    · have hy1 : y + 1 ≤ 2 / (m + 4 : ℝ) := by
        have hlt : y + 1 - 1 / (m + 4 : ℝ) < 1 / (m + 4 : ℝ) := by
          rw [lt_div_iff₀' hm_pos]; simpa only [one_div] using hwin.2
        calc y + 1 = (y + 1 - 1 / (m + 4 : ℝ)) + 1 / (m + 4 : ℝ) := by ring
          _ ≤ 1 / (m + 4 : ℝ) + 1 / (m + 4 : ℝ) := add_le_add hlt.le le_rfl
          _ = 2 / (m + 4 : ℝ) := by ring
      have hf2 : ‖f₂ y‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc ‖(m + 4 : ℝ) * deriv Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4))) *
            f₂ y * qy‖
          = (m + 4 : ℝ) * ‖deriv Real.smoothTransition ((m + 4 : ℝ) * (y + 1 - 1 / (m + 4)))‖ *
            ‖f₂ y‖ * ‖qy‖ := by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_pos hm_pos]
        _ ≤ (m + 4 : ℝ) * M * 1 * (K * (y + 1)) := by gcongr; exact hM _
        _ ≤ (m + 4 : ℝ) * M * 1 * (K * (2 / (m + 4 : ℝ))) := by gcongr
        _ = 2 * M * K := by field_simp
    · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo hwin, mul_zero, zero_mul, zero_mul,
        norm_zero]
      positivity
  have ht2 : ‖f₁ y * (-(m + 4 : ℝ) *
      deriv Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))) * qy‖ ≤ 2 * M * K := by
    by_cases hwin : (m + 4 : ℝ) * (1 - 1 / (m + 4) - y) ∈ Ioo (0 : ℝ) 1
    · have hy2 : 1 - y ≤ 2 / (m + 4 : ℝ) := by
        have hlt : 1 - 1 / (m + 4 : ℝ) - y < 1 / (m + 4 : ℝ) := by
          rw [lt_div_iff₀' hm_pos]; simpa only [one_div] using hwin.2
        calc 1 - y = (1 - 1 / (m + 4 : ℝ) - y) + 1 / (m + 4 : ℝ) := by ring
          _ ≤ 1 / (m + 4 : ℝ) + 1 / (m + 4 : ℝ) := add_le_add hlt.le le_rfl
          _ = 2 / (m + 4 : ℝ) := by ring
      have hf1 : ‖f₁ y‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      calc ‖f₁ y * (-(m + 4 : ℝ) *
            deriv Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))) * qy‖
          = ‖f₁ y‖ * ((m + 4 : ℝ) *
            ‖deriv Real.smoothTransition ((m + 4 : ℝ) * (1 - 1 / (m + 4) - y))‖) * ‖qy‖ := by
            simp only [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hm_pos]
        _ ≤ 1 * ((m + 4 : ℝ) * M) * (K * (1 - y)) := by gcongr; exact hM _
        _ ≤ 1 * ((m + 4 : ℝ) * M) * (K * (2 / (m + 4 : ℝ))) := by gcongr
        _ = 2 * M * K := by field_simp
    · rw [deriv_smoothTransition_eq_zero_of_not_mem_Ioo hwin, mul_zero, mul_zero, zero_mul,
        norm_zero]
      positivity
  change ‖deriv (bumpCutoffIoo m) y * qy‖ ≤ _
  rw [hdprod, add_mul]
  exact (norm_add_le _ _).trans (by linarith)

private theorem memLp_continuous_Ioo {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 μY := by
  have : IsFiniteMeasure μY := ⟨by simp [μY, Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun y hy ↦ hC y (Ioo_subset_Icc_self hy)))

/-- For any `u ∈ W^{k+1, 2}(S)`, almost every horizontal Fourier mode
`stripRealFourierLI (Wkp.value (k + 1) u) ξ` admits an `H¹(-1, 1; ℂ)` representative `w` whose
classical derivative agrees almost everywhere on `(-1, 1)` with
`stripRealFourierLI (Wkp.value k (partYL k u)) ξ`. -/
theorem exists_h1_stripRealFourierLI_ae (k : ℕ) (u : Wkp volume channelStrip 2 (k + 1)) :
    ∀ᵐ ξ : ℝ ∂volume, ∃ w : ℝ → ℂ,
      TauCeti.IsInH1Interval (-1) 1 w ∧
        w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          (stripRealFourierLI (Wkp.value (k + 1) u) ξ : ℝ → ℂ) ∧
        deriv w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          (stripRealFourierLI (Wkp.value k (partYL k u)) ξ : ℝ → ℂ) := by
  let P (n : ℕ) : Polynomial ℝ := Polynomial.jacobiPoly ℝ 0 0 (n + 1)
  let q (n : ℕ) (y : ℝ) : ℝ := ∫ t in (-1 : ℝ)..y, (P n).eval t
  have hq_deriv (n : ℕ) (y : ℝ) : HasDerivAt (q n) ((P n).eval y) y := by
    have hp := (P n).continuous
    simpa [q] using intervalIntegral.integral_hasDerivAt_right
      (hp.intervalIntegrable (-1) y) hp.stronglyMeasurable.stronglyMeasurableAtFilter
      hp.continuousAt
  have hq_cd (n : ℕ) : ContDiff ℝ ∞ (q n) := by
    let Q : ℝ → ℝ := fun y ↦ ∑ i ∈ (P n).support,
      ((P n).coeff i / (i + 1 : ℝ)) * y ^ (i + 1)
    have hQ_deriv (y : ℝ) : HasDerivAt Q ((P n).eval y) y := by
      have hsum : HasDerivAt Q (∑ i ∈ (P n).support,
          ((P n).coeff i / (i + 1 : ℝ)) * ((i + 1 : ℝ) * y ^ i)) y := by
        simpa only [Q] using HasDerivAt.fun_sum fun i _ ↦ by
          simpa using ((hasDerivAt_pow (i + 1) y).const_mul ((P n).coeff i / (i + 1 : ℝ)))
      refine hsum.congr_deriv ?_
      rw [Polynomial.eval_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (i + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    have heq : q n = fun y ↦ Q y - Q (-1) := by
      ext y
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hQ_deriv t)
        ((P n).continuous.intervalIntegrable (-1) y)
    rw [heq]
    have hQ_cd : ContDiff ℝ ∞ Q := by
      dsimp only [Q]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow _)
    exact hQ_cd.sub contDiff_const
  let ψ (n m : ℕ) : 𝓓(Ioo1, ℝ) :=
    { toFun := fun y ↦ bumpCutoffIoo m y * q n y
      contDiff' := (contDiff_bumpCutoffIoo m).mul (hq_cd n)
      hasCompactSupport' := (bumpCutoffIoo_hasCompactSupport m).mul_right
      tsupport_subset' := tsupport_mul_subset_left.trans (bumpCutoffIoo_tsupport_subset m) }
  have hall : ∀ᵐ ξ : ℝ ∂volume, ∀ nm : ℕ × ℕ,
      ∫ y in (-1 : ℝ)..1,
          (ψ nm.1 nm.2 y : ℂ) *
            (stripRealFourierLI (Wkp.value k (partYL k u)) ξ : ℝ → ℂ) y =
        -∫ y in (-1 : ℝ)..1,
          ((deriv (ψ nm.1 nm.2 : ℝ → ℝ) y : ℝ) : ℂ) *
            (stripRealFourierLI (Wkp.value (k + 1) u) ξ : ℝ → ℂ) y :=
    ae_all_iff.2 fun nm ↦ inner_stripRealFourierLI_partYL_ae k u (ψ nm.1 nm.2)
  filter_upwards [hall] with ξ hξ
  let f : ℝ → ℂ := (stripRealFourierLI (Wkp.value (k + 1) u) ξ : ℝ → ℂ)
  let g : ℝ → ℂ := (stripRealFourierLI (Wkp.value k (partYL k u)) ξ : ℝ → ℂ)
  have hf_l2 : TauCeti.IsInL2Interval (-1) 1 f :=
    TauCeti.isInL2Interval_iff.2 (Lp.memLp _)
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g :=
    TauCeti.isInL2Interval_iff.2 (Lp.memLp _)
  have hf_int : IntegrableOn f (Ioo (-1 : ℝ) 1) volume := hf_l2.integrableOn
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) volume := hg_l2.integrableOn
  have hq_ibp (n : ℕ) :
      ∫ y in (-1 : ℝ)..1, (q n y : ℂ) * g y =
        -∫ y in (-1 : ℝ)..1, (((P n).eval y : ℝ) : ℂ) * f y := by
    obtain ⟨Cq, hCq⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
      (hq_cd n).continuous.continuousOn
    have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0 ⟨by norm_num, by norm_num⟩)
    obtain ⟨Cp, hCp⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
      (P n).continuous.continuousOn
    have hCp0 : 0 ≤ Cp := (norm_nonneg _).trans (hCp 0 ⟨by norm_num, by norm_num⟩)
    obtain ⟨Cd, hCd0, hCd⟩ := norm_deriv_bumpCutoffIoo_mul_primitive_le n
    have hlimL : Tendsto (fun m : ℕ ↦ ∫ y in (-1 : ℝ)..1, (ψ n m y : ℂ) * g y) atTop
        (𝓝 (∫ y in (-1 : ℝ)..1, (q n y : ℂ) * g y)) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ Cq * ‖g y‖) ?_
        (hg_int.norm.const_mul Cq) ?_ ?_
      · intro m
        exact ((Complex.continuous_ofReal.comp
          (ψ n m).contDiff.continuous).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      · intro m
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        rw [norm_mul, Complex.norm_real]
        change ‖bumpCutoffIoo m y * q n y‖ * ‖g y‖ ≤ Cq * ‖g y‖
        rw [norm_mul]
        have hb1 : ‖bumpCutoffIoo m y‖ ≤ 1 := by
          unfold bumpCutoffIoo
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.smoothTransition.nonneg _),
            abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hqy : ‖q n y‖ ≤ Cq := hCq y (Ioo_subset_Icc_self hy)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hb1 hqy (norm_nonneg _) zero_le_one).trans_eq (one_mul Cq)) (norm_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hev := bumpCutoffIoo_eq_one_eventually y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        change (q n y : ℂ) * g y = ((bumpCutoffIoo m y * q n y : ℝ) : ℂ) * g y
        rw [hm.1, one_mul]
    have hlimR : Tendsto (fun m : ℕ ↦
          -∫ y in (-1 : ℝ)..1, ((deriv (ψ n m : ℝ → ℝ) y : ℝ) : ℂ) * f y) atTop
        (𝓝 (-∫ y in (-1 : ℝ)..1, (((P n).eval y : ℝ) : ℂ) * f y)) := by
      refine Tendsto.neg ?_
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine tendsto_integral_of_dominated_convergence (bound := fun y ↦ (Cd + Cp) * ‖f y‖) ?_
        (hf_int.norm.const_mul (Cd + Cp)) ?_ ?_
      · intro m
        exact ((Complex.continuous_ofReal.comp
          ((ψ n m).contDiff.continuous_deriv (by simp))).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable _))
      · intro m
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hdy : deriv (ψ n m : ℝ → ℝ) y =
            deriv (bumpCutoffIoo m) y * q n y + bumpCutoffIoo m y * (P n).eval y := by
          have hd := ((contDiff_bumpCutoffIoo m).differentiable (by simp) y).hasDerivAt.mul
            (hq_deriv n y)
          exact hd.deriv
        rw [norm_mul, Complex.norm_real, hdy]
        have hb1 : ‖bumpCutoffIoo m y‖ ≤ 1 := by
          unfold bumpCutoffIoo
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (Real.smoothTransition.nonneg _),
            abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)
        have hnorm : ‖deriv (bumpCutoffIoo m) y * q n y + bumpCutoffIoo m y * (P n).eval y‖ ≤
            Cd + Cp := by
          refine (norm_add_le _ _).trans (add_le_add (hCd m hy) ?_)
          rw [norm_mul]
          exact (mul_le_mul hb1 (hCp y (Ioo_subset_Icc_self hy)) (norm_nonneg _)
            zero_le_one).trans_eq (one_mul Cp)
        exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hev := bumpCutoffIoo_eq_one_eventually y hy
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        have hdy : deriv (ψ n m : ℝ → ℝ) y =
            deriv (bumpCutoffIoo m) y * q n y + bumpCutoffIoo m y * (P n).eval y := by
          have hd := ((contDiff_bumpCutoffIoo m).differentiable (by simp) y).hasDerivAt.mul
            (hq_deriv n y)
          exact hd.deriv
        rw [hdy, hm.1, hm.2, zero_mul, zero_add, one_mul]
    exact tendsto_nhds_unique hlimL (hlimR.congr' (.of_forall fun m ↦ (hξ (n, m)).symm))
  let p : ℝ → ℂ := fun t ↦ ∫ s in (-1 : ℝ)..t, g s
  have hp_fubini (n : ℕ) :
      ∫ y in (-1 : ℝ)..1, (q n y : ℂ) * g y =
        -∫ t in (-1 : ℝ)..1, (((P n).eval t : ℝ) : ℂ) * p t := by
    let F : ℝ × ℝ → ℂ := fun z ↦
      if z.1 < z.2 then (((P n).eval z.1 : ℝ) : ℂ) * g z.2 else 0
    have hF_meas : AEStronglyMeasurable F (μY.prod μY) := by
      have hm1 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ (((P n).eval z.1 : ℝ) : ℂ) * g z.2)
          (μY.prod μY) :=
        ((Complex.continuous_ofReal.comp
          ((P n).continuous.comp continuous_fst)).aestronglyMeasurable).mul
          ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := μY)))
      exact hm1.indicator (measurableSet_lt measurable_fst measurable_snd) |>.congr
        (.of_forall fun ⟨t, y⟩ ↦ by by_cases h : t < y <;> simp [F, h])
    have hF_int : Integrable F (μY.prod μY) := by
      have hprod : Integrable (fun z : ℝ × ℝ ↦ ‖(((P n).eval z.1 : ℝ) : ℂ)‖ * ‖g z.2‖)
          (μY.prod μY) := by
        have hp_int : Integrable (fun t : ℝ ↦ ‖(((P n).eval t : ℝ) : ℂ)‖) μY :=
          (memLp_continuous_Ioo
            (Complex.continuous_ofReal.comp (P n).continuous)).integrable one_le_two |>.norm
        exact hp_int.mul_prod hg_int.norm
      refine hprod.mono' hF_meas ?_
      filter_upwards with ⟨t, y⟩
      by_cases h : t < y
      · simp only [F, h, ↓reduceIte, norm_real, Real.norm_eq_abs]
        simp only [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right le_rfl (norm_nonneg _)
      · simp only [F, h, ↓reduceIte, norm_zero]
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hL : ∫ y in (-1 : ℝ)..1, (q n y : ℂ) * g y = ∫ y : ℝ, ∫ t : ℝ, F (t, y) ∂μY ∂μY := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hq_eq : (q n y : ℂ) =
          ∫ t : ℝ, (if t < y then (((P n).eval t : ℝ) : ℂ) else 0) ∂μY := by
        dsimp only [q]
        rw [← intervalIntegral.integral_ofReal (f := fun t ↦ (P n).eval t),
          intervalIntegral.integral_of_le (by linarith [hy.1] : (-1 : ℝ) ≤ y),
          integral_Ioc_eq_integral_Ioo]
        change ∫ t in Ioo (-1 : ℝ) y, (((P n).eval t : ℝ) : ℂ) =
          ∫ t in Ioo (-1 : ℝ) 1, (if t < y then (((P n).eval t : ℝ) : ℂ) else 0)
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        have heq_fun : (Ioo (-1 : ℝ) y).indicator (fun t ↦ (((P n).eval t : ℝ) : ℂ)) =
            (Ioo (-1 : ℝ) 1).indicator (fun t ↦ if t < y then (((P n).eval t : ℝ) : ℂ) else 0) := by
          ext t
          by_cases ht : t < y
          · by_cases h1 : -1 < t
            · have hy1 : t < 1 := ht.trans hy.2
              simp [Set.indicator, mem_Ioo, ht, h1, hy1]
            · simp [Set.indicator, mem_Ioo, ht, h1]
          · simp [Set.indicator, mem_Ioo, ht]
        rw [heq_fun]
      rw [hq_eq, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases h : t < y <;> simp [F, h]
    have hR : ∫ t : ℝ, ∫ y : ℝ, F (t, y) ∂μY ∂μY =
        -∫ t in (-1 : ℝ)..1, (((P n).eval t : ℝ) : ℂ) * p t := by
      have hzero :
          ∫ t in (-1 : ℝ)..1, (((P n).eval t : ℝ) : ℂ) * (∫ y in (-1 : ℝ)..1, g y) = 0 := by
        rw [intervalIntegral.integral_mul_const,
          intervalIntegral.integral_ofReal (f := fun t ↦ (P n).eval t),
          intervalIntegral_jacobiPoly_succ_eq_zero n, Complex.ofReal_zero, zero_mul]
      rw [← zero_add (-∫ t in (-1 : ℝ)..1, _), ← hzero]
      have hint1 : IntervalIntegrable
          (fun t ↦ (((P n).eval t : ℝ) : ℂ) * ∫ y in (-1 : ℝ)..1, g y) volume (-1) 1 :=
        ((Complex.continuous_ofReal.comp (P n).continuous).mul continuous_const).intervalIntegrable
          _ _
      have hint2 : IntervalIntegrable (fun t ↦ (((P n).eval t : ℝ) : ℂ) * p t) volume (-1) 1 := by
        have hp_cont : ContinuousOn p (Icc (-1) 1) := by
          have hgIcc : IntegrableOn g (uIcc (-1 : ℝ) 1) volume := by
            rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), integrableOn_Icc_iff_integrableOn_Ioo]
            exact hg_int
          simpa [p, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using
            intervalIntegral.continuousOn_primitive_interval hgIcc
        exact (((Complex.continuous_ofReal.comp (P n).continuous).continuousOn.mul hp_cont).mono
          (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])).intervalIntegrable
      rw [← sub_eq_add_neg, ← intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub : (∫ y in (-1 : ℝ)..1, g y) - p t = ∫ y in t..1, g y := by
        have hg_ii : IntervalIntegrable g volume (-1) 1 := hg_l2.intervalIntegrable (by norm_num)
        have ht_mem : t ∈ uIcc (-1 : ℝ) 1 := by
          rw [uIcc_of_le (by norm_num)]; exact Ioo_subset_Icc_self ht
        have h1 : IntervalIntegrable g volume (-1) t :=
          hg_ii.mono_set (uIcc_subset_uIcc_left ht_mem)
        have h2 : IntervalIntegrable g volume t 1 :=
          hg_ii.mono_set (uIcc_subset_uIcc_right ht_mem)
        have had := intervalIntegral.integral_add_adjacent_intervals h1 h2
        dsimp only [p]
        linear_combination -had
      have hy_eq : ∫ y : ℝ, F (t, y) ∂μY = (((P n).eval t : ℝ) : ℂ) * ∫ y in t..1, g y := by
        rw [intervalIntegral.integral_of_le (by linarith [ht.2] : t ≤ 1),
          integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
        change ∫ y in Ioo (-1 : ℝ) 1, F (t, y) =
          ∫ y in Ioo t 1, (((P n).eval t : ℝ) : ℂ) * g y
        rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
        have heq_fun : (Ioo (-1 : ℝ) 1).indicator (fun y ↦ F (t, y)) =
            (Ioo t 1).indicator (fun y ↦ (((P n).eval t : ℝ) : ℂ) * g y) := by
          ext y
          by_cases hty : t < y
          · by_cases hy1 : y < 1
            · have hy_left : -1 < y := ht.1.trans hty
              simp [Set.indicator, F, mem_Ioo, hty, hy1, hy_left]
            · simp [Set.indicator, F, mem_Ioo, hty, hy1]
          · simp [Set.indicator, F, mem_Ioo, hty]
        rw [heq_fun]
      rw [hy_eq, ← hsub, mul_sub]
    exact hL.trans ((integral_prod_symm F hF_int).symm.trans ((integral_prod F hF_int).trans hR))
  have horth_succ (n : ℕ) :
      ∫ y in (-1 : ℝ)..1, (f y - p y) * (((P n).eval y : ℝ) : ℂ) = 0 := by
    have heq := (hq_ibp n).symm.trans (hp_fubini n)
    have hsub : -∫ y in (-1 : ℝ)..1, (((P n).eval y : ℝ) : ℂ) * f y =
        -∫ t in (-1 : ℝ)..1, (((P n).eval t : ℝ) : ℂ) * p t := heq
    have hint_f : IntervalIntegrable (fun y ↦ f y * (((P n).eval y : ℝ) : ℂ)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact (Lp.memLp (stripRealFourierLI (Wkp.value (k + 1) u) ξ)).integrable_mul
        (memLp_continuous_Ioo (Complex.continuous_ofReal.comp (P n).continuous))
    have hp_h1 : TauCeti.IsInH1Interval (-1) 1 p ∧ deriv p =ᵐ[μY] g :=
      isInH1Interval_integral_left hg_l2
    have hint_p : IntervalIntegrable (fun y ↦ p y * (((P n).eval y : ℝ) : ℂ)) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact (TauCeti.isInL2Interval_iff.1 hp_h1.1.isInL2Interval).integrable_mul
        (memLp_continuous_Ioo (Complex.continuous_ofReal.comp (P n).continuous))
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub hint_f hint_p]
    have hflip : ∀ h : ℝ → ℂ,
        ∫ y in (-1 : ℝ)..1, h y * (((P n).eval y : ℝ) : ℂ) =
          ∫ y in (-1 : ℝ)..1, (((P n).eval y : ℝ) : ℂ) * h y := fun h ↦
      intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hflip f, hflip p]
    linear_combination -hsub
  let hp_h1 := isInH1Interval_integral_left hg_l2
  let c : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, (f y - p y)
  let w : ℝ → ℂ := fun y ↦ p y + c
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 w :=
    hp_h1.1.add (TauCeti.isInH1Interval_const (-1) 1 c)
  have hdw : deriv w =ᵐ[μY] g := by
    have h1 := deriv_add_ae_on_Ioo hp_h1.1 (TauCeti.isInH1Interval_const (-1) 1 c)
    filter_upwards [h1, hp_h1.2] with y hy1 hy2
    change deriv (p + fun _ ↦ c) y = _ at hy1
    rw [show w = p + fun _ ↦ c from rfl, hy1, Pi.add_apply, deriv_const, add_zero, hy2]
  have horth_all (m : ℕ) :
      ∫ y in (-1 : ℝ)..1, (f y - w y) * (((Polynomial.jacobiPoly ℝ 0 0 m).eval y : ℝ) : ℂ) = 0 := by
    have hint_f : IntervalIntegrable f volume (-1) 1 :=
      hf_l2.intervalIntegrable (by norm_num)
    have hint_p : IntervalIntegrable p volume (-1) 1 :=
      hp_h1.1.isInL2Interval.intervalIntegrable (by norm_num)
    cases m with
    | zero =>
      simp only [Polynomial.jacobiPoly_zero, Polynomial.eval_one, Complex.ofReal_one, mul_one]
      have hsp : (fun y ↦ f y - w y) = fun y ↦ (f y - p y) - c :=
        funext fun y ↦ by dsimp [w]; ring
      simp_rw [hsp]
      rw [intervalIntegral.integral_sub (hint_f.sub hint_p) intervalIntegrable_const,
        intervalIntegral.integral_const,
        show (1 - (-1 : ℝ)) • c = (2 : ℂ) * c from by rw [Complex.real_smul]; norm_num]
      simp only [c]; ring
    | succ n =>
      have hint_sub : IntervalIntegrable
          (fun y ↦ (f y - p y) * (((P n).eval y : ℝ) : ℂ)) volume (-1) 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
        exact ((Lp.memLp (stripRealFourierLI (Wkp.value (k + 1) u) ξ)).sub
          (TauCeti.isInL2Interval_iff.1 hp_h1.1.isInL2Interval)).integrable_mul
          (memLp_continuous_Ioo (Complex.continuous_ofReal.comp (P n).continuous))
      have hint_c : IntervalIntegrable
          (fun y ↦ c * (((P n).eval y : ℝ) : ℂ)) volume (-1) 1 :=
        (continuous_const.mul (Complex.continuous_ofReal.comp (P n).continuous)).intervalIntegrable
          _ _
      have hsp : (fun y ↦ (f y - w y) * (((P n).eval y : ℝ) : ℂ)) =
          fun y ↦ (f y - p y) * (((P n).eval y : ℝ) : ℂ) - c * (((P n).eval y : ℝ) : ℂ) :=
        funext fun y ↦ by dsimp [w]; ring
      change ∫ y in (-1 : ℝ)..1, (f y - w y) * (((P n).eval y : ℝ) : ℂ) = 0
      simp_rw [hsp]
      rw [intervalIntegral.integral_sub hint_sub hint_c, horth_succ n, zero_sub,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal (f := fun y ↦ (P n).eval y),
        intervalIntegral_jacobiPoly_succ_eq_zero n, Complex.ofReal_zero, mul_zero, neg_zero]
  have hcomp_zero {F : ℂ → ℝ} (hF_cont : Continuous F) (hbound : ∀ z : ℂ, |F z| ≤ ‖z‖)
      (hint_F : ∀ m : ℕ, ∫ y in (-1 : ℝ)..1,
        F (f y - w y) * (Polynomial.jacobiPoly ℝ 0 0 m).eval y = 0) :
      (fun y ↦ F (f y - w y)) =ᵐ[μY] 0 := by
    have hdiff_l2 : MemLp (fun y ↦ f y - w y) 2 μY :=
      (Lp.memLp (stripRealFourierLI (Wkp.value (k + 1) u) ξ)).sub
        (TauCeti.isInL2Interval_iff.1 hw_h1.isInL2Interval)
    have hm : MemLp (fun y ↦ F (f y - w y)) 2 (Polynomial.jacobiMeasure 0 0) := by
      have haesm := hF_cont.comp_aestronglyMeasurable hdiff_l2.aestronglyMeasurable
      rw [Polynomial.memLp_two_jacobiMeasure_iff 0 0 haesm]
      have hsq : IntegrableOn (fun y : ℝ ↦ ‖f y - w y‖ ^ 2) (Ioo (-1 : ℝ) 1) volume :=
        hdiff_l2.integrable_norm_pow two_ne_zero
      have hw1 : (fun y ↦ Polynomial.jacobiWeight 0 0 y * F (f y - w y) ^ 2) =
          fun y ↦ F (f y - w y) ^ 2 := by ext y; simp [Polynomial.jacobiWeight_def]
      rw [hw1]
      refine hsq.mono' (haesm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      rw [Real.norm_eq_abs, abs_sq, ← sq_abs (F _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2
    exact Polynomial.ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (-1 : ℝ) < 0) hm fun m ↦ by
        simpa [Polynomial.jacobiWeight_def] using hint_F m
  have hproj (L : ℂ →L[ℝ] ℝ) (hLbd : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      (fun y ↦ L (f y - w y)) =ᵐ[μY] 0 := hcomp_zero L.continuous hLbd fun m ↦ by
    have hint_m : IntervalIntegrable
        (fun y ↦ (f y - w y) * (((Polynomial.jacobiPoly ℝ 0 0 m).eval y : ℝ) : ℂ))
        volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact ((Lp.memLp (stripRealFourierLI (Wkp.value (k + 1) u) ξ)).sub
        (TauCeti.isInL2Interval_iff.1 hw_h1.isInL2Interval)).integrable_mul
        (memLp_continuous_Ioo
          (Complex.continuous_ofReal.comp (Polynomial.jacobiPoly ℝ 0 0 m).continuous))
    have hc := congrArg L (horth_all m)
    rw [map_zero, ← L.intervalIntegral_comp_comm hint_m] at hc
    exact (intervalIntegral.integral_congr fun y _ ↦ by
      rw [mul_comm, ← Complex.real_smul, L.map_smul, smul_eq_mul, mul_comm]).symm.trans hc
  have hw_ae : w =ᵐ[μY] f := by
    filter_upwards [hproj Complex.reCLM Complex.abs_re_le_norm,
      hproj Complex.imCLM Complex.abs_im_le_norm] with y hre him
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    have hz : f y - w y = 0 := by
      rw [← Complex.re_add_im (f y - w y), hre, him]; simp
    exact (sub_eq_zero.1 hz).symm
  exact ⟨w, hw_h1, hw_ae, hdw⟩

/-- For any zero-boundary Sobolev function `u ∈ W_0^{k+1, 2}(S)`, almost every horizontal
Fourier mode `stripRealFourierLI (Wkp.value (k + 1) u) ξ` admits an `H₀¹(-1, 1; ℂ)` representative
in `H1ZeroComplex`. -/
theorem exists_h1Zero_stripRealFourierLI_ae (k : ℕ) (u : Wkp volume channelStrip 2 (k + 1))
    (hu : u ∈ wkp0Submodule volume channelStrip 2 (k + 1)) :
    ∀ᵐ ξ : ℝ ∂volume, ∃ w : H1ZeroComplex,
      w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value (k + 1) u) ξ : ℝ → ℂ) ∧
      deriv w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value k (partYL k u)) ξ : ℝ → ℂ) := by
  let constOneL2 : CrossSectionL2 :=
    (memLp_continuous_Ioo continuous_const).toLp (fun _ : ℝ ↦ (1 : ℂ))
  let coordL2 : CrossSectionL2 :=
    (memLp_continuous_Ioo Complex.continuous_ofReal).toLp (fun y : ℝ ↦ (y : ℂ))
  let Fmap : Wkp volume channelStrip 2 (k + 1) →L[ℝ] Lp (α := ℝ) CrossSectionL2 2 volume :=
    (stripRealFourierLI.toContinuousLinearMap).comp (Wkp.valueL (k + 1))
  let Gmap : Wkp volume channelStrip 2 (k + 1) →L[ℝ] Lp (α := ℝ) CrossSectionL2 2 volume :=
    (stripRealFourierLI.toContinuousLinearMap).comp ((Wkp.valueL k).comp (partYL k))
  let Ψ₁ : Wkp volume channelStrip 2 (k + 1) →L[ℝ] Lp (α := ℝ) ℂ 2 volume :=
    ((innerSL ℂ constOneL2).compLpL 2 volume |>.restrictScalars ℝ).comp Gmap
  let Ψ₂ : Wkp volume channelStrip 2 (k + 1) →L[ℝ] Lp (α := ℝ) ℂ 2 volume :=
    ((innerSL ℂ coordL2).compLpL 2 volume |>.restrictScalars ℝ).comp Gmap +
      ((innerSL ℂ constOneL2).compLpL 2 volume |>.restrictScalars ℝ).comp Fmap
  have hpair_prod (φ : 𝓓(channelStrip, ℝ)) (Φ : SchwartzMap ℝ ℂ)
      {g0 : ℝ → ℂ} (hg0_cont : Continuous g0) :
      ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪(memLp_continuous_Ioo hg0_cont).toLp g0,
            stripRealFourierLI (testFunctionLp (mu := volume) 2 φ) ξ⟫_ℂ =
        ∫ p, star (Φ (p 0) * g0 (p 1)) * ((φ : _ → ℝ) p : ℂ) ∂μStrip := by
    let gL2 : CrossSectionL2 := (memLp_continuous_Ioo hg0_cont).toLp g0
    rw [stripRealFourierLI_def, inner_stripFourierEquiv_integrableProd _ Φ.integrable
      (Φ.memLp 2 volume) gL2]
    have hg_ae := measurePreserving_prodToStripEquivF_symm.quasiMeasurePreserving
      |>.tendsto_ae.eventually
      ((Measure.quasiMeasurePreserving_snd (α := ℝ) (μ := volume)).tendsto_ae.eventually
        (memLp_continuous_Ioo hg0_cont).coeFn_toLp)
    refine integral_congr_ae ?_
    filter_upwards [hg_ae, coeFn_realStripToComplexLI (testFunctionLp (mu := volume) 2 φ),
      (testFunctionLp_apply_ae (mu := volume) 2 φ)] with p h1 h2 h3
    have h1' : (gL2 : ℝ → ℂ) (p 1) = g0 (p 1) := h1
    have h2' : (realStripToComplexLI (testFunctionLp (mu := volume) 2 φ) : _ → ℂ) p =
        ((testFunctionLp (mu := volume) 2 φ : _ → ℝ) p : ℂ) := h2
    rw [h1', h2', h3]
  have hΨ₁_zero : Ψ₁ u = 0 := by
    refine wkp0Submodule_subset_of_isClosed (k + 1)
      (isClosed_eq Ψ₁.continuous continuous_const) (fun φ ↦ ?_) hu
    rw [mem_ofPred_eq]
    apply Lp.ext
    refine (ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero ?_ fun Φ ↦ ?_).trans
      (Lp.coeFn_zero ℂ 2 volume).symm
    · exact (Lp.memLp _).locallyIntegrable one_le_two
    let uφ : Wkp volume channelStrip 2 (k + 1) :=
      Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ
    let dφ : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
    have hd_val : Wkp.value k (partYL k uφ) = testFunctionLp (mu := volume) 2 dφ := by
      rw [partYL_def, wkpLineDerivL_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]
    have hcongr : ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (Ψ₁ uφ : ℝ → ℂ) ξ =
        ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪constOneL2, stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) ξ⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [(innerSL ℂ constOneL2).coeFn_compLpL (Gmap uφ)] with ξ hξ
      have hG : Gmap uφ = stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) := by
        simp [Gmap, Wkp.valueL_apply, hd_val]
      rw [← hG]
      exact congrArg (fun z ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) * z) hξ
    rw [hcongr, hpair_prod dφ Φ continuous_const]
    have hmp := measurePreserving_prodToStripEquivF
    have hint_strip : Integrable (fun p : EuclideanSpace ℝ (Fin 2) ↦
        star (Φ (p 0) * (1 : ℂ)) * ((dφ : _ → ℝ) p : ℂ)) μStrip := by
      have hcpt : HasCompactSupport (fun p : EuclideanSpace ℝ (Fin 2) ↦
          star (Φ (p 0) * (1 : ℂ)) * ((dφ : _ → ℝ) p : ℂ)) :=
        (dφ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
      exact ((Continuous.mul
        ((Φ.continuous.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).mul
          continuous_const |>.star)
        (Complex.continuous_ofReal.comp dφ.contDiff.continuous)).integrable_of_hasCompactSupport
          hcpt).integrableOn
    rw [← hmp.integral_comp' (g := fun p ↦ star (Φ (p 0) * (1 : ℂ)) * ((dφ : _ → ℝ) p : ℂ))]
    have hprod_int : Integrable (fun q : ℝ × ℝ ↦
        star (Φ q.1 * (1 : ℂ)) * ((dφ : _ → ℝ) (pt2D q.1 q.2) : ℂ)) (volume.prod μY) := by
      have h1 : Integrable (fun q : ℝ × ℝ ↦ (fun p ↦ star (Φ (p 0) * (1 : ℂ)) *
          ((dφ : _ → ℝ) p : ℂ)) (prodToStripEquivF q)) (volume.prod μY) :=
        hmp.integrable_comp_of_integrable hint_strip
      refine h1.congr (.of_forall fun q ↦ ?_)
      simp only [prodToStripEquivF_apply, pt2D_zero]
    rw [show (fun q : ℝ × ℝ ↦ (fun p ↦ star (Φ (p 0) * (1 : ℂ)) * ((dφ : _ → ℝ) p : ℂ))
        (prodToStripEquivF q)) = fun q : ℝ × ℝ ↦
        star (Φ q.1 * (1 : ℂ)) * ((dφ : _ → ℝ) (pt2D q.1 q.2) : ℂ) from
      funext fun q ↦ by simp only [prodToStripEquivF_apply, pt2D_zero]]
    rw [integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    change ∫ y : ℝ, star (Φ x * (1 : ℂ)) * ((dφ : _ → ℝ) (pt2D x y) : ℂ) ∂μY = 0
    rw [integral_const_mul]
    have hy0 : ∫ y : ℝ, ((dφ : _ → ℝ) (pt2D x y) : ℂ) ∂μY = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_ofReal]
      have hline : (fun t : ℝ ↦ pt2D x t) = fun t ↦ pt2D x 0 + t • eY := by
        ext t i; fin_cases i <;> simp [pt2D_zero, pt2D_one, eY_zero, eY_one]
      have hd : ∀ y ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D x t)) ((dφ : _ → ℝ) (pt2D x y)) y :=
        fun y _ ↦ by
        rw [show (dφ : _ → ℝ) (pt2D x y) = lineDeriv ℝ (φ : _ → ℝ) (pt2D x y) eY from
            congrFun (TestFunction.coe_lineDerivCLM φ eY) (pt2D x y),
          (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
        have hpt : HasDerivAt (fun t : ℝ ↦ pt2D x t) eY y := by
          rw [hline]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (pt2D x 0)
        exact (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hpt
      have hcont_line : Continuous (fun y : ℝ ↦ pt2D x y) := by
        rw [hline]; fun_prop
      have hi : IntervalIntegrable (fun y ↦ (dφ : _ → ℝ) (pt2D x y)) volume (-1) 1 :=
        (dφ.contDiff.continuous.comp hcont_line).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      have hbd (y : ℝ) (hy : |y| = 1) : (φ : _ → ℝ) (pt2D x y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have h := φ.tsupport_subset hm
          rw [SetLike.mem_coe, mem_channelStrip_iff] at h
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hy with rfl | rfl <;> simp at h
      rw [hbd 1 (by norm_num), hbd (-1) (by norm_num), sub_self, Complex.ofReal_zero]
    rw [hy0, mul_zero]
  have hΨ₂_zero : Ψ₂ u = 0 := by
    refine wkp0Submodule_subset_of_isClosed (k + 1)
      (isClosed_eq Ψ₂.continuous continuous_const) (fun φ ↦ ?_) hu
    rw [mem_ofPred_eq]
    apply Lp.ext
    refine (ae_eq_zero_of_forall_schwartz_bochnerFourier_mul_eq_zero ?_ fun Φ ↦ ?_).trans
      (Lp.coeFn_zero ℂ 2 volume).symm
    · exact (Lp.memLp _).locallyIntegrable one_le_two
    let uφ : Wkp volume channelStrip 2 (k + 1) :=
      Wkp.ofTestFunctionₗ (mu := volume) (p := 2) (k + 1) φ
    let dφ : 𝓓(channelStrip, ℝ) := TestFunction.lineDerivCLM ℝ eY φ
    have hF_val : Fmap uφ = stripRealFourierLI (testFunctionLp (mu := volume) 2 φ) := by
      dsimp only [Fmap]
      rw [ContinuousLinearMap.comp_apply, Wkp.valueL_apply, Wkp.value_ofTestFunctionₗ]; rfl
    have hG_val : Gmap uφ = stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) := by
      dsimp only [Gmap]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Wkp.valueL_apply,
        partYL_def, wkpLineDerivL_ofTestFunctionₗ, Wkp.value_ofTestFunctionₗ]; rfl
    let A := ((innerSL ℂ coordL2).compLpL 2 volume) (Gmap uφ)
    let B := ((innerSL ℂ constOneL2).compLpL 2 volume) (Fmap uφ)
    have hiA : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (A : ℝ → ℂ) ξ)
        volume :=
      (Φ.integrable.memLp_bochnerFourier_two (Φ.memLp 2 volume)).star.integrable_mul (Lp.memLp A)
    have hiB : Integrable (fun ξ : ℝ ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (B : ℝ → ℂ) ξ)
        volume :=
      (Φ.integrable.memLp_bochnerFourier_two (Φ.memLp 2 volume)).star.integrable_mul (Lp.memLp B)
    have hsplit : ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (Ψ₂ uφ : ℝ → ℂ) ξ =
        (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪coordL2, stripRealFourierLI (testFunctionLp (mu := volume) 2 dφ) ξ⟫_ℂ) +
        ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) *
          ⟪constOneL2, stripRealFourierLI (testFunctionLp (mu := volume) 2 φ) ξ⟫_ℂ := by
      have hcoe : (Ψ₂ uφ : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ (A : ℝ → ℂ) ξ + (B : ℝ → ℂ) ξ :=
        Lp.coeFn_add A B
      have h1 : ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (Ψ₂ uφ : ℝ → ℂ) ξ =
          (∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (A : ℝ → ℂ) ξ) +
          ∫ ξ : ℝ, star (bochnerFourier (Φ : ℝ → ℂ) ξ) * (B : ℝ → ℂ) ξ := by
        rw [← integral_add hiA hiB]
        refine integral_congr_ae ?_
        filter_upwards [hcoe] with ξ hξ
        rw [hξ, mul_add]
      rw [h1]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [(innerSL ℂ coordL2).coeFn_compLpL (Gmap uφ)] with ξ hξ
        rw [← hG_val]
        exact congrArg (fun z ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) * z) hξ
      · refine integral_congr_ae ?_
        filter_upwards [(innerSL ℂ constOneL2).coeFn_compLpL (Fmap uφ)] with ξ hξ
        rw [← hF_val]
        exact congrArg (fun z ↦ star (bochnerFourier (Φ : ℝ → ℂ) ξ) * z) hξ
    rw [hsplit, hpair_prod dφ Φ Complex.continuous_ofReal, hpair_prod φ Φ continuous_const]
    have hmp := measurePreserving_prodToStripEquivF
    let I₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
      star (Φ (p 0) * (p 1 : ℂ)) * ((dφ : _ → ℝ) p : ℂ)
    let I₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
      star (Φ (p 0) * (1 : ℂ)) * ((φ : _ → ℝ) p : ℂ)
    have hint1 : Integrable I₁ μStrip :=
      ((Continuous.mul ((Φ.continuous.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).mul
        (Complex.continuous_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous) |>.star)
        (Complex.continuous_ofReal.comp dφ.contDiff.continuous)).integrable_of_hasCompactSupport
          ((dφ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)).integrableOn
    have hint2 : Integrable I₂ μStrip :=
      ((Continuous.mul ((Φ.continuous.comp (EuclideanSpace.proj (0 : Fin 2)).continuous).mul
        continuous_const |>.star)
        (Complex.continuous_ofReal.comp φ.contDiff.continuous)).integrable_of_hasCompactSupport
          ((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left)).integrableOn
    rw [← hmp.integral_comp' (g := I₁), ← hmp.integral_comp' (g := I₂)]
    have hp1 : Integrable (fun q : ℝ × ℝ ↦ I₁ (pt2D q.1 q.2)) (volume.prod μY) := by
      simpa only [Function.comp_def, prodToStripEquivF_apply] using
        hmp.integrable_comp_of_integrable hint1
    have hp2 : Integrable (fun q : ℝ × ℝ ↦ I₂ (pt2D q.1 q.2)) (volume.prod μY) := by
      simpa only [Function.comp_def, prodToStripEquivF_apply] using
        hmp.integrable_comp_of_integrable hint2
    have hconv (I : EuclideanSpace ℝ (Fin 2) → ℂ) :
        (fun q : ℝ × ℝ ↦ I (prodToStripEquivF q)) = fun q : ℝ × ℝ ↦ I (pt2D q.1 q.2) :=
      funext fun q ↦ by simp only [prodToStripEquivF_apply]
    rw [hconv I₁, hconv I₂, (integral_add hp1 hp2).symm.trans (integral_prod _ (hp1.add hp2))]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    have heq : (fun y : ℝ ↦ I₁ (pt2D x y) + I₂ (pt2D x y)) =
        fun y : ℝ ↦ star (Φ x) *
          ((y * (dφ : _ → ℝ) (pt2D x y) + (φ : _ → ℝ) (pt2D x y) : ℝ) : ℂ) :=
      funext fun y ↦ by
        simp only [I₁, I₂, pt2D_zero, pt2D_one, star_mul', Complex.star_def, Complex.conj_ofReal,
          mul_one, Complex.ofReal_add, Complex.ofReal_mul]
        ring
    change ∫ y : ℝ, (I₁ (pt2D x y) + I₂ (pt2D x y)) ∂μY = 0
    rw [heq, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_ofReal]
    have hline : (fun t : ℝ ↦ pt2D x t) = fun t ↦ pt2D x 0 + t • eY := by
      ext t i; fin_cases i <;> simp [pt2D_zero, pt2D_one, eY_zero, eY_one]
    have hd : ∀ y ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t ↦ t * (φ : _ → ℝ) (pt2D x t))
          (y * (dφ : _ → ℝ) (pt2D x y) + (φ : _ → ℝ) (pt2D x y)) y := fun y _ ↦ by
      have hφ : HasDerivAt (fun t ↦ (φ : _ → ℝ) (pt2D x t)) ((dφ : _ → ℝ) (pt2D x y)) y := by
        rw [show (dφ : _ → ℝ) (pt2D x y) = lineDeriv ℝ (φ : _ → ℝ) (pt2D x y) eY from
            congrFun (TestFunction.coe_lineDerivCLM φ eY) (pt2D x y),
          (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
        have hpt : HasDerivAt (fun t : ℝ ↦ pt2D x t) eY y := by
          rw [hline]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (pt2D x 0)
        exact (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y hpt
      have hmul := (hasDerivAt_id y).fun_mul hφ
      simpa [mul_comm, add_comm] using hmul
    have hcont_line : Continuous (fun y : ℝ ↦ pt2D x y) := by
      rw [hline]; fun_prop
    have hi : IntervalIntegrable (fun y ↦ y * (dφ : _ → ℝ) (pt2D x y) + (φ : _ → ℝ) (pt2D x y))
        volume (-1) 1 :=
      ((continuous_id.mul (dφ.contDiff.continuous.comp hcont_line)).add
        (φ.contDiff.continuous.comp hcont_line)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have hbd (y : ℝ) (hy : |y| = 1) : (φ : _ → ℝ) (pt2D x y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h := φ.tsupport_subset hm
        rw [SetLike.mem_coe, mem_channelStrip_iff] at h
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 hy with rfl | rfl <;> simp at h
    rw [hbd 1 (by norm_num), hbd (-1) (by norm_num), mul_zero, mul_zero, sub_self,
      Complex.ofReal_zero, mul_zero]
  have h1_ae : ∀ᵐ ξ : ℝ ∂volume,
      ⟪constOneL2, stripRealFourierLI (Wkp.value k (partYL k u)) ξ⟫_ℂ = 0 := by
    have hcoe := (Lp.ext_iff.1 hΨ₁_zero).trans (Lp.coeFn_zero ℂ 2 volume)
    have hG : Gmap u = stripRealFourierLI (Wkp.value k (partYL k u)) := by
      dsimp only [Gmap]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.valueL_apply]; rfl
    filter_upwards [hcoe, (innerSL ℂ constOneL2).coeFn_compLpL (Gmap u)] with ξ h1 h2
    rw [← hG]
    exact h2.symm.trans h1
  have h2_ae : ∀ᵐ ξ : ℝ ∂volume,
      ⟪coordL2, stripRealFourierLI (Wkp.value k (partYL k u)) ξ⟫_ℂ +
        ⟪constOneL2, stripRealFourierLI (Wkp.value (k + 1) u) ξ⟫_ℂ = 0 := by
    let A := ((innerSL ℂ coordL2).compLpL 2 volume) (Gmap u)
    let B := ((innerSL ℂ constOneL2).compLpL 2 volume) (Fmap u)
    have hcoe := (Lp.ext_iff.1 hΨ₂_zero).trans (Lp.coeFn_zero ℂ 2 volume)
    have hG : Gmap u = stripRealFourierLI (Wkp.value k (partYL k u)) := by
      dsimp only [Gmap]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Wkp.valueL_apply]; rfl
    have hF : Fmap u = stripRealFourierLI (Wkp.value (k + 1) u) := by
      dsimp only [Fmap]; rw [ContinuousLinearMap.comp_apply, Wkp.valueL_apply]; rfl
    filter_upwards [hcoe, Lp.coeFn_add A B, (innerSL ℂ coordL2).coeFn_compLpL (Gmap u),
      (innerSL ℂ constOneL2).coeFn_compLpL (Fmap u)] with ξ h1 h2 h3 h4
    have h1' : ((A + B : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = 0 := h1
    have h2' : ((A + B : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) ξ = (A : ℝ → ℂ) ξ + (B : ℝ → ℂ) ξ := h2
    have h3' : (A : ℝ → ℂ) ξ = ⟪coordL2, (Gmap u : ℝ → CrossSectionL2) ξ⟫_ℂ := h3
    have h4' : (B : ℝ → ℂ) ξ = ⟪constOneL2, (Fmap u : ℝ → CrossSectionL2) ξ⟫_ℂ := h4
    rw [← hG, ← hF, ← h3', ← h4']
    exact h2'.symm.trans h1'
  filter_upwards [exists_h1_stripRealFourierLI_ae k u, h1_ae, h2_ae] with ξ hw h1 h2
  rcases hw with ⟨w0, hw0_h1, hw0_ae, hdw0_ae⟩
  have hint1 : ∫ y in (-1 : ℝ)..1, deriv w0 y = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hdw0_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [← h1, L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hcc : Continuous (fun _ : ℝ ↦ (1 : ℂ)) := continuous_const
    filter_upwards [(memLp_continuous_Ioo hcc).coeFn_toLp] with y hy
    rw [RCLike.inner_apply', show (constOneL2 : ℝ → ℂ) y = 1 from hy, map_one, one_mul]
  have hsub_bd : w0 1 - w0 (-1) = 0 := by
    rw [← hw0_h1.integral_deriv_eq_sub ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩]
    exact hint1
  have hcoord_eq :
      ⟪coordL2, stripRealFourierLI (Wkp.value k (partYL k u)) ξ⟫_ℂ =
        ∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv w0 y := by
    rw [L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_continuous_Ioo Complex.continuous_ofReal).coeFn_toLp,
      hdw0_ae] with y hy1 hy2
    rw [RCLike.inner_apply', show (coordL2 : ℝ → ℂ) y = (y : ℂ) from hy1,
      Complex.conj_ofReal, hy2]
  have hconst_eq :
      ⟪constOneL2, stripRealFourierLI (Wkp.value (k + 1) u) ξ⟫_ℂ =
        ∫ y in (-1 : ℝ)..1, w0 y := by
    rw [L2.inner_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hcc : Continuous (fun _ : ℝ ↦ (1 : ℂ)) := continuous_const
    filter_upwards [(memLp_continuous_Ioo hcc).coeFn_toLp, hw0_ae] with y hy1 hy2
    rw [RCLike.inner_apply', show (constOneL2 : ℝ → ℂ) y = 1 from hy1, map_one, one_mul, hy2]
  have hibp := hw0_h1.hasWeakLineDerivOn_deriv.integral_deriv_smul_eq_sub
    (TauCeti.IsInL2Interval.integrableOn (TauCeti.isInL2Interval_iff.2 hw0_h1.memLp_deriv))
    hw0_h1.continuousOn EventuallyEq.rfl (by norm_num : (-1 : ℝ) ≤ 1) (φ := id) contDiff_id
  have hid_d : ∀ t : ℝ, deriv (id : ℝ → ℝ) t = 1 := fun t ↦ congrFun deriv_id'' t
  simp_rw [hid_d] at hibp
  simp only [id_eq, Complex.real_smul, Complex.ofReal_one, one_mul,
    Complex.ofReal_neg, neg_mul] at hibp
  have hadd_bd : w0 1 + w0 (-1) = 0 := by
    rw [hcoord_eq, hconst_eq] at h2
    have hsum : w0 1 + w0 (-1) =
        (∫ y in (-1 : ℝ)..1, (y : ℂ) * deriv w0 y) + ∫ y in (-1 : ℝ)..1, w0 y := by
      linear_combination -hibp
    exact hsum.trans h2
  have hw0_pos : w0 1 = 0 := by
    have h2z : (2 : ℂ) * w0 1 = 0 := by linear_combination hadd_bd + hsub_bd
    exact (mul_eq_zero.1 h2z).resolve_left (by norm_num)
  have hw0_neg : w0 (-1) = 0 := by linear_combination hadd_bd - hw0_pos
  let wFun : ℝ → ℂ := fun y ↦ if y ∈ Icc (-1 : ℝ) 1 then w0 y else 0
  have hwFun_eq : EqOn w0 wFun (Icc (-1 : ℝ) 1) :=
    fun y hy ↦ (ite_eq_left_of_eq_true _ _ (eq_true hy)).symm
  have hwFun_ae : w0 =ᵐ[μY] wFun := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ hwFun_eq (Ioo_subset_Icc_self hy)
  have hwFun_h1 : TauCeti.IsInH1Interval (-1) 1 wFun := by
    obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 hw0_h1
    exact TauCeti.isInH1Interval_iff.2
      ⟨hcu.congr hwFun_eq.symm, u', hwd.congr_ae hwFun_ae, hlp⟩
  have hwFun_h1z : TauCeti.IsInH1ZeroInterval (-1) 1 wFun :=
    TauCeti.isInH1ZeroInterval_iff.2 ⟨hwFun_h1,
      by simp [wFun, hw0_neg],
      by simp [wFun, hw0_pos]⟩
  refine ⟨⟨wFun, hwFun_h1z, fun y hy ↦ ite_eq_right_of_eq_false _ _ (eq_false hy)⟩,
    hwFun_ae.symm.trans hw0_ae, ?_⟩
  have hdw_eq : deriv wFun =ᵐ[μY] deriv w0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        (hwFun_eq (Ioo_subset_Icc_self ht)).symm
  exact hdw_eq.trans hdw0_ae

private theorem partYL_zero_lowerOrder (u : Wkp volume channelStrip 2 2) :
    partYL 0 (Wkp.lowerOrder 1 u) = Wkp.lowerOrder 0 (partYL 1 u) := by
  apply Wkp.ext 0; apply Lp.ext
  have h1 : HasWeakLineDerivOn volume channelStrip (Wkp.value 2 u)
      (Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 u))) eY := by
    have hw := hasWeakLineDerivOn_wkpLineDerivL eY 0 (Wkp.lowerOrder 1 u)
    rw [← partYL_def, ← Wkp.value_succ 1 u] at hw
    exact hw
  have h2 : HasWeakLineDerivOn volume channelStrip (Wkp.value 2 u)
      (Wkp.value 0 (Wkp.lowerOrder 0 (partYL 1 u))) eY := by
    have hw := hasWeakLineDerivOn_wkpLineDerivL eY 1 u
    rw [← partYL_def, Wkp.value_succ 0 (partYL 1 u)] at hw
    exact hw
  exact h1.ae_eq h2

/-- If `u ∈ W^{2, 2}(S)` satisfies `u ∈ H₀¹(S)` and `∂_y u ∈ H₀¹(S)`, then almost every
horizontal Fourier mode `stripRealFourierLI (Wkp.value 2 u) ξ` admits an `H₀²(-1, 1; ℂ)`
representative in `H2ZeroComplex` whose first and second derivatives agree almost everywhere with
`stripRealFourierLI (Wkp.value 1 (partYL 1 u)) ξ` and
`stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 u))) ξ`. -/
theorem exists_h2Zero_stripRealFourierLI_ae (u : Wkp volume channelStrip 2 2)
    (hu : Wkp.lowerOrder 1 u ∈ wkp0Submodule volume channelStrip 2 1)
    (huy : partYL 1 u ∈ wkp0Submodule volume channelStrip 2 1) :
    ∀ᵐ ξ : ℝ ∂volume, ∃ w : H2ZeroComplex,
      w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 2 u) ξ : ℝ → ℂ) ∧
      deriv w.1 =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 1 (partYL 1 u)) ξ : ℝ → ℂ) ∧
      deriv (deriv w.1) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        (stripRealFourierLI (Wkp.value 0 (partYL 0 (partYL 1 u))) ξ : ℝ → ℂ) := by
  have hw1 := exists_h1Zero_stripRealFourierLI_ae 0 (Wkp.lowerOrder 1 u) hu
  have hw2 := exists_h1Zero_stripRealFourierLI_ae 0 (partYL 1 u) huy
  filter_upwards [hw1, hw2] with ξ hξ1 hξ2
  rcases hξ1 with ⟨w₁, hw₁_ae, hdw₁_ae⟩
  rcases hξ2 with ⟨w₂, hw₂_ae, hdw₂_ae⟩
  have hval1 : Wkp.value (0 + 1) (Wkp.lowerOrder 1 u) = Wkp.value 2 u := (Wkp.value_succ 1 u).symm
  have hval2 : Wkp.value 0 (partYL 0 (Wkp.lowerOrder 1 u)) = Wkp.value 1 (partYL 1 u) := by
    rw [partYL_zero_lowerOrder u, ← Wkp.value_succ 0 (partYL 1 u)]
  rw [hval1] at hw₁_ae
  rw [hval2] at hdw₁_ae
  have hd_eq : w₂.1 =ᵐ[μY] deriv w₁.1 := hw₂_ae.trans hdw₁_ae.symm
  obtain ⟨hw₁_h2, hdw_eq⟩ := isInH2Interval_of_deriv_ae_eq
    w₁.2.isInH1Interval w₂.2.isInH1Interval hd_eq
  have hw₁_h2z : IsInH2ZeroInterval w₁.1 :=
    ⟨hw₁_h2, w₁.2.left_eq_zero, w₁.2.right_eq_zero,
      (hdw_eq ⟨le_rfl, by norm_num⟩).trans w₂.2.left_eq_zero,
      (hdw_eq ⟨by norm_num, le_rfl⟩).trans w₂.2.right_eq_zero⟩
  have hdd_eq : deriv (deriv w₁.1) =ᵐ[μY] deriv w₂.1 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by
      have hloc1 : derivWithin w₁.1 (Icc (-1 : ℝ) 1) =ᶠ[𝓝 y] deriv w₁.1 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          derivWithin_of_mem_nhds
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
      have hloc2 : derivWithin w₁.1 (Icc (-1 : ℝ) 1) =ᶠ[𝓝 y] w₂.1 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
          hdw_eq (Ioo_subset_Icc_self ht)
      exact (hloc1.symm.trans hloc2).deriv_eq
  exact ⟨⟨w₁.1, hw₁_h2z, w₁.3⟩, hw₁_ae, hdw₁_ae, hdd_eq.trans hdw₂_ae⟩

end ForwardFourierRegularity

end TauCeti.PDE.ChannelStokes
