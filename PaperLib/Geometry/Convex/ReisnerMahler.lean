module

public import PaperLib.Geometry.Convex.ProjectionZonoid
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference

import PaperLib.Geometry.Convex.PolarSection
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Concave Slice Moments and Reisner's Mahler Volume Bound for Zonoids

This module proves the one-dimensional $p$-concave slice moment inequality and its geometric
hyperplane-section form on origin-symmetric convex bodies, establishes the layer-cake Minkowski
gauge integral identity and $\mathrm{GL}$ invariance of Mahler volume, and proves Reisner's lower
bound $\mathcal{M}(Z) \ge 4^n / n!$ for full-dimensional zonoids together with equality on all
invertible linear images of $[-1, 1]^n$.

## Main declarations

- `Convex.integral_mul_le_of_concaveOn_rpow`,
  `ConvexBody.integral_abs_inner_le_of_isOriginSymmetric`: the one-dimensional $p$-concave slice
  moment inequality and its geometric consequence on origin-symmetric convex bodies.
- `ConvexBody.integral_gauge_eq_div_add_one_mul_volume_real`: layer-cake gauge integral identity
  $\int_K g_K(x)\,dx = \frac{n}{n + 1}\mathrm{vol}(K)$.
- `ConvexBody.mahlerVolume_map_continuousLinearEquiv_self`,
  `ConvexBody.mahlerVolume_map_cle`: $\mathrm{GL}$ invariance of Mahler volume.
- `ConvexBody.four_pow_div_factorial_le_mahlerVolume_of_isOriginSymmetricZonotope`,
  `ConvexBody.four_pow_div_factorial_le_mahlerVolume_of_isCenteredZonoid`: Reisner's Mahler volume
  bound $\mathcal{M}(Z) \ge 4^n / n!$ for full-dimensional origin-symmetric zonotopes and zonoids.
- `ConvexBody.mahlerVolume_map_euclideanUnitCube_eq`,
  `ConvexBody.euclideanUnitCube_two_witness`: cube equality $\mathcal{M}(T([-1, 1]^n)) = 4^n / n!$
  under any invertible continuous linear equivalence $T$, and planar witness attaining $8$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Submodule Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

/-! ### Section 1: Concave Slice Moment Inequality -/

section ConcaveSliceMoment

/-- **One-dimensional $p$-concave slice moment inequality**: for $p \ge 1$, $M > 0$, and an
integrable nonnegative function $f \colon [0, M] \to [0, \infty)$ with $f(0) > 0$ such that
$f^{1/p}$ is concave on $[0, M]$, setting $I = \int_0^M f(t)\,dt$ we have
$\int_0^M t\,f(t)\,dt \le \frac{p + 1}{p + 2} \frac{I^2}{f(0)}$. -/
theorem Convex.integral_mul_le_of_concaveOn_rpow {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} (hf_nonneg : ∀ t ∈ Set.Icc 0 M, 0 ≤ f t) (hf0 : 0 < f 0)
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 M) (fun t ↦ (f t) ^ ((p : ℝ)⁻¹)))
    (hf_int : IntegrableOn f (Set.Icc 0 M)) :
    (∫ t in (0 : ℝ)..M, t * f t) ≤
      ((p : ℝ) + 1) / ((p : ℝ) + 2) * (∫ t in (0 : ℝ)..M, f t) ^ 2 / f 0 := by
  set I : ℝ := ∫ t in (0 : ℝ)..M, f t
  have hI_nonneg : 0 ≤ I := intervalIntegral.integral_nonneg hM.le fun t ht ↦ hf_nonneg t ht
  have hint_t : IntegrableOn (fun t ↦ t * f t) (Set.Icc 0 M) := hf_int.bdd_mul
    aestronglyMeasurable_id (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  rcases hI_nonneg.eq_or_lt with hI0 | hI_pos
  · have hae : f =ᵐ[volume.restrict (Set.Icc 0 M)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Icc hf_nonneg)
        hf_int).mp (by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM.le]
          exact hI0.symm)
    rw [intervalIntegral.integral_of_le hM.le, ← integral_Icc_eq_integral_Ioc,
      integral_congr_ae (hae.mono fun t ht ↦ by rw [show f t = 0 from ht, mul_zero]),
      integral_zero, ← hI0]; positivity
  let L : ℝ := ((p : ℝ) + 1) * I / f 0
  have hL : 0 < L := div_pos (mul_pos (by positivity) hI_pos) hf0
  let F : ℝ → ℝ := (Set.Icc 0 M).indicator f
  let f₀ : ℝ → ℝ := (Set.Icc 0 L).indicator (fun t ↦ f 0 * (1 - t / L) ^ p)
  have hF_int : IntegrableOn F (Set.Ici 0) :=
    (hf_int.integrable_indicator measurableSet_Icc).integrableOn
  have htF_int : IntegrableOn (fun t ↦ t * F t) (Set.Ici 0) := by
    rw [show (fun t ↦ t * F t) = (Set.Icc 0 M).indicator (fun t ↦ t * f t) by
      ext t; simp [F, Set.indicator_apply]]
    exact (hint_t.integrable_indicator measurableSet_Icc).integrableOn
  have hf₀_int : IntegrableOn f₀ (Set.Ici 0) :=
    (((by fun_prop : Continuous fun t ↦ f 0 * (1 - t / L) ^ p).continuousOn.integrableOn_Icc
      ).integrable_indicator measurableSet_Icc).integrableOn
  have htf₀_int : IntegrableOn (fun t ↦ t * f₀ t) (Set.Ici 0) := by
    rw [show (fun t ↦ t * f₀ t) = (Set.Icc 0 L).indicator (fun t ↦ t * (f 0 * (1 - t / L) ^ p)) by
      ext t; simp [f₀, Set.indicator_apply]]
    exact (((by fun_prop : Continuous fun t ↦ t * (f 0 * (1 - t / L) ^ p)
      ).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc).integrableOn
  have hIci_inter : ∀ b : ℝ, Set.Ici (0 : ℝ) ∩ Set.Icc 0 b = Set.Icc 0 b := fun b ↦
    Set.inter_eq_right.mpr fun _ h ↦ h.1
  have hF_eq_I : ∫ t in Set.Ici (0 : ℝ), F t = I := by
    rw [show F = (Set.Icc 0 M).indicator f from rfl, setIntegral_indicator measurableSet_Icc,
      hIci_inter M, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM.le]
  have htF_eq : ∫ t in Set.Ici (0 : ℝ), t * F t = ∫ t in (0 : ℝ)..M, t * f t := by
    rw [show (fun t ↦ t * F t) = (Set.Icc 0 M).indicator (fun t ↦ t * f t) by
        ext t; simp [F, Set.indicator_apply],
      setIntegral_indicator measurableSet_Icc, hIci_inter M, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hM.le]
  have hf₀_eq_I : ∫ t in Set.Ici (0 : ℝ), f₀ t = I := by
    rw [show f₀ = (Set.Icc 0 L).indicator (fun t ↦ f 0 * (1 - t / L) ^ p) from rfl,
      setIntegral_indicator measurableSet_Icc, hIci_inter L, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_div (fun u ↦ u ^ p) hL.ne' 1, integral_pow]
    simp [div_self hL.ne', zero_pow (Nat.succ_ne_zero p), L]; field_simp [hf0.ne']
  have htf₀_eq : ∫ t in Set.Ici (0 : ℝ), t * f₀ t =
      ((p : ℝ) + 1) / ((p : ℝ) + 2) * I ^ 2 / f 0 := by
    rw [show (fun t ↦ t * f₀ t) = (Set.Icc 0 L).indicator (fun t ↦ t * (f 0 * (1 - t / L) ^ p)) by
        ext t; simp [f₀, Set.indicator_apply],
      setIntegral_indicator measurableSet_Icc, hIci_inter L, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hL.le]
    have halg : (fun t : ℝ ↦ t * (f 0 * (1 - t / L) ^ p)) =
        fun t ↦ (f 0 * L) * ((1 - t / L) ^ p - (1 - t / L) ^ (p + 1)) := by
      ext t; rw [pow_succ]; field_simp [hL.ne']; ring
    rw [halg, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_comp_sub_div (fun u ↦ u ^ p) hL.ne' 1,
      intervalIntegral.integral_comp_sub_div (fun u ↦ u ^ (p + 1)) hL.ne' 1,
      integral_pow, integral_pow]
    simp [div_self hL.ne', zero_pow (Nat.succ_ne_zero p), zero_pow (Nat.succ_ne_zero (p + 1)), L]
    field_simp [hf0.ne']; ring
  rw [← htF_eq]
  have hsub_int : ∫ t in Set.Ici (0 : ℝ), (F t - f₀ t) = 0 := by
    rw [integral_sub hF_int hf₀_int, hF_eq_I, hf₀_eq_I, sub_self]
  let g : ℝ → ℝ := fun t ↦ (f t) ^ ((p : ℝ)⁻¹)
  let g₀ : ℝ → ℝ := fun t ↦ (f 0) ^ ((p : ℝ)⁻¹) * (1 - t / L)
  have hg₀_pow : ∀ t, (g₀ t) ^ p = f 0 * (1 - t / L) ^ p := fun t ↦ by
    dsimp [g₀]; rw [mul_pow, Real.rpow_inv_natCast_pow hf0.le (by omega)]
  have hg_pow : ∀ t ∈ Set.Icc 0 M, (g t) ^ p = f t := fun t ht ↦
    Real.rpow_inv_natCast_pow (hf_nonneg t ht) (by omega)
  have hg_nonneg : ∀ t ∈ Set.Icc 0 M, 0 ≤ g t := fun t ht ↦ Real.rpow_nonneg (hf_nonneg t ht) _
  have h_conc : ConcaveOn ℝ (Set.Icc 0 (min M L)) (fun t ↦ g t - g₀ t) := by
    refine ⟨convex_Icc 0 (min M L), fun s hs t ht a b ha hb hab ↦ ?_⟩
    have hcomb : a * g s + b * g t ≤ g (a * s + b * t) := by
      simpa [g, smul_eq_mul] using (hf_conc.subset (Set.Icc_subset_Icc_right (min_le_left M L))
        (convex_Icc 0 (min M L))).2 hs ht ha hb hab
    have haff : g₀ (a * s + b * t) = a * g₀ s + b * g₀ t := by
      dsimp [g₀]
      calc f 0 ^ (p : ℝ)⁻¹ * (1 - (a * s + b * t) / L)
          = f 0 ^ (p : ℝ)⁻¹ * ((a + b) - (a * s + b * t) / L) := by rw [hab]
        _ = a * (f 0 ^ (p : ℝ)⁻¹ * (1 - s / L)) + b * (f 0 ^ (p : ℝ)⁻¹ * (1 - t / L)) := by ring
    simp only [smul_eq_mul] at haff ⊢; linarith
  rcases le_or_gt L M with hLM | hML
  · have hge : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ F t - f₀ t := by
      intro t ht; rw [sub_nonneg]
      by_cases htL : t ≤ L
      · have htM : t ≤ M := htL.trans hLM
        have hconc_Icc : ConcaveOn ℝ (Set.Icc 0 L) (fun s ↦ g s - g₀ s) := by
          simpa [min_eq_right hLM] using h_conc
        have hconv_comb := hconc_Icc.2 ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩
          (sub_nonneg.mpr (div_le_one_of_le₀ htL hL.le)) (div_nonneg ht hL.le) (by ring)
        dsimp only at hconv_comb
        rw [show (1 - t / L) • (0 : ℝ) + (t / L) • L = t by
            simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hL.ne'],
          show g 0 - g₀ 0 = 0 by simp [g, g₀], smul_zero, zero_add, smul_eq_mul] at hconv_comb
        have hL_val : 0 ≤ g L - g₀ L := by
          rw [show g₀ L = 0 by simp [g₀, hL.ne'], sub_zero]; exact hg_nonneg L ⟨hL.le, hLM⟩
        have hpow_le : (g₀ t) ^ p ≤ (g t) ^ p := pow_le_pow_left₀
          (mul_nonneg (Real.rpow_nonneg hf0.le _)
            (sub_nonneg.mpr (div_le_one_of_le₀ htL hL.le)))
          (by linarith [mul_nonneg (div_nonneg ht hL.le) hL_val]) p
        rw [hg₀_pow t, hg_pow t ⟨ht, htM⟩] at hpow_le
        dsimp [F, f₀]; rwa [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htM⟩),
          Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htL⟩)]
      · rw [show f₀ t = 0 from
          Set.indicator_of_notMem (show t ∉ Set.Icc 0 L from fun h ↦ htL h.2) _]
        by_cases htM : t ≤ M
        · dsimp [F]; rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htM⟩)]
          exact hf_nonneg t ⟨ht, htM⟩
        · simp [F, Set.mem_Icc, htM]
    have hae0 : (fun t ↦ F t - f₀ t) =ᵐ[volume.restrict (Set.Ici 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ici hge) (hF_int.sub hf₀_int)).mp hsub_int
    rw [integral_congr_ae (hae0.mono fun t ht ↦ by rw [sub_eq_zero.mp ht]), htf₀_eq]
  · let S : Set ℝ := {t ∈ Set.Icc 0 M | g₀ t ≤ g t}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, hM.le⟩, by simp [g, g₀]⟩
    have hS_bdd : BddAbove S := ⟨M, fun t ht ↦ ht.1.2⟩
    let t_star : ℝ := sSup S
    have hconc_M : ConcaveOn ℝ (Set.Icc 0 M) (fun s ↦ g s - g₀ s) := by
      simpa [min_eq_left hML.le] using h_conc
    have hle_prod : ∀ t ∈ Set.Ici (0 : ℝ), (t - t_star) * (F t - f₀ t) ≤ 0 := by
      intro t ht
      by_cases htM : M < t
      · have hF0 : F t = 0 :=
          Set.indicator_of_notMem (show t ∉ Set.Icc 0 M from fun h ↦ not_le.mpr htM h.2) _
        have hf₀_nn : 0 ≤ f₀ t := by
          by_cases htL : t ≤ L
          · rw [show f₀ t = f 0 * (1 - t / L) ^ p from
              Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htL⟩) _]
            exact mul_nonneg hf0.le (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ htL hL.le)) p)
          · simp [f₀, Set.mem_Icc, htL]
        rw [hF0, zero_sub]
        exact mul_nonpos_of_nonneg_of_nonpos
          (by linarith [csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2]) (neg_nonpos.mpr hf₀_nn)
      · have htM' : t ≤ M := not_lt.mp htM
        have htL : t ≤ L := htM'.trans hML.le
        rw [show F t = f t from Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htM'⟩) _,
          show f₀ t = f 0 * (1 - t / L) ^ p from
            Set.indicator_of_mem (Set.mem_Icc.mpr ⟨ht, htL⟩) _]
        rcases lt_trichotomy t t_star with hlt | rfl | hgt
        · rcases eq_or_lt_of_le ht with rfl | ht_pos; · simp [sub_self]
          obtain ⟨s, hsS, hts⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).mp hlt
          have hs_pos : 0 < s := ht_pos.trans hts
          have hconv_comb := hconc_M.2 ⟨le_rfl, hM.le⟩ hsS.1
            (sub_nonneg.mpr (div_le_one_of_le₀ hts.le hs_pos.le))
            (div_nonneg ht_pos.le hs_pos.le) (by ring)
          dsimp only at hconv_comb
          rw [show (1 - t / s) • (0 : ℝ) + (t / s) • s = t by
              simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hs_pos.ne'],
            show g 0 - g₀ 0 = 0 by simp [g, g₀], smul_zero, zero_add, smul_eq_mul] at hconv_comb
          have hpow : (g₀ t) ^ p ≤ (g t) ^ p := pow_le_pow_left₀
            (mul_nonneg (Real.rpow_nonneg hf0.le _)
              (sub_nonneg.mpr (div_le_one_of_le₀ htL hL.le)))
            (by linarith [mul_nonneg (div_nonneg ht_pos.le hs_pos.le) (sub_nonneg.mpr hsS.2)]) p
          rw [hg₀_pow t, hg_pow t ⟨ht, htM'⟩] at hpow
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hpow)
        · simp [sub_self]
        · have hlt_g : g t < g₀ t := by
            by_contra hge; exact (le_csSup hS_bdd ⟨⟨ht, htM'⟩, not_lt.mp hge⟩).not_gt hgt
          have hpow : (g t) ^ p < (g₀ t) ^ p :=
            pow_lt_pow_left₀ hlt_g (hg_nonneg t ⟨ht, htM'⟩) (by omega)
          rw [hg₀_pow t, hg_pow t ⟨ht, htM'⟩] at hpow
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hpow.le)
    have hint_le0 : ∫ t in Set.Ici (0 : ℝ), (t - t_star) * (F t - f₀ t) ≤ 0 :=
      setIntegral_nonpos measurableSet_Ici hle_prod
    have hsplit_int : ∫ t in Set.Ici (0 : ℝ), (t - t_star) * (F t - f₀ t) =
        ((∫ t in Set.Ici (0 : ℝ), t * F t) - (∫ t in Set.Ici (0 : ℝ), t * f₀ t)) -
          t_star * (∫ t in Set.Ici (0 : ℝ), (F t - f₀ t)) := by
      calc ∫ t in Set.Ici (0 : ℝ), (t - t_star) * (F t - f₀ t)
          = ∫ t in Set.Ici (0 : ℝ), ((t * F t - t * f₀ t) - t_star * (F t - f₀ t)) :=
              setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by ring
        _ = (∫ t in Set.Ici (0 : ℝ), (t * F t - t * f₀ t)) -
              ∫ t in Set.Ici (0 : ℝ), t_star * (F t - f₀ t) :=
              integral_sub (htF_int.sub htf₀_int) ((hF_int.sub hf₀_int).const_mul t_star)
        _ = _ := by rw [integral_sub htF_int htf₀_int, integral_const_mul]
    rw [hsplit_int, hsub_int, mul_zero, sub_zero] at hint_le0
    linarith [htf₀_eq]

end ConcaveSliceMoment

namespace ConvexBody

section ConcaveSliceMomentGeo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_Icc_neg_add_pos (g : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hg_even : ∀ t : ℝ, g (-t) = g t) (hg_int : Integrable g volume) :
    ∫ t in Set.Icc (-M) M, g t = 2 * ∫ t in (0 : ℝ)..M, g t := by
  have hsplit : ∫ t in Set.Icc (-M) M, g t =
      (∫ t in (-M)..0, g t) + (∫ t in (0 : ℝ)..M, g t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg_int.integrableOn.intervalIntegrable) (hg_int.integrableOn.intervalIntegrable)]
  have hneg : ∫ t in (-M)..0, g t = ∫ t in (0 : ℝ)..M, g t := by
    rw [show ∫ t in (-M)..0, g t = ∫ t in (-M)..0, g (-t) from
      intervalIntegral.integral_congr fun t _ ↦ (hg_even t).symm,
      intervalIntegral.integral_comp_neg]; simp
  rw [hsplit, hneg]; ring

private lemma integral_comp_inner_on_convexBody (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x in (K : Set E), φ ⟪u, x⟫ =
      ∫ t : ℝ, φ t * volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} := by
  have hK_int : IntegrableOn (fun x : E ↦ φ ⟪u, x⟫) (K : Set E) :=
    (hφ.comp (continuous_const.inner continuous_id)).continuousOn.integrableOn_compact K.isCompact
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u hu
  let g : E → ℝ := (K : Set E).indicator (fun x ↦ φ ⟪u, x⟫)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff K.isClosed.measurableSet).mpr hK_int
  have hcomp : ∫ p : (ℝ ∙ u)ᗮ × ℝ, g (TauCeti.orthogonalLineEquiv u hu p)
      ∂(volume.prod volume) = ∫ x : E, g x :=
    hmp.integral_comp (TauCeti.orthogonalLineEquiv u hu).toHomeomorph.measurableEmbedding g
  rw [← integral_indicator K.isClosed.measurableSet]
  change (∫ x : E, g x) = _
  rw [← hcomp, integral_prod_symm (fun p : (ℝ ∙ u)ᗮ × ℝ ↦ g (TauCeti.orthogonalLineEquiv u hu p))
    (by simpa [Function.comp_def] using hmp.integrable_comp_of_integrable hg_int)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hinner : ∀ y : (ℝ ∙ u)ᗮ, ⟪u, (y : E) + t • u⟫ = t := fun y ↦ by
    rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, zero_add,
      inner_smul_right, real_inner_self_eq_norm_sq, hu]; norm_num
  have hind : ∀ y : (ℝ ∙ u)ᗮ, g (TauCeti.orthogonalLineEquiv u hu (y, t)) =
      {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)}.indicator (fun _ ↦ φ t) y := fun y ↦ by
    rw [TauCeti.orthogonalLineEquiv_apply]
    by_cases hy : (y : E) + t • u ∈ (K : Set E)
    · dsimp only [g]
      rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem (show y ∈ {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} from hy),
        hinner y]
    · dsimp only [g]
      rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem
          (show y ∉ {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} from hy)]
  simp_rw [hind]
  have hS : MeasurableSet {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} :=
    (K.isClosed.preimage (continuous_subtype_val.add continuous_const)).measurableSet
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Geometric Concave Slice Moment Inequality**: for an origin-symmetric convex body `K` with
`0 ∈ interior K` in `E` (`2 ≤ finrank ℝ E`) and unit `u`,
`∫ x in K, |⟪x, u⟫| ≤ n / (2 * (n + 1)) * (vol K) ^ 2 / vol_{n - 1} (K ∩ (ℝ ∙ u)ᗮ)`. -/
theorem integral_abs_inner_le_of_isOriginSymmetric (hn : 2 ≤ finrank ℝ E)
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hK_symm : K.IsOriginSymmetric)
    {u : E} (hu : ‖u‖ = 1) :
    (∫ x in (K : Set E), |⟪x, u⟫|) ≤
      (finrank ℝ E : ℝ) / (2 * ((finrank ℝ E : ℝ) + 1)) *
        (volume.real (K : Set E)) ^ 2 / volume.real ((ℝ ∙ u)ᗮ.subtype ⁻¹' (K : Set E)) := by
  let M : ℝ := K.innerSupportFun u
  have hM : 0 < M := (K.innerSupportFun_pos_iff hK).mpr (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))
  let f : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)}
  have hf0 : 0 < f 0 := ENNReal.toReal_pos
    (TauCeti.volume_hyperplaneSection_pos u hu ⟨0, hK, by simp⟩).ne'
    (K.isCompact.isBounded.volume_hyperplaneSection_lt_top u 0).ne
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    have hset : {y : (ℝ ∙ u)ᗮ | (y : E) + (-t) • u ∈ (K : Set E)} =
        Neg.neg ⁻¹' {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Submodule.coe_neg]
      rw [SetLike.mem_coe, ← hK_symm.neg_mem_iff, show -((y : E) + (-t) • u) = (-y : E) + t • u by
        rw [neg_add, neg_smul, neg_neg]]; rfl
    dsimp [f]; rw [hset, measureReal_def, measureReal_def, Measure.measure_preimage_neg]
  have himg : Set.Icc (-M) M ⊆ (fun x : E ↦ ⟪u, x⟫) '' (K : Set E) := by
    obtain ⟨xmax, hxmax_mem, hxmax⟩ := K.exists_mem_inner_eq_innerSupportFun u
    simpa [Set.uIcc_of_le (by linarith : -M ≤ M)] using
      (K.convex.linear_image (innerₛₗ ℝ u)).ordConnected.out
        ⟨-xmax, hK_symm.neg_mem hxmax_mem, by
          change ⟪u, -xmax⟫ = -M; rw [inner_neg_right, real_inner_comm, hxmax]⟩
        ⟨xmax, hxmax_mem, by change ⟪u, xmax⟫ = M; rw [real_inner_comm, hxmax]⟩
  have hf_supp : ∀ t : ℝ, t ∉ Set.Icc (-M) M → f t = 0 := fun t ht ↦ by
    have hempty : {y : (ℝ ∙ u)ᗮ | (y : E) + t • u ∈ (K : Set E)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro y hy; apply ht
      have hy' : ⟪u, (y : E) + t • u⟫ = t := by
        rw [inner_add_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2, zero_add,
          inner_smul_right, real_inner_self_eq_norm_sq, hu]; norm_num
      refine ⟨?_, ?_⟩
      · have h := K.inner_le_innerSupportFun u (hK_symm.neg_mem hy)
        rw [inner_neg_left, real_inner_comm, hy'] at h; linarith
      · have h := K.inner_le_innerSupportFun u hy; rw [real_inner_comm, hy'] at h; exact h
    dsimp [f]; rw [hempty, measureReal_empty]
  have hf_conc : ConcaveOn ℝ (Set.Icc 0 M)
      (fun t ↦ (f t) ^ (((finrank ℝ E - 1 : ℕ) : ℝ)⁻¹)) :=
    (K.convex.concaveOn_volume_real_hyperplaneSection_rpow hu fun t ↦
      (K.isCompact.isBounded.volume_hyperplaneSection_lt_top u t).ne).subset
      ((Set.Icc_subset_Icc_left (by linarith)).trans himg) (convex_Icc 0 M)
  have hf_int_all : Integrable f volume := by
    refine integrable_toReal_of_lintegral_ne_top
      (TauCeti.measurable_volume_hyperplaneSection u hu K.isClosed.measurableSet).aemeasurable ?_
    rw [← TauCeti.volume_eq_lintegral_volume_hyperplaneSection u hu
      K.isClosed.measurableSet.nullMeasurableSet]
    exact K.isCompact.measure_lt_top.ne
  have hvol_eq : volume.real (K : Set E) = 2 * ∫ t in (0 : ℝ)..M, f t := by
    have h1 := integral_comp_inner_on_convexBody K hu continuous_const (φ := fun _ ↦ (1 : ℝ))
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at h1
    change volume.real (K : Set E) = ∫ t : ℝ, f t at h1
    rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp,
      integral_Icc_neg_add_pos f hM.le hf_even hf_int_all]
  have hmom_eq : ∫ x in (K : Set E), |⟪x, u⟫| = 2 * ∫ t in (0 : ℝ)..M, t * f t := by
    rw [show (fun x : E ↦ |⟪x, u⟫|) = fun x : E ↦ |⟪u, x⟫| from
        funext fun x ↦ by rw [real_inner_comm],
      integral_comp_inner_on_convexBody K hu continuous_abs]
    change (∫ t : ℝ, |t| * f t) = _
    have h_int_tf : Integrable (fun t : ℝ ↦ |t| * f t) volume := by
      refine (hf_int_all.const_mul M).mono'
        (continuous_abs.aestronglyMeasurable.mul hf_int_all.aestronglyMeasurable)
        (Eventually.of_forall fun t ↦ ?_)
      have hf_nn : 0 ≤ f t := measureReal_nonneg
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hf_nn]
      by_cases ht : t ∈ Set.Icc (-M) M
      · exact mul_le_mul_of_nonneg_right (abs_le.mpr ht) hf_nn
      · rw [hf_supp t ht, mul_zero, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by rw [hf_supp t ht, mul_zero],
      integral_Icc_neg_add_pos (fun t ↦ |t| * f t) hM.le (fun t ↦ by rw [abs_neg, hf_even t])
        h_int_tf]
    congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hM.le] at ht; rw [abs_of_nonneg ht.1]
  have h1d := Convex.integral_mul_le_of_concaveOn_rpow (p := finrank ℝ E - 1) (f := f) (by omega) hM
    (fun _ _ ↦ measureReal_nonneg) hf0 hf_conc hf_int_all.integrableOn
  have hsec_eq : f 0 = volume.real ((ℝ ∙ u)ᗮ.subtype ⁻¹' (K : Set E)) := by
    dsimp [f]; congr 1; ext y; simp
  rw [hsec_eq, show ∫ t in (0 : ℝ)..M, f t = volume.real (K : Set E) / 2 by linarith] at h1d
  rw [hmom_eq]
  have hfn1 : ((finrank ℝ E - 1 : ℕ) : ℝ) = (finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ finrank ℝ E), Nat.cast_one]
  calc 2 * ∫ t in (0 : ℝ)..M, t * f t
      ≤ 2 * ((((finrank ℝ E - 1 : ℕ) : ℝ) + 1) / (((finrank ℝ E - 1 : ℕ) : ℝ) + 2) *
          (volume.real (K : Set E) / 2) ^ 2 / volume.real ((ℝ ∙ u)ᗮ.subtype ⁻¹' (K : Set E))) :=
        mul_le_mul_of_nonneg_left h1d (by norm_num)
    _ = (finrank ℝ E : ℝ) / (2 * ((finrank ℝ E : ℝ) + 1)) *
          (volume.real (K : Set E)) ^ 2 / volume.real ((ℝ ∙ u)ᗮ.subtype ⁻¹' (K : Set E)) := by
        rw [hfn1, show (finrank ℝ E : ℝ) - 1 + 1 = finrank ℝ E by ring,
          show (finrank ℝ E : ℝ) - 1 + 2 = (finrank ℝ E : ℝ) + 1 by ring,
          show (finrank ℝ E : ℝ) / (2 * ((finrank ℝ E : ℝ) + 1)) =
            ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 1)) / 2 by
            rw [div_div, mul_comm]]; ring

end ConcaveSliceMomentGeo

/-! ### Section 2: Layer-Cake Gauge Integral, Linear Invariance, and Reisner's Mahler Bound -/

section ReisnerMahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Layer-cake gauge integral identity**: $\int_K g_K(x)\,dx = \frac{n}{n + 1}\mathrm{vol}(K)$. -/
theorem integral_gauge_eq_div_add_one_mul_volume_real (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (∫ x in (K : Set E), gauge (K : Set E) x) =
      (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 1) * volume.real (K : Set E) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hcb : Metric.closedBall (0 : E) (r / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  have hlip_le : ∀ x : E, gauge (K : Set E) x ≤ (r / 2)⁻¹ * ‖x‖ := fun x ↦ by
    by_cases hx : x = 0; · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hmem : ((r / 2) / ‖x‖) • x ∈ (K : Set E) := hcb (mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne']))
    exact gauge_le_of_mem (by positivity) ⟨((r / 2) / ‖x‖) • x, hmem, by
      dsimp only; rw [smul_smul]; field_simp [hr_pos.ne', hx_pos.ne']; rw [one_smul]⟩
  have hcont_gauge : Continuous (gauge (K : Set E)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨(r / 2)⁻¹, by positivity⟩) fun x y ↦ ?_).continuous
    rw [Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    change _ ≤ (r / 2)⁻¹ * ‖x - y‖ ∧ _ ≤ (r / 2)⁻¹ * ‖x - y‖
    have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hK)
    have h1 := gauge_add_le K.convex habs (x - y) y
    have h2 := gauge_add_le K.convex habs (y - x) x
    rw [sub_add_cancel] at h1 h2
    have hlip2 := hlip_le (y - x); rw [norm_sub_rev y x] at hlip2
    refine ⟨by linarith [h1, hlip_le (x - y)], by linarith [h2, hlip2]⟩
  have hint : Integrable (gauge (K : Set E)) (volume.restrict (K : Set E)) :=
    hcont_gauge.continuousOn.integrableOn_compact K.isCompact
  rw [hint.integral_eq_integral_meas_lt (Eventually.of_forall fun _ ↦ gauge_nonneg _)]
  have htail_0 : ∀ t > (1 : ℝ),
      (volume.restrict (K : Set E)).real {x : E | t < gauge (K : Set E) x} = 0 := fun t ht ↦ by
    have hempty : (K : Set E) ∩ {x : E | t < gauge (K : Set E) x} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; intro x ⟨hxK, htx⟩
      have hle : gauge (K : Set E) x ≤ 1 :=
        (gauge_le_one_iff_mem_closure K.convex (mem_interior_iff_mem_nhds.mp hK)).mpr
          (by rwa [K.isClosed.closure_eq])
      linarith [show t < gauge (K : Set E) x from htx]
    rw [measureReal_def, Measure.restrict_apply' K.isClosed.measurableSet, Set.inter_comm, hempty,
      measure_empty, ENNReal.toReal_zero]
  have hset_eq : (∫ t in Set.Ioi (0 : ℝ),
        (volume.restrict (K : Set E)).real {x : E | t < gauge (K : Set E) x}) =
      ∫ t in Set.Ioc (0 : ℝ) 1, (1 - t ^ finrank ℝ E) * volume.real (K : Set E) := by
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        Set.Ioc_subset_Ioi_self (Eventually.of_forall fun t ht ↦
          htail_0 t (lt_of_not_ge fun hle ↦ ht.2 ⟨ht.1, hle⟩))]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsmul_sub : t • (K : Set E) ⊆ (K : Set E) := fun _ ⟨x, hx, h⟩ ↦ h ▸
      by simpa using K.convex (interior_subset hK) hx (sub_nonneg.mpr ht.2) ht.1.le (by ring)
    have hdiff_set : {x : E | t < gauge (K : Set E) x} ∩ (K : Set E) =
        (K : Set E) \ (t • (K : Set E)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun ⟨htg, hx⟩ ↦ ⟨hx, fun hs ↦ htg.not_ge ((K.gauge_le_iff_mem_smul hK ht.1).mpr hs)⟩,
        fun ⟨hx, hns⟩ ↦ ⟨lt_of_not_ge fun hle ↦ hns ((K.gauge_le_iff_mem_smul hK ht.1).mp hle), hx⟩⟩
    rw [measureReal_def, Measure.restrict_apply' K.isClosed.measurableSet, hdiff_set,
      measure_sdiff hsmul_sub (K.isCompact.smul t).measurableSet.nullMeasurableSet
        (K.isCompact.smul t).measure_lt_top.ne,
      ENNReal.toReal_sub_of_le (measure_mono hsmul_sub) K.isCompact.measure_lt_top.ne,
      Measure.addHaar_smul_of_nonneg volume ht.1.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.1.le _), measureReal_def]; ring
  rw [hset_eq, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow (finrank ℝ E)).intervalIntegrable 0 1),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  field_simp; ring

/-- Self-equivalence $\mathrm{GL}(E)$ invariance of Mahler volume. -/
theorem mahlerVolume_map_continuousLinearEquiv_self (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).mahlerVolume (by
      rw [coe_map]; change (0 : E) ∈ interior (T.toHomeomorph '' (K : Set E))
      rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK, map_zero T⟩) = K.mahlerVolume hK := by
  have hTK : (0 : E) ∈ interior ((K.map T.toContinuousLinearMap : ConvexBody E) : Set E) := by
    rw [coe_map]; change (0 : E) ∈ interior (T.toHomeomorph '' (K : Set E))
    rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK, map_zero T⟩
  let T_adj : E ≃L[ℝ] E :=
    { toFun := T.toContinuousLinearMap.adjoint
      invFun := T.symm.toContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ ext_inner_right ℝ fun y ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
      right_inv := fun x ↦ ext_inner_right ℝ fun y ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
      continuous_toFun := T.toContinuousLinearMap.adjoint.continuous
      continuous_invFun := T.symm.toContinuousLinearMap.adjoint.continuous }
  have hpolar_pre : ((K.map T.toContinuousLinearMap).polarBody hTK : Set E) =
      T_adj ⁻¹' (K.polarBody hK : Set E) := by
    ext y; simp only [coe_polarBody, InnerProductSpace.mem_oneSidedPolar, Set.mem_preimage,
      coe_map, ContinuousLinearEquiv.coe_coe, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun x _ ↦ ?_
    change ⟪T.toContinuousLinearMap x, y⟫ ≤ 1 ↔ ⟪x, T.toContinuousLinearMap.adjoint y⟫ ≤ 1
    rw [ContinuousLinearMap.adjoint_inner_right]
  have hdet_adj : LinearMap.det (T_adj.symm : E →ₗ[ℝ] E) =
      LinearMap.det (T.symm : E →ₗ[ℝ] E) := by
    let b := stdOrthonormalBasis ℝ E
    have hadj : (T_adj.symm : E →ₗ[ℝ] E) = LinearMap.adjoint (T.symm : E →ₗ[ℝ] E) :=
      (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦
        ContinuousLinearMap.adjoint_inner_left T.symm.toContinuousLinearMap y x
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis, hadj,
      LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, star_trivial]
  have hdet_inv : |LinearMap.det (T : E →ₗ[ℝ] E)| *
      |LinearMap.det (T.symm : E →ₗ[ℝ] E)| = 1 := by
    rw [← abs_mul, ← LinearMap.det_comp,
      show (T : E →ₗ[ℝ] E).comp (T.symm : E →ₗ[ℝ] E) = LinearMap.id from by ext x; simp,
      LinearMap.det_id, abs_one]
  rw [mahlerVolume_def, mahlerVolume_def, coe_map, hpolar_pre, measureReal_def, measureReal_def]
  change (volume (T '' (K : Set E))).toReal *
      (volume (T_adj ⁻¹' (K.polarBody hK : Set E))).toReal =
    (volume (K : Set E)).toReal * (volume (K.polarBody hK : Set E)).toReal
  rw [Measure.addHaar_image_continuousLinearEquiv volume T (K : Set E),
    Measure.addHaar_preimage_continuousLinearEquiv volume T_adj (K.polarBody hK : Set E),
    hdet_adj, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)]
  calc (|LinearMap.det (T : E →ₗ[ℝ] E)| * (volume (K : Set E)).toReal) *
        (|LinearMap.det (T.symm : E →ₗ[ℝ] E)| * (volume (K.polarBody hK : Set E)).toReal)
      = (|LinearMap.det (T : E →ₗ[ℝ] E)| * |LinearMap.det (T.symm : E →ₗ[ℝ] E)|) *
          ((volume (K : Set E)).toReal * (volume (K.polarBody hK : Set E)).toReal) := by ring
    _ = _ := by rw [hdet_inv, one_mul]

/-- Cross-space $\mathrm{GL}$ invariance of Mahler volume under continuous linear equivalences. -/
theorem mahlerVolume_map_cle {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (T : E ≃L[ℝ] F) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map T.toContinuousLinearMap).mahlerVolume (by
      rw [coe_map]; change (0 : F) ∈ interior (T.toHomeomorph '' (K : Set E))
      rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK, map_zero T⟩) = K.mahlerVolume hK := by
  let U₀ : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ F)) :=
    (EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).equiv
      (EuclideanSpace.basisFun (Fin (finrank ℝ F)) ℝ) (finCongr T.toLinearEquiv.finrank_eq)
  let U : E ≃ₗᵢ[ℝ] F := ((stdOrthonormalBasis ℝ E).repr.trans U₀).trans
    (stdOrthonormalBasis ℝ F).repr.symm
  let S : F ≃L[ℝ] F := U.symm.toContinuousLinearEquiv.trans T
  have hT_fac : K.map T.toContinuousLinearMap =
      (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).map S.toContinuousLinearMap := by
    ext y; simp [coe_map, S, Set.mem_image]
  have hU_int := K.zero_mem_interior_map_linearIsometryEquiv' U hK
  calc (K.map T.toContinuousLinearMap).mahlerVolume _
      = ((K.map U.toContinuousLinearEquiv.toContinuousLinearMap).map
          S.toContinuousLinearMap).mahlerVolume (by
          rw [← hT_fac, coe_map]; change (0 : F) ∈ interior (T.toHomeomorph '' (K : Set E))
          rw [← T.toHomeomorph.image_interior]; exact ⟨0, hK, map_zero T⟩) := by congr 1
    _ = (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).mahlerVolume hU_int :=
        mahlerVolume_map_continuousLinearEquiv_self S _ hU_int
    _ = K.mahlerVolume hK := K.mahlerVolume_map_linearIsometryEquiv U hK

private lemma mixedVolume_update_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (k : Fin n)
    (f : ι → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update M k (∑ j ∈ s, f j)) =
      ∑ j ∈ s, mixedVolume (Function.update M k (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) = (0 : ℝ) • 0 by ext x; simp,
      mixedVolume_update_smul M k le_rfl, zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      mixedVolume_update_add M k (f a) (∑ j ∈ s, f j), ih]

private lemma volume_real_map_orthogonalProjectionOnto (Z : ConvexBody E) {v : E} (hv : v ≠ 0) :
    volume.real ((Z.map (ℝ ∙ v)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap :
      ConvexBody (ℝ ∙ v)ᗮ) : Set (ℝ ∙ v)ᗮ) = Z.projArea (‖v‖⁻¹ • v) := by
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have horth : (ℝ ∙ u)ᗮ = (ℝ ∙ v)ᗮ := congrArg Submodule.orthogonal
    (Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v)
  rw [projArea_def, hu, one_mul]
  let e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ := LinearIsometryEquiv.ofEq _ _ horth.symm
  have hproj : ∀ x : E, ((ℝ ∙ v)ᗮ.starProjection x : E) = ((ℝ ∙ u)ᗮ.starProjection x : E) := by
    intro x
    have hm : ((ℝ ∙ v)ᗮ.starProjection x : E) ∈ (ℝ ∙ u)ᗮ := by
      rw [horth]; exact Submodule.starProjection_apply_mem _ x
    have ho : x - ((ℝ ∙ v)ᗮ.starProjection x : E) ∈ ((ℝ ∙ u)ᗮ)ᗮ := by
      rw [horth]; exact (ℝ ∙ v)ᗮ.sub_starProjection_mem_orthogonal x
    have hdiff : ((ℝ ∙ u)ᗮ.starProjection x : E) - ((ℝ ∙ v)ᗮ.starProjection x : E) ∈
        (ℝ ∙ u)ᗮ ⊓ ((ℝ ∙ u)ᗮ)ᗮ := by
      refine ⟨(ℝ ∙ u)ᗮ.sub_mem (Submodule.starProjection_apply_mem _ x) hm, ?_⟩
      rw [show ((ℝ ∙ u)ᗮ.starProjection x : E) - ((ℝ ∙ v)ᗮ.starProjection x : E) =
          (x - ((ℝ ∙ v)ᗮ.starProjection x : E)) - (x - ((ℝ ∙ u)ᗮ.starProjection x : E)) by abel]
      exact ((ℝ ∙ u)ᗮ)ᗮ.sub_mem ho ((ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x)
    rw [inf_orthogonal_eq_bot, Submodule.mem_bot] at hdiff; exact (sub_eq_zero.mp hdiff).symm
  have hpre : e.symm.toMeasurableEquiv ⁻¹'
      ((Z.map (ℝ ∙ v)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap : ConvexBody (ℝ ∙ v)ᗮ) :
        Set (ℝ ∙ v)ᗮ) =
      Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (Z : Set E)) := by
    ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, coe_map,
      Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by
        have h1 := congrArg Subtype.val hxy
        change ((ℝ ∙ v)ᗮ.starProjection x : E) = (y : E) at h1; rwa [← hproj x]⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext (by
        change ((ℝ ∙ v)ᗮ.starProjection x : E) = (e.symm y : E); rw [hproj x]; exact hxy)⟩⟩
  rw [← hpre, measureReal_def, measureReal_def,
    e.symm.measurePreserving.measure_preimage_equiv (f := e.symm.toMeasurableEquiv)]

private lemma mahlerVolume_one_of_isOriginSymmetric
    (hd : finrank ℝ E = 1) (Z : ConvexBody E) (hZ_symm : Z.IsOriginSymmetric)
    (hZ : (0 : E) ∈ interior (Z : Set E)) : Z.mahlerVolume hZ = 4 := by
  let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (stdOrthonormalBasis ℝ E).repr.trans
    ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).equiv
      (EuclideanSpace.basisFun (Fin 1) ℝ) (finCongr hd))
  let Z₁ : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
    Z.map U.toContinuousLinearEquiv.toContinuousLinearMap
  have hZ₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior (Z₁ : Set _) :=
    Z.zero_mem_interior_map_linearIsometryEquiv' U hZ
  have hZ₁_symm : Z₁.IsOriginSymmetric := by
    rw [isOriginSymmetric_iff]; intro y hy
    rw [← SetLike.mem_coe, coe_map] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩; exact ⟨-x, hZ_symm.neg_mem hx, map_neg _ x⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let a : ℝ := Z₁.innerSupportFun e
  have ha : 0 < a := (Z₁.innerSupportFun_pos_iff hZ₁).mpr (by simp [e])
  have hZ₁_eq : Z₁ = a • euclideanUnitCube 1 := by
    refine eq_iff_innerSupportFun_eq.mpr (funext fun u ↦ ?_)
    have hu_eq : u = (u 0) • e := by ext i; fin_cases i; simp [e]
    rw [innerSupportFun_eq_supportFun_toDual (a • euclideanUnitCube 1) u,
      supportFun_smul_eq_mul_of_nonneg ha.le, ← innerSupportFun_eq_supportFun_toDual]
    have hQ : (euclideanUnitCube 1).innerSupportFun u = |u 0| := by
      refine le_antisymm ?_ ?_
      · refine (euclideanUnitCube 1).innerSupportFun_le_iff.mpr fun x hx ↦ ?_
        rw [mem_euclideanUnitCube] at hx
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial,
          Fin.sum_univ_one, Fin.isValue]
        calc x 0 * u 0 ≤ |x 0| * |u 0| := abs_mul (x 0) (u 0) ▸ le_abs_self _
          _ ≤ 1 * |u 0| := mul_le_mul_of_nonneg_right (hx 0) (abs_nonneg _)
          _ = |u 0| := one_mul _
      · let x : EuclideanSpace ℝ (Fin 1) :=
          WithLp.toLp 2 fun _ : Fin 1 ↦ if 0 ≤ u 0 then (1 : ℝ) else -1
        have hx : x ∈ euclideanUnitCube 1 := by
          rw [mem_euclideanUnitCube]; intro i; fin_cases i; dsimp [x]; split_ifs <;> simp
        have hle := (euclideanUnitCube 1).inner_le_innerSupportFun u hx
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct] at hle
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial,
          Fin.sum_univ_one, Fin.isValue] at hle
        dsimp [x] at hle; split_ifs at hle with h <;>
          [linarith [abs_of_nonneg h]; linarith [abs_of_neg (not_le.mp h)]]
    rw [hQ]
    have he_neg : Z₁.innerSupportFun (-e) = a := by
      dsimp [a]; rw [innerSupportFun_def, innerSupportFun_def]; congr 1; ext r
      simp only [Set.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨-x, hZ₁_symm.neg_mem hx, by simpa using h⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨-x, hZ₁_symm.neg_mem hx, by simpa using h⟩⟩
    rcases le_or_gt 0 (u 0) with hu_nn | hu_neg
    · conv_lhs => rw [hu_eq]
      rw [innerSupportFun_eq_supportFun_toDual, map_smul, supportFun_smul_of_nonneg _ _ hu_nn,
        ← innerSupportFun_eq_supportFun_toDual, abs_of_nonneg hu_nn, mul_comm]
    · conv_lhs => rw [hu_eq, show (u 0) • e = (-(u 0)) • (-e) by simp]
      rw [innerSupportFun_eq_supportFun_toDual, map_smul,
        supportFun_smul_of_nonneg _ _ (by linarith),
        ← innerSupportFun_eq_supportFun_toDual, he_neg, abs_of_neg hu_neg, mul_comm]
  have hZ₁_mah : Z₁.mahlerVolume hZ₁ = (a • euclideanUnitCube 1).mahlerVolume
      ((euclideanUnitCube 1).zero_mem_interior_smul (zero_mem_interior_euclideanUnitCube 1) ha) :=
    by congr 1
  rw [← Z.mahlerVolume_map_linearIsometryEquiv U hZ]
  change Z₁.mahlerVolume hZ₁ = 4
  rw [hZ₁_mah, (euclideanUnitCube 1).mahlerVolume_smul (zero_mem_interior_euclideanUnitCube 1) ha,
    mahlerVolume_euclideanUnitCube]; norm_num

private lemma four_pow_div_factorial_le_mahlerVolume_aux :
    ∀ (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      finrank ℝ E = d →
      ∀ (Z : ConvexBody E), Z.IsOriginSymmetricZonotope →
        ∀ hZ : (0 : E) ∈ interior (Z : Set E),
          (4 : ℝ) ^ d / (d.factorial : ℝ) ≤ Z.mahlerVolume hZ := by
  classical
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ _ _ hd Z hZ_zono hZ
    rcases lt_trichotomy d 1 with hd0 | rfl | hd2
    · have : d = 0 := by omega
      subst this; have : Subsingleton E := Module.finrank_zero_iff.mp hd
      rw [mahlerVolume_def, measureReal_def, measureReal_def,
        TauCeti.volume_eq_one_of_subsingleton Z.nonempty,
        TauCeti.volume_eq_one_of_subsingleton (Z.polarBody hZ).nonempty]; norm_num
    · rw [mahlerVolume_one_of_isOriginSymmetric hd Z hZ_zono.isOriginSymmetric hZ]; norm_num
    · rcases isOriginSymmetricZonotope_iff.mp hZ_zono with ⟨m, v, rfl⟩
      let s : Finset (Fin m) := Finset.univ.filter (fun j ↦ v j ≠ 0)
      have hZ_filt : (∑ j : Fin m, symmSegment (v j)) = ∑ j ∈ s, symmSegment (v j) := by
        have hcomp : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ v j ≠ 0), symmSegment (v j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [not_not.mp (Finset.mem_filter.mp hj).2]; ext x; simp
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ v j ≠ 0)
          (fun j ↦ symmSegment (v j)), hcomp, add_zero]
      set Z₀ : ConvexBody E := ∑ j ∈ s, symmSegment (v j)
      have hZ₀ : (0 : E) ∈ interior (Z₀ : Set E) := hZ_filt ▸ hZ
      have hZ₀_zono : Z₀.IsOriginSymmetricZonotope :=
        isOriginSymmetricZonotope_iff.mpr ⟨m, v, hZ_filt.symm⟩
      rw [show (∑ j : Fin m, symmSegment (v j)).mahlerVolume hZ = Z₀.mahlerVolume hZ₀ by congr 1]
      let K : ConvexBody E := Z₀.polarBody hZ₀
      have hK := Z₀.zero_mem_interior_polarBody hZ₀
      have hK_symm : K.IsOriginSymmetric := isOriginSymmetric_iff.mpr fun x hx ↦
        Z₀.neg_mem_polarBody hZ₀ (fun y hy ↦ hZ₀_zono.isOriginSymmetric.neg_mem hy) hx
      have hn : 2 ≤ finrank ℝ E := hd ▸ hd2
      have hK_pos := K.volume_real_pos_of_zero_mem_interior hK
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      let U : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr.trans
        ((EuclideanSpace.basisFun (Fin (finrank ℝ E)) ℝ).equiv
          (EuclideanSpace.basisFun (Fin d) ℝ) (finCongr hd))
      let Z' := Z₀.map U.toContinuousLinearEquiv.toContinuousLinearMap
      let w : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ U (v j)
      have hZ'_sum : Z' = ∑ j ∈ s, symmSegment (w j) := by
        dsimp [Z', w]; rw [map_finset_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_symmSegment _ (v j)
      have hZ_vol : volume.real (Z₀ : Set E) =
          (2 / (d : ℝ)) * ∑ j ∈ s, ‖v j‖ *
            volume.real ((Z₀.map (ℝ ∙ v j)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap :
              ConvexBody (ℝ ∙ v j)ᗮ) : Set (ℝ ∙ v j)ᗮ) := by
        have hvol_U : volume.real (Z₀ : Set E) =
            volume.real (Z' : Set (EuclideanSpace ℝ (Fin d))) := by
          dsimp [Z']; rw [coe_map]
          have hpre : U.symm.toMeasurableEquiv ⁻¹' (Z₀ : Set E) =
              U.toContinuousLinearEquiv.toContinuousLinearMap '' (Z₀ : Set E) := by
            ext y; simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv,
              Set.mem_image, ContinuousLinearEquiv.coe_coe,
              LinearIsometryEquiv.coe_toContinuousLinearEquiv]
            exact ⟨fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩,
              fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx⟩
          rw [← hpre, measureReal_def, measureReal_def,
            U.symm.measurePreserving.measure_preimage_equiv (f := U.symm.toMeasurableEquiv)]
        rw [hvol_U, ← mixedVolume_const (by omega : 1 ≤ d) Z']
        let last : Fin d := ⟨d - 1, by omega⟩
        have hupd : (fun _ : Fin d ↦ Z') =
            Function.update (fun _ : Fin d ↦ Z') last (∑ j ∈ s, symmSegment (w j)) := by
          funext r; by_cases hr : r = last
          · subst hr; rw [Function.update_self, hZ'_sum]
          · rw [Function.update_of_ne hr]
        conv_lhs => rw [hupd]
        rw [mixedVolume_update_sum s (fun _ : Fin d ↦ Z') last (fun j ↦ symmSegment (w j)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hwj : w j ≠ 0 := fun h ↦ hvj (U.injective (by simpa [w] using h))
        let u' : EuclideanSpace ℝ (Fin d) := ‖w j‖⁻¹ • w j
        have hu' : ‖u'‖ = 1 := norm_smul_inv_norm hwj
        have hseg : w j = ‖w j‖ • u' := by
          simp [u', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hwj)]
        have hsm_seg : symmSegment (w j) = ‖w j‖ • symmSegment u' := by
          ext x; simp only [coe_symmSegment, coe_smul, Set.mem_smul_set]
          exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t • u', ⟨t, ht, rfl⟩, by rw [← h, smul_comm, ← hseg]⟩,
            fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by rw [← h, smul_comm, ← hseg]⟩⟩
        have hupd_if : Function.update (fun _ : Fin d ↦ Z') last (symmSegment u') =
            (fun r : Fin d ↦ if r.1 < d - 1 then Z' else symmSegment u') := by
          funext r; by_cases hr : r = last
          · subst hr; simp [last]
          · have hlt : r.1 < d - 1 := by have : r.1 ≠ d - 1 := fun h ↦ hr (Fin.ext h); omega
            simp [hr, hlt]
        rw [hsm_seg, mixedVolume_update_smul (fun _ : Fin d ↦ Z') last (norm_nonneg (w j)), hupd_if]
        have hcauchy := cauchy_projection_formula Z' hu' (orthHyperplaneProj_apply_self hu')
        have hmv_eq : mixedVolume (fun r : Fin d ↦ if r.1 < d - 1 then Z' else symmSegment u') =
            (2 / (d : ℝ)) * Z'.projVol (orthHyperplaneProj hu') := by
          field_simp [hd_pos.ne']; linarith
        rw [hmv_eq, show ‖w j‖ = ‖v j‖ from U.norm_map (v j),
          projVol_orthHyperplane_eq_projArea Z' hu',
          show u' = U (‖v j‖⁻¹ • v j) by simp [u', w, U.norm_map, map_smul],
          projArea_map_linearIsometryEquiv U Z₀ (‖v j‖⁻¹ • v j),
          ← volume_real_map_orthogonalProjectionOnto Z₀ hvj]
        ring
      have hterm_ge : ∀ j ∈ s,
          (4 : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) /
              volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) ≤
            volume.real ((Z₀.map (ℝ ∙ v j)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap :
              ConvexBody (ℝ ∙ v j)ᗮ) : Set (ℝ ∙ v j)ᗮ) := by
        intro j hj
        have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        let H := (ℝ ∙ v j)ᗮ
        let Zj : ConvexBody H := Z₀.map H.orthogonalProjectionOnto.toContinuousLinearMap
        have hdim_H : finrank ℝ H = d - 1 := by
          rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hvj, hd]
        have hZj_int : (0 : H) ∈ interior (Zj : Set H) := by
          rw [coe_map]
          have hsurj : Function.Surjective H.orthogonalProjectionOnto.toLinearMap := fun y ↦
            ⟨(y : E), Subtype.ext (Submodule.starProjection_eq_self_iff.mpr y.2)⟩
          exact interior_maximal (Set.image_mono interior_subset)
            (H.orthogonalProjectionOnto.toLinearMap.isOpenMap_of_finiteDimensional hsurj
              (interior (Z₀ : Set E)) isOpen_interior) ⟨0, hZ₀, map_zero _⟩
        have hih := ih (d - 1) (by omega) H hdim_H Zj (hZ₀_zono.map _) hZj_int
        have hpolar_Zj : (Zj.polarBody hZj_int : Set H) = H.subtype ⁻¹' (K : Set E) := by
          rw [coe_polarBody]
          have hdual := InnerProductSpace.oneSidedPolar_image_orthogonalProjection H K hK
          have hKZ₀ : (K.polarBody hK : Set E) = (Z₀ : Set E) := by
            dsimp [K]; rw [Z₀.polarBody_polarBody hZ₀]
          simpa [Zj, coe_map, ← coe_polarBody, hKZ₀] using hdual
        have hsec_pos : 0 < volume.real (H.subtype ⁻¹' (K : Set E)) := by
          rw [← hpolar_Zj]
          exact (Zj.polarBody hZj_int).volume_real_pos_of_zero_mem_interior
            (Zj.zero_mem_interior_polarBody hZj_int)
        rw [mahlerVolume_def, hpolar_Zj] at hih
        exact (div_le_iff₀ hsec_pos).mpr (by linarith)
      have hslice_ge : ∀ j ∈ s,
          (2 * ((d : ℝ) + 1) / ((d : ℝ) * volume.real (K : Set E))) *
              (∫ x in (K : Set E), |⟪x, v j⟫|) ≤
            ‖v j‖ * volume.real (K : Set E) /
              volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) := by
        intro j hj
        have hvj : v j ≠ 0 := (Finset.mem_filter.mp hj).2
        have hnvj : 0 < ‖v j‖ := norm_pos_iff.mpr hvj
        let u : E := ‖v j‖⁻¹ • v j
        have hu : ‖u‖ = 1 := norm_smul_inv_norm hvj
        have hspan_eq : (ℝ ∙ u) = (ℝ ∙ v j) :=
          Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hnvj.ne')) (v j)
        have hmom := K.integral_abs_inner_le_of_isOriginSymmetric hn hK hK_symm hu
        rw [hd, show (ℝ ∙ u)ᗮ = (ℝ ∙ v j)ᗮ from congrArg Submodule.orthogonal hspan_eq] at hmom
        have hint_scale : ∫ x in (K : Set E), |⟪x, v j⟫| =
            ‖v j‖ * ∫ x in (K : Set E), |⟪x, u⟫| := by
          conv_lhs =>
            arg 2; ext x
            rw [show v j = ‖v j‖ • u by simp [u, smul_smul, mul_inv_cancel₀ hnvj.ne'],
              real_inner_smul_right, abs_mul, abs_of_pos hnvj]
          exact integral_const_mul _ _
        rw [hint_scale]
        calc (2 * ((d : ℝ) + 1) / ((d : ℝ) * volume.real (K : Set E))) *
              (‖v j‖ * ∫ x in (K : Set E), |⟪x, u⟫|)
            ≤ (2 * ((d : ℝ) + 1) / ((d : ℝ) * volume.real (K : Set E))) *
                (‖v j‖ * ((d : ℝ) / (2 * ((d : ℝ) + 1)) * (volume.real (K : Set E)) ^ 2 /
                  volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)))) := by gcongr
          _ = ‖v j‖ * volume.real (K : Set E) /
                volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) := by
              field_simp [hd_pos.ne', hK_pos.ne']
      have hsum_int : ∑ j ∈ s, ∫ x in (K : Set E), |⟪x, v j⟫| =
          ∫ x in (K : Set E), gauge (K : Set E) x := by
        rw [← integral_finsetSum s fun j _ ↦
          ((continuous_id.inner continuous_const).abs).continuousOn.integrableOn_compact
            K.isCompact]
        refine setIntegral_congr_fun K.isClosed.measurableSet fun x _ ↦ ?_
        rw [Z₀.gauge_polarBody_eq_innerSupportFun hZ₀ x, innerSupportFun_finset_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [innerSupportFun_symmSegment, real_inner_comm]
      have hsum_ge2 : (2 : ℝ) ≤
          ∑ j ∈ s, ‖v j‖ * volume.real (K : Set E) /
            volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) := by
        have h1 : (2 * ((d : ℝ) + 1) / ((d : ℝ) * volume.real (K : Set E))) *
            ∑ j ∈ s, ∫ x in (K : Set E), |⟪x, v j⟫| ≤
            ∑ j ∈ s, ‖v j‖ * volume.real (K : Set E) /
              volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hslice_ge
        rw [hsum_int, K.integral_gauge_eq_div_add_one_mul_volume_real hK, hd] at h1
        have hsimp : (2 * ((d : ℝ) + 1) / ((d : ℝ) * volume.real (K : Set E))) *
            ((d : ℝ) / ((d : ℝ) + 1) * volume.real (K : Set E)) = 2 := by
          field_simp [hd_pos.ne', hK_pos.ne']
        linarith
      rw [mahlerVolume_def]; change volume.real (Z₀ : Set E) * volume.real (K : Set E) ≥ _
      rw [hZ_vol]
      calc (2 / (d : ℝ) * ∑ j ∈ s, ‖v j‖ *
              volume.real ((Z₀.map (ℝ ∙ v j)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap :
                ConvexBody (ℝ ∙ v j)ᗮ) : Set (ℝ ∙ v j)ᗮ)) * volume.real (K : Set E)
          = (2 / (d : ℝ)) * ∑ j ∈ s, (‖v j‖ * volume.real (K : Set E)) *
              volume.real ((Z₀.map (ℝ ∙ v j)ᗮ.orthogonalProjectionOnto.toContinuousLinearMap :
                ConvexBody (ℝ ∙ v j)ᗮ) : Set (ℝ ∙ v j)ᗮ) := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≥ (2 / (d : ℝ)) * ∑ j ∈ s, (‖v j‖ * volume.real (K : Set E)) *
              ((4 : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ) /
                volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E))) := by
              gcongr with j hj; exact hterm_ge j hj
        _ = (2 / (d : ℝ)) * ((4 : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) *
              ∑ j ∈ s, ‖v j‖ * volume.real (K : Set E) /
                volume.real ((ℝ ∙ v j)ᗮ.subtype ⁻¹' (K : Set E)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≥ (2 / (d : ℝ)) * ((4 : ℝ) ^ (d - 1) / ((d - 1).factorial : ℝ)) * 2 := by gcongr
        _ = (4 : ℝ) ^ d / (d.factorial : ℝ) := by
              have h4 : (4 : ℝ) ^ d = 4 * (4 : ℝ) ^ (d - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
              have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
                exact_mod_cast (Nat.mul_factorial_pred (by omega : d ≠ 0)).symm
              rw [h4, hfac]; field_simp [hd_pos.ne']; ring

/-- **Reisner's Mahler Volume Bound for Origin-Symmetric Zonotopes**: every origin-symmetric
zonotope `Z` in `E` with `0 ∈ interior Z` satisfies `4 ^ n / n! ≤ Z.mahlerVolume hZ`. -/
theorem four_pow_div_factorial_le_mahlerVolume_of_isOriginSymmetricZonotope
    {Z : ConvexBody E} (hZ_zono : Z.IsOriginSymmetricZonotope)
    (hZ : (0 : E) ∈ interior (Z : Set E)) :
    (4 : ℝ) ^ finrank ℝ E / ((finrank ℝ E).factorial : ℝ) ≤ Z.mahlerVolume hZ :=
  four_pow_div_factorial_le_mahlerVolume_aux (finrank ℝ E) E rfl Z hZ_zono hZ

/-- **Reisner's Mahler Volume Bound for Zonoids**: every zonoid `Z` in `E` with `0 ∈ interior Z`
satisfies `4 ^ n / n! ≤ Z.mahlerVolume hZ`. -/
theorem four_pow_div_factorial_le_mahlerVolume_of_isCenteredZonoid
    {Z : ConvexBody E} (hZ_zon : Z.IsCenteredZonoid) (hZ : (0 : E) ∈ interior (Z : Set E)) :
    (4 : ℝ) ^ finrank ℝ E / ((finrank ℝ E).factorial : ℝ) ≤ Z.mahlerVolume hZ := by
  let n := finrank ℝ E
  let M : ℝ := (4 : ℝ) ^ n / (n.factorial : ℝ)
  have hZ_pos : 0 < Z.mahlerVolume hZ := Z.mahlerVolume_pos hZ
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hZ)
  have hcb : Metric.closedBall (0 : E) (r / 2) ⊆ (Z : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball
  rw [isCenteredZonoid_iff_forall_dist_lt] at hZ_zon
  suffices hlim : ∀ ε > 0, M ≤ (1 + ε) * Z.mahlerVolume hZ by
    by_contra hlt; push Not at hlt
    let ε := (M - Z.mahlerVolume hZ) / (2 * Z.mahlerVolume hZ)
    have hle := hlim ε (div_pos (by linarith) (mul_pos (by norm_num) hZ_pos))
    have hmul : (1 + ε) * Z.mahlerVolume hZ = (M + Z.mahlerVolume hZ) / 2 := by
      dsimp [ε]; field_simp [hZ_pos.ne']; ring
    linarith
  intro ε hε
  have htend : Tendsto (fun δ : ℝ ↦ ((1 + δ) / (1 - δ)) ^ n) (𝓝[>] 0) (𝓝 1) := by
    simpa using (by fun_prop (disch := norm_num) :
      ContinuousAt (fun δ : ℝ ↦ ((1 + δ) / (1 - δ)) ^ n) 0).continuousWithinAt.tendsto
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := (htend.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists
  have hδ0 : 0 < δ := hδ_mem.1; have hδ1 : δ < 1 := hδ_mem.2.trans (by norm_num)
  obtain ⟨P, hP_zono, hd⟩ := hZ_zon (δ * (r / 2)) (mul_pos hδ0 (half_pos hr_pos))
  obtain ⟨hsand1, hsand2⟩ := smul_le_and_le_smul_of_dist_le (half_pos hr_pos) hcb hδ0.le hδ1 hd.le
  have h1sub : 0 < 1 - δ := by linarith
  have h1add : 0 < 1 + δ := by linarith
  have hP0 := zero_mem_interior_of_smul_le (half_pos hr_pos) h1sub hcb hsand1
  have hvolP : volume.real (P : Set E) ≤ (1 + δ) ^ n * volume.real (Z : Set E) :=
    (measureReal_mono hsand2 ((1 + δ) • Z).isCompact.measure_lt_top.ne).trans_eq (by
      rw [coe_smul, measureReal_def, Measure.addHaar_smul_of_nonneg volume h1add.le,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg h1add.le _), measureReal_def])
  have hpolar_le : P.polarBody hP0 ≤ (1 - δ)⁻¹ • Z.polarBody hZ := by
    rw [← Z.polarBody_smul hZ h1sub]
    intro y hy; rw [mem_polarBody] at hy ⊢; exact fun x hx ↦ hy x (hsand1 hx)
  have hvolPp : volume.real (P.polarBody hP0 : Set E) ≤
      (1 - δ)⁻¹ ^ n * volume.real (Z.polarBody hZ : Set E) :=
    (measureReal_mono hpolar_le ((1 - δ)⁻¹ • Z.polarBody hZ).isCompact.measure_lt_top.ne).trans_eq
      (by rw [coe_smul, measureReal_def,
        Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr h1sub.le),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr h1sub.le) _),
        measureReal_def])
  have hP_le : P.mahlerVolume hP0 ≤ ((1 + δ) / (1 - δ)) ^ n * Z.mahlerVolume hZ := by
    rw [mahlerVolume_def, mahlerVolume_def]
    calc volume.real (P : Set E) * volume.real (P.polarBody hP0 : Set E)
        ≤ ((1 + δ) ^ n * volume.real (Z : Set E)) *
            ((1 - δ)⁻¹ ^ n * volume.real (Z.polarBody hZ : Set E)) :=
          mul_le_mul hvolP hvolPp measureReal_nonneg (by positivity)
      _ = ((1 + δ) / (1 - δ)) ^ n *
            (volume.real (Z : Set E) * volume.real (Z.polarBody hZ : Set E)) := by
          rw [div_pow, inv_pow]; ring
  calc M ≤ P.mahlerVolume hP0 :=
        four_pow_div_factorial_le_mahlerVolume_of_isOriginSymmetricZonotope hP_zono hP0
    _ ≤ ((1 + δ) / (1 - δ)) ^ n * Z.mahlerVolume hZ := hP_le
    _ ≤ (1 + ε) * Z.mahlerVolume hZ := mul_le_mul_of_nonneg_right hδ_lt.le hZ_pos.le

/-- **Cube Equality in Reisner's Theorem**: the image of `euclideanUnitCube (finrank ℝ E)` under
any continuous linear equivalence `T` onto `E` is an origin-symmetric zonotope and zonoid attaining
Mahler volume `4 ^ n / n!`. -/
theorem mahlerVolume_map_euclideanUnitCube_eq
    (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E) :
    let Z := (euclideanUnitCube (finrank ℝ E)).map T.toContinuousLinearMap
    Z.IsOriginSymmetricZonotope ∧ Z.IsCenteredZonoid ∧
      ∃ hZ : (0 : E) ∈ interior (Z : Set E),
        Z.mahlerVolume hZ = (4 : ℝ) ^ (finrank ℝ E) / ((finrank ℝ E).factorial : ℝ) := by
  let Z := (euclideanUnitCube (finrank ℝ E)).map T.toContinuousLinearMap
  have hZ_zono : Z.IsOriginSymmetricZonotope :=
    (isOriginSymmetricZonotope_euclideanUnitCube (finrank ℝ E)).map _
  have hZ : (0 : E) ∈ interior (Z : Set E) := by
    dsimp [Z]; rw [coe_map]
    change (0 : E) ∈ interior (T.toHomeomorph '' (euclideanUnitCube (finrank ℝ E) : Set _))
    rw [← T.toHomeomorph.image_interior]
    exact ⟨0, zero_mem_interior_euclideanUnitCube (finrank ℝ E), map_zero T⟩
  refine ⟨hZ_zono, hZ_zono.isCenteredZonoid, hZ, ?_⟩
  rw [mahlerVolume_map_cle T (euclideanUnitCube (finrank ℝ E))
    (zero_mem_interior_euclideanUnitCube (finrank ℝ E)), mahlerVolume_euclideanUnitCube]

/-- Positive witness in `EuclideanSpace ℝ (Fin 2)`: `euclideanUnitCube 2` is an origin-symmetric
zonotope and zonoid attaining equality `8` in Reisner's bound. -/
theorem euclideanUnitCube_two_witness :
    (euclideanUnitCube 2).IsOriginSymmetricZonotope ∧ (euclideanUnitCube 2).IsCenteredZonoid ∧
      (euclideanUnitCube 2).mahlerVolume (zero_mem_interior_euclideanUnitCube 2) = 8 :=
  ⟨isOriginSymmetricZonotope_euclideanUnitCube 2, isCenteredZonoid_euclideanUnitCube 2, by
    rw [mahlerVolume_euclideanUnitCube]; norm_num⟩

end ReisnerMahler

end ConvexBody
