module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovCompactness

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Discrete-to-Continuous Kružkov Entropy Passage for the Lax–Friedrichs Scheme

Establishes Lipschitz continuity of the Kružkov entropy flux vector, local $L^1$ continuity of the
Kružkov entropy pairing, and the discrete-to-continuous Kružkov entropy inequality passage for
$L^1_{\mathrm{loc}}$-convergent sequences of multidimensional Lax–Friedrichs approximations.

## Main declarations

- `kruzkovVectorFlux_lip`: Lipschitz bound on the Kružkov entropy flux vector on $[-B, B]$.
- `tendsto_entropy_integral_of_l1_tendsto`: local $L^1$ continuity of the Kružkov entropy pairing
  against non-negative smooth compactly supported test functions.
- `lfApprox_limit_entropy_ineq`: passage from the discrete Kružkov entropy inequality of
  `lfApprox` to the continuous Kružkov entropy inequality for any local $L^1$ limit.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

section DiscreteToContinuousEntropy

variable {d : ℕ}

/-- Lipschitz bound on `kruzkovVectorFlux F k` over $[-B, B]$ with constant
`2 * lfMaxSpeed F B` for a $C^1$ flux $F$. -/
lemma kruzkovVectorFlux_lip {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} {a b : ℝ} (ha : a ∈ Set.Icc (-B) B) (hb : b ∈ Set.Icc (-B) B) (k : ℝ) :
    ‖kruzkovVectorFlux F k a - kruzkovVectorFlux F k b‖ ≤ 2 * lfMaxSpeed F B * |a - b| := by
  rw [kruzkovVectorFlux_eq_max_min, kruzkovVectorFlux_eq_max_min]
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  by_cases h1 : B < k
  · have hma : max a k = k := max_eq_right (ha.2.trans h1.le)
    have hmb : max b k = k := max_eq_right (hb.2.trans h1.le)
    have hna : min a k = a := min_eq_left (ha.2.trans h1.le)
    have hnb : min b k = b := min_eq_left (hb.2.trans h1.le)
    rw [hma, hmb, hna, hnb, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (norm_flux_sub_le_lfMaxSpeed hF ha hb).trans (by nlinarith [abs_nonneg (a - b)])
  · by_cases h2 : k < -B
    · have hma : max a k = a := max_eq_left (h2.le.trans ha.1)
      have hmb : max b k = b := max_eq_left (h2.le.trans hb.1)
      have hna : min a k = k := min_eq_right (h2.le.trans ha.1)
      have hnb : min b k = k := min_eq_right (h2.le.trans hb.1)
      rw [hma, hmb, hna, hnb, sub_sub_sub_cancel_right]
      exact (norm_flux_sub_le_lfMaxSpeed hF ha hb).trans (by nlinarith [abs_nonneg (a - b)])
    · have hk : k ∈ Set.Icc (-B) B := ⟨not_lt.mp h2, not_lt.mp h1⟩
      have hma : max a k ∈ Set.Icc (-B) B := ⟨le_max_of_le_left ha.1, max_le ha.2 hk.2⟩
      have hmb : max b k ∈ Set.Icc (-B) B := ⟨le_max_of_le_left hb.1, max_le hb.2 hk.2⟩
      have hna : min a k ∈ Set.Icc (-B) B := ⟨le_min ha.1 hk.1, min_le_of_left_le ha.2⟩
      have hnb : min b k ∈ Set.Icc (-B) B := ⟨le_min hb.1 hk.1, min_le_of_left_le hb.2⟩
      have hrew : (F (max a k) - F (min a k)) - (F (max b k) - F (min b k)) =
          (F (max a k) - F (max b k)) - (F (min a k) - F (min b k)) := by abel
      rw [hrew]
      have hmax_lip : |max a k - max b k| ≤ |a - b| := abs_max_sub_max_le_abs a b k
      have hmin_lip : |min a k - min b k| ≤ |a - b| := by
        rw [abs_le]
        rcases le_total a k with h1' | h1' <;> rcases le_total b k with h2' | h2' <;>
          simp only [min_eq_left, min_eq_right, h1', h2'] <;>
          exact ⟨by linarith [le_abs_self (a - b), neg_abs_le (a - b), abs_nonneg (a - b)],
                 by linarith [le_abs_self (a - b), neg_abs_le (a - b), abs_nonneg (a - b)]⟩
      exact (norm_sub_le _ _).trans (by
        have hb1 := norm_flux_sub_le_lfMaxSpeed hF hma hmb
        have hb2 := norm_flux_sub_le_lfMaxSpeed hF hna hnb
        nlinarith)

private lemma abs_sub_deriv_mul_le_of_lip {g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : Differentiable ℝ g) (hglip : ∀ s₁ s₂, |deriv g s₁ - deriv g s₂| ≤ L * |s₁ - s₂|)
    (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |g (a + δ) - g a - δ * deriv g a| ≤ L * δ ^ 2 := by
  rcases hδ.eq_or_lt with rfl | hpos
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g (lt_add_of_pos_right a hpos)
      hg.continuous.continuousOn (fun x _ ↦ hg x |>.differentiableWithinAt)
    have heq : g (a + δ) - g a = δ * deriv g ξ := by
      have h1 : (a + δ) - a = δ := by ring
      rw [h1] at hslope
      field_simp [hpos.ne'] at hslope
      linarith
    rw [heq, ← mul_sub, abs_mul, abs_of_pos hpos]
    have hξ_dist : |ξ - a| ≤ δ := by
      rw [abs_le]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    calc
      δ * |deriv g ξ - deriv g a| ≤ δ * (L * |ξ - a|) :=
        mul_le_mul_of_nonneg_left (hglip ξ a) hpos.le
      _ ≤ δ * (L * δ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ_dist hL) hpos.le
      _ = L * δ ^ 2 := by ring

private lemma test_deriv_bounds {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ p, ‖fderiv ℝ φ p‖ ≤ C) ∧
      (∀ p q, ‖fderiv ℝ φ p - fderiv ℝ φ q‖ ≤ C * ‖p - q‖) := by
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (m := 1) (by simp)
  have hcs1 : HasCompactSupport (fderiv ℝ φ) := hφ_cs.fderiv ℝ
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := hcs1.fderiv ℝ
  obtain ⟨C₁, hC₁⟩ := hcs1.isCompact.exists_bound_of_continuousOn hcd1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hcs2.isCompact.exists_bound_of_continuousOn
    (hcd1.continuous_fderiv one_ne_zero).continuousOn
  let C := max (max C₁ C₂) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hb1 : ∀ p, ‖fderiv ℝ φ p‖ ≤ C := fun p ↦ by
    by_cases hp : p ∈ tsupport (fderiv ℝ φ)
    · exact (hC₁ p hp).trans ((le_max_left C₁ C₂).trans (le_max_left _ 0))
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact hC0
  have hb2 : ∀ p, ‖fderiv ℝ (fderiv ℝ φ) p‖ ≤ C := fun p ↦ by
    by_cases hp : p ∈ tsupport (fderiv ℝ (fderiv ℝ φ))
    · exact (hC₂ p hp).trans ((le_max_right C₁ C₂).trans (le_max_left _ 0))
    · rw [image_eq_zero_of_notMem_tsupport hp, norm_zero]; exact hC0
  refine ⟨C, hC0, hb1, fun p q ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ hcd1.differentiable one_ne_zero x) (fun x _ ↦ hb2 x) convex_univ trivial trivial

private lemma fderiv_snd_eq_fderiv {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 v = fderiv ℝ φ p (0, v) := by
  have hd1 := ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
  simpa [Function.comp_def] using DFunLike.congr_fun hd1 v

private lemma setIntegral_Ioi_eq_sum_cells {h τ : ℝ} (hh : 0 < h) (hτ : 0 < τ)
    {N_T K : ℕ} {g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_int : Integrable g volume)
    (hg_supp : ∀ p, g p ≠ 0 →
      p.1 ∈ Set.Ioo (0 : ℝ) ((N_T : ℝ) * τ) ∧ gridIndex h p.2 ∈ gridBox K) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))), g p =
      ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
        ∫ p in Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ gridCell h j, g p := by
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  have hD_eq : ∫ p in D, g p = ∫ p, g p := by
    rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ D
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      by_contra hne
      exact hp ⟨(hg_supp p (Ne.symm hne)).1.1, trivial⟩
  let cell : ℕ → (Fin d → ℤ) → Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    fun n j ↦ Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ gridCell h j
  have hcell_meas : ∀ n j, MeasurableSet (cell n j) := fun n j ↦
    measurableSet_Ico.prod (measurableSet_gridCell h j)
  have hfun : g = fun p ↦ ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K, (cell n j).indicator g p :=
    funext fun p ↦ by
      by_cases hgp : g p = 0
      · rw [hgp]
        symm
        refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hmem : p ∈ cell n j
        · rw [Set.indicator_of_mem hmem, hgp]
        · rw [Set.indicator_of_notMem hmem]
      · obtain ⟨hp1, hp2⟩ := hg_supp p hgp
        let n₀ : ℕ := ⌊p.1 / τ⌋₊
        have hn₀_lt : n₀ < N_T := by
          have h1 : (n₀ : ℝ) ≤ p.1 / τ := Nat.floor_le (div_nonneg hp1.1.le hτ.le)
          have h2 : p.1 / τ < (N_T : ℝ) := (div_lt_iff₀ hτ).mpr hp1.2
          exact_mod_cast (h1.trans_lt h2)
        have hp1_mem : p.1 ∈ Set.Ico ((n₀ : ℝ) * τ) (((n₀ + 1 : ℕ) : ℝ) * τ) := by
          refine ⟨(le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg hp1.1.le hτ.le)), ?_⟩
          push_cast
          exact (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (p.1 / τ))
        let j₀ := gridIndex h p.2
        have hp_mem : p ∈ cell n₀ j₀ := ⟨hp1_mem, (mem_gridCell_iff hh j₀ p.2).mpr rfl⟩
        rw [Finset.sum_eq_single n₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [Set.indicator_of_mem hp_mem]
          · intro j _ hne
            have hnot : p ∉ cell n₀ j := fun hmem ↦
              hne ((mem_gridCell_iff hh j p.2).mp hmem.2).symm
            rw [Set.indicator_of_notMem hnot]
          · intro hnot; exact absurd hp2 hnot
        · intro n _ hne
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : p ∉ cell n j := fun hmem ↦ hne (by
            have hfl : ⌊p.1 / τ⌋₊ = n := (Nat.floor_eq_iff (div_nonneg hp1.1.le hτ.le)).mpr
              ⟨(le_div_iff₀ hτ).mpr hmem.1.1,
                (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add] using hmem.1.2)⟩
            exact hfl.symm)
          rw [Set.indicator_of_notMem hnot]
        · intro hnot; exact absurd (Finset.mem_range.mpr hn₀_lt) hnot
  conv_lhs => rw [hD_eq, hfun]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ integral_indicator (hcell_meas n j)
    · intro j _
      exact hg_int.indicator (hcell_meas n j)
  · intro n _
    exact integrable_finsetSum _ fun j _ ↦ hg_int.indicator (hcell_meas n j)

private lemma entropyIntegrand_integrable {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_meas : Measurable (Function.uncurry v)) (hv_bdd : ∀ t ≥ 0, ∀ x, |v t x| ≤ B)
    (k : ℝ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |v p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))) volume := by
  have hφ_cd : ContDiff ℝ ∞ φ := hφ.isSmoothCompactTestOn.contDiff
  have hφ_1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hφ_cs : HasCompactSupport φ := hφ.isSmoothCompactTestOn.hasCompactSupport
  have hφ_sub := hφ.isSmoothCompactTestOn.tsupport_subset
  obtain ⟨C_φ, hC_φ0, hC_φ1, _⟩ := test_deriv_bounds hφ_cd hφ_cs
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isCompact.isBounded.subset_closedBall
    (0 : ℝ × EuclideanSpace ℝ (Fin d))
  let cyl : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R₀
  have hcyl_meas : MeasurableSet cyl := measurableSet_closedBall
  have hcyl_lt : volume cyl < (∞ : ℝ≥0∞) :=
    (ProperSpace.isCompact_closedBall _ _).measure_lt_top
  obtain ⟨M_F0, hM_F0⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  let M_F : ℝ := max M_F0 0 + ‖F k‖
  have hflux_bdd : ∀ s ∈ Set.Icc (-B) B, ‖kruzkovVectorFlux F k s‖ ≤ M_F := fun s hs ↦ by
    rw [kruzkovVectorFlux_apply, norm_smul, Real.norm_eq_abs]
    have hsign : |Real.sign (s - k)| ≤ 1 := by
      rcases lt_trichotomy (s - k) 0 with h | h | h <;>
        simp [Real.sign_of_neg, Real.sign_of_pos, h]
    refine (mul_le_mul_of_nonneg_right hsign (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact (norm_sub_le _ _).trans (by linarith [hM_F0 s hs, le_max_left M_F0 0])
  have hmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |v p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))) := by
    have hm_t : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        deriv (fun s ↦ φ (s, p.2)) p.1) := by
      have heq_t : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
          fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))))
            (fderiv ℝ φ p) := funext fun p ↦ deriv_fst_eq_fderiv hφ_1 p
      rw [heq_t]
      have hcont := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
        ).continuous.comp (hφ_cd.continuous_fderiv (by simp))
      exact hcont.measurable
    have hm_f : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        kruzkovVectorFlux F k (v p.1 p.2)) := by
      have : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ kruzkovVectorFlux F k (v p.1 p.2)) =
          fun p ↦ F (max (v p.1 p.2) k) - F (min (v p.1 p.2) k) :=
        funext fun p ↦ kruzkovVectorFlux_eq_max_min F k (v p.1 p.2)
      rw [this]
      exact (hF.continuous.measurable.comp (hv_meas.max measurable_const)).sub
        (hF.continuous.measurable.comp (hv_meas.min measurable_const))
    have hm_x : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))) := by
      have heq : (fun p ↦ fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))) =
          fun p ↦ ∑ i : Fin d, (kruzkovVectorFlux F k (v p.1 p.2)) i *
            (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
              (fderiv ℝ φ p) := funext fun p ↦ by
        rw [fderiv_snd_eq_fderiv hφ_1 p]
        have hv : kruzkovVectorFlux F k (v p.1 p.2) =
            ∑ i : Fin d, (kruzkovVectorFlux F k (v p.1 p.2) i) •
              EuclideanSpace.single i (1 : ℝ) := by
          ext m; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
        have hpv : ((0 : ℝ), kruzkovVectorFlux F k (v p.1 p.2)) =
            ∑ i : Fin d, (kruzkovVectorFlux F k (v p.1 p.2) i) •
              ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) :=
          Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using hv)
        rw [hpv, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]; rfl
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hcoord : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (kruzkovVectorFlux F k (v p.1 p.2)) i) :=
        ((EuclideanSpace.proj i).continuous.measurable).comp hm_f
      have hderiv : Measurable (fun p ↦
          (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))
            (fderiv ℝ φ p)) :=
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).continuous.comp
          (hφ_cd.continuous_fderiv (by simp))).measurable
      exact hcoord.mul hderiv
    exact ((continuous_abs.measurable.comp (hv_meas.sub measurable_const)).mul hm_t).add hm_x
  refine Integrable.mono ((integrableOn_const (C := ((B + |k|) + M_F) * C_φ)
    hcyl_lt.ne).integrable_indicator hcyl_meas) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p ∈ tsupport φ
  · have hpc : p ∈ cyl := hR₀ hp
    have ht0 : 0 ≤ p.1 := (hφ_sub hp).1.le
    rw [Set.indicator_of_mem hpc, Real.norm_eq_abs,
      Real.norm_of_nonneg (show 0 ≤ ((B + |k|) + M_F) * C_φ by positivity)]
    have hdt : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ C_φ := by
      rw [deriv_fst_eq_fderiv hφ_1 p, ← Real.norm_eq_abs]
      refine ((fderiv ℝ φ p).le_opNorm (1, 0)).trans ?_
      have h1 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
      rw [h1, mul_one]; exact hC_φ1 p
    have hdx : |fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))| ≤
        C_φ * M_F := by
      rw [fderiv_snd_eq_fderiv hφ_1 p, ← Real.norm_eq_abs]
      refine ((fderiv ℝ φ p).le_opNorm (0, _)).trans ?_
      have h1 : ‖((0 : ℝ), kruzkovVectorFlux F k (v p.1 p.2))‖ =
          ‖kruzkovVectorFlux F k (v p.1 p.2)‖ := by simp [Prod.norm_def]
      rw [h1]
      exact mul_le_mul (hC_φ1 p) (hflux_bdd _ (abs_le.mp (hv_bdd p.1 ht0 p.2)))
        (norm_nonneg _) hC_φ0
    have h1 : |v p.1 p.2 - k| * |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ (B + |k|) * C_φ :=
      mul_le_mul ((abs_sub _ _).trans (by linarith [hv_bdd p.1 ht0 p.2])) hdt
        (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_abs]; linarith)
  · have h0 : |v p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2)) = 0 := by
      rw [deriv_fst_eq_fderiv hφ_1 p, fderiv_snd_eq_fderiv hφ_1 p,
        fderiv_eq_zero_of_notMem_tsupport hp]
      simp
    rw [h0, norm_zero]
    exact norm_nonneg _

/-- Local $L^1$ continuity of the Kružkov entropy pairing against non-negative smooth compactly
supported test functions. -/
lemma tendsto_entropy_integral_of_l1_tendsto {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B)
    {w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : ∀ m, Measurable (Function.uncurry (w m)))
    (hw_bdd : ∀ m, ∀ t ≥ 0, ∀ x, |w m t x| ≤ B)
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B)
    (hl1_conv : ∀ K : ℕ, Filter.Tendsto
      (fun m ↦ ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
          |w m t x - u t x|)
      Filter.atTop (nhds 0))
    (k : ℝ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    Filter.Tendsto
      (fun m ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        (|w m p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (w m p.1 p.2))))
      Filter.atTop
      (nhds (∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
        (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (u p.1 p.2))))) := by
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  let entInt : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v p ↦ |v p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
      fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (v p.1 p.2))
  have hφ_cd : ContDiff ℝ ∞ φ := hφ.isSmoothCompactTestOn.contDiff
  have hφ_1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hφ_cs : HasCompactSupport φ := hφ.isSmoothCompactTestOn.hasCompactSupport
  have hφ_sub := hφ.isSmoothCompactTestOn.tsupport_subset
  obtain ⟨C_φ, hC_φ0, hC_φ1, _⟩ := test_deriv_bounds hφ_cd hφ_cs
  obtain ⟨R₀, hR₀⟩ := hφ_cs.isCompact.isBounded.subset_closedBall
    (0 : ℝ × EuclideanSpace ℝ (Fin d))
  let K : ℕ := ⌈max R₀ 0⌉₊
  let cyl : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Icc (0 : ℝ) (K + 1 : ℝ) ×ˢ Metric.closedBall 0 (K + 1 : ℝ)
  have hcyl_meas : MeasurableSet cyl := measurableSet_Icc.prod measurableSet_closedBall
  have hcyl_lt : volume cyl < (∞ : ℝ≥0∞) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp)
      (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top
  have hsub_cyl : tsupport φ ⊆ cyl := fun p hp ↦ by
    have hnorm : ‖p‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hp
    have hRK : R₀ ≤ (K + 1 : ℝ) :=
      (le_max_left R₀ 0).trans ((Nat.le_ceil _).trans (by linarith))
    have h1 : |p.1| ≤ (K + 1 : ℝ) :=
      (show |p.1| ≤ ‖p‖ by rw [← Real.norm_eq_abs]; exact norm_fst_le p).trans (hnorm.trans hRK)
    have h2 : ‖p.2‖ ≤ (K + 1 : ℝ) := (norm_snd_le p).trans (hnorm.trans hRK)
    exact ⟨⟨(hφ_sub hp).1.le, (abs_le.mp h1).2⟩, by simpa [Metric.mem_closedBall] using h2⟩
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  have hu_int : Integrable (entInt u) volume :=
    entropyIntegrand_integrable hF hB hu_meas hu_bdd k hφ
  have hdiff_le : ∀ m : ℕ, ‖(∫ p in D, entInt (w m) p) - (∫ p in D, entInt u p)‖ ≤
      (1 + 2 * M) * C_φ *
        ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
            |w m t x - u t x| := fun m ↦ by
    have hw_int : Integrable (entInt (w m)) volume :=
      entropyIntegrand_integrable hF hB (hw_meas m) (hw_bdd m) k hφ
    rw [← integral_sub hw_int.integrableOn hu_int.integrableOn, Real.norm_eq_abs]
    have hzero_out : ∀ p ∉ tsupport φ, entInt (w m) p - entInt u p = 0 := fun p hp ↦ by
      simp [entInt, deriv_fst_eq_fderiv hφ_1 p, fderiv_snd_eq_fderiv hφ_1 p,
        fderiv_eq_zero_of_notMem_tsupport hp]
    have hD_eq_cyl : ∫ p in D, (entInt (w m) p - entInt u p) =
        ∫ p in cyl, (entInt (w m) p - entInt u p) := by
      rw [← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
        ← integral_indicator hcyl_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ tsupport φ
      · rw [Set.indicator_of_mem (hφ_sub hp), Set.indicator_of_mem (hsub_cyl hp)]
      · trans (0 : ℝ)
        · exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hzero_out p hp
        · symm; exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hzero_out p hp
    rw [hD_eq_cyl]
    have hdom_int : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (1 + 2 * M) * C_φ * |w m p.1 p.2 - u p.1 p.2|) cyl volume := by
      refine Integrable.mono'
        (integrableOn_const (C := (1 + 2 * M) * C_φ * (2 * B)) hcyl_lt.ne)
        (measurable_const.mul (continuous_abs.measurable.comp
          ((hw_meas m).sub hu_meas))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hcyl_meas] with p hp
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      linarith [hw_bdd m p.1 hp.1.1 p.2, hu_bdd p.1 hp.1.1 p.2]
    have hpt : ∀ᵐ p ∂volume.restrict cyl,
        |entInt (w m) p - entInt u p| ≤ (1 + 2 * M) * C_φ * |w m p.1 p.2 - u p.1 p.2| := by
      filter_upwards [ae_restrict_mem hcyl_meas] with p hp
      have ht0 : 0 ≤ p.1 := hp.1.1
      have hwb : w m p.1 p.2 ∈ Set.Icc (-B) B := abs_le.mp (hw_bdd m p.1 ht0 p.2)
      have hub : u p.1 p.2 ∈ Set.Icc (-B) B := abs_le.mp (hu_bdd p.1 ht0 p.2)
      have hdt : |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ C_φ := by
        rw [deriv_fst_eq_fderiv hφ_1 p, ← Real.norm_eq_abs]
        refine ((fderiv ℝ φ p).le_opNorm (1, 0)).trans ?_
        have h1 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
        rw [h1, mul_one]; exact hC_φ1 p
      have hsplit : entInt (w m) p - entInt u p =
          (|w m p.1 p.2 - k| - |u p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            fderiv ℝ (fun y ↦ φ (p.1, y)) p.2
              (kruzkovVectorFlux F k (w m p.1 p.2) - kruzkovVectorFlux F k (u p.1 p.2)) := by
        dsimp only [entInt]; rw [map_sub]; ring
      rw [hsplit]
      have ht_term : |(|w m p.1 p.2 - k| - |u p.1 p.2 - k|) * deriv (fun s ↦ φ (s, p.2)) p.1| ≤
          C_φ * |w m p.1 p.2 - u p.1 p.2| := by
        rw [abs_mul]
        have h1 : |(|w m p.1 p.2 - k| - |u p.1 p.2 - k|)| ≤ |w m p.1 p.2 - u p.1 p.2| := by
          simpa [sub_sub_sub_cancel_right] using
            abs_abs_sub_abs_le_abs_sub (w m p.1 p.2 - k) (u p.1 p.2 - k)
        calc
          |(|w m p.1 p.2 - k| - |u p.1 p.2 - k|)| * |deriv (fun s ↦ φ (s, p.2)) p.1|
              ≤ |w m p.1 p.2 - u p.1 p.2| * C_φ :=
            mul_le_mul h1 hdt (abs_nonneg _) (abs_nonneg _)
          _ = C_φ * |w m p.1 p.2 - u p.1 p.2| := mul_comm _ _
      have hx_term : |fderiv ℝ (fun y ↦ φ (p.1, y)) p.2
            (kruzkovVectorFlux F k (w m p.1 p.2) - kruzkovVectorFlux F k (u p.1 p.2))| ≤
          2 * M * C_φ * |w m p.1 p.2 - u p.1 p.2| := by
        rw [fderiv_snd_eq_fderiv hφ_1 p, ← Real.norm_eq_abs]
        refine ((fderiv ℝ φ p).le_opNorm (0, _)).trans ?_
        have h1 : ‖((0 : ℝ), kruzkovVectorFlux F k (w m p.1 p.2) -
            kruzkovVectorFlux F k (u p.1 p.2))‖ =
            ‖kruzkovVectorFlux F k (w m p.1 p.2) - kruzkovVectorFlux F k (u p.1 p.2)‖ := by
          simp [Prod.norm_def]
        rw [h1]
        have hlip := kruzkovVectorFlux_lip hF hwb hub k
        have := mul_le_mul (hC_φ1 p) hlip (norm_nonneg _) hC_φ0
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    calc
      |∫ p in cyl, (entInt (w m) p - entInt u p)|
          ≤ ∫ p in cyl, |entInt (w m) p - entInt u p| := abs_integral_le_integral_abs
      _ ≤ ∫ p in cyl, (1 + 2 * M) * C_φ * |w m p.1 p.2 - u p.1 p.2| :=
        setIntegral_mono_ae_restrict ((hw_int.sub hu_int).abs.integrableOn) hdom_int hpt
      _ = (1 + 2 * M) * C_φ * ∫ p in cyl, |w m p.1 p.2 - u p.1 p.2| := integral_const_mul _ _
      _ = (1 + 2 * M) * C_φ *
          ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
              |w m t x - u t x| := by
        congr 1
        dsimp only [cyl]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        refine integral_prod (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ |w m p.1 p.2 - u p.1 p.2|) ?_
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        refine Integrable.mono' (integrableOn_const (C := 2 * B) hcyl_lt.ne)
          (continuous_abs.measurable.comp ((hw_meas m).sub hu_meas)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hcyl_meas] with p hp
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (by linarith [hw_bdd m p.1 hp.1.1 p.2, hu_bdd p.1 hp.1.1 p.2])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
  simpa only [mul_zero] using (hl1_conv K).const_mul ((1 + 2 * M) * C_φ)

/-- Discrete-to-continuous Kružkov entropy inequality passage for a sequence of Lax–Friedrichs
approximations converging locally in $L^1$ to $u$. -/
lemma lfApprox_limit_entropy_ineq (hd : 1 ≤ d) {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {hseq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hseq m) (hh_le1 : ∀ m, hseq m ≤ 1)
    (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0))
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B)
    (hl1_conv : ∀ K : ℕ, Filter.Tendsto
      (fun m ↦ ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
          |lfApprox F (lfMaxSpeed F B) u₀ (hseq m) t x - u t x|)
      Filter.atTop (nhds 0))
    (k : ℝ) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      (|u p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        fderiv ℝ (fun y ↦ φ (p.1, y)) p.2 (kruzkovVectorFlux F k (u p.1 p.2))) := by
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  have hlam : 0 < lfLam d M := lfLam_pos hd hM
  let D : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  let φ_t : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let φ_x : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ (fun y ↦ φ (p.1, y)) p.2
  let entInt : (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v p ↦ |v p.1 p.2 - k| * φ_t p + φ_x p (kruzkovVectorFlux F k (v p.1 p.2))
  have hφ_cd : ContDiff ℝ ∞ φ := hφ.isSmoothCompactTestOn.contDiff
  have hφ_1 : ContDiff ℝ 1 φ := hφ_cd.of_le (by simp)
  have hφ_cs : HasCompactSupport φ := hφ.isSmoothCompactTestOn.hasCompactSupport
  have hφ_sub : tsupport φ ⊆ D := hφ.isSmoothCompactTestOn.tsupport_subset
  by_cases hemp : (tsupport φ).Nonempty
  · obtain ⟨C_φ, hC_φ0, hC_φ1, hC_φ2⟩ := test_deriv_bounds hφ_cd hφ_cs
    have hφ_lip : ∀ p q, |φ p - φ q| ≤ C_φ * ‖p - q‖ := fun p q ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hφ_1.differentiable one_ne_zero x)
        (fun x _ ↦ hC_φ1 x) convex_univ trivial trivial
    have hφ_t_lip : ∀ p q, |φ_t p - φ_t q| ≤ C_φ * ‖p - q‖ := fun p q ↦ by
      rw [show φ_t p = fderiv ℝ φ p (1, 0) from deriv_fst_eq_fderiv hφ_1 p,
        show φ_t q = fderiv ℝ φ q (1, 0) from deriv_fst_eq_fderiv hφ_1 q,
        ← sub_apply, ← Real.norm_eq_abs]
      refine ((fderiv ℝ φ p - fderiv ℝ φ q).le_opNorm (1, 0)).trans ?_
      have h1 : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))‖ = 1 := by simp [Prod.norm_def]
      rw [h1, mul_one]; exact hC_φ2 p q
    have hφ_x_lip : ∀ p q v, |φ_x p v - φ_x q v| ≤ C_φ * ‖p - q‖ * ‖v‖ := fun p q v ↦ by
      rw [show φ_x p v = fderiv ℝ φ p (0, v) from fderiv_snd_eq_fderiv hφ_1 p v,
        show φ_x q v = fderiv ℝ φ q (0, v) from fderiv_snd_eq_fderiv hφ_1 q v,
        ← sub_apply, ← Real.norm_eq_abs]
      refine ((fderiv ℝ φ p - fderiv ℝ φ q).le_opNorm (0, v)).trans ?_
      have h1 : ‖((0 : ℝ), v)‖ = ‖v‖ := by simp [Prod.norm_def]
      rw [h1]; exact mul_le_mul_of_nonneg_right (hC_φ2 p q) (norm_nonneg v)
    have hφ_x_expand : ∀ p (v : EuclideanSpace ℝ (Fin d)),
        φ_x p v = ∑ i : Fin d, v i * φ_x p (EuclideanSpace.single i 1) := fun p v ↦ by
      have hv : v = ∑ i : Fin d, (v i) • EuclideanSpace.single i (1 : ℝ) := by
        ext m; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    -- Compact support box [t_min, t_max] × closedBall 0 R_φ
    have hcpct1 : IsCompact (Prod.fst '' tsupport φ) := hφ_cs.isCompact.image continuous_fst
    obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
      hcpct1.exists_isMinOn (hemp.image Prod.fst) continuousOn_id
    obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ :=
      hcpct1.exists_isMaxOn (hemp.image Prod.fst) continuousOn_id
    have ht_min_pos : 0 < t_min := by
      rcases ht_min_mem with ⟨p, hp, rfl⟩; exact (hφ_sub hp).1
    have ht_max_pos : 0 < t_max := ht_min_pos.trans_le (ht_min_le ht_max_mem)
    have hcpct2 : IsCompact (Prod.snd '' tsupport φ) := hφ_cs.isCompact.image continuous_snd
    obtain ⟨R₀, hR₀⟩ := hcpct2.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R_φ : ℝ := max R₀ 1
    have hR_φ : 0 ≤ R_φ := by positivity
    have hsupp_box : ∀ p ∈ tsupport φ,
        p.1 ∈ Set.Icc t_min t_max ∧ p.2 ∈ Metric.closedBall 0 R_φ := fun p hp ↦
      ⟨⟨ht_min_le ⟨p, hp, rfl⟩, ht_max_ge ⟨p, hp, rfl⟩⟩,
        Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ ⟨p, hp, rfl⟩)⟩
    -- Uniform bound M_F on ‖kruzkovVectorFlux F k s‖ for |s| ≤ B
    obtain ⟨M_F0, hM_F0⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      hF.continuous.continuousOn
    let M_F : ℝ := max M_F0 0 + ‖F k‖
    have hM_F0_nn : 0 ≤ M_F := by positivity
    have hflux_bdd : ∀ s ∈ Set.Icc (-B) B, ‖kruzkovVectorFlux F k s‖ ≤ M_F := fun s hs ↦ by
      rw [kruzkovVectorFlux_apply, norm_smul, Real.norm_eq_abs]
      have hsign : |Real.sign (s - k)| ≤ 1 := by
        rcases lt_trichotomy (s - k) 0 with h | h | h <;>
          simp [Real.sign_of_neg, Real.sign_of_pos, h]
      refine (mul_le_mul_of_nonneg_right hsign (norm_nonneg _)).trans ?_
      rw [one_mul]
      exact (norm_sub_le _ _).trans (by linarith [hM_F0 s hs, le_max_left M_F0 0])
    -- Step A: I_cont(lfApprox m) → I_cont(u)
    have hcont_tendsto : Filter.Tendsto (fun m ↦ ∫ p in D, entInt (lfApprox F M u₀ (hseq m)) p)
        Filter.atTop (nhds (∫ p in D, entInt u p)) :=
      tendsto_entropy_integral_of_l1_tendsto hF hB
        (fun m ↦ lfApprox_measurable F M u₀ (hseq m))
        (fun m t _ x ↦ lfApprox_abs_le hd hF hB hu₀_b (hseq m) t x)
        hu_meas hu_bdd hl1_conv k hφ
    -- Step B: uniform O(hseq m) discrete-to-continuous comparison for every m
    let V_box : ℝ := (t_max + 3 * lfLam d M) * (2 * R_φ + 9) ^ d
    let diam : ℝ := max (lfLam d M) (Real.sqrt d)
    let C_err : ℝ :=
      V_box * (C_φ * (B + |k|) * lfLam d M) +
      (t_max + 3 * lfLam d M) * (d : ℝ) * (3 * M * C_φ) * ((2 * R + 8) ^ d * (L : ℝ)) +
      V_box * (d : ℝ) * (C_φ * (1 + lfLam d M) * M_F) +
      V_box * (((B + |k|) + M_F) * C_φ * diam)
    have hstep_m : ∀ m : ℕ, 0 ≤ (∫ p in D, entInt (lfApprox F M u₀ (hseq m)) p) +
        C_err * hseq m := fun m ↦ by
      set h := hseq m
      have hh : 0 < h := hh_pos m
      have hh1 : h ≤ 1 := hh_le1 m
      set τ := lfLam d M * h
      have hτ : 0 < τ := mul_pos hlam hh
      have hτ_le : τ ≤ lfLam d M := mul_le_of_le_one_right hlam.le hh1
      let N_T : ℕ := ⌈t_max / τ⌉₊ + 2
      let N_x : ℕ := ⌈R_φ / h⌉₊ + 1
      let K : ℕ := N_x + 2
      let U : ℕ → (Fin d → ℤ) → ℝ := fun n ↦ (lfStep F M)^[n] (fun j ↦ u₀ (gridPt h j))
      let w := lfApprox F M u₀ h
      have hU_b : ∀ n j, U n j ∈ Set.Icc (-B) B := fun n j ↦
        lfIter_mem_Icc hd hF hB (fun j' ↦ abs_le.mp (hu₀_b _)) n j
      have hNT_gt : t_max < (N_T : ℝ) * τ := by
        have h1 : t_max / τ < (N_T : ℝ) := by
          dsimp only [N_T]; push_cast; linarith [Nat.le_ceil (t_max / τ)]
        exact (div_lt_iff₀ hτ).mp h1
      have hNT_le : (N_T : ℝ) * τ ≤ t_max + 3 * lfLam d M := by
        have h1 : (N_T : ℝ) < t_max / τ + 3 := by
          dsimp only [N_T]; push_cast
          linarith [Nat.ceil_lt_add_one (div_nonneg ht_max_pos.le hτ.le)]
        have h2 := mul_lt_mul_of_pos_right h1 hτ
        have h3 : (t_max / τ + 3) * τ = t_max + 3 * τ := by field_simp [hτ.ne']
        linarith
      have hK_vol : ((gridBox (d := d) K).card : ℝ) * h ^ d ≤ (2 * R_φ + 9) ^ d := by
        rw [card_gridBox, Nat.cast_pow, ← mul_pow]
        have h1 : ((2 * K + 1 : ℕ) : ℝ) < 2 * (R_φ / h) + 9 := by
          dsimp only [K, N_x]; push_cast
          linarith [Nat.ceil_lt_add_one (div_nonneg hR_φ hh.le)]
        have h2 := mul_lt_mul_of_pos_right h1 hh
        have h3 : (2 * (R_φ / h) + 9) * h = 2 * R_φ + 9 * h := by field_simp [hh.ne']
        exact pow_le_pow_left₀ (by positivity) (by linarith) d
      have hbox_vol : (N_T : ℝ) * ((gridBox (d := d) K).card : ℝ) * (τ * h ^ d) ≤ V_box := by
        have hrew : (N_T : ℝ) * ((gridBox (d := d) K).card : ℝ) * (τ * h ^ d) =
            ((N_T : ℝ) * τ) * (((gridBox (d := d) K).card : ℝ) * h ^ d) := by ring
        rw [hrew]
        exact mul_le_mul hNT_le hK_vol
          (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hh.le d))
          (by linarith [ht_max_pos, hlam])
      -- 1. Discrete Kružkov entropy inequality: 0 ≤ I_disc
      have hφ0 : ∀ j, φ (0, gridPt h j) = 0 := fun j ↦
        eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hsupp_box _ hm).1.1]
      have hφT : ∀ j, φ ((N_T : ℝ) * τ, gridPt h j) = 0 := fun j ↦
        eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hsupp_box _ hm).1.2]
      have hφx : ∀ n, ∀ j ∉ gridBox N_x, φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) = 0 :=
        fun n j hj ↦ eq_zero_of_notMem_tsupport fun hm ↦
          gridPt_notMem_closedBall hh (by simpa [N_x, max_eq_left hR_φ] using hj)
            (hsupp_box _ hm).2
      have hdisc_nn := lfApprox_discrete_entropy_ineq hd hF hB hu₀_b hh k hφ.nonneg
        (N_T := N_T) (N_x := N_x) (K := K) le_rfl hφ0 hφT hφx
      dsimp only at hdisc_nn
      -- Define I_disc and I_riem
      let I_disc : ℝ := h ^ d * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
        ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j)) * |U n j - k| +
          lfLam d M * ∑ i : Fin d,
            (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
              φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
              lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)))
      let entVal : ℕ → (Fin d → ℤ) → ℝ := fun n j ↦
        |U n j - k| * φ_t ((n : ℝ) * τ, gridPt h j) +
          φ_x ((n : ℝ) * τ, gridPt h j) (kruzkovVectorFlux F k (U n j))
      let I_riem : ℝ := τ * h ^ d * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K, entVal n j
      -- 2. Bound |I_disc - I_riem|
      have hgridPt_shift : ∀ (j : Fin d → ℤ) (i : Fin d),
          gridPt h (j + Pi.single i 1) = gridPt h j + h • EuclideanSpace.single i (1 : ℝ) :=
        fun j i ↦ by
          ext r
          by_cases hri : r = i
          · subst hri; simp [EuclideanSpace.single]; ring
          · simp [EuclideanSpace.single, hri]
      have htime_err : ∀ n j,
          |(((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j)) -
            τ * φ_t ((n : ℝ) * τ, gridPt h j)) * |U n j - k|)| ≤
          τ * (C_φ * (B + |k|) * lfLam d M * h) := fun n j ↦ by
        have hstep_t : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
        rw [hstep_t, abs_mul, abs_abs]
        let g : ℝ → ℝ := fun s ↦ φ (s, gridPt h j)
        have hg_diff : Differentiable ℝ g := fun s ↦
          ((hφ_1.differentiable one_ne_zero (s, gridPt h j)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_id s).prodMk (hasDerivAt_const s (gridPt h j)))).differentiableAt
        have hg_lip : ∀ s₁ s₂, |deriv g s₁ - deriv g s₂| ≤ C_φ * |s₁ - s₂| := fun s₁ s₂ ↦ by
          have h1 := hφ_t_lip (s₁, gridPt h j) (s₂, gridPt h j)
          have hnorm : ‖(s₁, gridPt h j) - (s₂, gridPt h j)‖ = |s₁ - s₂| := by
            simp [Prod.norm_def, Real.norm_eq_abs]
          simpa [g, φ_t, hnorm] using h1
        have hmvt := abs_sub_deriv_mul_le_of_lip hC_φ0 hg_diff hg_lip ((n : ℝ) * τ) hτ.le
        have hU_abs : |U n j - k| ≤ B + |k| :=
          (abs_sub _ _).trans (by linarith [abs_le.mpr (hU_b n j)])
        calc
          |g ((n : ℝ) * τ + τ) - g ((n : ℝ) * τ) - τ * deriv g ((n : ℝ) * τ)| * |U n j - k|
              ≤ (C_φ * τ ^ 2) * (B + |k|) :=
            mul_le_mul hmvt hU_abs (abs_nonneg _) (by positivity)
          _ = τ * (C_φ * (B + |k|) * lfLam d M * h) := by dsimp only [τ]; ring
      have hspace_deriv_err : ∀ n j (i : Fin d),
          |((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
              φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) -
            h * φ_x ((n : ℝ) * τ, gridPt h j) (EuclideanSpace.single i 1)) *
            (kruzkovVectorFlux F k (U n j)) i| ≤
          h * (C_φ * (1 + lfLam d M) * M_F * h) := fun n j i ↦ by
        let t₁ := ((n + 1 : ℕ) : ℝ) * τ
        let t₀ := (n : ℝ) * τ
        let xj := gridPt h j
        let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
        have hei_norm : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
        let g : ℝ → ℝ := fun s ↦ φ (t₁, xj + s • ei)
        have hg_has : ∀ s, HasDerivAt g (φ_x (t₁, xj + s • ei) ei) s := fun s ↦ by
          have hline : HasDerivAt (fun r : ℝ ↦ (t₁, xj + r • ei)) (0, ei) s :=
            (hasDerivAt_const s t₁).prodMk
              (by simpa using ((hasDerivAt_id s).smul_const ei).const_add xj)
          have hd := (hφ_1.differentiable one_ne_zero (t₁, xj + s • ei)).hasFDerivAt.comp_hasDerivAt
            s hline
          have heq : (fderiv ℝ φ (t₁, xj + s • ei)) (0, ei) = φ_x (t₁, xj + s • ei) ei :=
            (fderiv_snd_eq_fderiv hφ_1 (t₁, xj + s • ei) ei).symm
          rw [← heq]
          exact hd
        have hg_lip : ∀ s₁ s₂, |deriv g s₁ - deriv g s₂| ≤ C_φ * |s₁ - s₂| := fun s₁ s₂ ↦ by
          rw [(hg_has s₁).deriv, (hg_has s₂).deriv]
          have h1 := hφ_x_lip (t₁, xj + s₁ • ei) (t₁, xj + s₂ • ei) ei
          have hnorm : ‖(t₁, xj + s₁ • ei) - (t₁, xj + s₂ • ei)‖ = |s₁ - s₂| := by
            have hsub : (xj + s₁ • ei) - (xj + s₂ • ei) = (s₁ - s₂) • ei := by
              rw [add_sub_add_left_eq_sub, sub_smul]
            simp [Prod.norm_def, hsub, norm_smul, hei_norm, Real.norm_eq_abs]
          rw [hnorm, hei_norm, mul_one] at h1
          exact h1
        have hmvt : |g h - g 0 - h * φ_x (t₁, xj) ei| ≤ C_φ * h ^ 2 := by
          have h0 := abs_sub_deriv_mul_le_of_lip hC_φ0 (fun s ↦ (hg_has s).differentiableAt)
            hg_lip 0 hh.le
          simpa [g, (hg_has 0).deriv] using h0
        have hts : |φ_x (t₁, xj) ei - φ_x (t₀, xj) ei| ≤ C_φ * τ := by
          have h1 := hφ_x_lip (t₁, xj) (t₀, xj) ei
          have hnorm : ‖(t₁, xj) - (t₀, xj)‖ = τ := by
            have hsub : t₁ - t₀ = τ := by dsimp only [t₁, t₀]; push_cast; ring
            simp [Prod.norm_def, hsub, Real.norm_eq_abs, abs_of_pos hτ, hτ.le]
          rw [hnorm, hei_norm, mul_one] at h1
          exact h1
        have hcomb : |(φ (t₁, gridPt h (j + Pi.single i 1)) - φ (t₁, xj)) -
            h * φ_x (t₀, xj) ei| ≤ C_φ * (1 + lfLam d M) * h ^ 2 := by
          have heq : (φ (t₁, gridPt h (j + Pi.single i 1)) - φ (t₁, xj)) - h * φ_x (t₀, xj) ei =
              (g h - g 0 - h * φ_x (t₁, xj) ei) + h * (φ_x (t₁, xj) ei - φ_x (t₀, xj) ei) := by
            dsimp only [g, xj, ei]; rw [hgridPt_shift j i, zero_smul, add_zero]; ring
          rw [heq]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hh]
          have hmul := mul_le_mul_of_nonneg_left hts hh.le
          have hrew : C_φ * h ^ 2 + h * (C_φ * τ) = C_φ * (1 + lfLam d M) * h ^ 2 := by
            dsimp only [τ]; ring
          linarith
        have hF_abs : |(kruzkovVectorFlux F k (U n j)) i| ≤ M_F :=
          (show |(kruzkovVectorFlux F k (U n j)) i| ≤ ‖kruzkovVectorFlux F k (U n j)‖ by
            simpa only [Real.norm_eq_abs] using
              PiLp.norm_apply_le (kruzkovVectorFlux F k (U n j)) i).trans
                (hflux_bdd _ (hU_b n j))
        rw [abs_mul]
        calc
          |(φ (t₁, gridPt h (j + Pi.single i 1)) - φ (t₁, xj)) - h * φ_x (t₀, xj) ei| *
              |(kruzkovVectorFlux F k (U n j)) i|
              ≤ (C_φ * (1 + lfLam d M) * h ^ 2) * M_F :=
            mul_le_mul hcomb hF_abs (abs_nonneg _) (by positivity)
          _ = h * (C_φ * (1 + lfLam d M) * M_F * h) := by ring
      have hflux_diff_err : ∀ n j (i : Fin d),
          |(φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
              φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
            (lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)) -
              (kruzkovVectorFlux F k (U n j)) i)| ≤
          (C_φ * h) * (3 * M * |U n (j + Pi.single i 1) - U n j|) := fun n j i ↦ by
        rw [abs_mul]
        have hφ_d : |φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
            φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)| ≤ C_φ * h := by
          have h1 := hφ_lip (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1))
            (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)
          have hnorm : ‖((((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) :
              ℝ × EuclideanSpace ℝ (Fin d)) - (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)‖ = h := by
            rw [hgridPt_shift j i]
            simp [Prod.norm_def, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hh,
              hh.le]
          rw [hnorm] at h1
          exact h1
        have hQ_d := abs_lfEntFlux_sub_kruzkovVectorFlux hF (hU_b n j)
          (hU_b n (j + Pi.single i 1)) k i
        exact mul_le_mul hφ_d hQ_d (abs_nonneg _) (by positivity)
      have hdisc_riem : |I_disc - I_riem| ≤
          (V_box * (C_φ * (B + |k|) * lfLam d M) +
            (t_max + 3 * lfLam d M) * (d : ℝ) * (3 * M * C_φ) * ((2 * R + 8) ^ d * (L : ℝ)) +
            V_box * (d : ℝ) * (C_φ * (1 + lfLam d M) * M_F)) * h := by
        -- Split I_disc - I_riem into TimeDiff + FluxDiff + SpaceDerivDiff
        let T_err : ℝ := h ^ d * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
          ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j) -
            τ * φ_t ((n : ℝ) * τ, gridPt h j)) * |U n j - k|)
        let Q_err : ℝ := h ^ d * lfLam d M * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
          ∑ i : Fin d, (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
            φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
            (lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)) -
              (kruzkovVectorFlux F k (U n j)) i)
        let S_err : ℝ := h ^ d * lfLam d M * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
          ∑ i : Fin d, ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
              φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) -
            h * φ_x ((n : ℝ) * τ, gridPt h j) (EuclideanSpace.single i 1)) *
            (kruzkovVectorFlux F k (U n j)) i
        have hdecomp : I_disc - I_riem = T_err + (Q_err + S_err) := by
          have hriem_eq : I_riem = h ^ d * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
              (τ * φ_t ((n : ℝ) * τ, gridPt h j) * |U n j - k| +
                lfLam d M * ∑ i : Fin d,
                  (h * φ_x ((n : ℝ) * τ, gridPt h j) (EuclideanSpace.single i 1)) *
                    (kruzkovVectorFlux F k (U n j)) i) := by
            dsimp only [I_riem, entVal]
            rw [mul_comm τ (h ^ d), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hφ_x_expand, mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [τ]; ring
          rw [hriem_eq]
          dsimp only [I_disc, T_err, Q_err, S_err]
          rw [← mul_sub, ← Finset.sum_sub_distrib, mul_assoc (h ^ d) (lfLam d M),
            mul_assoc (h ^ d) (lfLam d M), ← mul_add (h ^ d), ← mul_add (h ^ d)]
          congr 1
          rw [← mul_add (lfLam d M), ← Finset.sum_add_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have htime_id :
              (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j)) *
                  |U n j - k| -
                τ * φ_t ((n : ℝ) * τ, gridPt h j) * |U n j - k| =
              (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) - φ ((n : ℝ) * τ, gridPt h j) -
                τ * φ_t ((n : ℝ) * τ, gridPt h j)) * |U n j - k| := by ring
          have hsub_i :
              (∑ i : Fin d, lfLam d M *
                ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
                    φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
                  lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)))) -
              (∑ i : Fin d, lfLam d M *
                (h * φ_x ((n : ℝ) * τ, gridPt h j) (EuclideanSpace.single i 1) *
                  (kruzkovVectorFlux F k (U n j)) i)) =
              ∑ i : Fin d, lfLam d M *
                ((φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
                    φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
                  (lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)) -
                    (kruzkovVectorFlux F k (U n j)) i) +
                (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
                    φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j) -
                  h * φ_x ((n : ℝ) * τ, gridPt h j) (EuclideanSpace.single i 1)) *
                  (kruzkovVectorFlux F k (U n j)) i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          linarith [htime_id, hsub_i]
        have hT_le : |T_err| ≤ V_box * (C_φ * (B + |k|) * lfLam d M) * h := by
          dsimp only [T_err]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hh.le d)]
          refine (mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                htime_err n j))) (pow_nonneg hh.le d)).trans ?_
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hrew : h ^ d * ((N_T : ℝ) * (((gridBox (d := d) K).card : ℝ) *
              (τ * (C_φ * (B + |k|) * lfLam d M * h)))) =
              ((N_T : ℝ) * ((gridBox (d := d) K).card : ℝ) * (τ * h ^ d)) *
              ((C_φ * (B + |k|) * lfLam d M) * h) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right hbox_vol (by positivity)).trans_eq (by ring)
        have hQ_le : |Q_err| ≤ (t_max + 3 * lfLam d M) * (d : ℝ) * (3 * M * C_φ) *
            ((2 * R + 8) ^ d * (L : ℝ)) * h := by
          dsimp only [Q_err]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have h1 : |∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K, ∑ i : Fin d,
              (φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h (j + Pi.single i 1)) -
                φ (((n + 1 : ℕ) : ℝ) * τ, gridPt h j)) *
              (lfEntFlux F M k i (U n j) (U n (j + Pi.single i 1)) -
                (kruzkovVectorFlux F k (U n j)) i)| ≤
            ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K, ∑ i : Fin d,
              (C_φ * h) * (3 * M * |U n (j + Pi.single i 1) - U n j|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                  hflux_diff_err n j i)))
          refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
          have h2 : h ^ d * lfLam d M * ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K, ∑ i : Fin d,
                (C_φ * h) * (3 * M * |U n (j + Pi.single i 1) - U n j|) =
              ∑ n ∈ Finset.range N_T, τ * (3 * M * C_φ) * ∑ i : Fin d,
                (h ^ d * ∑ j ∈ gridBox K, |U n (j + Pi.single i 1) - U n j|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [τ]; ring
          rw [h2]
          have hvar : ∀ n (i : Fin d),
              h ^ d * ∑ j ∈ gridBox K, |U n (j + Pi.single i 1) - U n j| ≤
                ((2 * R + 8) ^ d * (L : ℝ)) * h := fun n i ↦ by
            let K_big := max K ((⌈R / h⌉₊ + 1) + n + 2)
            have hsub : ∑ j ∈ gridBox K, |U n (j + Pi.single i 1) - U n j| ≤
                ∑ j ∈ gridBox K_big, |U n (j + Pi.single i 1) - U n j| :=
              Finset.sum_le_sum_of_subset_of_nonneg (gridBox_mono (le_max_left _ _))
                fun _ _ _ ↦ abs_nonneg _
            exact (mul_le_mul_of_nonneg_left hsub (pow_nonneg hh.le d)).trans
              (lfApprox_discrete_var_le hd hF hB hLip hR hsupp hu₀_b hh hh1 n i (le_max_right _ _))
          have h3 : ∑ n ∈ Finset.range N_T, τ * (3 * M * C_φ) * ∑ i : Fin d,
                (h ^ d * ∑ j ∈ gridBox K, |U n (j + Pi.single i 1) - U n j|) ≤
              ∑ _n ∈ Finset.range N_T, τ * (3 * M * C_φ) *
                ((d : ℝ) * (((2 * R + 8) ^ d * (L : ℝ)) * h)) := by
            refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (Finset.sum_le_sum fun i _ ↦ hvar n i).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          refine h3.trans ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hrew : (N_T : ℝ) * (τ * (3 * M * C_φ) *
              ((d : ℝ) * (((2 * R + 8) ^ d * (L : ℝ)) * h))) =
              ((N_T : ℝ) * τ) *
              ((d : ℝ) * (3 * M * C_φ) * ((2 * R + 8) ^ d * (L : ℝ)) * h) := by ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right hNT_le (by positivity)).trans_eq (by ring)
        have hS_le : |S_err| ≤ V_box * (d : ℝ) * (C_φ * (1 + lfLam d M) * M_F) * h := by
          dsimp only [S_err]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine (mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                  hspace_deriv_err n j i)))) (by positivity)).trans ?_
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have hrew : h ^ d * lfLam d M * ((N_T : ℝ) * (((gridBox (d := d) K).card : ℝ) *
              ((d : ℝ) * (h * (C_φ * (1 + lfLam d M) * M_F * h))))) =
              ((N_T : ℝ) * ((gridBox (d := d) K).card : ℝ) * (τ * h ^ d)) *
              ((d : ℝ) * (C_φ * (1 + lfLam d M) * M_F) * h) := by dsimp only [τ]; ring
          rw [hrew]
          exact (mul_le_mul_of_nonneg_right hbox_vol (by positivity)).trans_eq (by ring)
        rw [hdecomp]
        exact (abs_add_le _ _).trans (by linarith [abs_add_le Q_err S_err])
      -- 3. Bound |I_riem - I_cont(w)|
      have hw_int : Integrable (entInt w) volume :=
        entropyIntegrand_integrable hF hB (lfApprox_measurable F M u₀ h)
          (fun t _ x ↦ lfApprox_abs_le hd hF hB hu₀_b h t x) k hφ
      have hcell_decomp : ∫ p in D, entInt w p = ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
          ∫ p in Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ gridCell h j, entInt w p := by
        refine setIntegral_Ioi_eq_sum_cells hh hτ hw_int fun p hp ↦ ?_
        have hmem : p ∈ tsupport φ := by
          by_contra hnot
          apply hp
          simp [entInt, φ_t, φ_x, deriv_fst_eq_fderiv hφ_1 p, fderiv_snd_eq_fderiv hφ_1 p,
            fderiv_eq_zero_of_notMem_tsupport hnot]
        obtain ⟨hp1, hp2⟩ := hsupp_box p hmem
        exact ⟨⟨ht_min_pos.trans_le hp1.1, hp1.2.trans_lt hNT_gt⟩,
          gridBox_mono (by omega : N_x ≤ K) (gridIndex_mem_gridBox_of_closedBall hh hp2)⟩
      have hriem_cont : |I_riem - ∫ p in D, entInt w p| ≤
          V_box * (((B + |k|) + M_F) * C_φ * diam) * h := by
        rw [hcell_decomp]
        have hriem_sum : I_riem = ∑ n ∈ Finset.range N_T, ∑ j ∈ gridBox K,
            τ * h ^ d * entVal n j := by
          dsimp only [I_riem]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum]
        rw [hriem_sum, ← Finset.sum_sub_distrib]
        have hcell_err : ∀ n j,
            |τ * h ^ d * entVal n j -
              ∫ p in Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ gridCell h j, entInt w p| ≤
            τ * h ^ d * ((((B + |k|) + M_F) * C_φ * diam) * h) := fun n j ↦ by
          let cell := Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ gridCell h j
          have hcell_meas : MeasurableSet cell :=
            measurableSet_Ico.prod (measurableSet_gridCell h j)
          have hcell_vol : (volume cell).toReal = τ * h ^ d := by
            dsimp only [cell]
            rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ico,
              ENNReal.toReal_ofReal (by push_cast; linarith), volume_gridCell_toReal hh j]
            push_cast; ring
          have hcell_lt : volume cell < (∞ : ℝ≥0∞) := by
            dsimp only [cell]
            rw [Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top (by simp) (volume_gridCell_lt_top h j)
          have hconst : τ * h ^ d * entVal n j = ∫ _ in cell, entVal n j := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, hcell_vol]
          rw [hconst, ← integral_sub (integrableOn_const hcell_lt.ne) hw_int.integrableOn]
          have hpt : ∀ᵐ p ∂volume.restrict cell,
              |entVal n j - entInt w p| ≤ (((B + |k|) + M_F) * C_φ * diam) * h := by
            filter_upwards [ae_restrict_mem hcell_meas] with p hp
            have hfl : ⌊p.1 / τ⌋₊ = n := (Nat.floor_eq_iff (div_nonneg
              (le_trans (by positivity) hp.1.1) hτ.le)).mpr
              ⟨(le_div_iff₀ hτ).mpr hp.1.1,
                (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add] using hp.1.2)⟩
            have hgi : gridIndex h p.2 = j := (mem_gridCell_iff hh j p.2).mp hp.2
            have hw_eq : w p.1 p.2 = U n j := by
              change (lfStep F M)^[⌊p.1 / τ⌋₊] (fun j ↦ u₀ (gridPt h j)) (gridIndex h p.2) = U n j
              rw [hfl, hgi]
            have hdist : ‖((n : ℝ) * τ, gridPt h j) - p‖ ≤ diam * h := by
              rw [Prod.norm_def]
              have h1 : ‖(n : ℝ) * τ - p.1‖ ≤ diam * h := by
                rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
                have hle : p.1 - (n : ℝ) * τ ≤ τ := by
                  have := hp.1.2; push_cast at this; linarith
                exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
              have h2 : ‖gridPt h j - p.2‖ ≤ diam * h := by
                rw [norm_sub_rev, ← hgi]
                exact (norm_sub_gridPt_le hh p.2).trans
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
              exact max_le h1 h2
            have hdiff_eq : entVal n j - entInt w p =
                |U n j - k| * (φ_t ((n : ℝ) * τ, gridPt h j) - φ_t p) +
                  (φ_x ((n : ℝ) * τ, gridPt h j) (kruzkovVectorFlux F k (U n j)) -
                    φ_x p (kruzkovVectorFlux F k (U n j))) := by
              dsimp only [entVal, entInt]; rw [hw_eq]; ring
            rw [hdiff_eq]
            have hU_abs : |U n j - k| ≤ B + |k| :=
              (abs_sub _ _).trans (by linarith [abs_le.mpr (hU_b n j)])
            have ht1 : |U n j - k| * |φ_t ((n : ℝ) * τ, gridPt h j) - φ_t p| ≤
                (B + |k|) * (C_φ * (diam * h)) :=
              mul_le_mul hU_abs ((hφ_t_lip _ _).trans (mul_le_mul_of_nonneg_left hdist hC_φ0))
                (abs_nonneg _) (by positivity)
            have hx1 : |φ_x ((n : ℝ) * τ, gridPt h j) (kruzkovVectorFlux F k (U n j)) -
                  φ_x p (kruzkovVectorFlux F k (U n j))| ≤ M_F * (C_φ * (diam * h)) := by
              refine (hφ_x_lip _ _ _).trans ?_
              have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hdist hC_φ0)
                (hflux_bdd _ (hU_b n j)) (norm_nonneg _) (by positivity)
              linarith
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_abs]; linarith)
          calc
            |∫ p in cell, (entVal n j - entInt w p)|
                ≤ ∫ p in cell, |entVal n j - entInt w p| := abs_integral_le_integral_abs
            _ ≤ ∫ _ in cell, (((B + |k|) + M_F) * C_φ * diam) * h :=
              setIntegral_mono_ae_restrict
                (((integrableOn_const hcell_lt.ne).sub hw_int.integrableOn).abs)
                (integrableOn_const hcell_lt.ne) hpt
            _ = τ * h ^ d * ((((B + |k|) + M_F) * C_φ * diam) * h) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, hcell_vol]
        have hstep1 : |∑ n ∈ Finset.range N_T, ((∑ j ∈ gridBox K, τ * h ^ d * entVal n j) -
            ∑ j ∈ gridBox K, ∫ p in Set.Ico ((n : ℝ) * τ) (((n + 1 : ℕ) : ℝ) * τ) ×ˢ
              gridCell h j, entInt w p)| ≤
            ∑ _n ∈ Finset.range N_T, ∑ _j ∈ gridBox (d := d) K,
              τ * h ^ d * ((((B + |k|) + M_F) * C_φ * diam) * h) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hcell_err n j)
        refine hstep1.trans ?_
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hrew : (N_T : ℝ) * (((gridBox (d := d) K).card : ℝ) *
            (τ * h ^ d * ((((B + |k|) + M_F) * C_φ * diam) * h))) =
            ((N_T : ℝ) * ((gridBox (d := d) K).card : ℝ) * (τ * h ^ d)) *
            ((((B + |k|) + M_F) * C_φ * diam) * h) := by ring
        rw [hrew]
        exact (mul_le_mul_of_nonneg_right hbox_vol (by positivity)).trans_eq (by ring)
      have hcomb : I_disc - ∫ p in D, entInt w p =
          (I_disc - I_riem) + (I_riem - ∫ p in D, entInt w p) := by ring
      have htot : |I_disc - ∫ p in D, entInt w p| ≤ C_err * h := by
        rw [hcomb]
        refine (abs_add_le _ _).trans ?_
        dsimp only [C_err]
        linarith
      have hle_abs := le_abs_self (I_disc - ∫ p in D, entInt w p)
      linarith
    -- Pass to the limit m → ∞
    have hlim : Filter.Tendsto
        (fun m ↦ (∫ p in D, entInt (lfApprox F M u₀ (hseq m)) p) + C_err * hseq m)
        Filter.atTop (nhds (∫ p in D, entInt u p)) := by
      simpa only [mul_zero, add_zero] using hcont_tendsto.add (hh_lim.const_mul C_err)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hstep_m)
  · -- Empty tsupport: φ = 0 everywhere
    have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport fun hm ↦ hemp ⟨p, hm⟩
    have hzero : ∀ p, entInt u p = 0 := fun p ↦ by
      have ht0 : φ_t p = 0 := by
        have : (fun s ↦ φ (s, p.2)) = fun _ ↦ 0 := funext fun s ↦ hφ0 (s, p.2)
        simp [φ_t, this]
      have hx0 : φ_x p = 0 := by
        have : (fun y ↦ φ (p.1, y)) = fun _ ↦ 0 := funext fun y ↦ hφ0 (p.1, y)
        simp [φ_x, this]
      simp [entInt, ht0, hx0]
    change 0 ≤ ∫ p in D, entInt u p
    simp_rw [hzero]
    simp

end DiscreteToContinuousEntropy

end MeasureTheory
