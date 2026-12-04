/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bochner Differentiability of Hilbert-Valued AC Curves and Global Carathéodory Rays

This module establishes two general infinite-dimensional vector-valued real-analysis and ordinary
differential equation results without finite-dimensionality or separability assumptions, together
with infinite-dimensional examples and sharpness counterexamples:

1. **Bochner differentiability and fundamental theorem of calculus for Hilbert-valued AC curves**:
   for an arbitrary real Hilbert space `H` (not assumed separable or finite-dimensional), every
   curve `f : ℝ → H` satisfying `AbsolutelyContinuousOnInterval f a b` has Bochner-integrable
   derivative `deriv f` satisfying `∫ t in a..b, deriv f t = f b - f a`, and locally AC curves on
   `[t₀, ∞)` are differentiable almost everywhere on `[t₀, ∞)`.
2. **Global Carathéodory ordinary differential equations on `[t₀, ∞)`**: on any real Banach space
   `E`, we define `ODE.IsGlobalCaratheodorySolIci` and prove ray congruence invariance, equivalence
   with the forward Volterra integral equation, and global existence and uniqueness on `[t₀, ∞)`
   under locally integrable spatial Lipschitz bounds across `[t₀, b]` (`b ≥ t₀`).
3. **Concrete examples and counterexamples**: an infinite-support curve in `ℓ²(ℕ, ℝ)`, failure of
   the fundamental theorem of calculus for `TauCeti.cantorFunction`, a time-discontinuous global
   Carathéodory ray in `ℓ²(ℕ, ℝ)`, and blow-up non-existence for `x' = x ^ 2` on `[0, ∞)`.

## Main declarations

* `AbsolutelyContinuousOnInterval.exists_integrableOn_and_ae_hasDerivAt_hilbert`,
  `AbsolutelyContinuousOnInterval.ae_differentiableAt_hilbert`,
  `AbsolutelyContinuousOnInterval.integrableOn_deriv_hilbert`,
  `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_hilbert`,
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_hilbert`,
  `ODE.ae_differentiableAt_of_locallyAC_hilbert`: Bochner differentiability and FTC in Hilbert
  spaces.
* `ODE.IsGlobalCaratheodorySolIci`, `ODE.isGlobalCaratheodorySolIci_def`,
  `ODE.isGlobalCaratheodorySolIci_iff`, `ODE.IsGlobalCaratheodorySolIci.congr`,
  `ODE.IsGlobalCaratheodorySolIci.eq_add_intervalIntegral`,
  `ODE.eqOn_of_isGlobalCaratheodorySolIci`, `ODE.exists_isGlobalCaratheodorySolIci`,
  `ODE.exists_and_eqOn_isGlobalCaratheodorySolIci`: global Carathéodory rays on `[t₀, ∞)`.
* `ODE.geomHalfLp`, `ODE.sqSmulGeomHalfLp`, `ODE.integral_deriv_sqSmulGeomHalfLp_eq`,
  `ODE.cantorFunction_integral_deriv_ne_sub`, `ODE.indicatorSmulField`,
  `ODE.exists_and_eqOn_isGlobalCaratheodorySolIci_indicatorSmulField_lp`,
  `ODE.not_continuousOn_indicatorSmulField_geomHalfLp`,
  `ODE.not_exists_isGlobalCaratheodorySolIci_sq`: examples and sharpness counterexamples.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

/-! ### Bochner differentiability and FTC for Hilbert-valued AC curves -/

section HilbertACHelpers

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_)
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))
  have hzi' : dist z (v i) < 1 / 2 := Metric.mem_ball.mp hzi
  have hzj' : dist z (v j) < 1 / 2 := Metric.mem_ball.mp hzj
  have hd : dist (v i) (v j) < 1 := by linarith [dist_triangle_left (v i) (v j) z]
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  nlinarith [dist_eq_norm (v i) (v j), dist_nonneg (x := v i) (y := v j)]

private lemma tendsto_div_sub_of_hasDerivAt_straddle {φ : ℝ → ℝ} {t L : ℝ} {u v : ℕ → ℝ}
    (hd : HasDerivAt φ L t) (hu : ∀ m, u m ≤ t) (hv : ∀ m, t ≤ v m)
    (hpos : ∀ m, 0 < v m - u m) (hlen : Tendsto (fun m ↦ v m - u m) atTop (𝓝 0)) :
    Tendsto (fun m ↦ (v m - u m)⁻¹ * (φ (v m) - φ (u m))) atTop (𝓝 L) := by
  let q : ℝ → ℝ := fun s ↦ ‖s - t‖⁻¹ * ‖φ s - φ t - (s - t) • L‖
  have hq : Tendsto q (𝓝 t) (𝓝 0) := hasDerivAt_iff_tendsto.mp hd
  have hq_nn : ∀ s, 0 ≤ q s := fun _ ↦ by positivity
  have hrem : ∀ s, ‖φ s - φ t - (s - t) * L‖ = ‖s - t‖ * q s := fun s ↦ by
    by_cases hs : s = t
    · subst hs; simp [q]
    · simp only [q, smul_eq_mul,
        mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs))]
  have hu_lim : Tendsto u atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hu m])]; linarith [hv m]) hlen
  have hv_lim : Tendsto v atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv m])]; linarith [hu m]) hlen
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using (hq.comp hv_lim).add (hq.comp hu_lim))
  have hhm := hpos m
  have hdiff : (v m - u m)⁻¹ * (φ (v m) - φ (u m)) - L =
      (v m - u m)⁻¹ * ((φ (v m) - φ t - (v m - t) * L) - (φ (u m) - φ t - (u m - t) * L)) := by
    field_simp [hhm.ne']; ring
  rw [hdiff, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hhm.le)]
  have htri : ‖(φ (v m) - φ t - (v m - t) * L) - (φ (u m) - φ t - (u m - t) * L)‖ ≤
      (v m - u m) * (q (v m) + q (u m)) := by
    calc ‖(φ (v m) - φ t - (v m - t) * L) - (φ (u m) - φ t - (u m - t) * L)‖
      _ ≤ ‖φ (v m) - φ t - (v m - t) * L‖ + ‖φ (u m) - φ t - (u m - t) * L‖ := norm_sub_le _ _
      _ = ‖v m - t‖ * q (v m) + ‖u m - t‖ * q (u m) := by rw [hrem, hrem]
      _ ≤ (v m - u m) * q (v m) + (v m - u m) * q (u m) := by
          gcongr
          · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hv m])]; linarith [hu m]
          · rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hu m])]; linarith [hv m]
      _ = (v m - u m) * (q (v m) + q (u m)) := by ring
  exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hhm.le)).trans_eq
    (inv_mul_cancel_left₀ hhm.ne' _)

private noncomputable def dyadicStep (a b : ℝ) (m : ℕ) : ℝ := (b - a) / (2 : ℝ) ^ m

private noncomputable def dyadicGrid (a b : ℝ) (m k : ℕ) : ℝ := a + (k : ℝ) * dyadicStep a b m

private noncomputable def dyadicDiffQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ : ℝ → E) (a b : ℝ) (m : ℕ) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (2 ^ m),
    (Ico (dyadicGrid a b m k) (dyadicGrid a b m (k + 1))).indicator
      (fun _ ↦ (dyadicStep a b m)⁻¹ • (f₀ (dyadicGrid a b m (k + 1)) - f₀ (dyadicGrid a b m k))) t

private lemma stronglyMeasurable_dyadicDiffQuot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f₀ : ℝ → E) (a b : ℝ) (m : ℕ) :
    StronglyMeasurable (dyadicDiffQuot f₀ a b m) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ ↦
    stronglyMeasurable_const.indicator measurableSet_Ico

private lemma dyadicGrid_disjoint (a b : ℝ) (hab : a < b) (m : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Ico (dyadicGrid a b m i) (dyadicGrid a b m (i + 1)))
      (Ico (dyadicGrid a b m j) (dyadicGrid a b m (j + 1))) := by
  have hδ : 0 < dyadicStep a b m := div_pos (sub_pos.mpr hab) (by positivity)
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
  have hcast : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hle : dyadicGrid a b m (i + 1) ≤ dyadicGrid a b m j := by
    dsimp only [dyadicGrid]; linarith [mul_le_mul_of_nonneg_right hcast hδ.le]
  linarith [hti.2, htj.1]

private lemma sum_indicator_dyadicGrid_eq {M : Type*} [AddCommMonoid M] {a b : ℝ} (hab : a < b)
    (m : ℕ) (val : ℕ → M) {k₀ : ℕ} (hk₀ : k₀ ∈ Finset.range (2 ^ m)) {t : ℝ}
    (ht : t ∈ Ico (dyadicGrid a b m k₀) (dyadicGrid a b m (k₀ + 1))) :
    (∑ k ∈ Finset.range (2 ^ m),
      (Ico (dyadicGrid a b m k) (dyadicGrid a b m (k + 1))).indicator (fun _ ↦ val k) t) =
      val k₀ := by
  rw [Finset.sum_eq_single k₀
    (fun k _ hk ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (dyadicGrid_disjoint a b hab m hk.symm) ht) _)
    (fun hn ↦ absurd hk₀ hn), Set.indicator_of_mem ht]

private lemma lintegral_enorm_dyadicDiffQuot_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f₀ : ℝ → E) {a b : ℝ} (hab : a < b) (m : ℕ) :
    ∫⁻ t in Icc a b, ‖dyadicDiffQuot f₀ a b m t‖ₑ ≤ eVariationOn f₀ (Icc a b) := by
  have hδ : 0 < dyadicStep a b m := div_pos (sub_pos.mpr hab) (by positivity)
  let c (k : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (dyadicStep a b m)⁻¹ *
      edist (f₀ (dyadicGrid a b m (k + 1))) (f₀ (dyadicGrid a b m k))
  let S (k : ℕ) : Set ℝ := Ico (dyadicGrid a b m k) (dyadicGrid a b m (k + 1))
  have hpt (t : ℝ) : ‖dyadicDiffQuot f₀ a b m t‖ₑ =
      ∑ k ∈ Finset.range (2 ^ m), (S k).indicator (fun _ ↦ c k) t := by
    by_cases hex : ∃ k ∈ Finset.range (2 ^ m), t ∈ S k
    · obtain ⟨k₀, hk₀_mem, htk₀⟩ := hex
      rw [show dyadicDiffQuot f₀ a b m t =
          (dyadicStep a b m)⁻¹ • (f₀ (dyadicGrid a b m (k₀ + 1)) - f₀ (dyadicGrid a b m k₀)) from
          sum_indicator_dyadicGrid_eq hab m _ hk₀_mem htk₀,
        sum_indicator_dyadicGrid_eq hab m c hk₀_mem htk₀,
        eNorm_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hδ.le), ← eDist_eq_eNorm_sub]
    · push Not at hex
      rw [show dyadicDiffQuot f₀ a b m t = 0 from
          Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _,
        Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _, eNorm_zero]
  have hmono : MonotoneOn (dyadicGrid a b m) (Iic (2 ^ m)) := fun i _ j _ hij ↦ by
    dsimp only [dyadicGrid]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hδ.le) a
  have hmem : ∀ i ≤ 2 ^ m, dyadicGrid a b m i ∈ Icc a b := fun i hi ↦ by
    have hcast : (i : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hi
    have hmul : (i : ℝ) * dyadicStep a b m ≤ b - a :=
      (mul_le_mul_of_nonneg_right hcast hδ.le).trans_eq (mul_div_cancel₀ _ (by positivity))
    exact ⟨by dsimp only [dyadicGrid]; linarith [mul_nonneg (Nat.cast_nonneg i) hδ.le],
      by dsimp only [dyadicGrid]; linarith⟩
  calc ∫⁻ t in Icc a b, ‖dyadicDiffQuot f₀ a b m t‖ₑ
    _ ≤ ∫⁻ t, ‖dyadicDiffQuot f₀ a b m t‖ₑ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ t, ∑ k ∈ Finset.range (2 ^ m), (S k).indicator (fun _ ↦ c k) t := by simp_rw [hpt]
    _ = ∑ k ∈ Finset.range (2 ^ m), ∫⁻ t, (S k).indicator (fun _ ↦ c k) t :=
        lintegral_finsetSum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
    _ = ∑ k ∈ Finset.range (2 ^ m),
          edist (f₀ (dyadicGrid a b m (k + 1))) (f₀ (dyadicGrid a b m k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
          show dyadicGrid a b m (k + 1) - dyadicGrid a b m k = dyadicStep a b m by
            dsimp only [dyadicGrid]; push_cast; ring]
        dsimp only [c]
        rw [mul_right_comm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le),
          inv_mul_cancel₀ hδ.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ eVariationOn f₀ (Icc a b) := eVariationOn.sum_le_of_monotoneOn_Iic hmono hmem

private lemma tendsto_inner_dyadicDiffQuot {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] {f₀ : ℝ → H₀} {a b t L : ℝ} (v : H₀) (hab : a < b)
    (ht : t ∈ Ioo a b) (hd : HasDerivAt (fun s ↦ ⟪v, f₀ s⟫) L t) :
    Tendsto (fun m ↦ ⟪v, dyadicDiffQuot f₀ a b m t⟫) atTop (𝓝 L) := by
  let idx (m : ℕ) : ℕ := ⌊(t - a) / dyadicStep a b m⌋₊
  let u (m : ℕ) : ℝ := dyadicGrid a b m (idx m)
  let w (m : ℕ) : ℝ := dyadicGrid a b m (idx m + 1)
  have hδ (m : ℕ) : 0 < dyadicStep a b m := div_pos (sub_pos.mpr hab) (by positivity)
  have hmem (m : ℕ) : idx m ∈ Finset.range (2 ^ m) ∧ t ∈ Ico (u m) (w m) := by
    have hq_nn : 0 ≤ (t - a) / dyadicStep a b m := div_nonneg (sub_nonneg.mpr ht.1.le) (hδ m).le
    have hq_lt : (t - a) / dyadicStep a b m < ((2 ^ m : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (hδ m), Nat.cast_pow, Nat.cast_ofNat]
      dsimp only [dyadicStep]; rw [mul_div_cancel₀ _ (by positivity)]; linarith [ht.2]
    refine ⟨Finset.mem_range.mpr ((Nat.floor_lt hq_nn).mpr hq_lt), ?_, ?_⟩
    · dsimp only [u, dyadicGrid]; linarith [(le_div_iff₀ (hδ m)).mp (Nat.floor_le hq_nn)]
    · dsimp only [w, dyadicGrid]
      have := (div_lt_iff₀ (hδ m)).mp (Nat.lt_floor_add_one ((t - a) / dyadicStep a b m))
      push_cast; linarith
  have hlen (m : ℕ) : w m - u m = dyadicStep a b m := by
    dsimp only [w, u, dyadicGrid]; push_cast; ring
  have hval (m : ℕ) : ⟪v, dyadicDiffQuot f₀ a b m t⟫ =
      (w m - u m)⁻¹ * (⟪v, f₀ (w m)⟫ - ⟪v, f₀ (u m)⟫) := by
    obtain ⟨hk_mem, ht_mem⟩ := hmem m
    rw [show dyadicDiffQuot f₀ a b m t = (dyadicStep a b m)⁻¹ • (f₀ (w m) - f₀ (u m)) from
        sum_indicator_dyadicGrid_eq hab m _ hk_mem ht_mem,
      inner_smul_right, inner_sub_right, hlen]
  simp_rw [hval]
  refine tendsto_div_sub_of_hasDerivAt_straddle hd (fun m ↦ (hmem m).2.1)
    (fun m ↦ (hmem m).2.2.le) (fun m ↦ by rw [hlen]; exact hδ m) ?_
  simp_rw [hlen, dyadicStep]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

private theorem exists_integrableOn_and_eq_add_integral_of_separable
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [TopologicalSpace.SeparableSpace H₀] {f₀ : ℝ → H₀} {a b : ℝ} (hab : a < b)
    (hf₀ : AbsolutelyContinuousOnInterval f₀ a b) (hf₀_a : f₀ a = 0) :
    ∃ g₀ : ℝ → H₀, IntegrableOn g₀ (Icc a b) ∧ ∀ t ∈ Icc a b, f₀ t = ∫ s in a..t, g₀ s := by
  classical
  obtain ⟨w, b_hb, -⟩ := exists_hilbertBasis ℝ H₀
  have : Countable w := countable_of_orthonormal b_hb.orthonormal
  let f_coord (i : w) (t : ℝ) : ℝ := ⟪b_hb i, f₀ t⟫
  have hf_coord (i : w) : AbsolutelyContinuousOnInterval (f_coord i) a b :=
    (innerSL ℝ (b_hb i)).lipschitzWith.comp_absolutelyContinuousOnInterval hf₀
  let g_coord (i : w) : ℝ → ℝ := deriv (f_coord i)
  have hg_coord_int (i : w) : IntegrableOn (g_coord i) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp (hf_coord i).intervalIntegrable_deriv
  have hftc_coord (i : w) {t : ℝ} (ht : t ∈ Icc a b) :
      ∫ s in a..t, g_coord i s = f_coord i t := by
    have hac_t : AbsolutelyContinuousOnInterval (f_coord i) a t :=
      (hf_coord i).mono
        (by rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2)
    have hfa : f_coord i a = 0 := by simp [f_coord, hf₀_a]
    linarith [hac_t.integral_deriv_eq_sub]
  let D (m : ℕ) : ℝ → H₀ := dyadicDiffQuot f₀ a b m
  let L_lim (t : ℝ) : ℝ≥0∞ := liminf (fun m ↦ ‖D m t‖ₑ) atTop
  have hD_meas (m : ℕ) : Measurable fun t ↦ ‖D m t‖ₑ :=
    (stronglyMeasurable_dyadicDiffQuot f₀ a b m).eNorm
  have hV_lt : eVariationOn f₀ (Icc a b) < ⊤ := by
    have hbv := hf₀.boundedVariationOn; rw [uIcc_of_le hab.le] at hbv; exact hbv.lt_top
  have hL_lint : ∫⁻ t in Icc a b, L_lim t ≤ eVariationOn f₀ (Icc a b) :=
    (lintegral_liminf_le fun m ↦ hD_meas m).trans <|
      liminf_le_of_frequently_le' <| Eventually.frequently <|
        Eventually.of_forall fun m ↦ lintegral_enorm_dyadicDiffQuot_le f₀ hab m
  have hL_ae_fin : ∀ᵐ t ∂volume.restrict (Icc a b), L_lim t < ⊤ :=
    ae_lt_top (.liminf hD_meas) (hL_lint.trans_lt hV_lt).ne
  have hae_coord : ∀ᵐ t ∂volume.restrict (Icc a b),
      t ∈ Ioo a b ∧ ∀ i : w, HasDerivAt (f_coord i) (g_coord i t) t := by
    have h_all : ∀ᵐ t, ∀ i : w, t ∈ uIcc a b → DifferentiableAt ℝ (f_coord i) t :=
      ae_all_iff.mpr fun i ↦ (hf_coord i).ae_differentiableAt
    have hne_a : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h_all, hne_a, hne_b] with t hall hta htb ht
    exact ⟨⟨ht.1.lt_of_ne' hta, ht.2.lt_of_ne htb⟩,
      fun i ↦ (hall i (uIcc_of_le hab.le ▸ ht)).hasDerivAt⟩
  let g₀ (t : ℝ) : H₀ :=
    if h : Memℓp (fun i : w ↦ g_coord i t) 2 then b_hb.repr.symm ⟨fun i ↦ g_coord i t, h⟩ else 0
  have hae_mem : ∀ᵐ t ∂volume.restrict (Icc a b),
      Memℓp (fun i : w ↦ g_coord i t) 2 ∧ ‖g₀ t‖ₑ ≤ L_lim t := by
    filter_upwards [hL_ae_fin, hae_coord] with t hLt ⟨ht_oo, hder⟩
    have hsum_le (F : Finset w) : ∑ i ∈ F, ‖g_coord i t‖ ^ (2 : ℝ) ≤ (L_lim t).toReal ^ 2 := by
      have htend : Tendsto
          (fun m ↦ ENNReal.ofReal √(∑ i ∈ F, ‖⟪b_hb i, D m t⟫‖ ^ 2)) atTop
          (𝓝 (ENNReal.ofReal √(∑ i ∈ F, ‖g_coord i t‖ ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_sqrt.continuousAt.tendsto.comp <|
            tendsto_finsetSum F fun i _ ↦
              (tendsto_inner_dyadicDiffQuot (b_hb i) hab ht_oo (hder i)).norm.pow 2)
      have hle_m (m : ℕ) : ENNReal.ofReal √(∑ i ∈ F, ‖⟪b_hb i, D m t⟫‖ ^ 2) ≤ ‖D m t‖ₑ := by
        have hsq : √(∑ i ∈ F, ‖⟪b_hb i, D m t⟫‖ ^ 2) ≤ ‖D m t‖ :=
          (Real.sqrt_le_sqrt (b_hb.orthonormal.sum_inner_products_le (s := F) (D m t))).trans_eq
            (Real.sqrt_sq (norm_nonneg _))
        exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (ofReal_norm _)
      have hlim_le : ENNReal.ofReal √(∑ i ∈ F, ‖g_coord i t‖ ^ 2) ≤ L_lim t :=
        htend.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall hle_m))
      rw [← ENNReal.ofReal_toReal hLt.ne] at hlim_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlim_le
      have hsq_le : ∑ i ∈ F, ‖g_coord i t‖ ^ 2 ≤ (L_lim t).toReal ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      simpa only [Real.rpow_two] using hsq_le
    have hmem : Memℓp (fun i : w ↦ g_coord i t) 2 :=
      memℓp_gen' (C := (L_lim t).toReal ^ 2) fun F ↦ by simpa using hsum_le F
    refine ⟨hmem, ?_⟩
    have hlp_le : ‖(⟨fun i ↦ g_coord i t, hmem⟩ : lp (fun _ : w ↦ ℝ) 2)‖ ≤ (L_lim t).toReal :=
      lp.norm_le_of_forall_sum_le (by norm_num) ENNReal.toReal_nonneg fun F ↦ by
        simpa [Real.rpow_two] using hsum_le F
    rw [← ofReal_norm, show g₀ t = b_hb.repr.symm ⟨fun i ↦ g_coord i t, hmem⟩ from
      dite_eq_left hmem, LinearIsometryEquiv.norm_map]
    exact (ENNReal.ofReal_le_ofReal hlp_le).trans_eq (ENNReal.ofReal_toReal hLt.ne)
  have hg₀_meas : AEStronglyMeasurable g₀ (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w)))
      (f := fun (F : Finset w) t ↦ ∑ i ∈ F, g_coord i t • b_hb i)
      (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun i _ ↦
        (hg_coord_int i).aestronglyMeasurable.smul_const (b_hb i)) ?_
    filter_upwards [hae_mem] with t ⟨hmem, _⟩
    rw [show g₀ t = b_hb.repr.symm ⟨fun i ↦ g_coord i t, hmem⟩ from dite_eq_left hmem]
    exact b_hb.hasSum_repr_symm ⟨fun i ↦ g_coord i t, hmem⟩
  have hg₀_int : IntegrableOn g₀ (Icc a b) :=
    ⟨hg₀_meas, (lintegral_mono_ae (hae_mem.mono fun _ ht ↦ ht.2)).trans_lt (hL_lint.trans_lt hV_lt)⟩
  refine ⟨g₀, hg₀_int, fun t ht ↦ ?_⟩
  have hg₀_iv : IntervalIntegrable g₀ volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg₀_int.mono_set (Icc_subset_Icc_right ht.2))
  apply b_hb.repr.injective
  ext i
  rw [b_hb.repr_apply_apply, b_hb.repr_apply_apply]
  have hcomm := (innerSL ℝ (b_hb i)).intervalIntegral_comp_comm hg₀_iv
  simp only [innerSL_apply_apply] at hcomm
  change ⟪b_hb i, f₀ t⟫ = ⟪b_hb i, ∫ s in a..t, g₀ s⟫
  rw [← hcomm]
  have hae_i : ∀ᵐ s, s ∈ uIoc a t → ⟪b_hb i, g₀ s⟫ = g_coord i s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_mem] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    obtain ⟨hmem, _⟩ := hs ⟨hst.1.le, hst.2.trans ht.2⟩
    have hg₀_eq : g₀ s = b_hb.repr.symm ⟨fun j ↦ g_coord j s, hmem⟩ := dite_eq_left hmem
    simp only [hg₀_eq, ← b_hb.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [intervalIntegral.integral_congr_ae hae_i, hftc_coord i ht]

end HilbertACHelpers

namespace AbsolutelyContinuousOnInterval

section HilbertFTC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Bochner differentiability and Volterra recovery for Hilbert-valued AC curves.**
For any real Hilbert space `H` (without separability or finite-dimensionality assumptions), `a ≤ b`,
and `f : ℝ → H` absolutely continuous on `[a, b]`, there exists a Bochner integrable map
`g : ℝ → H` on `[a, b]` such that `HasDerivAt f (g t) t` for almost every `t ∈ [a, b]` and
`f t = f a + ∫ s in a..t, g s` for every `t ∈ [a, b]`. -/
theorem exists_integrableOn_and_ae_hasDerivAt_hilbert
    {f : ℝ → H} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b) :
    ∃ g : ℝ → H, IntegrableOn g (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt f (g t) t) ∧
      ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, g s := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun _ ↦ 0, integrableOn_zero, by simp, fun t ht ↦ ?_⟩
    rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp
  let clamp (t : ℝ) : ℝ := max a (min b t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc a b :=
    ⟨le_max_left a _, max_le hab (min_le_left b t)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ Icc a b) : clamp t = t := by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let f_cl (t : ℝ) : H := f (clamp t)
  have hf_cl : AbsolutelyContinuousOnInterval f_cl a b :=
    hf.congr fun t ht ↦ by rw [uIcc_of_le hab] at ht; simp [f_cl, hclamp_eq ht]
  let S : Set H := (fun t ↦ f_cl t - f a) '' Icc a b
  let H₀ : Submodule ℝ H := (Submodule.span ℝ S).topologicalClosure
  have hS_sep : TopologicalSpace.IsSeparable S := by
    have hc := hf_cl.continuousOn; rw [uIcc_of_le hab] at hc
    exact (hc.sub continuousOn_const).isSeparable_image (.of_separableSpace (Icc a b))
  have hH₀_sep : TopologicalSpace.IsSeparable (H₀ : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact (TopologicalSpace.IsSeparable.span (R := ℝ) hS_sep).closure
  have : TopologicalSpace.SeparableSpace H₀ := hH₀_sep.separableSpace
  let f₀ (t : ℝ) : H₀ :=
    ⟨f_cl t - f a, Submodule.le_topologicalClosure _ <|
      Submodule.subset_span ⟨clamp t, hclamp_mem t, by simp [f_cl, hclamp_eq (hclamp_mem t)]⟩⟩
  have hf₀_ac : AbsolutelyContinuousOnInterval f₀ a b := by
    rw [← H₀.subtypeₗᵢ.isometry.absolutelyContinuousOnInterval_comp_iff]
    exact hf_cl.sub ((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hf₀_a : f₀ a = 0 := Subtype.ext (by simp [f₀, f_cl, hclamp_eq (left_mem_Icc.mpr hab)])
  obtain ⟨g₀, hg₀_int, hg₀_ftc⟩ :=
    exists_integrableOn_and_eq_add_integral_of_separable hab_lt hf₀_ac hf₀_a
  let g (t : ℝ) : H := H₀.subtypeL (g₀ t)
  have hg_int : IntegrableOn g (Icc a b) := H₀.subtypeL.integrable_comp hg₀_int
  have hftc : ∀ t ∈ Icc a b, f t = f a + ∫ s in a..t, g s := fun t ht ↦ by
    have hg₀_iv : IntervalIntegrable g₀ volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg₀_int.mono_set (Icc_subset_Icc_right ht.2))
    have hcomm := H₀.subtypeL.intervalIntegral_comp_comm hg₀_iv
    have hval := congrArg H₀.subtypeL (hg₀_ftc t ht)
    rw [← hcomm] at hval
    change f_cl t - f a = ∫ s in a..t, g s at hval
    rw [show f_cl t = f t by simp [f_cl, hclamp_eq ht]] at hval
    exact eq_add_of_sub_eq' hval
  exact ⟨g, hg_int,
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      hg_int).mpr hftc).2, hftc⟩

/-- An absolutely continuous curve on `[a, b]` (`a ≤ b`) valued in an arbitrary real Hilbert space
is differentiable almost everywhere on `[a, b]`. -/
theorem ae_differentiableAt_hilbert {f : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ f t := by
  obtain ⟨_, _, hderiv, -⟩ := hf.exists_integrableOn_and_ae_hasDerivAt_hilbert hab
  exact hderiv.mono fun _ ht ↦ ht.differentiableAt

/-- The canonical derivative `deriv f` of an absolutely continuous curve on `[a, b]` (`a ≤ b`)
valued in an arbitrary real Hilbert space is Bochner integrable on `[a, b]`. -/
theorem integrableOn_deriv_hilbert {f : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    IntegrableOn (deriv f) (Icc a b) := by
  obtain ⟨g, hg_int, hderiv, -⟩ := hf.exists_integrableOn_and_ae_hasDerivAt_hilbert hab
  exact hg_int.congr (hderiv.mono fun _ ht ↦ ht.deriv.symm)

/-- The canonical derivative `deriv f` of an absolutely continuous curve on `uIcc a b` valued in an
arbitrary real Hilbert space is interval integrable on `a..b`. -/
theorem intervalIntegrable_deriv_hilbert {f : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    IntervalIntegrable (deriv f) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hf.integrableOn_deriv_hilbert hab)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (hf.symm.integrableOn_deriv_hilbert hba)).symm

/-- **Fundamental theorem of calculus for Hilbert-valued absolutely continuous curves.**
For any real Hilbert space `H` and `f : ℝ → H` satisfying `AbsolutelyContinuousOnInterval f a b`,
`∫ t in a..b, deriv f t = f b - f a`. -/
theorem integral_deriv_eq_sub_hilbert {f : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∫ t in a..b, deriv f t = f b - f a := by
  have hord : ∀ {c d : ℝ}, c ≤ d → AbsolutelyContinuousOnInterval f c d →
      ∫ t in c..d, deriv f t = f d - f c := fun {c d} hcd hcd_ac ↦ by
    obtain ⟨g, _, hderiv, hftc⟩ := hcd_ac.exists_integrableOn_and_ae_hasDerivAt_hilbert hcd
    have hcongr : ∀ᵐ t, t ∈ uIoc c d → deriv f t = g t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with t ht hmem
      rw [uIoc_of_le hcd] at hmem
      exact (ht ⟨hmem.1.le, hmem.2⟩).deriv
    rw [intervalIntegral.integral_congr_ae hcongr]
    exact eq_sub_of_add_eq' (hftc d (right_mem_Icc.mpr hcd)).symm
  rcases le_total a b with hab | hba
  · exact hord hab hf
  · rw [intervalIntegral.integral_symm, hord hba hf.symm, neg_sub]

end HilbertFTC

end AbsolutelyContinuousOnInterval

namespace ODE

section LocallyACHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Any curve `f : ℝ → H` into a real Hilbert space that is absolutely continuous on every compact
subinterval `[a, b] ⊆ [t₀, ∞)` is differentiable almost everywhere on `[t₀, ∞)`. -/
theorem ae_differentiableAt_of_locallyAC_hilbert {f : ℝ → H} {t₀ : ℝ}
    (hf : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), DifferentiableAt ℝ f t := by
  have hcov : Ici t₀ = ⋃ n : ℕ, Icc t₀ (t₀ + n) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun ht ↦ ⟨⌈t - t₀⌉₊, ht, by linarith [Nat.le_ceil (t - t₀)]⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro n
  have hle : t₀ ≤ t₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
  exact (hf t₀ (t₀ + n) le_rfl hle).ae_differentiableAt_hilbert hle

end LocallyACHilbert

/-! ### Global Carathéodory ODEs on `[t₀, +∞)` -/

section GlobalCaratheodoryDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **global Carathéodory solution on `[t₀, ∞)`** for `F : ℝ → E → E`
with initial value `x₀ : E` at `t₀` if `x` is absolutely continuous on every compact subinterval
`[a, b] ⊆ [t₀, ∞)`, satisfies `x t₀ = x₀`, and has derivative `F t (x t)` at `t` for almost every
`t ∈ [t₀, ∞)`. -/
@[expose] def IsGlobalCaratheodorySolIci (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
    x t₀ = x₀ ∧
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t

/-- Definitional equality for `ODE.IsGlobalCaratheodorySolIci`. -/
theorem isGlobalCaratheodorySolIci_def (F : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsGlobalCaratheodorySolIci F t₀ x₀ x =
      ((∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
        x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t) := rfl

/-- Characterization of `ODE.IsGlobalCaratheodorySolIci` as a conjunction of its defining
properties. -/
theorem isGlobalCaratheodorySolIci_iff {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsGlobalCaratheodorySolIci F t₀ x₀ x ↔
      (∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
        x t₀ = x₀ ∧
        ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t := Iff.rfl

variable {F F₁ F₂ : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x x₁ x₂ : ℝ → E}

/-- Local absolute continuity of a global Carathéodory solution on `[a, b] ⊆ [t₀, ∞)`. -/
theorem IsGlobalCaratheodorySolIci.absolutelyContinuousOnInterval
    (hx : IsGlobalCaratheodorySolIci F t₀ x₀ x) {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval x a b := hx.1 a b ha hab

/-- Initial condition `x t₀ = x₀` of a global Carathéodory solution on `[t₀, ∞)`. -/
theorem IsGlobalCaratheodorySolIci.initial (hx : IsGlobalCaratheodorySolIci F t₀ x₀ x) :
    x t₀ = x₀ := hx.2.1

/-- Almost-everywhere differential equation satisfied by a global Carathéodory solution on
`[t₀, ∞)`. -/
theorem IsGlobalCaratheodorySolIci.ae_hasDerivAt (hx : IsGlobalCaratheodorySolIci F t₀ x₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (F t (x t)) t := hx.2.2

/-- Continuity of any global Carathéodory solution on `[t₀, ∞)`. -/
theorem IsGlobalCaratheodorySolIci.continuousOn (hx : IsGlobalCaratheodorySolIci F t₀ x₀ x) :
    ContinuousOn x (Ici t₀) := fun t ht ↦ by
  have hle : t₀ ≤ t + 1 := by linarith [show t₀ ≤ t from ht]
  have hc := (hx.absolutelyContinuousOnInterval le_rfl hle).continuousOn
  rw [uIcc_of_le hle] at hc
  exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩)

/-- Ray congruence invariance of `ODE.IsGlobalCaratheodorySolIci` under agreement of trajectories
and vector fields on `Set.Ici t₀`. -/
theorem IsGlobalCaratheodorySolIci.congr (hx : IsGlobalCaratheodorySolIci F₁ t₀ x₀ x₁)
    (hx_eq : EqOn x₁ x₂ (Ici t₀)) (hF_eq : ∀ t ∈ Ici t₀, ∀ u, F₁ t u = F₂ t u) :
    IsGlobalCaratheodorySolIci F₂ t₀ x₀ x₂ := by
  refine ⟨fun a b ha hab ↦ (hx.1 a b ha hab).congr fun s hs ↦ ?_,
    (hx_eq self_mem_Ici).symm.trans hx.2.1, ?_⟩
  · rw [uIcc_of_le hab] at hs; exact hx_eq (ha.trans hs.1)
  · have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hx.2.2, hne] with t htd ht_ne ht
    have hev : x₁ =ᶠ[𝓝 t] x₂ := by
      filter_upwards [Ioi_mem_nhds (ht.lt_of_ne' ht_ne)] with s hs using hx_eq (le_of_lt hs)
    rw [← show F₁ t (x₁ t) = F₂ t (x₂ t) by rw [hF_eq t ht, hx_eq ht]]
    exact (htd ht).congr_of_eventuallyEq hev.symm

end GlobalCaratheodoryDefs

section GlobalCaratheodoryWellPosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Volterra integral equation for global Carathéodory solutions on `[t₀, ∞)`.**
If `F` admits an `L¹`-Carathéodory-Lipschitz bound on `[t₀, b]` for every `b ≥ t₀`, then every
global Carathéodory solution `x` on `[t₀, ∞)` satisfies `x t = x₀ + ∫ s in t₀..t, F s (x s)` for
all `t ∈ [t₀, ∞)`. -/
theorem IsGlobalCaratheodorySolIci.eq_add_intervalIntegral {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E}
    {x : ℝ → E} (hx : IsGlobalCaratheodorySolIci F t₀ x₀ x)
    (hF : ∀ b ≥ t₀, ∃ k, IsCaratheodoryLipschitzOn F t₀ b k) :
    ∀ t ∈ Ici t₀, x t = x₀ + ∫ s in t₀..t, F s (x s) := fun t ht ↦ by
  obtain ⟨k, hk⟩ := hF t ht
  have hx_ac : AbsolutelyContinuousOnInterval x t₀ t := hx.absolutelyContinuousOnInterval le_rfl ht
  have hx_cont : ContinuousOn x (Icc t₀ t) := by simpa [uIcc_of_le ht] using hx_ac.continuousOn
  have hderiv_Icc : ∀ᵐ s ∂volume.restrict (Icc t₀ t), HasDerivAt x (F s (x s)) s :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hx.ae_hasDerivAt
  have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral ht
    (hk.integrableOn_comp hx_cont)).mp ⟨hx_ac, hderiv_Icc⟩ t (right_mem_Icc.mpr ht)
  rwa [hx.initial] at heq

/-- **Global forward uniqueness for Carathéodory ODEs on `[t₀, ∞)`.**
If `F` admits an `L¹`-Carathéodory-Lipschitz bound on `[t₀, b]` for every `b ≥ t₀`, then any two
global Carathéodory solutions on `[t₀, ∞)` with the same initial value `x₀` coincide on
`Set.Ici t₀`. -/
theorem eqOn_of_isGlobalCaratheodorySolIci {F : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x₁ x₂ : ℝ → E}
    (hF : ∀ b ≥ t₀, ∃ k, IsCaratheodoryLipschitzOn F t₀ b k)
    (hx₁ : IsGlobalCaratheodorySolIci F t₀ x₀ x₁)
    (hx₂ : IsGlobalCaratheodorySolIci F t₀ x₀ x₂) :
    EqOn x₁ x₂ (Ici t₀) := fun t ht ↦ by
  obtain ⟨k, hk⟩ := hF t ht
  have h₁ := hk.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hx₁.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ hx₁.eq_add_intervalIntegral hF r hr.1) (right_mem_Icc.mpr ht)
  have h₂ := hk.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hx₂.continuousOn.mono Icc_subset_Ici_self)
    (fun r hr ↦ hx₂.eq_add_intervalIntegral hF r hr.1) (right_mem_Icc.mpr ht)
  exact h₁.trans h₂.symm

/-- **Global forward existence for Carathéodory ODEs on `[t₀, ∞)`.**
If `F` admits an `L¹`-Carathéodory-Lipschitz bound on `[t₀, b]` for every `b ≥ t₀`, then for every
initial state `x₀ : E` there exists a global Carathéodory solution `x : ℝ → E` on `[t₀, ∞)`. -/
theorem exists_isGlobalCaratheodorySolIci {F : ℝ → E → E} {t₀ : ℝ}
    (hF : ∀ b ≥ t₀, ∃ k, IsCaratheodoryLipschitzOn F t₀ b k) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalCaratheodorySolIci F t₀ x₀ x := by
  classical
  have hle_nat (N : ℕ) : t₀ + (N : ℝ) ≥ t₀ := le_add_of_nonneg_right (Nat.cast_nonneg N)
  choose kN hkN using fun N : ℕ ↦ hF (t₀ + N) (hle_nat N)
  let xN (N : ℕ) : ℝ → E := (hkN N).forwardSol x₀
  have hagree : ∀ {M N : ℕ}, M ≤ N → EqOn (xN M) (xN N) (Icc t₀ (t₀ + M)) := fun {M N} hMN ↦ by
    have hsub : Icc t₀ (t₀ + (M : ℝ)) ⊆ Icc t₀ (t₀ + (N : ℝ)) :=
      Icc_subset_Icc_right (add_le_add_right (Nat.cast_le.mpr hMN) t₀)
    exact ((hkN M).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hkN N).continuousOn_forwardSol x₀).mono hsub)
      fun r hr ↦ (hkN N).forwardSol_eq_add_intervalIntegral x₀ r (hsub hr)).symm
  let sol (t : ℝ) : E := xN (⌈max (t - t₀) 0⌉₊ + 1) t
  have hsol_eq : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc t₀ (t₀ + N) → sol t = xN N t := fun N t ht ↦ by
    let M : ℕ := ⌈max (t - t₀) 0⌉₊ + 1
    have h1 : t - t₀ ≤ (M : ℝ) :=
      (le_max_left _ _).trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
    rcases le_total M N with hMN | hNM
    · exact hagree hMN ⟨ht.1, by linarith⟩
    · exact (hagree hNM ht).symm
  refine ⟨sol, fun a b ha hab ↦ ?_, ?_, ?_⟩
  · let N : ℕ := ⌈b - t₀⌉₊ + 1
    have hbN : b ≤ t₀ + (N : ℝ) := by
      have : b - t₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      linarith
    have hsub : uIcc a b ⊆ uIcc t₀ (t₀ + N) := by
      rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hbN))]; exact Icc_subset_Icc ha hbN
    exact (((hkN N).absolutelyContinuousOnInterval_forwardSol x₀).mono hsub).congr fun s hs ↦ by
      rw [uIcc_of_le hab] at hs; exact (hsol_eq N ⟨ha.trans hs.1, hs.2.trans hbN⟩).symm
  · rw [hsol_eq 0 ⟨le_rfl, by simp⟩]; exact (hkN 0).forwardSol_initial x₀
  · have hcov : Ici t₀ = {t₀} ∪ ⋃ N : ℕ, Ioo t₀ (t₀ + ((N + 1 : ℕ) : ℝ)) := by
      ext t; simp only [mem_Ici, mem_union, mem_singleton_iff, mem_iUnion, mem_Ioo]
      refine ⟨fun ht ↦ ht.eq_or_lt.imp Eq.symm fun hlt ↦ ⟨⌈t - t₀⌉₊, hlt, ?_⟩, ?_⟩
      · have : t - t₀ < ((⌈t - t₀⌉₊ + 1 : ℕ) : ℝ) :=
          (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
        linarith
      · rintro (rfl | ⟨_, hlt, -⟩); exacts [le_rfl, hlt.le]
    rw [hcov, ae_restrict_union_iff]
    refine ⟨?_, (ae_restrict_iUnion_iff _ _).mpr fun N ↦ ?_⟩
    · simp [Measure.restrict_eq_zero.mpr (measure_singleton t₀)]
    · have hsub : Ioo t₀ (t₀ + ((N + 1 : ℕ) : ℝ)) ⊆ Icc t₀ (t₀ + ((N + 1 : ℕ) : ℝ)) :=
        Ioo_subset_Icc_self
      have haeN := ae_restrict_of_ae_restrict_of_subset hsub
        ((hkN (N + 1)).ae_hasDerivAt_forwardSol x₀)
      rw [ae_restrict_iff' measurableSet_Ioo] at haeN ⊢
      filter_upwards [haeN] with t htd ht
      have hev : xN (N + 1) =ᶠ[𝓝 t] sol := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using (hsol_eq (N + 1) (hsub hs)).symm
      rw [hsol_eq (N + 1) (hsub ht)]
      exact (htd ht).congr_of_eventuallyEq hev.symm

/-- **Global forward existence and uniqueness for Carathéodory ODEs on `[t₀, ∞)`.** -/
theorem exists_and_eqOn_isGlobalCaratheodorySolIci {F : ℝ → E → E} {t₀ : ℝ}
    (hF : ∀ b ≥ t₀, ∃ k, IsCaratheodoryLipschitzOn F t₀ b k) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalCaratheodorySolIci F t₀ x₀ x ∧
      ∀ y : ℝ → E, IsGlobalCaratheodorySolIci F t₀ x₀ y → EqOn y x (Ici t₀) := by
  obtain ⟨x, hx⟩ := exists_isGlobalCaratheodorySolIci hF x₀
  exact ⟨x, hx, fun y hy ↦ eqOn_of_isGlobalCaratheodorySolIci hF hy hx⟩

end GlobalCaratheodoryWellPosed

/-! ### Concrete infinite-dimensional examples and counterexamples -/

section Examples

/-- The infinite-support geometric sequence `n ↦ (1 / 2) ^ n` in `ℓ²(ℕ, ℝ)`. -/
@[expose] noncomputable def geomHalfLp : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun n ↦ (1 / 2 : ℝ) ^ n, by
    refine memℓp_gen ?_
    have hrew : (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n‖ ^ (2 : ℝ≥0∞).toReal) =
        fun n : ℕ ↦ (1 / 4 : ℝ) ^ n := by
      ext n
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_of_nonneg (by positivity),
        ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hrew]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

/-- Definitional unfolding of `ODE.geomHalfLp` at coordinate `n`. -/
theorem geomHalfLp_def (n : ℕ) : geomHalfLp n = (1 / 2 : ℝ) ^ n := rfl

@[simp, grind =]
theorem geomHalfLp_apply (n : ℕ) : geomHalfLp n = (1 / 2 : ℝ) ^ n := rfl

/-- `ODE.geomHalfLp` is nonzero in `ℓ²(ℕ, ℝ)`. -/
theorem geomHalfLp_ne_zero : geomHalfLp ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h; simp at h0

/-- Nonlinear curve `t ↦ t ^ 2 • geomHalfLp` in `ℓ²(ℕ, ℝ)`. -/
@[expose] noncomputable def sqSmulGeomHalfLp (t : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 := (t ^ 2) • geomHalfLp

/-- Definitional equality for `ODE.sqSmulGeomHalfLp`. -/
theorem sqSmulGeomHalfLp_def (t : ℝ) : sqSmulGeomHalfLp t = (t ^ 2) • geomHalfLp := rfl

@[simp, grind =]
theorem sqSmulGeomHalfLp_apply (t : ℝ) (n : ℕ) :
    sqSmulGeomHalfLp t n = t ^ 2 * (1 / 2 : ℝ) ^ n := by simp [sqSmulGeomHalfLp]

/-- The infinite-dimensional curve `ODE.sqSmulGeomHalfLp` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_sqSmulGeomHalfLp :
    AbsolutelyContinuousOnInterval sqSmulGeomHalfLp 0 1 := by
  have h_id : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  exact ((h_id.mul h_id).smul
    ((LipschitzWith.const geomHalfLp).lipschitzOnWith.absolutelyContinuousOnInterval)).congr
      fun t _ ↦ by simp [sqSmulGeomHalfLp, sq]

/-- The curve `ODE.sqSmulGeomHalfLp` has full infinite support at `t = 1` and satisfies
`∫ t in (0 : ℝ)..1, deriv sqSmulGeomHalfLp t = geomHalfLp ≠ 0`. -/
theorem integral_deriv_sqSmulGeomHalfLp_eq :
    (∫ t in (0 : ℝ)..1, deriv sqSmulGeomHalfLp t) = geomHalfLp ∧
      geomHalfLp ≠ 0 ∧ ∀ n : ℕ, sqSmulGeomHalfLp 1 n ≠ 0 := by
  refine ⟨?_, geomHalfLp_ne_zero, fun n ↦ by simp⟩
  rw [absolutelyContinuousOnInterval_sqSmulGeomHalfLp.integral_deriv_eq_sub_hilbert]
  simp [sqSmulGeomHalfLp]

/-- **Sharpness of `AbsolutelyContinuousOnInterval` via `TauCeti.cantorFunction`:**
the Cantor–Lebesgue function is continuous, monotone, and of bounded variation on `[0, 1]`, yet
its derivative integral fails to equal the endpoint difference `C(1) - C(0)`. -/
theorem cantorFunction_integral_deriv_ne_sub :
    ContinuousOn TauCeti.cantorFunction (Icc 0 1) ∧
      MonotoneOn TauCeti.cantorFunction (Icc 0 1) ∧
      BoundedVariationOn TauCeti.cantorFunction (Icc 0 1) ∧
      (∫ t in (0 : ℝ)..1, deriv TauCeti.cantorFunction t) ≠
        TauCeti.cantorFunction 1 - TauCeti.cantorFunction 0 := by
  refine ⟨TauCeti.continuous_cantorFunction.continuousOn,
    TauCeti.monotone_cantorFunction.monotoneOn _,
    TauCeti.boundedVariationOn_cantorFunction.mono (subset_univ _), ?_⟩
  rw [intervalIntegral.integral_zero_ae (TauCeti.ae_hasDerivAt_cantorFunction.mono fun _ h _ ↦
    h.deriv), TauCeti.cantorFunction_one, TauCeti.cantorFunction_zero]; norm_num

/-- Time-discontinuous indicator linear vector field `(t, u) ↦ 1_{[0, 1]}(t) • u`. -/
@[expose] noncomputable def indicatorSmulField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (u : E) : E := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t • u

/-- Definitional equality for `ODE.indicatorSmulField`. -/
theorem indicatorSmulField_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (u : E) :
    indicatorSmulField t u = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t • u := rfl

@[simp, grind =]
theorem indicatorSmulField_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (u : E) :
    indicatorSmulField t u = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t • u := rfl

/-- `ODE.indicatorSmulField` is `L¹`-Carathéodory-Lipschitz on `[0, b]` for every `b ≥ 0`. -/
theorem isCaratheodoryLipschitzOn_indicatorSmulField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : ℝ} (hb : 0 ≤ b) :
    IsCaratheodoryLipschitzOn (indicatorSmulField (E := E)) 0 b
      ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) := by
  let k : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hk_nn : ∀ t : ℝ, 0 ≤ k t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  refine ⟨hb, (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc,
    Eventually.of_forall hk_nn,
    fun u ↦ (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.smul_const u,
    by simpa only [indicatorSmulField_apply, smul_zero] using integrableOn_zero,
    Eventually.of_forall fun t u v ↦ ?_⟩
  rw [indicatorSmulField_apply, indicatorSmulField_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (hk_nn t)]

/-- The time-discontinuous field `ODE.indicatorSmulField` admits a unique global Carathéodory
solution on `[0, ∞)` in `ℓ²(ℕ, ℝ)` starting at `ODE.geomHalfLp`. -/
theorem exists_and_eqOn_isGlobalCaratheodorySolIci_indicatorSmulField_lp :
    ∃ x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      IsGlobalCaratheodorySolIci indicatorSmulField 0 geomHalfLp x ∧
        ∀ y : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
          IsGlobalCaratheodorySolIci indicatorSmulField 0 geomHalfLp y → EqOn y x (Ici 0) :=
  exists_and_eqOn_isGlobalCaratheodorySolIci
    (fun _ hb ↦ ⟨_, isCaratheodoryLipschitzOn_indicatorSmulField hb⟩) geomHalfLp

/-- `t ↦ indicatorSmulField t geomHalfLp` is genuinely discontinuous on `[0, ∞)`. -/
theorem not_continuousOn_indicatorSmulField_geomHalfLp :
    ¬ ContinuousOn (fun t ↦ indicatorSmulField t geomHalfLp) (Ici 0) := by
  intro hcont
  let s (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1)⁻¹
  have hs_tend : Tendsto s atTop (𝓝[Ici 0] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s ?_
      (Eventually.of_forall fun n ↦ mem_Ici.mpr (by dsimp only [s]; positivity))
    simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hs_zero : ∀ n : ℕ, indicatorSmulField (s n) geomHalfLp = 0 := fun n ↦ by
    have hnot : s n ∉ Icc (0 : ℝ) 1 := fun hm ↦ by
      have : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith [hm.2]
    rw [indicatorSmulField_apply, Set.indicator_of_notMem hnot, zero_smul]
  have hzero_tend : Tendsto (fun _ : ℕ ↦ (0 : lp (fun _ : ℕ ↦ ℝ) 2)) atTop
      (𝓝 (indicatorSmulField 1 geomHalfLp)) :=
    ((hcont 1 (by norm_num)).tendsto.comp hs_tend).congr fun n ↦ hs_zero n
  rw [indicatorSmulField_apply, Set.indicator_of_mem (show (1 : ℝ) ∈ Icc 0 1 by norm_num),
    one_smul] at hzero_tend
  exact geomHalfLp_ne_zero (tendsto_nhds_unique hzero_tend tendsto_const_nhds)

/-- Finite-time blow-up counterexample: the locally Lipschitz autonomous scalar ODE
`x' = x ^ 2` with `x 0 = 1` admits no global Carathéodory solution on `[0, ∞)`. -/
theorem not_exists_isGlobalCaratheodorySolIci_sq :
    ¬ ∃ x : ℝ → ℝ, IsGlobalCaratheodorySolIci (fun _ u ↦ u ^ 2) 0 1 x := by
  rintro ⟨x, hx⟩
  have hx01 : AbsolutelyContinuousOnInterval x 0 1 :=
    hx.absolutelyContinuousOnInterval le_rfl zero_le_one
  have hderiv_Icc : ∀ᵐ s ∂volume.restrict (Icc 0 1), HasDerivAt x (x s ^ 2) s :=
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hx.ae_hasDerivAt
  have hge1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ x t := fun t ht ↦ by
    have hxt_ac : AbsolutelyContinuousOnInterval x 0 t :=
      hx.absolutelyContinuousOnInterval le_rfl ht.1
    have hnn : ∀ᵐ s ∂volume.restrict (Icc 0 t), (0 : ℝ) ≤ deriv x s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hderiv_Icc]
        with s hs using hs.deriv ▸ sq_nonneg (x s)
    have hint : 0 ≤ ∫ s in (0 : ℝ)..t, deriv x s := by
      simpa only [intervalIntegral.integral_zero] using
        intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
          hxt_ac.intervalIntegrable_deriv hnn
    rw [hxt_ac.integral_deriv_eq_sub, hx.initial] at hint; linarith
  have hne0 : ∀ t ∈ uIcc (0 : ℝ) 1, x t ≠ 0 := by
    rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ by linarith [hge1 t ht]
  have hinv_ac : AbsolutelyContinuousOnInterval x⁻¹ 0 1 := hx01.inv hne0
  have hinv_deriv : ∀ᵐ t, t ∈ uIoc 0 1 → deriv x⁻¹ t = -1 := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv_Icc] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hmem
    have hxt_ne : x t ≠ 0 := by linarith [hge1 t ht_Icc]
    exact (((ht ht_Icc).inv hxt_ne).congr_deriv
      (by rw [neg_div, div_self (pow_ne_zero 2 hxt_ne)])).deriv
  have hftc := hinv_ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hinv_deriv, intervalIntegral.integral_const] at hftc
  simp only [Pi.inv_apply, hx.initial, inv_one, sub_zero, smul_eq_mul, one_mul] at hftc
  have hx1_pos : 0 < (x 1)⁻¹ := inv_pos.mpr (by linarith [hge1 1 ⟨zero_le_one, le_rfl⟩])
  linarith

end Examples

end ODE
