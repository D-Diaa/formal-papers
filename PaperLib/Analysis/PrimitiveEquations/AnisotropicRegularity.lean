module

public import PaperLib.Analysis.PrimitiveEquations.AnisotropicSynth

/-!
# Cao–Titi $u_3$-Only Regularity Criterion for 3D $\varepsilon$-Anisotropic NS

This module proves a uniform $H^2$ a priori bound on `[0, T]` for any spectral local strong
solution `a` of the 3D $\varepsilon$-anisotropic periodic Navier–Stokes system whose vertical
velocity satisfies $\int_0^T \|u_3(s)\|_{H^3}^2\,ds \le U_3$, with a constant depending only on
$(\nu_1, \nu_2, \nu_3, L_1, L_2, h, \varepsilon, T_{\max}, E_2(a_0), U_3)$ and independent of $T$.

## Main sections

1. **Fourier-space $H^1 \times H^1 \to L^2$ product bound and $H^3$ convection IBP**:
   `fourierDerivCoeff_fourierConv_l2`, `integral_periodicBox_fourierEval_mul_sq_le_h1`,
   `aniso_freqSq_convect_inner_eq_integral`.
2. **Weighted energy identity for `IsSpectralAnisoLocalSol`**:
   `anisoLocalSol_weighted_energy_id`.
3. **Four-stage $u_3$-regularity cascade ($L^2 \to \nabla_h \to \partial_z \to H^2$)**:
   `anisoLocalSol_h2_bound_of_u3_h3_int`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology PaperLib.Analysis.PDE
open PaperLib.Analysis.PDE.PrimitiveEquations
open scoped BigOperators ENNReal

/-! ### 1. Fourier-space $H^1 \times H^1 \to L^2$ product bound and $H^3$ convection IBP -/

section AnisoRegFourierTools

/-- `L²`-regularity product rule for Fourier differentiation of a discrete convolution, requiring
only `a, ∂_r a, b, ∂_r b ∈ ℓ²`. -/
theorem fourierDerivCoeff_fourierConv_l2 {L₁ L₂ h : ℝ} (r : Fin 3) {a b : Mode3 → ℂ}
    (ha : Summable fun k : Mode3 ↦ ‖a k‖ ^ 2)
    (hb : Summable fun k : Mode3 ↦ ‖b k‖ ^ 2)
    (hda : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r a k‖ ^ 2)
    (hdb : Summable fun k : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r b k‖ ^ 2)
    (k : Mode3) :
    fourierDerivCoeff L₁ L₂ h r (fourierConv a b) k =
      fourierConv (fourierDerivCoeff L₁ L₂ h r a) b k +
        fourierConv a (fourierDerivCoeff L₁ L₂ h r b) k := by
  have hshift_b : Summable fun m : Mode3 ↦ ‖b (k - m)‖ ^ 2 :=
    (Equiv.subLeft k).summable_iff.mpr hb
  have hshift_db : Summable fun m : Mode3 ↦ ‖fourierDerivCoeff L₁ L₂ h r b (k - m)‖ ^ 2 :=
    (Equiv.subLeft k).summable_iff.mpr hdb
  have h1 : Summable fun m : Mode3 ↦ fourierDerivCoeff L₁ L₂ h r a m * b (k - m) := by
    refine Summable.of_norm_bounded ((hda.add hshift_b).div_const 2) fun m ↦ ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖fourierDerivCoeff L₁ L₂ h r a m‖ - ‖b (k - m)‖)]
  have h2 : Summable fun m : Mode3 ↦ a m * fourierDerivCoeff L₁ L₂ h r b (k - m) := by
    refine Summable.of_norm_bounded ((ha.add hshift_db).div_const 2) fun m ↦ ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖a m‖ - ‖fourierDerivCoeff L₁ L₂ h r b (k - m)‖)]
  rw [fourierDerivCoeff_def, fourierConv_def, fourierConv_def, fourierConv_def,
    ← tsum_mul_left, ← h1.tsum_add h2]
  refine tsum_congr fun m ↦ ?_
  have hfreq : modeFreq L₁ L₂ h k r = modeFreq L₁ L₂ h m r + modeFreq L₁ L₂ h (k - m) r := by
    have hk_eq : k = m + (k - m) := (add_sub_cancel m k).symm
    have hlin := modeFreq_add (L₁ := L₁) (L₂ := L₂) (h := h) m (k - m) r
    simpa only [← hk_eq] using hlin
  simp only [fourierDerivCoeff_def, hfreq, Complex.ofReal_add]
  ring

/-- `H¹ × H¹ → L²` product bound for any two Hermitian `H²` Fourier series on `periodicBox`:
`∫_Ω (f * g)² ≤ √(loomisSixConst) * (vol * ‖f‖_{H¹}²) * (vol * ‖g‖_{H¹}²)`. Proved via finite
`modeBox N` truncation and `integral_periodicBox_sq_mul_sq_of_h1`, requiring no `H⁴` regularity. -/
theorem integral_periodicBox_fourierEval_mul_sq_le_h1 {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a b : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (hb_herm : ∀ k, b (-k) = starRingEnd ℂ (b k))
    (ha2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2)
    (hb2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) :
    ∫ x in periodicBox L₁ L₂ h, (fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x) ^ 2 ≤
      Real.sqrt (loomisSixConst L₁ L₂ h) *
        ((boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2) *
         (boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖b k‖ ^ 2)) := by
  have hvol_nn : 0 ≤ boxVolume L₁ L₂ h := (boxVolume_pos hL₁ hL₂ hh).le
  have ha1 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) ha2
  have hb1 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k * ‖b k‖ ^ 2 :=
    summable_modeWeight_mono (by decide : 1 ≤ 2) hb2
  have ha_l1 : Summable fun k : Mode3 ↦ ‖a k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha2
  have hb_l1 : Summable fun k : Mode3 ↦ ‖b k‖ :=
    summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hb2
  let tr : ℕ → (Mode3 → ℂ) → Mode3 → ℂ := fun N c k ↦ if k ∈ modeBox N then c k else 0
  have htr_herm : ∀ (N : ℕ) {c : Mode3 → ℂ}, (∀ k, c (-k) = starRingEnd ℂ (c k)) →
      ∀ k, tr N c (-k) = starRingEnd ℂ (tr N c k) := fun N c hc k ↦ by
    dsimp only [tr]
    by_cases hk : k ∈ modeBox N
    · have hnk : -k ∈ modeBox N := neg_mem_modeBox hk
      simp only [hk, hnk, ↓reduceIte, hc k]
    · have hnk : -k ∉ modeBox N := fun h ↦ hk (by simpa using neg_mem_modeBox h)
      simp only [hk, hnk, ↓reduceIte, map_zero]
  have htr_h3 : ∀ (N : ℕ) (s : ℕ) (c : Mode3 → ℂ),
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖tr N c k‖ ^ 2 := fun N s c ↦ by
    refine summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ ?_
    simp [tr, hk]
  have htr_h1_le : ∀ (N : ℕ) {c : Mode3 → ℂ},
      (∀ k, c (-k) = starRingEnd ℂ (c k)) →
      (Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k * ‖c k‖ ^ 2) →
      (∫ x in periodicBox L₁ L₂ h, fourierEval L₁ L₂ h (tr N c) x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 0 (tr N c)) x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 1 (tr N c)) x ^ 2) +
        (∫ x in periodicBox L₁ L₂ h,
          fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h 2 (tr N c)) x ^ 2) ≤
        boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖c k‖ ^ 2 := by
    intro N c hc_herm hc1
    rw [setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh (htr_herm N hc_herm) (htr_h3 N 2 c),
      setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh 0 (htr_herm N hc_herm) (htr_h3 N 3 c),
      setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh 1 (htr_herm N hc_herm) (htr_h3 N 3 c),
      setIntegral_periodicBox_fourierDerivCoeff_sq hL₁ hL₂ hh 2 (htr_herm N hc_herm) (htr_h3 N 3 c)]
    have h0 : Summable fun k : Mode3 ↦ ‖tr N c k‖ ^ 2 :=
      summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [tr, hk]
    have hd : ∀ r : Fin 3, Summable fun k : Mode3 ↦ modeFreq L₁ L₂ h k r ^ 2 * ‖tr N c k‖ ^ 2 :=
      fun r ↦ summable_of_ne_finset_zero (s := modeBox N) fun k hk ↦ by simp [tr, hk]
    have hsum : (∑' k : Mode3, ‖tr N c k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 0 ^ 2 * ‖tr N c k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 1 ^ 2 * ‖tr N c k‖ ^ 2) +
        (∑' k : Mode3, modeFreq L₁ L₂ h k 2 ^ 2 * ‖tr N c k‖ ^ 2) =
        ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖tr N c k‖ ^ 2 := by
      rw [← h0.tsum_add (hd 0), ← (h0.add (hd 0)).tsum_add (hd 1),
        ← ((h0.add (hd 0)).add (hd 1)).tsum_add (hd 2)]
      refine tsum_congr fun k ↦ ?_
      rw [modeWeight_def, pow_one, modeFreqSq_def, Fin.sum_univ_three]; ring
    have hle : (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖tr N c k‖ ^ 2) ≤
        ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖c k‖ ^ 2 := by
      refine (htr_h3 N 1 c).tsum_le_tsum (fun k ↦ ?_) hc1
      dsimp only [tr]
      by_cases hk : k ∈ modeBox N
      · simp only [hk, ↓reduceIte, le_rfl]
      · simp only [hk, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]
        exact mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _)
    have hlhs : boxVolume L₁ L₂ h * (∑' k, ‖tr N c k‖ ^ 2) +
        boxVolume L₁ L₂ h * (∑' k, modeFreq L₁ L₂ h k 0 ^ 2 * ‖tr N c k‖ ^ 2) +
        boxVolume L₁ L₂ h * (∑' k, modeFreq L₁ L₂ h k 1 ^ 2 * ‖tr N c k‖ ^ 2) +
        boxVolume L₁ L₂ h * (∑' k, modeFreq L₁ L₂ h k 2 ^ 2 * ‖tr N c k‖ ^ 2) =
        boxVolume L₁ L₂ h * ∑' k, modeWeight L₁ L₂ h 1 k * ‖tr N c k‖ ^ 2 := by
      rw [← hsum]; ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hle hvol_nn
  let F1 : ℝ := boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2
  let G1 : ℝ := boxVolume L₁ L₂ h * ∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖b k‖ ^ 2
  have hF1_nn : 0 ≤ F1 := mul_nonneg hvol_nn (tsum_nonneg fun k ↦
    mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
  have hG1_nn : 0 ≤ G1 := mul_nonneg hvol_nn (tsum_nonneg fun k ↦
    mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))
  have hbound_N : ∀ N : ℕ,
      ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (tr N a) x * fourierEval L₁ L₂ h (tr N b) x) ^ 2 ≤
        Real.sqrt (loomisSixConst L₁ L₂ h) * (F1 * G1) := fun N ↦ by
    have hcont : ∀ (c : Mode3 → ℂ), (∀ k, c (-k) = starRingEnd ℂ (c k)) →
        Continuous (fourierEval L₁ L₂ h (tr N c)) ∧
        (∀ r : Fin 3, Continuous (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (tr N c)))) ∧
        (∀ r : Fin 3, ∀ x t,
          HasDerivAt (fun s ↦ fourierEval L₁ L₂ h (tr N c) (replaceCoord x r s))
            (fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h r (tr N c)) (replaceCoord x r t)) t) :=
      fun c hc ↦
        ⟨(fourierEval_props hL₁ hL₂ hh le_rfl (htr_herm N hc) (htr_h3 N 2 c)).2.1,
         fun r ↦ (fourierEval_props hL₁ hL₂ hh le_rfl
           (fourierDerivCoeff_herm r (htr_herm N hc))
           (summable_modeWeight_fourierDerivCoeff (s := 2) r (htr_h3 N 3 c))).2.1,
         fun r x t ↦ hasDerivAt_fourierEval_axis r
           (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (htr_h3 N 2 c))
           (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh
             (summable_modeWeight_fourierDerivCoeff (s := 2) r (htr_h3 N 3 c))) x t⟩
    have hca := hcont a ha_herm
    have hcb := hcont b hb_herm
    exact integral_periodicBox_sq_mul_sq_of_h1 hL₁ hL₂ hh hF1_nn hG1_nn
      hca.1 (hca.2.1 0) (hca.2.1 1) (hca.2.1 2)
      hcb.1 (hcb.2.1 0) (hcb.2.1 1) (hcb.2.1 2)
      (hca.2.2 0) (hca.2.2 1) (hca.2.2 2)
      (hcb.2.2 0) (hcb.2.2 1) (hcb.2.2 2)
      (htr_h1_le N ha_herm ha1) (htr_h1_le N hb_herm hb1)
  have htr_eval_eq : ∀ (N : ℕ) (c : Mode3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)),
      fourierEval L₁ L₂ h (tr N c) x =
        (∑ k ∈ modeBox N, c k * perMode L₁ L₂ h k x).re := fun N c x ↦ by
    rw [fourierEval_def, tsum_eq_sum (s := modeBox N) (fun k hk ↦ by simp [tr, hk])]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by simp [tr, hk]
  have htr_tendsto : ∀ {c : Mode3 → ℂ}, (Summable fun k : Mode3 ↦ ‖c k‖) →
      ∀ x : EuclideanSpace ℝ (Fin 3),
        Tendsto (fun N : ℕ ↦ fourierEval L₁ L₂ h (tr N c) x) atTop
          (𝓝 (fourierEval L₁ L₂ h c x)) := fun {c} hc_l1 x ↦ by
    have hsum : Summable fun k : Mode3 ↦ c k * perMode L₁ L₂ h k x :=
      Summable.of_norm_bounded hc_l1 fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    have ht := (Complex.continuous_re.tendsto _).comp (tendsto_sum_modeBox hsum)
    simpa only [Function.comp_def, ← htr_eval_eq, ← fourierEval_def] using ht
  have htr_abs_le : ∀ (N : ℕ) {c : Mode3 → ℂ}, (Summable fun k : Mode3 ↦ ‖c k‖) →
      ∀ x : EuclideanSpace ℝ (Fin 3), |fourierEval L₁ L₂ h (tr N c) x| ≤ ∑' k : Mode3, ‖c k‖ := by
    intro N c hc_l1 x
    rw [htr_eval_eq]
    calc |(∑ k ∈ modeBox N, c k * perMode L₁ L₂ h k x).re|
        ≤ ‖∑ k ∈ modeBox N, c k * perMode L₁ L₂ h k x‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ modeBox N, ‖c k * perMode L₁ L₂ h k x‖ := norm_sum_le _ _
      _ = ∑ k ∈ modeBox N, ‖c k‖ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_perMode, mul_one]
      _ ≤ ∑' k : Mode3, ‖c k‖ := hc_l1.sum_le_tsum (modeBox N) fun _ _ ↦ norm_nonneg _
  let Mbound : ℝ := ((∑' k : Mode3, ‖a k‖) * (∑' k : Mode3, ‖b k‖)) ^ 2
  have hint_tendsto : Tendsto
      (fun N : ℕ ↦ ∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h (tr N a) x * fourierEval L₁ L₂ h (tr N b) x) ^ 2) atTop
      (𝓝 (∫ x in periodicBox L₁ L₂ h,
        (fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Mbound) (fun N ↦ ?_)
      (integrableOn_const (hs := (volume_periodicBox_lt_top L₁ L₂ h).ne)) (fun N ↦ ?_) ?_
    · have hca := (fourierEval_props hL₁ hL₂ hh le_rfl (htr_herm N ha_herm) (htr_h3 N 2 a)).2.1
      have hcb := (fourierEval_props hL₁ hL₂ hh le_rfl (htr_herm N hb_herm) (htr_h3 N 2 b)).2.1
      exact ((hca.mul hcb).pow 2).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |fourierEval L₁ L₂ h (tr N a) x * fourierEval L₁ L₂ h (tr N b) x| ≤
          (∑' k : Mode3, ‖a k‖) * (∑' k : Mode3, ‖b k‖) := by
        rw [abs_mul]
        exact mul_le_mul (htr_abs_le N ha_l1 x) (htr_abs_le N hb_l1 x) (abs_nonneg _)
          (tsum_nonneg fun _ ↦ norm_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    · exact ae_of_all _ fun x ↦ ((htr_tendsto ha_l1 x).mul (htr_tendsto hb_l1 x)).pow 2
  exact le_of_tendsto hint_tendsto (Eventually.of_forall hbound_N)

/-- Spectral `L²` bound on a convolution `fourierConv a b` in terms of `H¹` norms of Hermitian `H²`
Fourier sequences `a, b`. -/
theorem tsum_sq_fourierConv_le_h1 {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a b : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (hb_herm : ∀ k, b (-k) = starRingEnd ℂ (b k))
    (ha2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2)
    (hb2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖b k‖ ^ 2) :
    Summable (fun k : Mode3 ↦ ‖fourierConv a b k‖ ^ 2) ∧
    (∑' k : Mode3, ‖fourierConv a b k‖ ^ 2) ≤
      boxVolume L₁ L₂ h * Real.sqrt (loomisSixConst L₁ L₂ h) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖b k‖ ^ 2) := by
  have hvol_pos := boxVolume_pos hL₁ hL₂ hh
  have hab2 : Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖fourierConv a b k‖ ^ 2 :=
    (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh ha2 hb2).1
  have hab0 : Summable fun k : Mode3 ↦ ‖fourierConv a b k‖ ^ 2 := by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 2) hab2
  refine ⟨hab0, ?_⟩
  have ha_l1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha2
  have hb_l1 := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh hb2
  have hpars := setIntegral_periodicBox_fourierEval_sq hL₁ hL₂ hh
    (fourierConv_herm ha_herm hb_herm) hab2
  have hfun : (fun x ↦ fourierEval L₁ L₂ h (fourierConv a b) x ^ 2) =
      fun x ↦ (fourierEval L₁ L₂ h a x * fourierEval L₁ L₂ h b x) ^ 2 :=
    funext fun x ↦ by rw [fourierEval_mul ha_herm hb_herm ha_l1 hb_l1 x]
  rw [hfun] at hpars
  have hbd := integral_periodicBox_fourierEval_mul_sq_le_h1 hL₁ hL₂ hh ha_herm hb_herm ha2 hb2
  rw [hpars] at hbd
  have hmul : boxVolume L₁ L₂ h * ∑' k : Mode3, ‖fourierConv a b k‖ ^ 2 ≤
      boxVolume L₁ L₂ h * (boxVolume L₁ L₂ h * Real.sqrt (loomisSixConst L₁ L₂ h) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖a k‖ ^ 2) *
        (∑' k : Mode3, modeWeight L₁ L₂ h 1 k * ‖b k‖ ^ 2)) := by
    linarith only [hbd]
  exact le_of_mul_le_mul_left hmul hvol_pos

/-- Exact Fourier-space `H³` integration-by-parts identity for the `∂_m`-weighted convection inner
product: using `fourierDerivCoeff_fourierConv_l2`, `tsum_convect3DCoeff_re_mul_conj_eq_zero`, and
Parseval, requiring only `a ∈ H³`. -/
theorem aniso_freqSq_convect_inner_eq_integral {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {a : Fin 3 → Mode3 → ℂ}
    (ha_herm : ∀ j k, a j (-k) = starRingEnd ℂ (a j k))
    (ha_div : ∀ k : Mode3, (modeFreq L₁ L₂ h k 0 : ℂ) * a 0 k +
      (modeFreq L₁ L₂ h k 1 : ℂ) * a 1 k + (modeFreq L₁ L₂ h k 2 : ℂ) * a 2 k = 0)
    (ha3 : ∀ j : Fin 3, Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 3 k * ‖a j k‖ ^ 2)
    (i m : Fin 3) :
    boxVolume L₁ L₂ h *
        (∑' k : Mode3, modeFreq L₁ L₂ h k m ^ 2 *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k *
            starRingEnd ℂ (a i k)).re) =
      ∑ j : Fin 3, ∫ x in periodicBox L₁ L₂ h,
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h m (a j)) x *
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h j (a i)) x *
        fourierEval L₁ L₂ h (fourierDerivCoeff L₁ L₂ h m (a i)) x := by
  have ha2 : ∀ j : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 2 k * ‖a j k‖ ^ 2 :=
    fun j ↦ summable_modeWeight_mono (by decide : 2 ≤ 3) (ha3 j)
  have ha0 : ∀ j : Fin 3, Summable fun k ↦ ‖a j k‖ ^ 2 := fun j ↦ by
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 3) (ha3 j)
  have ha_l1 : ∀ j : Fin 3, Summable fun k ↦ ‖a j k‖ :=
    fun j ↦ summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (ha2 j)
  have hda2 : ∀ (r j : Fin 3), Summable fun k ↦
      modeWeight L₁ L₂ h 2 k * ‖fourierDerivCoeff L₁ L₂ h r (a j) k‖ ^ 2 :=
    fun r j ↦ summable_modeWeight_fourierDerivCoeff (s := 2) r (ha3 j)
  have hda0 : ∀ (r j : Fin 3), Summable fun k ↦ ‖fourierDerivCoeff L₁ L₂ h r (a j) k‖ ^ 2 :=
    fun r j ↦ by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 2) (hda2 r j)
  have hd2a0 : ∀ (r s j : Fin 3), Summable fun k ↦
      ‖fourierDerivCoeff L₁ L₂ h r (fourierDerivCoeff L₁ L₂ h s (a j)) k‖ ^ 2 := fun r s j ↦ by
    have h1 := summable_modeWeight_fourierDerivCoeff (s := 1) r (hda2 s j)
    simpa only [modeWeight_def, pow_zero, one_mul] using
      summable_modeWeight_mono (Nat.zero_le 1) h1
  let dmi : Mode3 → ℂ := fourierDerivCoeff L₁ L₂ h m (a i)
  let c1 : Mode3 → ℂ := convect3DCoeff L₁ L₂ h
    (anisoHoriz (fun j ↦ fourierDerivCoeff L₁ L₂ h m (a j)))
    (fourierDerivCoeff L₁ L₂ h m (a 2)) (a i)
  let c2 : Mode3 → ℂ := convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) dmi
  have hleib : ∀ k : Mode3,
      fourierDerivCoeff L₁ L₂ h m (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k =
        c1 k + c2 k := fun k ↦ by
    have hf : ∀ j : Fin 3,
        fourierDerivCoeff L₁ L₂ h m
          (fourierConv (a j) (fourierDerivCoeff L₁ L₂ h j (a i))) k =
        fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
          (fourierDerivCoeff L₁ L₂ h j (a i)) k +
        fourierConv (a j)
          (fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h m (a i))) k := fun j ↦ by
      have hcomm : fourierDerivCoeff L₁ L₂ h m (fourierDerivCoeff L₁ L₂ h j (a i)) =
          fourierDerivCoeff L₁ L₂ h j (fourierDerivCoeff L₁ L₂ h m (a i)) := by
        ext n; simp only [fourierDerivCoeff_def]; ring
      rw [fourierDerivCoeff_fourierConv_l2 m (ha0 j) (hda0 j i) (hda0 m j) (hd2a0 m j i) k, hcomm]
    have hlin : fourierDerivCoeff L₁ L₂ h m
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k =
        fourierDerivCoeff L₁ L₂ h m (fourierConv (a 0) (fourierDerivCoeff L₁ L₂ h 0 (a i))) k +
        fourierDerivCoeff L₁ L₂ h m (fourierConv (a 1) (fourierDerivCoeff L₁ L₂ h 1 (a i))) k +
        fourierDerivCoeff L₁ L₂ h m (fourierConv (a 2) (fourierDerivCoeff L₁ L₂ h 2 (a i))) k := by
      simp only [fourierDerivCoeff_def, convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
      ring
    rw [hlin, hf 0, hf 1, hf 2]
    dsimp only [c1, c2, dmi]
    simp only [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one]
    ring
  have hfreq_ai : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖a i k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 3) k)) (sq_nonneg _)) (ha3 i)
  have hfreq_dmi : Summable fun k ↦ modeFreqSq L₁ L₂ h k * ‖dmi k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeFreqSq_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        ((show modeFreqSq L₁ L₂ h k ≤ modeWeight L₁ L₂ h 1 k by
          rw [modeWeight_def, pow_one]; linarith).trans
          (modeWeight_mono_order (by decide : 1 ≤ 2) k)) (sq_nonneg _)) (hda2 m i)
  have hc1_l2 : Summable fun k ↦ ‖c1 k‖ ^ 2 :=
    (convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (fun j ↦ hda2 m j.castSucc) (hda2 m 2) hfreq_ai).1
  have hc2_l2 : Summable fun k ↦ ‖c2 k‖ ^ 2 :=
    (convect3DCoeff_l2_bound_vel_h2 hL₁ hL₂ hh
      (fun j ↦ ha2 j.castSucc) (ha2 2) hfreq_dmi).1
  have hsum_c1 : Summable fun k ↦ (c1 k * starRingEnd ℂ (dmi k)).re := by
    refine Summable.of_norm_bounded ((hc1_l2.add (hda0 m i)).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(c1 k * starRingEnd ℂ (dmi k)).re| ≤ ‖c1 k‖ * ‖dmi k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    nlinarith [sq_nonneg (‖c1 k‖ - ‖dmi k‖)]
  have hsum_c2 : Summable fun k ↦ (c2 k * starRingEnd ℂ (dmi k)).re := by
    refine Summable.of_norm_bounded ((hc2_l2.add (hda0 m i)).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(c2 k * starRingEnd ℂ (dmi k)).re| ≤ ‖c2 k‖ * ‖dmi k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    nlinarith [sq_nonneg (‖c2 k‖ - ‖dmi k‖)]
  have hc2_zero : (∑' k : Mode3, (c2 k * starRingEnd ℂ (dmi k)).re) = 0 :=
    tsum_convect3DCoeff_re_mul_conj_eq_zero (fun j ↦ ha_herm j.castSucc) (ha_herm 2)
      ha_div (fun j ↦ ha_l1 j.castSucc) (ha_l1 2) (hda0 m i) hfreq_dmi
  have hpt : ∀ k : Mode3,
      modeFreq L₁ L₂ h k m ^ 2 *
        (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)).re =
      (c1 k * starRingEnd ℂ (dmi k)).re + (c2 k * starRingEnd ℂ (dmi k)).re := fun k ↦ by
    have hmul : fourierDerivCoeff L₁ L₂ h m
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i)) k * starRingEnd ℂ (dmi k) =
        ((modeFreq L₁ L₂ h k m ^ 2 : ℝ) : ℂ) *
          (convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)) := by
      dsimp only [dmi]
      simp only [fourierDerivCoeff_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination -((modeFreq L₁ L₂ h k m : ℂ) ^ 2 *
        convect3DCoeff L₁ L₂ h (anisoHoriz a) (a 2) (a i) k * starRingEnd ℂ (a i k)) * hI2
    have hre := congrArg Complex.re hmul
    rw [hleib k, add_mul, Complex.add_re, Complex.re_ofReal_mul] at hre
    exact hre.symm
  simp_rw [hpt]
  rw [hsum_c1.tsum_add hsum_c2, hc2_zero, add_zero]
  have hterm_h2 : ∀ j : Fin 3,
      Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
        ‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
          (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 := fun j ↦
    (summable_and_tsum_modeWeight_two_fourierConv hL₁ hL₂ hh (hda2 m j) (hda2 j i)).1
  have hterm_re : ∀ j : Fin 3,
      Summable fun k ↦ (fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
        (fourierDerivCoeff L₁ L₂ h j (a i)) k * starRingEnd ℂ (dmi k)).re := fun j ↦ by
    have hl2 : Summable fun k ↦ ‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
        (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ ^ 2 := by
      simpa only [modeWeight_def, pow_zero, one_mul] using
        summable_modeWeight_mono (Nat.zero_le 2) (hterm_h2 j)
    refine Summable.of_norm_bounded ((hl2.add (hda0 m i)).div_const 2) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : |(fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
        (fourierDerivCoeff L₁ L₂ h j (a i)) k * starRingEnd ℂ (dmi k)).re| ≤
        ‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
          (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ * ‖dmi k‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
    nlinarith [sq_nonneg (‖fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
      (fourierDerivCoeff L₁ L₂ h j (a i)) k‖ - ‖dmi k‖)]
  have hc1_split : (∑' k : Mode3, (c1 k * starRingEnd ℂ (dmi k)).re) =
      ∑ j : Fin 3, ∑' k : Mode3,
        (fourierConv (fourierDerivCoeff L₁ L₂ h m (a j))
          (fourierDerivCoeff L₁ L₂ h j (a i)) k * starRingEnd ℂ (dmi k)).re := by
    rw [Fin.sum_univ_three, ← (hterm_re 0).tsum_add (hterm_re 1),
      ← ((hterm_re 0).add (hterm_re 1)).tsum_add (hterm_re 2)]
    refine tsum_congr fun k ↦ ?_
    dsimp only [c1]
    simp only [convect3DCoeff_def, anisoHoriz_zero, anisoHoriz_one, add_mul, Complex.add_re]
  rw [hc1_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpars := (setIntegral_periodicBox_fourierEval_mul hL₁ hL₂ hh
    (fourierConv_herm (fourierDerivCoeff_herm m (ha_herm j)) (fourierDerivCoeff_herm j (ha_herm i)))
    (fourierDerivCoeff_herm m (ha_herm i)) (hterm_h2 j) (hda2 m i)).symm
  rw [hpars]
  refine setIntegral_congr_fun (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
  rw [← fourierEval_mul (fourierDerivCoeff_herm m (ha_herm j))
    (fourierDerivCoeff_herm j (ha_herm i))
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hda2 m j))
    (summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh (hda2 j i)) x]

end AnisoRegFourierTools

/-! ### 2. Weighted energy identity for `IsSpectralAnisoLocalSol` -/

section AnisoLocalWeightedEnergy

/-- $L^2$-in-time integrability of the spectral $H^1$ norm of `anisoModalRHS` for any local
spectral anisotropic solution on `[0, T]`. -/
theorem anisoLocalSol_rhs_h1_int {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a) (i : Fin 3) :
    IntegrableOn
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2)
      (Icc 0 T) volume := by
  let νmax : ℝ := max ν₁ (max ν₂ ν₃)
  let S : ℝ := sobolevConst L₁ L₂ h
  have hνmax_nn : 0 ≤ νmax := le_trans hν₁.le (le_max_left _ _)
  have hS_nn : 0 ≤ S := sobolevConst_nonneg L₁ L₂ h
  obtain ⟨B_raw, hB_raw⟩ := ha.h2_bdd
  let B : ℝ := max B_raw 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  let Ba : ℝ := (ε ^ 2)⁻¹ * B
  have hBa_nn : 0 ≤ Ba := by positivity
  have heps_lb : ∀ j : Fin 3, ε ^ 2 ≤ epsCompWeight ε j := fun j ↦ by
    fin_cases j
    · change ε ^ 2 ≤ epsCompWeight ε 0; rw [epsCompWeight_zero]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 1; rw [epsCompWeight_one]; nlinarith only [hε0, hε1]
    · change ε ^ 2 ≤ epsCompWeight ε 2; rw [epsCompWeight_two]
  have heps_ub : ∀ j : Fin 3, epsCompWeight ε j ≤ 1 := fun j ↦ by
    fin_cases j
    · change epsCompWeight ε 0 ≤ 1; rw [epsCompWeight_zero]
    · change epsCompWeight ε 1 ≤ 1; rw [epsCompWeight_one]
    · change epsCompWeight ε 2 ≤ 1; rw [epsCompWeight_two]; nlinarith only [hε0, hε1]
  have ha2_le : ∀ s ∈ Icc 0 T, ∀ j : Fin 3,
      (∑' k : Mode3, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2) ≤ Ba := fun s hs j ↦ by
    have h1 := Finset.single_le_sum
      (f := fun m ↦ epsCompWeight ε m * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s m k‖ ^ 2)
      (fun m _ ↦ mul_nonneg (epsCompWeight_nonneg ε m)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _)))
      (Finset.mem_univ j)
    have h2 : ε ^ 2 * ∑' k, modeWeight L₁ L₂ h 2 k * ‖a s j k‖ ^ 2 ≤ B :=
      (mul_le_mul_of_nonneg_right (heps_lb j)
        (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))).trans
        (h1.trans ((hB_raw s hs).trans (le_max_left _ _)))
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg ε))
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h3
  have hpos_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 < s := by
    have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs h0
    exact lt_of_le_of_ne hs.1 (Ne.symm h0)
  have hdom_sum : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      Summable fun k : Mode3 ↦ modeWeight L₁ L₂ h 1 k *
        ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae] with s hs hpos
    exact (anisoModalRHS_props hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      (ha.herm s hs) (ha.h3_pos s ⟨hpos, hs.2⟩)).2 i
  have hmeas : AEStronglyMeasurable
      (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 1 k *
        ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2)
      (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N s ↦ ∑ k ∈ modeBox N, modeWeight L₁ L₂ h 1 k *
        ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2) (fun N ↦ ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
        (((ha.rhs_int i k).aestronglyMeasurable.norm).pow 2).const_mul _
    · filter_upwards [hdom_sum] with s hs; exact tendsto_sum_modeBox hs
  let H3 : ℝ → ℝ := fun s ↦ ∑ m : Fin 3, ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s m k‖ ^ 2
  have hH3_int : IntegrableOn H3 (Icc 0 T) volume := by
    have hfun : H3 = ((fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s 0 k‖ ^ 2) +
        (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s 1 k‖ ^ 2)) +
        (fun s ↦ ∑' k : Mode3, modeWeight L₁ L₂ h 3 k * ‖a s 2 k‖ ^ 2) :=
      funext fun s ↦ Fin.sum_univ_three _
    rw [hfun]; exact ((ha.h3_int 0).add (ha.h3_int 1)).add (ha.h3_int 2)
  let C1 : ℝ := (ε ^ 2)⁻¹ * (9 * (νmax ^ 2 + γ ^ 2 + 36 * S * Ba))
  let C0 : ℝ := (ε ^ 2)⁻¹ * (324 * S * Ba ^ 2)
  have hdom_int : IntegrableOn (fun s ↦ C1 * H3 s + C0) (Icc 0 T) volume :=
    (hH3_int.const_mul C1).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
  refine hdom_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae] with s hs hpos
  rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦ mul_nonneg (modeWeight_pos 1 k).le (sq_nonneg _))]
  have hraw := fun j : Fin 3 ↦ anisoRawTerm_h1_bound (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hBa_nn
    (ha.h3_pos s ⟨hpos, hs.2⟩) (ha2_le s hs) j
  have hpt : ∀ k : Mode3,
      modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
        (ε ^ 2)⁻¹ * ∑ j : Fin 3,
          modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := fun k ↦ by
    have hler := leray3DEps_epsNorm_sq_le hL₁ hL₂ hh hε0 k
      (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k)
    have h1 : ε ^ 2 * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 ≤
        ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := by
      have hl1 := mul_le_mul_of_nonneg_right (heps_lb i)
        (sq_nonneg ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖)
      have hl2 := Finset.single_le_sum
        (f := fun j ↦ epsCompWeight ε j * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) j k‖ ^ 2)
        (fun j _ ↦ mul_nonneg (epsCompWeight_nonneg ε j) (sq_nonneg _)) (Finset.mem_univ i)
      have hr2 : (∑ j : Fin 3, epsCompWeight ε j *
            ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
          ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          have hm := mul_le_mul_of_nonneg_right (heps_ub j)
            (sq_nonneg ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖)
          linarith only [hm]
      exact hl1.trans (hl2.trans (hler.trans hr2))
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg ε))
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h2
      (modeWeight_pos (L₁ := L₁) (L₂ := L₂) (h := h) 1 k).le
    have hrhs : modeWeight L₁ L₂ h 1 k *
          ((ε ^ 2)⁻¹ * ∑ j : Fin 3, ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) =
        (ε ^ 2)⁻¹ * ∑ j : Fin 3,
          modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 := by
      rw [← mul_assoc, mul_comm (modeWeight L₁ L₂ h 1 k), mul_assoc, Finset.mul_sum]
    linarith only [h3, hrhs]
  have hsum_raw : Summable fun k : Mode3 ↦ (ε ^ 2)⁻¹ * ∑ j : Fin 3,
      modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2 :=
    (summable_sum fun j _ ↦ (hraw j).1).mul_left _
  have htsum_le := ((anisoModalRHS_props hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
    (ha.herm s hs) (ha.h3_pos s ⟨hpos, hs.2⟩)).2 i).tsum_le_tsum hpt hsum_raw
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun j _ ↦ (hraw j).1)] at htsum_le
  have hsum3 : (∑ j : Fin 3, ∑' k : Mode3,
      modeWeight L₁ L₂ h 1 k * ‖anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k‖ ^ 2) ≤
      9 * ((νmax ^ 2 + γ ^ 2 + 36 * S * Ba) * H3 s + 36 * S * Ba ^ 2) := by
    rw [Fin.sum_univ_three]
    linarith only [(hraw 0).2, (hraw 1).2, (hraw 2).2]
  have hmul := mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr (sq_nonneg ε))
  dsimp only [C1, C0]; linarith only [htsum_le, hmul]

/-- Unified weighted energy identity and dissipation-convection splitting for any
`IsSpectralAnisoLocalSol` and any non-negative Fourier multiplier `0 ≤ W k ≤ C_W * modeWeight 2 k`.
Covers all four regularity stages (`W = 1`, `horizFreqSq`, `ξ₂²`, `modeWeight 2`) at once. -/
theorem anisoLocalSol_weighted_energy_id {ν₁ ν₂ ν₃ γ L₁ L₂ h ε T C_W : ℝ}
    (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hν₃ : 0 < ν₃)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCW : 0 ≤ C_W)
    {W : Mode3 → ℝ} (hW_nn : ∀ k, 0 ≤ W k)
    (hW_le : ∀ k, W k ≤ C_W * modeWeight L₁ L₂ h 2 k)
    {a₀ : Fin 3 → Mode3 → ℂ} {a : ℝ → Fin 3 → Mode3 → ℂ}
    (ha : IsSpectralAnisoLocalSol ν₁ ν₂ ν₃ γ L₁ L₂ h ε T a₀ a) :
    let E : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, W k * ‖a t i k‖ ^ 2
    let D : ℝ → ℝ := fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2
    let νmin : ℝ := min ν₁ (min ν₂ ν₃)
    ContinuousOn E (Icc 0 T) ∧
    IntegrableOn D (Icc 0 T) volume ∧
    IntegrableOn (fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
        starRingEnd ℂ (a s i k)).re) (Icc 0 T) volume ∧
    (∀ t ∈ Icc 0 T, E t - E 0 = 2 * ∫ s in Ioo 0 t,
      ∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
          starRingEnd ℂ (a s i k)).re) ∧
    (∀ s ∈ Ioc 0 T,
      2 * (∑ i : Fin 3, epsCompWeight ε i *
        ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
          starRingEnd ℂ (a s i k)).re) ≤
        -2 * νmin * D s - 2 * ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, W k *
            (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re) := by
  intro E D νmin
  have hνmin_pos : 0 < νmin := lt_min hν₁ (lt_min hν₂ hν₃)
  have hpos_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), 0 < s := by
    have hne : ∀ᵐ s ∂volume, s ≠ (0 : ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton 0
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with s hs h0
    exact lt_of_le_of_ne hs.1 (Ne.symm h0)
  have haW : ∀ t ∈ Icc 0 T, ∀ i : Fin 3, Summable fun k : Mode3 ↦ W k * ‖a t i k‖ ^ 2 :=
    fun t ht i ↦ Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hW_nn k) (sq_nonneg _))
      (fun k ↦ by
        have h := mul_le_mul_of_nonneg_right (hW_le k) (sq_nonneg ‖a t i k‖)
        linarith only [h])
      ((ha.h2 t ht i).mul_left C_W)
  have hrhs_h1 := fun i : Fin 3 ↦ anisoLocalSol_rhs_h1_int hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1 ha i
  have hdom_i : ∀ i : Fin 3,
      (∀ᵐ s ∂volume.restrict (Icc 0 T),
        Summable fun k : Mode3 ↦ W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ *
          ‖a s i k‖) ∧
      IntegrableOn (fun s ↦ ∑' k : Mode3,
        W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖) (Icc 0 T) volume := by
    intro i
    have hpt : ∀ (s : ℝ) (k : Mode3),
        W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖ ≤
          (C_W / 2) * (modeWeight L₁ L₂ h 1 k *
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) := fun s k ↦ by
      have hsr : Real.sqrt (modeWeight L₁ L₂ h 1 k) * Real.sqrt (modeWeight L₁ L₂ h 3 k) =
          modeWeight L₁ L₂ h 2 k := by
        rw [← Real.sqrt_mul (modeWeight_pos 1 k).le]
        have heq : modeWeight L₁ L₂ h 1 k * modeWeight L₁ L₂ h 3 k =
            modeWeight L₁ L₂ h 2 k ^ 2 := by
          simp only [modeWeight_def]; ring
        rw [heq, Real.sqrt_sq (modeWeight_pos 2 k).le]
      have hsq := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
        ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ -
        Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖)
      have hexp : (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ -
            Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖) ^ 2 =
          modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 -
            2 * modeWeight L₁ L₂ h 2 k *
              ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖ := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le,
          Real.sq_sqrt (modeWeight_pos 3 k).le]
        calc modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 -
              2 * (Real.sqrt (modeWeight L₁ L₂ h 1 k) *
                ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖) *
              (Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖) +
              modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2
            = modeWeight L₁ L₂ h 1 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
              modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 -
              2 * (Real.sqrt (modeWeight L₁ L₂ h 1 k) * Real.sqrt (modeWeight L₁ L₂ h 3 k)) *
                ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖ := by ring
          _ = _ := by rw [hsr]
      have h1 : modeWeight L₁ L₂ h 2 k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ *
          ‖a s i k‖ ≤ (1 / 2 : ℝ) * (modeWeight L₁ L₂ h 1 k *
            ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) := by linarith only [hsq, hexp]
      have h2 := mul_le_mul_of_nonneg_right (hW_le k)
        (mul_nonneg (norm_nonneg (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k))
          (norm_nonneg (a s i k)))
      have h3 := mul_le_mul_of_nonneg_left h1 hCW
      linarith only [h2, h3]
    have hsum_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Summable fun k : Mode3 ↦ W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ *
          ‖a s i k‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae] with s hs hpos
      have hb1 := (anisoModalRHS_props (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
        (ha.herm s hs) (ha.h3_pos s ⟨hpos, hs.2⟩)).2 i
      exact Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW_nn k) (norm_nonneg _)) (norm_nonneg _)) (hpt s)
        ((hb1.add (ha.h3_pos s ⟨hpos, hs.2⟩ i)).mul_left (C_W / 2))
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖)
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ k ∈ modeBox N,
          W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖) (fun N ↦ ?_) ?_
      · exact Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          (((ha.rhs_int i k).aestronglyMeasurable.norm).const_mul (W k)).mul
            ((ha.cont i k).aestronglyMeasurable measurableSet_Icc).norm
      · filter_upwards [hsum_ae] with s hs; exact tendsto_sum_modeBox hs
    have hint : IntegrableOn
        (fun s ↦ ∑' k : Mode3, W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖)
        (Icc 0 T) volume := by
      refine (((hrhs_h1 i).add (ha.h3_int i)).const_mul (C_W / 2)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae, hsum_ae] with s hs hpos hsu
      rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦
        mul_nonneg (mul_nonneg (hW_nn k) (norm_nonneg _)) (norm_nonneg _))]
      have hb1 := (anisoModalRHS_props (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
        (ha.herm s hs) (ha.h3_pos s ⟨hpos, hs.2⟩)).2 i
      have hts := hsu.tsum_le_tsum (hpt s)
        ((hb1.add (ha.h3_pos s ⟨hpos, hs.2⟩ i)).mul_left (C_W / 2))
      rwa [tsum_mul_left, hb1.tsum_add (ha.h3_pos s ⟨hpos, hs.2⟩ i)] at hts
    exact ⟨hsum_ae, hint⟩
  have hwt := fun i : Fin 3 ↦ weighted_tsum_norm_sq_sub_eq hW_nn
    (a := fun t k ↦ a t i k) (b := fun s k ↦ anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k)
    (fun t ht ↦ haW t ht i) (ha.rhs_int i)
    (fun k t ht ↦ by rw [ha.init]; exact ha.eq_int t ht i k)
    (hdom_i i).1 (hdom_i i).2
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hfun : E = fun t ↦ epsCompWeight ε 0 * (∑' k, W k * ‖a t 0 k‖ ^ 2) +
        epsCompWeight ε 1 * (∑' k, W k * ‖a t 1 k‖ ^ 2) +
        epsCompWeight ε 2 * (∑' k, W k * ‖a t 2 k‖ ^ 2) :=
      funext fun t ↦ by dsimp only [E]; rw [Fin.sum_univ_three]
    rw [hfun]
    exact ((continuousOn_const.mul (hwt 0).1).add
      (continuousOn_const.mul (hwt 1).1)).add (continuousOn_const.mul (hwt 2).1)
  have hD_int_i : ∀ i : Fin 3, IntegrableOn
      (fun s ↦ ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) (Icc 0 T) volume := by
    intro i
    have hsum_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        Summable fun k : Mode3 ↦ W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae] with s hs hpos
      refine Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW_nn k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ ?_) ((ha.h3_pos s ⟨hpos, hs.2⟩ i).mul_left C_W)
      have h1 := mul_le_mul_of_nonneg_right (hW_le k)
        (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
      have h2 := mul_le_mul_of_nonneg_left (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) hCW
      have h3 : W k * modeFreqSq L₁ L₂ h k ≤ C_W * modeWeight L₁ L₂ h 3 k := by
        linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖a s i k‖)
      linarith only [h4]
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
        (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ k ∈ modeBox N, W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)
        (fun N ↦ ?_) ?_
      · exact Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          (((ha.cont i k).aestronglyMeasurable measurableSet_Icc).norm.pow 2).const_mul _
      · filter_upwards [hsum_ae] with s hs; exact tendsto_sum_modeBox hs
    refine ((ha.h3_int i).const_mul C_W).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hpos_ae, hsum_ae] with s hs hpos hsu
    rw [Real.norm_of_nonneg (tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (hW_nn k) (modeFreqSq_nonneg k)) (sq_nonneg _))]
    have hts := hsu.tsum_le_tsum (fun k ↦ by
      have h1 := mul_le_mul_of_nonneg_right (hW_le k)
        (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
      have h2 := mul_le_mul_of_nonneg_left (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) hCW
      have h3 : W k * modeFreqSq L₁ L₂ h k ≤ C_W * modeWeight L₁ L₂ h 3 k := by
        linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖a s i k‖)
      linarith only [h4]) ((ha.h3_pos s ⟨hpos, hs.2⟩ i).mul_left C_W)
    rwa [tsum_mul_left] at hts
  have hD_int : IntegrableOn D (Icc 0 T) volume := by
    have hfun : D = ((fun s ↦ epsCompWeight ε 0 *
            ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s 0 k‖ ^ 2) +
          (fun s ↦ epsCompWeight ε 1 *
            ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s 1 k‖ ^ 2)) +
        (fun s ↦ epsCompWeight ε 2 *
          ∑' k : Mode3, W k * modeFreqSq L₁ L₂ h k * ‖a s 2 k‖ ^ 2) :=
      funext fun s ↦ Fin.sum_univ_three _
    rw [hfun]
    exact (((hD_int_i 0).const_mul _).add ((hD_int_i 1).const_mul _)).add
      ((hD_int_i 2).const_mul _)
  have hF_int_i : ∀ i : Fin 3, IntegrableOn
      (fun s ↦ ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
        starRingEnd ℂ (a s i k)).re) (Icc 0 T) volume := by
    intro i
    have hterm_le : ∀ s k, |W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
        starRingEnd ℂ (a s i k)).re| ≤
        W k * ‖anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k‖ * ‖a s i k‖ := fun s k ↦ by
      rw [abs_mul, abs_of_nonneg (hW_nn k), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])) (hW_nn k)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
          starRingEnd ℂ (a s i k)).re) (volume.restrict (Icc 0 T)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ k ∈ modeBox N, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
          starRingEnd ℂ (a s i k)).re) (fun N ↦ ?_) ?_
      · exact Finset.aestronglyMeasurable_fun_sum (modeBox N) fun k _ ↦
          (Complex.continuous_re.comp_aestronglyMeasurable
            ((ha.rhs_int i k).aestronglyMeasurable.mul
              (Complex.continuous_conj.comp_aestronglyMeasurable
                ((ha.cont i k).aestronglyMeasurable measurableSet_Icc)))).const_mul (W k)
      · filter_upwards [(hdom_i i).1] with s hs
        exact tendsto_sum_modeBox (Summable.of_norm_bounded hs fun k ↦ by
          rw [Real.norm_eq_abs]; exact hterm_le s k)
    refine (hdom_i i).2.mono' hmeas ?_
    filter_upwards [(hdom_i i).1] with s hs
    have habs : Summable fun k ↦ ‖W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
        starRingEnd ℂ (a s i k)).re‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs]; exact hterm_le s k) hs
    exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum (fun k ↦ by
      rw [Real.norm_eq_abs]; exact hterm_le s k) hs)
  have hF_int : IntegrableOn (fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
      ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
        starRingEnd ℂ (a s i k)).re) (Icc 0 T) volume := by
    have hfun : (fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
            starRingEnd ℂ (a s i k)).re) =
        ((fun s ↦ epsCompWeight ε 0 * ∑' k : Mode3, W k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 0 k * starRingEnd ℂ (a s 0 k)).re) +
          (fun s ↦ epsCompWeight ε 1 * ∑' k : Mode3, W k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 1 k * starRingEnd ℂ (a s 1 k)).re)) +
        (fun s ↦ epsCompWeight ε 2 * ∑' k : Mode3, W k *
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 2 k * starRingEnd ℂ (a s 2 k)).re) :=
      funext fun s ↦ Fin.sum_univ_three _
    rw [hfun]
    exact (((hF_int_i 0).const_mul _).add ((hF_int_i 1).const_mul _)).add
      ((hF_int_i 2).const_mul _)
  refine ⟨hE_cont, hD_int, hF_int, fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · have hsub : Ioo 0 t ⊆ Icc 0 T := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have h0 := (hwt 0).2 t ht
    have h1 := (hwt 1).2 t ht
    have h2 := (hwt 2).2 t ht
    have hint_eq : (∫ s in Ioo 0 t, ∑ i : Fin 3, epsCompWeight ε i *
          ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
            starRingEnd ℂ (a s i k)).re) =
        epsCompWeight ε 0 * (∫ s in Ioo 0 t, ∑' k : Mode3, W k *
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 0 k * starRingEnd ℂ (a s 0 k)).re) +
        epsCompWeight ε 1 * (∫ s in Ioo 0 t, ∑' k : Mode3, W k *
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 1 k * starRingEnd ℂ (a s 1 k)).re) +
        epsCompWeight ε 2 * (∫ s in Ioo 0 t, ∑' k : Mode3, W k *
          (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 2 k * starRingEnd ℂ (a s 2 k)).re) := by
      have hi := fun i : Fin 3 ↦ ((hF_int_i i).mono_set hsub).const_mul (epsCompWeight ε i)
      have h01 : Integrable (fun s ↦
          epsCompWeight ε 0 * ∑' k : Mode3, W k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 0 k * starRingEnd ℂ (a s 0 k)).re +
          epsCompWeight ε 1 * ∑' k : Mode3, W k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 1 k * starRingEnd ℂ (a s 1 k)).re)
          (volume.restrict (Ioo 0 t)) := (hi 0).add (hi 1)
      have h012 : (fun s ↦ ∑ i : Fin 3, epsCompWeight ε i *
            ∑' k : Mode3, W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k *
              starRingEnd ℂ (a s i k)).re) =
          fun s ↦ (epsCompWeight ε 0 * ∑' k : Mode3, W k *
              (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 0 k * starRingEnd ℂ (a s 0 k)).re +
            epsCompWeight ε 1 * ∑' k : Mode3, W k *
              (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 1 k * starRingEnd ℂ (a s 1 k)).re) +
          epsCompWeight ε 2 * ∑' k : Mode3, W k *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) 2 k * starRingEnd ℂ (a s 2 k)).re :=
        funext fun s ↦ Fin.sum_univ_three _
      rw [h012, integral_add h01 (hi 2), integral_add (hi 0) (hi 1),
        integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [E]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hint_eq]
    linear_combination epsCompWeight ε 0 * h0 + epsCompWeight ε 1 * h1 + epsCompWeight ε 2 * h2
  · have hs_cc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have ha3 := ha.h3_pos s hs
    have ha2 := fun i ↦ ha.h2 s hs_cc i
    have hdiv := ha.div s hs_cc
    have hrhs_s := (anisoModalRHS_props (γ := γ) hν₁ hν₂ hν₃ hL₁ hL₂ hh hε0 hε1
      (ha.herm s hs_cc) ha3).2
    have hsr_k : ∀ k : Mode3, Real.sqrt (modeWeight L₁ L₂ h 1 k) *
        Real.sqrt (modeWeight L₁ L₂ h 3 k) = modeWeight L₁ L₂ h 2 k := fun k ↦ by
      rw [← Real.sqrt_mul (modeWeight_pos 1 k).le]
      have heq : modeWeight L₁ L₂ h 1 k * modeWeight L₁ L₂ h 3 k = modeWeight L₁ L₂ h 2 k ^ 2 := by
        simp only [modeWeight_def]; ring
      rw [heq, Real.sqrt_sq (modeWeight_pos 2 k).le]
    have hsum_pair : ∀ (i : Fin 3) {f : Mode3 → ℂ},
        (Summable fun k ↦ modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2) →
        Summable fun k ↦ W k * (f k * starRingEnd ℂ (a s i k)).re := fun i {f} hf1 ↦ by
      refine Summable.of_norm_bounded (((hf1.add (ha3 i)).mul_left (C_W / 2))) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_nn k)]
      have hre : |(f k * starRingEnd ℂ (a s i k)).re| ≤ ‖f k‖ * ‖a s i k‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
      have h1 : W k * |(f k * starRingEnd ℂ (a s i k)).re| ≤
          C_W * modeWeight L₁ L₂ h 2 k * (‖f k‖ * ‖a s i k‖) :=
        (mul_le_mul_of_nonneg_left hre (hW_nn k)).trans
          (mul_le_mul_of_nonneg_right (hW_le k) (by positivity))
      have hsq := sq_nonneg (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖f k‖ -
        Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖)
      have hexp : (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖f k‖ -
            Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖) ^ 2 =
          modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 + modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 -
            2 * modeWeight L₁ L₂ h 2 k * (‖f k‖ * ‖a s i k‖) := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (modeWeight_pos 1 k).le,
          Real.sq_sqrt (modeWeight_pos 3 k).le]
        calc modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 -
              2 * (Real.sqrt (modeWeight L₁ L₂ h 1 k) * ‖f k‖) *
                (Real.sqrt (modeWeight L₁ L₂ h 3 k) * ‖a s i k‖) +
              modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2
            = modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 + modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2 -
              2 * (Real.sqrt (modeWeight L₁ L₂ h 1 k) * Real.sqrt (modeWeight L₁ L₂ h 3 k)) *
                (‖f k‖ * ‖a s i k‖) := by ring
          _ = _ := by rw [hsr_k k]
      have h2 : modeWeight L₁ L₂ h 2 k * (‖f k‖ * ‖a s i k‖) ≤
          (1 / 2 : ℝ) * (modeWeight L₁ L₂ h 1 k * ‖f k‖ ^ 2 +
            modeWeight L₁ L₂ h 3 k * ‖a s i k‖ ^ 2) := by linarith only [hsq, hexp]
      have h3 := mul_le_mul_of_nonneg_left h2 hCW
      linarith only [h1, h3]
    have hsum_rhs : ∀ i : Fin 3, Summable fun k ↦
        W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re :=
      fun i ↦ hsum_pair i (hrhs_s i)
    have hconv_h1 : ∀ i : Fin 3, Summable fun k ↦ modeWeight L₁ L₂ h 1 k *
        ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 := fun i ↦ by
      have ha2_sum : Summable fun k ↦ modeWeight L₁ L₂ h 2 k *
          ‖convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k‖ ^ 2 :=
        (convect3DCoeff_h2_bound hL₁ hL₂ hh (fun j ↦ ha2 j.castSucc) (ha2 2) (ha3 i)).1
      exact summable_modeWeight_mono (by decide : 1 ≤ 2) ha2_sum
    have hsum_conv : ∀ i : Fin 3, Summable fun k ↦ W k *
        (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
          starRingEnd ℂ (a s i k)).re := fun i ↦ hsum_pair i (hconv_h1 i)
    have hsum_D : ∀ i : Fin 3, Summable fun k ↦ W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2 :=
      fun i ↦ Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (mul_nonneg (hW_nn k) (modeFreqSq_nonneg k)) (sq_nonneg _))
        (fun k ↦ by
          have h1 := mul_le_mul_of_nonneg_right (hW_le k)
            (modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k)
          have h2 := mul_le_mul_of_nonneg_left (modeFreqSq_mul_modeWeight_le L₁ L₂ h 2 k) hCW
          have h3 : W k * modeFreqSq L₁ L₂ h k ≤ C_W * modeWeight L₁ L₂ h 3 k := by
            linarith only [h1, h2]
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖a s i k‖)
          linarith only [h4]) ((ha3 i).mul_left C_W)
    have hmode : ∀ k : Mode3,
        ∑ i : Fin 3, epsCompWeight ε i *
          (W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) ≤
        -νmin * (∑ i : Fin 3, epsCompWeight ε i * (W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2)) -
          ∑ i : Fin 3, epsCompWeight ε i *
            (W k * (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re) := fun k ↦ by
      have hler := congrArg Complex.re
        (leray3DEps_epsInner_eq hε0.ne' k (fun j ↦ anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) j k)
          (fun j ↦ a s j k) (hdiv k))
      have hreal : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z ↦ by
        simp [Complex.mul_re]
      simp only [Complex.re_sum, mul_assoc, hreal] at hler
      have hcor := coriolis3DCoeff_epsInner_re_eq_zero γ ε (a s) k
      have hraw_id : (∑ i : Fin 3, epsCompWeight ε i *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) =
          -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k *
            (∑ i : Fin 3, epsCompWeight ε i * ‖a s i k‖ ^ 2) -
          ∑ i : Fin 3, epsCompWeight ε i *
            (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re := by
        have hl_eq : (∑ i : Fin 3, epsCompWeight ε i *
              (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) =
            ∑ i : Fin 3, epsCompWeight ε i *
              (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re := hler
        rw [hl_eq]
        have hterm : ∀ i : Fin 3,
            epsCompWeight ε i *
              (anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k)).re =
            -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * (epsCompWeight ε i * ‖a s i k‖ ^ 2) -
              epsCompWeight ε i * (coriolis3DCoeff γ (a s) i k * starRingEnd ℂ (a s i k)).re -
              epsCompWeight ε i *
                (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                  starRingEnd ℂ (a s i k)).re := fun i ↦ by
          have hv : (-(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s i k *
              starRingEnd ℂ (a s i k)).re =
              -anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k * ‖a s i k‖ ^ 2 := by
            rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
          have hsp : anisoRawTerm ν₁ ν₂ ν₃ γ L₁ L₂ h (a s) i k * starRingEnd ℂ (a s i k) =
              -(anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k : ℂ) * a s i k * starRingEnd ℂ (a s i k) -
                coriolis3DCoeff γ (a s) i k * starRingEnd ℂ (a s i k) -
                convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
                  starRingEnd ℂ (a s i k) := by
            simp only [anisoRawTerm_apply]; ring
          rw [hsp, Complex.sub_re, Complex.sub_re, hv]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hcor, sub_zero]
      have hvisc_ge : νmin * modeFreqSq L₁ L₂ h k ≤ anisoViscCoeff ν₁ ν₂ ν₃ L₁ L₂ h k :=
        min_mul_modeFreqSq_le_anisoViscCoeff L₁ L₂ h k
      have hnn_norm : 0 ≤ ∑ i : Fin 3, epsCompWeight ε i * ‖a s i k‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (epsCompWeight_nonneg ε i) (sq_nonneg _)
      have hmulW := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hvisc_ge hnn_norm) (hW_nn k)
      have hlW : ∑ i : Fin 3, epsCompWeight ε i *
            (W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) =
          W k * ∑ i : Fin 3, epsCompWeight ε i *
            (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hcW : ∑ i : Fin 3, epsCompWeight ε i *
            (W k * (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re) =
          W k * ∑ i : Fin 3, epsCompWeight ε i *
            (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
              starRingEnd ℂ (a s i k)).re := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdW : ∑ i : Fin 3, epsCompWeight ε i * (W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) =
          W k * modeFreqSq L₁ L₂ h k * ∑ i : Fin 3, epsCompWeight ε i * ‖a s i k‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hlW, hraw_id, hcW, hdW]; linarith only [hmulW]
    have hL_sum : Summable fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
        (W k * (anisoModalRHS ν₁ ν₂ ν₃ γ L₁ L₂ h ε (a s) i k * starRingEnd ℂ (a s i k)).re) :=
      summable_sum fun i _ ↦ (hsum_rhs i).mul_left _
    have hD_sum : Summable fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
        (W k * modeFreqSq L₁ L₂ h k * ‖a s i k‖ ^ 2) :=
      summable_sum fun i _ ↦ (hsum_D i).mul_left _
    have hC_sum : Summable fun k : Mode3 ↦ ∑ i : Fin 3, epsCompWeight ε i *
        (W k * (convect3DCoeff L₁ L₂ h (anisoHoriz (a s)) (a s 2) (a s i) k *
          starRingEnd ℂ (a s i k)).re) :=
      summable_sum fun i _ ↦ (hsum_conv i).mul_left _
    have hts := hL_sum.tsum_le_tsum hmode ((hD_sum.mul_left (-νmin)).sub hC_sum)
    rw [(hD_sum.mul_left (-νmin)).tsum_sub hC_sum, tsum_mul_left,
      Summable.tsum_finsetSum (fun i _ ↦ (hsum_rhs i).mul_left _),
      Summable.tsum_finsetSum (fun i _ ↦ (hsum_D i).mul_left _),
      Summable.tsum_finsetSum (fun i _ ↦ (hsum_conv i).mul_left _)] at hts
    simp_rw [tsum_mul_left] at hts
    dsimp only [D]; linarith only [hts]

end AnisoLocalWeightedEnergy

end TauCeti.PDE

end

end
