module

public import PaperLib.Probability.SteinMethod.ExchangeablePair.SizeBias

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Goldstein–Rinott Size-Bias Normal Bounds and Kolmogorov Gaussian Smoothing

Refinements and consequences of discrete and continuous size-bias coupling inequalities:
the monotone `min 1 r` discrete size-bias Poisson total-variation and eventwise bounds,
continuous size-bias `L¹` integrability with second-moment and mean-increment identities,
the Goldstein–Rinott conditional-variance `1`-Wasserstein normal approximation bounds,
and the Kolmogorov-to-`W₁` standard Gaussian smoothing inequality.

## Main declarations

* `ProbabilityTheory.IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le_min`,
  `ProbabilityTheory.IsDiscreteSizeBiasCoupling.abs_measureReal_sub_poissonMeasure_le_min`:
  monotone discrete size-bias `min 1 r` Poisson bounds in total variation and on events.
* `ProbabilityTheory.IsSizeBiasCoupling.integrable_and_mul_integral_eq_sq`,
  `ProbabilityTheory.IsSizeBiasCoupling.integral_sub_eq_variance_div`,
  `ProbabilityTheory.IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le_of_variance`,
  `ProbabilityTheory.IsSizeBiasCoupling.`
  `wassersteinEDist_map_sub_div_gaussianReal_le_goldsteinRinott`:
  continuous size-bias `L¹` integrability, second-moment and mean-increment identities, and
  Goldstein–Rinott conditional-variance `W₁` normal approximation bounds.
* `ProbabilityTheory.abs_measureReal_Iic_sub_gaussianReal_le_two_mul_sqrt_wasserstein`:
  Kolmogorov-to-`W₁` standard Gaussian smoothing inequality.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Monotone Discrete Size-Bias Poisson Bounds and Goldstein–Rinott Normal Bounds -/

section GoldsteinRinottBounds

/-- **Monotone Discrete Size-Bias `min 1 r` Poisson Bound**: when `Ws ∈ L¹(P)` and
`Ws ≤ W + 1` `P`-almost surely, bounding `1 - exp (-r) ≤ min 1 r` gives
`tvDist (P.map W) (poissonMeasure r) ≤ 2 * min 1 r * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P`. -/
theorem IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le_min {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun x ↦ (Ws x : ℝ)) P)
    (hle : ∀ᵐ x ∂P, Ws x ≤ W x + 1) :
    let r : ℝ≥0 := Real.toNNReal (∫ x, (W x : ℝ) ∂P)
    tvDist (P.map W) (poissonMeasure r) ≤
      2 * min 1 (r : ℝ) * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P := by
  intro r
  have h1 := h.tvDist_map_poissonMeasure_le hWs_int
  dsimp only at h1
  have habs_eq : ∫ x, |(W x : ℝ) + 1 - (Ws x : ℝ)| ∂P =
      ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P :=
    integral_congr_ae (hle.mono fun x hx ↦ abs_of_nonneg (sub_nonneg.mpr (by
      have hcast : (Ws x : ℝ) ≤ (W x : ℝ) + 1 := by exact_mod_cast hx
      exact hcast)))
  have hint_nn : 0 ≤ ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P :=
    habs_eq ▸ integral_nonneg fun x ↦ abs_nonneg _
  have hmin : 1 - exp (-(r : ℝ)) ≤ min 1 (r : ℝ) :=
    le_min (by linarith [exp_pos (-(r : ℝ))]) (by linarith [add_one_le_exp (-(r : ℝ))])
  refine h1.trans ?_
  rw [habs_eq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin zero_le_two) hint_nn

private lemma abs_measureReal_sub_le_of_tvDist_le_two_mul {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (htv : tvDist μ ν ≤ 2 * c) {A : Set α} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ c := by
  have hetv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
    have h1 := ENNReal.ofReal_le_ofReal htv
    rw [tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h1
    exact h1
  have hdir1 : μ A ≤ ν A + ENNReal.ofReal c :=
    (etvDist_le_two_mul_iff (by simp)).mp hetv A hA
  have hetv_symm : etvDist ν μ ≤ 2 * ENNReal.ofReal c := by
    have htv_symm : tvDist ν μ ≤ 2 * c := (tvDist_comm ν μ).trans_le htv
    have h1 := ENNReal.ofReal_le_ofReal htv_symm
    rw [tvDist, ENNReal.ofReal_toReal (etvDist_ne_top ν μ),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h1
    exact h1
  have hdir2 : ν A ≤ μ A + ENNReal.ofReal c :=
    (etvDist_le_two_mul_iff (by simp)).mp hetv_symm A hA
  have hr1 : μ.real A ≤ ν.real A + c := by
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top ν A, ENNReal.ofReal_ne_top⟩) hdir1
    rwa [ENNReal.toReal_add (measure_ne_top ν A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at ht
  have hr2 : ν.real A ≤ μ.real A + c := by
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ A, ENNReal.ofReal_ne_top⟩) hdir2
    rwa [ENNReal.toReal_add (measure_ne_top μ A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc] at ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Eventwise Monotone Discrete Size-Bias `min 1 r` Poisson Bound**: under the hypotheses of
`IsDiscreteSizeBiasCoupling.tvDist_map_poissonMeasure_le_min`, for every subset `A : Set ℕ`,
`|(P.map W).real A - (poissonMeasure r).real A| ≤`
`min 1 r * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P`. -/
theorem IsDiscreteSizeBiasCoupling.abs_measureReal_sub_poissonMeasure_le_min {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun x ↦ (Ws x : ℝ)) P)
    (hle : ∀ᵐ x ∂P, Ws x ≤ W x + 1) (A : Set ℕ) :
    let r : ℝ≥0 := Real.toNNReal (∫ x, (W x : ℝ) ∂P)
    |(P.map W).real A - (poissonMeasure r).real A| ≤
      min 1 (r : ℝ) * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P := by
  intro r
  have hW : Measurable W := (isDiscreteSizeBiasCoupling_iff.mp h).1
  have hprob_W : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have hint_nn : 0 ≤ ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P := by
    refine integral_nonneg_of_ae (hle.mono fun x hx ↦ sub_nonneg.mpr ?_)
    exact_mod_cast hx
  have hc_nn : 0 ≤ min 1 (r : ℝ) * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P :=
    mul_nonneg (le_min zero_le_one (NNReal.coe_nonneg r)) hint_nn
  have htv : tvDist (P.map W) (poissonMeasure r) ≤
      2 * (min 1 (r : ℝ) * ∫ x, ((W x : ℝ) + 1 - (Ws x : ℝ)) ∂P) := by
    simpa only [mul_assoc] using h.tvDist_map_poissonMeasure_le_min hWs_int hle
  exact abs_measureReal_sub_le_of_tvDist_le_two_mul hc_nn htv MeasurableSet.of_discrete

/-- Second-moment identity `(∫ x, Y x ∂P) * ∫ x, Ys x ∂P = ∫ x, Y x ^ 2 ∂P` and automatic
`L¹(P)` integrability of `Ys` for a continuous size-bias coupling with `Y ∈ L²(P)`. -/
theorem IsSizeBiasCoupling.integrable_and_mul_integral_eq_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Ys : Ω → ℝ}
    (h : IsSizeBiasCoupling P Y Ys) (hY2 : MemLp Y 2 P) :
    Integrable Ys P ∧ (∫ x, Y x ∂P) * ∫ x, Ys x ∂P = ∫ x, Y x ^ 2 ∂P := by
  rcases isSizeBiasCoupling_iff.mp h with ⟨hY, hYs, hY_nn, hY_int, hY_pos, hid⟩
  have hYs_nn : ∀ᵐ x ∂P, 0 ≤ Ys x := by
    let f0 : ℝ → ℝ := (Set.Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hf0_meas : Measurable f0 := measurable_const.indicator measurableSet_Iio
    have hf0_bdd : ∃ B, ∀ u, |f0 u| ≤ B :=
      ⟨1, fun u ↦ by dsimp only [f0]; by_cases hu : u < 0 <;> simp [hu]⟩
    have h0 := hid f0 hf0_meas hf0_bdd
    have hlhs0 : ∫ x, Y x * f0 (Y x) ∂P = 0 := integral_eq_zero_of_ae (hY_nn.mono fun x hx ↦ by
      dsimp only [f0, Pi.zero_apply]
      rw [indicator_of_notMem (notMem_Iio.mpr hx), mul_zero])
    rw [hlhs0, eq_comm, mul_eq_zero] at h0
    have hrhs0 : ∫ x, f0 (Ys x) ∂P = 0 := h0.resolve_left hY_pos.ne'
    have hind_eq : (fun x ↦ f0 (Ys x)) = (Ys ⁻¹' Set.Iio 0).indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun x ↦ by dsimp only [f0]; by_cases hx : Ys x < 0 <;> simp [hx]
    rw [hind_eq, integral_indicator_const _ (hYs measurableSet_Iio), smul_eq_mul, mul_one,
      Measure.real_def, ENNReal.toReal_eq_zero_iff] at hrhs0
    have hnull : P (Ys ⁻¹' Set.Iio 0) = 0 := hrhs0.resolve_right (measure_ne_top P _)
    rw [ae_iff]; simp only [not_le]; exact hnull
  let g : ℕ → ℝ → ℝ := fun N u ↦ min (max u 0) (N : ℝ)
  have hg_meas (N : ℕ) : Measurable (g N) :=
    (measurable_id.max measurable_const).min measurable_const
  have hg_nn (N : ℕ) (u : ℝ) : 0 ≤ g N u := le_min (le_max_right u 0) (Nat.cast_nonneg N)
  have hg_bdd (N : ℕ) : ∃ B, ∀ u, |g N u| ≤ B :=
    ⟨(N : ℝ), fun u ↦ by
      rw [abs_of_nonneg (hg_nn N u)]
      exact min_le_right _ _⟩
  have hstep (N : ℕ) : ∫ x, Y x * g N (Y x) ∂P = (∫ x, Y x ∂P) * ∫ x, g N (Ys x) ∂P :=
    hid (g N) (hg_meas N) (hg_bdd N)
  have hmono_Ys : Monotone (fun N x ↦ ENNReal.ofReal (g N (Ys x))) := fun _ _ hNM x ↦
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hNM))
  have hsup_Ys (x : Ω) : (⨆ N : ℕ, ENNReal.ofReal (g N (Ys x))) = ENNReal.ofReal (Ys x) := by
    refine le_antisymm (iSup_le fun N ↦ ?_) ?_
    · rcases le_total (Ys x) 0 with hx | hx
      · have hg0 : g N (Ys x) = 0 := by
          dsimp only [g]; rw [max_eq_right hx]; exact min_eq_left (Nat.cast_nonneg N)
        rw [hg0, ENNReal.ofReal_zero]; exact zero_le
      · exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans_eq (max_eq_left hx))
    · rcases le_total (Ys x) 0 with hx | hx
      · rw [ENNReal.ofReal_of_nonpos hx]; exact zero_le
      · obtain ⟨N, hN⟩ := exists_nat_ge (Ys x)
        refine le_trans (le_of_eq ?_)
          (le_iSup (fun N : ℕ ↦ ENNReal.ofReal (g N (Ys x))) N)
        dsimp only [g]; rw [max_eq_left hx, min_eq_left hN]
  have hmono_Y : Monotone (fun N x ↦ ENNReal.ofReal (Y x * g N (Y x))) := fun _ _ hNM x ↦ by
    rcases le_total (Y x) 0 with hx | hx
    · have hg0 (K : ℕ) : g K (Y x) = 0 := by
        dsimp only [g]; rw [max_eq_right hx]; exact min_eq_left (Nat.cast_nonneg K)
      simp only [hg0, mul_zero, le_refl]
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_min_left _ (Nat.cast_le.mpr hNM)) hx)
  have hsup_Y : ∀ᵐ x ∂P,
      (⨆ N : ℕ, ENNReal.ofReal (Y x * g N (Y x))) = ENNReal.ofReal (Y x ^ 2) := by
    refine hY_nn.mono fun x hx ↦ le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [sq]
      refine mul_le_mul_of_nonneg_left ?_ hx
      dsimp only [g]; rw [max_eq_left hx]; exact min_le_left _ _
    · obtain ⟨N, hN⟩ := exists_nat_ge (Y x)
      refine le_trans (le_of_eq ?_)
        (le_iSup (fun N : ℕ ↦ ENNReal.ofReal (Y x * g N (Y x))) N)
      dsimp only [g]; rw [max_eq_left hx, min_eq_left hN, sq]
  have hlint_step (N : ℕ) :
      (∫⁻ x, ENNReal.ofReal (Y x * g N (Y x)) ∂P) =
        ENNReal.ofReal (∫ x, Y x ∂P) * ∫⁻ x, ENNReal.ofReal (g N (Ys x)) ∂P := by
    have hgN_int : Integrable (fun x ↦ g N (Ys x)) P :=
      Integrable.of_bound ((hg_meas N).comp hYs).aestronglyMeasurable (N : ℝ)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn N (Ys x))]
          exact min_le_right _ _)
    have hYgN_int : Integrable (fun x ↦ Y x * g N (Y x)) P :=
      (hY_int.norm.const_mul (N : ℝ)).mono'
        (hY.mul ((hg_meas N).comp hY)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          have hg_abs : |g N (Y x)| ≤ (N : ℝ) := by
            rw [abs_of_nonneg (hg_nn N (Y x))]; exact min_le_right _ _
          exact mul_le_mul_of_nonneg_right hg_abs (abs_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal hYgN_int
        (hY_nn.mono fun x hx ↦ mul_nonneg hx (hg_nn N (Y x))),
      ← ofReal_integral_eq_lintegral_ofReal hgN_int
        (Eventually.of_forall fun x ↦ hg_nn N (Ys x)),
      ← ENNReal.ofReal_mul hY_pos.le, hstep N]
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂P =
      ENNReal.ofReal (∫ x, Y x ∂P) * ∫⁻ x, ENNReal.ofReal (Ys x) ∂P := by
    have hlhs_sup : ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂P =
        ∫⁻ x, (⨆ N : ℕ, ENNReal.ofReal (Y x * g N (Y x))) ∂P :=
      lintegral_congr_ae (hsup_Y.mono fun x hx ↦ hx.symm)
    simp_rw [← hsup_Ys]
    have hm1 (N : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (Y x * g N (Y x))) :=
      (hY.mul ((hg_meas N).comp hY)).ennreal_ofReal
    have hm2 (N : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (g N (Ys x))) :=
      ((hg_meas N).comp hYs).ennreal_ofReal
    rw [hlhs_sup, lintegral_iSup hm1 hmono_Y, lintegral_iSup hm2 hmono_Ys, ENNReal.mul_iSup]
    exact iSup_congr hlint_step
  have hYsq_lint : ∫⁻ x, ENNReal.ofReal (Y x ^ 2) ∂P = ENNReal.ofReal (∫ x, Y x ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hY2.integrable_sq
      (Eventually.of_forall fun x ↦ sq_nonneg _)).symm
  have hYs_fin : ∫⁻ x, ENNReal.ofReal (Ys x) ∂P < (⊤ : ℝ≥0∞) := by
    have hmul_lt : ENNReal.ofReal (∫ x, Y x ∂P) * ∫⁻ x, ENNReal.ofReal (Ys x) ∂P <
        (⊤ : ℝ≥0∞) := by
      rw [← hlint_eq, hYsq_lint]; exact ENNReal.ofReal_lt_top
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hY_pos).ne'] at hmul_lt
    exact lt_irrefl _ hmul_lt
  have hYs_int : Integrable Ys P :=
    ⟨hYs.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hYs_nn).mpr hYs_fin⟩
  refine ⟨hYs_int, ?_⟩
  have hYs_lint : ∫⁻ x, ENNReal.ofReal (Ys x) ∂P = ENNReal.ofReal (∫ x, Ys x ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hYs_int hYs_nn).symm
  rw [hYsq_lint, hYs_lint, ← ENNReal.ofReal_mul hY_pos.le] at hlint_eq
  have hnn_lhs : 0 ≤ ∫ x, Y x ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg _
  have hnn_rhs : 0 ≤ (∫ x, Y x ∂P) * ∫ x, Ys x ∂P :=
    mul_nonneg hY_pos.le (integral_nonneg_of_ae hYs_nn)
  have htoReal := congrArg ENNReal.toReal hlint_eq
  rwa [ENNReal.toReal_ofReal hnn_lhs, ENNReal.toReal_ofReal hnn_rhs, eq_comm] at htoReal

/-- Expected increment identity `∫ x, (Ys x - Y x) ∂P = variance Y P / ∫ x, Y x ∂P` for a
continuous size-bias coupling with `Y ∈ L²(P)`. -/
theorem IsSizeBiasCoupling.integral_sub_eq_variance_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Ys : Ω → ℝ}
    (h : IsSizeBiasCoupling P Y Ys) (hY2 : MemLp Y 2 P) :
    ∫ x, (Ys x - Y x) ∂P = variance Y P / ∫ x, Y x ∂P := by
  obtain ⟨hYs_int, hmul_sq⟩ := h.integrable_and_mul_integral_eq_sq hY2
  rcases isSizeBiasCoupling_iff.mp h with ⟨-, -, -, hY_int, hY_pos, -⟩
  rw [integral_sub hYs_int hY_int, variance_eq_sub hY2]
  have h2 : ∫ x, (Y ^ 2) x ∂P = ∫ x, Y x ^ 2 ∂P := rfl
  rw [h2]
  field_simp [hY_pos.ne']
  linarith

private lemma integral_abs_sub_le_sqrt_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ2 : MemLp Z 2 P)
    {c : ℝ} (hc : ∫ x, Z x ∂P = c) :
    ∫ x, |Z x - c| ∂P ≤ sqrt (variance Z P) := by
  have hint_abs : Integrable (fun x ↦ |Z x - c|) P :=
    ((hZ2.integrable one_le_two).sub (integrable_const c)).abs
  have hint_sq : Integrable (fun x ↦ (Z x - c) ^ 2) P :=
    (hZ2.sub (memLp_const c)).integrable_sq
  set s := sqrt (variance Z P)
  have hs_nn : 0 ≤ s := sqrt_nonneg _
  have hvar : variance Z P = ∫ x, (Z x - c) ^ 2 ∂P := by
    rw [variance_eq_integral hZ2.aemeasurable, hc]
  by_cases hs0 : s = 0
  · have hv0 : variance Z P = 0 := (sqrt_eq_zero (variance_nonneg Z P)).mp hs0
    have hae : ∀ᵐ x ∂P, Z x = c := by
      have hae0 := ae_eq_integral_of_variance_eq_zero hZ2 hv0
      rwa [hc] at hae0
    have hzero : ∫ x, |Z x - c| ∂P = 0 :=
      (integral_congr_ae (hae.mono fun x hx ↦ by rw [hx, sub_self, abs_zero])).trans
        (integral_zero Ω ℝ)
    linarith
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    have hs_sq : s ^ 2 = variance Z P := sq_sqrt (variance_nonneg Z P)
    have hpt (x : Ω) : |Z x - c| ≤ (s ^ 2 + (Z x - c) ^ 2) / (2 * s) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq : |Z x - c| ^ 2 = (Z x - c) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|Z x - c| - s)]
    calc ∫ x, |Z x - c| ∂P
        ≤ ∫ x, (s ^ 2 + (Z x - c) ^ 2) / (2 * s) ∂P :=
          integral_mono hint_abs
            (((integrable_const (s ^ 2)).add hint_sq).div_const (2 * s)) hpt
      _ = (s ^ 2 + variance Z P) / (2 * s) := by
          rw [integral_div, integral_add (integrable_const _) hint_sq, integral_const, hvar]
          simp [probReal_univ]
      _ = s := by rw [← hs_sq]; field_simp [hs_pos.ne']; ring

/-- **Goldstein–Rinott Conditional-Variance `W₁` Normal Bound**: variance-form corollary of
`IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le` bounding the conditional
regression defect by `√(variance (P[Ys - Y | m]) P)` via Cauchy–Schwarz. -/
theorem IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le_of_variance {Ω : Type*}
    {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Ys : Ω → ℝ} (h : IsSizeBiasCoupling P Y Ys) (hY2 : MemLp Y 2 P) (hYs2 : MemLp Ys 2 P)
    (hvar_pos : 0 < variance Y P) (hm : m ≤ m₀) (hYm : Measurable[m] Y) :
    let μY : ℝ := ∫ x, Y x ∂P
    let σ : ℝ := sqrt (variance Y P)
    let W : Ω → ℝ := fun x ↦ (Y x - μY) / σ
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((μY / variance Y P) * sqrt (2 / π) *
        sqrt (variance (P[fun y ↦ Ys y - Y y | m]) P) +
        (μY / σ ^ 3) * ∫ x, (Ys x - Y x) ^ 2 ∂P) := by
  intro μY σ W
  refine (h.wassersteinEDist_map_sub_div_gaussianReal_le hY2 hYs2 hvar_pos hm hYm).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hD2 : MemLp (P[fun y ↦ Ys y - Y y | m]) 2 P := (hYs2.sub hY2).condExp one_le_two
  have hD_mean : ∫ x, (P[fun y ↦ Ys y - Y y | m]) x ∂P = variance Y P / μY := by
    rw [integral_condExp hm]
    exact h.integral_sub_eq_variance_div hY2
  have hcs := integral_abs_sub_le_sqrt_variance hD2 hD_mean
  have hμY_pos : 0 < μY := (isSizeBiasCoupling_iff.mp h).2.2.2.2.1
  exact add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) le_rfl

/-- **Goldstein–Rinott `W₁` Normal Approximation Theorem**: symmetric-difference form of the
size-bias normal bound with `√(2 / π) ≤ 1` and `Y - Ys` increments. -/
theorem IsSizeBiasCoupling.wassersteinEDist_map_sub_div_gaussianReal_le_goldsteinRinott
    {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Ys : Ω → ℝ} (h : IsSizeBiasCoupling P Y Ys)
    (hY2 : MemLp Y 2 P) (hYs2 : MemLp Ys 2 P) (hvar_pos : 0 < variance Y P)
    (hm : m ≤ m₀) (hYm : Measurable[m] Y) :
    let μY : ℝ := ∫ x, Y x ∂P
    let σ : ℝ := sqrt (variance Y P)
    let W : Ω → ℝ := fun x ↦ (Y x - μY) / σ
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((μY / variance Y P) *
        sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P) +
        (μY / σ ^ 3) * ∫ x, (Y x - Ys x) ^ 2 ∂P) := by
  intro μY σ W
  refine (h.wassersteinEDist_map_sub_div_gaussianReal_le_of_variance
    hY2 hYs2 hvar_pos hm hYm).trans (ENNReal.ofReal_le_ofReal ?_)
  have hμY_pos : 0 < μY := (isSizeBiasCoupling_iff.mp h).2.2.2.2.1
  have hpi : sqrt (2 / π) ≤ 1 := by
    rw [← sqrt_one]
    exact sqrt_le_sqrt (div_le_one_of_le₀ Real.two_le_pi Real.pi_pos.le)
  have hcond : (P[fun y ↦ Ys y - Y y | m]) =ᵐ[P] fun x ↦ -(P[fun y ↦ Y y - Ys y | m]) x := by
    rw [show (fun y ↦ Ys y - Y y) = -(fun y ↦ Y y - Ys y) from funext fun y ↦ (neg_sub _ _).symm]
    exact condExp_neg (fun y ↦ Y y - Ys y) m
  have hvar_eq : variance (P[fun y ↦ Ys y - Y y | m]) P =
      variance (P[fun y ↦ Y y - Ys y | m]) P :=
    (variance_congr hcond).trans variance_fun_neg
  have hsq_eq : (fun x ↦ (Ys x - Y x) ^ 2) = fun x ↦ (Y x - Ys x) ^ 2 :=
    funext fun x ↦ sub_sq_comm (Ys x) (Y x)
  rw [hvar_eq, hsq_eq]
  have hfirst : (μY / variance Y P) * sqrt (2 / π) *
      sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P) ≤
      (μY / variance Y P) * sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P) := by
    calc (μY / variance Y P) * sqrt (2 / π) * sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P)
        ≤ (μY / variance Y P) * 1 * sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P) := by gcongr
      _ = (μY / variance Y P) * sqrt (variance (P[fun y ↦ Y y - Ys y | m]) P) := by ring
  exact add_le_add hfirst le_rfl

end GoldsteinRinottBounds

/-! ### 2. Kolmogorov-to-`W₁` Standard Gaussian Smoothing Inequality -/

section GaussianSmoothing

private lemma gaussianPDFReal_zero_one_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  rw [gaussianPDFReal_def]
  have hpi : 1 ≤ √(2 * π * ((1 : ℝ≥0) : ℝ)) := by
    rw [← sqrt_one]
    refine sqrt_le_sqrt ?_
    simp only [NNReal.coe_one, mul_one]
    linarith [Real.two_le_pi]
  have hinv : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
  have hexp : rexp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_mul hinv hexp (exp_pos _).le zero_le_one).trans_eq (one_mul 1)

private lemma gaussianReal_zero_one_real_Ioc_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Ioc a b) ≤ b - a := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  calc ∫ x in Set.Ioc a b, gaussianPDFReal 0 1 x
      ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          continuous_const.integrableOn_Ioc measurableSet_Ioc
          fun x _ ↦ gaussianPDFReal_zero_one_le_one x
    _ = b - a := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]

private lemma abs_integral_sub_integral_le_of_lipschitzWith_one
    {μ ν : Measure ℝ} {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hpos_dir : ∫ x, f x ∂μ - ∫ x, f x ∂ν ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h := ENNReal.toReal_mono hfin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf hμ hν)
    rcases le_total 0 (∫ x, f x ∂μ - ∫ x, f x ∂ν) with h0 | h0
    · rwa [ENNReal.toReal_ofReal h0] at h
    · exact h0.trans ENNReal.toReal_nonneg
  have hf_neg : LipschitzWith 1 (fun x ↦ -f x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show -f x - -f y = -(f x - f y) by ring, abs_neg, ← Real.dist_eq]
      exact hf.dist_le_mul x y
  have hneg_dir : -(∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤
      (TauCeti.wassersteinEDist 1 μ ν).toReal := by
    have h := ENNReal.toReal_mono hfin
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_neg hμ.neg hν.neg)
    simp only [integral_neg, sub_neg_eq_add, neg_add_eq_sub] at h
    rw [show ∫ x, f x ∂ν - ∫ x, f x ∂μ = -(∫ x, f x ∂μ - ∫ x, f x ∂ν) by ring] at h
    rcases le_total 0 (-(∫ x, f x ∂μ - ∫ x, f x ∂ν)) with h0 | h0
    · rwa [ENNReal.toReal_ofReal h0] at h
    · exact h0.trans ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith, hpos_dir⟩

/-- **Kolmogorov-to-`W₁` Standard Gaussian Smoothing Inequality**: for any Borel probability
measure `μ` on `ℝ` at finite `1`-Wasserstein distance from `gaussianReal 0 1` and every `u : ℝ`,
`|μ.real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic u)| ≤`
`2 * √((wassersteinEDist 1 μ (gaussianReal 0 1)).toReal)`. -/
theorem abs_measureReal_Iic_sub_gaussianReal_le_two_mul_sqrt_wasserstein {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hfin : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤)
    (u : ℝ) :
    |μ.real (Set.Iic u) - (gaussianReal 0 1).real (Set.Iic u)| ≤
      2 * sqrt (TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal := by
  set γ : Measure ℝ := gaussianReal 0 1
  set d : ℝ := (TauCeti.wassersteinEDist 1 μ γ).toReal
  have hd_nn : 0 ≤ d := ENNReal.toReal_nonneg
  have hstep (ε : ℝ) (hε : 0 < ε) :
      ε * |μ.real (Set.Iic u) - γ.real (Set.Iic u)| ≤ d + ε ^ 2 := by
    have hramp (v : ℝ) :
        ε * μ.real (Set.Iic v) ≤ ε * γ.real (Set.Iic (v + ε)) + d ∧
        ε * γ.real (Set.Iic v) ≤ ε * μ.real (Set.Iic (v + ε)) + d := by
      let f : ℝ → ℝ := fun t ↦ min ε (max 0 (v + ε - t))
      have hf_lip : LipschitzWith 1 f := by
        have hsub : LipschitzWith 1 (fun t : ℝ ↦ v + ε - t) :=
          LipschitzWith.of_dist_le_mul fun x y ↦ by
            rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
              show v + ε - x - (v + ε - y) = -(x - y) by ring, abs_neg]
        exact (hsub.const_max 0).const_min ε
      have hf_nn (t : ℝ) : 0 ≤ f t := le_min hε.le (le_max_left _ _)
      have hf_le (t : ℝ) : f t ≤ ε := min_le_left _ _
      have hf_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : Integrable f ρ :=
        Integrable.of_bound hf_lip.continuous.aestronglyMeasurable ε
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn t)]; exact hf_le t)
      have hdiff := abs_integral_sub_integral_le_of_lipschitzWith_one hf_lip
        (hf_int μ) (hf_int γ) hfin
      have hlo (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          ε * ρ.real (Set.Iic v) ≤ ∫ t, f t ∂ρ := by
        have hind_eq : ε * ρ.real (Set.Iic v) =
            ∫ t, (Set.Iic v).indicator (fun _ ↦ ε) t ∂ρ := by
          rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
        rw [hind_eq]
        refine integral_mono ((integrable_const ε).indicator measurableSet_Iic) (hf_int ρ)
          fun t ↦ ?_
        by_cases ht : t ≤ v
        · rw [indicator_of_mem (mem_Iic.mpr ht)]
          dsimp only [f]
          exact le_min le_rfl (le_trans (by linarith) (le_max_right _ _))
        · rw [indicator_of_notMem (notMem_Iic.mpr (lt_of_not_ge ht))]
          exact hf_nn t
      have hhi (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
          ∫ t, f t ∂ρ ≤ ε * ρ.real (Set.Iic (v + ε)) := by
        have hind_eq : ε * ρ.real (Set.Iic (v + ε)) =
            ∫ t, (Set.Iic (v + ε)).indicator (fun _ ↦ ε) t ∂ρ := by
          rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
        rw [hind_eq]
        refine integral_mono (hf_int ρ) ((integrable_const ε).indicator measurableSet_Iic)
          fun t ↦ ?_
        by_cases ht : t ≤ v + ε
        · rw [indicator_of_mem (mem_Iic.mpr ht)]
          exact hf_le t
        · rw [indicator_of_notMem (notMem_Iic.mpr (lt_of_not_ge ht))]
          dsimp only [f]
          rw [max_eq_left (by linarith)]
          exact (min_le_right _ _).trans le_rfl
      have h1 : ∫ t, f t ∂μ - ∫ t, f t ∂γ ≤ d := (abs_le.mp hdiff).2
      have h2 : ∫ t, f t ∂γ - ∫ t, f t ∂μ ≤ d := by linarith [(abs_le.mp hdiff).1]
      exact ⟨by linarith [hlo μ, hhi γ], by linarith [hlo γ, hhi μ]⟩
    have hγ_inc (a b : ℝ) (hab : a ≤ b) :
        γ.real (Set.Iic b) ≤ γ.real (Set.Iic a) + (b - a) := by
      have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := (Set.Iic_union_Ioc_eq_Iic hab).symm
      rw [hunion, measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith [gaussianReal_zero_one_real_Ioc_le hab]
    have hub : ε * μ.real (Set.Iic u) - ε * γ.real (Set.Iic u) ≤ d + ε ^ 2 := by
      have h1 := (hramp u).1
      have h2 := mul_le_mul_of_nonneg_left (hγ_inc u (u + ε) (by linarith)) hε.le
      nlinarith
    have hlb : ε * γ.real (Set.Iic u) - ε * μ.real (Set.Iic u) ≤ d + ε ^ 2 := by
      have h1 := (hramp (u - ε)).2
      rw [sub_add_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left (hγ_inc (u - ε) u (by linarith)) hε.le
      nlinarith
    have hmul_abs : |ε * (μ.real (Set.Iic u) - γ.real (Set.Iic u))| ≤ d + ε ^ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_pos hε] at hmul_abs
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rw [← hd0, sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hstep ε hε
    rw [← hd0, zero_add, sq] at h1
    rw [zero_add]
    exact le_of_mul_le_mul_left h1 hε
  · have hε_pos : 0 < sqrt d := sqrt_pos.mpr hd_pos
    have h1 := hstep (sqrt d) hε_pos
    rw [sq_sqrt hd_pos.le] at h1
    have h2 : sqrt d * |μ.real (Set.Iic u) - γ.real (Set.Iic u)| ≤
        sqrt d * (2 * sqrt d) := by
      calc sqrt d * |μ.real (Set.Iic u) - γ.real (Set.Iic u)|
          ≤ d + d := h1
        _ = 2 * (sqrt d * sqrt d) := by rw [mul_self_sqrt hd_pos.le]; ring
        _ = sqrt d * (2 * sqrt d) := by ring
    exact le_of_mul_le_mul_left h2 hε_pos

end GaussianSmoothing

end ProbabilityTheory
