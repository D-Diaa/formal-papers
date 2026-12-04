module

public import PaperLib.Probability.SingularSPDE.KpzColeHopf.WalshIntegral

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Predictability Criteria for Periodic Walsh Integrands

Approximation theorems identifying elementary $L^2(\mu)$-adapted rectangles and continuous adapted
space-time fields weighted by singular $L^2$ kernels inside `torusWalshPredictableSubspace`.

## Main declarations

* `isTorusPredictableWalshIntegrand_rect_memLp_two`, `walsh_rect_eq_memLp_two`.
* `isTorusPredictableWalshIntegrand_of_continuous_mul`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UnitAddTorus
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.KpzColeHopf

section PrivateHelpers

private lemma abs_clamp_le (n : ℕ) (x : ℝ) : |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ |x| := by
  rcases le_total x (n : ℝ) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-(n : ℝ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonpos (h2.trans (by linarith))]
      linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -(n : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by linarith)]
    exact h1

private lemma abs_clamp_le_nat (n : ℕ) (x : ℝ) : |max (-(n : ℝ)) (min (n : ℝ) x)| ≤ (n : ℝ) := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma sq_sub_le_four_sq {a b : ℝ} (h : |a| ≤ |b|) : (a - b) ^ 2 ≤ 4 * b ^ 2 := by
  have hab : |a - b| ≤ 2 * |b| := (abs_sub a b).trans (by linarith)
  nlinarith [sq_abs (a - b), sq_abs b, abs_nonneg (a - b), abs_nonneg b]

private lemma tendsto_toLp_of_integral_sq_tendsto {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {Hn : ℕ → α → ℝ} {H : α → ℝ} (hHn : ∀ n, MemLp (Hn n) 2 ν) (hH : MemLp H 2 ν)
    (htend : Tendsto (fun n ↦ ∫ a, (Hn n a - H a) ^ 2 ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hHn n).toLp (Hn n)) atTop (𝓝 (hH.toLp H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ n, ‖(hHn n).toLp (Hn n) - hH.toLp H‖ ^ 2 =
      ∫ a, (Hn n a - H a) ^ 2 ∂ν := fun n ↦ by
    have hsub : MemLp (fun a ↦ Hn n a - H a) 2 ν := (hHn n).sub hH
    have heq : (hHn n).toLp (Hn n) - hH.toLp H = hsub.toLp (fun a ↦ Hn n a - H a) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub ((hHn n).toLp (Hn n)) (hH.toLp H),
        (hHn n).coeFn_toLp, hH.coeFn_toLp, hsub.coeFn_toLp] with a hs h1 h2 h3
      rw [hs, Pi.sub_apply, h1, h2, h3]
    rw [heq, norm_sq_toLp_eq_integral_sq hsub]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend
  simpa only [Real.sqrt_zero] using hsqrt.congr fun n ↦ by
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

end PrivateHelpers

section RectMemLpTwo

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem isTorusPredictableWalshIntegrand_rect_memLp_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))))
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    IsTorusPredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) := by
  let H : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ :=
    fun p ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0
  have hH_lp : MemLp H 2 ((torusSpaceTimeMeasure 1).prod μ) := memLp_rectProd a b hφ hY2
  refine ⟨hH_lp, ?_⟩
  let Yn : ℕ → Ω → ℝ := fun n om ↦ max (-(n : ℝ)) (min (n : ℝ) (Y om))
  let Hn : ℕ → (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun n p ↦
    if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Yn n p.2 else 0
  have hYn_m : ∀ n, Measurable[ℱ a] (Yn n) := fun n ↦
    measurable_const.max (measurable_const.min hYm)
  have hYn_b : ∀ n, MemLp (Yn n) ⊤ μ := fun n ↦
    memLp_top_of_bound ((hYn_m n).mono (ℱ.le a) le_rfl).aestronglyMeasurable (n : ℝ)
      (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact abs_clamp_le_nat n (Y om))
  have hHn_lp : ∀ n, MemLp (Hn n) 2 ((torusSpaceTimeMeasure 1).prod μ) := fun n ↦
    memLp_rectProd a b hφ ((hYn_b n).mono_exponent le_top)
  have hHn_mem : ∀ n, (hHn_lp n).toLp (Hn n) ∈ torusWalshPredictableSubspace μ ℱ T := fun n ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨a, b, φ, Yn n, hHn_lp n,
      ha, hab, hbT, hφ, hYn_m n, hYn_b n, rfl⟩))
  have hsq_tend : Tendsto (fun n ↦
      ∫ p, (Hn n p - H p) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ)) atTop (𝓝 0) := by
    let bound : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦ 4 * (H p) ^ 2
    have hdom : Integrable bound ((torusSpaceTimeMeasure 1).prod μ) :=
      (hH_lp.integrable_sq).const_mul 4
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) bound
      (fun n ↦ ((hHn_lp n).sub hH_lp).integrable_sq.aestronglyMeasurable) hdom
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.sub_apply, Hn, H, bound]
        by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b
        · simp only [hp, and_self, ↓reduceIte]
          refine sq_sub_le_four_sq ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_clamp_le n (Y p.2)) (abs_nonneg _)
        · simp [hp])
      (.of_forall fun p ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |Y p.2|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hleN : |Y p.2| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
        have hYn_eq : Yn n p.2 = Y p.2 := by
          rw [abs_le] at hleN
          simp [Yn, min_eq_right hleN.2, max_eq_right hleN.1]
        simp [Hn, H, hYn_eq])
  have htend := tendsto_toLp_of_integral_sq_tendsto hHn_lp hH_lp hsq_tend
  exact (Submodule.isClosed_topologicalClosure _ :
      IsClosed (torusWalshPredictableSubspace μ ℱ T : Set _)).mem_of_tendsto
    htend (Eventually.of_forall hHn_mem)

/-- Action of any Walsh integral on an elementary predictable rectangle with an $L^2(\mu)$ adapted
coefficient. -/
theorem walsh_rect_eq_memLp_two {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × UnitAddTorus (Fin 1) → ℝ) → Ω → ℝ}
    {J : (ℝ × UnitAddTorus (Fin 1) → Ω → ℝ) → Ω → ℝ}
    (hJ : IsTorusWalshIntegralFor μ ℱ T W J)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    {φ : UnitAddTorus (Fin 1) → ℝ} (hφ : MemLp φ 2 (volume : Measure (UnitAddTorus (Fin 1))))
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 μ) :
    J (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) =ᵐ[μ]
      fun om ↦ Y om * W (rectKernel a b φ) om := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let Yn : ℕ → Ω → ℝ := fun n om ↦ max (-(n : ℝ)) (min (n : ℝ) (Y om))
  let H : ℝ × UnitAddTorus (Fin 1) → Ω → ℝ :=
    fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0
  let Hn : ℕ → ℝ × UnitAddTorus (Fin 1) → Ω → ℝ :=
    fun n z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Yn n om else 0
  have hH := isTorusPredictableWalshIntegrand_rect_memLp_two ha hab hbT hφ hYm hY2
  have hYn_m : ∀ n, Measurable[ℱ a] (Yn n) := fun n ↦
    measurable_const.max (measurable_const.min hYm)
  have hYn_b : ∀ n, MemLp (Yn n) ⊤ μ := fun n ↦
    memLp_top_of_bound ((hYn_m n).mono (ℱ.le a) le_rfl).aestronglyMeasurable (n : ℝ)
      (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact abs_clamp_le_nat n (Y om))
  have hHn : ∀ n, IsTorusPredictableWalshIntegrand μ ℱ T (Hn n) := fun n ↦
    isTorusPredictableWalshIntegrand_rect_memLp_two ha hab hbT hφ (hYn_m n)
      ((hYn_b n).mono_exponent le_top)
  have hdiff_tend : Tendsto (fun n ↦ ∫ om, (J H om - Yn n om * W (rectKernel a b φ) om) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have heq_n : ∀ n, ∫ om, (J H om - Yn n om * W (rectKernel a b φ) om) ^ 2 ∂μ =
        ∫ p, (H p.1 p.2 - Hn n p.1 p.2) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ) := fun n ↦ by
      have hae : (fun om ↦ (J H om - Yn n om * W (rectKernel a b φ) om) ^ 2) =ᵐ[μ]
          fun om ↦ (J (H - Hn n) om) ^ 2 := by
        filter_upwards [walsh_map_sub hJ hH (hHn n),
          hJ.rect_eq a b ha hab hbT φ hφ (Yn n) (hYn_m n) (hYn_b n)] with om hsub hrect
        rw [hsub, Pi.sub_apply]
        change (J H om - Yn n om * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) om) ^ 2 =
          (J H om - J (Hn n) om) ^ 2
        rw [hrect]
      rw [integral_congr_ae hae, (hJ.isometry (H - Hn n)
        (isTorusPredictableWalshIntegrand_sub hH (hHn n))).2.2]
      rfl
    simp_rw [heq_n]
    let bound : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦ 4 * (H p.1 p.2) ^ 2
    have hdom : Integrable bound ((torusSpaceTimeMeasure 1).prod μ) :=
      (hH.choose.integrable_sq).const_mul 4
    simpa using tendsto_integral_of_dominated_convergence
      (F := fun n p ↦ (H p.1 p.2 - Hn n p.1 p.2) ^ 2) (f := fun _ ↦ (0 : ℝ)) bound
      (fun n ↦ ((hH.choose.sub (hHn n).choose).integrable_sq.aestronglyMeasurable.congr
        (.of_forall fun _ ↦ rfl))) hdom
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [H, Hn, bound]
        by_cases hp : a < p.1.1 ∧ p.1.1 ≤ b
        · simp only [hp, and_self, ↓reduceIte]
          have hsub : (φ p.1.2 * Y p.2 - φ p.1.2 * Yn n p.2) ^ 2 =
              (φ p.1.2 * Yn n p.2 - φ p.1.2 * Y p.2) ^ 2 := by ring
          rw [hsub]
          refine sq_sub_le_four_sq ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_clamp_le n (Y p.2)) (abs_nonneg _)
        · simp [hp])
      (.of_forall fun p ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |Y p.2|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hleN : |Y p.2| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
        have hYn_eq : Yn n p.2 = Y p.2 := by
          rw [abs_le] at hleN; simp [Yn, min_eq_right hleN.2, max_eq_right hleN.1]
        simp [H, Hn, hYn_eq])
  have hlim_zero : ∫ om, |J H om - Y om * W (rectKernel a b φ) om| ∂μ = 0 := by
    have hfatou : ∫⁻ om, ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2) ∂μ ≤ 0 := by
      have hpw : ∀ om, Tendsto (fun n ↦
          ENNReal.ofReal ((J H om - Yn n om * W (rectKernel a b φ) om) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2))) := fun om ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |Y om|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hleN : |Y om| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
        rw [abs_le] at hleN
        simp [Yn, min_eq_right hleN.2, max_eq_right hleN.1]
      have hli : ∀ om, ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2) =
          liminf (fun n ↦ ENNReal.ofReal ((J H om - Yn n om * W (rectKernel a b φ) om) ^ 2))
            atTop := fun om ↦ (hpw om).liminf_eq.symm
      calc ∫⁻ om, ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2) ∂μ
          = ∫⁻ om, liminf (fun n ↦
              ENNReal.ofReal ((J H om - Yn n om * W (rectKernel a b φ) om) ^ 2)) atTop ∂μ := by
            simp_rw [← hli]
        _ ≤ liminf (fun n ↦ ∫⁻ om,
              ENNReal.ofReal ((J H om - Yn n om * W (rectKernel a b φ) om) ^ 2) ∂μ) atTop :=
            lintegral_liminf_le' fun n ↦
              (((((hJ.isometry H hH).1.aestronglyMeasurable).sub
                (((hYn_b n).fun_mul (hJ.whiteNoise.memLp_two _) :
                  MemLp _ 2 μ).aestronglyMeasurable)).pow 2
                ).aemeasurable.ennreal_ofReal)
        _ = 0 := by
            have hconv : ∀ n, ∫⁻ om,
                ENNReal.ofReal ((J H om - Yn n om * W (rectKernel a b φ) om) ^ 2) ∂μ =
                ENNReal.ofReal (∫ om, (J H om - Yn n om * W (rectKernel a b φ) om) ^ 2 ∂μ) :=
              fun n ↦ (ofReal_integral_eq_lintegral_ofReal
                (((hJ.isometry H hH).1.sub ((hYn_b n).fun_mul
                  (hJ.whiteNoise.memLp_two _))).integrable_sq)
                (.of_forall fun _ ↦ sq_nonneg _)).symm
            simp_rw [hconv]
            have htl := (ENNReal.continuous_ofReal.tendsto 0).comp hdiff_tend
            simpa [Function.comp_def] using htl.liminf_eq
    have hsq_ae : (fun om ↦ ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2)) =ᵐ[μ]
        0 := by
      have hae_meas : AEMeasurable
          (fun om ↦ ENNReal.ofReal ((J H om - Y om * W (rectKernel a b φ) om) ^ 2)) μ :=
        (((hJ.isometry H hH).1.aestronglyMeasurable.sub
          (hY2.aestronglyMeasurable.mul
            (hJ.whiteNoise.memLp_two _).aestronglyMeasurable)).pow 2).aemeasurable.ennreal_ofReal
      exact (lintegral_eq_zero_iff' hae_meas).mp (nonpos_iff_eq_zero.mp hfatou)
    have h0_ae : (fun om ↦ |J H om - Y om * W (rectKernel a b φ) om|) =ᵐ[μ] 0 := by
      filter_upwards [hsq_ae] with om hom
      have hsq0 : (J H om - Y om * W (rectKernel a b φ) om) ^ 2 ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp hom
      have heq0 : J H om - Y om * W (rectKernel a b φ) om = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      simp [heq0]
    simpa using integral_congr_ae h0_ae
  have hint_abs : Integrable (fun om ↦ |J H om - Y om * W (rectKernel a b φ) om|) μ :=
    (((hJ.isometry H hH).1.integrable one_le_two).sub
      (hY2.integrable_mul (hJ.whiteNoise.memLp_two _))).norm
  have hzero_ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_abs).mp hlim_zero
  filter_upwards [hzero_ae] with om hom
  exact sub_eq_zero.mp (abs_eq_zero.mp hom)

end RectMemLpTwo

section ContinuousPredictability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma isTorusPredictableWalshIntegrand_bounded_continuous {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 < s) (hsT : s ≤ T)
    {g : ℝ × UnitAddTorus (Fin 1) → ℝ} (hg : ContinuousOn g (Icc 0 s ×ˢ univ))
    {w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hw_ad : ∀ (r : Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)),
      Measurable[ℱ r.1] fun om ↦ w om (r, x))
    {C : ℝ} (hC : 0 ≤ C) (hw_bd : ∀ om z, |w om z| ≤ C) :
    IsTorusPredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if h : 0 < z.1 ∧ z.1 ≤ s then
        g z * w om (⟨z.1, ⟨h.1.le, h.2.trans hsT⟩⟩, z.2) else 0) := by
  let H : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦
    if h : 0 < p.1.1 ∧ p.1.1 ≤ s then
      g p.1 * w p.2 (⟨p.1.1, ⟨h.1.le, h.2.trans hsT⟩⟩, p.1.2) else 0
  have hcomp_g : ∃ M ≥ (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) s ×ˢ (univ : Set (UnitAddTorus (Fin 1))),
      |g z| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦
      le_trans (by simpa [Real.norm_eq_abs] using hM z hz) (le_max_left _ _)⟩
  obtain ⟨M, hM0, hMg⟩ := hcomp_g
  have hH_bd : ∀ p : (ℝ × UnitAddTorus (Fin 1)) × Ω, |H p| ≤
      if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0 := fun p ↦ by
    dsimp only [H]
    by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ s
    · simp only [hp, and_self, ↓reduceDIte, ↓reduceIte, abs_mul]
      exact mul_le_mul (hMg p.1 ⟨⟨hp.1.le, hp.2⟩, mem_univ _⟩) (hw_bd _ _) (abs_nonneg _) hM0
    · simp [hp]
  let tPt : ℕ → ℕ → ℝ := fun n j ↦ (j : ℝ) * s / (n + 1 : ℝ)
  let xPt : ℕ → ℕ → UnitAddTorus (Fin 1) :=
    fun n k ↦ fun _ ↦ (((k : ℝ) / (n + 1 : ℝ) : ℝ) : AddCircle (1 : ℝ))
  let xCell : ℕ → ℕ → Set (UnitAddTorus (Fin 1)) := fun n k ↦
    {x | (k : ℝ) / (n + 1 : ℝ) ≤ torusLift x 0 ∧ torusLift x 0 < ((k : ℝ) + 1) / (n + 1 : ℝ)}
  have hxCell_meas : ∀ n k, MeasurableSet (xCell n k) := fun n k ↦ by
    have hlift_m : Measurable (fun x : UnitAddTorus (Fin 1) ↦ torusLift x 0) := by
      have hfun : (fun x : UnitAddTorus (Fin 1) ↦ torusLift x 0) =
          fun x ↦ ((AddCircle.measurableEquivIco (1 : ℝ) 0 (x 0) : Ico (0 : ℝ) (0 + 1)) : ℝ) := by
        ext x; exact torusLift_apply x 0
      rw [hfun]
      exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable).comp
        (measurable_pi_apply 0)
    exact (measurableSet_le measurable_const hlift_m).inter
      (measurableSet_lt hlift_m measurable_const)
  have htPt_le : ∀ n (j : Fin (n + 1)), 0 ≤ tPt n j.1 ∧ tPt n j.1 ≤ s := fun n j ↦ by
    refine ⟨by dsimp only [tPt]; positivity, ?_⟩
    dsimp only [tPt]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have hj : (j.1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast j.2.le
    nlinarith
  have htPt_succ_le : ∀ n (j : Fin (n + 1)), tPt n j.1 ≤ tPt n (j.1 + 1) ∧
      tPt n (j.1 + 1) ≤ s := fun n j ↦ by
    dsimp only [tPt]
    refine ⟨div_le_div_of_nonneg_right (by push_cast; nlinarith) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt j.2
    nlinarith
  let Hn : ℕ → (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun n p ↦
    ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
      if tPt n j.1 < p.1.1 ∧ p.1.1 ≤ tPt n (j.1 + 1) then
        ((xCell n k.1).indicator (fun _ ↦ g (tPt n j.1, xPt n k.1)) p.1.2) *
          w p.2 (⟨tPt n j.1, ⟨(htPt_le n j).1, (htPt_le n j).2.trans hsT⟩⟩, xPt n k.1)
      else 0
  have hHn_mem : ∀ n, ∃ hlp : MemLp (Hn n) 2 ((torusSpaceTimeMeasure 1).prod μ),
      hlp.toLp (Hn n) ∈ torusWalshPredictableSubspace μ ℱ T := fun n ↦ by
    have hterm : ∀ (j k : Fin (n + 1)),
        ∃ hlp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
          if tPt n j.1 < p.1.1 ∧ p.1.1 ≤ tPt n (j.1 + 1) then
            ((xCell n k.1).indicator (fun _ ↦ g (tPt n j.1, xPt n k.1)) p.1.2) *
              w p.2 (⟨tPt n j.1, ⟨(htPt_le n j).1, (htPt_le n j).2.trans hsT⟩⟩, xPt n k.1)
          else 0) 2 ((torusSpaceTimeMeasure 1).prod μ),
        hlp.toLp _ ∈ torusWalshPredictableSubspace μ ℱ T := fun j k ↦ by
      have hφ : MemLp ((xCell n k.1).indicator fun _ ↦ g (tPt n j.1, xPt n k.1)) 2
          (volume : Measure (UnitAddTorus (Fin 1))) :=
        memLp_indicator_const 2 (hxCell_meas n k.1).nullMeasurableSet _
          (Or.inr (measure_ne_top _ _))
      have hYm := hw_ad ⟨tPt n j.1, ⟨(htPt_le n j).1, (htPt_le n j).2.trans hsT⟩⟩ (xPt n k.1)
      have hYb : MemLp (fun om ↦
          w om (⟨tPt n j.1, ⟨(htPt_le n j).1, (htPt_le n j).2.trans hsT⟩⟩, xPt n k.1)) ⊤ μ :=
        memLp_top_of_bound (hYm.mono (ℱ.le _) le_rfl).aestronglyMeasurable C
          (.of_forall fun om ↦ by rw [Real.norm_eq_abs]; exact hw_bd om _)
      have hlp := memLp_rectProd (tPt n j.1) (tPt n (j.1 + 1)) hφ (hYb.mono_exponent le_top)
      exact ⟨hlp, Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨tPt n j.1,
        tPt n (j.1 + 1), _, _, hlp, (htPt_le n j).1, (htPt_succ_le n j).1,
        (htPt_succ_le n j).2.trans hsT, hφ, hYm, hYb, rfl⟩))⟩
    choose hlp_t hmem_t using hterm
    have hsum_lp : MemLp (Hn n) 2 ((torusSpaceTimeMeasure 1).prod μ) :=
      memLp_finsetSum _ fun j _ ↦ memLp_finsetSum _ fun k _ ↦ hlp_t j k
    refine ⟨hsum_lp, ?_⟩
    have heq : hsum_lp.toLp (Hn n) = ∑ j : Fin (n + 1), ∑ k : Fin (n + 1), (hlp_t j k).toLp _ := by
      apply Lp.ext
      have h1 := Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (n + 1)))
        (fun j ↦ ∑ k : Fin (n + 1), (hlp_t j k).toLp _)
      have h2 : ∀ j : Fin (n + 1), (∑ k : Fin (n + 1), (hlp_t j k).toLp _ :
          Lp ℝ 2 ((torusSpaceTimeMeasure 1).prod μ)) =ᵐ[(torusSpaceTimeMeasure 1).prod μ]
          ∑ k : Fin (n + 1), ((hlp_t j k).toLp _ : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ) :=
        fun j ↦ Lp.coeFn_finsetSum Finset.univ (fun k ↦ (hlp_t j k).toLp _)
      filter_upwards [hsum_lp.coeFn_toLp, h1, ae_all_iff.mpr h2,
        ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ (hlp_t j k).coeFn_toLp] with p hp hs1 hs2 ht
      rw [hp, hs1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hs2 j, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (ht j k).symm
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun k _ ↦ hmem_t j k
  have hHn_eval : ∀ n p, Hn n p =
      if h : 0 < p.1.1 ∧ p.1.1 ≤ s then
        let j₀ : ℕ := min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1)
        let k₀ : ℕ := min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊
        g (tPt n j₀, xPt n k₀) *
          w p.2 (⟨tPt n j₀, ⟨by dsimp only [tPt]; positivity, by
            dsimp only [tPt]
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
            have : (j₀ : ℝ) ≤ (n + 1 : ℝ) := by
              have hle : j₀ ≤ n := min_le_left _ _
              exact_mod_cast hle.trans (Nat.le_succ n)
            nlinarith [hsT]⟩⟩, xPt n k₀)
      else 0 := fun n p ↦ by
    dsimp only [Hn]
    by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ s
    · simp only [hp, and_self, ↓reduceDIte]
      have hp1 : 0 < p.1.1 := hp.1
      have hceil_pos : 1 ≤ Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
      have hceil_le : Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) ≤ n + 1 :=
        Nat.ceil_le.mpr (by
          have hmul : (n + 1 : ℝ) * (p.1.1 / s) ≤ (n + 1 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hs0).mpr hp.2) (by positivity)
          push_cast; linarith)
      let j₀ : Fin (n + 1) := ⟨Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1, by omega⟩
      have hj₀_val : j₀.1 = min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) :=
        (min_eq_right (by omega)).symm
      have hj₀_in : tPt n j₀.1 < p.1.1 ∧ p.1.1 ≤ tPt n (j₀.1 + 1) := by
        dsimp only [tPt, j₀]
        have h1 : (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) <
            (n + 1 : ℝ) * (p.1.1 / s) :=
          Nat.lt_ceil.mp (by omega : Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 <
            Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)))
        have h2 : (n + 1 : ℝ) * (p.1.1 / s) ≤
            (((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 + 1 : ℕ) : ℝ)) := by
          rw [Nat.sub_add_cancel hceil_pos]; exact Nat.le_ceil _
        constructor
        · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          have : ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) * s <
              ((n + 1 : ℝ) * (p.1.1 / s)) * s := mul_lt_mul_of_pos_right h1 hs0
          have hs' : ((n + 1 : ℝ) * (p.1.1 / s)) * s = p.1.1 * (n + 1 : ℝ) := by
            field_simp [hs0.ne']
          linarith
        · rw [le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          have : ((n + 1 : ℝ) * (p.1.1 / s)) * s ≤
              (((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 + 1 : ℕ) : ℝ)) * s :=
            mul_le_mul_of_nonneg_right h2 hs0.le
          have hs' : ((n + 1 : ℝ) * (p.1.1 / s)) * s = p.1.1 * (n + 1 : ℝ) := by
            field_simp [hs0.ne']
          linarith
      have hlift_mem : torusLift p.1.2 0 ∈ Ico (0 : ℝ) 1 := by
        simpa [torusLift_apply] using (AddCircle.equivIco (1 : ℝ) 0 (p.1.2 0)).2
      have hprod_nn : 0 ≤ (n + 1 : ℝ) * torusLift p.1.2 0 :=
        mul_nonneg (by positivity) hlift_mem.1
      have hfl_lt : ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ < n + 1 := by
        rw [Nat.floor_lt hprod_nn]
        have : (n + 1 : ℝ) * torusLift p.1.2 0 < (n + 1 : ℝ) * 1 :=
          mul_lt_mul_of_pos_left hlift_mem.2 (by positivity)
        simpa using this
      let k₀ : Fin (n + 1) := ⟨⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊, hfl_lt⟩
      have hk₀_val : k₀.1 = min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ :=
        (min_eq_right (Nat.le_of_lt_succ hfl_lt)).symm
      have hk₀_in : p.1.2 ∈ xCell n k₀.1 := by
        refine ⟨?_, ?_⟩
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          have h := Nat.floor_le hprod_nn
          dsimp only [k₀]; linarith
        · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
          have h := Nat.lt_floor_add_one ((n + 1 : ℝ) * torusLift p.1.2 0)
          dsimp only [k₀]; linarith
      rw [Finset.sum_eq_single j₀, Finset.sum_eq_single k₀]
      · simp only [hj₀_in, and_self, ↓reduceIte, Set.indicator_of_mem hk₀_in]
        congr 1
        · rw [hj₀_val, hk₀_val]
        · congr 1
          exact Prod.ext (Subtype.ext (congrArg (tPt n) hj₀_val)) (congrArg (xPt n) hk₀_val)
      · intro k _ hkne
        have hnot : p.1.2 ∉ xCell n k.1 := fun hk ↦ hkne <| Fin.ext <| by
          have h1 : (k.1 : ℝ) < (k₀.1 : ℝ) + 1 := by
            have := hk.1.trans_lt hk₀_in.2
            exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp this
          have h2 : (k₀.1 : ℝ) < (k.1 : ℝ) + 1 := by
            have := hk₀_in.1.trans_lt hk.2
            exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp this
          have h1' : k.1 < k₀.1 + 1 := by exact_mod_cast h1
          have h2' : k₀.1 < k.1 + 1 := by exact_mod_cast h2
          omega
        simp [hj₀_in, Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ k₀) h
      · intro j _ hjne
        have hnot : ¬ (tPt n j.1 < p.1.1 ∧ p.1.1 ≤ tPt n (j.1 + 1)) := fun hj ↦
          hjne <| Fin.ext <| by
          have h1 : tPt n j.1 < tPt n (j₀.1 + 1) := hj.1.trans_le hj₀_in.2
          have h2 : tPt n j₀.1 < tPt n (j.1 + 1) := hj₀_in.1.trans_le hj.2
          dsimp only [tPt] at h1 h2
          have h1' : (j.1 : ℝ) < (j₀.1 : ℝ) + 1 := by
            have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp h1
            have := lt_of_mul_lt_mul_right this hs0.le
            exact_mod_cast this
          have h2' : (j₀.1 : ℝ) < (j.1 : ℝ) + 1 := by
            have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp h2
            have := lt_of_mul_lt_mul_right this hs0.le
            exact_mod_cast this
          have h1'' : j.1 < j₀.1 + 1 := by exact_mod_cast h1'
          have h2'' : j₀.1 < j.1 + 1 := by exact_mod_cast h2'
          omega
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · simp only [hp, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ (tPt n j.1 < p.1.1 ∧ p.1.1 ≤ tPt n (j.1 + 1)) := fun h ↦
        hp ⟨lt_of_le_of_lt (htPt_le n j).1 h.1, h.2.trans (htPt_succ_le n j).2⟩
      simp [hnot]
  have hHn_tend_pw : ∀ p : (ℝ × UnitAddTorus (Fin 1)) × Ω,
      Tendsto (fun n ↦ Hn n p) atTop (𝓝 (H p)) := fun p ↦ by
    simp_rw [hHn_eval]
    by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ s
    · simp only [hp, and_self, ↓reduceDIte, H]
      have hp1 : 0 < p.1.1 := hp.1
      let tSeq : ℕ → ℝ := fun n ↦ tPt n (min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1))
      let xSeq : ℕ → UnitAddTorus (Fin 1) :=
        fun n ↦ xPt n (min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊)
      have ht_tend : Tendsto tSeq atTop (𝓝 p.1.1) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (s / ε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hceil_pos : 1 ≤ Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
        have hceil_le : Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) ≤ n + 1 :=
          Nat.ceil_le.mpr (by
            have hmul : (n + 1 : ℝ) * (p.1.1 / s) ≤ (n + 1 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one hs0).mpr hp.2) (by positivity)
            push_cast; linarith)
        have hmin : min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) =
            Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 := min_eq_right (by omega)
        have h1 : ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) <
            (n + 1 : ℝ) * (p.1.1 / s) :=
          Nat.lt_ceil.mp (by omega : Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 <
            Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)))
        have h2 : (n + 1 : ℝ) * (p.1.1 / s) ≤
            ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) + 1 := by
          have : ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 + 1 : ℕ) : ℝ) =
              ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [← this, Nat.sub_add_cancel hceil_pos]; exact Nat.le_ceil _
        rw [Real.dist_eq, abs_lt]
        have hn1 : (0 : ℝ) < n + 1 := by positivity
        have hs_eps : s / (n + 1 : ℝ) < ε := by
          rw [div_lt_iff₀ hn1]
          have : s / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
          have := (div_lt_iff₀ hε).mp this
          linarith
        have hts_eq : tSeq n =
            ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) * s / (n + 1 : ℝ) := by
          dsimp only [tSeq, tPt]; rw [hmin]
        rw [hts_eq]
        constructor
        · have : p.1.1 - s / (n + 1 : ℝ) ≤
              ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) * s / (n + 1 : ℝ) := by
            rw [le_div_iff₀ hn1]
            have hmul := mul_le_mul_of_nonneg_right h2 hs0.le
            have hs' : ((n + 1 : ℝ) * (p.1.1 / s)) * s = p.1.1 * (n + 1 : ℝ) := by
              field_simp [hs0.ne']
            have hsub : (p.1.1 - s / (n + 1 : ℝ)) * (n + 1 : ℝ) = p.1.1 * (n + 1 : ℝ) - s := by
              field_simp [hn1.ne']
            linarith
          linarith
        · have : ((Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1 : ℕ) : ℝ) * s / (n + 1 : ℝ) <
              p.1.1 := by
            rw [div_lt_iff₀ hn1]
            have hmul := mul_lt_mul_of_pos_right h1 hs0
            have hs' : ((n + 1 : ℝ) * (p.1.1 / s)) * s = p.1.1 * (n + 1 : ℝ) := by
              field_simp [hs0.ne']
            linarith
          linarith
      have hx_tend : Tendsto xSeq atTop (𝓝 p.1.2) := by
        have hreal_tend : Tendsto (fun n ↦
            ((min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ : ℕ) : ℝ) / (n + 1 : ℝ))
            atTop (𝓝 (torusLift p.1.2 0)) := by
          have hlift_mem : torusLift p.1.2 0 ∈ Ico (0 : ℝ) 1 := by
            simpa [torusLift_apply] using (AddCircle.equivIco (1 : ℝ) 0 (p.1.2 0)).2
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hprod_nn : 0 ≤ (n + 1 : ℝ) * torusLift p.1.2 0 :=
            mul_nonneg (by positivity) hlift_mem.1
          have hfl_lt : ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ < n + 1 := by
            rw [Nat.floor_lt hprod_nn]
            have : (n + 1 : ℝ) * torusLift p.1.2 0 < (n + 1 : ℝ) * 1 :=
              mul_lt_mul_of_pos_left hlift_mem.2 (by positivity)
            simpa using this
          rw [min_eq_right (Nat.le_of_lt_succ hfl_lt), Real.dist_eq, abs_lt]
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          have h1 := Nat.floor_le hprod_nn
          have h2 := Nat.lt_floor_add_one ((n + 1 : ℝ) * torusLift p.1.2 0)
          have hinv : 1 / (n + 1 : ℝ) < ε := by
            rw [div_lt_iff₀ hn1]
            have : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
            have := (div_lt_iff₀ hε).mp this
            linarith
          constructor
          · have : torusLift p.1.2 0 - 1 / (n + 1 : ℝ) <
                (⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ : ℝ) / (n + 1 : ℝ) := by
              rw [lt_div_iff₀ hn1]
              have hsub : (torusLift p.1.2 0 - 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) =
                  (n + 1 : ℝ) * torusLift p.1.2 0 - 1 := by field_simp [hn1.ne']
              linarith
            linarith
          · have : (⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ : ℝ) / (n + 1 : ℝ) ≤
                torusLift p.1.2 0 := by
              rw [div_le_iff₀ hn1]; linarith
            linarith
        have hq : Tendsto (fun n ↦ torusQuotient 1 fun _ : Fin 1 ↦
            ((min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ : ℕ) : ℝ) / (n + 1 : ℝ))
            atTop (𝓝 (torusQuotient 1 (torusLift p.1.2))) :=
          ((isOpenQuotientMap_torusQuotient 1).continuous.tendsto _).comp
            (tendsto_pi_nhds.mpr fun i ↦ by
              have hi : i = 0 := Subsingleton.elim i 0; subst hi; exact hreal_tend)
        have hq' : (fun n ↦ torusQuotient 1 fun _ : Fin 1 ↦
            ((min n ⌊(n + 1 : ℝ) * torusLift p.1.2 0⌋₊ : ℕ) : ℝ) / (n + 1 : ℝ)) = xSeq := by
          ext n i; simp [xSeq, xPt, torusQuotient_apply]
        rw [hq', torusQuotient_torusLift] at hq
        exact hq
      have htSeq_le : ∀ n, tSeq n ≤ s := fun n ↦ by
        dsimp only [tSeq, tPt]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        have hle : min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) ≤ n + 1 :=
          (min_le_left _ _).trans (Nat.le_succ n)
        have hle' : ((min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) : ℕ) : ℝ) ≤
            (n + 1 : ℝ) := by exact_mod_cast hle
        nlinarith
      have hg_tend : Tendsto (fun n ↦ g (tSeq n, xSeq n)) atTop (𝓝 (g p.1)) :=
        (hg.continuousWithinAt ⟨⟨hp.1.le, hp.2⟩, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ht_tend.prodMk_nhds hx_tend)
            (.of_forall fun n ↦ ⟨⟨by dsimp only [tSeq, tPt]; positivity, htSeq_le n⟩, mem_univ _⟩))
      have hw_tend : Tendsto (fun n ↦ w p.2
          (⟨tSeq n, ⟨by dsimp only [tSeq, tPt]; positivity, (htSeq_le n).trans hsT⟩⟩, xSeq n)) atTop
          (𝓝 (w p.2 (⟨p.1.1, ⟨hp.1.le, hp.2.trans hsT⟩⟩, p.1.2))) :=
        ((w p.2).continuous.tendsto _).comp
          ((tendsto_subtype_rng.mpr ht_tend).prodMk_nhds hx_tend)
      exact hg_tend.mul hw_tend
    · simp only [hp, ↓reduceDIte, H]
      exact tendsto_const_nhds
  choose hHn_lp hHn_sub using hHn_mem
  have hH_asm : AEStronglyMeasurable H ((torusSpaceTimeMeasure 1).prod μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hHn_lp n).aestronglyMeasurable)
      (.of_forall hHn_tend_pw)
  have hbox_lp : MemLp (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦
      if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0) 2 ((torusSpaceTimeMeasure 1).prod μ) := by
    have h1 := memLp_rectProd 0 s (memLp_const (M * C)) (memLp_const (1 : ℝ) (μ := μ))
    exact h1.ae_eq (.of_forall fun p ↦ by by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ s <;> simp [hp])
  have hH_lp : MemLp H 2 ((torusSpaceTimeMeasure 1).prod μ) :=
    hbox_lp.mono' hH_asm (.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hH_bd p)
  have hHn_bd : ∀ n p, |Hn n p| ≤ if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0 := fun n p ↦ by
    rw [hHn_eval]
    by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ s
    · simp only [hp, and_self, ↓reduceDIte, ↓reduceIte, abs_mul]
      refine mul_le_mul (hMg _ ⟨⟨by dsimp only [tPt]; positivity, ?_⟩, mem_univ _⟩)
        (hw_bd _ _) (abs_nonneg _) hM0
      dsimp only [tPt]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      have hle : min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) ≤ n + 1 :=
        (min_le_left _ _).trans (Nat.le_succ n)
      have hle' : ((min n (Nat.ceil ((n + 1 : ℝ) * (p.1.1 / s)) - 1) : ℕ) : ℝ) ≤
          (n + 1 : ℝ) := by exact_mod_cast hle
      nlinarith
    · simp [hp]
  refine ⟨hH_lp, ?_⟩
  have hsq_tend : Tendsto (fun n ↦
      ∫ p, (Hn n p - H p) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ)) atTop (𝓝 0) := by
    let bound : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦
      4 * (if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0) ^ 2
    have hdom : Integrable bound ((torusSpaceTimeMeasure 1).prod μ) :=
      (hbox_lp.integrable_sq).const_mul 4
    simpa using tendsto_integral_of_dominated_convergence (F := fun n p ↦ (Hn n p - H p) ^ 2)
      (f := fun _ ↦ (0 : ℝ)) bound
      (fun n ↦ ((hHn_lp n).sub hH_lp).integrable_sq.aestronglyMeasurable.congr
        (.of_forall fun _ ↦ rfl)) hdom
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [bound]
        have htri : |Hn n p - H p| ≤ 2 * (if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0) :=
          (abs_sub _ _).trans (by linarith [hHn_bd n p, hH_bd p])
        have hnn : 0 ≤ (if 0 < p.1.1 ∧ p.1.1 ≤ s then M * C else 0) := by
          split_ifs <;> positivity
        nlinarith [sq_abs (Hn n p - H p), abs_nonneg (Hn n p - H p)])
      (.of_forall fun p ↦ by
        simpa using ((hHn_tend_pw p).sub (tendsto_const_nhds (x := H p))).pow 2)
  have htend_lp := tendsto_toLp_of_integral_sq_tendsto hHn_lp hH_lp hsq_tend
  exact (Submodule.isClosed_topologicalClosure _ :
      IsClosed (torusWalshPredictableSubspace μ ℱ T : Set _)).mem_of_tendsto
    htend_lp (Eventually.of_forall hHn_sub)

/-- General predictability criterion for continuous adapted fields $w : \Omega \to
C([0, T] \times \mathbb{T}^1, \mathbb{R})$ multiplied by a singular space-time kernel $K$ that is
continuous away from $s = t$ and square-integrable on $(0, t] \times \mathbb{T}^1$. -/
theorem isTorusPredictableWalshIntegrand_of_continuous_mul {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ} {T t : ℝ} (ht0 : 0 < t) (htT : t ≤ T)
    {K : ℝ × UnitAddTorus (Fin 1) → ℝ}
    (hK_cont : ∀ s ∈ Ioo (0 : ℝ) t, ContinuousOn K (Icc 0 s ×ˢ univ))
    (hK_lp : MemLp (fun z : ℝ × UnitAddTorus (Fin 1) ↦ if 0 < z.1 ∧ z.1 ≤ t then K z else 0) 2
      (torusSpaceTimeMeasure 1))
    {w : Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ)}
    (hw_ad : ∀ (r : Icc (0 : ℝ) T) (x : UnitAddTorus (Fin 1)),
      Measurable[ℱ r.1] fun om ↦ w om (r, x))
    {M : ℝ}
    (hw_l2 : ∀ z : Icc (0 : ℝ) T × UnitAddTorus (Fin 1),
      MemLp (fun om ↦ w om z) 2 μ ∧ ∫ om, (w om z) ^ 2 ∂μ ≤ M) :
    IsTorusPredictableWalshIntegrand μ ℱ T
      (fun z om ↦ if h : 0 < z.1 ∧ z.1 ≤ t then
        K z * w om (⟨z.1, ⟨h.1.le, h.2.trans htT⟩⟩, z.2) else 0) := by
  let H : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦
    if h : 0 < p.1.1 ∧ p.1.1 ≤ t then
      K p.1 * w p.2 (⟨p.1.1, ⟨h.1.le, h.2.trans htT⟩⟩, p.1.2) else 0
  let sn : ℕ → ℝ := fun n ↦ t * (1 - 1 / ((n : ℝ) + 2))
  have hsn_mem : ∀ n, sn n ∈ Ioo (0 : ℝ) t := fun n ↦ by
    dsimp only [sn]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
    exact ⟨mul_pos ht0 (by linarith), by nlinarith [div_pos zero_lt_one hpos]⟩
  let wn : ℕ → Ω → C(Icc (0 : ℝ) T × UnitAddTorus (Fin 1), ℝ) := fun n om ↦
    { toFun := fun z ↦ max (-(n : ℝ)) (min (n : ℝ) (w om z))
      continuous_toFun := continuous_const.max (continuous_const.min (w om).continuous) }
  let Hn : ℕ → (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun n p ↦
    if h : 0 < p.1.1 ∧ p.1.1 ≤ sn n then
      K p.1 * wn n p.2 (⟨p.1.1, ⟨h.1.le, (h.2.trans (hsn_mem n).2.le).trans htT⟩⟩, p.1.2)
    else 0
  have hHn_pred : ∀ n, IsTorusPredictableWalshIntegrand μ ℱ T (Function.curry (Hn n)) := fun n ↦
    isTorusPredictableWalshIntegrand_bounded_continuous (hsn_mem n).1
      ((hsn_mem n).2.le.trans htT) (hK_cont (sn n) (hsn_mem n))
      (fun r x ↦ measurable_const.max (measurable_const.min (hw_ad r x))) (Nat.cast_nonneg n)
      fun om z ↦ abs_clamp_le_nat n (w om z)
  have hsn_tend : Tendsto sn atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := tendsto_const_nhds (x := t).mul (tendsto_const_nhds (x := (1 : ℝ)).sub h0)
    simpa [sn] using h1
  have hHn_ae_tend : ∀ᵐ p ∂((torusSpaceTimeMeasure 1).prod μ),
      Tendsto (fun n ↦ Hn n p) atTop (𝓝 (H p)) := by
    have hnull : (torusSpaceTimeMeasure 1).prod μ
        (({z : ℝ × UnitAddTorus (Fin 1) | z.1 = t}) ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod]
      have hset : {z : ℝ × UnitAddTorus (Fin 1) | z.1 = t} = ({t} : Set ℝ) ×ˢ univ := by
        ext ⟨r, _⟩; simp
      have hvol : torusSpaceTimeMeasure 1 (({t} : Set ℝ) ×ˢ (univ : Set (UnitAddTorus (Fin 1)))) =
          0 := by
        change ((volume : Measure ℝ).prod (volume : Measure (UnitAddTorus (Fin 1)))) _ = 0
        rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
      rw [hset, hvol, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have hne : p.1.1 ≠ t := fun ht_eq ↦ hp ⟨ht_eq, mem_univ _⟩
    by_cases h1 : 0 < p.1.1 ∧ p.1.1 ≤ t
    · have hlt : p.1.1 < t := lt_of_le_of_ne h1.2 hne
      obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (hsn_tend.eventually (Ioi_mem_nhds hlt)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt |w p.2 (⟨p.1.1, ⟨h1.1.le, h1.2.trans htT⟩⟩, p.1.2)|
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩)
      have hs_le : p.1.1 ≤ sn n := (hN₁ n ((le_max_left _ _).trans hn)).le
      have hbd : |w p.2 (⟨p.1.1, ⟨h1.1.le, h1.2.trans htT⟩⟩, p.1.2)| ≤ (n : ℝ) :=
        hN₂.le.trans (by exact_mod_cast (le_max_right _ _).trans hn)
      rw [abs_le] at hbd
      dsimp only [Hn, H, wn, ContinuousMap.coe_mk]
      simp only [h1, hs_le, and_self, ↓reduceDIte, min_eq_right hbd.2, max_eq_right hbd.1]
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩)
      have hnot : ¬ (0 < p.1.1 ∧ p.1.1 ≤ sn n) :=
        fun h ↦ h1 ⟨h.1, h.2.trans (hsn_mem n).2.le⟩
      dsimp only [Hn, H]; simp only [hnot, h1, ↓reduceDIte]
  have hH_asm : AEStronglyMeasurable H ((torusSpaceTimeMeasure 1).prod μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hHn_pred n).choose.aestronglyMeasurable)
      hHn_ae_tend
  have hH_sq_int : Integrable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ (H p) ^ 2)
      ((torusSpaceTimeMeasure 1).prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : (ℝ × UnitAddTorus (Fin 1)) × Ω ↦ (H p) ^ 2)
        ((torusSpaceTimeMeasure 1).prod μ) := hH_asm.pow 2
    refine (integrable_prod_iff hmeas).mpr ⟨.of_forall fun z ↦ ?_, ?_⟩
    · dsimp only [H]
      by_cases hz : 0 < z.1 ∧ z.1 ≤ t
      · simp only [hz, and_self, ↓reduceDIte, mul_pow]
        exact ((hw_l2 (⟨z.1, ⟨hz.1.le, hz.2.trans htT⟩⟩, z.2)).1.integrable_sq).const_mul
          ((K z) ^ 2)
      · simp [hz]
    · have hbd_z : ∀ z : ℝ × UnitAddTorus (Fin 1),
          (∫ om, ‖(H (z, om)) ^ 2‖ ∂μ) ≤
            (if 0 < z.1 ∧ z.1 ≤ t then K z else 0) ^ 2 * M := fun z ↦ by
        dsimp only [H]
        by_cases hz : 0 < z.1 ∧ z.1 ≤ t
        · simp only [hz, and_self, ↓reduceDIte, ↓reduceIte, mul_pow]
          have hnorm : ∀ om, ‖(K z) ^ 2 * (w om (⟨z.1, ⟨hz.1.le, hz.2.trans htT⟩⟩, z.2)) ^ 2‖ =
              (K z) ^ 2 * (w om (⟨z.1, ⟨hz.1.le, hz.2.trans htT⟩⟩, z.2)) ^ 2 := fun om ↦
            Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          simp_rw [hnorm]
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (hw_l2 (⟨z.1, ⟨hz.1.le, hz.2.trans htT⟩⟩, z.2)).2 (sq_nonneg _)
        · simp [hz]
      exact ((hK_lp.integrable_sq).mul_const M).mono'
        (hmeas.norm.integral_prod_right') (.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact hbd_z z)
  have hH_lp : MemLp H 2 ((torusSpaceTimeMeasure 1).prod μ) :=
    (memLp_two_iff_integrable_sq hH_asm).mpr hH_sq_int
  refine ⟨hH_lp, ?_⟩
  have hsq_tend : Tendsto (fun n ↦
      ∫ p, (Hn n p - H p) ^ 2 ∂((torusSpaceTimeMeasure 1).prod μ)) atTop (𝓝 0) := by
    let bound : (ℝ × UnitAddTorus (Fin 1)) × Ω → ℝ := fun p ↦ 4 * (H p) ^ 2
    have hdom : Integrable bound ((torusSpaceTimeMeasure 1).prod μ) := hH_sq_int.const_mul 4
    simpa using tendsto_integral_of_dominated_convergence (F := fun n p ↦ (Hn n p - H p) ^ 2)
      (f := fun _ ↦ (0 : ℝ)) bound
      (fun n ↦ ((hHn_pred n).choose.sub hH_lp).integrable_sq.aestronglyMeasurable.congr
        (.of_forall fun _ ↦ rfl)) hdom
      (fun n ↦ .of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [bound]
        refine sq_sub_le_four_sq ?_
        dsimp only [Hn, H]
        by_cases hp : 0 < p.1.1 ∧ p.1.1 ≤ sn n
        · have hp' : 0 < p.1.1 ∧ p.1.1 ≤ t := ⟨hp.1, hp.2.trans (hsn_mem n).2.le⟩
          simp only [hp, hp', and_self, ↓reduceDIte, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_clamp_le n (w p.2 _)) (abs_nonneg _)
        · simp [hp, abs_nonneg])
      (by
        filter_upwards [hHn_ae_tend] with p hp
        simpa using (hp.sub (tendsto_const_nhds (x := H p))).pow 2)
  have htend_lp := tendsto_toLp_of_integral_sq_tendsto (fun n ↦ (hHn_pred n).choose) hH_lp hsq_tend
  exact (Submodule.isClosed_topologicalClosure _ :
      IsClosed (torusWalshPredictableSubspace μ ℱ T : Set _)).mem_of_tendsto
    htend_lp (Eventually.of_forall fun n ↦ (hHn_pred n).choose_spec)

end ContinuousPredictability

end ProbabilityTheory.KpzColeHopf
