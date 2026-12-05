module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearMoments
import PaperLib.Probability.SingularSPDE.MicroscopicLimit.WeakPairing

/-!
# Near-Stationary Martingale-Problem Preliminaries

Provides subsequential limit identification ingredients for `patchedNearTimeInterp T Z N₀ N` on
$C([0, T], C(\mathbb{R}))$: exponential second-moment growth bounds, initial-condition
identification, measurability of rescaled box functionals, $L^2$/$L^4$ covariance-error and drift
pairing estimates under `IsUpgradedMicroscopicHeat`, and spatial linear interpolation pairing
bounds.

## Main results

* `hasExpGrowthBound_of_tendsto_patchedNearTimeInterp`: exponential second-moment growth bound
  for subsequential weak limits of `patchedNearTimeInterp`.
* `init_eq_of_tendsto_patchedNearTimeInterp`: almost-sure initial condition `Z 0 = z₀` for
  subsequential weak limits under `HasMicroscopicNearStationaryInit`.
* `covErrorPairing_L2_le_of_upgraded`: $L^2$ bound on the covariance-error pairing.
* `driftPairing_L4_le_of_upgraded`: $L^4$ bound on the drift pairing.
* `abs_lineSpatialPairing_spatialLinearInterp_le`,
  `abs_lineSpatialPairing_spatialLinearInterp_sq_diff_le`: spatial linear interpolation pairing
  estimates.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section NearGrowthAndInit

/-- Exponential second-moment growth bound `HasExpGrowthBound (ν : Measure _) T id` for any
subsequential weak limit of `patchedNearTimeInterp`. -/
theorem hasExpGrowthBound_of_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    HasExpGrowthBound (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) T id := by
  obtain ⟨κ, C, hκ, hC, hZc_ev⟩ :=
    patchedNearTimeInterp_pow_integral_le hT hZ_am hMom 1 (by omega)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hZc_ev
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
  have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
    hlim.comp (tendsto_add_atTop_nat k₀)
  refine ⟨C * Real.exp (2 * κ), mul_nonneg hC (Real.exp_pos _).le, 2 * κ, by linarith,
    fun t x ↦ ?_⟩
  have hGc : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ (f t x) ^ 2) :=
    ((continuous_eval_const x).comp (continuous_eval_const t)).pow 2
  have hG_int : ∀ k : ℕ, Integrable (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ (f t x) ^ 2)
      (μN (subseq (k + k₀)) : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) := fun k ↦ by
    rw [hμN_eq, integrable_map_measure hGc.aestronglyMeasurable
      (aemeasurable_patchedNearTimeInterp hT hZ_am _)]
    have h2 := (hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t x).1
    simp only [show 2 * 1 = 2 by rfl, sq_abs] at h2
    exact h2
  have hG_bd : ∀ k : ℕ, ∫ f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)), (f t x) ^ 2 ∂
      (μN (subseq (k + k₀)) : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) ≤
      C * Real.exp (2 * κ + 2 * κ * |x|) := fun k ↦ by
    rw [hμN_eq, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am _)
      hGc.aestronglyMeasurable]
    have h2 := (hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t x).2
    have h2' : ∫ om, (patchedNearTimeInterp T Z N₀ (subseq (k + k₀)) om t x) ^ 2 ∂
        P (subseq (k + k₀)) ≤ C * Real.exp (2 * (1 : ℝ) * κ * (|x| + 1)) := by
      simpa only [show 2 * 1 = 2 by rfl, sq_abs, Nat.cast_one] using h2
    refine h2'.trans_eq ?_
    rw [show 2 * (1 : ℝ) * κ * (|x| + 1) = 2 * κ + 2 * κ * |x| by ring]
  have hres := integral_le_liminf_of_tendsto_nonneg hlim_shift hGc (fun _ ↦ sq_nonneg _)
    (mul_nonneg hC (Real.exp_pos _).le) hG_int hG_bd
  have hev_m : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f t x) :=
    (continuous_eval_const x).comp (continuous_eval_const t)
  have hbd_eq : C * Real.exp (2 * κ + 2 * κ * |x|) =
      C * Real.exp (2 * κ) * Real.exp (2 * κ * |x|) := by
    rw [Real.exp_add]; ring
  exact ⟨(memLp_two_iff_integrable_sq hev_m.aestronglyMeasurable).mpr hres.1,
    hres.2.trans_eq hbd_eq⟩

/-- Initial condition `Z 0 = z₀` almost surely under `ν` from `HasMicroscopicNearStationaryInit`.
-/
theorem init_eq_of_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {z₀ : C(ℝ, ℝ)} (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    ∀ (h0 : (0 : ℝ) ∈ Icc 0 T),
      ∀ᵐ f ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))), f ⟨0, h0⟩ = z₀ := by
  intro h0
  have hbox : ∀ n : ℕ, ∀ᵐ f ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      lineCompactBoxSup ((n : ℝ) + 1) (f ⟨0, h0⟩) z₀ = 0 := fun n ↦ by
    let K : ℝ := (n : ℝ) + 1
    have hK : 0 < K := by dsimp only [K]; positivity
    let t0 : Icc (0 : ℝ) T := ⟨0, h0⟩
    let G0 : C(C(Icc (0 : ℝ) T, C(ℝ, ℝ)), ℝ) :=
      ⟨fun f ↦ min (lineCompactBoxSup K (f t0) z₀) 1,
        ((continuous_lineCompactBoxSup_left hK.le z₀).comp
          (continuous_eval_const t0)).min continuous_const⟩
    let G : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) →ᵇ ℝ :=
      { toContinuousMap := G0
        map_bounded' := by
          refine ⟨1, fun f g ↦ ?_⟩
          have hf0 : 0 ≤ G0.toFun f := le_min (lineCompactBoxSup_nonneg hK.le _ _) zero_le_one
          have hf1 : G0.toFun f ≤ 1 := min_le_right _ _
          have hg0 : 0 ≤ G0.toFun g := le_min (lineCompactBoxSup_nonneg hK.le _ _) zero_le_one
          have hg1 : G0.toFun g ≤ 1 := min_le_right _ _
          rw [Real.dist_eq, abs_le]; constructor <;> linarith }
    have hG_lim : Tendsto (fun k ↦ ∫ f, G f ∂(μN (subseq k) : Measure _)) atTop
        (𝓝 (∫ f, G f ∂(ν : Measure _))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) G
    have hZc0 : ∀ N : ℕ, max N₀ 1 ≤ N → ∀ om,
        patchedNearTimeInterp T Z N₀ N om ⟨0, h0⟩ = spatialLinearInterp N (Z N 0 · om) :=
      fun N hN om ↦ by
        have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
        have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
        have hM : 1 ≤ N ^ 3 + 1 := by omega
        rw [patchedNearTimeInterp_of_le Z hN₀ om]
        have hcell : (0 : ℝ) ∈ Icc (timeGridPt 0 T (N ^ 3 + 1) 0)
            (timeGridPt 0 T (N ^ 3 + 1) (0 + 1)) := by
          simp only [timeGridPt_def, Nat.cast_zero, zero_mul, add_zero, mem_Icc, le_rfl,
            true_and]
          positivity
        rw [piecewiseTimeInterp_eq_of_mem_Icc hT hM _ (by omega : 0 < N ^ 3 + 1) hcell]
        have ht0 : ((0 : ℝ) - timeGridPt 0 T (N ^ 3 + 1) 0) /
            ((T - 0) / ((N ^ 3 + 1 : ℕ) : ℝ)) = 0 := by
          simp [timeGridPt_def]
        rw [ht0, sub_zero, one_smul, zero_smul, add_zero]
        simp [timeGridPt_def]
    have hG_full : Tendsto (fun N : ℕ ↦ ∫ f, G f ∂(μN N : Measure _)) atTop (𝓝 0) := by
      let X : ∀ N : ℕ, Ω N → ℝ := fun N om ↦
        min (lineCompactBoxSup K (spatialLinearInterp N (Z N 0 · om)) z₀) 1
      have hG_om : ∀ N : ℕ, max N₀ 1 ≤ N → ∀ om,
          G (patchedNearTimeInterp T Z N₀ N om) = X N om := fun N hN om ↦ by
        have h1 : G (patchedNearTimeInterp T Z N₀ N om) =
            min (lineCompactBoxSup K (patchedNearTimeInterp T Z N₀ N om t0) z₀) 1 := rfl
        rw [h1, show t0 = ⟨0, h0⟩ from rfl, hZc0 N hN om]
      have hX_eq : ∀ᶠ N in atTop,
          ∫ f, G f ∂(μN N : Measure _) = ∫ om, X N om ∂P N := by
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
        rw [hμN_eq N, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am N)
          G.continuous.aestronglyMeasurable]
        congr 1; ext om; exact hG_om N hN om
      have hX_am : ∀ᶠ N in atTop, AEMeasurable (X N) (P N) := by
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
        have heq : X N = fun om ↦ G (patchedNearTimeInterp T Z N₀ N om) := by
          ext om; exact (hG_om N hN om).symm
        rw [heq]
        exact G.continuous.measurable.comp_aemeasurable
          (aemeasurable_patchedNearTimeInterp hT hZ_am N)
      have hX_prob : ∀ δ : ℝ, 0 < δ →
          Tendsto (fun N ↦ (P N).real {om | δ < |X N om|}) atTop (𝓝 0) := fun δ hδ ↦ by
        have hpr := hInit.init_tendsto K hK δ hδ
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
          (Eventually.of_forall fun N ↦ ?_) hpr
        refine measureReal_mono fun om hom ↦ ?_
        simp only [mem_ofPred_eq, sub_zero, X] at hom ⊢
        have hnn : 0 ≤ lineCompactBoxSup K (spatialLinearInterp N (Z N 0 · om)) z₀ :=
          lineCompactBoxSup_nonneg hK.le _ _
        have hXnn : 0 ≤ min (lineCompactBoxSup K (spatialLinearInterp N (Z N 0 · om)) z₀) 1 :=
          le_min hnn zero_le_one
        rw [abs_of_nonneg hXnn] at hom
        rw [abs_of_nonneg hnn]
        exact hom.trans_le (min_le_left _ _)
      have hX_sq : ∀ᶠ N in atTop,
          Integrable (fun om ↦ |X N om| ^ 2) (P N) ∧ ∫ om, |X N om| ^ 2 ∂P N ≤ 1 := by
        filter_upwards [hX_am] with N hNm
        have hbd : ∀ om, |X N om| ^ 2 ≤ 1 := fun om ↦ by
          have hnn : 0 ≤ X N om := le_min (lineCompactBoxSup_nonneg hK.le _ _) zero_le_one
          have hle : |X N om| ≤ 1 := by rw [abs_of_nonneg hnn]; exact min_le_right _ _
          nlinarith [abs_nonneg (X N om)]
        have hint : Integrable (fun om ↦ |X N om| ^ 2) (P N) :=
          Integrable.of_bound
            (((continuous_abs.measurable.comp_aemeasurable hNm).pow_const
              2).aestronglyMeasurable) 1 (.of_forall fun om ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd om)
        refine ⟨hint, (integral_mono hint (integrable_const 1) hbd).trans_eq ?_⟩
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      have hX_l1 := tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd hX_am hX_prob zero_le_one
        hX_sq
      refine (hX_l1.congr ?_).congr' (hX_eq.mono fun _ h ↦ h.symm)
      intro N
      exact integral_congr_ae (.of_forall fun om ↦
        abs_of_nonneg (le_min (lineCompactBoxSup_nonneg hK.le _ _) zero_le_one))
    have hnu_zero : ∫ f, G f ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = 0 :=
      tendsto_nhds_unique hG_lim (hG_full.comp hsub.tendsto_atTop)
    have hG_ae : G =ᵐ[(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun f ↦ le_min (lineCompactBoxSup_nonneg hK.le _ _)
        zero_le_one) (G.integrable _)).mp hnu_zero
    filter_upwards [hG_ae] with f hf
    have h0' : min (lineCompactBoxSup K (f ⟨0, h0⟩) z₀) 1 = 0 := hf
    have hnn := lineCompactBoxSup_nonneg hK.le (f ⟨0, h0⟩) z₀
    rcases min_eq_iff.mp h0' with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · linarith
  filter_upwards [ae_all_iff.mpr hbox] with f hf
  ext x
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  have hx : x ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := abs_le.mp (hn.trans (by linarith))
  have h0_sub := abs_sub_le_lineCompactBoxSup hx (f ⟨0, h0⟩) z₀
  rw [hf n, abs_nonpos_iff, sub_eq_zero] at h0_sub
  exact h0_sub

end NearGrowthAndInit

section NearErrorL1Convergence

lemma latticeBox_card_le {K₀ : ℝ} (hK₀ : 1 ≤ K₀) {N : ℕ} (hN : 1 ≤ N) :
    ((DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)).card : ℝ) ≤
      (2 * K₀ + 7) * (N : ℝ) := by
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hceil : (Nat.ceil (K₀ * (N : ℝ)) : ℝ) < K₀ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hcard : (DiscreteHeat.latticeBox L).card = 2 * L + 1 := by
    rw [DiscreteHeat.latticeBox_def, Int.card_Icc]; omega
  rw [hcard]
  push_cast [L]
  nlinarith

lemma abs_sum_latticeBox_L2_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C_p2 : ℝ} (hK₀ : 1 ≤ K₀)
    (hCp2 : 0 ≤ C_p2) {u : ℤ → Ω → ℝ} (hum : ∀ x : ℤ, AEMeasurable (u x) μ)
    (hu2 : ∀ x : ℤ,
      Integrable (fun om ↦ |u x om| ^ 2) μ ∧ ∫ om, |u x om| ^ 2 ∂μ ≤ C_p2) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    Integrable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) μ ∧
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 2 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p2 := by
  intro L
  let S := DiscreteHeat.latticeBox L
  have h1 : ∀ x : ℤ, Integrable (fun om ↦ |u x om|) μ := fun x ↦
    ((hu2 x).1.add (integrable_const (1 : ℝ))).mono'
      (continuous_abs.measurable.comp_aemeasurable (hum x)).aestronglyMeasurable
      (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        simp only [Pi.add_apply]; nlinarith [sq_nonneg (|u x om| - 1)])
  have hsum_int : Integrable (fun om ↦ ∑ x ∈ S, |u x om|) μ :=
    integrable_finsetSum S fun x _ ↦ h1 x
  have hpt : ∀ om : Ω, (∑ x ∈ S, |u x om|) ^ 2 ≤
      (S.card : ℝ) * ∑ x ∈ S, |u x om| ^ 2 := fun om ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ |u x om|)
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
  have hmaj : Integrable (fun om ↦ (S.card : ℝ) * ∑ x ∈ S, |u x om| ^ 2) μ :=
    (integrable_finsetSum S fun x _ ↦ (hu2 x).1).const_mul _
  have hsum_sq_int : Integrable (fun om ↦ (∑ x ∈ S, |u x om|) ^ 2) μ :=
    hmaj.mono' ((hsum_int.aestronglyMeasurable.pow 2)) (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
  have hcard : (S.card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) := latticeBox_card_le hK₀ hN
  refine ⟨hsum_int, hsum_sq_int, ?_⟩
  calc ∫ om, (∑ x ∈ S, |u x om|) ^ 2 ∂μ
      ≤ ∫ om, (S.card : ℝ) * ∑ x ∈ S, |u x om| ^ 2 ∂μ :=
        integral_mono hsum_sq_int hmaj hpt
    _ = (S.card : ℝ) * ∑ x ∈ S, ∫ om, |u x om| ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum S fun x _ ↦ (hu2 x).1]
    _ ≤ (S.card : ℝ) * ∑ _x ∈ S, C_p2 := by
        gcongr with x; exact (hu2 x).2
    _ = (S.card : ℝ) ^ 2 * C_p2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p2 := by gcongr

lemma abs_sum_latticeBox_sq_L2_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C_p4 : ℝ} (hK₀ : 1 ≤ K₀)
    (hCp4 : 0 ≤ C_p4) {u : ℤ → Ω → ℝ} (hum : ∀ x : ℤ, AEMeasurable (u x) μ)
    (hu4 : ∀ x : ℤ,
      Integrable (fun om ↦ |u x om| ^ 4) μ ∧ ∫ om, |u x om| ^ 4 ∂μ ≤ C_p4) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    Integrable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) μ ∧
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) ^ 2) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) ^ 2 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4 := by
  intro L
  have hres := abs_sum_latticeBox_L2_le hN hK₀ hCp4
    (u := fun x om ↦ u x om ^ 2) (fun x ↦ (hum x).pow_const 2) fun x ↦ by
      have h_eq : (fun om ↦ |u x om ^ 2| ^ 2) = fun om ↦ |u x om| ^ 4 := by
        ext om
        calc |u x om ^ 2| ^ 2 = (u x om ^ 2) ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]
          _ = (|u x om| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |u x om| ^ 4 := by rw [← pow_mul]
      rw [h_eq]
      exact hu4 x
  have hpt : ∀ om, ∑ x ∈ DiscreteHeat.latticeBox L, |u x om ^ 2| =
      ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2 := fun om ↦
    Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (sq_nonneg _)
  change (Integrable (fun om ↦ ∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) μ ∧
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) ^ 2) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, u x om ^ 2) ^ 2 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4)
  simp_rw [← hpt]
  simpa only [show Nat.ceil (K₀ * (N : ℝ)) + 2 = L from rfl] using hres

lemma measurable_intervalIntegral_of_joint {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} (hab : a ≤ b) {F : ℝ → Ω → ℝ}
    (hFm : Measurable (fun p : Icc a b × Ω ↦ F p.1.1 p.2))
    {t : ℝ} (ht : t ∈ Icc a b) :
    Measurable (fun om ↦ ∫ r in a..t, F r om) := by
  let clamp : ℝ × Ω → Icc a b × Ω := fun p ↦
    (⟨min b (max a p.1), le_min hab (le_max_left a p.1), min_le_left b _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun x : ℝ ↦ (⟨min b (max a x),
        le_min hab (le_max_left a x), min_le_left b _⟩ : Icc a b)) :=
      ((continuous_const (y := b)).min ((continuous_const (y := a)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  have hg_m : Measurable (fun p : ℝ × Ω ↦ if p.1 ∈ Icc a b then F p.1 p.2 else 0) := by
    have heq : (fun p : ℝ × Ω ↦ if p.1 ∈ Icc a b then F p.1 p.2 else 0) =
        (Icc a b ×ˢ univ).indicator (fun p : ℝ × Ω ↦ F (clamp p).1.1 (clamp p).2) := by
      ext ⟨u, om⟩
      by_cases hu : u ∈ Icc a b
      · simp [hu, Set.indicator_of_mem, clamp, max_eq_right hu.1, min_eq_right hu.2]
      · simp [hu, Set.indicator_of_notMem]
    rw [heq]
    exact (hFm.comp hclamp).indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hprod_m : Measurable (fun p : ℝ × Ω ↦
      (Ioc a t).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        if p.1 ∈ Icc a b then F p.1 p.2 else 0) :=
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul hg_m
  have hsub : Ioc a t ⊆ Icc a b := fun r hr ↦ ⟨hr.1.le, hr.2.trans ht.2⟩
  have heq : (fun om ↦ ∫ u in a..t, F u om) =
      fun om ↦ ∫ u in Ioc a t, (if u ∈ Icc a b then F u om else 0) := by
    ext om; rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
      simp only [hsub hu, ↓reduceIte]
  rw [heq]
  have hmeas_prod : Measurable (Function.uncurry fun om u ↦
      (Ioc a t).indicator (fun x ↦ if x ∈ Icc a b then F x om else 0) u) := by
    have heq2 : (Function.uncurry fun om u ↦
        (Ioc a t).indicator (fun x ↦ if x ∈ Icc a b then F x om else 0) u) =
        fun p : Ω × ℝ ↦ (Ioc a t).indicator (fun _ ↦ (1 : ℝ)) p.2 *
          if p.2 ∈ Icc a b then F p.2 p.1 else 0 := by
      ext ⟨om, u⟩
      simp only [Function.uncurry_apply_pair]
      by_cases hu1 : u ∈ Ioc a t
      · simp only [Set.indicator_of_mem hu1, one_mul, hsub hu1, ↓reduceIte]
      · simp only [Set.indicator_of_notMem hu1, zero_mul]
    rw [heq2]
    exact hprod_m.comp measurable_swap
  have h_int_eq : (fun om ↦ ∫ u in Ioc a t, if u ∈ Icc a b then F u om else 0) =
      fun om ↦ ∫ u, Function.uncurry (fun om u ↦
        (Ioc a t).indicator (fun x ↦ if x ∈ Icc a b then F x om else 0) u) (om, u) := by
    ext om; rw [← integral_indicator measurableSet_Ioc]; rfl
  rw [h_int_eq]
  exact (hmeas_prod.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma measurable_and_integral_intervalIntegral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) {F : ℝ → Ω → ℝ}
    (hFm : Measurable (fun p : Icc a b × Ω ↦ F p.1.1 p.2))
    (hF_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ F u.1 om))
    {C : ℝ} (hC : 0 ≤ C)
    (hF2 : ∀ r ∈ Icc a b,
      Integrable (fun om ↦ |F r om| ^ 2) μ ∧ ∫ om, |F r om| ^ 2 ∂μ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Measurable (fun om ↦ ∫ r in a..t, F r om) ∧
    Integrable (fun om ↦ (∫ r in a..t, F r om) ^ 2) μ ∧
      ∫ om, (∫ r in a..t, F r om) ^ 2 ∂μ ≤ (b - a) ^ 2 * C := by
  have hm := measurable_intervalIntegral_of_joint hab hFm ht
  have hincl : Continuous (fun u : Icc a t ↦ (⟨u.1, u.2.1, u.2.2.trans ht.2⟩ : Icc a b)) :=
    continuous_subtype_val.subtype_mk _
  have hFm_t : Measurable (fun p : Icc a t × Ω ↦ F p.1.1 p.2) :=
    hFm.comp ((hincl.measurable.comp measurable_fst).prodMk measurable_snd)
  have hFcad_t : ∀ om, IsCadlag (fun u : Icc a t ↦ F u.1 om) := fun om ↦
    isCadlag_restrict_Icc (Icc_subset_Icc le_rfl ht.2) (F · om) (hF_cad om)
  have hsub_t : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hpow := measurable_and_integral_intervalIntegral_abs_pow_le ht.1 (q := 2) (by omega)
    hFm_t hFcad_t (fun u hu ↦ (hF2 u (hsub_t hu)).1) hC (fun u hu ↦ (hF2 u (hsub_t hu)).2)
  have hpt : ∀ om, (∫ r in a..t, F r om) ^ 2 ≤ (∫ r in a..t, |F r om|) ^ 2 := fun om ↦ by
    have habs :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun r ↦ F r om) ht.1
    rw [← sq_abs (∫ r in a..t, F r om)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint : Integrable (fun om ↦ (∫ r in a..t, F r om) ^ 2) μ :=
    hpow.2.1.mono' ((hm.pow_const 2).aestronglyMeasurable) (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
  have hbd : ∫ om, (∫ r in a..t, F r om) ^ 2 ∂μ ≤ (b - a) ^ 2 * C := by
    calc ∫ om, (∫ r in a..t, F r om) ^ 2 ∂μ
        ≤ ∫ om, (∫ r in a..t, |F r om|) ^ 2 ∂μ := integral_mono hint hpow.2.1 hpt
      _ ≤ (t - a) ^ (2 - 1) * (t - a) * C := hpow.2.2
      _ = (t - a) ^ 2 * C := by ring
      _ ≤ (b - a) ^ 2 * C := by
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a) 2) hC
  exact ⟨hm, hint, hbd⟩

lemma measurable_rescaled_Z'_joint {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hT : 0 ≤ T) {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (x : ℤ) :
    Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ Z' ((N : ℝ) ^ 2 * p.1.1) x p.2) := by
  have hZjm := jointMeasurable_Z'_of_upgraded hU (mul_nonneg (sq_nonneg _) hT) le_rfl le_rfl x
  let scale : Icc (0 : ℝ) T → Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) := fun r ↦
    ⟨(N : ℝ) ^ 2 * r.1, mul_nonneg (sq_nonneg _) r.2.1,
      mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩
  have hscale_m : Measurable scale :=
    ((continuous_const.mul continuous_subtype_val).subtype_mk fun r ↦
      ⟨mul_nonneg (sq_nonneg _) r.2.1,
        mul_le_mul_of_nonneg_left r.2.2 (sq_nonneg _)⟩).measurable
  exact hZjm.comp ((hscale_m.comp measurable_fst).prodMk measurable_snd)

lemma rescaledHeatMartBox_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable (rescaledHeatMartBox α N φ K₀ Z' D' t) := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  refine measurable_const.mul (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul ?_)
  exact (hU.M'_sm _ htN x).measurable.mono (𝒢.le _) le_rfl

lemma rescaledQuadBox_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (φ : ℝ → ℝ) (K₀ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable (fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
      rescaledCovIntegralBox lam N φ K₀ Z' E' t om) := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have heq : (fun om ↦ rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
        rescaledCovIntegralBox lam N φ K₀ Z' E' t om) =
      fun om ↦ ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
        ∑ y ∈ DiscreteHeat.latticeBox L,
          (φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ))) *
            microscopicBracketMartingale α lam N Z' D' E' x y ((N : ℝ) ^ 2 * t) om := by
    ext om
    simp only [rescaledHeatMartBox_def, rescaledCovIntegralBox_def,
      microscopicBracketMartingale_def]
    rw [mul_pow, inv_pow,
      sq (∑ x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2), _),
      Finset.sum_mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub]; congr 2
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
    Finset.measurable_sum _ fun y _ ↦ measurable_const.mul ?_)
  exact (hU.B'_sm _ htN x y).measurable.mono (𝒢.le _) le_rfl

private lemma phi_eq_zero_of_abs_gt_box {φ : ℝ → ℝ} {K₀ : ℝ} {N : ℕ}
    (_hK₀ : 0 ≤ K₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hN : 1 ≤ N) {x : ℤ}
    (hx : (Nat.ceil (K₀ * (N : ℝ)) + 1 : ℝ) ≤ |(x : ℝ)|) :
    φ ((x : ℝ) / (N : ℝ)) = 0 := by
  refine hsupp _ ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [abs_div, abs_of_pos hN_pos, le_div_iff₀ hN_pos]
  exact le_trans (by linarith [Nat.le_ceil (K₀ * (N : ℝ))]) hx

lemma phi_eq_zero_of_notMem_box {φ : ℝ → ℝ} {K₀ : ℝ} {N : ℕ}
    (hK₀ : 0 ≤ K₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hN : 1 ≤ N) {x : ℤ}
    (hx : x ∉ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)) :
    φ ((x : ℝ) / (N : ℝ)) = 0 := by
  refine phi_eq_zero_of_abs_gt_box hK₀ hsupp hN ?_
  rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc, not_and_or] at hx
  rcases hx with h | h
  · have h1 : ((Nat.ceil (K₀ * (N : ℝ)) + 1 : ℕ) : ℝ) ≤ (-(x : ℤ) : ℝ) := by
      exact_mod_cast (by omega : ((Nat.ceil (K₀ * (N : ℝ)) + 1 : ℕ) : ℤ) ≤ -x)
    push_cast at h1 ⊢
    exact h1.trans (neg_le_abs _)
  · have h1 : ((Nat.ceil (K₀ * (N : ℝ)) + 1 : ℕ) : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (by omega : ((Nat.ceil (K₀ * (N : ℝ)) + 1 : ℕ) : ℤ) ≤ x)
    push_cast at h1 ⊢
    exact h1.trans (le_abs_self _)

private lemma Z'_boxTrunc_aemeasurable_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    (L : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (x : ℤ) :
    AEMeasurable (fun om ↦
      if x ∈ DiscreteHeat.latticeBox L then Z' ((N : ℝ) ^ 2 * r) x om else 0) μ := by
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  by_cases hx : x ∈ DiscreteHeat.latticeBox L
  · simp only [hx, ↓reduceIte]
    have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) hr.1, mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)⟩
    exact ((hU.Z'_sm _ hrN x).measurable.mono (𝒢.le _) le_rfl).aemeasurable
  · simp only [hx, ↓reduceIte]; exact aemeasurable_const

private lemma Z'_boxTrunc_pow4_le_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} {K₀ C_p4 : ℝ} (hCp4 : 0 ≤ C_p4)
    (Z' : ℝ → ℤ → Ω → ℝ) {r : ℝ}
    (hZ'_p4 : ∀ x : ℤ, |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
      ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    (x : ℤ) :
    Integrable (fun om ↦
      |if x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
        then Z' ((N : ℝ) ^ 2 * r) x om else 0| ^ 4) μ ∧
    ∫ om, |if x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
        then Z' ((N : ℝ) ^ 2 * r) x om else 0| ^ 4 ∂μ ≤ C_p4 := by
  by_cases hx : x ∈ DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
  · simp only [hx, ↓reduceIte]
    rw [DiscreteHeat.latticeBox_def, Finset.mem_Icc] at hx
    exact hZ'_p4 x (abs_le.mpr ⟨by omega, by omega⟩)
  · simp only [hx, ↓reduceIte, abs_zero, zero_pow (by norm_num : 4 ≠ 0)]
    exact ⟨integrable_zero _ _ μ, by simpa using hCp4⟩

lemma covErrorPairing_L2_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCE : 0 ≤ C_E) (hT : 0 < T)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    {C_p4 : ℝ} (hCp4 : 0 ≤ C_p4)
    (hZ'_p4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let Y : Ω → ℝ := fun om ↦ ∫ r in (0 : ℝ)..t,
      microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)
    AEMeasurable Y μ ∧ Integrable (fun om ↦ |Y om| ^ 2) μ ∧
      ∫ om, |Y om| ^ 2 ∂μ ≤
        (C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4 := by
  intro Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : N ≠ 0 := by omega
  let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
  let S := DiscreteHeat.latticeBox L
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hY_eq : Y = fun om ↦
      ((rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2) -
        (rescaledHeatMartBox α N φ K₀ Z' D' t om ^ 2 -
          rescaledCovIntegralBox lam N φ K₀ Z' E' t om)) -
      lam ^ 2 * ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2 := by
    ext om
    have hcov := rescaledCovIntegralBox_sub_eq hN hU hK₀ hsupp h0_mem ht om
    have h0_val : rescaledCovIntegralBox lam N φ K₀ Z' E' 0 om = 0 := by
      simp [rescaledCovIntegralBox_def]
    rw [h0_val, sub_zero] at hcov
    linarith
  have hYm : Measurable Y := by
    rw [hY_eq]
    have hm_diag : Measurable (fun om ↦ ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) ^ 2 * Z' ((N : ℝ) ^ 2 * r) x om ^ 2) :=
      measurable_intervalIntegral_of_joint hT.le (measurable_const.mul
        (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
          ((measurable_rescaled_Z'_joint hT.le hU x).pow_const 2))) ht
    exact (((rescaledHeatMartBox_measurable hU φ K₀ ht).pow_const 2).sub
      (rescaledQuadBox_measurable hU φ K₀ ht)).sub (measurable_const.mul hm_diag)
  let F : ℝ → Ω → ℝ := fun r om ↦ ∑ x ∈ S, Z' ((N : ℝ) ^ 2 * r) x om ^ 2
  have hF_m : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ F p.1.1 p.2) :=
    Finset.measurable_sum _ fun x _ ↦ (measurable_rescaled_Z'_joint hT.le hU x).pow_const 2
  have hF_cad : ∀ om, IsCadlag (fun r : Icc (0 : ℝ) T ↦ F r.1 om) := fun om ↦
    isCadlag_finset_sum S fun x _ ↦
      (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)).continuous_comp (continuous_pow 2)
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (by linarith) hsupp hN hx
  let Z0 : ℝ → ℤ → Ω → ℝ := fun r x om ↦
    if x ∈ S then Z' ((N : ℝ) ^ 2 * r) x om else 0
  have hF2 : ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ |F r om| ^ 2) μ ∧
      ∫ om, |F r om| ^ 2 ∂μ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4 := fun r hr ↦ by
    have hsum := abs_sum_latticeBox_sq_L2_le hN hK₀ hCp4
      (Z'_boxTrunc_aemeasurable_aux hU L hr)
      (Z'_boxTrunc_pow4_le_aux hCp4 Z' (hZ'_p4 r hr))
    have hFeq : ∀ om, |F r om| ^ 2 = (∑ x ∈ S, Z0 r x om ^ 2) ^ 2 := fun om ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [Z0, hx]
    have hsum2 := hsum.2
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum2
    simpa only [Z0, ← hFeq] using hsum2
  have hF_sq := measurable_and_integral_intervalIntegral_sq_le hT.le hF_m hF_cad
    (by positivity) hF2 ht
  let M_E : ℝ := C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (N : ℝ)⁻¹
  have hME_nn : 0 ≤ M_E := by dsimp only [M_E]; positivity
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have h0N : (0 : ℝ) ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩
  have hY_pt : ∀ om, |Y om| ≤ M_E * ∫ r in (0 : ℝ)..t, F r om := fun om ↦ by
    have hE_ii : IntervalIntegrable
        (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om))
        volume 0 t := by
      have heq_e : (fun r ↦ microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)) =
          fun r ↦ ∑ x ∈ S, ∑ y ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om := by
        ext r
        rw [microscopicCovErrorPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ by
          rw [Finset.mem_product, not_and_or] at hp
          rcases hp with hx | hy
          · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
          · rw [hS_trunc p.2 hy, mul_zero, zero_mul]]
        exact Finset.sum_product' (s := S) (t := S) (f := fun x y ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)
      have hi_E : ∀ x y : ℤ, IntervalIntegrable
          (fun u ↦ E' u x y om) volume 0 ((N : ℝ) ^ 2 * t) := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy
          have hcad_Z2 : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' u.1 x om ^ 2) :=
            (hU.Z'_cad om x).continuous_comp (continuous_pow 2)
          have hi_diag0 : IntervalIntegrable (fun u ↦ Z' u x om ^ 2) volume
              0 ((N : ℝ) ^ 2 * t) :=
            DiscreteHeat.intervalIntegrable_of_isCadlag
              (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl htN.2)
                (fun u ↦ Z' u x om ^ 2) hcad_Z2)
              ⟨le_rfl, htN.1⟩ ⟨htN.1, le_rfl⟩
          have hi_diag := hi_diag0.const_mul (lam ^ 2 * (N : ℝ)⁻¹)
          have heq : (fun u ↦ E' u x x om) = fun u ↦
              microscopicCovDensity lam N Z' E' u x x om -
                lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 := by
            ext u; simp [microscopicCovDensity_def]
          rw [heq]; exact (hU.cov_int om x x _ htN).sub hi_diag
        · have heq : (fun u ↦ E' u x y om) =
              fun u ↦ microscopicCovDensity lam N Z' E' u x y om := by
            ext u; simp [microscopicCovDensity_def, hxy]
          rw [heq]; exact hU.cov_int om x y _ htN
      rw [heq_e]
      have hsum_ii : IntervalIntegrable (∑ x ∈ S, ∑ y ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) x y om) volume 0 t :=
        IntervalIntegrable.sum _ fun x _ ↦ IntervalIntegrable.sum _ fun y _ ↦ by
          have hcomp := (hi_E x y).comp_mul_left (c := (N : ℝ) ^ 2)
          rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp
          exact hcomp.const_mul _
      have heq2 : (fun r ↦ ∑ x ∈ S, ∑ y ∈ S,
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
            E' ((N : ℝ) ^ 2 * r) x y om) =
          ∑ x ∈ S, ∑ y ∈ S, fun r ↦
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om := by
        ext r; simp only [Finset.sum_apply]
      rw [heq2]; exact hsum_ii
    have hE_pt : ∀ r ∈ Icc (0 : ℝ) t,
        |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| ≤ M_E * F r om :=
      fun r hr ↦ by
        have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
          ⟨mul_nonneg (sq_nonneg _) hr.1,
            mul_le_mul_of_nonneg_left (hr.2.trans ht.2) (sq_nonneg _)⟩
        rw [microscopicCovErrorPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S ×ˢ S)
          (fun p hp ↦ by
            rw [Finset.mem_product, not_and_or] at hp
            rcases hp with hx | hy
            · rw [hS_trunc p.1 hx, zero_mul, zero_mul]
            · rw [hS_trunc p.2 hy, mul_zero, zero_mul])]
        rw [Finset.sum_product' (s := S) (t := S) (f := fun x y ↦
          φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) * E' ((N : ℝ) ^ 2 * r) x y om)]
        have hsum_abs : |∑ x ∈ S, ∑ y ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
              E' ((N : ℝ) ^ 2 * r) x y om| ≤
            C₀ ^ 2 * ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul ?_ le_rfl (abs_nonneg _) (sq_nonneg C₀)
          rw [sq]; exact mul_le_mul (hφ_bd _) (hφ_bd _) (abs_nonneg _) hC₀
        have hE_tight : ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
            C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * F r om := by
          have h1 : ∀ x ∈ S, ∀ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| ≤
              if |x - y| ≤ (R : ℤ) then
                C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2) else 0 :=
            fun x _ y _ ↦ by
              by_cases hR : |x - y| ≤ (R : ℤ)
              · simp only [hR, ↓reduceIte]
                calc |E' ((N : ℝ) ^ 2 * r) x y om|
                    ≤ C_E * (N : ℝ)⁻¹ * |Z' ((N : ℝ) ^ 2 * r) x om| *
                        |Z' ((N : ℝ) ^ 2 * r) y om| := hU.E'_bd om x y _ hrN
                  _ ≤ C_E * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) *
                        (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2)) := by
                      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      nlinarith [sq_nonneg (|Z' ((N : ℝ) ^ 2 * r) x om| -
                        |Z' ((N : ℝ) ^ 2 * r) y om|),
                        sq_abs (Z' ((N : ℝ) ^ 2 * r) x om),
                        sq_abs (Z' ((N : ℝ) ^ 2 * r) y om)]
                  _ = _ := by ring
              · simp only [hR, ↓reduceIte, hU.E'_range om x y (lt_of_not_ge hR) _ hrN,
                  abs_zero, le_rfl]
          refine (Finset.sum_le_sum fun x hx ↦
            Finset.sum_le_sum fun y hy ↦ h1 x hx y hy).trans ?_
          have hterm : ∀ x y : ℤ, (if |x - y| ≤ (R : ℤ) then
                C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  (Z' ((N : ℝ) ^ 2 * r) x om ^ 2 + Z' ((N : ℝ) ^ 2 * r) y om ^ 2) else 0) =
              C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                ((if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
                 (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0)) :=
            fun x y ↦ by split_ifs <;> ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
          have hcard : ∀ z : ℤ,
              ((S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card : ℝ) ≤ 2 * (R : ℝ) + 1 :=
            fun z ↦ by
              have hsub : S.filter (fun w ↦ |z - w| ≤ (R : ℤ)) ⊆
                  Finset.Icc (z - (R : ℤ)) (z + (R : ℤ)) := by
                intro w hw
                rw [Finset.mem_filter] at hw
                rw [Finset.mem_Icc]
                have h := abs_le.mp hw.2
                omega
              have hle : (S.filter (fun w ↦ |z - w| ≤ (R : ℤ))).card ≤ 2 * R + 1 :=
                (Finset.card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
              exact_mod_cast hle
          have hsum1 : ∑ x ∈ S, ∑ y ∈ S,
                (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) ≤
              (2 * (R : ℝ) + 1) * F r om := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard x) (sq_nonneg _)
          have hsum2 : ∑ x ∈ S, ∑ y ∈ S,
                (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) ≤
              (2 * (R : ℝ) + 1) * F r om := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_
            have heq_f : ∑ x ∈ S,
                  (if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0) =
                ∑ x ∈ S.filter (fun x ↦ |y - x| ≤ (R : ℤ)),
                  Z' ((N : ℝ) ^ 2 * r) y om ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [abs_sub_comm]
            rw [heq_f, Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard y) (sq_nonneg _)
          calc C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                ((∑ x ∈ S, ∑ y ∈ S,
                    if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) x om ^ 2 else 0) +
                 (∑ x ∈ S, ∑ y ∈ S,
                    if |x - y| ≤ (R : ℤ) then Z' ((N : ℝ) ^ 2 * r) y om ^ 2 else 0))
              ≤ C_E * (N : ℝ)⁻¹ * (1 / 2 : ℝ) *
                  ((2 * (R : ℝ) + 1) * F r om + (2 * (R : ℝ) + 1) * F r om) :=
                mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by positivity)
            _ = _ := by ring
        calc |∑ x ∈ S, ∑ y ∈ S, φ ((x : ℝ) / (N : ℝ)) * φ ((y : ℝ) / (N : ℝ)) *
                E' ((N : ℝ) ^ 2 * r) x y om|
            ≤ C₀ ^ 2 * ∑ x ∈ S, ∑ y ∈ S, |E' ((N : ℝ) ^ 2 * r) x y om| := hsum_abs
          _ ≤ C₀ ^ 2 * (C_E * (2 * (R : ℝ) + 1) * (N : ℝ)⁻¹ * F r om) :=
              mul_le_mul_of_nonneg_left hE_tight (sq_nonneg _)
          _ = M_E * F r om := by dsimp only [M_E]; ring
    have hiF : IntervalIntegrable (fun r ↦ M_E * F r om) volume 0 t :=
      (DiscreteHeat.intervalIntegrable_of_isCadlag (isCadlag_restrict_Icc
        (Icc_subset_Icc le_rfl ht.2) (F · om) (hF_cad om))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).const_mul M_E
    calc |Y om|
        ≤ ∫ r in (0 : ℝ)..t,
            |microscopicCovErrorPairing N φ (E' ((N : ℝ) ^ 2 * r) · · om)| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
      _ ≤ ∫ r in (0 : ℝ)..t, M_E * F r om :=
          intervalIntegral.integral_mono_on ht.1 hE_ii.abs hiF fun r hr ↦ hE_pt r hr
      _ = M_E * ∫ r in (0 : ℝ)..t, F r om := intervalIntegral.integral_const_mul _ _
  have hY2_pt : ∀ om,
      |Y om| ^ 2 ≤ M_E ^ 2 * (∫ r in (0 : ℝ)..t, F r om) ^ 2 := fun om ↦ by
    calc |Y om| ^ 2 ≤ (M_E * ∫ r in (0 : ℝ)..t, F r om) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hY_pt om) 2
      _ = M_E ^ 2 * (∫ r in (0 : ℝ)..t, F r om) ^ 2 := by ring
  have hint2 : Integrable (fun om ↦ |Y om| ^ 2) μ :=
    (hF_sq.2.1.const_mul _).mono'
      (((continuous_abs.measurable.comp hYm).pow_const 2).aestronglyMeasurable)
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hY2_pt om)
  refine ⟨hYm.aemeasurable, hint2, ?_⟩
  calc ∫ om, |Y om| ^ 2 ∂μ
      ≤ ∫ om, M_E ^ 2 * (∫ r in (0 : ℝ)..t, F r om) ^ 2 ∂μ :=
        integral_mono hint2 (hF_sq.2.1.const_mul _) hY2_pt
    _ = M_E ^ 2 * ∫ om, (∫ r in (0 : ℝ)..t, F r om) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ M_E ^ 2 * ((T - 0) ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4)) := by
        gcongr; exact hF_sq.2.2
    _ = (C_E * (2 * (R : ℝ) + 1) * C₀ ^ 2 * (2 * K₀ + 7) * T) ^ 2 * C_p4 := by
        dsimp only [M_E]; field_simp [hN_pos.ne']; ring

private lemma abs_sum_latticeBox_L4_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (hN : 1 ≤ N) {K₀ C_p4 : ℝ} (hK₀ : 1 ≤ K₀)
    (hCp4 : 0 ≤ C_p4) {u : ℤ → Ω → ℝ} (hum : ∀ x : ℤ, AEMeasurable (u x) μ)
    (hu4 : ∀ x : ℤ,
      Integrable (fun om ↦ |u x om| ^ 4) μ ∧ ∫ om, |u x om| ^ 4 ∂μ ≤ C_p4) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    Integrable (fun om ↦ (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 4) μ ∧
    ∫ om, (∑ x ∈ DiscreteHeat.latticeBox L, |u x om|) ^ 4 ∂μ ≤
      ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := by
  intro L
  let S := DiscreteHeat.latticeBox L
  have hsq := abs_sum_latticeBox_sq_L2_le hN hK₀ hCp4 hum hu4
  have hpt : ∀ om : Ω, (∑ x ∈ S, |u x om|) ^ 4 ≤
      (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 := fun om ↦ by
    have hcs : (∑ x ∈ S, |u x om|) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, u x om ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun x ↦ |u x om|)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] using h
    calc (∑ x ∈ S, |u x om|) ^ 4 = ((∑ x ∈ S, |u x om|) ^ 2) ^ 2 := by ring
      _ ≤ ((S.card : ℝ) * ∑ x ∈ S, u x om ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
      _ = (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 := by ring
  have hm1 : AEMeasurable (fun om ↦ ∑ x ∈ S, |u x om|) μ :=
    Finset.aemeasurable_fun_sum S fun x _ ↦ continuous_abs.measurable.comp_aemeasurable (hum x)
  have hmaj : Integrable (fun om ↦ (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2) μ :=
    hsq.2.1.const_mul _
  have hint4 : Integrable (fun om ↦ (∑ x ∈ S, |u x om|) ^ 4) μ :=
    hmaj.mono' (hm1.pow_const 4).aestronglyMeasurable (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) 4)]
      exact hpt om)
  have hcard : (S.card : ℝ) ≤ (2 * K₀ + 7) * (N : ℝ) := latticeBox_card_le hK₀ hN
  refine ⟨hint4, ?_⟩
  calc ∫ om, (∑ x ∈ S, |u x om|) ^ 4 ∂μ
      ≤ ∫ om, (S.card : ℝ) ^ 2 * (∑ x ∈ S, u x om ^ 2) ^ 2 ∂μ :=
        integral_mono hint4 hmaj hpt
    _ = (S.card : ℝ) ^ 2 * ∫ om, (∑ x ∈ S, u x om ^ 2) ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 2 * (((2 * K₀ + 7) * (N : ℝ)) ^ 2 * C_p4) := by
        refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hsq.2.2
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := by ring

lemma driftPairing_L4_le_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {Z D : ℝ → ℤ → Ω → ℝ}
    {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hT : 0 < T)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {φ : ℝ → ℝ} {K₀ C₀ : ℝ} (hK₀ : 1 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) (hφ_bd : ∀ z : ℝ, |φ z| ≤ C₀)
    {C_p4 : ℝ} (hCp4 : 0 ≤ C_p4)
    (hZ'_p4 : ∀ r ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      |x| ≤ (Nat.ceil (K₀ * (N : ℝ)) + 2 : ℤ) →
        Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4) μ ∧
        ∫ om, |Z' ((N : ℝ) ^ 2 * r) x om| ^ 4 ∂μ ≤ C_p4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    let Y : Ω → ℝ := fun om ↦ ∫ r in (0 : ℝ)..t,
      microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)
    AEMeasurable Y μ ∧ Integrable (fun om ↦ |Y om| ^ 4) μ ∧
      ∫ om, |Y om| ^ 4 ∂μ ≤ (C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4 := by
  intro Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN0 : N ≠ 0 := by omega
  let S := DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2)
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hY_eq : Y = fun om ↦
      ((N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om -
        (N : ℝ)⁻¹ * ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om -
        (α / 2) * ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
          ((N : ℝ) ^ 2 *
            DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
            Z' ((N : ℝ) ^ 2 * r) x om) -
      rescaledHeatMartBox α N φ K₀ Z' D' t om := by
    ext om
    have hdec := rescaledHeatMartBox_eq_discrete_decomp hN hU hK₀ hsupp ht om
    linarith
  have hYm : Measurable Y := by
    rw [hY_eq]
    have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
    have h0N : (0 : ℝ) ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      ⟨le_rfl, mul_nonneg (sq_nonneg _) hT.le⟩
    have hm1 : Measurable (fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) * Z' ((N : ℝ) ^ 2 * t) x om) :=
      measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hU.Z'_sm _ htN x).measurable.mono (𝒢.le _) le_rfl))
    have hm2 : Measurable (fun om ↦ (N : ℝ)⁻¹ * ∑ x ∈ S,
        φ ((x : ℝ) / (N : ℝ)) * Z' 0 x om) :=
      measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        measurable_const.mul ((hU.Z'_sm _ h0N x).measurable.mono (𝒢.le _) le_rfl))
    have hm3 : Measurable (fun om ↦ ∫ r in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ x ∈ S,
        ((N : ℝ) ^ 2 *
          DiscreteHeat.discreteLaplacian (fun y ↦ φ ((y : ℝ) / (N : ℝ))) x) *
          Z' ((N : ℝ) ^ 2 * r) x om) :=
      measurable_intervalIntegral_of_joint hT.le (measurable_const.mul
        (Finset.measurable_sum _ fun x _ ↦ measurable_const.mul
          (measurable_rescaled_Z'_joint hT.le hU x))) ht
    exact ((hm1.sub hm2).sub (measurable_const.mul hm3)).sub
      (rescaledHeatMartBox_measurable hU φ K₀ ht)
  let F : ℝ → Ω → ℝ := fun r om ↦ ∑ x ∈ S, |Z' ((N : ℝ) ^ 2 * r) x om|
  have hF_m : Measurable (fun p : Icc (0 : ℝ) T × Ω ↦ F p.1.1 p.2) :=
    Finset.measurable_sum _ fun x _ ↦
      continuous_abs.measurable.comp (measurable_rescaled_Z'_joint hT.le hU x)
  have hF_cad : ∀ om, IsCadlag (fun r : Icc (0 : ℝ) T ↦ F r.1 om) := fun om ↦
    isCadlag_finset_sum S fun x _ ↦
      (isCadlag_comp_mul_pos (sq_pos_of_pos hN_pos) le_rfl (Z' · x om)
        (hU.Z'_cad om x)).continuous_comp continuous_abs
  have hS_trunc : ∀ x : ℤ, x ∉ S → φ ((x : ℝ) / (N : ℝ)) = 0 :=
    fun x hx ↦ phi_eq_zero_of_notMem_box (by linarith) hsupp hN hx
  let Z0 : ℝ → ℤ → Ω → ℝ := fun r x om ↦
    if x ∈ S then Z' ((N : ℝ) ^ 2 * r) x om else 0
  have hF4 : ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ |F r om| ^ 4) μ ∧
      ∫ om, |F r om| ^ 4 ∂μ ≤ ((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4 := fun r hr ↦ by
    have hsum := abs_sum_latticeBox_L4_le hN hK₀ hCp4
      (Z'_boxTrunc_aemeasurable_aux hU (Nat.ceil (K₀ * (N : ℝ)) + 2) hr)
      (Z'_boxTrunc_pow4_le_aux hCp4 Z' (hZ'_p4 r hr))
    have hFeq : ∀ om, |F r om| ^ 4 = (∑ x ∈ S, |Z0 r x om|) ^ 4 := fun om ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      congr 1; exact Finset.sum_congr rfl fun x hx ↦ by simp [Z0, hx]
    have hsum1 := hsum.1
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum1
    have hsum2 := hsum.2
    rw [show DiscreteHeat.latticeBox (Nat.ceil (K₀ * (N : ℝ)) + 2) = S from rfl] at hsum2
    refine ⟨?_, ?_⟩
    · simpa only [Z0, ← hFeq] using hsum1
    · simpa only [Z0, ← hFeq] using hsum2
  have hincl : Continuous (fun u : Icc 0 t ↦ (⟨u.1, u.2.1, u.2.2.trans ht.2⟩ : Icc 0 T)) :=
    continuous_subtype_val.subtype_mk _
  have hF_t4 := measurable_and_integral_intervalIntegral_abs_pow_le ht.1 (q := 4) (by omega)
    (hF_m.comp ((hincl.measurable.comp measurable_fst).prodMk measurable_snd))
    (fun om ↦ isCadlag_restrict_Icc (Icc_subset_Icc le_rfl ht.2) (F · om) (hF_cad om))
    (fun r hr ↦ (hF4 r ⟨hr.1, hr.2.trans ht.2⟩).1) (by positivity)
    (fun r hr ↦ (hF4 r ⟨hr.1, hr.2.trans ht.2⟩).2)
  let M_D : ℝ := C_D * C₀ * (N : ℝ)⁻¹
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  have htN : (N : ℝ) ^ 2 * t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
    ⟨mul_nonneg (sq_nonneg _) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)⟩
  have hY_pt : ∀ om, |Y om| ≤ M_D * ∫ r in (0 : ℝ)..t, |F r om| := fun om ↦ by
    have hD_ii : IntervalIntegrable
        (fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) volume 0 t := by
      have heq_d : (fun r ↦ microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)) =
          fun r ↦ (N : ℝ) * ∑ x ∈ S,
            φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
        ext r
        rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S) fun x hx ↦ by rw [hS_trunc x hx, zero_mul]]
      rw [heq_d]
      have h_res : ∀ x : ℤ,
          IntervalIntegrable (fun u ↦ D' u x om) volume 0 ((N : ℝ) ^ 2 * t) := fun x ↦ by
        have hL_cad : IsCadlag (fun u : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' u.1 · om) x) := by
          simp only [DiscreteHeat.discreteLaplacian_def]
          exact isCadlag_const_mul (α / 2)
            (((hU.Z'_cad om (x + 1)).add (hU.Z'_cad om (x - 1))).sub
              (isCadlag_const_mul 2 (hU.Z'_cad om x)))
        have hiL : IntervalIntegrable
            (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x)
            volume 0 ((N : ℝ) ^ 2 * t) :=
          DiscreteHeat.intervalIntegrable_of_isCadlag
            (isCadlag_restrict_Icc (Icc_subset_Icc le_rfl htN.2)
              (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x) hL_cad)
            ⟨le_rfl, htN.1⟩ ⟨htN.1, le_rfl⟩
        have hiSum := hU.drift_int om x ((N : ℝ) ^ 2 * t) htN
        have heq_diff : (fun u ↦ D' u x om) = fun u ↦
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) -
              (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x := by ext u; ring
        rw [heq_diff]; exact hiSum.sub hiL
      have hsum_ii : IntervalIntegrable (∑ x ∈ S, fun r ↦
          φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume 0 t :=
        IntervalIntegrable.sum _ fun x _ ↦ by
          have hcomp := (h_res x).comp_mul_left (c := (N : ℝ) ^ 2)
          rw [zero_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hN_pos.ne')] at hcomp
          exact hcomp.const_mul _
      have h0 : IntervalIntegrable (fun r ↦
          ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) volume 0 t := by
        have heq : (fun r ↦
            ∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om) =
            ∑ x ∈ S, fun r ↦ φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om := by
          ext r; simp only [Finset.sum_apply]
        rw [heq]; exact hsum_ii
      exact h0.const_mul _
    have hD_pt : ∀ r ∈ Icc (0 : ℝ) t,
        |microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)| ≤ M_D * |F r om| :=
      fun r hr ↦ by
        have hrN : (N : ℝ) ^ 2 * r ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
          ⟨mul_nonneg (sq_nonneg _) hr.1,
            mul_le_mul_of_nonneg_left (hr.2.trans ht.2) (sq_nonneg _)⟩
        rw [microscopicDriftPairing_def]; simp only [hN0, ↓reduceIte]
        rw [tsum_eq_sum (s := S) (fun x hx ↦ by rw [hS_trunc x hx, zero_mul])]
        rw [abs_mul, abs_of_pos hN_pos]
        calc (N : ℝ) * |∑ x ∈ S, φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om|
            ≤ (N : ℝ) * ∑ x ∈ S,
                |φ ((x : ℝ) / (N : ℝ)) * D' ((N : ℝ) ^ 2 * r) x om| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN_pos.le
          _ ≤ (N : ℝ) * ∑ x ∈ S,
                (C₀ * C_D * ((N : ℝ) ^ 2)⁻¹) * |Z' ((N : ℝ) ^ 2 * r) x om| := by
              gcongr with x
              rw [abs_mul, mul_assoc, mul_assoc]
              exact mul_le_mul (hφ_bd _)
                (by simpa [mul_assoc] using hU.D'_bd om x _ hrN) (abs_nonneg _) hC₀
          _ = M_D * F r om := by
              rw [← Finset.mul_sum]; dsimp only [M_D, F]; field_simp [hN_pos.ne']
          _ = M_D * |F r om| := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    have hiF : IntervalIntegrable (fun r ↦ M_D * |F r om|) volume 0 t :=
      ((DiscreteHeat.intervalIntegrable_of_isCadlag (isCadlag_restrict_Icc
        (Icc_subset_Icc le_rfl ht.2) (F · om) (hF_cad om))
        ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩).abs).const_mul M_D
    calc |Y om|
        ≤ ∫ r in (0 : ℝ)..t, |microscopicDriftPairing N φ (D' ((N : ℝ) ^ 2 * r) · om)| :=
          intervalIntegral.abs_integral_le_integral_abs (μ := volume) ht.1
      _ ≤ ∫ r in (0 : ℝ)..t, M_D * |F r om| :=
          intervalIntegral.integral_mono_on ht.1 hD_ii.abs hiF fun r hr ↦ hD_pt r hr
      _ = M_D * ∫ r in (0 : ℝ)..t, |F r om| := intervalIntegral.integral_const_mul _ _
  have hY4_pt : ∀ om,
      |Y om| ^ 4 ≤ M_D ^ 4 * (∫ r in (0 : ℝ)..t, |F r om|) ^ 4 := fun om ↦ by
    calc |Y om| ^ 4 ≤ (M_D * ∫ r in (0 : ℝ)..t, |F r om|) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) (hY_pt om) 4
      _ = M_D ^ 4 * (∫ r in (0 : ℝ)..t, |F r om|) ^ 4 := by ring
  have hint4 : Integrable (fun om ↦ |Y om| ^ 4) μ :=
    (hF_t4.2.1.const_mul _).mono'
      (((continuous_abs.measurable.comp hYm).pow_const 4).aestronglyMeasurable)
      (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hY4_pt om)
  refine ⟨hYm.aemeasurable, hint4, ?_⟩
  calc ∫ om, |Y om| ^ 4 ∂μ
      ≤ ∫ om, M_D ^ 4 * (∫ r in (0 : ℝ)..t, |F r om|) ^ 4 ∂μ :=
        integral_mono hint4 (hF_t4.2.1.const_mul _) hY4_pt
    _ = M_D ^ 4 * ∫ om, (∫ r in (0 : ℝ)..t, |F r om|) ^ 4 ∂μ := integral_const_mul _ _
    _ ≤ M_D ^ 4 * ((t - 0) ^ (4 - 1) * (t - 0) * (((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4)) := by
        gcongr; exact hF_t4.2.2
    _ ≤ M_D ^ 4 * (T ^ 4 * (((2 * K₀ + 7) * (N : ℝ)) ^ 4 * C_p4)) := by
        have ht4 : (t - 0) ^ (4 - 1) * (t - 0) = t ^ 4 := by ring
        rw [ht4]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 4) (by positivity))
          (by positivity)
    _ = (C_D * C₀ * (2 * K₀ + 7) * T) ^ 4 * C_p4 := by
        dsimp only [M_D]; field_simp [hN_pos.ne']

lemma abs_lineSpatialPairing_spatialLinearInterp_le {ψ : ℝ → ℝ}
    {K₀ C_ψ C₁ : ℝ} (hK₀ : 1 ≤ K₀) (hC₁ : 0 ≤ C₁)
    (hψ_cont : Continuous ψ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → ψ z = 0)
    (hψ_bd : ∀ z : ℝ, |ψ z| ≤ C_ψ)
    (hψ_lip : ∀ z₁ z₂, |ψ z₁ - ψ z₂| ≤ C₁ * |z₁ - z₂|)
    {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |lineSpatialPairing (spatialLinearInterp N u) ψ| ≤
      (C_ψ + 2 * C₁ * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsub := abs_lineSpatialPairing_spatialLinearInterp_sub_le hK₀ hC₁ hψ_cont hsupp
    hψ_lip hN u
  have hsum : |(N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
      ψ ((x : ℝ) / (N : ℝ)) * u x| ≤
      C_ψ * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos), mul_comm C_ψ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hψ_bd _) (abs_nonneg _)
  let S : ℝ := (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L,
    ψ ((x : ℝ) / (N : ℝ)) * u x
  have htri : |lineSpatialPairing (spatialLinearInterp N u) ψ| ≤
      |lineSpatialPairing (spatialLinearInterp N u) ψ - S| + |S| := by
    simpa only [sub_add_cancel] using
      abs_add_le (lineSpatialPairing (spatialLinearInterp N u) ψ - S) S
  calc |lineSpatialPairing (spatialLinearInterp N u) ψ|
      ≤ |lineSpatialPairing (spatialLinearInterp N u) ψ - S| + |S| := htri
    _ ≤ 2 * C₁ * ((N : ℝ) ^ 2)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| +
        C_ψ * (N : ℝ)⁻¹ * ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := add_le_add hsub hsum
    _ = (C_ψ + 2 * C₁ * (N : ℝ)⁻¹) * (N : ℝ)⁻¹ *
        ∑ x ∈ DiscreteHeat.latticeBox L, |u x| := by ring

private lemma lineSpatialPairing_eq_sum_latticeCells_aux {f φ : ℝ → ℝ}
    (hf : Continuous f) (hφ : Continuous φ) {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0) {N : ℕ} (hN : 1 ≤ N) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    lineSpatialPairing f φ =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)), f y * φ y := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_ge : K₀ * (N : ℝ) + 2 ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (K₀ * (N : ℝ))]
  have hLN : K₀ < (L : ℝ) / (N : ℝ) := by rw [lt_div_iff₀ hN_pos]; linarith
  have hLN_pos : (0 : ℝ) < (L : ℝ) / (N : ℝ) := by positivity
  have hneg_div : -(L : ℝ) / (N : ℝ) = -((L : ℝ) / (N : ℝ)) := neg_div _ _
  have heq_Icc : lineSpatialPairing f φ =
      ∫ y in (-(L : ℝ) / (N : ℝ))..((L : ℝ) / (N : ℝ)), f y * φ y := by
    rw [lineSpatialPairing_def, intervalIntegral.integral_of_le
      (by linarith [hneg_div, hLN_pos]),
      ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hK : K₀ ≤ |y| := by
      rcases not_and_or.mp (mt mem_Icc.mpr hy) with h | h
      · have hlt : y < -(L : ℝ) / (N : ℝ) := not_le.mp h
        have hy_neg : y < 0 := by linarith [hneg_div, hLN_pos]
        rw [abs_of_neg hy_neg]; linarith [hneg_div]
      · have hgt : (L : ℝ) / (N : ℝ) < y := not_le.mp h
        have hy_pos : 0 < y := by linarith [hLN_pos]
        rw [abs_of_pos hy_pos]; linarith
    rw [hsupp y hK, mul_zero]
  rw [heq_Icc]
  let pts : ℕ → ℝ := fun k ↦ ((-(L : ℤ) + (k : ℤ) : ℤ) : ℝ) / (N : ℝ)
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := pts) (n := 2 * L) (f := fun y ↦ f y * φ y)
    fun k _ ↦ (hf.mul hφ).intervalIntegrable (pts k) (pts (k + 1))
  have hpts0 : pts 0 = -(L : ℝ) / (N : ℝ) := by simp [pts]
  have hpts2L : pts (2 * L) = (L : ℝ) / (N : ℝ) := by
    dsimp only [pts]; push_cast; ring
  rw [hpts0, hpts2L] at hsum_adj
  rw [← hsum_adj]
  refine Finset.sum_bij (fun k _ ↦ -(L : ℤ) + (k : ℤ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun x hx ↦ ⟨(x + (L : ℤ)).toNat, Finset.mem_range.mpr (by
      simp only [Finset.mem_Icc] at hx; omega), by
      simp only [Finset.mem_Icc] at hx; omega⟩)
    (fun k _ ↦ by
      dsimp only [pts]
      exact congr_arg₂ (fun a b ↦ ∫ y in a..b, f y * φ y)
        (by push_cast; ring) (by push_cast; ring))

lemma abs_lineSpatialPairing_spatialLinearInterp_sq_diff_le {φ : ℝ → ℝ}
    {K₀ C₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hφ_cont : Continuous φ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → φ z = 0)
    (hφ_bd : ∀ z, |φ z| ≤ C₀) {N : ℕ} (hN : 1 ≤ N) (u v : ℤ → ℝ) :
    let L : ℕ := Nat.ceil (K₀ * (N : ℝ)) + 2
    |lineSpatialPairing (fun y ↦ spatialLinearInterp N v y ^ 2) (fun y ↦ φ y ^ 2) -
        lineSpatialPairing (fun y ↦ spatialLinearInterp N u y ^ 2) (fun y ↦ φ y ^ 2)| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
        (|v x - u x| + |v (x + 1) - u (x + 1)|) *
          (|v x| + |u x| + |v (x + 1)| + |u (x + 1)|) := by
  intro L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcv := lineSpatialPairing_eq_sum_latticeCells_aux
    (f := fun y ↦ spatialLinearInterp N v y ^ 2) (φ := fun y ↦ φ y ^ 2)
    ((spatialLinearInterp N v).continuous.pow 2) (hφ_cont.pow 2) hK₀
    (fun z hz ↦ by rw [hsupp z hz, zero_pow two_ne_zero]) hN
  have hcu := lineSpatialPairing_eq_sum_latticeCells_aux
    (f := fun y ↦ spatialLinearInterp N u y ^ 2) (φ := fun y ↦ φ y ^ 2)
    ((spatialLinearInterp N u).continuous.pow 2) (hφ_cont.pow 2) hK₀
    (fun z hz ↦ by rw [hsupp z hz, zero_pow two_ne_zero]) hN
  rw [hcv, hcu, ← Finset.sum_sub_distrib]
  have hcell : ∀ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1),
      |(∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          spatialLinearInterp N v y ^ 2 * φ y ^ 2) -
        ∫ y in ((x : ℝ) / (N : ℝ))..(((x + 1 : ℤ) : ℝ) / (N : ℝ)),
          spatialLinearInterp N u y ^ 2 * φ y ^ 2| ≤
      C₀ ^ 2 * (N : ℝ)⁻¹ * ((|v x - u x| + |v (x + 1) - u (x + 1)|) *
        (|v x| + |u x| + |v (x + 1)| + |u (x + 1)|)) := fun x _ ↦ by
    have hle : (x : ℝ) / (N : ℝ) ≤ ((x + 1 : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hiv : IntervalIntegrable (fun y : ℝ ↦ spatialLinearInterp N v y ^ 2 * φ y ^ 2)
        volume ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)) :=
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hiu : IntervalIntegrable (fun y : ℝ ↦ spatialLinearInterp N u y ^ 2 * φ y ^ 2)
        volume ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ)) :=
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_sub hiv hiu, ← Real.norm_eq_abs]
    have hae : ∀ᵐ y ∂volume.restrict
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))),
        |spatialLinearInterp N v y ^ 2 * φ y ^ 2 -
          spatialLinearInterp N u y ^ 2 * φ y ^ 2| ≤
        C₀ ^ 2 * ((|v x - u x| + |v (x + 1) - u (x + 1)|) *
          (|v x| + |u x| + |v (x + 1)| + |u (x + 1)|)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr Real.volume_singleton)] with y hy hy_ne
      have hy_lt : y < ((x + 1 : ℤ) : ℝ) / (N : ℝ) :=
        lt_of_le_of_ne hy.2 fun h ↦ hy_ne (by simpa using h)
      have hNy1 : (x : ℝ) < (N : ℝ) * y := (div_lt_iff₀' hN_pos).mp hy.1
      have hNy2 : (N : ℝ) * y < (x : ℝ) + 1 := by
        have := (lt_div_iff₀' hN_pos).mp hy_lt; push_cast at this; linarith
      have hfl : ⌊(N : ℝ) * y⌋ = x := Int.floor_eq_iff.mpr ⟨hNy1.le, hNy2⟩
      have hdv : |spatialLinearInterp N v y - spatialLinearInterp N u y| ≤
          |v x - u x| + |v (x + 1) - u (x + 1)| := by
        have hN0 : N ≠ 0 := by omega
        have heq_sub : spatialLinearInterp N v y - spatialLinearInterp N u y =
            spatialLinearInterp N (v - u) y := by
          simp only [spatialLinearInterp_apply_of_ne_zero hN0, Pi.sub_apply]
          ring
        rw [heq_sub]
        refine (abs_spatialLinearInterp_le_max hN _ y).trans ?_
        rw [hfl, Pi.sub_apply, Pi.sub_apply]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _))
          (le_add_of_nonneg_left (abs_nonneg _))
      have hav : |spatialLinearInterp N v y + spatialLinearInterp N u y| ≤
          |v x| + |u x| + |v (x + 1)| + |u (x + 1)| := by
        refine (abs_add_le _ _).trans ?_
        have hv : |spatialLinearInterp N v y| ≤ |v x| + |v (x + 1)| :=
          (abs_spatialLinearInterp_le_max hN v y).trans (by
            rw [hfl]
            exact max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (abs_nonneg _)))
        have hu : |spatialLinearInterp N u y| ≤ |u x| + |u (x + 1)| :=
          (abs_spatialLinearInterp_le_max hN u y).trans (by
            rw [hfl]
            exact max_le (le_add_of_nonneg_right (abs_nonneg _))
              (le_add_of_nonneg_left (abs_nonneg _)))
        linarith
      have hφ2 : φ y ^ 2 ≤ C₀ ^ 2 := by
        rw [← sq_abs (φ y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd y) 2
      have hfac : spatialLinearInterp N v y ^ 2 * φ y ^ 2 -
          spatialLinearInterp N u y ^ 2 * φ y ^ 2 =
          (spatialLinearInterp N v y - spatialLinearInterp N u y) *
            (spatialLinearInterp N v y + spatialLinearInterp N u y) * φ y ^ 2 := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (φ y))]
      calc _ ≤ (|v x - u x| + |v (x + 1) - u (x + 1)|) *
              (|v x| + |u x| + |v (x + 1)| + |u (x + 1)|) * C₀ ^ 2 :=
            mul_le_mul (mul_le_mul hdv hav (abs_nonneg _) (by positivity)) hφ2
              (sq_nonneg _) (by positivity)
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    rw [intervalIntegral.integral_of_le hle]
    have hi_l : IntegrableOn (fun y ↦
        ‖spatialLinearInterp N v y ^ 2 * φ y ^ 2 -
          spatialLinearInterp N u y ^ 2 * φ y ^ 2‖)
        (Ioc ((x : ℝ) / (N : ℝ)) (((x + 1 : ℤ) : ℝ) / (N : ℝ))) :=
      (((spatialLinearInterp N v).continuous.pow 2).mul (hφ_cont.pow 2) |>.sub
        (((spatialLinearInterp N u).continuous.pow 2).mul (hφ_cont.pow 2))).norm.continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine (setIntegral_mono_ae_restrict hi_l
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hae).trans ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
    have hdiff : ((x + 1 : ℤ) : ℝ) / (N : ℝ) - (x : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
      push_cast; ring
    rw [hdiff]; exact le_of_eq (by ring)
  calc |∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), (_ - _)|
      ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), _ := Finset.sum_le_sum hcell
    _ = C₀ ^ 2 * (N : ℝ)⁻¹ * ∑ x ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1), _ := by
        rw [← Finset.mul_sum]

end NearErrorL1Convergence

/-- `microscopicCovDensity` is even in the coupling constant $\lambda$. -/
@[simp] lemma microscopicCovDensity_neg_lam {Ω : Type*} (lam : ℝ) (N : ℕ)
    (Z : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity (-lam) N Z E u x y om = microscopicCovDensity lam N Z E u x y om := by
  simp [microscopicCovDensity_def]

end ProbabilityTheory.MicroscopicLimit
