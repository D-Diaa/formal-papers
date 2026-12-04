module

public import PaperLib.Statistics.Asymptotic.MaximumLikelihood.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Strong Consistency of Local Maximum Likelihood Estimators and Gaussian Witnesses

Following Cramér (1946) and Lehmann (1999, *Elements of Large-Sample Theory*, Chapter 7), this
module establishes strong consistency of measurable local maximizers under
`ProbabilityTheory.IsCramerRegularDensity`, together with multivariate Gaussian location regularity
and unidentifiable non-regularity witnesses:

1. **Support-clamped log-likelihood**: `ProbabilityTheory.clampedIidLogLik` restricts the sample
   log-likelihood to observations in the measurable support `S` for global measurable selection.
2. **Strong consistency**: `ProbabilityTheory.exists_stronglyConsistent_localMax_iidLogLik`
   constructs measurable estimators via Kuratowski–Ryll-Nardzewski selection on closed balls
   around `θ₀` that converge a.s. to `θ₀` and eventually attain unconstrained local maxima of
   `iidLogLik` and `∏ i, f (X i) θ` with vanishing score `iidScoreVec = 0`.
3. **Gaussian and non-regularity witnesses**:
   `ProbabilityTheory.densityFisherMatrix_gaussianLocation`,
   `ProbabilityTheory.isCramerRegularDensity_gaussianLocation`,
   `ProbabilityTheory.not_isCramerRegularDensity_const`, and
   `ProbabilityTheory.not_isCramerRegularDensity_const_gaussianPDFReal`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Support-Clamped Finite-Sample Log-Likelihood -/

section ClampedLogLik

variable {𝒳 ι : Type*}

/-- Support-clamped finite-sample log-likelihood on `S`. -/
def clampedIidLogLik (S : Set 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ} (x : Fin m → 𝒳)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : Fin m, S.indicator (fun z ↦ singleLogLik f z θ) (x i)

theorem clampedIidLogLik_def (S : Set 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ) {m : ℕ}
    (x : Fin m → 𝒳) : clampedIidLogLik S f x =
      fun θ ↦ ∑ i : Fin m, S.indicator (fun z ↦ singleLogLik f z θ) (x i) := by rfl

@[simp, grind =] theorem clampedIidLogLik_apply (S : Set 𝒳) (f : 𝒳 → EuclideanSpace ℝ ι → ℝ)
    {m : ℕ} (x : Fin m → 𝒳) (θ : EuclideanSpace ℝ ι) :
    clampedIidLogLik S f x θ = ∑ i : Fin m, S.indicator (fun z ↦ singleLogLik f z θ) (x i) := by rfl

/-- When all observations `x i` belong to `S`, `clampedIidLogLik S f x θ = iidLogLik f x θ`. -/
theorem clampedIidLogLik_eq_iidLogLik {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    {x : Fin m → 𝒳} (hx : ∀ i : Fin m, x i ∈ S) (θ : EuclideanSpace ℝ ι) :
    clampedIidLogLik S f x θ = iidLogLik f x θ := by
  rw [clampedIidLogLik_apply, iidLogLik_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hx i) _

end ClampedLogLik

/-! ### 2. Strong Consistency of Local Likelihood Maximizers -/

private lemma sum_fin_eq_sum_range {α : Type*} [AddCommMonoid α] (g : ℕ → α) (m : ℕ) :
    (∑ i : Fin m, g i.val) = ∑ i ∈ Finset.range m, g i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]; rfl

private lemma norm_le_card_mul_of_forall_abs_le {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℝ ι} {B : ℝ} (h : ∀ k : ι, |v.ofLp k| ≤ B) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * B := by
  classical
  have hv : v = ∑ k : ι, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  exact (hv ▸ norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
    simpa [norm_smul, PiLp.norm_single, Real.norm_eq_abs] using h k).trans_eq (by simp)

private lemma sum_le_mul_of_div_le {m : ℕ} (hm : (0 : ℝ) < m) {g : Fin m → ℝ} {C : ℝ}
    (h : (∑ i, g i) / (m : ℝ) ≤ C) : ∑ i, g i ≤ (m : ℝ) * C :=
  ((div_le_iff₀ hm).mp h).trans_eq (mul_comm _ _)

private lemma strong_law_fin_sum_of_hasLaw {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ : Measure 𝒳} {X : ℕ → Ω → 𝒳} (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (X n) P₀ P) {g : 𝒳 → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable g P₀) :
    ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ (∑ i : Fin m, g (X i.val ω)) / (m : ℝ))
      atTop (𝓝 (∫ x, g x ∂P₀)) := by
  have hint0 : Integrable (fun ω ↦ g (X 0 ω)) P := (integrable_map_measure
    hg_meas.aestronglyMeasurable (hlaw 0).aemeasurable).mp ((hlaw 0).map_eq.symm ▸ hg_int)
  have hmeq : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂P₀ := by
    rw [← integral_map (hlaw 0).aemeasurable hg_meas.aestronglyMeasurable, (hlaw 0).map_eq]
  filter_upwards [strong_law_ae_real (fun n ω ↦ g (X n ω)) hint0
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas) fun n ↦ (IdentDistrib.mk
      (hlaw n).aemeasurable (hlaw 0).aemeasurable ((hlaw n).map_eq.trans (hlaw 0).map_eq.symm)
      ).comp hg_meas] with ω hω
  exact hmeq ▸ hω.congr fun m ↦ by rw [← sum_fin_eq_sum_range]

private lemma exists_measurable_argmax_compact {ι Z : Type*} [Finite ι] [MeasurableSpace Z]
    {K : Set (EuclideanSpace ℝ ι)} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {g : Z → EuclideanSpace ℝ ι → ℝ} (hg_meas : ∀ θ ∈ K, Measurable (fun z ↦ g z θ))
    (hg_cont : ∀ z, ContinuousOn (g z) K) :
    ∃ φ : Z → EuclideanSpace ℝ ι, Measurable φ ∧ ∀ z, φ z ∈ K ∧ ∀ η ∈ K, g z η ≤ g z (φ z) := by
  let _ : Fintype ι := Fintype.ofFinite ι; have := hK_ne.to_subtype
  let Φ : Z → Set (EuclideanSpace ℝ ι) := fun z ↦ {θ ∈ K | ∀ η ∈ K, g z η ≤ g z θ}
  have h_ne (z : Z) : (Φ z).Nonempty := hK_comp.exists_isMaxOn hK_ne (hg_cont z)
  have h_closed (z : Z) : IsClosed (Φ z) := by
    rw [show Φ z = ⋂ η : K, K ∩ (g z) ⁻¹' Set.Ici (g z η.1) by
      ext θ; exact ⟨fun h ↦ mem_iInter.mpr fun η ↦ ⟨h.1, h.2 η.1 η.2⟩, fun h ↦
        ⟨(mem_iInter.mp h ⟨_, hK_ne.some_mem⟩).1, fun η hη ↦ (mem_iInter.mp h ⟨η, hη⟩).2⟩⟩]
    exact isClosed_iInter fun _ ↦ (hg_cont z).preimage_isClosed_of_isClosed hK_comp.isClosed
      isClosed_Ici
  have h_compact_inter {C : Set (EuclideanSpace ℝ ι)} (hC : IsCompact C) (hCK : C ⊆ K) :
      MeasurableSet {z | (Φ z ∩ C).Nonempty} := by
    rcases C.eq_empty_or_nonempty with rfl | hC_ne; · simp
    have := hC_ne.to_subtype; obtain ⟨dC, hdC⟩ := TopologicalSpace.exists_dense_seq C
    obtain ⟨dK, hdK⟩ := TopologicalSpace.exists_dense_seq K
    rw [show {z | (Φ z ∩ C).Nonempty} = ⋂ q : ℕ, ⋂ k : ℕ, ⋃ j : ℕ,
        {z | g z (dK q).1 - ((k : ℝ) + 1)⁻¹ ≤ g z (dC j).1} by
      ext z; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      refine ⟨fun ⟨y, hyΦ, hyC⟩ q k ↦ ?_, fun hall ↦ ?_⟩
      · obtain ⟨j, hj⟩ := hdC.exists_mem_open (isOpen_lt continuous_const (((hg_cont z).mono
          hCK).comp_continuous continuous_subtype_val fun c ↦ c.2)) ⟨⟨y, hyC⟩,
          sub_lt_self (g z y) (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)⟩
        exact ⟨j, (sub_le_sub_right (hyΦ.2 (dK q).1 (dK q).2) _).trans hj.le⟩
      · obtain ⟨y, hyC, hymax⟩ := hC.exists_isMaxOn hC_ne ((hg_cont z).mono hCK)
        refine ⟨y, ⟨hCK hyC, fun η hη ↦ ?_⟩, hyC⟩
        exact ((isClosed_le ((hg_cont z).comp_continuous continuous_subtype_val fun η ↦ η.2)
          (continuous_const (y := g z y))).closure_subset_iff.mpr
          (Set.range_subset_iff.mpr fun q ↦ le_of_forall_pos_le_add fun ε hε ↦ by
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨j, hj⟩ := hall q k
            have : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
            dsimp only [Function.comp_apply]
            linarith [show g z (dC j).1 ≤ g z y from hymax (dC j).2]))
          (hdK.closure_range ▸ mem_univ (⟨η, hη⟩ : K))]
    exact MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun j ↦
      measurableSet_le ((hg_meas _ (dK q).2).sub_const _) (hg_meas _ (hCK (dC j).2))
  have h_effros : MeasureTheory.IsEffrosMeasurable Φ := fun V hV ↦ by
    let _ : Nonempty (EuclideanSpace ℝ ι) := hK_ne.nonempty
    obtain ⟨b, hb⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ ι)
    let Pidx := {p : ℕ × ℕ // Metric.closedBall (b p.1) (((p.2 : ℝ) + 1)⁻¹) ⊆ V}
    have hV_eq : K ∩ V = ⋃ p : Pidx, K ∩ Metric.closedBall (b p.1.1) (((p.1.2 : ℝ) + 1)⁻¹) := by
      ext y; refine ⟨fun ⟨hyK, hyV⟩ ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp hV y hyV
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
        obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hb.closure_range ▸ mem_univ y) _
          (by positivity : 0 < ((n : ℝ) + 1)⁻¹)
        exact mem_iUnion.mpr ⟨⟨(k, n), fun w hw ↦ hball <| Metric.mem_ball.mpr <| by
          have : ((n : ℝ) + 1)⁻¹ < ε / 3 := by simpa [one_div] using hn
          linarith [Metric.mem_closedBall.mp hw, dist_triangle w (b k) y, dist_comm (b k) y]⟩,
          hyK, Metric.mem_closedBall.mpr hk.le⟩
      · obtain ⟨p, hyK, hyB⟩ := mem_iUnion.mp hy; exact ⟨hyK, p.2 hyB⟩
    rw [show SetValuedMap.preimage Φ V = ⋃ p : Pidx,
        {z | (Φ z ∩ (K ∩ Metric.closedBall (b p.1.1) (((p.1.2 : ℝ) + 1)⁻¹))).Nonempty} by
      ext z; simp only [SetValuedMap.mem_preimage_iff, show Φ z ∩ V = Φ z ∩ (K ∩ V) by
        ext y; exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩, hV_eq, inter_iUnion,
        nonempty_iUnion, mem_iUnion, mem_ofPred_eq]]
    exact MeasurableSet.iUnion fun p ↦
      h_compact_inter (hK_comp.inter_right Metric.isClosed_closedBall) inter_subset_left
  exact ⟨MeasureTheory.measurableSelection h_ne h_closed h_effros,
    MeasureTheory.measurable_measurableSelection h_ne h_closed h_effros,
    MeasureTheory.measurableSelection_mem h_ne h_closed h_effros⟩

section StrongConsistency

variable {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι] [DecidableEq ι]

/-- **Cramér–Lehmann strong consistency of local likelihood maximizers**: under
`IsCramerRegularDensity ν U S f θ₀`, there exists a sequence of measurable estimators
`θ_hat m : (Fin m → 𝒳) → EuclideanSpace ℝ ι` that, for every i.i.d. sample `X` with law
`parametricDensityMeasure ν f θ₀`, converges almost surely to `θ₀` and eventually attains local
maxima of both `iidLogLik` and `∏ i, f (X i) θ` with vanishing score `iidScoreVec = 0`. -/
theorem exists_stronglyConsistent_localMax_iidLogLik {ν : Measure 𝒳}
    {U : Set (EuclideanSpace ℝ ι)} {S : Set 𝒳} {f : 𝒳 → EuclideanSpace ℝ ι → ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hreg : IsCramerRegularDensity ν U S f θ₀) :
    ∃ θ_hat : (m : ℕ) → (Fin m → 𝒳) → EuclideanSpace ℝ ι, (∀ m, Measurable (θ_hat m)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → 𝒳),
        iIndepFun X P → (∀ n, HasLaw (X n) (parametricDensityMeasure ν f θ₀) P) →
        ∀ᵐ ω ∂P, Tendsto (fun m : ℕ ↦ θ_hat m (fun i : Fin m ↦ X i.val ω)) atTop (𝓝 θ₀) ∧
          ∀ᶠ m : ℕ in atTop, θ_hat m (fun i : Fin m ↦ X i.val ω) ∈ U ∧
            IsLocalMax (iidLogLik f (fun i : Fin m ↦ X i.val ω))
              (θ_hat m (fun i : Fin m ↦ X i.val ω)) ∧
            IsLocalMax (fun θ ↦ ∏ i : Fin m, f (X i.val ω) θ)
              (θ_hat m (fun i : Fin m ↦ X i.val ω)) ∧
            iidScoreVec f (fun i : Fin m ↦ X i.val ω)
              (θ_hat m (fun i : Fin m ↦ X i.val ω)) = 0 := by
  let P₀ := parametricDensityMeasure ν f θ₀; let I₀ := densityFisherMatrix ν f θ₀
  have hr := isCramerRegularDensity_iff.mp hreg
  obtain ⟨lam, hlam_pos, hlam_le, _⟩ := hreg.exists_pos_mul_norm_le_fisher
  obtain ⟨r₀, hr₀_pos, hr₀_sub, M, hM_meas, hM_int, hM_nn, hM_lip⟩ := hr.2.2.2.2.2.2.2.2
  have := hreg.isProbabilityMeasure_parametricDensityMeasure hr.2.1
  let CM := ∫ x, M x ∂P₀ + 1; let D := (Fintype.card ι : ℝ) ^ 2 + 1
  have hCM_pos : 0 < CM := add_pos_of_nonneg_of_pos (integral_nonneg hM_nn) zero_lt_one
  have hD_pos : 0 < D := by positivity
  let r₁ := min r₀ (lam / (8 * D * CM)); have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by positivity)
  have hr₁_sub : Metric.closedBall θ₀ r₁ ⊆ U :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hr₀_sub
  choose θ_hat hθ_meas hθ_max using fun m : ℕ ↦ exists_measurable_argmax_compact
    (g := fun (x : Fin m → 𝒳) θ ↦ clampedIidLogLik S f x θ) (isCompact_closedBall θ₀ r₁)
    ⟨θ₀, Metric.mem_closedBall_self hr₁_pos.le⟩ (fun θ hθ ↦ Finset.measurable_sum Finset.univ
      fun i _ ↦ by
        simp_rw [singleLogLik_apply]
        exact ((Real.measurable_log.comp (hr.2.2.2.1 θ (hr₁_sub hθ)).1).indicator
          hr.2.2.1).comp (measurable_pi_apply i)) fun x ↦ by
      rw [clampedIidLogLik_def]; refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      by_cases hxi : x i ∈ S
      · simpa only [Set.indicator_of_mem hxi] using
          (hr.2.2.2.2.1 _ hxi).continuousOn.mono hr₁_sub
      · simpa only [Set.indicator_of_notMem hxi] using continuousOn_const
  refine ⟨θ_hat, hθ_meas, fun P X hindep hlaw ↦ ?_⟩
  filter_upwards [hreg.ae_forall_mem_support_of_hasLaw hlaw,
    ae_all_iff.mpr fun k ↦ (hr.2.2.2.2.2.2.1 k).2 ▸ strong_law_fin_sum_of_hasLaw hindep hlaw
      ((hr.2.2.2.2.2.1 θ₀ hr.2.1).1 k) ((hr.2.2.2.2.2.2.1 k).1.integrable one_le_two),
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ have hkj := hr.2.2.2.2.2.2.2.1.1 k j
      (show ∫ x, singleHessianMat f x θ₀ k j ∂P₀ = -I₀ k j by linarith [hkj.2]) ▸
        strong_law_fin_sum_of_hasLaw hindep hlaw ((hr.2.2.2.2.2.1 θ₀ hr.2.1).2 k j) hkj.1,
    strong_law_fin_sum_of_hasLaw hindep hlaw hM_meas hM_int] with ω hω_S hω_sc hω_he hω_M
  let xm : (m : ℕ) → Fin m → 𝒳 := fun m i ↦ X i.val ω
  let sm : ℕ → EuclideanSpace ℝ ι := fun m ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, singleScoreVec f (xm m i) θ₀
  have hsm_tend : Tendsto (fun m ↦ ‖sm m‖) atTop (𝓝 0) := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun m ↦ norm_le_card_mul_of_forall_abs_le fun k ↦ Finset.single_le_sum
      (f := fun j ↦ |(sm m).ofLp j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)) (by
      have ht := (tendsto_finsetSum Finset.univ fun k _ ↦ (hω_sc k).abs).const_mul
        (Fintype.card ι : ℝ)
      simp only [abs_zero, Finset.sum_const, smul_zero, mul_zero] at ht
      exact ht.congr fun m ↦ congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
        simp [sm, xm, div_eq_inv_mul, abs_mul]))
  have hev_bd : ∀ᶠ m : ℕ in atTop, ‖θ_hat m (xm m) - θ₀‖ ≤ (4 / lam) * ‖sm m‖ := by
    filter_upwards [eventually_ge_atTop 1, eventually_all.mpr fun k ↦ eventually_all.mpr fun j ↦
      (Metric.tendsto_nhds.mp (hω_he k j) (lam / (4 * D)) (by positivity)).mono fun m hm ↦ by
        simpa only [Real.dist_eq, sub_neg_eq_add] using hm,
      hω_M.eventually (gt_mem_nhds (show ∫ x, M x ∂P₀ < CM by dsimp only [CM]; linarith))] with
      m hm1 hm_he hm_M
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; let d := θ_hat m (xm m) - θ₀
    have hd_r₁ : ‖d‖ ≤ r₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, d] using (hθ_max m (xm m)).1
    have hmax_ll : iidLogLik f (xm m) θ₀ ≤ iidLogLik f (xm m) (θ₀ + d) := by
      simpa only [d, add_sub_cancel, clampedIidLogLik_eq_iidLogLik (x := xm m)
        (fun i ↦ hω_S i.val)] using (hθ_max m (xm m)).2 θ₀ (Metric.mem_closedBall_self hr₁_pos.le)
    have hrem := (abs_le.mp <| abs_iidLogLik_sub_quad_le hr.1 hr₀_sub hm1
      (fun i ↦ hr.2.2.2.2.1 _ (hω_S i.val)) (fun _ ↦ hM_nn _) (hd_r₁.trans (min_le_left _ _))
      (fun i ↦ hM_lip _ (hω_S i.val)) (isSymm_densityFisherMatrix ν f θ₀) (by positivity)
      (fun k j ↦ (hm_he k j).le)).2
    have hquad : (lam / 4) * ‖d‖ ^ 2 ≤ ‖sm m‖ * ‖d‖ := by
      have h1a : (1 / 2) * (Fintype.card ι : ℝ) ^ 2 * (lam / (4 * D)) ≤ lam / 8 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
          (Fintype.card ι : ℝ) ^ 2 ≤ D) (by positivity)) (by positivity)).trans_eq
          (by field_simp [hD_pos.ne']; ring)
      have h2a : (∑ i : Fin m, M (xm m i)) * (Fintype.card ι : ℝ) ^ 2 * ‖d‖ ≤
          (m : ℝ) * (lam / 8) := (mul_le_mul (mul_le_mul (sum_le_mul_of_div_le hm_pos hm_M.le)
        (by linarith : (Fintype.card ι : ℝ) ^ 2 ≤ D) (by positivity) (by positivity))
        (hd_r₁.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)).trans_eq
        (by field_simp [hD_pos.ne', hCM_pos.ne'])
      have hinner_m : ⟪∑ i, singleScoreVec f (xm m i) θ₀, d⟫ ≤ (m : ℝ) * (‖sm m‖ * ‖d‖) := by
        rw [← smul_inv_smul₀ hm_pos.ne' (∑ i : Fin m, singleScoreVec f (xm m i) θ₀),
          real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ d) hm_pos.le
      have hlam_m :
          (m : ℝ) * ((lam / 2) * ‖d‖ ^ 2) ≤ (1 / 2) * (m : ℝ) * ⟪d, I₀.toEuclideanLin d⟫ :=
        (by ring : _ = (1 / 2) * (m : ℝ) * (lam * ‖d‖ ^ 2)).trans_le
          (mul_le_mul_of_nonneg_left (hlam_le d) (by positivity))
      dsimp only [I₀] at hlam_m
      change iidLogLik f (xm m) (θ₀ + d) - iidLogLik f (xm m) θ₀ - _ + _ ≤ _ at hrem
      have hmd : 0 ≤ (m : ℝ) * ‖d‖ ^ 2 := mul_nonneg hm_pos.le (sq_nonneg ‖d‖)
      have hd2 : 0 ≤ ‖d‖ ^ 2 := sq_nonneg ‖d‖
      exact le_of_mul_le_mul_left (by nlinarith [hmd, hd2]) hm_pos
    rcases eq_or_ne ‖d‖ 0 with hd0 | hd0; · rw [hd0]; positivity
    exact ((le_div_iff₀' (by positivity : 0 < lam / 4)).mpr <| le_of_mul_le_mul_right
      (by linarith : (lam / 4) * ‖d‖ * ‖d‖ ≤ ‖sm m‖ * ‖d‖)
      (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0))).trans_eq (by ring)
  have htend_θ : Tendsto (fun m : ℕ ↦ θ_hat m (xm m)) atTop (𝓝 θ₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) hev_bd (by simpa using hsm_tend.const_mul (4 / lam))
  refine ⟨htend_θ, ?_⟩
  filter_upwards [htend_θ.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos))]
    with m hm_ball
  have hm_U : θ_hat m (xm m) ∈ U := hr₁_sub (Metric.ball_subset_closedBall hm_ball)
  have hloc_ll : IsLocalMax (iidLogLik f (xm m)) (θ_hat m (xm m)) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hm_ball) fun η hη ↦ by
      simpa only [clampedIidLogLik_eq_iidLogLik (x := xm m) (fun i ↦ hω_S i.val)] using
        (hθ_max m (xm m)).2 η (Metric.ball_subset_closedBall hη)
  refine ⟨hm_U, hloc_ll, ?_, iidScoreVec_eq_zero_of_isLocalMax hloc_ll⟩
  filter_upwards [hloc_ll, hr.1.mem_nhds hm_U] with η hη_le hη_U
  change (∏ i : Fin m, f (xm m i) η) ≤ ∏ i : Fin m, f (xm m i) (θ_hat m (xm m))
  rw [← exp_iidLogLik_eq_prod (fun i ↦ (hr.2.2.2.1 _ hη_U).2.1 _ (hω_S i.val)),
    ← exp_iidLogLik_eq_prod (fun i ↦ (hr.2.2.2.1 _ hm_U).2.1 _ (hω_S i.val))]
  exact Real.exp_le_exp.mpr hη_le

end StrongConsistency

/-! ### 3. Gaussian Location Regularity and Unidentifiable Non-Regularity Witnesses -/

private abbrev gaussLocPdf (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
  fun x θ ↦ TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix ι ι ℝ) x

section GaussianLocationWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma parametricDensityMeasure_gaussLocPdf (θ₀ : EuclideanSpace ℝ ι) :
    parametricDensityMeasure volume (gaussLocPdf ι) θ₀ = multivariateGaussian θ₀ 1 := by
  rw [parametricDensityMeasure_def, ← TauCeti.Probability.multivariateGaussianPDF_def,
    ← TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one θ₀]

private lemma memLp_coord_gaussLoc (θ₀ : EuclideanSpace ℝ ι) (a : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp a) 2 (multivariateGaussian θ₀ 1) :=
  (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval_multivariateGaussian Matrix.PosDef.one.posSemidef)

private lemma integral_sub_coord_gaussLoc (θ₀ : EuclideanSpace ℝ ι) (a : ι) :
    ∫ x : EuclideanSpace ℝ ι, x.ofLp a - θ₀.ofLp a ∂multivariateGaussian θ₀ 1 = 0 := by
  rw [integral_sub ((memLp_coord_gaussLoc θ₀ a).integrable one_le_two) (integrable_const _),
    TauCeti.Probability.integral_eval_multivariateGaussian θ₀ 1 a, integral_const]; simp

private lemma singleLogLik_gaussLoc_eq (x θ : EuclideanSpace ℝ ι) :
    singleLogLik (gaussLocPdf ι) x θ =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) - (1 / 2) * ‖θ - x‖ ^ 2 := by
  rw [singleLogLik_apply, gaussLocPdf, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [Matrix.det_one, Real.one_rpow, mul_one, inv_one,
    show (1 : Matrix ι ι ℝ).toEuclideanLin (x - θ) = x - θ by ext k; simp,
    real_inner_self_eq_norm_sq, norm_sub_rev x θ, Real.log_mul (by positivity :
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma singleScoreVec_gaussLoc_ofLp (x θ : EuclideanSpace ℝ ι) (k : ι) :
    (singleScoreVec (gaussLocPdf ι) x θ).ofLp k = x.ofLp k - θ.ofLp k := by
  have hf : HasFDerivAt (singleLogLik (gaussLocPdf ι) x) (innerSL ℝ (x - θ)) θ := by
    rw [funext (singleLogLik_gaussLoc_eq x)]
    exact ((hasFDerivAt_const _ θ).sub (((hasFDerivAt_id θ).sub_const x).norm_sq.const_smul
      (1 / 2 : ℝ))).congr_fderiv (by ext v; simp [nsmul_eq_mul, neg_sub])
  simp [singleScoreVec_ofLp, hf.fderiv, innerSL_apply_apply, EuclideanSpace.inner_single_right]

private lemma singleHessianMat_gaussLoc_apply (x θ : EuclideanSpace ℝ ι) (k j : ι) :
    singleHessianMat (gaussLocPdf ι) x θ k j = -(1 : Matrix ι ι ℝ) k j := by
  have hd : HasFDerivAt ((fun _ ↦ x.ofLp j) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) j))
      (-(EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ ι →L[ℝ] ℝ)) θ := by
    simpa only [zero_sub] using
      (hasFDerivAt_const (x.ofLp j) θ).sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  rw [singleHessianMat_apply, show (fun η ↦ (singleScoreVec (gaussLocPdf ι) x η).ofLp j) =
      (fun _ ↦ x.ofLp j) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) from
    funext fun η ↦ singleScoreVec_gaussLoc_ofLp x η j, hd.fderiv]
  simp [Matrix.one_apply, PiLp.single_apply, eq_comm]

/-- The unit-covariance Gaussian location family has Fisher information matrix `1`. -/
theorem densityFisherMatrix_gaussianLocation (θ₀ : EuclideanSpace ℝ ι) :
    densityFisherMatrix volume (fun x θ : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix ι ι ℝ) x) θ₀ = 1 := by
  ext k j; change densityFisherMatrix volume (gaussLocPdf ι) θ₀ k j = (1 : Matrix ι ι ℝ) k j
  rw [densityFisherMatrix_apply, parametricDensityMeasure_gaussLocPdf]
  simp_rw [singleScoreVec_gaussLoc_ofLp]
  have hcov := covariance_eq_sub ((memLp_coord_gaussLoc θ₀ k).sub (memLp_const (θ₀.ofLp k)))
    ((memLp_coord_gaussLoc θ₀ j).sub (memLp_const (θ₀.ofLp j)))
  dsimp only [Pi.sub_apply, Pi.mul_apply] at hcov
  rw [integral_sub_coord_gaussLoc θ₀ k, integral_sub_coord_gaussLoc θ₀ j, zero_mul,
    sub_zero] at hcov
  rw [← hcov]; change cov[fun x ↦ x.ofLp k - θ₀.ofLp k, fun x ↦ x.ofLp j - θ₀.ofLp j;
    multivariateGaussian θ₀ 1] = (1 : Matrix ι ι ℝ) k j
  rw [covariance_sub_const_left ((memLp_coord_gaussLoc θ₀ k).integrable one_le_two),
    covariance_sub_const_right ((memLp_coord_gaussLoc θ₀ j).integrable one_le_two),
    covariance_eval_multivariateGaussian Matrix.PosDef.one.posSemidef k j]

/-- The unit-covariance multivariate Gaussian location family satisfies
`IsCramerRegularDensity volume Set.univ Set.univ` at every `θ₀`. -/
theorem isCramerRegularDensity_gaussianLocation (θ₀ : EuclideanSpace ℝ ι) :
    IsCramerRegularDensity volume Set.univ Set.univ (fun x θ : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix ι ι ℝ) x) θ₀ := by
  change IsCramerRegularDensity volume Set.univ Set.univ (gaussLocPdf ι) θ₀
  rw [isCramerRegularDensity_iff]
  refine ⟨isOpen_univ, mem_univ _, MeasurableSet.univ, fun θ _ ↦ ⟨
    TauCeti.Probability.measurable_multivariateGaussianPDFReal θ 1,
    fun x _ ↦ TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) θ x,
    fun x hx ↦ absurd (mem_univ x) hx, ?_⟩,
    fun x _ ↦ by rw [funext (singleLogLik_gaussLoc_eq x)]; exact (contDiff_const.sub
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))).contDiffOn,
    fun θ _ ↦ ⟨fun k ↦ by simp_rw [singleScoreVec_gaussLoc_ofLp]; exact
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.sub_const _,
      fun k j ↦ by simp_rw [singleHessianMat_gaussLoc_apply]; exact measurable_const⟩,
    fun k ↦ by
      rw [parametricDensityMeasure_gaussLocPdf]; simp_rw [singleScoreVec_gaussLoc_ofLp]
      exact ⟨(memLp_coord_gaussLoc θ₀ k).sub (memLp_const _), integral_sub_coord_gaussLoc θ₀ k⟩,
    ⟨fun k j ↦ by
      rw [parametricDensityMeasure_gaussLocPdf]; simp_rw [singleHessianMat_gaussLoc_apply]
      have hI := congrFun (congrFun (densityFisherMatrix_gaussianLocation θ₀) k) j
      exact ⟨integrable_const _, by rw [integral_const, hI]; simp⟩,
      by simpa [gaussLocPdf, densityFisherMatrix_gaussianLocation θ₀] using
        (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)⟩,
    ⟨1, one_pos, subset_univ _, fun _ ↦ 0, measurable_const, integrable_zero _ _ _,
      fun _ ↦ le_rfl, fun x _ θ _ k j ↦ by
        rw [singleHessianMat_gaussLoc_apply, singleHessianMat_gaussLoc_apply, sub_self, abs_zero]
        positivity⟩⟩
  have hnn : ∀ᵐ x ∂volume, 0 ≤ gaussLocPdf ι x θ :=
    .of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg θ 1 x
  have hlint : ∫⁻ x, ENNReal.ofReal (gaussLocPdf ι x θ) ∂volume = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← parametricDensityMeasure_def, parametricDensityMeasure_gaussLocPdf, measure_univ]
  exact ENNReal.ofReal_eq_one.mp <| by
    rw [ofReal_integral_eq_lintegral_ofReal ((lintegral_ofReal_ne_top_iff_integrable
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal θ 1).aestronglyMeasurable
      hnn).mp (by rw [hlint]; simp)) hnn, hlint]

/-- Any parameter-independent function fails `IsCramerRegularDensity` when `Nonempty ι`. -/
theorem not_isCramerRegularDensity_const {𝒳 : Type*} [MeasurableSpace 𝒳] [Nonempty ι]
    (ν : Measure 𝒳) (U : Set (EuclideanSpace ℝ ι)) (S : Set 𝒳) (g : 𝒳 → ℝ)
    (θ₀ : EuclideanSpace ℝ ι) :
    ¬ IsCramerRegularDensity ν U S (fun x _ ↦ g x) θ₀ := by
  intro hreg; obtain ⟨k⟩ := ‹Nonempty ι›
  have hI₀ : densityFisherMatrix ν (fun x (_ : EuclideanSpace ℝ ι) ↦ g x) θ₀ = 0 := by
    ext a b; simp [densityFisherMatrix_apply, singleScoreVec_ofLp, singleLogLik_def]
  have hpos := hreg.posDef_densityFisherMatrix; rw [hI₀] at hpos
  simpa using hpos.dotProduct_mulVec_pos
    (Function.ne_iff.mpr ⟨k, by simp⟩ : (EuclideanSpace.single k (1 : ℝ)).ofLp ≠ 0)

/-- A parameter-constant positive Gaussian density fails `IsCramerRegularDensity` when
`Nonempty ι`. -/
theorem not_isCramerRegularDensity_const_gaussianPDFReal [Nonempty ι]
    (ν : Measure (EuclideanSpace ℝ ι)) (U S : Set (EuclideanSpace ℝ ι))
    (θ₀ : EuclideanSpace ℝ ι) :
    ¬ IsCramerRegularDensity ν U S (fun x _ : EuclideanSpace ℝ ι ↦
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix ι ι ℝ) x) θ₀ :=
  not_isCramerRegularDensity_const ν U S
    (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix ι ι ℝ) x) θ₀

end GaussianLocationWitnesses

end ProbabilityTheory

end
