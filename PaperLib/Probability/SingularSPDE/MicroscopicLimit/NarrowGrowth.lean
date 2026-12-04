module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowDuhamel

import PaperLib.Probability.SingularSPDE.WholeLineSHE.DuhamelCutoff
import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MartingaleNoise
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NarrowWedgeExistence
import PaperLib.Probability.SingularSPDE.WholeLineSHE.TrotterIntegrand
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini

/-!
# Narrow-Wedge Gaussian Growth and Limit-Solution Assembly

Combines `NarrowMartingale`, `NarrowInit`, `NarrowNuEnv`, and `NarrowDuhamel` with a spatial
$L^2$ Volterra–Gronwall comparison against the Picard mild solution from
`exists_narrowWedgeMildShe_on` to upgrade any subsequential weak limit `ν` of
`patchedNarrowTimeInterp hT Z N₀ N` to a full `IsNarrowWedgeSheMartingaleSolution`.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section GaussianGrowthComparison

private lemma lintegral_sq_le_liminf_of_tendsto_L1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf_m : ∀ n, Measurable (f n)) (_hg_m : Measurable g)
    (hL1 : Tendsto (fun n ↦ ∫ om, |f n om - g om| ∂μ) atTop (𝓝 0))
    (hf_int : ∀ n, Integrable (fun om ↦ |f n om - g om|) μ) :
    ∫⁻ om, ENNReal.ofReal (g om ^ 2) ∂μ ≤
      Filter.liminf (fun n ↦ ∫⁻ om, ENNReal.ofReal (f n om ^ 2) ∂μ) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, hb2⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, ∫⁻ om, ENNReal.ofReal (f n om ^ 2) ∂μ ≤ b :=
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hb).mono fun _ h ↦ h.le
  obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop hfreq
  have hmeas_seq : TendstoInMeasure μ (f ∘ φ) atTop g := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hev : Tendsto (fun k ↦ ∫ om, |f (φ k) om - g om| ∂μ) atTop (𝓝 0) :=
      hL1.comp hφ_mono.tendsto_atTop
    have hmul : Tendsto (fun k ↦ (∫ om, |f (φ k) om - g om| ∂μ) / ε) atTop (𝓝 0) := by
      simpa using hev.div_const ε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hmul) (fun _ ↦ zero_le) fun k ↦ ?_
    have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun om ↦ abs_nonneg _)
      (hf_int (φ k)) ε
    have hreal : μ.real {om | ε ≤ |f (φ k) om - g om|} ≤
        (∫ om, |f (φ k) om - g om| ∂μ) / ε :=
      (le_div_iff₀' hε).mpr hmark
    have h_eq : {om | ε ≤ ‖(f ∘ φ) k om - g om‖} = {om | ε ≤ |f (φ k) om - g om|} := by
      ext om; simp [Real.norm_eq_abs]
    rw [h_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal
  obtain ⟨ψ, _, hψ_ae⟩ := hmeas_seq.exists_seq_tendsto_ae
  have hliminf_eq : (fun om ↦ ENNReal.ofReal (g om ^ 2)) =ᵐ[μ]
      fun om ↦ Filter.liminf (fun j ↦ ENNReal.ofReal (f (φ (ψ j)) om ^ 2)) atTop := by
    filter_upwards [hψ_ae] with om hom
    have hcont : Tendsto (fun j ↦ ENNReal.ofReal (f (φ (ψ j)) om ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (g om ^ 2))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_pow 2))).continuousAt.tendsto.comp hom
    exact hcont.liminf_eq.symm
  have hle_b : ∫⁻ om, ENNReal.ofReal (g om ^ 2) ∂μ ≤ b :=
    calc ∫⁻ om, ENNReal.ofReal (g om ^ 2) ∂μ
        = ∫⁻ om, Filter.liminf (fun j ↦ ENNReal.ofReal (f (φ (ψ j)) om ^ 2)) atTop ∂μ :=
          lintegral_congr_ae hliminf_eq
      _ ≤ Filter.liminf (fun j ↦ ∫⁻ om, ENNReal.ofReal (f (φ (ψ j)) om ^ 2) ∂μ) atTop :=
          lintegral_liminf_le fun j ↦ ((hf_m (φ (ψ j))).pow_const 2).ennreal_ofReal
      _ ≤ b := Filter.liminf_le_of_frequently_le
          (Filter.Frequently.of_forall fun j ↦ hφ_le (ψ j)) (by isBoundedDefault)
  exact not_le_of_gt hb2 hle_b

private lemma measurable_lineSpatialPairing_Ioc_eval {T : ℝ} (t : Ioc (0 : ℝ) T)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Measurable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ lineSpatialPairing (f t) φ) := by
  obtain ⟨R, _, hR0⟩ := exists_support_radius hsupp
  have hcont_eval : Continuous (fun p : ℝ × C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ p.2 t p.1 * φ p.1) :=
    ((continuous_eval (X := ℝ) (Y := ℝ)).comp
      (((continuous_eval_const t).comp continuous_snd).prodMk continuous_fst)).mul
      (hφ.comp continuous_fst)
  have heq : (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ lineSpatialPairing (f t) φ) =
      fun f ↦ ∫ y, ((Icc (-R) R ×ˢ (univ : Set C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))).indicator
        fun p : ℝ × C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ p.2 t p.1 * φ p.1) (y, f) := by
    ext f
    rw [lineSpatialPairing_def]
    congr 1; ext y
    by_cases hy : y ∈ Icc (-R) R
    · simp [hy]
    · simp [hy, hR0 y (lt_of_not_ge fun h ↦ hy (abs_le.mp h))]
  rw [heq]
  exact (hcont_eval.measurable.indicator
    (measurableSet_Icc.prod MeasurableSet.univ)).stronglyMeasurable.integral_prod_left'.measurable

/-- Transfers the Gaussian second-moment envelope to any subsequential weak limit `ν` of
`patchedNarrowTimeInterp` via comparison against the Picard mild solution from
`exists_narrowWedgeMildShe_on`. -/
theorem narrowWedge_nu_gaussian_growth
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : ∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNarrowTimeInterp hT Z N₀ N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      MemLp (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f t x) 2
        (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ∧
      ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), f t x ^ 2
        ∂(ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) ≤ M * lineHeatKernel α t.1 x ^ 2 := by
  let νM : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
  have hPosMart := isPosTimeSheMartingale_of_tendsto_patchedNarrowTimeInterp hα hT hSemi hErr hMom
    hZ_am hμN_eq hsub hlim
  have hTrace := narrowWedge_init_trace_of_tendsto_patchedNarrowTimeInterp hα hT hSemi hMom hInit
    hZ_am hμN_eq hsub hlim
  obtain ⟨κ, M₀, hκ, hM₀, hL2pt⟩ :=
    narrowWedge_nu_weighted_L2_bound hT hMom hZ_am hμN_eq hsub hlim
  obtain ⟨M₂, hM₂, hEnvL2⟩ :=
    narrowWedge_nu_exp_L2_envelope hα hT hSemi hMom hInit hZ_am hμN_eq hsub hlim le_rfl
  obtain ⟨M₁, hM₁, hEnvL1⟩ :=
    narrowWedge_nu_exp_L1_envelope hα hT hSemi hMom hInit hZ_am hμN_eq hsub hlim le_rfl
  obtain ⟨Ω', mΩ', μ', hprob', ℱ', W, J, hJ, hRep⟩ :=
    exists_lifted_walshIntegral_of_posTimeSheMartingale hT hPosMart
  obtain ⟨Z_mild, hZ_mild, _, _, _⟩ := exists_narrowWedgeMildShe_on (lam := lam) hα hT hJ
  rcases hZ_mild.growth with ⟨M_star, hM_star, hZ_mild_bd⟩
  let Ωp := C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) × Ω'
  let μp : Measure Ωp := νM.prod μ'
  let Zp : Ωp → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ p.1
  let ℱp := prodFiltration (coordPosFiltration T) ℱ'
  have hmp : MeasurePreserving Prod.fst μp νM :=
    ⟨measurable_fst, by dsimp only [μp]; rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hZp_meas : Measurable Zp := measurable_fst
  have hZp_mart : IsPosTimeSheMartingale μp ℱp T α lam Zp := hPosMart.prod_fst
  have hZp_pt : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun p ↦ Zp p s y) 2 μp ∧
      ∫ p, (Zp p s y) ^ 2 ∂μp ≤ M₀ * s.1⁻¹ * Real.exp (2 * κ * |y|) := fun s y ↦ by
    have h1 := hL2pt s y
    have hm1 : MemLp (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f s y) 2 νM :=
      (memLp_two_iff_integrable_sq
        ((continuous_eval_const y).comp
          (continuous_eval_const s)).measurable.aestronglyMeasurable).mpr h1.1
    refine ⟨hm1.comp_measurePreserving hmp, ?_⟩
    have heq : ∫ p, (Zp p s y) ^ 2 ∂μp = ∫ f, f s y ^ 2 ∂νM := by
      rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
        (by rw [hmp.map_eq]; exact h1.1.aestronglyMeasurable)]
    rw [heq]; exact h1.2
  have hZp_L2 : ∀ (s : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun p ↦ (Zp p s y) ^ 2) μp) ∧
      Integrable (fun y : ℝ ↦ ∫ p, (Zp p s y) ^ 2 ∂μp) ∧
      ∫ y : ℝ, ∫ p, (Zp p s y) ^ 2 ∂μp ≤ M₂ / √s.1 := fun s ↦ by
    have h2 := hEnvL2 s
    have h_eq : ∀ y : ℝ, ∫ p, (Zp p s y) ^ 2 ∂μp = ∫ f, f s y ^ 2 ∂νM := fun y ↦ by
      rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
        (by rw [hmp.map_eq]; exact (h2.1 y).aestronglyMeasurable)]
    simp_rw [h_eq]
    refine ⟨fun y ↦ (hZp_pt s y).1.integrable_sq, ?_, ?_⟩
    · simpa only [zero_mul, Real.exp_zero, one_mul] using h2.2.1
    · simpa only [zero_mul, Real.exp_zero, one_mul] using h2.2.2
  have hZp_L1 : ∀ (s : Ioc (0 : ℝ) T),
      (∀ y : ℝ, Integrable (fun p ↦ |Zp p s y|) μp) ∧
      Integrable (fun y : ℝ ↦ ∫ p, |Zp p s y| ∂μp) ∧
      ∫ y : ℝ, ∫ p, |Zp p s y| ∂μp ≤ M₁ := fun s ↦ by
    have h1 := hEnvL1 s
    have hm1 : ∀ y : ℝ, Integrable (fun p ↦ |Zp p s y|) μp := fun y ↦
      ((hZp_pt s y).1.integrable one_le_two).abs
    have h_eq : ∀ y : ℝ, ∫ p, |Zp p s y| ∂μp = ∫ f, |f s y| ∂νM := fun y ↦ by
      rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
        (by rw [hmp.map_eq]; exact (h1.1 y).abs.aestronglyMeasurable)]
    simp_rw [h_eq]
    refine ⟨hm1, ?_, ?_⟩
    · simpa only [zero_mul, Real.exp_zero, one_mul] using h1.2.1
    · simpa only [zero_mul, Real.exp_zero, one_mul] using h1.2.2
  have hZp_trace : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun t : ℝ ↦ if h : t ∈ Ioc (0 : ℝ) T then
          ∫ p, (lineSpatialPairing (Zp p ⟨t, h⟩) φ - φ 0) ^ 2 ∂μp else 0)
        (𝓝[>] 0) (𝓝 0) :=
    fun φ hφ hsupp ↦ (hTrace φ hφ hsupp).congr fun t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) T
      · rw [dite_eq_left ht, dite_eq_left ht]
        have hmeas_sq : AEStronglyMeasurable (fun f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) ↦
            (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2) νM :=
          (((measurable_lineSpatialPairing_Ioc_eval ⟨t, ht⟩ hφ.continuous hsupp).sub_const
            _).pow_const 2).aestronglyMeasurable
        exact (by rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
          (by rw [hmp.map_eq]; exact hmeas_sq)] :
            ∫ p, (lineSpatialPairing (Zp p ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μp =
            ∫ f, (lineSpatialPairing (f ⟨t, ht⟩) φ - φ 0) ^ 2 ∂νM).symm
      · rw [dite_eq_right ht, dite_eq_right ht]
  let D_diff : Ωp → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) := fun p ↦ Zp p - Z_mild p
  have hD_meas : Measurable D_diff := hZp_meas.sub hZ_mild.measurable
  let clampT : ℝ → Ioc (0 : ℝ) T := fun s ↦
    if hs : s ∈ Ioc (0 : ℝ) T then ⟨s, hs⟩ else ⟨T, hT, le_rfl⟩
  have hclamp_m : Measurable clampT := by
    refine (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_comp_iff.mp ?_
    have heq : (Subtype.val ∘ clampT) = fun s ↦ if s ∈ Ioc (0 : ℝ) T then s else T := by
      ext s; dsimp only [Function.comp_apply, clampT]; split_ifs <;> rfl
    rw [heq]; exact measurable_id.ite measurableSet_Ioc measurable_const
  let g_sy : ℝ × ℝ → ℝ := fun q ↦
    if h : q.1 ∈ Ioc (0 : ℝ) T then ∫ p, (D_diff p ⟨q.1, h⟩ q.2) ^ 2 ∂μp else 0
  have hg_m : Measurable g_sy := by
    have hm_qom : Measurable (fun a : (ℝ × ℝ) × Ωp ↦
        if a.1.1 ∈ Ioc (0 : ℝ) T then (D_diff a.2 (clampT a.1.1) a.1.2) ^ 2 else 0) := by
      have hDm : Measurable (fun a : (ℝ × ℝ) × Ωp ↦
          (D_diff a.2 (clampT a.1.1) a.1.2) ^ 2) :=
        ((measurable_eval_Ioc_path hD_meas).comp
          (((hclamp_m.comp (measurable_fst.comp measurable_fst)).prodMk
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).pow_const 2
      exact hDm.ite (measurableSet_Ioc.preimage (measurable_fst.comp measurable_fst))
        measurable_const
    have heq : g_sy = fun q ↦ ∫ p,
        (if q.1 ∈ Ioc (0 : ℝ) T then (D_diff p (clampT q.1) q.2) ^ 2 else 0) ∂μp := by
      ext q; dsimp only [g_sy]
      by_cases hq : q.1 ∈ Ioc (0 : ℝ) T
      · simp only [hq, ↓reduceDIte, ↓reduceIte]
        congr 1; ext p; dsimp only [clampT]; simp only [hq, ↓reduceDIte]
      · simp only [hq, ↓reduceDIte, ↓reduceIte, integral_zero]
    rw [heq]; exact hm_qom.stronglyMeasurable.integral_prod_right'.measurable
  let u : ℝ → ℝ := fun s ↦ ∫ y : ℝ, g_sy (s, y)
  have hu_m : Measurable u := hg_m.stronglyMeasurable.integral_prod_right'.measurable
  have hD_bd_sy : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun p ↦ D_diff p s y) 2 μp ∧
      g_sy (s.1, y) ≤
        2 * ∫ p, (Zp p s y) ^ 2 ∂μp + 2 * (M_star * lineHeatKernel α s.1 y ^ 2) :=
    fun s y ↦ by
      have h1 := (hZp_pt s y).1
      have h2 := hZ_mild_bd s y
      refine ⟨h1.sub h2.1, ?_⟩
      dsimp only [g_sy]; rw [dite_eq_left s.2]
      have hpt : ∀ p, (D_diff p s y) ^ 2 ≤ 2 * (Zp p s y) ^ 2 + 2 * (Z_mild p s y) ^ 2 :=
        fun p ↦ by
          dsimp only [D_diff]; simp only [ContinuousMap.sub_apply]
          nlinarith [sq_nonneg (Zp p s y + Z_mild p s y)]
      have hi1 : Integrable (fun p ↦ 2 * (Zp p s y) ^ 2) μp := h1.integrable_sq.const_mul 2
      have hi2 : Integrable (fun p ↦ 2 * (Z_mild p s y) ^ 2) μp := h2.1.integrable_sq.const_mul 2
      calc ∫ p, (D_diff p s y) ^ 2 ∂μp
          ≤ ∫ p, (2 * (Zp p s y) ^ 2 + 2 * (Z_mild p s y) ^ 2) ∂μp :=
            integral_mono (h1.sub h2.1).integrable_sq (hi1.add hi2) hpt
        _ = 2 * ∫ p, (Zp p s y) ^ 2 ∂μp + 2 * ∫ p, (Z_mild p s y) ^ 2 ∂μp := by
            rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        _ ≤ 2 * ∫ p, (Zp p s y) ^ 2 ∂μp + 2 * (M_star * lineHeatKernel α s.1 y ^ 2) := by
            gcongr; exact h2.2
  let C_U : ℝ := 2 * M₂ + M_star / √(Real.pi * α)
  have hCU_nn : 0 ≤ C_U := by dsimp only [C_U]; positivity
  have hu_bd : ∀ (s : Ioc (0 : ℝ) T),
      Integrable (fun y : ℝ ↦ g_sy (s.1, y)) ∧ 0 ≤ u s.1 ∧ u s.1 ≤ C_U / √s.1 := fun s ↦ by
    have hsZ := hZp_L2 s
    have hK_int : Integrable (fun y : ℝ ↦ 2 * (M_star * lineHeatKernel α s.1 y ^ 2)) := by
      have heq : (fun y : ℝ ↦ 2 * (M_star * lineHeatKernel α s.1 y ^ 2)) =
          fun y ↦ (2 * M_star) * lineHeatKernel α s.1 (0 - y) ^ 2 := by
        ext y; rw [zero_sub, lineHeatKernel_of_pos hα s.2.1 (-y),
          lineHeatKernel_of_pos hα s.2.1 y, neg_sq]; ring
      rw [heq]; exact (integrable_lineHeatKernel_sq hα s.2.1 0).const_mul _
    have h_dom : Integrable (fun y : ℝ ↦
        2 * ∫ p, (Zp p s y) ^ 2 ∂μp + 2 * (M_star * lineHeatKernel α s.1 y ^ 2)) :=
      (hsZ.2.1.const_mul 2).add hK_int
    have hg_int : Integrable (fun y : ℝ ↦ g_sy (s.1, y)) :=
      h_dom.mono' (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ by
          have hnn : 0 ≤ g_sy (s.1, y) := by
            dsimp only [g_sy]; rw [dite_eq_left s.2]; exact integral_nonneg fun _ ↦ sq_nonneg _
          rw [Real.norm_of_nonneg hnn]
          exact (hD_bd_sy s y).2)
    have hu_nn : 0 ≤ u s.1 := integral_nonneg fun y ↦ by
      dsimp only [g_sy]; rw [dite_eq_left s.2]; exact integral_nonneg fun _ ↦ sq_nonneg _
    have hK_val : ∫ y : ℝ, 2 * (M_star * lineHeatKernel α s.1 y ^ 2) =
        M_star / √(Real.pi * α) / √s.1 := by
      have heq : (fun y : ℝ ↦ 2 * (M_star * lineHeatKernel α s.1 y ^ 2)) =
          fun y ↦ (2 * M_star) * lineHeatKernel α s.1 (0 - y) ^ 2 := by
        ext y; rw [zero_sub, lineHeatKernel_of_pos hα s.2.1 (-y),
          lineHeatKernel_of_pos hα s.2.1 y, neg_sq]; ring
      rw [heq, integral_const_mul, integral_lineHeatKernel_sq hα s.2.1 0]
      rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
      have hne1 : √(Real.pi * α) ≠ 0 := by positivity
      have hne2 : √s.1 ≠ 0 := (Real.sqrt_pos.mpr s.2.1).ne'
      field_simp [hne1, hne2]
    have hu_le : u s.1 ≤ C_U / √s.1 := by
      calc u s.1 ≤ ∫ y : ℝ, (2 * ∫ p, (Zp p s y) ^ 2 ∂μp +
              2 * (M_star * lineHeatKernel α s.1 y ^ 2)) :=
            integral_mono hg_int h_dom fun y ↦ (hD_bd_sy s y).2
        _ = 2 * (∫ y : ℝ, ∫ p, (Zp p s y) ^ 2 ∂μp) +
              ∫ y : ℝ, 2 * (M_star * lineHeatKernel α s.1 y ^ 2) := by
            rw [integral_add (hsZ.2.1.const_mul 2) hK_int, integral_const_mul]
        _ ≤ 2 * (M₂ / √s.1) + M_star / √(Real.pi * α) / √s.1 := by
            linarith [hsZ.2.2, hK_val]
        _ = C_U / √s.1 := by dsimp only [C_U]; ring
    exact ⟨hg_int, hu_nn, hu_le⟩
  have hD_moll : ∀ (t : Ioc (0 : ℝ) T) (x δ : ℝ) (hδ : 0 < δ),
      ∫⁻ p, ENNReal.ofReal ((∫ y, D_diff p t y * lineHeatKernel α δ (x - y)) ^ 2) ∂μp =
        ∫⁻ s in Ioo 0 t.1, ∫⁻ y : ℝ, ENNReal.ofReal
          (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 * g_sy (s, y)) := by
    intro t x δ hδ
    have ht_pos : 0 < t.1 := t.2.1
    obtain ⟨hp1, _, heq1⟩ := duhamel_nw_zero_mollified_of_env hα hM₀ hκ hM₁ hM₂ hJ hZp_meas
      hZp_mart hRep hZp_pt hZp_L2 hZp_L1 hZp_trace t x δ hδ
    obtain ⟨hp2, _, heq2⟩ := mild_nw_mollified_of_mild hα hJ hZ_mild t x δ hδ
    let H1 : ℝ × ℝ → Ωp → ℝ := fun z p ↦
      if h : z.1 ∈ Ioo 0 t.1 then
        lam * Zp p ⟨z.1, h.1, h.2.le.trans t.2.2⟩ z.2 *
          lineHeatKernel α (t.1 + δ - z.1) (x - z.2)
      else 0
    let H2 : ℝ × ℝ → Ωp → ℝ := fun z p ↦
      if h : z.1 ∈ Ioo 0 t.1 then
        lam * Z_mild p ⟨z.1, h.1, h.2.le.trans t.2.2⟩ z.2 *
          lineHeatKernel α (t.1 + δ - z.1) (x - z.2)
      else 0
    let Hsub : ℝ × ℝ → Ωp → ℝ := H1 - H2
    have hpsub : IsLinePredictableWalshIntegrand μp ℱp T Hsub := hp1.sub hp2
    have h_diff_ae : (fun p ↦ ∫ y, D_diff p t y * lineHeatKernel α δ (x - y)) =ᵐ[μp] J Hsub := by
      have hZt_prod := integrable_pairing_heatKernel (F := fun p ↦ Zp p t) hα hδ
        (by positivity : 0 ≤ M₀ * t.1⁻¹) (by positivity) x
        ((continuous_eval_const t).measurable.comp hZp_meas) (fun y ↦ hZp_pt t y)
      have hZm_prod := integrable_pairing_heatKernel (F := fun p ↦ Z_mild p t) hα hδ
        (by positivity : 0 ≤ M_star * (2 * Real.pi * α * t.1)⁻¹) le_rfl x
        ((continuous_eval_const t).measurable.comp hZ_mild.measurable) fun y ↦ by
          refine ⟨(hZ_mild_bd t y).1, (hZ_mild_bd t y).2.trans ?_⟩
          rw [zero_mul, Real.exp_zero, mul_one]
          have hK := lineHeatKernel_le hα t.2.1 y
          have hK2 : lineHeatKernel α t.1 y ^ 2 ≤ (2 * Real.pi * α * t.1)⁻¹ := by
            calc lineHeatKernel α t.1 y ^ 2
                ≤ ((2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
              _ = (2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
                  (Real.rpow_mul_natCast (by positivity) _ 2).symm
              _ = (2 * Real.pi * α * t.1)⁻¹ := by
                  rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left hK2 hM_star
      filter_upwards [heq1, heq2, hJ.map_sub hp1 hp2, hZt_prod.prod_left_ae,
        hZm_prod.prod_left_ae] with p h1 h2 h3 hz1 hz2
      rw [show (∫ y, D_diff p t y * lineHeatKernel α δ (x - y)) =
          ((∫ y, Zp p t y * lineHeatKernel α δ (x - y)) - lineHeatKernel α (t.1 + δ) x) -
          ((∫ y, Z_mild p t y * lineHeatKernel α δ (x - y)) -
            lineHeatKernel α (t.1 + δ) x) by
        have hz1' : Integrable (fun y ↦ Zp p t y * lineHeatKernel α δ (x - y)) volume := hz1
        have hz2' : Integrable (fun y ↦ Z_mild p t y * lineHeatKernel α δ (x - y)) volume := hz2
        rw [sub_sub_sub_cancel_right, ← integral_sub hz1' hz2']
        congr 1; ext y; dsimp only [D_diff]; simp only [ContinuousMap.sub_apply]; ring]
      dsimp only [Hsub]; rw [h3, Pi.sub_apply, h1, h2]
    have hisom := (hJ.isometry Hsub hpsub).2.2
    have hD_mem : MemLp (fun p ↦ ∫ y, D_diff p t y * lineHeatKernel α δ (x - y)) 2 μp :=
      (hJ.isometry Hsub hpsub).1.ae_eq h_diff_ae.symm
    have hLHS_eq : ∫ p, (∫ y, D_diff p t y * lineHeatKernel α δ (x - y)) ^ 2 ∂μp =
        ∫ p, (J Hsub p) ^ 2 ∂μp :=
      integral_congr_ae (h_diff_ae.mono fun _ hp ↦ congr_arg (· ^ 2) hp)
    have hHsub_sq : ∀ zom : (ℝ × ℝ) × Ωp, (Hsub zom.1 zom.2) ^ 2 =
        if h : zom.1.1 ∈ Ioo 0 t.1 then
          lam ^ 2 * lineHeatKernel α (t.1 + δ - zom.1.1) (x - zom.1.2) ^ 2 *
            (D_diff zom.2 ⟨zom.1.1, h.1, h.2.le.trans t.2.2⟩ zom.1.2) ^ 2
        else 0 := by
      intro zom; dsimp only [Hsub, Pi.sub_apply, H1, H2, D_diff]
      by_cases h : zom.1.1 ∈ Ioo 0 t.1
      · simp only [h, ↓reduceDIte, ContinuousMap.sub_apply]; ring
      · simp only [h, ↓reduceDIte, sub_self, zero_pow two_ne_zero]
    have h_int_prod : Integrable (fun zom : (ℝ × ℝ) × Ωp ↦ (Hsub zom.1 zom.2) ^ 2)
        (posHalfLineSpaceTimeMeasure.prod μp) := hpsub.memLp.integrable_sq
    have h_lint : ∫⁻ zom : (ℝ × ℝ) × Ωp, ENNReal.ofReal ((Hsub zom.1 zom.2) ^ 2)
        ∂(posHalfLineSpaceTimeMeasure.prod μp) =
        ∫⁻ s in Ioo 0 t.1, ∫⁻ y : ℝ, ENNReal.ofReal
          (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 * g_sy (s, y)) := by
      have hm_sq : AEMeasurable (fun zom : (ℝ × ℝ) × Ωp ↦
          ENNReal.ofReal ((Hsub zom.1 zom.2) ^ 2)) (posHalfLineSpaceTimeMeasure.prod μp) :=
        (hpsub.memLp.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      rw [lintegral_prod _ hm_sq, posHalfLineSpaceTimeMeasure_def,
        lintegral_prod _ hm_sq.lintegral_prod_right']
      have houter : ∀ s : ℝ, ∫⁻ y : ℝ,
          ∫⁻ p, ENNReal.ofReal ((Hsub (s, y) p) ^ 2) ∂μp =
          (Ioo 0 t.1).indicator (fun s ↦ ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2 * g_sy (s, y))) s :=
        fun s ↦ by
          by_cases hs : s ∈ Ioo 0 t.1
          · rw [indicator_of_mem hs]
            refine lintegral_congr fun y ↦ ?_
            have hsq : ∀ p, (Hsub (s, y) p) ^ 2 =
                (lam ^ 2 * lineHeatKernel α (t.1 + δ - s) (x - y) ^ 2) *
                  (D_diff p ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y) ^ 2 := fun p ↦ by
              rw [hHsub_sq ((s, y), p)]; simp only [hs, ↓reduceDIte]
            simp_rw [hsq]
            have h_D := hD_bd_sy ⟨s, hs.1, hs.2.le.trans t.2.2⟩ y
            rw [← ofReal_integral_eq_lintegral_ofReal (h_D.1.integrable_sq.const_mul _)
              (.of_forall fun _ ↦ by positivity), integral_const_mul]
            have hsIoc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans t.2.2⟩
            dsimp only [g_sy]; simp only [hsIoc, ↓reduceDIte]
          · rw [indicator_of_notMem hs]
            have h0 : ∀ y p, (Hsub (s, y) p) ^ 2 = 0 := fun y p ↦ by
              rw [hHsub_sq ((s, y), p)]; simp only [hs, ↓reduceDIte]
            simp [h0]
      simp_rw [houter]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    rw [← ofReal_integral_eq_lintegral_ofReal hD_mem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      hLHS_eq, hisom,
      ofReal_integral_eq_lintegral_ofReal h_int_prod (.of_forall fun _ ↦ sq_nonneg _), h_lint]
  have hD_moll_L1 : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ)
      {δseq : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δseq n) (hδ_le : ∀ n, δseq n ≤ 1)
      (hδ_tend : Tendsto δseq atTop (𝓝 0)),
      (∀ n, Measurable (fun p ↦ ∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) ∧
        Integrable (fun p ↦ |(∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) -
          D_diff p t x|) μp) ∧
      Tendsto (fun n ↦ ∫ p, |(∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) -
          D_diff p t x| ∂μp) atTop (𝓝 0) := by
    intro t x δseq hδ_pos hδ_le hδ_tend
    have ht_pos : 0 < t.1 := t.2.1
    have hm1 := tendsto_mollify_L1 hα (by positivity : 0 ≤ M₀ * t.1⁻¹) (by positivity : 0 ≤ 2 * κ)
      x ((continuous_eval_const t).measurable.comp hZp_meas) (fun y ↦ hZp_pt t y)
      hδ_pos hδ_le hδ_tend
    have hm2 := tendsto_mollify_L1 hα (by positivity : 0 ≤ M_star * (2 * Real.pi * α * t.1)⁻¹)
      le_rfl x ((continuous_eval_const t).measurable.comp hZ_mild.measurable) (fun y ↦ by
        refine ⟨(hZ_mild_bd t y).1, (hZ_mild_bd t y).2.trans ?_⟩
        rw [zero_mul, Real.exp_zero, mul_one]
        have hK := lineHeatKernel_le hα t.2.1 y
        have hK2 : lineHeatKernel α t.1 y ^ 2 ≤ (2 * Real.pi * α * t.1)⁻¹ := by
          calc lineHeatKernel α t.1 y ^ 2
              ≤ ((2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
            _ = (2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
                (Real.rpow_mul_natCast (by positivity) _ 2).symm
            _ = (2 * Real.pi * α * t.1)⁻¹ := by
                rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left hK2 hM_star) hδ_pos hδ_le hδ_tend
    have hfm : ∀ n, Measurable (fun p ↦ ∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) :=
      fun n ↦ by
        have hm_prod : Measurable (fun q : ℝ × Ωp ↦
            D_diff q.2 t q.1 * lineHeatKernel α (δseq n) (x - q.1)) :=
          ((continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
            (((continuous_eval_const t).measurable.comp (hD_meas.comp measurable_snd)).prodMk
              measurable_fst)).mul ((measurable_lineHeatKernel α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_fst)))
        exact hm_prod.stronglyMeasurable.integral_prod_left'.measurable
    have hdiff_ae : ∀ n,
        (fun p ↦ ∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) =ᵐ[μp]
        fun p ↦ (∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) -
          ∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y) := fun n ↦ by
      have hz1 := (integrable_pairing_heatKernel (F := fun p ↦ Zp p t) hα (hδ_pos n)
        (by positivity : 0 ≤ M₀ * t.1⁻¹) (by positivity) x
        ((continuous_eval_const t).measurable.comp hZp_meas) (fun y ↦ hZp_pt t y)).prod_left_ae
      have hz2 := (integrable_pairing_heatKernel (F := fun p ↦ Z_mild p t) hα (hδ_pos n)
        (by positivity : 0 ≤ M_star * (2 * Real.pi * α * t.1)⁻¹) le_rfl x
        ((continuous_eval_const t).measurable.comp hZ_mild.measurable) fun y ↦ by
          refine ⟨(hZ_mild_bd t y).1, (hZ_mild_bd t y).2.trans ?_⟩
          rw [zero_mul, Real.exp_zero, mul_one]
          have hK := lineHeatKernel_le hα t.2.1 y
          have hK2 : lineHeatKernel α t.1 y ^ 2 ≤ (2 * Real.pi * α * t.1)⁻¹ := by
            calc lineHeatKernel α t.1 y ^ 2
                ≤ ((2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (lineHeatKernel_nonneg _ _ _) hK 2
              _ = (2 * Real.pi * α * t.1) ^ (-(1 / 2 : ℝ) * (2 : ℕ)) :=
                  (Real.rpow_mul_natCast (by positivity) _ 2).symm
              _ = (2 * Real.pi * α * t.1)⁻¹ := by
                  rw [show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left hK2 hM_star).prod_left_ae
      filter_upwards [hz1, hz2] with p hp1 hp2
      have hp1' : Integrable (fun y ↦ Zp p t y * lineHeatKernel α (δseq n) (x - y)) volume := hp1
      have hp2' :
          Integrable (fun y ↦ Z_mild p t y * lineHeatKernel α (δseq n) (x - y)) volume := hp2
      rw [← integral_sub hp1' hp2']
      congr 1; ext y; dsimp only [D_diff]; simp only [ContinuousMap.sub_apply]; ring
    have hdiff_int : ∀ n, Integrable (fun p ↦
        |(∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) - D_diff p t x|) μp :=
      fun n ↦ (((((hm1.1 n).sub (hm2.1 n)).congr (hdiff_ae n).symm)).sub
        ((hD_bd_sy t x).1.integrable one_le_two)).abs
    refine ⟨fun n ↦ ⟨hfm n, hdiff_int n⟩, ?_⟩
    have hsum_tend : Tendsto (fun n ↦
        (∫ p, |(∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) - Zp p t x| ∂μp) +
        (∫ p, |(∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y)) - Z_mild p t x| ∂μp))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero, μp, νM] using hm1.2.add hm2.2
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hsum_tend
    have hi1 : Integrable (fun p ↦
        |(∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) - Zp p t x|) μp :=
      ((hm1.1 n).sub ((hZp_pt t x).1.integrable one_le_two)).abs
    have hi2 : Integrable (fun p ↦
        |(∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y)) - Z_mild p t x|) μp :=
      ((hm2.1 n).sub ((hZ_mild_bd t x).1.integrable one_le_two)).abs
    rw [← integral_add hi1 hi2]
    refine integral_mono_ae (hdiff_int n) (hi1.add hi2) ?_
    filter_upwards [hdiff_ae n] with p hp
    have hp' : (∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) =
        (∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) -
          ∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y) := hp
    rw [hp']
    have heq : (∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) -
        (∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y)) - D_diff p t x =
        ((∫ y, Zp p t y * lineHeatKernel α (δseq n) (x - y)) - Zp p t x) -
        ((∫ y, Z_mild p t y * lineHeatKernel α (δseq n) (x - y)) - Z_mild p t x) := by
      dsimp only [D_diff]; simp only [ContinuousMap.sub_apply]; ring
    rw [heq]; exact abs_sub _ _
  have hu_volterra : ∀ t ∈ Ioc (0 : ℝ) T,
      u t ≤ (lam ^ 2 / (2 * √(Real.pi * α))) * ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹ := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    let tIoc : Ioc (0 : ℝ) T := ⟨t, ht⟩
    let δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n, 0 < δseq n := fun n ↦ by dsimp only [δseq]; positivity
    have hδ_le : ∀ n, δseq n ≤ 1 := fun n ↦ by
      dsimp only [δseq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h_rhs_bd : ∀ n : ℕ,
        ∫⁻ x : ℝ, ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) ≤
          ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) *
            ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹) := fun n ↦ by
      have hswap1 : ∫⁻ x : ℝ, ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) =
          ∫⁻ s in Ioo 0 t, ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) := by
        have hm_xs : AEMeasurable (fun q : ℝ × ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - q.2) (q.1 - y) ^ 2 * g_sy (q.2, y)))
            (volume.prod (volume.restrict (Ioo 0 t))) := by
          have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal
              (lam ^ 2 * lineHeatKernel α (t + δseq n - p.1.2) (p.1.1 - p.2) ^ 2 *
                g_sy (p.1.2, p.2))) :=
            ENNReal.measurable_ofReal.comp
              ((measurable_const.mul (((measurable_lineHeatKernel α).comp
                ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
                  ((measurable_fst.comp measurable_fst).sub measurable_snd))).pow_const 2)).mul
                (hg_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
          exact hm3.lintegral_prod_right'.aemeasurable
        exact lintegral_lintegral_swap hm_xs
      rw [hswap1]
      have h_s_bd : ∀ s ∈ Ioo 0 t,
          (∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y))) ≤
          ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) * (u s * (√(t - s))⁻¹)) :=
        fun s hs ↦ by
          have h_xy_swap : ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
                (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) =
              ∫⁻ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal
                (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) := by
            have hm_xy : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
                (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (p.1 - p.2) ^ 2 *
                  g_sy (s, p.2))) (volume.prod volume) :=
              (ENNReal.measurable_ofReal.comp
                ((measurable_const.mul (((measurable_lineHeatKernel α).comp
                  (measurable_const.prodMk (measurable_fst.sub measurable_snd))).pow_const 2)).mul
                  (hg_m.comp (measurable_const.prodMk measurable_snd)))).aemeasurable
            exact lintegral_lintegral_swap hm_xy
          rw [h_xy_swap]
          have hsIoc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have h_inner_y : ∀ y : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal
                (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) =
              ENNReal.ofReal
                ((lam ^ 2 / (2 * √(Real.pi * α * (t + δseq n - s)))) * g_sy (s, y)) :=
            fun y ↦ by
              have hts_pos : 0 < t + δseq n - s := by linarith [hs.2, hδ_pos n]
              have h_int_x : Integrable (fun x : ℝ ↦
                  lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) := by
                have heq : (fun x : ℝ ↦
                    lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) =
                    fun x ↦
                      (lam ^ 2 * g_sy (s, y)) * lineHeatKernel α (t + δseq n - s) (y - x) ^ 2 := by
                  ext x; rw [← lineHeatKernel_neg, neg_sub]; ring
                rw [heq]; exact (integrable_lineHeatKernel_sq hα hts_pos y).const_mul _
              have hg_nn : 0 ≤ g_sy (s, y) := by
                dsimp only [g_sy]; rw [dite_eq_left hsIoc]
                exact integral_nonneg fun _ ↦ sq_nonneg _
              rw [← ofReal_integral_eq_lintegral_ofReal h_int_x (.of_forall fun _ ↦ by positivity)]
              have heq : (fun x : ℝ ↦
                  lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) =
                  fun x ↦
                    (lam ^ 2 * g_sy (s, y)) * lineHeatKernel α (t + δseq n - s) (y - x) ^ 2 := by
                ext x; rw [← lineHeatKernel_neg, neg_sub]; ring
              rw [heq, integral_const_mul, integral_lineHeatKernel_sq hα hts_pos y]
              congr 1; ring
          simp_rw [h_inner_y]
          have h_u := hu_bd ⟨s, hsIoc⟩
          rw [← ofReal_integral_eq_lintegral_ofReal (h_u.1.const_mul _)
            (.of_forall fun y ↦ by
              have hg_nn : 0 ≤ g_sy (s, y) := by
                dsimp only [g_sy]; rw [dite_eq_left hsIoc]
                exact integral_nonneg fun _ ↦ sq_nonneg _
              positivity), integral_const_mul]
          refine ENNReal.ofReal_le_ofReal ?_
          have hts_pos : 0 < t - s := sub_pos.mpr hs.2
          have hsq_le : √(t - s) ≤ √(t + δseq n - s) :=
            Real.sqrt_le_sqrt (by linarith [hδ_pos n])
          have hinv_le : (√(t + δseq n - s))⁻¹ ≤ (√(t - s))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hts_pos) hsq_le
          have hcoeff : lam ^ 2 / (2 * √(Real.pi * α * (t + δseq n - s))) ≤
              (lam ^ 2 / (2 * √(Real.pi * α))) * (√(t - s))⁻¹ := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ Real.pi * α)]
            calc lam ^ 2 / (2 * (√(Real.pi * α) * √(t + δseq n - s)))
                = (lam ^ 2 / (2 * √(Real.pi * α))) * (√(t + δseq n - s))⁻¹ := by ring
              _ ≤ (lam ^ 2 / (2 * √(Real.pi * α))) * (√(t - s))⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
          calc (lam ^ 2 / (2 * √(Real.pi * α * (t + δseq n - s)))) * u s
              ≤ ((lam ^ 2 / (2 * √(Real.pi * α))) * (√(t - s))⁻¹) * u s :=
                mul_le_mul_of_nonneg_right hcoeff h_u.2.1
            _ = (lam ^ 2 / (2 * √(Real.pi * α))) * (u s * (√(t - s))⁻¹) := by ring
      have h_int_s : IntegrableOn (fun s : ℝ ↦ (lam ^ 2 / (2 * √(Real.pi * α))) *
          (u s * (√(t - s))⁻¹)) (Ioo 0 t) volume := by
        refine ((integrableOn_inv_sqrt_mul_sqrt ht_pos).const_mul
          ((lam ^ 2 / (2 * √(Real.pi * α))) * C_U)).mono' ?_ ?_
        · exact (measurable_const.mul (hu_m.mul
            ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv)))
            |>.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsIoc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
          have h_u := hu_bd ⟨s, hsIoc⟩
          rw [Real.norm_of_nonneg
            (mul_nonneg (by positivity) (mul_nonneg h_u.2.1 (by positivity)))]
          have hmul : u s * (√(t - s))⁻¹ ≤ (C_U / √s) * (√(t - s))⁻¹ :=
            mul_le_mul_of_nonneg_right h_u.2.2 (by positivity)
          have hsplit : (C_U / √s) * (√(t - s))⁻¹ = C_U * (√((t - s) * s))⁻¹ := by
            rw [Real.sqrt_mul (sub_nonneg.mpr hs.2.le), mul_inv]; ring
          rw [sub_zero]
          calc (lam ^ 2 / (2 * √(Real.pi * α))) * (u s * (√(t - s))⁻¹)
              ≤ (lam ^ 2 / (2 * √(Real.pi * α))) * (C_U * (√((t - s) * s))⁻¹) :=
                mul_le_mul_of_nonneg_left (hmul.trans_eq hsplit) (by positivity)
            _ = _ := by ring
      calc ∫⁻ s in Ioo 0 t, ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
            (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y))
          ≤ ∫⁻ s in Ioo 0 t, ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) *
              (u s * (√(t - s))⁻¹)) :=
            setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun s hs ↦ h_s_bd s hs)
        _ = ENNReal.ofReal (∫ s in Ioo 0 t, (lam ^ 2 / (2 * √(Real.pi * α))) *
              (u s * (√(t - s))⁻¹)) :=
            (ofReal_integral_eq_lintegral_ofReal h_int_s (.of_forall fun s ↦ by
              refine mul_nonneg (by positivity) (mul_nonneg ?_ (by positivity))
              dsimp only [u]
              exact integral_nonneg fun y ↦ by
                dsimp only [g_sy]; split_ifs
                · exact integral_nonneg fun _ ↦ sq_nonneg _
                · exact le_rfl)).symm
        _ = ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) *
              ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹) := by
            rw [integral_const_mul]
    have h_pt_x : ∀ x : ℝ, ENNReal.ofReal (g_sy (t, x)) ≤
        Filter.liminf (fun n ↦ ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
          (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y))) atTop := by
      intro x
      obtain ⟨hl1, hl2⟩ := hD_moll_L1 tIoc x hδ_pos hδ_le hδ_tend
      have hg_p : Measurable (fun p ↦ D_diff p tIoc x) :=
        (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
          (((continuous_eval_const tIoc).measurable.comp hD_meas).prodMk measurable_const)
      have hli := lintegral_sq_le_liminf_of_tendsto_L1 (fun n ↦ (hl1 n).1) hg_p hl2
        (fun n ↦ (hl1 n).2)
      have h_lhs_eq : ENNReal.ofReal (g_sy (t, x)) =
          ∫⁻ p, ENNReal.ofReal (D_diff p tIoc x ^ 2) ∂μp := by
        dsimp only [g_sy]; rw [dite_eq_left ht]
        exact ofReal_integral_eq_lintegral_ofReal (hD_bd_sy tIoc x).1.integrable_sq
          (.of_forall fun _ ↦ sq_nonneg _)
      rw [h_lhs_eq]
      refine hli.trans (le_of_eq (congr_arg (fun f ↦ Filter.liminf f atTop) (funext fun n ↦ ?_)))
      exact hD_moll tIoc x (δseq n) (hδ_pos n)
    have h_m_x : ∀ n : ℕ, Measurable (fun x : ℝ ↦ ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
        (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 * g_sy (s, y))) := fun n ↦ by
      have hm_y : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal
          (lam ^ 2 * lineHeatKernel α (t + δseq n - q.1.2) (q.1.1 - q.2) ^ 2 *
            g_sy (q.1.2, q.2))) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_const.mul (((measurable_lineHeatKernel α).comp
            ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
              ((measurable_fst.comp measurable_fst).sub measurable_snd))).pow_const 2)).mul
            (hg_m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      exact hm_y.lintegral_prod_right'.lintegral_prod_right'
    have hu_ofReal : ENNReal.ofReal (u t) ≤ ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) *
        ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹) := by
      have h_u_eq : ENNReal.ofReal (u t) = ∫⁻ x : ℝ, ENNReal.ofReal (g_sy (t, x)) :=
        ofReal_integral_eq_lintegral_ofReal (hu_bd tIoc).1 (.of_forall fun y ↦ by
          dsimp only [g_sy]; rw [dite_eq_left ht]; exact integral_nonneg fun _ ↦ sq_nonneg _)
      calc ENNReal.ofReal (u t)
          = ∫⁻ x : ℝ, ENNReal.ofReal (g_sy (t, x)) := h_u_eq
        _ ≤ ∫⁻ x : ℝ, Filter.liminf (fun n ↦ ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
              (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 *
                g_sy (s, y))) atTop := lintegral_mono h_pt_x
        _ ≤ Filter.liminf (fun n ↦ ∫⁻ x : ℝ, ∫⁻ s in Ioo 0 t, ∫⁻ y : ℝ, ENNReal.ofReal
              (lam ^ 2 * lineHeatKernel α (t + δseq n - s) (x - y) ^ 2 *
                g_sy (s, y))) atTop := lintegral_liminf_le h_m_x
        _ ≤ ENNReal.ofReal ((lam ^ 2 / (2 * √(Real.pi * α))) *
              ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹) :=
            Filter.liminf_le_of_frequently_le
              (Filter.Frequently.of_forall h_rhs_bd) (by isBoundedDefault)
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ mul_nonneg (by
        dsimp only [u]
        exact integral_nonneg fun y ↦ by
          dsimp only [g_sy]; split_ifs
          · exact integral_nonneg fun _ ↦ sq_nonneg _
          · exact le_rfl) (by positivity)))).mp hu_ofReal
  let f_gron : ℝ → ℝ := fun s ↦ √s * u s
  let A_gron : ℝ := lam ^ 2 / (2 * √(Real.pi * α))
  have hgron : ∀ t ∈ Ioc 0 T,
      f_gron t ≤ 0 * (1 + Real.pi * A_gron * √T) *
        Real.exp (2 * (Real.pi * A_gron ^ 2 * √T) * √t) := by
    refine gronwall_volterra_narrowWedge (M := C_U) le_rfl (by positivity) ?_ ?_ ?_ ?_
    · exact ((Real.continuous_sqrt.measurable.mul hu_m).aestronglyMeasurable).restrict
    · intro s hs; exact mul_nonneg (Real.sqrt_nonneg _) (hu_bd ⟨s, hs⟩).2.1
    · intro s hs
      calc f_gron s ≤ √s * (C_U / √s) :=
            mul_le_mul_of_nonneg_left (hu_bd ⟨s, hs⟩).2.2 (Real.sqrt_nonneg _)
        _ = C_U := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hs.1).ne'
    · intro t ht
      rw [zero_add]
      have hvt := hu_volterra t ht
      calc f_gron t = √t * u t := rfl
        _ ≤ √t * (A_gron * ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹) :=
            mul_le_mul_of_nonneg_left hvt (Real.sqrt_nonneg _)
        _ = A_gron * √t * ∫ s in Ioo 0 t, u s * (√(t - s))⁻¹ := by ring
        _ = A_gron * √t * ∫ s in Ioo 0 t, f_gron s * (√((t - s) * s))⁻¹ := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
            have hne : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
            dsimp only [f_gron]
            rw [Real.sqrt_mul hts_nn, mul_inv]
            field_simp [hne]
  have hu_zero : ∀ t ∈ Ioc (0 : ℝ) T, u t = 0 := fun t ht ↦ by
    have hle := hgron t ht
    simp only [zero_mul] at hle
    have hnn : 0 ≤ √t * u t := mul_nonneg (Real.sqrt_nonneg _) (hu_bd ⟨t, ht⟩).2.1
    have h0 : √t * u t = 0 := le_antisymm hle hnn
    exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr ht.1).ne'
  have hg_zero_ae : ∀ s ∈ Ioc (0 : ℝ) T, ∀ᵐ y : ℝ ∂volume, g_sy (s, y) = 0 := fun s hs ↦ by
    have h_u := hu_bd ⟨s, hs⟩
    refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun y ↦ ?_) h_u.1).mp (hu_zero s hs)
    dsimp only [g_sy]; simp only [hs, ↓reduceDIte]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hD_zero : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∫ p, (D_diff p t x) ^ 2 ∂μp = 0 := fun t x ↦ by
    let δseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n, 0 < δseq n := fun n ↦ by dsimp only [δseq]; positivity
    have hδ_le : ∀ n, δseq n ≤ 1 := fun n ↦ by
      dsimp only [δseq]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨hl1, hl2⟩ := hD_moll_L1 t x hδ_pos hδ_le hδ_tend
    have hg_p : Measurable (fun p ↦ D_diff p t x) :=
      (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp
        (((continuous_eval_const t).measurable.comp hD_meas).prodMk measurable_const)
    have hli := lintegral_sq_le_liminf_of_tendsto_L1 (fun n ↦ (hl1 n).1) hg_p hl2
      (fun n ↦ (hl1 n).2)
    have hmoll0 : ∀ n,
        ∫⁻ p, ENNReal.ofReal ((∫ y, D_diff p t y * lineHeatKernel α (δseq n) (x - y)) ^ 2) ∂μp =
          0 := fun n ↦ by
      rw [hD_moll t x (δseq n) (hδ_pos n)]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsIoc : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans t.2.2⟩
      change ∫⁻ y : ℝ, ENNReal.ofReal
        (lam ^ 2 * lineHeatKernel α (t.1 + δseq n - s) (x - y) ^ 2 * g_sy (s, y)) = 0
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hg_zero_ae s hsIoc] with y hy
      change ENNReal.ofReal _ = 0
      rw [hy, mul_zero, ENNReal.ofReal_zero]
    simp_rw [hmoll0, Filter.liminf_const] at hli
    have h0 : ∫⁻ p, ENNReal.ofReal (D_diff p t x ^ 2) ∂μp = 0 := le_antisymm hli zero_le
    rw [← ofReal_integral_eq_lintegral_ofReal (hD_bd_sy t x).1.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _), ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm h0 (integral_nonneg fun _ ↦ sq_nonneg _)
  refine ⟨2 * M_star, by positivity, fun t x ↦ ⟨?_, ?_⟩⟩
  · exact (memLp_two_iff_integrable_sq
      ((continuous_eval_const x).comp
        (continuous_eval_const t)).measurable.aestronglyMeasurable).mpr (hL2pt t x).1
  have h1 := (hD_bd_sy t x).1
  have h2 := hZ_mild_bd t x
  have h_eq_nu : ∫ f : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)), f t x ^ 2 ∂νM = ∫ p, (Zp p t x) ^ 2 ∂μp := by
    rw [← hmp.map_eq, integral_map measurable_fst.aemeasurable
      (by rw [hmp.map_eq]; exact (hL2pt t x).1.aestronglyMeasurable)]
  rw [h_eq_nu]
  have hpt : ∀ p, (Zp p t x) ^ 2 ≤ 2 * (D_diff p t x) ^ 2 + 2 * (Z_mild p t x) ^ 2 := fun p ↦ by
    have heq : Zp p t x = D_diff p t x + Z_mild p t x := by
      dsimp only [D_diff]; simp only [ContinuousMap.sub_apply]; ring
    rw [heq]
    nlinarith [sq_nonneg (D_diff p t x - Z_mild p t x)]
  have hi1 : Integrable (fun p ↦ 2 * (D_diff p t x) ^ 2) μp := h1.integrable_sq.const_mul 2
  have hi2 : Integrable (fun p ↦ 2 * (Z_mild p t x) ^ 2) μp := h2.1.integrable_sq.const_mul 2
  calc ∫ p, (Zp p t x) ^ 2 ∂μp
      ≤ ∫ p, (2 * (D_diff p t x) ^ 2 + 2 * (Z_mild p t x) ^ 2) ∂μp :=
        integral_mono (hZp_pt t x).1.integrable_sq (hi1.add hi2) hpt
    _ = 2 * ∫ p, (D_diff p t x) ^ 2 ∂μp + 2 * ∫ p, (Z_mild p t x) ^ 2 ∂μp := by
        rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    _ = 2 * ∫ p, (Z_mild p t x) ^ 2 ∂μp := by rw [hD_zero t x, mul_zero, zero_add]
    _ ≤ 2 * (M_star * lineHeatKernel α t.1 x ^ 2) := mul_le_mul_of_nonneg_left h2.2 zero_le_two
    _ = (2 * M_star) * lineHeatKernel α t.1 x ^ 2 := by ring

/-- Upgrades any subsequential weak limit `ν` of `patchedNarrowTimeInterp hT Z N₀ N` on
$C((0, T], C(\mathbb{R}))$ to a full `IsNarrowWedgeSheMartingaleSolution`. -/
theorem isNarrowWedgeSheMartingaleSolution_of_tendsto_patchedNarrowTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : ∀ ε ∈ Ioo (0 : ℝ) T, HasMicroscopicErrorVanishingOn ε T P D E)
    (hMom : HasMicroscopicNarrowWedgeMomentBounds T P Z)
    (hInit : HasMicroscopicNarrowWedgeInit P Z)
    {N₀ : ℕ}
    (hZ_am : ∀ N, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNarrowTimeInterp hT Z N₀ N))
    {ν : ProbabilityMeasure C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}
    {subseq : ℕ → ℕ} (hsub : StrictMono subseq)
    (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    IsNarrowWedgeSheMartingaleSolution (ν : Measure C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
      (coordPosFiltration T) T α lam id :=
  have hPosMart := isPosTimeSheMartingale_of_tendsto_patchedNarrowTimeInterp hα hT hSemi hErr hMom
    hZ_am hμN_eq hsub hlim
  { isProbabilityMeasure := hPosMart.isProbabilityMeasure
    measurable := hPosMart.measurable
    adapted := hPosMart.adapted
    growth := narrowWedge_nu_gaussian_growth hα hT hSemi hErr hMom hInit hZ_am hμN_eq hsub hlim
    init_trace := narrowWedge_init_trace_of_tendsto_patchedNarrowTimeInterp hα hT hSemi hMom hInit
      hZ_am hμN_eq hsub hlim
    martingale := hPosMart.martingale }

end GaussianGrowthComparison

/-- `duhamelInitTerm` reverses sign under negation of the initial profile. -/
@[simp] lemma duhamelInitTerm_neg (α a τ : ℝ) (x : ℤ) (z : ℤ → ℝ) :
    duhamelInitTerm α a τ x (-z) = -duhamelInitTerm α a τ x z := by
  simp only [duhamelInitTerm_def, Pi.neg_apply, mul_neg, tsum_neg]

end ProbabilityTheory.MicroscopicLimit
