module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NearLimitSol

/-!
# Whole-Line SHE Martingale-Problem Identification

Completes `isWholeLineSheMartingaleSolution_of_tendsto_patchedNearTimeInterp`: any subsequential
weak limit of the laws of `patchedNearTimeInterp T Z N₀ N` on $C([0, T], C(\mathbb{R}))$ is an
`IsWholeLineSheMartingaleSolution` with respect to `coordNearFiltration T`.
-/

@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section LimitWholeLineSolution

private lemma integral_abs_le_sqrt_integral_sq' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hg2 : Integrable (fun om ↦ g om ^ 2) μ) :
    ∫ om, |g om| ∂μ ≤ Real.sqrt (∫ om, g om ^ 2 ∂μ) := by
  have hsq : (∫ om, |g om| ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ om, |g om| ^ 2 ∂μ :=
    sq_integral_le_mul_integral_sq (continuous_abs.comp_aestronglyMeasurable hgm)
      (hg2.congr (.of_forall fun _ ↦ (sq_abs _).symm))
  rw [probReal_univ, one_mul] at hsq
  have heq : ∫ om, |g om| ^ 2 ∂μ = ∫ om, g om ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun _ ↦ sq_abs _)
  rw [heq] at hsq
  exact Real.le_sqrt_of_sq_le hsq

private lemma horth_coordNear_of_L1_prox
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {T C_D C_xi C_E : ℝ} {R : ℕ} (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {Good : ∀ N, Set (Ω N)} {Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ}
    {E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ} {α lam : ℝ}
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {M : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ → ℝ} {C_unif : ℝ} (hC_unif : 0 ≤ C_unif)
    (hMc : ∀ r ∈ Icc (0 : ℝ) T, Continuous (fun f ↦ M f r))
    (hM_unif : ∀ᶠ N in atTop, ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦ |M (patchedNearTimeInterp T Z N₀ N om) r| ^ 2) (P N) ∧
      ∫ om, |M (patchedNearTimeInterp T Z N₀ N om) r| ^ 2 ∂P N ≤ C_unif)
    {D_prox : ∀ N, ℝ → Ω N → ℝ}
    (hD_mg : ∀ᶠ N in atTop, IsAeMartingaleOn (P N)
      (rescaledFiltration N ((ℱ N).ambientNullAugmentation (P N)).rightCont) 0 T (D_prox N))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hst : s ≤ t)
    (h_prox : ∀ r ∈ Icc (0 : ℝ) T, Tendsto (fun N : ℕ ↦ ∫ om,
      |M (patchedNearTimeInterpUpgraded T (Z' N) N₀ N om) r - D_prox N r om| ∂P N)
      atTop (𝓝 0))
    (h_grid : Tendsto (fun N : ℕ ↦
      ∫ om, |D_prox N (gridCeilTime T N s) om - D_prox N s om| ∂P N) atTop (𝓝 0)) :
    (∫ f, (M f t - M f s) ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = 0) ∧
    ∀ (k : ℕ) (r : Fin k → Icc (0 : ℝ) T), (∀ q, (r q).1 ≤ s) →
      ∀ (x : Fin k → ℝ) (ξ : Fin k → ℝ),
        ∫ f, Real.cos (∑ q : Fin k, ξ q * f (r q) (x q)) * (M f t - M f s)
          ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = 0 ∧
        ∫ f, Real.sin (∑ q : Fin k, ξ q * f (r q) (x q)) * (M f t - M f s)
          ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = 0 := by
  rcases eq_or_lt_of_le hst with rfl | hslt
  · refine ⟨by simp, fun k r _ x ξ ↦ ⟨by simp, by simp⟩⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hM_unif
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
  have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
    hlim.comp (tendsto_add_atTop_nat k₀)
  have horth : ∀ (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ),
      Continuous F → (∀ f, |F f| ≤ 1) →
      (∀ (N : ℕ) (GoodN : Set (Ω N)) (Z'N D'N : ℝ → ℤ → Ω N → ℝ)
        (E'N : ℝ → ℤ → ℤ → Ω N → ℝ),
        IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
          GoodN Z'N D'N E'N C_D C_xi C_E R →
        Measurable[rescaledFiltration N ((ℱ N).ambientNullAugmentation (P N)).rightCont
          (gridCeilTime T N s)]
          (fun om ↦ F (patchedNearTimeInterpUpgraded T Z'N N₀ N om))) →
      ∫ f, F f * (M f t - M f s) ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) = 0 :=
    fun F hFc hFbd hFm_N ↦ by
      let G : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → ℝ := fun f ↦ F f * (M f t - M f s)
      have hGc : Continuous G := hFc.mul ((hMc t ht).sub (hMc s hs))
      have hGc2 : Continuous (fun f ↦ |G f| ^ (2 : ℝ)) :=
        (continuous_abs.comp hGc).rpow_const fun _ ↦ Or.inr (by norm_num)
      have hG_bd_k : ∀ k : ℕ,
          Integrable (fun f ↦ |G f| ^ (2 : ℝ))
            (μN (subseq (k + k₀)) : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) ∧
          ∫ f, |G f| ^ (2 : ℝ)
              ∂(μN (subseq (k + k₀)) : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) ≤
            4 * C_unif := fun k ↦ by
        let N := subseq (k + k₀)
        have hN : N₁ ≤ N := hk₀ _ (Nat.le_add_left k₀ k)
        have hMt := hN₁ N hN t ht
        have hMs := hN₁ N hN s hs
        have hmG : AEMeasurable (fun om ↦ G (patchedNearTimeInterp T Z N₀ N om)) (P N) :=
          hGc.measurable.comp_aemeasurable (aemeasurable_patchedNearTimeInterp hT hZ_am N)
        have hpt : ∀ om, |G (patchedNearTimeInterp T Z N₀ N om)| ^ 2 ≤
            2 * |M (patchedNearTimeInterp T Z N₀ N om) t| ^ 2 +
            2 * |M (patchedNearTimeInterp T Z N₀ N om) s| ^ 2 := fun om ↦ by
          have h1 : |G (patchedNearTimeInterp T Z N₀ N om)| ≤
              |M (patchedNearTimeInterp T Z N₀ N om) t| +
              |M (patchedNearTimeInterp T Z N₀ N om) s| := by
            dsimp only [G]; rw [abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (hFbd (patchedNearTimeInterp T Z N₀ N om))).trans (abs_sub _ _)
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          linarith [sq_nonneg (|M (patchedNearTimeInterp T Z N₀ N om) t| -
            |M (patchedNearTimeInterp T Z N₀ N om) s|)]
        have hmaj : Integrable (fun om ↦
            2 * |M (patchedNearTimeInterp T Z N₀ N om) t| ^ 2 +
            2 * |M (patchedNearTimeInterp T Z N₀ N om) s| ^ 2) (P N) :=
          (hMt.1.const_mul 2).add (hMs.1.const_mul 2)
        have hiG : Integrable
            (fun om ↦ |G (patchedNearTimeInterp T Z N₀ N om)| ^ 2) (P N) :=
          hmaj.mono' ((continuous_abs.measurable.comp_aemeasurable hmG).pow_const
            2).aestronglyMeasurable (.of_forall fun om ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
        have hiG_rpow : Integrable
            (fun om ↦ |G (patchedNearTimeInterp T Z N₀ N om)| ^ (2 : ℝ)) (P N) := by
          simpa only [Real.rpow_two] using hiG
        have hint_le : ∫ om, |G (patchedNearTimeInterp T Z N₀ N om)| ^ 2 ∂P N ≤
            4 * C_unif := by
          refine (integral_mono hiG hmaj hpt).trans ?_
          rw [integral_add (hMt.1.const_mul 2) (hMs.1.const_mul 2),
            integral_const_mul, integral_const_mul]
          linarith [hMt.2, hMs.2]
        refine ⟨?_, ?_⟩
        · rw [hμN_eq, integrable_map_measure hGc2.aestronglyMeasurable
            (aemeasurable_patchedNearTimeInterp hT hZ_am N)]
          exact hiG_rpow
        · rw [hμN_eq, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am N)
            hGc2.aestronglyMeasurable]
          simpa only [Real.rpow_two] using hint_le
      have hG_tr := tendsto_integral_of_tendsto_probMeas_unif_rpow (p := 2) (C := 4 * C_unif)
        hlim_shift hGc one_lt_two (by positivity) (fun k ↦ (hG_bd_k k).1)
        (fun k ↦ (hG_bd_k k).2)
      have hN_zero : Tendsto (fun N : ℕ ↦
          ∫ om, G (patchedNearTimeInterp T Z N₀ N om) ∂P N) atTop (𝓝 0) := by
        have h_ev : ∀ᶠ N : ℕ in atTop,
            |∫ om, G (patchedNearTimeInterp T Z N₀ N om) ∂P N| ≤
              (∫ om, |M (patchedNearTimeInterpUpgraded T (Z' N) N₀ N om) t -
                  D_prox N t om| ∂P N) +
              (∫ om, |M (patchedNearTimeInterpUpgraded T (Z' N) N₀ N om) s -
                  D_prox N s om| ∂P N) +
              (∫ om, |D_prox N (gridCeilTime T N s) om - D_prox N s om| ∂P N) := by
          have hdt_ev : ∀ᶠ N : ℕ in atTop, gridCeilTime T N s ≤ t := by
            have hinv : Tendsto (fun N : ℕ ↦ T / (N : ℝ) ^ 3) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_pow_atTop (by omega : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
            filter_upwards [eventually_ge_atTop 1,
              hinv.eventually (eventually_le_nhds (sub_pos.mpr hslt))] with N hN1 hdt
            linarith [gridCeilTime_sub_le hT hN1 hs.1]
          filter_upwards [hU_ev, eventually_ge_atTop N₀, hM_unif, hD_mg, hdt_ev]
            with N ⟨_, hU⟩ _ hM_N hDmg hsNt
          let Zc' := patchedNearTimeInterpUpgraded T (Z' N) N₀ N
          have hae_Z : Zc' =ᵐ[P N] patchedNearTimeInterp T Z N₀ N := by
            filter_upwards [patchedNearTimeInterpUpgraded_ae_eq hU (fun _ ↦ Z N) rfl N₀]
              with om hom
            exact hom
          have hae_G : (fun om ↦ G (patchedNearTimeInterp T Z N₀ N om)) =ᵐ[P N]
              fun om ↦ G (Zc' om) := hae_Z.symm.mono fun om hom ↦ congrArg G hom
          rw [integral_congr_ae hae_G]
          let s_N : ℝ := gridCeilTime T N s
          have hsN_mem : s_N ∈ Icc (0 : ℝ) T := gridCeilTime_mem_Icc hT N hs.2
          have hm_Zc' : Measurable Zc' := measurable_patchedNearTimeInterp_upgraded hU hT.le N₀
          have hFZ_m := hFm_N N (Good N) (Z' N) (D' N) (E' N) hU
          have horth_N := integral_mul_eq_zero_of_isAeMartingaleOn hsN_mem ht hsNt hDmg hFZ_m
            (fun om ↦ hFbd (Zc' om))
          have hm_M : ∀ r ∈ Icc (0 : ℝ) T, Integrable (fun om ↦ M (Zc' om) r) (P N) :=
            fun r hr ↦ by
              have hm_p : AEMeasurable
                  (fun om ↦ M (patchedNearTimeInterp T Z N₀ N om) r) (P N) :=
                (hMc r hr).measurable.comp_aemeasurable
                  (aemeasurable_patchedNearTimeInterp hT hZ_am N)
              have hint_p : Integrable
                  (fun om ↦ M (patchedNearTimeInterp T Z N₀ N om) r) (P N) :=
                ((integrable_const 1).add (hM_N r hr).1).mono' hm_p.aestronglyMeasurable
                  (.of_forall fun om ↦ by
                    dsimp only [Pi.add_apply]
                    rw [Real.norm_eq_abs]
                    nlinarith [sq_nonneg (|M (patchedNearTimeInterp T Z N₀ N om) r| - 1),
                      sq_abs (M (patchedNearTimeInterp T Z N₀ N om) r)])
              exact hint_p.congr (hae_Z.symm.mono fun om hom ↦ congrArg (fun f ↦ M f r) hom)
          let X_s : Ω N → ℝ := fun om ↦ M (Zc' om) t - M (Zc' om) s
          let X_d : Ω N → ℝ := fun om ↦ D_prox N t om - D_prox N s_N om
          have hXs_int : Integrable X_s (P N) := (hm_M t ht).sub (hm_M s hs)
          have hXd_int : Integrable X_d (P N) := (hDmg.1 t ht).sub (hDmg.1 s_N hsN_mem)
          have hFZ_meas : Measurable (fun om ↦ F (Zc' om)) :=
            hFZ_m.mono ((rescaledFiltration N
              ((ℱ N).ambientNullAugmentation (P N)).rightCont).le s_N) le_rfl
          have hFXs_int : Integrable (fun om ↦ F (Zc' om) * X_s om) (P N) :=
            hXs_int.norm.mono' (hFZ_meas.aestronglyMeasurable.mul hXs_int.aestronglyMeasurable)
              (.of_forall fun om ↦ by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
                exact mul_le_of_le_one_left (abs_nonneg _) (hFbd (Zc' om)))
          have hFXd_int : Integrable (fun om ↦ F (Zc' om) * X_d om) (P N) :=
            hXd_int.norm.mono' (hFZ_meas.aestronglyMeasurable.mul hXd_int.aestronglyMeasurable)
              (.of_forall fun om ↦ by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
                exact mul_le_of_le_one_left (abs_nonneg _) (hFbd (Zc' om)))
          have hsub_eq : ∫ om, G (Zc' om) ∂P N =
              ∫ om, F (Zc' om) * (X_s om - X_d om) ∂P N := by
            have heq : (fun om ↦ F (Zc' om) * (X_s om - X_d om)) =
                fun om ↦ G (Zc' om) - F (Zc' om) * X_d om := by
              ext om; dsimp only [G, X_s, X_d]; ring
            rw [heq, integral_sub hFXs_int hFXd_int, horth_N.2, sub_zero]
          rw [hsub_eq]
          have hdiff_int : Integrable (fun om ↦ F (Zc' om) * (X_s om - X_d om)) (P N) := by
            have heq : (fun om ↦ F (Zc' om) * (X_s om - X_d om)) =
                fun om ↦ F (Zc' om) * X_s om - F (Zc' om) * X_d om := by
              ext om; ring
            rw [heq]; exact hFXs_int.sub hFXd_int
          have h1 : Integrable (fun om ↦ |M (Zc' om) t - D_prox N t om|) (P N) :=
            ((hm_M t ht).sub (hDmg.1 t ht)).abs
          have h2 : Integrable (fun om ↦ |M (Zc' om) s - D_prox N s om|) (P N) :=
            ((hm_M s hs).sub (hDmg.1 s hs)).abs
          have h3 : Integrable (fun om ↦ |D_prox N s_N om - D_prox N s om|) (P N) :=
            ((hDmg.1 s_N hsN_mem).sub (hDmg.1 s hs)).abs
          have hpt : ∀ om, |F (Zc' om) * (X_s om - X_d om)| ≤
              |M (Zc' om) t - D_prox N t om| + |M (Zc' om) s - D_prox N s om| +
              |D_prox N s_N om - D_prox N s om| := fun om ↦ by
            have hid : X_s om - X_d om = (M (Zc' om) t - D_prox N t om) -
                (M (Zc' om) s - D_prox N s om) + (D_prox N s_N om - D_prox N s om) := by
              dsimp only [X_s, X_d]; ring
            calc |F (Zc' om) * (X_s om - X_d om)|
                = |F (Zc' om)| * |X_s om - X_d om| := abs_mul _ _
              _ ≤ 1 * |X_s om - X_d om| :=
                  mul_le_mul_of_nonneg_right (hFbd (Zc' om)) (abs_nonneg _)
              _ = |X_s om - X_d om| := one_mul _
              _ ≤ |(M (Zc' om) t - D_prox N t om) - (M (Zc' om) s - D_prox N s om)| +
                    |D_prox N s_N om - D_prox N s om| := by
                  rw [hid]; exact abs_add_le _ _
              _ ≤ |M (Zc' om) t - D_prox N t om| + |M (Zc' om) s - D_prox N s om| +
                    |D_prox N s_N om - D_prox N s om| :=
                  add_le_add (abs_sub _ _) le_rfl
          refine abs_integral_le_integral_abs.trans
            ((integral_mono hdiff_int.abs ((h1.add h2).add h3) hpt).trans_eq ?_)
          have h12 := integral_add h1 h2
          have h123 := integral_add (h1.add h2) h3
          simp only [Pi.add_apply] at h12 h123
          dsimp only [Pi.add_apply]
          rw [h123, h12]
        have hrhs : Tendsto (fun N : ℕ ↦
            (∫ om, |M (patchedNearTimeInterpUpgraded T (Z' N) N₀ N om) t -
                D_prox N t om| ∂P N) +
            (∫ om, |M (patchedNearTimeInterpUpgraded T (Z' N) N₀ N om) s -
                D_prox N s om| ∂P N) +
            (∫ om, |D_prox N (gridCeilTime T N s) om - D_prox N s om| ∂P N))
            atTop (𝓝 0) := by
          simpa using ((h_prox t ht).add (h_prox s hs)).add h_grid
        exact squeeze_zero_norm' h_ev (by simpa [Real.norm_eq_abs] using hrhs)
      have h_sub_zero : Tendsto (fun k ↦
          ∫ om, G (patchedNearTimeInterp T Z N₀ (subseq (k + k₀)) om)
            ∂P (subseq (k + k₀))) atTop (𝓝 0) :=
        hN_zero.comp (hsub.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
      have h_lim_G : Tendsto (fun k ↦
          ∫ om, G (patchedNearTimeInterp T Z N₀ (subseq (k + k₀)) om)
            ∂P (subseq (k + k₀))) atTop
          (𝓝 (∫ f, G f ∂(ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))))) :=
        hG_tr.2.congr fun k ↦ by
          rw [hμN_eq, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am _)
            hGc.aestronglyMeasurable]
      exact tendsto_nhds_unique h_lim_G h_sub_zero
  refine ⟨?_, fun k r hr x ξ ↦ ⟨?_, ?_⟩⟩
  · simpa using horth (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)
      (fun _ _ _ _ _ _ ↦ measurable_const)
  · have hc : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        Real.cos (∑ q : Fin k, ξ q * f (r q) (x q))) :=
      Real.continuous_cos.comp (continuous_finset_sum_c Finset.univ _ fun q _ ↦
        continuous_const.mul ((continuous_eval_const (x q)).comp (continuous_eval_const (r q))))
    refine horth _ hc (fun f ↦ Real.abs_cos_le_one _) fun N GoodN Z'N D'N E'N hU ↦ ?_
    exact Real.continuous_cos.measurable.comp (Finset.measurable_sum _ fun q _ ↦
      Measurable.const_mul
        (measurable_patchedNearTimeInterpUpgraded_eval hT hU N₀ hs.2 (r q) (hr q) (x q)) _)
  · have hs' : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        Real.sin (∑ q : Fin k, ξ q * f (r q) (x q))) :=
      Real.continuous_sin.comp (continuous_finset_sum_c Finset.univ _ fun q _ ↦
        continuous_const.mul ((continuous_eval_const (x q)).comp (continuous_eval_const (r q))))
    refine horth _ hs' (fun f ↦ Real.abs_sin_le_one _) fun N GoodN Z'N D'N E'N hU ↦ ?_
    exact Real.continuous_sin.measurable.comp (Finset.measurable_sum _ fun q _ ↦
      Measurable.const_mul
        (measurable_patchedNearTimeInterpUpgraded_eval hT hU N₀ hs.2 (r q) (hr q) (x q)) _)

private lemma lin_mart_of_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {M_lin : ℝ} (hMlin_nn : 0 ≤ M_lin)
    (hM_L2_unif : ∀ᶠ N in atTop, ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦
        |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2) (P N) ∧
      ∫ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 ∂P N ≤
        1 + M_lin)
    (hM_nu2 : ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (sheLinearMartingale α (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) 2
        (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))) :
    IsAeMartingaleOn (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (coordNearFiltration T) 0 T
      (sheLinearMartingale α id φ) := by
  obtain ⟨K_lin, hK_lin, hout_lin, hlin_prox⟩ :=
    tendsto_sheLinearMartingale_sub_rescaledHeatMartBox_L2 hα hT hSemi hErr hMom hInit hCD
      Good Z' D' E' hU_ev N₀ hφ hsupp
  refine isAeMartingaleOn_coordNearFiltration_of_trig
    (fun t ht ↦ (hM_nu2 t ht).integrable one_le_two)
    (fun t ht ↦ ⟨sheLinearMartingale α id φ t,
      measurable_coordNearFiltration_sheLinearMartingale α hφ hsupp ht, EventuallyEq.rfl⟩)
    fun s hs t ht hst ↦ horth_coordNear_of_L1_prox hT hU_ev hZ_am hμN_eq hsub hlim
      (by linarith) (fun r hr ↦ continuous_sheLinearMartingale α hφ hsupp hr) hM_L2_unif
      (D_prox := fun N r om ↦ rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om)
      (hU_ev.mono fun N ⟨_, hU⟩ ↦ (rescaledHeatMartBox_memLp_and_martingale hU φ K_lin).2)
      hs ht hst
      (fun r hr ↦ by
        have h_sq_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (∫ om,
            (sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ r om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om) ^ 2 ∂P N))
            atTop (𝓝 0) := by
          simpa [Real.sqrt_zero] using (hlin_prox r hr).sqrt
        have h_ev : ∀ᶠ N : ℕ in atTop, ∫ om,
            |sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ r om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om| ∂P N ≤
            Real.sqrt (∫ om,
              (sheLinearMartingale α (patchedNearTimeInterpUpgraded T (Z' N) N₀ N) φ r om -
                rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om) ^ 2 ∂P N) := by
          filter_upwards [hU_ev, hM_L2_unif, eventually_ge_atTop N₀] with N ⟨_, hU⟩ hMN _
          let Zc' := patchedNearTimeInterpUpgraded T (Z' N) N₀ N
          have hm_Zc' := measurable_patchedNearTimeInterp_upgraded hU hT.le N₀
          have hae_Z : Zc' =ᵐ[P N] patchedNearTimeInterp T Z N₀ N := by
            filter_upwards [patchedNearTimeInterpUpgraded_ae_eq hU (fun _ ↦ Z N) rfl N₀]
              with om hom
            exact hom
          have hm_she : Measurable (sheLinearMartingale α Zc' φ r) :=
            (continuous_sheLinearMartingale α hφ hsupp hr).measurable.comp hm_Zc'
          have hL2_she : Integrable
              (fun om ↦ sheLinearMartingale α Zc' φ r om ^ 2) (P N) := by
            have hi2 : Integrable (fun om ↦
                sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om ^ 2) (P N) :=
              (hMN r hr).1.congr (.of_forall fun om ↦ sq_abs _)
            exact hi2.congr (hae_Z.symm.mono fun om hom ↦ by
              simp only [sheLinearMartingale_of_mem _ _ _ hr, hom])
          have hL2_disc : Integrable (fun om ↦
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om ^ 2) (P N) :=
            ((rescaledHeatMartBox_memLp_and_martingale hU φ K_lin).1 r hr).integrable_sq
          have hm_d := (((rescaledHeatMartBox_memLp_and_martingale hU φ K_lin).1 r
            hr).aestronglyMeasurable.aemeasurable)
          have hpt : ∀ om, (sheLinearMartingale α Zc' φ r om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om) ^ 2 ≤
              2 * sheLinearMartingale α Zc' φ r om ^ 2 +
              2 * rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om ^ 2 := fun om ↦ by
            linarith [sq_nonneg (sheLinearMartingale α Zc' φ r om +
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om)]
          have hd2 : Integrable (fun om ↦ (sheLinearMartingale α Zc' φ r om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) r om) ^ 2) (P N) :=
            ((hL2_she.const_mul 2).add (hL2_disc.const_mul 2)).mono'
              ((hm_she.aemeasurable.sub hm_d).pow_const 2).aestronglyMeasurable
              (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
          exact integral_abs_le_sqrt_integral_sq'
            (hm_she.aemeasurable.sub hm_d).aestronglyMeasurable hd2
        exact squeeze_zero'
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          h_ev h_sq_lim)
      (by
        have hgrid_L2 := tendsto_rescaledHeatMartBox_gridCeil_sub_L2 hα hT hSemi hMom hInit hCD
          Good Z' D' E' hU_ev hφ hsupp hK_lin (fun z hz ↦ (hout_lin z hz).1) hs
        have h_sq_lim : Tendsto (fun N : ℕ ↦ Real.sqrt (∫ om,
            (rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) (gridCeilTime T N s) om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) s om) ^ 2 ∂P N))
            atTop (𝓝 0) := by
          simpa [Real.sqrt_zero] using hgrid_L2.sqrt
        have h_ev : ∀ᶠ N : ℕ in atTop,
            ∫ om, |rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) (gridCeilTime T N s) om -
              rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) s om| ∂P N ≤
            Real.sqrt (∫ om,
              (rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) (gridCeilTime T N s) om -
                rescaledHeatMartBox α N φ K_lin (Z' N) (D' N) s om) ^ 2 ∂P N) := by
          filter_upwards [hU_ev] with N ⟨_, hU⟩
          have hsN := gridCeilTime_mem_Icc hT N hs.2
          have h1 := (rescaledHeatMartBox_memLp_and_martingale hU φ K_lin).1
            (gridCeilTime T N s) hsN
          have h2 := (rescaledHeatMartBox_memLp_and_martingale hU φ K_lin).1 s hs
          exact integral_abs_le_sqrt_integral_sq' (h1.sub h2).aestronglyMeasurable
            (h1.sub h2).integrable_sq
        exact squeeze_zero'
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
          h_ev h_sq_lim)

private lemma quad_mart_of_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν))
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (Good : ∀ N, Set (Ω N)) (Z' D' : ∀ N, ℝ → ℤ → Ω N → ℝ)
    (E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ)
    (hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {M_quad : ℝ} (hMquad_nn : 0 ≤ M_quad)
    (hQ_L2_unif : ∀ᶠ N in atTop, ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦
        |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2) (P N) ∧
      ∫ om, |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 ∂P N ≤
        M_quad)
    (hQ_nu_int : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (sheQuadMartingale α lam (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t)
        (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))) :
    IsAeMartingaleOn (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (coordNearFiltration T) 0 T
      (sheQuadMartingale α lam id φ) := by
  obtain ⟨K_quad, hK_quad, hout_quad, hquad_prox⟩ :=
    tendsto_sheQuadMartingale_sub_rescaledQuadBox_L1 hα hT hSemi hErr hMom hInit hCD hCE
      Good Z' D' E' hU_ev N₀ hφ hsupp
  refine isAeMartingaleOn_coordNearFiltration_of_trig hQ_nu_int
    (fun t ht ↦ ⟨sheQuadMartingale α lam id φ t,
      measurable_coordNearFiltration_sheQuadMartingale α lam hφ hsupp ht, EventuallyEq.rfl⟩)
    fun s hs t ht hst ↦ horth_coordNear_of_L1_prox hT hU_ev hZ_am hμN_eq hsub hlim
      hMquad_nn (fun r hr ↦ continuous_sheQuadMartingale α lam hφ hsupp hr) hQ_L2_unif
      (D_prox := fun N r om ↦ rescaledHeatMartBox α N φ K_quad (Z' N) (D' N) r om ^ 2 -
        rescaledCovIntegralBox lam N φ K_quad (Z' N) (E' N) r om)
      (hU_ev.mono fun N ⟨_, hU⟩ ↦ rescaledQuadBox_isAeMartingaleOn hU φ K_quad)
      hs ht hst hquad_prox
      (tendsto_rescaledQuadBox_gridCeil_sub_L1 hα hT hSemi hMom hInit hCD hCE
        Good Z' D' E' hU_ev hφ hsupp hK_quad (fun z hz ↦ (hout_quad z hz).1) hs)

/-- Any subsequential weak limit `ν` on $C([0, T], C(\mathbb{R}))$ of the laws of
`patchedNearTimeInterp T Z N₀ N` is an `IsWholeLineSheMartingaleSolution` with respect to
`coordNearFiltration T`. -/
theorem isWholeLineSheMartingaleSolution_of_tendsto_patchedNearTimeInterp
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)}
    {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    {z₀ : C(ℝ, ℝ)}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E)
    (hErr : HasMicroscopicErrorVanishingOn 0 T P D E)
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (hInit : HasMicroscopicNearStationaryInit P Z z₀)
    {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    {μN : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hμN_eq : ∀ N, (μN N : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) =
      (P N).map (patchedNearTimeInterp T Z N₀ N))
    {ν : ProbabilityMeasure C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {subseq : ℕ → ℕ}
    (hsub : StrictMono subseq) (hlim : Tendsto (μN ∘ subseq) atTop (𝓝 ν)) :
    IsWholeLineSheMartingaleSolution (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
      (coordNearFiltration T) T α lam z₀ id := by
  refine
    { isProbabilityMeasure := inferInstance
      measurable := measurable_id
      adapted := fun t x ↦ ⟨fun f ↦ f t x, coordNearFiltration_eval_measurable t x,
        EventuallyEq.rfl⟩
      growth := hasExpGrowthBound_of_tendsto_patchedNearTimeInterp hT hZ_am hMom hμN_eq hsub hlim
      init := init_eq_of_tendsto_patchedNearTimeInterp hT hZ_am hInit hμN_eq hsub hlim
      martingale := fun φ hφ hsupp ↦ ?_ }
  obtain ⟨C_D, C_xi, C_E, R, hCD, _, hCE, hU_ev_ex⟩ :=
    eventually_exists_upgraded_microscopicHeat hT hSemi
  obtain ⟨N_up, hN_up⟩ := eventually_atTop.mp hU_ev_ex
  let Good : ∀ N, Set (Ω N) := fun N ↦
    if h : N_up ≤ N then (hN_up N h).2.choose else ∅
  let Z' : ∀ N, ℝ → ℤ → Ω N → ℝ := fun N ↦
    if h : N_up ≤ N then (hN_up N h).2.choose_spec.choose else 0
  let D' : ∀ N, ℝ → ℤ → Ω N → ℝ := fun N ↦
    if h : N_up ≤ N then (hN_up N h).2.choose_spec.choose_spec.choose else 0
  let E' : ∀ N, ℝ → ℤ → ℤ → Ω N → ℝ := fun N ↦
    if h : N_up ≤ N then (hN_up N h).2.choose_spec.choose_spec.choose_spec.choose else 0
  have hU_ev : ∀ᶠ N in atTop, 1 ≤ N ∧
      IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
        (Good N) (Z' N) (D' N) (E' N) C_D C_xi C_E R :=
    eventually_atTop.mpr ⟨N_up, fun N hN ↦ by
      refine ⟨(hN_up N hN).1, ?_⟩
      dsimp only [Good, Z', D', E']
      simp only [hN, ↓reduceDIte]
      exact (hN_up N hN).2.choose_spec.choose_spec.choose_spec.choose_spec⟩
  obtain ⟨M_lin, M_quad, hMlin_nn, hMquad_nn, hMart_unif⟩ :=
    patchedNearTimeInterp_martingale_unif_bounds hT hZ_am hMom α lam hφ hsupp
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hMart_unif
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsub.tendsto_atTop.eventually_ge_atTop N₁)
  have hlim_shift : Tendsto (fun k ↦ μN (subseq (k + k₀))) atTop (𝓝 ν) :=
    hlim.comp (tendsto_add_atTop_nat k₀)
  have hM_nu2 : ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (sheLinearMartingale α (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) 2
        (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) := fun t ht ↦ by
    have hGc : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        sheLinearMartingale α id φ t f ^ 2) :=
      (continuous_sheLinearMartingale α hφ hsupp ht).pow 2
    have hG_int : ∀ k : ℕ, Integrable (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        sheLinearMartingale α id φ t f ^ 2)
        (μN (subseq (k + k₀)) : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) := fun k ↦ by
      rw [hμN_eq, integrable_map_measure hGc.aestronglyMeasurable
        (aemeasurable_patchedNearTimeInterp hT hZ_am _)]
      have h4 := (hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t ht).1
      exact ((h4.add (integrable_const 1)).mono'
        (hGc.aestronglyMeasurable.comp_aemeasurable
          (aemeasurable_patchedNearTimeInterp hT hZ_am _))
        (.of_forall fun om ↦ by
          dsimp only [Function.comp_apply, Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have heq : sheLinearMartingale α id φ t
              (patchedNearTimeInterp T Z N₀ (subseq (k + k₀)) om) =
              sheLinearMartingale α (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om :=
            rfl
          rw [heq]
          nlinarith [sq_nonneg ((sheLinearMartingale α
            (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om) ^ 2 - 1),
            sq_abs (sheLinearMartingale α
              (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om)]))
    have hG_bd : ∀ k : ℕ, ∫ f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
        sheLinearMartingale α id φ t f ^ 2 ∂(μN (subseq (k + k₀)) :
          Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) ≤ 1 + M_lin := fun k ↦ by
      rw [hμN_eq, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am _)
        hGc.aestronglyMeasurable]
      have h4 := hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t ht
      have hpt : ∀ om, sheLinearMartingale α
          (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om ^ 2 ≤
          1 + |sheLinearMartingale α
            (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om| ^ 4 := fun om ↦ by
        nlinarith [sq_nonneg (|sheLinearMartingale α
          (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om| ^ 2 - 1 / 2),
          sq_abs (sheLinearMartingale α
            (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om)]
      have hi2 : Integrable (fun om ↦ sheLinearMartingale α
          (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om ^ 2)
          (P (subseq (k + k₀))) :=
        (integrable_map_measure hGc.aestronglyMeasurable
          (aemeasurable_patchedNearTimeInterp hT hZ_am _)).mp
          (by simpa only [← hμN_eq] using hG_int k)
      calc ∫ om, sheLinearMartingale α
            (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om ^ 2 ∂
            (P (subseq (k + k₀)))
          ≤ ∫ om, (1 + |sheLinearMartingale α
              (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om| ^ 4) ∂
              (P (subseq (k + k₀))) :=
            integral_mono hi2 ((integrable_const 1).add h4.1) hpt
        _ = 1 + ∫ om, |sheLinearMartingale α
              (patchedNearTimeInterp T Z N₀ (subseq (k + k₀))) φ t om| ^ 4 ∂
              (P (subseq (k + k₀))) := by
            simpa only [Pi.add_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] using
              integral_add (integrable_const (1 : ℝ)) h4.1
        _ ≤ 1 + M_lin := by linarith [h4.2.1]
    have hres := integral_le_liminf_of_tendsto_nonneg hlim_shift hGc (fun _ ↦ sq_nonneg _)
      (by linarith) hG_int hG_bd
    exact (memLp_two_iff_integrable_sq
      (continuous_sheLinearMartingale α hφ hsupp ht).aestronglyMeasurable).mpr hres.1
  have hQ_nu_int : ∀ t ∈ Icc (0 : ℝ) T,
      Integrable (sheQuadMartingale α lam (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t)
        (ν : Measure C(Icc (0 : ℝ) T, C(ℝ, ℝ))) := fun t ht ↦ by
    have hFc := continuous_sheQuadMartingale α lam hφ hsupp ht
    have hFc2 : Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        |sheQuadMartingale α lam id φ t f| ^ (2 : ℝ)) :=
      (continuous_abs.comp hFc).rpow_const fun _ ↦ Or.inr (by norm_num)
    have h_tr := tendsto_integral_of_tendsto_probMeas_unif_rpow (p := 2) (C := M_quad)
      hlim_shift hFc one_lt_two hMquad_nn
      (fun k ↦ by
        rw [hμN_eq, integrable_map_measure hFc2.aestronglyMeasurable
          (aemeasurable_patchedNearTimeInterp hT hZ_am _)]
        simp only [Real.rpow_two]
        exact (hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t ht).2.2.1)
      (fun k ↦ by
        rw [hμN_eq, integral_map (aemeasurable_patchedNearTimeInterp hT hZ_am _)
          hFc2.aestronglyMeasurable]
        simp only [Real.rpow_two]
        exact (hN₁ (subseq (k + k₀)) (hk₀ _ (Nat.le_add_left k₀ k)) t ht).2.2.2)
    exact h_tr.1
  have hM_L2_unif : ∀ᶠ N in atTop, ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦
        |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2) (P N) ∧
      ∫ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 ∂P N ≤
        1 + M_lin := by
    filter_upwards [hMart_unif, eventually_ge_atTop N₀] with N hMN _ r hr
    have h4 := hMN r hr
    have hm : AEMeasurable (fun om ↦
        sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om) (P N) :=
      (continuous_sheLinearMartingale α hφ hsupp hr).measurable.comp_aemeasurable
        (aemeasurable_patchedNearTimeInterp hT hZ_am N)
    have hpt : ∀ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 ≤
        1 + |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 4 := fun om ↦ by
      nlinarith [sq_nonneg (|sheLinearMartingale α
        (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 - 1 / 2)]
    have hi2 : Integrable (fun om ↦
        |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2) (P N) :=
      ((integrable_const 1).add h4.1).mono'
        ((continuous_abs.measurable.comp_aemeasurable hm).pow_const 2).aestronglyMeasurable
        (.of_forall fun om ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt om)
    refine ⟨hi2, (integral_mono hi2 ((integrable_const (1 : ℝ)).add h4.1) hpt).trans ?_⟩
    change ∫ om, (1 : ℝ) +
        |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 4 ∂P N ≤ 1 + M_lin
    rw [integral_add (integrable_const (1 : ℝ)) h4.1, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    linarith [h4.2.1]
  have hQ_L2_unif : ∀ᶠ N in atTop, ∀ r ∈ Icc (0 : ℝ) T,
      Integrable (fun om ↦
        |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2) (P N) ∧
      ∫ om, |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ r om| ^ 2 ∂P N ≤
        M_quad := by
    filter_upwards [hMart_unif] with N hMN r hr
    exact ⟨(hMN r hr).2.2.1, (hMN r hr).2.2.2⟩
  refine ⟨hM_nu2,
    lin_mart_of_tendsto_patchedNearTimeInterp hα hT hSemi hErr hMom hInit hZ_am hμN_eq hsub hlim
      hCD Good Z' D' E' hU_ev hφ hsupp hMlin_nn hM_L2_unif hM_nu2,
    quad_mart_of_tendsto_patchedNearTimeInterp hα hT hSemi hErr hMom hInit hZ_am hμN_eq hsub hlim
      hCD hCE Good Z' D' E' hU_ev hφ hsupp hMquad_nn hQ_L2_unif hQ_nu_int⟩

end LimitWholeLineSolution

/-- `microscopicCovDensity` reduces to the error term at lattice scale $N = 0$. -/
@[simp] lemma microscopicCovDensity_zero_scale {Ω : Type*} (lam : ℝ)
    (Z : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ) (u : ℝ) (x y : ℤ) (om : Ω) :
    microscopicCovDensity lam 0 Z E u x y om = E u x y om := by
  simp [microscopicCovDensity_def]

end ProbabilityTheory.MicroscopicLimit
