module

public import PaperLib.Analysis.RotationalWaterWaves.GwSolitaryRegularity
import PaperLib.Analysis.RotationalWaterWaves.CriticalEigenpair

/-!
# Groves–Wahlén Small-Amplitude Supercritical Solitary-Wave Existence

This module assembles the near-critical dispersion eigenpair family
(`WaterWave.exists_critical_eigenpair_family`), the Banach contraction fixed point
(`WaterWave.StripBackground.exists_gwFixedPoint`), and the $C^{2,\gamma}(\overline{S})$
regularity and qualitative solitary-wave bounds (`WaterWave.GwFixedPoint`) into a complete proof in
standard Lean axioms of `WaterWave.grovesWahlen_smallAmplitude_solitary_proof`.

## Main declarations

- `WaterWave.grovesWahlen_smallAmplitude_solitary_proof`: pure-proof under standard Lean axioms of
  the Groves–Wahlén
  small-amplitude supercritical solitary-wave existence theorem on $\overline{S}$.
-/

public section

namespace WaterWave

open Filter Set
open scoped Topology

/-- Pure-proof under standard Lean axioms of Groves–Wahlén small-amplitude supercritical
solitary-wave existence: for
any $\gamma \in (0, 1)$, $\omega \in C^1([0, 1])$, admissible critical laminar speed $s_c$
($I(s_c) = 1$), and $\varepsilon > 0$, there exists $\delta_s > 0$ such that every supercritical
speed $s \in (s_c, s_c + \delta_s)$ admits a classical $C^{2,\gamma}(\overline{S})$
Dubreil–Jacotin solution $h$ within $\varepsilon$ of $H(\cdot; s)$ in $C^1(\overline{S})$
converging to $H(\cdot; s)$ at infinity and forming a symmetric monotone solitary wave of
elevation centered at $q_0 = 0$. -/
theorem grovesWahlen_smallAmplitude_solitary_proof {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {ω : ℝ → ℝ} (hω : ContDiffOn ℝ 1 ω (Icc (0 : ℝ) 1)) {s_c : ℝ}
    (hsc : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s_c)
    (hcrit : laminarDispersionIntegral (vorticityPrimitive ω) s_c = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ_s : ℝ, 0 < δ_s ∧ ∀ s ∈ Ioo s_c (s_c + δ_s),
      ∃ h : ℝ → ℝ → ℝ,
        IsDubreilJacotinHeightSolution γ ω (laminarBernoulli (vorticityPrimitive ω) s) h ∧
        (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
          |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| +
            |stripDerivQ h q p| +
            |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| < ε) ∧
        TendstoLaminarInStripAtInfty (vorticityPrimitive ω) s h ∧
        IsSymmetricMonotoneSolitaryOnStrip (vorticityPrimitive ω) s h 0 := by
  obtain ⟨δ₀, m₀, M₀, Mω, cφ, Cφ, C_lam, m₁, M₁, k₁, K₁, hδ₀, _, hm₀, hm₀M₀, hMω, hcφ, hCφ,
    hC_lam, hm₁, hM₁, hk₁, hK₁, hω_bdd, hfam⟩ :=
    exists_critical_eigenpair_family hω hsc hcrit
  let P : GwBounds :=
    { m₀ := m₀, M₀ := M₀, Mω := Mω, cφ := cφ, Cφ := Cφ, m₁ := m₁, M₁ := M₁, k₁ := k₁, K₁ := K₁
      hm₀ := hm₀, hM₀ := hm₀M₀, hMω := hMω, hcφ := hcφ, hCφ := hCφ
      hm₁ := hm₁, hM₁ := hM₁, hk₁ := hk₁, hK₁ := hK₁ }
  have hM₀ : 0 < M₀ := hm₀.trans_le hm₀M₀
  have hCφ_pos : 0 < Cφ := hcφ.trans_le hCφ
  have hK₁_pos : 0 < K₁ := hk₁.trans_le hK₁
  have hlamFp : 0 < P.lamFp := P.lamFp_pos
  have hC1 : 0 < gwC1Const P := gwC1Const_pos P
  have hElev : 0 < gwElevConst P := gwElevConst_pos P
  have hMono : 0 < gwMonoConst P := gwMonoConst_pos P
  set Lsq : ℝ := min (P.lamFp ^ 2)
    (min (((cφ ^ 4 * m₀ ^ 2) / (3 * M₀ ^ 4 * Cφ ^ 4)) / 10)
      (min (ε / gwC1Const P)
        (min ((m₁ / K₁) * cφ / gwElevConst P)
          ((m₁ / K₁) * cφ / 4 / gwMonoConst P))))
  have hLsq : 0 < Lsq := by positivity
  have hcont := continuousAt_laminarDispersionIntegral
    (continuousOn_vorticityPrimitive_Icc hω.continuousOn) hsc
  obtain ⟨δ₁, hδ₁, hI_close⟩ :=
    Metric.continuousAt_iff.mp hcont (Lsq / C_lam) (div_pos hLsq hC_lam)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun s hs ↦ ?_⟩
  have hs₀ : s ∈ Ioo s_c (s_c + δ₀) :=
    ⟨hs.1, hs.2.trans_le (add_le_add_right (min_le_left _ _) _)⟩
  have hdist : dist s s_c < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2, min_le_right δ₀ δ₁]
  have hI_lt : |laminarDispersionIntegral (vorticityPrimitive ω) s - 1| < Lsq / C_lam := by
    simpa only [Real.dist_eq, hcrit] using hI_close hdist
  obtain ⟨hs_adm, ha_bdd, lam, φ, hprinc, hφ1, hlam_C, hlam_14, hφ_c2, hφ_bdd,
    hM1_lo, hM1_hi, hK1_lo, hK1_hi⟩ := hfam s hs₀
  have hlam_lt : lam ^ 2 < Lsq := by
    have h1I : 1 - laminarDispersionIntegral (vorticityPrimitive ω) s < Lsq / C_lam := by
      linarith [(abs_lt.mp hI_lt).1]
    have hmul : C_lam * (1 - laminarDispersionIntegral (vorticityPrimitive ω) s) < Lsq := by
      simpa only [mul_div_cancel₀ _ hC_lam.ne'] using mul_lt_mul_of_pos_left h1I hC_lam
    exact hlam_C.trans_lt hmul
  let S : StripBackground :=
    { ω := ω, s := s, lam := lam, m₀ := m₀, M₀ := M₀, Mω := Mω, cφ := cφ, Cφ := Cφ
      m₁ := m₁, M₁ := M₁, k₁ := k₁, K₁ := K₁, φ := φ
      hω := hω, hs := hs_adm, hm₀ := hm₀, hMω := hMω, hcφ := hcφ, hCφ := hCφ
      hm₁ := hm₁, hM₁ := hM₁, hk₁ := hk₁, hK₁ := hK₁
      ha_bdd := ha_bdd, hω_bdd := hω_bdd, hprinc := hprinc, hφ1 := hφ1
      hφ_c2 := hφ_c2, hφ_bdd := hφ_bdd
      hM1_lo := hM1_lo, hM1_hi := hM1_hi, hK1_lo := hK1_lo, hK1_hi := hK1_hi
      hlam_sq := le_min
        (hlam_lt.le.trans (le_trans (min_le_right _ _) (min_le_left _ _))) hlam_14 }
  have hS_bounds : S.bounds = P := rfl
  have hlam_fp : S.lam ≤ S.bounds.lamFp := by
    have hsq : S.lam ^ 2 ≤ S.bounds.lamFp ^ 2 := by
      rw [hS_bounds]; exact hlam_lt.le.trans (min_le_left _ _)
    have h1 : 0 < S.lam := S.hlam_pos
    have h2 : 0 < S.bounds.lamFp := S.bounds.lamFp_pos
    nlinarith
  obtain ⟨fp⟩ := S.exists_gwFixedPoint hlam_fp
  have hε_lam : S.lam ^ 2 * gwC1Const S.bounds < ε := by
    rw [hS_bounds]
    refine (lt_div_iff₀ hC1).mp (hlam_lt.trans_le ?_)
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have helev : S.lam ^ 2 * gwElevConst S.bounds < (S.m₁ / S.K₁) * S.cφ := by
    rw [hS_bounds]
    refine (lt_div_iff₀ hElev).mp (hlam_lt.trans_le ?_)
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hmono : S.lam ^ 2 * gwMonoConst S.bounds < (S.m₁ / S.K₁) * S.cφ / 4 := by
    rw [hS_bounds]
    refine (lt_div_iff₀ hMono).mp (hlam_lt.trans_le ?_)
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  exact ⟨PaperLib.WaterWave.GwFixedPoint.h fp, fp.isDubreilJacotinHeightSolution hγ₀ hγ₁,
    fun q p hp ↦ fp.c1_close_of_lam_bound hlam_fp hε_lam q hp,
    fp.tendstoLaminarInStripAtInfty hlam_fp,
    fp.isSymmetricMonotoneSolitaryOnStrip_of_lam_bound hlam_fp helev hmono⟩

end WaterWave
