module

public import PaperLib.Probability.SpinGlassConformalKPZ.InterpBound
public import PaperLib.Probability.SpinGlassConformalKPZ.PSpinLower
public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraPSpin
public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiConvexity

import PaperLib.Probability.SpinGlassConformalKPZ.RuelleEval
import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRPApprox

/-!
# Truncated Parisi Upper Bound and Complete Mixed $p$-Spin Parisi Formula

Combines the Ruelle interpolation upper bound `canonFreeEnergyK_le_ruelleProd_add` with the
product Ruelle cascade iterated limit (`ruelleProd_two_cosh_log_ratio_iteratedLim` and
`ruelleProd_log_ratio_iteratedLim`) and dyadic/weight approximation to prove the truncated
upper bound `eventually_canonFreeEnergyK_le_parisiVariationalInf_add`, pairs it with
`eventually_parisiVariationalInf_sub_le_canonFreeEnergyK` to obtain
`tendsto_canonFreeEnergyK`, and deduces `mixed_pSpin_parisi_formula_proof`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

section TruncatedParisiUpper

private lemma sum_fin_succ_sub_castSucc :
    ∀ {k : ℕ} (f : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  | 0, f => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_succ]
    have ih := sum_fin_succ_sub_castSucc (fun j : Fin (k + 1) ↦ f j.succ)
    change (f (Fin.succ 0) - f (Fin.castSucc 0)) +
        ∑ i : Fin k, (f i.succ.succ - f i.succ.castSucc) = f (Fin.last (k + 1)) - f 0
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    have h0 : Fin.castSucc (0 : Fin (k + 1)) = 0 := rfl
    have h0s : (0 : Fin (k + 1)).succ = Fin.succ 0 := rfl
    have hsum_eq : ∑ i : Fin k, (f i.succ.succ - f i.succ.castSucc) =
        ∑ i : Fin k, (f i.succ.succ - f (Fin.castSucc i).succ) :=
      Finset.sum_congr rfl fun i _ ↦ by congr 2
    rw [hsum_eq, ih, hlast, h0, h0s]
    ring

private lemma cascadeExp_one_eq_upper :
    ∀ {k : ℕ} (m a : Fin k → ℝ), (∀ r : Fin k, 0 < m r ∧ m r ≤ 1) → ∀ x : ℝ,
      cascadeExp m a (fun _ ↦ (1 : ℝ)) x = 1
  | 0, _, _, _, _ => by simp [cascadeExp_zero]
  | _ + 1, m, a, hm, x => by
    rw [cascadeExp_succ]
    have hinner (z : ℝ) :
        (cascadeExp (fun r ↦ m r.succ) (fun r ↦ a r.succ)
          (fun _ ↦ (1 : ℝ)) (x + a 0 * z)) ^ (m 0) = 1 := by
      rw [cascadeExp_one_eq_upper _ _ (fun r ↦ hm r.succ) _, Real.one_rpow]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul, Real.one_rpow]

private lemma ruelleProd_pspinRadInc_log_ratio_iteratedLim (N : ℕ) (β : ℕ → ℝ) (K : ℕ)
    {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    IteratedLim k
      (fun B ↦ ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              Real.exp (fun _ ↦ 0) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
        ∂ruelleProdMeasure N k B)
      ((N : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) -
          pSpinCovTheta (βTrunc K β) (q i.castSucc)))) := by
  have hm_nn : ∀ r : Fin k, 0 < m r ∧ m r ≤ 1 := fun r ↦ ⟨(hm.1 r).1, (hm.1 r).2.le⟩
  have h1 := ruelleProd_log_ratio_iteratedLim N m (pspinRadInc β K q) hm
    admissibleLeaf_exp admissibleLeaf_one (fun _ ↦ 0)
  have hL1_eq : cascadeExpVec N m (pspinRadInc β K q) Real.exp (fun _ ↦ 0) =
      (cascadeExp m (pspinRadInc β K q) Real.exp 0) ^ N := by
    rw [cascadeExpVec_eq_prod N m (pspinRadInc β K q) hm_nn admissibleLeaf_exp,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hL2_eq : cascadeExpVec N m (pspinRadInc β K q) (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0) = 1 := by
    rw [cascadeExpVec_eq_prod N m (pspinRadInc β K q) hm_nn admissibleLeaf_one]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    exact cascadeExp_one_eq_upper m (pspinRadInc β K q) hm_nn 0
  have hlim_eq :
      Real.log (cascadeExpVec N m (pspinRadInc β K q) Real.exp (fun _ ↦ 0)) -
        Real.log (cascadeExpVec N m (pspinRadInc β K q) (fun _ ↦ 1) (fun _ ↦ 0)) =
      (N : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) -
          pSpinCovTheta (βTrunc K β) (q i.castSucc))) := by
    rw [hL1_eq, hL2_eq, Real.log_one, sub_zero,
      cascadeExp_pspinRadInc_exp β K hm_nn hq hq0, ← Real.exp_nat_mul, Real.log_exp]
  rwa [hlim_eq] at h1

private lemma ruelleProd_pspinDiscreteFunctional_iteratedLim {N : ℕ} (hN : 1 ≤ N)
    (β : ℕ → ℝ) (K : ℕ) (h : ℝ) {k : ℕ} {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ}
    (hm : StrictRuelleWeights m) (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    IteratedLim k
      (fun B ↦
        (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun y ↦ 2 * Real.cosh y) (fun _ ↦ h) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ h) ω.1 ω.2))
          ∂ruelleProdMeasure N k B -
        (N : ℝ)⁻¹ * ∫ ω : RuelleProdState N k B,
          (Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              Real.exp (fun _ ↦ 0) ω.1 ω.2) -
            Real.log (ruelleTreeZProd N m (pspinRadInc β K q) B
              (fun _ ↦ 1) (fun _ ↦ 0) ω.1 ω.2))
          ∂ruelleProdMeasure N k B)
      (pspinDiscreteFunctional β K h k m q) := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have h1 := iteratedLim_const_mul (N : ℝ)⁻¹
    (ruelleProd_two_cosh_log_ratio_iteratedLim N β K h hm hq hq0)
  have h2 := iteratedLim_const_mul (N : ℝ)⁻¹
    (ruelleProd_pspinRadInc_log_ratio_iteratedLim N β K hm hq hq0)
  have hsub := iteratedLim_sub h1 h2
  have hlim_eq :
      (N : ℝ)⁻¹ * ((N : ℝ) * stepOpCascade k m
        (fun p ↦ pSpinCovDeriv (βTrunc K β) (q p.succ) -
          pSpinCovDeriv (βTrunc K β) (q p.castSucc)) h) -
      (N : ℝ)⁻¹ * ((N : ℝ) * ((1 / 2 : ℝ) * ∑ i : Fin k, m i *
        (pSpinCovTheta (βTrunc K β) (q i.succ) -
          pSpinCovTheta (βTrunc K β) (q i.castSucc)))) =
      pspinDiscreteFunctional β K h k m q := by
    rw [inv_mul_cancel_left₀ hN0, inv_mul_cancel_left₀ hN0]
    rfl
  rwa [hlim_eq] at hsub

private lemma exists_strictRuelleWeights_pspinDiscreteFunctional_lt
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (K : ℕ) (h ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (m : Fin (2 ^ n) → ℝ),
      StrictRuelleWeights m ∧
        pspinDiscreteFunctional β K h (2 ^ n) m (unifGrid (2 ^ n)) <
          parisiVariationalInf (βTrunc K β) h + ε := by
  let βK := βTrunc K β
  have hβK := hβ.βTrunc K
  obtain ⟨ζ, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨parisiDiracZero, mem_univ _⟩
    (continuous_parisiFunctional hβK h).continuousOn
  have hζ_le : parisiFunctional βK h ζ ≤ parisiVariationalInf βK h := by
    rw [parisiVariationalInf_def]
    exact le_csInf ⟨_, ⟨ζ, rfl⟩⟩ (by rintro _ ⟨ν, rfl⟩; exact hmin (mem_univ ν))
  have hinit_ev :
      ∀ᶠ n : ℕ in atTop,
        |parisiDyadicInit βK ζ n h - parisiInit βK ζ h| < ε / 4 := by
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_parisiDyadicInit hβK ζ h)
      (ε / 4) (by positivity)
    exact eventually_atTop.mpr ⟨N₁, fun n hn ↦ by simpa [Real.dist_eq] using hN₁ n hn⟩
  have hsum_ev :
      ∀ᶠ n : ℕ in atTop,
        pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n < ε / 2 := by
    have ht : Tendsto (fun n : ℕ ↦ pSpinCovSecondDeriv βK 1 / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  obtain ⟨n, hn1, hn2⟩ := (hinit_ev.and hsum_ev).exists
  let k : ℕ := 2 ^ n
  let q : Fin (k + 1) → ℝ := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq_val (j : Fin (k + 1)) : q j = (j : ℝ) / (2 : ℝ) ^ n := by
    simp [q, k, unifGrid_def]
  let m0 : Fin k → ℝ := fun p ↦ parisiCDF ζ (q p.castSucc)
  have hm0_mono : Monotone m0 := fun a b hab ↦
    parisiCDF_mono ζ (hq (Fin.castSucc_le_castSucc_iff.mpr hab))
  have hm0_Icc (p : Fin k) : 0 ≤ m0 p ∧ m0 p ≤ 1 :=
    ⟨parisiCDF_nonneg ζ _, parisiCDF_le_one ζ _⟩
  let v : Fin k → ℝ := fun p ↦ pSpinCovDeriv βK (q p.succ) - pSpinCovDeriv βK (q p.castSucc)
  have hv (p : Fin k) : 0 ≤ v p :=
    sub_nonneg.mpr (pSpinCovDeriv_βTrunc_mono β K
      (by rw [hq_val]; positivity) (hq (Fin.castSucc_le_succ p)))
  have hdy_eq : pspinDiscreteFunctional β K h k m0 q ≤ parisiFunctional βK h ζ + ε / 2 := by
    have hm0_eq : m0 = fun p : Fin (2 ^ n) ↦ parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) := by
      ext p; simp [m0, hq_val]
    have hv_eq : v = fun p : Fin (2 ^ n) ↦
        pSpinCovDeriv βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv βK ((p : ℝ) / (2 : ℝ) ^ n) := by
      ext p; simp [v, hq_val]
    have hstep_eq : stepOpCascade k m0 v h = parisiDyadicInit βK ζ n h := by
      dsimp only [k]
      rw [hm0_eq, hv_eq]
      exact stepOpCascade_dyadicInit βK ζ n h
    have hsum_bd :
        |(∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv βK t * parisiCDF ζ t) -
          ∑ p : Fin k, m0 p * (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc))| <
          ε / 2 := by
      have hbd := abs_integral_parisiCDF_sub_dyadicSum_le hβK ζ n
      have hsum_eq :
          ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
            (pSpinCovTheta βK (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovTheta βK ((p : ℝ) / (2 : ℝ) ^ n)) =
          ∑ p : Fin k, m0 p *
            (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)) := by
        dsimp only [k]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [m0, hq_val]
      rw [← hsum_eq]
      exact hbd.trans_lt hn2
    rw [abs_lt] at hn1 hsum_bd
    rw [parisiFunctional_def, pspinDiscreteFunctional_def]
    rw [hstep_eq]
    linarith
  have hd1_nn : 0 ≤ pSpinCovDeriv βK 1 := by
    simpa [pSpinCovDeriv_zero_right] using pSpinCovDeriv_βTrunc_mono β K le_rfl zero_le_one
  have ht1_nn : 0 ≤ pSpinCovTheta βK 1 := by
    simpa [pSpinCovTheta_zero_right] using pSpinCovTheta_βTrunc_mono β K le_rfl zero_le_one
  let C : ℝ := pSpinCovDeriv βK 1 + pSpinCovTheta βK 1 + 1
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  let δ : ℝ := min (1 / 4) ((ε / 4) / C)
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by positivity) hC_pos)
  have hδ1 : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let mδ : Fin k → ℝ := perturbWeights m0 δ
  have hmδ : StrictRuelleWeights mδ :=
    strictRuelleWeights_perturbWeights hm0_Icc hm0_mono hδ0 hδ1
  have hmδ_mono : Monotone mδ := hmδ.2.monotone
  have hmδ_Icc (p : Fin k) : 0 ≤ mδ p ∧ mδ p ≤ 1 := ⟨(hmδ.1 p).1.le, (hmδ.1 p).2.le⟩
  have hdiff_m (p : Fin k) : |mδ p - m0 p| ≤ 2 * δ := by
    have hsub_pos : 1 ≤ k - (p : ℕ) := by have := p.isLt; omega
    have hpow_nn : 0 ≤ (δ / 2) ^ (k - (p : ℕ)) := pow_nonneg (by positivity) _
    have hpow_le : (δ / 2) ^ (k - (p : ℕ)) ≤ δ / 2 := by
      have h1 : k - (p : ℕ) = (k - (p : ℕ) - 1) + 1 := by omega
      rw [h1, pow_succ']
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))
    have heq : mδ p - m0 p = (δ / 2) ^ (k - (p : ℕ)) - δ * m0 p := by
      dsimp only [mδ]; rw [perturbWeights_def]; ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hpow_nn, abs_mul, abs_of_pos hδ0, abs_of_nonneg (hm0_Icc p).1]
    nlinarith [(hm0_Icc p).2]
  have hcas_diff :
      |stepOpCascade k mδ v h - stepOpCascade k m0 v h| ≤ δ * pSpinCovDeriv βK 1 := by
    have hbd := abs_stepOpCascade_m_sub_le k v hmδ_mono (fun p ↦ (hmδ_Icc p).1)
      (fun p ↦ (hmδ_Icc p).2) hm0_mono (fun p ↦ (hm0_Icc p).1) (fun p ↦ (hm0_Icc p).2) hv h
    have h1 : ∑ p : Fin k, (v p / 2) * |mδ p - m0 p| ≤ ∑ p : Fin k, (v p / 2) * (2 * δ) :=
      Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hdiff_m p) (by linarith [hv p])
    have h2 : ∑ p : Fin k, (v p / 2) * (2 * δ) = δ * ∑ p : Fin k, v p := by
      have hterm (p : Fin k) : (v p / 2) * (2 * δ) = δ * v p := by ring
      simp_rw [hterm, ← Finset.mul_sum]
    have h3 : ∑ p : Fin k, v p = pSpinCovDeriv βK 1 := by
      dsimp only [v, q]
      rw [sum_fin_succ_sub_castSucc (fun j ↦ pSpinCovDeriv βK (unifGrid k j)),
        unifGrid_last Nat.one_le_two_pow, unifGrid_zero, pSpinCovDeriv_zero_right, sub_zero]
    exact hbd.trans (h1.trans_eq (by rw [h2, h3]))
  have hth_diff :
      |(1 / 2 : ℝ) * ∑ p : Fin k, mδ p * (pSpinCovTheta βK (q p.succ) -
          pSpinCovTheta βK (q p.castSucc)) -
        (1 / 2 : ℝ) * ∑ p : Fin k, m0 p * (pSpinCovTheta βK (q p.succ) -
          pSpinCovTheta βK (q p.castSucc))| ≤ δ * pSpinCovTheta βK 1 := by
    have hfact :
        (1 / 2 : ℝ) * ∑ p : Fin k, mδ p * (pSpinCovTheta βK (q p.succ) -
            pSpinCovTheta βK (q p.castSucc)) -
          (1 / 2 : ℝ) * ∑ p : Fin k, m0 p * (pSpinCovTheta βK (q p.succ) -
            pSpinCovTheta βK (q p.castSucc)) =
        (1 / 2 : ℝ) * ∑ p : Fin k, (mδ p - m0 p) *
          (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hfact, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hsum1 :
        |∑ p : Fin k, (mδ p - m0 p) *
            (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc))| ≤
          ∑ p : Fin k, (2 * δ) *
            (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      have hnn : 0 ≤ pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc) :=
        sub_nonneg.mpr (pSpinCovTheta_βTrunc_mono β K
          (by rw [hq_val]; positivity) (hq (Fin.castSucc_le_succ p)))
      rw [abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hdiff_m p) hnn
    have hsum2 :
        ∑ p : Fin k, (2 * δ) *
            (pSpinCovTheta βK (q p.succ) - pSpinCovTheta βK (q p.castSucc)) =
          (2 * δ) * pSpinCovTheta βK 1 := by
      dsimp only [q]
      rw [← Finset.mul_sum,
        sum_fin_succ_sub_castSucc (fun j ↦ pSpinCovTheta βK (unifGrid k j)),
        unifGrid_last Nat.one_le_two_pow, unifGrid_zero, pSpinCovTheta_zero_right, sub_zero]
    linarith [mul_le_mul_of_nonneg_left (hsum1.trans_eq hsum2)
      (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hC_lt : δ * (pSpinCovDeriv βK 1 + pSpinCovTheta βK 1) < ε / 2 := by
    have hδ_le : δ ≤ (ε / 4) / C := min_le_right _ _
    have h1 : δ * C ≤ ε / 4 := (le_div_iff₀ hC_pos).mp hδ_le
    have h2 : δ * (pSpinCovDeriv βK 1 + pSpinCovTheta βK 1) < δ * C := by
      dsimp only [C]; nlinarith
    linarith
  refine ⟨n, mδ, hmδ, ?_⟩
  rw [abs_le] at hcas_diff hth_diff
  simp only [pspinDiscreteFunctional_def] at hdy_eq ⊢
  linarith

/-- Truncated mixed $p$-spin asymptotic Parisi upper bound. -/
theorem eventually_canonFreeEnergyK_le_parisiVariationalInf_add
    {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (K : ℕ) (h ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      canonFreeEnergyK N K β h ≤ parisiVariationalInf (βTrunc K β) h + ε := by
  obtain ⟨n, m, hm, hm_lt⟩ :=
    exists_strictRuelleWeights_pspinDiscreteFunctional_lt hβ K h (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀_pos, hcanon_bd⟩ :=
    canonFreeEnergyK_le_ruelleProd_add K β h (by positivity : 0 < ε / 4)
  refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := hN₀_pos.trans hN
  let k : ℕ := 2 ^ n
  let q : Fin (k + 1) → ℝ := unifGrid k
  have hiter := ruelleProd_pspinDiscreteFunctional_iteratedLim hN1 β K h hm
    (monotone_unifGrid k) (by rw [unifGrid_zero])
  obtain ⟨B, hB, hB_lt⟩ := exists_of_iteratedLim_fin_ge (ι := Unit) 1 le_rfl
    (fun _ ↦ hiter) (by positivity : 0 < ε / 4)
  have hB_bd := hB_lt ()
  rw [abs_lt] at hB_bd
  have hbd := hcanon_bd N hN m hB q (monotone_unifGrid k) (unifGrid_zero k)
    (unifGrid_last Nat.one_le_two_pow)
  linarith

/-- Convergence of truncated canonical finite-volume free energies `canonFreeEnergyK` to
`parisiVariationalInf (βTrunc K β) h`. -/
theorem tendsto_canonFreeEnergyK {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (K : ℕ) (h : ℝ) :
    Tendsto (fun N : ℕ ↦ canonFreeEnergyK N K β h) atTop
      (𝓝 (parisiVariationalInf (βTrunc K β) h)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow := eventually_parisiVariationalInf_sub_le_canonFreeEnergyK hβ K h (ε / 2)
    (half_pos hε)
  have hup := eventually_canonFreeEnergyK_le_parisiVariationalInf_add hβ K h (ε / 2)
    (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlow.and hup)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hN₀ N hN
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TruncatedParisiUpper

section MixedPSpinParisiFormula

/-- Complete proof (under standard Lean axioms) of the Guerra–Talagrand–Panchenko Parisi variational
  formula and
Auffinger–Chen strict convexity for mixed $p$-spin glasses. -/
theorem mixed_pSpin_parisi_formula_proof.{u} {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) :
    (ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (g : PSpinCouplingIndex N → Ω → ℝ), IsStandardGaussianDisorder P g →
        ∀ ζ : ParisiMeasure, pSpinFreeEnergy P β g h ≤ parisiFunctional β h ζ) ∧
    (Continuous (parisiFunctional β h) ∧
      (0 < pSpinCovSeries β 1 → IsStrictlyConvexParisiFunctional (parisiFunctional β h))) ∧
    (∀ (Ω : ℕ → Type u) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      (g : ∀ N, PSpinCouplingIndex N → Ω N → ℝ),
      (∀ N, 1 ≤ N → IsStandardGaussianDisorder (P N) (g N)) →
      Tendsto (fun N : ℕ ↦ pSpinFreeEnergy (P N) β (g N) h)
        atTop (𝓝 (parisiVariationalInf β h))) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (g : ∀ N, PSpinCouplingIndex N → Ω → ℝ),
      (∀ N, 1 ≤ N → IsStandardGaussianDisorder P (g N)) →
      (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ pSpinRandomFreeEnergy β (g N) h ω)
        atTop (𝓝 (parisiVariationalInf β h))) ∧
      Tendsto
        (fun N : ℕ ↦
          ∫ ω, |pSpinRandomFreeEnergy β (g N) h ω - parisiVariationalInf β h| ∂P)
        atTop (𝓝 0) :=
  ⟨fun hconv _ hN _ _ P g hg ζ ↦
      pSpinFreeEnergy_le_parisiFunctional_of_convexOn hβ h hconv hN P g hg ζ,
   ⟨continuous_parisiFunctional hβ h, fun hpos ↦ strictlyConvex_parisiFunctional hβ hpos h⟩,
   fun Ω _ P g hg ↦
     tendsto_pSpinFreeEnergy_of_canon hβ h (fun K ↦ tendsto_canonFreeEnergyK hβ K h) Ω P g hg,
   fun _ _ P g hg ↦
     ae_tendsto_and_l1_of_canon hβ h (fun K ↦ tendsto_canonFreeEnergyK hβ K h) P g hg⟩

end MixedPSpinParisiFormula

end ProbabilityTheory
