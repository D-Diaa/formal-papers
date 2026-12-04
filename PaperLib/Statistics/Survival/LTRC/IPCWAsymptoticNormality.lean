module

public import PaperLib.Statistics.Survival.LTRC.IPCWVariance

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.Pi

/-!
# Asymptotic Linearity and Central Limit Theorem for IPCW LTRC $U$-Statistics

Asymptotic linearity, Gaussian central limit theorem, Carathéodory joint measurability, and
Kaplan–Meier × Lynden–Bell product-weight central limit theorems for marked and unmarked Inverse
Probability of Censoring and Truncation Weighted (IPCW) $U$-statistics under left truncation and
right censoring:

- `ProbabilityTheory.ltrc_marked_ipcw_ustat_asymptotic_normal`: asymptotic linearity and Gaussian
  central limit theorem $\sqrt{n}(\widehat U_n - \theta) \xrightarrow{d}
  \mathcal{N}(0, (r + 1)^2 \sigma_c^2)$ for marked IPCW LTRC $U$-statistics with variance factor
  $\sigma_c^2 = \sigma_1^2 + \sigma_2^2 + 2\sigma_{12}$.
- `ProbabilityTheory.ltrc_ipcw_ustat_asymptotic_normal`: unmarked specialization for real kernels.
- `ProbabilityTheory.measurable_of_continuous_snd_measurable_fst` and
  `ProbabilityTheory.measurable_ltrcProductWeightInfluence_uncurry`: Carathéodory joint
  measurability on $\Omega \times \mathbb{R}$ and joint measurability of the product-weight
  influence function.
- `ProbabilityTheory.ltrc_marked_ipcw_productWeight_clt` and
  `ProbabilityTheory.ltrc_ipcw_productWeight_clt`: plug-in Kaplan–Meier × Lynden–Bell product
  weight central limit theorems under standard LTRC regularity conditions.
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Asymptotic Linearity and Joint Central Limit Theorem -/

section AsymptoticNormality

private lemma orderedUStatistic_comp_perm {Ω : Type*} {d n : ℕ}
    (e : Equiv.Perm (Fin d)) (g : (Fin d → Ω) → ℝ) (z : Fin n → Ω) :
    orderedUStatistic (fun y : Fin d → Ω ↦ g (y ∘ e)) z = orderedUStatistic g z := by
  by_cases hne : Nonempty (Fin d ↪ Fin n)
  · rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul]
    congr 1
    let φ : (Fin d ↪ Fin n) ≃ (Fin d ↪ Fin n) :=
      { toFun := fun f ↦ e.toEmbedding.trans f
        invFun := fun f ↦ e.symm.toEmbedding.trans f
        left_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by simp
        right_inv := fun f ↦ DFunLike.ext _ _ fun i ↦ by simp }
    exact Fintype.sum_equiv φ (fun f ↦ g ((z ∘ f) ∘ e)) (fun f ↦ g (z ∘ f)) fun _ ↦ rfl
  · have : IsEmpty (Fin d ↪ Fin n) := not_nonempty_iff.mp hne
    rw [orderedUStatistic_of_isEmpty, orderedUStatistic_of_isEmpty]

private lemma orderedUStatistic_const_mul {Ω : Type*} {d n : ℕ}
    (c : ℝ) (g : (Fin d → Ω) → ℝ) (z : Fin n → Ω) :
    orderedUStatistic (fun y : Fin d → Ω ↦ c * g y) z = c * orderedUStatistic g z := by
  rw [orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul, smul_eq_mul, ← Finset.mul_sum]
  ring

private lemma orderedUStatistic_sub {Ω : Type*} {d n : ℕ}
    (g₁ g₂ : (Fin d → Ω) → ℝ) (z : Fin n → Ω) :
    orderedUStatistic (fun y : Fin d → Ω ↦ g₁ y - g₂ y) z =
      orderedUStatistic g₁ z - orderedUStatistic g₂ z := by
  rw [orderedUStatistic_def, orderedUStatistic_def, orderedUStatistic_def, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Finset.sum_sub_distrib, mul_sub]

private lemma orderedUStatistic_finset_sum {Ω ι : Type*} {d n : ℕ}
    (s : Finset ι) (g : ι → (Fin d → Ω) → ℝ) (z : Fin n → Ω) :
    orderedUStatistic (fun y : Fin d → Ω ↦ ∑ k ∈ s, g k y) z =
      ∑ k ∈ s, orderedUStatistic (g k) z := by
  rw [orderedUStatistic_def, smul_eq_mul, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [orderedUStatistic_def, smul_eq_mul]

private lemma orderedUStatistic_const_of_le {Ω : Type*} {d n : ℕ} (hdn : d ≤ n)
    (c : ℝ) (z : Fin n → Ω) :
    orderedUStatistic (fun _ : Fin d → Ω ↦ c) z = c := by
  have hne : Nonempty (Fin d ↪ Fin n) := ⟨⟨Fin.castLE hdn, Fin.castLE_injective hdn⟩⟩
  rw [orderedUStatistic_def, smul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

/-- Asymptotic linearity and Gaussian central limit theorem for marked IPCW LTRC $U$-statistics
with variance factor `σ_c^2 = E[(g₁ + ψ_W)^2] = σ₁^2 + σ₂^2 + 2 σ₁₂`. -/
theorem ltrc_marked_ipcw_ustat_asymptotic_normal {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_meas : ∀ n : ℕ, Measurable (Function.uncurry (What n)))
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_mean : ∀ x ∈ Set.Icc a τ, ∫ ω, η ω x ∂P = 0)
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hWhat_rem : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (What n z x - ltrcWeightFun L C P x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ))
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ × β, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))
    let ψ : Ω → ℝ := ltrcMarkedIPCWInfluence L T δ M P W η h
    let σ_sq : ℝ := ltrcMarkedIPCWAsympVar L T δ M P W η h
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|})
      atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  intro T δ W K θ ψ σ_sq
  have hneΩ : Nonempty Ω := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have huniv : P Set.univ = 0 := by
      simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    exact one_ne_zero (measure_univ (μ := P) ▸ huniv)
  obtain ⟨ω₀⟩ := hneΩ
  have hMh_nn : 0 ≤ Mh :=
    (abs_nonneg (h (fun _ ↦ (T ω₀, M ω₀)))).trans (hh_bd (fun _ ↦ (T ω₀, M ω₀)))
  have hC_meas : Measurable C := measurable_fst.comp hCL
  have hL_meas : Measurable L := measurable_snd.comp hCL
  have hT_meas : Measurable T := hX.min hC_meas
  have hδ_meas : Measurable δ := measurable_to_bool
    (by rw [show δ ⁻¹' {true} = {ω | X ω < C ω} from by ext ω; simp [δ]]
        exact measurableSet_lt hX hC_meas)
  have hW_meas : Measurable W := ltrcWeightFun_measurable hL_meas hC_meas
  let πP : Measure (Fin (r + 1) → Ω) := Measure.pi fun _ : Fin (r + 1) ↦ P
  let πXM : Measure (Fin (r + 1) → ℝ × β) :=
    Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))
  have hh_mem2 : MemLp h 2 πXM :=
    MemLp.of_bound hh_meas.aestronglyMeasurable Mh (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; exact hh_bd u)
  obtain ⟨hK_int, hK_mean⟩ := integrable_and_integral_ltrcMarkedIPCWKernel_pi
    hX hM hCL hIndep hw_pos hh_meas (hh_mem2.integrable one_le_two)
  have hK_sym : IsSymmetricKernel K := isSymmetricKernel_ltrcMarkedIPCWKernel L T δ M W hh_sym
  have hK_meas : Measurable K := by
    refine (hh_meas.comp (measurable_pi_iff.mpr fun i ↦
      (hT_meas.comp (measurable_pi_apply i)).prodMk (hM.comp (measurable_pi_apply i)))).mul ?_
    refine Finset.measurable_prod Finset.univ fun i _ ↦ Measurable.ite
      (((hδ_meas.comp (measurable_pi_apply i)) (measurableSet_singleton true)).inter
        (measurableSet_lt (hL_meas.comp (measurable_pi_apply i))
          (hT_meas.comp (measurable_pi_apply i))))
      (hW_meas.inv.comp (hT_meas.comp (measurable_pi_apply i))) measurable_const
  have hK_bd : ∀ y : Fin (r + 1) → Ω, |K y| ≤ Mh * (cW⁻¹) ^ (r + 1) := fun y ↦ by
    by_cases hmem : ∀ i : Fin (r + 1), T (y i) ∈ Set.Icc a τ
    · have hK_le : |K y| ≤
          ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) y * (cW⁻¹) ^ (r + 1) := by
        dsimp only [K]
        simp_rw [ltrcMarkedIPCWKernel_def, inv_one]
        by_cases hall : ∀ i : Fin (r + 1), δ (y i) = true ∧ L (y i) < T (y i)
        · have hp1 : (∏ i : Fin (r + 1),
              if δ (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
          rw [hp1, mul_one, abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hle : (∏ i : Fin (r + 1),
              |if δ (y i) = true ∧ L (y i) < T (y i) then (W (T (y i)))⁻¹ else 0|) ≤
              ∏ _ : Fin (r + 1), cW⁻¹ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
            rw [ite_eq_left (hall i)]
            have hWpos : 0 < W (T (y i)) := hcW.trans_le (hw_lb _ (hmem i))
            rw [abs_of_nonneg (inv_nonneg.mpr hWpos.le)]
            exact inv_anti₀ hcW (hw_lb _ (hmem i))
          simpa using hle
        · push Not at hall
          obtain ⟨i₀, hi₀⟩ := hall
          have hnot : ¬ (δ (y i₀) = true ∧ L (y i₀) < T (y i₀)) :=
            fun h ↦ absurd h.2 (hi₀ h.1).not_gt
          have hz1 : (∏ i : Fin (r + 1),
              if δ (y i) = true ∧ L (y i) < T (y i) then (W (T (y i)))⁻¹ else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
          have hz2 : (∏ i : Fin (r + 1),
              if δ (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hnot)
          simp [hz1, hz2]
      have h1_le : ltrcMarkedIPCWKernel L T δ M (fun _ ↦ 1) (fun u ↦ |h u|) y ≤ Mh := by
        rw [ltrcMarkedIPCWKernel_def]
        have hp_le : (∏ i : Fin (r + 1),
            if δ (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ)⁻¹ else 0) ≤ 1 := by
          refine (Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num)
            (fun i _ ↦ ?_)).trans_eq Finset.prod_const_one
          split_ifs <;> norm_num
        calc |h (fun i ↦ (T (y i), M (y i)))| *
              (∏ i : Fin (r + 1), if δ (y i) = true ∧ L (y i) < T (y i) then (1 : ℝ)⁻¹ else 0)
            ≤ Mh * 1 := mul_le_mul (hh_bd _) hp_le (Finset.prod_nonneg fun _ _ ↦ by
                split_ifs <;> norm_num) hMh_nn
          _ = Mh := mul_one Mh
      exact hK_le.trans (mul_le_mul_of_nonneg_right h1_le (by positivity))
    · push Not at hmem
      have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ hmem
      have hKy : K y = 0 := by simp [K, hz]
      rw [hKy, abs_zero]
      positivity
  have hK_mem2 : MemLp K 2 πP :=
    MemLp.of_bound hK_meas.aestronglyMeasurable (Mh * (cW⁻¹) ^ (r + 1))
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hK_bd y)
  let Ψ : Ω → (Fin (r + 1) → Ω) → ℝ :=
    fun ω y ↦ -K y * (η ω (T (y 0)) / W (T (y 0)))
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (hK_meas.neg.comp measurable_snd).mul
      ((hη_meas.comp (measurable_fst.prodMk
        (hT_meas.comp ((measurable_pi_apply 0).comp measurable_snd)))).div
        (hW_meas.comp (hT_meas.comp ((measurable_pi_apply 0).comp measurable_snd))))
  let CΨ : ℝ := Mh * max Mη 0 * (cW⁻¹) ^ (r + 2)
  have hCΨ_nn : 0 ≤ CΨ := by positivity
  have hΨ_bd : ∀ ω y, |Ψ ω y| ≤ CΨ := fun ω y ↦ by
    by_cases hmem : T (y 0) ∈ Set.Icc a τ
    · have hWpos : 0 < W (T (y 0)) := hcW.trans_le (hw_lb _ hmem)
      have hWinv : |(W (T (y 0)))⁻¹| ≤ cW⁻¹ := by
        rw [abs_of_nonneg (inv_nonneg.mpr hWpos.le)]
        exact inv_anti₀ hcW (hw_lb _ hmem)
      have hη_le : |η ω (T (y 0))| ≤ max Mη 0 :=
        (hη_bd ω (T (y 0)) hmem).trans (le_max_left _ _)
      dsimp only [Ψ]
      rw [div_eq_mul_inv, abs_mul, abs_neg, abs_mul]
      calc |K y| * (|η ω (T (y 0))| * |(W (T (y 0)))⁻¹|)
          ≤ (Mh * (cW⁻¹) ^ (r + 1)) * (max Mη 0 * cW⁻¹) :=
            mul_le_mul (hK_bd y) (mul_le_mul hη_le hWinv (abs_nonneg _) (le_max_right _ _))
              (by positivity) (by positivity)
        _ = CΨ := by dsimp only [CΨ]; rw [pow_succ]; ring
    · have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ ⟨0, hmem⟩
      have hKy : K y = 0 := by simp [K, hz]
      simp [Ψ, hKy, hCΨ_nn]
  have hψ_eq : ∀ ω, ψ ω = ∫ y, Ψ ω y ∂πP := fun ω ↦ by
    dsimp only [ψ, Ψ]
    rw [ltrcMarkedIPCWInfluence_def, ← integral_neg]
    congr 1; funext y; ring
  have hψ_meas : Measurable ψ := by
    rw [show ψ = fun ω ↦ ∫ y, Function.uncurry Ψ (ω, y) ∂πP from funext hψ_eq]
    exact (hΨ_meas.stronglyMeasurable.integral_prod_right' (ν := πP)).measurable
  have hψ_bd : ∀ ω, |ψ ω| ≤ CΨ := fun ω ↦ by
    rw [hψ_eq ω]
    have hint : Integrable (Ψ ω) πP :=
      Integrable.of_bound
        (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        CΨ (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd ω y)
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono hint.norm (integrable_const CΨ) fun y ↦ by
        rw [Real.norm_eq_abs]; exact hΨ_bd ω y).trans_eq <| by
          rw [integral_const, probReal_univ, one_smul]
  have hΨ_mean1 : ∀ y : Fin (r + 1) → Ω, ∫ ω, Ψ ω y ∂P = 0 := fun y ↦ by
    by_cases hmem : T (y 0) ∈ Set.Icc a τ
    · have hpull : (fun ω ↦ Ψ ω y) = fun ω ↦ (-K y / W (T (y 0))) * η ω (T (y 0)) :=
        funext fun ω ↦ by dsimp only [Ψ]; ring
      rw [hpull, integral_const_mul, hη_mean (T (y 0)) hmem, mul_zero]
    · have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ ⟨0, hmem⟩
      have hKy : K y = 0 := by simp [K, hz]
      simp [Ψ, hKy]
  have hψ_mean : ∫ ω, ψ ω ∂P = 0 := by
    have hprod_int : Integrable (Function.uncurry Ψ) (P.prod πP) :=
      Integrable.of_bound hΨ_meas.aestronglyMeasurable CΨ
        (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd p.1 p.2)
    rw [show ψ = fun ω ↦ ∫ y, Function.uncurry Ψ (ω, y) ∂πP from funext hψ_eq]
    calc ∫ ω, (∫ y, Function.uncurry Ψ (ω, y) ∂πP) ∂P
        = ∫ p, Function.uncurry Ψ p ∂(P.prod πP) := (integral_prod _ hprod_int).symm
      _ = ∫ y, (∫ ω, Function.uncurry Ψ (ω, y) ∂P) ∂πP := integral_prod_symm _ hprod_int
      _ = 0 := integral_eq_zero_of_ae (.of_forall fun y ↦ hΨ_mean1 y)
  let Φ : Ω → (Fin (r + 1) → Ω) → ℝ := fun ω y ↦ Ψ ω y - ψ ω
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    hΨ_meas.sub (hψ_meas.comp measurable_fst)
  have hΦ_bd : ∀ ω y, |Φ ω y| ≤ 2 * CΨ := fun ω y ↦
    (abs_sub _ _).trans (add_le_add (hΨ_bd ω y) (hψ_bd ω) |>.trans_eq (by ring))
  have hΦ_mean1 : ∀ y : Fin (r + 1) → Ω, ∫ ω, Φ ω y ∂P = 0 := fun y ↦ by
    have hint : Integrable (fun ω ↦ Ψ ω y) P :=
      Integrable.of_bound
        (hΨ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        CΨ (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd ω y)
    have hint_ψ : Integrable ψ P :=
      Integrable.of_bound hψ_meas.aestronglyMeasurable CΨ
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hψ_bd ω)
    dsimp only [Φ]
    rw [integral_sub hint hint_ψ, hΨ_mean1 y, hψ_mean, sub_self]
  have hΦ_mean2 : ∀ ω : Ω, ∫ y : Fin (r + 1) → Ω, Φ ω y ∂πP = 0 := fun ω ↦ by
    have hint : Integrable (Ψ ω) πP :=
      Integrable.of_bound
        (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        CΨ (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hΨ_bd ω y)
    dsimp only [Φ]
    rw [integral_sub hint (integrable_const (ψ ω)), integral_const, probReal_univ, one_smul,
      hψ_eq ω, sub_self]
  have hlin_split : ∀ {n : ℕ}, r + 1 ≤ n → ∀ z : Fin n → Ω,
      √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
        (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k))) =
      √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
        ∑ j : Fin (r + 1), orderedUStatistic
          (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z) +
      (r + 1 : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)) +
      √(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z) := by
    intro n hrn z
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hsqrt_inv : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      have hspos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      field_simp [hn_pos.ne', hspos.ne']
      rw [Real.sq_sqrt hn_pos.le]
    have hsum_j :
        (∑ j : Fin (r + 1), orderedUStatistic
          (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z) =
        -((r + 1 : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Ψ (z k)) z)) := by
      have hj_eq : ∀ j : Fin (r + 1),
          orderedUStatistic
            (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z =
          -(n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Ψ (z k)) z := fun j ↦ by
        have hperm :
            orderedUStatistic
              (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z =
            orderedUStatistic
              (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y 0))) /
                W (T (y 0)))) z := by
          have hfn :
              (fun y : Fin (r + 1) → Ω ↦
                K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) =
              fun y ↦ K (y ∘ Equiv.swap 0 j) *
                (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T ((y ∘ Equiv.swap 0 j) 0))) /
                  W (T ((y ∘ Equiv.swap 0 j) 0))) := by
            funext y
            rw [hK_sym (Equiv.swap 0 j) y]
            simp
          rw [hfn]
          exact orderedUStatistic_comp_perm (Equiv.swap 0 j)
            (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y 0))) / W (T (y 0)))) z
        rw [hperm]
        have hsum_k :
            (fun y : Fin (r + 1) → Ω ↦
              K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y 0))) / W (T (y 0)))) =
            fun y ↦ -(n : ℝ)⁻¹ * ∑ k : Fin n, Ψ (z k) y := by
          funext y
          calc K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y 0))) / W (T (y 0)))
              = ∑ k : Fin n, K y * (((n : ℝ)⁻¹ * η (z k) (T (y 0))) / W (T (y 0))) := by
                simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
            _ = ∑ k : Fin n, -(n : ℝ)⁻¹ * Ψ (z k) y :=
                Finset.sum_congr rfl fun k _ ↦ by dsimp only [Ψ]; ring
            _ = -(n : ℝ)⁻¹ * ∑ k : Fin n, Ψ (z k) y := (Finset.mul_sum _ _ _).symm
        rw [hsum_k, orderedUStatistic_const_mul, orderedUStatistic_finset_sum]
      simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have hΦ_sum :
        ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z) =
        ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Ψ (z k)) z) -
          (n : ℝ)⁻¹ * ∑ k : Fin n, ψ (z k) := by
      have hterm : ∀ k : Fin n, orderedUStatistic (Φ (z k)) z =
          orderedUStatistic (Ψ (z k)) z - ψ (z k) := fun k ↦ by
        dsimp only [Φ]
        rw [orderedUStatistic_sub, orderedUStatistic_const_of_le hrn]
      simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
    have hψ_scaled :
        (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k))) =
        √(n : ℝ) * uStatHajekProj P K z +
          (r + 1 : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, ψ (z k))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [mul_add, sqrt_mul_uStatHajekProj]
      congr 1
      conv_lhs => rw [← Finset.mul_sum]
      rw [← mul_assoc (√(n : ℝ)) (n : ℝ)⁻¹, hsqrt_inv]
      change (√(n : ℝ))⁻¹ * ((r + 1 : ℝ) * ∑ k : Fin n, ψ (z k)) =
        (r + 1 : ℝ) * ((√(n : ℝ))⁻¹ * ∑ k : Fin n, ψ (z k))
      ring
    have hθ_eq : θ = uStatMean P K := by
      rw [uStatMean_def]; exact hK_mean.symm
    rw [hsum_j, hΦ_sum, hψ_scaled, hθ_eq]
    ring
  have hlin_tendsto : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
        (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|})
      atTop (𝓝 0) := by
    intro ε hε
    have hrem1 : ∀ ε' > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε' ≤ √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
          orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
            (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
              W (T (y j)))) z|})
        atTop (𝓝 0) := by
      intro ε' hε'
      rw [Metric.tendsto_atTop]
      intro δ₀ hδ₀
      obtain ⟨M₁, hM₁, N₁, hN₁⟩ := hWhat_rate (δ₀ / 3) (by positivity)
      obtain ⟨M₂, hM₂, N₂, hN₂⟩ := hWhat_rem (δ₀ / 3) (by positivity)
      let C_lin : ℝ :=
        (Mh + 1) * ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) *
          (2 * cW⁻¹ ^ 2 * (M₁ + M₂) * M₁ + 2 * cW⁻¹ * M₂) +
        (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + cW⁻¹) ^ r * (2 * cW⁻¹ ^ 2 * M₁) ^ 2)
      have hClin_pos : 0 < C_lin := by positivity
      have hlim1 : Tendsto (fun n : ℕ ↦ M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))) atTop (𝓝 0) :=
        mul_zero M₁ ▸ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 24)).comp
          tendsto_natCast_atTop_atTop).const_mul M₁
      have hlim2 : Tendsto (fun n : ℕ ↦ C_lin * (n : ℝ) ^ (-(1 / 12 : ℝ))) atTop (𝓝 0) :=
        mul_zero C_lin ▸ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
          tendsto_natCast_atTop_atTop).const_mul C_lin
      obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim1) (cW / 2) (half_pos hcW)
      obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp hlim2) (ε' / 2) (half_pos hε')
      refine ⟨max (max (r + 1) 1) (max (max N₁ N₂) (max N₃ N₄)), fun n hn ↦ ?_⟩
      have hrn : r + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hn)
      have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) hn)
      have hnN₃ : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) hn)
      have hnN₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) hn)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      let ε_W : ℝ := M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))
      let ε_rem : ℝ := M₂ * (n : ℝ) ^ (-(7 / 12 : ℝ))
      let ε_eta : ℝ := (M₁ + M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ))
      have hεW_half : ε_W ≤ cW / 2 := by
        have hdist := hN₃ n hnN₃
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist.le
      have hClin_le : C_lin * (n : ℝ) ^ (-(1 / 12 : ℝ)) ≤ ε' / 2 := by
        have hdist := hN₄ n hnN₄
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
        exact hdist.le
      let B₁ : Set (Fin n → Ω) :=
        {z | ¬ ∀ x ∈ Set.Icc a τ, |What n z x - W x| ≤ ε_W}
      let B₂ : Set (Fin n → Ω) :=
        {z | ¬ ∀ x ∈ Set.Icc a τ,
          |(What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x| ≤ ε_rem}
      let δ' : Ω → Bool := fun ω ↦ δ ω && decide (T ω ∈ Set.Icc a τ)
      have hsupp' : ∀ ω, δ' ω = true → L ω < T ω → T ω ∈ Set.Icc a τ := fun _ hδω _ ↦
        of_decide_eq_true (Bool.and_elim_right hδω)
      have hK_eq' : K = ltrcMarkedIPCWKernel L T δ' M W h :=
        funext fun y ↦ ltrcMarkedIPCWKernel_eq_restrict_support L T δ M W (Set.Icc a τ) hh_supp y
      have hU_eq' : ∀ z : Fin n → Ω,
          ltrcMarkedIPCWUStatistic L T δ M (What n) h z =
            ltrcMarkedIPCWUStatistic L T δ' M (What n) h z := fun z ↦ by
        simp only [ltrcMarkedIPCWUStatistic_def]
        congr 1
        exact funext fun y ↦
          ltrcMarkedIPCWKernel_eq_restrict_support L T δ M (What n z) (Set.Icc a τ) hh_supp y
      have hsub :
          {z : Fin n → Ω | ε' ≤ √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
            orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
              (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
                W (T (y j)))) z|} ⊆ B₁ ∪ B₂ := by
        intro z hz
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have hok1 : ∀ x ∈ Set.Icc a τ, |What n z x - W x| ≤ ε_W := by
          by_contra hb; exact hnot.1 hb
        have hok2 : ∀ x ∈ Set.Icc a τ,
            |(What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x| ≤ ε_rem := by
          by_contra hb; exact hnot.2 hb
        have hpow_le : (n : ℝ) ^ (-(7 / 12 : ℝ)) ≤ (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        have heta_bd : ∀ x ∈ Set.Icc a τ,
            |(n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x| ≤ ε_eta := fun x hx ↦ by
          have htri : |(n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x| ≤
              |What n z x - W x| +
                |(What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x| := by
            simpa only [sub_sub_cancel] using abs_sub (What n z x - W x)
              ((What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
          calc |(n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x|
              ≤ ε_W + ε_rem := htri.trans (add_le_add (hok1 x hx) (hok2 x hx))
            _ = M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ)) + M₂ * (n : ℝ) ^ (-(7 / 12 : ℝ)) := rfl
            _ ≤ M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ)) + M₂ * (n : ℝ) ^ (-(7 / 24 : ℝ)) :=
                add_le_add_right (mul_le_mul_of_nonneg_left hpow_le hM₂.le) _
            _ = ε_eta := by dsimp only [ε_eta]; ring
        have heta_bd' : ∀ x ∈ Set.Icc a τ,
            |(What n z x - W x) - ((What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)| ≤
              ε_eta := fun x hx ↦ by
          simpa only [sub_sub_cancel] using heta_bd x hx
        have hdet := abs_ltrcMarkedIPCWUStatistic_sub_linear_le hrn (M := M)
          (avgEta := fun x ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x) hcW
          (by positivity) hεW_half (by positivity) (by positivity) hsupp' hw_lb h z
          hok1 (fun x _ ↦ by ring) heta_bd hok2
        rw [← hK_eq', ← hU_eq' z] at hdet
        have hU₁_le : orderedUStatistic
            (ltrcMarkedIPCWKernel L T δ' M (fun _ ↦ 1) (fun u ↦ |h u|)) z ≤ Mh + 1 := by
          have hneE : Nonempty (Fin (r + 1) ↪ Fin n) :=
            ⟨⟨Fin.castLE hrn, Fin.castLE_injective hrn⟩⟩
          rw [orderedUStatistic_def, smul_eq_mul]
          have hterm : ∀ e : Fin (r + 1) ↪ Fin n,
              ltrcMarkedIPCWKernel L T δ' M (fun _ ↦ 1) (fun u ↦ |h u|) (z ∘ e) ≤ Mh :=
            fun e ↦ by
              rw [ltrcMarkedIPCWKernel_def]
              have hp_le : (∏ i : Fin (r + 1),
                  if δ' (z (e i)) = true ∧ L (z (e i)) < T (z (e i))
                    then (1 : ℝ)⁻¹ else 0) ≤ 1 := by
                refine (Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num)
                  (fun i _ ↦ ?_)).trans_eq Finset.prod_const_one
                split_ifs <;> norm_num
              calc |h (fun i ↦ (T (z (e i)), M (z (e i))))| *
                    (∏ i : Fin (r + 1),
                      if δ' (z (e i)) = true ∧ L (z (e i)) < T (z (e i)) then (1 : ℝ)⁻¹ else 0)
                  ≤ Mh * 1 := mul_le_mul (hh_bd _) hp_le (Finset.prod_nonneg fun _ _ ↦ by
                      split_ifs <;> norm_num) hMh_nn
                _ = Mh := mul_one Mh
          refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hterm e)
            (by positivity)).trans ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
          linarith
        have hsqrt_pow1 : √(n : ℝ) * (ε_eta * ε_W) =
            (M₁ + M₂) * M₁ * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          dsimp only [ε_eta, ε_W]
          rw [Real.sqrt_eq_rpow]
          have hr1 : (n : ℝ) ^ (1 / 2 : ℝ) *
              (((M₁ + M₂) * (n : ℝ) ^ (-(7 / 24 : ℝ))) * (M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ)))) =
              (M₁ + M₂) * M₁ *
                (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
                  (n : ℝ) ^ (-(7 / 24 : ℝ))) := by ring
          rw [hr1, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 2; norm_num
        have hsqrt_pow2 : √(n : ℝ) * ε_rem = M₂ * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          dsimp only [ε_rem]
          rw [Real.sqrt_eq_rpow]
          have hr2 : (n : ℝ) ^ (1 / 2 : ℝ) * (M₂ * (n : ℝ) ^ (-(7 / 12 : ℝ))) =
              M₂ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 12 : ℝ))) := by ring
          rw [hr2, ← Real.rpow_add hn_pos]
          congr 2; norm_num
        have hsqrt_pow3 : √(n : ℝ) * ε_W ^ 2 = M₁ ^ 2 * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          dsimp only [ε_W]
          rw [Real.sqrt_eq_rpow]
          have hr3 : (n : ℝ) ^ (1 / 2 : ℝ) * (M₁ * (n : ℝ) ^ (-(7 / 24 : ℝ))) ^ 2 =
              M₁ ^ 2 * (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(7 / 24 : ℝ))) *
                (n : ℝ) ^ (-(7 / 24 : ℝ))) := by ring
          rw [hr3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          congr 2; norm_num
        have hmax_le : (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r ≤ (max cW⁻¹ 1 + cW⁻¹) ^ r := by
          refine pow_le_pow_left₀ (by positivity) ?_ r
          have h1 : 2 * cW⁻¹ ^ 2 * ε_W ≤ 2 * cW⁻¹ ^ 2 * (cW / 2) :=
            mul_le_mul_of_nonneg_left hεW_half (by positivity)
          have h2 : 2 * cW⁻¹ ^ 2 * (cW / 2) = cW⁻¹ := by field_simp [hcW.ne']
          linarith
        have hfac_nn : 0 ≤
            (r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
            (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r *
              (2 * cW⁻¹ ^ 2 * ε_W) ^ 2 := by positivity
        have hdet_le :
            |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
              ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
                  W (T (y j)))) z| ≤
            (Mh + 1) * ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) *
              (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
            (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + cW⁻¹) ^ r *
              (2 * cW⁻¹ ^ 2 * ε_W) ^ 2) := by
          have hsum_le :
              (r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
              (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + 2 * cW⁻¹ ^ 2 * ε_W) ^ r *
                (2 * cW⁻¹ ^ 2 * ε_W) ^ 2 ≤
              (r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) * (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
              (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + cW⁻¹) ^ r *
                (2 * cW⁻¹ ^ 2 * ε_W) ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le (by positivity)) (by positivity))
          exact hdet.trans (mul_le_mul hU₁_le hsum_le hfac_nn (by positivity))
        have hprod_le : √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
            orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
              (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
                W (T (y j)))) z| ≤
            C_lin * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
          calc √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
                orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
                  (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
                    W (T (y j)))) z|
              ≤ √(n : ℝ) * ((Mh + 1) *
                  ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) *
                    (2 * cW⁻¹ ^ 2 * ε_eta * ε_W + 2 * cW⁻¹ * ε_rem) +
                  (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + cW⁻¹) ^ r *
                    (2 * cW⁻¹ ^ 2 * ε_W) ^ 2)) :=
                mul_le_mul_of_nonneg_left hdet_le (Real.sqrt_nonneg n)
            _ = (Mh + 1) * ((r + 1 : ℝ) * (cW⁻¹) ^ (r + 1) *
                  (2 * cW⁻¹ ^ 2 * (√(n : ℝ) * (ε_eta * ε_W)) + 2 * cW⁻¹ * (√(n : ℝ) * ε_rem)) +
                (r + 1 : ℝ) ^ 2 * (max cW⁻¹ 1 + cW⁻¹) ^ r *
                  (4 * cW⁻¹ ^ 4 * (√(n : ℝ) * ε_W ^ 2))) := by ring
            _ = C_lin * (n : ℝ) ^ (-(1 / 12 : ℝ)) := by
                rw [hsqrt_pow1, hsqrt_pow2, hsqrt_pow3]
                dsimp only [C_lin]; ring
        change ε' ≤ _ at hz
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have h1 := hN₁ n hnN₁
      have h2 := hN₂ n hnN₂
      calc (Measure.pi fun _ : Fin n ↦ P).real
            {z : Fin n → Ω | ε' ≤ √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
              orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) /
                  W (T (y j)))) z|}
          ≤ (Measure.pi fun _ : Fin n ↦ P).real (B₁ ∪ B₂) :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (Measure.pi fun _ : Fin n ↦ P).real B₁ +
              (Measure.pi fun _ : Fin n ↦ P).real B₂ := measureReal_union_le B₁ B₂
        _ < δ₀ := by linarith
    have hrem2 : ∀ ε' > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω |
          ε' ≤ (r + 1 : ℝ) * |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)|})
        atTop (𝓝 0) := fun ε' hε' ↦ by
      have hr1 : (0 : ℝ) < r + 1 := by positivity
      simpa only [div_le_iff₀' hr1] using
        tendsto_measureReal_abs_avg_orderedUStatistic_bivariate_ge P r hΦ_meas hΦ_bd
          hΦ_mean1 hΦ_mean2 (ε := ε' / (r + 1 : ℝ)) (by positivity)
    have hrem3 : ∀ ε' > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω |
          ε' ≤ |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)|})
        atTop (𝓝 0) := fun ε' hε' ↦
      tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge P hK_sym hK_mem2 hε'
    rw [Metric.tendsto_atTop]
    intro δ₀ hδ₀
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp (hrem1 (ε / 3) (by positivity)))
      (δ₀ / 3) (by positivity)
    obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp (hrem2 (ε / 3) (by positivity)))
      (δ₀ / 3) (by positivity)
    obtain ⟨M₃, hM₃⟩ := (Metric.tendsto_atTop.mp (hrem3 (ε / 3) (by positivity)))
      (δ₀ / 3) (by positivity)
    refine ⟨max (r + 1) (max M₁ (max M₂ M₃)), fun n hn ↦ ?_⟩
    have hrn : r + 1 ≤ n := le_trans (le_max_left _ _) hn
    have hm1 : M₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hm2 : M₂ ≤ n := le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    have hm3 : M₃ ≤ n := le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
    let A₁ : Set (Fin n → Ω) :=
      {z | ε / 3 ≤ √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
        orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
          (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z|}
    let A₂ : Set (Fin n → Ω) :=
      {z | ε / 3 ≤ (r + 1 : ℝ) *
        |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)|}
    let A₃ : Set (Fin n → Ω) :=
      {z | ε / 3 ≤ |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)|}
    have hsub : {z : Fin n → Ω |
        ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|} ⊆
        A₁ ∪ (A₂ ∪ A₃) := by
      intro z hz
      by_contra hnot
      rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
      have h1 : √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z -
          orderedUStatistic K z + ∑ j : Fin (r + 1), orderedUStatistic
            (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z| <
          ε / 3 := not_le.mp hnot.1
      have h2 : (r + 1 : ℝ) *
          |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)| < ε / 3 :=
        not_le.mp hnot.2.1
      have h3 : |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)| <
          ε / 3 := not_le.mp hnot.2.2
      rw [Set.mem_ofPred_eq, hlin_split hrn z] at hz
      have htri1 :
          |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
              ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z) +
            (r + 1 : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)) +
            √(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)| ≤
          |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
              ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z) +
            (r + 1 : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z))| +
          |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)| :=
        abs_add_le _ _
      have htri2 :
          |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
              ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z) +
            (r + 1 : ℝ) * (√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z))| ≤
          √(n : ℝ) * |ltrcMarkedIPCWUStatistic L T δ M (What n) h z - orderedUStatistic K z +
              ∑ j : Fin (r + 1), orderedUStatistic
                (fun y ↦ K y * (((n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) (T (y j))) / W (T (y j)))) z| +
          (r + 1 : ℝ) *
            |√(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, orderedUStatistic (Φ (z k)) z)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg n)]
        · rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith
    have h1 := hM₁ n hm1
    have h2 := hM₂ n hm2
    have h3 := hM₃ n hm3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 h2 h3 ⊢
    have hm := measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ P) _)
    have hu1 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P) A₁ (A₂ ∪ A₃)
    have hu2 := measureReal_union_le (μ := Measure.pi fun _ : Fin n ↦ P) A₂ A₃
    linarith
  refine ⟨hlin_tendsto, ?_⟩
  let s : Ω → ℝ := fun ω ↦ (r + 1 : ℝ) * ψ ω
  have hs_meas : Measurable s := measurable_const.mul hψ_meas
  have hs_mem2 : MemLp s 2 P :=
    MemLp.of_bound hs_meas.aestronglyMeasurable ((r + 1 : ℝ) * CΨ)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hψ_bd ω) (by positivity))
  have hs_mean : ∫ ω, s ω ∂P = 0 := by
    rw [integral_const_mul, hψ_mean, mul_zero]
  have hpair := tendstoInDistribution_orderedUStatistic_score_pair P hK_sym hK_mem2 hs_mem2 hs_mean
  have hS := posSemidef_uStatScoreCovMatrix P hK_mem2 hs_mem2 hs_mean
  let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hproj :=
    (tendstoInDistribution_multivariateGaussian_iff hS hpair.forall_aemeasurable HasLaw.id).mp
      hpair u₀
  have hpt : ∀ (n : ℕ) (z : Fin n → Ω),
      ⟪WithLp.toLp 2 ![√(n : ℝ) * (orderedUStatistic K z - uStatMean P K),
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k)], u₀⟫ =
        √(n : ℝ) * (orderedUStatistic K z - uStatMean P K) +
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k) := fun n z ↦ by
    simp only [u₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, one_mul]
  have hg₁_mem2 : MemLp (uStatProj1 P K) 2 P := memLp_two_uStatProj1 P hK_mem2
  have hψ_mem2 : MemLp ψ 2 P :=
    MemLp.of_bound hψ_meas.aestronglyMeasurable CΨ
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hψ_bd ω)
  have hv_eq :
      NNReal.mk (u₀.ofLp ⬝ᵥ (uStatScoreCovMatrix P K s).mulVec u₀.ofLp)
        (hS.dotProduct_mulVec_nonneg _) =
      NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) := by
    refine NNReal.coe_injective ?_
    change u₀.ofLp ⬝ᵥ (uStatScoreCovMatrix P K s).mulVec u₀.ofLp = (r + 1 : ℝ) ^ 2 * σ_sq
    simp only [u₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, uStatScoreCovMatrix_zero_zero, uStatScoreCovMatrix_zero_one,
      uStatScoreCovMatrix_one_zero, uStatScoreCovMatrix_one_one, s]
    have hmul_int : (∫ a, uStatProj1 P K a * ((r + 1 : ℝ) * ψ a) ∂P) =
        (r + 1 : ℝ) * ∫ a, uStatProj1 P K a * ψ a ∂P := by
      simp_rw [mul_left_comm (uStatProj1 P K _) (r + 1 : ℝ) (ψ _)]
      exact integral_const_mul _ _
    have hsq_int : (∫ a, ((r + 1 : ℝ) * ψ a) ^ 2 ∂P) =
        (r + 1 : ℝ) ^ 2 * ∫ a, ψ a ^ 2 ∂P := by
      simp_rw [mul_pow]
      exact integral_const_mul _ _
    have hvar := ltrcMarkedIPCWAsympVar_eq_add L T δ M P W η h hg₁_mem2 hψ_mem2
    change σ_sq = _ at hvar
    rw [hmul_int, hsq_int, hvar]
    ring
  have hlin_dist :
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (orderedUStatistic K z - uStatMean P K) +
            (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
    simpa only [inner_zero_left, hpt, hv_eq] using hproj
  have hY_aem : ∀ n : ℕ, AEMeasurable
      (fun z : Fin n → Ω ↦ √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ))
      (Measure.pi fun _ : Fin n ↦ P) := fun n ↦ by
    have hU_meas : Measurable (ltrcMarkedIPCWUStatistic L T δ M (What n) h) := by
      rw [show ltrcMarkedIPCWUStatistic L T δ M (What n) h = fun z : Fin n → Ω ↦
          ((Fintype.card (Fin (r + 1) ↪ Fin n) : ℝ)⁻¹) *
            ∑ e : Fin (r + 1) ↪ Fin n, ltrcMarkedIPCWKernel L T δ M (What n z) h (z ∘ e) from
        funext fun z ↦ by rw [ltrcMarkedIPCWUStatistic_def, orderedUStatistic_def, smul_eq_mul]]
      refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦ ?_)
      simp_rw [ltrcMarkedIPCWKernel_def]
      refine (hh_meas.comp (measurable_pi_iff.mpr fun i ↦
        (hT_meas.comp (measurable_pi_apply (e i))).prodMk
          (hM.comp (measurable_pi_apply (e i))))).mul ?_
      refine Finset.measurable_prod Finset.univ fun i _ ↦ Measurable.ite
        (((hδ_meas.comp (measurable_pi_apply (e i))) (measurableSet_singleton true)).inter
          (measurableSet_lt (hL_meas.comp (measurable_pi_apply (e i)))
            (hT_meas.comp (measurable_pi_apply (e i)))))
        (((hWhat_meas n).comp
          (measurable_id.prodMk (hT_meas.comp (measurable_pi_apply (e i))))).inv)
        measurable_const
    exact (measurable_const.mul (hU_meas.sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_dist hY_aem fun ε hε ↦ ?_
  have hhaj := tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge P hK_sym hK_mem2 (half_pos hε)
  have hlin' := hlin_tendsto (ε / 2) (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using hlin'.add hhaj)
  have hsub :
      {z : Fin n → Ω |
        ε ≤ dist (√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ))
          (√(n : ℝ) * (orderedUStatistic K z - uStatMean P K) +
            (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k))} ⊆
      {z : Fin n → Ω |
        ε / 2 ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|} ∪
      {z : Fin n → Ω |
        ε / 2 ≤ |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.dist_eq] at hz ⊢
    by_contra hnot
    push Not at hnot
    have hsum_id :
        (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k))) =
        √(n : ℝ) * uStatHajekProj P K z + (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [mul_add, sqrt_mul_uStatHajekProj]
    have heq_diff :
        (√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ)) -
          (√(n : ℝ) * (orderedUStatistic K z - uStatMean P K) +
            (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k)) =
        (√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))) -
        (√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)) := by
      rw [hsum_id]; ring
    have htri :
        |(√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ)) -
          (√(n : ℝ) * (orderedUStatistic K z - uStatMean P K) +
            (√(n : ℝ))⁻¹ * ∑ k : Fin n, s (z k))| ≤
        |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))| +
        |√(n : ℝ) * (orderedUStatistic K z - uStatMean P K - uStatHajekProj P K z)| := by
      rw [heq_diff]; exact abs_sub _ _
    linarith [hnot.1, hnot.2]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

private lemma unmarked_ipcw_clt_transport {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    {What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ} {η : Ω → ℝ → ℝ} {r : ℕ}
    {h : (Fin (r + 1) → ℝ) → ℝ} (hX : Measurable X) (hh_meas : Measurable h) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    let M : Ω → Unit := fun _ ↦ ()
    let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
    let θM : ℝ := ∫ u : Fin (r + 1) → ℝ × Unit, h' u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X)
    ((∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h' z - θM) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) *
            (uStatProj1 P (ltrcMarkedIPCWKernel L T δ M W h') (z k) +
              ltrcMarkedIPCWInfluence L T δ M P W η h' (z k)))|})
      atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h' z - θM))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * ltrcMarkedIPCWAsympVar L T δ M P W η h')
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))))) →
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real {z : Fin n → Ω |
        ε ≤ |√(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) *
            (uStatProj1 P (ltrcIPCWKernel L T δ W h) (z k) +
              ltrcIPCWInfluence L T δ P W η h (z k)))|}) atTop (𝓝 0)) ∧
      TendstoInDistribution (fun (n : ℕ) (z : Fin n → Ω) ↦
        √(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * ltrcIPCWAsympVar L T δ P W η h)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  intro T δ W M h' θM θ hpair
  have hM : Measurable M := measurable_const
  have : IsProbabilityMeasure (P.map (fun ω ↦ (X ω, M ω))) :=
    (Measure.isProbabilityMeasure_map_iff (hX.prodMk hM).aemeasurable).mpr inferInstance
  have hmap_eq : (Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω))).map
      (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1) =
      Measure.pi fun _ : Fin (r + 1) ↦ P.map X :=
    (Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)).trans
      (congrArg Measure.pi (funext fun _ ↦
        (Measure.map_map measurable_fst (hX.prodMk hM)).trans rfl))
  have hint_eq : θM = θ := by
    have hmeas : Measurable (fun (u : Fin (r + 1) → ℝ × Unit) (i : Fin (r + 1)) ↦ (u i).1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
    exact (integral_map hmeas.aemeasurable hh_meas.aestronglyMeasurable).symm.trans (hmap_eq ▸ rfl)
  have hU_eq : ∀ n z, ltrcMarkedIPCWUStatistic L T δ M (What n) h' z =
      ltrcIPCWUStatistic L T δ (What n) h z := fun _ _ ↦ rfl
  have hK_eq : ltrcMarkedIPCWKernel L T δ M W h' = ltrcIPCWKernel L T δ W h := rfl
  have hψ_eq : ltrcMarkedIPCWInfluence L T δ M P W η h' = ltrcIPCWInfluence L T δ P W η h := by
    ext ω; rw [ltrcIPCWInfluence_def, ltrcMarkedIPCWInfluence_def]; rfl
  have hσ_eq : ltrcMarkedIPCWAsympVar L T δ M P W η h' = ltrcIPCWAsympVar L T δ P W η h := by
    rw [ltrcIPCWAsympVar_def, ltrcMarkedIPCWAsympVar_def, hψ_eq, hK_eq]
  have hnn_eq :
      NNReal.mk ((r + 1 : ℝ) ^ 2 * ltrcMarkedIPCWAsympVar L T δ M P W η h')
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) =
      NNReal.mk ((r + 1 : ℝ) ^ 2 * ltrcIPCWAsympVar L T δ P W η h)
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) :=
    Subtype.ext (by
      change (r + 1 : ℝ) ^ 2 * ltrcMarkedIPCWAsympVar L T δ M P W η h' =
        (r + 1 : ℝ) ^ 2 * ltrcIPCWAsympVar L T δ P W η h
      rw [hσ_eq])
  have h2 := hnn_eq ▸ hpair.2
  simp only [hU_eq, hint_eq] at h2
  exact ⟨by simpa only [hU_eq, hK_eq, hψ_eq, hint_eq] using hpair.1, h2⟩

/-- Asymptotic linearity and Gaussian central limit theorem for unmarked IPCW LTRC $U$-statistics
with variance factor `σ_c^2 = E[(g₁ + ψ_W)^2] = σ₁^2 + σ₂^2 + 2 σ₁₂`. -/
theorem ltrc_ipcw_ustat_asymptotic_normal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW Mη : ℝ} (hcW : 0 < cW)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ)
    (hWhat_meas : ∀ n : ℕ, Measurable (Function.uncurry (What n)))
    (η : Ω → ℝ → ℝ)
    (hη_meas : Measurable (Function.uncurry η))
    (hη_mean : ∀ x ∈ Set.Icc a τ, ∫ ω, η ω x ∂P = 0)
    (hη_bd : ∀ ω, ∀ x ∈ Set.Icc a τ, |η ω x| ≤ Mη)
    (hWhat_rate : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦ What n z x - ltrcWeightFun L C P x)
      (Set.Icc a τ) (7 / 24 : ℝ))
    (hWhat_rem : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (What n z x - ltrcWeightFun L C P x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ))
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ, (∃ i, u i ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    let K : (Fin (r + 1) → Ω) → ℝ := ltrcIPCWKernel L T δ W h
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X)
    let ψ : Ω → ℝ := ltrcIPCWInfluence L T δ P W η h
    let σ_sq : ℝ := ltrcIPCWAsympVar L T δ P W η h
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|})
      atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  let M : Ω → Unit := fun _ ↦ ()
  let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
  have hM : Measurable M := measurable_const
  have hIndep' : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P := by
    have hcomp : (fun ω ↦ (X ω, M ω)) = (fun x : ℝ ↦ (x, ())) ∘ X := rfl
    rw [hcomp]
    exact hIndep.comp (measurable_id.prodMk measurable_const) measurable_id
  have hh'_meas : Measurable h' :=
    hh_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hh'_sym : IsSymmetricKernel h' := fun e u ↦ hh_sym e (fun i ↦ (u i).1)
  have hh'_supp : ∀ u : Fin (r + 1) → ℝ × Unit, (∃ i, (u i).1 ∉ Set.Icc a τ) → h' u = 0 :=
    fun u hu ↦ hh_supp (fun i ↦ (u i).1) hu
  have hh'_bd : ∀ u : Fin (r + 1) → ℝ × Unit, |h' u| ≤ Mh :=
    fun u ↦ hh_bd (fun i ↦ (u i).1)
  exact unmarked_ipcw_clt_transport hX hh_meas
    (ltrc_marked_ipcw_ustat_asymptotic_normal hX hM hCL hIndep' hw_pos hcW hw_lb
      What hWhat_meas η hη_meas hη_mean hη_bd hWhat_rate hWhat_rem hh'_meas hh'_sym hh'_supp hh'_bd)

end AsymptoticNormality

/-! ### 2. Carathéodory Measurability and Product-Weight CLT Specializations -/

section ProductWeightCLT

/-- Carathéodory joint measurability on `Ω × ℝ`: if `x ↦ f ω x` is continuous for every `ω : Ω`
and `ω ↦ f ω x` is measurable for every `x : ℝ`, then `Function.uncurry f` is measurable. -/
theorem measurable_of_continuous_snd_measurable_fst {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ → ℝ} (hf_fst : ∀ x : ℝ, Measurable (fun ω ↦ f ω x))
    (hf_snd : ∀ ω : Ω, Continuous (f ω)) :
    Measurable (Function.uncurry f) := by
  let q : ℕ → ℝ → ℝ := fun n x ↦ ((Int.floor ((2 : ℝ) ^ n * x) : ℤ) : ℝ) / (2 : ℝ) ^ n
  let fn : ℕ → Ω × ℝ → ℝ := fun n p ↦ f p.1 (q n p.2)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦ by
    intro s hs
    have hpre : fn n ⁻¹' s =
        ⋃ k : ℤ, {ω : Ω | f ω ((k : ℝ) / (2 : ℝ) ^ n) ∈ s} ×ˢ
          {x : ℝ | Int.floor ((2 : ℝ) ^ n * x) = k} := by
      ext ⟨ω, x⟩
      simp only [fn, q, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Int.floor ((2 : ℝ) ^ n * x), h, rfl⟩, fun ⟨k, hk, hfl⟩ ↦ hfl ▸ hk⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ (hf_fst _ hs).prod ?_
    have hfl_eq : {x : ℝ | Int.floor ((2 : ℝ) ^ n * x) = k} =
        {x : ℝ | (k : ℝ) ≤ (2 : ℝ) ^ n * x} ∩ {x : ℝ | (2 : ℝ) ^ n * x < (k : ℝ) + 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Int.floor_eq_iff]
    rw [hfl_eq]
    have hm_mul : Measurable (fun x : ℝ ↦ (2 : ℝ) ^ n * x) := measurable_const.mul measurable_id
    exact (measurableSet_le measurable_const hm_mul).inter
      (measurableSet_lt hm_mul measurable_const)
  have hq_lim : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ q n x) atTop (𝓝 x) := fun x ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hlo : q n x ≤ x := by
      dsimp only [q]
      rw [div_le_iff₀ h2pos]
      exact (Int.floor_le ((2 : ℝ) ^ n * x)).trans (le_of_eq (mul_comm _ _))
    have hhi : x < q n x + ((2 : ℝ)⁻¹) ^ n := by
      dsimp only [q]
      rw [inv_pow, ← one_div, ← add_div, lt_div_iff₀ h2pos]
      exact (mul_comm x ((2 : ℝ) ^ n)) ▸ Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hfn_lim : ∀ p : Ω × ℝ, Tendsto (fun n : ℕ ↦ fn n p) atTop (𝓝 (Function.uncurry f p)) :=
    fun ⟨ω, x⟩ ↦ (hf_snd ω).continuousAt.tendsto.comp (hq_lim x)
  exact measurable_of_tendsto_metrizable hfn_meas (tendsto_pi_nhds.mpr hfn_lim)

private lemma continuous_ltrcWindowSurvival_of_bounded {haz : ℝ → ℝ} (a Mhaz : ℝ)
    (hhaz_meas : Measurable haz) (hhaz_bd : ∀ u : ℝ, |haz u| ≤ Mhaz) :
    Continuous (ltrcWindowSurvival a haz) := by
  have hMhaz_nn : 0 ≤ Mhaz := (abs_nonneg (haz a)).trans (hhaz_bd a)
  rw [show ltrcWindowSurvival a haz = fun x : ℝ ↦ Real.exp (-∫ u in a..x, haz u) from
    funext fun x ↦ by rw [ltrcWindowSurvival_def, ltrcCumHazard_def]]
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  refine continuous_iff_continuousAt.mpr fun x₀ ↦
    Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε / (Mhaz + 1), by positivity, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hdiff : (∫ u in a..x, haz u) - ∫ u in a..x₀, haz u = ∫ u in x₀..x, haz u := by
    have hii : ∀ s t : ℝ, IntervalIntegrable haz volume s t := fun s t ↦ by
      rw [intervalIntegrable_iff, Set.uIoc_eq_union, integrableOn_union]
      exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hhaz_meas.aestronglyMeasurable.restrict
          Mhaz (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hhaz_bd u),
        IntegrableOn.of_bound measure_Ioc_lt_top hhaz_meas.aestronglyMeasurable.restrict
          Mhaz (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hhaz_bd u)⟩
    linarith [intervalIntegral.integral_add_adjacent_intervals (hii a x₀) (hii x₀ x)]
  have hint_le : ‖∫ u in x₀..x, haz u‖ ≤ Mhaz * |x - x₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
      rw [Real.norm_eq_abs]; exact hhaz_bd u
  rw [Real.norm_eq_abs] at hint_le
  rw [hdiff]
  calc |∫ u in x₀..x, haz u| ≤ Mhaz * |x - x₀| := hint_le
    _ ≤ (Mhaz + 1) * |x - x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (Mhaz + 1) * (ε / (Mhaz + 1)) := mul_lt_mul_of_pos_left hx (by positivity)
    _ = ε := by field_simp

private lemma measurable_ltrcCenteredIntegral_uncurry_bounded {Ω : Type*} [MeasurableSpace Ω]
    {E T : Ω → ℝ} {δ : Ω → Bool} {haz f : ℝ → ℝ} (a Mhaz Cf : ℝ)
    (hE : Measurable E) (hT : Measurable T) (hδ : Measurable δ)
    (hhaz_meas : Measurable haz) (hf_meas : Measurable f)
    (hhaz_bd : ∀ u : ℝ, |haz u| ≤ Mhaz) (hf_bd : ∀ u : ℝ, |f u| ≤ Cf) :
    Measurable (Function.uncurry (fun x ω ↦ ltrcCenteredIntegral E T δ haz f a x ω)) := by
  have hMhaz_nn : 0 ≤ Mhaz := (abs_nonneg (haz a)).trans (hhaz_bd a)
  have hCf_nn : 0 ≤ Cf := (abs_nonneg (f a)).trans (hf_bd a)
  let term1 : ℝ × Ω → ℝ := fun p ↦
    if E p.2 < T p.2 ∧ a < T p.2 ∧ T p.2 ≤ p.1 ∧ δ p.2 = true then f (T p.2) else 0
  have hterm1 : Measurable term1 := by
    have hcond : MeasurableSet {p : ℝ × Ω |
        E p.2 < T p.2 ∧ a < T p.2 ∧ T p.2 ≤ p.1 ∧ δ p.2 = true} :=
      (measurableSet_lt (hE.comp measurable_snd) (hT.comp measurable_snd)).inter
        ((measurableSet_lt measurable_const (hT.comp measurable_snd)).inter
          ((measurableSet_le (hT.comp measurable_snd) measurable_fst).inter
            ((hδ.comp measurable_snd) (measurableSet_singleton true))))
    exact Measurable.ite hcond (hf_meas.comp (hT.comp measurable_snd)) measurable_const
  let term2 : Ω → ℝ → ℝ := fun ω x ↦
    ∫ u in a..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0)
  have hjoint : Measurable (fun p : Ω × ℝ ↦
      if E p.1 < p.2 ∧ p.2 ≤ T p.1 then f p.2 * haz p.2 else 0) :=
    Measurable.ite
      ((measurableSet_lt (hE.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hT.comp measurable_fst)))
      ((hf_meas.comp measurable_snd).mul (hhaz_meas.comp measurable_snd)) measurable_const
  have hterm2_fst : ∀ x : ℝ, Measurable (fun ω ↦ term2 ω x) := fun x ↦ by
    by_cases hax : a ≤ x
    · simp_rw [term2, intervalIntegral.integral_of_le hax]
      exact (hjoint.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc a x))).measurable
    · have hxa : x ≤ a := (not_le.mp hax).le
      have heq : (fun ω ↦ term2 ω x) =
          fun ω ↦ -(∫ u in Set.Ioc x a, if E ω < u ∧ u ≤ T ω then f u * haz u else 0) := by
        funext ω
        dsimp only [term2]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxa]
      rw [heq]
      exact (hjoint.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Set.Ioc x a))).measurable.neg
  have hterm2_snd : ∀ ω : Ω, Continuous (term2 ω) := fun ω ↦ by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦
      Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ⟨ε / (Cf * Mhaz + 1), by positivity, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hdiff : term2 ω x - term2 ω x₀ =
        ∫ u in x₀..x, (if E ω < u ∧ u ≤ T ω then f u * haz u else 0) := by
      have hm_u : Measurable (fun u : ℝ ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) :=
        hjoint.comp (measurable_const.prodMk measurable_id)
      have hii : ∀ s t : ℝ, IntervalIntegrable
          (fun u ↦ if E ω < u ∧ u ≤ T ω then f u * haz u else 0) volume s t := fun s t ↦ by
        rw [intervalIntegrable_iff, Set.uIoc_eq_union, integrableOn_union]
        have hbd_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc s t),
            ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ Cf * Mhaz := .of_forall fun u ↦ by
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul]; exact mul_le_mul (hf_bd u) (hhaz_bd u) (abs_nonneg _) hCf_nn
          · rw [abs_zero]; exact mul_nonneg hCf_nn hMhaz_nn
        have hbd_ae' : ∀ᵐ u ∂volume.restrict (Set.Ioc t s),
            ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ Cf * Mhaz := .of_forall fun u ↦ by
          rw [Real.norm_eq_abs]; split_ifs
          · rw [abs_mul]; exact mul_le_mul (hf_bd u) (hhaz_bd u) (abs_nonneg _) hCf_nn
          · rw [abs_zero]; exact mul_nonneg hCf_nn hMhaz_nn
        exact ⟨IntegrableOn.of_bound measure_Ioc_lt_top hm_u.aestronglyMeasurable.restrict
            (Cf * Mhaz) hbd_ae,
          IntegrableOn.of_bound measure_Ioc_lt_top hm_u.aestronglyMeasurable.restrict
            (Cf * Mhaz) hbd_ae'⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hii a x₀) (hii x₀ x)
      dsimp only [term2]
      linarith
    have hnorm : ∀ u ∈ Set.uIoc x₀ x,
        ‖if E ω < u ∧ u ≤ T ω then f u * haz u else 0‖ ≤ Cf * Mhaz := fun u _ ↦ by
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul]; exact mul_le_mul (hf_bd u) (hhaz_bd u) (abs_nonneg _) hCf_nn
      · rw [abs_zero]; exact mul_nonneg hCf_nn hMhaz_nn
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    rw [Real.norm_eq_abs] at hint_le
    rw [hdiff]
    calc |∫ u in x₀..x, if E ω < u ∧ u ≤ T ω then f u * haz u else 0|
        ≤ Cf * Mhaz * |x - x₀| := hint_le
      _ ≤ (Cf * Mhaz + 1) * |x - x₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Cf * Mhaz + 1) * (ε / (Cf * Mhaz + 1)) :=
          mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε := by field_simp
  have hterm2 : Measurable (Function.uncurry term2) :=
    measurable_of_continuous_snd_measurable_fst hterm2_fst hterm2_snd
  have heq : Function.uncurry (fun x ω ↦ ltrcCenteredIntegral E T δ haz f a x ω) =
      fun p : ℝ × Ω ↦ term1 p - Function.uncurry term2 (p.2, p.1) := by
    ext ⟨x, ω⟩
    simp only [Function.uncurry, ltrcCenteredIntegral_def, term1, term2]
  rw [heq]
  exact hterm1.sub (hterm2.comp measurable_swap)

/-- Joint measurability of `ltrcProductWeightInfluence` on `Ω × ℝ` when the hazard and inverse
at-risk functions are globally bounded and measurable. -/
theorem measurable_ltrcProductWeightInfluence_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {L T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {δ : Ω → Bool}
    {hazC hazRev : ℝ → ℝ} (a τ : ℝ)
    (hL : Measurable L) (hT : Measurable T) (hδ : Measurable δ)
    (hhazC_meas : Measurable hazC) (hhazRev_meas : Measurable hazRev)
    {MhazC MhazRev cyC cyRev : ℝ}
    (hhazC_bd : ∀ u : ℝ, |hazC u| ≤ MhazC)
    (hhazRev_bd : ∀ u : ℝ, |hazRev u| ≤ MhazRev)
    (hyC_bd : ∀ u : ℝ, |(ltrcAtRiskProb L T P u)⁻¹| ≤ cyC)
    (hyRev_bd : ∀ u : ℝ, |(ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹| ≤ cyRev) :
    Measurable (Function.uncurry (ltrcProductWeightInfluence L T P δ hazC hazRev a τ)) := by
  have hyC_meas : Measurable (ltrcAtRiskProb L T P) := measurable_ltrcAtRiskProb P hL hT
  have hyRev_meas : Measurable (ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P) :=
    measurable_ltrcAtRiskProb P hT.neg hL.neg
  have hnot_meas : Measurable (fun ω ↦ !δ ω) :=
    (measurable_of_countable (f := fun b : Bool ↦ !b)).comp hδ
  let wC : ℝ → ℝ := ltrcWindowSurvival a hazC
  let wRev : ℝ → ℝ := ltrcWindowSurvival (-τ) hazRev
  have hwC_meas : Measurable wC :=
    (continuous_ltrcWindowSurvival_of_bounded a MhazC hhazC_meas hhazC_bd).measurable
  have hwRev_meas : Measurable wRev :=
    (continuous_ltrcWindowSurvival_of_bounded (-τ) MhazRev hhazRev_meas hhazRev_bd).measurable
  have hinfC : Measurable
      (Function.uncurry (ltrcSurvivalInfluence L T P (fun ω ↦ !δ ω) hazC a)) :=
    measurable_ltrcCenteredIntegral_uncurry_bounded a MhazC cyC hL hT hnot_meas
      hhazC_meas hyC_meas.inv hhazC_bd hyC_bd
  have hinfRev : Measurable
      (Function.uncurry (ltrcSurvivalInfluence (fun ω ↦ -T ω) (fun ω ↦ -L ω) P
        (fun _ ↦ true) hazRev (-τ))) :=
    measurable_ltrcCenteredIntegral_uncurry_bounded (-τ) MhazRev cyRev hT.neg hL.neg
      measurable_const hhazRev_meas hyRev_meas.inv hhazRev_bd hyRev_bd
  have heq :
      Function.uncurry (ltrcProductWeightInfluence L T P δ hazC hazRev a τ) =
      fun p : Ω × ℝ ↦
        -(wRev (-p.2)) * (wC p.2 * Function.uncurry
          (ltrcSurvivalInfluence L T P (fun ω ↦ !δ ω) hazC a) (p.2, p.1)) +
        -(wC p.2) * (wRev (-p.2) * Function.uncurry
          (ltrcSurvivalInfluence (fun ω ↦ -T ω) (fun ω ↦ -L ω) P
            (fun _ ↦ true) hazRev (-τ)) (-p.2, p.1)) := by
    ext ⟨ω, x⟩
    simp only [Function.uncurry, ltrcProductWeightInfluence_def, wC, wRev]
  rw [heq]
  exact ((hwRev_meas.comp measurable_snd.neg).neg.mul
      ((hwC_meas.comp measurable_snd).mul (hinfC.comp measurable_swap))).add
    ((hwC_meas.comp measurable_snd).neg.mul
      ((hwRev_meas.comp measurable_snd.neg).mul
        (hinfRev.comp (measurable_snd.neg.prodMk measurable_fst))))

private lemma ltrcCenteredIntegral_eq_restrict {Ω : Type*}
    (E T : Ω → ℝ) (δ : Ω → Bool) (haz f : ℝ → ℝ) (a τ x : ℝ)
    (hx : x ∈ Set.Icc a τ) (ω : Ω) :
    ltrcCenteredIntegral E T δ
        (fun u ↦ if u ∈ Set.Icc a τ then haz u else 0)
        (fun u ↦ if u ∈ Set.Icc a τ then f u else 0) a x ω =
      ltrcCenteredIntegral E T δ haz f a x ω := by
  simp_rw [ltrcCenteredIntegral_def]
  congr 1
  · by_cases h1 : E ω < T ω ∧ a < T ω ∧ T ω ≤ x ∧ δ ω = true
    · have hmem : T ω ∈ Set.Icc a τ := ⟨h1.2.1.le, h1.2.2.1.trans hx.2⟩
      simp [h1, hmem]
    · simp [h1]
  · refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
    rw [Set.uIoc_of_le hx.1] at hu
    have hu_mem : u ∈ Set.Icc a τ := ⟨hu.1.le, hu.2.trans hx.2⟩
    simp [hu_mem]

private lemma ltrcWindowSurvival_eq_restrict (haz : ℝ → ℝ) (a τ x : ℝ)
    (hx : x ∈ Set.Icc a τ) :
    ltrcWindowSurvival a (fun u ↦ if u ∈ Set.Icc a τ then haz u else 0) x =
      ltrcWindowSurvival a haz x := by
  simp_rw [ltrcWindowSurvival_def, ltrcCumHazard_def]
  congr 2
  refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
  rw [Set.uIoc_of_le hx.1] at hu
  exact ite_eq_left ⟨hu.1.le, hu.2.trans hx.2⟩

/-- Asymptotic linearity and Gaussian central limit theorem for marked IPCW LTRC $U$-statistics
with the plug-in Kaplan–Meier × Lynden–Bell product weight estimator `ltrcProductWeightEst`. -/
theorem ltrc_marked_ipcw_productWeight_clt {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X C L : Ω → ℝ} {M : Ω → β} {hazC hazRev : ℝ → ℝ}
    (hX : Measurable X) (hM : Measurable M) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW cC cL MhazC MhazRev Ly : ℝ}
    (haτ : a ≤ τ) (hcW : 0 < cW) (hcC : 0 < cC) (hcL : 0 < cL) (hLy : 0 ≤ Ly)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (hhazC_meas : Measurable hazC) (hhazRev_meas : Measurable hazRev)
    (hhazC_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ hazC u ∧ hazC u ≤ MhazC)
    (hhazRev_bd : ∀ u ∈ Set.Icc (-τ) (-a), 0 ≤ hazRev u ∧ hazRev u ≤ MhazRev)
    (hyC_lb : ∀ u ∈ Set.Icc a τ, cC ≤ ltrcAtRiskProb L (fun ω ↦ min (X ω) (C ω)) P u)
    (hyRev_lb : ∀ u ∈ Set.Icc (-τ) (-a),
      cL ≤ ltrcAtRiskProb (fun ω ↦ -min (X ω) (C ω)) (fun ω ↦ -L ω) P u)
    (hLipL : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | L ω < v} - P.real {ω | L ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | min (X ω) (C ω) < v} - P.real {ω | min (X ω) (C ω) < u} ≤ Ly * (v - u))
    (hLipNegT : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -min (X ω) (C ω) < v} - P.real {ω | -min (X ω) (C ω) < u} ≤ Ly * (v - u))
    (hLipNegL : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -L ω < v} - P.real {ω | -L ω < u} ≤ Ly * (v - u))
    (hA3C : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | L ω < min (X ω) (C ω) ∧ s < min (X ω) (C ω) ∧ min (X ω) (C ω) ≤ t ∧
        (!(decide (X ω < C ω))) = true} =
      ∫ u in s..t, ltrcAtRiskProb L (fun ω ↦ min (X ω) (C ω)) P u * hazC u)
    (hEarlyC : P.real {ω | L ω < min (X ω) (C ω) ∧ min (X ω) (C ω) ≤ a ∧
      (!(decide (X ω < C ω))) = true} = 0)
    (hA3Rev : ∀ s t, -τ ≤ s → s ≤ t → t ≤ -a →
      P.real {ω | -min (X ω) (C ω) < -L ω ∧ s < -L ω ∧ -L ω ≤ t ∧ (true : Bool) = true} =
      ∫ u in s..t, ltrcAtRiskProb (fun ω ↦ -min (X ω) (C ω)) (fun ω ↦ -L ω) P u * hazRev u)
    (hEarlyRev : P.real {ω | -min (X ω) (C ω) < -L ω ∧ -L ω ≤ -τ ∧
      (true : Bool) = true} = 0)
    (hW_eq : ∀ x ∈ Set.Icc a τ,
      ltrcWindowSurvival a hazC x * ltrcWindowSurvival (-τ) hazRev (-x) = ltrcWeightFun L C P x)
    {r : ℕ} {h : (Fin (r + 1) → ℝ × β) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ × β, (∃ i, (u i).1 ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    let What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ := fun n ↦ ltrcProductWeightEst (n := n) L T δ
    let K : (Fin (r + 1) → Ω) → ℝ := ltrcMarkedIPCWKernel L T δ M W h
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ × β, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map (fun ω ↦ (X ω, M ω)))
    let η : Ω → ℝ → ℝ := ltrcProductWeightInfluence L T P δ hazC hazRev a τ
    let ψ : Ω → ℝ := ltrcMarkedIPCWInfluence L T δ M P W η h
    let σ_sq : ℝ := ltrcMarkedIPCWAsympVar L T δ M P W η h
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|})
      atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  intro T δ W What K θ η ψ σ_sq
  have hC_meas : Measurable C := measurable_fst.comp hCL
  have hL_meas : Measurable L := measurable_snd.comp hCL
  have hT_meas : Measurable T := hX.min hC_meas
  have hδ_meas : Measurable δ := measurable_to_bool
    (by rw [show δ ⁻¹' {true} = {ω | X ω < C ω} from by ext ω; simp [δ]]
        exact measurableSet_lt hX hC_meas)
  obtain ⟨hrate_W, hrem_W, _, hη_mean, hη_bd⟩ := ltrc_productWeight_pl_asymptotics
    haτ hcC hcL hLy hL_meas hT_meas hδ_meas hhazC_meas hhazRev_meas hhazC_bd hhazRev_bd
    hyC_lb hyRev_lb hLipL hLipT hLipNegT hLipNegL hA3C hEarlyC hA3Rev hEarlyRev hW_eq
  have hMhazC_nn : 0 ≤ MhazC := (hhazC_bd a ⟨le_rfl, haτ⟩).1.trans (hhazC_bd a ⟨le_rfl, haτ⟩).2
  have hMhazRev_nn : 0 ≤ MhazRev :=
    (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).1.trans
      (hhazRev_bd (-τ) ⟨le_rfl, neg_le_neg haτ⟩).2
  have hWhat_meas : ∀ n : ℕ, Measurable (Function.uncurry (What n)) := fun _ ↦
    (measurable_ltrcCensoringProductLimit_uncurry hL_meas hT_meas hδ_meas).mul
      (measurable_lyndenBellLeftLim_uncurry hL_meas hT_meas)
  let hazC' : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc a τ then hazC u else 0
  let hazRev' : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc (-τ) (-a) then hazRev u else 0
  let yC' : ℝ → ℝ := fun u ↦ if u ∈ Set.Icc a τ then (ltrcAtRiskProb L T P u)⁻¹ else 0
  let yRev' : ℝ → ℝ := fun u ↦
    if u ∈ Set.Icc (-τ) (-a) then (ltrcAtRiskProb (fun ω ↦ -T ω) (fun ω ↦ -L ω) P u)⁻¹ else 0
  have hnot_meas : Measurable (fun ω ↦ !δ ω) :=
    (measurable_of_countable (f := fun b : Bool ↦ !b)).comp hδ_meas
  have hhazC'_m : Measurable hazC' := Measurable.ite measurableSet_Icc hhazC_meas measurable_const
  have hhazRev'_m : Measurable hazRev' :=
    Measurable.ite measurableSet_Icc hhazRev_meas measurable_const
  have hyC'_m : Measurable yC' :=
    Measurable.ite measurableSet_Icc
      (measurable_ltrcAtRiskProb P hL_meas hT_meas).inv measurable_const
  have hyRev'_m : Measurable yRev' :=
    Measurable.ite measurableSet_Icc
      (measurable_ltrcAtRiskProb P hT_meas.neg hL_meas.neg).inv measurable_const
  have hhazC'_bd : ∀ u : ℝ, |hazC' u| ≤ MhazC := fun u ↦ by
    dsimp only [hazC']; split_ifs with hu
    · rw [abs_of_nonneg (hhazC_bd u hu).1]; exact (hhazC_bd u hu).2
    · simpa using hMhazC_nn
  have hhazRev'_bd : ∀ u : ℝ, |hazRev' u| ≤ MhazRev := fun u ↦ by
    dsimp only [hazRev']; split_ifs with hu
    · rw [abs_of_nonneg (hhazRev_bd u hu).1]; exact (hhazRev_bd u hu).2
    · simpa using hMhazRev_nn
  have hyC'_bd : ∀ u : ℝ, |yC' u| ≤ cC⁻¹ := fun u ↦ by
    dsimp only [yC']; split_ifs with hu
    · rw [abs_of_nonneg (inv_nonneg.mpr (hcC.trans_le (hyC_lb u hu)).le)]
      exact inv_anti₀ hcC (hyC_lb u hu)
    · simpa using inv_nonneg.mpr hcC.le
  have hyRev'_bd : ∀ u : ℝ, |yRev' u| ≤ cL⁻¹ := fun u ↦ by
    dsimp only [yRev']; split_ifs with hu
    · rw [abs_of_nonneg (inv_nonneg.mpr (hcL.trans_le (hyRev_lb u hu)).le)]
      exact inv_anti₀ hcL (hyRev_lb u hu)
    · simpa using inv_nonneg.mpr hcL.le
  let winC' : ℝ → ℝ := ltrcWindowSurvival a hazC'
  let winRev' : ℝ → ℝ := ltrcWindowSurvival (-τ) hazRev'
  let infC' : ℝ → Ω → ℝ := ltrcCenteredIntegral L T (fun ω ↦ !δ ω) hazC' yC' a
  let infRev' : ℝ → Ω → ℝ :=
    ltrcCenteredIntegral (fun ω ↦ -T ω) (fun ω ↦ -L ω) (fun _ ↦ true) hazRev' yRev' (-τ)
  let η' : Ω → ℝ → ℝ := fun ω x ↦
    -winRev' (-x) * (winC' x * infC' x ω) + -winC' x * (winRev' (-x) * infRev' (-x) ω)
  have hwinC'_m : Measurable winC' :=
    (continuous_ltrcWindowSurvival_of_bounded a MhazC hhazC'_m hhazC'_bd).measurable
  have hwinRev'_m : Measurable winRev' :=
    (continuous_ltrcWindowSurvival_of_bounded (-τ) MhazRev hhazRev'_m hhazRev'_bd).measurable
  have hinfC'_m : Measurable (Function.uncurry infC') :=
    measurable_ltrcCenteredIntegral_uncurry_bounded a MhazC cC⁻¹ hL_meas hT_meas hnot_meas
      hhazC'_m hyC'_m hhazC'_bd hyC'_bd
  have hinfRev'_m : Measurable (Function.uncurry infRev') :=
    measurable_ltrcCenteredIntegral_uncurry_bounded (-τ) MhazRev cL⁻¹ hT_meas.neg hL_meas.neg
      measurable_const hhazRev'_m hyRev'_m hhazRev'_bd hyRev'_bd
  have hη'_meas : Measurable (Function.uncurry η') :=
    ((hwinRev'_m.comp measurable_snd.neg).neg.mul
        ((hwinC'_m.comp measurable_snd).mul (hinfC'_m.comp measurable_swap))).add
      ((hwinC'_m.comp measurable_snd).neg.mul
        ((hwinRev'_m.comp measurable_snd.neg).mul
          (hinfRev'_m.comp (measurable_snd.neg.prodMk measurable_fst))))
  have hη'_eq_on : ∀ ω, ∀ x ∈ Set.Icc a τ, η' ω x = η ω x := fun ω x hx ↦ by
    have hx_neg : -x ∈ Set.Icc (-τ) (-a) := ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    dsimp only [η', η, winC', winRev', infC', infRev']
    rw [ltrcProductWeightInfluence_def, ltrcWindowSurvival_eq_restrict hazC a τ x hx,
      ltrcWindowSurvival_eq_restrict hazRev (-τ) (-a) (-x) hx_neg,
      ltrcCenteredIntegral_eq_restrict L T (fun ω' ↦ !δ ω') hazC
        (fun u ↦ (ltrcAtRiskProb L T P u)⁻¹) a τ x hx ω,
      ltrcCenteredIntegral_eq_restrict (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') (fun _ ↦ true) hazRev
        (fun u ↦ (ltrcAtRiskProb (fun ω' ↦ -T ω') (fun ω' ↦ -L ω') P u)⁻¹) (-τ) (-a) (-x)
        hx_neg ω]
    rfl
  have hη'_mean : ∀ x ∈ Set.Icc a τ, ∫ ω, η' ω x ∂P = 0 := fun x hx ↦ by
    rw [integral_congr_ae (.of_forall fun ω ↦ hη'_eq_on ω x hx)]; exact hη_mean x hx
  have hη'_bd : ∀ ω, ∀ x ∈ Set.Icc a τ,
      |η' ω x| ≤ cC⁻¹ * (1 + MhazC * (τ - a)) + cL⁻¹ * (1 + MhazRev * (τ - a)) := fun ω x hx ↦ by
    rw [hη'_eq_on ω x hx]; exact hη_bd ω x hx
  have hrem_W' : IsUniformRateOn P
      (fun (n : ℕ) (z : Fin n → Ω) (x : ℝ) ↦
        (What n z x - W x) - (n : ℝ)⁻¹ * ∑ k : Fin n, η' (z k) x)
      (Set.Icc a τ) (7 / 12 : ℝ) := by
    refine hrem_W.congr_on fun n z x hx ↦ ?_
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ (hη'_eq_on (z k) x hx).symm
  have hψ_eq : ltrcMarkedIPCWInfluence L T δ M P W η' h = ψ := by
    ext ω
    dsimp only [ψ]
    rw [ltrcMarkedIPCWInfluence_def, ltrcMarkedIPCWInfluence_def]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hmem : T (y 0) ∈ Set.Icc a τ
    · rw [hη'_eq_on ω (T (y 0)) hmem]
    · have hz : h (fun i ↦ (T (y i), M (y i))) = 0 := hh_supp _ ⟨0, hmem⟩
      have hKy : ltrcMarkedIPCWKernel L T δ M W h y = 0 := by simp [hz]
      rw [hKy, zero_mul, zero_mul]
  have hσ_eq : ltrcMarkedIPCWAsympVar L T δ M P W η' h = σ_sq := by
    dsimp only [σ_sq]
    rw [ltrcMarkedIPCWAsympVar_def, ltrcMarkedIPCWAsympVar_def, hψ_eq]
  obtain ⟨h1, h2⟩ := ltrc_marked_ipcw_ustat_asymptotic_normal hX hM hCL hIndep hw_pos hcW hw_lb
    What hWhat_meas η' hη'_meas hη'_mean hη'_bd hrate_W hrem_W' hh_meas hh_sym hh_supp hh_bd
  have hψ_eq' : ∀ ω, ltrcMarkedIPCWInfluence L T δ M P W η' h ω = ψ ω := congrFun hψ_eq
  dsimp only [T, δ, W, ψ] at hψ_eq'
  refine ⟨?_, ?_⟩
  · have h1' :
        ∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
          {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcMarkedIPCWUStatistic L T δ M (What n) h z - θ) -
            (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) *
              (uStatProj1 P K (z k) + ltrcMarkedIPCWInfluence L T δ M P W η' h (z k)))|})
        atTop (𝓝 0) := h1
    dsimp only [T, δ, W, What, K, θ, ψ] at h1' ⊢
    simpa only [hψ_eq'] using h1'
  · have hnn_eq :
        NNReal.mk ((r + 1 : ℝ) ^ 2 * ltrcMarkedIPCWAsympVar L T δ M P W η' h)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) =
        NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) :=
      Subtype.ext (by change (r + 1 : ℝ) ^ 2 * ltrcMarkedIPCWAsympVar L T δ M P W η' h =
        (r + 1 : ℝ) ^ 2 * σ_sq; rw [hσ_eq])
    dsimp only [T, δ, What, θ, σ_sq]
    exact hnn_eq ▸ h2

/-- Asymptotic linearity and Gaussian central limit theorem for unmarked IPCW LTRC $U$-statistics
with the plug-in Kaplan–Meier × Lynden–Bell product weight estimator `ltrcProductWeightEst`. -/
theorem ltrc_ipcw_productWeight_clt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X C L : Ω → ℝ} {hazC hazRev : ℝ → ℝ}
    (hX : Measurable X) (hCL : Measurable (fun ω ↦ (C ω, L ω)))
    (hIndep : IndepFun X (fun ω ↦ (C ω, L ω)) P)
    (hw_pos : ∀ᵐ ω ∂P, 0 < ltrcWeightFun L C P (X ω))
    {a τ cW cC cL MhazC MhazRev Ly : ℝ}
    (haτ : a ≤ τ) (hcW : 0 < cW) (hcC : 0 < cC) (hcL : 0 < cL) (hLy : 0 ≤ Ly)
    (hw_lb : ∀ x ∈ Set.Icc a τ, cW ≤ ltrcWeightFun L C P x)
    (hhazC_meas : Measurable hazC) (hhazRev_meas : Measurable hazRev)
    (hhazC_bd : ∀ u ∈ Set.Icc a τ, 0 ≤ hazC u ∧ hazC u ≤ MhazC)
    (hhazRev_bd : ∀ u ∈ Set.Icc (-τ) (-a), 0 ≤ hazRev u ∧ hazRev u ≤ MhazRev)
    (hyC_lb : ∀ u ∈ Set.Icc a τ, cC ≤ ltrcAtRiskProb L (fun ω ↦ min (X ω) (C ω)) P u)
    (hyRev_lb : ∀ u ∈ Set.Icc (-τ) (-a),
      cL ≤ ltrcAtRiskProb (fun ω ↦ -min (X ω) (C ω)) (fun ω ↦ -L ω) P u)
    (hLipL : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | L ω < v} - P.real {ω | L ω < u} ≤ Ly * (v - u))
    (hLipT : ∀ u v, u ∈ Set.Icc a τ → v ∈ Set.Icc a τ → u ≤ v →
      P.real {ω | min (X ω) (C ω) < v} - P.real {ω | min (X ω) (C ω) < u} ≤ Ly * (v - u))
    (hLipNegT : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -min (X ω) (C ω) < v} - P.real {ω | -min (X ω) (C ω) < u} ≤ Ly * (v - u))
    (hLipNegL : ∀ u v, u ∈ Set.Icc (-τ) (-a) → v ∈ Set.Icc (-τ) (-a) → u ≤ v →
      P.real {ω | -L ω < v} - P.real {ω | -L ω < u} ≤ Ly * (v - u))
    (hA3C : ∀ s t, a ≤ s → s ≤ t → t ≤ τ →
      P.real {ω | L ω < min (X ω) (C ω) ∧ s < min (X ω) (C ω) ∧ min (X ω) (C ω) ≤ t ∧
        (!(decide (X ω < C ω))) = true} =
      ∫ u in s..t, ltrcAtRiskProb L (fun ω ↦ min (X ω) (C ω)) P u * hazC u)
    (hEarlyC : P.real {ω | L ω < min (X ω) (C ω) ∧ min (X ω) (C ω) ≤ a ∧
      (!(decide (X ω < C ω))) = true} = 0)
    (hA3Rev : ∀ s t, -τ ≤ s → s ≤ t → t ≤ -a →
      P.real {ω | -min (X ω) (C ω) < -L ω ∧ s < -L ω ∧ -L ω ≤ t ∧ (true : Bool) = true} =
      ∫ u in s..t, ltrcAtRiskProb (fun ω ↦ -min (X ω) (C ω)) (fun ω ↦ -L ω) P u * hazRev u)
    (hEarlyRev : P.real {ω | -min (X ω) (C ω) < -L ω ∧ -L ω ≤ -τ ∧
      (true : Bool) = true} = 0)
    (hW_eq : ∀ x ∈ Set.Icc a τ,
      ltrcWindowSurvival a hazC x * ltrcWindowSurvival (-τ) hazRev (-x) = ltrcWeightFun L C P x)
    {r : ℕ} {h : (Fin (r + 1) → ℝ) → ℝ}
    (hh_meas : Measurable h) (hh_sym : IsSymmetricKernel h)
    {Mh : ℝ} (hh_supp : ∀ u : Fin (r + 1) → ℝ, (∃ i, u i ∉ Set.Icc a τ) → h u = 0)
    (hh_bd : ∀ u, |h u| ≤ Mh) :
    let T : Ω → ℝ := fun ω ↦ min (X ω) (C ω)
    let δ : Ω → Bool := fun ω ↦ decide (X ω < C ω)
    let W : ℝ → ℝ := ltrcWeightFun L C P
    let What : ∀ n : ℕ, (Fin n → Ω) → ℝ → ℝ := fun n ↦ ltrcProductWeightEst (n := n) L T δ
    let K : (Fin (r + 1) → Ω) → ℝ := ltrcIPCWKernel L T δ W h
    let θ : ℝ := ∫ u : Fin (r + 1) → ℝ, h u
      ∂(Measure.pi fun _ : Fin (r + 1) ↦ P.map X)
    let η : Ω → ℝ → ℝ := ltrcProductWeightInfluence L T P δ hazC hazRev a τ
    let ψ : Ω → ℝ := ltrcIPCWInfluence L T δ P W η h
    let σ_sq : ℝ := ltrcIPCWAsympVar L T δ P W η h
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
        {z : Fin n → Ω | ε ≤ |√(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ) -
          (√(n : ℝ))⁻¹ * ∑ k : Fin n, ((r + 1 : ℝ) * (uStatProj1 P K (z k) + ψ (z k)))|})
      atTop (𝓝 0)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → Ω) ↦
          √(n : ℝ) * (ltrcIPCWUStatistic L T δ (What n) h z - θ))
        atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ P)
        (gaussianReal 0 (NNReal.mk ((r + 1 : ℝ) ^ 2 * σ_sq)
          (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)))) := by
  let M : Ω → Unit := fun _ ↦ ()
  let h' : (Fin (r + 1) → ℝ × Unit) → ℝ := fun u ↦ h (fun i ↦ (u i).1)
  have hM : Measurable M := measurable_const
  have hIndep' : IndepFun (fun ω ↦ (X ω, M ω)) (fun ω ↦ (C ω, L ω)) P := by
    have hcomp : (fun ω ↦ (X ω, M ω)) = (fun x : ℝ ↦ (x, ())) ∘ X := rfl
    rw [hcomp]
    exact hIndep.comp (measurable_id.prodMk measurable_const) measurable_id
  have hh'_meas : Measurable h' :=
    hh_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hh'_sym : IsSymmetricKernel h' := fun e u ↦ hh_sym e (fun i ↦ (u i).1)
  have hh'_supp : ∀ u : Fin (r + 1) → ℝ × Unit, (∃ i, (u i).1 ∉ Set.Icc a τ) → h' u = 0 :=
    fun u hu ↦ hh_supp (fun i ↦ (u i).1) hu
  have hh'_bd : ∀ u : Fin (r + 1) → ℝ × Unit, |h' u| ≤ Mh :=
    fun u ↦ hh_bd (fun i ↦ (u i).1)
  exact unmarked_ipcw_clt_transport hX hh_meas
    (ltrc_marked_ipcw_productWeight_clt hX hM hCL hIndep' hw_pos
      haτ hcW hcC hcL hLy hw_lb hhazC_meas hhazRev_meas hhazC_bd hhazRev_bd
      hyC_lb hyRev_lb hLipL hLipT hLipNegT hLipNegL hA3C hEarlyC hA3Rev hEarlyRev hW_eq
      hh'_meas hh'_sym hh'_supp hh'_bd)

end ProductWeightCLT

end ProbabilityTheory
