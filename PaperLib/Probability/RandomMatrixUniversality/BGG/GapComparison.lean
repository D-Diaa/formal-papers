module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LindebergSwap

import PaperLib.Probability.RandomMatrixUniversality.BGG.GapComparisonStep
import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

/-!
# Four-Moment Green-Function Comparison for Bulk Eigenvalue Gaps

Compares fixed-index bulk `m`-gap expectations of any real symmetric asymptotic generalized Wigner
ensemble with uniform finite moments against a short-time (`t₀ = N^{-1/10}`) Ornstein--Uhlenbeck
flow `ouFlowEntryMeasure N t₀` via:

1. Truncation and recentering of both `H` and `H_{t₀}` at radius `R = N^{-1/2 + δ}`
   (`δ = τ / 200`), keeping every Lindeberg hybrid uniformly bounded and rigid.
2. Deterministic smoothing to `smoothedGapFunctional` at scale `η = N^{-1 - 10 τ}`
   (via `GapSmoothing.exists_deterministic_smoothing_error`).
3. Coordinate-by-coordinate Lindeberg telescoping with order-4 Taylor expansion off the diagonal
   and order-2 on the diagonal, controlled uniformly by rank-2 resolvent perturbation and vertical
   Ward monotonicity from `η_min = N^{-1 + τ}` down to `η = N^{-1 - 10 τ}`.

## Main declaration

* `ProbabilityTheory.exists_ou_matched_gap_comparison`: parameter-uniform `C N^{-4 τ}` comparison
  between any real symmetric asymptotic generalized Wigner ensemble and its matched OU flow at time
  `t₀ = N^{-1/10}`, together with the full trajectory sub-Gaussian and Wigner properties of the
  matched base ensemble `μ₀`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 3. Full product-space Lindeberg comparison and main OU-matching theorem -/

section MainComparison

private lemma exists_hybrid_lindeberg_comparison {c₁ c₂ c₃ C_match M_ν M_μ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCmatch : 0 < C_match)
    (hMν : 0 < M_ν) (_hMμ : 0 < M_μ)
    {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO_cd : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    {k : ℕ} (hk_ge6 : 6 ≤ k)
    (hkm4_δ : 9 ≤ ((k - 4 : ℕ) : ℝ) * (τ / 200))
    (hkm1_δ : 10 ≤ ((k - 1 : ℕ) : ℝ) * (τ / 200)) :
    ∃ (N_lin : ℕ) (C_lin : ℝ), 0 < C_lin ∧
      ∀ {N : ℕ}, N_lin ≤ N →
        ∀ (ν μ_t₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ p, IsProbabilityMeasure (ν p)] [∀ p, IsProbabilityMeasure (μ_t₀ p)],
        (∀ p, ∫ y, y ∂(ν p) = 0) →
        (∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p)) →
        (∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) k (ν p)) →
        (∀ p, ∫ y, |Real.sqrt N * y| ^ k ∂(ν p) ≤ M_ν) →
        (∀ p, ∫ y, y ∂(μ_t₀ p) = 0) →
        (∀ p, p.1.1 ≠ p.1.2 → (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t₀ p)) →
        (∀ p, ∫ y, y ^ 2 ∂(μ_t₀ p) ≤ (3 * c₂ + 2) / (N : ℝ)) →
        (∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) k (μ_t₀ p)) →
        (∀ p, ∫ y, |Real.sqrt N * y| ^ k ∂(μ_t₀ p) ≤ M_μ) →
        (let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ));
          (∀ p, p.1.1 ≠ p.1.2 →
            (∫ y, y ^ 2 ∂(μ_t₀ p) = ∫ y, y ^ 2 ∂(ν p)) ∧
            (∫ y, y ^ 3 ∂(μ_t₀ p) = ∫ y, y ^ 3 ∂(ν p)) ∧
            |∫ y, y ^ 4 ∂(μ_t₀ p) - ∫ y, y ^ 4 ∂(ν p)| ≤ C_match * t₀ / (N : ℝ) ^ 2) ∧
          (∀ p, p.1.1 = p.1.2 →
            |∫ y, y ^ 2 ∂(μ_t₀ p) - ∫ y, y ^ 2 ∂(ν p)| ≤ 2 * t₀ / (N : ℝ))) →
        ∀ (i : Fin N),
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
          (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          (him : i.val + 1 + m ≤ N) →
          |(∫ x, bulkGapObservable O i him ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
              ∂(Measure.pi ν)) -
           (∫ x, bulkGapObservable O i him ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
              ∂(Measure.pi μ_t₀))| ≤
            C_lin * (N : ℝ) ^ (-4 * τ) := by
  set δ : ℝ := τ / 200
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < τ / 160 := by dsimp only [δ]; linarith
  set M_all : ℝ := max M_ν M_μ
  have hM_max_pos : 0 < M_all := lt_of_lt_of_le hMν (le_max_left _ _)
  obtain ⟨M_O, hMO_pos, L_O, hLO_pos, hO_bd, hO_lip⟩ :=
    exists_bound_and_lipschitz_of_contDiff_hasCompactSupport hO_cd hO_supp
  obtain ⟨R_O1, C_O, hRO1_pos, hCO_pos, _, hmp_bds⟩ :=
    exists_mixedPartial_gapTestFn_bounds hO_cd hO_supp
  obtain ⟨R_O2, C_d, hRO2_pos, hCd_pos, hderiv_bd⟩ :=
    exists_iteratedDeriv_smoothedGapFunctional_bound hO_cd hO_supp 5
  obtain ⟨N_sm, C_sm, hCsm_pos, hsm_bd⟩ :=
    exists_deterministic_smoothing_error hO_cd hO_supp hκ' hτ_pos (by linarith)
      (by positivity : (0 : ℝ) < 10 * τ) (by linarith : 10 * τ ≤ 1 / 4)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  obtain ⟨N_rig, hrig_all⟩ := eigenvalue_rigidity_of_bounded_pi
    (c₁ := c₁ / 12) (c₂ := 3 * c₂ + 3) (c₃ := c₃ + 5) (C_R := 2) (δ := δ) (τ := τ) (D := 20)
    (by positivity) (by linarith) (by linarith) (by norm_num) hδ_pos.le hτ_pos
    (by linarith) hδ_lt (by norm_num)
  set C_tr : ℝ := 4 ^ 4 * (5 : ℝ) * (M_all + 1) ^ 4
  have hCtr_pos : 0 < C_tr := by positivity
  set ρ_min : ℝ := (2 * Real.pi)⁻¹ * Real.sqrt (κ' / 4)
  have hρmin_pos : 0 < ρ_min := by have := hκ'.1; positivity
  obtain ⟨N_1, hN_1⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 5 * τ) (by positivity)
    (max (max R_O1 R_O2 / ρ_min) 1)
  obtain ⟨N_2, hN_2⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 - 5 * τ) (by linarith) 12
  obtain ⟨N_3, hN_3⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 2 - δ) (by linarith) 48
  obtain ⟨N_4, hN_4⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := (6 : ℝ)) (by norm_num)
    (max (24 * C_tr / c₁) (2 * C_tr + 1))
  obtain ⟨N_5, hN_5⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := τ / 2) (by positivity) (1 + 2 / τ)
  set C_diag : ℝ := 2 * C_d * (3 * 24 ^ 2 + 4 * (3 * c₂ + 3) * 24 ^ 3)
  set C_off : ℝ := 2 * C_d * (24 ^ 2 + 24 ^ 3 + (C_match + 1) * 24 ^ 4 +
    64 * (M_all + 2) * 24 ^ 5)
  set C_lin : ℝ :=
    2 * (2 * M_O * M_all + 2 * L_O * M_all) +
    2 * (C_sm + M_O + 2 * C_O) + (4 * C_O + C_diag + C_off)
  refine ⟨max 4 (max N_sm (max N_rig (max N_1 (max N_2 (max N_3 (max N_4 N_5)))))),
    C_lin, by positivity, ?_⟩
  intro N hN ν μ_t₀ _ _ hν_mean hν_lo hν_hi hν_row hν_lp hν_mom
    hμ_mean hμ_lo hμ_hi hμ_lp hμ_mom hmatch i hi_lo hi_hi him
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 4) ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN_ge1
  have hN_r1 := (le_max_right _ _).trans hN
  have hN_sm : N_sm ≤ N := (le_max_left _ _).trans hN_r1
  have hN_r2 := (le_max_right _ _).trans hN_r1
  have hN_rig : N_rig ≤ N := (le_max_left _ _).trans hN_r2
  have hN_r3 := (le_max_right _ _).trans hN_r2
  have hN_1' : N_1 ≤ N := (le_max_left _ _).trans hN_r3
  have hN_r4 := (le_max_right _ _).trans hN_r3
  have hN_2' : N_2 ≤ N := (le_max_left _ _).trans hN_r4
  have hN_r5 := (le_max_right _ _).trans hN_r4
  have hN_3' : N_3 ≤ N := (le_max_left _ _).trans hN_r5
  have hN_r6 := (le_max_right _ _).trans hN_r5
  have hN_4' : N_4 ≤ N := (le_max_left _ _).trans hN_r6
  have hN_5' : N_5 ≤ N := (le_max_right _ _).trans hN_r6
  set K : ℝ := (N : ℝ) ^ δ
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow hN_ge1 hδ_pos.le
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  set R : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hN_pos _
  have hR_eq : K / Real.sqrt N = R := by
    dsimp only [R, K]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos]; congr 1; ring
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have ht₀_le1 : t₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  set L₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 5 * τ)
  set η : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 10 * τ)
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hN_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  set γ := semicircleClassicalLocation N i.rev
  set s := (N : ℝ) * stdSemicircleDensity γ
  have hρ_lo : ρ_min ≤ stdSemicircleDensity γ := stdSemicircleDensity_bulk_lo hN1 hκ' hi_lo hi_hi
  have hρ_le1 : stdSemicircleDensity γ ≤ 1 := by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - γ ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg γ])
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - γ ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (Real.pi)⁻¹ := by field_simp [Real.pi_pos.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hs_pos : 0 < s := mul_pos hN_pos (lt_of_lt_of_le hρmin_pos hρ_lo)
  have hNL0_eq : (N : ℝ) * L₀ = (N : ℝ) ^ (5 * τ) := by
    dsimp only [L₀]; rw [← Real.rpow_one_add' hN_pos.le (by linarith)]; congr 1; ring
  have hRL (R_b : ℝ) (hR_le : R_b ≤ max R_O1 R_O2) : R_b / s ≤ L₀ := by
    have h1 : max R_O1 R_O2 / ρ_min ≤ (N : ℝ) ^ (5 * τ) := (le_max_left _ _).trans (hN_1 N hN_1')
    rw [div_le_iff₀ hs_pos]
    calc R_b ≤ max R_O1 R_O2 := hR_le
      _ = (max R_O1 R_O2 / ρ_min) * ρ_min := by field_simp [hρmin_pos.ne']
      _ ≤ (N : ℝ) ^ (5 * τ) * stdSemicircleDensity γ :=
          mul_le_mul h1 hρ_lo hρmin_pos.le (by positivity)
      _ = L₀ * s := by rw [← hNL0_eq]; dsimp only [s]; ring
  have hRL1 : R_O1 / s ≤ L₀ := hRL R_O1 (le_max_left _ _)
  have hRL2 : R_O2 / s ≤ L₀ := hRL R_O2 (le_max_right _ _)
  have h3L_le1 : 3 * L₀ ≤ 1 := by
    have h1 : (12 : ℝ) ≤ (N : ℝ) ^ (1 - 5 * τ) := hN_2 N hN_2'
    have hinv : L₀ = ((N : ℝ) ^ (1 - 5 * τ))⁻¹ := by
      dsimp only [L₀]; rw [← Real.rpow_neg hN_pos.le]; congr 1; ring
    rw [hinv, mul_inv_le_iff₀ (by positivity)]; linarith only [h1]
  have h1_sL0 : 1 + s * L₀ ≤ 2 * (N : ℝ) ^ (5 * τ) := by
    have hge1 : (1 : ℝ) ≤ (N : ℝ) ^ (5 * τ) := Real.one_le_rpow hN_ge1 (by positivity)
    have hle : s * L₀ ≤ (N : ℝ) * L₀ :=
      mul_le_mul_of_nonneg_right (by dsimp only [s]; nlinarith only [hρ_le1, hN_pos]) hL₀_pos.le
    rw [hNL0_eq] at hle; linarith only [hge1, hle]
  obtain ⟨_, hint_mp, hL1_mp, _⟩ := hmp_bds i hL₀_pos hs_pos hRL1
  set F_obs : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} → ℝ := bulkGapObservable O i him
  have hF_cont : Continuous F_obs := continuous_bulkGapObservable hO_cd.continuous i him
  obtain ⟨hF_bd, hF_lip⟩ := bulkGapObservable_bound_and_lipschitz hLO_pos.le hO_bd hO_lip i him
  set G_sm : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
    fun x ↦ smoothedGapFunctional O i L₀ η (symMatrixOfUpper x)
  have hG_cont : Continuous G_sm :=
    continuous_smoothedGapFunctional_symMatrixOfUpper hO_cd i hη_pos hint_mp
  have hG_bd (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
      |G_sm x| ≤ 2 * C_O * (N : ℝ) ^ (5 * τ) :=
    (abs_smoothedGapFunctional_le hO_cd i hη_pos hint_mp (isHermitian_symMatrixOfUpper x)).trans
      (hL1_mp.trans (by have := mul_le_mul_of_nonneg_left h1_sL0 hCO_pos.le; linarith))
  set ν_tr : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (ν p).map (truncCentered R (ν p))
  set μ_tr : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (μ_t₀ p).map (truncCentered R (μ_t₀ p))
  have : ∀ p, IsProbabilityMeasure (ν_tr p) := fun _ ↦ inferInstance
  have : ∀ p, IsProbabilityMeasure (μ_tr p) := fun _ ↦ inferInstance
  have hK_km4 : (N : ℝ) ^ (9 : ℝ) ≤ K ^ (k - 4) := by
    dsimp only [K]
    rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (k - 4), ← Real.rpow_mul hN_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hkm4_δ
  have hK_km1 : (N : ℝ) ^ (10 : ℝ) ≤ K ^ (k - 1) := by
    dsimp only [K]
    rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (k - 1), ← Real.rpow_mul hN_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hkm1_δ
  have hK_k : (N : ℝ) ^ (10 : ℝ) ≤ K ^ k :=
    hK_km1.trans (pow_le_pow_right₀ hK_ge1 (Nat.sub_le k 1))
  have hF_comp_cont : Continuous fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ :=
    hF_cont.comp (continuous_symMatrixOfUpper_hermitian N)
  have hm8_le : (N : ℝ) ^ (-(8 : ℝ)) ≤ (N : ℝ) ^ (-4 * τ) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
  have hN2_div_N10 : (N : ℝ) ^ 2 / (N : ℝ) ^ (10 : ℝ) = (N : ℝ) ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]; congr 1; norm_num
  -- 1. Truncation errors
  have htrunc_err (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mean : ∀ p, ∫ y, y ∂(α p) = 0)
      (hα_lp : ∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) k (α p))
      (hα_mom : ∀ p, ∫ y, |Real.sqrt N * y| ^ k ∂(α p) ≤ M_all) :
      |∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi α) -
       ∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
          ∂(Measure.pi fun p ↦ (α p).map (truncCentered R (α p)))| ≤
        (2 * M_O * M_all + 2 * L_O * M_all) * (N : ℝ) ^ (-4 * τ) := by
    have hmp := measurePreserving_pi_map_coord α (fun p ↦ truncCentered R (α p))
      (fun p ↦ measurable_truncCentered R (α p))
    have hrew : ∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
        ∂(Measure.pi fun p ↦ (α p).map (truncCentered R (α p))) =
        ∫ x, F_obs ⟨truncSymMatrix (K / Real.sqrt N) α x,
          isHermitian_truncSymMatrix (K / Real.sqrt N) α x⟩ ∂(Measure.pi α) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hF_comp_cont.aestronglyMeasurable,
        hR_eq]
      exact integral_congr_ae (.of_forall fun x ↦ by simp only [truncSymMatrix_def])
    rw [hrew]
    have h1 := abs_integral_sub_truncSymMatrix_le hN1 (le_trans (by decide : 1 ≤ 6) hk_ge6) α hK_pos
      hMO_pos.le (by positivity : 0 ≤ 2 * L_O * (N : ℝ) ^ 2) hα_mean hα_lp hα_mom
      hF_cont hF_bd hF_lip
    have hdiv1 : (N : ℝ) ^ 2 / K ^ k ≤ (N : ℝ) ^ (-4 * τ) :=
      ((div_le_div_of_nonneg_left (by positivity) (by positivity) hK_k).trans_eq
        hN2_div_N10).trans hm8_le
    have hdiv2 : (N : ℝ) ^ 2 / (Real.sqrt N * K ^ (k - 1)) ≤ (N : ℝ) ^ (-4 * τ) := by
      have hden : (N : ℝ) ^ (10 : ℝ) ≤ Real.sqrt N * K ^ (k - 1) := by
        simpa only [one_mul] using mul_le_mul hsqN_ge1 hK_km1 (by positivity) (by positivity)
      exact ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
        hN2_div_N10).trans hm8_le
    have hA : (N : ℝ) ^ 2 * (M_all / K ^ k) ≤ M_all * (N : ℝ) ^ (-4 * τ) := by
      rw [show (N : ℝ) ^ 2 * (M_all / K ^ k) = M_all * ((N : ℝ) ^ 2 / K ^ k) by ring]
      exact mul_le_mul_of_nonneg_left hdiv1 hM_max_pos.le
    have hB : 2 * L_O * (N : ℝ) ^ 2 * (M_all / (Real.sqrt N * K ^ (k - 1))) ≤
        2 * L_O * M_all * (N : ℝ) ^ (-4 * τ) := by
      rw [show 2 * L_O * (N : ℝ) ^ 2 * (M_all / (Real.sqrt N * K ^ (k - 1))) =
        2 * L_O * M_all * ((N : ℝ) ^ 2 / (Real.sqrt N * K ^ (k - 1))) by ring]
      exact mul_le_mul_of_nonneg_left hdiv2 (by positivity)
    have hA' : 2 * M_O * ((N : ℝ) ^ 2 * (M_all / K ^ k)) ≤
        2 * M_O * (M_all * (N : ℝ) ^ (-4 * τ)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    linarith only [h1, hA', hB]
  have htr_ν := htrunc_err ν hν_mean hν_lp fun p ↦ (hν_mom p).trans (le_max_left _ _)
  have htr_μ := htrunc_err μ_t₀ hμ_mean hμ_lp fun p ↦ (hμ_mom p).trans (le_max_right _ _)
  -- Moment shifts and threshold inequalities
  have htr_mom_shift (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mean : ∀ p, ∫ y, y ∂(α p) = 0)
      (hα_lp : ∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) k (α p))
      (hα_mom : ∀ p, ∫ y, |Real.sqrt N * y| ^ k ∂(α p) ≤ M_all)
      (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (j : ℕ) (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
      |∫ r, r ^ j ∂((α p).map (truncCentered R (α p))) - ∫ y, y ^ j ∂(α p)| ≤
        C_tr * (N : ℝ) ^ (-(9 : ℝ)) := by
    rw [integral_map (measurable_truncCentered R (α p)).aemeasurable
      (continuous_pow j).aestronglyMeasurable, ← hR_eq]
    have h1 := abs_integral_pow_sub_truncCentered_pow_le hN1 hj2
      ((Nat.add_le_add_right hj4 1).trans (le_trans (by decide : 5 ≤ 6) hk_ge6)) hK_ge1
      hM_max_pos.le (hα_mean p) (hα_lp p) (hα_mom p)
    have hpow_le : (N : ℝ) ^ (9 : ℝ) ≤ K ^ (k - j) :=
      hK_km4.trans (pow_le_pow_right₀ hK_ge1 (Nat.sub_le_sub_left hj4 k))
    have hnum_le : 4 ^ j * (j + 1 : ℝ) * (M_all + 1) ^ j ≤ C_tr := by
      dsimp only [C_tr]
      have h4 : (4 : ℝ) ^ j ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
      have hj5 : (j + 1 : ℝ) ≤ 5 := by exact_mod_cast (Nat.add_le_add_right hj4 1)
      have hM4 : (M_all + 1) ^ j ≤ (M_all + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith only [hM_max_pos]) hj4
      gcongr
    calc |∫ y, truncCentered (K / Real.sqrt N) (α p) y ^ j ∂(α p) - ∫ y, y ^ j ∂(α p)|
        ≤ (4 ^ j * (j + 1 : ℝ) * (M_all + 1) ^ j) / K ^ (k - j) := h1
      _ ≤ C_tr / (N : ℝ) ^ (9 : ℝ) :=
          div_le_div₀ hCtr_pos.le hnum_le (by positivity) hpow_le
      _ = C_tr * (N : ℝ) ^ (-(9 : ℝ)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]
  have h2Ctr_N9 : 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ (N : ℝ) ^ (-(3 : ℝ)) := by
    have h4 : 2 * C_tr + 1 ≤ (N : ℝ) ^ (6 : ℝ) := (le_max_right _ _).trans (hN_4 N hN_4')
    calc 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ))
        ≤ (N : ℝ) ^ (6 : ℝ) * (N : ℝ) ^ (-(9 : ℝ)) := by gcongr; linarith only [h4]
      _ = (N : ℝ) ^ (-(3 : ℝ)) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hCtr_c1 : C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ (c₁ / 24) / (N : ℝ) ^ 2 := by
    have h4 : 24 * C_tr / c₁ ≤ (N : ℝ) ^ (6 : ℝ) := (le_max_left _ _).trans (hN_4 N hN_4')
    have h4' : 24 * C_tr / c₁ ≤ (N : ℝ) ^ (7 : ℝ) :=
      h4.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    have hmul : (N : ℝ) ^ (-(9 : ℝ)) * (N : ℝ) ^ 2 = ((N : ℝ) ^ (7 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]
      congr 1; norm_num
    rw [mul_assoc, hmul, mul_inv_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h4' hc₁.le
    rw [mul_div_cancel₀ _ hc₁.ne'] at this; linarith only [this]
  have hCtr_1 : C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ 1 / (N : ℝ) ^ 2 := by
    have h32 : (N : ℝ) ^ (-(3 : ℝ)) ≤ 1 / (N : ℝ) ^ 2 := by
      rw [one_div, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    linarith only [h2Ctr_N9, h32, mul_nonneg hCtr_pos.le (Real.rpow_nonneg hN_pos.le (-(9 : ℝ)))]
  have hM_le_K : M_all ≤ K ^ (k - 1) := by
    have h4 : 2 * C_tr + 1 ≤ (N : ℝ) ^ (6 : ℝ) := (le_max_right _ _).trans (hN_4 N hN_4')
    have hM_Ctr : M_all ≤ C_tr := by
      dsimp only [C_tr]
      have h1 : M_all + 1 ≤ (M_all + 1) ^ 4 := by
        calc M_all + 1 = (M_all + 1) ^ 1 := (pow_one _).symm
          _ ≤ (M_all + 1) ^ 4 := pow_le_pow_right₀ (by linarith only [hM_max_pos]) (by norm_num)
      linarith only [h1, hM_max_pos]
    have hN610 : (N : ℝ) ^ (6 : ℝ) ≤ (N : ℝ) ^ (10 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    linarith only [h4, hM_Ctr, hN610, hK_km1, hCtr_pos]
  have hvar_shift_ν (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      |∫ r, r ^ 2 ∂(ν_tr p) - ∫ y, y ^ 2 ∂(ν p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)) :=
    htr_mom_shift ν hν_mean hν_lp (fun q ↦ (hν_mom q).trans (le_max_left _ _)) p 2 le_rfl (by omega)
  have hvar_shift_μ (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      |∫ r, r ^ 2 ∂(μ_tr p) - ∫ y, y ^ 2 ∂(μ_t₀ p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)) :=
    htr_mom_shift μ_t₀ hμ_mean hμ_lp
      (fun q ↦ (hμ_mom q).trans (le_max_right _ _)) p 2 le_rfl (by omega)
  have hhyb_rig (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mem : ∀ p, α p = ν_tr p ∨ α p = μ_tr p) :=
    hybrid_rigidity_and_resolvent_bound hN1 hc₁ hc₂ hτ_pos hτ_le hR_pos (hrig_all N hN_rig)
      ν μ_t₀ hν_lo hν_hi hν_row hμ_lo hμ_hi
      (fun p hne ↦ (hmatch.1 p hne).1)
      (fun p heq ↦ (hmatch.2 p heq).trans
        (div_le_div_of_nonneg_right (by linarith only [ht₀_le1]) hN_pos.le))
      hvar_shift_ν hvar_shift_μ hCtr_c1 hCtr_1 α hα_mem
  -- 2. Smoothing errors at `ν_tr` and `μ_tr`
  have hsmooth_err (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mem : ∀ p, α p = ν_tr p ∨ α p = μ_tr p) :
      |∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi α) -
       ∫ x, G_sm x ∂(Measure.pi α)| ≤ (C_sm + M_O + 2 * C_O) * (N : ℝ) ^ (-4 * τ) := by
    obtain ⟨Ω_rig, hΩ_meas, hΩ_prob, hΩ_all⟩ := hhyb_rig α hα_mem
    have hint_F : Integrable (fun x ↦ F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩)
        (Measure.pi α) :=
      Integrable.of_bound
        (hF_cont.comp (continuous_symMatrixOfUpper_hermitian N)).aestronglyMeasurable M_O
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd _)
    have hint_G : Integrable G_sm (Measure.pi α) :=
      Integrable.of_bound hG_cont.aestronglyMeasurable (2 * C_O * (N : ℝ) ^ (5 * τ))
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hG_bd x)
    have hlog_le : 1 + Real.log (N : ℝ) ≤ (N : ℝ) ^ τ := by
      have h1 : 1 + 2 / τ ≤ (N : ℝ) ^ (τ / 2) := hN_5 N hN_5'
      have h2 := Real.log_le_rpow_div hN_pos.le (by positivity : 0 < τ / 2)
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 2) := Real.one_le_rpow hN_ge1 (by positivity)
      have h4 : (N : ℝ) ^ (τ / 2) / (τ / 2) = (2 / τ) * (N : ℝ) ^ (τ / 2) := by ring
      have h5 : (N : ℝ) ^ (τ / 2) * (N : ℝ) ^ (τ / 2) = (N : ℝ) ^ τ := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc 1 + Real.log (N : ℝ)
          ≤ 1 + (N : ℝ) ^ (τ / 2) / (τ / 2) := by linarith only [h2]
        _ = 1 + (2 / τ) * (N : ℝ) ^ (τ / 2) := by rw [h4]
        _ ≤ (1 + 2 / τ) * (N : ℝ) ^ (τ / 2) := by nlinarith only [h3]
        _ ≤ (N : ℝ) ^ (τ / 2) * (N : ℝ) ^ (τ / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ τ := h5
    have hsm_N : C_sm * (N : ℝ) ^ (5 * τ - 10 * τ) * (1 + Real.log (N : ℝ)) ≤
        C_sm * (N : ℝ) ^ (-4 * τ) := by
      calc C_sm * (N : ℝ) ^ (5 * τ - 10 * τ) * (1 + Real.log (N : ℝ))
          ≤ C_sm * (N : ℝ) ^ (5 * τ - 10 * τ) * (N : ℝ) ^ τ := by gcongr
        _ = C_sm * ((N : ℝ) ^ (5 * τ - 10 * τ) * (N : ℝ) ^ τ) := by ring
        _ = C_sm * (N : ℝ) ^ (-4 * τ) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hpt (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
        |F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ - G_sm x| ≤
          C_sm * (N : ℝ) ^ (-4 * τ) +
          Ω_rigᶜ.indicator (fun _ ↦ M_O + 2 * C_O * (N : ℝ) ^ (5 * τ)) x := by
      by_cases hx : x ∈ Ω_rig
      · rw [Set.indicator_of_notMem (by simpa using hx), add_zero]
        dsimp only [F_obs]
        rw [bulkGapObservable_def]
        exact (hsm_bd hN_sm i hi_lo hi_hi him (isHermitian_symMatrixOfUpper x)
          (hΩ_all x hx).1).trans hsm_N
      · rw [Set.indicator_of_mem (Set.mem_compl hx)]
        have h1 : |F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ - G_sm x| ≤
            M_O + 2 * C_O * (N : ℝ) ^ (5 * τ) :=
          (abs_sub _ _).trans (add_le_add (hF_bd _) (hG_bd x))
        linarith only [h1, mul_nonneg hCsm_pos.le (Real.rpow_nonneg hN_pos.le (-4 * τ))]
    rw [← integral_sub hint_F hint_G]
    calc |∫ x, (F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ - G_sm x)
            ∂(Measure.pi α)|
        ≤ ∫ x, |F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ - G_sm x|
            ∂(Measure.pi α) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, (C_sm * (N : ℝ) ^ (-4 * τ) +
            Ω_rigᶜ.indicator (fun _ ↦ M_O + 2 * C_O * (N : ℝ) ^ (5 * τ)) x) ∂(Measure.pi α) :=
          integral_mono (hint_F.sub hint_G).abs
            ((integrable_const _).add ((integrable_const _).indicator hΩ_meas.compl)) hpt
      _ = C_sm * (N : ℝ) ^ (-4 * τ) +
            (M_O + 2 * C_O * (N : ℝ) ^ (5 * τ)) * (Measure.pi α).real Ω_rigᶜ := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hΩ_meas.compl),
            integral_const, probReal_univ, one_smul,
            integral_indicator_const _ hΩ_meas.compl, smul_eq_mul,
            mul_comm ((Measure.pi α).real Ω_rigᶜ)]
      _ ≤ C_sm * (N : ℝ) ^ (-4 * τ) +
            (M_O + 2 * C_O * (N : ℝ) ^ (5 * τ)) * (N : ℝ) ^ (-(20 : ℝ)) := by gcongr
      _ ≤ (C_sm + M_O + 2 * C_O) * (N : ℝ) ^ (-4 * τ) := by
          have h20 : (N : ℝ) ^ (-(20 : ℝ)) ≤ (N : ℝ) ^ (-4 * τ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
          have h520 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (-(20 : ℝ)) ≤ (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_add hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
          have hA := mul_le_mul_of_nonneg_left h20 hMO_pos.le
          have hB := mul_le_mul_of_nonneg_left h520 (by positivity : (0 : ℝ) ≤ 2 * C_O)
          linarith only [hA, hB]
  have hsm_ν := hsmooth_err ν_tr (fun _ ↦ Or.inl rfl)
  have hsm_μ := hsmooth_err μ_tr (fun _ ↦ Or.inr rfl)
  -- 3. Lindeberg telescoping between `ν_tr` and `μ_tr`
  have hlind : |∫ x, G_sm x ∂(Measure.pi ν_tr) - ∫ x, G_sm x ∂(Measure.pi μ_tr)| ≤
      (4 * C_O + C_diag + C_off) * (N : ℝ) ^ (-4 * τ) := by
    have htele := telescoping_pi_swap ν_tr μ_tr G_sm
    set e_eq := Fintype.equivFin {ij : Fin N × Fin N // ij.1 ≤ ij.2}
    set hyb : ℕ → {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
      fun r p ↦ if (e_eq p).val < r then μ_tr p else ν_tr p
    have h48R : 48 * R ≤ 1 := by
      have h1 : (48 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) := hN_3 N hN_3'
      dsimp only [R]
      rw [show (-(1 / 2 : ℝ) + δ) = -(1 / 2 - δ) by ring, Real.rpow_neg hN_pos.le,
        mul_inv_le_iff₀ (by positivity)]
      linarith only [h1]
    have hstep (r : Fin (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2})) :
        let e := e_eq.symm r
        |∫ x, G_sm x ∂(Measure.pi (hyb r.val)) -
          ∫ x, G_sm x ∂(Measure.pi (Function.update (hyb r.val) e (μ_tr e)))| ≤
          4 * C_O * (N : ℝ) ^ (5 * τ - 20) +
          if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
          else C_off * (N : ℝ) ^ (-2 - 4 * τ) := by
      intro e
      have hα_mem : ∀ p, hyb r.val p = ν_tr p ∨ hyb r.val p = μ_tr p := fun p ↦ by
        dsimp only [hyb]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have : ∀ p, IsProbabilityMeasure (hyb r.val p) := fun p ↦ by
        rcases hα_mem p with h | h <;> rw [h] <;> infer_instance
      obtain ⟨Ω_rig, _, hΩ_prob, hΩ_all⟩ := hhyb_rig (hyb r.val) hα_mem
      have hsupp1 : ∀ᵐ t ∂(ν_tr e), |t| ≤ 2 * R :=
        (ae_map_iff (measurable_truncCentered R (ν e)).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr
            (.of_forall fun y ↦ abs_truncCentered_le hR_pos.le (ν e) y)
      have hsupp2 : ∀ᵐ t ∂(μ_tr e), |t| ≤ 2 * R :=
        (ae_map_iff (measurable_truncCentered R (μ_t₀ e)).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr
            (.of_forall fun y ↦ abs_truncCentered_le hR_pos.le (μ_t₀ e) y)
      have hmean1 : ∫ t, t ∂(ν_tr e) = 0 := by
        change ∫ t, id t ∂_ = 0
        rw [integral_map (measurable_truncCentered R (ν e)).aemeasurable aestronglyMeasurable_id]
        exact integral_truncCentered hR_pos.le (ν e)
      have hmean2 : ∫ t, t ∂(μ_tr e) = 0 := by
        change ∫ t, id t ∂_ = 0
        rw [integral_map (measurable_truncCentered R (μ_t₀ e)).aemeasurable aestronglyMeasurable_id]
        exact integral_truncCentered hR_pos.le (μ_t₀ e)
      have h1N : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith only [hN_ge1]
      have hvar1 : ∫ t, t ^ 2 ∂(ν_tr e) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        have h1 := hν_hi e
        have h2 := (abs_le.mp ((hvar_shift_ν e).trans hCtr_1)).2
        have h3 : c₂ / (N : ℝ) + 1 / (N : ℝ) ≤ (3 * c₂ + 3) / (N : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hc₂_pos]) hN_pos.le
        linarith only [h1, h2, h1N, h3]
      have hvar2 : ∫ t, t ^ 2 ∂(μ_tr e) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        have h1 := hμ_hi e
        have h2 := (abs_le.mp ((hvar_shift_μ e).trans hCtr_1)).2
        have h3 : (3 * c₂ + 2) / (N : ℝ) + 1 / (N : ℝ) = (3 * c₂ + 3) / (N : ℝ) := by ring
        linarith only [h1, h2, h1N, h3]
      have hmom5_1 : ∫ t, |t| ^ 5 ∂(ν_tr e) ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        dsimp only [ν_tr]; rw [← hR_eq]
        exact abs_fifth_moment_truncCentered_le hN1 hk_ge6 hK_ge1 hM_le_K
          (hν_mean e) (hν_lp e) ((hν_mom e).trans (le_max_left _ _))
      have hmom5_2 : ∫ t, |t| ^ 5 ∂(μ_tr e) ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        dsimp only [μ_tr]; rw [← hR_eq]
        exact abs_fifth_moment_truncCentered_le hN1 hk_ge6 hK_ge1 hM_le_K
          (hμ_mean e) (hμ_lp e) ((hμ_mom e).trans (le_max_right _ _))
      have hN3_le_t0 : (N : ℝ) ^ (-(3 : ℝ)) ≤ t₀ / (N : ℝ) ^ 2 := by
        dsimp only [t₀]
        rw [div_eq_mul_inv, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le,
          ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      have hN3_le_t0_N : (N : ℝ) ^ (-(3 : ℝ)) ≤ t₀ / (N : ℝ) :=
        hN3_le_t0.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) hN_pos
          (by nlinarith only [hN_ge1]))
      have hdiag_diff (heq : e.1.1 = e.1.2) :
          |∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e)| ≤ 3 * t₀ / (N : ℝ) := by
        have h1 := hvar_shift_ν e; have h2 := hvar_shift_μ e; have h3 := hmatch.2 e heq
        have hsub : ∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e) =
            (∫ t, t ^ 2 ∂(ν_tr e) - ∫ y, y ^ 2 ∂(ν e)) -
            ((∫ y, y ^ 2 ∂(μ_t₀ e) - ∫ y, y ^ 2 ∂(ν e)) +
              (∫ t, t ^ 2 ∂(μ_tr e) - ∫ y, y ^ 2 ∂(μ_t₀ e))) := by ring
        rw [hsub]
        have htri := (abs_sub (∫ t, t ^ 2 ∂(ν_tr e) - ∫ y, y ^ 2 ∂(ν e))
          ((∫ y, y ^ 2 ∂(μ_t₀ e) - ∫ y, y ^ 2 ∂(ν e)) +
            (∫ t, t ^ 2 ∂(μ_tr e) - ∫ y, y ^ 2 ∂(μ_t₀ e)))).trans
          (add_le_add le_rfl (abs_add_le _ _))
        have hadd : 2 * t₀ / (N : ℝ) + t₀ / (N : ℝ) = 3 * t₀ / (N : ℝ) := by ring
        linarith only [h1, h2, h3, h2Ctr_N9, hN3_le_t0_N, htri, hadd]
      have hoff_diff (hne : e.1.1 ≠ e.1.2) :
          |∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e)| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
          |∫ t, t ^ 3 ∂(ν_tr e) - ∫ t, t ^ 3 ∂(μ_tr e)| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
          |∫ t, t ^ 4 ∂(ν_tr e) - ∫ t, t ^ 4 ∂(μ_tr e)| ≤
            (C_match + 1) * t₀ / (N : ℝ) ^ 2 := by
        obtain ⟨hm2, hm3, hm4⟩ := hmatch.1 e hne
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hvar_shift_ν e; have h2 := hvar_shift_μ e
          have hsub : ∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e) =
              (∫ t, t ^ 2 ∂(ν_tr e) - ∫ y, y ^ 2 ∂(ν e)) -
              (∫ t, t ^ 2 ∂(μ_tr e) - ∫ y, y ^ 2 ∂(μ_t₀ e)) := by rw [hm2]; ring
          rw [hsub]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
        · have h1 := htr_mom_shift ν hν_mean hν_lp (fun q ↦ (hν_mom q).trans (le_max_left _ _))
            e 3 (by omega) (by omega)
          have h2 := htr_mom_shift μ_t₀ hμ_mean hμ_lp
            (fun q ↦ (hμ_mom q).trans (le_max_right _ _)) e 3 (by omega) (by omega)
          have hsub : ∫ t, t ^ 3 ∂(ν_tr e) - ∫ t, t ^ 3 ∂(μ_tr e) =
              (∫ t, t ^ 3 ∂(ν_tr e) - ∫ y, y ^ 3 ∂(ν e)) -
              (∫ t, t ^ 3 ∂(μ_tr e) - ∫ y, y ^ 3 ∂(μ_t₀ e)) := by rw [hm3]; ring
          rw [hsub]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
        · have h1 := htr_mom_shift ν hν_mean hν_lp (fun q ↦ (hν_mom q).trans (le_max_left _ _))
            e 4 (by omega) le_rfl
          have h2 := htr_mom_shift μ_t₀ hμ_mean hμ_lp
            (fun q ↦ (hμ_mom q).trans (le_max_right _ _)) e 4 (by omega) le_rfl
          have hsub : ∫ t, t ^ 4 ∂(ν_tr e) - ∫ t, t ^ 4 ∂(μ_tr e) =
              (∫ t, t ^ 4 ∂(ν_tr e) - ∫ y, y ^ 4 ∂(ν e)) -
              ((∫ y, y ^ 4 ∂(μ_t₀ e) - ∫ y, y ^ 4 ∂(ν e)) +
                (∫ t, t ^ 4 ∂(μ_tr e) - ∫ y, y ^ 4 ∂(μ_t₀ e))) := by ring
          rw [hsub]
          have htri := (abs_sub (∫ t, t ^ 4 ∂(ν_tr e) - ∫ y, y ^ 4 ∂(ν e))
            ((∫ y, y ^ 4 ∂(μ_t₀ e) - ∫ y, y ^ 4 ∂(ν e)) +
              (∫ t, t ^ 4 ∂(μ_tr e) - ∫ y, y ^ 4 ∂(μ_t₀ e)))).trans
            (add_le_add le_rfl (abs_add_le _ _))
          have hadd : C_match * t₀ / (N : ℝ) ^ 2 + t₀ / (N : ℝ) ^ 2 =
              (C_match + 1) * t₀ / (N : ℝ) ^ 2 := by ring
          linarith only [h1, h2, hm4, h2Ctr_N9, hN3_le_t0, htri, hadd]
      exact hybrid_lindeberg_step_bound hN1 hc₂_pos hτ_pos hτ_le hδ_pos rfl hCO_pos hCd_pos
        hCmatch hM_max_pos i
        (fun {_} hA a b i' {_ _ _} hL₀ hη hM hs hR h3 hres ↦
          hderiv_bd hA a b i' (t := 0) hL₀ hη hM hs hR h3 (by simpa using hres))
        hRL2 hs_pos h3L_le1 h1_sL0 h48R h2Ctr_N9
        hG_cont hG_bd (hyb r.val) e (ν_tr e) (μ_tr e) (by dsimp only [hyb, e]; simp)
        hsupp1 hsupp2 hmean1 hmean2 hvar1 hvar2 hmom5_1 hmom5_2 hdiag_diff hoff_diff
        hΩ_prob (fun x hx ↦ (hΩ_all x hx).2)
    have hcard_U : (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1 : Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} ≤ N * N := by
        simpa using Fintype.card_subtype_le (fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2)
      simpa [sq] using (Nat.cast_le (α := ℝ).mpr h1)
    have hcard_diag :
        ((Finset.univ.filter fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
            e.1.1 = e.1.2).card : ℝ) ≤ (N : ℝ) := by
      have h1 : (Finset.univ.filter fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
          e.1.1 = e.1.2).card ≤ (Finset.univ : Finset (Fin N)).card := by
        refine Finset.card_le_card_of_injOn (fun e ↦ e.1.1) (fun _ _ ↦ Finset.mem_univ _) ?_
        intro a ha b hb hab
        exact Subtype.ext (Prod.ext hab
          ((Finset.mem_filter.mp ha).2.symm.trans (hab.trans (Finset.mem_filter.mp hb).2)))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      exact_mod_cast h1
    refine htele.trans ?_
    calc ∑ r : Fin (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2}), _
        ≤ ∑ r : Fin (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2}),
            (4 * C_O * (N : ℝ) ^ (5 * τ - 20) +
              if (e_eq.symm r).1.1 = (e_eq.symm r).1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
              else C_off * (N : ℝ) ^ (-2 - 4 * τ)) := Finset.sum_le_sum fun r _ ↦ hstep r
      _ = ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            (4 * C_O * (N : ℝ) ^ (5 * τ - 20) +
              if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
              else C_off * (N : ℝ) ^ (-2 - 4 * τ)) :=
          Fintype.sum_equiv e_eq.symm _ _ fun _ ↦ rfl
      _ ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            (4 * C_O * (N : ℝ) ^ (5 * τ - 20) +
              (if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ) else 0) +
              C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs <;> linarith only [show 0 ≤ C_diag * (N : ℝ) ^ (-1 - 4 * τ) by positivity,
            show 0 ≤ C_off * (N : ℝ) ^ (-2 - 4 * τ) by positivity]
      _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) *
            (4 * C_O * (N : ℝ) ^ (5 * τ - 20)) +
          ((Finset.univ.filter fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
            e.1.1 = e.1.2).card : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) +
          (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) *
            (C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, Finset.card_univ,
            nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * (4 * C_O * (N : ℝ) ^ (5 * τ - 20)) +
          (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) +
          (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by gcongr
      _ ≤ 4 * C_O * (N : ℝ) ^ (-4 * τ) + C_diag * (N : ℝ) ^ (-4 * τ) +
            C_off * (N : ℝ) ^ (-4 * τ) := by
          have h1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (5 * τ - 20) ≤ (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; linarith only [hτ_le])
          have h2 : (N : ℝ) * (N : ℝ) ^ (-1 - 4 * τ) = (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_one_add' hN_pos.le (by linarith only [hτ_pos, hτ_le])]; congr 1; ring
          have h3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-2 - 4 * τ) = (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
          have hc1 : (N : ℝ) ^ 2 * (4 * C_O * (N : ℝ) ^ (5 * τ - 20)) ≤
              4 * C_O * (N : ℝ) ^ (-4 * τ) := by
            rw [show (N : ℝ) ^ 2 * (4 * C_O * (N : ℝ) ^ (5 * τ - 20)) =
              4 * C_O * ((N : ℝ) ^ 2 * (N : ℝ) ^ (5 * τ - 20)) by ring]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hc2 : (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) =
              C_diag * (N : ℝ) ^ (-4 * τ) := by
            rw [← mul_assoc, mul_comm (N : ℝ) C_diag, mul_assoc, h2]
          have hc3 : (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - 4 * τ)) =
              C_off * (N : ℝ) ^ (-4 * τ) := by
            rw [← mul_assoc, mul_comm ((N : ℝ) ^ 2) C_off, mul_assoc, h3]
          linarith only [hc1, hc2, hc3]
      _ = (4 * C_O + C_diag + C_off) * (N : ℝ) ^ (-4 * τ) := by ring
  -- Combine all 5 pieces by the triangle inequality
  have h5 :
      (∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi ν)) -
      (∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi μ_t₀)) =
      ((∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi ν)) -
        (∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi ν_tr))) +
      ((∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi ν_tr)) -
        (∫ x, G_sm x ∂(Measure.pi ν_tr))) +
      ((∫ x, G_sm x ∂(Measure.pi ν_tr)) - (∫ x, G_sm x ∂(Measure.pi μ_tr))) -
      ((∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi μ_tr)) -
        (∫ x, G_sm x ∂(Measure.pi μ_tr))) -
      ((∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi μ_t₀)) -
        (∫ x, F_obs ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ ∂(Measure.pi μ_tr))) := by
    ring
  rw [h5]
  have htri : ∀ a b c d e : ℝ,
      |a + b + c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e ↦ by
    have h1 := (abs_sub (a + b + c - d) e).trans (add_le_add (abs_sub (a + b + c) d) le_rfl)
    have h2 := (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
    linarith only [h1, h2]
  refine (htri _ _ _ _ _).trans ?_
  dsimp only [C_lin]; linarith only [htr_ν, htr_μ, hsm_ν, hsm_μ, hlind]

/-- **Four-moment bulk gap comparison against a short-time matched OU flow**: for any Wigner
parameters `(c₁, c₂, c₃, μ)`, bulk margin `κ' ∈ (0, 1/2)`, smooth compactly supported `m`-gap
observable `O`, and `τ ∈ (0, 1/1000]`, there exist uniform constants `N_cmp`, `C_cmp`, `B₀`,
`C_K` such that for every real symmetric asymptotic generalized Wigner ensemble `(Ω, P, H)` in any
universe `u` with moments bounded by `μ` and every `N ≥ N_cmp`, there is a bounded centered base
product law `μ₀` whose OU flow `H_t` (`0 ≤ t ≤ t₀ = N^{-1/10}`) is uniformly sub-Gaussian (`C_K/N`)
and asymptotically Wigner, and at `t₀ = N^{-1/10}` matches all bulk `m`-gap expectations of `H_N`
within `C_cmp * N^{-4 τ}`. -/
theorem exists_ou_matched_gap_comparison.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    {μ : ℕ → ℝ} (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    {κ' : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2))
    {m : ℕ} {O : (Fin m → ℝ) → ℝ} (hO_cd : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ (N_cmp : ℕ) (C_cmp B₀ C_K : ℝ),
      0 < C_cmp ∧ 0 < B₀ ∧ 0 < C_K ∧
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
        (hW : ∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃),
        (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ) (hN : N_cmp ≤ N),
          let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
          ∃ μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ,
            (∀ p, IsProbabilityMeasure (μ₀ p)) ∧
            (∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) ∧
            (∀ p, ∫ z, z ∂(μ₀ p) = 0) ∧
            (∀ (t : ℝ), 0 ≤ t → t ≤ t₀ →
              let μ_t := fun p ↦ ouFlowEntryMeasure N t p (μ₀ p)
              (∀ p, HasSubgaussianMGF id (Real.toNNReal (C_K / (N : ℝ))) (μ_t p)) ∧
              (∀ p, ∫ y, y ∂(μ_t p) = 0) ∧
              (∀ a b : Fin N, a ≠ b →
                (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t (upperIdx a b))) ∧
              (∀ a b : Fin N,
                ∫ y, y ^ 2 ∂(μ_t (upperIdx a b)) ≤ (3 * c₂ + 2) / (N : ℝ)) ∧
              (∀ a : Fin N,
                |∑ b : Fin N, (∫ y, y ^ 2 ∂(μ_t (upperIdx a b))) - 1| ≤
                  (2 * c₃ + 3 * c₂ + 3) / (N : ℝ))) ∧
            (∀ (i : Fin N),
              κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) →
              (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
              (him : i.val + 1 + m ≤ N) →
              |(∫ s, bulkGapObservable O i him
                  ⟨H N s, (hW N (by omega)).isHermitian s⟩ ∂(P N)) -
               (∫ x, bulkGapObservable O i him
                  ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩
                  ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| ≤
                C_cmp * (N : ℝ) ^ (-4 * τ)) := by
  set δ : ℝ := τ / 200
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set k : ℕ := Nat.ceil (10 / δ) + 1
  have hk_ge : 10 / δ + 1 ≤ (k : ℝ) := by
    dsimp only [k]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (10 / δ)]
  have hk_ge6 : 6 ≤ k := by
    have : (10 : ℝ) / δ ≥ 2000000 := by
      dsimp only [δ]; rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast (show (6 : ℝ) ≤ (k : ℝ) by linarith)
  have hk_ge1 : 1 ≤ k := le_trans (by decide : 1 ≤ 6) hk_ge6
  have hkm1_δ : 10 ≤ ((k - 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_sub hk_ge1, Nat.cast_one]
    have := mul_le_mul_of_nonneg_right (show 10 / δ ≤ (k : ℝ) - 1 by linarith) hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  have hkm4_δ : 9 ≤ ((k - 4 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_sub (le_trans (by decide : 4 ≤ 6) hk_ge6), Nat.cast_ofNat]
    have h2 : 3 * δ ≤ 1 := by dsimp only [δ]; linarith
    have h1 := hkm1_δ; rw [Nat.cast_sub hk_ge1, Nat.cast_one] at h1; linarith
  obtain ⟨B₀, C_K, C_match, _, _, hB₀_pos, hCK_pos, hCmatch_pos, _, _, hmatch_all⟩ :=
    exists_ou_matched_ensemble hc₁ hc₂ hc₃ (hμ 4 (by norm_num))
  set M_ν : ℝ := μ k
  set M_μ : ℝ := 2 * (k.factorial : ℝ) * Real.exp (C_K / 2)
  have hMν_pos : 0 < M_ν := hμ k hk_ge1
  have hMμ_pos : 0 < M_μ := by positivity
  obtain ⟨N_lin, C_lin, hClin_pos, hlin⟩ :=
    exists_hybrid_lindeberg_comparison hc₁ hc₂ hc₃ hCmatch_pos hMν_pos hMμ_pos hκ' hO_cd hO_supp
      hτ_pos hτ_le hk_ge6 hkm4_δ hkm1_δ
  have hmin_pos : 0 < min (1 / 4 : ℝ) (c₁ / 8) := lt_min (by norm_num) (by positivity)
  obtain ⟨N_t₀, hN_t₀⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 10 : ℝ)) (by norm_num)
      (min (1 / 4 : ℝ) (c₁ / 8))⁻¹
  set N_cmp : ℕ := max 1 (max N_lin N_t₀)
  refine ⟨N_cmp, C_lin, B₀, C_K, hClin_pos, hB₀_pos, hCK_pos, ?_⟩
  intro Ω _ P _ H hW hR hM N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_lin : N_lin ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_t₀' : N_t₀ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  have ht₀_le : t₀ ≤ min (1 / 4 : ℝ) (c₁ / 8) := by
    have h1 : (min (1 / 4 : ℝ) (c₁ / 8))⁻¹ ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hN_t₀ N hN_t₀'
    dsimp only [t₀]
    rw [Real.rpow_neg hN_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hN_pos _) hmin_pos).mpr h1
  set ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (P N).map fun s ↦ (H N s p.1.1 p.1.2).re
  have hmarg (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :=
    marginal_moments_of_wigner (hW N hN1) (hR N hN1) p
  have : ∀ p, IsProbabilityMeasure (ν p) := fun p ↦ (hmarg p).1
  have hν_mean : ∀ p, ∫ y, y ∂(ν p) = 0 := fun p ↦ (hmarg p).2.1
  have hν_sq (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      ∫ y, y ^ 2 ∂(ν p) = ∫ s, ‖H N s p.1.1 p.1.2‖ ^ 2 ∂(P N) := (hmarg p).2.2.1
  have hW_unp := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN1)
  have hν_sq_sym (a b : Fin N) :
      ∫ y, y ^ 2 ∂(ν (upperIdx a b)) = ∫ s, ‖H N s a b‖ ^ 2 ∂(P N) := by
    rw [hν_sq (upperIdx a b)]
    rw [upperIdx_def]; split_ifs with hab
    · rfl
    · refine integral_congr_ae (.of_forall fun s ↦ ?_)
      have hh := (hW N hN1).isHermitian s
      have heq : H N s b a = star (H N s a b) := by
        simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hh b) a).symm
      dsimp only; rw [heq, norm_star]
  have hν_lo : ∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p) := fun p hne ↦ by
    rw [hν_sq p]; exact hW_unp.2.2.2.2.2.2.2.2.2.1 p.1.1 p.1.2 hne
  have hν_hi : ∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ) := fun p ↦ by
    rw [hν_sq p]; exact hW_unp.2.2.2.2.2.2.2.2.2.2 p.1.1 p.1.2
  have hν_row : ∀ a : Fin N,
      |∑ b : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx a b))) - 1| ≤ c₃ / (N : ℝ) := fun a ↦ by
    simp_rw [hν_sq_sym a _]; exact hW_unp.2.2.2.2.2.2.2.2.1 a
  have hν_mom_q (q : ℕ) (hq : 1 ≤ q) (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      MemLp (fun y : ℝ ↦ Real.sqrt N * y) q (ν p) ∧
      ∫ y, |Real.sqrt N * y| ^ q ∂(ν p) ≤ μ q := by
    have hMq := ((hasUniformMoments_def H P μ).mp hM q hq).2 N hN1 p.1.1 p.1.2
    obtain ⟨hlp, heq⟩ := (hmarg p).2.2.2 q hMq.1
    exact ⟨hlp, heq.le.trans hMq.2⟩
  have hν_lp4 (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : MemLp id 4 (ν p) := by
    have h1 : MemLp (fun y : ℝ ↦ (Real.sqrt N)⁻¹ * (Real.sqrt N * y)) 4 (ν p) :=
      (hν_mom_q 4 (by norm_num) p).1.const_mul (Real.sqrt N)⁻¹
    refine h1.ae_eq (.of_forall fun y ↦ ?_)
    simp only [id_eq, inv_mul_cancel_left₀ hsqN_pos.ne']
  obtain ⟨μ₀, hμ₀_prob, hμ₀_bd, hμ₀_mean, htraj, hmatch_t₀⟩ :=
    hmatch_all hN1 ht₀_pos ht₀_le ν hν_mean
      (fun p hne ↦ (div_le_div_of_nonneg_left hc₁.le hN_pos (by linarith)).trans (hν_lo p hne))
      (fun p ↦ (hν_hi p).trans (div_le_div_of_nonneg_right (by linarith [hc₁, hc₂]) hN_pos.le))
      hν_row hν_lp4 (fun p ↦ (hν_mom_q 4 (by norm_num) p).2)
  refine ⟨μ₀, hμ₀_prob, hμ₀_bd, hμ₀_mean, fun t ht htt₀ ↦ ?_, fun i hi_lo hi_hi him ↦ ?_⟩
  · obtain ⟨hsg, hm, hlo, hhi, hrow, _, _⟩ := htraj t ht htt₀
    exact ⟨hsg, hm, hlo, hhi, hrow⟩
  · set μ_t₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
      fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)
    have : ∀ p, IsProbabilityMeasure (μ_t₀ p) := fun p ↦ by
      have : IsProbabilityMeasure (μ₀ p) := hμ₀_prob p
      dsimp only [μ_t₀]; rw [ouFlowEntryMeasure_def]; infer_instance
    obtain ⟨hsg, hμ_mean, hμ_lo', hμ_hi', _, _, _⟩ := htraj t₀ ht₀_pos.le le_rfl
    have hμ_lo (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (hne : p.1.1 ≠ p.1.2) :
        (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t₀ p) := by
      have hup : upperIdx p.1.1 p.1.2 = p := by ext <;> simp [upperIdx_def, p.2]
      simpa only [hup] using hμ_lo' p.1.1 p.1.2 hne
    have hμ_hi (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        ∫ y, y ^ 2 ∂(μ_t₀ p) ≤ (3 * c₂ + 2) / (N : ℝ) := by
      have hup : upperIdx p.1.1 p.1.2 = p := by ext <;> simp [upperIdx_def, p.2]
      simpa only [hup] using hμ_hi' p.1.1 p.1.2
    have hμ_momk (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :=
      memLp_and_integral_abs_pow_le_of_hasSubgaussianMGF (k := k) hN1 hCK_pos (hsg p)
    rw [integral_eq_integral_pi_symMatrixOfUpper (hW N hN1) (hR N hN1)
      (continuous_bulkGapObservable hO_cd.continuous i him)]
    exact hlin hN_lin ν μ_t₀ hν_mean hν_lo hν_hi hν_row
      (fun p ↦ (hν_mom_q k hk_ge1 p).1) (fun p ↦ (hν_mom_q k hk_ge1 p).2)
      hμ_mean hμ_lo hμ_hi (fun p ↦ (hμ_momk p).1) (fun p ↦ (hμ_momk p).2)
      ⟨fun p hne ↦ ⟨(hmatch_t₀.1 p hne).2.1, (hmatch_t₀.1 p hne).2.2.1, (hmatch_t₀.1 p hne).2.2.2⟩,
        fun p heq ↦ (hmatch_t₀.2 p heq).2⟩
      i hi_lo hi_hi him

end MainComparison

end ProbabilityTheory
