module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleBootstrap
public import PaperLib.Probability.RandomMatrixUniversality.EdgeWindowAsymptotics
public import PaperLib.Probability.RandomMatrixUniversality.EdgeTraceExpansion

/-!
# Edge Resolvent and Upper-Scale Imaginary-Part Tail Bounds

Under standard Lean axioms, high-probability edge resolvent tail bounds for interpolated complex
Hermitian
Wigner--GUE matrices `M = cos θ • A + sin θ • G`, bridging `LocalSemicircleBootstrap` and
`EdgeWindowAsymptotics` to `EdgeSandwichGoodEvent` and `edgeResolventGood`:

1. `ProbabilityTheory.prob_edgeUpper_im_normTrace_gt_le`: high-probability bound
   `Im (normTrace M (E + i η_edge)) ≤ 10 * N^(-1/3 + 1/240)` on the edge window
   `|E - 2| ≤ C_E * N^(-2/3 + 1/200)`.
2. `ProbabilityTheory.prob_not_mem_edgeResolventGood_le`: high-probability membership in
   `edgeResolventGood N pts (edgeDeltaG N)` for any finite set `pts` of points at imaginary part
   `edgeCmpEta N` in the edge window `|w.re - 2| ≤ C_E * N^(-2/3 + 1/200)`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti.Probability
open scoped Matrix NNReal

namespace ProbabilityTheory

private lemma isHermitian_cos_sin_smul {N : ℕ} {A G : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hG : G.IsHermitian) (θ : ℝ) :
    (Real.cos θ • A + Real.sin θ • G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_trivial, star_trivial, hA.eq, hG.eq]

/-- High-probability upper bound `Im (normTrace M (E + i η_edge)) ≤ 10 * N^(-1/3 + 1/240)`
on the edge window `|E - 2| ≤ C_E * N^(-2/3 + 1/200)` for any interpolated Wigner--GUE matrix
with `R ≤ N^(-1/4)`. -/
theorem prob_edgeUpper_im_normTrace_gt_le
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    {C_E : ℝ} (hCE : 0 ≤ C_E) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ E : ℝ, |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
          P.real {ω | 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) <
            (normTrace (Real.cos θ • A ω + Real.sin θ • G ω)
              ((E : ℂ) + Complex.I * (edgeUpperEta N : ℂ))).im} ≤ (N : ℝ) ^ (-D) := by
  obtain ⟨N_b, hNb1, hb⟩ := prob_not_mem_bootstrapGoodSet_le hc₂ hμ D
  obtain ⟨N_w, hNw1, hw⟩ := edgeUpper_window_bounds hCE
  refine ⟨max N_b N_w, by omega,
    fun N hN Ω _ P _ A G θ R hdata hR E hE ↦ ?_⟩
  have hNge1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  obtain ⟨_, hE1, hE300, hη_lb, hη_ub, _, _, hNηβ, _, _, hI0, _, _⟩ :=
    hw N (by omega) E hE
  have hE310 : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have hnn : 0 ≤ (N : ℝ) ^ (1 / 200 : ℝ) := Real.rpow_nonneg hNpos.le _
    linarith
  have hη_lb' : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ edgeUpperEta N := by
    rwa [rigidityEta_def] at hη_lb
  have hboot := hb N (by omega) hdata hR hE1 hE310 hη_lb' hη_ub hNηβ
  refine (measureReal_mono fun ω hω ↦ ?_).trans hboot
  intro hgood
  set Mω : Matrix (Fin N) (Fin N) ℂ := Real.cos θ • A ω + Real.sin θ • G ω
  set z : ℂ := (E : ℂ) + Complex.I * (edgeUpperEta N : ℂ)
  have hM_herm : Mω.IsHermitian :=
    isHermitian_cos_sin_smul (hdata.hA_herm ω) (hdata.hG_herm ω) θ
  rw [bootstrapGoodSet_def] at hgood
  have hdiag : ∀ u : Fin N, ((Mω - z • 1)⁻¹ u u).im ≤ diagImEnv N E (edgeUpperEta N) := by
    have h : ∀ u : Fin N, ((hermPart Mω - z • 1)⁻¹ u u).im ≤ diagImEnv N E (edgeUpperEta N) :=
      hgood.2.2
    rwa [hermPart_eq_self hM_herm] at h
  have hI_env : diagImEnv N E (edgeUpperEta N) ≤
      10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
    rw [diagImEnv_def]; exact hI0
  have him_nt : (normTrace Mω z).im ≤ 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
    have hnt_eq : (normTrace Mω z).im =
        (N : ℝ)⁻¹ * ∑ u : Fin N, ((Mω - z • 1)⁻¹ u u).im := by
      rw [normTrace_def, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp,
        Complex.im_ofReal_mul, Matrix.trace, Complex.im_sum]
      rfl
    rw [hnt_eq]
    calc (N : ℝ)⁻¹ * ∑ u : Fin N, ((Mω - z • 1)⁻¹ u u).im
        ≤ (N : ℝ)⁻¹ * ∑ _u : Fin N, (10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ (hdiag u).trans hI_env) (by positivity)
      _ = (N : ℝ)⁻¹ * ((N : ℝ) * (10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by field_simp [hNpos.ne']
  exact not_lt.mpr him_nt hω

private lemma edge_polish_error_le_edgeDeltaG {C_E : ℝ} (hCE : 0 ≤ C_E) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ E : ℝ,
      |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
        let z₀ : ℂ := (E : ℂ) + Complex.I * (edgeUpperEta N : ℂ)
        let β : ℝ := ‖semicircleStabilityDenom 0 1 z₀‖
        let B : ℝ := max 1 β
        let I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
        let e₁ : ℝ := 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          ((11 * B + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
            7 / Real.sqrt N)))
        let e₂ : ℝ := 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          (1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N))
        e₁ + 2 * e₂ + 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) +
          (edgeUpperEta N / edgeCmpEta N) * I₀ ≤ edgeDeltaG N := by
  obtain ⟨N1, _, h1⟩ :=
    exists_nat_mul_rpow_le C_E (-(2 : ℝ) / 3 + 1 / 200) (-(2 : ℝ) / 3 + 1 / 120) (by norm_num)
  obtain ⟨N2, _, h2⟩ := exists_nat_mul_rpow_le 4 (-(2 : ℝ) / 3 + 1 / 120) 0 (by norm_num)
  obtain ⟨N3, _, h3⟩ := exists_nat_mul_rpow_le 6 (-(1 : ℝ) / 3 + 1 / 240) 0 (by norm_num)
  obtain ⟨N4, _, h4⟩ :=
    exists_nat_mul_rpow_le 19404 (-(1 : ℝ) / 3 + 1 / 10000) (-(1 : ℝ) / 3 + 3 / 80) (by norm_num)
  obtain ⟨N5, _, h5⟩ :=
    exists_nat_mul_rpow_le 58000 (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120))
      (-(1 : ℝ) / 3 + 3 / 80) (by norm_num)
  refine ⟨max (max 1 N1) (max (max N2 N3) (max N4 N5)), by omega, fun N hN E hE ↦ ?_⟩
  intro z₀ β B I₀ e₁ e₂
  have hNge1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  have hηu_pos : 0 < edgeUpperEta N := edgeUpperEta_pos hNge1
  have hηu_le : edgeUpperEta N ≤ 1 / 4 := by
    have h := h2 N (by omega); rw [Real.rpow_zero] at h; rw [edgeUpperEta_def]; linarith
  have hE_le_ηu : |E - 2| ≤ edgeUpperEta N :=
    hE.trans (by simpa only [edgeUpperEta_def] using h1 N (by omega))
  have hE_abs1 : |E - 2| ≤ 1 := hE_le_ηu.trans (by linarith)
  have hE1 : (1 : ℝ) ≤ E := by have := (abs_le.mp hE_abs1).1; linarith
  have hsqrt_rpow (α : ℝ) : Real.sqrt ((N : ℝ) ^ α) = (N : ℝ) ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have hsqrt_edge : Real.sqrt (|E - 2| + edgeUpperEta N) ≤
      2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
    have hsum : |E - 2| + edgeUpperEta N ≤ 2 * edgeUpperEta N := by linarith
    have hsq : Real.sqrt (2 * edgeUpperEta N) =
        Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [Real.sqrt_mul (by norm_num), edgeUpperEta_def, hsqrt_rpow]; congr 2; ring
    have hsqrt2 : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    calc Real.sqrt (|E - 2| + edgeUpperEta N)
        ≤ Real.sqrt (2 * edgeUpperEta N) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := hsq
      _ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
          mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
  have hβ_le1 : β ≤ 1 := by
    have hbd := norm_stabilityDenom_le_three_sqrt_edge hE_abs1 hηu_pos (by linarith)
    have h6 := h3 N (by omega); rw [Real.rpow_zero] at h6
    linarith
  have hB1 : B = 1 := max_eq_left hβ_le1
  have hβ_ge : (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ≤ β := by
    have h := norm_stabilityDenom_ge_sqrt_im_of_one_le hE1 hηu_pos
    have hsq : Real.sqrt (edgeUpperEta N) = (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
      rw [edgeUpperEta_def, hsqrt_rpow]; congr 1; ring
    exact hsq.symm.trans_le h
  have hNηu_eq : (N : ℝ) * edgeUpperEta N = (N : ℝ) ^ ((1 : ℝ) / 3 + 1 / 120) := by
    rw [edgeUpperEta_def]
    simpa only [Real.rpow_one] using
      (Real.rpow_add hNpos (1 : ℝ) (-(2 : ℝ) / 3 + 1 / 120)).symm.trans (by congr 1; ring)
  have he1 : e₁ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
    have hsq1 : Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      have harg : I₀ / ((N : ℝ) * edgeUpperEta N) ≤ 16 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
        dsimp only [I₀]
        rw [hNηu_eq, mul_div_assoc, ← Real.rpow_sub hNpos]
        calc 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240 - ((1 : ℝ) / 3 + 1 / 120))
            ≤ 10 * (N : ℝ) ^ (-(2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num)
          _ ≤ 16 * (N : ℝ) ^ (-(2 : ℝ) / 3) := by
              linarith [Real.rpow_pos_of_pos hNpos (-(2 : ℝ) / 3)]
      have h4eq : Real.sqrt (16 * (N : ℝ) ^ (-(2 : ℝ) / 3)) = 4 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          hsqrt_rpow]
        congr 2; ring
      exact (Real.sqrt_le_sqrt harg).trans_eq h4eq
    have hsq2 : 7 / Real.sqrt N ≤ 7 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num)
    have hbr : Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) + 7 / Real.sqrt N ≤
        11 * (N : ℝ) ^ (-(1 : ℝ) / 3) := by linarith
    dsimp only [e₁]; rw [hB1]
    calc 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          ((11 * 1 + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) + 7 / Real.sqrt N)))
        ≤ 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
            ((11 * 1 + 7) * 49 * (11 * (N : ℝ) ^ (-(1 : ℝ) / 3)))) := by gcongr
      _ = 19404 * ((N : ℝ) ^ (-(1 : ℝ) / 3) * (N : ℝ) ^ (1 / 10000 : ℝ)) := by ring
      _ = 19404 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 10000) := by rw [← Real.rpow_add hNpos]
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := h4 N (by omega)
  have he2 : e₂ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
    have hη_div_β : edgeUpperEta N / β ≤ 1 := by
      calc edgeUpperEta N / β
          ≤ edgeUpperEta N / (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) :=
            div_le_div_of_nonneg_left hηu_pos.le (by positivity) hβ_ge
        _ = (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by
            rw [edgeUpperEta_def, ← Real.rpow_sub hNpos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    dsimp only [e₂]; rw [hB1]
    have hnum : 1500 + 2500 * ((11 * 1) * edgeUpperEta N / β) ≤ 29000 := by
      rw [mul_div_assoc]; nlinarith
    calc 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
          (1500 + 2500 * ((11 * 1) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N))
        = 2 * ((N : ℝ) ^ (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120)) *
            (1500 + 2500 * ((11 * 1) * edgeUpperEta N / β))) := by
          rw [hNηu_eq, mul_div_right_comm, ← Real.rpow_sub hNpos]
      _ ≤ 58000 * (N : ℝ) ^ (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120)) := by
          have := mul_le_mul_of_nonneg_left hnum
            (Real.rpow_pos_of_pos hNpos (1 / 10000 - ((1 : ℝ) / 3 + 1 / 120))).le
          linarith
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := h5 N (by omega)
  have h4term : 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) ≤
      4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)) (by norm_num)
  have hdrop : (edgeUpperEta N / edgeCmpEta N) * I₀ =
      10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 3 / 80) := by
    dsimp only [I₀]
    rw [edgeUpperEta_def, edgeCmpEta_def, ← Real.rpow_sub hNpos, mul_left_comm,
      ← Real.rpow_add hNpos]
    congr 2; ring
  have _ := hCE
  rw [edgeDeltaG_def, hdrop]
  linarith [Real.rpow_pos_of_pos hNpos (-(1 : ℝ) / 3 + 3 / 80)]

private lemma prob_single_edgeResolvent_fail_le
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    {C_E : ℝ} (hCE : 0 ≤ C_E) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ E : ℝ, |E - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) →
          let M : Ω → Matrix (Fin N) (Fin N) ℂ :=
            fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
          let w : ℂ := (E : ℂ) + Complex.I * (edgeCmpEta N : ℂ)
          P.real {ω | ¬ ((∀ u : Fin N, ‖(M ω - w • 1)⁻¹ u u + 1‖ ≤ edgeDeltaG N) ∧
            (∀ u v : Fin N, u ≠ v → ‖(M ω - w • 1)⁻¹ u v‖ ≤ edgeDeltaG N))} ≤
            (N : ℝ) ^ (-D) := by
  obtain ⟨N_pol, hNpol1, hpol⟩ :=
    prob_local_semicircle_polish_le hc₂ hμ (ε := 1 / 10000) (by norm_num) D
  obtain ⟨N_w, hNw1, hw⟩ := edgeUpper_window_bounds hCE
  obtain ⟨N_env, hNenv1, henv⟩ := diagImEnv_le_three_halves_stabilityDenom
  obtain ⟨N_7, _, hN7⟩ := exists_nat_mul_rpow_le 7 0 (3 / 1600) (by norm_num)
  obtain ⟨N_err, hNerr1, herr⟩ := edge_polish_error_le_edgeDeltaG hCE
  refine ⟨max (max N_pol N_w) (max (max N_env N_7) N_err), by omega,
    fun N hN Ω _ P _ A G θ R hdata hR E hE ↦ ?_⟩
  dsimp only
  have hNge1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hNge1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNge1
  obtain ⟨_, hE1, hE300, hη_lb, hη_ub, hη_cmp_le, _, hNηβ, _, hmsc, hI0, _, _⟩ :=
    hw N (by omega) E hE
  have hE310 : E ≤ 310 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have hnn : 0 ≤ (N : ℝ) ^ (1 / 200 : ℝ) := Real.rpow_nonneg hNpos.le _
    linarith
  have hη_lb' : (N : ℝ) ^ (-(2 : ℝ) / 3 - 1 / 1600) ≤ edgeUpperEta N := by
    rwa [rigidityEta_def] at hη_lb
  have hpol_bd := hpol N (by omega) hdata hR hE1 hE310 hη_lb' hη_ub hNηβ
  refine (measureReal_mono fun ω hω ↦ ?_).trans hpol_bd
  intro hgood_all
  set Mω : Matrix (Fin N) (Fin N) ℂ := Real.cos θ • A ω + Real.sin θ • G ω
  set z₀ : ℂ := (E : ℂ) + Complex.I * (edgeUpperEta N : ℂ)
  set β : ℝ := ‖semicircleStabilityDenom 0 1 z₀‖
  set B : ℝ := max 1 β
  set I_env : ℝ := diagImEnv N E (edgeUpperEta N)
  set I₀ : ℝ := 10 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240)
  have hM_herm : Mω.IsHermitian :=
    isHermitian_cos_sin_smul (hdata.hA_herm ω) (hdata.hG_herm ω) θ
  have hηu_pos : 0 < edgeUpperEta N := edgeUpperEta_pos hNge1
  have hηc_pos : 0 < edgeCmpEta N := edgeCmpEta_pos hNge1
  have hz₀ : 0 < z₀.im := by simp [z₀, hηu_pos]
  have hβ_pos : 0 < β := norm_semicircleStabilityDenom_pos hz₀
  have hI_env_le_I₀ : I_env ≤ I₀ := by
    dsimp only [I_env]; rw [diagImEnv_def]; exact hI0
  have hI_env_le_2β : I_env ≤ 2 * (1 : ℝ) * β := by
    have h := henv N (by omega) E (edgeUpperEta N) hE1 hE310 hη_lb' hη_ub hNηβ
    linarith [hβ_pos]
  have hηu_le_β : edgeUpperEta N ≤ (1 : ℝ) * β := by
    have hηu_le1 : edgeUpperEta N ≤ 1 := by
      rw [edgeUpperEta_def]
      calc (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 120)
          ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hle_sqrt : edgeUpperEta N ≤ Real.sqrt (edgeUpperEta N) :=
      (Real.sqrt_sq hηu_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    rw [one_mul]
    exact hle_sqrt.trans (norm_stabilityDenom_ge_sqrt_im_of_one_le hE1 hηu_pos)
  have h7 : 7 / ((N : ℝ) * edgeUpperEta N) ≤ β := by
    rw [div_le_iff₀ (mul_pos hNpos hηu_pos)]
    have h := hN7 N (by omega); rw [Real.rpow_zero, mul_one] at h; linarith
  have hCz_le : ‖z₀‖ + 7 ≤ 11 * B := by
    have h1 := norm_le_four_mul_max_one_stabilityDenom hz₀
    have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
    linarith
  set e₁ : ℝ := 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
    ((11 * B + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) +
      7 / Real.sqrt N)))
  set e₂ : ℝ := 2 * ((N : ℝ) ^ (1 / 10000 : ℝ) *
    (1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N))
  have he₂_nn : 0 ≤ e₂ := by
    have hB_nn : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    positivity
  have havg_le : ‖normTrace Mω z₀ - resolventTransform (semicircleReal 0 1) z₀‖ ≤ e₂ := by
    have hsharp := avgMomScale_sharp_div_le (Cz := ‖z₀‖ + 7) hNge1 hηu_pos hβ_pos
      zero_lt_one le_rfl hI_env_le_2β hηu_le_β h7 (by positivity)
    rw [Real.sqrt_one, Real.sqrt_one, mul_one] at hsharp
    have hmono : (1500 + 2500 * ((‖z₀‖ + 7) * edgeUpperEta N / β)) /
        ((N : ℝ) * edgeUpperEta N) ≤
        (1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N) := by
      gcongr
    have hmul := mul_le_mul_of_nonneg_left (hsharp.trans hmono)
      (by positivity : 0 ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ))
    have hrew : 2 * (N : ℝ) ^ (1 / 10000 : ℝ) *
        ((1500 + 2500 * ((11 * B) * edgeUpperEta N / β)) / ((N : ℝ) * edgeUpperEta N)) = e₂ := by
      dsimp only [e₂]; ring
    exact hgood_all.2.1.trans (hmul.trans_eq hrew)
  have hent_le : 2 * (N : ℝ) ^ (1 / 10000 : ℝ) * entryMomScale N (edgeUpperEta N) 7 I_env
      (‖z₀‖ + 7) ≤ e₁ := by
    rw [entryMomScale_def]
    have h7sq : (7 : ℝ) ^ 2 = 49 := by norm_num
    rw [h7sq]
    have hscale : (‖z₀‖ + 7 + 7) * 49 * (Real.sqrt (I_env / ((N : ℝ) * edgeUpperEta N)) +
        7 / Real.sqrt N) ≤
        (11 * B + 7) * 49 * (Real.sqrt (I₀ / ((N : ℝ) * edgeUpperEta N)) + 7 / Real.sqrt N) := by
      gcongr
    have hmul := mul_le_mul_of_nonneg_left hscale
      (by positivity : 0 ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ))
    dsimp only [e₁]; linarith
  have hdiag0 : ∀ u : Fin N,
      ‖(Mω - z₀ • 1)⁻¹ u u - resolventTransform (semicircleReal 0 1) z₀‖ ≤ e₁ + 2 * e₂ :=
    fun u ↦ (hgood_all.2.2.2 u).trans (by linarith)
  have hoff0 : ∀ u v : Fin N, u ≠ v → ‖(Mω - z₀ • 1)⁻¹ u v‖ ≤ e₁ + 2 * e₂ :=
    fun u v huv ↦ (hgood_all.2.2.1 u v huv).trans (by linarith)
  have hIm0 : ∀ u : Fin N, ((Mω - z₀ • 1)⁻¹ u u).im ≤ I₀ := fun u ↦ by
    have hg := hgood_all.1
    rw [bootstrapGoodSet_def] at hg
    have hu : ((hermPart Mω - z₀ • 1)⁻¹ u u).im ≤ I_env := hg.2.2 u
    rw [hermPart_eq_self hM_herm] at hu
    exact hu.trans hI_env_le_I₀
  obtain ⟨hdrop_d, hdrop_o⟩ := edge_resolvent_bounds_of_upper_eta hM_herm hηc_pos hη_cmp_le
    hdiag0 hoff0 hmsc hIm0
  have htot : e₁ + 2 * e₂ + 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) +
      (edgeUpperEta N / edgeCmpEta N) * I₀ ≤ edgeDeltaG N := herr N (by omega) E hE
  have hd1_nn : 0 ≤ 4 * (N : ℝ) ^ (-(1 : ℝ) / 3 + 1 / 240) := by positivity
  exact hω ⟨fun u ↦ (hdrop_d u).trans htot, fun u v huv ↦ (hdrop_o u v huv).trans (by linarith)⟩

/-- **High-probability edge resolvent good event**: for any finite set `pts` of spectral
parameters with imaginary part `edgeCmpEta N` and real part in
`|w.re - 2| ≤ C_E * N^(-2/3 + 1/200)`, the interpolated complex Hermitian Wigner--GUE matrix
`M = cos θ • A + sin θ • G` belongs to `edgeResolventGood N pts (edgeDeltaG N)` outside an
event of probability at most `pts.card * N^(-D)`. -/
theorem prob_not_mem_edgeResolventGood_le
    {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r)
    {C_E : ℝ} (hCE : 0 ≤ C_E) (D : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {A G : Ω → Matrix (Fin N) (Fin N) ℂ} {θ R : ℝ},
        IsInterpolatedWigner P A G θ c₂ R μ →
        R ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) →
        ∀ (pts : Finset ℂ),
          (∀ w ∈ pts, w.im = edgeCmpEta N ∧
            |w.re - 2| ≤ C_E * (N : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200)) →
          P.real {ω | Real.cos θ • A ω + Real.sin θ • G ω ∉
            edgeResolventGood N pts (edgeDeltaG N)} ≤
            (pts.card : ℝ) * (N : ℝ) ^ (-D) := by
  obtain ⟨N₀, hN₀1, hsingle⟩ := prob_single_edgeResolvent_fail_le hc₂ hμ hCE D
  refine ⟨N₀, hN₀1, fun N hN Ω _ P _ A G θ R hdata hR pts hpts ↦ ?_⟩
  let M : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ Real.cos θ • A ω + Real.sin θ • G ω
  let bad : ℂ → Set Ω := fun w ↦
    {ω | ¬ ((∀ u : Fin N, ‖(M ω - w • 1)⁻¹ u u + 1‖ ≤ edgeDeltaG N) ∧
      (∀ u v : Fin N, u ≠ v → ‖(M ω - w • 1)⁻¹ u v‖ ≤ edgeDeltaG N))}
  have hsub : {ω | M ω ∉ edgeResolventGood N pts (edgeDeltaG N)} ⊆ ⋃ w ∈ pts, bad w := by
    intro ω hω
    have hM_herm : (M ω).IsHermitian :=
      isHermitian_cos_sin_smul (hdata.hA_herm ω) (hdata.hG_herm ω) θ
    rw [mem_ofPred_eq, mem_edgeResolventGood_of_isHermitian hM_herm] at hω
    by_contra hnot
    refine hω fun w hw ↦ ?_
    by_contra hfail
    exact hnot (mem_biUnion hw hfail)
  calc P.real {ω | M ω ∉ edgeResolventGood N pts (edgeDeltaG N)}
      ≤ P.real (⋃ w ∈ pts, bad w) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ w ∈ pts, P.real (bad w) := measureReal_biUnion_finset_le pts bad
    _ ≤ ∑ _w ∈ pts, (N : ℝ) ^ (-D) := Finset.sum_le_sum fun w hw ↦ by
        obtain ⟨hw_im, hw_re⟩ := hpts w hw
        have hw_eq : w = (w.re : ℂ) + Complex.I * (edgeCmpEta N : ℂ) := by
          rw [← hw_im, mul_comm]; exact (Complex.re_add_im w).symm
        have hbd := hsingle N hN hdata hR w.re hw_re
        simpa only [bad, ← hw_eq] using hbd
    _ = (pts.card : ℝ) * (N : ℝ) ^ (-D) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end ProbabilityTheory
