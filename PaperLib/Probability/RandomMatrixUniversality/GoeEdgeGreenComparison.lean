module

public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeGreenComparison.GoeGreenDerivative

/-!
# End-to-End Real-Symmetric (`β = 1`) Edge Green Function Comparison against GOE

Under standard Lean axioms, assembly of the real-symmetric entry truncation and GOE interpolation
(`TruncRealWigner`),
single-coordinate Stein--Cumulant engine (`RealCumulantEngine`), 1-step off-diagonal upgrade
(`GreenUpgrade`), local semicircle edge sandwich and resolvent tail bounds (`GoeInterpBridge`),
single-coordinate cumulant bounds (`GoeCoordCumulants`), and continuous Wigner--GOE comparison
derivative (`GoeGreenDerivative`).

Exposes the complete symmetry-class-`β = 1` smoothed edge Green-function comparison against
`gaussianEnsemble 1` (`GOE`), together with the abstract GOE-limit / anti-concentration soft-edge
universality transfer (`exists_tendsto_edgeEigGapProb_goe_of_goe_limit`) so downstream GOE
eigenvalue-convergence modules plug in directly without circular imports.

## Main declarations

* `ProbabilityTheory.tendsto_integral_edgeProductTest_sub_zero_goe`: asymptotic vanishing of the
  smoothed edge product expectation difference between truncated real Wigner matrices (`τ = 1/200`)
  and `gaussianEnsemble 1`.
* `ProbabilityTheory.smoothedEdgeComparisonHyp_truncWigner_goe`: verifies
  `SmoothedEdgeComparisonHyp` for truncated real Wigner matrices against `gaussianEnsemble 1`.
* `ProbabilityTheory.exists_tendsto_edgeEigGapProb_goe_of_goe_limit`: transfers any GOE joint
  `k`-point soft-edge limit and anti-concentration bound to every real-symmetric standard Wigner
  ensemble with uniform moments of all orders.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

section GoeEdgeGreenComparisonMain

private lemma measurable_gaussianEnsemble_one_apply_gegc (N : ℕ) (i j : Fin N) :
    Measurable fun g : Fin N × Fin N → ℝ ↦ gaussianEnsemble 1 N g i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [gaussianEnsemble_apply_of_lt_of_eq_one _ rfl hij]; fun_prop
  · simp_rw [gaussianEnsemble_apply_self_of_eq_one _ rfl i]; fun_prop
  · simp_rw [gaussianEnsemble_apply_of_gt_of_eq_one _ rfl hji]; fun_prop

private lemma exists_truncRealWigner_data
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) :
    0 ≤ c₂ ∧ (∀ r, 0 ≤ truncRealMomentSeq μ r) ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N, N₀ ≤ N →
        IsNormalizedTruncRealWigner (truncRealWignerMatrix (H N) (P N) (1 / 200)) (P N) c₂
          (1 / 200) ∧
        (∀ r (i j : Fin N), ∫ ω, |Real.sqrt N *
          (truncRealWignerMatrix (H N) (P N) (1 / 200) ω i j).re| ^ r ∂(P N) ≤
          truncRealMomentSeq μ r) := by
  have hτ : (0 : ℝ) < 1 / 200 := by norm_num
  obtain ⟨N₀, hN₀1, hnorm, hcm⟩ := exists_isNormalizedTruncRealWigner hW hsym hmom hτ
  have hc₂ : 0 ≤ c₂ := by
    have hdiag := (hnorm N₀ le_rfl).integral_sq_diag_le ⟨0, hN₀1⟩
    have hnn : 0 ≤ ∫ ω, ((truncRealWignerMatrix (H N₀) (P N₀) (1 / 200) ω
        ⟨0, hN₀1⟩ ⟨0, hN₀1⟩).re) ^ 2 ∂(P N₀) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hNpos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀1
    exact (div_nonneg_iff.mp (hnn.trans hdiag)).elim (fun h ↦ h.1) (fun h ↦ by linarith)
  have hμ_nn : ∀ r, 0 ≤ truncRealMomentSeq μ r := fun r ↦ by
    cases r with
    | zero => simp
    | succ m =>
      rw [truncRealMomentSeq_succ]
      have hm := ((hasUniformMoments_def H P μ).mp hmom (m + 1) (Nat.succ_pos m)).1
      have h1 := ((hasUniformMoments_def H P μ).mp hmom 1 le_rfl).1
      positivity
  refine ⟨hc₂, hμ_nn, N₀, hN₀1, fun N hN ↦ ⟨hnorm N hN, fun r i j ↦ ?_⟩⟩
  cases r with
  | zero => simp [probReal_univ]
  | succ m =>
    rw [truncRealMomentSeq_succ]
    exact hcm (m + 1) (Nat.succ_pos m) N hN i j

/-- Asymptotic vanishing of the smoothed edge product expectation difference between truncated
real-symmetric Wigner matrices (`τ = 1 / 200`) and `gaussianEnsemble 1` (`GOE`) at scales
`edgeWindowCutoff` and `edgeCmpEta`. -/
theorem tendsto_integral_edgeProductTest_sub_zero_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (t : Fin k → ℝ) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, edgeProductTest k (fun r ↦ smoothedEdgeCount
          (truncRealWignerMatrix (H (n + 1)) (P (n + 1)) (1 / 200) ω)
          (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))) ∂P (n + 1)) -
      (∫ g, edgeProductTest k (fun r ↦ smoothedEdgeCount
          (gaussianEnsemble 1 (n + 1) g)
          (2 + (n + 1 : ℝ) ^ (-(2 : ℝ) / 3) * t r)
          (edgeWindowCutoff (n + 1)) (edgeCmpEta (n + 1))) ∂gaussianMatrixMeasure (n + 1)))
      atTop (𝓝 0) := by
  obtain ⟨hc₂, hμ_nn, N_tr, hN_tr1, htr⟩ := exists_truncRealWigner_data P H hW hsym hmom
  let C_E : ℝ := 1 + ∑ r : Fin k, |t r|
  have hCE_nn : 0 ≤ C_E := by
    have : 0 ≤ ∑ r : Fin k, |t r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  obtain ⟨N_ew, _, hew⟩ := edgeUpper_window_bounds hCE_nn
  have hparams := eventually_edgeSandwichParams t (δ := 1) one_pos
  have hbad_ev := eventually_prob_not_mem_edgeResolventGood_interp_goe P H hW hsym hmom t
  let C_cmp : ℝ := goeEdgeComparisonConst k c₂ (truncRealMomentSeq μ)
  have hC_cmp_nn : 0 ≤ C_cmp := goeEdgeComparisonConst_nonneg k hc₂ hμ_nn
  have herr_zero : Tendsto (fun n : ℕ ↦
      let N := n + 1
      C_cmp * (Real.sqrt N * (edgeDeltaG N) ^ 2 +
        (Real.sqrt N * edgeCmpEta N)⁻¹ * edgeDeltaG N +
        edgeDeltaG N + (Real.sqrt N)⁻¹ +
        (N : ℝ) ^ 2 * (edgeCmpEta N)⁻¹ ^ 7 *
          ((2 * (k : ℝ)) * (N : ℝ) ^ (-(20 : ℝ))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_edgeComparisonErr_zero (C := 2 * (k : ℝ)) (by positivity)).const_mul C_cmp
  refine squeeze_zero_norm' ?_ herr_zero
  filter_upwards [Filter.eventually_ge_atTop (max N_tr N_ew), hparams, hbad_ev] with n hn hp hb
  have hN_ge1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hN_tr : N_tr ≤ n + 1 := ((le_max_left _ _).trans hn).trans (Nat.le_succ n)
  have hN_ew : N_ew ≤ n + 1 := ((le_max_right _ _).trans hn).trans (Nat.le_succ n)
  obtain ⟨hA, hAmom⟩ := htr (n + 1) hN_tr
  have hNpos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hN_ge1
  have hN1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hN_ge1
  have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  let E₁ : Fin k → ℝ := fun r ↦ 2 + ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) * t r
  let E₂ : Fin k → ℝ := fun _ ↦ edgeWindowCutoff (n + 1)
  have hE₁_win : ∀ r : Fin k,
      |E₁ r - 2| ≤ C_E * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := fun r ↦ by
    have htr_le : |t r| ≤ C_E := by
      have h1 : |t r| ≤ ∑ q : Fin k, |t q| :=
        Finset.single_le_sum (fun q _ ↦ abs_nonneg (t q)) (Finset.mem_univ r)
      dsimp only [C_E]; linarith
    have heq : E₁ r - 2 = ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) * t r := by dsimp only [E₁]; ring
    rw [heq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _), mul_comm]
    exact mul_le_mul htr_le
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      (Real.rpow_pos_of_pos hNpos _).le hCE_nn
  have hE₂_win : ∀ r : Fin k,
      |E₂ r - 2| ≤ C_E * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3 + 1 / 200) := fun _ ↦ by
    have h1CE : (1 : ℝ) ≤ C_E := by
      have : 0 ≤ ∑ q : Fin k, |t q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [C_E]; linarith
    dsimp only [E₂]; rw [edgeWindowCutoff_def, add_sub_cancel_left,
      abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hNpos _).le h1CE
  have hE₁_32 : ∀ r, (3 / 2 : ℝ) ≤ E₁ r := fun r ↦ (hew (n + 1) hN_ew (E₁ r) (hE₁_win r)).1
  have hE₂_32 : ∀ r, (3 / 2 : ℝ) ≤ E₂ r := fun r ↦ (hew (n + 1) hN_ew (E₂ r) (hE₂_win r)).1
  have hδG : 0 < edgeDeltaG (n + 1) ∧ edgeDeltaG (n + 1) ≤ 1 / 4 :=
    (hew (n + 1) hN_ew (edgeWindowCutoff (n + 1)) (by
      have h1CE : (1 : ℝ) ≤ C_E := by
        have : 0 ≤ ∑ q : Fin k, |t q| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [C_E]; linarith
      rw [edgeWindowCutoff_def, add_sub_cancel_left, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
      exact le_mul_of_one_le_left (Real.rpow_pos_of_pos hNpos _).le h1CE)).2.2.2.2.2.2.2.2.2.2.2.1
  have hcmp := abs_integral_edgeProductTest_sub_le_goe hN_ge1 hc₂ hμ_nn hA hAmom
    hp.2.2.2.2.2.2 hE₁_32 hE₂_32 hp.1.1 hp.1.2 hδG.1 hδG.2
    (by positivity : 0 ≤ (2 * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ)))
    (fun θ hθ ↦ by simpa only [edgePts_def, E₁, E₂] using hb θ hθ)
  rw [Real.norm_eq_abs]
  simp_rw [← hcast]
  refine hcmp.trans (mul_le_mul_of_nonneg_left ?_ hC_cmp_nn)
  have hsq_le : Real.sqrt (n + 1 : ℕ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : Real.sqrt (n + 1 : ℕ) ≤ ((n + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith [hN1]⟩
    nlinarith [hN1]
  have h5_le : Real.sqrt (n + 1 : ℕ) * (edgeCmpEta (n + 1))⁻¹ ^ 7 *
      ((2 * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ))) ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * (edgeCmpEta (n + 1))⁻¹ ^ 7 *
      ((2 * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ))) := by
    have hnn : 0 ≤ (edgeCmpEta (n + 1))⁻¹ ^ 7 *
        ((2 * (k : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(20 : ℝ))) := by
      have := hp.1.1; positivity
    have hmul := mul_le_mul_of_nonneg_right hsq_le hnn
    linarith
  linarith

/-- Truncated real-symmetric Wigner matrices (`τ = 1 / 200`) satisfy `SmoothedEdgeComparisonHyp`
against `gaussianEnsemble 1` (`GOE`) at every threshold vector `s : Fin k → ℝ`. -/
theorem smoothedEdgeComparisonHyp_truncWigner_goe
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (s : Fin k → ℝ) :
    SmoothedEdgeComparisonHyp P (fun N ↦ truncRealWignerMatrix (H N) (P N) (1 / 200))
      (fun N _ ↦ isHermitian_truncRealWignerMatrix (H N) (P N) (1 / 200))
      gaussianMatrixMeasure (gaussianEnsemble 1) (fun N _ ↦ isHermitian_gaussianEnsemble 1 N)
      s := by
  intro δ hδ
  refine ⟨fun n ↦ edgeWindowCutoff (n + 1), fun n ↦ edgeCmpEta (n + 1), ?_, ?_, ?_⟩
  · filter_upwards [eventually_edgeSandwichParams s hδ] with n hp
    exact hp.1.1
  · filter_upwards [eventually_edgeSandwichParams s hδ] with n hp
    have hcast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
    simpa only [hcast] using And.intro hp.2.2.1 (And.intro hp.2.2.2.2.1 hp.2.2.2.2.2.1)
  · intro t _
    exact ⟨tendsto_edgeSandwichGoodEvent_compl_trunc_goe P H hW hsym hmom t hδ,
      tendsto_edgeSandwichGoodEvent_compl_goe t hδ,
      tendsto_integral_edgeProductTest_sub_zero_goe P H hW hsym hmom t⟩

/-- **Real-symmetric (`β = 1`) joint `k`-point Airy upper-edge universality from abstract GOE
limit and anti-concentration**: given any GOE joint `k`-point soft-edge convergence and
anti-concentration bounds, every real-symmetric standard Wigner ensemble `(P, H)` with uniform
finite moments of all orders shares the exact same joint `k`-point soft-edge limit as
`gaussianEnsemble 1`. -/
theorem exists_tendsto_edgeEigGapProb_goe_of_goe_limit
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {k : ℕ} (hk : 1 ≤ k)
    (hgoe_lim : ∀ t : Fin k → ℝ, ∃ L : ℝ,
      Tendsto (edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) t) atTop (𝓝 L))
    (hgoe_anti : ∀ t : Fin k → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ t r + 2 * δ) n -
      edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) (fun r ↦ t r - 2 * δ) n ≤ ε)
    (s : Fin k → ℝ) :
    ∃ L : ℝ,
      Tendsto (edgeEigGapProb P H (fun N hN ↦ (hW N hN).isHermitian) s) atTop (𝓝 L) ∧
      Tendsto (edgeEigGapProb gaussianMatrixMeasure (gaussianEnsemble 1)
        (fun N _ ↦ isHermitian_gaussianEnsemble 1 N) s) atTop (𝓝 L) := by
  refine tendsto_edgeEigGapProb_of_trunc_goe P H (τ := 1 / 200) (by norm_num) hW hsym hmom ?_ s
    (hgoe_anti s)
  intro t
  obtain ⟨L, hQ_lim⟩ := hgoe_lim t
  have hH_meas : ∀ N (i j : Fin N),
      Measurable (fun ω ↦ truncRealWignerMatrix (H N) (P N) (1 / 200) ω i j) := by
    intro N i j
    cases N with
    | zero => exact i.elim0
    | succ m =>
      have hmeas_H : ∀ a b : Fin (m + 1), Measurable (fun ω ↦ H (m + 1) ω a b) :=
        (((isAsymptoticWignerMatrix_def _ _ _ _ _).mp
          ((isStandardWignerMatrix_def _ _ _).mp (hW (m + 1) (Nat.succ_pos m))).1).2.2.2.2.1)
      exact measurable_truncRealWignerMatrix_apply hmeas_H (P (m + 1)) (1 / 200) i j
  exact ⟨L, tendsto_edgeEigGapProb_of_smoothed_comparison
    P (fun N ↦ truncRealWignerMatrix (H N) (P N) (1 / 200))
    (fun N _ ↦ isHermitian_truncRealWignerMatrix (H N) (P N) (1 / 200)) hH_meas
    gaussianMatrixMeasure (gaussianEnsemble 1)
    (fun N _ ↦ isHermitian_gaussianEnsemble 1 N)
    measurable_gaussianEnsemble_one_apply_gegc
    hk t L hQ_lim (hgoe_anti t)
    (smoothedEdgeComparisonHyp_truncWigner_goe P H hW hsym hmom t), hQ_lim⟩

end GoeEdgeGreenComparisonMain

end ProbabilityTheory
