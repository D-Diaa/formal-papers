/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.TwoRegularity.PerturbedNewton

/-!
# Perturbed Newton Starlike Convergence and Two-Dimensional Witnesses

This module proves unaccelerated perturbed Newton convergence on nested starlike sectors
(`[IzKuSo18-1, Thm 1]`), exact starlike sector invariance when `dim (ker Df(x*)) = 1`, and
explicit two-dimensional positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TwoRegularity.exists_starlikeSector_pnm_convergence`: general-dimension unaccelerated pNM
  convergence on nested starlike sectors (`[IzKuSo18-1, Thm 1]`).
* `TwoRegularity.exists_starlikeSector_pnm_convergence_of_finrank_ker_eq_one`: exact starlike sector
  invariance and linear convergence when `dim (ker Df(x*)) = 1`.
* `TwoRegularity.twoRegWitnessPos`, `TwoRegularity.twoRegWitnessPos_pnm_witness`: concrete 2D
  $2$-regular witness verifying all hypotheses and convergence conclusions simultaneously.
* `TwoRegularity.twoRegWitnessNeg`, `TwoRegularity.twoRegWitnessNeg_counterexample`: concrete 2D
  non-$2$-regular counterexample with non-invertible Jacobian points in every starlike sector.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace TwoRegularity

/-! ### 4. Unaccelerated perturbed Newton starlike convergence (`[IzKuSo18-1, Thm 1]`) -/

section StarlikeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma norm_inv_smul_sub_inv_smul_le {a b : E} (hb : b ≠ 0) (hab : ‖a - b‖ ≤ ‖b‖ / 2) :
    0 < ‖a‖ ∧ ‖b‖ / 2 ≤ ‖a‖ ∧ ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hba : ‖b‖ / 2 ≤ ‖a‖ := by
    have h := norm_le_norm_sub_add b a; rw [norm_sub_rev] at h; linarith
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (half_pos hb_pos) hba
  refine ⟨ha_pos, hba, ?_⟩
  have hcoeff : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  have hdiff : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b := by
    rw [← hcoeff, sub_smul, smul_sub]; abel
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_eq_div]
  have h2 : ‖((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    calc |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
          field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ ‖a - b‖ / ‖a‖ := by gcongr; simpa [norm_sub_rev] using abs_norm_sub_norm_le b a
  calc ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖
      = ‖‖a‖⁻¹ • (a - b) + ((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b‖ := by rw [hdiff]
    _ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖((‖b‖ - ‖a‖) / (‖a‖ * ‖b‖)) • b‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := add_le_add h1.le h2
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

private lemma exists_starlikeSector_pnm_step_contraction {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    (hv : vStar ∈ (fderiv ℝ f xStar).ker) (hv1 : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar) (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (hΩN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection ∘L Ω x) =O[𝓝 xStar]
      fun x ↦ ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (hωN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection (ω x)) =O[𝓝 xStar]
      fun x ↦ ‖x - xStar‖ * ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ +
        ‖x - xStar‖ ^ 3) :
    ∃ ε₁ > 0, ∃ δ₁ > 0, ∃ C_R > 0, ∃ K₁ > 0, ∃ K₂ > 0,
      ∀ x ∈ starlikeSector xStar vStar ε₁ δ₁,
        let e := x - xStar; let e' := x + pnmStep f (Ω x) (ω x) x - xStar
        let R := (fderiv ℝ f xStar).range; let N := (fderiv ℝ f xStar).ker
        (fderiv ℝ f x + Ω x).IsInvertible ∧
        ‖R.starProjection e'‖ ≤ C_R * ‖e‖ ^ 2 ∧
        ‖N.starProjection e' - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          K₁ * ‖R.starProjection e‖ + K₂ * ‖e‖ ^ 2 ∧
        ‖e' - (1 / 2 : ℝ) • e‖ ≤ (K₁ + 1 / 2) * ‖R.starProjection e‖ + (C_R + K₂) * ‖e‖ ^ 2 := by
  set N := (fderiv ℝ f xStar).ker; set R := (fderiv ℝ f xStar).range
  obtain ⟨_, _, hPR_add_PN, _, _, _, _, _, _⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  obtain ⟨M_Ω₀, hM_Ω₀⟩ := hΩN.bound; obtain ⟨r_Ω, hr_Ω, hr_Ω_spec⟩ := Metric.mem_nhds_iff.mp hM_Ω₀
  obtain ⟨M_ω₀, hM_ω₀⟩ := hωN.bound; obtain ⟨r_ω, hr_ω, hr_ω_spec⟩ := Metric.mem_nhds_iff.mp hM_ω₀
  let M_Ω := max M_Ω₀ 0; let M_ω := max M_ω₀ 0
  have hΩN_Δ : ∀ Δ > 0, ∃ ε > 0, ∃ δ > 0, ∀ x ∈ starlikeSector xStar vStar ε δ,
      ‖N.starProjection ∘L Ω x‖ ≤ Δ * ‖x - xStar‖ := fun Δ hΔ ↦ by
    let s := Δ / (2 * (M_Ω + 1))
    refine ⟨min r_Ω s, lt_min hr_Ω (by positivity), s, by positivity, fun x hx ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball xStar r_Ω := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hx.2.1.trans_le (min_le_left _ _)
    have hPR_lt := norm_starProjection_range_lt_of_mem_starlikeSector hRN hv hx
    have hsq : ‖x - xStar‖ ^ 2 ≤ s * ‖x - xStar‖ := by
      calc ‖x - xStar‖ ^ 2 = ‖x - xStar‖ * ‖x - xStar‖ := by ring
        _ ≤ s * ‖x - xStar‖ := mul_le_mul_of_nonneg_right
            (hx.2.1.le.trans (min_le_right _ _)) (norm_nonneg _)
    have hraw : ‖N.starProjection ∘L Ω x‖ ≤
        M_Ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := by
      have hnn : 0 ≤ ‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2 := by positivity
      have h := hr_Ω_spec hx_ball
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg hnn] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    have hM1 : (0 : ℝ) < M_Ω + 1 := by positivity
    calc ‖N.starProjection ∘L Ω x‖ ≤ M_Ω * (s * ‖x - xStar‖ + s * ‖x - xStar‖) :=
          hraw.trans (mul_le_mul_of_nonneg_left (add_le_add hPR_lt.le hsq) (le_max_right _ _))
      _ = M_Ω * (2 * s * ‖x - xStar‖) := by ring
      _ ≤ (M_Ω + 1) * (2 * s * ‖x - xStar‖) := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = Δ * ‖x - xStar‖ := by dsimp [s]; field_simp [hM1.ne']
  obtain ⟨ε₀, hε₀, δ₀, hδ₀, C₀, hC₀, C₁, _, C₂, _, C₃, _, C₄, _, -, hL1⟩ :=
    exists_starlikeSector_isInvertible_and_pnm_bounds hf0 hf2 hf'' hRN hv1 htwo hΩ hΩN_Δ hω
  let ε₁ := min ε₀ (min r_Ω r_ω); let K₁ := C₁ + C₂ * M_ω + C₃ * M_Ω
  let K₂ := C₄ + C₂ * M_ω + C₃ * M_Ω
  refine ⟨ε₁, by positivity, δ₀, hδ₀, C₀, hC₀, K₁, by positivity, K₂, by positivity, fun x hx ↦ ?_⟩
  obtain ⟨hinv, _, _, _, hRange, hNull⟩ := hL1 x (starlikeSector_mono (min_le_left _ _) le_rfl hx)
  have ht_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
  have hx_Ω : x ∈ Metric.ball xStar r_Ω := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hx_ω : x ∈ Metric.ball xStar r_ω := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hΩ_bd : ‖N.starProjection ∘L Ω x‖ ≤
      M_Ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := by
    have hnn : 0 ≤ ‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2 := by positivity
    have h := hr_Ω_spec hx_Ω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg hnn] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
  have hω_bd : ‖x - xStar‖⁻¹ * ‖N.starProjection (ω x)‖ ≤
      M_ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := by
    have hnn : 0 ≤ ‖x - xStar‖ * ‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3 := by positivity
    have h1 : ‖N.starProjection (ω x)‖ ≤
        M_ω * (‖x - xStar‖ * ‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3) := by
      have h := hr_ω_spec hx_ω
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg hnn] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn)
    calc ‖x - xStar‖⁻¹ * ‖N.starProjection (ω x)‖
        ≤ ‖x - xStar‖⁻¹ * (M_ω *
            (‖x - xStar‖ * ‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
      _ = M_ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2) := by
          field_simp [ht_pos.ne']
  have hNull' : ‖N.starProjection (x + pnmStep f (Ω x) (ω x) x - xStar) -
      (1 / 2 : ℝ) • N.starProjection (x - xStar)‖ ≤
      K₁ * ‖R.starProjection (x - xStar)‖ + K₂ * ‖x - xStar‖ ^ 2 := by
    calc _ ≤ C₁ * ‖R.starProjection (x - xStar)‖ +
          C₂ * (M_ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)) +
          C₃ * (M_Ω * (‖R.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)) + C₄ * ‖x - xStar‖ ^ 2 :=
          hNull.trans (by gcongr)
      _ = K₁ * ‖R.starProjection (x - xStar)‖ + K₂ * ‖x - xStar‖ ^ 2 := by dsimp [K₁, K₂]; ring
  let e := x - xStar; let e' := x + pnmStep f (Ω x) (ω x) x - xStar
  have he_sum : R.starProjection e + N.starProjection e = e := by
    simpa using DFunLike.congr_fun hPR_add_PN e
  have he'_sum : R.starProjection e' + N.starProjection e' = e' := by
    simpa using DFunLike.congr_fun hPR_add_PN e'
  have hdiff_eq : e' - (1 / 2 : ℝ) • e =
      -(1 / 2 : ℝ) • R.starProjection e + R.starProjection e' +
        (N.starProjection e' - (1 / 2 : ℝ) • N.starProjection e) := by
    conv_lhs => rw [← he_sum, ← he'_sum]
    module
  have hhalf_R : ‖-(1 / 2 : ℝ) • R.starProjection e‖ = (1 / 2 : ℝ) * ‖R.starProjection e‖ := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  refine ⟨hinv, hRange, hNull', ?_⟩
  rw [hdiff_eq]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans <|
    (add_le_add (add_le_add hhalf_R.le hRange) hNull').trans_eq (by ring)

/-- **Unaccelerated perturbed Newton starlike convergence** (Izmailov--Kurennoy--Solodov) in
arbitrary Hilbert spaces. -/
theorem exists_starlikeSector_pnm_convergence {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    (hv : vStar ∈ (fderiv ℝ f xStar).ker) (hv1 : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar) (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (hΩN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection ∘L Ω x) =O[𝓝 xStar]
      fun x ↦ ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (hωN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection (ω x)) =O[𝓝 xStar]
      fun x ↦ ‖x - xStar‖ * ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3)
    {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q < 1) :
    ∃ ε > 0, ∃ δ > 0, ∃ εBar ≥ ε, ∃ δBar ≥ δ,
      ∀ x₀ ∈ starlikeSector xStar vStar ε δ,
        let xSeq : ℕ → E := Nat.rec x₀ (fun _ xk ↦ xk + pnmStep f (Ω xk) (ω xk) xk)
        (∀ k, xSeq k ∈ starlikeSector xStar vStar εBar δBar) ∧
        (∀ k, (fderiv ℝ f (xSeq k) + Ω (xSeq k)).IsInvertible) ∧
        (∀ k, ‖xSeq (k + 1) - xStar‖ ≤ q * ‖xSeq k - xStar‖) ∧
        (∀ k, ‖xSeq k - xStar‖ ≤ q ^ k * ‖x₀ - xStar‖) ∧
        Tendsto xSeq atTop (𝓝 xStar) := by
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, C_R, hC_R, K₁, hK₁, K₂, hK₂, hStep⟩ :=
    exists_starlikeSector_pnm_step_contraction hf0 hf2 hf'' hRN hv hv1 htwo hΩ hω hΩN hωN
  let η := min (1 / 4 : ℝ) (q - 1 / 2); have hη : 0 < η := lt_min (by norm_num) (by linarith)
  let A := K₁ + 1 / 2; let K₃ := C_R + K₂; let M_ang := 64 * A * C_R + 8 * K₃
  let εBar := ε₁; let δBar := min δ₁ (1 / 2 : ℝ); have hδBar : 0 < δBar := lt_min hδ₁ (by norm_num)
  let δ := min (δBar / (2 * (9 + 8 * K₁))) (η / (2 * A))
  let ε := min εBar (min (δBar * (1 - q) / (4 * (M_ang + 1))) (η / (2 * (4 * A * C_R + K₃ + 1))))
  have hδ : 0 < δ := by positivity
  have hε : 0 < ε := lt_min hε₁ (lt_min (div_pos (mul_pos hδBar (sub_pos.mpr hq2)) (by positivity))
    (by positivity))
  have hδ_le : δ ≤ δBar := (min_le_left _ _).trans
    (div_le_self hδBar.le (by linarith : 1 ≤ 2 * (9 + 8 * K₁)))
  have hε_le : ε ≤ εBar := min_le_left _ _
  have hA_pos : (0 : ℝ) < A := by positivity
  have hD_pos : (0 : ℝ) < 4 * A * C_R + K₃ + 1 := by positivity
  have hAδ : A * δ ≤ η / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hA_pos.le).trans_eq
    (by field_simp [hA_pos.ne'])
  have hKε : K₃ * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (4 * A * C_R + K₃ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hle : K₃ ≤ 4 * A * C_R + K₃ + 1 := by
      have : 0 ≤ 4 * A * C_R := by positivity
      linarith
    calc K₃ * ε ≤ (4 * A * C_R + K₃ + 1) * (η / (2 * (4 * A * C_R + K₃ + 1))) :=
          mul_le_mul hle h1 hε.le hD_pos.le
      _ = η / 2 := by field_simp [hD_pos.ne']
  have hε_bd : (4 * A * C_R + K₃) * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (4 * A * C_R + K₃ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc (4 * A * C_R + K₃) * ε ≤
          (4 * A * C_R + K₃ + 1) * (η / (2 * (4 * A * C_R + K₃ + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 hε.le hD_pos.le
      _ = η / 2 := by field_simp [hD_pos.ne']
  refine ⟨ε, hε, δ, hδ, εBar, hε_le, δBar, hδ_le, fun x₀ hx₀ ↦ ?_⟩
  let xSeq : ℕ → E := Nat.rec x₀ (fun _ xk ↦ xk + pnmStep f (Ω xk) (ω xk) xk)
  let e : ℕ → E := fun k ↦ xSeq k - xStar
  have he0_lt : ‖e 0‖ < ε := hx₀.2.1
  have hInv : ∀ k : ℕ, xSeq k ∈ starlikeSector xStar vStar εBar δBar ∧
      ‖e k‖ ≤ q ^ k * ‖e 0‖ ∧ (k = 0 → ‖‖e k‖⁻¹ • e k - vStar‖ < δ) ∧
      (∀ j, j + 1 = k → ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ ≤ C_R * ‖e j‖ ^ 2 ∧
        ‖e j‖ ≤ 4 * ‖e k‖ ∧ ‖e j‖ < ε ∧ ‖e j‖ ≤ q ^ j * ‖e 0‖) ∧
      ‖‖e k‖⁻¹ • e k - vStar‖ ≤ (9 + 8 * K₁) * δ + M_ang * ε * (∑ j ∈ Finset.range k, q ^ j) := by
    intro k; induction k with
    | zero =>
      refine ⟨starlikeSector_mono hε_le hδ_le hx₀, by simp, fun _ ↦ hx₀.2.2,
        fun j hj ↦ absurd hj (Nat.succ_ne_zero j), ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact hx₀.2.2.le.trans (le_mul_of_one_le_left hδ.le (by linarith))
    | succ k ih =>
      obtain ⟨hxk, hek_pow, hek0, hkj, hang_k⟩ := ih
      have hxk_ne : e k ≠ 0 := sub_ne_zero.mpr hxk.1
      have hxk_pos : 0 < ‖e k‖ := norm_pos_iff.mpr hxk_ne
      have hek_lt : ‖e k‖ < ε := hek_pow.trans_lt <| (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by positivity) hq2.le) (norm_nonneg _)).trans_lt (by simpa using he0_lt)
      obtain ⟨_, hRk1, _, hd_bd⟩ :=
        hStep (xSeq k) (starlikeSector_mono le_rfl (min_le_left _ _) hxk)
      have hek_sq : ‖e k‖ ^ 2 ≤ ε * ‖e k‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hek_lt.le (norm_nonneg _)
      have hPR_k : ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ ≤
          (if k = 0 then δ else 4 * C_R * ε) * ‖e k‖ := by
        cases k with
        | zero => exact (norm_starProjection_range_lt_of_mem_starlikeSector hRN hv
            ⟨hxk.1, hxk.2.1, hek0 rfl⟩).le
        | succ j =>
          obtain ⟨hRj, h4j, hej_lt, _⟩ := hkj j rfl
          calc ‖(fderiv ℝ f xStar).range.starProjection (e (j + 1))‖
              ≤ C_R * (‖e j‖ * ‖e j‖) := hRj.trans_eq (by ring)
            _ ≤ C_R * (ε * (4 * ‖e (j + 1)‖)) := by gcongr
            _ = (4 * C_R * ε) * ‖e (j + 1)‖ := by ring
      have hd_eta : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤ η * ‖e k‖ := by
        have hd_bd' : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤
            A * ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ + K₃ * ‖e k‖ ^ 2 := hd_bd
        cases k with
        | zero =>
          simp only [↓reduceIte] at hPR_k
          calc ‖e 1 - (1 / 2 : ℝ) • e 0‖
              ≤ A * (δ * ‖e 0‖) + K₃ * (ε * ‖e 0‖) := hd_bd'.trans (add_le_add
                (mul_le_mul_of_nonneg_left hPR_k hA_pos.le)
                (mul_le_mul_of_nonneg_left hek_sq (by positivity)))
            _ = (A * δ + K₃ * ε) * ‖e 0‖ := by ring
            _ ≤ (η / 2 + η / 2) * ‖e 0‖ := by gcongr
            _ = η * ‖e 0‖ := by ring
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hPR_k
          calc ‖e (j + 1 + 1) - (1 / 2 : ℝ) • e (j + 1)‖
              ≤ A * (4 * C_R * ε * ‖e (j + 1)‖) + K₃ * (ε * ‖e (j + 1)‖) := hd_bd'.trans
                (add_le_add (mul_le_mul_of_nonneg_left hPR_k hA_pos.le)
                  (mul_le_mul_of_nonneg_left hek_sq (by positivity)))
            _ = (4 * A * C_R + K₃) * ε * ‖e (j + 1)‖ := by ring
            _ ≤ (η / 2) * ‖e (j + 1)‖ := by gcongr
            _ ≤ η * ‖e (j + 1)‖ := by gcongr; linarith
      have hhalf_norm : ‖(1 / 2 : ℝ) • e k‖ = (1 / 2 : ℝ) * ‖e k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hhalf_bd : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤ ‖(1 / 2 : ℝ) • e k‖ / 2 := by
        rw [hhalf_norm]
        exact hd_eta.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hxk_pos.le).trans_eq
          (by ring))
      have hb_ne : (1 / 2 : ℝ) • e k ≠ 0 := smul_ne_zero (by norm_num) hxk_ne
      obtain ⟨hk1_pos, hk1_half, hdir_diff⟩ := norm_inv_smul_sub_inv_smul_le hb_ne hhalf_bd
      have hk1_quarter : ‖e k‖ / 4 ≤ ‖e (k + 1)‖ := by rw [hhalf_norm] at hk1_half; linarith
      have hk1_le : ‖e (k + 1)‖ ≤ q * ‖e k‖ := by
        have hq_ge : 1 / 2 + η ≤ q := by linarith [min_le_right (1 / 4 : ℝ) (q - 1 / 2)]
        have htri := norm_le_norm_sub_add (e (k + 1)) ((1 / 2 : ℝ) • e k)
        calc ‖e (k + 1)‖ ≤ (1 / 2 + η) * ‖e k‖ := by
              rw [hhalf_norm] at htri; linarith
          _ ≤ q * ‖e k‖ := by gcongr
      have hk1_pow : ‖e (k + 1)‖ ≤ q ^ (k + 1) * ‖e 0‖ :=
        hk1_le.trans ((mul_le_mul_of_nonneg_left hek_pow (by positivity)).trans_eq (by ring))
      have hk1_lt : ‖e (k + 1)‖ < εBar := hk1_pow.trans_lt ((mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by positivity) hq2.le) (norm_nonneg _)).trans_lt
        (by simpa using he0_lt.trans_le hε_le))
      have hdir_eq : ‖(1 / 2 : ℝ) • e k‖⁻¹ • ((1 / 2 : ℝ) • e k) = ‖e k‖⁻¹ • e k := by
        rw [hhalf_norm, smul_smul]; congr 1; field_simp [hxk_pos.ne']
      rw [hdir_eq] at hdir_diff
      have hstep_ang : ‖‖e (k + 1)‖⁻¹ • e (k + 1) - ‖e k‖⁻¹ • e k‖ ≤
          (if k = 0 then 8 * A * δ + M_ang * ε * q ^ k else M_ang * ε * q ^ k) := by
        have hdiv_le : 2 * ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ / ‖e (k + 1)‖ ≤
            8 * ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ / ‖e k‖ :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hk1_quarter).trans_eq (by ring)
        refine hdir_diff.trans (hdiv_le.trans ?_)
        have hd_bd' : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤
            A * ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ + K₃ * ‖e k‖ ^ 2 := hd_bd
        cases k with
        | zero =>
          simp only [↓reduceIte, pow_zero, mul_one] at hPR_k ⊢
          calc 8 * ‖e 1 - (1 / 2 : ℝ) • e 0‖ / ‖e 0‖
              ≤ 8 * (A * (δ * ‖e 0‖) + K₃ * ‖e 0‖ ^ 2) / ‖e 0‖ := by
                gcongr; exact hd_bd'.trans (add_le_add (mul_le_mul_of_nonneg_left hPR_k hA_pos.le)
                  le_rfl)
            _ = 8 * A * δ + 8 * K₃ * ‖e 0‖ := by field_simp [hxk_pos.ne']
            _ ≤ 8 * A * δ + M_ang * ε := by
                have h64 : 0 ≤ 64 * A * C_R := by positivity
                have h8K : 8 * K₃ ≤ M_ang := by dsimp [M_ang]; linarith
                exact add_le_add le_rfl (mul_le_mul h8K hek_lt.le (norm_nonneg _) (by positivity))
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          obtain ⟨hRj, h4j, _, hej_pow⟩ := hkj j rfl
          have hq_j : q ^ j ≤ 2 * q ^ (j + 1) := by
            rw [pow_succ]
            have hqj_nn : 0 ≤ q ^ j := by positivity
            have : 1 ≤ 2 * q := by linarith
            exact (le_mul_of_one_le_right hqj_nn this).trans_eq (by ring)
          have hej_bd : ‖e j‖ ≤ 2 * q ^ (j + 1) * ε := by
            calc ‖e j‖ ≤ q ^ j * ‖e 0‖ := hej_pow
              _ ≤ q ^ j * ε := mul_le_mul_of_nonneg_left he0_lt.le (by positivity)
              _ ≤ (2 * q ^ (j + 1)) * ε := mul_le_mul_of_nonneg_right hq_j hε.le
              _ = 2 * q ^ (j + 1) * ε := by ring
          have hRk_bd : ‖(fderiv ℝ f xStar).range.starProjection (e (j + 1))‖ ≤
              8 * C_R * ε * q ^ (j + 1) * ‖e (j + 1)‖ := by
            calc ‖(fderiv ℝ f xStar).range.starProjection (e (j + 1))‖
                ≤ C_R * (‖e j‖ * ‖e j‖) := hRj.trans_eq (by ring)
              _ ≤ C_R * ((2 * q ^ (j + 1) * ε) * (4 * ‖e (j + 1)‖)) := by gcongr
              _ = 8 * C_R * ε * q ^ (j + 1) * ‖e (j + 1)‖ := by ring
          have hek_bd : ‖e (j + 1)‖ ≤ q ^ (j + 1) * ε :=
            hek_pow.trans (mul_le_mul_of_nonneg_left he0_lt.le (by positivity))
          calc 8 * ‖e (j + 1 + 1) - (1 / 2 : ℝ) • e (j + 1)‖ / ‖e (j + 1)‖
              ≤ 8 * (A * (8 * C_R * ε * q ^ (j + 1) * ‖e (j + 1)‖) + K₃ * ‖e (j + 1)‖ ^ 2) /
                  ‖e (j + 1)‖ := by
                gcongr; exact hd_bd'.trans (add_le_add (mul_le_mul_of_nonneg_left hRk_bd hA_pos.le)
                  le_rfl)
            _ = 64 * A * C_R * ε * q ^ (j + 1) + 8 * K₃ * ‖e (j + 1)‖ := by
                field_simp [hxk_pos.ne']; ring
            _ ≤ 64 * A * C_R * ε * q ^ (j + 1) + 8 * K₃ * (q ^ (j + 1) * ε) := by gcongr
            _ = M_ang * ε * q ^ (j + 1) := by dsimp [M_ang]; ring
      have hang_k1 : ‖‖e (k + 1)‖⁻¹ • e (k + 1) - vStar‖ ≤
          (9 + 8 * K₁) * δ + M_ang * ε * (∑ j ∈ Finset.range (k + 1), q ^ j) := by
        have htri : ‖‖e (k + 1)‖⁻¹ • e (k + 1) - vStar‖ ≤
            ‖‖e (k + 1)‖⁻¹ • e (k + 1) - ‖e k‖⁻¹ • e k‖ + ‖‖e k‖⁻¹ • e k - vStar‖ := by
          simpa [sub_eq_add_neg, add_assoc] using
            norm_add_le (‖e (k + 1)‖⁻¹ • e (k + 1) - ‖e k‖⁻¹ • e k) (‖e k‖⁻¹ • e k - vStar)
        cases k with
        | zero =>
          simp only [↓reduceIte, pow_zero, mul_one] at hstep_ang
          rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton, pow_zero,
            mul_one]
          calc ‖‖e 1‖⁻¹ • e 1 - vStar‖
              ≤ (8 * A * δ + M_ang * ε) + δ := htri.trans (add_le_add hstep_ang (hek0 rfl).le)
            _ = (5 + 8 * K₁) * δ + M_ang * ε := by dsimp [A]; ring
            _ ≤ (9 + 8 * K₁) * δ + M_ang * ε := by gcongr; linarith
        | succ j =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hstep_ang
          rw [Finset.sum_range_succ, mul_add]
          calc ‖‖e (j + 1 + 1)‖⁻¹ • e (j + 1 + 1) - vStar‖
              ≤ M_ang * ε * q ^ (j + 1) + ((9 + 8 * K₁) * δ +
                  M_ang * ε * ∑ i ∈ Finset.range (j + 1), q ^ i) :=
                htri.trans (add_le_add hstep_ang hang_k)
            _ = (9 + 8 * K₁) * δ + (M_ang * ε * ∑ i ∈ Finset.range (j + 1), q ^ i +
                  M_ang * ε * q ^ (j + 1)) := by ring
      have hang_lt_δBar : ‖‖e (k + 1)‖⁻¹ • e (k + 1) - vStar‖ < δBar := by
        have h1 : (9 + 8 * K₁) * δ ≤ δBar / 2 := (mul_le_mul_of_nonneg_left (min_le_left _ _)
          (by positivity)).trans_eq (by field_simp [(by positivity : 0 < 9 + 8 * K₁)])
        have hsum_bd : ∑ j ∈ Finset.range (k + 1), q ^ j ≤ (1 - q)⁻¹ := by
          have hq1m : 0 < 1 - q := sub_pos.mpr hq2
          have hmul : (∑ j ∈ Finset.range (k + 1), q ^ j) * (1 - q) ≤ 1 := by
            rw [geom_sum_mul_neg]; linarith [pow_nonneg (by positivity : 0 ≤ q) (k + 1)]
          exact ((le_div_iff₀ hq1m).mpr hmul).trans_eq (one_div (1 - q))
        have h2 : M_ang * ε * (∑ j ∈ Finset.range (k + 1), q ^ j) ≤ δBar / 4 := by
          have hεq : ε ≤ δBar * (1 - q) / (4 * (M_ang + 1)) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hM1 : (0 : ℝ) < M_ang + 1 := by positivity
          have hq1m : (0 : ℝ) < 1 - q := sub_pos.mpr hq2
          calc M_ang * ε * (∑ j ∈ Finset.range (k + 1), q ^ j)
              ≤ (M_ang + 1) * (δBar * (1 - q) / (4 * (M_ang + 1))) * (1 - q)⁻¹ := by
                gcongr; linarith
            _ = δBar / 4 := by field_simp [hM1.ne', hq1m.ne']
        linarith
      refine ⟨⟨sub_ne_zero.mp (norm_pos_iff.mp hk1_pos), hk1_lt, hang_lt_δBar⟩, hk1_pow,
        fun h0 ↦ absurd h0 (Nat.succ_ne_zero k), fun j hj ↦ ?_, hang_k1⟩
      obtain rfl : j = k := Nat.succ.inj hj
      exact ⟨hRk1, by linarith, hek_lt, hek_pow⟩
  refine ⟨fun k ↦ (hInv k).1, fun k ↦ (hStep (xSeq k) (starlikeSector_mono le_rfl (min_le_left _ _)
    (hInv k).1)).1, fun k ↦ ?_, fun k ↦ (hInv k).2.1, ?_⟩
  · have hek_pow := (hInv k).2.1
    have hxk := (hInv k).1
    have hek_lt : ‖e k‖ < ε := hek_pow.trans_lt ((mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by positivity) hq2.le) (norm_nonneg _)).trans_lt (by simpa using he0_lt))
    obtain ⟨_, _, _, hd_bd⟩ := hStep (xSeq k) (starlikeSector_mono le_rfl (min_le_left _ _) hxk)
    have hek_sq : ‖e k‖ ^ 2 ≤ ε * ‖e k‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hek_lt.le (norm_nonneg _)
    have hPR_k : ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ ≤
        (if k = 0 then δ else 4 * C_R * ε) * ‖e k‖ := by
      cases k with
      | zero => exact (norm_starProjection_range_lt_of_mem_starlikeSector hRN hv
          ⟨hxk.1, hxk.2.1, (hInv 0).2.2.1 rfl⟩).le
      | succ j =>
        obtain ⟨hRj, h4j, hej_lt, _⟩ := (hInv (j + 1)).2.2.2.1 j rfl
        calc ‖(fderiv ℝ f xStar).range.starProjection (e (j + 1))‖
            ≤ C_R * (‖e j‖ * ‖e j‖) := hRj.trans_eq (by ring)
          _ ≤ C_R * (ε * (4 * ‖e (j + 1)‖)) := by gcongr
          _ = (4 * C_R * ε) * ‖e (j + 1)‖ := by ring
    have hd_eta : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤ η * ‖e k‖ := by
      have hd_bd' : ‖e (k + 1) - (1 / 2 : ℝ) • e k‖ ≤
          A * ‖(fderiv ℝ f xStar).range.starProjection (e k)‖ + K₃ * ‖e k‖ ^ 2 := hd_bd
      cases k with
      | zero =>
        simp only [↓reduceIte] at hPR_k
        calc ‖e 1 - (1 / 2 : ℝ) • e 0‖
            ≤ A * (δ * ‖e 0‖) + K₃ * (ε * ‖e 0‖) := hd_bd'.trans (add_le_add
              (mul_le_mul_of_nonneg_left hPR_k hA_pos.le)
              (mul_le_mul_of_nonneg_left hek_sq (by positivity)))
          _ = (A * δ + K₃ * ε) * ‖e 0‖ := by ring
          _ ≤ (η / 2 + η / 2) * ‖e 0‖ := by gcongr
          _ = η * ‖e 0‖ := by ring
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hPR_k
        calc ‖e (j + 1 + 1) - (1 / 2 : ℝ) • e (j + 1)‖
            ≤ A * (4 * C_R * ε * ‖e (j + 1)‖) + K₃ * (ε * ‖e (j + 1)‖) := hd_bd'.trans
              (add_le_add (mul_le_mul_of_nonneg_left hPR_k hA_pos.le)
                (mul_le_mul_of_nonneg_left hek_sq (by positivity)))
          _ = (4 * A * C_R + K₃) * ε * ‖e (j + 1)‖ := by ring
          _ ≤ (η / 2) * ‖e (j + 1)‖ := by gcongr
          _ ≤ η * ‖e (j + 1)‖ := by gcongr; linarith
    have hq_ge : 1 / 2 + η ≤ q := by linarith [min_le_right (1 / 4 : ℝ) (q - 1 / 2)]
    have hhalf_norm : ‖(1 / 2 : ℝ) • e k‖ = (1 / 2 : ℝ) * ‖e k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have htri := norm_le_norm_sub_add (e (k + 1)) ((1 / 2 : ℝ) • e k)
    calc ‖e (k + 1)‖ ≤ (1 / 2 + η) * ‖e k‖ := by rw [hhalf_norm] at htri; linarith
      _ ≤ q * ‖e k‖ := by gcongr
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hInv k).2.1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq2).mul_const ‖e 0‖

/-- **Exact starlike sector invariance and linear convergence when `dim (ker Df(x*)) = 1`**. -/
theorem exists_starlikeSector_pnm_convergence_of_finrank_ker_eq_one {f : E → E} {xStar vStar : E}
    {Ω : E → E →L[ℝ] E} {ω : E → E}
    (hf0 : f xStar = 0) (hf2 : ContDiffAt ℝ 2 f xStar)
    (hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar) =O[𝓝 xStar]
      fun x ↦ x - xStar)
    (hRN : (fderiv ℝ f xStar).range = (fderiv ℝ f xStar).kerᗮ)
    (hfin : Module.finrank ℝ (fderiv ℝ f xStar).ker = 1)
    (hv : vStar ∈ (fderiv ℝ f xStar).ker) (hv1 : ‖vStar‖ = 1)
    [(fderiv ℝ f xStar).range.HasOrthogonalProjection]
    [(fderiv ℝ f xStar).ker.HasOrthogonalProjection]
    (htwo : IsTwoRegularAt f xStar vStar)
    (hΩ : Ω =O[𝓝 xStar] fun x ↦ x - xStar) (hω : ω =O[𝓝 xStar] fun x ↦ ‖x - xStar‖ ^ 2)
    (hΩN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection ∘L Ω x) =O[𝓝 xStar]
      fun x ↦ ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 2)
    (hωN : (fun x ↦ (fderiv ℝ f xStar).ker.starProjection (ω x)) =O[𝓝 xStar]
      fun x ↦ ‖x - xStar‖ * ‖(fderiv ℝ f xStar).range.starProjection (x - xStar)‖ + ‖x - xStar‖ ^ 3)
    {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q < 1) :
    ∃ ε > 0, ∃ δ > 0, ∀ x₀ ∈ starlikeSector xStar vStar ε δ,
      let xSeq : ℕ → E := Nat.rec x₀ (fun _ xk ↦ xk + pnmStep f (Ω xk) (ω xk) xk)
      (∀ k, xSeq k ∈ starlikeSector xStar vStar ε δ) ∧
      (∀ k, (fderiv ℝ f (xSeq k) + Ω (xSeq k)).IsInvertible) ∧
      (∀ k, ‖xSeq (k + 1) - xStar‖ ≤ q * ‖xSeq k - xStar‖) ∧
      (∀ k, ‖xSeq k - xStar‖ ≤ q ^ k * ‖x₀ - xStar‖) ∧
      Tendsto xSeq atTop (𝓝 xStar) := by
  set N := (fderiv ℝ f xStar).ker; set R := (fderiv ℝ f xStar).range
  have : FiniteDimensional ℝ N := Module.finite_of_finrank_pos (by omega)
  obtain ⟨_, _, hPR_add_PN, _, _, _, _, _, _⟩ :=
    starProjection_splitting_of_range_eq_ker_orthogonal hRN
  have hker_proj : ∀ u ∈ N, u = ⟪vStar, u⟫_ℝ • vStar := fun u hu ↦ by
    have hv_ne : (⟨vStar, hv⟩ : N) ≠ 0 := by
      intro h0; simp [Subtype.ext_iff] at h0; simp [h0] at hv1
    have hspan : Submodule.span ℝ ({(⟨vStar, hv⟩ : N)} : Set N) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv_ne, hfin])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : ⟨u, hu⟩ ∈ _)
    have hcu : c • vStar = u := congrArg Subtype.val hc
    have hc_eq : ⟪vStar, u⟫_ℝ = c := by
      rw [← hcu, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
    rw [hc_eq, hcu]
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, C_R, hC_R, K₁, hK₁, K₂, hK₂, hStep⟩ :=
    exists_starlikeSector_pnm_step_contraction hf0 hf2 hf'' hRN hv hv1 htwo hΩ hω hΩN hωN
  let η := min (1 / 4 : ℝ) (q - 1 / 2); have hη : 0 < η := lt_min (by norm_num) (by linarith)
  let A := K₁ + 1 / 2; let K₃ := C_R + K₂
  let δ := min (min δ₁ (1 / 4 : ℝ)) (η / (2 * A))
  let ε := min ε₁ (min (η / (2 * (K₃ + 1))) (δ / (16 * C_R + 1)))
  have hδ : 0 < δ := by positivity
  have hε : 0 < ε := by positivity
  have hA_pos : (0 : ℝ) < A := by positivity
  have hK3_pos : (0 : ℝ) < K₃ + 1 := by positivity
  have hAδ : A * δ ≤ η / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hA_pos.le).trans_eq
    (by field_simp [hA_pos.ne'])
  have hKε : K₃ * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * (K₃ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc K₃ * ε ≤ (K₃ + 1) * (η / (2 * (K₃ + 1))) := mul_le_mul (by linarith) h1 hε.le hK3_pos.le
      _ = η / 2 := by field_simp [hK3_pos.ne']
  have hstep_inv : ∀ x ∈ starlikeSector xStar vStar ε δ,
      let e := x - xStar; let x' := x + pnmStep f (Ω x) (ω x) x; let e' := x' - xStar
      (fderiv ℝ f x + Ω x).IsInvertible ∧ x' ∈ starlikeSector xStar vStar ε δ ∧
      ‖e'‖ ≤ q * ‖e‖ := fun x hx ↦ by
    have hx₁ : x ∈ starlikeSector xStar vStar ε₁ δ₁ :=
      starlikeSector_mono (min_le_left _ _) ((min_le_left _ _).trans (min_le_left _ _)) hx
    obtain ⟨hinv, hR_bd, hN_bd, hd_bd⟩ := hStep x hx₁
    let e := x - xStar; let x' := x + pnmStep f (Ω x) (ω x) x; let e' := x' - xStar
    have ht_pos : 0 < ‖e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx.1)
    have hPR_lt := norm_starProjection_range_lt_of_mem_starlikeSector hRN hv hx
    have he_lt_ε : ‖e‖ < ε := hx.2.1
    have he_sq : ‖e‖ ^ 2 ≤ ε * ‖e‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right he_lt_ε.le (norm_nonneg _)
    have hd_eta : ‖e' - (1 / 2 : ℝ) • e‖ ≤ η * ‖e‖ := by
      calc ‖e' - (1 / 2 : ℝ) • e‖ ≤ A * (δ * ‖e‖) + K₃ * (ε * ‖e‖) := hd_bd.trans (add_le_add
            (mul_le_mul_of_nonneg_left hPR_lt.le hA_pos.le)
            (mul_le_mul_of_nonneg_left he_sq (by positivity)))
        _ = (A * δ + K₃ * ε) * ‖e‖ := by ring
        _ ≤ (η / 2 + η / 2) * ‖e‖ := by gcongr
        _ = η * ‖e‖ := by ring
    have he'_le : ‖e'‖ ≤ q * ‖e‖ := by
      have hhalf : ‖(1 / 2 : ℝ) • e‖ = (1 / 2 : ℝ) * ‖e‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      have hq_ge : 1 / 2 + η ≤ q := by linarith [min_le_right (1 / 4 : ℝ) (q - 1 / 2)]
      have htri := norm_le_norm_sub_add e' ((1 / 2 : ℝ) • e)
      calc ‖e'‖ ≤ (1 / 2 + η) * ‖e‖ := by rw [hhalf] at htri; linarith
        _ ≤ q * ‖e‖ := by gcongr
    have he'_lt_ε : ‖e'‖ < ε :=
      he'_le.trans_lt ((mul_le_of_le_one_left ht_pos.le hq2.le).trans_lt he_lt_ε)
    have hinner_e : (1 - δ) * ‖e‖ < ⟪vStar, N.starProjection e⟫_ℝ := by
      have hv_orth : ⟪vStar, e - N.starProjection e⟫_ℝ = 0 :=
        inner_eq_zero_symm.mpr ((Submodule.mem_orthogonal' N (e - N.starProjection e)).mp
          (N.sub_starProjection_mem_orthogonal e) vStar hv)
      have hdiff_in : ‖e‖ - ⟪vStar, N.starProjection e⟫_ℝ = ⟪vStar, ‖e‖ • vStar - e⟫_ℝ := by
        have hv_sq : ⟪vStar, ‖e‖ • vStar⟫_ℝ = ‖e‖ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
        have he_in : ⟪vStar, e⟫_ℝ = ⟪vStar, N.starProjection e⟫_ℝ := by
          have := inner_sub_right (𝕜 := ℝ) vStar e (N.starProjection e)
          rw [hv_orth] at this; linarith
        rw [inner_sub_right (𝕜 := ℝ), hv_sq, he_in]
      have hcs : ⟪vStar, ‖e‖ • vStar - e⟫_ℝ < δ * ‖e‖ :=
        (real_inner_le_norm _ _).trans_lt (by
          rw [hv1, one_mul, norm_sub_rev]; exact norm_sub_norm_smul_lt_of_mem_starlikeSector hx)
      linarith
    have hinner_e' : (1 / 4 : ℝ) * ‖e‖ ≤ ⟪vStar, N.starProjection e'⟫_ℝ := by
      have h1 : ‖N.starProjection e' - (1 / 2 : ℝ) • N.starProjection e‖ ≤
          (K₁ * δ + K₂ * ε) * ‖e‖ :=
        hN_bd.trans ((add_le_add (mul_le_mul_of_nonneg_left hPR_lt.le hK₁.le)
          (mul_le_mul_of_nonneg_left he_sq hK₂.le)).trans_eq (by ring))
      have h2 : ⟪vStar, (1 / 2 : ℝ) • N.starProjection e - N.starProjection e'⟫_ℝ ≤
          (K₁ * δ + K₂ * ε) * ‖e‖ :=
        (real_inner_le_norm _ _).trans (by rw [hv1, one_mul, norm_sub_rev]; exact h1)
      have h3 : (1 / 2 : ℝ) * ⟪vStar, N.starProjection e⟫_ℝ - ⟪vStar, N.starProjection e'⟫_ℝ ≤
          (K₁ * δ + K₂ * ε) * ‖e‖ := by
        rwa [inner_sub_right, real_inner_smul_right] at h2
      have hAδ' : (1 / 2 + K₁) * δ ≤ η / 2 := by
        calc (1 / 2 + K₁) * δ = A * δ := by dsimp [A]; ring
          _ ≤ η / 2 := hAδ
      have hK₂ε : K₂ * ε ≤ η / 2 :=
        (mul_le_mul_of_nonneg_right (by dsimp [K₃]; linarith : K₂ ≤ K₃) hε.le).trans hKε
      have hη4 : η ≤ 1 / 4 := min_le_left _ _
      have h1' : ((1 / 2 : ℝ) - (1 / 2 + K₁) * δ - K₂ * ε) * ‖e‖ ≤
          ⟪vStar, N.starProjection e'⟫_ℝ := by
        have h4 : (1 / 2 : ℝ) * ((1 - δ) * ‖e‖) ≤ (1 / 2 : ℝ) * ⟪vStar, N.starProjection e⟫_ℝ :=
          mul_le_mul_of_nonneg_left hinner_e.le (by norm_num)
        linarith
      have hcoeff : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) - (1 / 2 + K₁) * δ - K₂ * ε := by linarith
      exact (mul_le_mul_of_nonneg_right hcoeff ht_pos.le).trans h1'
    set α := ⟪vStar, N.starProjection e'⟫_ℝ
    have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hinner_e'
    have hNe' : N.starProjection e' = α • vStar := hker_proj _ (N.starProjection_apply_mem e')
    have hNe'_norm : ‖N.starProjection e'‖ = α := by
      rw [hNe', norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hv1, mul_one]
    have he'_pos : 0 < ‖e'‖ := lt_of_lt_of_le hα_pos (hNe'_norm ▸ N.norm_starProjection_apply_le e')
    have hα_ge : (1 / 4 : ℝ) * ‖e‖ ≤ ‖e'‖ :=
      hinner_e'.trans (hNe'_norm ▸ N.norm_starProjection_apply_le e')
    have hdev : ‖e' - ‖e'‖ • vStar‖ ≤ 2 * C_R * ‖e‖ ^ 2 := by
      have hsum : R.starProjection e' + N.starProjection e' = e' := by
        simpa using DFunLike.congr_fun hPR_add_PN e'
      have he'_split : e' - ‖e'‖ • vStar = R.starProjection e' + (α - ‖e'‖) • vStar := by
        have hsub : e' = R.starProjection e' + α • vStar := hsum.symm.trans (by rw [hNe'])
        calc e' - ‖e'‖ • vStar = (R.starProjection e' + α • vStar) - ‖e'‖ • vStar :=
              congrArg (· - ‖e'‖ • vStar) hsub
          _ = R.starProjection e' + (α - ‖e'‖) • vStar := by rw [sub_smul]; abel
      have hα_diff : |α - ‖e'‖| ≤ ‖R.starProjection e'‖ := by
        rw [← hNe'_norm]
        have hsub_eq : N.starProjection e' - e' = -R.starProjection e' := by
          calc N.starProjection e' - e'
              = N.starProjection e' - (R.starProjection e' + N.starProjection e') :=
                congrArg (N.starProjection e' - ·) hsum.symm
            _ = -R.starProjection e' := by abel
        calc |‖N.starProjection e'‖ - ‖e'‖| ≤ ‖N.starProjection e' - e'‖ := abs_norm_sub_norm_le _ _
          _ = ‖R.starProjection e'‖ := by rw [hsub_eq, norm_neg]
      calc ‖e' - ‖e'‖ • vStar‖ ≤ ‖R.starProjection e'‖ + ‖(α - ‖e'‖) • vStar‖ := by
            rw [he'_split]; exact norm_add_le _ _
        _ = ‖R.starProjection e'‖ + |α - ‖e'‖| := by rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]
        _ ≤ 2 * ‖R.starProjection e'‖ := by linarith
        _ ≤ 2 * (C_R * ‖e‖ ^ 2) := by gcongr
        _ = 2 * C_R * ‖e‖ ^ 2 := by ring
    have hang_lt : ‖‖e'‖⁻¹ • e' - vStar‖ < δ := by
      have hvec_eq : ‖e'‖⁻¹ • e' - vStar = ‖e'‖⁻¹ • (e' - ‖e'‖ • vStar) := by
        rw [smul_sub (‖e'‖⁻¹) e' (‖e'‖ • vStar), smul_smul, inv_mul_cancel₀ he'_pos.ne', one_smul]
      have hscale : ‖‖e'‖⁻¹ • e' - vStar‖ = ‖e' - ‖e'‖ • vStar‖ / ‖e'‖ := by
        rw [hvec_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he'_pos), inv_mul_eq_div]
      have h8C : 8 * C_R * ε < δ := by
        have hε_δ : ε ≤ δ / (16 * C_R + 1) := (min_le_right _ _).trans (min_le_right _ _)
        have hdiv_pos : 0 < δ / (16 * C_R + 1) := by positivity
        have hlt_mul : 8 * C_R < 16 * C_R + 1 := by linarith
        calc 8 * C_R * ε ≤ 8 * C_R * (δ / (16 * C_R + 1)) := by gcongr
          _ < (16 * C_R + 1) * (δ / (16 * C_R + 1)) :=
              mul_lt_mul_of_pos_right hlt_mul hdiv_pos
          _ = δ := by field_simp [(by positivity : 0 < 16 * C_R + 1)]
      calc ‖‖e'‖⁻¹ • e' - vStar‖ = ‖e' - ‖e'‖ • vStar‖ / ‖e'‖ := hscale
        _ ≤ (2 * C_R * ‖e‖ ^ 2) / ((1 / 4 : ℝ) * ‖e‖) :=
            div_le_div₀ (by positivity) hdev (by positivity) hα_ge
        _ = 8 * C_R * ‖e‖ := by field_simp [ht_pos.ne']; ring
        _ < 8 * C_R * ε := mul_lt_mul_of_pos_left he_lt_ε (by positivity)
        _ < δ := h8C
    exact ⟨hinv, ⟨sub_ne_zero.mp (norm_pos_iff.mp he'_pos), he'_lt_ε, hang_lt⟩, he'_le⟩
  refine ⟨ε, hε, δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  let xSeq : ℕ → E := Nat.rec x₀ (fun _ xk ↦ xk + pnmStep f (Ω xk) (ω xk) xk)
  have hmem : ∀ k, xSeq k ∈ starlikeSector xStar vStar ε δ := fun k ↦ by
    induction k with
    | zero => exact hx₀
    | succ k ih => exact (hstep_inv (xSeq k) ih).2.1
  have hstep_bd : ∀ k, ‖xSeq (k + 1) - xStar‖ ≤ q * ‖xSeq k - xStar‖ := fun k ↦
    (hstep_inv (xSeq k) (hmem k)).2.2
  have hpow : ∀ k, ‖xSeq k - xStar‖ ≤ q ^ k * ‖x₀ - xStar‖ := fun k ↦ by
    induction k with
    | zero => simp [xSeq]
    | succ k ih => exact (hstep_bd k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
        (by ring))
  refine ⟨hmem, fun k ↦ (hstep_inv (xSeq k) (hmem k)).1, hstep_bd, hpow, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) hpow ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq2).mul_const ‖x₀ - xStar‖

end StarlikeConvergence

/-! ### 5. Explicit two-dimensional positive and negative witnesses -/

section Witnesses

/-- Explicit $2$-regular witness on `EuclideanSpace ℝ (Fin 2)`:
`(x₀, x₁) ↦ (x₀ + x₁², x₀ x₁ + x₁² / 2)`. -/
def twoRegWitnessPos (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 + x 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 0 * x 1 + x 1 ^ 2 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `TwoRegularity.twoRegWitnessPos`. -/
theorem twoRegWitnessPos_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoRegWitnessPos x =
      (x 0 + x 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 0 * x 1 + x 1 ^ 2 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

@[simp, grind =]
theorem twoRegWitnessPos_apply_zero : twoRegWitnessPos 0 = 0 := by
  simp [twoRegWitnessPos_def]

/-- Explicit non-$2$-regular counterexample on `EuclideanSpace ℝ (Fin 2)`:
`(x₀, x₁) ↦ (x₀ + x₁², x₀ x₁)`. -/
def twoRegWitnessNeg (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (x 0 + x 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `TwoRegularity.twoRegWitnessNeg`. -/
theorem twoRegWitnessNeg_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoRegWitnessNeg x =
      (x 0 + x 1 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x 0 * x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

@[simp, grind =]
theorem twoRegWitnessNeg_apply_zero : twoRegWitnessNeg 0 = 0 := by
  simp [twoRegWitnessNeg_def]

private lemma twoRegWitnessPos_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt twoRegWitnessPos
      ((p0 + (2 * x 1) • p1).smulRight e0 + (x 1 • p0 + (x 0 + x 1) • p1).smulRight e1) x := by
  intro e0 e1 p0 p1
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z) p1 x := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * x 1) • p1) x := by
    have h := hp1.mul hp1
    have hf : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z) * fun z ↦ p1 z) = fun z ↦ z 1 ^ 2 := by
      ext z; simp [p1, pow_two]
    have hl : p1 x • p1 + p1 x • p1 = (2 * x 1) • p1 := by ext u; simp [p1]; ring
    rwa [hf, hl] at h
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1 ^ 2)
      (p0 + (2 * x 1) • p1) x := hp0.add hsq
  have hhalf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2 / 2) (x 1 • p1) x := by
    have hsm := hsq.const_mul (1 / 2 : ℝ)
    have hf : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z 1 ^ 2) = fun z ↦ z 1 ^ 2 / 2 := by
      ext z; ring
    have hl : ((1 / 2 : ℝ) • ((2 * x 1) • p1)) = x 1 • p1 := by ext u; simp [smul_smul]
    rwa [hf, hl] at hsm
  have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1)
      (x 0 • p1 + x 1 • p0) x := hp0.mul hp1
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1 + z 1 ^ 2 / 2)
      (x 1 • p0 + (x 0 + x 1) • p1) x := by
    have hsum := hmul.add hhalf
    have hl : (x 0 • p1 + x 1 • p0) + x 1 • p1 = x 1 • p0 + (x 0 + x 1) • p1 := by
      ext u; simp; ring
    rwa [hl] at hsum
  exact (h1.smul_const e0).add (h2.smul_const e1)

private lemma twoRegWitnessNeg_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt twoRegWitnessNeg
      ((p0 + (2 * x 1) • p1).smulRight e0 + (x 1 • p0 + x 0 • p1).smulRight e1) x := by
  intro e0 e1 p0 p1
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p0 z) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z) p1 x := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * x 1) • p1) x := by
    have h := hp1.mul hp1
    have hf : ((fun z : EuclideanSpace ℝ (Fin 2) ↦ p1 z) * fun z ↦ p1 z) = fun z ↦ z 1 ^ 2 := by
      ext z; simp [p1, pow_two]
    have hl : p1 x • p1 + p1 x • p1 = (2 * x 1) • p1 := by ext u; simp [p1]; ring
    rwa [hf, hl] at h
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1 ^ 2)
      (p0 + (2 * x 1) • p1) x := hp0.add hsq
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1)
      (x 1 • p0 + x 0 • p1) x := by
    have h := hp0.mul hp1
    have hl : p0 x • p1 + p1 x • p0 = x 1 • p0 + x 0 • p1 := by ext u; simp [p0, p1]; ring
    rwa [hl] at h
  exact (h1.smul_const e0).add (h2.smul_const e1)

private lemma fin2_rank1_proj_facts
    {T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hT : T = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :
    T.range = T.kerᗮ ∧ Module.finrank ℝ T.ker = 1 ∧
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ T.ker ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        T.rangeᗮ.starProjection y = (y 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  subst hT
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; simp [e0] at this
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp [e1] at this
  have hker_iff (u : EuclideanSpace ℝ (Fin 2)) : u ∈ (p0.smulRight e0).ker ↔ u 0 = 0 := by
    simp [LinearMap.mem_ker, p0, he0_ne]
  have hrange_iff (y : EuclideanSpace ℝ (Fin 2)) : y ∈ (p0.smulRight e0).range ↔ y 1 = 0 := by
    constructor
    · rintro ⟨u, hu⟩
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hu
      simpa [e0] using this.symm
    · intro hy; refine ⟨(y 0) • e0, ?_⟩; ext i
      fin_cases i <;> simp [p0, e0, hy]
  have hRN : (p0.smulRight e0).range = (p0.smulRight e0).kerᗮ := by
    ext y; rw [hrange_iff, Submodule.mem_orthogonal]
    constructor
    · intro hy u hu; rw [PiLp.inner_apply, Fin.sum_univ_two, (hker_iff u).mp hu]; simp [hy]
    · intro horth
      have := horth e1 ((hker_iff e1).mpr (by simp [e1]))
      simpa [PiLp.inner_apply, Fin.sum_univ_two, e1] using this
  have hker_span : (p0.smulRight e0).ker = Submodule.span ℝ {e1} := by
    ext u; rw [hker_iff, Submodule.mem_span_singleton]
    exact ⟨fun hu ↦ ⟨u 1, by ext i; fin_cases i <;> simp [e1, hu]⟩,
      fun ⟨c, hc⟩ ↦ by rw [← hc]; simp [e1]⟩
  have hfin : Module.finrank ℝ (p0.smulRight e0).ker = 1 := by
    rw [hker_span, finrank_span_singleton he1_ne]
  refine ⟨hRN, hfin, (hker_iff e1).mpr (by simp [e1]), fun y ↦ ?_⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [Submodule.mem_orthogonal]; intro r hr
    rw [PiLp.inner_apply, Fin.sum_univ_two, (hrange_iff r).mp hr]; simp
  · intro w hw; rw [orthogonal_range_eq_ker hRN, hker_iff] at hw
    rw [PiLp.inner_apply, Fin.sum_univ_two, hw]; simp

/-- Joint non-vacuity witness for starlike perturbed Newton bounds and linear convergence on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem twoRegWitnessPos_pnm_witness :
    let vStar := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    twoRegWitnessPos 0 = 0 ∧ ContDiff ℝ ⊤ twoRegWitnessPos ∧
    (fderiv ℝ twoRegWitnessPos 0).range = (fderiv ℝ twoRegWitnessPos 0).kerᗮ ∧
    Module.finrank ℝ (fderiv ℝ twoRegWitnessPos 0).ker = 1 ∧
    vStar ∈ (fderiv ℝ twoRegWitnessPos 0).ker ∧ ‖vStar‖ = 1 ∧
    IsTwoRegularAt twoRegWitnessPos 0 vStar ∧
    ∃ ε > 0, ∃ δ > 0, ∀ x₀ ∈ starlikeSector 0 vStar ε δ,
      let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) :=
        Nat.rec x₀ (fun _ xk ↦ xk + pnmStep twoRegWitnessPos 0 0 xk)
      (∀ k, xSeq k ∈ starlikeSector 0 vStar ε δ) ∧
      (∀ k, (fderiv ℝ twoRegWitnessPos (xSeq k)).IsInvertible) ∧
      (∀ k, ‖xSeq (k + 1) - 0‖ ≤ (3 / 4 : ℝ) * ‖xSeq k - 0‖) ∧
      Tendsto xSeq atTop (𝓝 0) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hf0 : twoRegWitnessPos 0 = 0 := by simp [twoRegWitnessPos]
  have hcd : ContDiff ℝ ⊤ twoRegWitnessPos := by
    have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := p0.contDiff
    have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := p1.contDiff
    exact ((h0.add (h1.pow 2)).smul contDiff_const).add
      (((h0.mul h1).add ((h1.pow 2).div_const 2)).smul contDiff_const)
  have hf' : fderiv ℝ twoRegWitnessPos = fun x ↦
      (p0 + (2 * x 1) • p1).smulRight e0 + (x 1 • p0 + (x 0 + x 1) • p1).smulRight e1 :=
    funext fun x ↦ (twoRegWitnessPos_hasFDerivAt x).fderiv
  have hf'0 : fderiv ℝ twoRegWitnessPos 0 = p0.smulRight e0 := by simp [hf']
  obtain ⟨hRN, hfin, hv_mem, hproj⟩ := fin2_rank1_proj_facts hf'0
  have hf''0 : fderiv ℝ (fderiv ℝ twoRegWitnessPos) 0 e1 =
      (2 : ℝ) • p1.smulRight e0 + (p0 + p1).smulRight e1 := by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (2 • p1).smulRight (p1.smulRight e0) + p1.smulRight (p0.smulRight e1) +
        (p0 + p1).smulRight (p1.smulRight e1)
    have hfd_eq : fderiv ℝ twoRegWitnessPos = fun x ↦ p0.smulRight e0 + L x := by
      rw [hf']; ext x u i; fin_cases i <;> simp [L, p0, p1, e0, e1]
    have hfd2 : fderiv ℝ (fderiv ℝ twoRegWitnessPos) 0 = L := by
      rw [hfd_eq]; exact ((L.hasFDerivAt).const_add (p0.smulRight e0)).fderiv
    rw [hfd2]; ext u i; fin_cases i <;> simp [L, p0, p1, e0, e1]
  have htwo : IsTwoRegularAt twoRegWitnessPos 0 e1 := by
    rw [isTwoRegularAt_iff]
    let invOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      p0.smulRight e0 + (p1 - p0).smulRight e1
    have hT_apply (u : EuclideanSpace ℝ (Fin 2)) :
        (fderiv ℝ twoRegWitnessPos 0 + (fderiv ℝ twoRegWitnessPos 0).rangeᗮ.starProjection ∘L
          fderiv ℝ (fderiv ℝ twoRegWitnessPos) 0 e1) u = (u 0) • e0 + (u 0 + u 1) • e1 := by
      rw [add_apply, ContinuousLinearMap.comp_apply, hproj, hf'0, hf''0]
      ext j; fin_cases j <;> simp [p0, p1, e0, e1]
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := invOp) ?_ ?_
    · ext u i; rw [ContinuousLinearMap.comp_apply, hT_apply (invOp u)]
      fin_cases i <;> simp [invOp, p0, p1, e0, e1]
    · ext y i; rw [ContinuousLinearMap.comp_apply, hT_apply y]
      fin_cases i <;> simp [invOp, p0, p1, e0, e1]
  have hf'' : (fun x ↦ fderiv ℝ (fderiv ℝ twoRegWitnessPos) x -
      fderiv ℝ (fderiv ℝ twoRegWitnessPos) 0) =O[𝓝 0] fun x ↦ x - 0 := by
    have hcd1 : ContDiff ℝ ⊤ (fderiv ℝ twoRegWitnessPos) := hcd.fderiv_right (m := ⊤) (by simp)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ twoRegWitnessPos)) 0 :=
      ((hcd1.contDiffAt (x := 0)).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    simpa using hdiff.isBigO_sub
  have hΩN0 : (fun x ↦ (fderiv ℝ twoRegWitnessPos 0).ker.starProjection ∘L
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) =O[𝓝 0]
      fun x ↦ ‖(fderiv ℝ twoRegWitnessPos 0).range.starProjection (x - 0)‖ + ‖x - 0‖ ^ 2 := by
    simpa only [ContinuousLinearMap.comp_zero] using Asymptotics.isBigO_zero _ _
  have hωN0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (fderiv ℝ twoRegWitnessPos 0).ker.starProjection (0 : EuclideanSpace ℝ (Fin 2))) =O[𝓝 0]
      fun x ↦ ‖x - 0‖ * ‖(fderiv ℝ twoRegWitnessPos 0).range.starProjection (x - 0)‖ +
        ‖x - 0‖ ^ 3 := by
    simpa only [map_zero] using Asymptotics.isBigO_zero _ _
  obtain ⟨ε, hε, δ, hδ, hconv⟩ := exists_starlikeSector_pnm_convergence_of_finrank_ker_eq_one hf0
    ((hcd.contDiffAt (x := 0)).of_le (by simp)) hf'' hRN hfin hv_mem he1_norm htwo
    (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _) hΩN0 hωN0
    (q := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨hf0, hcd, hRN, hfin, hv_mem, he1_norm, htwo, ε, hε, δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hm, hi, hb, _, ht⟩ := hconv x₀ hx₀
  exact ⟨hm, fun k ↦ by simpa using hi k, hb, ht⟩

/-- Sharpness counterexample: `twoRegWitnessNeg` fails $2$-regularity along every null vector
and admits non-invertible Jacobian points in every starlike sector around `0` along `e₂`. -/
theorem twoRegWitnessNeg_counterexample :
    twoRegWitnessNeg 0 = 0 ∧
    (fderiv ℝ twoRegWitnessNeg 0).range = (fderiv ℝ twoRegWitnessNeg 0).kerᗮ ∧
    (∀ v ∈ (fderiv ℝ twoRegWitnessNeg 0).ker, ¬ IsTwoRegularAt twoRegWitnessNeg 0 v) ∧
    (∀ ε > 0, ∀ δ > 0, ∃ x ∈ starlikeSector 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ε δ,
      ¬ (fderiv ℝ twoRegWitnessNeg x).IsInvertible) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp [e1] at this
  have hf0 : twoRegWitnessNeg 0 = 0 := by simp [twoRegWitnessNeg]
  have hf' : fderiv ℝ twoRegWitnessNeg = fun x ↦
      (p0 + (2 * x 1) • p1).smulRight e0 + (x 1 • p0 + x 0 • p1).smulRight e1 :=
    funext fun x ↦ (twoRegWitnessNeg_hasFDerivAt x).fderiv
  have hf'0 : fderiv ℝ twoRegWitnessNeg 0 = p0.smulRight e0 := by simp [hf']
  obtain ⟨hRN, _, _, hproj⟩ := fin2_rank1_proj_facts hf'0
  refine ⟨hf0, hRN, fun v hv htwo ↦ ?_, fun ε hε δ hδ ↦ ?_⟩
  · have hv0 : v 0 = 0 := by
      have h := LinearMap.mem_ker.mp hv; rw [hf'0] at h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
      simpa [p0, e0] using h1
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (2 • p1).smulRight (p1.smulRight e0) + p1.smulRight (p0.smulRight e1) +
        p0.smulRight (p1.smulRight e1)
    have hfd_eq : fderiv ℝ twoRegWitnessNeg = fun x ↦ p0.smulRight e0 + L x := by
      rw [hf']; ext x u i; fin_cases i <;> simp [L, p0, p1, e0, e1]
    have hf''v : fderiv ℝ (fderiv ℝ twoRegWitnessNeg) 0 v = L v := by
      rw [hfd_eq, ((L.hasFDerivAt).const_add (p0.smulRight e0)).fderiv]
    have hzero : twoRegularOp twoRegWitnessNeg 0 v e1 = 0 := by
      rw [twoRegularOp_apply, hproj, hf'0, hf''v]
      ext i; fin_cases i <;> simp [L, p0, p1, e0, e1, hv0]
    exact he1_ne (htwo.injective (by simpa using hzero))
  · let t := min (ε / 4) (min (δ / 8) (1 / 4 : ℝ))
    have ht_pos : 0 < t := by positivity
    have ht_le_1 : t ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    let x : EuclideanSpace ℝ (Fin 2) := (2 * t ^ 2) • e0 + t • e1
    have hx_coord : x 0 = 2 * t ^ 2 ∧ x 1 = t := by simp [x, e0, e1]
    have hx_diff : ‖x - t • e1‖ = 2 * t ^ 2 := by
      have hsq : ‖(2 * t ^ 2) • e0‖ = 2 * t ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; simp [e0]
      simpa [x, add_sub_cancel_right] using hsq
    have hx_norm_ge : t ≤ ‖x‖ := by
      have hsq_ge : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [sq_nonneg (x 0)]
      rw [hx_coord.2] at hsq_ge
      nlinarith [norm_nonneg x]
    have hx_norm_lt : ‖x‖ < ε := by
      have hle : ‖x‖ ≤ 2 * t ^ 2 + t := (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          abs_of_pos ht_pos, he1_norm, mul_one, show ‖e0‖ = 1 by simp [e0], mul_one])
      have ht_eps : t ≤ ε / 4 := min_le_left _ _
      nlinarith
    have hx_ang : ‖‖x‖⁻¹ • x - e1‖ < δ := by
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le ht_pos hx_norm_ge
      have hdev : ‖x - ‖x‖ • e1‖ ≤ 4 * t ^ 2 := by
        have ht_norm : t = ‖t • e1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he1_norm, mul_one]
        have hdiff_norm : |t - ‖x‖| ≤ 2 * t ^ 2 := by
          nth_rw 1 [ht_norm]; rw [← hx_diff, norm_sub_rev]
          exact abs_norm_sub_norm_le (t • e1) x
        calc ‖x - ‖x‖ • e1‖ ≤ ‖x - t • e1‖ + ‖(t - ‖x‖) • e1‖ := by
              rw [show x - ‖x‖ • e1 = (x - t • e1) + (t - ‖x‖) • e1 by rw [sub_smul]; abel]
              exact norm_add_le _ _
          _ = 2 * t ^ 2 + |t - ‖x‖| := by
              rw [hx_diff, norm_smul, Real.norm_eq_abs, he1_norm, mul_one]
          _ ≤ 4 * t ^ 2 := by linarith
      have hscale : ‖‖x‖⁻¹ • x - e1‖ = ‖x - ‖x‖ • e1‖ / ‖x‖ := by
        rw [show ‖x‖⁻¹ • x - e1 = ‖x‖⁻¹ • (x - ‖x‖ • e1) by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_eq_div]
      have ht_delta : t ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
      calc ‖‖x‖⁻¹ • x - e1‖ = ‖x - ‖x‖ • e1‖ / ‖x‖ := hscale
        _ ≤ (4 * t ^ 2) / t := div_le_div₀ (by positivity) hdev ht_pos hx_norm_ge
        _ = 4 * t := by field_simp [ht_pos.ne']
        _ < δ := by linarith
    refine ⟨x, ⟨fun h0 ↦ by simp [h0] at hx_norm_ge; linarith, by simpa using hx_norm_lt,
      by simpa using hx_ang⟩, fun hinv ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin 2) := (-2 * t) • e0 + e1
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h0; simp [w, e0, e1] at this
    have hw_ker : fderiv ℝ twoRegWitnessNeg x w = 0 := by
      rw [hf']; ext i; fin_cases i
      · simp [w, p0, p1, hx_coord.1, hx_coord.2, e0, e1]
      · simp [w, p0, p1, hx_coord.1, hx_coord.2, e0, e1]; ring
    exact hw_ne (hinv.injective (by simpa using hw_ker))

end Witnesses

end TwoRegularity

end
