module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.LindebergSwap

import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

/-!
# Single-Step Hybrid Lindeberg Bounds for Bulk Gap Comparison

Auxiliary truncated-moment, uniform hybrid rigidity/resolvent, and single-coordinate Lindeberg
swap bounds supporting `GapComparison.exists_ou_matched_gap_comparison`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Truncated fifth-moment bound and uniform hybrid rigidity -/

section HybridBounds

/-- Fifth absolute moment bound for centered truncated entries. -/
theorem abs_fifth_moment_truncCentered_le {N k : ℕ} (hN : 1 ≤ N) (hk6 : 6 ≤ k)
    {K M_all : ℝ} (hK1 : 1 ≤ K) (hMK : M_all ≤ K ^ (k - 1))
    {α : Measure ℝ} [IsProbabilityMeasure α]
    (hmean : ∫ y, y ∂α = 0)
    (hlp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) k α)
    (hmom : ∫ y, |Real.sqrt N * y| ^ k ∂α ≤ M_all) :
    ∫ t, |t| ^ 5 ∂(α.map (truncCentered (K / Real.sqrt N) α)) ≤
      32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  set R : ℝ := K / Real.sqrt N
  have hR : 0 ≤ R := div_nonneg hK.le hsqN.le
  set c : ℝ := ∫ y, bggTruncR R y ∂α
  have hc_le : |c| ≤ 1 / Real.sqrt N := by
    have h1 := bgg_abs_int_truncR_le hN (by omega) hK hmean hlp hmom
    calc |c| ≤ M_all / (Real.sqrt N * K ^ (k - 1)) := h1
      _ ≤ K ^ (k - 1) / (Real.sqrt N * K ^ (k - 1)) :=
          div_le_div_of_nonneg_right hMK (by positivity)
      _ = 1 / Real.sqrt N := by field_simp [hsqN.ne', (pow_pos hK (k - 1)).ne']
  have hsqN5 : ((Real.sqrt N) ^ 5)⁻¹ = (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ _) 5, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_neg hN_pos.le]
    congr 1; norm_num
  have hint_k : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ k) α := by
    simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
  have hint_5 : Integrable (fun y : ℝ ↦ |y| ^ 5) α := by
    have h5_lp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) 5 α :=
      hlp.mono_exponent (by exact_mod_cast (by omega : 5 ≤ k))
    have h := h5_lp.integrable_norm_pow (by norm_num)
    refine (h.const_mul ((Real.sqrt N) ^ 5)⁻¹).mono'
      (continuous_abs.measurable.pow_const 5).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_of_pos hsqN, mul_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 5 hsqN.ne')]
  have hmom5 : ∫ y, |y| ^ 5 ∂α ≤ (M_all + 1) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    have hsc : ∫ y, |Real.sqrt N * y| ^ 5 ∂α ≤ M_all + 1 := by
      have h5_int : Integrable (fun y : ℝ ↦ |Real.sqrt N * y| ^ 5) α := by
        have h5_lp : MemLp (fun y : ℝ ↦ Real.sqrt N * y) 5 α :=
          hlp.mono_exponent (by exact_mod_cast (by omega : 5 ≤ k))
        simpa only [Real.norm_eq_abs] using h5_lp.integrable_norm_pow (by norm_num)
      calc ∫ y, |Real.sqrt N * y| ^ 5 ∂α
          ≤ ∫ y, (|Real.sqrt N * y| ^ k + 1) ∂α := by
            refine integral_mono h5_int (hint_k.add (integrable_const 1)) fun y ↦ ?_
            rcases le_total |Real.sqrt N * y| 1 with h1 | h1
            · have h2 : |Real.sqrt N * y| ^ 5 ≤ (1 : ℝ) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) h1 5
              rw [one_pow] at h2
              linarith [pow_nonneg (abs_nonneg (Real.sqrt N * y)) k]
            · have : |Real.sqrt N * y| ^ 5 ≤ |Real.sqrt N * y| ^ k :=
                pow_le_pow_right₀ h1 (by omega)
              linarith
        _ = (∫ y, |Real.sqrt N * y| ^ k ∂α) + 1 := by
            rw [integral_add hint_k (integrable_const 1)]; simp
        _ ≤ M_all + 1 := by linarith
    have heq : (fun y : ℝ ↦ |y| ^ 5) = fun y ↦ ((Real.sqrt N) ^ 5)⁻¹ * |Real.sqrt N * y| ^ 5 := by
      funext y
      rw [abs_mul, abs_of_pos hsqN, mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 5 hsqN.ne')]
    rw [heq, integral_const_mul, hsqN5, mul_comm]
    exact mul_le_mul_of_nonneg_right hsc (by positivity)
  have hc5 : |c| ^ 5 ≤ (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
    calc |c| ^ 5 ≤ (1 / Real.sqrt N) ^ 5 := pow_le_pow_left₀ (abs_nonneg c) hc_le 5
      _ = ((Real.sqrt N) ^ 5)⁻¹ := by rw [one_div, inv_pow]
      _ = (N : ℝ) ^ (-(5 / 2 : ℝ)) := hsqN5
  rw [integral_map (measurable_truncCentered R α).aemeasurable
    (by fun_prop : Continuous fun t : ℝ ↦ |t| ^ 5).aestronglyMeasurable]
  have hint_tc5 : Integrable (fun y : ℝ ↦ |truncCentered R α y| ^ 5) α :=
    Integrable.of_bound
      (((by fun_prop : Continuous fun t : ℝ ↦ |t| ^ 5).measurable.comp
        (measurable_truncCentered R α)).aestronglyMeasurable)
      ((2 * R) ^ 5) (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncCentered_le hR α y) 5)
  have hpt (y : ℝ) : |truncCentered R α y| ^ 5 ≤ 32 * (|y| ^ 5 + |c| ^ 5) := by
    rw [truncCentered_def]
    have h1 : |bggTruncR R y - c| ≤ 2 * max |y| |c| := by
      calc |bggTruncR R y - c| ≤ |bggTruncR R y| + |c| := abs_sub _ _
        _ ≤ |y| + |c| := add_le_add (bgg_abs_truncR_le_abs R y) le_rfl
        _ ≤ 2 * max |y| |c| := by linarith [le_max_left |y| |c|, le_max_right |y| |c|]
    calc |bggTruncR R y - c| ^ 5
        ≤ (2 * max |y| |c|) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) h1 5
      _ = 32 * (max |y| |c|) ^ 5 := by rw [mul_pow]; norm_num
      _ ≤ 32 * (|y| ^ 5 + |c| ^ 5) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rcases le_total |y| |c| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg y) 5]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg c) 5]
  calc ∫ y, |truncCentered R α y| ^ 5 ∂α
      ≤ ∫ y, 32 * (|y| ^ 5 + |c| ^ 5) ∂α :=
        integral_mono hint_tc5 ((hint_5.add (integrable_const _)).const_mul _) hpt
    _ = 32 * ((∫ y, |y| ^ 5 ∂α) + |c| ^ 5) := by
        rw [integral_const_mul, integral_add hint_5 (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ 32 * ((M_all + 1) * (N : ℝ) ^ (-(5 / 2 : ℝ)) + (N : ℝ) ^ (-(5 / 2 : ℝ))) := by gcongr
    _ = 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by ring

/-- Uniform rigidity and local resolvent bound for any hybrid of truncated `ν` and `μ_t₀`. -/
theorem hybrid_rigidity_and_resolvent_bound {N : ℕ} (hN1 : 1 ≤ N)
    {c₁ c₂ c₃ δ τ C_tr : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    (hR_pos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ) + δ))
    (hrig_N : ∀ (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ p, IsProbabilityMeasure (α p)],
      (∀ p, ∫ x, x ∂(α p) = 0) →
      (∀ i j : Fin N, i ≠ j → (c₁ / 12) / (N : ℝ) ≤ ∫ x, x ^ 2 ∂(α (upperIdx i j))) →
      (∀ i j : Fin N, ∫ x, x ^ 2 ∂(α (upperIdx i j)) ≤ (3 * c₂ + 3) / (N : ℝ)) →
      (∀ i : Fin N,
        |∑ j : Fin N, (∫ x, x ^ 2 ∂(α (upperIdx i j))) - 1| ≤ (c₃ + 5) / (N : ℝ)) →
      (∀ p, ∀ᵐ x ∂(α p), |x| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) →
      ∃ Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
        MeasurableSet Ω_rig ∧
        (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-(20 : ℝ)) ∧
        (∀ x ∈ Ω_rig,
          (∀ k' : Fin N,
            |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k'.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k'| ≤
              40 * (N : ℝ) ^ (4 * τ) *
                ((min (k'.val + 1) (N - k'.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
          (∑ k' : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k'.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k') ^ 2 ≤
            9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) ∧
          (∀ z : ℂ, |z.re| ≤ 5 → (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im →
            z.im ≤ localLawEtaMax (c₁ / 12) (3 * c₂ + 3) →
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper x - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
            (∀ i : Fin N,
              ‖(symMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) * localLawControl N z) ∧
            (∀ i j : Fin N, i ≠ j →
              ‖(symMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
                (N : ℝ) ^ (τ / 2) * localLawControl N z))) ∧
        Integrable (fun x ↦ ∑ k' : Fin N,
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k'.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k') ^ 2) (Measure.pi α) ∧
        ∫ x, ∑ k' : Fin N,
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀ (k'.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k') ^ 2 ∂(Measure.pi α) ≤
          (N : ℝ) ^ (-(1 : ℝ) + 9 * τ))
    (ν μ_t₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] [∀ p, IsProbabilityMeasure (μ_t₀ p)]
    (hν_lo : ∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p))
    (hν_hi : ∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ))
    (hν_row : ∀ i : Fin N, |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hμ_lo : ∀ p, p.1.1 ≠ p.1.2 → (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t₀ p))
    (hμ_hi : ∀ p, ∫ y, y ^ 2 ∂(μ_t₀ p) ≤ (3 * c₂ + 2) / (N : ℝ))
    (hmatch_2off : ∀ p, p.1.1 ≠ p.1.2 → ∫ y, y ^ 2 ∂(μ_t₀ p) = ∫ y, y ^ 2 ∂(ν p))
    (hmatch_2diag : ∀ p, p.1.1 = p.1.2 →
      |∫ y, y ^ 2 ∂(μ_t₀ p) - ∫ y, y ^ 2 ∂(ν p)| ≤ 2 / (N : ℝ))
    (hvar_shift_ν : ∀ p,
      |∫ r, r ^ 2 ∂((ν p).map (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (ν p))) -
        ∫ y, y ^ 2 ∂(ν p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)))
    (hvar_shift_μ : ∀ p,
      |∫ r, r ^ 2 ∂((μ_t₀ p).map (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (μ_t₀ p))) -
        ∫ y, y ^ 2 ∂(μ_t₀ p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)))
    (hCtr_c1 : C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ (c₁ / 24) / (N : ℝ) ^ 2)
    (hCtr_1 : C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ 1 / (N : ℝ) ^ 2)
    (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (α p)]
    (hα_mem : ∀ p,
      α p = (ν p).map (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (ν p)) ∨
      α p = (μ_t₀ p).map (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (μ_t₀ p))) :
    ∃ Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
      MeasurableSet Ω_rig ∧
      (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-(20 : ℝ)) ∧
      (∀ x ∈ Ω_rig,
        (∀ k' : Fin N,
          |(isHermitian_symMatrixOfUpper x).eigenvalues₀ (k'.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k'| ≤
            40 * (N : ℝ) ^ (4 * τ) *
              ((min (k'.val + 1) (N - k'.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
              (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
        (∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
          ‖(symMatrixOfUpper x - ((u : ℂ) + (((N : ℝ) ^ (-(1 : ℝ) + τ) : ℝ) : ℂ) * I) • 1)⁻¹
            p q‖ ≤ 3)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set R : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  set η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
  have hηmin_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hηmin_le_max : η_min ≤ localLawEtaMax (c₁ / 12) (3 * c₂ + 3) := by
    have h1 : η_min ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    exact h1.trans ((by norm_num : (1 : ℝ) ≤ 4000).trans (le_max_left _ _))
  have hα_mean (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ∫ r, r ∂(α p) = 0 := by
    rcases hα_mem p with h | h <;> rw [h]
    · change ∫ r, id r ∂_ = 0
      rw [integral_map (measurable_truncCentered R (ν p)).aemeasurable aestronglyMeasurable_id]
      exact integral_truncCentered hR_pos.le (ν p)
    · change ∫ r, id r ∂_ = 0
      rw [integral_map (measurable_truncCentered R (μ_t₀ p)).aemeasurable aestronglyMeasurable_id]
      exact integral_truncCentered hR_pos.le (μ_t₀ p)
  have hα_bd (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : ∀ᵐ r ∂(α p), |r| ≤ 2 * R := by
    rcases hα_mem p with h | h <;> rw [h]
    · exact (ae_map_iff (measurable_truncCentered R (ν p)).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mpr
          (.of_forall fun y ↦ abs_truncCentered_le hR_pos.le (ν p) y)
    · exact (ae_map_iff (measurable_truncCentered R (μ_t₀ p)).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mpr
          (.of_forall fun y ↦ abs_truncCentered_le hR_pos.le (μ_t₀ p) y)
  have hα_lo (a b : Fin N) (hab : a ≠ b) :
      (c₁ / 12) / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(α (upperIdx a b)) := by
    have hne : (upperIdx a b).1.1 ≠ (upperIdx a b).1.2 := by
      rw [upperIdx_def]; split_ifs <;> [exact hab; exact hab.symm]
    have hN_sq : (c₁ / 24) / (N : ℝ) ^ 2 ≤ (c₁ / 12) / (N : ℝ) := by
      have hNN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith [hN_ge1]
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith [hc₁]
    have hhalf : (c₁ / 6) / (N : ℝ) - (c₁ / 12) / (N : ℝ) = (c₁ / 12) / (N : ℝ) := by ring
    rcases hα_mem (upperIdx a b) with h | h <;> rw [h]
    · have h1 := hν_lo (upperIdx a b) hne
      have h2 := (abs_le.mp ((hvar_shift_ν (upperIdx a b)).trans hCtr_c1)).1
      have h3 : (c₁ / 6) / (N : ℝ) ≤ c₁ / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      linarith
    · have h1 := hμ_lo (upperIdx a b) hne
      have h2 := (abs_le.mp ((hvar_shift_μ (upperIdx a b)).trans hCtr_c1)).1
      linarith
  have hα_hi (a b : Fin N) : ∫ r, r ^ 2 ∂(α (upperIdx a b)) ≤ (3 * c₂ + 3) / (N : ℝ) := by
    have h1_N : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith [hN_ge1]
    rcases hα_mem (upperIdx a b) with h | h <;> rw [h]
    · have h1 := hν_hi (upperIdx a b)
      have h2 := (abs_le.mp ((hvar_shift_ν (upperIdx a b)).trans hCtr_1)).2
      have h3 : c₂ / (N : ℝ) + 1 / (N : ℝ) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
      linarith
    · have h1 := hμ_hi (upperIdx a b)
      have h2 := (abs_le.mp ((hvar_shift_μ (upperIdx a b)).trans hCtr_1)).2
      have h3 : (3 * c₂ + 2) / (N : ℝ) + 1 / (N : ℝ) = (3 * c₂ + 3) / (N : ℝ) := by ring
      linarith
  have hα_row (a : Fin N) :
      |∑ b : Fin N, (∫ r, r ^ 2 ∂(α (upperIdx a b))) - 1| ≤ (c₃ + 5) / (N : ℝ) := by
    have hterm (b : Fin N) :
        |∫ r, r ^ 2 ∂(α (upperIdx a b)) - ∫ y, y ^ 2 ∂(ν (upperIdx a b))| ≤
          (if b = a then 2 / (N : ℝ) else 0) + 1 / (N : ℝ) ^ 2 := by
      rcases hα_mem (upperIdx a b) with h | h <;> rw [h]
      · have h1 := (hvar_shift_ν (upperIdx a b)).trans hCtr_1
        refine h1.trans ?_; split_ifs <;> linarith [div_nonneg zero_le_two hN_pos.le]
      · by_cases hba : b = a
        · subst hba
          have heq : (upperIdx b b).1.1 = (upperIdx b b).1.2 := by rw [upperIdx_def]; simp
          have h1 := (hvar_shift_μ (upperIdx b b)).trans hCtr_1
          have h2 := hmatch_2diag (upperIdx b b) heq
          have htri := abs_add_le
            (∫ r, r ^ 2 ∂((μ_t₀ (upperIdx b b)).map (truncCentered R (μ_t₀ (upperIdx b b)))) -
              ∫ y, y ^ 2 ∂(μ_t₀ (upperIdx b b)))
            (∫ y, y ^ 2 ∂(μ_t₀ (upperIdx b b)) - ∫ y, y ^ 2 ∂(ν (upperIdx b b)))
          rw [sub_add_sub_cancel] at htri
          simp only [↓reduceIte]; linarith
        · have hne : (upperIdx a b).1.1 ≠ (upperIdx a b).1.2 := by
            rw [upperIdx_def]; split_ifs <;> [exact Ne.symm hba; exact hba]
          rw [← hmatch_2off (upperIdx a b) hne]
          simp only [hba, ↓reduceIte, zero_add]
          exact (hvar_shift_μ (upperIdx a b)).trans hCtr_1
    have hdiff : |∑ b : Fin N, ∫ r, r ^ 2 ∂(α (upperIdx a b)) -
        ∑ b : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx a b))| ≤ 5 / (N : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ b : Fin N, _| ≤ ∑ b : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin N, ((if b = a then 2 / (N : ℝ) else 0) + 1 / (N : ℝ) ^ 2) :=
            Finset.sum_le_sum fun b _ ↦ hterm b
        _ = 2 / (N : ℝ) + (N : ℝ) * (1 / (N : ℝ) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
            simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ = 3 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
        _ ≤ 5 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hN_pos.le
    have htri := abs_add_le
      ((∑ b : Fin N, ∫ r, r ^ 2 ∂(α (upperIdx a b))) -
        (∑ b : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx a b))))
      ((∑ b : Fin N, ∫ y, y ^ 2 ∂(ν (upperIdx a b))) - 1)
    rw [sub_add_sub_cancel] at htri
    have := hν_row a
    rw [add_div]; linarith
  obtain ⟨Ω_rig, hΩ_meas, hΩ_prob, hΩ_all, _, _⟩ :=
    hrig_N α hα_mean hα_lo hα_hi hα_row hα_bd
  refine ⟨Ω_rig, hΩ_meas, hΩ_prob, fun x hx ↦ ⟨(hΩ_all x hx).1, fun u hu p q ↦ ?_⟩⟩
  set z : ℂ := (u : ℂ) + (η_min : ℂ) * I
  have hz_re : |z.re| ≤ 5 := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
    rw [abs_le]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hz_im : z.im = η_min := by simp [z]
  have hlaw := (hΩ_all x hx).2.2 z hz_re (by rw [hz_im]) (by rw [hz_im]; exact hηmin_le_max)
  have hΨ_le : (N : ℝ) ^ (τ / 2) * localLawControl N z ≤ 2 := by
    have h1 := localLawControl_le_of_im_pos hN1 (by rw [hz_im]; exact hηmin_pos)
    have hNη : (N : ℝ) * z.im = (N : ℝ) ^ τ := by
      rw [hz_im]; dsimp only [η_min]; rw [← Real.rpow_one_add' hN_pos.le (by linarith)]
      congr 1; ring
    rw [hNη, ← Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le] at h1
    have hmul : (N : ℝ) ^ (τ / 2) * ((N : ℝ) ^ (-τ * (1 / 2 : ℝ)) + (N : ℝ) ^ (-τ)) =
        1 + (N : ℝ) ^ (-(τ / 2)) := by
      rw [mul_add, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        show τ / 2 + -τ * (1 / 2 : ℝ) = 0 by ring, Real.rpow_zero,
        show τ / 2 + -τ = -(τ / 2) by ring]
    have hle1 : (N : ℝ) ^ (-(τ / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    have hstep := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN_pos.le (τ / 2))
    linarith
  change ‖(symMatrixOfUpper x - z • 1)⁻¹ p q‖ ≤ 3
  by_cases hpq : p = q
  · subst hpq
    have h1 := hlaw.2.1 p
    have hm1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
      norm_resolventTransform_semicircleReal_zero_one_le_one (by rw [hz_im]; exact hηmin_pos)
    have htri := norm_sub_norm_le ((symMatrixOfUpper x - z • 1)⁻¹ p p)
      (resolventTransform (semicircleReal 0 1) z)
    linarith
  · exact (hlaw.2.2 p q hpq).trans (hΨ_le.trans (by norm_num))

end HybridBounds

/-! ### 2. Single-step hybrid Lindeberg estimate -/

section SingleStep

/-- Single-coordinate hybrid Lindeberg swap bound for the smoothed bulk gap functional. -/
theorem hybrid_lindeberg_step_bound {N m : ℕ} (hN1 : 1 ≤ N)
    {c₂ δ τ C_O C_d C_match C_tr M_all : ℝ}
    (hc₂_pos : 0 < c₂) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    (hδ_pos : 0 < δ) (hδ_eq : δ = τ / 200)
    (hCO_pos : 0 < C_O) (hCd_pos : 0 < C_d) (hCmatch : 0 < C_match)
    (hM_pos : 0 < M_all)
    {O : (Fin m → ℝ) → ℝ} (i : Fin N)
    {R_O2 : ℝ}
    (hderiv_bd : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A.IsHermitian →
      ∀ (a b : Fin N) (i' : Fin N) {L₀ η M : ℝ},
      0 < L₀ → 0 < η → 1 ≤ M →
      let s := (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i'.rev)
      0 < s → R_O2 / s ≤ L₀ → 3 * L₀ ≤ 1 →
      (∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
        ‖(A - ((u : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M) →
      ContDiff ℝ ∞ (fun t : ℝ ↦
        smoothedGapFunctional O i' L₀ η (A + t • Matrix.symmElementary a b)) ∧
      ∀ k' ≤ 5,
        |iteratedDeriv k' (fun t : ℝ ↦
          smoothedGapFunctional O i' L₀ η (A + t • Matrix.symmElementary a b)) 0| ≤
          C_d * (1 + s * L₀) * M ^ k')
    (hRL2 : R_O2 / ((N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)) ≤
      (N : ℝ) ^ (-(1 : ℝ) + 5 * τ))
    (hs_pos : 0 < (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev))
    (h3L_le1 : 3 * (N : ℝ) ^ (-(1 : ℝ) + 5 * τ) ≤ 1)
    (h1_sL0 : 1 + (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
      (N : ℝ) ^ (-(1 : ℝ) + 5 * τ) ≤ 2 * (N : ℝ) ^ (5 * τ))
    (h48R : 48 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1)
    (h2Ctr_N9 : 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ (N : ℝ) ^ (-(3 : ℝ)))
    (hG_cont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
      smoothedGapFunctional O i ((N : ℝ) ^ (-(1 : ℝ) + 5 * τ))
        ((N : ℝ) ^ (-(1 : ℝ) - 10 * τ)) (symMatrixOfUpper x)))
    (hG_bd : ∀ x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
      |smoothedGapFunctional O i ((N : ℝ) ^ (-(1 : ℝ) + 5 * τ))
        ((N : ℝ) ^ (-(1 : ℝ) - 10 * τ)) (symMatrixOfUpper x)| ≤
        2 * C_O * (N : ℝ) ^ (5 * τ))
    (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (α p)]
    (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2})
    (ν_e μ_e : Measure ℝ) [IsProbabilityMeasure ν_e] [IsProbabilityMeasure μ_e]
    (hα_e : α e = ν_e)
    (hsupp1 : ∀ᵐ t ∂ν_e, |t| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ))
    (hsupp2 : ∀ᵐ t ∂μ_e, |t| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ))
    (hmean1 : ∫ t, t ∂ν_e = 0) (hmean2 : ∫ t, t ∂μ_e = 0)
    (hvar1 : ∫ t, t ^ 2 ∂ν_e ≤ (3 * c₂ + 3) / (N : ℝ))
    (hvar2 : ∫ t, t ^ 2 ∂μ_e ≤ (3 * c₂ + 3) / (N : ℝ))
    (hmom5_1 : ∫ t, |t| ^ 5 ∂ν_e ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)))
    (hmom5_2 : ∫ t, |t| ^ 5 ∂μ_e ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)))
    (hdiag_diff : e.1.1 = e.1.2 →
      |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤ 3 * (N : ℝ) ^ (-(1 / 10 : ℝ)) / (N : ℝ))
    (hoff_diff : e.1.1 ≠ e.1.2 →
      |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
      |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
      |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e| ≤
        (C_match + 1) * (N : ℝ) ^ (-(1 / 10 : ℝ)) / (N : ℝ) ^ 2)
    {Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_prob : (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-(20 : ℝ)))
    (hΩ_res : ∀ x ∈ Ω_rig, ∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
      ‖(symMatrixOfUpper x - ((u : ℂ) + (((N : ℝ) ^ (-(1 : ℝ) + τ) : ℝ) : ℂ) * I) • 1)⁻¹
        p q‖ ≤ 3) :
    let G_sm : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ := fun x ↦
      smoothedGapFunctional O i ((N : ℝ) ^ (-(1 : ℝ) + 5 * τ))
        ((N : ℝ) ^ (-(1 : ℝ) - 10 * τ)) (symMatrixOfUpper x)
    |∫ x, G_sm x ∂(Measure.pi α) - ∫ x, G_sm x ∂(Measure.pi (Function.update α e μ_e))| ≤
      4 * C_O * (N : ℝ) ^ (5 * τ - 20) +
      if e.1.1 = e.1.2 then
        2 * C_d * (3 * 24 ^ 2 + 4 * (3 * c₂ + 3) * 24 ^ 3) * (N : ℝ) ^ (-1 - 4 * τ)
      else
        2 * C_d * (24 ^ 2 + 24 ^ 3 + (C_match + 1) * 24 ^ 4 +
          64 * (M_all + 2) * 24 ^ 5) * (N : ℝ) ^ (-2 - 4 * τ) := by
  intro G_sm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set R : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  set L₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + 5 * τ)
  set η : ℝ := (N : ℝ) ^ (-(1 : ℝ) - 10 * τ)
  set η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hN_pos _
  have hL₀_pos : 0 < L₀ := Real.rpow_pos_of_pos hN_pos _
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
  have hηmin_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hη_le_ηmin : η ≤ η_min := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
  have hratio : η_min / η = (N : ℝ) ^ (11 * τ) := by
    dsimp only [η_min, η]; rw [← Real.rpow_sub hN_pos]; congr 1; ring
  set E_e : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    {z | ∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
      ‖(symMatrixOfUpper (Function.update z e 0) -
        ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖ ≤ 6}
  have hEe_closed : IsClosed E_e := by
    have hrew : E_e = ⋂ u ∈ Icc (-4 : ℝ) 4, ⋂ p : Fin N, ⋂ q : Fin N,
        {z | ‖(symMatrixOfUpper (Function.update z e 0) -
          ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖ ≤ 6} := by
      ext z; simp [E_e]
    rw [hrew]
    refine isClosed_biInter fun u _ ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
    have hupd0 : Continuous (fun z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        Function.update z e 0) :=
      continuous_pi fun a ↦ by
        by_cases ha : a = e
        · subst ha; simpa using continuous_const
        · simp only [Function.update_of_ne ha]; exact continuous_apply a
    have hcont_n : Continuous (fun z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        ‖(symMatrixOfUpper (Function.update z e 0) -
          ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖) :=
      (((continuous_apply q).comp ((continuous_apply p).comp
        ((continuous_resolvent_symMatrixOfUpper (by simpa using hηmin_pos)).comp hupd0)))).norm
    exact isClosed_le hcont_n continuous_const
  have hEe_prob : (Measure.pi α).real E_eᶜ ≤ (N : ℝ) ^ (-(20 : ℝ)) := by
    have hsupp_e : ∀ᵐ z ∂(Measure.pi α), |z e| ≤ 2 * R := by
      have hmp := measurePreserving_eval α e
      have h1 : ∀ᵐ t ∂(α e), |t| ≤ 2 * R := by rwa [hα_e]
      exact (ae_map_iff (measurable_pi_apply e).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mp (by rwa [hmp.map_eq])
    have hsub_ae : ∀ᵐ z ∂(Measure.pi α), z ∈ Ω_rig → z ∈ E_e := by
      filter_upwards [hsupp_e] with z hz_bd hz_rig u hu p q
      have hrew0 : symMatrixOfUpper (Function.update z e 0) =
          symMatrixOfUpper z + (-z e) • Matrix.symmElementary e.1.1 e.1.2 := by
        have h := symMatrixOfUpper_update_eq z e (z e)
        rw [Function.update_eq_self] at h
        rw [h, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hrew0]
      exact (norm_resolvent_add_smul_symmElementary_le (t := -z e) hN1
        (isHermitian_symMatrixOfUpper z) (by simpa using hηmin_pos) (by norm_num : (0 : ℝ) ≤ 3)
        (by dsimp only [R] at hz_bd; rw [abs_neg]; linarith only [hz_bd, h48R])
        (hΩ_res z hz_rig u hu) e.1.1 e.1.2 p q).trans_eq (by norm_num)
    have hzero : (Measure.pi α) (E_eᶜ \ Ω_rigᶜ) = 0 := by
      refine measure_mono_null (s := E_eᶜ \ Ω_rigᶜ) (t := {z | ¬(z ∈ Ω_rig → z ∈ E_e)}) ?_
        (ae_iff.mp hsub_ae)
      intro z ⟨h1, h2⟩; exact fun h ↦ h1 (h (not_not.mp h2))
    have hle_m : (Measure.pi α) E_eᶜ ≤ (Measure.pi α) Ω_rigᶜ := by
      calc (Measure.pi α) E_eᶜ
          ≤ (Measure.pi α) (Ω_rigᶜ ∪ (E_eᶜ \ Ω_rigᶜ)) :=
            measure_mono fun z hz ↦ by
              by_cases h : z ∈ Ω_rigᶜ
              · exact Or.inl h
              · exact Or.inr ⟨hz, h⟩
        _ ≤ (Measure.pi α) Ω_rigᶜ + (Measure.pi α) (E_eᶜ \ Ω_rigᶜ) := measure_union_le _ _
        _ = (Measure.pi α) Ω_rigᶜ := by rw [hzero, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_m).trans hΩ_prob
  have hderiv_Ee (z : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (hz : z ∈ E_e) :
      ContDiff ℝ ∞ (fun t : ℝ ↦ G_sm (Function.update z e t)) ∧
      ∀ j ≤ 5, ∀ t : ℝ, |t| ≤ 2 * R →
        |iteratedDeriv j (fun u : ℝ ↦ G_sm (Function.update z e u)) t| ≤
          (2 * C_d * (N : ℝ) ^ (5 * τ)) * (24 * (N : ℝ) ^ (11 * τ)) ^ j := by
    have hrew_f : (fun u : ℝ ↦ G_sm (Function.update z e u)) =
        fun u ↦ smoothedGapFunctional O i L₀ η
          (symMatrixOfUpper (Function.update z e 0) + u • Matrix.symmElementary e.1.1 e.1.2) :=
      funext fun u ↦ by dsimp only [G_sm]; rw [symMatrixOfUpper_update_eq]
    rw [hrew_f]
    have hres_t (t : ℝ) (ht : |t| ≤ 2 * R) (u : ℝ) (hu : u ∈ Icc (-4 : ℝ) 4) (p q : Fin N) :
        ‖(symMatrixOfUpper (Function.update z e 0) + t • Matrix.symmElementary e.1.1 e.1.2 -
          ((u : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ 24 * (N : ℝ) ^ (11 * τ) := by
      have h1 (r s : Fin N) := norm_resolvent_add_smul_symmElementary_le (t := t) hN1
        (isHermitian_symMatrixOfUpper (Function.update z e 0)) (by simpa using hηmin_pos)
        (by norm_num : (0 : ℝ) ≤ 6) (by dsimp only [R] at ht; linarith only [ht, h48R])
        (hz u hu) e.1.1 e.1.2 r s
      have hAt : (symMatrixOfUpper (Function.update z e 0) +
          t • Matrix.symmElementary e.1.1 e.1.2).IsHermitian :=
        (isHermitian_symMatrixOfUpper _).add
          ((Matrix.isHermitian_symmElementary _ _).smul (by simp [IsSelfAdjoint]))
      have h2 := norm_resolvent_vertical_drop_le hAt u hη_pos hη_le_ηmin
        (by norm_num : (0 : ℝ) < 12) (fun r s ↦ (h1 r s).trans_eq (by norm_num)) p q
      rw [hratio] at h2; linarith
    have hM_ge1 : (1 : ℝ) ≤ 24 * (N : ℝ) ^ (11 * τ) := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ (11 * τ) := Real.one_le_rpow hN_ge1 (by positivity)
      linarith
    have hcd0 := (hderiv_bd (isHermitian_symMatrixOfUpper (Function.update z e 0))
      e.1.1 e.1.2 i hL₀_pos hη_pos hM_ge1 hs_pos hRL2 h3L_le1
      (fun u hu p q ↦ by simpa using hres_t 0 (by simpa using hR_pos.le) u hu p q)).1
    refine ⟨hcd0, fun j hj t ht ↦ ?_⟩
    set At := symMatrixOfUpper (Function.update z e 0) + t • Matrix.symmElementary e.1.1 e.1.2
    have hAt : At.IsHermitian :=
      (isHermitian_symMatrixOfUpper _).add
        ((Matrix.isHermitian_symmElementary _ _).smul (by simp [IsSelfAdjoint]))
    have hshift :
        iteratedDeriv j (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
          (symMatrixOfUpper (Function.update z e 0) + u • Matrix.symmElementary e.1.1 e.1.2)) t =
        iteratedDeriv j (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
          (At + u • Matrix.symmElementary e.1.1 e.1.2)) 0 := by
      have hfun : (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
            (At + u • Matrix.symmElementary e.1.1 e.1.2)) =
          fun u ↦ smoothedGapFunctional O i L₀ η
            (symMatrixOfUpper (Function.update z e 0) +
              (u + t) • Matrix.symmElementary e.1.1 e.1.2) := by
        funext u; simp only [At, add_smul, add_assoc]; rw [add_comm (t • _) (u • _)]
      rw [hfun, iteratedDeriv_comp_add_const (f := fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
        (symMatrixOfUpper (Function.update z e 0) + u • Matrix.symmElementary e.1.1 e.1.2))]
      simp only [zero_add]
    rw [hshift]
    have hdj := (hderiv_bd hAt e.1.1 e.1.2 i hL₀_pos hη_pos hM_ge1 hs_pos hRL2 h3L_le1
      (hres_t t ht)).2 j hj
    refine hdj.trans ?_
    have h1 : C_d * (1 + (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        L₀) ≤ 2 * C_d * (N : ℝ) ^ (5 * τ) := by
      have := mul_le_mul_of_nonneg_left h1_sL0 hCd_pos.le; linarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hbad_le : 2 * (2 * C_O * (N : ℝ) ^ (5 * τ)) * (Measure.pi α).real E_eᶜ ≤
      4 * C_O * (N : ℝ) ^ (5 * τ - 20) := by
    calc 2 * (2 * C_O * (N : ℝ) ^ (5 * τ)) * (Measure.pi α).real E_eᶜ
        ≤ 2 * (2 * C_O * (N : ℝ) ^ (5 * τ)) * (N : ℝ) ^ (-(20 : ℝ)) := by gcongr
      _ = 4 * C_O * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (-(20 : ℝ))) := by ring
      _ = 4 * C_O * (N : ℝ) ^ (5 * τ - 20) := by
          rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
  have hpow_M (j : ℕ) :
      (24 * (N : ℝ) ^ (11 * τ)) ^ j = 24 ^ j * (N : ℝ) ^ ((j : ℝ) * (11 * τ)) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) j, ← Real.rpow_mul hN_pos.le,
      mul_comm (11 * τ) (j : ℝ)]
  by_cases heq : e.1.1 = e.1.2
  · simp only [heq, ↓reduceIte]
    have hsw := single_coord_swap_bound α e μ_e hG_cont (B_glob := 2 * C_O * (N : ℝ) ^ (5 * τ))
      (by positivity : 0 < 2 * R) (by positivity : 0 ≤ 2 * C_d * (N : ℝ) ^ (5 * τ))
      (by positivity : 0 ≤ 24 * (N : ℝ) ^ (11 * τ)) hG_bd (by rwa [hα_e]) hsupp2
      hEe_closed.measurableSet 3
      (fun z hz ↦ ⟨(hderiv_Ee z hz).1, fun j hj ↦ (hderiv_Ee z hz).2 j (by omega)⟩)
    refine hsw.trans (add_le_add hbad_le ?_)
    rw [hα_e]
    have hsum3 : ∑ j ∈ Finset.range 3,
        ((24 * (N : ℝ) ^ (11 * τ)) ^ j / (j.factorial : ℝ)) *
          |∫ t, t ^ j ∂ν_e - ∫ t, t ^ j ∂μ_e| ≤
        3 * 24 ^ 2 * (N : ℝ) ^ (22 * τ) * t₀ / (N : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
        sub_self, abs_zero, mul_zero, zero_add, hmean1, hmean2]
      rw [hpow_M 2, show ((2 : ℕ) : ℝ) * (11 * τ) = 22 * τ by ring]
      calc 24 ^ 2 * (N : ℝ) ^ (22 * τ) / ((Nat.factorial 2 : ℕ) : ℝ) *
            |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e|
          ≤ 24 ^ 2 * (N : ℝ) ^ (22 * τ) / 1 * (3 * t₀ / (N : ℝ)) := by
            have hfac : (1 : ℝ) ≤ ((Nat.factorial 2 : ℕ) : ℝ) := by norm_num [Nat.factorial]
            exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (hdiag_diff heq) (abs_nonneg _) (by positivity)
        _ = 3 * 24 ^ 2 * (N : ℝ) ^ (22 * τ) * t₀ / (N : ℝ) := by ring
    have hmom3_le (β : Measure ℝ) [IsProbabilityMeasure β]
        (hsupp : ∀ᵐ t ∂β, |t| ≤ 2 * R) (hvar : ∫ t, t ^ 2 ∂β ≤ (3 * c₂ + 3) / (N : ℝ)) :
        ∫ t, |t| ^ 3 ∂β ≤ 2 * (3 * c₂ + 3) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ) := by
      have hint3 : Integrable (fun t : ℝ ↦ |t| ^ 3) β :=
        Integrable.of_bound (continuous_abs.pow 3).aestronglyMeasurable ((2 * R) ^ 3)
          (hsupp.mono fun t ht ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact pow_le_pow_left₀ (abs_nonneg _) ht 3)
      have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) β :=
        Integrable.of_bound (continuous_pow 2).aestronglyMeasurable ((2 * R) ^ 2)
          (hsupp.mono fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2)
      calc ∫ t, |t| ^ 3 ∂β
          ≤ ∫ t, (2 * R) * t ^ 2 ∂β :=
            integral_mono_ae hint3 (hint2.const_mul _) (hsupp.mono fun t ht ↦ by
              dsimp only
              rw [show |t| ^ 3 = |t| * |t| ^ 2 by ring, sq_abs]
              exact mul_le_mul_of_nonneg_right ht (sq_nonneg t))
        _ = (2 * R) * ∫ t, t ^ 2 ∂β := integral_const_mul _ _
        _ ≤ (2 * R) * ((3 * c₂ + 3) / (N : ℝ)) := mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = 2 * (3 * c₂ + 3) * (R / (N : ℝ)) := by ring
        _ = 2 * (3 * c₂ + 3) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ) := by
            dsimp only [R]
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 2; ring
    have hrem3 : ((24 * (N : ℝ) ^ (11 * τ)) ^ 3 / ((3 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 3 ∂ν_e) + (∫ t, |t| ^ 3 ∂μ_e)) ≤
        4 * (3 * c₂ + 3) * 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3 / 2 + δ) := by
      rw [hpow_M 3, show ((3 : ℕ) : ℝ) * (11 * τ) = 33 * τ by ring]
      have hm1 := hmom3_le ν_e hsupp1 hvar1
      have hm2 := hmom3_le μ_e hsupp2 hvar2
      calc 24 ^ 3 * (N : ℝ) ^ (33 * τ) / ((Nat.factorial 3 : ℕ) : ℝ) *
            ((∫ t, |t| ^ 3 ∂ν_e) + (∫ t, |t| ^ 3 ∂μ_e))
          ≤ 24 ^ 3 * (N : ℝ) ^ (33 * τ) / 1 *
            (4 * (3 * c₂ + 3) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ)) := by
            have hfac : (1 : ℝ) ≤ ((Nat.factorial 3 : ℕ) : ℝ) := by norm_num [Nat.factorial]
            exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
                (integral_nonneg fun _ ↦ by positivity)) (by positivity)
        _ = 4 * (3 * c₂ + 3) * 24 ^ 3 *
              ((N : ℝ) ^ (33 * τ) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ)) := by ring
        _ = 4 * (3 * c₂ + 3) * 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3 / 2 + δ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hexp_d1 : (N : ℝ) ^ (5 * τ) * ((N : ℝ) ^ (22 * τ) * t₀ / (N : ℝ)) ≤
        (N : ℝ) ^ (-1 - 4 * τ) := by
      dsimp only [t₀]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp_d2 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (33 * τ - 3 / 2 + δ) ≤
        (N : ℝ) ^ (-1 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [hδ_eq]; linarith)
    calc 2 * C_d * (N : ℝ) ^ (5 * τ) * (_ + _)
        ≤ 2 * C_d * (N : ℝ) ^ (5 * τ) *
            (3 * 24 ^ 2 * (N : ℝ) ^ (22 * τ) * t₀ / (N : ℝ) +
              4 * (3 * c₂ + 3) * 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3 / 2 + δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum3 hrem3) (by positivity)
      _ = 2 * C_d * (3 * 24 ^ 2 * ((N : ℝ) ^ (5 * τ) * ((N : ℝ) ^ (22 * τ) * t₀ / (N : ℝ))) +
            4 * (3 * c₂ + 3) * 24 ^ 3 *
              ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (33 * τ - 3 / 2 + δ))) := by ring
      _ ≤ 2 * C_d * (3 * 24 ^ 2 * (N : ℝ) ^ (-1 - 4 * τ) +
            4 * (3 * c₂ + 3) * 24 ^ 3 * (N : ℝ) ^ (-1 - 4 * τ)) := by gcongr
      _ = 2 * C_d * (3 * 24 ^ 2 + 4 * (3 * c₂ + 3) * 24 ^ 3) * (N : ℝ) ^ (-1 - 4 * τ) := by ring
  · simp only [heq, ↓reduceIte]
    have hsw := single_coord_swap_bound α e μ_e hG_cont (B_glob := 2 * C_O * (N : ℝ) ^ (5 * τ))
      (by positivity : 0 < 2 * R) (by positivity : 0 ≤ 2 * C_d * (N : ℝ) ^ (5 * τ))
      (by positivity : 0 ≤ 24 * (N : ℝ) ^ (11 * τ)) hG_bd (by rwa [hα_e]) hsupp2
      hEe_closed.measurableSet 5 hderiv_Ee
    refine hsw.trans (add_le_add hbad_le ?_)
    rw [hα_e]
    obtain ⟨hd2, hd3, hd4⟩ := hoff_diff heq
    have hsum5 : ∑ j ∈ Finset.range 5,
        ((24 * (N : ℝ) ^ (11 * τ)) ^ j / (j.factorial : ℝ)) *
          |∫ t, t ^ j ∂ν_e - ∫ t, t ^ j ∂μ_e| ≤
        24 ^ 2 * (N : ℝ) ^ (22 * τ - 3) + 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3) +
        (C_match + 1) * 24 ^ 4 * (N : ℝ) ^ (44 * τ - 2 - 1 / 10) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
        sub_self, abs_zero, mul_zero, zero_add, hmean1, hmean2]
      have ht2 : (24 * (N : ℝ) ^ (11 * τ)) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) *
          |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤ 24 ^ 2 * (N : ℝ) ^ (22 * τ - 3) := by
        rw [hpow_M 2, show ((2 : ℕ) : ℝ) * (11 * τ) = 22 * τ by ring]
        calc 24 ^ 2 * (N : ℝ) ^ (22 * τ) / ((Nat.factorial 2 : ℕ) : ℝ) *
              |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e|
            ≤ 24 ^ 2 * (N : ℝ) ^ (22 * τ) / 1 * (N : ℝ) ^ (-(3 : ℝ)) := by
              have hfac : (1 : ℝ) ≤ ((Nat.factorial 2 : ℕ) : ℝ) := by norm_num [Nat.factorial]
              exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                (hd2.trans h2Ctr_N9) (abs_nonneg _) (by positivity)
          _ = 24 ^ 2 * ((N : ℝ) ^ (22 * τ) * (N : ℝ) ^ (-(3 : ℝ))) := by ring
          _ = 24 ^ 2 * (N : ℝ) ^ (22 * τ - 3) := by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
      have ht3 : (24 * (N : ℝ) ^ (11 * τ)) ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) *
          |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e| ≤ 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3) := by
        rw [hpow_M 3, show ((3 : ℕ) : ℝ) * (11 * τ) = 33 * τ by ring]
        calc 24 ^ 3 * (N : ℝ) ^ (33 * τ) / ((Nat.factorial 3 : ℕ) : ℝ) *
              |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e|
            ≤ 24 ^ 3 * (N : ℝ) ^ (33 * τ) / 1 * (N : ℝ) ^ (-(3 : ℝ)) := by
              have hfac : (1 : ℝ) ≤ ((Nat.factorial 3 : ℕ) : ℝ) := by norm_num [Nat.factorial]
              exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                (hd3.trans h2Ctr_N9) (abs_nonneg _) (by positivity)
          _ = 24 ^ 3 * ((N : ℝ) ^ (33 * τ) * (N : ℝ) ^ (-(3 : ℝ))) := by ring
          _ = 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3) := by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
      have ht4 : (24 * (N : ℝ) ^ (11 * τ)) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) *
          |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e| ≤
          (C_match + 1) * 24 ^ 4 * (N : ℝ) ^ (44 * τ - 2 - 1 / 10) := by
        rw [hpow_M 4, show ((4 : ℕ) : ℝ) * (11 * τ) = 44 * τ by ring]
        calc 24 ^ 4 * (N : ℝ) ^ (44 * τ) / ((Nat.factorial 4 : ℕ) : ℝ) *
              |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e|
            ≤ 24 ^ 4 * (N : ℝ) ^ (44 * τ) / 1 * ((C_match + 1) * t₀ / (N : ℝ) ^ 2) := by
              have hfac : (1 : ℝ) ≤ ((Nat.factorial 4 : ℕ) : ℝ) := by norm_num [Nat.factorial]
              exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                hd4 (abs_nonneg _) (by positivity)
          _ = (C_match + 1) * 24 ^ 4 * ((N : ℝ) ^ (44 * τ) * t₀ / (N : ℝ) ^ 2) := by ring
          _ = (C_match + 1) * 24 ^ 4 * (N : ℝ) ^ (44 * τ - 2 - 1 / 10) := by
              dsimp only [t₀]
              rw [← Real.rpow_natCast (N : ℝ) 2, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le,
                ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              congr 2; ring
      linarith
    have hrem5 : ((24 * (N : ℝ) ^ (11 * τ)) ^ 5 / ((5 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 5 ∂ν_e) + (∫ t, |t| ^ 5 ∂μ_e)) ≤
        64 * (M_all + 2) * 24 ^ 5 * (N : ℝ) ^ (55 * τ - 5 / 2) := by
      rw [hpow_M 5, show ((5 : ℕ) : ℝ) * (11 * τ) = 55 * τ by ring]
      calc 24 ^ 5 * (N : ℝ) ^ (55 * τ) / ((Nat.factorial 5 : ℕ) : ℝ) *
            ((∫ t, |t| ^ 5 ∂ν_e) + (∫ t, |t| ^ 5 ∂μ_e))
          ≤ 24 ^ 5 * (N : ℝ) ^ (55 * τ) / 1 * (64 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by
            have hfac : (1 : ℝ) ≤ ((Nat.factorial 5 : ℕ) : ℝ) := by norm_num [Nat.factorial]
            exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
                (integral_nonneg fun _ ↦ by positivity)) (by positivity)
        _ = 64 * (M_all + 2) * 24 ^ 5 * ((N : ℝ) ^ (55 * τ) * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
        _ = 64 * (M_all + 2) * 24 ^ 5 * (N : ℝ) ^ (55 * τ - 5 / 2) := by
            rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    have hexp2 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (22 * τ - 3) ≤ (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp3 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (33 * τ - 3) ≤ (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp4 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (44 * τ - 2 - 1 / 10) ≤
        (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp5 : (N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (55 * τ - 5 / 2) ≤ (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc 2 * C_d * (N : ℝ) ^ (5 * τ) * (_ + _)
        ≤ 2 * C_d * (N : ℝ) ^ (5 * τ) *
            (24 ^ 2 * (N : ℝ) ^ (22 * τ - 3) + 24 ^ 3 * (N : ℝ) ^ (33 * τ - 3) +
              (C_match + 1) * 24 ^ 4 * (N : ℝ) ^ (44 * τ - 2 - 1 / 10) +
              64 * (M_all + 2) * 24 ^ 5 * (N : ℝ) ^ (55 * τ - 5 / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum5 hrem5) (by positivity)
      _ = 2 * C_d * (24 ^ 2 * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (22 * τ - 3)) +
            24 ^ 3 * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (33 * τ - 3)) +
            (C_match + 1) * 24 ^ 4 * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (44 * τ - 2 - 1 / 10)) +
            64 * (M_all + 2) * 24 ^ 5 * ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (55 * τ - 5 / 2))) := by
          ring
      _ ≤ 2 * C_d * (24 ^ 2 * (N : ℝ) ^ (-2 - 4 * τ) + 24 ^ 3 * (N : ℝ) ^ (-2 - 4 * τ) +
            (C_match + 1) * 24 ^ 4 * (N : ℝ) ^ (-2 - 4 * τ) +
            64 * (M_all + 2) * 24 ^ 5 * (N : ℝ) ^ (-2 - 4 * τ)) := by gcongr
      _ = 2 * C_d * (24 ^ 2 + 24 ^ 3 + (C_match + 1) * 24 ^ 4 +
            64 * (M_all + 2) * 24 ^ 5) * (N : ℝ) ^ (-2 - 4 * τ) := by ring

end SingleStep


end ProbabilityTheory
