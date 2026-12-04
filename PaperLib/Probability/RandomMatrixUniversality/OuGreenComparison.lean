module

public import PaperLib.Probability.RandomMatrixUniversality.BulkResolventProd
public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LindebergSwap

import PaperLib.Probability.RandomMatrixUniversality.BGG.GapComparisonStep
import PaperLib.Probability.RandomMatrixUniversality.GreenComparison

/-!
# Four-Moment Green Comparison Against Short-Time OU Flow (`H_N ↔ H_{t₀}`)

Proves uniform `k`-point bulk resolvent product comparison between any real symmetric asymptotic
generalized Wigner ensemble `H_N` with uniform finite moments and its four-moment matched
short-time (`t₀ = N^{-1/10}`) Ornstein--Uhlenbeck flow `H_{t₀}` at microscopic spectral
parameters `bulkScaledZ E N (x r) η`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ContDiff Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Hybrid rigidity and single-step resolvent-product Lindeberg swap -/

section HybridGreenComparison

private lemma hybrid_green_rigidity_bound {N : ℕ} (hN1 : 1 ≤ N)
    {c₁ c₂ c₃ δ τ D C_tr : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) (hR_pos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ) + δ))
    (hrig_N : ∀ (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ p, IsProbabilityMeasure (α p)],
      (∀ p, ∫ x, x ∂(α p) = 0) →
      (∀ i j : Fin N, i ≠ j →
        (c₁ / 12) / (N : ℝ) ≤ ∫ x, x ^ 2 ∂(α (upperIdx i j))) →
      (∀ i j : Fin N, ∫ x, x ^ 2 ∂(α (upperIdx i j)) ≤ (3 * c₂ + 3) / (N : ℝ)) →
      (∀ i : Fin N,
        |∑ j : Fin N, (∫ x, x ^ 2 ∂(α (upperIdx i j))) - 1| ≤ (c₃ + 5) / (N : ℝ)) →
      (∀ p, ∀ᵐ x ∂(α p), |x| ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) →
      ∃ Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
        MeasurableSet Ω_rig ∧
        (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-D) ∧
        (∀ x ∈ Ω_rig,
          (∀ k' : Fin N,
            |(isHermitian_symMatrixOfUpper x).eigenvalues₀
              (k'.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k'| ≤
              40 * (N : ℝ) ^ (4 * τ) *
                ((min (k'.val + 1) (N - k'.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
                (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
          (∑ k' : Fin N,
            ((isHermitian_symMatrixOfUpper x).eigenvalues₀
              (k'.cast (Fintype.card_fin N).symm) -
              semicircleClassicalLocation N k') ^ 2 ≤
            9600 * (N : ℝ) ^ (-(1 : ℝ) + 8 * τ)) ∧
          (∀ z : ℂ, |z.re| ≤ 5 → (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im →
            z.im ≤ localLawEtaMax (c₁ / 12) (3 * c₂ + 3) →
            ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (symMatrixOfUpper x - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤
              (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
            (∀ i : Fin N,
              ‖(symMatrixOfUpper x - z • 1)⁻¹ i i -
                resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) * localLawControl N z) ∧
            (∀ i j : Fin N, i ≠ j →
              ‖(symMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
                (N : ℝ) ^ (τ / 2) * localLawControl N z))) ∧
        Integrable (fun x ↦ ∑ k' : Fin N,
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀
            (k'.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k') ^ 2) (Measure.pi α) ∧
        ∫ x, ∑ k' : Fin N,
          ((isHermitian_symMatrixOfUpper x).eigenvalues₀
            (k'.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N k') ^ 2 ∂(Measure.pi α) ≤
          (N : ℝ) ^ (-(1 : ℝ) + 9 * τ))
    (ν μ_t₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] [∀ p, IsProbabilityMeasure (μ_t₀ p)]
    (hν_lo : ∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p))
    (hν_hi : ∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ))
    (hν_row : ∀ i : Fin N,
      |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ))
    (hμ_lo : ∀ p, p.1.1 ≠ p.1.2 → (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t₀ p))
    (hμ_hi : ∀ p, ∫ y, y ^ 2 ∂(μ_t₀ p) ≤ (3 * c₂ + 2) / (N : ℝ))
    (hmatch_2off : ∀ p, p.1.1 ≠ p.1.2 → ∫ y, y ^ 2 ∂(μ_t₀ p) = ∫ y, y ^ 2 ∂(ν p))
    (hmatch_2diag : ∀ p, p.1.1 = p.1.2 →
      |∫ y, y ^ 2 ∂(μ_t₀ p) - ∫ y, y ^ 2 ∂(ν p)| ≤ 2 / (N : ℝ))
    (hvar_shift_ν : ∀ p,
      |∫ r, r ^ 2 ∂((ν p).map (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (ν p))) -
        ∫ y, y ^ 2 ∂(ν p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)))
    (hvar_shift_μ : ∀ p,
      |∫ r, r ^ 2 ∂((μ_t₀ p).map
          (truncCentered ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) (μ_t₀ p))) -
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
      (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-D) ∧
      (∀ x ∈ Ω_rig, ∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
        ‖(symMatrixOfUpper x -
          ((u : ℂ) + (((N : ℝ) ^ (-(1 : ℝ) + τ) : ℝ) : ℂ) * I) • 1)⁻¹
            p q‖ ≤ 3) := by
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
      rw [integral_map (measurable_truncCentered R (μ_t₀ p)).aemeasurable
        aestronglyMeasurable_id]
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
    have h12_6 :
        (c₁ / 12) / (N : ℝ) + (c₁ / 12) / (N : ℝ) = (c₁ / 6) / (N : ℝ) := by ring
    rcases hα_mem (upperIdx a b) with h | h <;> rw [h]
    · have h1 := hν_lo (upperIdx a b) hne
      have h2 := (abs_le.mp ((hvar_shift_ν (upperIdx a b)).trans hCtr_c1)).1
      have h3 : (c₁ / 6) / (N : ℝ) ≤ c₁ / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hN_pos.le
      linarith
    · have h1 := hμ_lo (upperIdx a b) hne
      have h2 := (abs_le.mp ((hvar_shift_μ (upperIdx a b)).trans hCtr_c1)).1
      linarith
  have hα_hi (a b : Fin N) :
      ∫ r, r ^ 2 ∂(α (upperIdx a b)) ≤ (3 * c₂ + 3) / (N : ℝ) := by
    have h1_N : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith [hN_ge1]
    rcases hα_mem (upperIdx a b) with h | h <;> rw [h]
    · have h1 := hν_hi (upperIdx a b)
      have h2 := (abs_le.mp ((hvar_shift_ν (upperIdx a b)).trans hCtr_1)).2
      have h3 : c₂ / (N : ℝ) + 1 / (N : ℝ) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hc₁, hc₂]) hN_pos.le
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
            (∫ r, r ^ 2 ∂((μ_t₀ (upperIdx b b)).map
              (truncCentered R (μ_t₀ (upperIdx b b)))) -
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
  refine ⟨Ω_rig, hΩ_meas, hΩ_prob, fun x hx u hu p q ↦ ?_⟩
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

private lemma hybrid_green_lindeberg_step {N k : ℕ} (hN1 : 1 ≤ N) (_hk : 1 ≤ k)
    {c₂ δ τ C_match C_tr M_all C_η B_glob : ℝ}
    (hc₂_pos : 0 < c₂) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    (hδ_pos : 0 < δ) (hδ_eq : δ = τ / 200)
    (hCmatch : 0 < C_match) (hM_pos : 0 < M_all) (hCη : 1 ≤ C_η) (hB_nn : 0 ≤ B_glob)
    (hkτ_le : (k : ℝ) * τ ≤ 1 / 1000)
    (h48R : 48 * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) ≤ 1)
    (h2Ctr_N9 : 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ≤ (N : ℝ) ^ (-(3 : ℝ)))
    {z : Fin k → ℂ} (hz_re : ∀ r, (z r).re ∈ Icc (-4 : ℝ) 4)
    (hz_im : ∀ r, 0 < (z r).im)
    (hz_le : ∀ r, (z r).im ≤ (N : ℝ) ^ (-(1 : ℝ) + τ))
    (hz_ratio : ∀ r, (N : ℝ) ^ (-(1 : ℝ) + τ) / (z r).im ≤ C_η * (N : ℝ) ^ τ)
    (hG_bd : ∀ x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ,
      |bulkResolventProd z (symMatrixOfUpper x)| ≤ B_glob)
    (hB_le : B_glob * (N : ℝ) ^ (-((k : ℝ) + 10)) ≤ C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)))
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
      |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤
        3 * (N : ℝ) ^ (-(1 / 10 : ℝ)) / (N : ℝ))
    (hoff_diff : e.1.1 ≠ e.1.2 →
      |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
      |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e| ≤ 2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
      |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e| ≤
        (C_match + 1) * (N : ℝ) ^ (-(1 / 10 : ℝ)) / (N : ℝ) ^ 2)
    {Ω_rig : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ)}
    (hΩ_prob : (Measure.pi α).real Ω_rigᶜ ≤ (N : ℝ) ^ (-((k : ℝ) + 10)))
    (hΩ_res : ∀ x ∈ Ω_rig, ∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
      ‖(symMatrixOfUpper x -
        ((u : ℂ) + (((N : ℝ) ^ (-(1 : ℝ) + τ) : ℝ) : ℂ) * I) • 1)⁻¹ p q‖ ≤ 3) :
    |∫ x, bulkResolventProd z (symMatrixOfUpper x) ∂(Measure.pi α) -
     ∫ x, bulkResolventProd z (symMatrixOfUpper x)
       ∂(Measure.pi (Function.update α e μ_e))| ≤
      2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) +
      if e.1.1 = e.1.2 then
        120 * (144 * C_η) ^ k * (3 * (48 * C_η) ^ 2 +
          4 * (3 * c₂ + 3) * (48 * C_η) ^ 3) * (N : ℝ) ^ (-1 - 4 * τ)
      else
        120 * (144 * C_η) ^ k * ((48 * C_η) ^ 2 + (48 * C_η) ^ 3 +
          (C_match + 1) * (48 * C_η) ^ 4 + 64 * (M_all + 2) * (48 * C_η) ^ 5) *
          (N : ℝ) ^ (-2 - 4 * τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set R : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  set η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hN_pos _
  have hηmin_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  set G_fn : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
    fun x ↦ bulkResolventProd z (symMatrixOfUpper x)
  have hG_cont : Continuous G_fn := continuous_bulkResolventProd_symMatrixOfUpper hz_im
  set E_e : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    {x | ∀ u ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
      ‖(symMatrixOfUpper (Function.update x e 0) -
        ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖ ≤ 6}
  have hEe_closed : IsClosed E_e := by
    have hrew : E_e = ⋂ u ∈ Icc (-4 : ℝ) 4, ⋂ p : Fin N, ⋂ q : Fin N,
        {x | ‖(symMatrixOfUpper (Function.update x e 0) -
          ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖ ≤ 6} := by
      ext x; simp [E_e]
    rw [hrew]
    refine isClosed_biInter fun u _ ↦ isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
    have hupd0 : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        Function.update x e 0) :=
      continuous_pi fun a ↦ by
        by_cases ha : a = e
        · subst ha; simpa using continuous_const
        · simp only [Function.update_of_ne ha]; exact continuous_apply a
    have hcont_n : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        ‖(symMatrixOfUpper (Function.update x e 0) -
          ((u : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ p q‖) :=
      (((continuous_apply q).comp ((continuous_apply p).comp
        ((continuous_resolvent_symMatrixOfUpper (by simpa using hηmin_pos)).comp hupd0)))).norm
    exact isClosed_le hcont_n continuous_const
  have hEe_prob : (Measure.pi α).real E_eᶜ ≤ (N : ℝ) ^ (-((k : ℝ) + 10)) := by
    have hsupp_e : ∀ᵐ x ∂(Measure.pi α), |x e| ≤ 2 * R := by
      have hmp := measurePreserving_eval α e
      have h1 : ∀ᵐ t ∂(α e), |t| ≤ 2 * R := by rwa [hα_e]
      exact (ae_map_iff (measurable_pi_apply e).aemeasurable
        (measurableSet_le continuous_abs.measurable measurable_const)).mp (by rwa [hmp.map_eq])
    have hsub_ae : ∀ᵐ x ∂(Measure.pi α), x ∈ Ω_rig → x ∈ E_e := by
      filter_upwards [hsupp_e] with x hx_bd hx_rig u hu p q
      have hrew0 : symMatrixOfUpper (Function.update x e 0) =
          symMatrixOfUpper x + (-x e) • Matrix.symmElementary e.1.1 e.1.2 := by
        have h := symMatrixOfUpper_update_eq x e (x e)
        rw [Function.update_eq_self] at h
        rw [h, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hrew0]
      exact (norm_resolvent_add_smul_symmElementary_le (t := -x e) hN1
        (isHermitian_symMatrixOfUpper x) (by simpa using hηmin_pos) (by norm_num : (0 : ℝ) ≤ 3)
        (by dsimp only [R] at hx_bd; rw [abs_neg]; linarith only [hx_bd, h48R])
        (hΩ_res x hx_rig u hu) e.1.1 e.1.2 p q).trans_eq (by norm_num)
    have hzero : (Measure.pi α) (E_eᶜ \ Ω_rigᶜ) = 0 := by
      refine measure_mono_null (s := E_eᶜ \ Ω_rigᶜ)
        (t := {x | ¬(x ∈ Ω_rig → x ∈ E_e)}) ?_ (ae_iff.mp hsub_ae)
      intro x ⟨h1, h2⟩; exact fun h ↦ h1 (h (not_not.mp h2))
    have hle_m : (Measure.pi α) E_eᶜ ≤ (Measure.pi α) Ω_rigᶜ := by
      calc (Measure.pi α) E_eᶜ
          ≤ (Measure.pi α) (Ω_rigᶜ ∪ (E_eᶜ \ Ω_rigᶜ)) :=
            measure_mono fun x hx ↦ by
              by_cases h : x ∈ Ω_rigᶜ
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
        _ ≤ (Measure.pi α) Ω_rigᶜ + (Measure.pi α) (E_eᶜ \ Ω_rigᶜ) :=
            measure_union_le _ _
        _ = (Measure.pi α) Ω_rigᶜ := by rw [hzero, add_zero]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_m).trans hΩ_prob
  set M_res : ℝ := 24 * C_η * (N : ℝ) ^ τ
  set C_pre : ℝ := 120 * (144 * C_η) ^ k * (N : ℝ) ^ ((k : ℝ) * τ)
  set M_d : ℝ := 48 * C_η * (N : ℝ) ^ τ
  have hNτ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN_ge1 hτ_pos.le
  have hMres_ge1 : (1 : ℝ) ≤ M_res := by
    have : 1 ≤ C_η * (N : ℝ) ^ τ := one_le_mul_of_one_le_of_one_le hCη hNτ_ge1
    dsimp only [M_res]; linarith
  have h6M : (6 * M_res) ^ k = (144 * C_η) ^ k * (N : ℝ) ^ ((k : ℝ) * τ) := by
    dsimp only [M_res]
    rw [show 6 * (24 * C_η * (N : ℝ) ^ τ) = (144 * C_η) * (N : ℝ) ^ τ by ring, mul_pow,
      ← Real.rpow_natCast ((N : ℝ) ^ τ) k, ← Real.rpow_mul hN_pos.le, mul_comm τ (k : ℝ)]
  have hderiv_Ee (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) (hx : x ∈ E_e) :
      ContDiff ℝ ∞ (fun t : ℝ ↦ G_fn (Function.update x e t)) ∧
      ∀ j ≤ 5, ∀ t : ℝ, |t| ≤ 2 * R →
        |iteratedDeriv j (fun u : ℝ ↦ G_fn (Function.update x e u)) t| ≤ C_pre * M_d ^ j := by
    have hrew_f : (fun u : ℝ ↦ G_fn (Function.update x e u)) =
        fun u ↦ bulkResolventProd z
          (symMatrixOfUpper (Function.update x e 0) + u • Matrix.symmElementary e.1.1 e.1.2) :=
      funext fun u ↦ by dsimp only [G_fn]; rw [symMatrixOfUpper_update_eq]
    rw [hrew_f]
    have hres_t (t : ℝ) (ht : |t| ≤ 2 * R) (r : Fin k) (p q : Fin N) :
        ‖(symMatrixOfUpper (Function.update x e 0) + t • Matrix.symmElementary e.1.1 e.1.2 -
          z r • 1)⁻¹ p q‖ ≤ M_res := by
      have h1 (a b : Fin N) := norm_resolvent_add_smul_symmElementary_le (t := t) hN1
        (isHermitian_symMatrixOfUpper (Function.update x e 0)) (by simpa using hηmin_pos)
        (by norm_num : (0 : ℝ) ≤ 6) (by dsimp only [R] at ht; linarith only [ht, h48R])
        (hx (z r).re (hz_re r)) e.1.1 e.1.2 a b
      have hAt : (symMatrixOfUpper (Function.update x e 0) +
          t • Matrix.symmElementary e.1.1 e.1.2).IsHermitian :=
        (isHermitian_symMatrixOfUpper _).add
          ((Matrix.isHermitian_symmElementary _ _).smul (by simp [IsSelfAdjoint]))
      have hz_eq : z r = ((z r).re : ℂ) + ((z r).im : ℂ) * I := by
        simp [Complex.re_add_im]
      rw [hz_eq]
      have h2 := norm_resolvent_vertical_drop_le hAt (z r).re (hz_im r) (hz_le r)
        (by norm_num : (0 : ℝ) < 12) (fun a b ↦ (h1 a b).trans_eq (by norm_num)) p q
      refine h2.trans ?_
      have hrat := hz_ratio r
      dsimp only [M_res]
      have : 2 * (η_min / (z r).im) * 12 ≤ 2 * (C_η * (N : ℝ) ^ τ) * 12 := by gcongr
      linarith
    have h0 := contDiff_and_iteratedDeriv_bulkResolventProd hN1
      (isHermitian_symMatrixOfUpper (Function.update x e 0)) e.1.1 e.1.2 hz_im
      (t := 0) hMres_ge1 (hres_t 0 (by simpa using hR_pos.le))
    refine ⟨h0.1, fun j hj t ht ↦ ?_⟩
    have hdj := (contDiff_and_iteratedDeriv_bulkResolventProd hN1
      (isHermitian_symMatrixOfUpper (Function.update x e 0)) e.1.1 e.1.2 hz_im
      (t := t) hMres_ge1 (hres_t t ht)).2 j hj
    have hfac : (j.factorial : ℝ) ≤ 120 := by
      have : j.factorial ≤ Nat.factorial 5 := Nat.factorial_le hj
      exact_mod_cast this.trans (by norm_num [Nat.factorial])
    have h2M : 2 * M_res = M_d := by dsimp only [M_res, M_d]; ring
    calc |iteratedDeriv j (fun u : ℝ ↦ bulkResolventProd z
            (symMatrixOfUpper (Function.update x e 0) +
              u • Matrix.symmElementary e.1.1 e.1.2)) t|
        ≤ (6 * M_res) ^ k * (j.factorial : ℝ) * (2 * M_res) ^ j := hdj
      _ ≤ (6 * M_res) ^ k * 120 * M_d ^ j := by rw [h2M]; gcongr
      _ = C_pre * M_d ^ j := by rw [h6M]; dsimp only [C_pre]; ring
  have hbad_le :
      2 * B_glob * (Measure.pi α).real E_eᶜ ≤ 2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) := by
    calc 2 * B_glob * (Measure.pi α).real E_eᶜ
        ≤ 2 * B_glob * (N : ℝ) ^ (-((k : ℝ) + 10)) := by gcongr
      _ = 2 * (B_glob * (N : ℝ) ^ (-((k : ℝ) + 10))) := by ring
      _ ≤ 2 * (C_η ^ k * (N : ℝ) ^ (-(10 : ℝ))) := by gcongr
      _ = 2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) := by ring
  have hpow_M (j : ℕ) : M_d ^ j = (48 * C_η) ^ j * (N : ℝ) ^ ((j : ℝ) * τ) := by
    dsimp only [M_d]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ τ) j, ← Real.rpow_mul hN_pos.le,
      mul_comm τ (j : ℝ)]
  by_cases heq : e.1.1 = e.1.2
  · simp only [heq, ↓reduceIte]
    have hsw := single_coord_swap_bound α e μ_e hG_cont (B_glob := B_glob)
      (by positivity : 0 < 2 * R) (by positivity : 0 ≤ C_pre)
      (by positivity : 0 ≤ M_d) hG_bd (by rwa [hα_e]) hsupp2
      hEe_closed.measurableSet 3
      (fun x hx ↦ ⟨(hderiv_Ee x hx).1, fun j hj ↦ (hderiv_Ee x hx).2 j (by omega)⟩)
    refine hsw.trans (add_le_add hbad_le ?_)
    rw [hα_e]
    have hsum3 : ∑ j ∈ Finset.range 3,
        (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂ν_e - ∫ t, t ^ j ∂μ_e| ≤
        3 * (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) * t₀ / (N : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
        sub_self, abs_zero, mul_zero, zero_add, hmean1, hmean2]
      rw [hpow_M 2, show ((2 : ℕ) : ℝ) * τ = 2 * τ by ring]
      have hfac : (1 : ℝ) ≤ ((Nat.factorial 2 : ℕ) : ℝ) := by norm_num [Nat.factorial]
      calc (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) / ((Nat.factorial 2 : ℕ) : ℝ) *
            |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e|
          ≤ (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) / 1 * (3 * t₀ / (N : ℝ)) := by
            exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (hdiag_diff heq) (abs_nonneg _) (by positivity)
        _ = 3 * (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) * t₀ / (N : ℝ) := by ring
    have hmom3_le (β : Measure ℝ) [IsProbabilityMeasure β]
        (hsupp : ∀ᵐ t ∂β, |t| ≤ 2 * R)
        (hvar : ∫ t, t ^ 2 ∂β ≤ (3 * c₂ + 3) / (N : ℝ)) :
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
              dsimp only; rw [show |t| ^ 3 = |t| * |t| ^ 2 by ring, sq_abs]
              exact mul_le_mul_of_nonneg_right ht (sq_nonneg t))
        _ = (2 * R) * ∫ t, t ^ 2 ∂β := integral_const_mul _ _
        _ ≤ (2 * R) * ((3 * c₂ + 3) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = 2 * (3 * c₂ + 3) * (R / (N : ℝ)) := by ring
        _ = 2 * (3 * c₂ + 3) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ) := by
            dsimp only [R]
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 2; ring
    have hrem3 : (M_d ^ 3 / ((3 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 3 ∂ν_e) + (∫ t, |t| ^ 3 ∂μ_e)) ≤
        4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3 / 2 + δ) := by
      rw [hpow_M 3, show ((3 : ℕ) : ℝ) * τ = 3 * τ by ring]
      have hm1 := hmom3_le ν_e hsupp1 hvar1
      have hm2 := hmom3_le μ_e hsupp2 hvar2
      have hfac : (1 : ℝ) ≤ ((Nat.factorial 3 : ℕ) : ℝ) := by norm_num [Nat.factorial]
      calc (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ) / ((Nat.factorial 3 : ℕ) : ℝ) *
            ((∫ t, |t| ^ 3 ∂ν_e) + (∫ t, |t| ^ 3 ∂μ_e))
          ≤ (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ) / 1 *
            (4 * (3 * c₂ + 3) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
                (integral_nonneg fun _ ↦ by positivity)) (by positivity)
        _ = 4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 *
              ((N : ℝ) ^ (3 * τ) * (N : ℝ) ^ (-(3 / 2 : ℝ) + δ)) := by ring
        _ = 4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3 / 2 + δ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hexp_d1 : (N : ℝ) ^ ((k : ℝ) * τ) * ((N : ℝ) ^ (2 * τ) * t₀ / (N : ℝ)) ≤
        (N : ℝ) ^ (-1 - 4 * τ) := by
      dsimp only [t₀]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp_d2 : (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (3 * τ - 3 / 2 + δ) ≤
        (N : ℝ) ^ (-1 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by rw [hδ_eq]; linarith)
    calc C_pre * (_ + _)
        ≤ 120 * (144 * C_η) ^ k * (N : ℝ) ^ ((k : ℝ) * τ) *
            (3 * (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) * t₀ / (N : ℝ) +
              4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3 / 2 + δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum3 hrem3) (by positivity)
      _ = 120 * (144 * C_η) ^ k *
            (3 * (48 * C_η) ^ 2 * ((N : ℝ) ^ ((k : ℝ) * τ) *
              ((N : ℝ) ^ (2 * τ) * t₀ / (N : ℝ))) +
              4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 *
              ((N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (3 * τ - 3 / 2 + δ))) := by ring
      _ ≤ 120 * (144 * C_η) ^ k *
            (3 * (48 * C_η) ^ 2 * (N : ℝ) ^ (-1 - 4 * τ) +
              4 * (3 * c₂ + 3) * (48 * C_η) ^ 3 * (N : ℝ) ^ (-1 - 4 * τ)) := by gcongr
      _ = 120 * (144 * C_η) ^ k * (3 * (48 * C_η) ^ 2 +
            4 * (3 * c₂ + 3) * (48 * C_η) ^ 3) * (N : ℝ) ^ (-1 - 4 * τ) := by ring
  · simp only [heq, ↓reduceIte]
    have hsw := single_coord_swap_bound α e μ_e hG_cont (B_glob := B_glob)
      (by positivity : 0 < 2 * R) (by positivity : 0 ≤ C_pre)
      (by positivity : 0 ≤ M_d) hG_bd (by rwa [hα_e]) hsupp2
      hEe_closed.measurableSet 5 hderiv_Ee
    refine hsw.trans (add_le_add hbad_le ?_)
    rw [hα_e]
    obtain ⟨hd2, hd3, hd4⟩ := hoff_diff heq
    have hsum5 : ∑ j ∈ Finset.range 5,
        (M_d ^ j / (j.factorial : ℝ)) * |∫ t, t ^ j ∂ν_e - ∫ t, t ^ j ∂μ_e| ≤
        (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ - 3) + (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3) +
        (C_match + 1) * (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ - 2 - 1 / 10) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
        sub_self, abs_zero, mul_zero, zero_add, hmean1, hmean2]
      have ht2 : M_d ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) *
          |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e| ≤
          (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ - 3) := by
        rw [hpow_M 2, show ((2 : ℕ) : ℝ) * τ = 2 * τ by ring]
        have hfac : (1 : ℝ) ≤ ((Nat.factorial 2 : ℕ) : ℝ) := by norm_num [Nat.factorial]
        calc (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) / ((Nat.factorial 2 : ℕ) : ℝ) *
              |∫ t, t ^ 2 ∂ν_e - ∫ t, t ^ 2 ∂μ_e|
            ≤ (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ) / 1 * (N : ℝ) ^ (-(3 : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                (hd2.trans h2Ctr_N9) (abs_nonneg _) (by positivity)
          _ = (48 * C_η) ^ 2 * ((N : ℝ) ^ (2 * τ) * (N : ℝ) ^ (-(3 : ℝ))) := by ring
          _ = (48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ - 3) := by
              rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
      have ht3 : M_d ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) *
          |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e| ≤
          (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3) := by
        rw [hpow_M 3, show ((3 : ℕ) : ℝ) * τ = 3 * τ by ring]
        have hfac : (1 : ℝ) ≤ ((Nat.factorial 3 : ℕ) : ℝ) := by norm_num [Nat.factorial]
        calc (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ) / ((Nat.factorial 3 : ℕ) : ℝ) *
              |∫ t, t ^ 3 ∂ν_e - ∫ t, t ^ 3 ∂μ_e|
            ≤ (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ) / 1 * (N : ℝ) ^ (-(3 : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                (hd3.trans h2Ctr_N9) (abs_nonneg _) (by positivity)
          _ = (48 * C_η) ^ 3 * ((N : ℝ) ^ (3 * τ) * (N : ℝ) ^ (-(3 : ℝ))) := by ring
          _ = (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3) := by
              rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
      have ht4 : M_d ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) *
          |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e| ≤
          (C_match + 1) * (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ - 2 - 1 / 10) := by
        rw [hpow_M 4, show ((4 : ℕ) : ℝ) * τ = 4 * τ by ring]
        have hfac : (1 : ℝ) ≤ ((Nat.factorial 4 : ℕ) : ℝ) := by norm_num [Nat.factorial]
        calc (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ) / ((Nat.factorial 4 : ℕ) : ℝ) *
              |∫ t, t ^ 4 ∂ν_e - ∫ t, t ^ 4 ∂μ_e|
            ≤ (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ) / 1 *
                ((C_match + 1) * t₀ / (N : ℝ) ^ 2) :=
              mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
                hd4 (abs_nonneg _) (by positivity)
          _ = (C_match + 1) * (48 * C_η) ^ 4 *
                ((N : ℝ) ^ (4 * τ) * t₀ / (N : ℝ) ^ 2) := by ring
          _ = (C_match + 1) * (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ - 2 - 1 / 10) := by
              dsimp only [t₀]
              rw [← Real.rpow_natCast (N : ℝ) 2, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le,
                ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              congr 2; ring
      linarith
    have hrem5 : (M_d ^ 5 / ((5 : ℕ).factorial : ℝ)) *
        ((∫ t, |t| ^ 5 ∂ν_e) + (∫ t, |t| ^ 5 ∂μ_e)) ≤
        64 * (M_all + 2) * (48 * C_η) ^ 5 * (N : ℝ) ^ (5 * τ - 5 / 2) := by
      rw [hpow_M 5, show ((5 : ℕ) : ℝ) * τ = 5 * τ by ring]
      have hfac : (1 : ℝ) ≤ ((Nat.factorial 5 : ℕ) : ℝ) := by norm_num [Nat.factorial]
      calc (48 * C_η) ^ 5 * (N : ℝ) ^ (5 * τ) / ((Nat.factorial 5 : ℕ) : ℝ) *
            ((∫ t, |t| ^ 5 ∂ν_e) + (∫ t, |t| ^ 5 ∂μ_e))
          ≤ (48 * C_η) ^ 5 * (N : ℝ) ^ (5 * τ) / 1 *
            (64 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ))) :=
            mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac)
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
                (integral_nonneg fun _ ↦ by positivity)) (by positivity)
        _ = 64 * (M_all + 2) * (48 * C_η) ^ 5 *
              ((N : ℝ) ^ (5 * τ) * (N : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
        _ = 64 * (M_all + 2) * (48 * C_η) ^ 5 * (N : ℝ) ^ (5 * τ - 5 / 2) := by
            rw [← Real.rpow_add hN_pos, sub_eq_add_neg]
    have hexp2 : (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (2 * τ - 3) ≤
        (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp3 : (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (3 * τ - 3) ≤
        (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp4 : (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (4 * τ - 2 - 1 / 10) ≤
        (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hexp5 : (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (5 * τ - 5 / 2) ≤
        (N : ℝ) ^ (-2 - 4 * τ) := by
      rw [← Real.rpow_add hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    calc C_pre * (_ + _)
        ≤ 120 * (144 * C_η) ^ k * (N : ℝ) ^ ((k : ℝ) * τ) *
            ((48 * C_η) ^ 2 * (N : ℝ) ^ (2 * τ - 3) +
              (48 * C_η) ^ 3 * (N : ℝ) ^ (3 * τ - 3) +
              (C_match + 1) * (48 * C_η) ^ 4 * (N : ℝ) ^ (4 * τ - 2 - 1 / 10) +
              64 * (M_all + 2) * (48 * C_η) ^ 5 * (N : ℝ) ^ (5 * τ - 5 / 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum5 hrem5) (by positivity)
      _ = 120 * (144 * C_η) ^ k *
            ((48 * C_η) ^ 2 * ((N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (2 * τ - 3)) +
              (48 * C_η) ^ 3 * ((N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (3 * τ - 3)) +
              (C_match + 1) * (48 * C_η) ^ 4 *
                ((N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (4 * τ - 2 - 1 / 10)) +
              64 * (M_all + 2) * (48 * C_η) ^ 5 *
                ((N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (5 * τ - 5 / 2))) := by ring
      _ ≤ 120 * (144 * C_η) ^ k *
            ((48 * C_η) ^ 2 * (N : ℝ) ^ (-2 - 4 * τ) +
              (48 * C_η) ^ 3 * (N : ℝ) ^ (-2 - 4 * τ) +
              (C_match + 1) * (48 * C_η) ^ 4 * (N : ℝ) ^ (-2 - 4 * τ) +
              64 * (M_all + 2) * (48 * C_η) ^ 5 * (N : ℝ) ^ (-2 - 4 * τ)) := by gcongr
      _ = 120 * (144 * C_η) ^ k * ((48 * C_η) ^ 2 + (48 * C_η) ^ 3 +
            (C_match + 1) * (48 * C_η) ^ 4 + 64 * (M_all + 2) * (48 * C_η) ^ 5) *
            (N : ℝ) ^ (-2 - 4 * τ) := by ring

end HybridGreenComparison

/-! ### 4. Full OU-matched multi-point Green comparison theorem -/

section MainGreenComparison

private lemma exists_hybrid_green_comparison {c₁ c₂ c₃ C_match M_ν M_μ E R η : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCmatch : 0 < C_match)
    (hMν : 0 < M_ν) (_hMμ : 0 < M_μ) (hE : E ∈ Ioo (-2 : ℝ) 2) (_hR : 0 < R) (hη : 0 < η)
    {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000)
    (hkτ_le : (k : ℝ) * τ ≤ 1 / 1000)
    {q_mom : ℕ} (hq_ge6 : 6 ≤ q_mom)
    (hqm4_δ : ((k : ℝ) + 14) ≤ ((q_mom - 4 : ℕ) : ℝ) * (τ / 200))
    (hqm1_δ : ((k : ℝ) + 15) ≤ ((q_mom - 1 : ℕ) : ℝ) * (τ / 200)) :
    ∃ (N_lin : ℕ) (C_lin : ℝ), 0 < C_lin ∧
      ∀ {N : ℕ}, N_lin ≤ N →
        ∀ (ν μ_t₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
          [∀ p, IsProbabilityMeasure (ν p)] [∀ p, IsProbabilityMeasure (μ_t₀ p)],
        (∀ p, ∫ y, y ∂(ν p) = 0) →
        (∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p)) →
        (∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) q_mom (ν p)) →
        (∀ p, ∫ y, |Real.sqrt N * y| ^ q_mom ∂(ν p) ≤ M_ν) →
        (∀ p, ∫ y, y ∂(μ_t₀ p) = 0) →
        (∀ p, p.1.1 ≠ p.1.2 → (c₁ / 6) / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(μ_t₀ p)) →
        (∀ p, ∫ y, y ^ 2 ∂(μ_t₀ p) ≤ (3 * c₂ + 2) / (N : ℝ)) →
        (∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) q_mom (μ_t₀ p)) →
        (∀ p, ∫ y, |Real.sqrt N * y| ^ q_mom ∂(μ_t₀ p) ≤ M_μ) →
        (let t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ));
          (∀ p, p.1.1 ≠ p.1.2 →
            (∫ y, y ^ 2 ∂(μ_t₀ p) = ∫ y, y ^ 2 ∂(ν p)) ∧
            (∫ y, y ^ 3 ∂(μ_t₀ p) = ∫ y, y ^ 3 ∂(ν p)) ∧
            |∫ y, y ^ 4 ∂(μ_t₀ p) - ∫ y, y ^ 4 ∂(ν p)| ≤
              C_match * t₀ / (N : ℝ) ^ 2) ∧
          (∀ p, p.1.1 = p.1.2 →
            |∫ y, y ^ 2 ∂(μ_t₀ p) - ∫ y, y ^ 2 ∂(ν p)| ≤ 2 * t₀ / (N : ℝ))) →
        ∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
          |(∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η)
              (symMatrixOfUpper y) ∂(Measure.pi ν)) -
           (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η)
              (symMatrixOfUpper y) ∂(Measure.pi μ_t₀))| ≤
            C_lin * (N : ℝ) ^ (-4 * τ) := by
  set δ : ℝ := τ / 200
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < τ / 160 := by dsimp only [δ]; linarith
  set M_all : ℝ := max M_ν M_μ
  have hM_max_pos : 0 < M_all := lt_of_lt_of_le hMν (le_max_left _ _)
  set ρE : ℝ := stdSemicircleDensity E
  have hρE_pos : 0 < ρE := stdSemicircleDensity_pos_iff.mpr hE
  set C_η : ℝ := max 1 (ρE / η)
  have hCη_ge1 : 1 ≤ C_η := le_max_left _ _
  have hρη_le : ρE / η ≤ C_η := le_max_right _ _
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  obtain ⟨N_rig, hrig_all⟩ := eigenvalue_rigidity_of_bounded_pi
    (c₁ := c₁ / 12) (c₂ := 3 * c₂ + 3) (c₃ := c₃ + 5) (C_R := 2) (δ := δ) (τ := τ)
    (D := (k : ℝ) + 10)
    (by positivity) (by linarith) (by linarith) (by norm_num) hδ_pos.le hτ_pos
    (by linarith) hδ_lt (by positivity)
  set C_tr : ℝ := 4 ^ 4 * (5 : ℝ) * (M_all + 1) ^ 4
  have hCtr_pos : 0 < C_tr := by positivity
  obtain ⟨N_re, hN_re⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := (1 : ℝ)) (by norm_num)
    ((R + 1) / ρE)
  obtain ⟨N_im, hN_im⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := τ) hτ_pos (max 1 (η / ρE))
  obtain ⟨N_3, hN_3⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 2 - δ) (by linarith) 48
  obtain ⟨N_4, hN_4⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := (6 : ℝ)) (by norm_num)
    (max (24 * C_tr / c₁) (2 * C_tr + 1))
  set C_diag : ℝ := 120 * (144 * C_η) ^ k *
    (3 * (48 * C_η) ^ 2 + 4 * (3 * c₂ + 3) * (48 * C_η) ^ 3)
  set C_off : ℝ := 120 * (144 * C_η) ^ k *
    ((48 * C_η) ^ 2 + (48 * C_η) ^ 3 + (C_match + 1) * (48 * C_η) ^ 4 +
      64 * (M_all + 2) * (48 * C_η) ^ 5)
  set C_tr_bnd : ℝ := 2 * (ρE / η) ^ k * M_all + (k : ℝ) * (ρE / η) ^ (k + 1) * M_all
  set C_lin : ℝ := 2 * C_tr_bnd + (2 * C_η ^ k + C_diag + C_off)
  refine ⟨max 4 (max N_rig (max N_re (max N_im (max N_3 N_4)))), C_lin, by positivity, ?_⟩
  intro N hN ν μ_t₀ _ _ hν_mean hν_lo hν_hi hν_row hν_lp hν_mom
    hμ_mean hμ_lo hμ_hi hμ_lp hμ_mom hmatch x hx_bd
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 4) ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsqN_ge1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hN_ge1
  have hN_r1 := (le_max_right _ _).trans hN
  have hN_rig : N_rig ≤ N := (le_max_left _ _).trans hN_r1
  have hN_r2 := (le_max_right _ _).trans hN_r1
  have hN_re' : N_re ≤ N := (le_max_left _ _).trans hN_r2
  have hN_r3 := (le_max_right _ _).trans hN_r2
  have hN_im' : N_im ≤ N := (le_max_left _ _).trans hN_r3
  have hN_r4 := (le_max_right _ _).trans hN_r3
  have hN_3' : N_3 ≤ N := (le_max_left _ _).trans hN_r4
  have hN_4' : N_4 ≤ N := (le_max_right _ _).trans hN_r4
  set K : ℝ := (N : ℝ) ^ δ
  have hK_ge1 : 1 ≤ K := Real.one_le_rpow hN_ge1 hδ_pos.le
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  set R_tr : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  have hRtr_pos : 0 < R_tr := Real.rpow_pos_of_pos hN_pos _
  have hRtr_eq : K / Real.sqrt N = R_tr := by
    dsimp only [R_tr, K]; rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hN_pos]; congr 1; ring
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have ht₀_le1 : t₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  set z : Fin k → ℂ := fun r ↦ bulkScaledZ E N (x r) η
  have hz_im : ∀ r, 0 < (z r).im := fun r ↦ by
    dsimp only [z]; rw [bulkScaledZ_im]; positivity
  have hz_re : ∀ r, (z r).re ∈ Icc (-4 : ℝ) 4 := fun r ↦ by
    dsimp only [z]; rw [bulkScaledZ_re]
    have hN1_eq : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    have hNR : R + 1 ≤ (N : ℝ) * ρE := by
      have h1 : (R + 1) / ρE ≤ (N : ℝ) := by simpa [hN1_eq] using hN_re N hN_re'
      exact (div_le_iff₀ hρE_pos).mp h1
    have hdiv_le : |x r / ((N : ℝ) * ρE)| ≤ 1 := by
      rw [abs_div, abs_of_pos (mul_pos hN_pos hρE_pos), div_le_one (mul_pos hN_pos hρE_pos)]
      linarith only [hx_bd r, hNR]
    have hE_abs : |E| ≤ 2 := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hsum := (abs_add_le E (x r / ((N : ℝ) * ρE))).trans (add_le_add hE_abs hdiv_le)
    rw [abs_le] at hsum; exact ⟨by linarith, by linarith⟩
  have hz_le : ∀ r, (z r).im ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) := fun r ↦ by
    dsimp only [z]; rw [bulkScaledZ_im]
    have h1 : η / ρE ≤ (N : ℝ) ^ τ := (le_max_right _ _).trans (hN_im N hN_im')
    rw [div_le_iff₀ (mul_pos hN_pos hρE_pos)]
    have hmul : (N : ℝ) ^ (-(1 : ℝ) + τ) * ((N : ℝ) * ρE) = (N : ℝ) ^ τ * ρE := by
      rw [mul_comm (N : ℝ) ρE, ← mul_assoc, mul_comm ((N : ℝ) ^ (-(1 : ℝ) + τ)) ρE,
        mul_assoc, ← Real.rpow_add_one hN_pos.ne']
      rw [mul_comm]; congr 2; ring
    rw [hmul]
    exact (div_le_iff₀ hρE_pos).mp h1
  have hz_ratio :
      ∀ r, (N : ℝ) ^ (-(1 : ℝ) + τ) / (z r).im ≤ C_η * (N : ℝ) ^ τ := fun r ↦ by
    dsimp only [z]; rw [bulkScaledZ_im]
    have hpow : (N : ℝ) ^ (-(1 : ℝ) + τ) * (N : ℝ) = (N : ℝ) ^ τ := by
      rw [← Real.rpow_add_one hN_pos.ne']; congr 1; ring
    calc (N : ℝ) ^ (-(1 : ℝ) + τ) / (η / ((N : ℝ) * ρE))
        = (ρE / η) * ((N : ℝ) ^ (-(1 : ℝ) + τ) * (N : ℝ)) := by
          field_simp [hη.ne', hN_pos.ne', hρE_pos.ne']
      _ = (ρE / η) * (N : ℝ) ^ τ := by rw [hpow]
      _ ≤ C_η * (N : ℝ) ^ τ := mul_le_mul_of_nonneg_right hρη_le (by positivity)
  set M_z : ℝ := (N : ℝ) * (ρE / η)
  have hMz_nn : 0 ≤ M_z := by positivity
  have hz_inv_bd : ∀ r, (z r).im⁻¹ ≤ M_z := fun r ↦ by
    dsimp only [z, M_z]; rw [bulkScaledZ_im, inv_div]; apply le_of_eq; ring
  set B_glob : ℝ := M_z ^ k
  have hBglob_eq : B_glob = (ρE / η) ^ k * (N : ℝ) ^ k := by
    dsimp only [B_glob, M_z]; rw [mul_pow, mul_comm]
  have hB_le :
      B_glob * (N : ℝ) ^ (-((k : ℝ) + 10)) ≤ C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) := by
    rw [hBglob_eq, ← Real.rpow_natCast (N : ℝ) k, mul_assoc, ← Real.rpow_add hN_pos,
      show (k : ℝ) + -((k : ℝ) + 10) = -(10 : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρη_le k) (by positivity)
  set F_obs : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} → ℝ :=
    fun A ↦ bulkResolventProd z A.1
  have hF_cont : Continuous F_obs := continuous_bulkResolventProd_hermitian hz_im
  have hF_bd : ∀ A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}, |F_obs A| ≤ B_glob :=
    fun A ↦ abs_bulkResolventProd_le hN1 A.2 hMz_nn hz_im hz_inv_bd
  have hF_lip :
      ∀ A B : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian}, ∀ ε : ℝ, 0 ≤ ε →
      (∀ i j, ‖A.1 i j - B.1 i j‖ ≤ ε) → |F_obs A - F_obs B| ≤
        ((k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2) * ε :=
    fun A B ε hε hdiff ↦
      abs_bulkResolventProd_sub_le hN1 A.2 B.2 hMz_nn hε hz_im hz_inv_bd hdiff
  set G_fn : ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
    fun y ↦ bulkResolventProd z (symMatrixOfUpper y)
  set ν_tr : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (ν p).map (truncCentered R_tr (ν p))
  set μ_tr : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (μ_t₀ p).map (truncCentered R_tr (μ_t₀ p))
  have : ∀ p, IsProbabilityMeasure (ν_tr p) := fun _ ↦ inferInstance
  have : ∀ p, IsProbabilityMeasure (μ_tr p) := fun _ ↦ inferInstance
  have hK_qm4 : (N : ℝ) ^ ((k : ℝ) + 14) ≤ K ^ (q_mom - 4) := by
    dsimp only [K]
    rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (q_mom - 4), ← Real.rpow_mul hN_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hqm4_δ
  have hK_qm1 : (N : ℝ) ^ ((k : ℝ) + 15) ≤ K ^ (q_mom - 1) := by
    dsimp only [K]
    rw [← Real.rpow_natCast ((N : ℝ) ^ δ) (q_mom - 1), ← Real.rpow_mul hN_pos.le, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le hN_ge1 hqm1_δ
  have hK_q : (N : ℝ) ^ ((k : ℝ) + 15) ≤ K ^ q_mom :=
    hK_qm1.trans (pow_le_pow_right₀ hK_ge1 (Nat.sub_le q_mom 1))
  have hF_comp_cont : Continuous G_fn := continuous_bulkResolventProd_symMatrixOfUpper hz_im
  have hm4τ : (N : ℝ) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-4 * τ) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hτ_le])
  -- 1. Truncation errors
  have htrunc_err (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mean : ∀ p, ∫ y, y ∂(α p) = 0)
      (hα_lp : ∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) q_mom (α p))
      (hα_mom : ∀ p, ∫ y, |Real.sqrt N * y| ^ q_mom ∂(α p) ≤ M_all) :
      |∫ y, G_fn y ∂(Measure.pi α) -
       ∫ y, G_fn y ∂(Measure.pi fun p ↦ (α p).map (truncCentered R_tr (α p)))| ≤
        C_tr_bnd * (N : ℝ) ^ (-4 * τ) := by
    have hmp := measurePreserving_pi_map_coord α (fun p ↦ truncCentered R_tr (α p))
      (fun p ↦ measurable_truncCentered R_tr (α p))
    have hrew : ∫ y, G_fn y ∂(Measure.pi fun p ↦ (α p).map (truncCentered R_tr (α p))) =
        ∫ y, F_obs ⟨truncSymMatrix (K / Real.sqrt N) α y,
          isHermitian_truncSymMatrix (K / Real.sqrt N) α y⟩ ∂(Measure.pi α) := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hF_comp_cont.aestronglyMeasurable, hRtr_eq]
      exact integral_congr_ae (.of_forall fun y ↦ by simp only [F_obs, G_fn, truncSymMatrix_def])
    rw [hrew]
    have h1 := abs_integral_sub_truncSymMatrix_le hN1 (le_trans (by decide : 1 ≤ 6) hq_ge6) α
      hK_pos (by positivity : 0 ≤ B_glob) (by positivity) hα_mean hα_lp hα_mom
      hF_cont hF_bd hF_lip
    have hpow_A :
        B_glob * (N : ℝ) ^ 2 / K ^ q_mom ≤ (ρE / η) ^ k * (N : ℝ) ^ (-4 * τ) := by
      rw [hBglob_eq]
      have hdiv : (N : ℝ) ^ k * (N : ℝ) ^ 2 / K ^ q_mom ≤ (N : ℝ) ^ (-(10 : ℝ)) := by
        have hden : (N : ℝ) ^ ((k : ℝ) + 15) ≤ K ^ q_mom := hK_q
        calc (N : ℝ) ^ k * (N : ℝ) ^ 2 / K ^ q_mom
            ≤ (N : ℝ) ^ k * (N : ℝ) ^ 2 / (N : ℝ) ^ ((k : ℝ) + 15) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (N : ℝ) ^ (-(13 : ℝ)) := by
              rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_natCast (N : ℝ) 2,
                ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
              congr 1; ring
          _ ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      calc (ρE / η) ^ k * (N : ℝ) ^ k * (N : ℝ) ^ 2 / K ^ q_mom
          = (ρE / η) ^ k * ((N : ℝ) ^ k * (N : ℝ) ^ 2 / K ^ q_mom) := by ring
        _ ≤ (ρE / η) ^ k * (N : ℝ) ^ (-(10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ ≤ (ρE / η) ^ k * (N : ℝ) ^ (-4 * τ) :=
            mul_le_mul_of_nonneg_left hm4τ (by positivity)
    have hpow_B : (k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2 / (Real.sqrt N * K ^ (q_mom - 1)) ≤
        (k : ℝ) * (ρE / η) ^ (k + 1) * (N : ℝ) ^ (-4 * τ) := by
      have hMz_eq : M_z ^ (k + 1) = (ρE / η) ^ (k + 1) * (N : ℝ) ^ (k + 1) := by
        dsimp only [M_z]; rw [mul_pow, mul_comm]
      rw [hMz_eq]
      have hden : (N : ℝ) ^ ((k : ℝ) + 15) ≤ Real.sqrt N * K ^ (q_mom - 1) := by
        simpa only [one_mul] using mul_le_mul hsqN_ge1 hK_qm1 (by positivity) (by positivity)
      have hdiv : (N : ℝ) ^ (k + 1) * (N : ℝ) ^ 2 / (Real.sqrt N * K ^ (q_mom - 1)) ≤
          (N : ℝ) ^ (-(10 : ℝ)) := by
        calc (N : ℝ) ^ (k + 1) * (N : ℝ) ^ 2 / (Real.sqrt N * K ^ (q_mom - 1))
            ≤ (N : ℝ) ^ (k + 1) * (N : ℝ) ^ 2 / (N : ℝ) ^ ((k : ℝ) + 15) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (N : ℝ) ^ (-(12 : ℝ)) := by
              rw [← Real.rpow_natCast (N : ℝ) (k + 1), ← Real.rpow_natCast (N : ℝ) 2,
                ← Real.rpow_add hN_pos, ← Real.rpow_sub hN_pos]
              congr 1; push_cast; ring
          _ ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      calc (k : ℝ) * ((ρE / η) ^ (k + 1) * (N : ℝ) ^ (k + 1)) * (N : ℝ) ^ 2 /
            (Real.sqrt N * K ^ (q_mom - 1))
          = (k : ℝ) * (ρE / η) ^ (k + 1) *
              ((N : ℝ) ^ (k + 1) * (N : ℝ) ^ 2 / (Real.sqrt N * K ^ (q_mom - 1))) := by ring
        _ ≤ (k : ℝ) * (ρE / η) ^ (k + 1) * (N : ℝ) ^ (-(10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ ≤ (k : ℝ) * (ρE / η) ^ (k + 1) * (N : ℝ) ^ (-4 * τ) :=
            mul_le_mul_of_nonneg_left hm4τ (by positivity)
    have hA' : 2 * B_glob * ((N : ℝ) ^ 2 * (M_all / K ^ q_mom)) ≤
        2 * (ρE / η) ^ k * M_all * (N : ℝ) ^ (-4 * τ) := by
      rw [show 2 * B_glob * ((N : ℝ) ^ 2 * (M_all / K ^ q_mom)) =
        2 * M_all * (B_glob * (N : ℝ) ^ 2 / K ^ q_mom) by ring]
      calc 2 * M_all * (B_glob * (N : ℝ) ^ 2 / K ^ q_mom)
          ≤ 2 * M_all * ((ρE / η) ^ k * (N : ℝ) ^ (-4 * τ)) :=
            mul_le_mul_of_nonneg_left hpow_A (by positivity)
        _ = 2 * (ρE / η) ^ k * M_all * (N : ℝ) ^ (-4 * τ) := by ring
    have hB' : ((k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2) *
          (M_all / (Real.sqrt N * K ^ (q_mom - 1))) ≤
        (k : ℝ) * (ρE / η) ^ (k + 1) * M_all * (N : ℝ) ^ (-4 * τ) := by
      rw [show ((k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2) *
          (M_all / (Real.sqrt N * K ^ (q_mom - 1))) =
        M_all * ((k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2 /
          (Real.sqrt N * K ^ (q_mom - 1))) by ring]
      calc M_all * ((k : ℝ) * M_z ^ (k + 1) * (N : ℝ) ^ 2 /
            (Real.sqrt N * K ^ (q_mom - 1)))
          ≤ M_all * ((k : ℝ) * (ρE / η) ^ (k + 1) * (N : ℝ) ^ (-4 * τ)) :=
            mul_le_mul_of_nonneg_left hpow_B (by positivity)
        _ = (k : ℝ) * (ρE / η) ^ (k + 1) * M_all * (N : ℝ) ^ (-4 * τ) := by ring
    dsimp only [C_tr_bnd]
    linarith only [h1, hA', hB']
  have htr_ν := htrunc_err ν hν_mean hν_lp fun p ↦ (hν_mom p).trans (le_max_left _ _)
  have htr_μ := htrunc_err μ_t₀ hμ_mean hμ_lp fun p ↦ (hμ_mom p).trans (le_max_right _ _)
  -- Moment shifts and threshold inequalities
  have htr_mom_shift (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mean : ∀ p, ∫ y, y ∂(α p) = 0)
      (hα_lp : ∀ p, MemLp (fun y : ℝ ↦ Real.sqrt N * y) q_mom (α p))
      (hα_mom : ∀ p, ∫ y, |Real.sqrt N * y| ^ q_mom ∂(α p) ≤ M_all)
      (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) (j : ℕ) (hj2 : 2 ≤ j) (hj4 : j ≤ 4) :
      |∫ r, r ^ j ∂((α p).map (truncCentered R_tr (α p))) - ∫ y, y ^ j ∂(α p)| ≤
        C_tr * (N : ℝ) ^ (-(9 : ℝ)) := by
    rw [integral_map (measurable_truncCentered R_tr (α p)).aemeasurable
      (continuous_pow j).aestronglyMeasurable, ← hRtr_eq]
    have h1 := abs_integral_pow_sub_truncCentered_pow_le hN1 hj2
      ((Nat.add_le_add_right hj4 1).trans (le_trans (by decide : 5 ≤ 6) hq_ge6)) hK_ge1
      hM_max_pos.le (hα_mean p) (hα_lp p) (hα_mom p)
    have hpow_le : (N : ℝ) ^ (9 : ℝ) ≤ K ^ (q_mom - j) :=
      (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans
        (hK_qm4.trans (pow_le_pow_right₀ hK_ge1 (Nat.sub_le_sub_left hj4 q_mom)))
    have hnum_le : 4 ^ j * (j + 1 : ℝ) * (M_all + 1) ^ j ≤ C_tr := by
      dsimp only [C_tr]
      have h4 : (4 : ℝ) ^ j ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) hj4
      have hj5 : (j + 1 : ℝ) ≤ 5 := by exact_mod_cast (Nat.add_le_add_right hj4 1)
      have hM4 : (M_all + 1) ^ j ≤ (M_all + 1) ^ 4 :=
        pow_le_pow_right₀ (by linarith only [hM_max_pos]) hj4
      gcongr
    calc |∫ y, truncCentered (K / Real.sqrt N) (α p) y ^ j ∂(α p) - ∫ y, y ^ j ∂(α p)|
        ≤ (4 ^ j * (j + 1 : ℝ) * (M_all + 1) ^ j) / K ^ (q_mom - j) := h1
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
  have hM_le_K : M_all ≤ K ^ (q_mom - 1) := by
    have h4 : 2 * C_tr + 1 ≤ (N : ℝ) ^ (6 : ℝ) := (le_max_right _ _).trans (hN_4 N hN_4')
    have hM_Ctr : M_all ≤ C_tr := by
      dsimp only [C_tr]
      have h1 : M_all + 1 ≤ (M_all + 1) ^ 4 := by
        calc M_all + 1 = (M_all + 1) ^ 1 := (pow_one _).symm
          _ ≤ (M_all + 1) ^ 4 := pow_le_pow_right₀ (by linarith only [hM_max_pos]) (by norm_num)
      linarith only [h1, hM_max_pos]
    have hN6k : (N : ℝ) ^ (6 : ℝ) ≤ (N : ℝ) ^ ((k : ℝ) + 15) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    linarith only [h4, hM_Ctr, hN6k, hK_qm1, hCtr_pos]
  have hvar_shift_ν (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      |∫ r, r ^ 2 ∂(ν_tr p) - ∫ y, y ^ 2 ∂(ν p)| ≤ C_tr * (N : ℝ) ^ (-(9 : ℝ)) :=
    htr_mom_shift ν hν_mean hν_lp
      (fun q ↦ (hν_mom q).trans (le_max_left _ _)) p 2 le_rfl (by omega)
  have hvar_shift_μ (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      |∫ r, r ^ 2 ∂(μ_tr p) - ∫ y, y ^ 2 ∂(μ_t₀ p)| ≤
        C_tr * (N : ℝ) ^ (-(9 : ℝ)) :=
    htr_mom_shift μ_t₀ hμ_mean hμ_lp
      (fun q ↦ (hμ_mom q).trans (le_max_right _ _)) p 2 le_rfl (by omega)
  have hhyb_rig (α : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
      [∀ p, IsProbabilityMeasure (α p)]
      (hα_mem : ∀ p, α p = ν_tr p ∨ α p = μ_tr p) :=
    hybrid_green_rigidity_bound hN1 hc₁ hc₂ hτ_pos hτ_le hRtr_pos (hrig_all N hN_rig)
      ν μ_t₀ hν_lo hν_hi hν_row hμ_lo hμ_hi
      (fun p hne ↦ (hmatch.1 p hne).1)
      (fun p heq ↦ (hmatch.2 p heq).trans
        (div_le_div_of_nonneg_right (by linarith only [ht₀_le1]) hN_pos.le))
      hvar_shift_ν hvar_shift_μ hCtr_c1 hCtr_1 α hα_mem
  -- 2. Lindeberg telescoping between `ν_tr` and `μ_tr`
  have hlind : |∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr)| ≤
      (2 * C_η ^ k + C_diag + C_off) * (N : ℝ) ^ (-4 * τ) := by
    have htele := telescoping_pi_swap ν_tr μ_tr G_fn
    set e_eq := Fintype.equivFin {ij : Fin N × Fin N // ij.1 ≤ ij.2}
    set hyb : ℕ → {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
      fun r p ↦ if (e_eq p).val < r then μ_tr p else ν_tr p
    have h48R : 48 * R_tr ≤ 1 := by
      have h1 : (48 : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) := hN_3 N hN_3'
      dsimp only [R_tr]
      rw [show (-(1 / 2 : ℝ) + δ) = -(1 / 2 - δ) by ring, Real.rpow_neg hN_pos.le,
        mul_inv_le_iff₀ (by positivity)]
      linarith only [h1]
    have hstep (r : Fin (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2})) :
        let e := e_eq.symm r
        |∫ y, G_fn y ∂(Measure.pi (hyb r.val)) -
          ∫ y, G_fn y ∂(Measure.pi (Function.update (hyb r.val) e (μ_tr e)))| ≤
          2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) +
          if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
          else C_off * (N : ℝ) ^ (-2 - 4 * τ) := by
      intro e
      have hα_mem : ∀ p, hyb r.val p = ν_tr p ∨ hyb r.val p = μ_tr p := fun p ↦ by
        dsimp only [hyb]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have : ∀ p, IsProbabilityMeasure (hyb r.val p) := fun p ↦ by
        rcases hα_mem p with h | h <;> rw [h] <;> infer_instance
      obtain ⟨Ω_rig, _, hΩ_prob, hΩ_all⟩ := hhyb_rig (hyb r.val) hα_mem
      have hsupp1 : ∀ᵐ t ∂(ν_tr e), |t| ≤ 2 * R_tr :=
        (ae_map_iff (measurable_truncCentered R_tr (ν e)).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr
            (.of_forall fun y ↦ abs_truncCentered_le hRtr_pos.le (ν e) y)
      have hsupp2 : ∀ᵐ t ∂(μ_tr e), |t| ≤ 2 * R_tr :=
        (ae_map_iff (measurable_truncCentered R_tr (μ_t₀ e)).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr
            (.of_forall fun y ↦ abs_truncCentered_le hRtr_pos.le (μ_t₀ e) y)
      have hmean1 : ∫ t, t ∂(ν_tr e) = 0 := by
        change ∫ t, id t ∂_ = 0
        rw [integral_map (measurable_truncCentered R_tr (ν e)).aemeasurable
          aestronglyMeasurable_id]
        exact integral_truncCentered hRtr_pos.le (ν e)
      have hmean2 : ∫ t, t ∂(μ_tr e) = 0 := by
        change ∫ t, id t ∂_ = 0
        rw [integral_map (measurable_truncCentered R_tr (μ_t₀ e)).aemeasurable
          aestronglyMeasurable_id]
        exact integral_truncCentered hRtr_pos.le (μ_t₀ e)
      have h1N : 1 / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith only [hN_ge1]
      have hvar1 : ∫ t, t ^ 2 ∂(ν_tr e) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        have h1 := hν_hi e
        have h2 := (abs_le.mp ((hvar_shift_ν e).trans hCtr_1)).2
        have h3 : c₂ / (N : ℝ) + 1 / (N : ℝ) ≤ (3 * c₂ + 3) / (N : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [hc₂_pos]) hN_pos.le
        linarith only [h1, h2, h1N, h3]
      have hvar2 : ∫ t, t ^ 2 ∂(μ_tr e) ≤ (3 * c₂ + 3) / (N : ℝ) := by
        have h1 := hμ_hi e
        have h2 := (abs_le.mp ((hvar_shift_μ e).trans hCtr_1)).2
        have h3 : (3 * c₂ + 2) / (N : ℝ) + 1 / (N : ℝ) = (3 * c₂ + 3) / (N : ℝ) := by ring
        linarith only [h1, h2, h1N, h3]
      have hmom5_1 :
          ∫ t, |t| ^ 5 ∂(ν_tr e) ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        dsimp only [ν_tr]; rw [← hRtr_eq]
        exact abs_fifth_moment_truncCentered_le hN1 hq_ge6 hK_ge1 hM_le_K
          (hν_mean e) (hν_lp e) ((hν_mom e).trans (le_max_left _ _))
      have hmom5_2 :
          ∫ t, |t| ^ 5 ∂(μ_tr e) ≤ 32 * (M_all + 2) * (N : ℝ) ^ (-(5 / 2 : ℝ)) := by
        dsimp only [μ_tr]; rw [← hRtr_eq]
        exact abs_fifth_moment_truncCentered_le hN1 hq_ge6 hK_ge1 hM_le_K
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
          |∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e)| ≤
            2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
          |∫ t, t ^ 3 ∂(ν_tr e) - ∫ t, t ^ 3 ∂(μ_tr e)| ≤
            2 * C_tr * (N : ℝ) ^ (-(9 : ℝ)) ∧
          |∫ t, t ^ 4 ∂(ν_tr e) - ∫ t, t ^ 4 ∂(μ_tr e)| ≤
            (C_match + 1) * t₀ / (N : ℝ) ^ 2 := by
        obtain ⟨hm2, hm3, hm4⟩ := hmatch.1 e hne
        refine ⟨?_, ?_, ?_⟩
        · have h1 := hvar_shift_ν e; have h2 := hvar_shift_μ e
          have hsub : ∫ t, t ^ 2 ∂(ν_tr e) - ∫ t, t ^ 2 ∂(μ_tr e) =
              (∫ t, t ^ 2 ∂(ν_tr e) - ∫ y, y ^ 2 ∂(ν e)) -
              (∫ t, t ^ 2 ∂(μ_tr e) - ∫ y, y ^ 2 ∂(μ_t₀ e)) := by rw [hm2]; ring
          rw [hsub]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
        · have h1 := htr_mom_shift ν hν_mean hν_lp
            (fun q ↦ (hν_mom q).trans (le_max_left _ _)) e 3 (by omega) (by omega)
          have h2 := htr_mom_shift μ_t₀ hμ_mean hμ_lp
            (fun q ↦ (hμ_mom q).trans (le_max_right _ _)) e 3 (by omega) (by omega)
          have hsub : ∫ t, t ^ 3 ∂(ν_tr e) - ∫ t, t ^ 3 ∂(μ_tr e) =
              (∫ t, t ^ 3 ∂(ν_tr e) - ∫ y, y ^ 3 ∂(ν e)) -
              (∫ t, t ^ 3 ∂(μ_tr e) - ∫ y, y ^ 3 ∂(μ_t₀ e)) := by rw [hm3]; ring
          rw [hsub]; exact (abs_sub _ _).trans (by linarith only [h1, h2])
        · have h1 := htr_mom_shift ν hν_mean hν_lp
            (fun q ↦ (hν_mom q).trans (le_max_left _ _)) e 4 (by omega) le_rfl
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
      exact hybrid_green_lindeberg_step hN1 hk hc₂_pos hτ_pos hτ_le hδ_pos rfl
        hCmatch hM_max_pos hCη_ge1 (by positivity) hkτ_le h48R h2Ctr_N9
        hz_re hz_im hz_le hz_ratio
        (fun x ↦ hF_bd ⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩)
        hB_le (hyb r.val) e (ν_tr e) (μ_tr e) (by dsimp only [hyb, e]; simp)
        hsupp1 hsupp2 hmean1 hmean2 hvar1 hvar2 hmom5_1 hmom5_2 hdiag_diff hoff_diff
        hΩ_prob hΩ_all
    have hcard_U :
        (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) ≤ (N : ℝ) ^ 2 := by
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
            (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) +
              if (e_eq.symm r).1.1 = (e_eq.symm r).1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
              else C_off * (N : ℝ) ^ (-2 - 4 * τ)) := Finset.sum_le_sum fun r _ ↦ hstep r
      _ = ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) +
              if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ)
              else C_off * (N : ℝ) ^ (-2 - 4 * τ)) :=
          Fintype.sum_equiv e_eq.symm _ _ fun _ ↦ rfl
      _ ≤ ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
            (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ)) +
              (if e.1.1 = e.1.2 then C_diag * (N : ℝ) ^ (-1 - 4 * τ) else 0) +
              C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs <;> linarith only [show 0 ≤ C_diag * (N : ℝ) ^ (-1 - 4 * τ) by positivity,
            show 0 ≤ C_off * (N : ℝ) ^ (-2 - 4 * τ) by positivity]
      _ = (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) *
            (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ))) +
          ((Finset.univ.filter fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
            e.1.1 = e.1.2).card : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) +
          (Fintype.card {ij : Fin N × Fin N // ij.1 ≤ ij.2} : ℝ) *
            (C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, Finset.card_univ,
            nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ (N : ℝ) ^ 2 * (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ))) +
          (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) +
          (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - 4 * τ)) := by gcongr
      _ ≤ 2 * C_η ^ k * (N : ℝ) ^ (-4 * τ) + C_diag * (N : ℝ) ^ (-4 * τ) +
            C_off * (N : ℝ) ^ (-4 * τ) := by
          have h1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; linarith only [hτ_le])
          have h2 : (N : ℝ) * (N : ℝ) ^ (-1 - 4 * τ) = (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_one_add' hN_pos.le (by linarith only [hτ_pos, hτ_le])]
            congr 1; ring
          have h3 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-2 - 4 * τ) = (N : ℝ) ^ (-4 * τ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos]
            congr 1; push_cast; ring
          have hc1 : (N : ℝ) ^ 2 * (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ))) ≤
              2 * C_η ^ k * (N : ℝ) ^ (-4 * τ) := by
            rw [show (N : ℝ) ^ 2 * (2 * C_η ^ k * (N : ℝ) ^ (-(10 : ℝ))) =
              2 * C_η ^ k * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-(10 : ℝ))) by ring]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
          have hc2 : (N : ℝ) * (C_diag * (N : ℝ) ^ (-1 - 4 * τ)) =
              C_diag * (N : ℝ) ^ (-4 * τ) := by
            rw [← mul_assoc, mul_comm (N : ℝ) C_diag, mul_assoc, h2]
          have hc3 : (N : ℝ) ^ 2 * (C_off * (N : ℝ) ^ (-2 - 4 * τ)) =
              C_off * (N : ℝ) ^ (-4 * τ) := by
            rw [← mul_assoc, mul_comm ((N : ℝ) ^ 2) C_off, mul_assoc, h3]
          linarith only [hc1, hc2, hc3]
      _ = (2 * C_η ^ k + C_diag + C_off) * (N : ℝ) ^ (-4 * τ) := by ring
  have hsub : ∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi μ_t₀) =
      (∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi ν_tr)) +
      (∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr)) +
      (∫ y, G_fn y ∂(Measure.pi μ_tr) - ∫ y, G_fn y ∂(Measure.pi μ_t₀)) := by ring
  rw [hsub]
  have htri : |∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi ν_tr) +
        (∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr)) +
        (∫ y, G_fn y ∂(Measure.pi μ_tr) - ∫ y, G_fn y ∂(Measure.pi μ_t₀))| ≤
      |∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi ν_tr)| +
      |∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr)| +
      |∫ y, G_fn y ∂(Measure.pi μ_tr) - ∫ y, G_fn y ∂(Measure.pi μ_t₀)| := by
    linarith [abs_add_le
      (∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi ν_tr) +
        (∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr)))
      (∫ y, G_fn y ∂(Measure.pi μ_tr) - ∫ y, G_fn y ∂(Measure.pi μ_t₀)),
      abs_add_le
        (∫ y, G_fn y ∂(Measure.pi ν) - ∫ y, G_fn y ∂(Measure.pi ν_tr))
        (∫ y, G_fn y ∂(Measure.pi ν_tr) - ∫ y, G_fn y ∂(Measure.pi μ_tr))]
  rw [abs_sub_comm
    (∫ y, G_fn y ∂(Measure.pi μ_tr)) (∫ y, G_fn y ∂(Measure.pi μ_t₀))] at htri
  dsimp only [C_lin]
  linarith only [htri, htr_ν, htr_μ, hlind]

/-- **Main OU-matched multi-point Green comparison theorem**:
For any real symmetric asymptotic generalized Wigner ensemble `H_N` with uniform moments,
`E ∈ (-2, 2)`, `k ≥ 1`, and fixed `R, η > 0`, there exist parameter-uniform thresholds and a
four-moment matched base law `μ₀` whose OU flow `H_{t₀}` at `t₀ = N^{-1/10}` matches the
expected `k`-point bulk resolvent products of `H_N` uniformly on `|x r| ≤ R` within
`C_cmp * N^{-4 τ}` (`τ = 1 / (1000 * (k + 10))`). -/
theorem exists_ou_matched_green_comparison.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    {μ : ℕ → ℝ} (hμ : ∀ p, 1 ≤ p → 0 < μ p)
    {E R η : ℝ} (hE : E ∈ Ioo (-2 : ℝ) 2) (hR : 0 < R) (hη : 0 < η)
    {k : ℕ} (hk : 1 ≤ k) :
    let τ : ℝ := 1 / (1000 * ((k : ℝ) + 10))
    ∃ (N_cmp : ℕ) (C_cmp B₀ C_K : ℝ),
      0 < C_cmp ∧ 0 < B₀ ∧ 0 < C_K ∧
      ∀ {Ω : ℕ → Type u} [∀ N, MeasurableSpace (Ω N)]
        (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
        (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ),
        (∀ N, 1 ≤ N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃) →
        (∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N)) →
        HasUniformMoments H P μ →
        ∀ (N : ℕ), N_cmp ≤ N →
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
            (∀ (x : Fin k → ℝ), (∀ r, |x r| ≤ R) →
              |(∫ s, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η) (H N s) ∂(P N)) -
               (∫ y, bulkResolventProd (fun r ↦ bulkScaledZ E N (x r) η)
                  (symMatrixOfUpper y)
                  ∂(Measure.pi fun p ↦ ouFlowEntryMeasure N t₀ p (μ₀ p)))| ≤
                C_cmp * (N : ℝ) ^ (-4 * τ)) := by
  intro τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le : τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hkτ_le : (k : ℝ) * τ ≤ 1 / 1000 := by
    dsimp only [τ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  set δ : ℝ := τ / 200
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set q_mom : ℕ := Nat.ceil (((k : ℝ) + 15) / δ) + 1
  have hq_ge : ((k : ℝ) + 15) / δ + 1 ≤ (q_mom : ℝ) := by
    dsimp only [q_mom]; rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (((k : ℝ) + 15) / δ)]
  have hq_ge6 : 6 ≤ q_mom := by
    have h1 : (15 : ℝ) / δ ≥ 3000 := by
      dsimp only [δ]; rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith [hτ_le]
    have h2 : (15 : ℝ) / δ ≤ ((k : ℝ) + 15) / δ :=
      div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) hδ_pos.le
    exact_mod_cast (show (6 : ℝ) ≤ (q_mom : ℝ) by linarith)
  have hq_ge1 : 1 ≤ q_mom := le_trans (by decide : 1 ≤ 6) hq_ge6
  have hqm1_δ : (k : ℝ) + 15 ≤ ((q_mom - 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_sub hq_ge1, Nat.cast_one]
    have := mul_le_mul_of_nonneg_right
      (show ((k : ℝ) + 15) / δ ≤ (q_mom : ℝ) - 1 by linarith) hδ_pos.le
    rwa [div_mul_cancel₀ _ hδ_pos.ne'] at this
  have hqm4_δ : (k : ℝ) + 14 ≤ ((q_mom - 4 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_sub (le_trans (by decide : 4 ≤ 6) hq_ge6), Nat.cast_ofNat]
    have h2 : 3 * δ ≤ 1 := by dsimp only [δ]; linarith
    have h1 := hqm1_δ; rw [Nat.cast_sub hq_ge1, Nat.cast_one] at h1; linarith
  obtain ⟨B₀, C_K, C_match, _, _, hB₀_pos, hCK_pos, hCmatch_pos, _, _, hmatch_all⟩ :=
    exists_ou_matched_ensemble hc₁ hc₂ hc₃ (hμ 4 (by norm_num))
  set M_ν : ℝ := μ q_mom
  set M_μ : ℝ := 2 * (q_mom.factorial : ℝ) * Real.exp (C_K / 2)
  have hMν_pos : 0 < M_ν := hμ q_mom hq_ge1
  have hMμ_pos : 0 < M_μ := by positivity
  obtain ⟨N_lin, C_lin, hClin_pos, hlin⟩ :=
    exists_hybrid_green_comparison hc₁ hc₂ hc₃ hCmatch_pos hMν_pos hMμ_pos hE hR hη hk
      hτ_pos hτ_le hkτ_le hq_ge6 hqm4_δ hqm1_δ
  have hmin_pos : 0 < min (1 / 4 : ℝ) (c₁ / 8) := lt_min (by norm_num) (by positivity)
  obtain ⟨N_t₀, hN_t₀⟩ :=
    PaperLib.Probability.exists_nat_le_rpow (σ := (1 / 10 : ℝ)) (by norm_num)
      (min (1 / 4 : ℝ) (c₁ / 8))⁻¹
  set N_cmp : ℕ := max 1 (max N_lin N_t₀)
  refine ⟨N_cmp, C_lin, B₀, C_K, hClin_pos, hB₀_pos, hCK_pos, ?_⟩
  intro Ω _ P _ H hW hR_ens hM N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_lin : N_lin ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_t₀' : N_t₀ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsqN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  set t₀ : ℝ := (N : ℝ) ^ (-(1 / 10 : ℝ))
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hN_pos _
  have ht₀_le : t₀ ≤ min (1 / 4 : ℝ) (c₁ / 8) := by
    have h1 : (min (1 / 4 : ℝ) (c₁ / 8))⁻¹ ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
      hN_t₀ N hN_t₀'
    dsimp only [t₀]
    rw [Real.rpow_neg hN_pos.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hN_pos _) hmin_pos).mpr h1
  set ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ :=
    fun p ↦ (P N).map fun s ↦ (H N s p.1.1 p.1.2).re
  have hmarg (p : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :=
    marginal_moments_of_wigner (hW N hN1) (hR_ens N hN1) p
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
        simpa [Matrix.conjTranspose_apply] using
          (congr_fun (congr_fun hh b) a).symm
      dsimp only; rw [heq, norm_star]
  have hν_lo :
      ∀ p, p.1.1 ≠ p.1.2 → c₁ / (N : ℝ) ≤ ∫ y, y ^ 2 ∂(ν p) := fun p hne ↦ by
    rw [hν_sq p]; exact hW_unp.2.2.2.2.2.2.2.2.2.1 p.1.1 p.1.2 hne
  have hν_hi : ∀ p, ∫ y, y ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ) := fun p ↦ by
    rw [hν_sq p]; exact hW_unp.2.2.2.2.2.2.2.2.2.2 p.1.1 p.1.2
  have hν_row : ∀ a : Fin N,
      |∑ b : Fin N, (∫ y, y ^ 2 ∂(ν (upperIdx a b))) - 1| ≤
        c₃ / (N : ℝ) := fun a ↦ by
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
      (fun p hne ↦
        (div_le_div_of_nonneg_left hc₁.le hN_pos (by linarith)).trans (hν_lo p hne))
      (fun p ↦
        (hν_hi p).trans (div_le_div_of_nonneg_right (by linarith [hc₁, hc₂]) hN_pos.le))
      hν_row hν_lp4 (fun p ↦ (hν_mom_q 4 (by norm_num) p).2)
  refine ⟨μ₀, hμ₀_prob, hμ₀_bd, hμ₀_mean,
    fun t ht htt₀ ↦ ?_, fun x hx_bd ↦ ?_⟩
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
      memLp_and_integral_abs_pow_le_of_hasSubgaussianMGF (k := q_mom) hN1 hCK_pos (hsg p)
    have hz_im : ∀ r, 0 < (bulkScaledZ E N (x r) η).im := fun r ↦ by
      rw [bulkScaledZ_im]; have := stdSemicircleDensity_pos_iff.mpr hE; positivity
    have hF_rew := integral_eq_integral_pi_symMatrixOfUpper (hW N hN1) (hR_ens N hN1)
      (continuous_bulkResolventProd_hermitian (N := N) hz_im)
    dsimp only at hF_rew
    rw [hF_rew]
    exact hlin hN_lin ν μ_t₀ hν_mean hν_lo hν_hi hν_row
      (fun p ↦ (hν_mom_q q_mom hq_ge1 p).1) (fun p ↦ (hν_mom_q q_mom hq_ge1 p).2)
      hμ_mean hμ_lo hμ_hi (fun p ↦ (hμ_momk p).1) (fun p ↦ (hμ_momk p).2)
      ⟨fun p hne ↦
          ⟨(hmatch_t₀.1 p hne).2.1, (hmatch_t₀.1 p hne).2.2.1,
            (hmatch_t₀.1 p hne).2.2.2⟩,
        fun p heq ↦ (hmatch_t₀.2 p heq).2⟩
      x hx_bd

end MainGreenComparison

end ProbabilityTheory
