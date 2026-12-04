module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiStab

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weak-* CDF Stability of Dyadic Derivatives and Time Derivatives

Establishes quantitative and qualitative weak-* stability of `deriv (parisiDyadicBackward ...)`,
`parisiPullbackGradSq`, and `parisiDyadicDt` with respect to `dyadicCDFL1Dist`, culminating in
the joint weak-* and weight stability theorem `parisiDyadicDt_weak_stability`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiCDFStab

/-- Derivative stability of `parisiDyadicBackward` in `dyadicCDFL1Dist`. -/
theorem abs_deriv_parisiDyadicBackward_sub_of_cdf_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (y : ℝ) :
    let V := pSpinCovDeriv β 1
    let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
    |deriv (parisiDyadicBackward β ζ₁ n m) y - deriv (parisiDyadicBackward β ζ₂ n m) y| ≤
      4 * Real.sqrt E₀ := by
  let V := pSpinCovDeriv β 1
  let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
  have hE₀ : 0 ≤ E₀ :=
    mul_nonneg (mul_nonneg (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
      (pSpinCovSecondDeriv_nonneg zero_le_one)) (dyadicCDFL1Dist_nonneg _ _ _)
  have hb₁ := hasParisiBounds_parisiDyadicBackward hβ ζ₁ n m hm
  have hb₂ := hasParisiBounds_parisiDyadicBackward hβ ζ₂ n m hm
  have h1_cd2 : ContDiff ℝ 2 (deriv (parisiDyadicBackward β ζ₁ n m)) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hb₁.contDiff).2.2
  have h2_cd2 : ContDiff ℝ 2 (deriv (parisiDyadicBackward β ζ₂ n m)) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hb₂.contDiff).2.2
  let g : ℝ → ℝ := fun z ↦
    parisiDyadicBackward β ζ₁ n m z - parisiDyadicBackward β ζ₂ n m z
  have hg_diff : Differentiable ℝ g :=
    (hb₁.contDiff.differentiable (by decide)).sub (hb₂.contDiff.differentiable (by decide))
  have hdeq : deriv g = fun z ↦
      deriv (parisiDyadicBackward β ζ₁ n m) z - deriv (parisiDyadicBackward β ζ₂ n m) z :=
    funext fun z ↦ deriv_sub (hb₁.contDiff.differentiable (by decide) z)
      (hb₂.contDiff.differentiable (by decide) z)
  have hg1_diff : Differentiable ℝ (deriv g) := by
    rw [hdeq]; exact (h1_cd2.differentiable (by decide)).sub (h2_cd2.differentiable (by decide))
  have hg_bd : ∀ z, |g z| ≤ E₀ := fun z ↦ by
    have hraw := abs_parisiDyadicBackward_sub_of_cdf_le hβ ζ₁ ζ₂ n m hm z
    have hsum_le : (∑ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n),
          |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) ≤
        pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n := by
      have hterm : ∀ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n),
          |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) ≤
            |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
              (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) := by
        intro r hr
        have hr_lt := (Finset.mem_Ico.mp hr).2
        have hq0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
        have hqle : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          gcongr; exact_mod_cast Nat.le_succ r
        have hq1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hr_lt
        have hvstep := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hq0 hqle hq1
        have hdiff : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (r : ℝ) / (2 : ℝ) ^ n =
            1 / (2 : ℝ) ^ n := by push_cast; ring
        rw [hdiff] at hvstep
        exact mul_le_mul_of_nonneg_left hvstep (abs_nonneg _)
      have hsub : Finset.Ico (2 ^ n - m) (2 ^ n) ⊆ Finset.range (2 ^ n) := by
        intro r hr; rw [Finset.mem_range]; exact (Finset.mem_Ico.mp hr).2
      calc ∑ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n), _
          ≤ ∑ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n),
              |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
                (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) := Finset.sum_le_sum hterm
        _ ≤ ∑ r ∈ Finset.range (2 ^ n),
              |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
                (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (abs_nonneg _)
              (mul_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
        _ = pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n := by
            rw [← Finset.sum_mul, dyadicCDFL1Dist_def]; ring
    exact hraw.trans (by
      calc (parisiCovBound V / 2) * ∑ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n), _
          ≤ (parisiCovBound V / 2) * (pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n) :=
            mul_le_mul_of_nonneg_left hsum_le (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
        _ = E₀ := by dsimp only [E₀]; ring)
  have hg2_bd : ∀ z, |deriv (deriv g) z| ≤ 2 := fun z ↦ by
    have hdeq2 : deriv (deriv g) z =
        deriv (deriv (parisiDyadicBackward β ζ₁ n m)) z -
          deriv (deriv (parisiDyadicBackward β ζ₂ n m)) z := by
      rw [hdeq]
      exact deriv_sub (h1_cd2.differentiable (by decide) z)
        (h2_cd2.differentiable (by decide) z)
    rw [hdeq2]
    have ha1 : |deriv (deriv (parisiDyadicBackward β ζ₁ n m)) z| ≤ 1 := by
      rw [abs_of_nonneg (hb₁.deriv2_nonneg z)]
      linarith [hb₁.deriv2_le_one_sub_sq z,
        sq_nonneg (deriv (parisiDyadicBackward β ζ₁ n m) z)]
    have ha2 : |deriv (deriv (parisiDyadicBackward β ζ₂ n m)) z| ≤ 1 := by
      rw [abs_of_nonneg (hb₂.deriv2_nonneg z)]
      linarith [hb₂.deriv2_le_one_sub_sq z,
        sq_nonneg (deriv (parisiDyadicBackward β ζ₂ n m) z)]
    exact (abs_sub _ _).trans (by linarith)
  have hsup := abs_deriv_le_of_sup_and_deriv2 hg_diff hg1_diff hE₀ zero_lt_two hg_bd hg2_bd y
  have halg : 2 * Real.sqrt (2 * E₀ * 2) = 4 * Real.sqrt E₀ := by
    rw [show 2 * E₀ * 2 = 2 ^ 2 * E₀ by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
    ring
  rw [hdeq] at hsup
  exact hsup.trans_eq halg

/-- Stability of `parisiPullbackGradSq` with respect to `dyadicCDFL1Dist`. -/
theorem abs_parisiPullbackGradSq_sub_of_cdf_le {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) (n k : ℕ) (hk : k ≤ 2 ^ n) (x : ℝ) :
    let V := pSpinCovDeriv β 1
    let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
    let εf := 4 * Real.sqrt E₀
    |parisiPullbackGradSq β ζ₁ n k x - parisiPullbackGradSq β ζ₂ n k x| ≤
      2 * εf + parisiCovBound V * stabB1 V * V * εf +
        parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n := by
  let V := pSpinCovDeriv β 1
  have hV_le : pSpinCovDeriv β 1 ≤ V := le_rfl
  have hV_nn : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
  let εf := 4 * Real.sqrt E₀
  have hεf_nn : 0 ≤ εf := by positivity
  let φ₁ : ℝ → ℝ := fun y ↦ (deriv (parisiDyadicBackward β ζ₁ n (2 ^ n - k)) y) ^ 2
  let φ₂ : ℝ → ℝ := fun y ↦ (deriv (parisiDyadicBackward β ζ₂ n (2 ^ n - k)) y) ^ 2
  have hseed₁ := hasBounds2_parisiPullbackGradSq_seed hβ hV_le ζ₁ n k hk
  have hseed₂ := hasBounds2_parisiPullbackGradSq_seed hβ hV_le ζ₂ n k hk
  have hφ_sub : ∀ y, |φ₁ y - φ₂ y| ≤ 2 * εf := fun y ↦ by
    have hb₁ := hasParisiBounds_parisiDyadicBackward hβ ζ₁ n (2 ^ n - k) (Nat.sub_le _ _)
    have hb₂ := hasParisiBounds_parisiDyadicBackward hβ ζ₂ n (2 ^ n - k) (Nat.sub_le _ _)
    have hd := abs_deriv_parisiDyadicBackward_sub_of_cdf_le hβ ζ₁ ζ₂ n (2 ^ n - k)
      (Nat.sub_le _ _) y
    dsimp only [φ₁, φ₂]
    rw [show (deriv (parisiDyadicBackward β ζ₁ n (2 ^ n - k)) y) ^ 2 -
        (deriv (parisiDyadicBackward β ζ₂ n (2 ^ n - k)) y) ^ 2 =
        (deriv (parisiDyadicBackward β ζ₁ n (2 ^ n - k)) y +
          deriv (parisiDyadicBackward β ζ₂ n (2 ^ n - k)) y) *
        (deriv (parisiDyadicBackward β ζ₁ n (2 ^ n - k)) y -
          deriv (parisiDyadicBackward β ζ₂ n (2 ^ n - k)) y) by ring, abs_mul]
    have hsum : |deriv (parisiDyadicBackward β ζ₁ n (2 ^ n - k)) y +
        deriv (parisiDyadicBackward β ζ₂ n (2 ^ n - k)) y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [hb₁.abs_deriv_le_one y, hb₂.abs_deriv_le_one y])
    exact mul_le_mul hsum hd (abs_nonneg _) zero_le_two
  have hgen : ∀ (j s : ℕ), s + j = k → ∀ y,
      |parisiTiltPullback β ζ₁ n s j φ₁ y - parisiTiltPullback β ζ₂ n s j φ₂ y| ≤
        2 * εf + parisiCovBound V * stabB1 V *
          (pSpinCovDeriv β (((s + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n)) * εf +
          parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
            ∑ r ∈ Finset.Ico s (s + j),
              |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| := by
    intro j
    induction j with
    | zero =>
      intro s hs y
      subst hs
      simpa [parisiTiltPullback_zero] using hφ_sub y
    | succ j ih =>
      intro s hs y
      have h_le : s + 1 + j = k := by omega
      let qS : ℝ := (s : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α₁ := parisiCDF ζ₁ qS
      let α₂ := parisiCDF ζ₂ qS
      let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qS
      let f₁ := parisiDyadicBackward β ζ₁ n (2 ^ n - (s + 1))
      let f₂ := parisiDyadicBackward β ζ₂ n (2 ^ n - (s + 1))
      let ψ₁ := parisiTiltPullback β ζ₁ n (s + 1) j φ₁
      let ψ₂ := parisiTiltPullback β ζ₂ n (s + 1) j φ₂
      have hqS0 : 0 ≤ qS := by positivity
      have hqLe : qS ≤ qNext := by
        dsimp only [qS, qNext]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      have hqNext1 : qNext ≤ 1 := by
        dsimp only [qNext]; rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : s + 1 ≤ 2 ^ n)
      have hv0 : 0 ≤ v := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
        ⟨hqS0, hqLe.trans hqNext1⟩ ⟨hqS0.trans hqLe, hqNext1⟩ hqLe)
      have hvV : v ≤ V := by
        have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqS0.trans hqLe, hqNext1⟩
          ⟨zero_le_one, le_rfl⟩ hqNext1
        linarith [pSpinCovDeriv_nonneg hqS0 (β := β)]
      have hM₀ : 1 ≤ 3 * Real.exp (3 * parisiCovBound V * V) - 1 := by
        have hc0 := parisiCovBound_nonneg V
        have h1 : 1 ≤ Real.exp (3 * parisiCovBound V * V) :=
          Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hc0) hV_nn)
        linarith
      have hB2_nn : 0 ≤ 2 + 2 * (3 * Real.exp (3 * parisiCovBound V * V) - 1) := by linarith
      have hpb₁ := hasBounds2_parisiTiltPullback hβ hV_le ζ₁ n (s + 1) j (by omega)
        hseed₁.1 hseed₁.2.1 hseed₁.2.2.1 zero_le_one zero_le_two hB2_nn
        hseed₁.2.2.2.1 hseed₁.2.2.2.2.1 hseed₁.2.2.2.2.2
      have hpb₂ := hasBounds2_parisiTiltPullback hβ hV_le ζ₂ n (s + 1) j (by omega)
        hseed₂.1 hseed₂.2.1 hseed₂.2.2.1 zero_le_one zero_le_two hB2_nn
        hseed₂.2.2.2.1 hseed₂.2.2.2.2.1 hseed₂.2.2.2.2.2
      have hψ₂_b1 : ∀ z, |deriv ψ₂ z| ≤ stabB1 V := hpb₂.2.2.2.2.1
      have hψ₂_lip : ∀ a b, |ψ₂ a - ψ₂ b| ≤ stabB1 V * |a - b| := fun a b ↦ by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := ψ₂) (f' := deriv ψ₂) (C := stabB1 V)
          (fun z _ ↦ (hpb₂.1 z).hasDerivAt.hasDerivWithinAt)
          (fun z _ ↦ by simpa [Real.norm_eq_abs] using hψ₂_b1 z) convex_univ
          (mem_univ b) (mem_univ a)
        simpa [Real.norm_eq_abs] using hmv
      have hf₁_lip : ∀ a b, |f₁ a - f₁ b| ≤ |a - b| :=
        parisiDyadicBackward_lipschitz_one _ _ _ _
      have hf₂_lip : ∀ a b, |f₂ a - f₂ b| ≤ |a - b| :=
        parisiDyadicBackward_lipschitz_one _ _ _ _
      have hstep1 : |tiltStep α₁ v f₁ ψ₁ y - tiltStep α₁ v f₁ ψ₂ y| ≤
          2 * εf + parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
            parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
              ∑ r ∈ Finset.Ico (s + 1) (s + 1 + j),
                |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                  parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| := by
        have hbd := ih (s + 1) h_le
        have hΔ0 : 0 ≤ pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) :=
          sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ
            ⟨by positivity, (div_le_one (by positivity)).mpr
              (by exact_mod_cast (by omega : s + 1 ≤ 2 ^ n))⟩
            ⟨by positivity, (div_le_one (by positivity)).mpr
              (by exact_mod_cast (by omega : s + 1 + j ≤ 2 ^ n))⟩
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)))
        have hBnn : 0 ≤ 2 * εf + parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
            parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
              ∑ r ∈ Finset.Ico (s + 1) (s + 1 + j),
                |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                  parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| := by
          have h1 := stabB1_nonneg V
          have h2 := parisiCovBound_nonneg V
          have h3 := pSpinCovSecondDeriv_nonneg (β := β) zero_le_one
          have h4 : 0 ≤ ∑ r ∈ Finset.Ico (s + 1) (s + 1 + j),
              |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| :=
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          positivity
        exact abs_tiltStep_sub_le hf₁_lip hpb₁.1.continuous hpb₂.1.continuous
          hpb₁.2.2.2.1 hpb₂.2.2.2.1 hBnn hbd y
      have hstep2 : |tiltStep α₁ v f₁ ψ₂ y - tiltStep α₁ v f₂ ψ₂ y| ≤
          parisiCovBound V * stabB1 V * v * εf := by
        have hf_diff : ∀ a b,
            |(f₂ a - f₁ a) - (f₂ b - f₁ b)| ≤ εf * |a - b| := fun a b ↦ by
          have hb₁ := hasParisiBounds_parisiDyadicBackward hβ ζ₁ n (2 ^ n - (s + 1))
            (Nat.sub_le _ _)
          have hb₂ := hasParisiBounds_parisiDyadicBackward hβ ζ₂ n (2 ^ n - (s + 1))
            (Nat.sub_le _ _)
          let δf : ℝ → ℝ := fun z ↦ f₂ z - f₁ z
          have hδf_diff : Differentiable ℝ δf :=
            (hb₂.contDiff.differentiable (by decide)).sub
              (hb₁.contDiff.differentiable (by decide))
          have hδf_bd : ∀ z, |deriv δf z| ≤ εf := fun z ↦ by
            have hdeq : deriv δf z = deriv f₂ z - deriv f₁ z :=
              deriv_sub (hb₂.contDiff.differentiable (by decide) z)
                (hb₁.contDiff.differentiable (by decide) z)
            rw [hdeq, abs_sub_comm]
            exact abs_deriv_parisiDyadicBackward_sub_of_cdf_le hβ ζ₁ ζ₂ n (2 ^ n - (s + 1))
              (Nat.sub_le _ _) z
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := δf) (f' := deriv δf) (C := εf)
            (fun z _ ↦ (hδf_diff z).hasDerivAt.hasDerivWithinAt)
            (fun z _ ↦ by simpa [Real.norm_eq_abs] using hδf_bd z) convex_univ
            (mem_univ b) (mem_univ a)
          simpa [Real.norm_eq_abs, δf] using hmv
        have hft := abs_tiltStep_f_sub_le (parisiCDF_nonnegGen ζ₁ qS) (parisiCDF_le_oneGen ζ₁ qS)
          hv0 hvV (stabB1_nonneg V) zero_le_one hεf_nn hf₁_lip hf₂_lip hψ₂_lip
          hpb₂.2.2.2.1 hf_diff y
        exact hft.trans_eq (by ring)
      have hstep3 : |tiltStep α₁ v f₂ ψ₂ y - tiltStep α₂ v f₂ ψ₂ y| ≤
          parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
            |α₁ - α₂| := by
        have ha := abs_tiltStep_alpha_sub_le (parisiCDF_nonnegGen ζ₁ qS) (parisiCDF_le_oneGen ζ₁ qS)
          (parisiCDF_nonnegGen ζ₂ qS) (parisiCDF_le_oneGen ζ₂ qS) hv0 hvV (stabB1_nonneg V)
          zero_le_one hf₂_lip hψ₂_lip hpb₂.2.2.2.1 y
        have hv_step : v ≤ pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) := by
          have hs := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hqS0 hqLe hqNext1
          have hdiff : qNext - qS = 1 / (2 : ℝ) ^ n := by dsimp only [qNext, qS]; push_cast; ring
          exact hs.trans_eq (by rw [hdiff])
        have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
        have hB10 : 0 ≤ stabB1 V := stabB1_nonneg V
        refine ha.trans ?_
        calc parisiCovBound V * stabB1 V * |α₁ - α₂| * v
            ≤ parisiCovBound V * stabB1 V * |α₁ - α₂| *
                (pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n)) := by gcongr
          _ = parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
                |α₁ - α₂| := by ring
      rw [parisiTiltPullback_succ_left, parisiTiltPullback_succ_left]
      change |tiltStep α₁ v f₁ ψ₁ y - tiltStep α₂ v f₂ ψ₂ y| ≤ _
      have htri1 := abs_sub_le (tiltStep α₁ v f₁ ψ₁ y) (tiltStep α₁ v f₁ ψ₂ y)
        (tiltStep α₂ v f₂ ψ₂ y)
      have htri2 := abs_sub_le (tiltStep α₁ v f₁ ψ₂ y) (tiltStep α₁ v f₂ ψ₂ y)
        (tiltStep α₂ v f₂ ψ₂ y)
      have hs1_eq : (s + 1 + j : ℕ) = s + (j + 1) := by omega
      have hIco : Finset.Ico s (s + (j + 1)) = insert s (Finset.Ico (s + 1) (s + 1 + j)) := by
        rw [← hs1_eq, ← Finset.insert_Ico_succ_left_eq_Ico (by omega : s < s + 1 + j),
          Order.succ_eq_add_one]
      have hnot : s ∉ Finset.Ico (s + 1) (s + 1 + j) := by simp [Finset.mem_Ico]
      have h_alg1 : (pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) + v =
          pSpinCovDeriv β (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n) := by
        rw [hs1_eq]; dsimp only [v, qNext, qS]; ring
      have h_sum_split : ∑ r ∈ Finset.Ico s (s + (j + 1)),
            |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| =
          |α₁ - α₂| + ∑ r ∈ Finset.Ico (s + 1) (s + 1 + j),
            |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
              parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| := by
        rw [hIco, Finset.sum_insert hnot]
      linarith [htri1, htri2, hstep1, hstep2, hstep3,
        show parisiCovBound V * stabB1 V *
            (pSpinCovDeriv β (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n)) * εf =
            parisiCovBound V * stabB1 V *
              (pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) * εf +
              parisiCovBound V * stabB1 V * v * εf by rw [← h_alg1]; ring,
        show parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
            ∑ r ∈ Finset.Ico s (s + (j + 1)),
              |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| =
            parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
              ∑ r ∈ Finset.Ico (s + 1) (s + 1 + j),
                |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
                  parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| +
              parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
                |α₁ - α₂| by rw [h_sum_split]; ring]
  have h0 := hgen k 0 (Nat.zero_add k) x
  simp only [Nat.zero_add, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero,
    Nat.Ico_zero_eq_range] at h0
  rw [parisiPullbackGradSq_def, parisiPullbackGradSq_def]
  have hqk0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have hqk1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hV_le : pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n) ≤ V :=
    monotoneOn_pSpinCovDeriv hβ ⟨hqk0, hqk1⟩ ⟨zero_le_one, le_rfl⟩ hqk1
  have hsub : Finset.range k ⊆ Finset.range (2 ^ n) := Finset.range_mono hk
  have hsum_cdf : (1 / (2 : ℝ) ^ n) * ∑ r ∈ Finset.range k,
        |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| ≤
      dyadicCDFL1Dist ζ₁ ζ₂ n := by
    rw [dyadicCDFL1Dist_def]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _) (by positivity)
  have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
  have hB10 : 0 ≤ stabB1 V := stabB1_nonneg V
  have hsd0 : 0 ≤ pSpinCovSecondDeriv β 1 := pSpinCovSecondDeriv_nonneg zero_le_one
  have ht1 : parisiCovBound V * stabB1 V * pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n) * εf ≤
      parisiCovBound V * stabB1 V * V * εf := by gcongr
  have ht2 : parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) *
        ∑ r ∈ Finset.range k,
          |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) -
            parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| ≤
      parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1 * dyadicCDFL1Dist ζ₁ ζ₂ n := by
    rw [mul_assoc (parisiCovBound V * stabB1 V * pSpinCovSecondDeriv β 1)]
    exact mul_le_mul_of_nonneg_left hsum_cdf (by positivity)
  dsimp only [φ₁, φ₂] at h0
  linarith

/-- Stability of `parisiDyadicDt` with respect to `dyadicCDFL1Dist` via discrete
integration by parts on `parisiDyadicDt_abel_sum`. -/
theorem abs_parisiDyadicDt_sub_of_cdf_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ₁ ζ₂ : ParisiMeasure) (t : ℝ) (n : ℕ) (x : ℝ) :
    let βt := Function.update β p (Real.sqrt t)
    let V := pSpinCovDeriv βt 1
    let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv βt 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
    let εf := 4 * Real.sqrt E₀
    let E_g := 2 * εf + parisiCovBound V * stabB1 V * V * εf +
      parisiCovBound V * stabB1 V * pSpinCovSecondDeriv βt 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
    |parisiDyadicDt β p ζ₁ t n (2 ^ n) x - parisiDyadicDt β p ζ₂ t n (2 ^ n) x| ≤
      (1 / 2 : ℝ) * (p : ℝ) *
        (E_g + ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
          dyadicCDFL1Dist ζ₁ ζ₂ n) := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  let V := pSpinCovDeriv βt 1
  let E₀ := (parisiCovBound V / 2) * pSpinCovSecondDeriv βt 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
  let εf := 4 * Real.sqrt E₀
  let E_g := 2 * εf + parisiCovBound V * stabB1 V * V * εf +
    parisiCovBound V * stabB1 V * pSpinCovSecondDeriv βt 1 * dyadicCDFL1Dist ζ₁ ζ₂ n
  have hEg0 : 0 ≤ E_g := by
    have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
    have h1 := stabB1_nonneg V
    have hcb := parisiCovBound_nonneg V
    have hsd := pSpinCovSecondDeriv_nonneg (β := βt) zero_le_one
    have hL1 := dyadicCDFL1Dist_nonneg ζ₁ ζ₂ n
    dsimp only [E_g, εf]; positivity
  rw [parisiDyadicDt_abel_sum hβ hp ζ₁ t n x, parisiDyadicDt_abel_sum hβ hp ζ₂ t n x]
  simp_rw [← parisiPullbackGradSq_def]
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)
  let G₁ : ℕ → ℝ := fun k ↦ parisiPullbackGradSq βt ζ₁ n k x
  let G₂ : ℕ → ℝ := fun k ↦ parisiPullbackGradSq βt ζ₂ n k x
  let F₁ : ℕ → ℝ := fun k ↦ parisiCDF ζ₁ ((k : ℝ) / (2 : ℝ) ^ n)
  let F₂ : ℕ → ℝ := fun k ↦ parisiCDF ζ₂ ((k : ℝ) / (2 : ℝ) ^ n)
  let S₁ : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n), (F₁ (k + 1) - F₁ k) * a (k + 1) * G₁ (k + 1)
  let Smix : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n), (F₁ (k + 1) - F₁ k) * a (k + 1) * G₂ (k + 1)
  let S₂ : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n), (F₂ (k + 1) - F₂ k) * a (k + 1) * G₂ (k + 1)
  have hdiff_eq : (1 / 2 : ℝ) * (p : ℝ) * (1 - S₁) - (1 / 2 : ℝ) * (p : ℝ) * (1 - S₂) =
      (1 / 2 : ℝ) * (p : ℝ) * (S₂ - S₁) := by ring
  change |(1 / 2 : ℝ) * (p : ℝ) * (1 - S₁) - (1 / 2 : ℝ) * (p : ℝ) * (1 - S₂)| ≤ _
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (p : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hG_part : |Smix - S₁| ≤ E_g := by
    have hsub : Smix - S₁ = ∑ k ∈ Finset.range (2 ^ n),
        (F₁ (k + 1) - F₁ k) * a (k + 1) * (G₂ (k + 1) - G₁ (k + 1)) := by
      dsimp only [Smix, S₁]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub]
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        |(F₁ (k + 1) - F₁ k) * a (k + 1) * (G₂ (k + 1) - G₁ (k + 1))| ≤
          (F₁ (k + 1) - F₁ k) * E_g := fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk
      have hΔ0 : 0 ≤ F₁ (k + 1) - F₁ k := sub_nonneg.mpr (parisiCDF_monoGen ζ₁
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)))
      have ha0 : 0 ≤ a (k + 1) := by dsimp only [a]; positivity
      have ha1 : a (k + 1) ≤ 1 := by
        dsimp only [a]; refine pow_le_one₀ (by positivity) ?_
        rw [div_le_one (by positivity)]; exact_mod_cast hk'
      have hg := abs_parisiPullbackGradSq_sub_of_cdf_le hadm ζ₁ ζ₂ n (k + 1) hk' x
      rw [abs_sub_comm] at hg
      rw [abs_mul, abs_mul, abs_of_nonneg hΔ0, abs_of_nonneg ha0]
      calc (F₁ (k + 1) - F₁ k) * a (k + 1) * |G₂ (k + 1) - G₁ (k + 1)|
          ≤ (F₁ (k + 1) - F₁ k) * 1 * E_g := by gcongr
        _ = (F₁ (k + 1) - F₁ k) * E_g := by ring
    calc |∑ k ∈ Finset.range (2 ^ n),
            (F₁ (k + 1) - F₁ k) * a (k + 1) * (G₂ (k + 1) - G₁ (k + 1))|
        ≤ ∑ k ∈ Finset.range (2 ^ n),
            |(F₁ (k + 1) - F₁ k) * a (k + 1) * (G₂ (k + 1) - G₁ (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ n), (F₁ (k + 1) - F₁ k) * E_g := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.range (2 ^ n), (F₁ (k + 1) - F₁ k)) * E_g :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - F₁ 0) * E_g := by
          rw [Finset.sum_range_sub F₁ (2 ^ n)]
          dsimp only [F₁]
          simp only [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 : ℝ) ^ n ≠ 0),
            parisiCDF_one]
      _ ≤ 1 * E_g := by
          refine mul_le_mul_of_nonneg_right ?_ hEg0
          dsimp only [F₁]; rw [Nat.cast_zero, zero_div]
          linarith [parisiCDF_nonnegGen ζ₁ 0]
      _ = E_g := one_mul E_g
  have hF_part : |S₂ - Smix| ≤
      ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
        dyadicCDFL1Dist ζ₁ ζ₂ n := by
    let φ : ℕ → ℝ := fun k ↦ a (k + 1) * G₂ (k + 1)
    let B : ℕ → ℝ := fun k ↦ if k = 0 then 0 else φ (k - 1)
    let D : ℕ → ℝ := fun k ↦ F₂ k - F₁ k
    have hD_end : D (2 ^ n) = 0 := by
      dsimp only [D, F₂, F₁]
      simp [Nat.cast_pow, Nat.cast_ofNat, parisiCDF_one]
    have h_ibp (k : ℕ) : (D (k + 1) - D k) * φ k =
        (D (k + 1) * B (k + 1) - D k * B k) - D k * (φ k - B k) := by
      have hB1 : B (k + 1) = φ k := by simp [B]
      rw [hB1]; ring
    have hsub : S₂ - Smix = ∑ k ∈ Finset.range (2 ^ n), (D (k + 1) - D k) * φ k := by
      dsimp only [S₂, Smix, D, φ]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_ibp : (∑ k ∈ Finset.range (2 ^ n), (D (k + 1) - D k) * φ k) =
        - ∑ k ∈ Finset.range (2 ^ n), D k * (φ k - B k) := by
      simp_rw [h_ibp]
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ D k * B k) (2 ^ n), hD_end,
        show B 0 = 0 from rfl, zero_mul, mul_zero, sub_self, zero_sub]
    rw [hsub, hsum_ibp, abs_neg]
    have hφB_bd : ∀ k ∈ Finset.range (2 ^ n),
        |φ k - B k| ≤ ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
          (1 / (2 : ℝ) ^ n) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rcases k with _ | k
      · have hB0 : B 0 = 0 := rfl
        have hG0 : 0 ≤ G₂ 1 := parisiPullbackGradSq_nonneg βt ζ₂ n 1 x
        have hG1 : G₂ 1 ≤ 1 := parisiPullbackGradSq_le_one hadm ζ₂ n 1 x
        have ha0 : 0 ≤ a 1 := by dsimp only [a]; positivity
        have ha1 : a 1 ≤ 1 / (2 : ℝ) ^ n := by
          dsimp only [a]
          have h1 : (1 : ℝ) / (2 : ℝ) ^ n ≤ 1 :=
            (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.one_le_two_pow)
          simpa using pow_le_pow_of_le_one (by positivity) h1 (by omega : 1 ≤ p - 1)
        have hφ0 : 0 ≤ φ 0 := mul_nonneg ha0 hG0
        have hφ1 : φ 0 ≤ 1 / (2 : ℝ) ^ n := by
          calc φ 0 = a 1 * G₂ 1 := rfl
            _ ≤ (1 / (2 : ℝ) ^ n) * 1 := mul_le_mul ha1 hG1 hG0 (by positivity)
            _ = 1 / (2 : ℝ) ^ n := mul_one _
        rw [hB0, sub_zero, abs_of_nonneg hφ0]
        refine hφ1.trans ?_
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
        have hcb0 : 0 ≤ parisiCovBound V * pSpinCovSecondDeriv βt 1 :=
          mul_nonneg (parisiCovBound_nonneg V) (pSpinCovSecondDeriv_nonneg zero_le_one)
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      · have hBk : B (k + 1) = φ k := by simp [B]
        rw [hBk]
        have hsplit : φ (k + 1) - φ k =
            (a (k + 2) - a (k + 1)) * G₂ (k + 2) +
              a (k + 1) * (G₂ (k + 2) - G₂ (k + 1)) := by
          dsimp only [φ]; ring
        have ha_mono : 0 ≤ a (k + 2) - a (k + 1) := by
          dsimp only [a]
          exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)) _)
        have ha_step : a (k + 2) - a (k + 1) ≤ (p : ℝ) * (1 / (2 : ℝ) ^ n) := by
          dsimp only [a]
          let q₁ : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
          let q₂ : ℝ := ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n
          have hq₁0 : 0 ≤ q₁ := by positivity
          have hq₁₂ : q₁ ≤ q₂ := by
            dsimp only [q₁, q₂]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
          have hq₂1 : q₂ ≤ 1 := by
            dsimp only [q₂]; rw [div_le_one (by positivity)]
            exact_mod_cast (by omega : k + 2 ≤ 2 ^ n)
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun y : ℝ ↦ y ^ (p - 1))
            (f' := fun y : ℝ ↦ ((p - 1 : ℕ) : ℝ) * y ^ (p - 2))
            (C := (p : ℝ))
            (fun y _ ↦ by
              simpa [show p - 1 - 1 = p - 2 from by omega] using
                (hasDerivAt_pow (p - 1) y).hasDerivWithinAt)
            (fun y hy ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg (pow_nonneg hy.1 _)]
              have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
              have hpow : y ^ (p - 2) ≤ 1 := pow_le_one₀ hy.1 hy.2
              calc ((p - 1 : ℕ) : ℝ) * y ^ (p - 2) ≤ (p : ℝ) * 1 :=
                    mul_le_mul hp1 hpow (pow_nonneg hy.1 _) (Nat.cast_nonneg p)
                _ = (p : ℝ) := mul_one _)
            (convex_Icc (0 : ℝ) 1)
            ⟨hq₁0, hq₁₂.trans hq₂1⟩ ⟨hq₁0.trans hq₁₂, hq₂1⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hq₁0 hq₁₂ _)),
            abs_of_nonneg (sub_nonneg.mpr hq₁₂)] at hmvt
          have hdiff : q₂ - q₁ = 1 / (2 : ℝ) ^ n := by
            dsimp only [q₁, q₂]; push_cast; ring
          exact hmvt.trans_eq (by rw [hdiff])
        have hG_step := parisiPullbackGradSq_step_bounds hadm ζ₂ n (k + 1) hk' x
        have hG_nn : 0 ≤ G₂ (k + 2) - G₂ (k + 1) := hG_step.1
        have hG_ub : G₂ (k + 2) - G₂ (k + 1) ≤
            parisiCovBound V * pSpinCovSecondDeriv βt 1 * (1 / (2 : ℝ) ^ n) := by
          refine hG_step.2.trans ?_
          have hq0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by positivity
          have hqle : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤
              ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
          have hq1 : ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k + 2 ≤ 2 ^ n)
          have hs := pSpinCovDeriv_sub_le_secondDeriv_mul hadm hq0 hqle hq1
          have hdiff : ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ n -
              ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by push_cast; ring
          rw [hdiff] at hs
          calc parisiCovBound V * (pSpinCovDeriv βt (((k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                  pSpinCovDeriv βt (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
              ≤ parisiCovBound V * (pSpinCovSecondDeriv βt 1 * (1 / (2 : ℝ) ^ n)) :=
                mul_le_mul_of_nonneg_left hs (parisiCovBound_nonneg V)
            _ = parisiCovBound V * pSpinCovSecondDeriv βt 1 * (1 / (2 : ℝ) ^ n) := by ring
        have hG₂_nn : 0 ≤ G₂ (k + 2) := parisiPullbackGradSq_nonneg βt ζ₂ n (k + 2) x
        have hG₂_1 : G₂ (k + 2) ≤ 1 := parisiPullbackGradSq_le_one hadm ζ₂ n (k + 2) x
        have ha_nn : 0 ≤ a (k + 1) := by dsimp only [a]; positivity
        have ha_1 : a (k + 1) ≤ 1 := by
          dsimp only [a]; refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]; exact_mod_cast hk'.le
        have hdiff_nn : 0 ≤ φ (k + 1) - φ k := by
          rw [hsplit]
          exact add_nonneg (mul_nonneg ha_mono hG₂_nn) (mul_nonneg ha_nn hG_nn)
        rw [abs_of_nonneg hdiff_nn, hsplit]
        calc (a (k + 2) - a (k + 1)) * G₂ (k + 2) + a (k + 1) * (G₂ (k + 2) - G₂ (k + 1))
            ≤ (p : ℝ) * (1 / (2 : ℝ) ^ n) * 1 +
                1 * (parisiCovBound V * pSpinCovSecondDeriv βt 1 * (1 / (2 : ℝ) ^ n)) :=
              add_le_add (mul_le_mul ha_step hG₂_1 hG₂_nn (by positivity))
                (mul_le_mul ha_1 hG_ub hG_nn zero_le_one)
          _ = ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
                (1 / (2 : ℝ) ^ n) := by ring
    calc |∑ k ∈ Finset.range (2 ^ n), D k * (φ k - B k)|
        ≤ ∑ k ∈ Finset.range (2 ^ n), |D k * (φ k - B k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (2 ^ n),
            |D k| * (((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
              (1 / (2 : ℝ) ^ n)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφB_bd k hk) (abs_nonneg _)
      _ = ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
            ((1 / (2 : ℝ) ^ n) * ∑ k ∈ Finset.range (2 ^ n), |D k|) := by
          rw [← Finset.sum_mul]; ring
      _ = ((p : ℝ) + parisiCovBound V * pSpinCovSecondDeriv βt 1) *
            dyadicCDFL1Dist ζ₁ ζ₂ n := by
          rw [dyadicCDFL1Dist_def]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [D, F₁, F₂]; rw [abs_sub_comm]
  exact (abs_sub_le S₂ Smix S₁).trans (by rw [add_comm]; exact add_le_add hG_part hF_part)

/-- Joint weak-* and weight stability of `parisiDyadicDt` at any `(ζ, t₀)` for all large `n`:
for every `ε > 0`, there exist a weak-* neighborhood `S ∈ 𝓝 ζ`, `δ > 0`, and `n₀ : ℕ`
such that `|parisiDyadicDt β p ζ' t n (2 ^ n) x - parisiDyadicDt β p ζ t₀ n (2 ^ n) x| < ε`
uniformly for `ζ' ∈ S`, `t ≥ 0` with `|t - t₀| < δ`, `n ≥ n₀`, and all `x : ℝ`. -/
theorem parisiDyadicDt_weak_stability {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ 𝓝 ζ, ∃ δ > 0, ∃ n₀ : ℕ,
      ∀ ζ' ∈ S, ∀ t ≥ 0, |t - t₀| < δ → ∀ n ≥ n₀, ∀ x : ℝ,
        |parisiDyadicDt β p ζ' t n (2 ^ n) x - parisiDyadicDt β p ζ t₀ n (2 ^ n) x| < ε := by
  let T : ℝ := t₀ + 1
  have hT_pos : 0 < T := by dsimp only [T]; linarith
  have ht₀T : t₀ ≤ T := by dsimp only [T]; linarith
  let V := pSpinCovDeriv β 1 + (p : ℝ) * T
  have hV0 : 0 ≤ V :=
    add_nonneg (pSpinCovDeriv_nonneg zero_le_one) (mul_nonneg (Nat.cast_nonneg p) hT_pos.le)
  let C_t1 : ℝ := (1 / 2 : ℝ) * (p : ℝ) * (2 + parisiCovBound V * stabB1 V * V) *
    (4 * Real.sqrt ((1 / 2 : ℝ) * (p : ℝ)))
  let C_t2 : ℝ :=
    (1 / 2 : ℝ) * (p : ℝ) * (((1 / 2 : ℝ) * stabB2 V + stabB1 V + 1) * (p : ℝ))
  have hCt1 : 0 ≤ C_t1 := by
    have h1 := stabB1_nonneg V
    have h2 := parisiCovBound_nonneg V
    dsimp only [C_t1]; positivity
  have hCt2 : 0 ≤ C_t2 := by
    have h1 := stabB1_nonneg V
    have h2 := stabB2_nonneg hV0
    dsimp only [C_t2]; positivity
  let δ := min 1 (min ((ε / (4 * (C_t1 + 1))) ^ 2) (ε / (4 * (C_t2 + 1))))
  let βt₀ := Function.update β p (Real.sqrt t₀)
  have hadm₀ := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t₀)
  let V₀ := pSpinCovDeriv βt₀ 1
  have hV₀0 : 0 ≤ V₀ := pSpinCovDeriv_nonneg zero_le_one
  let C_z1 : ℝ := (1 / 2 : ℝ) * (p : ℝ) * (2 + parisiCovBound V₀ * stabB1 V₀ * V₀) *
    (4 * Real.sqrt ((parisiCovBound V₀ / 2) * pSpinCovSecondDeriv βt₀ 1))
  let C_z2 : ℝ := (1 / 2 : ℝ) * (p : ℝ) *
    (parisiCovBound V₀ * stabB1 V₀ * pSpinCovSecondDeriv βt₀ 1 +
      ((p : ℝ) + parisiCovBound V₀ * pSpinCovSecondDeriv βt₀ 1))
  have hCz1 : 0 ≤ C_z1 := by
    have h1 := stabB1_nonneg V₀
    have h2 := parisiCovBound_nonneg V₀
    have h3 := pSpinCovSecondDeriv_nonneg (β := βt₀) zero_le_one
    dsimp only [C_z1]; positivity
  have hCz2 : 0 ≤ C_z2 := by
    have h1 := stabB1_nonneg V₀
    have h2 := parisiCovBound_nonneg V₀
    have h3 := pSpinCovSecondDeriv_nonneg (β := βt₀) zero_le_one
    dsimp only [C_z2]; positivity
  let η_cdf : ℝ := min ((ε / (4 * (C_z1 + 1))) ^ 2) (ε / (4 * (C_z2 + 1)))
  obtain ⟨S, hS, n₀, hn₀⟩ :=
    exists_nhds_forall_dyadicCDFL1Dist_lt ζ (by positivity : 0 < η_cdf)
  refine ⟨S, hS, δ, by positivity, n₀, fun ζ' hζ' t ht0 htdiff n hn x ↦ ?_⟩
  have htri := abs_sub_le (parisiDyadicDt β p ζ' t n (2 ^ n) x)
    (parisiDyadicDt β p ζ' t₀ n (2 ^ n) x) (parisiDyadicDt β p ζ t₀ n (2 ^ n) x)
  have ht1 : t ≤ T := by
    dsimp only [T]; linarith [(abs_lt.mp (htdiff.trans_le (min_le_left _ _))).2]
  have hfrac (C : ℝ) (hC : 0 ≤ C) {u : ℝ} (hu : u < ε / (4 * (C + 1))) : C * u < ε / 4 := by
    calc C * u ≤ C * (ε / (4 * (C + 1))) := mul_le_mul_of_nonneg_left hu.le hC
      _ < (C + 1) * (ε / (4 * (C + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  have hsqrt_lt (C : ℝ) (hC : 0 ≤ C) {u : ℝ} (hu0 : 0 ≤ u)
      (hu : u < (ε / (4 * (C + 1))) ^ 2) : Real.sqrt u < ε / (4 * (C + 1)) :=
    (Real.sqrt_lt_sqrt hu0 hu).trans_eq (Real.sqrt_sq (by positivity))
  have h_t_bd : |parisiDyadicDt β p ζ' t n (2 ^ n) x - parisiDyadicDt β p ζ' t₀ n (2 ^ n) x| <
      ε / 2 := by
    have hraw := abs_parisiDyadicDt_update_sub_le hβ hp ζ' ht0 ht1 ht₀ ht₀T n x
    have hsqrt_le : Real.sqrt ((1 / 2 : ℝ) * (p : ℝ) * |t - t₀|) =
        Real.sqrt ((1 / 2 : ℝ) * (p : ℝ)) * Real.sqrt |t - t₀| :=
      Real.sqrt_mul (by positivity) _
    have hb1 := hfrac C_t1 hCt1 (hsqrt_lt C_t1 hCt1 (abs_nonneg _)
      (htdiff.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    have hb2 := hfrac C_t2 hCt2 (htdiff.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hrhs : (1 / 2 : ℝ) * (p : ℝ) *
        (2 * (4 * (Real.sqrt ((1 / 2 : ℝ) * (p : ℝ)) * Real.sqrt |t - t₀|)) +
          parisiCovBound V * stabB1 V * V *
            (4 * (Real.sqrt ((1 / 2 : ℝ) * (p : ℝ)) * Real.sqrt |t - t₀|)) +
          ((1 / 2 : ℝ) * stabB2 V + stabB1 V + 1) * (p : ℝ) * |t - t₀|) =
        C_t1 * Real.sqrt |t - t₀| + C_t2 * |t - t₀| := by
      dsimp only [C_t1, C_t2]; ring
    dsimp only at hraw; rw [hsqrt_le] at hraw; change _ ≤ _ at hraw
    linarith [hraw, hrhs, hb1, hb2]
  have h_z_bd : |parisiDyadicDt β p ζ' t₀ n (2 ^ n) x -
      parisiDyadicDt β p ζ t₀ n (2 ^ n) x| < ε / 2 := by
    have hraw := abs_parisiDyadicDt_sub_of_cdf_le hβ hp ζ' ζ t₀ n x
    have hL1_lt : dyadicCDFL1Dist ζ' ζ n < η_cdf := hn₀ ζ' hζ' n hn
    have hL1_nn : 0 ≤ dyadicCDFL1Dist ζ' ζ n := dyadicCDFL1Dist_nonneg ζ' ζ n
    have hsqrt_le : Real.sqrt ((parisiCovBound V₀ / 2) * pSpinCovSecondDeriv βt₀ 1 *
          dyadicCDFL1Dist ζ' ζ n) =
        Real.sqrt ((parisiCovBound V₀ / 2) * pSpinCovSecondDeriv βt₀ 1) *
          Real.sqrt (dyadicCDFL1Dist ζ' ζ n) := by
      have h1 := parisiCovBound_nonneg V₀
      have h2 := pSpinCovSecondDeriv_nonneg (β := βt₀) zero_le_one
      exact Real.sqrt_mul (by positivity) _
    have hb1 :=
      hfrac C_z1 hCz1 (hsqrt_lt C_z1 hCz1 hL1_nn (hL1_lt.trans_le (min_le_left _ _)))
    have hb2 := hfrac C_z2 hCz2 (hL1_lt.trans_le (min_le_right _ _))
    have hrhs : (1 / 2 : ℝ) * (p : ℝ) *
        (2 * (4 * (Real.sqrt ((parisiCovBound V₀ / 2) * pSpinCovSecondDeriv βt₀ 1) *
            Real.sqrt (dyadicCDFL1Dist ζ' ζ n))) +
          parisiCovBound V₀ * stabB1 V₀ * V₀ *
            (4 * (Real.sqrt ((parisiCovBound V₀ / 2) * pSpinCovSecondDeriv βt₀ 1) *
              Real.sqrt (dyadicCDFL1Dist ζ' ζ n))) +
          parisiCovBound V₀ * stabB1 V₀ * pSpinCovSecondDeriv βt₀ 1 *
            dyadicCDFL1Dist ζ' ζ n +
          ((p : ℝ) + parisiCovBound V₀ * pSpinCovSecondDeriv βt₀ 1) *
            dyadicCDFL1Dist ζ' ζ n) =
        C_z1 * Real.sqrt (dyadicCDFL1Dist ζ' ζ n) + C_z2 * dyadicCDFL1Dist ζ' ζ n := by
      dsimp only [C_z1, C_z2]; ring
    dsimp only at hraw; rw [hsqrt_le] at hraw; change _ ≤ _ at hraw
    linarith [hraw, hrhs, hb1, hb2]
  linarith [htri, h_t_bd, h_z_bd]

end ParisiCDFStab

end ProbabilityTheory
