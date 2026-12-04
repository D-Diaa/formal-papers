module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiPullback

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Pullback Squared-Gradient Monotonicity, Tail Positivity, and Alpha-Variation

Establishes the analytic building blocks on the dyadic Parisi mesh needed for the Euler–Lagrange
and envelope theorems:
1. `parisiPullbackGradSq`: the pullback `T_0 ... T_{k-1} ((g_k')^2) h`, its `[0, 1]` bounds,
   monotonicity in `k`, uniform `O(v_k)` Lipschitz increment, and uniform strict upper bound
   `parisiPullbackGradSq β ζ n (2 ^ n) h ≤ 1 - c₀ < 1`.
2. `parisiStepOp_alpha_approx`: second-order `α`-variation expansion of `parisiStepOp α v f x`
   with `O(|α₁ - α₂| * v * √v)` remainder.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiPullbackGradSq

/-- Iterated tilted pullback of `(deriv (parisiDyadicBackward β ζ n (2 ^ n - k))) ^ 2` at
`x`. -/
noncomputable def parisiPullbackGradSq (β : ℕ → ℝ) (ζ : ParisiMeasure) (n k : ℕ)
    (x : ℝ) : ℝ :=
  parisiTiltPullback β ζ n 0 k
    (fun y ↦ (deriv (parisiDyadicBackward β ζ n (2 ^ n - k)) y) ^ 2) x

lemma parisiPullbackGradSq_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (n k : ℕ) (x : ℝ) :
    parisiPullbackGradSq β ζ n k x =
      parisiTiltPullback β ζ n 0 k
        (fun y ↦ (deriv (parisiDyadicBackward β ζ n (2 ^ n - k)) y) ^ 2) x := rfl

lemma parisiPullbackGradSq_nonneg (β : ℕ → ℝ) (ζ : ParisiMeasure) (n k : ℕ) (x : ℝ) :
    0 ≤ parisiPullbackGradSq β ζ n k x :=
  parisiTiltPullback_nonneg β ζ n 0 k (fun _ ↦ sq_nonneg _) x

lemma parisiPullbackGradSq_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n k : ℕ) (x : ℝ) :
    parisiPullbackGradSq β ζ n k x ≤ 1 := by
  have hb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - k) (Nat.sub_le _ _)
  have hc : Continuous (fun y ↦ (deriv (parisiDyadicBackward β ζ n (2 ^ n - k)) y) ^ 2) :=
    (((contDiff_succ_iff_deriv (n := 2)).mp hb.contDiff).2.2.continuous).pow 2
  have hbd : ∀ y, |(deriv (parisiDyadicBackward β ζ n (2 ^ n - k)) y) ^ 2| ≤ 1 := fun y ↦ by
    rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hb.abs_deriv_le_one y
  exact (le_abs_self _).trans (abs_parisiTiltPullback_le β ζ n 0 k hc zero_le_one hbd x)

lemma parisiPullbackGradSq_step_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n k : ℕ) (hk : k < 2 ^ n) (x : ℝ) :
    0 ≤ parisiPullbackGradSq β ζ n (k + 1) x - parisiPullbackGradSq β ζ n k x ∧
      parisiPullbackGradSq β ζ n (k + 1) x - parisiPullbackGradSq β ζ n k x ≤
        parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) := by
  let qK : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  let qNext : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  let α := parisiCDF ζ qK
  let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qK
  let V := pSpinCovDeriv β 1
  let m := 2 ^ n - (k + 1)
  have hm_lt : m < 2 ^ n := by omega
  have hm1_eq : m + 1 = 2 ^ n - k := by omega
  have hr_eq : 2 ^ n - 1 - m = k := by omega
  let f := parisiDyadicBackward β ζ n m
  let g := parisiDyadicBackward β ζ n (2 ^ n - k)
  have hg_eq : g = parisiStepOp α v f := by
    dsimp only [g]
    rw [← hm1_eq, parisiDyadicBackward_succ_lt β ζ n m hm_lt, hr_eq]
  have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m hm_lt.le
  have hgb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - k) (Nat.sub_le _ _)
  have hqK0 : 0 ≤ qK := by positivity
  have hqLe : qK ≤ qNext := by
    dsimp only [qK, qNext]; gcongr; exact_mod_cast Nat.le_succ k
  have hqNext1 : qNext ≤ 1 := by
    dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast hk
  have hv0 : 0 ≤ v := sub_nonneg.mpr
    (monotoneOn_pSpinCovDeriv hβ ⟨hqK0, hqLe.trans hqNext1⟩
      ⟨hqK0.trans hqLe, hqNext1⟩ hqLe)
  have hvV : v ≤ V := by
    have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqK0.trans hqLe, hqNext1⟩
      ⟨zero_le_one, le_rfl⟩ hqNext1
    linarith [pSpinCovDeriv_nonneg hqK0 (β := β)]
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
  have hg1_cont : Continuous (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hgb.contDiff).2.2.continuous
  have h_pt : ∀ y,
      0 ≤ tiltStep α v f (fun z ↦ (deriv f z) ^ 2) y - (deriv g y) ^ 2 ∧
        tiltStep α v f (fun z ↦ (deriv f z) ^ 2) y - (deriv g y) ^ 2 ≤
          parisiCovBound V * v := by
    intro y
    let D1 : ℝ → ℝ := fun z ↦ deriv f (y + z * Real.sqrt v)
    have hD1_m : AEStronglyMeasurable D1 (gaussianReal 0 1) :=
      (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hg1_eq : deriv g y = parisiTiltExpect α v f y D1 := by
      rw [hg_eq]
      exact (hasDerivAt_parisiStepOp_of_bounds (parisiCDF_nonnegGen ζ qK) hfb y).deriv
    have hsq_eq : tiltStep α v f (fun z ↦ (deriv f z) ^ 2) y - (deriv g y) ^ 2 =
        parisiTiltCov α v f y D1 D1 := by
      rw [tiltStep_def, parisiTiltCov_def, hg1_eq, sq]
      congr 1
      have h1 : parisiTiltExpect α v f y (fun z ↦ (deriv f (y + z * Real.sqrt v)) ^ 2) =
          parisiTiltExpect α v f y (fun z ↦ D1 z * D1 z) := by
        congr 1; ext z; dsimp only [D1]; ring
      exact h1
    have hvar_eq : parisiTiltExpect α v f y (fun z ↦ (D1 z - deriv g y) ^ 2) =
        parisiTiltCov α v f y D1 D1 := by
      have hi2 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hfb.lipschitz_one y
        (hD1_m.mul hD1_m) (C := 1) (k := 0) fun z ↦ by
          simp only [pow_zero]; dsimp only [Pi.mul_apply]; rw [abs_mul]
          have h1 : |D1 z| * |D1 z| ≤ 1 * 1 := mul_le_mul (hfb.abs_deriv_le_one _)
            (hfb.abs_deriv_le_one _) (abs_nonneg _) zero_le_one
          linarith
      have hi1 := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hfb.lipschitz_one y
        hD1_m (C := 1) (k := 0) fun z ↦ by
          simp only [pow_zero]; linarith [hfb.abs_deriv_le_one (y + z * Real.sqrt v)]).const_mul
          (2 * deriv g y)
      have hi0 := (integrable_exp_alpha_step hfb.lipschitz_one y (α := α) (v := v)).const_mul
        ((deriv g y) ^ 2)
      rw [parisiTiltExpect_def]
      have hsplit : (∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * (D1 z - deriv g y) ^ 2
          ∂gaussianReal 0 1) =
          (∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * (D1 z * D1 z) ∂gaussianReal 0 1) -
            2 * deriv g y * (∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * D1 z
              ∂gaussianReal 0 1) +
            (deriv g y) ^ 2 * parisiTiltZ α v f y := by
        have heq : (fun z ↦ Real.exp (α * f (y + z * Real.sqrt v)) * (D1 z - deriv g y) ^ 2) =
            fun z ↦ Real.exp (α * f (y + z * Real.sqrt v)) * (D1 z * D1 z) -
              2 * deriv g y * (Real.exp (α * f (y + z * Real.sqrt v)) * D1 z) +
              (deriv g y) ^ 2 * Real.exp (α * f (y + z * Real.sqrt v)) := by ext z; ring
        have hs1 := integral_add (hi2.sub hi1) hi0
        have hs2 := integral_sub hi2 hi1
        dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hs1 hs2
        rw [heq, hs1, hs2, integral_const_mul, integral_const_mul, ← parisiTiltZ_def]
      rw [hsplit, parisiTiltCov_def, parisiTiltExpect_def, parisiTiltExpect_def]
      have hμ : (parisiTiltZ α v f y)⁻¹ *
          (∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * D1 z ∂gaussianReal 0 1) =
          deriv g y := by rw [← parisiTiltExpect_def, hg1_eq]
      have hZne := (parisiTiltZ_pos (α := α) (v := v) hfb.lipschitz_one y).ne'
      set Z := parisiTiltZ α v f y
      set I1 := ∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * D1 z ∂gaussianReal 0 1
      set I2 := ∫ z, Real.exp (α * f (y + z * Real.sqrt v)) * (D1 z * D1 z) ∂gaussianReal 0 1
      have hI1 : I1 = Z * deriv g y := by rw [← hμ, mul_inv_cancel_left₀ hZne]
      rw [hI1]; field_simp [hZne]; ring
    have hnn : 0 ≤ parisiTiltCov α v f y D1 D1 := by
      rw [← hvar_eq, parisiTiltExpect_def]
      exact mul_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hfb.lipschitz_one y).le)
        (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hD1_lip : ∀ z₁ z₂, |D1 z₁ - D1 z₂| ≤ 1 * Real.sqrt v * |z₁ - z₂| :=
      fun z₁ z₂ ↦ by
        calc |D1 z₁ - D1 z₂|
            ≤ |(y + z₁ * Real.sqrt v) - (y + z₂ * Real.sqrt v)| :=
              hfb.deriv_lipschitz_one _ _
          _ = 1 * Real.sqrt v * |z₁ - z₂| := by
              rw [show (y + z₁ * Real.sqrt v) - (y + z₂ * Real.sqrt v) =
                (z₁ - z₂) * Real.sqrt v by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
              ring
    have hcov := abs_parisiTiltCov_le_of_lip (parisiCDF_nonnegGen ζ qK) (parisiCDF_le_oneGen ζ qK)
      hv0 hvV hfb.lipschitz_one y hD1_m hD1_m (C₁ := 1) (C₂ := 1) (k₁ := 0) (k₂ := 0)
      (fun z ↦ by simp only [pow_zero]; linarith [hfb.abs_deriv_le_one (y + z * Real.sqrt v)])
      (fun z ↦ by simp only [pow_zero]; linarith [hfb.abs_deriv_le_one (y + z * Real.sqrt v)])
      zero_le_one zero_le_one hD1_lip hD1_lip
    rw [← parisiCovBound_def, mul_one, mul_one, ← hsq_eq] at hcov
    rw [hsq_eq]
    exact ⟨hnn, (le_abs_self _).trans (by simpa [hsq_eq] using hcov)⟩
  have h1 : parisiPullbackGradSq β ζ n (k + 1) x =
      parisiTiltPullback β ζ n 0 k (tiltStep α v f (fun z ↦ (deriv f z) ^ 2)) x := by
    rw [parisiPullbackGradSq_def, parisiTiltPullback_succ_right, Nat.zero_add]
  have h2 : parisiPullbackGradSq β ζ n k x =
      parisiTiltPullback β ζ n 0 k (fun z ↦ (deriv g z) ^ 2) x := rfl
  have hcT : Continuous (tiltStep α v f (fun z ↦ (deriv f z) ^ 2)) :=
    continuous_tiltStep hfb.lipschitz_one (hf1_cont.pow 2) (B := 1) fun z ↦ by
      rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hfb.abs_deriv_le_one z
  have hbT : ∀ y, |tiltStep α v f (fun z ↦ (deriv f z) ^ 2) y| ≤ 1 := fun y ↦
    abs_tiltStep_le hfb.lipschitz_one (hf1_cont.pow 2) zero_le_one
      (fun z ↦ by
        dsimp only [Pi.pow_apply]; rw [abs_sq, sq_le_one_iff_abs_le_one]
        exact hfb.abs_deriv_le_one z) y
  have hcg : Continuous (fun z ↦ (deriv g z) ^ 2) := hg1_cont.pow 2
  have hbg : ∀ y, |(deriv g y) ^ 2| ≤ 1 := fun y ↦ by
    rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hgb.abs_deriv_le_one y
  rw [h1, h2, ← parisiTiltPullback_sub β ζ n 0 k hcT hcg zero_le_one zero_le_one hbT hbg x]
  refine ⟨parisiTiltPullback_nonneg β ζ n 0 k (fun y ↦ (h_pt y).1) x, ?_⟩
  have hBnn : 0 ≤ parisiCovBound V * v := mul_nonneg (parisiCovBound_nonneg V) hv0
  have hdiff_bd : ∀ y, |tiltStep α v f (fun z ↦ (deriv f z) ^ 2) y - (deriv g y) ^ 2| ≤
      parisiCovBound V * v := fun y ↦ by
    rw [abs_of_nonneg (h_pt y).1]; exact (h_pt y).2
  exact (le_abs_self _).trans (abs_parisiTiltPullback_le β ζ n 0 k
    (hcT.sub hcg) hBnn hdiff_bd x)

lemma parisiPullbackGradSq_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ 2 ^ n) (x : ℝ) :
    0 ≤ parisiPullbackGradSq β ζ n j x - parisiPullbackGradSq β ζ n k x ∧
      parisiPullbackGradSq β ζ n j x - parisiPullbackGradSq β ζ n k x ≤
        parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hmain : ∀ m : ℕ, k + m ≤ 2 ^ n →
      0 ≤ parisiPullbackGradSq β ζ n (k + m) x - parisiPullbackGradSq β ζ n k x ∧
        parisiPullbackGradSq β ζ n (k + m) x - parisiPullbackGradSq β ζ n k x ≤
          parisiCovBound (pSpinCovDeriv β 1) *
            (pSpinCovDeriv β (((k + m : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      have hlt : k + m < 2 ^ n := by omega
      have hs := parisiPullbackGradSq_step_bounds hβ ζ n (k + m) hlt x
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      constructor
      · linarith [hs.1]
      · have hsum : (pSpinCovDeriv β (((k + m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((k + m : ℕ) : ℝ) / (2 : ℝ) ^ n)) +
            (pSpinCovDeriv β (((k + m : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) =
            pSpinCovDeriv β (((k + m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n) := by ring
        linarith [hs.2]
  exact hmain m hj

private lemma integrable_mul_exp_alpha_step {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ Real.exp (α * f (x + z * Real.sqrt v)) * |z| ^ k)
      (gaussianReal 0 1) :=
  integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf x
    (continuous_abs.pow k).aestronglyMeasurable (C := 1) (k := k) fun z ↦ by
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg z) _), one_mul]
      exact le_add_of_nonneg_left zero_le_one

private lemma parisiTiltExpect_abs_mul_le {α v V : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (_hv0 : 0 ≤ v) (hvV : v ≤ V)
    {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiTiltExpect α v f x (fun z ↦ |z|) ≤ parisiMomConst V 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_cont : Continuous f := Metric.continuous_iff.mpr fun a ε hε ↦
    ⟨ε, hε, fun b hab ↦ (hf b a).trans_lt (by simpa [Real.dist_eq] using hab)⟩
  have h_abs_int : ∫ z, |z| ∂γ ≤ 1 := by
    change ∫ z, |z| ∂gaussianReal 0 (1 : ℝ≥0) ≤ 1
    rw [TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)]
    norm_num only [NNReal.coe_one, mul_one]
    exact Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  have h1 : ∀ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ≤
      Real.exp (Real.sqrt V * |z|) := fun z ↦ by
    refine Real.exp_le_exp.mpr ?_
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hsq : Real.sqrt v ≤ Real.sqrt V := Real.sqrt_le_sqrt hvV
    calc α * (f (x + z * Real.sqrt v) - f x)
        ≤ α * |f (x + z * Real.sqrt v) - f x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hα0
      _ ≤ 1 * (|z| * Real.sqrt V) := by
          gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg z))
      _ = Real.sqrt V * |z| := by ring
  have hf_lip : ∀ a b, |(f a - f x) - (f b - f x)| ≤ |a - b| := fun a b ↦ by
    rw [sub_sub_sub_cancel_right]; exact hf a b
  have h_lin_int : Integrable (fun z ↦ α * (f (x + z * Real.sqrt v) - f x)) γ := by
    refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
      (Real.sqrt V)).mono'
      ((continuous_const.mul ((hf_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).sub continuous_const)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hsq : Real.sqrt v ≤ Real.sqrt V := Real.sqrt_le_sqrt hvV
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα0]
    calc α * |f (x + z * Real.sqrt v) - f x|
        ≤ 1 * (|z| * Real.sqrt V) := by
          gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg z))
      _ = Real.sqrt V * |z| := by ring
  have heq0 : ∫ z, (-Real.sqrt V) * |z| ∂γ ≤
      ∫ z, α * (f (x + z * Real.sqrt v) - f x) ∂γ := by
    refine integral_mono
      ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (-Real.sqrt V))
      h_lin_int fun z ↦ ?_
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hsq : Real.sqrt v ≤ Real.sqrt V := Real.sqrt_le_sqrt hvV
    have habs : |α * (f (x + z * Real.sqrt v) - f x)| ≤ Real.sqrt V * |z| := by
      rw [abs_mul, abs_of_nonneg hα0]
      calc α * |f (x + z * Real.sqrt v) - f x|
          ≤ 1 * (|z| * Real.sqrt V) := by
            gcongr; exact hd.trans (mul_le_mul_of_nonneg_left hsq (abs_nonneg z))
        _ = Real.sqrt V * |z| := by ring
    linarith [(abs_le.mp habs).1]
  have hZ_j : Real.exp (-Real.sqrt V) ≤ parisiTiltZ α v (fun y ↦ f y - f x) x := by
    have hj2 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) h_lin_int (integrable_exp_alpha_step hf_lip x)
    have h_lb : -Real.sqrt V ≤ ∫ z, (-Real.sqrt V) * |z| ∂γ := by
      rw [integral_const_mul]; nlinarith [Real.sqrt_nonneg V]
    rw [parisiTiltZ_def]
    exact (Real.exp_le_exp.mpr (h_lb.trans heq0)).trans hj2
  have hshift : parisiTiltExpect α v f x (fun z ↦ |z|) =
      parisiTiltExpect α v (fun y ↦ f y - f x) x (fun z ↦ |z|) := by
    have hZ : parisiTiltZ α v (fun y ↦ f y - f x) x =
        Real.exp (-(α * f x)) * parisiTiltZ α v f x := by
      rw [parisiTiltZ_def, parisiTiltZ_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hN : (∫ z, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * |z| ∂γ) =
        Real.exp (-(α * f x)) *
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [parisiTiltExpect_def, parisiTiltExpect_def]
    change _ = (parisiTiltZ α v (fun y ↦ f y - f x) x)⁻¹ *
      ∫ z, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * |z| ∂γ
    rw [hZ, hN, mul_inv, mul_assoc,
      ← mul_assoc (parisiTiltZ α v f x)⁻¹ (Real.exp (-(α * f x))),
      mul_comm (parisiTiltZ α v f x)⁻¹ (Real.exp (-(α * f x))), mul_assoc,
      ← mul_assoc (Real.exp (-(α * f x)))⁻¹ (Real.exp (-(α * f x))),
      inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  rw [hshift, parisiTiltExpect_def]
  have hZpos := parisiTiltZ_pos (α := α) (v := v) hf_lip x
  have hinv : (parisiTiltZ α v (fun y ↦ f y - f x) x)⁻¹ ≤ Real.exp (Real.sqrt V) := by
    rw [inv_le_iff_one_le_mul₀ hZpos]
    have hmul : 1 ≤ Real.exp (-Real.sqrt V) * Real.exp (Real.sqrt V) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact (hmul.trans (mul_le_mul_of_nonneg_right hZ_j (Real.exp_pos _).le)).trans_eq
      (mul_comm _ _)
  have hnum_le : (∫ z, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * |z| ∂γ) ≤
      ∫ z, Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1) ∂γ := by
    refine integral_mono
      ((integrable_mul_exp_alpha_step (α := α) (v := v) hf_lip x 1).congr
        (ae_of_all _ fun z ↦ by dsimp only; rw [pow_one]))
      (((integrable_exp_mul_abs_gaussianReal (Real.sqrt V)).add
        (integrable_exp_mul_abs_mul_pow_gaussianReal (Real.sqrt V) 1)).congr
          (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring))
      fun z ↦ ?_
    have hle1 : Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * |z| ≤
        Real.exp (Real.sqrt V * |z|) * |z| ^ 1 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (h1 z) (abs_nonneg z)
    have h0 : 0 ≤ Real.exp (Real.sqrt V * |z|) := (Real.exp_pos _).le
    linarith [show Real.exp (Real.sqrt V * |z|) * (1 + |z| ^ 1) =
      Real.exp (Real.sqrt V * |z|) + Real.exp (Real.sqrt V * |z|) * |z| ^ 1 by ring]
  rw [parisiMomConst_def]
  have hnum_nn : 0 ≤ ∫ z, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * |z| ∂γ :=
    integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg z)
  exact mul_le_mul hinv hnum_le hnum_nn (Real.exp_pos _).le

private lemma tiltStep_capSq_step_le {α v M V R : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hv0 : 0 ≤ v) (hvV : v ≤ V)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) (hR : 0 ≤ R) (x : ℝ) :
    tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x ≤
      (1 + v) * min (x ^ 2) (R ^ 2) + (3 + 2 * V) * v := by
  by_cases hRx : R ≤ |x|
  · have hminx : min (x ^ 2) (R ^ 2) = R ^ 2 := by
      refine min_eq_right ?_
      rw [← sq_abs x]; nlinarith [hR, abs_nonneg x]
    have hle : tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x ≤ R ^ 2 := by
      have hc : Continuous (fun y : ℝ ↦ min (y ^ 2) (R ^ 2)) :=
        (continuous_pow 2).min continuous_const
      have hbd : ∀ y, |min (y ^ 2) (R ^ 2)| ≤ R ^ 2 := fun y ↦ by
        rw [abs_of_nonneg (le_min (sq_nonneg y) (sq_nonneg R))]
        exact min_le_right _ _
      exact (le_abs_self _).trans (abs_tiltStep_le hf.lipschitz_one hc (sq_nonneg R) hbd x)
    have hnn : 0 ≤ v * R ^ 2 + (3 + 2 * V) * v := by
      have hv0V : 0 ≤ V := hv0.trans hvV
      positivity
    rw [hminx]; linarith
  · push Not at hRx
    have hminx : min (x ^ 2) (R ^ 2) = x ^ 2 := by
      refine min_eq_left ?_
      rw [← sq_abs x]; nlinarith [hRx.le, abs_nonneg x]
    rw [hminx]
    let γ : Measure ℝ := gaussianReal 0 1
    have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
    have hf1_cont : Continuous (deriv f) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
    have h_mono : tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x ≤
        parisiTiltExpect α v f x (fun z ↦ (x + z * Real.sqrt v) ^ 2) := by
      rw [tiltStep_def, parisiTiltExpect_def, parisiTiltExpect_def]
      refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun z ↦ ?_)
        (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le)
      · exact integrable_exp_alpha_step_mul_pow hf.lipschitz_one x
          (((continuous_pow 2).min continuous_const).comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable (C := R ^ 2) (k := 0)
          fun z ↦ by
            simp only [pow_zero]
            have h0 := le_min (sq_nonneg (x + z * Real.sqrt v)) (sq_nonneg R)
            have hr := min_le_right ((x + z * Real.sqrt v) ^ 2) (R ^ 2)
            rw [abs_of_nonneg h0]
            linarith [sq_nonneg R]
      · have hm : AEStronglyMeasurable (fun z ↦ (x + z * Real.sqrt v) ^ 2) γ :=
          ((continuous_const.add
            (continuous_id.mul continuous_const)).pow 2).aestronglyMeasurable
        have hi0 := (integrable_mul_exp_alpha_step (α := α) (v := v)
          hf.lipschitz_one x 0).const_mul (2 * x ^ 2)
        have hi2 := (integrable_mul_exp_alpha_step (α := α) (v := v)
          hf.lipschitz_one x 2).const_mul (2 * v)
        refine (hi0.add hi2).mono' ((integrable_exp_alpha_step
          hf.lipschitz_one x).aestronglyMeasurable.mul hm) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_sq]
        have hsq : (x + z * Real.sqrt v) ^ 2 ≤ 2 * x ^ 2 + 2 * v * |z| ^ 2 := by
          nlinarith [sq_nonneg (x - z * Real.sqrt v), Real.sq_sqrt hv0, sq_abs z]
        dsimp only [Pi.add_apply]; rw [pow_zero, mul_one]
        nlinarith [Real.exp_pos (α * f (x + z * Real.sqrt v))]
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
    have hZ_diff : Differentiable ℝ (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v))) :=
      (((hf1_diff.comp ((differentiable_const x).add
        (differentiable_id.mul_const (Real.sqrt v))))).const_mul α).exp
    have hZ_int1 : Integrable (fun z ↦ z * Real.exp (α * f (x + z * Real.sqrt v))) γ :=
      (integrable_mul_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x 1).mono'
        (continuous_id.aestronglyMeasurable.mul
          (integrable_exp_alpha_step hf.lipschitz_one x).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), pow_one, mul_comm])
    have hZ_d_eq : deriv (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v))) = fun z ↦
        α * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) *
          deriv f (x + z * Real.sqrt v)) := by
      ext z
      have hu : HasDerivAt (fun w ↦ x + w * Real.sqrt v) (Real.sqrt v) z :=
        (((hasDerivAt_id z).mul_const (Real.sqrt v)).const_add x).congr_deriv (by ring)
      have hz : HasDerivAt (fun w ↦ Real.exp (α * f (x + w * Real.sqrt v)))
          (Real.exp (α * f (x + z * Real.sqrt v)) * (α * (deriv f (x + z * Real.sqrt v) *
            Real.sqrt v))) z :=
        (((hf1_diff _).hasDerivAt.comp z hu).const_mul α).exp
      exact hz.deriv.trans (by ring)
    have h_df_m : AEStronglyMeasurable (fun z ↦ deriv f (x + z * Real.sqrt v)) γ :=
      (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hZ_d_int1 : Integrable (deriv (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)))) γ := by
      rw [hZ_d_eq]
      refine (integrable_exp_alpha_step_mul_pow hf.lipschitz_one x h_df_m (C := 1) (k := 0)
        fun z ↦ by
          simp only [pow_zero]
          linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)]).const_mul _
    have hIBP1 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _
      hZ_diff hZ_int1 hZ_d_int1
    have hEZ_bd : |parisiTiltExpect α v f x (fun z ↦ z)| ≤ Real.sqrt v := by
      have hcomm : (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ∂γ) =
          ∫ z, z * Real.exp (α * f (x + z * Real.sqrt v)) ∂γ :=
        integral_congr_ae (ae_of_all _ fun z ↦ mul_comm _ _)
      rw [parisiTiltExpect_def]
      change |(parisiTiltZ α v f x)⁻¹ *
        ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ∂γ| ≤ Real.sqrt v
      rw [hcomm, hIBP1, hZ_d_eq]
      simp_rw [integral_const_mul]
      have hsub : |parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))| ≤ 1 := by
        rw [← tiltStep_def]
        exact abs_tiltStep_le hf.lipschitz_one hf1_cont zero_le_one hf.abs_deriv_le_one x
      rw [parisiTiltExpect_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le)] at hsub
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le),
        abs_mul, abs_of_nonneg (mul_nonneg hα0 (Real.sqrt_nonneg v))]
      calc (parisiTiltZ α v f x)⁻¹ * (α * Real.sqrt v *
            |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * deriv f (x + z * Real.sqrt v) ∂γ|)
          = α * Real.sqrt v * ((parisiTiltZ α v f x)⁻¹ *
            |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
              deriv f (x + z * Real.sqrt v) ∂γ|) := by ring
        _ ≤ 1 * Real.sqrt v * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hα1 (Real.sqrt_nonneg v)) hsub
              (mul_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le) (abs_nonneg _))
              (mul_nonneg zero_le_one (Real.sqrt_nonneg v))
        _ = Real.sqrt v := by ring
    let H : ℝ → ℝ := fun z ↦ z * Real.exp (α * f (x + z * Real.sqrt v))
    have hH_diff : Differentiable ℝ H := differentiable_id.mul hZ_diff
    have hH_int1 : Integrable (fun z ↦ z * H z) γ :=
      (integrable_mul_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x 2).mono'
        (continuous_id.aestronglyMeasurable.mul
          (continuous_id.aestronglyMeasurable.mul
            (integrable_exp_alpha_step hf.lipschitz_one x).aestronglyMeasurable))
        (ae_of_all _ fun z ↦ by
          dsimp only [H]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc,
            ← sq, sq_abs, mul_comm])
    have hH_d_eq : deriv H = fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) +
        α * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) *
          (z * deriv f (x + z * Real.sqrt v))) := by
      ext z
      have hZe : HasDerivAt (fun w ↦ Real.exp (α * f (x + w * Real.sqrt v)))
          (α * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) *
            deriv f (x + z * Real.sqrt v))) z := by
        have h := (hZ_diff z).hasDerivAt
        rwa [hZ_d_eq] at h
      have hprod : HasDerivAt H (1 * Real.exp (α * f (x + z * Real.sqrt v)) +
          z * (α * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) *
            deriv f (x + z * Real.sqrt v)))) z :=
        (hasDerivAt_id z).mul hZe
      exact hprod.deriv.trans (by ring)
    have h_zdf_m : AEStronglyMeasurable (fun z ↦ z * deriv f (x + z * Real.sqrt v)) γ :=
      (continuous_id.mul (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).aestronglyMeasurable
    have h_zdf_int : Integrable (fun z ↦
        Real.exp (α * f (x + z * Real.sqrt v)) * (z * deriv f (x + z * Real.sqrt v))) γ :=
      integrable_exp_alpha_step_mul_pow hf.lipschitz_one x h_zdf_m (C := 1) (k := 1) fun z ↦ by
        rw [pow_one, abs_mul]
        calc |z| * |deriv f (x + z * Real.sqrt v)|
            ≤ |z| * 1 := mul_le_mul_of_nonneg_left (hf.abs_deriv_le_one _) (abs_nonneg _)
          _ ≤ 1 * (1 + |z|) := by linarith
    have hH_d_int : Integrable (deriv H) γ := by
      rw [hH_d_eq]
      exact (integrable_exp_alpha_step hf.lipschitz_one x).add (h_zdf_int.const_mul _)
    have hIBP2 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal H
      hH_diff hH_int1 hH_d_int
    have hEZ2_bd : parisiTiltExpect α v f x (fun z ↦ z ^ 2) ≤ 2 + 2 * V := by
      have heq_z2 : (∫ z, z * H z ∂γ) =
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2 ∂γ :=
        integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [H]; ring)
      have heq_dH : (∫ z, deriv H z ∂γ) =
          parisiTiltZ α v f x + α * Real.sqrt v *
            ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
              (z * deriv f (x + z * Real.sqrt v)) ∂γ := by
        have heq_int : (∫ z, deriv H z ∂γ) =
            ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) +
              α * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) *
                (z * deriv f (x + z * Real.sqrt v))) ∂γ :=
          integral_congr_ae (ae_of_all _ fun z ↦ by rw [hH_d_eq])
        have hadd := integral_add (integrable_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x)
          (h_zdf_int.const_mul (α * Real.sqrt v))
        rw [heq_int, hadd, integral_const_mul, ← parisiTiltZ_def]
      have habs_zd : |∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
            (z * deriv f (x + z * Real.sqrt v)) ∂γ| ≤
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ := by
        refine (abs_integral_le_integral_abs).trans (integral_mono h_zdf_int.abs
          ((integrable_mul_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x 1).congr
            (ae_of_all _ fun z ↦ by dsimp only; rw [pow_one]))
          fun z ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg z)
              (hf.abs_deriv_le_one _)) (Real.exp_pos _).le)
      have hcs : ((parisiTiltZ α v f x)⁻¹ *
            ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ) ^ 2 ≤
          parisiTiltExpect α v f x (fun z ↦ z ^ 2) := by
        have hZpos := parisiTiltZ_pos (α := α) (v := v) hf.lipschitz_one x
        have hquad : ∀ a : ℝ,
            0 ≤ a ^ 2 * parisiTiltZ α v f x -
              2 * a * (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ) +
              (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2 ∂γ) := fun a ↦ by
          have hi0 : Integrable (fun z ↦ a ^ 2 * Real.exp (α * f (x + z * Real.sqrt v))) γ :=
            (integrable_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x).const_mul (a ^ 2)
          have hi1 : Integrable (fun z ↦
              2 * a * (Real.exp (α * f (x + z * Real.sqrt v)) * |z|)) γ :=
            ((integrable_mul_exp_alpha_step (α := α) (v := v)
              hf.lipschitz_one x 1).congr (ae_of_all _ fun z ↦ by
                dsimp only; rw [pow_one])).const_mul (2 * a)
          have hi2 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2) γ :=
            (integrable_mul_exp_alpha_step (α := α) (v := v)
              hf.lipschitz_one x 2).congr (ae_of_all _ fun z ↦ by dsimp only; rw [sq_abs])
          have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (a - |z|) ^ 2) =
              fun z ↦ a ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)) -
                2 * a * (Real.exp (α * f (x + z * Real.sqrt v)) * |z|) +
                Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2 := by
            ext z; rw [sub_sq, sq_abs]; ring
          have hnn : 0 ≤ ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (a - |z|) ^ 2 ∂γ :=
            integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
          have heq_int : (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (a - |z|) ^ 2 ∂γ) =
              a ^ 2 * parisiTiltZ α v f x -
                2 * a * (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ) +
                ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2 ∂γ := by
            rw [heq]
            have h12 := integral_sub hi0 hi1
            have h123 := integral_add (hi0.sub hi1) hi2
            dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123
            rw [h123, h12, integral_const_mul, integral_const_mul, ← parisiTiltZ_def]
          linarith
        set Z := parisiTiltZ α v f x
        set B := ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ
        set C := ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2 ∂γ
        have hq0 := hquad (B / Z)
        have halg : (B / Z) ^ 2 * Z - 2 * (B / Z) * B + C = C - B ^ 2 / Z := by
          field_simp [hZpos.ne']; ring
        rw [halg] at hq0
        rw [parisiTiltExpect_def]
        have hC : Z⁻¹ * C = C / Z := by rw [div_eq_inv_mul]
        have hB : (Z⁻¹ * B) ^ 2 = (B / Z) ^ 2 := by rw [div_eq_inv_mul]
        rw [hC, hB, div_pow]
        have h1 : B ^ 2 / Z ^ 2 = (B ^ 2 / Z) / Z := by field_simp [hZpos.ne']
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hZpos.le
      have hZpos := parisiTiltZ_pos (α := α) (v := v) hf.lipschitz_one x
      set E1 := (parisiTiltZ α v f x)⁻¹ *
        ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * |z| ∂γ
      set E2 := parisiTiltExpect α v f x (fun z ↦ z ^ 2)
      have hE2_eq : E2 = 1 + α * Real.sqrt v * ((parisiTiltZ α v f x)⁻¹ *
          ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
            (z * deriv f (x + z * Real.sqrt v)) ∂γ) := by
        dsimp only [E2]
        rw [parisiTiltExpect_def, ← heq_z2, hIBP2, heq_dH, mul_add,
          inv_mul_cancel₀ hZpos.ne']
        ring
      have hE2_le : E2 ≤ 1 + Real.sqrt v * E1 := by
        have h1 : (parisiTiltZ α v f x)⁻¹ *
            ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
              (z * deriv f (x + z * Real.sqrt v)) ∂γ ≤ E1 := by
          dsimp only [E1]
          exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans habs_zd)
            (inv_nonneg.mpr hZpos.le)
        have h2 : α * Real.sqrt v * ((parisiTiltZ α v f x)⁻¹ *
            ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) *
              (z * deriv f (x + z * Real.sqrt v)) ∂γ) ≤ Real.sqrt v * E1 := by
          have hE1_nn : 0 ≤ E1 := mul_nonneg (inv_nonneg.mpr hZpos.le)
            (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg z))
          calc α * Real.sqrt v * _ ≤ α * Real.sqrt v * E1 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hα0 (Real.sqrt_nonneg v))
            _ ≤ 1 * Real.sqrt v * E1 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα1 (Real.sqrt_nonneg v))
                  hE1_nn
            _ = Real.sqrt v * E1 := by ring
        linarith [hE2_eq]
      have hE1_nn : 0 ≤ E1 := mul_nonneg (inv_nonneg.mpr hZpos.le)
        (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg z))
      have hE1_sq : E1 ^ 2 ≤ 1 + Real.sqrt v * E1 := hcs.trans hE2_le
      have hE1_ub : E1 ≤ 1 + Real.sqrt v := by
        nlinarith [sq_nonneg (E1 - (1 + Real.sqrt v)), Real.sqrt_nonneg v]
      have hE2_sq_ub : E2 ≤ 1 + Real.sqrt v * (1 + Real.sqrt v) := by
        nlinarith [Real.sqrt_nonneg v]
      have hsq_vv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
      nlinarith [Real.sqrt_nonneg v, sq_nonneg (Real.sqrt v - 1)]
    have hsplit : parisiTiltExpect α v f x (fun z ↦ (x + z * Real.sqrt v) ^ 2) =
        x ^ 2 + 2 * x * Real.sqrt v * parisiTiltExpect α v f x (fun z ↦ z) +
          v * parisiTiltExpect α v f x (fun z ↦ z ^ 2) := by
      have hi2 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * |z| ^ 2) γ :=
        integrable_mul_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x 2
      have hi1 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * |z|) γ :=
        (integrable_mul_exp_alpha_step (α := α) (v := v) hf.lipschitz_one x 1).congr
          (ae_of_all _ fun z ↦ by dsimp only; rw [pow_one])
      have hi0 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v))) γ :=
        integrable_exp_alpha_step hf.lipschitz_one x (α := α) (v := v)
      have heq_f : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (x + z * Real.sqrt v) ^ 2) =
          fun z ↦ x ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)) +
            2 * x * Real.sqrt v * (Real.exp (α * f (x + z * Real.sqrt v)) * z) +
            v * (Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2) := by
        ext z; rw [add_sq, mul_pow, Real.sq_sqrt hv0]; ring
      have hint1 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * z) γ :=
        hi1.mono'
          ((integrable_exp_alpha_step hf.lipschitz_one x).aestronglyMeasurable.mul
            continuous_id.aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
      have hint2 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * z ^ 2) γ :=
        hi2.congr (ae_of_all _ fun z ↦ by dsimp only; rw [sq_abs])
      have h1 := integral_add (hi0.const_mul (x ^ 2)) (hint1.const_mul (2 * x * Real.sqrt v))
      have h2 := integral_add ((hi0.const_mul (x ^ 2)).add (hint1.const_mul (2 * x * Real.sqrt v)))
        (hint2.const_mul v)
      dsimp only [Pi.add_apply] at h1 h2
      rw [parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def, heq_f, h2, h1,
        integral_const_mul, integral_const_mul, integral_const_mul, ← parisiTiltZ_def,
        mul_add, mul_add,
        mul_left_comm (parisiTiltZ α v f x)⁻¹ (x ^ 2) (parisiTiltZ α v f x),
        inv_mul_cancel₀ (parisiTiltZ_pos hf.lipschitz_one x).ne', mul_one]
      ring
    have hmid : 2 * x * Real.sqrt v * parisiTiltExpect α v f x (fun z ↦ z) ≤
        (x ^ 2 + 1) * v := by
      have habs : |2 * x * Real.sqrt v * parisiTiltExpect α v f x (fun z ↦ z)| ≤
          2 * |x| * v := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two,
          abs_of_nonneg (Real.sqrt_nonneg v)]
        calc 2 * |x| * Real.sqrt v * |parisiTiltExpect α v f x (fun z ↦ z)|
            ≤ 2 * |x| * Real.sqrt v * Real.sqrt v := by gcongr
          _ = 2 * |x| * (Real.sqrt v * Real.sqrt v) := by ring
          _ = 2 * |x| * v := by rw [Real.mul_self_sqrt hv0]
      nlinarith [le_abs_self (2 * x * Real.sqrt v * parisiTiltExpect α v f x (fun z ↦ z)),
        sq_nonneg (|x| - 1), sq_abs x]
    have hv_prod : v * parisiTiltExpect α v f x (fun z ↦ z ^ 2) ≤ (2 + 2 * V) * v := by
      nlinarith
    linarith [h_mono, hsplit, hmid, hv_prod]

private lemma parisiTiltPullback_capSq_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n r k : ℕ) (hrk : r + k ≤ 2 ^ n) {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    parisiTiltPullback β ζ n r k (fun y ↦ min (y ^ 2) (R ^ 2)) x ≤
      Real.exp (pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) *
        (min (x ^ 2) (R ^ 2) + (3 + 2 * pSpinCovDeriv β 1) *
          (pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) := by
  let V := pSpinCovDeriv β 1
  have hc : Continuous (fun y : ℝ ↦ min (y ^ 2) (R ^ 2)) :=
    (continuous_pow 2).min continuous_const
  have hbd : ∀ y, |min (y ^ 2) (R ^ 2)| ≤ R ^ 2 := fun y ↦ by
    rw [abs_of_nonneg (le_min (sq_nonneg y) (sq_nonneg R))]; exact min_le_right _ _
  induction k generalizing r x with
  | zero =>
    simp only [parisiTiltPullback_zero, sub_self, Real.exp_zero, one_mul, mul_zero, add_zero]
    exact le_rfl
  | succ k ih =>
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let qEnd : ℝ := ((r + (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α := parisiCDF ζ qR
    let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let vRem := pSpinCovDeriv β qEnd - pSpinCovDeriv β qNext
    have hqR0 : 0 ≤ qR := by positivity
    have hqLe : qR ≤ qNext := by
      dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqEnd1 : qEnd ≤ 1 := by
      dsimp only [qEnd]; rw [div_le_one (by positivity)]; exact_mod_cast hrk
    have hqNextEnd : qNext ≤ qEnd := by
      dsimp only [qNext, qEnd]; gcongr; exact_mod_cast (by omega : 1 ≤ k + 1)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqLe.trans hqNext1⟩
        ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
    have hvRem0 : 0 ≤ vRem := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩
        ⟨hqR0.trans (hqLe.trans hqNextEnd), hqEnd1⟩ hqNextEnd)
    have hvV : v ≤ V := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩
        ⟨zero_le_one, le_rfl⟩ hqNext1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    let f := parisiDyadicBackward β ζ n (2 ^ n - (r + 1))
    have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (r + 1)) (Nat.sub_le _ _)
    have hih : ∀ y, parisiTiltPullback β ζ n (r + 1) k (fun z ↦ min (z ^ 2) (R ^ 2)) y ≤
        Real.exp vRem * (min (y ^ 2) (R ^ 2) + (3 + 2 * V) * vRem) := fun y ↦ by
      have h1 := ih (r + 1) (by omega) y
      rwa [show ((r + 1 + k : ℕ) : ℝ) / (2 : ℝ) ^ n = qEnd by
        dsimp only [qEnd]; congr 2; ring] at h1
    have hmono : parisiTiltPullback β ζ n r (k + 1) (fun z ↦ min (z ^ 2) (R ^ 2)) x ≤
        tiltStep α v f (fun y ↦ Real.exp vRem * (min (y ^ 2) (R ^ 2) +
          (3 + 2 * V) * vRem)) x := by
      rw [parisiTiltPullback_succ_left]
      have hcdiff : ∀ y, 0 ≤ Real.exp vRem * (min (y ^ 2) (R ^ 2) + (3 + 2 * V) * vRem) -
          parisiTiltPullback β ζ n (r + 1) k (fun z ↦ min (z ^ 2) (R ^ 2)) y := fun y ↦
        sub_nonneg.mpr (hih y)
      have hc2 : Continuous (fun y ↦ Real.exp vRem * (min (y ^ 2) (R ^ 2) +
          (3 + 2 * V) * vRem)) :=
        continuous_const.mul (hc.add continuous_const)
      have hb2 : ∀ y, |Real.exp vRem * (min (y ^ 2) (R ^ 2) + (3 + 2 * V) * vRem)| ≤
          Real.exp vRem * (R ^ 2 + (3 + 2 * V) * vRem) := fun y ↦ by
        have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
        have hnn : 0 ≤ Real.exp vRem * (min (y ^ 2) (R ^ 2) + (3 + 2 * V) * vRem) := by
          positivity
        rw [abs_of_nonneg hnn]
        gcongr; exact min_le_right _ _
      have hsub := tiltStep_nonneg (α := α) (v := v) hfb.lipschitz_one hcdiff x
      rw [tiltStep_sub hfb.lipschitz_one hc2
        (continuous_parisiTiltPullback β ζ n (r + 1) k hc (sq_nonneg R) hbd)
        hb2 (fun y ↦ abs_parisiTiltPullback_le β ζ n (r + 1) k hc (sq_nonneg R) hbd y) x]
        at hsub
      linarith
    have hlin : tiltStep α v f (fun y ↦ Real.exp vRem *
          (min (y ^ 2) (R ^ 2) + (3 + 2 * V) * vRem)) x =
        Real.exp vRem * (tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x +
          (3 + 2 * V) * vRem) := by
      rw [tiltStep_const_mul, tiltStep_add hfb.lipschitz_one hc continuous_const
        hbd (B₂ := |(3 + 2 * V) * vRem|) (fun _ ↦ le_refl _) x,
        show (fun _ : ℝ ↦ (3 + 2 * V) * vRem) = fun _ ↦ ((3 + 2 * V) * vRem) * 1 by
          ext _; ring,
        tiltStep_const_mul, tiltStep_one hfb.lipschitz_one x, mul_one]
    have hstep := tiltStep_capSq_step_le (parisiCDF_nonnegGen ζ qR) (parisiCDF_le_oneGen ζ qR)
      hv0 hvV hfb hR x
    have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
    have hexp1 : 1 + v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have h1 : Real.exp vRem * (tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x +
          (3 + 2 * V) * vRem) ≤
        Real.exp vRem * ((1 + v) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem))) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hnonneg : 0 ≤ v * ((3 + 2 * V) * (v + vRem)) := by positivity
      calc tiltStep α v f (fun y ↦ min (y ^ 2) (R ^ 2)) x + (3 + 2 * V) * vRem
          ≤ (1 + v) * min (x ^ 2) (R ^ 2) + (3 + 2 * V) * v + (3 + 2 * V) * vRem :=
            add_le_add hstep le_rfl
        _ ≤ (1 + v) * min (x ^ 2) (R ^ 2) + (1 + v) * ((3 + 2 * V) * (v + vRem)) := by
            linarith
        _ = (1 + v) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem)) := by ring
    have h2 : Real.exp vRem * ((1 + v) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem))) ≤
        Real.exp (v + vRem) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem)) := by
      have hnn : 0 ≤ min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem) := by
        have hm := le_min (sq_nonneg x) (sq_nonneg R)
        positivity
      calc Real.exp vRem * ((1 + v) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem)))
          ≤ Real.exp vRem *
              (Real.exp v * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem))) := by gcongr
        _ = Real.exp (v + vRem) * (min (x ^ 2) (R ^ 2) + (3 + 2 * V) * (v + vRem)) := by
            rw [← mul_assoc, ← Real.exp_add, add_comm vRem v]
    have hvv : v + vRem = pSpinCovDeriv β qEnd - pSpinCovDeriv β qR := by
      dsimp only [v, vRem]; ring
    exact (hmono.trans_eq hlin).trans ((h1.trans h2).trans_eq (by rw [hvv]))

lemma one_sub_parisiPullbackGradSq_top_pos_bound {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ζ : ParisiMeasure) (n : ℕ),
      parisiPullbackGradSq β ζ n (2 ^ n) h ≤ 1 - c₀ := by
  let V := pSpinCovDeriv β 1
  have hV0 : 0 ≤ V := pSpinCovDeriv_nonneg zero_le_one
  let B := Real.exp V * (h ^ 2 + (3 + 2 * V) * V + 1)
  have hBpos : 0 < B := by positivity
  let R := Real.sqrt (2 * B)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = 2 * B := Real.sq_sqrt (by positivity)
  refine ⟨(1 / 2 : ℝ) * (Real.cosh R)⁻¹ ^ 2, by positivity, fun ζ n ↦ ?_⟩
  have h_cap := parisiTiltPullback_capSq_le hβ ζ n 0 (2 ^ n) (by omega) hRpos.le h
  have hq0 : ((0 : ℕ) : ℝ) / (2 : ℝ) ^ n = 0 := by simp
  have hq1 : (((0 + 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
  rw [hq0, hq1, pSpinCovDeriv_zero_right, sub_zero] at h_cap
  have h_cap_le : parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ min (y ^ 2) (R ^ 2)) h ≤ B := by
    refine h_cap.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith [min_le_left (h ^ 2) (R ^ 2)]
  have h_sech_pt : ∀ y : ℝ,
      (Real.cosh R)⁻¹ ^ 2 * (1 - min (y ^ 2) (R ^ 2) / R ^ 2) ≤
        1 - Real.tanh y ^ 2 := fun y ↦ by
    have hsech : 1 - Real.tanh y ^ 2 = (Real.cosh y)⁻¹ ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hch := Real.cosh_sq_sub_sinh_sq y
      field_simp [(Real.cosh_pos y).ne']
      linarith
    rw [hsech]
    by_cases hy : |y| ≤ R
    · have hch_le : Real.cosh y ≤ Real.cosh R :=
        Real.cosh_le_cosh.mpr (hy.trans (le_abs_self R))
      have hinv : (Real.cosh R)⁻¹ ^ 2 ≤ (Real.cosh y)⁻¹ ^ 2 := by
        gcongr
      have hmin_nn : 0 ≤ min (y ^ 2) (R ^ 2) / R ^ 2 :=
        div_nonneg (le_min (sq_nonneg y) (sq_nonneg R)) (sq_nonneg R)
      nlinarith [sq_nonneg (Real.cosh R)⁻¹]
    · push Not at hy
      have hmin_eq : min (y ^ 2) (R ^ 2) = R ^ 2 := min_eq_right (by
        rw [← sq_abs y]; nlinarith [hRpos, abs_nonneg y])
      rw [hmin_eq, div_self (sq_pos_of_pos hRpos).ne', sub_self, mul_zero]
      positivity
  have h_tanh_cont : Continuous Real.tanh := by
    have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    exact Real.continuous_sinh.div Real.continuous_cosh fun y ↦ (Real.cosh_pos y).ne'
  have h_top_eq : parisiPullbackGradSq β ζ n (2 ^ n) h =
      parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ Real.tanh y ^ 2) h := by
    rw [parisiPullbackGradSq_def, Nat.sub_self, parisiDyadicBackward_zero]
    congr 1; ext y
    rw [(funext fun z ↦ (hasDerivAt_parisiTerminal z).deriv :
      deriv parisiTerminal = Real.tanh)]
  have h_diff_eq : 1 - parisiPullbackGradSq β ζ n (2 ^ n) h =
      parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ 1 - Real.tanh y ^ 2) h := by
    have hsub := parisiTiltPullback_sub β ζ n 0 (2 ^ n) (continuous_const (y := (1 : ℝ)))
      (show Continuous fun y ↦ Real.tanh y ^ 2 from by
        simp_rw [sq]; exact h_tanh_cont.mul h_tanh_cont)
      zero_le_one zero_le_one (fun _ ↦ by norm_num)
      (fun y ↦ by
        rw [abs_sq, sq_le_one_iff_abs_le_one]
        exact (Real.abs_tanh_lt_one y).le) h
    rw [parisiTiltPullback_one, ← h_top_eq] at hsub
    exact hsub.symm
  have hcA : Continuous (fun y : ℝ ↦
      (Real.cosh R)⁻¹ ^ 2 * (1 - min (y ^ 2) (R ^ 2) / R ^ 2)) :=
    continuous_const.mul (continuous_const.sub
      (((continuous_pow 2).min continuous_const).div_const _))
  have hbA : ∀ y : ℝ, |(Real.cosh R)⁻¹ ^ 2 * (1 - min (y ^ 2) (R ^ 2) / R ^ 2)| ≤
      (Real.cosh R)⁻¹ ^ 2 := fun y ↦ by
    have h0 : 0 ≤ min (y ^ 2) (R ^ 2) / R ^ 2 :=
      div_nonneg (le_min (sq_nonneg y) (sq_nonneg R)) (sq_nonneg R)
    have h1 : min (y ^ 2) (R ^ 2) / R ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hRpos)).mpr (min_le_right _ _)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith)
  have hcB : Continuous (fun y : ℝ ↦ 1 - Real.tanh y ^ 2) :=
    continuous_const.sub (h_tanh_cont.pow 2)
  have hbB : ∀ y : ℝ, |1 - Real.tanh y ^ 2| ≤ 1 := fun y ↦ by
    have h1 : Real.tanh y ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [(Real.abs_tanh_lt_one y).le, abs_nonneg (Real.tanh y)]
    rw [abs_of_nonneg (by linarith)]
    linarith [sq_nonneg (Real.tanh y)]
  have hmono_pb : parisiTiltPullback β ζ n 0 (2 ^ n)
        (fun y ↦ (Real.cosh R)⁻¹ ^ 2 * (1 - min (y ^ 2) (R ^ 2) / R ^ 2)) h ≤
      parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ 1 - Real.tanh y ^ 2) h := by
    have hnn := parisiTiltPullback_nonneg β ζ n 0 (2 ^ n)
      (fun y ↦ sub_nonneg.mpr (h_sech_pt y)) h
    rw [parisiTiltPullback_sub β ζ n 0 (2 ^ n) hcB hcA zero_le_one (sq_nonneg _)
      hbB hbA h] at hnn
    linarith
  have hlin_pb : parisiTiltPullback β ζ n 0 (2 ^ n)
        (fun y ↦ (Real.cosh R)⁻¹ ^ 2 * (1 - min (y ^ 2) (R ^ 2) / R ^ 2)) h =
      (Real.cosh R)⁻¹ ^ 2 * (1 - parisiTiltPullback β ζ n 0 (2 ^ n)
        (fun y ↦ min (y ^ 2) (R ^ 2)) h / R ^ 2) := by
    rw [parisiTiltPullback_const_mul]
    congr 1
    have heq : (fun y : ℝ ↦ 1 - min (y ^ 2) (R ^ 2) / R ^ 2) =
        fun y ↦ (1 : ℝ) - (R ^ 2)⁻¹ * min (y ^ 2) (R ^ 2) := by
      ext y; ring
    have hcM : Continuous (fun y : ℝ ↦ (R ^ 2)⁻¹ * min (y ^ 2) (R ^ 2)) :=
      continuous_const.mul ((continuous_pow 2).min continuous_const)
    have hbM : ∀ y : ℝ, |(R ^ 2)⁻¹ * min (y ^ 2) (R ^ 2)| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg R))
        (le_min (sq_nonneg y) (sq_nonneg R)))]
      calc (R ^ 2)⁻¹ * min (y ^ 2) (R ^ 2) ≤ (R ^ 2)⁻¹ * R ^ 2 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr (sq_nonneg R))
        _ = 1 := inv_mul_cancel₀ (sq_pos_of_pos hRpos).ne'
    rw [heq, parisiTiltPullback_sub β ζ n 0 (2 ^ n) continuous_const hcM zero_le_one zero_le_one
      (fun _ ↦ by norm_num) hbM h, parisiTiltPullback_one, parisiTiltPullback_const_mul]
    ring
  rw [hlin_pb, ← h_diff_eq] at hmono_pb
  have h12 : 1 / 2 ≤ 1 - parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ min (y ^ 2) (R ^ 2)) h /
      R ^ 2 := by
    have hdiv : parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ min (y ^ 2) (R ^ 2)) h / R ^ 2 ≤
        B / (2 * B) := by
      calc parisiTiltPullback β ζ n 0 (2 ^ n) (fun y ↦ min (y ^ 2) (R ^ 2)) h / R ^ 2
          ≤ B / R ^ 2 := div_le_div_of_nonneg_right h_cap_le (sq_nonneg R)
        _ = B / (2 * B) := by rw [hRsq]
    have hB2 : B / (2 * B) = 1 / 2 := by field_simp [hBpos.ne']
    linarith
  have hfin : (Real.cosh R)⁻¹ ^ 2 * (1 / 2 : ℝ) ≤
      (Real.cosh R)⁻¹ ^ 2 * (1 - parisiTiltPullback β ζ n 0 (2 ^ n)
        (fun y ↦ min (y ^ 2) (R ^ 2)) h / R ^ 2) :=
    mul_le_mul_of_nonneg_left h12 (sq_nonneg _)
  linarith

end ParisiPullbackGradSq

section ParisiStepAlphaVar

lemma abs_parisiStepOp_alpha_approx {α₁ α₂ v V M : ℝ}
    (hα₁0 : 0 ≤ α₁) (hα₁1 : α₁ ≤ 1) (hα₂0 : 0 ≤ α₂) (hα₂1 : α₂ ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : HasParisiBounds M f) (x : ℝ) :
    |parisiStepOp α₁ v f x - parisiStepOp α₂ v f x -
        (1 / 2 : ℝ) * (α₁ - α₂) * v * (deriv f x) ^ 2| ≤
      ((1 / 2 : ℝ) * parisiCovBound V * (M + 7) * Real.sqrt V + parisiMomConst V 1) *
        |α₁ - α₂| * (v * Real.sqrt v) := by
  let F : ℝ → ℝ := fun w ↦
    parisiStepOp α₁ w f x - parisiStepOp α₂ w f x -
      (1 / 2 : ℝ) * (α₁ - α₂) * w * (deriv f x) ^ 2
  let D : ℝ → ℝ := fun w ↦
    (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₁ w f)) x +
        α₁ * (deriv (parisiStepOp α₁ w f) x) ^ 2) -
      (1 / 2 : ℝ) * (deriv (deriv (parisiStepOp α₂ w f)) x +
        α₂ * (deriv (parisiStepOp α₂ w f) x) ^ 2) -
      (1 / 2 : ℝ) * (α₁ - α₂) * (deriv f x) ^ 2
  have hderiv : ∀ w ∈ Set.Icc (0 : ℝ) v, HasDerivWithinAt F (D w) (Set.Icc 0 v) w := by
    intro w hw
    have hsub : Set.Icc (0 : ℝ) v ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
    have hd1 := (hasDerivWithinAt_parisiStepOp_var hα₁0 hα₁1 hf hw.1 x).mono hsub
    have hd2 := (hasDerivWithinAt_parisiStepOp_var hα₂0 hα₂1 hf hw.1 x).mono hsub
    have hd3 := ((hasDerivAt_id w).const_mul ((1 / 2 : ℝ) * (α₁ - α₂))).mul_const
      ((deriv f x) ^ 2) |>.hasDerivWithinAt (s := Set.Icc 0 v)
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    dsimp only [D]; ring
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2.continuous
  have hf2_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      ((contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff).2.2).2.2
  have hf2_cont : Continuous (deriv (deriv f)) := hf2_cd.continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  let C : ℝ := ((1 / 2 : ℝ) * parisiCovBound V * (M + 7) * Real.sqrt V + parisiMomConst V 1) *
    |α₁ - α₂| * Real.sqrt v
  have hbd : ∀ w ∈ Set.Icc (0 : ℝ) v, ‖D w‖ ≤ C := fun w hw ↦ by
    have hwV : w ≤ V := hw.2.trans hvV
    let g₁ := parisiStepOp α₁ w f
    let g₂ := parisiStepOp α₂ w f
    have hg₁1 : deriv g₁ x = tiltStep α₁ w f (deriv f) x := by
      dsimp only [g₁]; rw [tiltStep_def]
      exact (hasDerivAt_parisiStepOp_of_bounds hα₁0 hf x).deriv
    have hg₂1 : deriv g₂ x = tiltStep α₂ w f (deriv f) x := by
      dsimp only [g₂]; rw [tiltStep_def]
      exact (hasDerivAt_parisiStepOp_of_bounds hα₂0 hf x).deriv
    have hg₁2 : deriv (deriv g₁) x = tiltStep α₁ w f (deriv (deriv f)) x +
        α₁ * (tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
          (tiltStep α₁ w f (deriv f) x) ^ 2) := by
      dsimp only [g₁]
      rw [(hasDerivAt_deriv_parisiStepOp_of_bounds hα₁0 hf x).deriv, parisiTiltCov_def,
        tiltStep_def, tiltStep_def, tiltStep_def, sq]
      congr 2; congr 1; congr 1; ext z; ring
    have hg₂2 : deriv (deriv g₂) x = tiltStep α₂ w f (deriv (deriv f)) x +
        α₂ * (tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x -
          (tiltStep α₂ w f (deriv f) x) ^ 2) := by
      dsimp only [g₂]
      rw [(hasDerivAt_deriv_parisiStepOp_of_bounds hα₂0 hf x).deriv, parisiTiltCov_def,
        tiltStep_def, tiltStep_def, tiltStep_def, sq]
      congr 2; congr 1; congr 1; ext z; ring
    have hdlip1 : ∀ a b, |deriv f a - deriv f b| ≤ 1 * |a - b| := fun a b ↦
      (hf.deriv_lipschitz_one a b).trans_eq (one_mul _).symm
    have hd2_diff : |deriv (deriv g₁) x - deriv (deriv g₂) x| ≤
        parisiCovBound V * (M + 5) * |α₁ - α₂| * w := by
      have hA : |tiltStep α₁ w f (deriv (deriv f)) x -
            tiltStep α₂ w f (deriv (deriv f)) x| ≤
          parisiCovBound V * M * |α₁ - α₂| * w :=
        abs_tiltStep_alpha_sub_le hα₁0 hα₁1 hα₂0 hα₂1 hw.1 hwV hM zero_le_one
          hf.lipschitz_one (hf.deriv2_lipschitz hM) hf2_bd x
      have hB1 : |tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
            tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x| ≤
          parisiCovBound V * 2 * |α₁ - α₂| * w :=
        abs_tiltStep_alpha_sub_le hα₁0 hα₁1 hα₂0 hα₂1 hw.1 hwV zero_le_two zero_le_one
          hf.lipschitz_one (fun a b ↦ by
            have h1 := hf.deriv_lipschitz_one a b
            have ha := hf.abs_deriv_le_one a
            have hb := hf.abs_deriv_le_one b
            rw [show deriv f a ^ 2 - deriv f b ^ 2 =
              (deriv f a + deriv f b) * (deriv f a - deriv f b) by ring, abs_mul]
            calc |deriv f a + deriv f b| * |deriv f a - deriv f b|
                ≤ (|deriv f a| + |deriv f b|) * |a - b| :=
                  mul_le_mul (abs_add_le _ _) h1 (abs_nonneg _) (by positivity)
              _ ≤ 2 * |a - b| := by gcongr; linarith)
          (fun y ↦ by
            rw [abs_sq, sq_le_one_iff_abs_le_one]; exact hf.abs_deriv_le_one y) x
      have hB2 : |tiltStep α₁ w f (deriv f) x - tiltStep α₂ w f (deriv f) x| ≤
          parisiCovBound V * 1 * |α₁ - α₂| * w :=
        abs_tiltStep_alpha_sub_le hα₁0 hα₁1 hα₂0 hα₂1 hw.1 hwV zero_le_one zero_le_one
          hf.lipschitz_one hdlip1 hf.abs_deriv_le_one x
      have hT1_bd : |tiltStep α₁ w f (deriv f) x| ≤ 1 :=
        abs_tiltStep_le hf.lipschitz_one hf1_cont zero_le_one hf.abs_deriv_le_one x
      have hT2_bd : |tiltStep α₂ w f (deriv f) x| ≤ 1 :=
        abs_tiltStep_le hf.lipschitz_one hf1_cont zero_le_one hf.abs_deriv_le_one x
      have hsq_diff :
          |(tiltStep α₁ w f (deriv f) x) ^ 2 - (tiltStep α₂ w f (deriv f) x) ^ 2| ≤
            2 * parisiCovBound V * |α₁ - α₂| * w := by
        rw [show tiltStep α₁ w f (deriv f) x ^ 2 - tiltStep α₂ w f (deriv f) x ^ 2 =
          (tiltStep α₁ w f (deriv f) x + tiltStep α₂ w f (deriv f) x) *
            (tiltStep α₁ w f (deriv f) x - tiltStep α₂ w f (deriv f) x) by ring, abs_mul]
        calc |tiltStep α₁ w f (deriv f) x + tiltStep α₂ w f (deriv f) x| *
              |tiltStep α₁ w f (deriv f) x - tiltStep α₂ w f (deriv f) x|
            ≤ 2 * (parisiCovBound V * 1 * |α₁ - α₂| * w) :=
              mul_le_mul ((abs_add_le _ _).trans (by linarith)) hB2 (abs_nonneg _) zero_le_two
          _ = 2 * parisiCovBound V * |α₁ - α₂| * w := by ring
      have hcov1 : |tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
            (tiltStep α₁ w f (deriv f) x) ^ 2| ≤ parisiCovBound V * w := by
        let D1 : ℝ → ℝ := fun z ↦ deriv f (x + z * Real.sqrt w)
        have hD1_m : AEStronglyMeasurable D1 (gaussianReal 0 1) :=
          (hf1_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable
        have hD1_lip : ∀ z₁ z₂, |D1 z₁ - D1 z₂| ≤ 1 * Real.sqrt w * |z₁ - z₂| :=
          fun z₁ z₂ ↦ by
            calc |D1 z₁ - D1 z₂|
                ≤ |(x + z₁ * Real.sqrt w) - (x + z₂ * Real.sqrt w)| :=
                  hf.deriv_lipschitz_one _ _
              _ = 1 * Real.sqrt w * |z₁ - z₂| := by
                  rw [show (x + z₁ * Real.sqrt w) - (x + z₂ * Real.sqrt w) =
                    (z₁ - z₂) * Real.sqrt w by ring, abs_mul,
                    abs_of_nonneg (Real.sqrt_nonneg w)]
                  ring
        have hcov := abs_parisiTiltCov_le_of_lip hα₁0 hα₁1 hw.1 hwV hf.lipschitz_one x
          hD1_m hD1_m (C₁ := 1) (C₂ := 1) (k₁ := 0) (k₂ := 0)
          (fun z ↦ by simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt w)])
          (fun z ↦ by simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt w)])
          zero_le_one zero_le_one hD1_lip hD1_lip
        have heqD : tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x =
            parisiTiltExpect α₁ w f x (fun z ↦ D1 z * D1 z) := by
          rw [tiltStep_def]; congr 1; ext z; dsimp only [D1]; ring
        rw [← parisiCovBound_def, mul_one, mul_one, parisiTiltCov_def, ← heqD,
          ← tiltStep_def] at hcov
        simpa [D1, sq] using hcov
      have hcov_diff : |(tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
              (tiltStep α₁ w f (deriv f) x) ^ 2) -
            (tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x -
              (tiltStep α₂ w f (deriv f) x) ^ 2)| ≤
          4 * parisiCovBound V * |α₁ - α₂| * w := by
        have heq : (tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
              (tiltStep α₁ w f (deriv f) x) ^ 2) -
            (tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x -
              (tiltStep α₂ w f (deriv f) x) ^ 2) =
            (tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
              tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x) -
            ((tiltStep α₁ w f (deriv f) x) ^ 2 - (tiltStep α₂ w f (deriv f) x) ^ 2) := by ring
        rw [heq]
        exact (abs_sub _ _).trans (by linarith [hB1, hsq_diff])
      rw [hg₁2, hg₂2]
      set C₁ := tiltStep α₁ w f (fun y ↦ (deriv f y) ^ 2) x -
        (tiltStep α₁ w f (deriv f) x) ^ 2
      set C₂ := tiltStep α₂ w f (fun y ↦ (deriv f y) ^ 2) x -
        (tiltStep α₂ w f (deriv f) x) ^ 2
      have hsplit : (tiltStep α₁ w f (deriv (deriv f)) x + α₁ * C₁) -
            (tiltStep α₂ w f (deriv (deriv f)) x + α₂ * C₂) =
          (tiltStep α₁ w f (deriv (deriv f)) x - tiltStep α₂ w f (deriv (deriv f)) x) +
            ((α₁ - α₂) * C₁ + α₂ * (C₁ - C₂)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      have h2 : |(α₁ - α₂) * C₁ + α₂ * (C₁ - C₂)| ≤
          5 * parisiCovBound V * |α₁ - α₂| * w := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hα₂0]
        calc |α₁ - α₂| * |C₁| + α₂ * |C₁ - C₂|
            ≤ |α₁ - α₂| * (parisiCovBound V * w) +
                1 * (4 * parisiCovBound V * |α₁ - α₂| * w) :=
              add_le_add (mul_le_mul_of_nonneg_left hcov1 (abs_nonneg _))
                (mul_le_mul hα₂1 hcov_diff (abs_nonneg _) zero_le_one)
          _ = 5 * parisiCovBound V * |α₁ - α₂| * w := by ring
      linarith [hA, h2]
    have hd1_diff : |deriv g₁ x - deriv g₂ x| ≤ parisiCovBound V * |α₁ - α₂| * w := by
      rw [hg₁1, hg₂1]
      simpa using abs_tiltStep_alpha_sub_le hα₁0 hα₁1 hα₂0 hα₂1 hw.1 hwV zero_le_one
        zero_le_one hf.lipschitz_one hdlip1 hf.abs_deriv_le_one x
    have hg₁_bd : |deriv g₁ x| ≤ 1 := by
      rw [hg₁1]; exact abs_tiltStep_le hf.lipschitz_one hf1_cont zero_le_one hf.abs_deriv_le_one x
    have hg₂_bd : |deriv g₂ x| ≤ 1 := by
      rw [hg₂1]; exact abs_tiltStep_le hf.lipschitz_one hf1_cont zero_le_one hf.abs_deriv_le_one x
    have hdrift : |deriv g₂ x - deriv f x| ≤ parisiMomConst V 1 * Real.sqrt w := by
      rw [hg₂1, tiltStep_def]
      let γ : Measure ℝ := gaussianReal 0 1
      have h1 : parisiTiltExpect α₂ w f x (fun z ↦ deriv f (x + z * Real.sqrt w)) - deriv f x =
          parisiTiltExpect α₂ w f x (fun z ↦ deriv f (x + z * Real.sqrt w) - deriv f x) := by
        rw [parisiTiltExpect_def, parisiTiltExpect_def]
        have h_meas : AEStronglyMeasurable (fun z ↦ deriv f (x + z * Real.sqrt w)) γ :=
          (hf1_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).aestronglyMeasurable
        have hi : Integrable (fun z ↦
            Real.exp (α₂ * f (x + z * Real.sqrt w)) * deriv f (x + z * Real.sqrt w)) γ :=
          integrable_exp_alpha_step_mul_pow hf.lipschitz_one x h_meas (C := 1) (k := 0) fun z ↦ by
            simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt w)]
        have hic := (integrable_exp_alpha_step hf.lipschitz_one x (α := α₂) (v := w)).const_mul
          (deriv f x)
        have heq : (fun z ↦ Real.exp (α₂ * f (x + z * Real.sqrt w)) *
              (deriv f (x + z * Real.sqrt w) - deriv f x)) =
            fun z ↦ Real.exp (α₂ * f (x + z * Real.sqrt w)) * deriv f (x + z * Real.sqrt w) -
              deriv f x * Real.exp (α₂ * f (x + z * Real.sqrt w)) := by ext z; ring
        have hsub := integral_sub hi hic
        rw [heq, hsub, integral_const_mul, ← parisiTiltZ_def, mul_sub,
          mul_left_comm (parisiTiltZ α₂ w f x)⁻¹ (deriv f x) (parisiTiltZ α₂ w f x),
          inv_mul_cancel₀ (parisiTiltZ_pos hf.lipschitz_one x).ne', mul_one]
      rw [h1, parisiTiltExpect_def, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (parisiTiltZ_pos hf.lipschitz_one x).le)]
      have h_int_bd : |∫ z, Real.exp (α₂ * f (x + z * Real.sqrt w)) *
            (deriv f (x + z * Real.sqrt w) - deriv f x) ∂γ| ≤
          Real.sqrt w * ∫ z, Real.exp (α₂ * f (x + z * Real.sqrt w)) * |z| ∂γ := by
        have h_diff_meas : AEStronglyMeasurable
            (fun z ↦ deriv f (x + z * Real.sqrt w) - deriv f x) γ :=
          ((hf1_cont.comp (continuous_const.add
            (continuous_id.mul continuous_const))).sub continuous_const).aestronglyMeasurable
        have hint_diff : Integrable (fun z ↦
            Real.exp (α₂ * f (x + z * Real.sqrt w)) *
              (deriv f (x + z * Real.sqrt w) - deriv f x)) γ :=
          integrable_exp_alpha_step_mul_pow hf.lipschitz_one x h_diff_meas (C := 2) (k := 0)
            fun z ↦ by
              simp only [pow_zero]
              exact (abs_sub _ _).trans (by
                linarith [hf.abs_deriv_le_one (x + z * Real.sqrt w), hf.abs_deriv_le_one x])
        have hint_rhs : Integrable (fun z ↦
            Real.sqrt w * (Real.exp (α₂ * f (x + z * Real.sqrt w)) * |z|)) γ :=
          ((integrable_mul_exp_alpha_step (α := α₂) (v := w) hf.lipschitz_one x 1).congr
            (ae_of_all _ fun z ↦ by dsimp only; rw [pow_one])).const_mul (Real.sqrt w)
        rw [← integral_const_mul]
        refine (abs_integral_le_integral_abs).trans (integral_mono hint_diff.abs hint_rhs
          fun z ↦ by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hd := hf.deriv_lipschitz_one (x + z * Real.sqrt w) x
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg w)] at hd
            calc Real.exp (α₂ * f (x + z * Real.sqrt w)) *
                  |deriv f (x + z * Real.sqrt w) - deriv f x|
                ≤ Real.exp (α₂ * f (x + z * Real.sqrt w)) * (|z| * Real.sqrt w) :=
                  mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
              _ = Real.sqrt w * (Real.exp (α₂ * f (x + z * Real.sqrt w)) * |z|) := by ring)
      have hm := parisiTiltExpect_abs_mul_le hα₂0 hα₂1 hw.1 hwV hf.lipschitz_one x
      rw [parisiTiltExpect_def] at hm
      calc (parisiTiltZ α₂ w f x)⁻¹ *
            |∫ z, Real.exp (α₂ * f (x + z * Real.sqrt w)) *
              (deriv f (x + z * Real.sqrt w) - deriv f x) ∂γ|
          ≤ (parisiTiltZ α₂ w f x)⁻¹ *
              (Real.sqrt w * ∫ z, Real.exp (α₂ * f (x + z * Real.sqrt w)) * |z| ∂γ) :=
            mul_le_mul_of_nonneg_left h_int_bd (inv_nonneg.mpr
              (parisiTiltZ_pos hf.lipschitz_one x).le)
        _ = Real.sqrt w * ((parisiTiltZ α₂ w f x)⁻¹ *
              ∫ z, Real.exp (α₂ * f (x + z * Real.sqrt w)) * |z| ∂γ) := by ring
        _ ≤ Real.sqrt w * parisiMomConst V 1 :=
            mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg w)
        _ = parisiMomConst V 1 * Real.sqrt w := by ring
    have hsplitD : D w =
        (1 / 2 : ℝ) * (deriv (deriv g₁) x - deriv (deriv g₂) x) +
          (1 / 2 : ℝ) * α₁ * (deriv g₁ x ^ 2 - deriv g₂ x ^ 2) +
          (1 / 2 : ℝ) * (α₁ - α₂) * (deriv g₂ x ^ 2 - deriv f x ^ 2) := by
      dsimp only [D, g₁, g₂]; ring
    rw [Real.norm_eq_abs, hsplitD]
    have ht1 : |(1 / 2 : ℝ) * (deriv (deriv g₁) x - deriv (deriv g₂) x)| ≤
        (1 / 2 : ℝ) * parisiCovBound V * (M + 5) * |α₁ - α₂| * w := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith
    have ht2 : |(1 / 2 : ℝ) * α₁ * (deriv g₁ x ^ 2 - deriv g₂ x ^ 2)| ≤
        parisiCovBound V * |α₁ - α₂| * w := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hα₁0]
      have hsq : |deriv g₁ x ^ 2 - deriv g₂ x ^ 2| ≤
          2 * parisiCovBound V * |α₁ - α₂| * w := by
        rw [show deriv g₁ x ^ 2 - deriv g₂ x ^ 2 =
          (deriv g₁ x + deriv g₂ x) * (deriv g₁ x - deriv g₂ x) by ring, abs_mul]
        calc |deriv g₁ x + deriv g₂ x| * |deriv g₁ x - deriv g₂ x|
            ≤ 2 * (parisiCovBound V * |α₁ - α₂| * w) :=
              mul_le_mul ((abs_add_le _ _).trans (by linarith)) hd1_diff
                (abs_nonneg _) zero_le_two
          _ = 2 * parisiCovBound V * |α₁ - α₂| * w := by ring
      calc (1 / 2 : ℝ) * α₁ * |deriv g₁ x ^ 2 - deriv g₂ x ^ 2|
          ≤ (1 / 2 : ℝ) * 1 * (2 * parisiCovBound V * |α₁ - α₂| * w) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα₁1 (by norm_num)) hsq
              (abs_nonneg _) (by norm_num)
        _ = parisiCovBound V * |α₁ - α₂| * w := by ring
    have ht3 : |(1 / 2 : ℝ) * (α₁ - α₂) * (deriv g₂ x ^ 2 - deriv f x ^ 2)| ≤
        parisiMomConst V 1 * |α₁ - α₂| * Real.sqrt w := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
      have hsq : |deriv g₂ x ^ 2 - deriv f x ^ 2| ≤ 2 * (parisiMomConst V 1 * Real.sqrt w) := by
        rw [show deriv g₂ x ^ 2 - deriv f x ^ 2 =
          (deriv g₂ x + deriv f x) * (deriv g₂ x - deriv f x) by ring, abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hf.abs_deriv_le_one x])) hdrift
          (abs_nonneg _) zero_le_two
      calc (1 / 2 : ℝ) * |α₁ - α₂| * |deriv g₂ x ^ 2 - deriv f x ^ 2|
          ≤ (1 / 2 : ℝ) * |α₁ - α₂| * (2 * (parisiMomConst V 1 * Real.sqrt w)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = parisiMomConst V 1 * |α₁ - α₂| * Real.sqrt w := by ring
    have hw_sq : w ≤ Real.sqrt V * Real.sqrt w := by
      have h1 : Real.sqrt w ≤ Real.sqrt V := Real.sqrt_le_sqrt hwV
      calc w = Real.sqrt w * Real.sqrt w := (Real.mul_self_sqrt hw.1).symm
        _ ≤ Real.sqrt V * Real.sqrt w := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg w)
    have hw_le_v : Real.sqrt w ≤ Real.sqrt v := Real.sqrt_le_sqrt hw.2
    have hsum12 : (1 / 2 : ℝ) * parisiCovBound V * (M + 5) * |α₁ - α₂| * w +
          parisiCovBound V * |α₁ - α₂| * w =
        (1 / 2 : ℝ) * parisiCovBound V * (M + 7) * |α₁ - α₂| * w := by ring
    have hV0 : 0 ≤ V := hv0.trans hvV
    have hmom0 : 0 ≤ parisiMomConst V 1 := parisiMomConst_nonneg V 1
    have hcb0 : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
    calc |(1 / 2 : ℝ) * (deriv (deriv g₁) x - deriv (deriv g₂) x) +
            (1 / 2 : ℝ) * α₁ * (deriv g₁ x ^ 2 - deriv g₂ x ^ 2) +
            (1 / 2 : ℝ) * (α₁ - α₂) * (deriv g₂ x ^ 2 - deriv f x ^ 2)|
        ≤ |(1 / 2 : ℝ) * (deriv (deriv g₁) x - deriv (deriv g₂) x)| +
            |(1 / 2 : ℝ) * α₁ * (deriv g₁ x ^ 2 - deriv g₂ x ^ 2)| +
            |(1 / 2 : ℝ) * (α₁ - α₂) * (deriv g₂ x ^ 2 - deriv f x ^ 2)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (1 / 2 : ℝ) * parisiCovBound V * (M + 7) * |α₁ - α₂| * w +
            parisiMomConst V 1 * |α₁ - α₂| * Real.sqrt w :=
          by linarith [ht1, ht2, ht3, hsum12]
      _ ≤ (1 / 2 : ℝ) * parisiCovBound V * (M + 7) * |α₁ - α₂| *
              (Real.sqrt V * Real.sqrt w) +
            parisiMomConst V 1 * |α₁ - α₂| * Real.sqrt w := by gcongr
      _ = ((1 / 2 : ℝ) * parisiCovBound V * (M + 7) * Real.sqrt V + parisiMomConst V 1) *
            |α₁ - α₂| * Real.sqrt w := by ring
      _ ≤ C := by dsimp only [C]; gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc 0 v)
    (Set.left_mem_Icc.mpr hv0) (Set.right_mem_Icc.mpr hv0)
  have hF0 : F 0 = 0 := by
    dsimp only [F]; rw [parisiStepOp_zero_var, parisiStepOp_zero_var]; ring
  rw [hF0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv0] at hmvt
  exact hmvt.trans_eq (by dsimp only [C]; ring)

end ParisiStepAlphaVar

end ProbabilityTheory
