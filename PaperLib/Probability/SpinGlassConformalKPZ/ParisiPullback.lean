module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiDerivative

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Iterated Tilted Pullback and Abel Summation for `parisiDyadicDt`

Defines the iterated tilted Markov transition pullback `parisiTiltPullback` along the dyadic
mesh, proves linearity, positivity, sup-norm contraction, and Lipschitz-derivative bounds, and
establishes the exact Abel summation identity `parisiDyadicDt_abel_sum`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiTiltPullback

/-- Iterated tilted Markov transition pullback `(T_r ∘ T_{r+1} ∘ ... ∘ T_{r+k-1}) φ` along the
level-`n` dyadic mesh (`r + k ≤ 2 ^ n`). -/
noncomputable def parisiTiltPullback (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r : ℕ) :
    ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, φ => φ
  | k + 1, φ =>
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let f := parisiDyadicBackward β ζ n (2 ^ n - (r + 1))
    tiltStep α v f (parisiTiltPullback β ζ n (r + 1) k φ)

lemma parisiTiltPullback_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r : ℕ) (φ : ℝ → ℝ) :
    parisiTiltPullback β ζ n r 0 φ = φ := rfl

lemma parisiTiltPullback_succ_left (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ) (φ : ℝ → ℝ) :
    parisiTiltPullback β ζ n r (k + 1) φ =
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      tiltStep (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
        (parisiDyadicBackward β ζ n (2 ^ n - (r + 1)))
        (parisiTiltPullback β ζ n (r + 1) k φ) := rfl

lemma parisiTiltPullback_succ_right (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ) (φ : ℝ → ℝ) :
    parisiTiltPullback β ζ n r (k + 1) φ =
      parisiTiltPullback β ζ n r k (tiltStep
        (parisiCDF ζ (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n))
        (pSpinCovDeriv β (((r + k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n))
        (parisiDyadicBackward β ζ n (2 ^ n - (r + k + 1))) φ) := by
  induction k generalizing r with
  | zero => simp [parisiTiltPullback_succ_left, parisiTiltPullback_zero]
  | succ k ih =>
    rw [parisiTiltPullback_succ_left, ih (r + 1)]
    simp only [Nat.add_assoc, show 1 + k = k + 1 by ring]
    rfl

lemma parisiTiltPullback_one (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ) (x : ℝ) :
    parisiTiltPullback β ζ n r k (fun _ ↦ 1) x = 1 := by
  induction k generalizing r x with
  | zero => rfl
  | succ k ih =>
    rw [parisiTiltPullback_succ_left]
    have hfun : parisiTiltPullback β ζ n (r + 1) k (fun _ ↦ 1) = fun _ ↦ 1 :=
      funext fun y ↦ ih (r + 1) y
    rw [hfun]
    exact tiltStep_one (parisiDyadicBackward_lipschitz_one β ζ n (2 ^ n - (r + 1))) x

lemma parisiTiltPullback_nonneg (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y) (x : ℝ) :
    0 ≤ parisiTiltPullback β ζ n r k φ x := by
  induction k generalizing r x with
  | zero => exact hφ x
  | succ k ih =>
    rw [parisiTiltPullback_succ_left]
    exact tiltStep_nonneg (parisiDyadicBackward_lipschitz_one β ζ n (2 ^ n - (r + 1)))
      (ih (r + 1)) x

private lemma continuous_and_abs_parisiTiltPullback_le (β : ℕ → ℝ) (ζ : ParisiMeasure)
    (n r k : ℕ) {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : 0 ≤ B)
    (hφb : ∀ y, |φ y| ≤ B) :
    Continuous (parisiTiltPullback β ζ n r k φ) ∧
      ∀ y, |parisiTiltPullback β ζ n r k φ y| ≤ B := by
  induction k generalizing r with
  | zero => exact ⟨hφc, hφb⟩
  | succ k ih =>
    obtain ⟨ihc, ihb⟩ := ih (r + 1)
    have hc : Continuous (parisiTiltPullback β ζ n r (k + 1) φ) := by
      rw [show parisiTiltPullback β ζ n r (k + 1) φ =
        tiltStep (parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))
          (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))
          (parisiDyadicBackward β ζ n (2 ^ n - (r + 1)))
          (parisiTiltPullback β ζ n (r + 1) k φ) from rfl]
      exact continuous_tiltStep (parisiDyadicBackward_lipschitz_one β ζ n _) ihc ihb
    refine ⟨hc, fun y ↦ ?_⟩
    rw [parisiTiltPullback_succ_left]
    exact abs_tiltStep_le (parisiDyadicBackward_lipschitz_one β ζ n (2 ^ n - (r + 1)))
      ihc hB ihb y

lemma continuous_parisiTiltPullback (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : 0 ≤ B) (hφb : ∀ y, |φ y| ≤ B) :
    Continuous (parisiTiltPullback β ζ n r k φ) :=
  (continuous_and_abs_parisiTiltPullback_le β ζ n r k hφc hB hφb).1

lemma abs_parisiTiltPullback_le (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ : ℝ → ℝ} (hφc : Continuous φ) {B : ℝ} (hB : 0 ≤ B) (hφb : ∀ y, |φ y| ≤ B) (x : ℝ) :
    |parisiTiltPullback β ζ n r k φ x| ≤ B :=
  (continuous_and_abs_parisiTiltPullback_le β ζ n r k hφc hB hφb).2 x

lemma parisiTiltPullback_add (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂) (x : ℝ) :
    parisiTiltPullback β ζ n r k (fun y ↦ φ₁ y + φ₂ y) x =
      parisiTiltPullback β ζ n r k φ₁ x + parisiTiltPullback β ζ n r k φ₂ x := by
  induction k generalizing r x with
  | zero => rfl
  | succ k ih =>
    rw [parisiTiltPullback_succ_left, parisiTiltPullback_succ_left, parisiTiltPullback_succ_left]
    have hfun : parisiTiltPullback β ζ n (r + 1) k (fun y ↦ φ₁ y + φ₂ y) = fun y ↦
        parisiTiltPullback β ζ n (r + 1) k φ₁ y + parisiTiltPullback β ζ n (r + 1) k φ₂ y :=
      funext fun y ↦ ih (r + 1) y
    rw [hfun]
    exact tiltStep_add (parisiDyadicBackward_lipschitz_one β ζ n _)
      (continuous_parisiTiltPullback β ζ n (r + 1) k hφ₁c hB₁ hφ₁b)
      (continuous_parisiTiltPullback β ζ n (r + 1) k hφ₂c hB₂ hφ₂b)
      (fun y ↦ abs_parisiTiltPullback_le β ζ n (r + 1) k hφ₁c hB₁ hφ₁b y)
      (fun y ↦ abs_parisiTiltPullback_le β ζ n (r + 1) k hφ₂c hB₂ hφ₂b y) x

lemma parisiTiltPullback_const_mul (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    (c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    parisiTiltPullback β ζ n r k (fun y ↦ c * φ y) x =
      c * parisiTiltPullback β ζ n r k φ x := by
  induction k generalizing r x with
  | zero => rfl
  | succ k ih =>
    rw [parisiTiltPullback_succ_left, parisiTiltPullback_succ_left]
    have hfun : parisiTiltPullback β ζ n (r + 1) k (fun y ↦ c * φ y) = fun y ↦
        c * parisiTiltPullback β ζ n (r + 1) k φ y := funext fun y ↦ ih (r + 1) y
    rw [hfun]
    exact tiltStep_const_mul _ c _ x

lemma parisiTiltPullback_sub (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂) (x : ℝ) :
    parisiTiltPullback β ζ n r k (fun y ↦ φ₁ y - φ₂ y) x =
      parisiTiltPullback β ζ n r k φ₁ x - parisiTiltPullback β ζ n r k φ₂ x := by
  have heq : (fun y ↦ φ₁ y - φ₂ y) = fun y ↦ φ₁ y + (-1) * φ₂ y := by ext y; ring
  have hadd := parisiTiltPullback_add β ζ n r k hφ₁c (continuous_const.mul hφ₂c) hB₁ hB₂ hφ₁b
    (φ₂ := fun y ↦ (-1) * φ₂ y)
    (fun y ↦ by rw [abs_mul, abs_neg, abs_one, one_mul]; exact hφ₂b y) x
  rw [heq, hadd, parisiTiltPullback_const_mul]
  ring

lemma abs_parisiTiltPullback_sub_le (β : ℕ → ℝ) (ζ : ParisiMeasure) (n r k : ℕ)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁c : Continuous φ₁) (hφ₂c : Continuous φ₂) {B₁ B₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hφ₁b : ∀ y, |φ₁ y| ≤ B₁) (hφ₂b : ∀ y, |φ₂ y| ≤ B₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hsub : ∀ y, |φ₁ y - φ₂ y| ≤ ε) (x : ℝ) :
    |parisiTiltPullback β ζ n r k φ₁ x - parisiTiltPullback β ζ n r k φ₂ x| ≤ ε := by
  rw [← parisiTiltPullback_sub β ζ n r k hφ₁c hφ₂c hB₁ hB₂ hφ₁b hφ₂b x]
  exact abs_parisiTiltPullback_le β ζ n r k (hφ₁c.sub hφ₂c) hε hsub x

lemma abs_deriv_parisiTiltPullback_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n r k : ℕ) (hrk : r + k ≤ 2 ^ n)
    {φ : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ1_cont : Continuous (deriv φ))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hφ_bd : ∀ y, |φ y| ≤ B₀) (hφ1_bd : ∀ y, |deriv φ y| ≤ B₁) (x : ℝ) :
    Differentiable ℝ (parisiTiltPullback β ζ n r k φ) ∧
      Continuous (deriv (parisiTiltPullback β ζ n r k φ)) ∧
      |deriv (parisiTiltPullback β ζ n r k φ) x| ≤
        Real.exp (parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) * B₁ := by
  let V := pSpinCovDeriv β 1
  have hrec : ∀ k r, r + k ≤ 2 ^ n →
      Differentiable ℝ (parisiTiltPullback β ζ n r k φ) ∧
      Continuous (deriv (parisiTiltPullback β ζ n r k φ)) ∧
      ∀ y, |deriv (parisiTiltPullback β ζ n r k φ) y| ≤
        Real.exp (parisiCovBound V *
          (pSpinCovDeriv β (((r + k : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) * B₁ := by
    intro j
    induction j with
    | zero =>
      intro s _
      refine ⟨hφ_diff, hφ1_cont, fun y ↦ ?_⟩
      simpa [parisiTiltPullback_zero] using hφ1_bd y
    | succ j ih =>
      intro s hsj
      obtain ⟨ih_diff, ih_cont, ih_bd⟩ := ih (s + 1) (by omega)
      let qS : ℝ := (s : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α := parisiCDF ζ qS
      let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qS
      let f := parisiDyadicBackward β ζ n (2 ^ n - (s + 1))
      have hqS0 : 0 ≤ qS := by positivity
      have hqLe : qS ≤ qNext := by dsimp only [qS, qNext]; gcongr; exact_mod_cast Nat.le_succ s
      have hqNext1 : qNext ≤ 1 := by
        dsimp only [qNext]; rw [div_le_one (by positivity)]
        exact_mod_cast (by omega : s + 1 ≤ 2 ^ n)
      have hv0 : 0 ≤ v := sub_nonneg.mpr
        (monotoneOn_pSpinCovDeriv hβ ⟨hqS0, hqLe.trans hqNext1⟩ ⟨hqS0.trans hqLe, hqNext1⟩ hqLe)
      have hvV : v ≤ V := by
        have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqS0.trans hqLe, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
          hqNext1
        linarith [pSpinCovDeriv_nonneg hqS0 (β := β)]
      have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (s + 1)) (Nat.sub_le _ _)
      have hψ_bd : ∀ y, |parisiTiltPullback β ζ n (s + 1) j φ y| ≤ B₀ := fun y ↦
        abs_parisiTiltPullback_le β ζ n (s + 1) j hφ_diff.continuous hB₀ hφ_bd y
      let K := Real.exp (parisiCovBound V *
        (pSpinCovDeriv β (((s + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))) * B₁
      have hK0 : 0 ≤ K := by positivity
      have hdiff_s : Differentiable ℝ (parisiTiltPullback β ζ n s (j + 1) φ) := fun y ↦ by
        rw [parisiTiltPullback_succ_left]
        have hf1_cont : Continuous (deriv f) :=
          ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
        exact (hasDerivAt_tiltStep_x hfb.lipschitz_one (hfb.contDiff.differentiable (by decide))
          hf1_cont hfb.abs_deriv_le_one ih_diff ih_cont hψ_bd ih_bd y).differentiableAt
      have hcont_s : Continuous (deriv (parisiTiltPullback β ζ n s (j + 1) φ)) := by
        rw [show parisiTiltPullback β ζ n s (j + 1) φ =
          tiltStep α v f (parisiTiltPullback β ζ n (s + 1) j φ) from rfl]
        exact continuous_deriv_tiltStep hfb ih_diff ih_cont hψ_bd ih_bd
      refine ⟨hdiff_s, hcont_s, fun y ↦ ?_⟩
      have hd_step := abs_deriv_tiltStep_le (parisiCDF_nonnegGen ζ qS) (parisiCDF_le_oneGen ζ qS)
        hv0 hvV hfb ih_diff ih_cont hB₀ hK0 hψ_bd ih_bd y
      have hcb_nn : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
      have hexp1 : 1 + parisiCovBound V * v ≤ Real.exp (parisiCovBound V * v) := by
        linarith [Real.add_one_le_exp (parisiCovBound V * v)]
      calc |deriv (parisiTiltPullback β ζ n s (j + 1) φ) y|
          ≤ (1 + parisiCovBound V * v) * K := hd_step
        _ ≤ Real.exp (parisiCovBound V * v) * K := mul_le_mul_of_nonneg_right hexp1 hK0
        _ = Real.exp (parisiCovBound V *
              (pSpinCovDeriv β (((s + (j + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n))) * B₁ := by
            dsimp only [K, v, qNext, qS]
            rw [← mul_assoc, ← Real.exp_add]
            congr 2
            rw [show s + (j + 1) = s + 1 + j by ring]
            ring
  obtain ⟨hd, hc, hb⟩ := hrec k r hrk
  exact ⟨hd, hc, hb x⟩

end ParisiTiltPullback

section ParisiAbelSummation

/-- Energy-like second-derivative plus CDF-weighted squared-derivative term at dyadic step `s`. -/
noncomputable def parisiEnergyTerm (β : ℕ → ℝ) (ζ : ParisiMeasure) (n s : ℕ)
    (y : ℝ) : ℝ :=
  let g := parisiDyadicBackward β ζ n (2 ^ n - s)
  deriv (deriv g) y + parisiCDF ζ ((s : ℝ) / (2 : ℝ) ^ n) * (deriv g y) ^ 2

lemma continuous_parisiEnergyTerm {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n s : ℕ) :
    Continuous (parisiEnergyTerm β ζ n s) := by
  have hg := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - s) (Nat.sub_le _ _)
  have hg1 : Continuous (deriv (parisiDyadicBackward β ζ n (2 ^ n - s))) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hg.contDiff).2.2.continuous
  have hg2 : Continuous (deriv (deriv (parisiDyadicBackward β ζ n (2 ^ n - s)))) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      ((contDiff_succ_iff_deriv (n := 2)).mp hg.contDiff).2.2).2.2.continuous
  exact hg2.add (continuous_const.mul (hg1.pow 2))

lemma abs_parisiEnergyTerm_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n s : ℕ) (y : ℝ) :
    |parisiEnergyTerm β ζ n s y| ≤ 1 := by
  have hg := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - s) (Nat.sub_le _ _)
  have h0 : 0 ≤ parisiEnergyTerm β ζ n s y :=
    add_nonneg (hg.deriv2_nonneg y) (mul_nonneg (parisiCDF_nonnegGen ζ _) (sq_nonneg _))
  have h1 : parisiEnergyTerm β ζ n s y ≤ 1 := by
    dsimp only [parisiEnergyTerm]
    nlinarith [hg.deriv2_le_one_sub_sq y, parisiCDF_le_oneGen ζ ((s : ℝ) / (2 : ℝ) ^ n),
      sq_nonneg (deriv (parisiDyadicBackward β ζ n (2 ^ n - s)) y)]
  rw [abs_of_nonneg h0]; exact h1

theorem parisiDyadicDt_eq_sum_pullback {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (ζ : ParisiMeasure) (t : ℝ) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    parisiDyadicDt β p ζ t n m x =
      ∑ j ∈ Finset.range m,
        (1 / 2 : ℝ) * (p : ℝ) *
          (((((2 ^ n - m + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
            ((((2 ^ n - m + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
          parisiTiltPullback (Function.update β p (Real.sqrt t)) ζ n (2 ^ n - m) j
            (parisiEnergyTerm (Function.update β p (Real.sqrt t)) ζ n (2 ^ n - m + j)) x := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  induction m generalizing x with
  | zero => simp [parisiDyadicDt_zero]
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r : ℕ := 2 ^ n - 1 - m
    have hr1 : 2 ^ n - (m + 1) = r := by omega
    have hr2 : 2 ^ n - m = r + 1 := by omega
    have hr3 : 2 ^ n - (r + 1) = m := by omega
    rw [parisiDyadicDt_succ_lt β p ζ t n m hlt x]
    have ih_fun : parisiDyadicDt β p ζ t n m = fun y ↦
        ∑ j ∈ Finset.range m,
          (1 / 2 : ℝ) * (p : ℝ) *
            (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
              ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
            parisiTiltPullback βt ζ n (r + 1) j (parisiEnergyTerm βt ζ n (r + 1 + j)) y := by
      ext y; rw [ih hlt.le y, hr2]
    have h_tilt_sum : tiltStep (parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))
          (pSpinCovDeriv βt (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv βt ((r : ℝ) / (2 : ℝ) ^ n))
          (parisiDyadicBackward βt ζ n m) (parisiDyadicDt β p ζ t n m) x =
        ∑ j ∈ Finset.range m,
          (1 / 2 : ℝ) * (p : ℝ) *
            (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
              ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
            parisiTiltPullback βt ζ n r (j + 1)
              (parisiEnergyTerm βt ζ n (r + 1 + j)) x := by
      rw [ih_fun]
      clear ih_fun ih
      have hlin : ∀ s : ℕ, s ≤ m →
          (Continuous (fun y ↦ ∑ j ∈ Finset.range s,
            (1 / 2 : ℝ) * (p : ℝ) *
              (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
              parisiTiltPullback βt ζ n (r + 1) j (parisiEnergyTerm βt ζ n (r + 1 + j)) y) ∧
          tiltStep (parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))
            (pSpinCovDeriv βt (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv βt ((r : ℝ) / (2 : ℝ) ^ n))
            (parisiDyadicBackward βt ζ n m)
            (fun y ↦ ∑ j ∈ Finset.range s,
              (1 / 2 : ℝ) * (p : ℝ) *
                (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                  ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
                parisiTiltPullback βt ζ n (r + 1) j (parisiEnergyTerm βt ζ n (r + 1 + j)) y) x =
          ∑ j ∈ Finset.range s,
            (1 / 2 : ℝ) * (p : ℝ) *
              (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
              parisiTiltPullback βt ζ n r (j + 1)
                (parisiEnergyTerm βt ζ n (r + 1 + j)) x) := by
        intro s
        induction s with
        | zero =>
          intro _
          simp only [Finset.sum_range_zero]
          refine ⟨continuous_const, ?_⟩
          have := tiltStep_const_mul (α := parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))
            (v := pSpinCovDeriv βt (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv βt ((r : ℝ) / (2 : ℝ) ^ n))
            (parisiDyadicBackward βt ζ n m) 0 (fun _ ↦ 1) x
          simpa using this
        | succ s ihs =>
          intro hs
          obtain ⟨hc_sum, heq_sum⟩ := ihs (Nat.le_of_succ_le hs)
          have hsum_add : (fun y ↦ ∑ j ∈ Finset.range (s + 1),
              (1 / 2 : ℝ) * (p : ℝ) *
                (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                  ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
                parisiTiltPullback βt ζ n (r + 1) j
                  (parisiEnergyTerm βt ζ n (r + 1 + j)) y) =
              fun y ↦ (∑ j ∈ Finset.range s,
                (1 / 2 : ℝ) * (p : ℝ) *
                  (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                    ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
                  parisiTiltPullback βt ζ n (r + 1) j
                    (parisiEnergyTerm βt ζ n (r + 1 + j)) y) +
                ((1 / 2 : ℝ) * (p : ℝ) *
                  (((((r + 1 + s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                    ((((r + 1 + s : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
                  parisiTiltPullback βt ζ n (r + 1) s
                    (parisiEnergyTerm βt ζ n (r + 1 + s)) y) := by
            ext y; exact Finset.sum_range_succ _ s
          have hc_term (j : ℕ) :
              Continuous (parisiTiltPullback βt ζ n (r + 1) j
                (parisiEnergyTerm βt ζ n (r + 1 + j))) :=
            continuous_parisiTiltPullback βt ζ n (r + 1) j
              (continuous_parisiEnergyTerm hadm ζ n (r + 1 + j))
              zero_le_one (abs_parisiEnergyTerm_le hadm ζ n (r + 1 + j))
          have hb_term (j : ℕ) (y : ℝ) :
              |parisiTiltPullback βt ζ n (r + 1) j
                (parisiEnergyTerm βt ζ n (r + 1 + j)) y| ≤ 1 :=
            abs_parisiTiltPullback_le βt ζ n (r + 1) j
              (continuous_parisiEnergyTerm hadm ζ n (r + 1 + j))
              zero_le_one (abs_parisiEnergyTerm_le hadm ζ n (r + 1 + j)) y
          let Bsum := ∑ j ∈ Finset.range s,
            |(1 / 2 : ℝ) * (p : ℝ) *
              (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)))|
          have hb_sum : ∀ y, |∑ j ∈ Finset.range s,
              (1 / 2 : ℝ) * (p : ℝ) *
                (((((r + 1 + j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
                  ((((r + 1 + j : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
                parisiTiltPullback βt ζ n (r + 1) j
                  (parisiEnergyTerm βt ζ n (r + 1 + j)) y| ≤ Bsum := fun y ↦ by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hb_term j y)
          let cS := (1 / 2 : ℝ) * (p : ℝ) *
            (((((r + 1 + s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
              ((((r + 1 + s : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)))
          have hc_single : Continuous (fun y ↦ cS * parisiTiltPullback βt ζ n (r + 1) s
              (parisiEnergyTerm βt ζ n (r + 1 + s)) y) :=
            continuous_const.mul (hc_term s)
          have hb_single : ∀ y, |cS * parisiTiltPullback βt ζ n (r + 1) s
              (parisiEnergyTerm βt ζ n (r + 1 + s)) y| ≤ |cS| := fun y ↦ by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hb_term s y)
          refine ⟨by rw [hsum_add]; exact hc_sum.add hc_single, ?_⟩
          rw [hsum_add, tiltStep_add (parisiDyadicBackward_lipschitz_one βt ζ n m) hc_sum hc_single
              hb_sum hb_single x,
            heq_sum, tiltStep_const_mul, Finset.sum_range_succ]
          congr 1
          dsimp only [cS]
          congr 1
          have hpull : tiltStep (parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n))
              (pSpinCovDeriv βt (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv βt ((r : ℝ) / (2 : ℝ) ^ n))
              (parisiDyadicBackward βt ζ n m)
              (parisiTiltPullback βt ζ n (r + 1) s
                (parisiEnergyTerm βt ζ n (r + 1 + s))) x =
              parisiTiltPullback βt ζ n r (s + 1)
                (parisiEnergyTerm βt ζ n (r + 1 + s)) x := by
            rw [parisiTiltPullback_succ_left, hr3]
          rw [hpull]
      exact (hlin m le_rfl).2
    dsimp only
    rw [h_tilt_sum, hr1, Finset.sum_range_succ']
    have h0_eq : (1 / 2 : ℝ) * (p : ℝ) *
        ((((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) -
          ((r : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) *
        (deriv (deriv (parisiDyadicBackward βt ζ n (m + 1))) x +
          parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
            (deriv (parisiDyadicBackward βt ζ n (m + 1)) x) ^ 2) =
        (1 / 2 : ℝ) * (p : ℝ) *
          (((((r + 0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)) -
            ((((r + 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1))) *
          parisiTiltPullback βt ζ n r 0 (parisiEnergyTerm βt ζ n (r + 0)) x := by
      simp only [Nat.add_zero, parisiTiltPullback_zero, parisiEnergyTerm,
        show 2 ^ n - r = m + 1 by omega]
    rw [h0_eq, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [βt]
    simp only [show r + (j + 1) = r + 1 + j by ring]

private lemma parisiTiltPullback_energy_step {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n s : ℕ) (hs : s < 2 ^ n) (x : ℝ) :
    parisiTiltPullback β ζ n 0 (s + 1) (parisiEnergyTerm β ζ n (s + 1)) x -
        parisiTiltPullback β ζ n 0 s (parisiEnergyTerm β ζ n s) x =
      (parisiCDF ζ (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((s : ℝ) / (2 : ℝ) ^ n)) *
        parisiTiltPullback β ζ n 0 (s + 1)
          (fun y ↦ (deriv (parisiDyadicBackward β ζ n (2 ^ n - (s + 1))) y) ^ 2) x := by
  let qS : ℝ := (s : ℝ) / (2 : ℝ) ^ n
  let qNext : ℝ := ((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  let αS := parisiCDF ζ qS
  let αNext := parisiCDF ζ qNext
  let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qS
  let m := 2 ^ n - (s + 1)
  have hm_lt : m < 2 ^ n := by omega
  have hr_eq : 2 ^ n - 1 - m = s := by omega
  have hm1_eq : m + 1 = 2 ^ n - s := by omega
  let f := parisiDyadicBackward β ζ n m
  let g := parisiDyadicBackward β ζ n (2 ^ n - s)
  have hg_eq : g = parisiStepOp αS v f := by
    dsimp only [g]; rw [← hm1_eq, parisiDyadicBackward_succ_lt β ζ n m hm_lt, hr_eq]
  have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m hm_lt.le
  have hdiff_pt : ∀ y, parisiEnergyTerm β ζ n s y =
      tiltStep αS v f (fun z ↦ deriv (deriv f) z + αS * (deriv f z) ^ 2) y := fun y ↦ by
    dsimp only [parisiEnergyTerm]
    rw [← show g = parisiDyadicBackward β ζ n (2 ^ n - s) from rfl, hg_eq,
      parisiStepOp_pde_identity (parisiCDF_nonnegGen ζ qS) hfb y, tiltStep_def]
  have hf1_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
  have hf2_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2).2.2.continuous
  have h_diff_step : ∀ y,
      tiltStep αS v f (parisiEnergyTerm β ζ n (s + 1)) y - parisiEnergyTerm β ζ n s y =
        (αNext - αS) * tiltStep αS v f (fun z ↦ (deriv f z) ^ 2) y := fun y ↦ by
    rw [hdiff_pt y]
    have hsplit : parisiEnergyTerm β ζ n (s + 1) =
        fun z ↦ (deriv (deriv f) z + αS * (deriv f z) ^ 2) +
          (αNext - αS) * (deriv f z) ^ 2 := by
      ext z; dsimp only [parisiEnergyTerm, αS, αNext, qS, qNext, f, m]; ring
    have hcA : Continuous (fun z ↦ deriv (deriv f) z + αS * (deriv f z) ^ 2) :=
      hf2_cont.add (continuous_const.mul (hf1_cont.pow 2))
    have hbA : ∀ z, |deriv (deriv f) z + αS * (deriv f z) ^ 2| ≤ 1 := fun z ↦ by
      have h0 : 0 ≤ deriv (deriv f) z + αS * (deriv f z) ^ 2 :=
        add_nonneg (hfb.deriv2_nonneg z) (mul_nonneg (parisiCDF_nonnegGen ζ qS) (sq_nonneg _))
      have h1 : deriv (deriv f) z + αS * (deriv f z) ^ 2 ≤ 1 := by
        nlinarith [hfb.deriv2_le_one_sub_sq z, parisiCDF_le_oneGen ζ qS, sq_nonneg (deriv f z)]
      rw [abs_of_nonneg h0]; exact h1
    have hcB : Continuous (fun z ↦ (αNext - αS) * (deriv f z) ^ 2) :=
      continuous_const.mul (hf1_cont.pow 2)
    have hbB : ∀ z, |(αNext - αS) * (deriv f z) ^ 2| ≤ |αNext - αS| := fun z ↦ by
      rw [abs_mul, abs_pow]
      calc |αNext - αS| * |deriv f z| ^ 2 ≤ |αNext - αS| * 1 ^ 2 := by
            gcongr; exact hfb.abs_deriv_le_one z
        _ = |αNext - αS| := by ring
    rw [hsplit, tiltStep_add hfb.lipschitz_one hcA hcB hbA hbB y, tiltStep_const_mul]
    ring
  have h1 : parisiTiltPullback β ζ n 0 (s + 1) (parisiEnergyTerm β ζ n (s + 1)) x =
      parisiTiltPullback β ζ n 0 s
        (tiltStep αS v f (parisiEnergyTerm β ζ n (s + 1))) x := by
    rw [parisiTiltPullback_succ_right, Nat.zero_add]
  have h2 : parisiTiltPullback β ζ n 0 (s + 1) (fun z ↦ (deriv f z) ^ 2) x =
      parisiTiltPullback β ζ n 0 s (tiltStep αS v f (fun z ↦ (deriv f z) ^ 2)) x := by
    rw [parisiTiltPullback_succ_right, Nat.zero_add]
  rw [h1, h2]
  have hcT1 : Continuous (tiltStep αS v f (parisiEnergyTerm β ζ n (s + 1))) :=
    continuous_tiltStep hfb.lipschitz_one (continuous_parisiEnergyTerm hβ ζ n (s + 1))
      (abs_parisiEnergyTerm_le hβ ζ n (s + 1))
  have hbT1 : ∀ y, |tiltStep αS v f (parisiEnergyTerm β ζ n (s + 1)) y| ≤ 1 := fun y ↦
    abs_tiltStep_le hfb.lipschitz_one (continuous_parisiEnergyTerm hβ ζ n (s + 1))
      zero_le_one (abs_parisiEnergyTerm_le hβ ζ n (s + 1)) y
  have hcT2 : Continuous (parisiEnergyTerm β ζ n s) :=
    continuous_parisiEnergyTerm hβ ζ n s
  have hbT2 : ∀ y, |parisiEnergyTerm β ζ n s y| ≤ 1 :=
    abs_parisiEnergyTerm_le hβ ζ n s
  rw [← parisiTiltPullback_sub β ζ n 0 s hcT1 hcT2 zero_le_one zero_le_one hbT1 hbT2 x]
  have hfun : (fun y ↦ tiltStep αS v f (parisiEnergyTerm β ζ n (s + 1)) y -
      parisiEnergyTerm β ζ n s y) =
      fun y ↦ (αNext - αS) * tiltStep αS v f (fun z ↦ (deriv f z) ^ 2) y := funext h_diff_step
  rw [hfun, parisiTiltPullback_const_mul]

/-- Exact Abel summation (summation by parts) formula for `parisiDyadicDt`. -/
theorem parisiDyadicDt_abel_sum {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (ζ : ParisiMeasure) (t : ℝ) (n : ℕ) (x : ℝ) :
    parisiDyadicDt β p ζ t n (2 ^ n) x =
      (1 / 2 : ℝ) * (p : ℝ) * (1 - ∑ k ∈ Finset.range (2 ^ n),
        (parisiCDF ζ (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)) *
        (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ^ (p - 1) *
        parisiTiltPullback (Function.update β p (Real.sqrt t)) ζ n 0 (k + 1)
          (fun y ↦ (deriv (parisiDyadicBackward (Function.update β p (Real.sqrt t))
            ζ n (2 ^ n - (k + 1))) y) ^ 2) x) := by
  let βt := Function.update β p (Real.sqrt t)
  have hadm := isAdmissiblePSpinWeights_update hβ p (Real.sqrt t)
  rw [parisiDyadicDt_eq_sum_pullback hβ p ζ t n (2 ^ n) le_rfl x]
  simp only [Nat.sub_self, Nat.zero_add]
  let a : ℕ → ℝ := fun k ↦ ((k : ℝ) / (2 : ℝ) ^ n) ^ (p - 1)
  let A : ℕ → ℝ := fun k ↦ parisiTiltPullback βt ζ n 0 k (parisiEnergyTerm βt ζ n k) x
  have hsum_split : (∑ j ∈ Finset.range (2 ^ n),
      (1 / 2 : ℝ) * (p : ℝ) * (a (j + 1) - a j) * A j) =
      (1 / 2 : ℝ) * (p : ℝ) * ∑ j ∈ Finset.range (2 ^ n), (a (j + 1) - a j) * A j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_split]
  congr 1
  have hterm (k : ℕ) : (a (k + 1) - a k) * A k =
      (a (k + 1) * A (k + 1) - a k * A k) - a (k + 1) * (A (k + 1) - A k) := by ring
  have htel := Finset.sum_range_sub (fun k ↦ a k * A k) (2 ^ n)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, htel]
  have ha0 : a 0 = 0 := by
    dsimp only [a]; simp [zero_div, zero_pow (by omega : p - 1 ≠ 0)]
  have haN : a (2 ^ n) = 1 := by
    dsimp only [a]; simp [one_pow]
  have hAN : A (2 ^ n) = 1 := by
    dsimp only [A]
    have hE_eq : parisiEnergyTerm βt ζ n (2 ^ n) = fun _ ↦ 1 := by
      ext y
      dsimp only [parisiEnergyTerm]
      rw [Nat.sub_self, parisiDyadicBackward_zero,
        show ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 by simp, parisiCDF_one, one_mul]
      have hd1 : deriv parisiTerminal = Real.tanh :=
        funext fun z ↦ (hasDerivAt_parisiTerminal z).deriv
      have hd2 : deriv Real.tanh y = 1 - Real.tanh y ^ 2 := by
        have hdiv : HasDerivAt (fun w ↦ Real.sinh w / Real.cosh w) (1 - Real.tanh y ^ 2) y := by
          convert (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y)
            (Real.cosh_pos y).ne' using 1
          rw [Real.tanh_eq_sinh_div_cosh, div_pow]
          field_simp [(Real.cosh_pos y).ne']
        exact (hdiv.congr_of_eventuallyEq (Eventually.of_forall Real.tanh_eq_sinh_div_cosh)).deriv
      rw [hd1, hd2]; ring
    rw [hE_eq, parisiTiltPullback_one]
  rw [ha0, haN, hAN, zero_mul, mul_one, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
  have hstep := parisiTiltPullback_energy_step hadm ζ n k hk_lt x
  change a (k + 1) * (A (k + 1) - A k) = _
  rw [show A (k + 1) - A k = _ from hstep]
  dsimp only [a, βt]
  ring

end ParisiAbelSummation

end ProbabilityTheory
