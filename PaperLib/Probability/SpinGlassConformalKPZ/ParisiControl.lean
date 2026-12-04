module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiGenericConvexity

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Optimal Stochastic Control Representation and Weak Convexity of the Parisi Functional

Defines the optimal discrete feedback control `parisiOptState` / `parisiOptCtrl`, proves the
`O(2^{-n})` upper bound `parisiDyadicInit_le_parisiCtrlValue_opt`, establishes the `Measure.pi`
representation `parisiCtrlValue_eq_integral_pi`, and proves weak convexity of `parisiInit` and
`parisiFunctional` on `ParisiMeasure`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiOptimalControl

/-- Optimal discrete-time controlled state process starting from `x` along the level-`n` dyadic
mesh under `ζ`. -/
noncomputable def parisiOptState (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    (k : ℕ) → (Fin k → ℝ) → ℝ → ℝ
  | 0, _, x => x
  | k + 1, z, x =>
    let prev := parisiOptState β ζ n k (Fin.init z) x
    if k < 2 ^ n then
      let qR : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let f := parisiDyadicBackward β ζ n (2 ^ n - (k + 1))
      prev + z (Fin.last k) * Real.sqrt v + α * v * deriv f prev
    else prev

lemma parisiOptState_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (z : Fin 0 → ℝ) (x : ℝ) :
    parisiOptState β ζ n 0 z x = x := rfl

lemma parisiOptState_snoc {β : ℕ → ℝ} (ζ : ParisiMeasure) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n)
    (z : Fin k → ℝ) (w x : ℝ) :
    parisiOptState β ζ n (k + 1) (Fin.snoc z w) x =
      let qR : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      let α : ℝ := parisiCDF ζ qR
      let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
      let f := parisiDyadicBackward β ζ n (2 ^ n - (k + 1))
      parisiOptState β ζ n k z x + w * Real.sqrt v +
        α * v * deriv f (parisiOptState β ζ n k z x) := by
  simp only [parisiOptState, hk, ↓reduceIte, Fin.init_snoc, Fin.snoc_last]

lemma continuous_parisiOptState {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n k : ℕ) :
    Continuous (fun p : (Fin k → ℝ) × ℝ ↦ parisiOptState β ζ n k p.1 p.2) := by
  induction k with
  | zero => exact continuous_snd
  | succ k ih =>
    have hinit : Continuous (fun p : (Fin (k + 1) → ℝ) × ℝ ↦ (Fin.init p.1, p.2)) :=
      (continuous_pi fun i ↦ (continuous_apply (Fin.castSucc i)).comp continuous_fst).prodMk
        continuous_snd
    have hprev : Continuous (fun p : (Fin (k + 1) → ℝ) × ℝ ↦
        parisiOptState β ζ n k (Fin.init p.1) p.2) := ih.comp hinit
    by_cases hk : k < 2 ^ n
    · have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (k + 1)) (by omega)
      have hdf : Continuous (deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))) :=
        ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
      have hlast : Continuous (fun p : (Fin (k + 1) → ℝ) × ℝ ↦ p.1 (Fin.last k)) :=
        (continuous_apply (Fin.last k)).comp continuous_fst
      have hfun : (fun p : (Fin (k + 1) → ℝ) × ℝ ↦ parisiOptState β ζ n (k + 1) p.1 p.2) =
          fun p ↦ parisiOptState β ζ n k (Fin.init p.1) p.2 +
            p.1 (Fin.last k) * Real.sqrt
              (pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) +
            parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n) *
              (pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((k : ℝ) / (2 : ℝ) ^ n)) *
              deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))
                (parisiOptState β ζ n k (Fin.init p.1) p.2) := by
        ext p; simp only [parisiOptState, hk, ↓reduceIte]
      rw [hfun]
      exact (hprev.add (hlast.mul continuous_const)).add (continuous_const.mul (hdf.comp hprev))
    · have hfun : (fun p : (Fin (k + 1) → ℝ) × ℝ ↦ parisiOptState β ζ n (k + 1) p.1 p.2) =
          fun p ↦ parisiOptState β ζ n k (Fin.init p.1) p.2 := by
        ext p; simp only [parisiOptState, hk, ↓reduceIte]
      rw [hfun]
      exact hprev

/-- Optimal feedback control `U_r(z) = ∂_x Φ_ζ^{(n)}(q_r, X_r(z))` at level `n`. -/
noncomputable def parisiOptCtrl (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    (k : ℕ) → (Fin k → ℝ) → ℝ := fun k z ↦
  if k < 2 ^ n then
    deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1))) (parisiOptState β ζ n k z x)
  else 0

lemma parisiOptCtrl_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ)
    (k : ℕ) (z : Fin k → ℝ) :
    parisiOptCtrl β ζ n x k z =
      if k < 2 ^ n then
        deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1))) (parisiOptState β ζ n k z x)
      else 0 := rfl

lemma continuous_parisiOptCtrl {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) (k : ℕ) :
    Continuous (parisiOptCtrl β ζ n x k) := by
  by_cases hk : k < 2 ^ n
  · have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (k + 1)) (by omega)
    have hdf : Continuous (deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1)))) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hfb.contDiff).2.2.continuous
    have hstate : Continuous (fun z : Fin k → ℝ ↦ parisiOptState β ζ n k z x) :=
      (continuous_parisiOptState hβ ζ n k).comp (continuous_id.prodMk continuous_const)
    have hfun : parisiOptCtrl β ζ n x k = fun z ↦
        deriv (parisiDyadicBackward β ζ n (2 ^ n - (k + 1))) (parisiOptState β ζ n k z x) := by
      ext z; simp only [parisiOptCtrl, hk, ↓reduceIte]
    rw [hfun]
    exact hdf.comp hstate
  · have hfun : parisiOptCtrl β ζ n x k = fun _ ↦ 0 := by
      ext z; simp only [parisiOptCtrl, hk, ↓reduceIte]
    rw [hfun]
    exact continuous_const

lemma abs_parisiOptCtrl_le_one {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) (k : ℕ) (z : Fin k → ℝ) :
    |parisiOptCtrl β ζ n x k z| ≤ 1 := by
  by_cases hk : k < 2 ^ n
  · simp only [parisiOptCtrl, hk, ↓reduceIte]
    exact (hasParisiBounds_parisiDyadicBackward hβ ζ n (2 ^ n - (k + 1))
      (by omega)).abs_deriv_le_one _
  · simp only [parisiOptCtrl, hk, ↓reduceIte, abs_zero, zero_le_one]

private lemma continuous_fin_snoc_right_ctrl {r : ℕ} (z : Fin r → ℝ) :
    Continuous (fun w : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) z w) := by
  rw [continuous_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]; exact continuous_id
  · simp only [Fin.snoc_castSucc]; exact continuous_const

private lemma integrable_lip_shift_ctrl {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|)
    (x v α u : ℝ) :
    Integrable (fun w : ℝ ↦ f (x + w * Real.sqrt v + α * v * u)) (gaussianReal 0 1) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have hdom : Integrable (fun w : ℝ ↦ Real.sqrt v * |w| + (|f x| + |α * v * u|))
      (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)).add
      (integrable_const _)
  refine hdom.mono' ((hf_cont.comp
      ((continuous_const.add (continuous_id.mul continuous_const)).add
        continuous_const)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have hd := hf (x + w * Real.sqrt v + α * v * u) x
  rw [show (x + w * Real.sqrt v + α * v * u) - x = w * Real.sqrt v + α * v * u by ring] at hd
  have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
  have htri : |w * Real.sqrt v + α * v * u| ≤ Real.sqrt v * |w| + |α * v * u| :=
    (abs_add_le _ _).trans_eq (by rw [hws])
  linarith [abs_sub_abs_le_abs_sub (f (x + w * Real.sqrt v + α * v * u)) (f x)]

private lemma abs_parisiTerminal_le_ctrl (x : ℝ) : |parisiTerminal x| ≤ |x| + Real.log 2 := by
  have h1 := abs_parisiTerminal_sub_le x 0
  rw [sub_zero, parisiTerminal_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (parisiTerminal x) (Real.log 2)
  rw [abs_of_pos (Real.log_pos (by norm_num))] at h2
  linarith

private lemma parisiCtrlValue_integrable_step {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + (m + 1) ≤ 2 ^ n) (z : Fin r → ℝ) (x : ℝ) :
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    Integrable (fun w : ℝ ↦
      parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z))
      (gaussianReal 0 1) := by
  let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
  let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
  let α : ℝ := parisiCDF ζ qR
  let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
  let γ : Measure ℝ := gaussianReal 0 1
  have hcont := continuous_parisiCtrlValue hβ ζ n hUc hUb (m := m) (r := r + 1) (by omega)
  have hbd := abs_parisiCtrlValue_le hβ ζ n hUc hUb (m := m) (r := r + 1) (by omega)
  have hpair : Continuous (fun w : ℝ ↦
      (Fin.snoc (α := fun _ ↦ ℝ) z w, x + w * Real.sqrt v + α * v * U r z)) :=
    (continuous_fin_snoc_right_ctrl z).prodMk
      ((continuous_const.add (continuous_id.mul continuous_const)).add continuous_const)
  let Cbd : ℝ := |x| + |α * v * U r z| + Real.log 2 +
    (m : ℝ) * (pSpinCovDeriv β 1 * (∫ w : ℝ, |w| ∂γ + 2) +
      Real.sqrt (pSpinCovDeriv β 1) * ∫ w : ℝ, |w| ∂γ)
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v)
      |>.add (integrable_const Cbd)).mono'
    (hcont.comp hpair).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := hbd (Fin.snoc z w) (x + w * Real.sqrt v + α * v * U r z)
  have h2 : |x + w * Real.sqrt v + α * v * U r z| ≤
      |x| + Real.sqrt v * |w| + |α * v * U r z| := by
    have hws : |w * Real.sqrt v| = Real.sqrt v * |w| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    linarith [abs_add_le (x + w * Real.sqrt v) (α * v * U r z),
      abs_add_le x (w * Real.sqrt v)]
  dsimp only [Pi.add_apply, Cbd, γ]
  linarith

lemma parisiDyadicBackward_le_parisiCtrlValue_opt_of_add {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (ζ : ParisiMeasure) {n : ℕ}
    (hn : 8 * pSpinCovSecondDeriv β 1 ≤ (2 : ℝ) ^ n) (x : ℝ) :
    ∀ (m r : ℕ), r + m = 2 ^ n → ∀ z : Fin r → ℝ,
      parisiDyadicBackward β ζ n m (parisiOptState β ζ n r z x) ≤
        parisiCtrlValue β ζ n (parisiOptCtrl β ζ n x) m r z (parisiOptState β ζ n r z x) +
          parisiControlErrConst * ∑ j ∈ Finset.Ico r (2 ^ n),
            (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro r hrm z
    have hr : r = 2 ^ n := by omega
    subst hr
    simp only [parisiDyadicBackward_zero, parisiCtrlValue_zero, Finset.Ico_self, Finset.sum_empty,
      mul_zero, add_zero, le_refl]
  | succ m ih =>
    intro r hrm z
    have hlt : m < 2 ^ n := by omega
    have hr_lt : r < 2 ^ n := by omega
    have hr_val : r = 2 ^ n - 1 - m := by omega
    have hm_val : m = 2 ^ n - (r + 1) := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let X : ℝ := parisiOptState β ζ n r z x
    let U := parisiOptCtrl β ζ n x
    have hqR0 : 0 ≤ qR := by positivity
    have hqRNext : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqRNext.trans hqNext1⟩ ⟨hqR0.trans hqRNext, hqNext1⟩
        hqRNext)
    have hv1 : v ≤ 1 / 8 := by
      have hsd := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hqR0 hqRNext hqNext1
      have hqdiff : qNext - qR = 1 / (2 : ℝ) ^ n := by
        dsimp only [qR, qNext]; push_cast; ring
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiv : pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) ≤ 1 / 8 := by
        rw [mul_one_div, div_le_div_iff₀ hpow (by norm_num : (0 : ℝ) < 8)]
        linarith
      rw [hqdiff] at hsd
      change v ≤ pSpinCovSecondDeriv β 1 * (1 / (2 : ℝ) ^ n) at hsd
      linarith
    have hfb := hasParisiBounds_parisiDyadicBackward hβ ζ n m (by omega)
    have hstep := parisiStepOp_le_shift_expect_add
      (parisiCDF_nonnegGen ζ qR) (parisiCDF_le_oneGen ζ qR) hv0 hv1 hfb X
    have hback_eq : parisiDyadicBackward β ζ n (m + 1) X =
        parisiStepOp α v (parisiDyadicBackward β ζ n m) X := by
      rw [parisiDyadicBackward_succ_lt β ζ n m hlt, ← hr_val]
    have hU_eq : U r z = deriv (parisiDyadicBackward β ζ n m) X := by
      dsimp only [U, parisiOptCtrl, X]
      simp only [hr_lt, ↓reduceIte, ← hm_val]
    let errTail : ℝ := parisiControlErrConst * ∑ j ∈ Finset.Ico (r + 1) (2 ^ n),
      (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2
    let γ : Measure ℝ := gaussianReal 0 1
    have hih_w : ∀ w : ℝ, parisiDyadicBackward β ζ n m (X + w * Real.sqrt v + α * v * U r z) ≤
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (X + w * Real.sqrt v + α * v * U r z) + errTail := fun w ↦ by
      have hsnoc : X + w * Real.sqrt v + α * v * U r z =
          parisiOptState β ζ n (r + 1) (Fin.snoc z w) x := by
        rw [parisiOptState_snoc ζ n hr_lt z w x, hU_eq, hm_val]
      rw [hsnoc]
      exact ih (r + 1) (by omega) (Fin.snoc z w)
    have hintL : Integrable (fun w : ℝ ↦
        parisiDyadicBackward β ζ n m (X + w * Real.sqrt v + α * v * U r z)) γ :=
      integrable_lip_shift_ctrl (parisiDyadicBackward_lipschitz_one β ζ n m) X v α (U r z)
    have hint1 : Integrable (fun w : ℝ ↦
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (X + w * Real.sqrt v + α * v * U r z)) γ :=
      parisiCtrlValue_integrable_step hβ ζ n (continuous_parisiOptCtrl hβ ζ n x)
        (abs_parisiOptCtrl_le_one hβ ζ n x) (by omega) z X
    have hintR : Integrable (fun w : ℝ ↦
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (X + w * Real.sqrt v + α * v * U r z) + errTail) γ :=
      hint1.add (integrable_const errTail)
    have hmono := integral_mono hintL hintR hih_w
    have hr_eval : ∫ w : ℝ, (parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (X + w * Real.sqrt v + α * v * U r z) + errTail) ∂γ =
        (∫ w : ℝ, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
          (X + w * Real.sqrt v + α * v * U r z) ∂γ) + errTail := by
      rw [integral_add hint1 (integrable_const errTail), integral_const, probReal_univ, one_smul]
    have hIco_split : Finset.Ico r (2 ^ n) = insert r (Finset.Ico (r + 1) (2 ^ n)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum_split :
        ∑ j ∈ Finset.Ico r (2 ^ n),
          (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2 =
        v ^ 2 + ∑ j ∈ Finset.Ico (r + 1) (2 ^ n),
          (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2 := by
      rw [hIco_split, Finset.sum_insert (by simp)]
    dsimp only [α] at hback_eq
    rw [← hback_eq, ← hU_eq] at hstep
    rw [parisiCtrlValue_succ, hsum_split]
    dsimp only [γ, α] at hmono hr_eval
    have hcomb :
        parisiDyadicBackward β ζ n (m + 1) X ≤
          (∫ w : ℝ, parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w)
            (X + w * Real.sqrt v + parisiCDF ζ qR * v * U r z) ∂gaussianReal 0 1) -
            (1 / 2 : ℝ) * parisiCDF ζ qR * v * (U r z) ^ 2 +
            parisiControlErrConst * (v ^ 2 + ∑ j ∈ Finset.Ico (r + 1) (2 ^ n),
              (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2) := by
      linarith [hstep, hmono, hr_eval]
    exact hcomb

theorem parisiDyadicInit_le_parisiCtrlValue_opt {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) {n : ℕ} (hn : 8 * pSpinCovSecondDeriv β 1 ≤ (2 : ℝ) ^ n) (x : ℝ) :
    parisiDyadicInit β ζ n x ≤
      parisiCtrlValue β ζ n (parisiOptCtrl β ζ n x) (2 ^ n) 0 Fin.elim0 x +
        parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1) *
          (1 / 2 : ℝ) ^ n := by
  have hraw := parisiDyadicBackward_le_parisiCtrlValue_opt_of_add hβ ζ hn x (2 ^ n) 0 (zero_add _)
    Fin.elim0
  rw [← parisiDyadicInit_def, parisiOptState_zero, Nat.Ico_zero_eq_range] at hraw
  have hsum_bd : ∑ j ∈ Finset.range (2 ^ n),
      (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2 ≤
      pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1 * (1 / 2 : ℝ) ^ n := by
    have hterm : ∀ j ∈ Finset.range (2 ^ n),
        (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2 ≤
        (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) *
          (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) := fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      have hq0 : 0 ≤ (j : ℝ) / (2 : ℝ) ^ n := by positivity
      have hqle : (j : ℝ) / (2 : ℝ) ^ n ≤ ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast Nat.le_succ j
      have hq1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hj'
      have hv0 : 0 ≤ pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩ ⟨hq0.trans hqle, hq1⟩
          hqle)
      have hsd := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hq0 hqle hq1
      have hdiff : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (j : ℝ) / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
        push_cast; rw [one_div, inv_pow]; ring
      rw [hdiff] at hsd
      rw [sq]
      exact mul_le_mul_of_nonneg_right hsd hv0
    have htel : ∑ j ∈ Finset.range (2 ^ n),
        (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) = pSpinCovDeriv β 1 := by
      rw [Finset.sum_range_sub (fun j : ℕ ↦ pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)]
      simp only [Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [div_self (by positivity)]
    calc ∑ j ∈ Finset.range (2 ^ n),
          (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) ^ 2
        ≤ ∑ j ∈ Finset.range (2 ^ n), (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) *
            (pSpinCovDeriv β (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((j : ℝ) / (2 : ℝ) ^ n)) := Finset.sum_le_sum hterm
      _ = (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) * pSpinCovDeriv β 1 := by
          rw [← Finset.mul_sum, htel]
      _ = pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1 * (1 / 2 : ℝ) ^ n := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum_bd parisiControlErrConst_nonneg
  linarith

end ParisiOptimalControl

section ParisiWeakConvexity

/-- Terminal controlled state `X_{r+m}(w)` starting at `(r, z, x)` along Gaussian increments
`w : Fin m → ℝ`. -/
noncomputable def parisiCtrlPathState (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    (m r : ℕ) → (Fin r → ℝ) → ℝ → (Fin m → ℝ) → ℝ
  | 0, _, _, x, _ => x
  | m + 1, r, z, x, w =>
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0))
      (x + w 0 * Real.sqrt v + α * v * U r z) (Fin.tail w)

/-- Accumulated quadratic control penalty starting at `(r, z)` along `w : Fin m → ℝ`. -/
noncomputable def parisiCtrlPenalty (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    (m r : ℕ) → (Fin r → ℝ) → (Fin m → ℝ) → ℝ
  | 0, _, _, _ => 0
  | m + 1, r, z, w =>
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    (1 / 2 : ℝ) * α * v * (U r z) ^ 2 +
      parisiCtrlPenalty β ζ n U m (r + 1) (Fin.snoc z (w 0)) (Fin.tail w)

/-- Pathwise payoff `parisiTerminal (X) - penalty` whose `Measure.pi` expectation equals
`parisiCtrlValue`. -/
noncomputable def parisiCtrlPayoff (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (m r : ℕ) (z : Fin r → ℝ) (x : ℝ)
    (w : Fin m → ℝ) : ℝ :=
  parisiTerminal (parisiCtrlPathState β ζ n U m r z x w) - parisiCtrlPenalty β ζ n U m r z w

lemma parisiCtrlPayoff_def (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (m r : ℕ) (z : Fin r → ℝ) (x : ℝ) (w : Fin m → ℝ) :
    parisiCtrlPayoff β ζ n U m r z x w =
      parisiTerminal (parisiCtrlPathState β ζ n U m r z x w) -
        parisiCtrlPenalty β ζ n U m r z w := rfl

lemma parisiCtrlPathState_succ (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (m r : ℕ) (z : Fin r → ℝ) (x : ℝ)
    (w : Fin (m + 1) → ℝ) :
    parisiCtrlPathState β ζ n U (m + 1) r z x w =
      parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0))
        (x + w 0 * Real.sqrt (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
          parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) * U r z)
        (Fin.tail w) := rfl

@[simp] lemma parisiCtrlPathState_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (r : ℕ) (z : Fin r → ℝ) (x : ℝ) (w : Fin 0 → ℝ) :
    parisiCtrlPathState β ζ n U 0 r z x w = x := rfl

@[simp] lemma parisiCtrlPenalty_zero (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) (r : ℕ) (z : Fin r → ℝ) (w : Fin 0 → ℝ) :
    parisiCtrlPenalty β ζ n U 0 r z w = 0 := rfl

private lemma parisiCtrlPath_bounds_aux {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1) :
    ∀ (m r : ℕ), r + m ≤ 2 ^ n →
      Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin m → ℝ) ↦
        parisiCtrlPathState β ζ n U m r p.1 p.2.1 p.2.2) ∧
      Continuous (fun p : (Fin r → ℝ) × (Fin m → ℝ) ↦
        parisiCtrlPenalty β ζ n U m r p.1 p.2) ∧
      (∀ z x w, |parisiCtrlPathState β ζ n U m r z x w| ≤
        |x| + Real.sqrt (pSpinCovDeriv β 1) * ∑ i : Fin m, |w i| +
          (m : ℝ) * pSpinCovDeriv β 1) ∧
      (∀ z w, |parisiCtrlPenalty β ζ n U m r z w| ≤ (m : ℝ) * pSpinCovDeriv β 1) := by
  intro m
  induction m with
  | zero =>
    intro r _
    refine ⟨continuous_fst.comp continuous_snd, continuous_const, fun _ x _ ↦ ?_, fun _ _ ↦ ?_⟩
    · simp only [parisiCtrlPathState_zero, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
        add_zero, Nat.cast_zero, zero_mul, le_refl]
    · simp only [parisiCtrlPenalty_zero, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ m ih =>
    intro r hrm
    obtain ⟨ih_Xc, ih_Pc, ih_Xbd, ih_Pbd⟩ := ih (r + 1) (by omega)
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqRNext : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqRNext.trans hqNext1⟩ ⟨hqR0.trans hqRNext, hqNext1⟩
        hqRNext)
    have hv1 : v ≤ pSpinCovDeriv β 1 := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqRNext, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
        hqNext1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    have hv_le : Real.sqrt v ≤ Real.sqrt (pSpinCovDeriv β 1) := Real.sqrt_le_sqrt hv1
    have hα0 : 0 ≤ α := parisiCDF_nonnegGen ζ qR
    have hα1 : α ≤ 1 := parisiCDF_le_oneGen ζ qR
    have hsnoc_c : Continuous (fun p : (Fin r → ℝ) × (Fin (m + 1) → ℝ) ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0)) := by
      rw [continuous_pi_iff]; intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact (continuous_apply 0).comp continuous_snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
    have htail_c : Continuous (fun w : Fin (m + 1) → ℝ ↦ Fin.tail w) :=
      continuous_pi fun i ↦ continuous_apply (Fin.succ i)
    have hXc : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
        parisiCtrlPathState β ζ n U (m + 1) r p.1 p.2.1 p.2.2) := by
      have h1 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
          Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2.2 0)) :=
        hsnoc_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have h2 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
          p.2.1 + p.2.2 0 * Real.sqrt v + α * v * U r p.1) :=
        ((continuous_fst.comp continuous_snd).add
          (((continuous_apply (ι := Fin (m + 1)) (A := fun _ ↦ ℝ) 0).comp
            (continuous_snd.comp continuous_snd)).mul continuous_const)).add
          (continuous_const.mul ((hUc r).comp continuous_fst))
      have h3 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
          Fin.tail p.2.2) :=
        htail_c.comp (continuous_snd.comp continuous_snd)
      exact ih_Xc.comp (h1.prodMk (h2.prodMk h3))
    have hPc : Continuous (fun p : (Fin r → ℝ) × (Fin (m + 1) → ℝ) ↦
        parisiCtrlPenalty β ζ n U (m + 1) r p.1 p.2) := by
      have hhead : Continuous (fun p : (Fin r → ℝ) × (Fin (m + 1) → ℝ) ↦
          (1 / 2 : ℝ) * α * v * (U r p.1) ^ 2) :=
        continuous_const.mul (((hUc r).comp continuous_fst).pow 2)
      have hrest : Continuous (fun p : (Fin r → ℝ) × (Fin (m + 1) → ℝ) ↦
          parisiCtrlPenalty β ζ n U m (r + 1)
            (Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2 0)) (Fin.tail p.2)) :=
        ih_Pc.comp (hsnoc_c.prodMk (htail_c.comp continuous_snd))
      exact hhead.add hrest
    refine ⟨hXc, hPc, fun z x w ↦ ?_, fun z w ↦ ?_⟩
    · have h1 := ih_Xbd (Fin.snoc z (w 0)) (x + w 0 * Real.sqrt v + α * v * U r z) (Fin.tail w)
      have hsum : ∑ i : Fin (m + 1), |w i| = |w 0| + ∑ i : Fin m, |Fin.tail w i| := by
        rw [Fin.sum_univ_succ]; rfl
      have hU : |α * v * U r z| ≤ pSpinCovDeriv β 1 := by
        have hξ1 : 0 ≤ pSpinCovDeriv β 1 := hv0.trans hv1
        rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_of_nonneg hv0]
        calc α * v * |U r z| ≤ 1 * pSpinCovDeriv β 1 * 1 := by gcongr; exact hUb r z
          _ = pSpinCovDeriv β 1 := by ring
      have hws : |w 0 * Real.sqrt v| ≤ Real.sqrt (pSpinCovDeriv β 1) * |w 0| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm]
        exact mul_le_mul_of_nonneg_right hv_le (abs_nonneg _)
      have h2 : |x + w 0 * Real.sqrt v + α * v * U r z| ≤
          |x| + Real.sqrt (pSpinCovDeriv β 1) * |w 0| + pSpinCovDeriv β 1 := by
        linarith [abs_add_le (x + w 0 * Real.sqrt v) (α * v * U r z),
          abs_add_le x (w 0 * Real.sqrt v)]
      have halg : Real.sqrt (pSpinCovDeriv β 1) * |w 0| +
          Real.sqrt (pSpinCovDeriv β 1) * ∑ i : Fin m, |Fin.tail w i| =
          Real.sqrt (pSpinCovDeriv β 1) * ∑ i : Fin (m + 1), |w i| := by
        rw [hsum]; ring
      change |parisiCtrlPathState β ζ n U m (r + 1) (Fin.snoc z (w 0))
        (x + w 0 * Real.sqrt v + α * v * U r z) (Fin.tail w)| ≤ _
      push_cast; linarith
    · have h1 := ih_Pbd (Fin.snoc z (w 0)) (Fin.tail w)
      have hpen0 : |(1 / 2 : ℝ) * α * v * (U r z) ^ 2| ≤ pSpinCovDeriv β 1 := by
        have husq : (U r z) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one (U r z)).mpr (hUb r z)
        have hξ1 : 0 ≤ pSpinCovDeriv β 1 := hv0.trans hv1
        rw [abs_of_nonneg (by positivity)]
        calc (1 / 2 : ℝ) * α * v * (U r z) ^ 2 ≤ 1 * 1 * pSpinCovDeriv β 1 * 1 := by
              gcongr; norm_num
          _ = pSpinCovDeriv β 1 := by ring
      have htri : |parisiCtrlPenalty β ζ n U (m + 1) r z w| ≤
          |(1 / 2 : ℝ) * α * v * (U r z) ^ 2| +
            |parisiCtrlPenalty β ζ n U m (r + 1) (Fin.snoc z (w 0)) (Fin.tail w)| :=
        abs_add_le _ _
      push_cast; linarith

lemma continuous_parisiCtrlPayoff {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + m ≤ 2 ^ n) (z : Fin r → ℝ) (x : ℝ) :
    Continuous (parisiCtrlPayoff β ζ n U m r z x) := by
  obtain ⟨hXc, hPc, _, _⟩ := parisiCtrlPath_bounds_aux hβ ζ n hUc hUb m r hrm
  have hcT : Continuous parisiTerminal := continuous_iff_continuousAt.mpr fun t ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s hs ↦
        (abs_parisiTerminal_sub_le s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
  have h1 : Continuous (fun w : Fin m → ℝ ↦ parisiCtrlPathState β ζ n U m r z x w) :=
    hXc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have h2 : Continuous (fun w : Fin m → ℝ ↦ parisiCtrlPenalty β ζ n U m r z w) :=
    hPc.comp (continuous_const.prodMk continuous_id)
  exact (hcT.comp h1).sub h2

lemma integrable_parisiCtrlPayoff {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1)
    {m r : ℕ} (hrm : r + m ≤ 2 ^ n) (z : Fin r → ℝ) (x : ℝ) :
    Integrable (parisiCtrlPayoff β ζ n U m r z x)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ γ
  obtain ⟨_, _, hXbd, hPbd⟩ := parisiCtrlPath_bounds_aux hβ ζ n hUc hUb m r hrm
  have hcoord : ∀ i : Fin m, Integrable (fun w : Fin m → ℝ ↦ |w i|) μ := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ γ) i
    have hm2 := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving hmp
    exact (hm2.integrable (by norm_num)).abs
  have hsum : Integrable (fun w : Fin m → ℝ ↦ ∑ i : Fin m, |w i|) μ := by
    have hfun : (fun w : Fin m → ℝ ↦ ∑ i : Fin m, |w i|) =
        ∑ i : Fin m, fun w : Fin m → ℝ ↦ |w i| := by ext w; simp
    rw [hfun]
    exact Finset.sum_induction (p := fun f : (Fin m → ℝ) → ℝ ↦ Integrable f μ) _
      (fun _ _ hf hg ↦ hf.add hg) (integrable_zero _ _ _) (fun i _ ↦ hcoord i)
  have hdom : Integrable (fun w : Fin m → ℝ ↦
      |x| + Real.log 2 + 2 * (m : ℝ) * pSpinCovDeriv β 1 +
        Real.sqrt (pSpinCovDeriv β 1) * ∑ i : Fin m, |w i|) μ :=
    (integrable_const _).add (hsum.const_mul _)
  refine hdom.mono' (continuous_parisiCtrlPayoff hβ ζ n hUc hUb hrm z x).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs]
  have hT : |parisiTerminal (parisiCtrlPathState β ζ n U m r z x w)| ≤
      |parisiCtrlPathState β ζ n U m r z x w| + Real.log 2 :=
    abs_parisiTerminal_le_ctrl _
  have h1 := hXbd z x w
  have h2 := hPbd z w
  have htri : |parisiCtrlPayoff β ζ n U m r z x w| ≤
      |parisiTerminal (parisiCtrlPathState β ζ n U m r z x w)| +
        |parisiCtrlPenalty β ζ n U m r z w| :=
    abs_sub _ _
  linarith

theorem parisiCtrlValue_eq_integral_pi {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) {U : (k : ℕ) → (Fin k → ℝ) → ℝ}
    (hUc : ∀ k, Continuous (U k)) (hUb : ∀ k z, |U k z| ≤ 1) :
    ∀ (m r : ℕ), r + m ≤ 2 ^ n → ∀ (z : Fin r → ℝ) (x : ℝ),
      parisiCtrlValue β ζ n U m r z x =
        ∫ w : Fin m → ℝ, parisiCtrlPayoff β ζ n U m r z x w
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  intro m
  induction m with
  | zero =>
    intro r _ z x
    have hconst : (fun w : Fin 0 → ℝ ↦ parisiCtrlPayoff β ζ n U 0 r z x w) =
        fun _ ↦ parisiTerminal x := by
      ext w; simp [parisiCtrlPayoff, parisiCtrlPathState_zero, parisiCtrlPenalty_zero]
    rw [parisiCtrlValue_zero, hconst, integral_const, probReal_univ, one_smul]
  | succ m ih =>
    intro r hrm z x
    let μm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ γ
    have hint := integrable_parisiCtrlPayoff hβ ζ n hUc hUb hrm z x
    have hint_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        parisiCtrlPayoff β ζ n U (m + 1) r z x
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm p))
        (γ.prod μm) :=
      TauCeti.integrable_pi_succ (fun _ : Fin (m + 1) ↦ γ) hint
    rw [TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ γ)
      (parisiCtrlPayoff β ζ n U (m + 1) r z x), integral_prod _ hint_prod]
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let α : ℝ := parisiCDF ζ qR
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hcons : ∀ w₀ : ℝ, ∀ wTail : Fin m → ℝ,
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail) =
          Fin.cons w₀ wTail := fun w₀ wTail ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons w₀ wTail
    have hinner : ∀ w₀ : ℝ,
        (∫ wTail : Fin m → ℝ,
          parisiCtrlPayoff β ζ n U (m + 1) r z x
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail))
            ∂μm) =
          parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w₀)
            (x + w₀ * Real.sqrt v + α * v * U r z) - (1 / 2 : ℝ) * α * v * (U r z) ^ 2 := by
      intro w₀
      let x' : ℝ := x + w₀ * Real.sqrt v + α * v * U r z
      have hpay : ∀ wTail : Fin m → ℝ,
          parisiCtrlPayoff β ζ n U (m + 1) r z x
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (w₀, wTail)) =
            parisiCtrlPayoff β ζ n U m (r + 1) (Fin.snoc z w₀) x' wTail -
              (1 / 2 : ℝ) * α * v * (U r z) ^ 2 := fun wTail ↦ by
        rw [hcons w₀ wTail]
        simp only [parisiCtrlPayoff, parisiCtrlPathState, parisiCtrlPenalty, Fin.cons_zero,
          Fin.tail_cons, qR, qNext, α, v, x']
        ring
      simp_rw [hpay]
      have hint_tail := integrable_parisiCtrlPayoff hβ ζ n hUc hUb (by omega : r + 1 + m ≤ 2 ^ n)
        (Fin.snoc z w₀) x'
      rw [integral_sub hint_tail (integrable_const _), integral_const, probReal_univ, one_smul,
        ← ih (r + 1) (by omega) (Fin.snoc z w₀) x']
    simp_rw [hinner]
    have hint_outer : Integrable (fun w₀ : ℝ ↦
        parisiCtrlValue β ζ n U m (r + 1) (Fin.snoc z w₀)
          (x + w₀ * Real.sqrt v + α * v * U r z)) γ :=
      parisiCtrlValue_integrable_step hβ ζ n hUc hUb hrm z x
    rw [integral_sub hint_outer (integrable_const _), integral_const, probReal_univ, one_smul,
      ← parisiCtrlValue_succ]

lemma parisiCDF_convexCombGen {a b : ℝ≥0∞} (hab : a + b = 1) (ζ₀ ζ₁ : ParisiMeasure) (t : ℝ) :
    parisiCDF (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) t =
      a.toReal * parisiCDF ζ₀ t + b.toReal * parisiCDF ζ₁ t := by
  have ha_top : a ≠ ⊤ := by intro h; rw [h, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h; rw [h, add_top] at hab; exact ENNReal.top_ne_one hab
  simp only [parisiCDF_def, ProbabilityMeasure.toMeasure_convexComb, Measure.real_def,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)) {q | (q : ℝ) ≤ t} ≠ ⊤ :=
    ENNReal.mul_ne_top ha_top (measure_ne_top _ _)
  have h2 : b * (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)) {q | (q : ℝ) ≤ t} ≠ ⊤ :=
    ENNReal.mul_ne_top hb_top (measure_ne_top _ _)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul]

lemma parisiCtrlPathState_add_x (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ)
    (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ (m r : ℕ) (z : Fin r → ℝ) (y₁ y₂ : ℝ) (w : Fin m → ℝ),
      parisiCtrlPathState β ζ n U m r z (y₁ + y₂) w =
        parisiCtrlPathState β ζ n U m r z y₁ w + y₂ := by
  intro m
  induction m with
  | zero => intro r z y₁ y₂ w; simp [parisiCtrlPathState_zero]
  | succ m ih =>
    intro r z y₁ y₂ w
    simp only [parisiCtrlPathState]
    have hstep := ih (r + 1) (Fin.snoc z (w 0))
      (y₁ + w 0 * Real.sqrt (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
        pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
        parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
          (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) * U r z) y₂ (Fin.tail w)
    have harg : y₁ + y₂ + w 0 * Real.sqrt (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
          parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) * U r z =
        (y₁ + w 0 * Real.sqrt (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
            parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) *
              (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) * U r z) + y₂ := by ring
    rw [harg, hstep]

lemma parisiCtrlPathState_convexComb {β : ℕ → ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (ζ₀ ζ₁ : ParisiMeasure) (n : ℕ) (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ (m r : ℕ) (z : Fin r → ℝ) (x : ℝ) (w : Fin m → ℝ),
      parisiCtrlPathState β (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n U m r z x w =
        a.toReal * parisiCtrlPathState β ζ₀ n U m r z x w +
          b.toReal * parisiCtrlPathState β ζ₁ n U m r z x w := by
  have ha_top : a ≠ ⊤ := by intro h; rw [h, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h; rw [h, add_top] at hab; exact ENNReal.top_ne_one hab
  have hab_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  intro m
  induction m with
  | zero =>
    intro r z x w
    simp only [parisiCtrlPathState_zero]
    rw [← add_mul, hab_real, one_mul]
  | succ m ih =>
    intro r z x w
    let ζab := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    let xab := x + w 0 * Real.sqrt v + parisiCDF ζab qR * v * U r z
    let x₀ := x + w 0 * Real.sqrt v + parisiCDF ζ₀ qR * v * U r z
    let x₁ := x + w 0 * Real.sqrt v + parisiCDF ζ₁ qR * v * U r z
    have hx_comb : xab = a.toReal * x₀ + b.toReal * x₁ := by
      dsimp only [xab, x₀, x₁, ζab]
      rw [parisiCDF_convexCombGen hab ζ₀ ζ₁ qR]
      calc x + w 0 * Real.sqrt v + (a.toReal * parisiCDF ζ₀ qR + b.toReal * parisiCDF ζ₁ qR) *
            v * U r z
          = (a.toReal + b.toReal) * (x + w 0 * Real.sqrt v) +
              (a.toReal * parisiCDF ζ₀ qR + b.toReal * parisiCDF ζ₁ qR) * v * U r z := by
            rw [hab_real, one_mul]
        _ = a.toReal * (x + w 0 * Real.sqrt v + parisiCDF ζ₀ qR * v * U r z) +
              b.toReal * (x + w 0 * Real.sqrt v + parisiCDF ζ₁ qR * v * U r z) := by ring
    have hshift0 : parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) xab (Fin.tail w) =
        parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀ (Fin.tail w) +
          (xab - x₀) := by
      have := parisiCtrlPathState_add_x β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀ (xab - x₀)
        (Fin.tail w)
      simpa [add_sub_cancel] using this
    have hshift1 : parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) xab (Fin.tail w) =
        parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁ (Fin.tail w) +
          (xab - x₁) := by
      have := parisiCtrlPathState_add_x β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁ (xab - x₁)
        (Fin.tail w)
      simpa [add_sub_cancel] using this
    simp only [parisiCtrlPathState]
    change parisiCtrlPathState β ζab n U m (r + 1) (Fin.snoc z (w 0)) xab (Fin.tail w) =
      a.toReal * parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀ (Fin.tail w) +
        b.toReal * parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁ (Fin.tail w)
    rw [ih (r + 1) (Fin.snoc z (w 0)) xab (Fin.tail w), hshift0, hshift1]
    calc a.toReal * (parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀ (Fin.tail w) +
            (xab - x₀)) +
          b.toReal * (parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁ (Fin.tail w) +
            (xab - x₁))
        = a.toReal * parisiCtrlPathState β ζ₀ n U m (r + 1) (Fin.snoc z (w 0)) x₀ (Fin.tail w) +
            b.toReal * parisiCtrlPathState β ζ₁ n U m (r + 1) (Fin.snoc z (w 0)) x₁ (Fin.tail w) +
            ((a.toReal + b.toReal) * xab - (a.toReal * x₀ + b.toReal * x₁)) := by ring
      _ = _ := by rw [hab_real, one_mul, hx_comb, sub_self, add_zero]

lemma parisiCtrlPenalty_convexComb {β : ℕ → ℝ} {a b : ℝ≥0∞} (hab : a + b = 1)
    (ζ₀ ζ₁ : ParisiMeasure) (n : ℕ) (U : (k : ℕ) → (Fin k → ℝ) → ℝ) :
    ∀ (m r : ℕ) (z : Fin r → ℝ) (w : Fin m → ℝ),
      parisiCtrlPenalty β (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) n U m r z w =
        a.toReal * parisiCtrlPenalty β ζ₀ n U m r z w +
          b.toReal * parisiCtrlPenalty β ζ₁ n U m r z w := by
  intro m
  induction m with
  | zero =>
    intro r z w; simp only [parisiCtrlPenalty_zero, mul_zero, add_zero]
  | succ m ih =>
    intro r z w
    simp only [parisiCtrlPenalty, parisiCDF_convexCombGen hab ζ₀ ζ₁,
      ih (r + 1) (Fin.snoc z (w 0)) (Fin.tail w)]
    ring

lemma convexOn_parisiTerminal : ConvexOn ℝ Set.univ parisiTerminal := by
  refine convexOn_of_deriv2_nonneg convex_univ
    hasParisiBounds_parisiTerminal.contDiff.continuous.continuousOn
    (hasParisiBounds_parisiTerminal.contDiff.differentiable (by decide)).differentiableOn ?_ ?_
  · have hc2 : ContDiff ℝ 2 (deriv parisiTerminal) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hasParisiBounds_parisiTerminal.contDiff).2.2
    exact (hc2.differentiable (by decide)).differentiableOn
  · intro x _
    exact hasParisiBounds_parisiTerminal.deriv2_nonneg x

theorem parisiInit_convexComb_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {a b : ℝ≥0∞} (hab : a + b = 1) (ζ₀ ζ₁ : ParisiMeasure) (x : ℝ) :
    parisiInit β (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) x ≤
      a.toReal * parisiInit β ζ₀ x + b.toReal * parisiInit β ζ₁ x := by
  have ha_top : a ≠ ⊤ := by intro h; rw [h, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h; rw [h, add_top] at hab; exact ENNReal.top_ne_one hab
  have hab_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  let ζ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  have hconv_dyadic : ∀ n : ℕ, 8 * pSpinCovSecondDeriv β 1 ≤ (2 : ℝ) ^ n →
      parisiDyadicInit β ζ n x ≤
        a.toReal * parisiDyadicInit β ζ₀ n x + b.toReal * parisiDyadicInit β ζ₁ n x +
          parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1) *
            (1 / 2 : ℝ) ^ n := fun n hn ↦ by
    let U := parisiOptCtrl β ζ n x
    have hUc := continuous_parisiOptCtrl hβ ζ n x
    have hUb := abs_parisiOptCtrl_le_one hβ ζ n x
    have hopt := parisiDyadicInit_le_parisiCtrlValue_opt hβ ζ hn x
    have hle₀ := parisiCtrlValue_le_parisiDyadicInit hβ ζ₀ n hUc hUb x
    have hle₁ := parisiCtrlValue_le_parisiDyadicInit hβ ζ₁ n hUc hUb x
    have hpi := parisiCtrlValue_eq_integral_pi hβ ζ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 x
    have hpi₀ := parisiCtrlValue_eq_integral_pi hβ ζ₀ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 x
    have hpi₁ := parisiCtrlValue_eq_integral_pi hβ ζ₁ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 x
    have hint := integrable_parisiCtrlPayoff hβ ζ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 x
    have hint₀ := integrable_parisiCtrlPayoff hβ ζ₀ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 x
    have hint₁ := integrable_parisiCtrlPayoff hβ ζ₁ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 x
    have hpt : ∀ w : Fin (2 ^ n) → ℝ,
        parisiCtrlPayoff β ζ n U (2 ^ n) 0 Fin.elim0 x w ≤
          a.toReal * parisiCtrlPayoff β ζ₀ n U (2 ^ n) 0 Fin.elim0 x w +
            b.toReal * parisiCtrlPayoff β ζ₁ n U (2 ^ n) 0 Fin.elim0 x w := fun w ↦ by
      simp only [parisiCtrlPayoff]
      rw [parisiCtrlPathState_convexComb hab ζ₀ ζ₁ n U (2 ^ n) 0 Fin.elim0 x w,
        parisiCtrlPenalty_convexComb hab ζ₀ ζ₁ n U (2 ^ n) 0 Fin.elim0 w]
      have hTc := convexOn_parisiTerminal.2
        (Set.mem_univ (parisiCtrlPathState β ζ₀ n U (2 ^ n) 0 Fin.elim0 x w))
        (Set.mem_univ (parisiCtrlPathState β ζ₁ n U (2 ^ n) 0 Fin.elim0 x w))
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab_real
      simp only [smul_eq_mul] at hTc
      linarith
    have hcomb_int :
        parisiCtrlValue β ζ n U (2 ^ n) 0 Fin.elim0 x ≤
          a.toReal * parisiCtrlValue β ζ₀ n U (2 ^ n) 0 Fin.elim0 x +
            b.toReal * parisiCtrlValue β ζ₁ n U (2 ^ n) 0 Fin.elim0 x := by
      rw [hpi, hpi₀, hpi₁, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint₀.const_mul a.toReal) (hint₁.const_mul b.toReal)]
      exact integral_mono hint ((hint₀.const_mul a.toReal).add (hint₁.const_mul b.toReal)) hpt
    dsimp only [U] at hcomb_int
    have hmul₀ := mul_le_mul_of_nonneg_left hle₀ (ENNReal.toReal_nonneg (a := a))
    have hmul₁ := mul_le_mul_of_nonneg_left hle₁ (ENNReal.toReal_nonneg (a := b))
    linarith
  have hlim := tendsto_parisiDyadicInitGen hβ ζ x
  have hlim₀ := tendsto_parisiDyadicInitGen hβ ζ₀ x
  have hlim₁ := tendsto_parisiDyadicInitGen hβ ζ₁ x
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hrhs : Tendsto (fun n : ℕ ↦
      a.toReal * parisiDyadicInit β ζ₀ n x + b.toReal * parisiDyadicInit β ζ₁ n x +
        parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1) *
          (1 / 2 : ℝ) ^ n) atTop
      (𝓝 (a.toReal * parisiInit β ζ₀ x + b.toReal * parisiInit β ζ₁ x)) := by
    have h1 := ((hlim₀.const_mul a.toReal).add (hlim₁.const_mul b.toReal)).add
      (hpow.const_mul (parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1)))
    simpa [mul_zero, add_zero] using h1
  have hev : ∀ᶠ n : ℕ in atTop,
      parisiDyadicInit β ζ n x ≤
        a.toReal * parisiDyadicInit β ζ₀ n x + b.toReal * parisiDyadicInit β ζ₁ n x +
          parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1) *
            (1 / 2 : ℝ) ^ n :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (8 * pSpinCovSecondDeriv β 1)).mono fun n hn ↦ hconv_dyadic n hn
  exact le_of_tendsto_of_tendsto hlim hrhs hev

theorem parisiFunctional_convexComb_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ)
    {a b : ℝ≥0∞} (hab : a + b = 1) (ζ₀ ζ₁ : ParisiMeasure) :
    parisiFunctional β h (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) ≤
      a.toReal * parisiFunctional β h ζ₀ + b.toReal * parisiFunctional β h ζ₁ := by
  have ha_top : a ≠ ⊤ := by intro h0; rw [h0, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h0; rw [h0, add_top] at hab; exact ENNReal.top_ne_one hab
  let ζ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  have hinit := parisiInit_convexComb_le hβ hab ζ₀ ζ₁ h
  have hpen :
      (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) =
        a.toReal * (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₀ t) +
          b.toReal * (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) := by
    rw [integral_Icc_mul_parisiCDF_eq hβ ζ, integral_Icc_mul_parisiCDF_eq hβ ζ₀,
      integral_Icc_mul_parisiCDF_eq hβ ζ₁]
    have hθ_on : ContinuousOn (pSpinCovTheta β) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_id.mul (continuousOn_pSpinCovDeriv hβ)).sub (continuousOn_pSpinCovSeries hβ)
    have hcont : Continuous (fun q : Set.Icc (0 : ℝ) 1 ↦
        pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)) :=
      continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
        (hθ_on.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)))
    let g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
    have hg_eq : (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)) =
        (⇑g : Set.Icc (0 : ℝ) 1 → ℝ) :=
      (funext (BoundedContinuousFunction.mkOfCompact_apply ⟨_, hcont⟩)).symm
    have hi0 : Integrable (⇑g) (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)) :=
      g.integrable (μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
    have hi1 : Integrable (⇑g) (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)) :=
      g.integrable (μ := (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)))
    rw [hg_eq, ProbabilityMeasure.toMeasure_convexComb,
      integral_add_measure (hi0.smul_measure ha_top) (hi1.smul_measure hb_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  rw [parisiFunctional_def, parisiFunctional_def, parisiFunctional_def, hpen]
  linarith

end ParisiWeakConvexity

end ProbabilityTheory
