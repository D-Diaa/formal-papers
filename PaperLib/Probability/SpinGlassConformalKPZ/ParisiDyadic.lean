module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dyadic Convergence and Weak-$*$ Continuity of the Parisi Functional

Proves the $\alpha$-derivative bound for `parisiStepOp`, uniform exponential $O(2^{-n})$
convergence of `parisiDyadicInit β ζ n` to `parisiInit β ζ`, and weak-$*$ continuity of
`parisiFunctional β h` on `ParisiMeasure` for every admissible `β`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiAlphaAndDyadicConvergence

/-- Uniform variance/covariance moment bound constant for `parisiStepOp`. -/
noncomputable def parisiCovBound (V : ℝ) : ℝ :=
  2 * (parisiMomConst V 2 + parisiMomConst V 0 * parisiMomConst V 2)

lemma parisiCovBound_def (V : ℝ) :
    parisiCovBound V = 2 * (parisiMomConst V 2 + parisiMomConst V 0 * parisiMomConst V 2) := rfl

lemma parisiCovBound_nonneg (V : ℝ) : 0 ≤ parisiCovBound V := by
  unfold parisiCovBound
  have h0 := parisiMomConst_nonneg V 0
  have h2 := parisiMomConst_nonneg V 2
  positivity

private lemma parisiTiltCov_self_nonneg {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) {φ : ℝ → ℝ}
    (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
    {C : ℝ} {k : ℕ} (hφb : ∀ z, |φ z| ≤ C * (1 + |z| ^ k)) :
    0 ≤ parisiTiltCov α v f x φ φ := by
  rw [parisiTiltCov_symm_integral hf x hφm hφm hφb hφb]
  refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
  have hsq : (φ p.1 - φ p.2) * (φ p.1 - φ p.2) = (φ p.1 - φ p.2) ^ 2 := by ring
  rw [mul_assoc, hsq]
  positivity

private lemma parisiTiltExpect_shift_self {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) (φ : ℝ → ℝ) :
    parisiTiltExpect α v f x φ =
      (∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ∂(gaussianReal 0 1))⁻¹ *
        ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * φ z
          ∂(gaussianReal 0 1) := by
  have hzpos := parisiTiltZ_pos (α := α) (v := v) hf x
  have hc : Real.exp (α * f x) ≠ 0 := (Real.exp_pos _).ne'
  have heq1 : parisiTiltZ α v f x = Real.exp (α * f x) *
      ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ∂(gaussianReal 0 1) := by
    rw [parisiTiltZ_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have heq2 : (∫ z : ℝ, Real.exp (α * f (x + z * Real.sqrt v)) * φ z ∂(gaussianReal 0 1)) =
      Real.exp (α * f x) *
        ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * φ z
          ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [parisiTiltExpect_def, heq1, heq2, mul_inv]
  calc (Real.exp (α * f x))⁻¹ *
        (∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ∂gaussianReal 0 1)⁻¹ *
        (Real.exp (α * f x) *
          ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * φ z ∂gaussianReal 0 1)
      = ((Real.exp (α * f x))⁻¹ * Real.exp (α * f x)) *
          ((∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) ∂gaussianReal 0 1)⁻¹ *
            ∫ z : ℝ, Real.exp (α * (f (x + z * Real.sqrt v) - f x)) * φ z
              ∂gaussianReal 0 1) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

private lemma integrable_exp_mul_lip_shift {s v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (s * (f (x + z * Real.sqrt v) - f x)))
      (gaussianReal 0 1) := by
  simpa [mul_sub, Real.exp_sub] using
    (integrable_exp_alpha_step hf x).div_const (Real.exp (s * f x))

lemma parisiStepOp_alpha_bounds {α₁ α₂ v V : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (hv : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    0 ≤ parisiStepOp α₂ v f x - parisiStepOp α₁ v f x ∧
      parisiStepOp α₂ v f x - parisiStepOp α₁ v f x ≤
        (parisiCovBound V / 2) * (α₂ - α₁) * v := by
  let γ : Measure ℝ := gaussianReal 0 1
  let Y : ℝ → ℝ := fun z ↦ f (x + z * Real.sqrt v) - f x
  have hcontY : Continuous Y := by
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    exact (hcont.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
      continuous_const
  have hY_bound (z : ℝ) : |Y z| ≤ Real.sqrt v * (1 + |z| ^ 1) := by
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    have hp : |z| ≤ 1 + |z| ^ 1 := by simp only [pow_one]; linarith [abs_nonneg z]
    exact hd.trans (by nlinarith [Real.sqrt_nonneg v])
  have hY_abs (z : ℝ) : |Y z| ≤ Real.sqrt V * |z| := by
    have hd := hf (x + z * Real.sqrt v) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    exact hd.trans
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvV) (abs_nonneg z)).trans_eq
        (mul_comm _ _))
  have hY_lip (z₁ z₂ : ℝ) : |Y z₁ - Y z₂| ≤ 1 * Real.sqrt v * |z₁ - z₂| := by
    dsimp only [Y]
    rw [sub_sub_sub_cancel_right]
    have hd := hf (x + z₁ * Real.sqrt v) (x + z₂ * Real.sqrt v)
    have hdiff : x + z₁ * Real.sqrt v - (x + z₂ * Real.sqrt v) =
        (z₁ - z₂) * Real.sqrt v := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
    linarith [hd]
  let Z₀ : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (s * Y z) ∂γ
  let Z₁ : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (s * Y z) * Y z ∂γ
  let Z₂ : ℝ → ℝ := fun s ↦ ∫ z, Real.exp (s * Y z) * (Y z) ^ 2 ∂γ
  have hZ₀_pos (s : ℝ) : 0 < Z₀ s := by
    have heq : Z₀ s = Real.exp (-(s * f x)) * parisiTiltZ s v f x := by
      rw [parisiTiltZ_def, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
    rw [heq]; exact mul_pos (Real.exp_pos _) (parisiTiltZ_pos hf x)
  have hint_exp (s : ℝ) : Integrable (fun z ↦ Real.exp (s * Y z)) γ :=
    integrable_exp_mul_lip_shift hf x
  have hint_mul (s : ℝ) (k : ℕ) :
      Integrable (fun z ↦ Real.exp (s * Y z) * (Y z) ^ k) γ := by
    have hdom : Integrable (fun z ↦ (Real.sqrt V) ^ k *
        (Real.exp (|s| * Real.sqrt V * |z|) * |z| ^ k)) γ :=
      (integrable_exp_mul_abs_mul_pow_gaussianReal (|s| * Real.sqrt V) k).const_mul _
    refine hdom.mono' (((Real.continuous_exp.comp (continuous_const.mul hcontY)).mul
      (hcontY.pow k)).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
    have h1 : s * Y z ≤ |s| * Real.sqrt V * |z| := by
      calc s * Y z ≤ |s * Y z| := le_abs_self _
        _ = |s| * |Y z| := abs_mul _ _
        _ ≤ |s| * (Real.sqrt V * |z|) := mul_le_mul_of_nonneg_left (hY_abs z) (abs_nonneg s)
        _ = |s| * Real.sqrt V * |z| := by ring
    have h2 : |Y z| ^ k ≤ (Real.sqrt V) ^ k * |z| ^ k := by
      calc |Y z| ^ k ≤ (Real.sqrt V * |z|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hY_abs z) k
        _ = (Real.sqrt V) ^ k * |z| ^ k := mul_pow _ _ _
    calc Real.exp (s * Y z) * |Y z| ^ k
        ≤ Real.exp (|s| * Real.sqrt V * |z|) * ((Real.sqrt V) ^ k * |z| ^ k) :=
          mul_le_mul (Real.exp_le_exp.mpr h1) h2 (by positivity) (Real.exp_pos _).le
      _ = (Real.sqrt V) ^ k * (Real.exp (|s| * Real.sqrt V * |z|) * |z| ^ k) := by ring
  have hderiv_Z₀ (s : ℝ) (hs : s ∈ Metric.ball (1 / 2 : ℝ) 1) :
      HasDerivAt Z₀ (Z₁ s) s := by
    let F : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (t * Y z)
    let F' : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (t * Y z) * Y z
    let bnd : ℝ → ℝ := fun z ↦ Real.sqrt V * (Real.exp (2 * Real.sqrt V * |z|) * |z| ^ 1)
    have hbm : Integrable bnd γ :=
      (integrable_exp_mul_abs_mul_pow_gaussianReal (2 * Real.sqrt V) 1).const_mul (Real.sqrt V)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bnd)
      (Metric.isOpen_ball.mem_nhds hs)
      (Eventually.of_forall fun t ↦ (Real.continuous_exp.comp
        (continuous_const.mul hcontY)).aestronglyMeasurable)
      (hint_exp s) ((Real.continuous_exp.comp (continuous_const.mul hcontY)).mul
        hcontY).aestronglyMeasurable (ae_of_all _ fun z t ht ↦ ?_) hbm
      (ae_of_all _ fun z t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have ht2 : |t| ≤ 2 := by
        have hd : |t - 1 / 2| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t (1 / 2 : ℝ),
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hex : t * Y z ≤ 2 * Real.sqrt V * |z| := by
        calc t * Y z ≤ |t| * |Y z| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ 2 * (Real.sqrt V * |z|) := mul_le_mul ht2 (hY_abs z) (abs_nonneg _) (by norm_num)
          _ = 2 * Real.sqrt V * |z| := by ring
      calc Real.exp (t * Y z) * |Y z|
          ≤ Real.exp (2 * Real.sqrt V * |z|) * (Real.sqrt V * |z|) :=
            mul_le_mul (Real.exp_le_exp.mpr hex) (hY_abs z) (abs_nonneg _) (Real.exp_pos _).le
        _ = bnd z := by dsimp only [bnd]; rw [pow_one]; ring
    · have h1 := ((hasDerivAt_id t).mul_const (Y z)).exp
      exact h1.congr_deriv (by simp [F'])
  have hderiv_Z₁ (s : ℝ) (hs : s ∈ Metric.ball (1 / 2 : ℝ) 1) :
      HasDerivAt Z₁ (Z₂ s) s := by
    let F : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (t * Y z) * Y z
    let F' : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (t * Y z) * (Y z) ^ 2
    let bnd : ℝ → ℝ := fun z ↦
      (Real.sqrt V) ^ 2 * (Real.exp (2 * Real.sqrt V * |z|) * |z| ^ 2)
    have hbm : Integrable bnd γ :=
      (integrable_exp_mul_abs_mul_pow_gaussianReal (2 * Real.sqrt V) 2).const_mul
        ((Real.sqrt V) ^ 2)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bnd)
      (Metric.isOpen_ball.mem_nhds hs)
      (Eventually.of_forall fun t ↦ ((Real.continuous_exp.comp
        (continuous_const.mul hcontY)).mul hcontY).aestronglyMeasurable)
      (by simpa [pow_one] using hint_mul s 1)
      ((Real.continuous_exp.comp (continuous_const.mul hcontY)).mul
        (hcontY.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun z t ht ↦ ?_) hbm (ae_of_all _ fun z t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
      have ht2 : |t| ≤ 2 := by
        have hd : |t - 1 / 2| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t (1 / 2 : ℝ),
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      have hex : t * Y z ≤ 2 * Real.sqrt V * |z| := by
        calc t * Y z ≤ |t| * |Y z| := (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ 2 * (Real.sqrt V * |z|) := mul_le_mul ht2 (hY_abs z) (abs_nonneg _) (by norm_num)
          _ = 2 * Real.sqrt V * |z| := by ring
      have hsq : |Y z| ^ 2 ≤ (Real.sqrt V) ^ 2 * |z| ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_abs z) 2
      calc Real.exp (t * Y z) * |Y z| ^ 2
          ≤ Real.exp (2 * Real.sqrt V * |z|) * ((Real.sqrt V) ^ 2 * |z| ^ 2) :=
            mul_le_mul (Real.exp_le_exp.mpr hex) hsq (by positivity) (Real.exp_pos _).le
        _ = bnd z := by dsimp only [bnd]; ring
    · have h1 := (((hasDerivAt_id t).mul_const (Y z)).exp).mul_const (Y z)
      exact h1.congr_deriv (by dsimp only [F']; simp; ring)
  let ψ : ℝ → ℝ := fun s ↦ Real.log (Z₀ s)
  let ψ' : ℝ → ℝ := fun s ↦ Z₁ s / Z₀ s
  let ψ'' : ℝ → ℝ := fun s ↦ (Z₂ s * Z₀ s - (Z₁ s) ^ 2) / (Z₀ s) ^ 2
  have hmem_ball {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s ∈ Metric.ball (1 / 2 : ℝ) 1 := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have hderiv_ψ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : HasDerivAt ψ (ψ' s) s :=
    (hderiv_Z₀ s (hmem_ball hs0 hs1)).log (hZ₀_pos s).ne'
  have hderiv_ψ' {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : HasDerivAt ψ' (ψ'' s) s := by
    change HasDerivAt (fun t ↦ Z₁ t / Z₀ t) (ψ'' s) s
    exact ((hderiv_Z₁ s (hmem_ball hs0 hs1)).div (hderiv_Z₀ s (hmem_ball hs0 hs1))
      (hZ₀_pos s).ne').congr_deriv (by dsimp only [ψ'']; ring)
  have hψ''_eq (s : ℝ) : ψ'' s = parisiTiltCov s v f x Y Y := by
    have hE1 : parisiTiltExpect s v f x Y = Z₁ s / Z₀ s := by
      rw [parisiTiltExpect_shift_self hf x Y, div_eq_inv_mul]
    have hE2 : parisiTiltExpect s v f x (fun z ↦ Y z * Y z) = Z₂ s / Z₀ s := by
      have hsq : (fun z ↦ Y z * Y z) = fun z ↦ (Y z) ^ 2 := funext fun z ↦ (sq (Y z)).symm
      rw [hsq, parisiTiltExpect_shift_self hf x (fun z ↦ (Y z) ^ 2), div_eq_inv_mul]
    rw [parisiTiltCov_def, hE2, hE1]
    dsimp only [ψ'']
    field_simp [(hZ₀_pos s).ne']
  have hψ''_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      0 ≤ ψ'' s ∧ ψ'' s ≤ parisiCovBound V * v := by
    rw [hψ''_eq s]
    refine ⟨parisiTiltCov_self_nonneg hf x hcontY.aestronglyMeasurable hY_bound, ?_⟩
    have hle := abs_parisiTiltCov_le_of_lip hs0 hs1 hv hvV hf x hcontY.aestronglyMeasurable
      hcontY.aestronglyMeasurable hY_bound hY_bound zero_le_one zero_le_one hY_lip hY_lip
    simpa [parisiCovBound, mul_one] using (abs_le.mp hle).2
  let k : ℝ → ℝ := fun s ↦ s * ψ' s - ψ s
  have hk_zero : k 0 = 0 := by simp [k, ψ, Z₀, probReal_univ]
  have hderiv_k {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : HasDerivAt k (s * ψ'' s) s := by
    have h1 := ((hasDerivAt_id s).mul (hderiv_ψ' hs0 hs1)).sub (hderiv_ψ hs0 hs1)
    exact h1.congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hk_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      0 ≤ k s ∧ k s ≤ (parisiCovBound V / 2) * v * s ^ 2 := by
    have hmono : MonotoneOn k (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hderiv_k ht.1 ht.2).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_k (interior_subset ht).1 (interior_subset ht).2).hasDerivWithinAt)
        fun t ht ↦ mul_nonneg (interior_subset ht).1
          (hψ''_bounds (interior_subset ht).1 (interior_subset ht).2).1
    have hlo : 0 ≤ k s := hk_zero ▸ hmono ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
    let g : ℝ → ℝ := fun t ↦ (parisiCovBound V / 2) * v * t ^ 2 - k t
    have hderiv_g {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
        HasDerivAt g (t * (parisiCovBound V * v - ψ'' t)) t := by
      have h1 := ((hasDerivAt_pow 2 t).const_mul ((parisiCovBound V / 2) * v)).sub
        (hderiv_k ht0 ht1)
      exact h1.congr_deriv (by ring)
    have hmono_g : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hderiv_g ht.1 ht.2).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_g (interior_subset ht).1 (interior_subset ht).2).hasDerivWithinAt)
        fun t ht ↦ mul_nonneg (interior_subset ht).1
          (sub_nonneg.mpr (hψ''_bounds (interior_subset ht).1 (interior_subset ht).2).2)
    have hg0 : g 0 = 0 := by simp [g, hk_zero]
    have hhi : 0 ≤ g s := hg0 ▸ hmono_g ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
    exact ⟨hlo, sub_nonneg.mp hhi⟩
  have hstep_pos {s : ℝ} (hs : 0 < s) : parisiStepOp s v f x = f x + s⁻¹ * ψ s := by
    rw [parisiStepOp_eq_log_tiltZ hs, parisiTiltZ_def]
    have heq : (∫ z : ℝ, Real.exp (s * f (x + z * Real.sqrt v)) ∂γ) =
        Real.exp (s * f x) * Z₀ s := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; dsimp only [Y]; ring
    change s⁻¹ * Real.log (∫ z : ℝ, Real.exp (s * f (x + z * Real.sqrt v)) ∂γ) = _
    rw [heq, Real.log_mul (Real.exp_pos _).ne' (hZ₀_pos s).ne', Real.log_exp]
    have hsne : s ≠ 0 := hs.ne'
    dsimp only [ψ]; field_simp [hsne]
  have hderiv_step {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
      HasDerivAt (fun t ↦ parisiStepOp t v f x) (k s / s ^ 2) s := by
    have hlin : HasDerivAt (fun t ↦ f x + t⁻¹ * ψ t)
        (0 + ((-s ^ 2)⁻¹ * ψ s + s⁻¹ * ψ' s)) s := by
      have hinv := hasDerivAt_inv hs0.ne'
      have hp := hinv.mul (hderiv_ψ hs0.le hs1)
      have h0 := (hasDerivAt_const s (f x)).add hp
      refine h0.congr_deriv ?_
      ring_nf
    have hcongr : (fun t ↦ parisiStepOp t v f x) =ᶠ[𝓝 s] fun t ↦ f x + t⁻¹ * ψ t := by
      filter_upwards [Ioi_mem_nhds hs0] with t ht using hstep_pos ht
    refine (hlin.congr_of_eventuallyEq hcongr).congr_deriv ?_
    dsimp only [k]; field_simp [hs0.ne']; ring
  have hsub_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
      0 ≤ parisiStepOp b v f x - parisiStepOp a v f x ∧
        parisiStepOp b v f x - parisiStepOp a v f x ≤ (parisiCovBound V / 2) * (b - a) * v := by
    let F : ℝ → ℝ := fun t ↦ parisiStepOp t v f x
    have hmono : MonotoneOn F (Set.Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun t ht ↦
          (hderiv_step (ha.trans_le ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv_step (ha.trans_le (interior_subset ht).1)
          ((interior_subset ht).2.trans hb)).hasDerivWithinAt)
        fun t ht ↦ div_nonneg
          (hk_bounds (ha.le.trans (interior_subset ht).1) ((interior_subset ht).2.trans hb)).1
          (sq_nonneg t)
    have hlo : 0 ≤ F b - F a := sub_nonneg.mpr (hmono (Set.left_mem_Icc.mpr hab)
      (Set.right_mem_Icc.mpr hab) hab)
    have hup : F b - F a ≤ (parisiCovBound V / 2) * v * (b - a) := by
      have hderiv_w : ∀ t ∈ Set.Icc a b,
          HasDerivWithinAt F (k t / t ^ 2) (Set.Icc a b) t :=
        fun t ht ↦ (hderiv_step (ha.trans_le ht.1) (ht.2.trans hb)).hasDerivWithinAt
      have hbound : ∀ t ∈ Set.Icc a b,
          ‖k t / t ^ 2‖ ≤ (parisiCovBound V / 2) * v := fun t ht ↦ by
        have ht0 : 0 < t := ha.trans_le ht.1
        have ht1 : t ≤ 1 := ht.2.trans hb
        have hkb := hk_bounds ht0.le ht1
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hkb.1 (sq_nonneg t)),
          div_le_iff₀ (sq_pos_of_pos ht0)]
        exact hkb.2
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_w hbound
        (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg hlo] at hmvt
      linarith
    exact ⟨hlo, by linarith⟩
  rcases hα₁.eq_or_lt with rfl | hα₁pos
  · rcases hα₁₂.eq_or_lt with rfl | hα₂pos
    · simp
    · have htend_zero : Tendsto (fun ε : ℝ ↦ parisiStepOp ε v f x) (𝓝[>] 0)
          (𝓝 (parisiStepOp 0 v f x)) := by
        have hψ0 : ψ 0 = 0 := by simp [ψ, Z₀, probReal_univ]
        have hd0 : HasDerivAt ψ (ψ' 0) 0 := hderiv_ψ le_rfl zero_le_one
        have hslope : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ψ ε) (𝓝[≠] 0) (𝓝 (ψ' 0)) := by
          have hs := (hasDerivAt_iff_tendsto_slope.mp hd0)
          refine hs.congr fun ε ↦ ?_
          simp [slope, vsub_eq_sub, hψ0]
        have hstep_lim : Tendsto (fun ε : ℝ ↦ f x + ε⁻¹ * ψ ε) (𝓝[>] 0) (𝓝 (f x + ψ' 0)) :=
          tendsto_const_nhds.add (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
        have hval0 : f x + ψ' 0 = parisiStepOp 0 v f x := by
          have hz0 : Z₀ 0 = 1 := by simp [Z₀, probReal_univ]
          have hz1 : Z₁ 0 = ∫ z, Y z ∂γ := by simp [Z₁]
          rw [parisiStepOp_zero_left]
          have hf_int : Integrable (fun z ↦ f (x + z * Real.sqrt v)) γ := by
            have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦
              Metric.continuousAt_iff.mpr fun ε hε ↦
                ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
            refine ((integrable_const (|f x|)).add
              ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul
                (Real.sqrt v))).mono'
              ((hcont.comp (continuous_const.add
                (continuous_id.mul continuous_const))).aestronglyMeasurable)
              (ae_of_all _ fun z ↦ ?_)
            rw [Real.norm_eq_abs]
            have hd := hf (x + z * Real.sqrt v) x
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
            simp only [Pi.add_apply]
            linarith [abs_sub_abs_le_abs_sub (f (x + z * Real.sqrt v)) (f x)]
          dsimp only [ψ']
          rw [hz1, hz0, div_one]
          simp only [Y]
          rw [integral_sub hf_int (integrable_const _), integral_const, probReal_univ, one_smul]
          ring
        rw [← hval0]
        refine hstep_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hstep_pos hε).symm
      have h_ev_lo : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ parisiStepOp α₂ v f x - parisiStepOp ε v f x := by
        filter_upwards [Ioo_mem_nhdsGT hα₂pos] with ε hε
        exact (hsub_pos hε.1 hε.2.le hα₂).1
      have h_ev_hi : ∀ᶠ ε in 𝓝[>] 0,
          parisiStepOp α₂ v f x - parisiStepOp ε v f x ≤
            (parisiCovBound V / 2) * (α₂ - ε) * v := by
        filter_upwards [Ioo_mem_nhdsGT hα₂pos] with ε hε
        exact (hsub_pos hε.1 hε.2.le hα₂).2
      have hlim_diff : Tendsto (fun ε : ℝ ↦ parisiStepOp α₂ v f x - parisiStepOp ε v f x)
          (𝓝[>] 0) (𝓝 (parisiStepOp α₂ v f x - parisiStepOp 0 v f x)) :=
        tendsto_const_nhds.sub htend_zero
      have hlim_rhs : Tendsto (fun ε : ℝ ↦ (parisiCovBound V / 2) * (α₂ - ε) * v)
          (𝓝[>] 0) (𝓝 ((parisiCovBound V / 2) * (α₂ - 0) * v)) :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).mul
          continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact ⟨ge_of_tendsto hlim_diff h_ev_lo, le_of_tendsto_of_tendsto hlim_diff hlim_rhs h_ev_hi⟩
  · exact hsub_pos hα₁pos hα₁₂ hα₂

lemma parisiStepOp_alpha_mono {α₁ α₂ v V : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (hv : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiStepOp α₁ v f x ≤ parisiStepOp α₂ v f x :=
  sub_nonneg.mp (parisiStepOp_alpha_bounds hα₁ hα₁₂ hα₂ hv hvV hf x).1

lemma parisiStepOp_alpha_sub_leGen {α₁ α₂ v V : ℝ} (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ ≤ 1) (hv : 0 ≤ v) (hvV : v ≤ V) {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x : ℝ) :
    parisiStepOp α₂ v f x - parisiStepOp α₁ v f x ≤
      (parisiCovBound V / 2) * (α₂ - α₁) * v :=
  (parisiStepOp_alpha_bounds hα₁ hα₁₂ hα₂ hv hvV hf x).2

lemma parisiCDF_nonnegGen (ζ : ParisiMeasure) (t : ℝ) : 0 ≤ parisiCDF ζ t := by
  rw [parisiCDF_def]; exact MeasureTheory.measureReal_nonneg

lemma parisiCDF_le_oneGen (ζ : ParisiMeasure) (t : ℝ) : parisiCDF ζ t ≤ 1 := by
  rw [parisiCDF_def]
  exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

lemma parisiCDF_monoGen (ζ : ParisiMeasure) : Monotone (parisiCDF ζ) := fun _ _ hst ↦
  MeasureTheory.measureReal_mono fun _ hu ↦ le_trans hu hst

lemma parisiCDF_of_ge_one (ζ : ParisiMeasure) {t : ℝ} (ht : 1 ≤ t) : parisiCDF ζ t = 1 :=
  le_antisymm (parisiCDF_le_oneGen ζ t) (parisiCDF_one ζ ▸ parisiCDF_monoGen ζ ht)

lemma parisiDyadicBackward_succ_lt (β : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ)
    (hm : m < 2 ^ n) :
    parisiDyadicBackward β ζ n (m + 1) =
      let r : ℕ := 2 ^ n - 1 - m
      let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
      let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR)
        (parisiDyadicBackward β ζ n m) := by
  change (if m < 2 ^ n then _ else _) = _
  split_ifs
  rfl

lemma parisiDyadicBackward_succ_of_not_lt (β : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ)
    (hm : ¬ m < 2 ^ n) :
    parisiDyadicBackward β ζ n (m + 1) = parisiDyadicBackward β ζ n m := by
  change (if m < 2 ^ n then _ else _) = _
  split_ifs
  rfl

lemma parisiDyadicBackward_lipschitz_one (β : ℕ → ℝ) (ζ : ParisiMeasure) (n m : ℕ) (x y : ℝ) :
    |parisiDyadicBackward β ζ n m x - parisiDyadicBackward β ζ n m y| ≤ |x - y| := by
  induction m generalizing x y with
  | zero => exact abs_parisiTerminal_sub_le x y
  | succ m ih =>
    by_cases hm : m < 2 ^ n
    · rw [parisiDyadicBackward_succ_lt β ζ n m hm]
      exact parisiStepOp_lipschitz_one (parisiCDF_nonnegGen ζ _) ih x y
    · rw [parisiDyadicBackward_succ_of_not_lt β ζ n m hm]
      exact ih x y

lemma parisiDyadicInit_lipschitz_one (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x y : ℝ) :
    |parisiDyadicInit β ζ n x - parisiDyadicInit β ζ n y| ≤ |x - y| :=
  parisiDyadicBackward_lipschitz_one β ζ n (2 ^ n) x y

lemma pSpinCovDeriv_sub_le_secondDeriv_mul {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    pSpinCovDeriv β b - pSpinCovDeriv β a ≤ pSpinCovSecondDeriv β 1 * (b - a) := by
  have hd : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (pSpinCovDeriv β) (pSpinCovSecondDeriv β t) (Set.Icc a b) t :=
    fun t ht ↦ (hasDerivAt_pSpinCovDeriv hβ
      (abs_le.mpr ⟨by linarith [ha0, ht.1], ht.2.trans hb1⟩)).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc a b, ‖pSpinCovSecondDeriv β t‖ ≤ pSpinCovSecondDeriv β 1 :=
    fun t ht ↦ by
      have ht0 : 0 ≤ t := ha0.trans ht.1
      have ht1 : t ≤ 1 := ht.2.trans hb1
      rw [Real.norm_eq_abs, abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht0),
        pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
      exact (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith, ht1⟩)).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left
          ((pow_le_one₀ ht0 ht1).trans_eq (one_pow k).symm) (by positivity))
        (hβ.summable_covSecondDeriv (by norm_num))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  exact (le_abs_self _).trans hmvt

lemma parisiDyadicBackward_succ_bounds {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n j : ℕ) (hj : j ≤ 2 ^ n) :
    ∀ x : ℝ, 0 ≤ parisiDyadicBackward β ζ (n + 1) (2 * j) x -
          parisiDyadicBackward β ζ n j x ∧
      parisiDyadicBackward β ζ (n + 1) (2 * j) x - parisiDyadicBackward β ζ n j x ≤
        (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1 *
          (1 / 2 : ℝ) ^ (n + 1) *
          (1 - parisiCDF ζ (((2 ^ n - j : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  induction j with
  | zero =>
    intro x
    simp only [mul_zero, parisiDyadicBackward_zero, sub_self, Nat.sub_zero]
    refine ⟨le_rfl, ?_⟩
    have hq1 : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n = 1 := by simp
    rw [hq1, parisiCDF_one, sub_self, mul_zero]
  | succ j ih =>
    intro x
    have hj_lt : j < 2 ^ n := Nat.lt_of_succ_le hj
    have hj_le : j ≤ 2 ^ n := hj_lt.le
    have h2j_lt : 2 * j < 2 ^ (n + 1) := by rw [pow_succ']; omega
    have h2j1_lt : 2 * j + 1 < 2 ^ (n + 1) := by rw [pow_succ']; omega
    set r : ℕ := 2 ^ n - 1 - j
    have hrSucc : r + 1 = 2 ^ n - j := by omega
    have hr_idx1 : 2 ^ (n + 1) - 1 - 2 * j = 2 * r + 1 := by rw [pow_succ']; omega
    have hr_idx2 : 2 ^ (n + 1) - 1 - (2 * j + 1) = 2 * r := by rw [pow_succ']; omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qM : ℝ := ((2 * r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    have hqR_eq : qR = ((2 * r : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
      dsimp only [qR]; rw [pow_succ']; push_cast; ring
    have hqNext_eq : qNext = (((2 * r + 1 + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ (n + 1) := by
      dsimp only [qNext]; rw [pow_succ']; push_cast; ring
    have hqR0 : 0 ≤ qR := by positivity
    have hqRM : qR ≤ qM := by
      rw [hqR_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 * r ≤ 2 * r + 1))
        (by positivity)
    have hqMNext : qM ≤ qNext := by
      rw [hqNext_eq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * r + 1 + 1))
        (by positivity)
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hqM1 : qM ≤ 1 := hqMNext.trans hqNext1
    have hqR1 : qR ≤ 1 := hqRM.trans hqM1
    let V := pSpinCovDeriv β 1
    let v₁ := pSpinCovDeriv β qM - pSpinCovDeriv β qR
    let v₂ := pSpinCovDeriv β qNext - pSpinCovDeriv β qM
    have hv₁0 : 0 ≤ v₁ := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqR1⟩ ⟨hqR0.trans hqRM, hqM1⟩ hqRM)
    have hv₂0 : 0 ≤ v₂ := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqRM, hqM1⟩
        ⟨hqR0.trans (hqRM.trans hqMNext), hqNext1⟩ hqMNext)
    have hv₁V : v₁ ≤ V := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqRM, hqM1⟩ ⟨zero_le_one, le_rfl⟩ hqM1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    have hv₂V : v₂ ≤ V := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans (hqRM.trans hqMNext), hqNext1⟩
        ⟨zero_le_one, le_rfl⟩ hqNext1
      linarith [pSpinCovDeriv_nonneg (hqR0.trans hqRM) (β := β)]
    have hv_sum : pSpinCovDeriv β qNext - pSpinCovDeriv β qR = v₁ + v₂ := by
      dsimp only [v₁, v₂]; ring
    let f₀ := parisiDyadicBackward β ζ n j
    let g₀ := parisiDyadicBackward β ζ (n + 1) (2 * j)
    have hf₀_lip : ∀ a b, |f₀ a - f₀ b| ≤ |a - b| := parisiDyadicBackward_lipschitz_one β ζ n j
    have hg₀_lip : ∀ a b, |g₀ a - g₀ b| ≤ |a - b| :=
      parisiDyadicBackward_lipschitz_one β ζ (n + 1) (2 * j)
    have hf_step : parisiDyadicBackward β ζ n (j + 1) x =
        parisiStepOp (parisiCDF ζ qR) v₁ (parisiStepOp (parisiCDF ζ qR) v₂ f₀) x := by
      rw [parisiDyadicBackward_succ_lt β ζ n j hj_lt]
      change parisiStepOp (parisiCDF ζ qR) (pSpinCovDeriv β qNext - pSpinCovDeriv β qR) f₀ x = _
      rw [hv_sum, ← parisiStepOp_semigroupGen (parisiCDF_nonnegGen ζ qR) hv₁0 hv₂0 hf₀_lip x]
    have hg_step : parisiDyadicBackward β ζ (n + 1) (2 * (j + 1)) x =
        parisiStepOp (parisiCDF ζ qR) v₁ (parisiStepOp (parisiCDF ζ qM) v₂ g₀) x := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring,
        parisiDyadicBackward_succ_lt β ζ (n + 1) (2 * j + 1) h2j1_lt,
        parisiDyadicBackward_succ_lt β ζ (n + 1) (2 * j) h2j_lt]
      change parisiStepOp _ _ (parisiStepOp _ _ g₀) x = _
      rw [hr_idx2, hr_idx1, ← hqR_eq, ← hqNext_eq]
    have hmid_le : ∀ y, parisiStepOp (parisiCDF ζ qR) v₂ f₀ y ≤
        parisiStepOp (parisiCDF ζ qM) v₂ g₀ y := fun y ↦ by
      have h1 : parisiStepOp (parisiCDF ζ qR) v₂ f₀ y ≤
          parisiStepOp (parisiCDF ζ qM) v₂ f₀ y :=
        parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ qR) (parisiCDF_monoGen ζ hqRM)
          (parisiCDF_le_oneGen ζ qM) hv₂0 hv₂V hf₀_lip y
      have h2 : parisiStepOp (parisiCDF ζ qM) v₂ f₀ y ≤
          parisiStepOp (parisiCDF ζ qM) v₂ g₀ y :=
        parisiStepOp_mono (parisiCDF_nonnegGen ζ qM) hf₀_lip hg₀_lip
          (fun z ↦ sub_nonneg.mp (ih hj_le z).1) y
      exact h1.trans h2
    have hlo : 0 ≤ parisiDyadicBackward β ζ (n + 1) (2 * (j + 1)) x -
        parisiDyadicBackward β ζ n (j + 1) x := by
      rw [hf_step, hg_step, sub_nonneg]
      exact parisiStepOp_mono (parisiCDF_nonnegGen ζ qR)
        (parisiStepOp_lipschitz_one (parisiCDF_nonnegGen ζ qR) hf₀_lip)
        (parisiStepOp_lipschitz_one (parisiCDF_nonnegGen ζ qM) hg₀_lip) hmid_le x
    let Eprev := (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
      (1 - parisiCDF ζ qNext)
    have hih_Eprev : ∀ y, |g₀ y - f₀ y| ≤ Eprev := fun y ↦ by
      have hy := ih hj_le y
      have heq : (((2 ^ n - j : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
        dsimp only [qNext]; rw [← hrSucc]
      rw [abs_of_nonneg hy.1]
      exact hy.2.trans_eq (by dsimp only [Eprev]; rw [heq])
    have hstep1 : ∀ y, |parisiStepOp (parisiCDF ζ qM) v₂ g₀ y -
        parisiStepOp (parisiCDF ζ qM) v₂ f₀ y| ≤ Eprev := fun y ↦
      abs_parisiStepOp_sub_leGen (parisiCDF_nonnegGen ζ qM) hg₀_lip hf₀_lip hih_Eprev y
    have hv₂_step : v₂ ≤ pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) := by
      have hsub := pSpinCovDeriv_sub_le_secondDeriv_mul hβ (hqR0.trans hqRM) hqMNext hqNext1
      have hdiff : qNext - qM = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [hqNext_eq]; dsimp only [qM]; push_cast; rw [one_div, inv_pow]; ring
      exact hsub.trans_eq (by rw [hdiff])
    have hstep2 : ∀ y, |parisiStepOp (parisiCDF ζ qM) v₂ f₀ y -
        parisiStepOp (parisiCDF ζ qR) v₂ f₀ y| ≤
        (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
          (parisiCDF ζ qNext - parisiCDF ζ qR) := fun y ↦ by
      have hbd := parisiStepOp_alpha_sub_leGen (parisiCDF_nonnegGen ζ qR) (parisiCDF_monoGen ζ hqRM)
        (parisiCDF_le_oneGen ζ qM) hv₂0 hv₂V hf₀_lip y
      have hnn : 0 ≤ parisiStepOp (parisiCDF ζ qM) v₂ f₀ y -
          parisiStepOp (parisiCDF ζ qR) v₂ f₀ y :=
        sub_nonneg.mpr (parisiStepOp_alpha_mono
          (parisiCDF_nonnegGen ζ qR) (parisiCDF_monoGen ζ hqRM)
          (parisiCDF_le_oneGen ζ qM) hv₂0 hv₂V hf₀_lip y)
      rw [abs_of_nonneg hnn]
      have hα_le : parisiCDF ζ qM - parisiCDF ζ qR ≤ parisiCDF ζ qNext - parisiCDF ζ qR :=
        sub_le_sub_right (parisiCDF_monoGen ζ hqMNext) _
      have hα_nn : 0 ≤ parisiCDF ζ qM - parisiCDF ζ qR :=
        sub_nonneg.mpr (parisiCDF_monoGen ζ hqRM)
      have hcov_nn : 0 ≤ parisiCovBound V / 2 := div_nonneg (parisiCovBound_nonneg V) zero_le_two
      have h2_nn : 0 ≤ pSpinCovSecondDeriv β 1 := pSpinCovSecondDeriv_nonneg zero_le_one
      have hαN_nn : 0 ≤ parisiCovBound V / 2 * (parisiCDF ζ qNext - parisiCDF ζ qR) :=
        mul_nonneg hcov_nn (sub_nonneg.mpr (parisiCDF_monoGen ζ (hqRM.trans hqMNext)))
      calc parisiStepOp (parisiCDF ζ qM) v₂ f₀ y - parisiStepOp (parisiCDF ζ qR) v₂ f₀ y
          ≤ (parisiCovBound V / 2) * (parisiCDF ζ qM - parisiCDF ζ qR) * v₂ := hbd
        _ ≤ (parisiCovBound V / 2) * (parisiCDF ζ qNext - parisiCDF ζ qR) *
              (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hα_le hcov_nn) hv₂_step hv₂0 hαN_nn
        _ = (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
              (parisiCDF ζ qNext - parisiCDF ζ qR) := by ring
    have hmid_bd : ∀ y, |parisiStepOp (parisiCDF ζ qM) v₂ g₀ y -
        parisiStepOp (parisiCDF ζ qR) v₂ f₀ y| ≤
        (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
          (1 - parisiCDF ζ qR) := fun y ↦ by
      calc |parisiStepOp (parisiCDF ζ qM) v₂ g₀ y - parisiStepOp (parisiCDF ζ qR) v₂ f₀ y|
          ≤ |parisiStepOp (parisiCDF ζ qM) v₂ g₀ y - parisiStepOp (parisiCDF ζ qM) v₂ f₀ y| +
              |parisiStepOp (parisiCDF ζ qM) v₂ f₀ y -
                parisiStepOp (parisiCDF ζ qR) v₂ f₀ y| :=
            abs_sub_le _ _ _
        _ ≤ Eprev + (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
              (parisiCDF ζ qNext - parisiCDF ζ qR) := add_le_add (hstep1 y) (hstep2 y)
        _ = (parisiCovBound V / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ (n + 1) *
              (1 - parisiCDF ζ qR) := by dsimp only [Eprev]; ring
    have hhi := abs_parisiStepOp_sub_leGen (v := v₁) (parisiCDF_nonnegGen ζ qR)
      (parisiStepOp_lipschitz_one (parisiCDF_nonnegGen ζ qM) hg₀_lip)
      (parisiStepOp_lipschitz_one (parisiCDF_nonnegGen ζ qR) hf₀_lip) hmid_bd x
    rw [← hg_step, ← hf_step, abs_of_nonneg hlo] at hhi
    refine ⟨hlo, hhi.trans_eq ?_⟩
    have hr_sub : 2 ^ n - (j + 1) = r := by omega
    rw [hr_sub]

lemma parisiDyadicInit_mono {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (x : ℝ) : Monotone (fun n : ℕ ↦ parisiDyadicInit β ζ n x) :=
  monotone_nat_of_le_succ fun n ↦ by
    have h := (parisiDyadicBackward_succ_bounds hβ ζ n (2 ^ n) le_rfl x).1
    rw [parisiDyadicInit_def, parisiDyadicInit_def, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
    exact sub_nonneg.mp h

lemma parisiDyadicInit_succ_sub_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    parisiDyadicInit β ζ (n + 1) x - parisiDyadicInit β ζ n x ≤
      (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1 *
        (1 / 2 : ℝ) ^ (n + 1) := by
  have h := (parisiDyadicBackward_succ_bounds hβ ζ n (2 ^ n) le_rfl x).2
  rw [parisiDyadicInit_def, parisiDyadicInit_def, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
  have hnn : 0 ≤ (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1 *
      (1 / 2 : ℝ) ^ (n + 1) := by
    refine mul_nonneg (mul_nonneg (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
      (pSpinCovSecondDeriv_nonneg zero_le_one)) (by positivity)
  have h1 : 1 - parisiCDF ζ (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ 1 := by
    linarith [parisiCDF_nonnegGen ζ (((2 ^ n - 2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ n)]
  exact h.trans (mul_le_of_le_one_right hnn h1)

lemma abs_parisiInit_sub_parisiDyadicInit_leGen {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    |parisiInit β ζ x - parisiDyadicInit β ζ n x| ≤
      (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n := by
  let C : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
    (pSpinCovSecondDeriv_nonneg zero_le_one)
  have hdiff (k m : ℕ) : parisiDyadicInit β ζ (k + m) x - parisiDyadicInit β ζ k x ≤
      C * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := parisiDyadicInit_succ_sub_le hβ ζ (k + m) x
      have hstep : parisiDyadicInit β ζ (k + (m + 1)) x - parisiDyadicInit β ζ k x =
          (parisiDyadicInit β ζ (k + m) x - parisiDyadicInit β ζ k x) +
            (parisiDyadicInit β ζ (k + m + 1) x - parisiDyadicInit β ζ (k + m) x) := by
        rw [show k + (m + 1) = k + m + 1 by ring]; ring
      have hrhs : C * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + m)) +
          C * (1 / 2 : ℝ) ^ (k + m + 1) =
          C * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ (k + (m + 1))) := by
        rw [show k + (m + 1) = k + m + 1 by ring, pow_succ]; ring
      rw [hstep, ← hrhs]
      exact add_le_add ih h1
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ parisiDyadicInit β ζ m x) := by
    refine ⟨parisiDyadicInit β ζ 0 x + C * (1 / 2 : ℝ) ^ 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    have h0 := hdiff 0 m
    rw [zero_add] at h0
    have hnn : 0 ≤ C * (1 / 2 : ℝ) ^ m := mul_nonneg hC (by positivity)
    linarith [h0, hnn]
  have htend : Tendsto (fun m : ℕ ↦ parisiDyadicInit β ζ m x) atTop (𝓝 (parisiInit β ζ x)) := by
    rw [parisiInit_def]
    have ht := tendsto_atTop_ciSup (parisiDyadicInit_mono hβ ζ x) hbdd
    rw [ht.limUnder_eq]
    exact ht
  have htend_shift : Tendsto (fun m : ℕ ↦ parisiDyadicInit β ζ (n + m) x) atTop
      (𝓝 (parisiInit β ζ x)) :=
    htend.comp ((tendsto_add_atTop_nat n).congr fun m ↦ add_comm m n)
  have hle_init : parisiDyadicInit β ζ n x ≤ parisiInit β ζ x :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_shift
      (Eventually.of_forall fun m ↦ parisiDyadicInit_mono hβ ζ x (Nat.le_add_right n m))
  have hup : parisiInit β ζ x - parisiDyadicInit β ζ n x ≤ C * (1 / 2 : ℝ) ^ n := by
    have h1 : Tendsto (fun m : ℕ ↦ parisiDyadicInit β ζ (n + m) x - parisiDyadicInit β ζ n x)
        atTop (𝓝 (parisiInit β ζ x - parisiDyadicInit β ζ n x)) :=
      htend_shift.sub tendsto_const_nhds
    exact le_of_tendsto h1 (Eventually.of_forall fun m ↦
      (hdiff n m).trans (mul_le_mul_of_nonneg_left
        (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (n + m)]) hC))
  rw [abs_of_nonneg (sub_nonneg.mpr hle_init)]
  exact hup

lemma tendsto_parisiDyadicInitGen {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ parisiDyadicInit β ζ n x) atTop (𝓝 (parisiInit β ζ x)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let C : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1
  have ht : Tendsto (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h1 := abs_parisiInit_sub_parisiDyadicInit_leGen hβ ζ n x
  have h2 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg
    (div_nonneg (parisiCovBound_nonneg _) zero_le_two) (pSpinCovSecondDeriv_nonneg zero_le_one))
    (by positivity))] at h2
  exact h1.trans_lt h2

lemma abs_parisiInit_sub_leGen {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (x y : ℝ) :
    |parisiInit β ζ x - parisiInit β ζ y| ≤ |x - y| :=
  le_of_tendsto ((tendsto_parisiDyadicInitGen hβ ζ x).sub (tendsto_parisiDyadicInitGen hβ ζ y)).abs
    (Eventually.of_forall fun n ↦ parisiDyadicInit_lipschitz_one β ζ n x y)

lemma abs_parisiDyadicBackward_sub_of_cdf_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ₁ ζ₂ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) (x : ℝ) :
    |parisiDyadicBackward β ζ₁ n m x - parisiDyadicBackward β ζ₂ n m x| ≤
      (parisiCovBound (pSpinCovDeriv β 1) / 2) *
        ∑ r ∈ Finset.Ico (2 ^ n - m) (2 ^ n),
          |parisiCDF ζ₁ ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₂ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    set r : ℕ := 2 ^ n - 1 - m
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqRNext : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqRNext.trans hqNext1⟩ ⟨hqR0.trans hqRNext, hqNext1⟩
        hqRNext)
    have hvV : v ≤ pSpinCovDeriv β 1 := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqRNext, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
        hqNext1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    let α₁ := parisiCDF ζ₁ qR
    let α₂ := parisiCDF ζ₂ qR
    let f₁ := parisiDyadicBackward β ζ₁ n m
    let f₂ := parisiDyadicBackward β ζ₂ n m
    have hf₁_lip : ∀ a b, |f₁ a - f₁ b| ≤ |a - b| := parisiDyadicBackward_lipschitz_one β ζ₁ n m
    have hf₂_lip : ∀ a b, |f₂ a - f₂ b| ≤ |a - b| := parisiDyadicBackward_lipschitz_one β ζ₂ n m
    have h1 : |parisiStepOp α₁ v f₁ x - parisiStepOp α₂ v f₁ x| ≤
        (parisiCovBound (pSpinCovDeriv β 1) / 2) * |α₁ - α₂| * v := by
      rcases le_total α₁ α₂ with hle | hle
      · rw [abs_sub_comm (parisiStepOp α₁ v f₁ x), abs_sub_comm α₁ α₂]
        have hbd := parisiStepOp_alpha_sub_leGen (parisiCDF_nonnegGen ζ₁ qR) hle
          (parisiCDF_le_oneGen ζ₂ qR) hv0 hvV hf₁_lip x
        have hnn := sub_nonneg.mpr (parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ₁ qR) hle
          (parisiCDF_le_oneGen ζ₂ qR) hv0 hvV hf₁_lip x)
        rwa [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
      · have hbd := parisiStepOp_alpha_sub_leGen (parisiCDF_nonnegGen ζ₂ qR) hle
          (parisiCDF_le_oneGen ζ₁ qR) hv0 hvV hf₁_lip x
        have hnn := sub_nonneg.mpr (parisiStepOp_alpha_mono (parisiCDF_nonnegGen ζ₂ qR) hle
          (parisiCDF_le_oneGen ζ₁ qR) hv0 hvV hf₁_lip x)
        rwa [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h2 : |parisiStepOp α₂ v f₁ x - parisiStepOp α₂ v f₂ x| ≤
        (parisiCovBound (pSpinCovDeriv β 1) / 2) *
          ∑ s ∈ Finset.Ico (2 ^ n - m) (2 ^ n),
            |parisiCDF ζ₁ ((s : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ₂ ((s : ℝ) / (2 : ℝ) ^ n)| *
              (pSpinCovDeriv β (((s + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((s : ℝ) / (2 : ℝ) ^ n)) :=
      abs_parisiStepOp_sub_leGen (parisiCDF_nonnegGen ζ₂ qR) hf₁_lip hf₂_lip (ih hlt.le) x
    have hIco : Finset.Ico (2 ^ n - (m + 1)) (2 ^ n) =
        insert r (Finset.Ico (2 ^ n - m) (2 ^ n)) := by
      have h1_eq : 2 ^ n - (m + 1) = r := by omega
      have h2_eq : 2 ^ n - m = r + 1 := by omega
      rw [h1_eq, h2_eq, ← Finset.insert_Ico_succ_left_eq_Ico (by omega : r < 2 ^ n),
        Order.succ_eq_add_one]
    have hnot : r ∉ Finset.Ico (2 ^ n - m) (2 ^ n) := by simp [Finset.mem_Ico]; omega
    rw [parisiDyadicBackward_succ_lt β ζ₁ n m hlt, parisiDyadicBackward_succ_lt β ζ₂ n m hlt]
    change |parisiStepOp α₁ v f₁ x - parisiStepOp α₂ v f₂ x| ≤ _
    refine (abs_sub_le _ (parisiStepOp α₂ v f₁ x) _).trans ?_
    rw [hIco, Finset.sum_insert hnot, mul_add]
    have hcomm : (parisiCovBound (pSpinCovDeriv β 1) / 2) * |α₁ - α₂| * v =
        (parisiCovBound (pSpinCovDeriv β 1) / 2) * (|α₁ - α₂| * v) := by ring
    rw [← hcomm]
    exact add_le_add h1 h2

end ParisiAlphaAndDyadicConvergence

section ParisiWeakContinuity

private noncomputable def parisiCutoffUp (a b : ℝ) (_hab : a < b) :
    BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : Set.Icc (0 : ℝ) 1 ↦ max 0 (min 1 ((b - (x : ℝ)) / (b - a))),
      continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_subtype_val).div_const _))⟩

private lemma parisiCutoffUp_bounds {a b : ℝ} (hab : a < b) (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ parisiCutoffUp a b hab x ∧ parisiCutoffUp a b hab x ≤ 1 := by
  simp only [parisiCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma parisiCDF_le_integral_cutoffUp (ζ : ParisiMeasure) {a b : ℝ} (hab : a < b) :
    parisiCDF ζ a ≤
      ∫ x : Set.Icc (0 : ℝ) 1, parisiCutoffUp a b hab x
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  rw [parisiCDF_def]
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : ∫ x : Set.Icc (0 : ℝ) 1,
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a}).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ a} := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    ((parisiCutoffUp a b hab).integrable (ζ : Measure (Set.Icc (0 : ℝ) 1)))
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : (x : ℝ) ≤ a
  · rw [Set.indicator_of_mem hx]
    simp only [parisiCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h1 : 1 ≤ (b - (x : ℝ)) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
    rw [min_eq_left h1, max_eq_right zero_le_one]
  · rw [Set.indicator_of_notMem hx]
    exact (parisiCutoffUp_bounds hab x).1

private lemma integral_cutoffUp_le_parisiCDF (ζ : ParisiMeasure) {a b : ℝ} (hab : a < b) :
    (∫ x : Set.Icc (0 : ℝ) 1, parisiCutoffUp a b hab x
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1))) ≤
      parisiCDF ζ b := by
  rw [parisiCDF_def]
  have hmeas : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b} :=
    (isClosed_le continuous_subtype_val continuous_const).measurableSet
  have hind : ∫ x : Set.Icc (0 : ℝ) 1,
      ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b}).indicator (fun _ ↦ (1 : ℝ)) x
      ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) =
      (ζ : Measure (Set.Icc (0 : ℝ) 1)).real {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ b} := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind]
  refine integral_mono ((parisiCutoffUp a b hab).integrable (ζ : Measure (Set.Icc (0 : ℝ) 1)))
    ((integrable_const (1 : ℝ)).indicator hmeas) fun x ↦ ?_
  by_cases hx : (x : ℝ) ≤ b
  · rw [Set.indicator_of_mem hx]
    exact (parisiCutoffUp_bounds hab x).2
  · rw [Set.indicator_of_notMem hx]
    simp only [parisiCutoffUp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h0 : (b - (x : ℝ)) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (sub_pos.mpr hab).le
    rw [max_eq_left ((min_le_right _ _).trans h0)]

private noncomputable def parisiExtCDF (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) : ℝ :=
  if k < 0 then 0 else parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n)

private lemma parisiExtCDF_nonneg (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) :
    0 ≤ parisiExtCDF ζ n k := by
  dsimp only [parisiExtCDF]; split_ifs
  · exact le_rfl
  · exact parisiCDF_nonnegGen ζ _

private lemma parisiExtCDF_le_one (ζ : ParisiMeasure) (n : ℕ) (k : ℤ) :
    parisiExtCDF ζ n k ≤ 1 := by
  dsimp only [parisiExtCDF]; split_ifs
  · exact zero_le_one
  · exact parisiCDF_le_oneGen ζ _

private lemma parisiExtCDF_mono (ζ : ParisiMeasure) (n : ℕ) : Monotone (parisiExtCDF ζ n) := by
  intro i j hij
  dsimp only [parisiExtCDF]
  split_ifs with hi hj hj
  · exact le_rfl
  · exact parisiCDF_nonnegGen ζ _
  · omega
  · exact parisiCDF_monoGen ζ (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity))

private lemma parisiExtCDF_of_nonneg (ζ : ParisiMeasure) (n k : ℕ) :
    parisiExtCDF ζ n (k : ℤ) = parisiCDF ζ ((k : ℝ) / (2 : ℝ) ^ n) := by
  simp [parisiExtCDF]

private lemma sum_parisiExtCDF_step_le (ζ : ParisiMeasure) (n d : ℕ) :
    (∑ r ∈ Finset.range (2 ^ n),
        (parisiExtCDF ζ n ((r : ℤ) + d) - parisiExtCDF ζ n ((r : ℤ) - 1))) ≤
      (d + 1 : ℝ) := by
  have hle : ∀ r ∈ Finset.range (2 ^ n),
      parisiExtCDF ζ n ((r : ℤ) + d) - parisiExtCDF ζ n ((r : ℤ) - 1) ≤
        ∑ j ∈ Finset.range (d + 1),
          (parisiExtCDF ζ n ((r : ℤ) + j) - parisiExtCDF ζ n ((r : ℤ) + j - 1)) := fun r _ ↦ by
    let F : ℕ → ℝ := fun j ↦ parisiExtCDF ζ n ((r : ℤ) + (j : ℤ) - 1)
    have htel := Finset.sum_range_sub F (d + 1)
    have hcongr : ∑ j ∈ Finset.range (d + 1),
        (parisiExtCDF ζ n ((r : ℤ) + j) - parisiExtCDF ζ n ((r : ℤ) + j - 1)) =
        ∑ j ∈ Finset.range (d + 1), (F (j + 1) - F j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [F]; congr 2; push_cast; ring
    rw [hcongr, htel]
    dsimp only [F]
    have h1 : (r : ℤ) + ((d + 1 : ℕ) : ℤ) - 1 = (r : ℤ) + (d : ℤ) := by push_cast; ring
    have h2 : (r : ℤ) + ((0 : ℕ) : ℤ) - 1 = (r : ℤ) - 1 := by push_cast; ring
    rw [h1, h2]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (d + 1),
      (∑ r ∈ Finset.range (2 ^ n),
        (parisiExtCDF ζ n ((r : ℤ) + j) - parisiExtCDF ζ n ((r : ℤ) + j - 1))) ≤ 1 := by
    intro j _
    let G : ℕ → ℝ := fun r ↦ parisiExtCDF ζ n ((r : ℤ) + (j : ℤ) - 1)
    have htel := Finset.sum_range_sub G (2 ^ n)
    have hcongr : ∑ r ∈ Finset.range (2 ^ n),
        (parisiExtCDF ζ n ((r : ℤ) + j) - parisiExtCDF ζ n ((r : ℤ) + j - 1)) =
        ∑ r ∈ Finset.range (2 ^ n), (G (r + 1) - G r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [G]; congr 2; push_cast; ring
    rw [hcongr, htel]
    dsimp only [G]
    linarith [parisiExtCDF_le_one ζ n (((2 ^ n : ℕ) : ℤ) + (j : ℤ) - 1),
      parisiExtCDF_nonneg ζ n (((0 : ℕ) : ℤ) + (j : ℤ) - 1)]
  exact (Finset.sum_le_sum hinner).trans_eq (by simp)

lemma continuous_parisiInit {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (x : ℝ) :
    Continuous (fun ζ : ParisiMeasure ↦ parisiInit β ζ x) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let C₁ : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1
  have hC₁ : 0 ≤ C₁ := mul_nonneg (div_nonneg (parisiCovBound_nonneg _) zero_le_two)
    (pSpinCovSecondDeriv_nonneg zero_le_one)
  let C₂ : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2) * pSpinCovSecondDeriv β 1 * 2
  let C₃ : ℝ := (parisiCovBound (pSpinCovDeriv β 1) / 2 + 1) * (pSpinCovDeriv β 1 + 1)
  have hC₃ : 0 < C₃ :=
    mul_pos (by linarith [parisiCovBound_nonneg (pSpinCovDeriv β 1)])
      (by linarith [pSpinCovDeriv_one_nonneg β])
  have hC_pos : 0 < 2 * C₁ + C₂ + 1 := by
    have hC₂ : 0 ≤ C₂ := mul_nonneg hC₁ zero_le_two
    linarith
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (div_pos (half_pos hε) hC_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  let δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ n
  have hδpos : 0 < δ := by positivity
  let η : ℝ := ε / (4 * C₃)
  have hηpos : 0 < η := div_pos hε (by positivity)
  let φPlus (r : ℕ) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    parisiCutoffUp ((r : ℝ) * δ) (((r + 1 : ℕ) : ℝ) * δ) (by
      have hlt : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
      exact mul_lt_mul_of_pos_right hlt hδpos)
  let φMinus (r : ℕ) : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    parisiCutoffUp (((r : ℝ) - 1) * δ) ((r : ℝ) * δ) (by
      have hlt : (r : ℝ) - 1 < (r : ℝ) := sub_lt_self _ zero_lt_one
      exact mul_lt_mul_of_pos_right hlt hδpos)
  let S : Set ParisiMeasure :=
    ⋂ r ∈ Finset.range (2 ^ n),
      ({ζ' : ParisiMeasure |
        |(∫ u, φPlus r u ∂(ζ' : Measure _)) - ∫ u, φPlus r u ∂(ζ : Measure _)| < η} ∩
       {ζ' : ParisiMeasure |
        |(∫ u, φMinus r u ∂(ζ' : Measure _)) - ∫ u, φMinus r u ∂(ζ : Measure _)| < η})
  have hS_open : IsOpen S := by
    refine isOpen_biInter_finset fun r _ ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (φPlus r)).sub continuous_const).abs continuous_const
    · exact isOpen_lt ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (φMinus r)).sub continuous_const).abs continuous_const
  have hζ_mem : ζ ∈ S := by
    simp only [S, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, sub_self, abs_zero]
    exact fun _ _ ↦ ⟨hηpos, hηpos⟩
  have hS_nhds : S ∈ 𝓝 ζ := hS_open.mem_nhds hζ_mem
  refine Filter.mem_of_superset hS_nhds fun ζ' hmem ↦ ?_
  simp only [S, Set.mem_iInter, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmem
  have hcdf_diff (r : ℕ) (hr : r < 2 ^ n) :
      |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)| ≤
        (parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) + η := by
    have hr1 : (r : ℝ) / (2 : ℝ) ^ n = (r : ℝ) * δ := by dsimp only [δ]; ring
    have hr_succ : (((r + 1 : ℕ) : ℝ) * δ) = (((r + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n := by
      dsimp only [δ]; ring
    have hup : parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) ≤
        parisiExtCDF ζ n ((r : ℤ) + 1) + η := by
      rw [hr1]
      have h1 := parisiCDF_le_integral_cutoffUp ζ' (a := (r : ℝ) * δ)
        (b := ((r + 1 : ℕ) : ℝ) * δ) (by
          have hlt : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
          exact mul_lt_mul_of_pos_right hlt hδpos)
      have h2 : (∫ u, φPlus r u ∂(ζ' : Measure _)) <
          (∫ u, φPlus r u ∂(ζ : Measure _)) + η := by
        linarith [(abs_lt.mp (hmem r hr).1).2]
      have h3 := integral_cutoffUp_le_parisiCDF ζ (a := (r : ℝ) * δ)
        (b := ((r + 1 : ℕ) : ℝ) * δ) (by
          have hlt : (r : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self r
          exact mul_lt_mul_of_pos_right hlt hδpos)
      have h4 : parisiCDF ζ (((r + 1 : ℕ) : ℝ) * δ) = parisiExtCDF ζ n ((r : ℤ) + 1) := by
        rw [hr_succ]
        have heq := parisiExtCDF_of_nonneg ζ n (r + 1)
        simpa [Nat.cast_add] using heq.symm
      linarith [h1, h2, h3, h4]
    have hlo : parisiExtCDF ζ n ((r : ℤ) - 1) - η ≤
        parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) := by
      rcases r with _ | r
      · simp only [parisiExtCDF, show ((0 : ℕ) : ℤ) - 1 < 0 by omega, ↓reduceIte]
        linarith [parisiCDF_nonnegGen ζ' ((0 : ℕ) / (2 : ℝ) ^ n)]
      · rw [hr1]
        have h1 := integral_cutoffUp_le_parisiCDF ζ' (a := (((r + 1 : ℕ) : ℝ) - 1) * δ)
          (b := ((r + 1 : ℕ) : ℝ) * δ) (by
            have hlt : ((r + 1 : ℕ) : ℝ) - 1 < ((r + 1 : ℕ) : ℝ) := sub_lt_self _ zero_lt_one
            exact mul_lt_mul_of_pos_right hlt hδpos)
        have h2 : (∫ u, φMinus (r + 1) u ∂(ζ : Measure _)) - η <
            ∫ u, φMinus (r + 1) u ∂(ζ' : Measure _) := by
          linarith [(abs_lt.mp (hmem (r + 1) hr).2).1]
        have h3 := parisiCDF_le_integral_cutoffUp ζ (a := (((r + 1 : ℕ) : ℝ) - 1) * δ)
          (b := ((r + 1 : ℕ) : ℝ) * δ) (by
            have hlt : ((r + 1 : ℕ) : ℝ) - 1 < ((r + 1 : ℕ) : ℝ) := sub_lt_self _ zero_lt_one
            exact mul_lt_mul_of_pos_right hlt hδpos)
        have h4 : parisiCDF ζ ((((r + 1 : ℕ) : ℝ) - 1) * δ) =
            parisiExtCDF ζ n (((r + 1 : ℕ) : ℤ) - 1) := by
          rw [show ((((r + 1 : ℕ) : ℝ) - 1) * δ) = (r : ℝ) / (2 : ℝ) ^ n by
            dsimp only [δ]; push_cast; ring]
          have heq := parisiExtCDF_of_nonneg ζ n r
          simpa [Nat.cast_add] using heq.symm
        exact (sub_le_sub_right (h4 ▸ h3) η).trans (h2.le.trans h1)
    have hζ_mid1 : parisiExtCDF ζ n ((r : ℤ) - 1) ≤ parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) := by
      have h := parisiExtCDF_mono ζ n (by omega : (r : ℤ) - 1 ≤ (r : ℤ))
      rwa [parisiExtCDF_of_nonneg] at h
    have hζ_mid2 : parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n) ≤ parisiExtCDF ζ n ((r : ℤ) + 1) := by
      have h := parisiExtCDF_mono ζ n (by omega : (r : ℤ) ≤ (r : ℤ) + 1)
      rwa [parisiExtCDF_of_nonneg] at h
    rw [abs_le]; constructor <;> linarith
  have hdyadic_diff :
      |parisiDyadicInit β ζ' n x - parisiDyadicInit β ζ n x| ≤
        C₂ * (1 / 2 : ℝ) ^ n + C₃ * η := by
    have hraw := abs_parisiDyadicBackward_sub_of_cdf_le hβ ζ' ζ n (2 ^ n) le_rfl x
    rw [← parisiDyadicInit_def, ← parisiDyadicInit_def, Nat.sub_self,
      Nat.Ico_zero_eq_range] at hraw
    have hterm (r : ℕ) (hr : r ∈ Finset.range (2 ^ n)) :
        |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) ≤
          (parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) *
              (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) +
            η * (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) := by
      have hr' := Finset.mem_range.mp hr
      have hq0 : 0 ≤ (r : ℝ) / (2 : ℝ) ^ n := by positivity
      have hqle : (r : ℝ) / (2 : ℝ) ^ n ≤ ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr; exact_mod_cast Nat.le_succ r
      have hq1 : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hr'
      have hv0 : 0 ≤ pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) :=
        sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hq0, hqle.trans hq1⟩ ⟨hq0.trans hqle, hq1⟩
          hqle)
      have hvstep : pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n) ≤
          pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n := by
        have hs := pSpinCovDeriv_sub_le_secondDeriv_mul hβ hq0 hqle hq1
        have hdiff : ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n - (r : ℝ) / (2 : ℝ) ^ n =
            (1 / 2 : ℝ) ^ n := by
          push_cast; rw [one_div, inv_pow]; ring
        exact hs.trans_eq (by rw [hdiff])
      have hc_nn : 0 ≤ parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1) :=
        sub_nonneg.mpr (parisiExtCDF_mono ζ n (by omega))
      calc |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))
          ≤ ((parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) + η) *
              (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_right (hcdf_diff r hr') hv0
        _ = (parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) *
                (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                  pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) +
              η * (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) := by ring
        _ ≤ (parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) *
                (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) +
              η * (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
                pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) := by
            gcongr
    have hsum1 : (∑ r ∈ Finset.range (2 ^ n),
        (parisiExtCDF ζ n ((r : ℤ) + 1) - parisiExtCDF ζ n ((r : ℤ) - 1)) *
          (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n)) ≤
        2 * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) := by
      rw [← Finset.sum_mul]
      have htel := sum_parisiExtCDF_step_le ζ n 1
      have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [h11] at htel
      exact mul_le_mul_of_nonneg_right htel
        (mul_nonneg (pSpinCovSecondDeriv_nonneg zero_le_one) (by positivity))
    have hsum2 : (∑ r ∈ Finset.range (2 ^ n),
        η * (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) ≤
        η * (pSpinCovDeriv β 1 + 1) := by
      rw [← Finset.mul_sum,
        Finset.sum_range_sub (fun r : ℕ ↦ pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n)) (2 ^ n)]
      simp only [Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [div_self (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hηpos.le
    have hleC₃ : (parisiCovBound (pSpinCovDeriv β 1) / 2) *
        (η * (pSpinCovDeriv β 1 + 1)) ≤ C₃ * η := by
      dsimp only [C₃]; nlinarith [pSpinCovDeriv_one_nonneg β, hηpos]
    have hsum_tot :
        (∑ r ∈ Finset.range (2 ^ n),
          |parisiCDF ζ' ((r : ℝ) / (2 : ℝ) ^ n) - parisiCDF ζ ((r : ℝ) / (2 : ℝ) ^ n)| *
            (pSpinCovDeriv β (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
              pSpinCovDeriv β ((r : ℝ) / (2 : ℝ) ^ n))) ≤
          2 * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) + η * (pSpinCovDeriv β 1 + 1) := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add hsum1 hsum2
    have hmul_tot := mul_le_mul_of_nonneg_left hsum_tot
      (div_nonneg (parisiCovBound_nonneg (pSpinCovDeriv β 1)) zero_le_two)
    have halg : parisiCovBound (pSpinCovDeriv β 1) / 2 *
          (2 * (pSpinCovSecondDeriv β 1 * (1 / 2 : ℝ) ^ n) +
            η * (pSpinCovDeriv β 1 + 1)) =
        C₂ * (1 / 2 : ℝ) ^ n +
          (parisiCovBound (pSpinCovDeriv β 1) / 2) * (η * (pSpinCovDeriv β 1 + 1)) := by
      dsimp only [C₂]; ring
    linarith [hraw, hmul_tot, halg, hleC₃]
  have h1 : |parisiInit β ζ' x - parisiDyadicInit β ζ' n x| ≤ C₁ * (1 / 2 : ℝ) ^ n :=
    abs_parisiInit_sub_parisiDyadicInit_leGen hβ ζ' n x
  have h2 : |parisiInit β ζ x - parisiDyadicInit β ζ n x| ≤ C₁ * (1 / 2 : ℝ) ^ n :=
    abs_parisiInit_sub_parisiDyadicInit_leGen hβ ζ n x
  have htot : |parisiInit β ζ' x - parisiInit β ζ x| ≤
      (2 * C₁ + C₂) * (1 / 2 : ℝ) ^ n + C₃ * η := by
    have htri1 := abs_sub_le (parisiInit β ζ' x) (parisiDyadicInit β ζ' n x) (parisiInit β ζ x)
    have htri2 := abs_sub_le (parisiDyadicInit β ζ' n x)
      (parisiDyadicInit β ζ n x) (parisiInit β ζ x)
    rw [abs_sub_comm (parisiDyadicInit β ζ n x) (parisiInit β ζ x)] at htri2
    have halg : C₁ * (1 / 2 : ℝ) ^ n + (C₂ * (1 / 2 : ℝ) ^ n + C₃ * η) +
        C₁ * (1 / 2 : ℝ) ^ n = (2 * C₁ + C₂) * (1 / 2 : ℝ) ^ n + C₃ * η := by
      ring
    linarith [htri1, htri2, h1, hdyadic_diff, h2, halg]
  have h_pow_lt : (2 * C₁ + C₂) * (1 / 2 : ℝ) ^ n < ε / 2 := by
    have hpos : 0 < 2 * C₁ + C₂ + 1 := by
      linarith [hC₁, show (0 : ℝ) ≤ C₂ from mul_nonneg hC₁ zero_le_two]
    have hlt : (2 * C₁ + C₂ + 1) * (1 / 2 : ℝ) ^ n < ε / 2 := (lt_div_iff₀' hpos).mp hn
    have hle : (2 * C₁ + C₂) * (1 / 2 : ℝ) ^ n ≤ (2 * C₁ + C₂ + 1) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hle, hlt]
  have hη_lt : C₃ * η = ε / 4 := by dsimp only [η]; field_simp [hC₃.ne']
  dsimp only [Set.mem_ofPred_eq]
  rw [Real.dist_eq]
  linarith [htot, h_pow_lt, hη_lt]

end ParisiWeakContinuity

end ProbabilityTheory
