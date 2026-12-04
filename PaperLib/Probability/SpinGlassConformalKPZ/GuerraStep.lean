module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraUpperBound
public import PaperLib.Probability.SpinGlassConformalKPZ.TruncPSpin

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cascade Separation and Dyadic Bridge for Mixed $p$-Spin Guerra Interpolation

Defines `stepOpCascade` built from `parisiStepOp` and `parisiTerminal`, proves its Lipschitz
regularity, stability under Parisi weights `m`, exact spin-factorization of `nestedParisi`,
identification with `parisiDyadicBackward`, summation-by-parts for `parisiDeltaM`, Riemann-sum
approximation of $\int_0^1 t\xi''(t)\alpha_\zeta(t)\,dt$, and the convex tangent inequality.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section StepOpCascade

/-- `k`-step Parisi cascade built directly from `parisiStepOp` and `parisiTerminal`. -/
noncomputable def stepOpCascade : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ → ℝ
  | 0, _, _, x => parisiTerminal x
  | k + 1, m, v, x =>
    parisiStepOp (m 0) (v 0) (stepOpCascade k (fun i ↦ m i.succ) (fun i ↦ v i.succ)) x

lemma stepOpCascade_zero (m v : Fin 0 → ℝ) (x : ℝ) :
    stepOpCascade 0 m v x = parisiTerminal x := rfl

lemma stepOpCascade_succ (k : ℕ) (m v : Fin (k + 1) → ℝ) (x : ℝ) :
    stepOpCascade (k + 1) m v x =
      parisiStepOp (m 0) (v 0) (stepOpCascade k (fun i ↦ m i.succ) (fun i ↦ v i.succ)) x := rfl

lemma parisiTerminal_lip (x y : ℝ) : |parisiTerminal x - parisiTerminal y| ≤ |x - y| := by
  have hdiff : Differentiable ℝ parisiTerminal :=
    fun z ↦ (hasDerivAt_parisiTerminal z).differentiableAt
  have hbd : ∀ z : ℝ, ‖deriv parisiTerminal z‖ ≤ 1 := fun z ↦ by
    rw [Real.norm_eq_abs, (hasDerivAt_parisiTerminal z).deriv, Real.tanh_eq_sinh_div_cosh,
      abs_div, abs_of_pos (Real.cosh_pos z), div_le_one (Real.cosh_pos z)]
    have hsq : (Real.sinh z) ^ 2 < (Real.cosh z) ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq z]
    have hlt : |Real.sinh z| < Real.cosh z := by
      rw [← abs_of_pos (Real.cosh_pos z)]; exact sq_lt_sq.mp hsq
    exact hlt.le
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hdiff z).hasDerivAt.hasDerivWithinAt) (fun z _ ↦ hbd z) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)

lemma stepOpCascade_lip :
    ∀ (k : ℕ) (m v : Fin k → ℝ) (x y : ℝ),
      |stepOpCascade k m v x - stepOpCascade k m v y| ≤ |x - y|
  | 0, _, _, x, y => parisiTerminal_lip x y
  | k + 1, m, v, x, y =>
    parisiStepOp_lip (stepOpCascade_lip k (fun i ↦ m i.succ) (fun i ↦ v i.succ)) x y

private lemma parisiStepReg_stepOpCascade_top :
    ∀ (k : ℕ) (m v : Fin k → ℝ),
      Monotone m → (∀ i, 0 ≤ m i) → (∀ i, m i ≤ 1) →
      ParisiStepReg (if h : 0 < k then m ⟨0, h⟩ else 1) (stepOpCascade k m v)
  | 0, _, _, _, _, _ => parisiStepReg_parisiTerminal le_rfl
  | k + 1, m, v, hm, hm0, hm1 => by
    have ih := parisiStepReg_stepOpCascade_top k (fun i ↦ m i.succ) (fun i ↦ v i.succ)
      (fun _ _ hij ↦ hm (Fin.succ_le_succ_iff.mpr hij)) (fun i ↦ hm0 i.succ) (fun i ↦ hm1 i.succ)
    have hle : m 0 ≤ if h : 0 < k then m (Fin.succ ⟨0, h⟩) else 1 := by
      split_ifs with hk
      · exact hm (Fin.zero_le _)
      · exact hm1 0
    have hreg := parisiStepReg_parisiStepOp (hm0 0) (v 0) (ih.mono_alpha hle)
    exact hreg

lemma parisiStepReg_stepOpCascade {k : ℕ} {m : Fin k → ℝ} (v : Fin k → ℝ)
    (hm : Monotone m) (hm0 : ∀ i, 0 ≤ m i) (hm1 : ∀ i, m i ≤ 1) :
    ParisiStepReg 0 (stepOpCascade k m v) := by
  have h0 : (0 : ℝ) ≤ if h : 0 < k then m ⟨0, h⟩ else 1 := by
    split_ifs with hk
    · exact hm0 _
    · exact zero_le_one
  exact (parisiStepReg_stepOpCascade_top k m v hm hm0 hm1).mono_alpha h0

lemma abs_stepOpCascade_m_sub_le :
    ∀ (k : ℕ) {m₁ m₂ : Fin k → ℝ} (v : Fin k → ℝ),
      Monotone m₁ → (∀ i, 0 ≤ m₁ i) → (∀ i, m₁ i ≤ 1) →
      Monotone m₂ → (∀ i, 0 ≤ m₂ i) → (∀ i, m₂ i ≤ 1) →
      (∀ i, 0 ≤ v i) → ∀ x : ℝ,
      |stepOpCascade k m₁ v x - stepOpCascade k m₂ v x| ≤
        ∑ i : Fin k, (v i / 2) * |m₁ i - m₂ i|
  | 0, _, _, _, _, _, _, _, _, _, _, x => by simp [stepOpCascade_zero]
  | k + 1, m₁, m₂, v, hm₁, hm₁0, hm₁1, hm₂, hm₂0, hm₂1, hv, x => by
    let m₁' : Fin k → ℝ := fun i ↦ m₁ i.succ
    let m₂' : Fin k → ℝ := fun i ↦ m₂ i.succ
    let v' : Fin k → ℝ := fun i ↦ v i.succ
    have ih := abs_stepOpCascade_m_sub_le k v'
      (fun _ _ hij ↦ hm₁ (Fin.succ_le_succ_iff.mpr hij)) (fun i ↦ hm₁0 i.succ) (fun i ↦ hm₁1 i.succ)
      (fun _ _ hij ↦ hm₂ (Fin.succ_le_succ_iff.mpr hij)) (fun i ↦ hm₂0 i.succ) (fun i ↦ hm₂1 i.succ)
      (fun i ↦ hv i.succ)
    have hreg2 : ParisiStepReg 0 (stepOpCascade k m₂' v') :=
      parisiStepReg_stepOpCascade v' (fun _ _ hij ↦ hm₂ (Fin.succ_le_succ_iff.mpr hij))
        (fun i ↦ hm₂0 i.succ) (fun i ↦ hm₂1 i.succ)
    have htri := abs_sub_le
      (parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₁' v') x)
      (parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₂' v') x)
      (parisiStepOp (m₂ 0) (v 0) (stepOpCascade k m₂' v') x)
    have h1 : |parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₁' v') x -
        parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₂' v') x| ≤
        ∑ i : Fin k, (v' i / 2) * |m₁' i - m₂' i| :=
      abs_parisiStepOp_sub_le (stepOpCascade_lip k m₁' v') (stepOpCascade_lip k m₂' v') ih x
    have h2 : |parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₂' v') x -
        parisiStepOp (m₂ 0) (v 0) (stepOpCascade k m₂' v') x| ≤
        (v 0 / 2) * |m₁ 0 - m₂ 0| := by
      rcases le_total (m₁ 0) (m₂ 0) with hle | hle
      · rw [abs_sub_comm (m₁ 0) (m₂ 0), abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
        exact abs_parisiStepOp_alpha_sub_le (hm₁0 0) hle (hm₂1 0) (hv 0) hreg2 x
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact abs_parisiStepOp_alpha_sub_le (hm₂0 0) hle (hm₁1 0) (hv 0) hreg2 x
    rw [stepOpCascade_succ, stepOpCascade_succ, Fin.sum_univ_succ]
    change |parisiStepOp (m₁ 0) (v 0) (stepOpCascade k m₁' v') x -
        parisiStepOp (m₂ 0) (v 0) (stepOpCascade k m₂' v') x| ≤
      (v 0 / 2) * |m₁ 0 - m₂ 0| + ∑ i : Fin k, (v' i / 2) * |m₁' i - m₂' i|
    linarith

private lemma logSumExp_isingSpin_eq_sum_parisiTerminal (N : ℕ) (x : Fin N → ℝ) :
    Finset.univ.logSumExp (fun σ : Fin N → Bool ↦ ∑ i : Fin N, x i * isingSpin (σ i)) =
      ∑ i : Fin N, parisiTerminal (x i) := by
  rw [Finset.logSumExp_def]
  have h1 : ∀ σ : Fin N → Bool, Real.exp (∑ i : Fin N, x i * isingSpin (σ i)) =
      ∏ i : Fin N, Real.exp (x i * isingSpin (σ i)) := fun σ ↦ Real.exp_sum _ _
  have h2 : ∀ i : Fin N, ∑ b : Bool, Real.exp (x i * isingSpin b) = 2 * Real.cosh (x i) :=
    fun i ↦ by
      rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one,
        Real.cosh_eq]
      ring
  simp_rw [h1, ← Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦ Real.exp (x i * isingSpin b), h2]
  exact Real.log_prod fun i _ ↦ (mul_pos two_pos (Real.cosh_pos (x i))).ne'

private lemma integrable_exp_lip_shift' {ϕ : ℝ → ℝ} (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|)
    (m x a : ℝ) : Integrable (fun z ↦ Real.exp (m * (ϕ (x + z * a) - ϕ x))) (gaussianReal 0 1) := by
  have hcont : Continuous (fun z ↦ Real.exp (m * (ϕ (x + z * a) - ϕ x))) := by
    have hc : Continuous ϕ := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
        (hlip s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    exact Real.continuous_exp.comp
      (continuous_const.mul ((hc.comp (by fun_prop)).sub continuous_const))
  refine (integrable_exp_abs_mul_gaussianReal |m * a|).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |m * (ϕ (x + z * a) - ϕ x)| ≤ |m * a| * |z| := by
    rw [abs_mul]
    calc |m| * |ϕ (x + z * a) - ϕ x|
        ≤ |m| * |z * a| := mul_le_mul_of_nonneg_left
          ((hlip _ _).trans_eq (by rw [add_sub_cancel_left])) (abs_nonneg m)
      _ = |m * a| * |z| := by rw [abs_mul, abs_mul, mul_comm |z| |a|, mul_assoc]
  exact (le_abs_self _).trans h1

lemma nestedParisi_stepOpCascade_separable {N : ℕ} :
    ∀ {k : ℕ} {m : Fin k → ℝ}, (∀ i, 0 < m i) → ∀ (v : Fin k → ℝ) (x : Fin N → ℝ),
      nestedParisi N k m (fun p ↦ Real.sqrt (v p))
        (fun σ ↦ ∑ i : Fin N, x i * isingSpin (σ i)) =
        ∑ i : Fin N, stepOpCascade k m v (x i)
  | 0, _, _, _, x => by
    rw [nestedParisi_zero, logSumExp_isingSpin_eq_sum_parisiTerminal]
    rfl
  | k + 1, m, hm, v, x => by
    rw [nestedParisi_succ]
    set m' : Fin k → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set v' : Fin k → ℝ := fun i ↦ v i.succ
    set ϕ : ℝ → ℝ := stepOpCascade k m' v'
    set a0 : ℝ := Real.sqrt (v 0)
    have hϕ_lip : ∀ a b, |ϕ a - ϕ b| ≤ |a - b| := stepOpCascade_lip k m' v'
    have hsep : ∀ z : Fin N → ℝ,
        nestedParisi N k m' (fun i ↦ Real.sqrt (v' i))
          (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ) =
          ∑ i : Fin N, ϕ (x i + z i * a0) := fun z ↦ by
      have harg : (fun σ : Fin N → Bool ↦
          (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ) =
          fun σ ↦ ∑ i : Fin N, (x i + z i * a0) * isingSpin (σ i) := by
        ext σ; simp only [spinLin_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [harg]
      exact nestedParisi_stepOpCascade_separable hm' v' (fun i ↦ x i + z i * a0)
    have hint_g (i : Fin N) :
        Integrable (fun y : ℝ ↦ Real.exp (m 0 * ϕ (x i + y * a0))) (gaussianReal 0 1) := by
      have heq : (fun y : ℝ ↦ Real.exp (m 0 * ϕ (x i + y * a0))) =
          fun y ↦ Real.exp (m 0 * ϕ (x i)) * Real.exp (m 0 * (ϕ (x i + y * a0) - ϕ (x i))) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (integrable_exp_lip_shift' hϕ_lip (m 0) (x i) a0).const_mul _
    have hpos_g (i : Fin N) :
        0 < ∫ y : ℝ, Real.exp (m 0 * ϕ (x i + y * a0)) ∂gaussianReal 0 1 := by
      have hmgf := mgf_pos (hint_g i)
      simpa [mgf] using hmgf
    have hint_eq : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N k m'
          (fun i ↦ Real.sqrt (v' i))
          (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ)) ∂gaussVec N) =
        ∏ i : Fin N, ∫ y : ℝ, Real.exp (m 0 * ϕ (x i + y * a0)) ∂gaussianReal 0 1 := by
      have hcongr : (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N k m'
            (fun i ↦ Real.sqrt (v' i))
            (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ))) =
          fun z ↦ ∏ i : Fin N, Real.exp (m 0 * ϕ (x i + z i * a0)) := by
        ext z; rw [hsep z, Finset.mul_sum, Real.exp_sum]
      rw [hcongr, gaussVec_def,
        integral_fintype_prod_eq_prod (f := fun i (y : ℝ) ↦ Real.exp (m 0 * ϕ (x i + y * a0)))]
    rw [hint_eq, Real.log_prod fun i _ ↦ (hpos_g i).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [stepOpCascade_succ, parisiStepOp_def, hm 0, ↓reduceIte, parisiLogMoment_def]
    rfl

end StepOpCascade

section DyadicStepBridge

private lemma stepOpCascade_dyadicBackward (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) :
    ∀ (k : ℕ) (_hk : k ≤ 2 ^ n) (x : ℝ),
      stepOpCascade k
        (fun i : Fin k ↦ parisiCDF ζ (((2 ^ n - k + (i : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n))
        (fun i : Fin k ↦
          pSpinCovDeriv β (((2 ^ n - k + (i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((2 ^ n - k + (i : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n)) x =
        parisiDyadicBackward β ζ n k x
  | 0, _, x => rfl
  | k + 1, hk, x => by
    have hlt : k < 2 ^ n := Nat.lt_of_succ_le hk
    rw [stepOpCascade_succ]
    simp only [parisiDyadicBackward_succ, hlt, ↓reduceIte, Fin.val_zero, add_zero]
    have hrec := funext (stepOpCascade_dyadicBackward β ζ n k hlt.le)
    rw [show 2 ^ n - (k + 1) = 2 ^ n - 1 - k by omega]
    congr 1
    ext y
    have htail_m : (fun i : Fin k ↦
        parisiCDF ζ (((2 ^ n - 1 - k + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
        fun i : Fin k ↦ parisiCDF ζ (((2 ^ n - k + (i : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      ext i; rw [show 2 ^ n - 1 - k + (i.succ : ℕ) = 2 ^ n - k + (i : ℕ) by
        simp only [Fin.val_succ]; omega]
    have htail_v : (fun i : Fin k ↦
        pSpinCovDeriv β (((2 ^ n - 1 - k + (i.succ : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β (((2 ^ n - 1 - k + (i.succ : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n)) =
        fun i : Fin k ↦
          pSpinCovDeriv β (((2 ^ n - k + (i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
            pSpinCovDeriv β (((2 ^ n - k + (i : ℕ) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      ext i; rw [show 2 ^ n - 1 - k + (i.succ : ℕ) = 2 ^ n - k + (i : ℕ) by
        simp only [Fin.val_succ]; omega]
    rw [htail_m, htail_v]
    exact congrFun hrec y

lemma stepOpCascade_dyadicInit (β : ℕ → ℝ) (ζ : ParisiMeasure) (n : ℕ) (x : ℝ) :
    stepOpCascade (2 ^ n)
      (fun p : Fin (2 ^ n) ↦ parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n))
      (fun p : Fin (2 ^ n) ↦
        pSpinCovDeriv β (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovDeriv β ((p : ℝ) / (2 : ℝ) ^ n)) x =
      parisiDyadicInit β ζ n x := by
  have h := stepOpCascade_dyadicBackward β ζ n (2 ^ n) le_rfl x
  simpa [parisiDyadicInit_def] using h

lemma sum_parisiDeltaM_mul_sub_theta {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℝ)
    {q : Fin (k + 1) → ℝ} (hq0 : q 0 = 0) (hq1 : q (Fin.last k) = 1)
    {θ : ℝ → ℝ} (hθ0 : θ 0 = 0) :
    ∑ c : Fin (k + 1), parisiDeltaM k m c * (θ 1 - θ (q c)) =
      ∑ p : Fin k, m p * (θ (q p.succ) - θ (q p.castSucc)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hL : ∑ p : Fin (r + 1), m p * (θ (q p.succ) - θ (q p.castSucc)) =
      m (Fin.last r) * θ (q (Fin.last (r + 1))) - m 0 * θ (q 0) -
        ∑ j : Fin r, (m j.succ - m j.castSucc) * θ (q j.succ.castSucc) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ p : Fin (r + 1), m p * θ (q p.succ) =
        (∑ j : Fin r, m j.castSucc * θ (q j.succ.castSucc)) +
          m (Fin.last r) * θ (q (Fin.last (r + 1))) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc, Fin.succ_last]
    have h2 : ∑ p : Fin (r + 1), m p * θ (q p.castSucc) =
        m 0 * θ (q 0) + ∑ j : Fin r, m j.succ * θ (q j.succ.castSucc) :=
      Fin.sum_univ_succ (fun p : Fin (r + 1) ↦ m p * θ (q p.castSucc))
    rw [h1, h2]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hL, hq0, hq1, hθ0, mul_zero, sub_zero]
  have hR_sum : ∑ c : Fin (r + 1 + 1), parisiDeltaM (r + 1) m c * θ (q c) =
      parisiDeltaM (r + 1) m 0 * θ (q 0) +
        (∑ j : Fin r, parisiDeltaM (r + 1) m j.succ.castSucc * θ (q j.succ.castSucc)) +
        parisiDeltaM (r + 1) m (Fin.last (r + 1)) * θ (q (Fin.last (r + 1))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]; ring
  have hlast_dm : parisiDeltaM (r + 1) m (Fin.last (r + 1)) = 1 - m (Fin.last r) := by
    rw [parisiDeltaM_def]
    simp only [Fin.val_last, Nat.add_sub_cancel]
    rw [mPad_ge m (by omega), mPad_lt m (by omega)]
    rfl
  have hmid_dm (j : Fin r) :
      parisiDeltaM (r + 1) m j.succ.castSucc = m j.succ - m j.castSucc := by
    rw [parisiDeltaM_def]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel]
    rw [mPad_lt m (by omega), mPad_lt m (by omega)]
    rfl
  have hmid_sum : ∑ j : Fin r, parisiDeltaM (r + 1) m j.succ.castSucc * θ (q j.succ.castSucc) =
      ∑ j : Fin r, (m j.succ - m j.castSucc) * θ (q j.succ.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hmid_dm j]
  rw [hq0, hq1, hθ0, mul_zero, zero_add, hlast_dm, hmid_sum] at hR_sum
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_parisiDeltaM_eq_one, one_mul]
  linarith

private lemma pSpinCovSecondDeriv_le_one_step {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
  refine (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).tsum_le_tsum
    (fun k ↦ ?_) (hβ.summable_covSecondDeriv (by norm_num))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 k) (by positivity)

lemma abs_integral_parisiCDF_sub_dyadicSum_le {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n : ℕ) :
    |(∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
      ∑ p : Fin (2 ^ n), parisiCDF ζ ((p : ℝ) / (2 : ℝ) ^ n) *
        (pSpinCovTheta β (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) -
          pSpinCovTheta β ((p : ℝ) / (2 : ℝ) ^ n))| ≤
      pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by
  let q : ℕ → ℝ := fun j ↦ (j : ℝ) / (2 : ℝ) ^ n
  have hq_mono : Monotone q := fun a b hab ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hab)
    (by positivity)
  have hq_mem {j : ℕ} (hj : j ≤ 2 ^ n) : q j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    dsimp only [q]
    rw [div_le_one (by positivity)]
    exact_mod_cast hj
  have hcont_w : ContinuousOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) :=
    continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
      (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have hint_fn : IntegrableOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
      (Set.Icc 0 1) volume := by
    have hm : Measurable (parisiCDF ζ) := Monotone.measurable fun _ _ h ↦ parisiCDF_mono ζ h
    refine (integrableOn_const (C := pSpinCovSecondDeriv β 1) (hs := measure_Icc_lt_top.ne)).mono'
      ((hcont_w.aestronglyMeasurable measurableSet_Icc).mul hm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht.1,
      abs_of_nonneg (pSpinCovSecondDeriv_nonneg ht.1), abs_of_nonneg (parisiCDF_nonneg ζ t)]
    calc t * pSpinCovSecondDeriv β t * parisiCDF ζ t
        ≤ 1 * pSpinCovSecondDeriv β 1 * 1 :=
          mul_le_mul (mul_le_mul ht.2 (pSpinCovSecondDeriv_le_one_step hβ ht)
            (pSpinCovSecondDeriv_nonneg ht.1) zero_le_one)
            (parisiCDF_le_one ζ t) (parisiCDF_nonneg ζ t)
            (mul_nonneg zero_le_one (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one))
      _ = pSpinCovSecondDeriv β 1 := by ring
  have hint_full : IntervalIntegrable
      (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint_fn.mono_set Set.Ioc_subset_Icc_self)
  have htheta_int (j : Fin (2 ^ n)) :
      pSpinCovTheta β (q (j + 1)) - pSpinCovTheta β (q j) =
        ∫ t in q j..q (j + 1), t * pSpinCovSecondDeriv β t := by
    have ha := (hq_mem j.isLt.le).1
    have hb := (hq_mem j.isLt).2
    have hsub : Set.uIcc (q j) (q (j + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (hq_mono (Nat.le_succ j))]
      exact Set.Icc_subset_Icc ha hb
    have hder : ∀ t ∈ Set.uIcc (q j) (q (j + 1)),
        HasDerivAt (pSpinCovTheta β) (t * pSpinCovSecondDeriv β t) t := fun t ht ↦ by
      have ht' := hsub ht
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht'.1], ht'.2⟩
      have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hβ htabs)).sub
        (hasDerivAt_pSpinCovSeries hβ htabs)
      convert hd using 1
      · ext s; rfl
      · simp only [id_eq]; ring
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont_w.mono hsub).intervalIntegrable).symm
  have hint_piece (j : Fin (2 ^ n)) :
      IntervalIntegrable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
        volume (q j) (q (j + 1)) :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (hq_mono (Nat.le_succ j))]
      exact Set.Icc_subset_Icc (hq_mem j.isLt.le).1 (hq_mem j.isLt).2)
  have hsplit_int : (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) =
      ∑ j : Fin (2 ^ n), ∫ t in q j..q (j + 1), t * pSpinCovSecondDeriv β t * parisiCDF ζ t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsplit : ∀ m : ℕ, m ≤ 2 ^ n →
        ∫ t in q 0..q m, t * pSpinCovSecondDeriv β t * parisiCDF ζ t =
          ∑ j ∈ Finset.range m, ∫ t in q j..q (j + 1),
            t * pSpinCovSecondDeriv β t * parisiCDF ζ t := fun m hm ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hm)]
        have hi1 : IntervalIntegrable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
            volume (q 0) (q m) :=
          hint_full.mono_set (by
            rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (hq_mono (Nat.zero_le m))]
            exact Set.Icc_subset_Icc (hq_mem (Nat.zero_le (2 ^ n))).1
              (hq_mem (Nat.le_of_lt hm)).2)
        have hi2 : IntervalIntegrable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t * parisiCDF ζ t)
            volume (q m) (q (m + 1)) :=
          hint_full.mono_set (by
            rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (hq_mono (Nat.le_succ m))]
            exact Set.Icc_subset_Icc (hq_mem (Nat.le_of_lt hm)).1 (hq_mem hm).2)
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have h2n := hsplit (2 ^ n) le_rfl
    have hq0 : q 0 = 0 := by simp [q]
    have hq2n : q (2 ^ n) = 1 := by simp [q]
    rw [hq0, hq2n, ← Fin.sum_univ_eq_sum_range] at h2n
    exact h2n
  have hdiff_j (j : Fin (2 ^ n)) :
      0 ≤ (∫ t in q j..q (j + 1),
          t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        parisiCDF ζ (q j) * (pSpinCovTheta β (q (j + 1)) - pSpinCovTheta β (q j)) ∧
      (∫ t in q j..q (j + 1),
          t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        parisiCDF ζ (q j) * (pSpinCovTheta β (q (j + 1)) - pSpinCovTheta β (q j)) ≤
        (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) *
          (parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j)) := by
    have hqj_le : q j ≤ q (j + 1) := hq_mono (Nat.le_succ j)
    have hmono_int : IntervalIntegrable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t)
        volume (q j) (q (j + 1)) :=
      (hcont_w.mono (by
        rw [Set.uIcc_of_le hqj_le]
        exact Set.Icc_subset_Icc (hq_mem j.isLt.le).1 (hq_mem j.isLt).2)).intervalIntegrable
    have hci : IntervalIntegrable
        (fun t : ℝ ↦ parisiCDF ζ (q j) * (t * pSpinCovSecondDeriv β t))
        volume (q j) (q (j + 1)) :=
      hmono_int.const_mul _
    rw [htheta_int j, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_piece j) hci]
    have hsub_len : q (j + 1) - q j = 1 / (2 : ℝ) ^ n := by
      dsimp only [q]; push_cast; ring
    constructor
    · refine intervalIntegral.integral_nonneg hqj_le fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := (hq_mem j.isLt.le).1.trans ht.1
      have hcd : 0 ≤ parisiCDF ζ t - parisiCDF ζ (q j) := sub_nonneg.mpr (parisiCDF_mono ζ ht.1)
      have hbd : 0 ≤ t * pSpinCovSecondDeriv β t * (parisiCDF ζ t - parisiCDF ζ (q j)) :=
        mul_nonneg (mul_nonneg ht_nn (pSpinCovSecondDeriv_nonneg ht_nn)) hcd
      linarith
    · have hc_upper : IntervalIntegrable (fun _ : ℝ ↦
          pSpinCovSecondDeriv β 1 * (parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j)))
          volume (q j) (q (j + 1)) := intervalIntegrable_const
      refine (intervalIntegral.integral_mono_on hqj_le ((hint_piece j).sub hci) hc_upper
        fun t ht ↦ ?_).trans_eq ?_
      · have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hq_mem j.isLt.le).1.trans ht.1, ht.2.trans (hq_mem j.isLt).2⟩
        have h1 : t * pSpinCovSecondDeriv β t ≤ pSpinCovSecondDeriv β 1 := by
          calc t * pSpinCovSecondDeriv β t ≤ 1 * pSpinCovSecondDeriv β 1 :=
                mul_le_mul ht01.2 (pSpinCovSecondDeriv_le_one_step hβ ht01)
                  (pSpinCovSecondDeriv_nonneg ht01.1) zero_le_one
            _ = pSpinCovSecondDeriv β 1 := one_mul _
        have h2 : parisiCDF ζ t - parisiCDF ζ (q j) ≤
            parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j) :=
          sub_le_sub_right (parisiCDF_mono ζ ht.2) _
        have h2nn : 0 ≤ parisiCDF ζ t - parisiCDF ζ (q j) :=
          sub_nonneg.mpr (parisiCDF_mono ζ ht.1)
        calc t * pSpinCovSecondDeriv β t * parisiCDF ζ t -
              parisiCDF ζ (q j) * (t * pSpinCovSecondDeriv β t)
            = (t * pSpinCovSecondDeriv β t) * (parisiCDF ζ t - parisiCDF ζ (q j)) := by ring
          _ ≤ pSpinCovSecondDeriv β 1 * (parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j)) :=
              mul_le_mul h1 h2 h2nn (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one)
      · rw [intervalIntegral.integral_const, smul_eq_mul, hsub_len]; ring
  rw [hsplit_int, ← Finset.sum_sub_distrib]
  have hsum_nn : 0 ≤ ∑ j : Fin (2 ^ n),
      ((∫ t in q j..q (j + 1), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
        parisiCDF ζ (q j) * (pSpinCovTheta β (q (j + 1)) - pSpinCovTheta β (q j))) :=
    Finset.sum_nonneg fun j _ ↦ (hdiff_j j).1
  rw [abs_of_nonneg hsum_nn]
  calc ∑ j : Fin (2 ^ n),
        ((∫ t in q j..q (j + 1), t * pSpinCovSecondDeriv β t * parisiCDF ζ t) -
          parisiCDF ζ (q j) * (pSpinCovTheta β (q (j + 1)) - pSpinCovTheta β (q j)))
      ≤ ∑ j : Fin (2 ^ n),
          (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) *
            (parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j)) :=
        Finset.sum_le_sum fun j _ ↦ (hdiff_j j).2
    _ = (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) *
          ∑ j : Fin (2 ^ n), (parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j)) := by
        rw [← Finset.mul_sum]
    _ = (pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n) * (parisiCDF ζ 1 - parisiCDF ζ 0) := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ parisiCDF ζ (q (j + 1)) - parisiCDF ζ (q j))
            (2 ^ n),
          Finset.sum_range_sub (fun j ↦ parisiCDF ζ (q j))]
        simp [q]
    _ ≤ pSpinCovSecondDeriv β 1 / (2 : ℝ) ^ n := by
        refine mul_le_of_le_one_right (div_nonneg (pSpinCovSecondDeriv_nonneg (β := β) zero_le_one)
          (by positivity)) ?_
        linarith [parisiCDF_nonneg ζ 0, parisiCDF_le_one ζ 1]

lemma convexOn_pSpinCovSeries_sub_tangent_nonneg {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (hconv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (pSpinCovSeries β))
    {q r : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ pSpinCovSeries β r - pSpinCovSeries β q - pSpinCovDeriv β q * (r - q) := by
  have hqIcc : q ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1], hq.2⟩
  have hderiv : HasDerivAt (pSpinCovSeries β) (pSpinCovDeriv β q) q :=
    hasDerivAt_pSpinCovSeries hβ (abs_le.mpr hqIcc)
  have htend_ne : Tendsto (slope (pSpinCovSeries β) q) (𝓝[≠] q) (𝓝 (pSpinCovDeriv β q)) := by
    rw [← hasDerivAt_iff_tendsto_slope]
    exact hderiv
  rcases lt_trichotomy r q with hrq | rfl | hqr
  · have hslope : slope (pSpinCovSeries β) q r ≤ pSpinCovDeriv β q := by
      have htend : Tendsto (slope (pSpinCovSeries β) q) (𝓝[<] q) (𝓝 (pSpinCovDeriv β q)) :=
        htend_ne.mono_left (nhdsLT_le_nhdsNE q)
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hrq] with s hs
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hr.1.trans hs.1.le, hs.2.le.trans hqIcc.2⟩
      rw [slope_comm (pSpinCovSeries β) q r, slope_comm (pSpinCovSeries β) q s]
      have hadj := hconv.slope_mono_adjacent hr hqIcc hs.1 hs.2
      have hsr : 0 < s - r := sub_pos.mpr hs.1
      have hqs : 0 < q - s := sub_pos.mpr hs.2
      have hqr' : 0 < q - r := sub_pos.mpr hrq
      rw [slope_def_field, slope_def_field, div_le_div_iff₀ hqr' hqs]
      have hadj' : (pSpinCovSeries β s - pSpinCovSeries β r) * (q - s) ≤
          (pSpinCovSeries β q - pSpinCovSeries β s) * (s - r) :=
        (div_le_div_iff₀ hsr hqs).mp hadj
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left hslope (show r - q ≤ 0 by linarith)
    rw [mul_comm (r - q) (slope (pSpinCovSeries β) q r), slope_def_field,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hrq.ne)] at hmul
    linarith
  · simp
  · have hslope : pSpinCovDeriv β q ≤ slope (pSpinCovSeries β) q r := by
      have htend : Tendsto (slope (pSpinCovSeries β) q) (𝓝[>] q) (𝓝 (pSpinCovDeriv β q)) :=
        htend_ne.mono_left (nhdsGT_le_nhdsNE q)
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hqr] with s hs
      have hsIcc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨hqIcc.1.trans hs.1.le, hs.2.le.trans hr.2⟩
      have hadj := hconv.slope_mono_adjacent hqIcc hr hs.1 hs.2
      have hsq : 0 < s - q := sub_pos.mpr hs.1
      have hrs : 0 < r - s := sub_pos.mpr hs.2
      have hrq' : 0 < r - q := sub_pos.mpr hqr
      rw [slope_def_field, slope_def_field, div_le_div_iff₀ hsq hrq']
      have hadj' : (pSpinCovSeries β s - pSpinCovSeries β q) * (r - s) ≤
          (pSpinCovSeries β r - pSpinCovSeries β s) * (s - q) :=
        (div_le_div_iff₀ hsq hrs).mp hadj
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hslope (show 0 ≤ r - q by linarith)
    rw [mul_comm (r - q) (slope (pSpinCovSeries β) q r), slope_def_field,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hqr.ne')] at hmul
    linarith

end DyadicStepBridge

end ProbabilityTheory
