module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Constants
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Fourier Asymptotics of Smoothly Cut-Off Homogeneous Kernels

Proves high-frequency Fourier asymptotics for smoothly cut-off scalar homogeneous kernels on
`EuclideanSpace ℝ (Fin d)` ($d \ge 1$) for all $\alpha > -d$: given any smooth compactly supported
cutoff $\zeta$ equal to $1$ on a neighborhood of $0$, the unnormalized Fourier integral of
$\zeta(x) \|x\|^\alpha$ agrees with $c_{d,\alpha} \|\xi\|^{-d-\alpha}$ up to $O(\|\xi\|^{-M})$
for every $M \in \mathbb{N}$.

## Main declarations

- `MeasureTheory.exists_bound_norm_fourier_cutoff_norm_rpow_sub`: scalar homogeneous kernel Fourier
  asymptotics for all $\alpha > -d$ via subtracted Gamma integrals and Gaussian Fourier transforms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise Real RealInnerProductSpace FourierTransform

namespace MeasureTheory

private lemma norm_cexp_neg_I_inner_mul {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (r : ℂ)‖ = |r| := by
  rw [norm_mul, show -Complex.I * (inner ℝ x ξ : ℂ) = ((-inner ℝ x ξ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Rapid decay of the unnormalized Fourier integral of a smooth compactly supported function. -/
private lemma exists_bound_norm_fourier_of_hasCompactSupport_contDiff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_supp : HasCompactSupport f)
    (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (f x : ℂ)‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  have hfc_supp : HasCompactSupport (fun x ↦ (f x : ℂ)) := hf_supp.comp_left Complex.ofReal_zero
  have hfc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (f x : ℂ)) := Complex.ofRealCLM.contDiff.comp hf_smooth
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := hfc_supp.toSchwartzMap hfc_sm
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 ψ
  refine ⟨(2 * Real.pi) ^ M * SchwartzMap.seminorm ℝ M 0 φ, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  have hft : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (f x : ℂ)) = φ ((2 * Real.pi)⁻¹ • ξ) := by
    rw [show (φ : EuclideanSpace ℝ (Fin d) → ℂ) = 𝓕 (ψ : EuclideanSpace ℝ (Fin d) → ℂ) from
      SchwartzMap.fourier_coe ψ, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [HasCompactSupport.toSchwartzMap_toFun hfc_supp hfc_sm x, smul_eq_mul]
    congr 2; rw [real_inner_smul_right]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    push_cast; field_simp [hpi]
  rw [hft, Real.rpow_neg hξ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hξ_pos M)]
  have hsem := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ M ((2 * Real.pi)⁻¹ • ξ)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow] at hsem
  have h2pi_pos : 0 < (2 * Real.pi) ^ M := pow_pos (mul_pos two_pos Real.pi_pos) M
  calc ‖φ ((2 * Real.pi)⁻¹ • ξ)‖ * ‖ξ‖ ^ M
      = (2 * Real.pi) ^ M * (((2 * Real.pi) ^ M)⁻¹ * ‖ξ‖ ^ M * ‖φ ((2 * Real.pi)⁻¹ • ξ)‖) := by
        field_simp [h2pi_pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hsem h2pi_pos.le

/-- Exponential minus its degree-`(k - 1)` Taylor polynomial at `0`. -/
private def expSubTaylor (k : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-u) - ∑ j ∈ Finset.range k, (-u) ^ j / (j.factorial : ℝ)

private lemma expSubTaylor_zero (u : ℝ) : expSubTaylor 0 u = Real.exp (-u) := by simp [expSubTaylor]

private lemma expSubTaylor_zero_arg {k : ℕ} (hk : 1 ≤ k) : expSubTaylor k 0 = 0 := by
  rw [expSubTaylor, neg_zero, Real.exp_zero, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow hj]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr hk) h0

private lemma hasDerivAt_expSubTaylor_succ (k : ℕ) (u : ℝ) :
    HasDerivAt (expSubTaylor (k + 1)) (-expSubTaylor k u) u := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), (-x) ^ j / (j.factorial : ℝ))
      (-∑ j ∈ Finset.range k, (-u) ^ j / (j.factorial : ℝ)) u := by
    convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.range (k + 1)) ↦ by
      cases j with
      | zero => simpa using hasDerivAt_const u ((1 : ℝ) / ((0 : ℕ).factorial : ℝ))
      | succ m =>
        have h1 := ((hasDerivAt_pow (m + 1) (-u)).comp u (hasDerivAt_neg u)).div_const
          ((m + 1).factorial : ℝ)
        refine h1.congr_deriv ?_
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
          Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
      : ∀ j ∈ Finset.range (k + 1), HasDerivAt (fun x : ℝ ↦ (-x) ^ j / (j.factorial : ℝ))
          (if j = 0 then 0 else -((-u) ^ (j - 1) / ((j - 1).factorial : ℝ))) u) using 1
    rw [Finset.sum_range_succ']; simp [Finset.sum_neg_distrib]
  exact (hexp.sub hsum).congr_deriv (by rw [expSubTaylor]; ring)

private lemma abs_expSubTaylor_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |expSubTaylor k u| ≤ u ^ k / (k.factorial : ℝ) := by
  induction k generalizing u with
  | zero =>
    rw [expSubTaylor_zero, abs_of_pos (Real.exp_pos _), pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ k ih =>
    have hftc : ∫ s in (0 : ℝ)..u, (-expSubTaylor k s) = expSubTaylor (k + 1) u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_expSubTaylor_succ k s)
        ((by unfold expSubTaylor; fun_prop : Continuous _).intervalIntegrable 0 u),
        expSubTaylor_zero_arg (Nat.succ_pos k), sub_zero]
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ s in (0 : ℝ)..u, (-expSubTaylor k s)‖
        ≤ ∫ s in (0 : ℝ)..u, ‖-expSubTaylor k s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu
      _ ≤ ∫ s in (0 : ℝ)..u, s ^ k / (k.factorial : ℝ) := intervalIntegral.integral_mono_on hu
            ((by unfold expSubTaylor; fun_prop : Continuous _).intervalIntegrable 0 u)
            ((by fun_prop : Continuous _).intervalIntegrable 0 u) fun s hs ↦ by
              rw [norm_neg, Real.norm_eq_abs]; exact ih hs.1
      _ = u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
            div_div, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

private lemma abs_expSubTaylor_le_poly {k : ℕ} {t r : ℝ} (ht : 1 ≤ t) (hr : 0 ≤ r) :
    |expSubTaylor k (t * r)| ≤
      (1 + ∑ j ∈ Finset.range k, r ^ j / (j.factorial : ℝ)) * t ^ ((k - 1 : ℕ) : ℝ) := by
  have htri : |expSubTaylor k (t * r)| ≤
      1 + ∑ j ∈ Finset.range k, (t * r) ^ j / (j.factorial : ℝ) :=
    (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith))
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
        rw [abs_div, abs_pow, abs_neg, ← abs_pow, ← abs_div, abs_of_nonneg (by positivity)])))
  refine htri.trans ?_; rw [add_mul, one_mul, Finset.sum_mul]
  refine add_le_add (Real.one_le_rpow ht (Nat.cast_nonneg _)) (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [mul_pow, ← Real.rpow_natCast t j]
  have hle : t ^ (j : ℝ) ≤ t ^ ((k - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le ht
    (by exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
  calc t ^ (j : ℝ) * r ^ j / (j.factorial : ℝ) = (r ^ j / (j.factorial : ℝ)) * t ^ (j : ℝ) := by
        ring
    _ ≤ _ := by gcongr

private lemma integrableOn_Ioi_rpow_mul_expSubTaylor {k : ℕ} {a r : ℝ}
    (ha_lo : -(k : ℝ) < a) (ha_hi : k = 0 ∨ a < -((k - 1 : ℕ) : ℝ)) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * expSubTaylor k (t * r)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1) * expSubTaylor k (t * r)) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne').mul
      (by unfold expSubTaylor; fun_prop : Continuous fun t ↦ expSubTaylor k (t * r)).continuousOn
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a + k - 1)).1.const_mul
      (r ^ k / (k.factorial : ℝ))).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    calc t ^ (a - 1) * |expSubTaylor k (t * r)|
        ≤ t ^ (a - 1) * ((t * r) ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (abs_expSubTaylor_le k (mul_nonneg ht.1.le hr.le))
            (Real.rpow_pos_of_pos ht.1 _).le
      _ = (r ^ k / (k.factorial : ℝ)) * t ^ (a + k - 1) := by
          rw [mul_pow, ← Real.rpow_natCast t k, show t ^ (a - 1) * (t ^ (k : ℝ) * r ^ k /
            (k.factorial : ℝ)) = (r ^ k / (k.factorial : ℝ)) * (t ^ (a - 1) * t ^ (k : ℝ)) by ring,
            ← Real.rpow_add ht.1, show a - 1 + (k : ℝ) = a + k - 1 by ring]
  · rcases ha_hi with rfl | hhi
    · have hsc := (((integrable_indicator_iff measurableSet_Ioi).mpr
        (Real.GammaIntegral_convergent (by simpa using ha_lo))).comp_mul_left' hr.ne').const_mul
        (r ^ (1 - a))
      have hind : IntegrableOn
          (fun t : ℝ ↦ r ^ (1 - a) * (Real.exp (-(r * t)) * (r * t) ^ (a - 1))) (Ioi 0) := by
        rw [← integrable_indicator_iff measurableSet_Ioi]
        refine hsc.congr (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : 0 < t
        · simp [Set.indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht),
            Set.indicator_of_mem (show r * t ∈ Ioi (0 : ℝ) from mul_pos hr ht)]
        · have hrt : r * t ∉ Ioi (0 : ℝ) := by
            simp only [Set.mem_Ioi, not_lt] at ht ⊢; exact mul_nonpos_of_nonneg_of_nonpos hr.le ht
          simp [Set.indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), Set.indicator_of_notMem hrt]
      refine (hind.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioi
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      dsimp only; rw [expSubTaylor_zero, Real.mul_rpow hr.le ht0.le, mul_comm r t,
        show r ^ (1 - a) * (Real.exp (-(t * r)) * (r ^ (a - 1) * t ^ (a - 1))) =
          (r ^ (1 - a) * r ^ (a - 1)) * (t ^ (a - 1) * Real.exp (-(t * r))) by ring,
        ← Real.rpow_add hr, show 1 - a + (a - 1) = 0 by ring, Real.rpow_zero, one_mul]
    · set C : ℝ := 1 + ∑ j ∈ Finset.range k, r ^ j / (j.factorial : ℝ)
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : a + ((k - 1 : ℕ) : ℝ) - 1 < -1)
        zero_lt_one).const_mul C).mono'
        ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
      calc t ^ (a - 1) * |expSubTaylor k (t * r)| ≤ t ^ (a - 1) * (C * t ^ ((k - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_expSubTaylor_le_poly ht.le hr.le)
              (Real.rpow_pos_of_pos ht0 _).le
        _ = C * t ^ (a + ((k - 1 : ℕ) : ℝ) - 1) := by
            rw [show t ^ (a - 1) * (C * t ^ ((k - 1 : ℕ) : ℝ)) =
              C * (t ^ (a - 1) * t ^ ((k - 1 : ℕ) : ℝ)) by ring, ← Real.rpow_add ht0]
            congr 2; ring

/-- Subtracted Gamma integral identity: for `k = 0` and `a > 0`, or `k ≥ 1` and `-k < a < -(k - 1)`,
$\int_0^\infty t^{a-1} R_k(tr)\,dt = r^{-a}\Gamma(a)$ for every $r > 0$. -/
private lemma integral_Ioi_rpow_mul_expSubTaylor {k : ℕ} {a r : ℝ}
    (ha_lo : -(k : ℝ) < a) (ha_hi : k = 0 ∨ a < -((k - 1 : ℕ) : ℝ)) (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * expSubTaylor k (t * r) = r ^ (-a) * Real.Gamma a := by
  induction k generalizing a with
  | zero =>
    rw [show (fun t : ℝ ↦ t ^ (a - 1) * expSubTaylor 0 (t * r)) =
        fun t ↦ t ^ (a - 1) * Real.exp (-(r * t)) by ext t; simp [expSubTaylor_zero, mul_comm],
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by simpa using ha_lo) hr, one_div,
      Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  | succ k ih =>
    have ha_neg : a < -(k : ℝ) := by simpa using ha_hi.resolve_left (Nat.succ_ne_zero k)
    have ha_ne0 : a ≠ 0 := (lt_of_lt_of_le ha_neg (neg_nonpos.mpr (Nat.cast_nonneg k))).ne
    have ha1_lo : -(k : ℝ) < a + 1 := by push_cast at ha_lo; linarith
    have ha1_hi : k = 0 ∨ a + 1 < -((k - 1 : ℕ) : ℝ) := by
      cases k with
      | zero => exact Or.inl rfl
      | succ m => right; push_cast at ha_neg ⊢; linarith
    have hint1 := integrableOn_Ioi_rpow_mul_expSubTaylor ha_lo ha_hi hr
    have hint2' : IntegrableOn (fun t : ℝ ↦ (r / a) * (t ^ a * expSubTaylor k (t * r))) (Ioi 0) :=
      ((integrableOn_Ioi_rpow_mul_expSubTaylor ha1_lo ha1_hi hr).const_mul (r / a)).congr
        (Eventually.of_forall fun _ ↦ by simp)
    let G : ℝ → ℝ := fun t ↦ (t ^ a / a) * expSubTaylor (k + 1) (t * r)
    let g : ℝ → ℝ := fun t ↦
      t ^ (a - 1) * expSubTaylor (k + 1) (t * r) - (r / a) * (t ^ a * expSubTaylor k (t * r))
    have hderiv : ∀ t > 0, HasDerivAt G (g t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ a / a) (t ^ (a - 1)) t :=
        ((Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')).div_const a).congr_deriv
          (by field_simp [ha_ne0])
      have h2 : HasDerivAt (fun s : ℝ ↦ expSubTaylor (k + 1) (s * r))
          (-expSubTaylor k (t * r) * r) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_expSubTaylor_succ k (t * r)).comp t ((hasDerivAt_id t).mul_const r)
      exact (h1.mul h2).congr_deriv (by dsimp [g]; ring)
    have hg_int : IntegrableOn g (Ioi 0) := hint1.sub hint2'
    have hG_zero : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' (a := fun t ↦ (r ^ (k + 1) / (|a| * ((k + 1).factorial : ℝ))) *
          t ^ (a + (k + 1 : ℕ))) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 a)]
        calc t ^ a / |a| * |expSubTaylor (k + 1) (t * r)|
            ≤ t ^ a / |a| * ((t * r) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (abs_expSubTaylor_le (k + 1) (mul_nonneg ht0.le hr.le))
                (div_nonneg (Real.rpow_pos_of_pos ht0 a).le (abs_nonneg a))
          _ = r ^ (k + 1) / (|a| * ((k + 1).factorial : ℝ)) * t ^ (a + (k + 1 : ℕ)) := by
              rw [mul_pow, ← Real.rpow_natCast t (k + 1), Real.rpow_add ht0]; ring
      · have hpos : 0 < a + ((k + 1 : ℕ) : ℝ) := by push_cast at ha_lo ⊢; linarith
        have h0 := (Real.continuousAt_rpow_const (0 : ℝ) (a + ((k + 1 : ℕ) : ℝ))
          (Or.inr hpos.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [Real.zero_rpow hpos.ne'] at h0; simpa using h0.const_mul _
    have hG_top : Tendsto G atTop (nhds 0) := by
      set C : ℝ := (1 + ∑ j ∈ Finset.range (k + 1), r ^ j / (j.factorial : ℝ)) / |a|
      refine squeeze_zero_norm' (a := fun t ↦ C * t ^ (a + (k : ℝ))) ?_
        (by simpa [neg_neg] using (tendsto_rpow_neg_atTop (by linarith : 0 < -(a + k))).const_mul C)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht0 a)]
      calc t ^ a / |a| * |expSubTaylor (k + 1) (t * r)|
          ≤ t ^ a / |a| * ((1 + ∑ j ∈ Finset.range (k + 1), r ^ j / (j.factorial : ℝ)) *
              t ^ (k : ℝ)) := mul_le_mul_of_nonneg_left
            (by simpa using abs_expSubTaylor_le_poly (k := k + 1) ht hr.le)
            (div_nonneg (Real.rpow_pos_of_pos ht0 a).le (abs_nonneg a))
        _ = C * t ^ (a + (k : ℝ)) := by rw [Real.rpow_add ht0]; dsimp [C]; ring
    have hzero_int : ∫ t in Ioi (0 : ℝ), g t = 0 := by
      have hconv : Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), (Ioi ε).indicator g t)
          (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in Ioi (0 : ℝ), g t)) :=
        tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
          (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
          (Eventually.of_forall fun ε ↦ Eventually.of_forall fun t ↦ by
            by_cases ht : t ∈ Ioi ε <;> simp [Set.indicator, ht]) hg_int.norm (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact tendsto_const_nhds.congr' (by
              filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
              exact (Set.indicator_of_mem hε.2 g).symm))
      refine tendsto_nhds_unique (hconv.congr' ?_) (by simpa using hG_zero.neg)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε.le]
      simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t ht ↦ hderiv t (lt_of_lt_of_le hε ht)) (hg_int.mono_set (Ioi_subset_Ioi hε.le)) hG_top
    rw [integral_sub hint1 hint2', integral_const_mul, sub_eq_zero,
      show ∫ t in Ioi (0 : ℝ), t ^ a * expSubTaylor k (t * r) = r ^ (-(a + 1)) * Real.Gamma (a + 1)
        by simpa using ih ha1_lo ha1_hi, Real.Gamma_add_one ha_ne0] at hzero_int
    rw [hzero_int, show -(a + 1) = -a + (-1) by ring, Real.rpow_add hr, Real.rpow_neg_one]
    field_simp [ha_ne0, hr.ne']

/-- For `-k < a`, `r ↦ ∫ t in Ioc 0 1, t^(a-1) * expSubTaylor k (t * r)` agrees on `[0, ∞)` with
an entire real power series, hence is `ContDiff ℝ (⊤ : ℕ∞)` on `ℝ`. -/
private lemma exists_contDiff_eq_integral_Ioc_expSubTaylor {k : ℕ} {a : ℝ} (ha_lo : -(k : ℝ) < a) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ r ≥ 0,
      F r = ∫ t in Ioc (0 : ℝ) 1, t ^ (a - 1) * expSubTaylor k (t * r) := by
  let c : ℕ → ℝ := fun n ↦ if k ≤ n then (-1 : ℝ) ^ n / ((n.factorial : ℝ) * ((n : ℝ) + a)) else 0
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hka : 0 < (k : ℝ) + a := by linarith
  have hradius : p.radius = ⊤ :=
    FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r ↦
      ((Real.summable_pow_div_factorial r).mul_left ((k : ℝ) + a)⁻¹).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm]
      by_cases hkn : k ≤ n
      · have hna : 0 < (n : ℝ) + a := lt_of_lt_of_le hka (by gcongr)
        have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        simp only [c, hkn, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one,
          one_pow, abs_mul, abs_of_pos hfac, abs_of_pos hna]
        calc 1 / ((n.factorial : ℝ) * ((n : ℝ) + a)) * (r : ℝ) ^ n
            = ((n : ℝ) + a)⁻¹ * ((r : ℝ) ^ n / (n.factorial : ℝ)) := by
              field_simp [hfac.ne', hna.ne']
          _ ≤ _ := by gcongr
      · simp only [c, hkn, ↓reduceIte, norm_zero, zero_mul]; positivity
  refine ⟨p.sum, ?_, fun r hr ↦ ?_⟩
  · have hfp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
      simpa [hradius] using p.hasFPowerSeriesOnBall (by rw [hradius]; exact ENNReal.zero_lt_top)
    have hana : AnalyticOnNhd ℝ p.sum Set.univ := fun x _ ↦ hfp.analyticAt_of_mem (by simp)
    exact (contDiffOn_univ.mp (hana.contDiffOn uniqueDiffOn_univ)).of_le le_top
  · rw [show p.sum r = ∑' n : ℕ, c n * r ^ n by
      change FormalMultilinearSeries.ofScalarsSum c r = _
      simpa [smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq c r]
    have hpow : ∀ (n : ℕ) {t : ℝ}, 0 < t → t ^ (a - 1) * ((-t * r) ^ n / (n.factorial : ℝ)) =
        ((-1 : ℝ) ^ n * r ^ n / (n.factorial : ℝ)) * t ^ ((n : ℝ) + a - 1) := fun n t ht ↦ by
      rw [show -t * r = (-1) * r * t by ring, mul_pow, mul_pow, ← Real.rpow_natCast t n,
        show t ^ (a - 1) * ((-1 : ℝ) ^ n * r ^ n * t ^ (n : ℝ) / (n.factorial : ℝ)) =
          ((-1 : ℝ) ^ n * r ^ n / (n.factorial : ℝ)) * (t ^ (a - 1) * t ^ (n : ℝ)) by ring,
        ← Real.rpow_add ht]; congr 2; ring
    have hint_pow : ∀ {n : ℕ}, k ≤ n →
        ∫ t in Ioc (0 : ℝ) 1, t ^ ((n : ℝ) + a - 1) = ((n : ℝ) + a)⁻¹ := fun {n} hkn ↦ by
      have hna : 0 < (n : ℝ) + a := lt_of_lt_of_le hka (by gcongr)
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : -1 < (n : ℝ) + a - 1)),
        show (n : ℝ) + a - 1 + 1 = (n : ℝ) + a by ring,
        Real.one_rpow, Real.zero_rpow hna.ne', sub_zero, one_div]
    have hpoint : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ (a - 1) * expSubTaylor k (t * r) =
        ∑' n : ℕ, if k ≤ n then t ^ (a - 1) * ((-t * r) ^ n / (n.factorial : ℝ)) else 0 :=
      fun t _ ↦ by
      let f : ℕ → ℝ := fun n ↦ (-(t * r)) ^ n / (n.factorial : ℝ)
      have hsumm : Summable f := Real.summable_pow_div_factorial _
      have hlo : Summable (fun n ↦ if n < k then f n else 0) :=
        summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ by
          simp [Finset.mem_range.not.mp hn]
      have hhi : Summable (fun n ↦ if k ≤ n then f n else 0) :=
        Summable.of_norm_bounded hsumm.norm fun n ↦ by
          by_cases hkn : k ≤ n
          · simp [hkn, f]
          · simp only [hkn, ↓reduceIte, norm_zero]; positivity
      have hadd : (∑' n, f n) = (∑ j ∈ Finset.range k, f j) + ∑' n, if k ≤ n then f n else 0 := by
        rw [← show (∑' n, if n < k then f n else 0) = ∑ j ∈ Finset.range k, f j by
            rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ by simp [Finset.mem_range.not.mp hn]]
            exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj],
          ← hlo.tsum_add hhi]
        exact tsum_congr fun n ↦ by by_cases hkn : k ≤ n <;> simp [hkn, not_lt]
      have htail : expSubTaylor k (t * r) = ∑' n, if k ≤ n then f n else 0 := by
        rw [expSubTaylor, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        change (∑' n, f n) - ∑ j ∈ Finset.range k, f j = _; linarith [hadd]
      rw [htail, ← tsum_mul_left]; congr 1; ext n; split_ifs <;> simp [f, neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hpoint, integral_tsum]
    · refine tsum_congr fun n ↦ ?_
      by_cases hkn : k ≤ n
      · simp only [c, hkn, ↓reduceIte]
        have hna : 0 < (n : ℝ) + a := lt_of_lt_of_le hka (by gcongr)
        have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ hpow n ht.1,
          integral_const_mul, hint_pow hkn]; field_simp [hna.ne', hfac.ne']
      · simp [c, hkn]
    · intro n; by_cases hkn : k ≤ n
      · simp only [hkn, ↓reduceIte]
        exact ((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioc 0 1) ↦
          Or.inl ht.1.ne').mul (by fun_prop : ContinuousOn _ _)).aestronglyMeasurable
          measurableSet_Ioc
      · simp only [hkn, ↓reduceIte]; exact aestronglyMeasurable_const
    · have hle : ∀ n : ℕ, ∫⁻ t in Ioc (0 : ℝ) 1,
          ‖if k ≤ n then t ^ (a - 1) * ((-t * r) ^ n / (n.factorial : ℝ)) else 0‖ₑ ≤
          ENNReal.ofReal (((k : ℝ) + a)⁻¹ * (r ^ n / (n.factorial : ℝ))) := fun n ↦ by
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]
          have hna : (k : ℝ) + a ≤ (n : ℝ) + a := by gcongr
          have hdom : IntegrableOn (fun t : ℝ ↦ (r ^ n / (n.factorial : ℝ)) * t ^ ((n : ℝ) + a - 1))
              (Ioc 0 1) :=
            (intervalIntegral.intervalIntegrable_rpow'
              (by linarith : -1 < (n : ℝ) + a - 1)).1.const_mul _
          rw [lintegral_congr_ae (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [hpow n ht.1, ← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
                abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hr n),
                abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)),
                abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]),
            ← ofReal_integral_eq_lintegral_ofReal hdom (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos ht.1 _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, hint_pow hkn, mul_comm]; gcongr
        · simp [hkn]
      exact (lt_of_le_of_lt (tsum_le_tsum hle) (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((Real.summable_pow_div_factorial r).mul_left _)]
        exact ENNReal.ofReal_lt_top)).ne

private lemma real_exp_neg_le_factorial_div_pow (N : ℕ) {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ (N.factorial : ℝ) / u ^ N := by
  have h := Real.pow_div_factorial_le_exp u hu.le N
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hu N), inv_mul_le_iff₀ (Real.exp_pos u)]
  linarith [(div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp h]

private lemma integrable_rexp_neg_mul_sq_norm_euc {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-t * ‖x‖ ^ 2)) :=
  ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (show 0 < (t : ℂ).re by simpa using ht) 0 0).norm).congr (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [zero_mul, add_zero, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le])

private lemma integral_cexp_neg_mul_sq_norm_eq {d : ℕ} {t : ℝ} (ht : 0 < t)
    (η : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) * (Real.exp (-t * ‖x‖ ^ 2) : ℂ) =
      (((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖η‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
    (show 0 < (t : ℂ).re by simpa using ht) (-Complex.I) η
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(t : ℂ) * (‖x‖ : ℂ) ^ 2 + -Complex.I * (inner ℝ η x : ℂ))) =
      fun x ↦ Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) * (Real.exp (-t * ‖x‖ ^ 2) : ℂ) by
    ext x; rw [real_inner_comm, Complex.exp_add, mul_comm, Complex.ofReal_exp]; push_cast; rfl,
    finrank_euclideanSpace_fin] at h
  rw [h, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le]
  congr 2
  · push_cast; rfl
  · push_cast; rfl
  · rw [neg_sq, Complex.I_sq]; push_cast; ring

private lemma integral_Ioi_rpow_mul_gaussian_freq {d : ℕ} {α : ℝ} (hα : -(d : ℝ) < α)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (-α / 2 - 1) * ((Real.pi / t) ^ ((d : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * t))) =
      2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
        ‖ξ‖ ^ (-(d : ℝ) - α) := by
  have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f := fun u : ℝ ↦ u⁻¹) (f' := fun u : ℝ ↦ -(u ^ 2)⁻¹)
    (fun u hu ↦ (hasDerivAt_inv (Set.mem_Ioi.mp hu).ne').hasDerivWithinAt)
    (fun _ _ _ _ huv ↦ inv_injective huv)
    (fun t : ℝ ↦ t ^ (-α / 2 - 1) * ((Real.pi / t) ^ ((d : ℝ) / 2) *
      Real.exp (-‖ξ‖ ^ 2 / (4 * t))))
  rw [show (fun u : ℝ ↦ u⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ inv_pos.mpr hu,
      fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩] at hsub
  have hcongr : ∀ u ∈ Ioi (0 : ℝ),
      |-(u ^ 2)⁻¹| • ((u⁻¹) ^ (-α / 2 - 1) * ((Real.pi / u⁻¹) ^ ((d : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * u⁻¹)))) =
      Real.pi ^ ((d : ℝ) / 2) *
        (u ^ (((d : ℝ) + α) / 2 - 1) * Real.exp (-((‖ξ‖ ^ 2 / 4) * u))) := fun u hu ↦ by
    have hu0 : 0 < u := hu
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le, div_inv_eq_mul, Real.mul_rpow Real.pi_pos.le hu0.le,
      show -‖ξ‖ ^ 2 / (4 * u⁻¹) = -((‖ξ‖ ^ 2 / 4) * u) by field_simp [hu0.ne'],
      show (u ^ 2)⁻¹ = u ^ (-2 : ℝ) by rw [← Real.rpow_two, Real.rpow_neg hu0.le]]
    calc _ = Real.pi ^ ((d : ℝ) / 2) *
            ((u ^ (-2 : ℝ) * u ^ (-(-α / 2 - 1)) * u ^ ((d : ℝ) / 2)) *
              Real.exp (-((‖ξ‖ ^ 2 / 4) * u))) := by ring
      _ = _ := by rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 3; ring
  rw [hsub, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < ((d : ℝ) + α) / 2)
      (by positivity : 0 < ‖ξ‖ ^ 2 / 4),
    one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
    Real.div_rpow (sq_nonneg ‖ξ‖) (by positivity), ← Real.rpow_natCast ‖ξ‖ 2,
    ← Real.rpow_mul hnorm.le, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul two_pos.le, show (2 : ℝ) * -(((d : ℝ) + α) / 2) = -((d : ℝ) + α) by ring,
    Real.rpow_neg two_pos.le, div_inv_eq_mul,
    show ((2 : ℕ) : ℝ) * -(((d : ℝ) + α) / 2) = -(d : ℝ) - α by push_cast; ring]; ring

private lemma integrable_cexp_cutoff_gaussian_prod {d : ℕ} {α : ℝ} (hα : -(d : ℝ) < α)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_supp : HasCompactSupport ζ)
    (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ) (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          ((ζ p.1 * (p.2 ^ (-α / 2 - 1) * Real.exp (-p.2 * ‖p.1‖ ^ 2)) : ℝ) : ℂ))
      (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
  obtain ⟨Bζ, hBζ⟩ := hζ_smooth.continuous.bounded_above_of_compact_support hζ_supp
  have hBζ_nn : 0 ≤ Bζ := (norm_nonneg _).trans (hBζ 0)
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) *
          ((ζ p.1 * (p.2 ^ (-α / 2 - 1) * Real.exp (-p.2 * ‖p.1‖ ^ 2)) : ℝ) : ℂ))
      (volume.prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      Measure.prod_restrict]
    have hζc := hζ_smooth.continuous
    exact ((by fun_prop : Continuous _).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn ((hζc.comp continuous_fst).continuousOn.mul
        ((ContinuousOn.rpow_const continuousOn_snd
          fun p (hp : p ∈ Set.univ ×ˢ Ioi (1 : ℝ)) ↦ Or.inl (lt_trans zero_lt_one hp.2).ne').mul
          (by fun_prop))))).aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioi)
  have hpt : ∀ t > (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
        ((ζ x * (t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2)) : ℝ) : ℂ)‖ ≤
        (Bζ * t ^ (-α / 2 - 1)) * Real.exp (-t * ‖x‖ ^ 2) := fun t ht0 x ↦ by
    rw [norm_cexp_neg_I_inner_mul, abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _), abs_of_pos (Real.exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by simpa [Real.norm_eq_abs] using hBζ x) (Real.rpow_pos_of_pos ht0 _).le) (Real.exp_pos _).le
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    exact ((integrable_rexp_neg_mul_sq_norm_euc ht0).const_mul _).mono'
      (by have hζc := hζ_smooth.continuous; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall (hpt t ht0))
  · refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -((d : ℝ) + α) / 2 - 1 < -1)
      zero_lt_one).const_mul (Bζ * Real.pi ^ ((d : ℝ) / 2))).mono'
      (hmeas.norm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
        |>.integral_prod_right') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hxt : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2)) : ℝ) : ℂ)‖) :=
      ((integrable_rexp_neg_mul_sq_norm_euc ht0).const_mul _).mono'
        (by have hζc := hζ_smooth.continuous; fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt t ht0 x)
    calc _ ≤ ∫ x, (Bζ * t ^ (-α / 2 - 1)) * Real.exp (-t * ‖x‖ ^ 2) :=
          integral_mono hxt ((integrable_rexp_neg_mul_sq_norm_euc ht0).const_mul _) (hpt t ht0)
      _ = Bζ * Real.pi ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) + α) / 2 - 1) := by
          rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht0,
            finrank_euclideanSpace_fin, Real.div_rpow Real.pi_pos.le ht0.le,
            show Bζ * t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2)) =
              Bζ * Real.pi ^ ((d : ℝ) / 2) * (t ^ (-α / 2 - 1) / t ^ ((d : ℝ) / 2)) by ring,
            ← Real.rpow_sub ht0]; congr 2; ring

private lemma integral_cexp_cutoff_gaussian_eq_conv {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_supp : HasCompactSupport ζ)
    (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ) {t : ℝ} (ht : 0 < t)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ) =
      ∫ η : EuclideanSpace ℝ (Fin d),
        ((𝓕 ((hζ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hζ_smooth)) :
          SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) η) *
          (((Real.pi / t) ^ ((d : ℝ) / 2) *
            Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
  have hfc_supp : HasCompactSupport (fun x ↦ (ζ x : ℂ)) := hζ_supp.comp_left Complex.ofReal_zero
  have hfc_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (ζ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hζ_smooth
  let ψ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := hfc_supp.toSchwartzMap hfc_sm
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 ψ
  have hinv : ∀ x, (ζ x : ℂ) = ∫ η : EuclideanSpace ℝ (Fin d),
      Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I) * φ η := fun x ↦ by
    have h1 := congr_arg (fun f : SchwartzMap _ _ ↦ f x)
      (FourierTransform.fourierInv_fourier_eq
        (F := SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) ψ).symm
    rw [HasCompactSupport.toSchwartzMap_toFun hfc_supp hfc_sm x, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq'] at h1
    exact h1.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [smul_eq_mul, real_inner_comm]))
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-Complex.I * (inner ℝ p.1 ξ : ℂ)) * (Real.exp (-t * ‖p.1‖ ^ 2) : ℂ) *
        (Complex.exp (((2 * Real.pi * inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I) * φ p.2))
      (volume.prod volume) :=
    ((integrable_rexp_neg_mul_sq_norm_euc ht).mul_prod φ.integrable.norm).mono'
      (by have hφc := φ.continuous; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [norm_mul, norm_cexp_neg_I_inner_mul, abs_of_pos (Real.exp_pos _), norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  calc _ = ∫ x, ∫ η, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (Real.exp (-t * ‖x‖ ^ 2) : ℂ) *
          (Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I) * φ η) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Complex.ofReal_mul, ← mul_assoc, mul_right_comm _ (ζ x : ℂ), hinv x,
            ← integral_const_mul])
    _ = ∫ η, ∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (Real.exp (-t * ‖x‖ ^ 2) : ℂ) *
          (Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I) * φ η) :=
        integral_integral_swap hprod
    _ = _ := integral_congr_ae (Eventually.of_forall fun η ↦ by
        dsimp only
        rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (Real.exp (-t * ‖x‖ ^ 2) : ℂ) *
              (Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I) * φ η)) =
            fun x ↦ (Complex.exp (-Complex.I * (inner ℝ x (ξ - (2 * Real.pi) • η) : ℂ)) *
              (Real.exp (-t * ‖x‖ ^ 2) : ℂ)) * φ η by
          ext x; rw [inner_sub_right, real_inner_smul_right]
          have hexp : Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I) =
              Complex.exp (-Complex.I * ((inner ℝ x ξ - 2 * Real.pi * inner ℝ x η : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc _ = (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                Complex.exp (((2 * Real.pi * inner ℝ x η : ℝ) : ℂ) * Complex.I)) *
                (Real.exp (-t * ‖x‖ ^ 2) : ℂ) * φ η := by ring
            _ = _ := by rw [hexp],
          integral_mul_const, integral_cexp_neg_mul_sq_norm_eq ht, mul_comm])

private lemma bound_Ioc_rpow_mul_gaussian_freq {d : ℕ} {α : ℝ} (hα : -(d : ℝ) < α) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      IntegrableOn (fun t : ℝ ↦ t ^ (-α / 2 - 1) *
          ((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * t)))) (Ioc 0 ‖ξ‖) ∧
      ‖∫ t in Ioc (0 : ℝ) ‖ξ‖, t ^ (-α / 2 - 1) *
          ((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * t)))‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  let N : ℕ := ⌈((d : ℝ) + α) / 2⌉₊ + M + 1
  have hN_gt : ((d : ℝ) + α) / 2 < (N : ℝ) := by
    have := Nat.le_ceil (((d : ℝ) + α) / 2); push_cast [N]; linarith
  let C : ℝ := Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N /
    ((N : ℝ) - ((d : ℝ) + α) / 2)
  refine ⟨C, div_nonneg (by positivity) (by linarith), fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  let h : ℝ → ℝ := fun t ↦ t ^ (-α / 2 - 1) *
    ((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * t)))
  have hdom : IntegrableOn (fun t : ℝ ↦
      Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N * ‖ξ‖ ^ (-(2 * (N : ℝ))) *
        t ^ ((N : ℝ) - ((d : ℝ) + α) / 2 - 1)) (Ioc 0 ‖ξ‖) :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : -1 < (N : ℝ) - ((d : ℝ) + α) / 2 - 1) (a := 0) (b := ‖ξ‖)).1.const_mul _
  have hpt : ∀ t ∈ Ioc (0 : ℝ) ‖ξ‖, ‖h t‖ ≤
      Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N * ‖ξ‖ ^ (-(2 * (N : ℝ))) *
        t ^ ((N : ℝ) - ((d : ℝ) + α) / 2 - 1) := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs]; dsimp [h]
    rw [abs_of_pos (by positivity), Real.div_rpow Real.pi_pos.le ht0.le]
    have hexp : Real.exp (-‖ξ‖ ^ 2 / (4 * t)) ≤
        (N.factorial : ℝ) * 4 ^ N * t ^ (N : ℝ) * ‖ξ‖ ^ (-(2 * (N : ℝ))) := by
      rw [neg_div]
      refine (real_exp_neg_le_factorial_div_pow N (by positivity)).trans_eq ?_
      rw [div_pow, mul_pow, div_div_eq_mul_div, ← Real.rpow_natCast t N,
        ← Real.rpow_natCast (‖ξ‖ ^ 2) N, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hξ_pos.le,
        Real.rpow_neg hξ_pos.le, div_eq_mul_inv]; push_cast; ring
    have htp : t ^ (-α / 2 - 1) / t ^ ((d : ℝ) / 2) * t ^ (N : ℝ) =
        t ^ ((N : ℝ) - ((d : ℝ) + α) / 2 - 1) := by
      rw [← Real.rpow_sub ht0, ← Real.rpow_add ht0]; congr 1; ring
    calc t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)))
        ≤ t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) *
            ((N.factorial : ℝ) * 4 ^ N * t ^ (N : ℝ) * ‖ξ‖ ^ (-(2 * (N : ℝ))))) := by gcongr
      _ = Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N * ‖ξ‖ ^ (-(2 * (N : ℝ))) *
            (t ^ (-α / 2 - 1) / t ^ ((d : ℝ) / 2) * t ^ (N : ℝ)) := by ring
      _ = _ := by rw [htp]
  have hint : IntegrableOn h (Ioc 0 ‖ξ‖) := hdom.mono'
    (((ContinuousOn.rpow_const continuousOn_id
        fun t (ht : t ∈ Ioc (0 : ℝ) ‖ξ‖) ↦ Or.inl ht.1.ne').mul
      ((ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Ioc (0 : ℝ) ‖ξ‖) ↦ ht.1.ne')
          fun t (ht : t ∈ Ioc (0 : ℝ) ‖ξ‖) ↦ Or.inl (div_pos Real.pi_pos ht.1).ne').mul
        (ContinuousOn.rexp (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t (ht : t ∈ Ioc (0 : ℝ) ‖ξ‖) ↦
            (mul_pos (by norm_num) ht.1).ne')))).aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hpt t ht)
  refine ⟨hint, ?_⟩
  calc ‖∫ t in Ioc (0 : ℝ) ‖ξ‖, h t‖
      ≤ ∫ t in Ioc (0 : ℝ) ‖ξ‖, ‖h t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioc (0 : ℝ) ‖ξ‖, Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N *
          ‖ξ‖ ^ (-(2 * (N : ℝ))) * t ^ ((N : ℝ) - ((d : ℝ) + α) / 2 - 1) :=
        setIntegral_mono_on hint.norm hdom measurableSet_Ioc hpt
    _ = C * ‖ξ‖ ^ (-((N : ℝ) + ((d : ℝ) + α) / 2)) := by
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hξ_pos.le,
          integral_rpow (Or.inl (by linarith)),
          show (N : ℝ) - ((d : ℝ) + α) / 2 - 1 + 1 = (N : ℝ) - ((d : ℝ) + α) / 2 by ring,
          Real.zero_rpow (by linarith), sub_zero]
        have hxp : ‖ξ‖ ^ (-(2 * (N : ℝ))) * ‖ξ‖ ^ ((N : ℝ) - ((d : ℝ) + α) / 2) =
            ‖ξ‖ ^ (-((N : ℝ) + ((d : ℝ) + α) / 2)) := by
          rw [← Real.rpow_add hξ_pos]; congr 1; ring
        dsimp [C]
        calc _ = (Real.pi ^ ((d : ℝ) / 2) * (N.factorial : ℝ) * 4 ^ N /
                ((N : ℝ) - ((d : ℝ) + α) / 2)) *
                (‖ξ‖ ^ (-(2 * (N : ℝ))) * ‖ξ‖ ^ ((N : ℝ) - ((d : ℝ) + α) / 2)) := by ring
          _ = _ := by rw [hxp]
    _ ≤ C * ‖ξ‖ ^ (-(M : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ (by push_cast [N]; linarith))
          (div_nonneg (by positivity) (by linarith))

private lemma exists_bound_norm_fourier_cutoff_Ioi_gaussian_sub {d : ℕ} {α : ℝ}
    (hα : -(d : ℝ) < α) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) -
        ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
          ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)‖ ≤ C * ‖ξ‖ ^ (-(M : ℝ)) := by
  obtain ⟨Bζ, hBζ⟩ := hζ_smooth.continuous.bounded_above_of_compact_support hζ_supp
  have hBζ_nn : 0 ≤ Bζ := (norm_nonneg _).trans (hBζ 0)
  let φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    𝓕 ((hζ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hζ_smooth))
  let K : ℕ := M + ⌈max (-α / 2) 1⌉₊
  let C_lo : ℝ := Real.pi ^ ((d : ℝ) / 2) *
    ((K.factorial : ℝ) * 16 ^ K * (∫ η, ‖φ η‖) + (4 * Real.pi) ^ K * (∫ η, ‖η‖ ^ K * ‖φ η‖))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hζ_one
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  let L : ℕ := ⌈max (-α / 2) 0⌉₊ + 1
  have hI_tail : IntegrableOn
      (fun t : ℝ ↦ t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t)) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).const_mul
      ((L.factorial : ℝ) / (δ ^ 2 / 4) ^ L)).mono'
      (((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioi (1 : ℝ)) ↦
          Or.inl (lt_trans zero_lt_one ht).ne').mul
        (by fun_prop : ContinuousOn _ _)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hL : (-α / 2 - 1) - (L : ℝ) ≤ -2 := by
      have := (le_max_left (-α / 2) 0).trans (Nat.le_ceil _); push_cast [L]; linarith
    calc t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t)
        ≤ t ^ (-α / 2 - 1) * ((L.factorial : ℝ) / ((δ ^ 2 / 4) * t) ^ L) := by
          rw [neg_mul]; exact mul_le_mul_of_nonneg_left
            (real_exp_neg_le_factorial_div_pow L (by positivity)) (Real.rpow_pos_of_pos ht0 _).le
      _ = ((L.factorial : ℝ) / (δ ^ 2 / 4) ^ L) * t ^ ((-α / 2 - 1) - (L : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast t L,
            show t ^ (-α / 2 - 1) * ((L.factorial : ℝ) / ((δ ^ 2 / 4) ^ L * t ^ (L : ℝ))) =
              ((L.factorial : ℝ) / (δ ^ 2 / 4) ^ L) * (t ^ (-α / 2 - 1) / t ^ (L : ℝ)) by ring,
            ← Real.rpow_sub ht0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le hL) (by positivity)
  let C_hi : ℝ := (Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) *
    (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) *
    (∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t))
  obtain ⟨C_tail, hC_tail_nn, htail_bd⟩ := bound_Ioc_rpow_mul_gaussian_freq (d := d) hα M
  have hC_lo_nn : 0 ≤ C_lo := by
    have h1 : 0 ≤ ∫ η, ‖φ η‖ := integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∫ η, ‖η‖ ^ K * ‖φ η‖ := integral_nonneg fun _ ↦ by positivity
    positivity
  have hC_hi_nn : 0 ≤ C_hi := by
    have h1 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
      integral_nonneg fun _ ↦ (Real.exp_pos _).le
    have h2 : 0 ≤ ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t) :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : t ∈ Ioi (1 : ℝ)) ↦
        mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) _).le (Real.exp_pos _).le
    positivity
  refine ⟨C_lo + C_hi + C_tail, by positivity, fun ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le one_pos hξ
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  have hjoint := integrable_cexp_cutoff_gaussian_prod hα hζ_supp hζ_smooth ξ
  let g_t : ℝ → ℂ := fun t ↦ ((t ^ (-α / 2 - 1) : ℝ) : ℂ) *
    ∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)
  have hg_t_int : IntegrableOn g_t (Ioi 1) :=
    hjoint.integral_prod_right.congr (Eventually.of_forall fun t ↦ by
      dsimp [g_t]; rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; push_cast; ring))
  have hswap : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
        ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) =
      (∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t) + ∫ t in Ioi ‖ξ‖, g_t t := by
    have h1 : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        ∫ x, ∫ t in Ioi (1 : ℝ), Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2)) : ℝ) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [Complex.ofReal_mul, ← mul_assoc, ← integral_complex_ofReal,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring)
    rw [h1, integral_integral_swap hjoint]
    have h2 : (∫ t in Ioi (1 : ℝ), ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * (t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2)) : ℝ) : ℂ)) =
        ∫ t in Ioi (1 : ℝ), g_t t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp [g_t]; rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; push_cast; ring)
    rw [h2, ← Ioc_union_Ioi_eq_Ioi hξ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_t_int.mono_set Ioc_subset_Ioi_self) (hg_t_int.mono_set (Ioi_subset_Ioi hξ))]
  have hlow_bound : ‖∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t‖ ≤ C_lo * ‖ξ‖ ^ (-(M : ℝ)) := by
    have hpt : ∀ t ∈ Ioc (1 : ℝ) ‖ξ‖,
        ‖g_t t‖ ≤ C_lo * ‖ξ‖ ^ (-(K : ℝ)) * ‖ξ‖ ^ (max (-α / 2 - 1) 0) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans zero_lt_one ht.1
      have hinner_bd : ‖∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
            ((ζ x * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)‖ ≤ C_lo * ‖ξ‖ ^ (-(K : ℝ)) := by
        rw [integral_cexp_cutoff_gaussian_eq_conv hζ_supp hζ_smooth ht0 ξ]
        have hdom : Integrable (fun η : EuclideanSpace ℝ (Fin d) ↦
            Real.pi ^ ((d : ℝ) / 2) * ‖ξ‖ ^ (-(K : ℝ)) *
              ((K.factorial : ℝ) * 16 ^ K * ‖φ η‖ + (4 * Real.pi) ^ K * (‖η‖ ^ K * ‖φ η‖))) :=
          ((φ.integrable.norm.const_mul _).add
            ((φ.integrable_pow_mul volume K).const_mul _)).const_mul _
        have hpi_le : (Real.pi / t) ^ ((d : ℝ) / 2) ≤ Real.pi ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (div_le_self Real.pi_pos.le ht.1.le) (by positivity)
        have hexp_le : ∀ η : EuclideanSpace ℝ (Fin d),
            Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)) ≤ 1 := fun η ↦
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        calc ‖∫ η, φ η * (((Real.pi / t) ^ ((d : ℝ) / 2) *
                Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)) : ℝ) : ℂ)‖
            ≤ ∫ η, ‖φ η * (((Real.pi / t) ^ ((d : ℝ) / 2) *
                Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)) : ℝ) : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ η, Real.pi ^ ((d : ℝ) / 2) * ‖ξ‖ ^ (-(K : ℝ)) *
                ((K.factorial : ℝ) * 16 ^ K * ‖φ η‖ + (4 * Real.pi) ^ K * (‖η‖ ^ K * ‖φ η‖)) := by
              refine integral_mono ?_ hdom fun η ↦ ?_
              · refine (φ.integrable.norm.const_mul (Real.pi ^ ((d : ℝ) / 2))).mono'
                  (by have hφc := φ.continuous; fun_prop : Continuous _).aestronglyMeasurable
                  (Eventually.of_forall fun η ↦ ?_)
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real,
                  Real.norm_of_nonneg (by positivity)]
                calc ‖φ η‖ * ((Real.pi / t) ^ ((d : ℝ) / 2) *
                      Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)))
                    ≤ ‖φ η‖ * (Real.pi ^ ((d : ℝ) / 2) * 1) := by gcongr; exact hexp_le η
                  _ = Real.pi ^ ((d : ℝ) / 2) * ‖φ η‖ := by ring
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
                by_cases hη : ‖(2 * Real.pi) • η‖ ≤ ‖ξ‖ / 2
                · have hsub_ge : ‖ξ‖ / 2 ≤ ‖ξ - (2 * Real.pi) • η‖ := by
                    have := norm_sub_norm_le ξ ((2 * Real.pi) • η); linarith
                  have hexp_bd : Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)) ≤
                      (K.factorial : ℝ) * 16 ^ K * ‖ξ‖ ^ (-(K : ℝ)) := by
                    have harg : ‖ξ‖ / 16 ≤ ‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t) := by
                      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                      nlinarith [ht.2, pow_le_pow_left₀ (by positivity) hsub_ge 2]
                    rw [neg_div]
                    calc Real.exp (-(‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)))
                        ≤ Real.exp (-(‖ξ‖ / 16)) := Real.exp_le_exp.mpr (by linarith)
                      _ ≤ (K.factorial : ℝ) / (‖ξ‖ / 16) ^ K :=
                          real_exp_neg_le_factorial_div_pow K (by positivity)
                      _ = (K.factorial : ℝ) * 16 ^ K * ‖ξ‖ ^ (-(K : ℝ)) := by
                          rw [div_pow, div_div_eq_mul_div, Real.rpow_neg hξ_pos.le,
                            Real.rpow_natCast, div_eq_mul_inv]
                  calc ‖φ η‖ * ((Real.pi / t) ^ ((d : ℝ) / 2) *
                        Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)))
                      ≤ ‖φ η‖ * (Real.pi ^ ((d : ℝ) / 2) *
                          ((K.factorial : ℝ) * 16 ^ K * ‖ξ‖ ^ (-(K : ℝ)))) := by gcongr
                    _ = Real.pi ^ ((d : ℝ) / 2) * ‖ξ‖ ^ (-(K : ℝ)) *
                          ((K.factorial : ℝ) * 16 ^ K * ‖φ η‖) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left
                          (le_add_of_nonneg_right (by positivity)) (by positivity)
                · push Not at hη
                  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hη
                  have h1_le : (1 : ℝ) ≤ (4 * Real.pi) ^ K * ‖η‖ ^ K * ‖ξ‖ ^ (-(K : ℝ)) := by
                    rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
                      one_le_div (pow_pos hξ_pos K), ← mul_pow]
                    exact pow_le_pow_left₀ hξ_pos.le (by linarith) K
                  calc ‖φ η‖ * ((Real.pi / t) ^ ((d : ℝ) / 2) *
                        Real.exp (-‖ξ - (2 * Real.pi) • η‖ ^ 2 / (4 * t)))
                      ≤ ‖φ η‖ * (Real.pi ^ ((d : ℝ) / 2) * 1) := by gcongr; exact hexp_le η
                    _ ≤ ‖φ η‖ * (Real.pi ^ ((d : ℝ) / 2) *
                          ((4 * Real.pi) ^ K * ‖η‖ ^ K * ‖ξ‖ ^ (-(K : ℝ)))) := by gcongr
                    _ = Real.pi ^ ((d : ℝ) / 2) * ‖ξ‖ ^ (-(K : ℝ)) *
                          ((4 * Real.pi) ^ K * (‖η‖ ^ K * ‖φ η‖)) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left
                          (le_add_of_nonneg_left (by positivity)) (by positivity)
          _ = C_lo * ‖ξ‖ ^ (-(K : ℝ)) := by
              rw [integral_const_mul, integral_add (φ.integrable.norm.const_mul _)
                ((φ.integrable_pow_mul volume K).const_mul _),
                integral_const_mul, integral_const_mul]; dsimp [C_lo]; ring
      dsimp [g_t]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
      have ht_le : t ^ (-α / 2 - 1) ≤ ‖ξ‖ ^ (max (-α / 2 - 1) 0) :=
        (Real.rpow_le_rpow_of_exponent_le ht.1.le (le_max_left _ _)).trans
          (Real.rpow_le_rpow ht0.le ht.2 (le_max_right _ _))
      calc t ^ (-α / 2 - 1) * ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ((ζ x * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)‖
          ≤ ‖ξ‖ ^ (max (-α / 2 - 1) 0) * (C_lo * ‖ξ‖ ^ (-(K : ℝ))) := by gcongr
        _ = C_lo * ‖ξ‖ ^ (-(K : ℝ)) * ‖ξ‖ ^ (max (-α / 2 - 1) 0) := by ring
    have hK_le : -(K : ℝ) + max (-α / 2 - 1) 0 + 1 ≤ -(M : ℝ) := by
      have hceil : max (-α / 2) 1 ≤ (⌈max (-α / 2) 1⌉₊ : ℝ) := Nat.le_ceil _
      have h1 : max (-α / 2 - 1) 0 + 1 = max (-α / 2) 1 := by
        rcases le_total (-α / 2 - 1) 0 with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]; ring
        · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      push_cast [K]; linarith
    calc ‖∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t‖
        ≤ (C_lo * ‖ξ‖ ^ (-(K : ℝ)) * ‖ξ‖ ^ (max (-α / 2 - 1) 0)) *
            (volume (Ioc (1 : ℝ) ‖ξ‖)).toReal :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hpt
      _ ≤ (C_lo * ‖ξ‖ ^ (-(K : ℝ)) * ‖ξ‖ ^ (max (-α / 2 - 1) 0)) * ‖ξ‖ := by
          rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = C_lo * ‖ξ‖ ^ (-(K : ℝ) + max (-α / 2 - 1) 0 + 1) := by
          have hpow : ‖ξ‖ ^ (-(K : ℝ)) * ‖ξ‖ ^ (max (-α / 2 - 1) 0) * ‖ξ‖ =
              ‖ξ‖ ^ (-(K : ℝ) + max (-α / 2 - 1) 0 + 1) := by
            rw [← Real.rpow_add hξ_pos,
              show ‖ξ‖ ^ (-(K : ℝ) + max (-α / 2 - 1) 0) * ‖ξ‖ =
                ‖ξ‖ ^ (-(K : ℝ) + max (-α / 2 - 1) 0) * ‖ξ‖ ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hξ_pos]
          rw [mul_assoc, mul_assoc, ← mul_assoc (‖ξ‖ ^ _), hpow]
      _ ≤ C_lo * ‖ξ‖ ^ (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hξ hK_le) hC_lo_nn
  let h_main : ℝ → ℝ := fun t ↦ t ^ (-α / 2 - 1) *
    ((Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * t)))
  have hh_int_Ioi : IntegrableOn h_main (Ioi ‖ξ‖) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -((d : ℝ) + α) / 2 - 1 < -1)
      hξ_pos).const_mul (Real.pi ^ ((d : ℝ) / 2))).mono'
      (((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioi ‖ξ‖) ↦
          Or.inl (lt_trans hξ_pos ht).ne').mul
        ((ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id
            fun t (ht : t ∈ Ioi ‖ξ‖) ↦ (lt_trans hξ_pos ht).ne')
            fun t (ht : t ∈ Ioi ‖ξ‖) ↦ Or.inl (div_pos Real.pi_pos (lt_trans hξ_pos ht)).ne').mul
          (ContinuousOn.rexp (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun t (ht : t ∈ Ioi ‖ξ‖) ↦
              (mul_pos (by norm_num) (lt_trans hξ_pos ht)).ne')))).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hξ_pos ht
    rw [Real.norm_eq_abs]; dsimp [h_main]
    rw [abs_of_pos (by positivity), Real.div_rpow Real.pi_pos.le ht0.le]
    have hexp : Real.exp (-‖ξ‖ ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    calc t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * t)))
        ≤ t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) * 1) := by gcongr
      _ = Real.pi ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) + α) / 2 - 1) := by
          rw [show t ^ (-α / 2 - 1) * (Real.pi ^ ((d : ℝ) / 2) / t ^ ((d : ℝ) / 2) * 1) =
            Real.pi ^ ((d : ℝ) / 2) * (t ^ (-α / 2 - 1) / t ^ ((d : ℝ) / 2)) by ring,
            ← Real.rpow_sub ht0]; congr 2; ring
  obtain ⟨hh_int_Ioc, hh_tail_bd⟩ := htail_bd ξ hξ
  have hmain_split : (∫ t in Ioi ‖ξ‖, (h_main t : ℂ)) -
      ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
        ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ) = -((∫ t in Ioc (0 : ℝ) ‖ξ‖, h_main t : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, ← integral_Ioi_rpow_mul_gaussian_freq hα hξ_ne,
      ← Complex.ofReal_sub, ← Complex.ofReal_neg]
    congr 1
    rw [← Ioc_union_Ioi_eq_Ioi hξ_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hh_int_Ioc hh_int_Ioi]; ring
  have hhi_err : ‖(∫ t in Ioi ‖ξ‖, g_t t) - ∫ t in Ioi ‖ξ‖, (h_main t : ℂ)‖ ≤
      C_hi * ‖ξ‖ ^ (-(M : ℝ)) := by
    have hh_c : IntegrableOn (fun t ↦ (h_main t : ℂ)) (Ioi ‖ξ‖) :=
      Complex.ofRealCLM.integrable_comp hh_int_Ioi
    rw [← integral_sub (hg_t_int.mono_set (Ioi_subset_Ioi hξ)) hh_c]
    have hdom_hi : IntegrableOn (fun t : ℝ ↦
        (Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
          (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) *
          (t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t))) (Ioi ‖ξ‖) :=
      (hI_tail.mono_set (Ioi_subset_Ioi hξ)).const_mul _
    calc ‖∫ t in Ioi ‖ξ‖, (g_t t - (h_main t : ℂ))‖
        ≤ ∫ t in Ioi ‖ξ‖, ‖g_t t - (h_main t : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi ‖ξ‖, (Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
            (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) *
            (t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t)) := by
          refine setIntegral_mono_on
            ((hg_t_int.mono_set (Ioi_subset_Ioi hξ)).sub hh_c).norm
            hdom_hi measurableSet_Ioi fun t ht ↦ ?_
          have ht1 : 1 < t := lt_of_le_of_lt hξ ht
          have ht0 : 0 < t := lt_trans zero_lt_one ht1
          have hsub_t : g_t t - (h_main t : ℂ) = ((t ^ (-α / 2 - 1) : ℝ) : ℂ) *
              ∫ x : EuclideanSpace ℝ (Fin d),
                Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                  (((ζ x - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
            dsimp [g_t, h_main]
            rw [Complex.ofReal_mul, ← mul_sub, ← integral_cexp_neg_mul_sq_norm_eq ht0 ξ,
              ← integral_sub]
            · congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
                dsimp only; push_cast; ring)
            · exact ((integrable_rexp_neg_mul_sq_norm_euc ht0).const_mul Bζ).mono'
                (by have hζc := hζ_smooth.continuous; fun_prop : Continuous _).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by
                  rw [norm_cexp_neg_I_inner_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hBζ x)
                    (Real.exp_pos _).le)
            · exact (integrable_rexp_neg_mul_sq_norm_euc ht0).mono'
                (by fun_prop : Continuous _).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by
                  rw [norm_cexp_neg_I_inner_mul, abs_of_pos (Real.exp_pos _)])
          rw [hsub_t, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le]
          have hdom_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
              ((Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
                Real.exp (-(δ ^ 2 / 4) * t)) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
            (integrable_rexp_neg_mul_sq_norm_euc (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
          have hsub1 : ∀ x, |ζ x - 1| ≤ Bζ + 1 := fun x ↦
            (abs_sub _ _).trans (by simpa [Real.norm_eq_abs] using add_le_add_right (hBζ x) 1)
          have hx_bd : ‖∫ x : EuclideanSpace ℝ (Fin d),
              Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                (((ζ x - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)‖ ≤
              (Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
                Real.exp (-(δ ^ 2 / 4) * t) *
                ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
            calc _ ≤ ∫ x, ‖Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                    (((ζ x - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ x, ((Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
                    Real.exp (-(δ ^ 2 / 4) * t)) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
                  refine integral_mono ?_ hdom_x fun x ↦ ?_
                  · exact ((integrable_rexp_neg_mul_sq_norm_euc ht0).const_mul (Bζ + 1)).mono'
                      (by have hζc := hζ_smooth.continuous
                          fun_prop : Continuous _).aestronglyMeasurable
                      (Eventually.of_forall fun x ↦ by
                        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
                          norm_cexp_neg_I_inner_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                        exact mul_le_mul_of_nonneg_right (hsub1 x) (Real.exp_pos _).le)
                  · rw [norm_cexp_neg_I_inner_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                    by_cases hx : ‖x‖ < δ
                    · have hζ1 : ζ x = 1 := hδ₀ (by
                        rw [dist_zero_right]; exact lt_of_lt_of_le hx (min_le_left _ _))
                      rw [hζ1, sub_self, abs_zero, zero_mul]; positivity
                    · push Not at hx
                      have hsq : δ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hx 2
                      have hexp1 : Real.exp (-t * ‖x‖ ^ 2) ≤
                          Real.exp (-((δ ^ 2 / 4) * ‖ξ‖)) * Real.exp (-(δ ^ 2 / 4) * t) *
                            Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
                        rw [← Real.exp_add, ← Real.exp_add]
                        exact Real.exp_le_exp.mpr (by nlinarith [ht.le, ht1.le, sq_nonneg ‖x‖])
                      have hexp2 : Real.exp (-((δ ^ 2 / 4) * ‖ξ‖)) ≤
                          ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) :=
                        (real_exp_neg_le_factorial_div_pow M (by positivity)).trans_eq (by
                          rw [mul_pow, Real.rpow_neg hξ_pos.le, Real.rpow_natCast]; ring)
                      calc |ζ x - 1| * Real.exp (-t * ‖x‖ ^ 2)
                          ≤ (Bζ + 1) * ((((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) *
                              ‖ξ‖ ^ (-(M : ℝ))) * Real.exp (-(δ ^ 2 / 4) * t) *
                              Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
                            mul_le_mul (hsub1 x) (hexp1.trans (by gcongr)) (Real.exp_pos _).le
                              (by positivity)
                        _ = _ := by ring
              _ = _ := by rw [integral_const_mul]
          calc t ^ (-α / 2 - 1) * ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                  (((ζ x - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)‖
              ≤ t ^ (-α / 2 - 1) * ((Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) *
                  ‖ξ‖ ^ (-(M : ℝ)) * Real.exp (-(δ ^ 2 / 4) * t) *
                  ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) := by gcongr
            _ = _ := by ring
      _ ≤ C_hi * ‖ξ‖ ^ (-(M : ℝ)) := by
          rw [integral_const_mul]
          have hle_int := setIntegral_mono_set hI_tail
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                exact mul_nonneg (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht) _).le
                  (Real.exp_pos _).le)
            (Eventually.of_forall (Ioi_subset_Ioi hξ))
          have h1 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
            integral_nonneg fun _ ↦ (Real.exp_pos _).le
          dsimp [C_hi]
          calc _ ≤ (Bζ + 1) * ((M.factorial : ℝ) / (δ ^ 2 / 4) ^ M) * ‖ξ‖ ^ (-(M : ℝ)) *
                (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) *
                (∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-(δ ^ 2 / 4) * t)) := by gcongr
            _ = _ := by ring
  rw [hswap]
  set main : ℂ := ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) *
    Real.Gamma (((d : ℝ) + α) / 2) * ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)
  rw [show (∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t) + (∫ t in Ioi ‖ξ‖, g_t t) - main =
      (∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t) +
        ((∫ t in Ioi ‖ξ‖, g_t t) - ∫ t in Ioi ‖ξ‖, (h_main t : ℂ)) +
        ((∫ t in Ioi ‖ξ‖, (h_main t : ℂ)) - main) by ring, hmain_split]
  calc _ ≤ ‖∫ t in Ioc (1 : ℝ) ‖ξ‖, g_t t‖ +
        ‖(∫ t in Ioi ‖ξ‖, g_t t) - ∫ t in Ioi ‖ξ‖, (h_main t : ℂ)‖ +
        ‖-((∫ t in Ioc (0 : ℝ) ‖ξ‖, h_main t : ℝ) : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_lo * ‖ξ‖ ^ (-(M : ℝ)) + C_hi * ‖ξ‖ ^ (-(M : ℝ)) + C_tail * ‖ξ‖ ^ (-(M : ℝ)) := by
        rw [norm_neg, Complex.norm_real]
        exact add_le_add (add_le_add hlow_bound hhi_err) hh_tail_bd
    _ = (C_lo + C_hi + C_tail) * ‖ξ‖ ^ (-(M : ℝ)) := by ring

/-- Fourier asymptotics of smoothly cut-off scalar homogeneous kernels: for every $\alpha > -d$,
every smooth compactly supported $\zeta$ equal to $1$ on a neighborhood of $0$, and every
$M \in \mathbb{N}$, the unnormalized Fourier integral of $\zeta(x) \|x\|^\alpha$ agrees with
$c_{d,\alpha} \|\xi\|^{-d-\alpha}$ up to $O(\|\xi\|^{-M})$ for $\|\xi\| \ge 1$. -/
theorem exists_bound_norm_fourier_cutoff_norm_rpow_sub {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_supp : HasCompactSupport ζ) (hζ_smooth : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζ_one : ζ =ᶠ[nhds 0] 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), 1 ≤ ‖ξ‖ →
      ‖(∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ α : ℝ) : ℂ)) -
        ((homogFourierConst d α * ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)‖ ≤
        C * ‖ξ‖ ^ (-(M : ℝ)) := by
  have hnorm_sq_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
    have : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x := by
      ext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [this]; exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  by_cases heven : ∃ m : ℕ, α = 2 * (m : ℝ)
  · obtain ⟨m, rfl⟩ := heven
    have hsm : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ζ x * ‖x‖ ^ (2 * (m : ℝ))) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ζ x * ‖x‖ ^ (2 * (m : ℝ))) =
          fun x ↦ ζ x * (‖x‖ ^ 2) ^ m := by
        ext x; congr 1
        rw [← Real.rpow_natCast (‖x‖ ^ 2) m, ← Real.rpow_natCast ‖x‖ 2,
          ← Real.rpow_mul (norm_nonneg x)]; push_cast; rfl
      rw [heq]; exact hζ_smooth.mul (hnorm_sq_smooth.pow m)
    obtain ⟨C, hC, hbd⟩ := exists_bound_norm_fourier_of_hasCompactSupport_contDiff
      hζ_supp.mul_right hsm M
    refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
    simpa [homogFourierConst_two_mul_nat] using hbd ξ hξ
  · push Not at heven
    set a : ℝ := -α / 2
    have hΓ_ne : Real.Gamma a ≠ 0 :=
      Real.Gamma_ne_zero fun m hm ↦ heven m (by dsimp [a] at hm; linarith)
    let k : ℕ := if α < 0 then 0 else ⌊α / 2⌋₊ + 1
    have ha_lo : -(k : ℝ) < a := by
      by_cases hneg : α < 0
      · simp only [k, hneg, ↓reduceIte, Nat.cast_zero, neg_zero, a]; linarith
      · simp only [k, hneg, ↓reduceIte, Nat.cast_add, Nat.cast_one, a]
        have := Nat.lt_floor_add_one (α / 2); linarith
    have ha_hi : k = 0 ∨ a < -((k - 1 : ℕ) : ℝ) := by
      by_cases hneg : α < 0
      · left; simp [k, hneg]
      · right; simp only [k, hneg, ↓reduceIte, Nat.add_sub_cancel, a]
        have hle : (⌊α / 2⌋₊ : ℝ) ≤ α / 2 := Nat.floor_le (by linarith)
        have hne : α / 2 ≠ (⌊α / 2⌋₊ : ℝ) := fun h ↦ heven ⌊α / 2⌋₊ (by linarith)
        linarith [lt_of_le_of_ne hle hne.symm]
    obtain ⟨F, hF_smooth, hF_eq⟩ := exists_contDiff_eq_integral_Ioc_expSubTaylor ha_lo
    let poly : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / (j.factorial : ℝ) * ∫ t in Ioi (1 : ℝ), t ^ (a + (j : ℝ) - 1)) *
          (‖x‖ ^ 2) ^ j
    let P : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ζ x * (F (‖x‖ ^ 2) - poly x)
    have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P :=
      hζ_smooth.mul ((hF_smooth.comp hnorm_sq_smooth).sub
        (ContDiff.sum fun j _ ↦ contDiff_const.mul (hnorm_sq_smooth.pow j)))
    obtain ⟨C₁, hC₁, hbd₁⟩ := exists_bound_norm_fourier_of_hasCompactSupport_contDiff
      hζ_supp.mul_right hP_smooth M
    obtain ⟨C₂, hC₂, hbd₂⟩ := exists_bound_norm_fourier_cutoff_Ioi_gaussian_sub hα
      hζ_supp hζ_smooth hζ_one M
    refine ⟨(C₁ + C₂) / |Real.Gamma a|, by positivity, fun ξ hξ ↦ ?_⟩
    have hae_eq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (Real.Gamma a : ℂ) * (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * ‖x‖ ^ α : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (P x : ℂ) +
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ) := by
      have h0 : ({(0 : EuclideanSpace ℝ (Fin d))} : Set _)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [h0] with x hx
      have hr : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hgam := integral_Ioi_rpow_mul_expSubTaylor ha_lo ha_hi hr
      have hr_pow : (‖x‖ ^ 2) ^ (-a) = ‖x‖ ^ α := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
        congr 1; dsimp [a]; ring
      rw [hr_pow, mul_comm] at hgam
      have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (a - 1) * expSubTaylor k (t * ‖x‖ ^ 2) =
          F (‖x‖ ^ 2) + ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * expSubTaylor k (t * ‖x‖ ^ 2) := by
        have hint := integrableOn_Ioi_rpow_mul_expSubTaylor ha_lo ha_hi hr
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
          measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
          (hint.mono_set (Ioi_subset_Ioi zero_le_one)), hF_eq _ hr.le]
      have hIoi_eq : ∫ t in Ioi (1 : ℝ), t ^ (a - 1) * expSubTaylor k (t * ‖x‖ ^ 2) =
          (∫ t in Ioi (1 : ℝ), t ^ (a - 1) * Real.exp (-t * ‖x‖ ^ 2)) - poly x := by
        rcases ha_hi with hk0 | hhi
        · simp [poly, hk0, expSubTaylor_zero, neg_mul]
        · have hterm_int : ∀ j ∈ Finset.range k,
              IntegrableOn (fun t : ℝ ↦ ((-1 : ℝ) ^ j / (j.factorial : ℝ) * (‖x‖ ^ 2) ^ j) *
                t ^ (a + (j : ℝ) - 1)) (Ioi 1) := fun j hj ↦ by
            have hjk : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
            exact (integrableOn_Ioi_rpow_of_lt (by linarith : a + (j : ℝ) - 1 < -1)
              zero_lt_one).const_mul _
          have hexp_int :
              IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t * ‖x‖ ^ 2)) (Ioi 1) := by
            have ha_neg : a < 0 := lt_of_lt_of_le hhi (neg_nonpos.mpr (Nat.cast_nonneg _))
            refine (integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 < -1) zero_lt_one).mono'
              (((ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Ioi (1 : ℝ)) ↦
                  Or.inl (lt_trans zero_lt_one ht).ne').mul
                (by fun_prop : ContinuousOn _ _)).aestronglyMeasurable measurableSet_Ioi) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 < t := lt_trans zero_lt_one ht
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
            exact mul_le_of_le_one_right (Real.rpow_pos_of_pos ht0 _).le
              (Real.exp_le_one_iff.mpr (by nlinarith))
          have hfun_eq : ∀ t ∈ Ioi (1 : ℝ),
              t ^ (a - 1) * expSubTaylor k (t * ‖x‖ ^ 2) =
              t ^ (a - 1) * Real.exp (-t * ‖x‖ ^ 2) -
                ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ j / (j.factorial : ℝ) * (‖x‖ ^ 2) ^ j) *
                  t ^ (a + (j : ℝ) - 1) := fun t ht ↦ by
            have ht0 : 0 < t := lt_trans zero_lt_one ht
            rw [expSubTaylor, mul_sub, Finset.mul_sum, neg_mul]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show -(t * ‖x‖ ^ 2) = (-1) * ‖x‖ ^ 2 * t by ring, mul_pow, mul_pow,
              ← Real.rpow_natCast t j,
              show t ^ (a - 1) * ((-1 : ℝ) ^ j * (‖x‖ ^ 2) ^ j * t ^ (j : ℝ) / (j.factorial : ℝ)) =
                ((-1 : ℝ) ^ j / (j.factorial : ℝ) * (‖x‖ ^ 2) ^ j) * (t ^ (a - 1) * t ^ (j : ℝ))
                by ring, ← Real.rpow_add ht0]; congr 2; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq,
            integral_sub hexp_int (integrable_finsetSum _ hterm_int),
            integral_finsetSum _ hterm_int]
          congr 1; dsimp [poly]; refine Finset.sum_congr rfl fun j _ ↦ by
            rw [integral_const_mul]; ring
      have hreal : Real.Gamma a * (ζ x * ‖x‖ ^ α) =
          P x + ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) := by
        dsimp [P]; rw [mul_left_comm, ← hgam, hsplit, hIoi_eq]; dsimp [a]; ring
      have hcast := congr_arg (fun r : ℝ ↦ Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (r : ℂ))
        hreal
      rw [Complex.ofReal_mul, Complex.ofReal_add, mul_add] at hcast
      calc (Real.Gamma a : ℂ) * (Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ((ζ x * ‖x‖ ^ α : ℝ) : ℂ))
          = Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
              ((Real.Gamma a : ℂ) * ((ζ x * ‖x‖ ^ α : ℝ) : ℂ)) := by ring
        _ = _ := hcast
    have hint_P : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (P x : ℂ)) :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        ((hζ_supp.mul_right.comp_left Complex.ofReal_zero).mul_left)
    have hint_G : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
      (integrable_cexp_cutoff_gaussian_prod hα hζ_supp hζ_smooth ξ).integral_prod_left.congr
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Complex.ofReal_mul, ← mul_assoc, ← integral_complex_ofReal,
            ← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring)
    have hint_eq := integral_congr_ae hae_eq
    rw [integral_const_mul, integral_add hint_P hint_G] at hint_eq
    have hmul_const :
        (Real.Gamma a : ℂ) * ((homogFourierConst d α * ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ) =
        ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
          ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, homogFourierConst_def]; congr 1
      have hΓ' : Real.Gamma (-(α / 2)) ≠ 0 := by rwa [← neg_div]
      dsimp [a]; rw [neg_div]; field_simp [hΓ']
    have hsub_eq : (Real.Gamma a : ℂ) *
        ((∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * ((ζ x * ‖x‖ ^ α : ℝ) : ℂ)) -
          ((homogFourierConst d α * ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)) =
        (∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (P x : ℂ)) +
        ((∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) -
        ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
          ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)) := by
      rw [mul_sub, hint_eq, hmul_const]; ring
    have hnorm_eq := congr_arg norm hsub_eq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hΓ_ne), mul_comm, hnorm_eq]
    calc _ ≤ ‖∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * (P x : ℂ)‖ +
            ‖(∫ x, Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
                ((ζ x * ∫ t in Ioi (1 : ℝ), t ^ (-α / 2 - 1) * Real.exp (-t * ‖x‖ ^ 2) : ℝ) : ℂ)) -
              ((2 ^ ((d : ℝ) + α) * Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (((d : ℝ) + α) / 2) *
                ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ C₁ * ‖ξ‖ ^ (-(M : ℝ)) + C₂ * ‖ξ‖ ^ (-(M : ℝ)) := add_le_add (hbd₁ ξ hξ) (hbd₂ ξ hξ)
      _ = (C₁ + C₂) * ‖ξ‖ ^ (-(M : ℝ)) := by ring

end MeasureTheory
