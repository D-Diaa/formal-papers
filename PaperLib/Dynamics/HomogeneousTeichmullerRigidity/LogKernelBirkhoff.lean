module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Regularized Logarithmic Kernel and Birkhoff-Sum Exponential Moments

Establishes elementary properties, sharp Birkhoff-average upper bounds, and exponential-moment
estimates for the regularized logarithmic kernel $\phi_r(u) = \log \|e^{2\pi i u} - r\|$ along
rational approximants $|\beta - a_0 / b| \le 2 / b^2$, used in `SubharmonicLdt` to prove the
Bourgain–Goldstein large deviation estimate for analytic $\mathrm{SL}(2, \mathbb{C})$ cocycles.
-/

open MeasureTheory Set Filter Topology

namespace Dynamics

public section

/-! ### 1. Regularized Logarithmic Kernel and Torus Distance -/

/-- Regularized logarithmic kernel $\phi_r(u) = \log \|e^{2\pi i u} - r\|$ on $\mathbb{R}$. -/
@[expose] noncomputable def logKernel (r u : ℝ) : ℝ :=
  Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖

@[simp] lemma logKernel_def (r u : ℝ) :
    logKernel r u = Real.log ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := rfl

lemma continuous_sum_range {α : Type*} [TopologicalSpace α] {n : ℕ} {f : ℕ → α → ℝ}
    (hf : ∀ j < n, Continuous (f j)) :
    Continuous (fun x : α ↦ ∑ j ∈ Finset.range n, f j x) := by
  induction n with
  | zero => simp [continuous_const]
  | succ k ih =>
    have hrew : (fun x : α ↦ ∑ j ∈ Finset.range (k + 1), f j x) =
        fun x ↦ (∑ j ∈ Finset.range k, f j x) + f k x := by
      ext x; exact Finset.sum_range_succ (fun j ↦ f j x) k
    rw [hrew]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf k (Nat.lt_succ_self k))

lemma intervalIntegral_sum_range {n : ℕ} {a b : ℝ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ j < n, IntervalIntegrable (f j) volume a b) :
    ∫ x in a..b, (∑ j ∈ Finset.range n, f j x) =
      ∑ j ∈ Finset.range n, ∫ x in a..b, f j x := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hrew : (fun x : ℝ ↦ ∑ j ∈ Finset.range (k + 1), f j x) =
        fun x ↦ (∑ j ∈ Finset.range k, f j x) + f k x := by
      ext x; exact Finset.sum_range_succ (fun j ↦ f j x) k
    have hsum_int : IntervalIntegrable (fun x : ℝ ↦ ∑ j ∈ Finset.range k, f j x) volume a b := by
      clear ih hrew
      induction k with
      | zero => simp [intervalIntegrable_const]
      | succ m ihm =>
        have hrew' : (fun x : ℝ ↦ ∑ j ∈ Finset.range (m + 1), f j x) =
            fun x ↦ (∑ j ∈ Finset.range m, f j x) + f m x := by
          ext x; exact Finset.sum_range_succ (fun j ↦ f j x) m
        rw [hrew']
        exact (ihm fun j hj ↦ hf j (by omega)).add (hf m (by omega))
    rw [hrew, intervalIntegral.integral_add hsum_int (hf k (Nat.lt_succ_self k)),
      ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj), Finset.sum_range_succ]

private noncomputable def torusDist (u : ℝ) : ℝ :=
  min (Int.fract u) (1 - Int.fract u)

private lemma torusDist_nonneg (u : ℝ) : 0 ≤ torusDist u :=
  le_min (Int.fract_nonneg u) (by linarith [Int.fract_lt_one u])

private lemma torusDist_le_half (u : ℝ) : torusDist u ≤ 1 / 2 := by
  unfold torusDist
  by_cases h : Int.fract u ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma torusDist_eq_of_mem {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    torusDist u = u := by
  have hf : Int.fract u = u := Int.fract_eq_self.mpr ⟨hu0, by linarith⟩
  unfold torusDist; rw [hf]; exact min_eq_left (by linarith)

private lemma norm_exp_two_pi_sub_sq (r u : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 =
      (1 - r) ^ 2 + 4 * r * Real.sin (Real.pi * u) ^ 2 := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) =
      (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
    rw [show 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((Real.cos (2 * Real.pi * u) : ℂ) +
      (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I - (r : ℂ)).re =
      Real.cos (2 * Real.pi * u) - r := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have him : ((Real.cos (2 * Real.pi * u) : ℂ) +
      (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I - (r : ℂ)).im =
      Real.sin (2 * Real.pi * u) := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  rw [hre, him, ← sq, ← sq]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * u)
  have hcos2 : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
    rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
  have hexp2 : (Real.cos (2 * Real.pi * u) - r) ^ 2 + Real.sin (2 * Real.pi * u) ^ 2 =
      1 - 2 * r * Real.cos (2 * Real.pi * u) + r ^ 2 := by linarith
  rw [hexp2, hcos2]; ring

lemma norm_exp_two_pi_sub_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    0 < ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have htri := norm_sub_norm_le (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))) (r : ℂ)
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0] at htri
  linarith

private lemma norm_exp_two_pi_sub_le_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ≤ 2 := by
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  calc ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖
      ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
    _ = 1 + |r| := by rw [h1, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 := by rw [abs_of_nonneg hr0]; linarith

private lemma abs_sin_pi_eq_sin_pi_torusDist (u : ℝ) :
    |Real.sin (Real.pi * u)| = Real.sin (Real.pi * torusDist u) := by
  have hu : u = (⌊u⌋ : ℝ) + Int.fract u := (Int.floor_add_fract u).symm
  have hper : |Real.sin (Real.pi * u)| = |Real.sin (Real.pi * Int.fract u)| := by
    conv_lhs => rw [hu, mul_add]
    rw [show Real.pi * (⌊u⌋ : ℝ) + Real.pi * Int.fract u =
      Real.pi * Int.fract u + (⌊u⌋ : ℝ) * Real.pi by ring, Real.sin_add_int_mul_pi]
    rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hf0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hf1 : Int.fract u < 1 := Int.fract_lt_one u
  have hsn : 0 ≤ Real.sin (Real.pi * Int.fract u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [hper, abs_of_nonneg hsn]
  unfold torusDist
  by_cases h : Int.fract u ≤ 1 - Int.fract u
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h)]
    rw [show Real.pi * (1 - Int.fract u) = Real.pi - Real.pi * Int.fract u by ring,
      Real.sin_pi_sub]

private lemma two_mul_torusDist_le_norm_exp_sub {r : ℝ} (hr0 : 0 ≤ r) (u : ℝ) :
    2 * torusDist u ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
  set d := torusDist u
  have hd0 : 0 ≤ d := torusDist_nonneg u
  have hd1 : d ≤ 1 / 2 := torusDist_le_half u
  have hsin_d : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * d)
      (by nlinarith [Real.pi_pos] : Real.pi * d ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (Real.pi * d) = 2 * d := by field_simp [Real.pi_pos.ne']
    linarith
  have hsin_sq : (2 * d) ^ 2 ≤ Real.sin (Real.pi * u) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * u)), abs_sin_pi_eq_sin_pi_torusDist]
    exact pow_le_pow_left₀ (by positivity) hsin_d 2
  have hsq_ge : Real.sin (Real.pi * u) ^ 2 ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 := by
    rw [norm_exp_two_pi_sub_sq]
    set s := Real.sin (Real.pi * u)
    have hs1 : s ^ 2 ≤ 1 := Real.sin_sq_le_one _
    by_cases h34 : s ^ 2 ≤ 3 / 4
    · nlinarith [sq_nonneg (r + 2 * s ^ 2 - 1), sq_nonneg s]
    · nlinarith [sq_nonneg r]
  have hcomb : (2 * d) ^ 2 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 :=
    hsin_sq.trans hsq_ge
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ))]

lemma continuous_logKernel_comp {α : Type*} [TopologicalSpace α] {r u : α → ℝ}
    (hrC : Continuous r) (huC : Continuous u) (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x < 1) :
    Continuous (fun x ↦ logKernel (r x) (u x)) := by
  simp_rw [logKernel_def]
  refine Continuous.log (continuous_norm.comp ?_) fun x ↦
    (norm_exp_two_pi_sub_pos (hr0 x) (hr1 x) (u x)).ne'
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp huC))).sub
    (Complex.continuous_ofReal.comp hrC)

lemma continuous_logKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (logKernel r) :=
  continuous_logKernel_comp continuous_const continuous_id (fun _ ↦ hr0) (fun _ ↦ hr1)

private lemma logKernel_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : ℝ) :
    logKernel r u ≤ 1 := by
  rw [logKernel_def]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp two_pos]
    linarith [Real.exp_one_gt_d9]
  exact (Real.log_le_log (norm_exp_two_pi_sub_pos hr0 hr1 u)
    (norm_exp_two_pi_sub_le_two hr0 hr1.le u)).trans hlog2

lemma logKernel_periodic (r u : ℝ) : logKernel r (u + 1) = logKernel r u := by
  simp_rw [logKernel_def]
  congr 1
  have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) - (r : ℂ)‖ ^ 2 =
      ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 := by
    rw [norm_exp_two_pi_sub_sq, norm_exp_two_pi_sub_sq, mul_add, mul_one,
      Real.sin_add_pi, neg_sq]
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) - (r : ℂ)),
    norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ))]

private lemma logKernel_neg (r u : ℝ) : logKernel r (-u) = logKernel r u := by
  simp_rw [logKernel_def]
  congr 1
  have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * ((-u : ℝ) : ℂ)) - (r : ℂ)‖ ^ 2 =
      ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 := by
    rw [norm_exp_two_pi_sub_sq, norm_exp_two_pi_sub_sq, mul_neg, Real.sin_neg, neg_sq]
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * ((-u : ℝ) : ℂ)) - (r : ℂ)),
    norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ))]

private lemma logKernel_one_sub (r u : ℝ) : logKernel r (1 - u) = logKernel r u := by
  have h := logKernel_periodic r (-u)
  rw [show -u + 1 = 1 - u by ring] at h
  rw [h, logKernel_neg]

private lemma logKernel_mono_on {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    logKernel r u ≤ logKernel r v := by
  simp_rw [logKernel_def]
  refine Real.log_le_log (norm_exp_two_pi_sub_pos hr0 hr1 u) ?_
  have hsin : Real.sin (Real.pi * u) ≤ Real.sin (Real.pi * v) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsin_nn : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (v : ℂ)) - (r : ℂ)‖ ^ 2 := by
    rw [norm_exp_two_pi_sub_sq, norm_exp_two_pi_sub_sq]
    have hsp : Real.sin (Real.pi * u) ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 :=
      pow_le_pow_left₀ hsin_nn hsin 2
    nlinarith
  nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)),
    norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (v : ℂ)) - (r : ℂ))]

private lemma integral_logKernel_eq_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ u in (0 : ℝ)..1, logKernel r u = 0 := by
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun (n : ℕ) (u : ℝ) ↦ -(r ^ (n + 1) / ((n : ℝ) + 1) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)))
    (f := logKernel r)
    (bound := fun n _ ↦ r ^ (n + 1))
    (fun n ↦ (by fun_prop : Continuous fun u : ℝ ↦
      -(r ^ (n + 1) / ((n : ℝ) + 1) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u))).aestronglyMeasurable)
    (fun n ↦ Eventually.of_forall fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_of_pos (pow_pos hr0 _),
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : r ^ (n + 1) / ((n : ℝ) + 1) ≤ r ^ (n + 1) :=
        div_le_self (pow_pos hr0 _).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc r ^ (n + 1) / ((n : ℝ) + 1) * |Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)|
          ≤ r ^ (n + 1) * 1 := mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _)
            (pow_pos hr0 _).le
        _ = r ^ (n + 1) := mul_one _)
    (Eventually.of_forall fun _ _ ↦
      ((summable_geometric_of_lt_one hr0.le hr1).comp_injective Nat.succ_injective).congr
        fun _ ↦ rfl)
    intervalIntegrable_const
    (Eventually.of_forall fun u _ ↦ log_norm_exp_sub_eq_tsum hr0 hr1 u)
  have hzero : ∀ n : ℕ,
      ∫ u in (0 : ℝ)..1, -(r ^ (n + 1) / ((n : ℝ) + 1) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * u)) = 0 := by
    intro n
    set ω : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ)
    have hω : ω ≠ 0 := by dsimp [ω]; positivity
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u ↦ -(r ^ (n + 1) / ((n : ℝ) + 1)) * (Real.sin (ω * u) / ω))
          (-(r ^ (n + 1) / ((n : ℝ) + 1) * Real.cos (ω * u))) u := by
      intro u _
      have h1 : HasDerivAt (fun u ↦ Real.sin (ω * u)) (Real.cos (ω * u) * ω) u :=
        (Real.hasDerivAt_sin (ω * u)).comp u
          (((hasDerivAt_id' u).const_mul ω).congr_deriv (by ring))
      exact ((h1.div_const ω).const_mul _).congr_deriv (by field_simp [hω])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦
        -(r ^ (n + 1) / ((n : ℝ) + 1) * Real.cos (ω * u))).intervalIntegrable 0 1)]
    have hsin1 : Real.sin (ω * 1) = 0 := by
      rw [mul_one]; dsimp [ω]
      rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi by
        push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [hsin1, mul_zero, Real.sin_zero]; ring
  have hsum0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (∫ u in (0 : ℝ)..1, logKernel r u) := by
    simpa only [hzero] using hsum
  exact hsum0.unique hasSum_zero

private lemma integral_inv_sqrt_norm_exp_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ u in (0 : ℝ)..1,
      (Real.sqrt ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖)⁻¹ ≤ 2 := by
  let f : ℝ → ℝ := fun u ↦
    (Real.sqrt ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖)⁻¹
  have hf_cont : Continuous f := by
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_norm.comp
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))).sub continuous_const))) fun u ↦ ?_
    exact (Real.sqrt_pos.mpr (norm_exp_two_pi_sub_pos hr0 hr1 u)).ne'
  have hf_symm : ∀ u, f (1 - u) = f u := by
    intro u; dsimp [f]
    have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - u : ℝ) : ℂ)) - (r : ℂ)‖ ^ 2 =
        ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 := by
      rw [norm_exp_two_pi_sub_sq, norm_exp_two_pi_sub_sq,
        show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((1 - u : ℝ) : ℂ)) - (r : ℂ)‖ =
        ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
      nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * ((1 - u : ℝ) : ℂ)) - (r : ℂ)),
        norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ))]
    rw [hnorm]
  have hhalf_eq : ∫ u in (1 / 2 : ℝ)..1, f u = ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u := by
    have h := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun u _ ↦ hf_symm u
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
    (hf_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  have hhalf_le : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u ≤ 1 := by
    have hlim : Tendsto (fun η : ℝ ↦ ∫ u in η..(1 / 2 : ℝ), f u)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..(1 / 2 : ℝ), f u)) := by
      have hc : Continuous (fun η : ℝ ↦ ∫ u in η..(1 / 2 : ℝ), f u) := by
        have h1 : (fun η : ℝ ↦ ∫ u in η..(1 / 2 : ℝ), f u) =
            fun η ↦ -(∫ u in (1 / 2 : ℝ)..η, f u) :=
          funext fun η ↦ intervalIntegral.integral_symm _ _
        rw [h1]
        exact (intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b)
          (1 / 2)).neg
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
    have hmono : ∫ u in η..(1 / 2 : ℝ), f u ≤ ∫ u in η..(1 / 2 : ℝ), (Real.sqrt (2 * u))⁻¹ := by
      refine intervalIntegral.integral_mono_on hη.2.le (hf_cont.intervalIntegrable η (1 / 2)) ?_ ?_
      · refine ContinuousOn.intervalIntegrable_of_Icc hη.2.le ?_
        refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
          |>.continuousOn) fun u hu ↦ ?_
        exact (Real.sqrt_pos.mpr (by linarith [hη.1, hu.1])).ne'
      · intro u hu
        have hle : 2 * u ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
          have := two_mul_torusDist_le_norm_exp_sub hr0 u
          rwa [torusDist_eq_of_mem (by linarith [hη.1, hu.1]) hu.2] at this
        have hpos : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.mpr (by linarith [hη.1, hu.1])
        exact inv_anti₀ hpos (Real.sqrt_le_sqrt hle)
    have hftc : ∫ u in η..(1 / 2 : ℝ), (Real.sqrt (2 * u))⁻¹ = 1 - Real.sqrt (2 * η) := by
      have hd : ∀ u ∈ uIcc η (1 / 2 : ℝ),
          HasDerivAt (fun u ↦ Real.sqrt (2 * u)) (Real.sqrt (2 * u))⁻¹ u := by
        intro u hu
        rw [uIcc_of_le hη.2.le] at hu
        have h2u : 2 * u ≠ 0 := by linarith [hη.1, hu.1]
        have h1 : HasDerivAt (fun u ↦ Real.sqrt (2 * u)) ((2 * 1) / (2 * Real.sqrt (2 * u))) u :=
          ((hasDerivAt_id' u).const_mul 2).sqrt h2u
        exact h1.congr_deriv
          (by field_simp [(Real.sqrt_pos.mpr (by linarith [hη.1, hu.1] : (0 : ℝ) < 2 * u)).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · norm_num
      · refine ContinuousOn.intervalIntegrable_of_Icc hη.2.le ?_
        refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
          |>.continuousOn) fun u hu ↦ ?_
        exact (Real.sqrt_pos.mpr (by linarith [hη.1, hu.1])).ne'
    linarith [Real.sqrt_nonneg (2 * η)]
  change ∫ u in (0 : ℝ)..1, f u ≤ 2
  linarith

private lemma neg_integral_logKernel_le {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) :
    -(∫ u in (0 : ℝ)..c, logKernel r u) ≤ c * (1 - Real.log (2 * c)) := by
  rw [← intervalIntegral.integral_neg]
  have hcont : Continuous (fun u ↦ -logKernel r u) := (continuous_logKernel hr0 hr1).neg
  have hlim : Tendsto (fun η : ℝ ↦ ∫ u in η..c, -logKernel r u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0 : ℝ)..c, -logKernel r u)) := by
    have hc : Continuous (fun η : ℝ ↦ ∫ u in η..c, -logKernel r u) := by
      have h1 : (fun η : ℝ ↦ ∫ u in η..c, -logKernel r u) =
          fun η ↦ -(∫ u in c..η, -logKernel r u) :=
        funext fun η ↦ intervalIntegral.integral_symm _ _
      rw [h1]
      exact (intervalIntegral.continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) c).neg
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hc0] with η hη
  have hlog_int : IntervalIntegrable (fun u : ℝ ↦ -Real.log (2 * u)) volume η c := by
    refine ContinuousOn.intervalIntegrable_of_Icc hη.2.le ?_
    refine ContinuousOn.neg (ContinuousOn.log (continuous_const.mul continuous_id).continuousOn
      fun u hu ↦ by linarith [hη.1, hu.1])
  have hmono : ∫ u in η..c, -logKernel r u ≤ ∫ u in η..c, -Real.log (2 * u) := by
    refine intervalIntegral.integral_mono_on hη.2.le (hcont.intervalIntegrable η c) hlog_int ?_
    intro u hu
    have hle : 2 * u ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
      have := two_mul_torusDist_le_norm_exp_sub hr0 u
      rwa [torusDist_eq_of_mem (by linarith [hη.1, hu.1]) (hu.2.trans hc1)] at this
    exact neg_le_neg (Real.log_le_log (by linarith [hη.1, hu.1]) hle)
  have hftc : ∫ u in η..c, -Real.log (2 * u) =
      c * (1 - Real.log (2 * c)) - η * (1 - Real.log (2 * η)) := by
    have hd : ∀ u ∈ uIcc η c,
        HasDerivAt (fun u ↦ u * (1 - Real.log (2 * u))) (-Real.log (2 * u)) u := by
      intro u hu
      rw [uIcc_of_le hη.2.le] at hu
      have hu_pos : 0 < u := by linarith [hη.1, hu.1]
      have hlog : HasDerivAt (fun u ↦ Real.log (2 * u)) (u⁻¹) u := by
        have h := (Real.hasDerivAt_log (by positivity : (2 * u : ℝ) ≠ 0)).comp u
          ((hasDerivAt_id' u).const_mul 2)
        exact h.congr_deriv (by field_simp [hu_pos.ne'])
      exact ((hasDerivAt_id' u).mul (hlog.const_sub 1)).congr_deriv
        (by field_simp [hu_pos.ne']; ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hlog_int
  have hη_log : Real.log (2 * η) ≤ 0 :=
    Real.log_nonpos (by linarith [hη.1]) (by linarith [hη.2, hc1])
  have hη_nn : 0 ≤ η * (1 - Real.log (2 * η)) :=
    mul_nonneg hη.1.le (by linarith)
  linarith

/-! ### 2. Birkhoff-Sum Upper Bound and Exponential Moment for `logKernel` -/

private lemma sum_intervalIntegral_grid {f : ℝ → ℝ} (hf : Continuous f) {b : ℕ}
    (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n,
      ∫ t in ((k : ℝ) / (b : ℝ))..(((k + 1 : ℕ) : ℝ) / (b : ℝ)), f t =
    ∫ t in ((m : ℝ) / (b : ℝ))..((n : ℝ) / (b : ℝ)), f t := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0; simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hmn', ih hmn']
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma sum_bij_coprime_mod {a₀ : ℤ} {b : ℕ} (hb : 0 < b) (hcop : Nat.Coprime a₀.natAbs b)
    (m₀ : ℤ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range b, g (((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat) =
      ∑ k ∈ Finset.range b, g k := by
  have hb_pos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  let f : ℕ → ℕ := fun j ↦ ((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat
  have hf_lt : ∀ j, f j < b := fun j ↦ by
    have hnn : 0 ≤ (m₀ + (j : ℤ) * a₀) % (b : ℤ) := Int.emod_nonneg _ hb_pos.ne'
    have hlt : (m₀ + (j : ℤ) * a₀) % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos _ hb_pos
    dsimp only [f]; omega
  have hf_inj : Set.InjOn f (Finset.range b : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    have hnn₁ : 0 ≤ (m₀ + (j₁ : ℤ) * a₀) % (b : ℤ) := Int.emod_nonneg _ hb_pos.ne'
    have hnn₂ : 0 ≤ (m₀ + (j₂ : ℤ) * a₀) % (b : ℤ) := Int.emod_nonneg _ hb_pos.ne'
    have hmod : (m₀ + (j₁ : ℤ) * a₀) % (b : ℤ) = (m₀ + (j₂ : ℤ) * a₀) % (b : ℤ) := by
      have h1 : (((m₀ + (j₁ : ℤ) * a₀) % (b : ℤ)).toNat : ℤ) = (m₀ + (j₁ : ℤ) * a₀) % (b : ℤ) :=
        Int.toNat_of_nonneg hnn₁
      have h2 : (((m₀ + (j₂ : ℤ) * a₀) % (b : ℤ)).toNat : ℤ) = (m₀ + (j₂ : ℤ) * a₀) % (b : ℤ) :=
        Int.toNat_of_nonneg hnn₂
      have heq' : (f j₁ : ℤ) = (f j₂ : ℤ) := by exact_mod_cast heq
      dsimp [f] at heq'; linarith
    have hdvd : (b : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) * a₀ := by
      have hsub : (b : ℤ) ∣ (m₀ + (j₁ : ℤ) * a₀) - (m₀ + (j₂ : ℤ) * a₀) :=
        Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
      have hring : (m₀ + (j₁ : ℤ) * a₀) - (m₀ + (j₂ : ℤ) * a₀) = ((j₁ : ℤ) - (j₂ : ℤ)) * a₀ := by
        ring
      rwa [hring] at hsub
    have hcop_int : IsCoprime (b : ℤ) a₀ := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
      exact hcop.symm
    have hdvd_diff : (b : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) :=
      hcop_int.dvd_of_dvd_mul_right hdvd
    obtain ⟨q, hq⟩ := hdvd_diff
    have hlt1 : -(b : ℤ) < (j₁ : ℤ) - (j₂ : ℤ) := by omega
    have hlt2 : (j₁ : ℤ) - (j₂ : ℤ) < (b : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  have hbij : Set.BijOn f (Finset.range b : Set ℕ) (Finset.range b : Set ℕ) := by
    refine ⟨fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hf_lt j)), hf_inj, ?_⟩
    have hmaps : Set.MapsTo f (Finset.range b : Set ℕ) (Finset.range b : Set ℕ) :=
      fun j _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hf_lt j))
    exact Finset.surjOn_of_injOn_of_card_le f hmaps hf_inj le_rfl
  exact Finset.sum_bij (fun j _ ↦ f j) (fun j hj ↦ hbij.mapsTo hj)
    (fun j₁ hj₁ j₂ hj₂ h ↦ hbij.injOn hj₁ hj₂ h)
    (fun k hk ↦ by obtain ⟨j, hj, rfl⟩ := hbij.surjOn hk; exact ⟨j, hj, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma logKernel_shift_eq_grid {r β : ℝ} {a₀ : ℤ} {b : ℕ} (hb : 0 < b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2)) (x : ℝ) {j : ℕ} (hj : j < b) :
    ∃ u : ℝ, logKernel r (x + (j : ℝ) * β) = logKernel r u ∧
      let k : ℕ := ((⌊(b : ℝ) * x⌋ + (j : ℤ) * a₀) % (b : ℤ)).toNat
      ((k : ℝ) - 2) / (b : ℝ) ≤ u ∧ u ≤ ((k : ℝ) + 3) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb_zpos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
  set m₀ : ℤ := ⌊(b : ℝ) * x⌋
  set k : ℕ := ((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat
  set q : ℤ := (m₀ + (j : ℤ) * a₀) / (b : ℤ)
  have hk_cast : (k : ℤ) = (m₀ + (j : ℤ) * a₀) % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hb_zpos.ne')
  have hdiv : (b : ℤ) * q + (k : ℤ) = m₀ + (j : ℤ) * a₀ := by
    rw [hk_cast]; exact Int.mul_ediv_add_emod _ _
  set α₀ : ℝ := Int.fract ((b : ℝ) * x) / (b : ℝ)
  have hx_eq : x = (m₀ : ℝ) / (b : ℝ) + α₀ := by
    have hf : (b : ℝ) * x = (m₀ : ℝ) + Int.fract ((b : ℝ) * x) :=
      (Int.floor_add_fract ((b : ℝ) * x)).symm
    have h1 : ((m₀ : ℝ) + Int.fract ((b : ℝ) * x)) / (b : ℝ) = (m₀ : ℝ) / (b : ℝ) + α₀ :=
      add_div _ _ _
    rw [← h1, ← hf]; field_simp [hb_pos.ne']
  set u : ℝ := (k : ℝ) / (b : ℝ) + α₀ + (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ))
  have hdiff : x + (j : ℝ) * β = u + (q : ℝ) := by
    have hdiv_r : (b : ℝ) * (q : ℝ) + (k : ℝ) = (m₀ : ℝ) + (j : ℝ) * (a₀ : ℝ) := by
      exact_mod_cast hdiv
    dsimp [u]; rw [hx_eq]; field_simp [hb_pos.ne']; linarith
  have hper_int : ∀ (n : ℤ) (v : ℝ), logKernel r (v + (n : ℝ)) = logKernel r v := by
    intro n v
    have hp : Function.Periodic (logKernel r) 1 := logKernel_periodic r
    simpa [Int.cast_mul, mul_one] using hp.int_mul n v
  refine ⟨u, by rw [hdiff, hper_int], ?_, ?_⟩
  · have hα0 : 0 ≤ α₀ := div_nonneg (Int.fract_nonneg _) hb_pos.le
    have hjb : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj.le
    have hβ := (abs_le.mp happrox).1
    have hmul : (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ)) ≥ -(2 / (b : ℝ)) := by
      have h1 : (j : ℝ) * (-(2 / ((b : ℝ) ^ 2))) ≤ (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg j)
      have h2 : -(2 / (b : ℝ)) ≤ (j : ℝ) * (-(2 / ((b : ℝ) ^ 2))) := by
        have h3 : (j : ℝ) * (2 / ((b : ℝ) ^ 2)) ≤ (b : ℝ) * (2 / ((b : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hjb (by positivity)
        have h4 : (b : ℝ) * (2 / ((b : ℝ) ^ 2)) = 2 / (b : ℝ) := by field_simp [hb_pos.ne']
        linarith
      linarith
    dsimp [u]
    have hsub : ((k : ℝ) - 2) / (b : ℝ) = (k : ℝ) / (b : ℝ) - 2 / (b : ℝ) := sub_div _ _ _
    linarith
  · have hα1 : α₀ ≤ 1 / (b : ℝ) := div_le_div_of_nonneg_right (Int.fract_lt_one _).le hb_pos.le
    have hjb : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hj.le
    have hβ := (abs_le.mp happrox).2
    have hmul : (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ)) ≤ 2 / (b : ℝ) := by
      calc (j : ℝ) * (β - (a₀ : ℝ) / (b : ℝ))
          ≤ (j : ℝ) * (2 / ((b : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg j)
        _ ≤ (b : ℝ) * (2 / ((b : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hjb (by positivity)
        _ = 2 / (b : ℝ) := by field_simp [hb_pos.ne']
    dsimp [u]
    have hadd : ((k : ℝ) + 3) / (b : ℝ) = (k : ℝ) / (b : ℝ) + 1 / (b : ℝ) + 2 / (b : ℝ) := by
      field_simp [hb_pos.ne']; ring
    linarith

lemma one_lt_log_add_one {b : ℕ} (hb : 2 ≤ b) : 1 < Real.log ((b : ℝ) + 1) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hb3 : (3 : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ b + 1)
  linarith [Real.exp_one_lt_d9]

lemma birkhoffAvg_logKernel_le {r β : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a₀ : ℤ} {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2)) (x : ℝ) :
    (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) ≤
      60 * Real.log ((b : ℝ) + 1) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog_gt1 : 1 < Real.log ((b : ℝ) + 1) := one_lt_log_add_one hb
  by_cases hb12 : b < 12
  · have hsum_le : ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) ≤ (b : ℝ) := by
      calc ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)
          ≤ ∑ _j ∈ Finset.range b, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ logKernel_le_one hr0.le hr1 _
        _ = (b : ℝ) := by simp
    have havg : (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hb_pos, mul_one]; exact hsum_le
    have hb_le : (b : ℝ) ≤ 12 := by exact_mod_cast hb12.le
    have h60 : 1 ≤ 60 * Real.log ((b : ℝ) + 1) / (b : ℝ) := by
      rw [one_le_div hb_pos]; nlinarith
    linarith
  · push Not at hb12
    set h : ℕ := b / 2
    have hh6 : 6 ≤ h := by omega
    have h2h_le : 2 * h ≤ b := by omega
    have hb_le_2h1 : b ≤ 2 * h + 1 := by omega
    set m₀ : ℤ := ⌊(b : ℝ) * x⌋
    let gUp : ℕ → ℝ := fun k ↦
      if k ≤ h - 4 then
        (b : ℝ) * ∫ t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t
      else if h + 4 ≤ k then
        (b : ℝ) * ∫ t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t
      else 1
    have hcont : Continuous (logKernel r) := continuous_logKernel hr0.le hr1
    have hpt : ∀ j ∈ Finset.range b,
        logKernel r (x + (j : ℝ) * β) ≤ gUp (((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat) := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨u, heq, hu_lo, hu_hi⟩ := logKernel_shift_eq_grid (by omega) happrox x hj
      set k : ℕ := ((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat
      have hk_lt : k < b := by
        have hzb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
        have h1 := Int.emod_nonneg (m₀ + (j : ℤ) * a₀) hzb.ne'
        have h2 := Int.emod_lt_of_pos (m₀ + (j : ℤ) * a₀) hzb
        omega
      rw [heq]; dsimp only [gUp]
      split_ifs with h1 h2
      · have habs : |u| ≤ ((k + 3 : ℕ) : ℝ) / (b : ℝ) := by
          rw [abs_le]; constructor
          · have h3 : -((k + 3 : ℕ) : ℝ) ≤ (k : ℝ) - 2 := by push_cast; linarith
            calc -(((k + 3 : ℕ) : ℝ) / (b : ℝ)) = (-((k + 3 : ℕ) : ℝ)) / (b : ℝ) := by ring
              _ ≤ ((k : ℝ) - 2) / (b : ℝ) := div_le_div_of_nonneg_right h3 hb_pos.le
              _ ≤ u := hu_lo
          · simpa [Nat.cast_add] using hu_hi
        have hk4_half : ((k + 4 : ℕ) : ℝ) / (b : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hb_pos two_pos]
          have : (k + 4) * 2 ≤ 1 * b := by omega
          exact_mod_cast this
        have hle_int : ∫ _t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u ≤
            ∫ t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r t := by
          have hlo : ((k + 3 : ℕ) : ℝ) / (b : ℝ) ≤ ((k + 4 : ℕ) : ℝ) / (b : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 3 ≤ k + 4)) hb_pos.le
          refine intervalIntegral.integral_mono_on hlo intervalIntegrable_const
            (hcont.intervalIntegrable _ _) fun t ht ↦ ?_
          have heven : logKernel r u = logKernel r |u| := by
            rcases le_total 0 u with hu0 | hu0
            · rw [abs_of_nonneg hu0]
            · rw [abs_of_nonpos hu0, logKernel_neg]
          rw [heven]
          exact logKernel_mono_on hr0.le hr1 (abs_nonneg u) (habs.trans ht.1) (ht.2.trans hk4_half)
        have hconst : ∫ _t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u = logKernel r u / (b : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : ((k + 4 : ℕ) : ℝ) / (b : ℝ) - ((k + 3 : ℕ) : ℝ) / (b : ℝ) =
              1 / (b : ℝ) := by push_cast; field_simp [hb_pos.ne']; ring
          rw [hsub]; ring
        rw [hconst] at hle_int
        have hmul := mul_le_mul_of_nonneg_left hle_int hb_pos.le
        have hcancel : (b : ℝ) * (logKernel r u / (b : ℝ)) = logKernel r u := by
          field_simp [hb_pos.ne']
        linarith
      · have hk3 : 3 ≤ k := by omega
        have habs : |1 - u| ≤ ((b - k + 2 : ℕ) : ℝ) / (b : ℝ) := by
          rw [abs_le]; constructor
          · have hsub1 : (1 : ℝ) - ((k : ℝ) + 3) / (b : ℝ) = ((b : ℝ) - (k : ℝ) - 3) / (b : ℝ) := by
              field_simp [hb_pos.ne']; ring
            have hcmp : -((b - k + 2 : ℕ) : ℝ) ≤ (b : ℝ) - (k : ℝ) - 3 := by
              have hcast : ((b - k + 2 : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) + 2 := by
                have hbk : k ≤ b := hk_lt.le
                rw [Nat.cast_add, Nat.cast_sub hbk]; norm_num
              have hkb1 : (1 : ℝ) ≤ (b : ℝ) - (k : ℝ) := by
                have : k + 1 ≤ b := hk_lt
                have : (k : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
                linarith
              linarith
            calc -(((b - k + 2 : ℕ) : ℝ) / (b : ℝ))
                = (-((b - k + 2 : ℕ) : ℝ)) / (b : ℝ) := by ring
              _ ≤ ((b : ℝ) - (k : ℝ) - 3) / (b : ℝ) := div_le_div_of_nonneg_right hcmp hb_pos.le
              _ = 1 - ((k : ℝ) + 3) / (b : ℝ) := hsub1.symm
              _ ≤ 1 - u := by linarith
          · have hcast : ((b - k + 2 : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) + 2 := by
              rw [Nat.cast_add, Nat.cast_sub hk_lt.le]; norm_num
            have hsub2 : 1 - ((k : ℝ) - 2) / (b : ℝ) = ((b : ℝ) - (k : ℝ) + 2) / (b : ℝ) := by
              field_simp [hb_pos.ne']; ring
            rw [hcast, ← hsub2]; linarith
        have hle_int : ∫ _t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u ≤
            ∫ t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r t := by
          have hlo : ((k - 3 : ℕ) : ℝ) / (b : ℝ) ≤ ((k - 2 : ℕ) : ℝ) / (b : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k - 3 ≤ k - 2)) hb_pos.le
          refine intervalIntegral.integral_mono_on hlo intervalIntegrable_const
            (hcont.intervalIntegrable _ _) fun t ht ↦ ?_
          have hsym : logKernel r u = logKernel r |1 - u| := by
            rw [← logKernel_one_sub]
            rcases le_total 0 (1 - u) with hu0 | hu0
            · rw [abs_of_nonneg hu0]
            · rw [abs_of_nonpos hu0, logKernel_neg]
          rw [hsym, ← logKernel_one_sub r t]
          have h1t_lo : ((b - k + 2 : ℕ) : ℝ) / (b : ℝ) ≤ 1 - t := by
            have hcast : ((b - k + 2 : ℕ) : ℝ) / (b : ℝ) = 1 - ((k - 2 : ℕ) : ℝ) / (b : ℝ) := by
              have h1 : ((b - k + 2 : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) + 2 := by
                rw [Nat.cast_add, Nat.cast_sub hk_lt.le]; norm_num
              have h2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
              rw [h1, h2]; field_simp [hb_pos.ne']; ring
            rw [hcast]; linarith [ht.2]
          have h1t_hi : 1 - t ≤ 1 / 2 := by
            have hcast : 1 - ((k - 3 : ℕ) : ℝ) / (b : ℝ) ≤ 1 / 2 := by
              have h3 : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
                rw [Nat.cast_sub hk3]; norm_num
              rw [h3, sub_le_iff_le_add]
              have : (b : ℝ) ≤ 2 * ((k : ℝ) - 3) := by
                have : b ≤ 2 * (k - 3) := by omega
                have h' : (b : ℝ) ≤ 2 * ((k - 3 : ℕ) : ℝ) := by exact_mod_cast this
                linarith
              rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring]
              have : (1 / 2 : ℝ) ≤ ((k : ℝ) - 3) / (b : ℝ) := by
                rw [div_le_div_iff₀ two_pos hb_pos]; linarith
              linarith
            linarith [ht.1]
          exact logKernel_mono_on hr0.le hr1 (abs_nonneg _) (habs.trans h1t_lo) h1t_hi
        have hconst : ∫ _t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u = logKernel r u / (b : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : ((k - 2 : ℕ) : ℝ) / (b : ℝ) - ((k - 3 : ℕ) : ℝ) / (b : ℝ) =
              1 / (b : ℝ) := by
            have h2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
            have h3' : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
              rw [Nat.cast_sub hk3]; norm_num
            rw [h2', h3']; field_simp [hb_pos.ne']; ring
          rw [hsub]; ring
        rw [hconst] at hle_int
        have hmul := mul_le_mul_of_nonneg_left hle_int hb_pos.le
        have hcancel : (b : ℝ) * (logKernel r u / (b : ℝ)) = logKernel r u := by
          field_simp [hb_pos.ne']
        linarith
      · exact logKernel_le_one hr0.le hr1 u
    have hsum_le : ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) ≤
        ∑ k ∈ Finset.range b, gUp k := by
      calc ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)
          ≤ ∑ j ∈ Finset.range b, gUp (((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat) :=
            Finset.sum_le_sum hpt
        _ = ∑ k ∈ Finset.range b, gUp k := sum_bij_coprime_mod (by omega) hcop m₀ gUp
    have hsplit_sum : ∑ k ∈ Finset.range b, gUp k =
        (∑ k ∈ Finset.Ico 0 (h - 3), gUp k) +
        (∑ k ∈ Finset.Ico (h - 3) (h + 4), gUp k) +
        (∑ k ∈ Finset.Ico (h + 4) b, gUp k) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive gUp (by omega : 0 ≤ h + 4) (by omega : h + 4 ≤ b),
        ← Finset.sum_Ico_consecutive gUp (by omega : 0 ≤ h - 3) (by omega : h - 3 ≤ h + 4)]
    have hS1 : ∑ k ∈ Finset.Ico 0 (h - 3), gUp k =
        (b : ℝ) * ∫ t in ((3 : ℝ) / (b : ℝ))..((h : ℝ) / (b : ℝ)), logKernel r t := by
      have hcongr : ∑ k ∈ Finset.Ico 0 (h - 3), gUp k =
          (b : ℝ) * ∑ k ∈ Finset.Ico 3 h,
            ∫ t in ((k : ℝ) / (b : ℝ))..(((k + 1 : ℕ) : ℝ) / (b : ℝ)), logKernel r t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k + 3)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ _ heq ↦ by omega)
          (fun m hm ↦ ⟨m - 3, by rw [Finset.mem_Ico] at hm ⊢; omega, by
            rw [Finset.mem_Ico] at hm; omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            dsimp only [gUp]
            simp only [show k ≤ h - 4 by omega, ↓reduceIte])
      rw [hcongr, sum_intervalIntegral_grid hcont 3 h (by omega)]
      norm_num
    have hS2 : ∑ k ∈ Finset.Ico (h - 3) (h + 4), gUp k = 7 := by
      have hcongr : ∑ k ∈ Finset.Ico (h - 3) (h + 4), gUp k =
          ∑ _k ∈ Finset.Ico (h - 3) (h + 4), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        dsimp only [gUp]
        simp only [show ¬(k ≤ h - 4) by omega, show ¬(h + 4 ≤ k) by omega, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, show h + 4 - (h - 3) = 7 by omega]
      norm_num
    have hS3 : ∑ k ∈ Finset.Ico (h + 4) b, gUp k =
        (b : ℝ) * ∫ t in (((h + 1 : ℕ) : ℝ) / (b : ℝ))..(((b - 3 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t := by
      have hcongr : ∑ k ∈ Finset.Ico (h + 4) b, gUp k =
          (b : ℝ) * ∑ k ∈ Finset.Ico (h + 1) (b - 3),
            ∫ t in ((k : ℝ) / (b : ℝ))..(((k + 1 : ℕ) : ℝ) / (b : ℝ)), logKernel r t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 3)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun m hm ↦ ⟨m + 3, by rw [Finset.mem_Ico] at hm ⊢; omega, by
            rw [Finset.mem_Ico] at hm; omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            dsimp only [gUp]
            simp only [show ¬(k ≤ h - 4) by omega, show h + 4 ≤ k by omega, ↓reduceIte]
            have hk_eq : k - 3 + 1 = k - 2 := by omega
            rw [hk_eq])
      rw [hcongr, sum_intervalIntegral_grid hcont (h + 1) (b - 3) (by omega)]
    have hint0 := integral_logKernel_eq_zero hr0 hr1
    set c1 : ℝ := (3 : ℝ) / (b : ℝ)
    set c2 : ℝ := (h : ℝ) / (b : ℝ)
    set c3 : ℝ := ((h + 1 : ℕ) : ℝ) / (b : ℝ)
    set c4 : ℝ := ((b - 3 : ℕ) : ℝ) / (b : ℝ)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c1) (hcont.intervalIntegrable c1 c2)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c2) (hcont.intervalIntegrable c2 c3)
    have hadd3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c3) (hcont.intervalIntegrable c3 c4)
    have hadd4 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c4) (hcont.intervalIntegrable c4 1)
    have hcov_eq : (∫ t in c1..c2, logKernel r t) + (∫ t in c3..c4, logKernel r t) =
        -(∫ t in (0 : ℝ)..c1, logKernel r t) - (∫ t in c2..c3, logKernel r t) -
          (∫ t in c4..1, logKernel r t) := by linarith
    have hm1 : -(∫ t in (0 : ℝ)..c1, logKernel r t) ≤
        c1 * (1 + Real.log (b : ℝ)) := by
      have hc1_half : c1 ≤ 1 / 2 := by
        dsimp [c1]; rw [div_le_div_iff₀ hb_pos two_pos]
        have : (6 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 6 ≤ b)
        linarith
      have h1 := neg_integral_logKernel_le hr0.le hr1 (by dsimp [c1]; positivity) hc1_half
      have hlog : -Real.log (2 * c1) ≤ Real.log (b : ℝ) := by
        dsimp [c1]
        have h2c : 2 * ((3 : ℝ) / (b : ℝ)) = 6 / (b : ℝ) := by ring
        rw [h2c, Real.log_div (by norm_num) hb_pos.ne']
        have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
        linarith
      have hc1_nn : 0 ≤ c1 := div_nonneg (by norm_num) hb_pos.le
      have hmul := mul_le_mul_of_nonneg_left
        (by linarith : 1 - Real.log (2 * c1) ≤ 1 + Real.log (b : ℝ)) hc1_nn
      linarith
    have hm3 : -(∫ t in c4..1, logKernel r t) = -(∫ t in (0 : ℝ)..c1, logKernel r t) := by
      congr 1
      have hc4 : 1 - c1 = c4 := by
        dsimp [c1, c4]; rw [Nat.cast_sub (by omega : 3 ≤ b)]; norm_num
        field_simp [hb_pos.ne']
      have h := intervalIntegral.integral_comp_sub_left (logKernel r) (1 : ℝ)
        (a := (0 : ℝ)) (b := c1)
      rw [sub_zero, hc4] at h
      rw [← h]
      exact intervalIntegral.integral_congr fun t _ ↦ logKernel_one_sub r t
    have hm2 : -(∫ t in c2..c3, logKernel r t) ≤ 1 / (b : ℝ) := by
      rw [← intervalIntegral.integral_neg]
      have hle_c23 : c2 ≤ c3 := by
        dsimp [c2, c3]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : h ≤ h + 1)) hb_pos.le
      calc ∫ t in c2..c3, -logKernel r t
          ≤ ∫ _t in c2..c3, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hle_c23
              (hcont.neg.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
            have ht_ge : 1 / 4 ≤ t := by
              have h4h : (b : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast (by omega : b ≤ 4 * h)
              have hc2_ge : 1 / 4 ≤ c2 := by
                dsimp [c2]; rw [div_le_div_iff₀ (by norm_num) hb_pos]; linarith
              linarith [ht.1]
            have ht_le : t ≤ 3 / 4 := by
              have h4 : 4 * ((h + 1 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by
                exact_mod_cast (by omega : 4 * (h + 1) ≤ 3 * b)
              have hc3_le : c3 ≤ 3 / 4 := by
                dsimp [c3]; rw [div_le_div_iff₀ hb_pos (by norm_num)]; linarith
              linarith [ht.2]
            have htd : 1 / 4 ≤ torusDist t := by
              have hf : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
              unfold torusDist; rw [hf]; exact le_min ht_ge (by linarith)
            have hnorm : 1 / 2 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - (r : ℂ)‖ := by
              linarith [two_mul_torusDist_le_norm_exp_sub hr0.le t]
            have hlog_ge : -1 ≤ logKernel r t := by
              rw [logKernel_def]
              have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
                rw [one_div, Real.log_inv]
              have hlog2 : Real.log 2 ≤ 1 := by
                rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.exp_one_gt_d9]
              linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hnorm]
            linarith
        _ = 1 / (b : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
            dsimp [c2, c3]; push_cast; field_simp [hb_pos.ne']; ring
    have hlog_mono : Real.log (b : ℝ) ≤ Real.log ((b : ℝ) + 1) :=
      Real.log_le_log hb_pos (by linarith)
    have hbc1 : (b : ℝ) * c1 = 3 := by dsimp [c1]; field_simp [hb_pos.ne']
    have htotal : ∑ k ∈ Finset.range b, gUp k ≤ 60 * Real.log ((b : ℝ) + 1) := by
      have htot_eq : ∑ k ∈ Finset.range b, gUp k =
          7 + (b : ℝ) * ((∫ t in c1..c2, logKernel r t) + (∫ t in c3..c4, logKernel r t)) := by
        rw [hsplit_sum, hS1, hS2, hS3]; ring
      have h1 : (b : ℝ) * (-(∫ t in (0 : ℝ)..c1, logKernel r t)) ≤
          3 * (1 + Real.log (b : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm1 hb_pos.le
        nlinarith [hbc1]
      have h3 : (b : ℝ) * (-(∫ t in c4..1, logKernel r t)) ≤
          3 * (1 + Real.log (b : ℝ)) := by
        rw [hm3]; exact h1
      have h2 : (b : ℝ) * (-(∫ t in c2..c3, logKernel r t)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hm2 hb_pos.le
        have hb1 : (b : ℝ) * (1 / (b : ℝ)) = 1 := by field_simp [hb_pos.ne']
        linarith
      rw [htot_eq, hcov_eq]; nlinarith
    calc (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)
        ≤ (1 / (b : ℝ)) * ∑ k ∈ Finset.range b, gUp k :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (b : ℝ)) * (60 * Real.log ((b : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left htotal (by positivity)
      _ = 60 * Real.log ((b : ℝ) + 1) / (b : ℝ) := by ring

private lemma neg_birkhoffAvg_logKernel_le {r β : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a₀ : ℤ} {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2)) (x : ℝ) :
    ((b : ℝ) / 48) *
      (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))) ≤
      1 + (1 / 2 : ℝ) *
        ((Finset.range b).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
          fun j ↦ max (0 : ℝ) (-logKernel r (x + (j : ℝ) * β))) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set M_x : ℝ := (Finset.range b).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    fun j ↦ max (0 : ℝ) (-logKernel r (x + (j : ℝ) * β))
  have hM_nn : 0 ≤ M_x := by
    dsimp only [M_x]
    exact le_trans (le_max_left _ _) (Finset.le_sup' (f := fun j : ℕ ↦ max (0 : ℝ)
      (-logKernel r (x + (j : ℝ) * β))) (Finset.mem_range.mpr (by omega : 0 < b)))
  have hM_ge : ∀ j ∈ Finset.range b, -M_x ≤ logKernel r (x + (j : ℝ) * β) := by
    intro j hj
    have h1 : -logKernel r (x + (j : ℝ) * β) ≤ M_x :=
      (le_max_right _ _).trans (Finset.le_sup' (f := fun j : ℕ ↦ max (0 : ℝ)
        (-logKernel r (x + (j : ℝ) * β))) hj)
    linarith
  by_cases hb24 : b < 24
  · have hsum_ge : -((b : ℝ) * M_x) ≤ ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) := by
      calc -((b : ℝ) * M_x) = ∑ _j ∈ Finset.range b, (-M_x) := by simp
        _ ≤ ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) := Finset.sum_le_sum hM_ge
    have hneg_le :
        -((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)) ≤ M_x := by
      have h1 : -M_x ≤ (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) := by
        rw [one_div, le_inv_mul_iff₀ hb_pos]; linarith
      linarith
    have hb_half : (b : ℝ) / 48 ≤ 1 / 2 := by
      have : (b : ℝ) ≤ 24 := by exact_mod_cast hb24.le
      linarith
    calc ((b : ℝ) / 48) * (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)))
        ≤ ((b : ℝ) / 48) * M_x := mul_le_mul_of_nonneg_left hneg_le (by positivity)
      _ ≤ (1 / 2 : ℝ) * M_x := mul_le_mul_of_nonneg_right hb_half hM_nn
      _ ≤ 1 + (1 / 2 : ℝ) * M_x := by linarith
  · push Not at hb24
    set h : ℕ := b / 2
    set m₀ : ℤ := ⌊(b : ℝ) * x⌋
    have hcont : Continuous (logKernel r) := continuous_logKernel hr0.le hr1
    let gLo : ℕ → ℝ := fun k ↦
      if 4 ≤ k ∧ k ≤ h - 4 then
        (b : ℝ) * ∫ t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t
      else if h + 4 ≤ k ∧ k ≤ b - 5 then
        (b : ℝ) * ∫ t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t
      else if h - 3 ≤ k ∧ k ≤ h + 3 then -1
      else -M_x
    have hpt : ∀ j ∈ Finset.range b,
        gLo (((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat) ≤ logKernel r (x + (j : ℝ) * β) := by
      intro j hj
      rw [Finset.mem_range] at hj
      obtain ⟨u, heq, hu_lo, hu_hi⟩ := logKernel_shift_eq_grid (by omega) happrox x hj
      set k : ℕ := ((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat
      have hk_lt : k < b := by
        have hzb : (0 : ℤ) < (b : ℤ) := by exact_mod_cast (by omega : 0 < b)
        have h1 := Int.emod_nonneg (m₀ + (j : ℤ) * a₀) hzb.ne'
        have h2 := Int.emod_lt_of_pos (m₀ + (j : ℤ) * a₀) hzb
        omega
      dsimp only [gLo]
      split_ifs with h1 h2 h3
      · rw [heq]
        have hu_half : u ≤ 1 / 2 := by
          have hk3 : ((k : ℝ) + 3) / (b : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hb_pos two_pos]
            have : 2 * (k + 3) ≤ b := by omega
            have h' : (2 : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
            push_cast at h'; linarith
          exact hu_hi.trans hk3
        have hlo : ((k - 3 : ℕ) : ℝ) / (b : ℝ) ≤ ((k - 2 : ℕ) : ℝ) / (b : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k - 3 ≤ k - 2)) hb_pos.le
        have hint_le : ∫ t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r t ≤
            ∫ _t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u := by
          refine intervalIntegral.integral_mono_on hlo (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
          have htu : t ≤ u := by
            have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
            have h2' : ((k - 2 : ℕ) : ℝ) / (b : ℝ) = ((k : ℝ) - 2) / (b : ℝ) := by rw [hk2]
            linarith [ht.2, hu_lo]
          exact logKernel_mono_on hr0.le hr1 ht0 htu hu_half
        have hconst : ∫ _t in (((k - 3 : ℕ) : ℝ) / (b : ℝ))..(((k - 2 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u = logKernel r u / (b : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : ((k - 2 : ℕ) : ℝ) / (b : ℝ) - ((k - 3 : ℕ) : ℝ) / (b : ℝ) =
              1 / (b : ℝ) := by
            have h2' : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
            have h3' : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega : 3 ≤ k)]; norm_num
            rw [h2', h3']; field_simp [hb_pos.ne']; ring
          rw [hsub]; ring
        rw [hconst] at hint_le
        have hmul := mul_le_mul_of_nonneg_left hint_le hb_pos.le
        have hcancel : (b : ℝ) * (logKernel r u / (b : ℝ)) = logKernel r u := by
          field_simp [hb_pos.ne']
        linarith
      · rw [heq]
        have h1u_half : 1 - u ≤ 1 / 2 := by
          have hk2 : 1 / 2 ≤ ((k : ℝ) - 2) / (b : ℝ) := by
            rw [div_le_div_iff₀ two_pos hb_pos]
            have : b ≤ 2 * (k - 2) := by omega
            have h' : (b : ℝ) ≤ 2 * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_sub (by omega : 2 ≤ k)] at h'; norm_num at h'; linarith
          linarith
        have hlo : ((k + 3 : ℕ) : ℝ) / (b : ℝ) ≤ ((k + 4 : ℕ) : ℝ) / (b : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 3 ≤ k + 4)) hb_pos.le
        have hint_le : ∫ t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r t ≤
            ∫ _t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u := by
          refine intervalIntegral.integral_mono_on hlo (hcont.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          rw [← logKernel_one_sub r t, ← logKernel_one_sub r u]
          have h1t0 : 0 ≤ 1 - t := by
            have hk4 : ((k + 4 : ℕ) : ℝ) / (b : ℝ) ≤ 1 := by
              rw [div_le_one hb_pos]; exact_mod_cast (by omega : k + 4 ≤ b)
            linarith [ht.2]
          have h1tu : 1 - t ≤ 1 - u := by
            have hk3 : ((k + 3 : ℕ) : ℝ) / (b : ℝ) = ((k : ℝ) + 3) / (b : ℝ) := by push_cast; rfl
            linarith [ht.1, hu_hi]
          exact logKernel_mono_on hr0.le hr1 h1t0 h1tu h1u_half
        have hconst : ∫ _t in (((k + 3 : ℕ) : ℝ) / (b : ℝ))..(((k + 4 : ℕ) : ℝ) / (b : ℝ)),
              logKernel r u = logKernel r u / (b : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hsub : ((k + 4 : ℕ) : ℝ) / (b : ℝ) - ((k + 3 : ℕ) : ℝ) / (b : ℝ) =
              1 / (b : ℝ) := by push_cast; field_simp [hb_pos.ne']; ring
          rw [hsub]; ring
        rw [hconst] at hint_le
        have hmul := mul_le_mul_of_nonneg_left hint_le hb_pos.le
        have hcancel : (b : ℝ) * (logKernel r u / (b : ℝ)) = logKernel r u := by
          field_simp [hb_pos.ne']
        linarith
      · rw [heq]
        have hu_ge : 1 / 4 ≤ u := by
          have : b ≤ 4 * (k - 2) := by omega
          have h' : (b : ℝ) ≤ 4 * ((k - 2 : ℕ) : ℝ) := by exact_mod_cast this
          rw [Nat.cast_sub (by omega : 2 ≤ k)] at h'; norm_num at h'
          have : 1 / 4 ≤ ((k : ℝ) - 2) / (b : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hb_pos]; linarith
          linarith
        have hu_le : u ≤ 3 / 4 := by
          have : 4 * (k + 3) ≤ 3 * b := by omega
          have h' : 4 * ((k + 3 : ℕ) : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast this
          push_cast at h'
          have : ((k : ℝ) + 3) / (b : ℝ) ≤ 3 / 4 := by
            rw [div_le_div_iff₀ hb_pos (by norm_num)]; linarith
          linarith
        have htd : 1 / 4 ≤ torusDist u := by
          have hf : Int.fract u = u := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          unfold torusDist; rw [hf]; exact le_min hu_ge (by linarith)
        have hnorm : 1 / 2 ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
          linarith [two_mul_torusDist_le_norm_exp_sub hr0.le u]
        rw [logKernel_def]
        have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have hlog2 : Real.log 2 ≤ 1 := by
          rw [Real.log_le_iff_le_exp two_pos]; linarith [Real.exp_one_gt_d9]
        linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hnorm]
      · exact hM_ge j (Finset.mem_range.mpr hj)
    have hsum_ge : ∑ k ∈ Finset.range b, gLo k ≤
        ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) := by
      calc ∑ k ∈ Finset.range b, gLo k
          = ∑ j ∈ Finset.range b, gLo (((m₀ + (j : ℤ) * a₀) % (b : ℤ)).toNat) :=
            (sum_bij_coprime_mod (by omega) hcop m₀ gLo).symm
        _ ≤ ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β) := Finset.sum_le_sum hpt
    have hsplit_sum : ∑ k ∈ Finset.range b, gLo k =
        (∑ k ∈ Finset.Ico 0 4, gLo k) +
        (∑ k ∈ Finset.Ico 4 (h - 3), gLo k) +
        (∑ k ∈ Finset.Ico (h - 3) (h + 4), gLo k) +
        (∑ k ∈ Finset.Ico (h + 4) (b - 4), gLo k) +
        (∑ k ∈ Finset.Ico (b - 4) b, gLo k) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive gLo (by omega : 0 ≤ b - 4) (by omega : b - 4 ≤ b),
        ← Finset.sum_Ico_consecutive gLo (by omega : 0 ≤ h + 4) (by omega : h + 4 ≤ b - 4),
        ← Finset.sum_Ico_consecutive gLo (by omega : 0 ≤ h - 3) (by omega : h - 3 ≤ h + 4),
        ← Finset.sum_Ico_consecutive gLo (by omega : 0 ≤ 4) (by omega : 4 ≤ h - 3)]
    have hB1 : ∑ k ∈ Finset.Ico 0 4, gLo k = -4 * M_x := by
      have hcongr : ∑ k ∈ Finset.Ico 0 4, gLo k = ∑ _k ∈ Finset.Ico 0 4, (-M_x) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; dsimp only [gLo]
        simp only [show ¬(4 ≤ k ∧ k ≤ h - 4) by omega, show ¬(h + 4 ≤ k ∧ k ≤ b - 5) by omega,
          show ¬(h - 3 ≤ k ∧ k ≤ h + 3) by omega, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Nat.card_Ico]; norm_num
    have hB2 : ∑ k ∈ Finset.Ico (b - 4) b, gLo k = -4 * M_x := by
      have hcongr : ∑ k ∈ Finset.Ico (b - 4) b, gLo k = ∑ _k ∈ Finset.Ico (b - 4) b, (-M_x) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; dsimp only [gLo]
        simp only [show ¬(4 ≤ k ∧ k ≤ h - 4) by omega, show ¬(h + 4 ≤ k ∧ k ≤ b - 5) by omega,
          show ¬(h - 3 ≤ k ∧ k ≤ h + 3) by omega, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, show b - (b - 4) = 4 by omega]
      norm_num
    have hMid : ∑ k ∈ Finset.Ico (h - 3) (h + 4), gLo k = -7 := by
      have hcongr : ∑ k ∈ Finset.Ico (h - 3) (h + 4), gLo k =
          ∑ _k ∈ Finset.Ico (h - 3) (h + 4), (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk; dsimp only [gLo]
        simp only [show ¬(4 ≤ k ∧ k ≤ h - 4) by omega, show ¬(h + 4 ≤ k ∧ k ≤ b - 5) by omega,
          show h - 3 ≤ k ∧ k ≤ h + 3 by omega, and_self, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, show h + 4 - (h - 3) = 7 by omega]
      norm_num
    have hL : ∑ k ∈ Finset.Ico 4 (h - 3), gLo k =
        (b : ℝ) * ∫ t in ((1 : ℝ) / (b : ℝ))..(((h - 6 : ℕ) : ℝ) / (b : ℝ)), logKernel r t := by
      have hcongr : ∑ k ∈ Finset.Ico 4 (h - 3), gLo k =
          (b : ℝ) * ∑ k ∈ Finset.Ico 1 (h - 6),
            ∫ t in ((k : ℝ) / (b : ℝ))..(((k + 1 : ℕ) : ℝ) / (b : ℝ)), logKernel r t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k - 3)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun m hm ↦ ⟨m + 3, by rw [Finset.mem_Ico] at hm ⊢; omega, by
            rw [Finset.mem_Ico] at hm; omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; dsimp only [gLo]
            simp only [show 4 ≤ k ∧ k ≤ h - 4 by omega, and_self, ↓reduceIte]
            have hk_eq : k - 3 + 1 = k - 2 := by omega
            rw [hk_eq])
      rw [hcongr, sum_intervalIntegral_grid hcont 1 (h - 6) (by omega)]
      norm_num
    have hR : ∑ k ∈ Finset.Ico (h + 4) (b - 4), gLo k =
        (b : ℝ) * ∫ t in (((h + 7 : ℕ) : ℝ) / (b : ℝ))..(((b - 1 : ℕ) : ℝ) / (b : ℝ)),
          logKernel r t := by
      have hcongr : ∑ k ∈ Finset.Ico (h + 4) (b - 4), gLo k =
          (b : ℝ) * ∑ k ∈ Finset.Ico (h + 7) (b - 1),
            ∫ t in ((k : ℝ) / (b : ℝ))..(((k + 1 : ℕ) : ℝ) / (b : ℝ)), logKernel r t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ k + 3)
          (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
          (fun _ _ _ _ heq ↦ by omega)
          (fun m hm ↦ ⟨m - 3, by rw [Finset.mem_Ico] at hm ⊢; omega, by
            rw [Finset.mem_Ico] at hm; omega⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Ico] at hk; dsimp only [gLo]
            simp only [show ¬(4 ≤ k ∧ k ≤ h - 4) by omega,
              show h + 4 ≤ k ∧ k ≤ b - 5 by omega, and_self, ↓reduceIte])
      rw [hcongr, sum_intervalIntegral_grid hcont (h + 7) (b - 1) (by omega)]
    set d1 : ℝ := (1 : ℝ) / (b : ℝ)
    set d2 : ℝ := ((h - 6 : ℕ) : ℝ) / (b : ℝ)
    set d3 : ℝ := ((h + 7 : ℕ) : ℝ) / (b : ℝ)
    set d4 : ℝ := ((b - 1 : ℕ) : ℝ) / (b : ℝ)
    have hint0 := integral_logKernel_eq_zero hr0 hr1
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 d1) (hcont.intervalIntegrable d1 d2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 d2) (hcont.intervalIntegrable d2 d3)
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 d3) (hcont.intervalIntegrable d3 d4)
    have ha4 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 d4) (hcont.intervalIntegrable d4 1)
    have hmiss : ∀ u v : ℝ, u ≤ v → ∫ t in u..v, logKernel r t ≤ v - u := by
      intro u v huv
      calc ∫ t in u..v, logKernel r t
          ≤ ∫ _t in u..v, (1 : ℝ) := intervalIntegral.integral_mono_on huv
            (hcont.intervalIntegrable u v) intervalIntegrable_const fun t _ ↦
              logKernel_le_one hr0.le hr1 t
        _ = v - u := by simp
    have hm1 := hmiss 0 d1 (by dsimp [d1]; positivity)
    have hm2 := hmiss d2 d3 (by
      dsimp [d2, d3]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : h - 6 ≤ h + 7)) hb_pos.le)
    have hm3 := hmiss d4 1 (by
      dsimp [d4]; rw [div_le_one hb_pos]; exact_mod_cast (by omega : b - 1 ≤ b))
    have hcov_ge : -15 / (b : ℝ) ≤
        (∫ t in d1..d2, logKernel r t) + (∫ t in d3..d4, logKernel r t) := by
      have hlen : (d1 - 0) + (d3 - d2) + (1 - d4) = 15 / (b : ℝ) := by
        dsimp [d1, d2, d3, d4]
        rw [Nat.cast_sub (by omega : 6 ≤ h), Nat.cast_sub (by omega : 1 ≤ b)]
        push_cast; field_simp [hb_pos.ne']; ring
      have hneg15 : (-15 : ℝ) / (b : ℝ) = -(15 / (b : ℝ)) := neg_div (b : ℝ) 15
      linarith
    have htot_ge : -22 - 8 * M_x ≤ ∑ k ∈ Finset.range b, gLo k := by
      rw [hsplit_sum, hB1, hB2, hMid, hL, hR]
      have hmul := mul_le_mul_of_nonneg_left hcov_ge hb_pos.le
      have h15 : (b : ℝ) * (-15 / (b : ℝ)) = -15 := by field_simp [hb_pos.ne']
      linarith
    have hcancel : ((b : ℝ) / 48) *
        (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))) =
        (-(∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))) / 48 := by
      set S : ℝ := ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)
      field_simp [hb_pos.ne']
    rw [hcancel]
    linarith

lemma integral_exp_birkhoffAvg_logKernel_le {r β : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {a₀ : ℤ} {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a₀.natAbs b)
    (happrox : |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2)) :
    ∫ x in (0 : ℝ)..1,
      Real.exp (((b : ℝ) / 48) *
        (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)))) ≤
      9 * (b : ℝ) := by
  let invSqrt : ℝ → ℝ := fun u ↦
    (Real.sqrt ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖)⁻¹
  have hinv_cont : Continuous invSqrt :=
    Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_norm.comp
      ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))).sub continuous_const)))
      fun u ↦ (Real.sqrt_pos.mpr (norm_exp_two_pi_sub_pos hr0.le hr1 u)).ne'
  have hinv_per : Function.Periodic invSqrt 1 := by
    intro u; dsimp [invSqrt]
    have hsq : ‖Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) - (r : ℂ)‖ ^ 2 =
        ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ ^ 2 := by
      rw [norm_exp_two_pi_sub_sq, norm_exp_two_pi_sub_sq, mul_add, mul_one,
        Real.sin_add_pi, neg_sq]
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) - (r : ℂ)‖ =
        ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ)‖ := by
      nlinarith [norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * ((u + 1 : ℝ) : ℂ)) - (r : ℂ)),
        norm_nonneg (Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) - (r : ℂ))]
    rw [hnorm]
  have hb0 : 0 < b := by omega
  have hpt : ∀ x : ℝ,
      Real.exp (((b : ℝ) / 48) *
        (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β)))) ≤
      Real.exp 1 * (1 + ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β)) := by
    intro x
    have hle := neg_birkhoffAvg_logKernel_le hr0 hr1 hb hcop happrox x
    set M_x := (Finset.range b).sup' ⟨0, Finset.mem_range.mpr hb0⟩
      fun j ↦ max (0 : ℝ) (-logKernel r (x + (j : ℝ) * β))
    have hexp_M : Real.exp ((1 / 2 : ℝ) * M_x) ≤
        1 + ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β) := by
      obtain ⟨j₀, hj₀, hM_eq⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.mem_range.mpr hb0⟩
        (fun j ↦ max (0 : ℝ) (-logKernel r (x + (j : ℝ) * β)))
      have hsum_nn : ∀ j ∈ Finset.range b, 0 ≤ invSqrt (x + (j : ℝ) * β) := fun j _ ↦
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      rw [show M_x = max (0 : ℝ) (-logKernel r (x + (j₀ : ℝ) * β)) from hM_eq]
      by_cases h0 : -logKernel r (x + (j₀ : ℝ) * β) ≤ 0
      · rw [max_eq_left h0, mul_zero, Real.exp_zero]
        linarith [Finset.sum_nonneg hsum_nn]
      · rw [max_eq_right (le_of_not_ge h0)]
        have hpos := norm_exp_two_pi_sub_pos hr0.le hr1 (x + (j₀ : ℝ) * β)
        have hsqrt : Real.exp ((1 / 2 : ℝ) * (-logKernel r (x + (j₀ : ℝ) * β))) =
            invSqrt (x + (j₀ : ℝ) * β) := by
          rw [logKernel_def]; dsimp only [invSqrt]
          rw [mul_neg, Real.exp_neg]
          congr 1
          set normV : ℝ :=
            ‖Complex.exp (2 * Real.pi * Complex.I * ((x + (j₀ : ℝ) * β : ℝ) : ℂ)) - (r : ℂ)‖
          have hsq : Real.exp ((1 / 2 : ℝ) * Real.log normV) ^ 2 = normV := by
            rw [← Real.exp_nat_mul]
            have h2 : (2 : ℕ) * ((1 / 2 : ℝ) * Real.log normV) = Real.log normV := by
              push_cast; ring
            rw [h2, Real.exp_log hpos]
          rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
        rw [hsqrt]
        have hle_sum : invSqrt (x + (j₀ : ℝ) * β) ≤
            ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β) :=
          Finset.single_le_sum hsum_nn hj₀
        linarith
    calc Real.exp (((b : ℝ) / 48) *
            (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))))
        ≤ Real.exp (1 + (1 / 2 : ℝ) * M_x) := Real.exp_le_exp.mpr hle
      _ = Real.exp 1 * Real.exp ((1 / 2 : ℝ) * M_x) := Real.exp_add _ _
      _ ≤ Real.exp 1 * (1 + ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β)) :=
          mul_le_mul_of_nonneg_left hexp_M (Real.exp_pos 1).le
  have hcont_lhs : Continuous (fun x : ℝ ↦
      Real.exp (((b : ℝ) / 48) *
        (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))))) := by
    refine Real.continuous_exp.comp
      (continuous_const.mul (Continuous.neg (continuous_const.mul ?_)))
    exact continuous_sum_range fun j _ ↦
      (continuous_logKernel hr0.le hr1).comp (continuous_id.add continuous_const)
  have hcont_sum_inv : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β)) :=
    continuous_sum_range fun j _ ↦ hinv_cont.comp (continuous_id.add continuous_const)
  have hcont_rhs : Continuous (fun x : ℝ ↦
      Real.exp 1 * (1 + ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β))) :=
    continuous_const.mul (continuous_const.add hcont_sum_inv)
  calc ∫ x in (0 : ℝ)..1,
        Real.exp (((b : ℝ) / 48) *
          (-((1 / (b : ℝ)) * ∑ j ∈ Finset.range b, logKernel r (x + (j : ℝ) * β))))
      ≤ ∫ x in (0 : ℝ)..1,
          Real.exp 1 * (1 + ∑ j ∈ Finset.range b, invSqrt (x + (j : ℝ) * β)) :=
        intervalIntegral.integral_mono_on zero_le_one (hcont_lhs.intervalIntegrable 0 1)
          (hcont_rhs.intervalIntegrable 0 1) fun x _ ↦ hpt x
    _ = Real.exp 1 *
          (1 + ∑ j ∈ Finset.range b, ∫ x in (0 : ℝ)..1, invSqrt (x + (j : ℝ) * β)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          intervalIntegrable_const (hcont_sum_inv.intervalIntegrable 0 1),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
          intervalIntegral_sum_range (f := fun j x ↦ invSqrt (x + (j : ℝ) * β)) fun j _ ↦
            (hinv_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1]
    _ ≤ Real.exp 1 * (1 + ∑ _j ∈ Finset.range b, (2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)) (Real.exp_pos 1).le
        have hshift := intervalIntegral.integral_comp_add_right invSqrt ((j : ℝ) * β)
          (a := (0 : ℝ)) (b := 1)
        rw [zero_add, add_comm (1 : ℝ)] at hshift
        rw [hshift, hinv_per.intervalIntegral_add_eq ((j : ℝ) * β) 0, zero_add]
        exact integral_inv_sqrt_norm_exp_sub_le hr0.le hr1
    _ ≤ 9 * (b : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos 1]

end

end Dynamics
