module

public import PaperLib.Analysis.HarmonicAnalysis.CurvedHilbert.AnisotropicLittlewoodPaley
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# One-Dimensional Gaussian-Difference Square Function Bounds

Uniform $L^p$ ($1 < p < \infty$) square-function estimates for one-dimensional Gaussian-difference
operators $Q_{r,j} f = (g_{r^j} - g_{r^{j+1}}) * f$ ($r > 1$) on $\mathbb{R}$, proved under
standard Lean axioms via the Hilbert-valued Calderón–Zygmund theorem under Hörmander's condition.

## Main declarations

* `PaperLib.MeasureTheory.gaussianDiff1D`: one-dimensional Gaussian-difference kernel
  $\psi_{r,j}(u) = g_{r^j}(u) - g_{r^{j+1}}(u)$.
* `PaperLib.MeasureTheory.gaussianDiffConv1D`: one-dimensional convolution
  $Q_{r,j} f = \psi_{r,j} * f$.
* `PaperLib.MeasureTheory.exists_eLpNorm_gaussianDiffSquare1D_le`: uniform $L^p$ ($1 < p < \infty$)
  square-function bound for $(\sum_{j \in F} |Q_{r,j} f|^2)^{1/2}$ ($r > 1$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped Convolution ENNReal FourierTransform NNReal RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. One-Dimensional Gaussian-Difference Kernel and Convolution -/

section GaussianDiff1D

/-- One-dimensional Gaussian-difference kernel
$\psi_{r,j}(u) = g_{r^j}(u) - g_{r^{j+1}}(u)$ at base $r$ and scale index $j \in \mathbb{Z}$. -/
def gaussianDiff1D (r : ℝ) (j : ℤ) (u : ℝ) : ℝ :=
  gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u

theorem gaussianDiff1D_def (r : ℝ) (j : ℤ) (u : ℝ) :
    gaussianDiff1D r j u = gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u := by rfl

/-- One-dimensional convolution of a complex-valued function on `ℝ` against `gaussianDiff1D r j`. -/
def gaussianDiffConv1D (r : ℝ) (j : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, (gaussianDiff1D r j (x - y) : ℂ) * f y

theorem gaussianDiffConv1D_def (r : ℝ) (j : ℤ) (f : ℝ → ℂ) :
    gaussianDiffConv1D r j f = fun x ↦ ∫ y : ℝ, (gaussianDiff1D r j (x - y) : ℂ) * f y := by rfl

@[simp]
theorem gaussianDiffConv1D_apply (r : ℝ) (j : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    gaussianDiffConv1D r j f x = ∫ y : ℝ, (gaussianDiff1D r j (x - y) : ℂ) * f y := by rfl

private lemma continuous_gaussian1D' (t : ℝ) : Continuous (gaussian1D t) := by
  rw [show gaussian1D t = fun u ↦ if 0 < t then t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2) else 0
    from funext (gaussian1D_def t)]
  by_cases ht : 0 < t <;> simp only [ht, ↓reduceIte]
  · fun_prop
  · exact continuous_const

private lemma gaussian1D_neg (t u : ℝ) : gaussian1D t (-u) = gaussian1D t u := by
  rw [gaussian1D_def, gaussian1D_def]; split_ifs <;> simp [neg_div]

private lemma gaussian1D_le_inv {t : ℝ} (ht : 0 < t) (u : ℝ) : gaussian1D t u ≤ t⁻¹ := by
  rw [gaussian1D_of_pos ht]
  exact mul_le_of_le_one_right (inv_nonneg.mpr ht.le)
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (u / t)]))

private lemma continuous_gaussianDiff1D (r : ℝ) (j : ℤ) : Continuous (gaussianDiff1D r j) := by
  rw [show gaussianDiff1D r j = fun u ↦ gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u
    from funext (gaussianDiff1D_def r j)]
  exact (continuous_gaussian1D' _).sub (continuous_gaussian1D' _)

private lemma gaussianDiff1D_neg (r : ℝ) (j : ℤ) (u : ℝ) :
    gaussianDiff1D r j (-u) = gaussianDiff1D r j u := by
  rw [gaussianDiff1D_def, gaussianDiff1D_def, gaussian1D_neg, gaussian1D_neg]

private lemma integrable_gaussianDiff1D (r : ℝ) (j : ℤ) :
    Integrable (gaussianDiff1D r j) volume := by
  rw [show gaussianDiff1D r j = fun u ↦ gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u
    from funext (gaussianDiff1D_def r j)]
  exact (integrable_gaussian1D _).sub (integrable_gaussian1D _)

private lemma memLp_gaussian1D_of_one_le {t : ℝ} (ht : 0 < t) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (gaussian1D t) q volume := by
  by_cases hq_top : q = ∞
  · subst hq_top
    exact memLp_top_of_bound (continuous_gaussian1D' t).aestronglyMeasurable t⁻¹
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (gaussian1D_nonneg t u)]; exact gaussian1D_le_inv ht u)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hqr1 : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hq_top hq
    have hqr0 : 0 < q.toReal := zero_lt_one.trans_le hqr1
    change eLpNorm (gaussian1D t) q volume < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top
      (continuous_gaussian1D' t).aestronglyMeasurable]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hpt : ∀ u : ℝ, ‖gaussian1D t u‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (t⁻¹ ^ (q.toReal - 1)) * ‖gaussian1D t u‖ₑ := fun u ↦ by
      have hnn := gaussian1D_nonneg t u
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn hqr0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hu : gaussian1D t u = 0
      · simp [hu, Real.zero_rpow hqr0.ne']
      · have hpos : 0 < gaussian1D t u := lt_of_le_of_ne hnn (Ne.symm hu)
        calc gaussian1D t u ^ q.toReal = gaussian1D t u ^ (q.toReal - 1) * gaussian1D t u := by
              rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ t⁻¹ ^ (q.toReal - 1) * gaussian1D t u := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hnn (gaussian1D_le_inv ht u) (sub_nonneg.mpr hqr1)) hnn
    have h1 : ∫⁻ u : ℝ, ‖gaussian1D t u‖ₑ < ∞ := by
      simpa [hasFiniteIntegral_iff_eNorm] using (integrable_gaussian1D t).2
    exact ((lintegral_mono hpt).trans_lt (by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)).ne

private lemma memLp_gaussianDiff1D_of_one_le {r : ℝ} (hr : 0 < r) (j : ℤ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) : MemLp (gaussianDiff1D r j) q volume := by
  rw [show gaussianDiff1D r j = fun u ↦ gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u
    from funext (gaussianDiff1D_def r j)]
  exact (memLp_gaussian1D_of_one_le (zpow_pos hr j) hq).sub
    (memLp_gaussian1D_of_one_le (zpow_pos hr (j + 1)) hq)

private lemma fourier_gaussianDiff1D {r : ℝ} (hr : 0 < r) (j : ℤ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ =
      Complex.exp ((-Real.pi * (r ^ j * ξ) ^ 2 : ℝ) : ℂ) -
        Complex.exp ((-Real.pi * (r ^ (j + 1) * ξ) ^ 2 : ℝ) : ℂ) := by
  have hsub : 𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ =
      𝓕 (fun u : ℝ ↦ (gaussian1D (r ^ j) u : ℂ)) ξ -
        𝓕 (fun u : ℝ ↦ (gaussian1D (r ^ (j + 1)) u : ℂ)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hch : ∀ t : ℝ, Integrable
        (fun u : ℝ ↦ Real.fourierChar (-(inner ℝ u ξ)) • (gaussian1D t u : ℂ)) volume := fun t ↦
      (Complex.ofRealCLM.integrable_comp (integrable_gaussian1D t)).norm.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).smul
          (Complex.continuous_ofReal.comp (continuous_gaussian1D' t)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by simp)
    simpa [gaussianDiff1D_def, smul_sub] using integral_sub (hch (r ^ j)) (hch (r ^ (j + 1)))
  rw [hsub, fourier_gaussian1D (zpow_pos hr j), fourier_gaussian1D (zpow_pos hr (j + 1))]

end GaussianDiff1D

/-! ### 2. Derivative and Uniform Hörmander Estimates for 1D Gaussian Differences -/

section Hormander1D

private lemma hasDerivAt_gaussian1D {t : ℝ} (ht : 0 < t) (v : ℝ) :
    HasDerivAt (gaussian1D t)
      (-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)) v := by
  rw [show gaussian1D t = fun u ↦ t⁻¹ * Real.exp (-Real.pi * (u / t) ^ 2)
    from funext (gaussian1D_of_pos ht)]
  have h1 : HasDerivAt (fun u : ℝ ↦ u / t) t⁻¹ v := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id v).mul_const t⁻¹
  have h2 : HasDerivAt (fun u : ℝ ↦ (u / t) ^ 2) (2 * (v / t) * t⁻¹) v := by
    simpa [pow_one] using h1.fun_pow 2
  convert ((h2.const_mul (-Real.pi)).exp).const_mul t⁻¹ using 1; ring

private lemma abs_deriv_gaussian1D_le_inv_sq {t : ℝ} (ht : 0 < t) (v : ℝ) :
    |-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)| ≤
      2 * Real.pi * t⁻¹ ^ 2 := by
  set w : ℝ := |v| / t
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hexp : w * Real.exp (-Real.pi * w ^ 2) ≤ 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (Real.pi * w ^ 2)
    have h2 : w ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (w - 1)]
    nlinarith [sq_nonneg w]
  have hrew : |-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)| =
      2 * Real.pi * t⁻¹ ^ 2 * (w * Real.exp (-Real.pi * w ^ 2)) := by
    have habs : |v / t| = w := by rw [abs_div, abs_of_pos ht]
    have hsq : (v / t) ^ 2 = w ^ 2 := by rw [← sq_abs (v / t), habs]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg t⁻¹), habs,
      abs_of_pos (Real.exp_pos _), hsq]; ring
  rw [hrew]; exact mul_le_of_le_one_right (by positivity) hexp

private lemma abs_deriv_gaussian1D_le_mul_inv_cube {t : ℝ} (ht : 0 < t) {v : ℝ} (hv : v ≠ 0) :
    |-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)| ≤
      4 * Real.pi * t / |v| ^ 3 := by
  set w : ℝ := |v| / t
  have hw : 0 < w := div_pos (abs_pos.mpr hv) ht
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hexp : w ^ 4 * Real.exp (-Real.pi * w ^ 2) ≤ 2 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * w ^ 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hsum
    have h4 : w ^ 4 ≤ (Real.pi * w ^ 2) ^ 2 := by
      rw [mul_pow, show (w ^ 2) ^ 2 = w ^ 4 by ring]
      nlinarith [pow_nonneg hw.le 4, show 1 ≤ Real.pi ^ 2 by nlinarith]
    linarith [show 0 ≤ Real.pi * w ^ 2 by positivity]
  have hrew : |-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)| =
      2 * Real.pi * t / |v| ^ 3 * (w ^ 4 * Real.exp (-Real.pi * w ^ 2)) := by
    have habs : |v / t| = w := by rw [abs_div, abs_of_pos ht]
    have hsq : (v / t) ^ 2 = w ^ 2 := by rw [← sq_abs (v / t), habs]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg t⁻¹), habs,
      abs_of_pos (Real.exp_pos _), hsq]
    have hav : |v| ≠ 0 := abs_ne_zero.mpr hv
    dsimp only [w]; field_simp [ht.ne', hav]
  rw [hrew]
  calc 2 * Real.pi * t / |v| ^ 3 * (w ^ 4 * Real.exp (-Real.pi * w ^ 2))
      ≤ 2 * Real.pi * t / |v| ^ 3 * 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 * Real.pi * t / |v| ^ 3 := by ring

private lemma abs_gaussian1D_sub_le {t u h : ℝ} (ht : 0 < t) (hu : 2 * |h| < |u|) :
    |gaussian1D t (u - h) - gaussian1D t u| ≤
      32 * Real.pi * |h| * min (t⁻¹ ^ 2) (t / |u| ^ 3) := by
  have hu_pos : 0 < |u| := lt_of_le_of_lt (by positivity) hu
  set C : ℝ := 32 * Real.pi * min (t⁻¹ ^ 2) (t / |u| ^ 3)
  have hbound : ∀ v ∈ segment ℝ u (u - h),
      ‖-2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2)‖ ≤ C := by
    intro v hv; rw [Real.norm_eq_abs]; rw [segment_eq_image] at hv
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv; dsimp only
    rw [show (1 - s) • u + s • (u - h) = u - s * h by simp [smul_eq_mul]; ring]
    have hv_lb : |u| / 2 ≤ |u - s * h| := by
      have h1 := abs_sub_abs_le_abs_sub u (s * h)
      have h2 : |s * h| ≤ |h| := by
        rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_of_le_one_left (abs_nonneg h) hs1
      linarith
    have hv_ne : u - s * h ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hv_lb; linarith
    rw [show C = min (32 * Real.pi * t⁻¹ ^ 2) (32 * Real.pi * (t / |u| ^ 3)) from
      mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · exact (abs_deriv_gaussian1D_le_inv_sq ht _).trans
        (by nlinarith [Real.pi_pos, sq_nonneg t⁻¹])
    · exact (abs_deriv_gaussian1D_le_mul_inv_cube ht hv_ne).trans
        ((by gcongr : 4 * Real.pi * t / |u - s * h| ^ 3 ≤ 4 * Real.pi * t / (|u| / 2) ^ 3).trans_eq
          (by ring))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := gaussian1D t)
    (f' := fun v ↦ -2 * Real.pi * t⁻¹ ^ 2 * (v / t) * Real.exp (-Real.pi * (v / t) ^ 2))
    (fun v _ ↦ (hasDerivAt_gaussian1D ht v).hasDerivWithinAt) hbound (convex_segment u (u - h))
    (left_mem_segment ℝ u (u - h)) (right_mem_segment ℝ u (u - h))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show u - h - u = -h by ring, abs_neg] at hmvt
  simpa [C, mul_assoc, mul_left_comm, mul_comm] using hmvt

private lemma sum_zpow_gaussian1D_sub_le {r : ℝ} (hr : 1 < r) (F : Finset ℤ) {u h : ℝ}
    (hu : 2 * |h| < |u|) :
    ∑ j ∈ F, |gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ j) u| ≤
      64 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hu_pos : 0 < |u| := lt_of_le_of_lt (by positivity) hu
  let k₀ : ℤ := Int.floor (Real.log |u| / Real.log r)
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hk₀_le : r ^ k₀ ≤ |u| := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr0, ← Real.exp_log hu_pos]
    exact Real.exp_le_exp.mpr (by
      have := (le_div_iff₀ hlogr).mp (Int.floor_le (Real.log |u| / Real.log r)); linarith)
  have hk₀_lt : |u| < r ^ (k₀ + 1) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr0, ← Real.exp_log hu_pos]
    exact Real.exp_lt_exp.mpr (by
      have := (div_lt_iff₀ hlogr).mp (Int.lt_floor_add_one (Real.log |u| / Real.log r))
      push_cast; linarith)
  have hgeom : ∀ s : Finset ℕ, ∑ n ∈ s, (r⁻¹) ^ n ≤ r / (r - 1) := fun s ↦ by
    have hlt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    calc ∑ n ∈ s, (r⁻¹) ^ n ≤ ∑' n : ℕ, (r⁻¹) ^ n :=
          (summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le) hlt).sum_le_tsum s fun _ _ ↦ by
            positivity
      _ = (1 - r⁻¹)⁻¹ := tsum_geometric_of_lt_one (inv_nonneg.mpr hr0.le) hlt
      _ = r / (r - 1) := by field_simp [hr0.ne', (sub_pos.mpr hr).ne']
  classical
  let F₁ := F.filter (fun j ↦ j ≤ k₀); let F₂ := F.filter (fun j ↦ ¬ j ≤ k₀)
  have hsum1 : ∑ j ∈ F₁, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3) ≤ (r / (r - 1)) / |u| ^ 2 := by
    have hle : ∑ j ∈ F₁, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3) ≤
        (|u| / |u| ^ 3) * ∑ j ∈ F₁, (r⁻¹) ^ (k₀ - j).toNat := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j ≤ k₀ := (Finset.mem_filter.mp hj).2
      have hpow : r ^ j = r ^ k₀ * (r⁻¹) ^ (k₀ - j).toNat := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hr0.ne']; congr 1; omega
      exact (min_le_right _ _).trans
        (by rw [hpow, show r ^ k₀ * (r⁻¹) ^ (k₀ - j).toNat / |u| ^ 3 =
          (r ^ k₀ / |u| ^ 3) * (r⁻¹) ^ (k₀ - j).toNat by ring]; gcongr)
    have hinj : Set.InjOn (fun j : ℤ ↦ (k₀ - j).toNat) (F₁ : Set ℤ) := fun a ha b hb hab ↦ by
      dsimp only at hab; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      omega
    calc ∑ j ∈ F₁, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3)
        ≤ (|u| / |u| ^ 3) * ∑ n ∈ F₁.image (fun j ↦ (k₀ - j).toNat), (r⁻¹) ^ n := by
          rw [Finset.sum_image hinj]; exact hle
      _ ≤ (|u| / |u| ^ 3) * (r / (r - 1)) := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
      _ = (r / (r - 1)) / |u| ^ 2 := by field_simp [hu_pos.ne']
  have hsum2 : ∑ j ∈ F₂, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3) ≤ (r / (r - 1)) / |u| ^ 2 := by
    have hle : ∑ j ∈ F₂, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3) ≤
        (1 / |u| ^ 2) * ∑ j ∈ F₂, (r⁻¹) ^ (j - (k₀ + 1)).toNat := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : k₀ + 1 ≤ j := by have := (Finset.mem_filter.mp hj).2; omega
      have hpow : (r ^ j)⁻¹ = (r ^ (k₀ + 1))⁻¹ * (r⁻¹) ^ (j - (k₀ + 1)).toNat := by
        rw [inv_pow, ← zpow_neg, ← zpow_neg, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hr0.ne']
        congr 1; omega
      have hsq_le : ((r⁻¹) ^ (j - (k₀ + 1)).toNat) ^ 2 ≤ (r⁻¹) ^ (j - (k₀ + 1)).toNat := by
        have h1 : (r⁻¹) ^ (j - (k₀ + 1)).toNat ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr).le
        nlinarith [pow_nonneg (inv_nonneg.mpr hr0.le) (j - (k₀ + 1)).toNat]
      have hinv_le : (r ^ (k₀ + 1))⁻¹ ^ 2 ≤ 1 / |u| ^ 2 := by
        rw [one_div, inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hu_pos) (sq_le_sq' (by linarith) hk₀_lt.le)
      exact (min_le_left _ _).trans (by
        rw [hpow, mul_pow]; exact mul_le_mul hinv_le hsq_le (sq_nonneg _) (by positivity))
    have hinj : Set.InjOn (fun j : ℤ ↦ (j - (k₀ + 1)).toNat) (F₂ : Set ℤ) := fun a ha b hb hab ↦ by
      dsimp only at hab; have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      omega
    calc ∑ j ∈ F₂, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3)
        ≤ (1 / |u| ^ 2) * ∑ n ∈ F₂.image (fun j ↦ (j - (k₀ + 1)).toNat), (r⁻¹) ^ n := by
          rw [Finset.sum_image hinj]; exact hle
      _ ≤ (1 / |u| ^ 2) * (r / (r - 1)) := mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
      _ = (r / (r - 1)) / |u| ^ 2 := by ring
  calc ∑ j ∈ F, |gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ j) u|
      ≤ 32 * Real.pi * |h| * ∑ j ∈ F, min ((r ^ j)⁻¹ ^ 2) (r ^ j / |u| ^ 3) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ abs_gaussian1D_sub_le (zpow_pos hr0 j) hu
    _ ≤ 32 * Real.pi * |h| * (2 * (r / (r - 1)) / |u| ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_filter_add_sum_filter_not F (fun j ↦ j ≤ k₀)]
        linarith [show 2 * (r / (r - 1)) / |u| ^ 2 =
          r / (r - 1) / |u| ^ 2 + r / (r - 1) / |u| ^ 2 by ring]
    _ = 64 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) := by ring

private lemma sum_gaussianDiff1D_sub_le {r : ℝ} (hr : 1 < r) (F : Finset ℤ) {u h : ℝ}
    (hu : 2 * |h| < |u|) :
    ∑ j ∈ F, |gaussianDiff1D r j (u - h) - gaussianDiff1D r j u| ≤
      128 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) := by
  classical
  have h1 : ∀ j : ℤ, |gaussianDiff1D r j (u - h) - gaussianDiff1D r j u| ≤
      |gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ j) u| +
        |gaussian1D (r ^ (j + 1)) (u - h) - gaussian1D (r ^ (j + 1)) u| := fun j ↦ by
    rw [gaussianDiff1D_def, gaussianDiff1D_def,
      show (gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ (j + 1)) (u - h)) -
        (gaussian1D (r ^ j) u - gaussian1D (r ^ (j + 1)) u) =
        (gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ j) u) -
        (gaussian1D (r ^ (j + 1)) (u - h) - gaussian1D (r ^ (j + 1)) u) by ring]
    exact abs_sub _ _
  calc ∑ j ∈ F, |gaussianDiff1D r j (u - h) - gaussianDiff1D r j u|
      ≤ (∑ j ∈ F, |gaussian1D (r ^ j) (u - h) - gaussian1D (r ^ j) u|) +
          (∑ k ∈ F.image (· + 1), |gaussian1D (r ^ k) (u - h) - gaussian1D (r ^ k) u|) := by
        rw [Finset.sum_image fun a _ b _ hab ↦ by omega, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ h1 j
    _ ≤ 64 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) +
          64 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) :=
        add_le_add (sum_zpow_gaussian1D_sub_le hr F hu)
          (sum_zpow_gaussian1D_sub_le hr (F.image (· + 1)) hu)
    _ = 128 * Real.pi * (r / (r - 1)) * (|h| / |u| ^ 2) := by ring

private lemma integrableOn_and_setIntegral_abs_div_sq {h : ℝ} (hh : h ≠ 0) :
    IntegrableOn (fun u : ℝ ↦ |h| / |u| ^ 2) {u : ℝ | 2 * ‖h‖ < ‖u‖} volume ∧
      ∫ u in {u : ℝ | 2 * ‖h‖ < ‖u‖}, |h| / |u| ^ 2 = 1 := by
  set c : ℝ := 2 * |h|
  have hc : 0 < c := by positivity
  have hset : {u : ℝ | 2 * ‖h‖ < ‖u‖} = Iio (-c) ∪ Ioi c := by
    ext u; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_union, Set.mem_Iio,
      Set.mem_Ioi, c]; rw [lt_abs]
    exact ⟨fun h1 ↦ h1.elim Or.inr (fun h2 ↦ Or.inl (by linarith)),
      fun h1 ↦ h1.elim (fun h2 ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Iio (-c)) (Ioi c) :=
    Set.disjoint_left.mpr fun _ (hu1 : _ < -c) (hu2 : c < _) ↦ by linarith
  have hint_pos : IntegrableOn (fun u : ℝ ↦ |u| ^ (-2 : ℝ)) (Ioi c) volume :=
    (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc).congr_fun
      (fun u hu ↦ by rw [abs_of_pos (hc.trans hu)]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun u : ℝ ↦ |u| ^ (-2 : ℝ)) (Iio (-c)) volume := by
    have hcomp := (Measure.measurePreserving_neg
      (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (s := Ioi c) (f := fun u : ℝ ↦ u ^ (-2 : ℝ))
    rw [show (fun u : ℝ ↦ -u) ⁻¹' Ioi c = Iio (-c) by ext u; simp [lt_neg]] at hcomp
    exact (hcomp.mpr (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc)).congr_fun
      (fun u hu ↦ by rw [abs_of_neg (by simp only [Set.mem_Iio] at hu; linarith)]; rfl)
      measurableSet_Iio
  have hIoi : ∫ u in Ioi c, (|u| : ℝ) ^ (-2 : ℝ) = c⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos (hc.trans hu)],
      integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hc]; norm_num [Real.rpow_neg_one]
  have hIio : ∫ u in Iio (-c), (|u| : ℝ) ^ (-2 : ℝ) = c⁻¹ := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun u : ℝ ↦ (|u| : ℝ) ^ (-2 : ℝ)) (Ioi c)
    rw [show (fun u : ℝ ↦ -u) ⁻¹' Ioi c = Iio (-c) by ext u; simp [lt_neg]] at h1
    simpa [abs_neg] using h1.trans hIoi
  rw [show (fun u : ℝ ↦ |h| / |u| ^ 2) = fun u : ℝ ↦ |h| * (|u| : ℝ) ^ (-2 : ℝ) from
    funext fun u ↦ by
      rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg u),
        Real.rpow_natCast], hset]
  refine ⟨(hint_neg.union hint_pos).const_mul |h|, ?_⟩
  rw [integral_const_mul, setIntegral_union hdisj measurableSet_Ioi hint_neg hint_pos, hIio, hIoi]
  dsimp only [c]; have habsh : |h| ≠ 0 := abs_ne_zero.mpr hh; field_simp [habsh]; ring

end Hormander1D

/-! ### 3. One-Dimensional Littlewood–Paley Square Function Bound -/

section SquareFunction1D

private abbrev SeqL2 := lp (fun _ : ℤ ↦ ℝ) 2

private lemma norm_single_seqL2 (j : ℤ) (a : ℝ) :
    ‖lp.single (E := fun _ : ℤ ↦ ℝ) 2 j a‖ = |a| := by
  have hsq : ‖lp.single (E := fun _ : ℤ ↦ ℝ) 2 j a‖ ^ 2 = |a| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_single_left, lp.single_apply_self,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs]
  nlinarith [norm_nonneg (lp.single (E := fun _ : ℤ ↦ ℝ) 2 j a), abs_nonneg a]

private lemma norm_sum_single_seqL2 (F : Finset ℤ) (c : ℤ → ℝ) :
    ‖∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (c j)‖ = (∑ j ∈ F, (c j) ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : ‖∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (c j)‖ ^ 2 = ∑ j ∈ F, (c j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [lp.inner_single_left, lp.single_apply_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        sq_abs]
    · intro k _ hkj
      rw [lp.inner_single_left]
      have hzero : (lp.single (E := fun _ : ℤ ↦ ℝ) 2 k (c k)) j = 0 :=
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 2 k (c k) hkj.symm
      change ⟪c j, (lp.single (E := fun _ : ℤ ↦ ℝ) 2 k (c k)) j⟫ = 0
      rw [hzero, inner_zero_right]
    · intro hj'; exact (hj' hj).elim
  rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_sum_single_seqL2_le (F : Finset ℤ) (c : ℤ → ℝ) :
    ‖∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (c j)‖ ≤ ∑ j ∈ F, |c j| :=
  (norm_sum_le F _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_single_seqL2 j (c j))

private lemma sum_sq_fourier_gaussianDiff1D_le {r : ℝ} (hr : 1 < r) (F : Finset ℤ) (ξ : ℝ) :
    ∑ j ∈ F, ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ ^ 2 ≤ 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let g : ℤ → ℝ := fun k ↦ Real.exp (-Real.pi * (r ^ k * ξ) ^ 2)
  have hg_le1 : ∀ k, g k ≤ 1 := fun k ↦
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg (r ^ k * ξ)])
  have hg_anti : ∀ k, g (k + 1) ≤ g k := fun k ↦ Real.exp_le_exp.mpr (by
    have h1 : (r ^ k * ξ) ^ 2 ≤ (r ^ (k + 1) * ξ) ^ 2 := by
      rw [zpow_add_one₀ hr0.ne', mul_pow, mul_pow, mul_pow]
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      have hsq : 0 ≤ (r ^ k) ^ 2 * ξ ^ 2 := by positivity
      have heq : (r ^ k) ^ 2 * r ^ 2 * ξ ^ 2 = r ^ 2 * ((r ^ k) ^ 2 * ξ ^ 2) := by ring
      nlinarith
    nlinarith [Real.pi_pos])
  have hnorm : ∀ j, ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ = g j - g (j + 1) := fun j ↦ by
    rw [fourier_gaussianDiff1D hr0 j ξ, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hg_anti j))]
  simp_rw [hnorm]
  by_cases hF : F.Nonempty
  · let a := F.min' hF; let b := F.max' hF
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (g (a + k) - g (a + k + 1)) = g a - g (a + n) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring_nf
    have hIcc : ∑ j ∈ Finset.Icc a b, (g j - g (j + 1)) = g a - g (b + 1) := by
      have hab : a ≤ b := Finset.min'_le F b (Finset.max'_mem F hF)
      let n : ℕ := (b - a + 1).toNat
      have hbij : Finset.Icc a b = (Finset.range n).image (fun k : ℕ ↦ a + (k : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(j - a).toNat, by omega, by omega⟩, fun ⟨k, hk, hEq⟩ ↦ by omega⟩
      rw [hbij, Finset.sum_image (fun _ _ _ _ hxy ↦ by omega)]
      simpa [add_assoc, show (a + n : ℤ) = b + 1 by omega] using htele n
    calc ∑ j ∈ F, (g j - g (j + 1)) ^ 2
        ≤ ∑ j ∈ F, (g j - g (j + 1)) := Finset.sum_le_sum fun j _ ↦ by
          have h0 : 0 ≤ g j - g (j + 1) := sub_nonneg.mpr (hg_anti j)
          have h1 : g j - g (j + 1) ≤ 1 := by
            linarith [hg_le1 j, Real.exp_nonneg (-Real.pi * (r ^ (j + 1) * ξ) ^ 2)]
          nlinarith
      _ ≤ ∑ j ∈ Finset.Icc a b, (g j - g (j + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le F j hj, Finset.le_max' F j hj⟩)
            fun j _ _ ↦ sub_nonneg.mpr (hg_anti j)
      _ = g a - g (b + 1) := hIcc
      _ ≤ 1 := by linarith [hg_le1 a, Real.exp_nonneg (-Real.pi * (r ^ (b + 1) * ξ) ^ 2)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

private lemma integrable_gaussianDiff1D_smul_lp {r : ℝ} (hr : 0 < r) (j : ℤ)
    {p : ℝ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianDiff1D r j (x - y) • f y) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hpq_r : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq1 : 1 ≤ q := by dsimp [q]; rw [le_div_iff₀ (sub_pos.mpr hp)]; linarith
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hψ : MemLp (fun y : ℝ ↦ gaussianDiff1D r j (x - y)) (ENNReal.ofReal q) volume :=
    (memLp_gaussianDiff1D_of_one_le hr j (by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  refine ⟨((continuous_gaussianDiff1D r j).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y) • f y‖ₑ =
    ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * ‖f y‖ₑ from lintegral_congr fun y ↦ eNorm_smul _ _]
  have h1 : (∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ ^ q) ^ (1 / q) < ∞ := by
    have h2 := hψ.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hψ.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h2
  have h2 : (∫⁻ y : ℝ, ‖f y‖ₑ ^ p) ^ (1 / p) < ∞ := by
    have h3 := hf.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h3
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) hpq_r.symm
    hψ.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm).trans_lt (ENNReal.mul_lt_top h1 h2)

private lemma lintegral_rpow_gaussianDiff1D_le (r : ℝ) (j : ℤ) {p : ℝ} (hp : 1 ≤ p)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x : ℝ, (∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * g y) ^ p) ^ (1 / p) ≤
      (∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ) * (∫⁻ x : ℝ, g x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  simp_rw [show ∀ x : ℝ, ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * g y =
      ∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ * g (x - u) from fun x ↦ by
    simpa [sub_sub_cancel] using
      lintegral_sub_left_eq_self (fun u : ℝ ↦ ‖gaussianDiff1D r j u‖ₑ * g (x - u)) x]
  have hmp : AEMeasurable (Function.uncurry fun x u : ℝ ↦
      ‖gaussianDiff1D r j u‖ₑ * g (x - u)) (volume.prod volume) :=
    (((continuous_gaussianDiff1D r j).measurable.eNorm.comp measurable_snd).mul
      (hg.comp measurable_sub)).aemeasurable
  calc (∫⁻ x : ℝ, (∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ * g (x - u)) ^ p) ^ (1 / p)
      ≤ ∫⁻ u : ℝ, (∫⁻ x : ℝ, (‖gaussianDiff1D r j u‖ₑ * g (x - u)) ^ p) ^ (1 / p) :=
        TauCeti.lintegral_Lp_lintegral_le hmp hp
    _ = ∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ * (∫⁻ x : ℝ, g x ^ p) ^ (1 / p) :=
        lintegral_congr fun u ↦ by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
            lintegral_sub_right_eq_self (fun x : ℝ ↦ g x ^ p) u]
    _ = (∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ) * (∫⁻ x : ℝ, g x ^ p) ^ (1 / p) :=
        lintegral_mul_const'' _ (continuous_gaussianDiff1D r j).measurable.eNorm.aemeasurable

private lemma integrable_gaussianDiff1D_mul_pair (r : ℝ) (j : ℤ) (f g : Lp ℝ 2 volume) :
    Integrable (Function.uncurry fun x y : ℝ ↦ gaussianDiff1D r j (x - y) * f y * g x)
      (volume.prod volume) := by
  have hsm : AEStronglyMeasurable
      (Function.uncurry fun x y : ℝ ↦ gaussianDiff1D r j (x - y) * f y * g x)
      (volume.prod volume) :=
    (((continuous_gaussianDiff1D r j).comp continuous_sub).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable g).comp_fst
  refine ⟨hsm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hsm.eNorm]
  let f₀ := (Lp.aestronglyMeasurable f).mk f; let g₀ := (Lp.aestronglyMeasurable g).mk g
  have hf₀_m := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
  have hg₀_m := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hf_eq := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_eq := (Lp.aestronglyMeasurable g).ae_eq_mk
  let F : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * ‖f₀ y‖ₑ
  have hF_meas : Measurable F :=
    (((continuous_gaussianDiff1D r j).measurable.eNorm.comp measurable_sub).mul
      (hf₀_m.eNorm.comp measurable_snd)).lintegral_prod_right'
  rw [show ∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ‖Function.uncurry (fun x y : ℝ ↦ gaussianDiff1D r j (x - y) * f y * g x) (x, y)‖ₑ =
    ∫⁻ x : ℝ, F x * ‖g₀ x‖ₑ from lintegral_congr_ae (hg_eq.mono fun x hx ↦ by
      dsimp only [Function.uncurry, F]; rw [← lintegral_mul_const' _ _ eNorm_ne_top]
      exact lintegral_congr_ae (hf_eq.mono fun y hy ↦ by
        dsimp only; rw [eNorm_mul, eNorm_mul, hy, hx]))]
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure ℝ) Real.HolderConjugate.two_two
    hF_meas.aemeasurable hg₀_m.eNorm.aemeasurable
  have hψ1 : ∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ < ∞ := by
    simpa [hasFiniteIntegral_iff_eNorm] using (integrable_gaussianDiff1D r j).2
  have hl2 : ∀ {u : Lp ℝ 2 volume},
      (∫⁻ x : ℝ, ‖(Lp.aestronglyMeasurable u).mk u x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) < ∞ := fun {u} ↦ by
    have h1 := ((Lp.memLp u).ae_eq (Lp.aestronglyMeasurable u).ae_eq_mk).eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.aestronglyMeasurable,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h1
  exact (hhold.trans (mul_le_mul_of_nonneg_right
    (lintegral_rpow_gaussianDiff1D_le r j (by norm_num) hf₀_m.eNorm) zero_le)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hψ1 hl2) hl2)

private def singleSeqL2CLM (j : ℤ) : ℝ →L[ℝ] SeqL2 :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ ℝ) 2 j

private def evalSeqL2CLM (j : ℤ) : SeqL2 →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) 2 j

private def conv1DCLM (r : ℝ) (j : ℤ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  TauCeti.convolutionLp ENNReal.ofNat_ne_top (gaussianDiff1D r j) (volume : Measure ℝ)

private def sqOp1D (r : ℝ) (F : Finset ℤ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp SeqL2 2 (volume : Measure ℝ) :=
  ∑ j ∈ F, ((singleSeqL2CLM j).compLpL 2 (volume : Measure ℝ)).comp (conv1DCLM r j)

private lemma conv1DCLM_ae_eq (r : ℝ) (j : ℤ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (conv1DCLM r j f : ℝ → ℝ) =ᵐ[volume] fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * f y := by
  refine (TauCeti.convolutionLp_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top
    (integrable_gaussianDiff1D r j) f).trans (Eventually.of_forall fun x ↦ ?_)
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (fun t : ℝ ↦ gaussianDiff1D r j t * f (x - t)) volume x).symm

private lemma integrable_and_integral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hi, he⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    refine ⟨by simpa [Finset.sum_insert ha, Pi.add_def] using ha'.add hi, ?_⟩
    simp_rw [Finset.sum_insert ha]; rw [integral_add ha' hi, he]

private lemma sqOp1D_ae_eq (r : ℝ) (F : Finset ℤ) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (sqOp1D r F f : ℝ → SeqL2) =ᵐ[volume]
      fun x ↦ ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (conv1DCLM r j f x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [sqOp1D, Finset.sum_empty]; exact Lp.coeFn_zero SeqL2 2 volume
  | insert a s ha ih =>
    rw [show sqOp1D r (insert a s) f =
      (singleSeqL2CLM a).compLpL 2 (volume : Measure ℝ) (conv1DCLM r a f) + sqOp1D r s f by
        simp only [sqOp1D, Finset.sum_insert ha, add_apply, ContinuousLinearMap.comp_apply]]
    filter_upwards [Lp.coeFn_add ((singleSeqL2CLM a).compLpL 2 volume (conv1DCLM r a f))
        (sqOp1D r s f),
      (singleSeqL2CLM a).coeFn_compLpL (conv1DCLM r a f), ih] with x hx h1 h2
    rw [hx, Pi.add_apply, h1, h2, Finset.sum_insert ha]; rfl

private lemma conv1DCLM_isSelfAdjoint (r : ℝ) (j : ℤ) :
    ContinuousLinearMap.adjoint (conv1DCLM r j) = conv1DCLM r j := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro f g; rw [L2.inner_def, L2.inner_def]
  have hlhs : ∫ x : ℝ, inner ℝ (conv1DCLM r j f x) (g x) =
      ∫ x : ℝ, ∫ y : ℝ, gaussianDiff1D r j (x - y) * f y * g x :=
    integral_congr_ae ((conv1DCLM_ae_eq r j f).mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm, ← integral_mul_const])
  have hrhs : ∫ x : ℝ, inner ℝ (f x) (conv1DCLM r j g x) =
      ∫ y : ℝ, ∫ x : ℝ, gaussianDiff1D r j (x - y) * f y * g x :=
    integral_congr_ae ((conv1DCLM_ae_eq r j g).mono fun y hy ↦ by
      dsimp only; rw [hy, RCLike.inner_apply, conj_trivial, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [show y - x = -(x - y) by ring, gaussianDiff1D_neg]; ring))
  rw [hlhs, hrhs, integral_integral_swap (integrable_gaussianDiff1D_mul_pair r j f g)]

private lemma adjoint_singleSeqL2CLM_compLpL (j : ℤ) :
    ContinuousLinearMap.adjoint ((singleSeqL2CLM j).compLpL 2 (volume : Measure ℝ)) =
      (evalSeqL2CLM j).compLpL 2 (volume : Measure ℝ) := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro g f; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae (((evalSeqL2CLM j).coeFn_compLpL g).mp
    (((singleSeqL2CLM j).coeFn_compLpL f).mono fun x hf hg ↦ ?_))
  dsimp only; rw [hg, hf]; exact (lp.inner_single_right (𝕜 := ℝ) j (f x) (g x)).symm

private lemma adjoint_sqOp1D (r : ℝ) (F : Finset ℤ) :
    ContinuousLinearMap.adjoint (sqOp1D r F) =
      ∑ j ∈ F, (conv1DCLM r j).comp ((evalSeqL2CLM j).compLpL 2 (volume : Measure ℝ)) := by
  simp only [sqOp1D, map_sum, ContinuousLinearMap.adjoint_comp, conv1DCLM_isSelfAdjoint,
    adjoint_singleSeqL2CLM_compLpL]

private lemma adjoint_sqOp1D_ae_eq (r : ℝ) (F : Finset ℤ) (g : Lp SeqL2 2 (volume : Measure ℝ)) :
    (ContinuousLinearMap.adjoint (sqOp1D r F) g : ℝ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ j ∈ F, conv1DCLM r j ((evalSeqL2CLM j).compLpL 2 (volume : Measure ℝ) g) x := by
  rw [adjoint_sqOp1D r F]; classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 volume
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_add (conv1DCLM r a ((evalSeqL2CLM a).compLpL 2 volume g)) _,
      ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma norm_ofReal_compLpL (u : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    ((Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) u).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]

private lemma norm_conv1DCLM_sq_eq_fourier {r : ℝ} (hr : 0 < r) (j : ℤ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖conv1DCLM r j f‖ ^ 2 =
      ∫ ξ : ℝ, ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ ^ 2 *
        ‖(𝓕 (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) f) : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  let fℂ : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) f
  let convℂ : Lp ℂ 2 (volume : Measure ℝ) :=
    TauCeti.convolutionLp (F := ℂ) ENNReal.ofNat_ne_top (gaussianDiff1D r j) (volume : Measure ℝ) fℂ
  have hcompat : Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) (conv1DCLM r j f) = convℂ := by
    refine Lp.ext ?_
    have h4 := Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ)) f
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ))
        (conv1DCLM r j f), conv1DCLM_ae_eq r j f,
      TauCeti.convolutionLp_ae_eq_convolution_coeFn (F := ℂ) ENNReal.ofNat_ne_top
        (integrable_gaussianDiff1D r j) fℂ] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    simp only [convolution, ContinuousLinearMap.lsmul_apply, Complex.ofRealCLM_apply]
    rw [show ∫ t : ℝ, gaussianDiff1D r j t • (fℂ (x - t)) =
        ∫ y : ℝ, gaussianDiff1D r j (x - y) • (fℂ y) by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun t : ℝ ↦ gaussianDiff1D r j t • (fℂ (x - t))) volume x).symm]
    have hint : Integrable (fun y : ℝ ↦ gaussianDiff1D r j (x - y) • f y) volume :=
      integrable_gaussianDiff1D_smul_lp hr j (p := 2) one_lt_two
        (by simpa [ENNReal.ofReal_ofNat] using Lp.memLp f) x
    change Complex.ofRealCLM (∫ y : ℝ, gaussianDiff1D r j (x - y) • f y) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    refine integral_congr_ae (h4.mono fun y hy ↦ ?_)
    dsimp only at hy ⊢
    rw [Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul, hy, Complex.ofRealCLM_apply]
    push_cast; rfl
  have hnorm_eq : ‖conv1DCLM r j f‖ = ‖(𝓕 convℂ : Lp ℂ 2 volume)‖ := by
    rw [← norm_ofReal_compLpL (conv1DCLM r j f), hcompat,
      ← (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map convℂ]; rfl
  rw [hnorm_eq, ← Complex.ofReal_inj,
    show ((‖(𝓕 convℂ : Lp ℂ 2 volume)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (𝓕 convℂ : Lp ℂ 2 volume) (𝓕 convℂ : Lp ℂ 2 volume) from by
        rw [inner_self_eq_norm_sq_to_K]; simp, L2.inner_def]
  have hF := TauCeti.coeFn_fourier_convolutionLp (integrable_gaussianDiff1D r j) fℂ
  change _ = Complex.ofRealCLM _
  rw [← Complex.ofRealCLM.integral_comp_comm]
  · refine integral_congr_ae (hF.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, inner_self_eq_norm_sq_to_K, norm_smul, Complex.ofRealCLM_apply]
    push_cast [mul_pow]; rfl
  · exact ((Lp.memLp (𝓕 convℂ : Lp ℂ 2 volume)).norm.integrable_sq).congr
      (hF.mono fun ξ hξ ↦ by dsimp only; rw [hξ, norm_smul, mul_pow])

private lemma norm_sqOp1D_le_one {r : ℝ} (hr : 1 < r) (F : Finset ℤ) : ‖sqOp1D r F‖ ≤ 1 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]; suffices hsq : ‖sqOp1D r F f‖ ^ 2 ≤ ‖f‖ ^ 2 by
    nlinarith [norm_nonneg (sqOp1D r F f), norm_nonneg f]
  let fℂ : Lp ℂ 2 (volume : Measure ℝ) := Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ) f
  have hf_norm : ‖(𝓕 fℂ : Lp ℂ 2 volume)‖ = ‖f‖ :=
    ((Lp.fourierTransformₗᵢ ℝ ℂ).norm_map fℂ).trans (norm_ofReal_compLpL f)
  have hlhs : ‖sqOp1D r F f‖ ^ 2 = ∑ j ∈ F, ‖conv1DCLM r j f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      show ∫ x : ℝ, inner ℝ (sqOp1D r F f x) (sqOp1D r F f x) =
          ∫ x : ℝ, ∑ j ∈ F, ‖conv1DCLM r j f x‖ ^ 2 from
        integral_congr_ae ((sqOp1D_ae_eq r F f).mono fun x hx ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, hx, norm_sum_single_seqL2,
            ← Real.sqrt_eq_rpow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]),
      (integrable_and_integral_finset_sum_aux F fun j _ ↦
        (Lp.memLp (conv1DCLM r j f)).norm.integrable_sq).2]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq])
  have hint_term : ∀ j : ℤ, Integrable
      (fun ξ : ℝ ↦ ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ ^ 2 *
        ‖(𝓕 fℂ : Lp ℂ 2 volume) ξ‖ ^ 2) volume := fun j ↦ by
    have hcont : Continuous (fun ξ : ℝ ↦ ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ ^ 2) := by
      rw [show (fun ξ : ℝ ↦ ‖𝓕 (fun u : ℝ ↦ (gaussianDiff1D r j u : ℂ)) ξ‖ ^ 2) =
          fun ξ : ℝ ↦ ‖Complex.exp ((-Real.pi * (r ^ j * ξ) ^ 2 : ℝ) : ℂ) -
            Complex.exp ((-Real.pi * (r ^ (j + 1) * ξ) ^ 2 : ℝ) : ℂ)‖ ^ 2 from
        funext fun ξ ↦ by rw [fourier_gaussianDiff1D hr0 j ξ]]
      fun_prop
    refine ((Lp.memLp (𝓕 fℂ : Lp ℂ 2 volume)).norm.integrable_sq).mono'
      (hcont.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 fℂ : Lp ℂ 2 volume)).norm.pow 2))
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (by simpa using sum_sq_fourier_gaussianDiff1D_le hr {j} ξ))
  have hf_sq : ∫ ξ : ℝ, ‖(𝓕 fℂ : Lp ℂ 2 volume) ξ‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← hf_norm, ← Complex.ofReal_inj,
      show ((‖(𝓕 fℂ : Lp ℂ 2 volume)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (𝓕 fℂ : Lp ℂ 2 volume) (𝓕 fℂ : Lp ℂ 2 volume) from by
          rw [inner_self_eq_norm_sq_to_K]; simp, L2.inner_def]
    change Complex.ofRealCLM _ = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      (Lp.memLp (𝓕 fℂ : Lp ℂ 2 volume)).norm.integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp)
  rw [hlhs]; simp_rw [norm_conv1DCLM_sq_eq_fourier hr0]
  rw [← (integrable_and_integral_finset_sum_aux F fun j _ ↦ hint_term j).2]
  exact (integral_mono (integrable_and_integral_finset_sum_aux F fun j _ ↦ hint_term j).1
    (Lp.memLp (𝓕 fℂ : Lp ℂ 2 volume)).norm.integrable_sq fun ξ ↦ by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (sum_sq_fourier_gaussianDiff1D_le hr F ξ)).trans_eq
    hf_sq

private lemma exists_eLpNorm_sqOp1D_le {r : ℝ} (hr : 1 < r) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : Lp ℝ 2 volume),
      eLpNorm (sqOp1D r F f) (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).mpr hp
  let B₀ : ℝ := 128 * Real.pi * (r / (r - 1))
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; have := sub_pos.mpr hr; positivity
  obtain ⟨C, hC⟩ := TauCeti.exists_eLpNorm_le_of_hormander (V := ℝ) (H := ℝ) (K := SeqL2)
    (p := ENNReal.ofReal p) (M := 1) (B := ENNReal.ofReal B₀) (B' := ENNReal.ofReal B₀)
    ENNReal.one_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hp1 ENNReal.ofReal_ne_top
  refine ⟨C, fun F f ↦ ?_⟩
  let Kvec : ℝ → SeqL2 := fun u ↦ ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (gaussianDiff1D r j u)
  have hKvec_cont : Continuous Kvec := by
    have : ∀ j : ℤ, Continuous (fun u : ℝ ↦ lp.single (E :=
      fun _ : ℤ ↦ ℝ) 2 j (gaussianDiff1D r j u)) :=
      fun j ↦ (singleSeqL2CLM j).continuous.comp (continuous_gaussianDiff1D r j)
    dsimp only [Kvec]; fun_prop
  have hKvec_int : Integrable Kvec volume :=
    (integrable_and_integral_finset_sum_aux F fun j _ ↦
      (singleSeqL2CLM j).integrable_comp (integrable_gaussianDiff1D r j)).1
  let k : ℝ → ℝ → ℝ →L[ℝ] SeqL2 :=
    fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Kvec (x - y))
  let k' : ℝ → ℝ → SeqL2 →L[ℝ] ℝ := fun x y ↦ innerSL ℝ (Kvec (x - y))
  have hkm : StronglyMeasurable (Function.uncurry k) :=
    (((ContinuousLinearMap.smulRightL ℝ ℝ SeqL2 (1 : ℝ →L[ℝ] ℝ)).continuous).comp
      (hKvec_cont.comp continuous_sub)).stronglyMeasurable
  have hk'm : StronglyMeasurable (Function.uncurry k') :=
    ((innerSL ℝ (E := SeqL2)).continuous.comp (hKvec_cont.comp continuous_sub)).stronglyMeasurable
  have hTM : ‖sqOp1D r F‖ₑ ≤ 1 := ENNReal.coe_le_coe.mpr (by exact_mod_cast norm_sqOp1D_le_one hr F)
  have hKvec_horm : ∀ h : ℝ,
      ∫ u in {u : ℝ | 2 * ‖h‖ < ‖u‖}, ‖Kvec (u - h) - Kvec u‖ ≤ B₀ := fun h ↦ by
    by_cases hh : h = 0
    · subst hh; simp [hB₀_nn]
    · obtain ⟨hint_base, hval⟩ := integrableOn_and_setIntegral_abs_div_sq hh
      calc ∫ u in {u : ℝ | 2 * ‖h‖ < ‖u‖}, ‖Kvec (u - h) - Kvec u‖
          ≤ ∫ u in {u : ℝ | 2 * ‖h‖ < ‖u‖}, B₀ * (|h| / |u| ^ 2) :=
            setIntegral_mono_on (((hKvec_int.comp_sub_right h).sub hKvec_int).norm.integrableOn)
              (hint_base.const_mul B₀) (measurableSet_lt measurable_const measurable_norm)
              fun u hu ↦ by
                rw [show Kvec (u - h) - Kvec u = ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j
                    (gaussianDiff1D r j (u - h) - gaussianDiff1D r j u) by
                  dsimp only [Kvec]; rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ ↦ by simp]
                exact (norm_sum_single_seqL2_le F _).trans
                  (sum_gaussianDiff1D_sub_le hr F (by simpa [Real.norm_eq_abs] using hu))
        _ = B₀ * ∫ u in {u : ℝ | 2 * ‖h‖ < ‖u‖}, |h| / |u| ^ 2 := integral_const_mul _ _
        _ = B₀ := by rw [hval, mul_one]
  have hk_horm := TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le (k := k) hKvec_int
    (fun x y y' ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ by
      have hsub : (k x y - k x y') a = a • (Kvec (x - y) - Kvec (x - y')) := by simp [k, smul_sub]
      rw [hsub, norm_smul, mul_comm]) hKvec_horm
  have hk'_horm := TauCeti.setLIntegral_enorm_sub_le_of_norm_sub_le (k := k') hKvec_int
    (fun x y y' ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
      have hsub : (k' x y - k' x y') v = inner ℝ (Kvec (x - y) - Kvec (x - y')) v := by
        simp [k', inner_sub_left]
      rw [hsub, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _) hKvec_horm
  have hrep : ∀ (g : Lp ℝ 2 volume) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → g x = 0) → ∀ᵐ x, x ∉ s → sqOp1D r F g x = ∫ z, k x z (g z) := by
    intro g _ _ _
    have hall : ∀ᵐ x : ℝ, ∀ j ∈ F, conv1DCLM r j g x = ∫ z : ℝ, gaussianDiff1D r j (x - z) * g z :=
      (ae_ball_iff (Set.to_countable (F : Set ℤ))).mpr fun j _ ↦ conv1DCLM_ae_eq r j g
    filter_upwards [sqOp1D_ae_eq r F g, hall] with x hx hconv _
    rw [hx]
    have hi : ∀ j : ℤ, Integrable (fun z : ℝ ↦ gaussianDiff1D r j (x - z) * g z) volume := fun j ↦
      integrable_gaussianDiff1D_smul_lp hr0 j (p := 2) one_lt_two
        (by simpa [ENNReal.ofReal_ofNat] using Lp.memLp g) x
    have hsum_eq :
        ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (conv1DCLM r j g x) =
          ∑ j ∈ F, ∫ z : ℝ, singleSeqL2CLM j (gaussianDiff1D r j (x - z) * g z) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hconv j hj]; exact ((singleSeqL2CLM j).integral_comp_comm (hi j)).symm
    rw [hsum_eq, ← (integrable_and_integral_finset_sum_aux F fun j _ ↦
      (singleSeqL2CLM j).integrable_comp (hi j)).2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [k, Kvec, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [singleSeqL2CLM, mul_comm] using
        map_smul (singleSeqL2CLM j) (g z) (gaussianDiff1D r j (x - z))
  have hrep' : ∀ (g : Lp SeqL2 2 volume) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → g x = 0) →
      ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint (sqOp1D r F) g x = ∫ z, k' x z (g z) := by
    intro g _ _ _
    have hall : ∀ᵐ x : ℝ, ∀ j ∈ F,
        conv1DCLM r j ((evalSeqL2CLM j).compLpL 2 volume g) x =
          ∫ z : ℝ, gaussianDiff1D r j (x - z) * (g z j) :=
      (ae_ball_iff (Set.to_countable (F : Set ℤ))).mpr fun j _ ↦
        (conv1DCLM_ae_eq r j _).mono fun _ hx ↦ hx.trans
          (integral_congr_ae (((evalSeqL2CLM j).coeFn_compLpL g).mono fun _ hz ↦ by
            dsimp only; rw [hz]; rfl))
    filter_upwards [adjoint_sqOp1D_ae_eq r F g, hall] with x hx hconv _
    rw [hx]
    have hint_j : ∀ j ∈ F, Integrable (fun z : ℝ ↦ gaussianDiff1D r j (x - z) * (g z j)) volume :=
      fun j _ ↦ integrable_gaussianDiff1D_smul_lp hr0 j one_lt_two (by
        have h1 : MemLp ((evalSeqL2CLM j).compLpL 2 volume g) 2 volume := Lp.memLp _
        have h2 : ((evalSeqL2CLM j).compLpL 2 volume g : ℝ → ℝ) =ᵐ[volume] fun z ↦ g z j :=
          ((evalSeqL2CLM j).coeFn_compLpL g).mono fun _ hz ↦ hz
        simpa [ENNReal.ofReal_ofNat] using h1.ae_eq h2) x
    rw [Finset.sum_congr rfl fun j hj ↦ hconv j hj,
      ← (integrable_and_integral_finset_sum_aux F hint_j).2]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [k', Kvec, innerSL_apply_apply, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_comm]
  exact hC (sqOp1D r F) k k' hTM hkm hk'm hk_horm hk'_horm hrep hrep' f

private lemma aestronglyMeasurable_gaussianDiffConv1D_real (r : ℝ) (j : ℤ) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * g y) volume := by
  let g₀ := hg.mk g
  rw [show (fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * g y) =
      fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * g₀ y from funext fun x ↦
    integral_congr_ae (hg.ae_eq_mk.mono fun _ hy ↦ by dsimp only; rw [hy])]
  exact (((continuous_gaussianDiff1D r j).comp continuous_sub).stronglyMeasurable.mul
    (hg.stronglyMeasurable_mk.comp_measurable
      measurable_snd)).integral_prod_right'.aestronglyMeasurable

private lemma eLpNorm_gaussianDiffConv1D_real_le {r : ℝ} (hr : 0 < r) (j : ℤ) {p : ℝ}
    (hp : 1 < p) {g : ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * g y) (ENNReal.ofReal p) volume ≤
      2 * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let g₀ := hg.aestronglyMeasurable.mk g
  have hg₀_m := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_eq := hg.aestronglyMeasurable.ae_eq_mk
  have hlhs_le : eLpNorm (fun x ↦ ∫ y : ℝ, gaussianDiff1D r j (x - y) * g y)
        (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x ↦ ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * ‖g₀ y‖ₑ)
        (ENNReal.ofReal p) volume :=
    eLpNorm_mono_eNorm (aestronglyMeasurable_gaussianDiffConv1D_real r j hg.aestronglyMeasurable)
      fun x ↦ ((eNorm_integral_le_lintegral_eNorm _).trans_eq
        (lintegral_congr fun _ ↦ eNorm_mul _ _)).trans_eq
        (lintegral_congr_ae (hg_eq.mono fun _ hy ↦ by dsimp only; rw [hy]))
  have hF_meas : Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ, ‖gaussianDiff1D r j (x - y)‖ₑ * ‖g₀ y‖ₑ) :=
    (((continuous_gaussianDiff1D r j).measurable.eNorm.comp measurable_sub).mul
      (hg₀_m.eNorm.comp measurable_snd)).lintegral_prod_right'
  have hψ_int : ∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ ≤ 2 :=
    calc ∫⁻ u : ℝ, ‖gaussianDiff1D r j u‖ₑ
        ≤ ∫⁻ u : ℝ, (ENNReal.ofReal (gaussian1D (r ^ j) u) +
            ENNReal.ofReal (gaussian1D (r ^ (j + 1)) u)) := lintegral_mono fun u ↦ by
          rw [gaussianDiff1D_def, ← ENNReal.ofReal_add (gaussian1D_nonneg _ _)
            (gaussian1D_nonneg _ _), Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (gaussian1D_nonneg _ _), abs_of_nonneg (gaussian1D_nonneg _ _)]))
      _ = (∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (r ^ j) u)) +
            (∫⁻ u : ℝ, ENNReal.ofReal (gaussian1D (r ^ (j + 1)) u)) :=
          lintegral_add_left ((continuous_gaussian1D' _).measurable.ennreal_ofReal) _
      _ = 2 := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian1D _)
            (Eventually.of_forall (gaussian1D_nonneg _)),
            ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussian1D _)
            (Eventually.of_forall (gaussian1D_nonneg _)),
            integral_gaussian1D (zpow_pos hr j), integral_gaussian1D (zpow_pos hr (j + 1)),
            ENNReal.ofReal_one]; norm_num
  refine hlhs_le.trans ?_
  rw [TauCeti.eLpNorm_eq_lintegral_rpow hp_ne0 ENNReal.ofReal_ne_top hF_meas.aemeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine (lintegral_rpow_gaussianDiff1D_le r j hp.le hg₀_m.eNorm).trans ?_
  rw [show (∫⁻ x : ℝ, ‖g₀ x‖ₑ ^ p) = ∫⁻ x : ℝ, ‖g x‖ₑ ^ p from
    (lintegral_congr_ae (hg_eq.mono fun _ hx ↦ by rw [hx])).symm]
  exact mul_le_mul_of_nonneg_right hψ_int zero_le

private lemma exists_eLpNorm_gaussianDiffSquare1D_real_le {r : ℝ} (hr : 1 < r) {p : ℝ}
    (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : ℝ → ℝ), AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * f y) ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_sqOp1D_le hr hp
  refine ⟨max C₀ 1, fun F f hf ↦ ?_⟩
  by_cases htop : eLpNorm f (ENNReal.ofReal p) volume = ∞
  · rw [htop, ENNReal.mul_top
      (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)).ne')]; exact le_top
  have hf_mem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr htop
  let f₀ := hf.mk f; have hf₀_m := hf.stronglyMeasurable_mk; have hf_eq := hf.ae_eq_mk
  let fn : ℕ → ℝ → ℝ := fun n x ↦
    (ball (0 : ℝ) (n : ℝ)).indicator (fun y ↦ if |f₀ y| ≤ (n : ℝ) then f₀ y else 0) x
  have hfn_m : ∀ n, Measurable (fn n) := fun n ↦
    (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hf₀_m.measurable)
      measurable_const) hf₀_m.measurable measurable_const).indicator measurableSet_ball
  have hfn_le_f : ∀ n x, |fn n x| ≤ |f₀ x| := fun n x ↦ by
    dsimp only [fn]; by_cases hx : x ∈ ball (0 : ℝ) (n : ℝ)
    · rw [Set.indicator_of_mem hx]; split_ifs <;> simp [abs_nonneg]
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact abs_nonneg _
  have hfn_mem2 : ∀ n, MemLp (fn n) 2 volume := fun n ↦ by
    change eLpNorm (fn n) 2 volume < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hfn_m n).aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ((lintegral_mono
      (g := (ball (0 : ℝ) (n : ℝ)).indicator (fun _ ↦ ENNReal.ofReal (n : ℝ) ^ (2 : ℝ))) fun x ↦ by
      dsimp only [fn]; by_cases hx : x ∈ ball (0 : ℝ) (n : ℝ)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow (by
          rw [Real.eNorm_eq_ofReal_abs]; split_ifs with h1
          · exact ENNReal.ofReal_le_ofReal h1
          · simp) (by norm_num)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos]).trans_lt (by
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const, Real.volume_ball]
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_lt_top)).ne
  have hfn_memp : ∀ n, MemLp (fn n) (ENNReal.ofReal p) volume := fun n ↦
    hf_mem.mono (hfn_m n).aestronglyMeasurable
      (hf_eq.mono fun x hx ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, hx]; exact hfn_le_f n x)
  have hfn_diff_tendsto : Tendsto (fun n ↦ eLpNorm (f - fn n) (ENNReal.ofReal p) volume)
      atTop (𝓝 0) := by
    have hlint : Tendsto (fun n ↦ ∫⁻ x : ℝ, ‖f₀ x - fn n x‖ₑ ^ p) atTop (𝓝 0) := by
      simpa using tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure ℝ))
        (F := fun n x ↦ ‖f₀ x - fn n x‖ₑ ^ p) (f := fun _ ↦ 0) (bound := fun x ↦ ‖f₀ x‖ₑ ^ p)
        (fun n ↦ (hf₀_m.measurable.sub (hfn_m n)).eNorm.pow_const p)
        (fun n ↦ Eventually.of_forall fun x ↦ ENNReal.rpow_le_rpow (by
          dsimp only [fn]; by_cases hx : x ∈ ball (0 : ℝ) (n : ℝ)
          · rw [Set.indicator_of_mem hx]; split_ifs <;> simp
          · rw [Set.indicator_of_notMem hx, sub_zero]) hp0.le)
        (by
          have h1 := (hf_mem.ae_eq hf_eq).eLpNorm_lt_top
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
            hf₀_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at h1
          exact ((ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mp h1).ne)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
          obtain ⟨N, hN⟩ := exists_nat_gt (max |x| |f₀ x|)
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have h1 : |x| < (n : ℝ) :=
            lt_of_le_of_lt (le_max_left _ _) (hN.trans_le (Nat.cast_le.mpr hn))
          have h2 : |f₀ x| ≤ (n : ℝ) :=
            (lt_of_le_of_lt (le_max_right _ _) (hN.trans_le (Nat.cast_le.mpr hn))).le
          have hmem : x ∈ ball (0 : ℝ) (n : ℝ) := by simpa [mem_ball, Real.dist_eq] using h1
          simp [fn, Set.indicator_of_mem hmem, h2, ENNReal.zero_rpow_of_pos hp0]))
    have h1 := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hlint
    rw [ENNReal.zero_rpow_of_pos (by positivity)] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
      (hf.sub (hfn_m n).aestronglyMeasurable), ENNReal.toReal_ofReal hp0.le]
    congr 1; exact lintegral_congr_ae (hf_eq.mono fun _ hx ↦ by simp [f₀, hx])
  let SF : (ℝ → ℝ) → ℝ → ℝ :=
    fun g x ↦ (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * g y) ^ 2) ^ (1 / 2 : ℝ)
  have hSF_fn : ∀ n, eLpNorm (SF (fn n)) (ENNReal.ofReal p) volume ≤
      (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := fun n ↦ by
    let gn : Lp ℝ 2 volume := (hfn_mem2 n).toLp (fn n)
    have hgn_eq : (gn : ℝ → ℝ) =ᵐ[volume] fn n := (hfn_mem2 n).coeFn_toLp
    have hnorm_ae : (fun x ↦ ‖sqOp1D r F gn x‖) =ᵐ[volume] SF (fn n) := by
      have hall : ∀ᵐ x : ℝ, ∀ j ∈ F,
          conv1DCLM r j gn x = ∫ y : ℝ, gaussianDiff1D r j (x - y) * fn n y :=
        (ae_ball_iff (Set.to_countable (F : Set ℤ))).mpr fun j _ ↦
          (conv1DCLM_ae_eq r j gn).mono fun _ hx ↦ hx.trans
            (integral_congr_ae (hgn_eq.mono fun _ hy ↦ by dsimp only; rw [hy]))
      filter_upwards [sqOp1D_ae_eq r F gn, hall] with x hx hconv
      rw [hx, norm_sum_single_seqL2]; dsimp only [SF]
      congr 1; exact Finset.sum_congr rfl fun j hj ↦ by rw [hconv j hj]
    have h1 := hC₀ F gn
    rw [← eLpNorm_norm (sqOp1D r F gn) (Lp.aestronglyMeasurable _),
      eLpNorm_congr_ae hnorm_ae, eLpNorm_congr_ae hgn_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    rw [eLpNorm_congr_ae hf_eq]
    exact eLpNorm_mono (hfn_m n).aestronglyMeasurable fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hfn_le_f n x
  have hSF_le : ∀ n, eLpNorm (SF f) (ENNReal.ofReal p) volume ≤
      (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
        (2 * F.card : ℝ≥0∞) * eLpNorm (f - fn n) (ENNReal.ofReal p) volume := fun n ↦ by
    have hpt : ∀ x : ℝ, SF f x ≤
        SF (fn n) x + ∑ j ∈ F, |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y| := fun x ↦ by
      let v₁ : SeqL2 := ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j
        (∫ y : ℝ, gaussianDiff1D r j (x - y) * fn n y)
      let v₂ : SeqL2 := ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j
        (∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y)
      have hv_add : v₁ + v₂ = ∑ j ∈ F, lp.single (E := fun _ : ℤ ↦ ℝ) 2 j
          (∫ y : ℝ, gaussianDiff1D r j (x - y) * f y) := by
        dsimp only [v₁, v₂]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hadd := (integral_add (integrable_gaussianDiff1D_smul_lp hr0 j hp (hfn_memp n) x)
          (integrable_gaussianDiff1D_smul_lp hr0 j hp (hf_mem.sub (hfn_memp n)) x)).symm
        simp only [smul_eq_mul] at hadd
        rw [show lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (∫ y, gaussianDiff1D r j (x - y) * fn n y) +
              lp.single (E := fun _ : ℤ ↦ ℝ) 2 j (∫ y, gaussianDiff1D r j (x - y) * (f - fn n) y) =
            lp.single (E := fun _ : ℤ ↦ ℝ) 2 j ((∫ y, gaussianDiff1D r j (x - y) * fn n y) +
              (∫ y, gaussianDiff1D r j (x - y) * (f - fn n) y)) from
          (map_add (singleSeqL2CLM j) _ _).symm, hadd]
        congr 2; ext y; simp only [Pi.sub_apply]; ring
      have htri := norm_add_le v₁ v₂
      rw [hv_add, norm_sum_single_seqL2, norm_sum_single_seqL2] at htri
      exact htri.trans (add_le_add le_rfl (norm_sum_single_seqL2_le F _))
    have hsm_SF : AEStronglyMeasurable (SF f) volume :=
      ((Finset.aemeasurable_fun_sum F fun j _ ↦
        (aestronglyMeasurable_gaussianDiffConv1D_real r j hf).aemeasurable.pow_const 2).pow_const
          (1 / 2 : ℝ)).aestronglyMeasurable
    calc eLpNorm (SF f) (ENNReal.ofReal p) volume
        ≤ eLpNorm (fun x ↦ SF (fn n) x +
            ∑ j ∈ F, |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y|)
            (ENNReal.ofReal p) volume :=
          eLpNorm_mono_real hsm_SF fun x ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
            exact hpt x
      _ ≤ eLpNorm (SF (fn n)) (ENNReal.ofReal p) volume +
            eLpNorm (fun x ↦ ∑ j ∈ F, |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y|)
              (ENNReal.ofReal p) volume := eLpNorm_add_le hp1
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
            ∑ j ∈ F, eLpNorm (fun x ↦ |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y|)
              (ENNReal.ofReal p) volume := by
          refine add_le_add (hSF_fn n) ?_
          rw [show (fun x ↦ ∑ j ∈ F, |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y|) =
              ∑ j ∈ F, fun x ↦ |∫ y : ℝ, gaussianDiff1D r j (x - y) * (f - fn n) y| by ext; simp]
          exact eLpNorm_sum_le hp1
      _ ≤ (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
            ∑ _j ∈ F, 2 * eLpNorm (f - fn n) (ENNReal.ofReal p) volume :=
          add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ by
            simp_rw [← Real.norm_eq_abs]
            rw [eLpNorm_norm _ (aestronglyMeasurable_gaussianDiffConv1D_real r j
              (hf.sub (hfn_m n).aestronglyMeasurable))]
            exact eLpNorm_gaussianDiffConv1D_real_le hr0 j hp (hf_mem.sub (hfn_memp n)))
      _ = (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
            (2 * F.card : ℝ≥0∞) * eLpNorm (f - fn n) (ENNReal.ofReal p) volume := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hlim_rhs : Tendsto (fun n ↦ (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
      (2 * F.card : ℝ≥0∞) * eLpNorm (f - fn n) (ENNReal.ofReal p) volume)
      atTop (𝓝 ((C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume)) := by
    have hmul : Tendsto (fun n ↦ (2 * F.card : ℝ≥0∞) * eLpNorm (f - fn n) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul hfn_diff_tendsto
        (Or.inr (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top F.card)))
    simpa [add_zero] using tendsto_const_nhds.add hmul
  exact (ge_of_tendsto' hlim_rhs hSF_le).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left C₀ 1)) zero_le)

/-- **One-dimensional Littlewood–Paley square-function bound** for Gaussian differences
$Q_{r,j} f = (g_{r^j} - g_{r^{j+1}}) * f$ ($r > 1$, $1 < p < \infty$): the $L^p$ norm of
$(\sum_{j \in F} |Q_{r,j} f|^2)^{1/2}$ is bounded by $C \|f\|_{L^p}$ with $C$ independent of the
finite index set $F \subset \mathbb{Z}$. -/
theorem exists_eLpNorm_gaussianDiffSquare1D_le {r : ℝ} (hr : 1 < r) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (F : Finset ℤ) (f : ℝ → ℂ), AEStronglyMeasurable f volume →
      eLpNorm (fun x ↦ (∑ j ∈ F, ‖gaussianDiffConv1D r j f x‖ ^ 2) ^ (1 / 2 : ℝ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_gaussianDiffSquare1D_real_le hr hp
  refine ⟨max (2 * C₀) 1, fun F f hf ↦ ?_⟩
  by_cases htop : eLpNorm f (ENNReal.ofReal p) volume = ∞
  · rw [htop, ENNReal.mul_top
      (by exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_max_right (2 * C₀) 1)).ne')]; exact le_top
  have hf_mem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr htop
  let fre : ℝ → ℝ := fun y ↦ (f y).re; let fim : ℝ → ℝ := fun y ↦ (f y).im
  have hfre_sm := Complex.continuous_re.comp_aestronglyMeasurable hf
  have hfim_sm := Complex.continuous_im.comp_aestronglyMeasurable hf
  have hQ_re_im : ∀ (j : ℤ) (x : ℝ), ‖gaussianDiffConv1D r j f x‖ ^ 2 =
      (∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y) ^ 2 +
        (∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y) ^ 2 := fun j x ↦ by
    have hi : Integrable (fun y : ℝ ↦ (gaussianDiff1D r j (x - y) : ℂ) * f y) volume := by
      simpa [Complex.real_smul] using integrable_gaussianDiff1D_smul_lp hr0 j hp hf_mem x
    have hre : (gaussianDiffConv1D r j f x).re = ∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y := by
      rw [gaussianDiffConv1D_apply]
      simpa [Complex.reCLM_apply, fre] using (Complex.reCLM.integral_comp_comm hi).symm
    have him : (gaussianDiffConv1D r j f x).im = ∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y := by
      rw [gaussianDiffConv1D_apply]
      simpa [Complex.imCLM_apply, fim] using (Complex.imCLM.integral_comp_comm hi).symm
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have hsm_Q : ∀ j : ℤ, AEStronglyMeasurable (gaussianDiffConv1D r j f) volume := fun j ↦ by
    let f₀ := hf.mk f
    rw [show gaussianDiffConv1D r j f = fun x ↦ ∫ y : ℝ, (gaussianDiff1D r j (x - y) : ℂ) * f₀ y
      from funext fun x ↦ by
        rw [gaussianDiffConv1D_apply]
        exact integral_congr_ae (hf.ae_eq_mk.mono fun _ hy ↦ by dsimp only; rw [hy])]
    exact (((Complex.continuous_ofReal.comp
      ((continuous_gaussianDiff1D r j).comp continuous_sub)).stronglyMeasurable).mul
      (hf.stronglyMeasurable_mk.comp_measurable
        measurable_snd)).integral_prod_right'.aestronglyMeasurable
  have hsm_lhs : AEStronglyMeasurable
      (fun x ↦ (∑ j ∈ F, ‖gaussianDiffConv1D r j f x‖ ^ 2) ^ (1 / 2 : ℝ)) volume :=
    ((Finset.aemeasurable_fun_sum F fun j _ ↦
      (hsm_Q j).norm.aemeasurable.pow_const 2).pow_const (1 / 2 : ℝ)).aestronglyMeasurable
  have hpt : ∀ x : ℝ, (∑ j ∈ F, ‖gaussianDiffConv1D r j f x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y) ^ 2) ^ (1 / 2 : ℝ) +
        (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y) ^ 2) ^ (1 / 2 : ℝ) := fun x ↦ by
    simp_rw [hQ_re_im, Finset.sum_add_distrib, ← Real.sqrt_eq_rpow]
    set a := ∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y) ^ 2
    set b := ∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y) ^ 2
    have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hre_le : eLpNorm fre (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_mono hfre_sm fun y ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (f y)
  have him_le : eLpNorm fim (ENNReal.ofReal p) volume ≤ eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_mono hfim_sm fun y ↦ by rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (f y)
  calc eLpNorm (fun x ↦ (∑ j ∈ F, ‖gaussianDiffConv1D r j f x‖ ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x ↦
          (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y) ^ 2) ^ (1 / 2 : ℝ) +
            (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y) ^ 2) ^ (1 / 2 : ℝ))
          (ENNReal.ofReal p) volume :=
        eLpNorm_mono_real hsm_lhs fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)]
          exact hpt x
    _ ≤ eLpNorm (fun x ↦ (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fre y) ^ 2) ^ (1 / 2 : ℝ))
            (ENNReal.ofReal p) volume +
          eLpNorm (fun x ↦ (∑ j ∈ F, (∫ y : ℝ, gaussianDiff1D r j (x - y) * fim y) ^ 2) ^
            (1 / 2 : ℝ)) (ENNReal.ofReal p) volume := eLpNorm_add_le hp1
    _ ≤ (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume +
          (C₀ : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume :=
        add_le_add ((hC₀ F fre hfre_sm).trans (mul_le_mul_of_nonneg_left hre_le zero_le))
          ((hC₀ F fim hfim_sm).trans (mul_le_mul_of_nonneg_left him_le zero_le))
    _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat]; ring
    _ ≤ ((max (2 * C₀) 1 : ℝ≥0) : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume :=
        mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) zero_le

end SquareFunction1D

end PaperLib.MeasureTheory

end
