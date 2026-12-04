module

public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKroneckerLower
import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.TwoRow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential Lower Bounds for Half-Square Rectangular Kronecker Coefficients

Quantitative exponential lower bounds for the central consecutive difference
$p_{s^2}(2 s, s) - p_{s^2 - 1}(2 s, s)$ of $(2 s) \times s$ box-partition counts (equivalently,
the central difference of coefficients of the Gaussian $q$-binomial polynomial $\binom{3 s}{s}_q$)
and hence for the $(2 s) \times s$ rectangular-vs-two-row Kronecker coefficients
$g_{(s^{2s}),\, (s^{2s}),\, (s^2, s^2)}$.

The proof combines:
1. Exact Fourier-cosine integral recovery of $p_{s^2}(2 s, s) - p_{s^2 - 1}(2 s, s)$ from the
   centered character $h_s(t) = \mathrm{Re}\bigl(\binom{3 s}{s}_{e^{i t}} e^{-i s^2 t}\bigr)$.
2. The sine-ratio product formula for $h_s(t)$ on $(0, \pi / (3 s)]$, establishing nonnegativity
   and a main-peak lower bound $\gg (27 / 4)^s / s^7$ via the maximum term of $(1 + 1 / 2)^{3 s}$.
3. A tail upper bound $O(((27 / 4)\theta)^s)$ with $\theta = 9995 / 10000 < 1$ on
   $[\pi / (3 s), \pi]$ using weighted $q$-binomial norm sums at weight $w = 1 / 2$,
   submultiplicativity from `PaperLib.QAnalogue.qBinom_add_eq_sum`, and a three-part Chernoff
   estimate.

## Main declarations

* `PaperLib.YoungDiagram.boxPartitionCount_halfSquare_central_sub_exp_lower`: explicit exponential
  lower bound $C e^{c s} \le p_{s^2}(2 s, s) - p_{s^2 - 1}(2 s, s)$ for all sufficiently large $s$.
* `PaperLib.SymmetricGroup.diagramKroneckerCoeff_twoMul_twoRow_exp_lower`: explicit exponential
  lower bound $C e^{c s} \le g_{(s^{2s}), (s^{2s}), (s^2, s^2)}$ for all sufficiently large $s$.
* Concrete small-$s$ witnesses:
  `PaperLib.YoungDiagram.boxPartitionCount_three_four_two`,
  `PaperLib.YoungDiagram.boxPartitionCount_four_four_two`,
  `PaperLib.SymmetricGroup.diagramKroneckerCoeff_rectangle_four_two_four_four`,
  `PaperLib.SymmetricGroup.diagramKroneckerCoeff_rectangle_two_one_one_one`.

## References

- I. Pak and G. Panova, *Bounds on certain classes of Kronecker and $q$-binomial coefficients*,
  J. Combin. Theory Ser. A 147 (2017), 1–17 (DOI `10.1016/j.jcta.2016.10.004`).
- G. E. Andrews, *The Theory of Partitions*, Cambridge Univ. Press, 1984
  (DOI `10.1017/cbo9780511608650`).
- R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge Univ. Press, 1999
  (DOI `10.1017/cbo9780511609589`).
- R. P. Stanley, *Log-Concave and Unimodal Sequences in Algebra, Combinatorics, and Geometry*,
  Ann. N.Y. Acad. Sci. 576 (1989), 500–535 (DOI `10.1111/j.1749-6632.1989.tb16434.x`).
-/

public section

open scoped BigOperators Real

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram PaperLib.RepresentationTheory.SymmetricGroup

/-! ### Part 1: Elementary real, trigonometric, and binomial inequalities -/

private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxlt⟩
    calc x * Real.cos x ≤ Real.tan x * Real.cos x :=
          mul_le_mul_of_nonneg_right (Real.le_tan hx0 hxlt) hc.le
      _ = Real.sin x := Real.tan_mul_cos (ne_of_gt hc)

private lemma exp_neg_sq_le_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-(x ^ 2)) ≤ Real.cos x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hrec : (Real.exp (x ^ 2))⁻¹ ≤ (1 + x ^ 2)⁻¹ :=
    inv_anti₀ hpos (by linarith [Real.add_one_le_exp (x ^ 2)])
  have hrat : (1 + x ^ 2)⁻¹ ≤ 1 - x ^ 2 / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith [show x ^ 2 ≤ 1 by nlinarith]
  rw [Real.exp_neg]
  exact (hrec.trans hrat).trans Real.one_sub_sq_div_two_le_cos

private lemma sq_div_five_le_one_sub_cos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hx0]; linarith)
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hcoeff : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; linarith
  nlinarith [sq_nonneg x]

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])

private lemma sin_div_le_sin_div_mul_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) :
    Real.sin b / b ≤ (Real.sin a / a) * Real.exp (-(b ^ 2 - a ^ 2) / 6) := by
  have haux : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ (1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t := by
    let p : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t
    have hmono : MonotoneOn p (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have h1 : HasDerivAt (fun s ↦ 1 - s ^ 2 / 3) (-(2 * t / 3)) t := by
        convert ((hasDerivAt_pow 2 t).div_const 3).const_sub 1 using 1; ring
      have hd : HasDerivAt p (t / 3 * (Real.sin t - t * Real.cos t)) t := by
        have h2 : HasDerivAt (fun s ↦ (1 - s ^ 2 / 3) * Real.sin s - s * Real.cos s)
            ((-(2 * t / 3) * Real.sin t + (1 - t ^ 2 / 3) * Real.cos t) -
              (1 * Real.cos t + t * -Real.sin t)) t :=
          (h1.mul (Real.hasDerivAt_sin t)).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
        convert h2 using 1; ring
      rw [hd.deriv]
      exact mul_nonneg (by linarith [ht.1]) (by linarith [mul_cos_le_sin ht.1.le ht.2.le])
    intro t ht
    simpa only [p, Real.sin_zero, mul_zero, zero_mul, sub_self] using
      hmono ⟨le_rfl, by positivity⟩ ht ht.1
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.sin t / t) + t ^ 2 / 6
  have hsin_pos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hanti : AntitoneOn g (Set.Ioc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.log (Real.continuous_sin.continuousOn.div
          continuousOn_id fun _ ht ↦ ne_of_gt ht.1)
        fun t ht ↦ ne_of_gt (div_pos (hsin_pos t ht) ht.1)) (by fun_prop)
    · refine DifferentiableOn.add (fun t ht ↦ ?_) (by fun_prop)
      rw [interior_Ioc] at ht
      exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt ht.1)).log
        (ne_of_gt (div_pos (hsin_pos t ⟨ht.1, ht.2.le⟩) ht.1))
        |>.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have hs : 0 < Real.sin t := hsin_pos t ⟨ht.1, ht.2.le⟩
      have hdiv : HasDerivAt (fun s ↦ Real.sin s / s)
          ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt ht.1)
      have hlog : HasDerivAt (fun s ↦ Real.log (Real.sin s / s))
          (((Real.cos t * t - Real.sin t * 1) / t ^ 2) / (Real.sin t / t)) t :=
        hdiv.log (ne_of_gt (div_pos hs ht.1))
      have hsq : HasDerivAt (fun s ↦ s ^ 2 / 6) (t / 3) t := by
        convert (hasDerivAt_pow 2 t).div_const 6 using 1; ring
      have hg : HasDerivAt g
          (((Real.cos t * t - Real.sin t * 1) / t ^ 2) / (Real.sin t / t) + t / 3) t :=
        hlog.add hsq
      rw [hg.deriv, show ((Real.cos t * t - Real.sin t * 1) / t ^ 2) / (Real.sin t / t) + t / 3 =
          -((1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t) / (t * Real.sin t) by
        field_simp [ne_of_gt ht.1, ne_of_gt hs]; ring]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [haux t ⟨ht.1.le, ht.2.le⟩])
        (mul_pos ht.1 hs).le
  have hgle : g b ≤ g a := hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab
  have hpos_b : 0 < Real.sin b / b := div_pos (hsin_pos b ⟨ha.trans_le hab, hb⟩) (ha.trans_le hab)
  have hpos_a : 0 < Real.sin a / a := div_pos (hsin_pos a ⟨ha, hab.trans hb⟩) ha
  have hexp := Real.exp_le_exp.mpr (by dsimp only [g] at hgle; linarith :
    Real.log (Real.sin b / b) ≤ Real.log (Real.sin a / a) + (-(b ^ 2 - a ^ 2) / 6))
  rwa [Real.exp_log hpos_b, Real.exp_add, Real.exp_log hpos_a] at hexp

private lemma choose_three_mul_lower {s : ℕ} (hs : 1 ≤ s) :
    (27 / 4 : ℝ) ^ s / (4 * (s : ℝ)) ≤ ((3 * s).choose s : ℝ) := by
  let T : ℕ → ℝ := fun j ↦ ((3 * s).choose j : ℝ) * (1 / 2 : ℝ) ^ j
  have hstep (j : ℕ) : 2 * ((j + 1 : ℕ) : ℝ) * T (j + 1) = ((3 * s - j : ℕ) : ℝ) * T j := by
    have hnat : ((3 * s).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((3 * s).choose j : ℝ) * ((3 * s - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq (3 * s) j
    dsimp only [T]; rw [pow_succ]; linear_combination (1 / 2 : ℝ) ^ j * hnat
  have hinc : ∀ j < s, T j ≤ T (j + 1) := fun j hj ↦ le_of_mul_le_mul_left (by
    rw [hstep j]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 * (j + 1) ≤ 3 * s - j)) (by dsimp only [T]; positivity))
    (by positivity : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ))
  have hdec : ∀ j, s ≤ j → T (j + 1) ≤ T j := fun j hj ↦ le_of_mul_le_mul_left (by
    rw [hstep j]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 3 * s - j ≤ 2 * (j + 1))) (by dsimp only [T]; positivity))
    (by positivity : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ))
  have hleft : ∀ k j, j + k = s → T j ≤ T s := fun k ↦ by
    induction k with
    | zero => intro j hj; rw [Nat.add_zero] at hj; rw [hj]
    | succ k ih => intro j hj; exact (hinc j (by omega)).trans (ih (j + 1) (by omega))
  have hright : ∀ k, T (s + k) ≤ T s := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact (hdec (s + k) (by omega)).trans ih
  have hbinom : (3 / 2 : ℝ) ^ (3 * s) = ∑ j ∈ Finset.range (3 * s + 1), T j := by
    have h := add_pow (1 / 2 : ℝ) (1 : ℝ) (3 * s)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
    rw [h]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [T]; rw [one_pow, mul_one, mul_comm]
  have hsum_le : (3 / 2 : ℝ) ^ (3 * s) ≤ ((3 * s + 1 : ℕ) : ℝ) * T s := by
    rw [hbinom]
    calc ∑ j ∈ Finset.range (3 * s + 1), T j
        ≤ ∑ _j ∈ Finset.range (3 * s + 1), T s := Finset.sum_le_sum fun j _ ↦ by
            rcases le_or_gt j s with hjs | hjs
            · exact hleft (s - j) j (by omega)
            · rw [show j = s + (j - s) by omega]; exact hright (j - s)
      _ = ((3 * s + 1 : ℕ) : ℝ) * T s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4s : ((3 * s + 1 : ℕ) : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast (by omega : 3 * s + 1 ≤ 4 * s)
  have hpow_eq : (3 / 2 : ℝ) ^ (3 * s) * (2 : ℝ) ^ s = (27 / 4 : ℝ) ^ s := by
    rw [pow_mul, ← mul_pow]; norm_num
  have hTs_eq : T s * (2 : ℝ) ^ s = ((3 * s).choose s : ℝ) := by
    dsimp only [T]; rw [mul_assoc, ← mul_pow]; norm_num
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (s : ℝ))]
  calc (27 / 4 : ℝ) ^ s = (3 / 2 : ℝ) ^ (3 * s) * (2 : ℝ) ^ s := hpow_eq.symm
    _ ≤ (4 * (s : ℝ) * T s) * (2 : ℝ) ^ s := by gcongr; exact hsum_le.trans (by gcongr)
    _ = ((3 * s).choose s : ℝ) * (4 * (s : ℝ)) := by rw [← hTs_eq]; ring

/-! ### Part 2: Unit-circle evaluations, sine products, and Fourier cosine integral -/

private lemma prod_ratio_Icc_eq_choose (a j : ℕ) :
    ∏ i ∈ Finset.Icc 1 j, (((a + i : ℕ) : ℝ) / (i : ℝ)) = ((a + j).choose j : ℝ) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih]
    have hnat : ((a + k).choose k : ℝ) * ((a + (k + 1) : ℕ) : ℝ) =
        ((a + (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_mul_succ_eq (a + k) k).trans
        (Nat.choose_succ_right_eq (a + k + 1) k).symm
    rw [mul_div_assoc', div_eq_iff (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]; exact hnat

private lemma one_sub_exp_mul_I (θ : ℝ) :
    1 - Complex.exp (θ * Complex.I) =
      (-2 * Complex.I) * Complex.exp ((θ / 2) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  have hsin : (Real.sin (θ / 2) : ℂ) =
      (Complex.exp ((θ / 2) * Complex.I) - Complex.exp (-(θ / 2) * Complex.I)) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  have hmul : Complex.exp ((θ / 2) * Complex.I) * Complex.exp ((θ / 2) * Complex.I) =
      Complex.exp (θ * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp ((θ / 2) * Complex.I) * Complex.exp (-(θ / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hsin, ← hmul, ← hinv]
  field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring

private lemma norm_exp_ofReal_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp_mul_I, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma prod_one_sub_exp_mul_I (d m : ℕ) (θ : ℝ) :
    ∏ i ∈ Finset.Icc 1 d, (1 - Complex.exp ((m + i : ℕ) * ((θ : ℂ) * Complex.I))) =
      (-2 * Complex.I) ^ d *
        Complex.exp (((∑ i ∈ Finset.Icc 1 d, ((m + i : ℕ) : ℝ)) * θ / 2 : ℂ) * Complex.I) *
        ((∏ i ∈ Finset.Icc 1 d, Real.sin (((m + i : ℕ) : ℝ) * θ / 2) : ℝ) : ℂ) := by
  have hterm (i : ℕ) :
      1 - Complex.exp ((m + i : ℕ) * ((θ : ℂ) * Complex.I)) =
        (-2 * Complex.I) * Complex.exp (((((m + i : ℕ) : ℝ) * θ / 2 : ℝ) : ℂ) * Complex.I) *
          (Real.sin (((m + i : ℕ) : ℝ) * θ / 2) : ℂ) := by
    have h1 := one_sub_exp_mul_I (((m + i : ℕ) : ℝ) * θ)
    rw [show ((((m + i : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I =
        (m + i : ℕ) * ((θ : ℂ) * Complex.I) by push_cast; ring] at h1
    rwa [show ((((m + i : ℕ) : ℝ) * θ / 2 : ℝ) : ℂ) * Complex.I =
        ((((m + i : ℕ) : ℝ) * θ : ℝ) : ℂ) / 2 * Complex.I by push_cast; ring]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Complex.exp_sum, Complex.ofReal_prod]
  congr 2; rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring

private lemma qBinom_exp_mul_sin_prod (d m : ℕ) (θ : ℝ) :
    QAnalogue.qBinom (Complex.exp ((θ : ℂ) * Complex.I)) (d + m) d *
        ((-2 * Complex.I) ^ d *
          Complex.exp (((∑ i ∈ Finset.Icc 1 d, (i : ℝ)) * θ / 2 : ℂ) * Complex.I) *
          ((∏ i ∈ Finset.Icc 1 d, Real.sin ((i : ℝ) * θ / 2) : ℝ) : ℂ)) =
      (-2 * Complex.I) ^ d *
        Complex.exp (((∑ i ∈ Finset.Icc 1 d, ((m + i : ℕ) : ℝ)) * θ / 2 : ℂ) * Complex.I) *
        ((∏ i ∈ Finset.Icc 1 d, Real.sin (((m + i : ℕ) : ℝ) * θ / 2) : ℝ) : ℂ) := by
  have heval := congrArg (Polynomial.eval (Complex.exp ((θ : ℂ) * Complex.I)))
    (PaperLib.RepresentationTheory.SymmetricGroup.polyQBinom_mul_prod_one_sub_X_pow ℂ d m)
  simp only [Polynomial.eval_mul, QAnalogue.eval_polyQBinom, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_nat_mul] at heval
  have hL := prod_one_sub_exp_mul_I d 0 θ; simp only [zero_add] at hL
  rwa [hL, prod_one_sub_exp_mul_I d m θ] at heval

private lemma qBinom_halfSquare_exp_prod_eq_sin_prod (s : ℕ) {t : ℝ}
    (hsin : ∀ j ∈ Finset.Icc 1 s, Real.sin ((j : ℝ) * t / 2) ≠ 0) :
    QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s *
        Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I) =
      ((∏ j ∈ Finset.Icc 1 s,
        Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ) := by
  have heval := qBinom_exp_mul_sin_prod s (2 * s) t
  rw [show s + 2 * s = 3 * s by omega] at heval
  have hsum_diff : (∑ j ∈ Finset.Icc 1 s, ((2 * s + j : ℕ) : ℝ)) -
      (∑ j ∈ Finset.Icc 1 s, (j : ℝ)) = 2 * (s : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib,
      show ∑ j ∈ Finset.Icc 1 s, (((2 * s + j : ℕ) : ℝ) - (j : ℝ)) =
          ∑ _j ∈ Finset.Icc 1 s, (2 * (s : ℝ)) from
        Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hexp_ratio :
      Complex.exp (((∑ j ∈ Finset.Icc 1 s, ((2 * s + j : ℕ) : ℝ)) * t / 2 : ℂ) * Complex.I) *
          Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I) =
        Complex.exp (((∑ j ∈ Finset.Icc 1 s, (j : ℝ)) * t / 2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    have hdiffC : ((∑ j ∈ Finset.Icc 1 s, ((2 * s + j : ℕ) : ℝ) : ℝ) : ℂ) -
        ((∑ j ∈ Finset.Icc 1 s, (j : ℝ) : ℝ) : ℂ) = 2 * (s : ℂ) ^ 2 := by
      exact_mod_cast hsum_diff
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast] at hdiffC ⊢
    linear_combination (t / 2 * Complex.I) * hdiffC
  have hdiv :
      ((∏ j ∈ Finset.Icc 1 s,
          Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ) *
          ((∏ j ∈ Finset.Icc 1 s, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ) =
        ((∏ j ∈ Finset.Icc 1 s, Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ div_mul_cancel₀ _ (hsin j hj)
  have hne : ((-2 * Complex.I : ℂ) ^ s *
      Complex.exp (((∑ j ∈ Finset.Icc 1 s, (j : ℝ)) * t / 2 : ℂ) * Complex.I) *
      ((∏ j ∈ Finset.Icc 1 s, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero s (mul_ne_zero (by norm_num) Complex.I_ne_zero))
      (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hsin))
  apply mul_right_cancel₀ hne
  calc _ = (QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s *
            ((-2 * Complex.I) ^ s *
              Complex.exp (((∑ j ∈ Finset.Icc 1 s, (j : ℝ)) * t / 2 : ℂ) * Complex.I) *
              ((∏ j ∈ Finset.Icc 1 s, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ))) *
            Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I) := by ring
    _ = ((-2 * Complex.I) ^ s *
          (Complex.exp (((∑ j ∈ Finset.Icc 1 s, ((2 * s + j : ℕ) : ℝ)) * t / 2 : ℂ) *
              Complex.I) *
            Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I))) *
          ((∏ j ∈ Finset.Icc 1 s, Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) : ℝ) : ℂ) := by
        rw [heval]; ring
    _ = _ := by rw [hexp_ratio, ← hdiv]; ring

private noncomputable def halfSquareChar (s : ℕ) (t : ℝ) : ℝ :=
  (QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s *
    Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I)).re

private lemma halfSquareChar_eq_sum_cos (s : ℕ) (t : ℝ) :
    halfSquareChar s t =
      ∑ r ∈ Finset.range (2 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) s : ℝ) * Real.cos (((r : ℝ) - (s ^ 2 : ℝ)) * t) := by
  unfold halfSquareChar
  have hpoly : QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s =
      ∑ r ∈ Finset.range (2 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) s : ℂ) * Complex.exp (((r : ℝ) * t : ℂ) * Complex.I) := by
    have h1 := sum_pow_card_boxDiagram (Complex.exp ((t : ℂ) * Complex.I)) s (2 * s)
    rw [show s + 2 * s = 3 * s by omega] at h1
    rw [← h1, ← Finset.sum_fiberwise_of_maps_to
      (g := fun lam : BoxDiagram s (2 * s) ↦ lam.1.card) (t := Finset.range (2 * s ^ 2 + 1))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_congr rfl fun lam hlam ↦ by rw [(Finset.mem_filter.mp hlam).2],
        Finset.sum_const, nsmul_eq_mul, ← boxPartitionCount_eq_card_filter,
        ← boxPartitionCount_comm r (2 * s) s, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    · intro lam _; rw [Finset.mem_range]; have := lam.card_add_card_dual; nlinarith
  rw [hpoly, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add,
    show (((r : ℝ) * t : ℂ) * Complex.I + -((s ^ 2 : ℝ) * t : ℂ) * Complex.I) =
      ((((r : ℝ) - (s ^ 2 : ℝ)) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, add_zero]

private lemma continuous_halfSquareChar (s : ℕ) : Continuous (halfSquareChar s) := by
  rw [show halfSquareChar s = fun t ↦ ∑ r ∈ Finset.range (2 * s ^ 2 + 1),
      (boxPartitionCount r (2 * s) s : ℝ) * Real.cos (((r : ℝ) - (s ^ 2 : ℝ)) * t) from
    funext (halfSquareChar_eq_sum_cos s)]
  exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

private lemma abs_halfSquareChar_le_norm (s : ℕ) (t : ℝ) :
    |halfSquareChar s t| ≤
      ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s‖ := by
  unfold halfSquareChar
  calc _ ≤ ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s *
            Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    _ = ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s‖ *
          ‖Complex.exp (-((s ^ 2 : ℝ) * t : ℂ) * Complex.I)‖ := norm_mul _ _
    _ = ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (3 * s) s‖ := by
        have h1 := norm_exp_ofReal_mul_I (-((s : ℝ) ^ 2 * t))
        push_cast at h1
        rw [show -(((s : ℝ) ^ 2 : ℝ) * t : ℂ) * Complex.I =
            -((s : ℂ) ^ 2 * (t : ℂ)) * Complex.I by push_cast; ring, h1, mul_one]

private lemma integral_cos_mul_one_sub_cos_zero_pi (k : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) * (1 - Real.cos t) =
      if k = 0 then Real.pi else if k = 1 ∨ k = -1 then -(Real.pi / 2) else 0 := by
  have hint0 (m : ℤ) :
      ∫ t in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * t) = if m = 0 then Real.pi else 0 := by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right hm]
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * x) / (m : ℝ)) (Real.cos ((m : ℝ) * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun x ↦ (m : ℝ) * x) (m : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (m : ℝ)
        have h1 : HasDerivAt (fun x ↦ Real.sin ((m : ℝ) * x) / (m : ℝ))
            (Real.cos ((m : ℝ) * t) * (m : ℝ) / (m : ℝ)) t :=
          ((Real.hasDerivAt_sin ((m : ℝ) * t)).comp t hlin).div_const (m : ℝ)
        convert h1 using 1; field_simp [hmR]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable
        (by fun_prop) 0 Real.pi)]
      simp [Real.sin_int_mul_pi]
  have htrig : ∀ t : ℝ, Real.cos ((k : ℝ) * t) * (1 - Real.cos t) =
      Real.cos ((k : ℝ) * t) - (1 / 2) * Real.cos (((k + 1 : ℤ) : ℝ) * t) -
        (1 / 2) * Real.cos (((k - 1 : ℤ) : ℝ) * t) := fun t ↦ by
    have hadd := Real.cos_add ((k : ℝ) * t) t
    have hsub := Real.cos_sub ((k : ℝ) * t) t
    rw [show (k : ℝ) * t + t = ((k + 1 : ℤ) : ℝ) * t by push_cast; ring] at hadd
    rw [show (k : ℝ) * t - t = ((k - 1 : ℤ) : ℝ) * t by push_cast; ring] at hsub
    linarith
  have hc (m : ℤ) : IntervalIntegrable (fun t ↦ Real.cos ((m : ℝ) * t))
      MeasureTheory.volume 0 Real.pi := Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  simp_rw [htrig]
  rw [intervalIntegral.integral_sub ((hc k).sub ((hc (k + 1)).const_mul _))
      ((hc (k - 1)).const_mul _),
    intervalIntegral.integral_sub (hc k) ((hc (k + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint0 k, hint0 (k + 1), hint0 (k - 1)]
  split_ifs <;> simp_all <;> try omega
  all_goals ring

private lemma integral_halfSquareChar_mul_one_sub_cos {s : ℕ} (hs : 1 ≤ s) :
    (1 / Real.pi) *
        ∫ t in (0 : ℝ)..Real.pi, halfSquareChar s t * (1 - Real.cos t) =
      (boxPartitionCount (s ^ 2) (2 * s) s : ℝ) -
        (boxPartitionCount (s ^ 2 - 1) (2 * s) s : ℝ) := by
  have heq : ∀ t : ℝ, halfSquareChar s t * (1 - Real.cos t) =
      ∑ r ∈ Finset.range (2 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) s : ℝ) *
          (Real.cos ((((r : ℤ) - (s ^ 2 : ℤ) : ℤ) : ℝ) * t) * (1 - Real.cos t)) := fun t ↦ by
    rw [halfSquareChar_eq_sum_cos, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc]; congr 3; push_cast; ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_one_sub_cos_zero_pi]
    set M : ℕ := s ^ 2
    have hMpos : 1 ≤ M := by dsimp only [M]; nlinarith
    have h2s : 2 * s * s = 2 * M := by dsimp only [M]; ring
    have hsymm : boxPartitionCount (M + 1) (2 * s) s = boxPartitionCount (M - 1) (2 * s) s := by
      have h := boxPartitionCount_sub_mul (M - 1) (2 * s) s (by omega)
      rwa [show 2 * s * s - (M - 1) = M + 1 by omega] at h
    have hterm : ∀ r ∈ Finset.range (2 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) s : ℝ) *
            (if (r : ℤ) - (M : ℤ) = 0 then Real.pi
             else if (r : ℤ) - (M : ℤ) = 1 ∨ (r : ℤ) - (M : ℤ) = -1 then -(Real.pi / 2)
             else 0) =
          (if r = M then (boxPartitionCount r (2 * s) s : ℝ) * Real.pi else 0) +
          (if r = M - 1 then (boxPartitionCount r (2 * s) s : ℝ) * -(Real.pi / 2) else 0) +
          (if r = M + 1 then (boxPartitionCount r (2 * s) s : ℝ) * -(Real.pi / 2) else 0) := by
      intro r _; by_cases h0 : r = M
      · subst h0; simp [show M ≠ M - 1 by omega]
      · by_cases h1 : r = M - 1
        · subst h1; simp [show ((M - 1 : ℕ) : ℤ) - (M : ℤ) = -1 by omega,
            show M - 1 ≠ M by omega, show M - 1 ≠ M + 1 by omega]
        · by_cases h2 : r = M + 1
          · subst h2; simp [show M + 1 ≠ M - 1 by omega]
          · simp [h0, h1, h2, show (r : ℤ) - (M : ℤ) ≠ 0 by omega,
              show ¬((r : ℤ) - (M : ℤ) = 1 ∨ (r : ℤ) - (M : ℤ) = -1) by omega]
    have hM_cast : ((s : ℤ) ^ 2 : ℤ) = (M : ℤ) := by dsimp only [M]; push_cast; rfl
    simp_rw [hM_cast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      show 2 * s ^ 2 + 1 = 2 * M + 1 by dsimp only [M]]
    simp only [Finset.sum_ite_eq', Finset.mem_range, show M < 2 * M + 1 by omega,
      show M - 1 < 2 * M + 1 by omega, show M + 1 < 2 * M + 1 by omega, ↓reduceIte, hsymm]
    field_simp [Real.pi_pos.ne']; ring
  · intro _ _; exact Continuous.intervalIntegrable (by fun_prop) 0 Real.pi

/-! ### Part 3: Sine product positivity and main-peak lower bound -/

private lemma halfSquareChar_eq_sin_prod {s : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.pi / (3 * s)) :
    halfSquareChar s t =
      ∏ j ∈ Finset.Icc 1 s,
        Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) := by
  have hsin : ∀ j ∈ Finset.Icc 1 s, Real.sin ((j : ℝ) * t / 2) ≠ 0 := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjt : (j : ℝ) * t ≤ Real.pi / 3 :=
      calc (j : ℝ) * t ≤ (s : ℝ) * (Real.pi / (3 * (s : ℝ))) := by gcongr
        _ = Real.pi / 3 := by field_simp [hsne]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hre := congrArg Complex.re (qBinom_halfSquare_exp_prod_eq_sin_prod s hsin)
  rw [Complex.ofReal_re] at hre
  unfold halfSquareChar; exact hre

private lemma halfSquareChar_nonneg {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / (3 * s)) :
    0 ≤ halfSquareChar s t := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · unfold halfSquareChar; simp [QAnalogue.qBinom_one_left]
  · rw [halfSquareChar_eq_sin_prod htpos ht1]
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hsne : (s : ℝ) ≠ 0 := by positivity
    have hden : 0 < Real.sin ((j : ℝ) * t / 2) := by
      have hjt : (j : ℝ) * t ≤ Real.pi / 3 :=
        calc (j : ℝ) * t ≤ (s : ℝ) * (Real.pi / (3 * (s : ℝ))) := by gcongr
          _ = Real.pi / 3 := by field_simp [hsne]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hnum : 0 ≤ Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hjle : ((2 * s + j : ℕ) : ℝ) ≤ 3 * s := by
        exact_mod_cast (show 2 * s + j ≤ 3 * s by omega)
      calc ((2 * s + j : ℕ) : ℝ) * t / 2 ≤ (3 * s : ℝ) * (Real.pi / (3 * s)) / 2 := by gcongr
        _ = Real.pi / 2 := by field_simp [hsne]
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    exact div_nonneg hnum hden.le

private lemma halfSquareChar_peak_lower {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / (2 * ((3 * s : ℝ) ^ (2 : ℕ)))) :
    ((3 * s).choose s : ℝ) * Real.exp (-1) ≤ halfSquareChar s t := by
  set N : ℕ := 3 * s
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by positivity
  have hNcast : (N : ℝ) = 3 * (s : ℝ) := by push_cast [N]; rfl
  have ht_pi : t ≤ Real.pi / (3 * s) := by
    have h1 : 1 / (2 * (N : ℝ) ^ (2 : ℕ)) ≤ Real.pi / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith [Real.pi_gt_three]
    rw [← hNcast] at ht1 ⊢; exact ht1.trans h1
  have ht1N : t ≤ 1 / (2 * (N : ℝ) ^ (2 : ℕ)) := by rwa [← hNcast] at ht1
  rw [halfSquareChar_eq_sin_prod ht0 ht_pi]
  have hbound : ∀ j ∈ Finset.Icc 1 s,
      (((2 * s + j : ℕ) : ℝ) / (j : ℝ)) * Real.exp (-((((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2)) ≤
        Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ s := (Finset.mem_Icc.mp hj).2
    have hNj : ((2 * s + j : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 2 * s + j ≤ N by omega)
    have hx_pos : 0 < ((2 * s + j : ℕ) : ℝ) * t / 2 := by positivity
    have hx_le1 : ((2 * s + j : ℕ) : ℝ) * t / 2 ≤ 1 :=
      calc ((2 * s + j : ℕ) : ℝ) * t / 2
          ≤ (N : ℝ) * (1 / (2 * (N : ℝ) ^ (2 : ℕ))) / 2 := by gcongr
        _ = 1 / (4 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hnum := (mul_le_mul_of_nonneg_left (exp_neg_sq_le_cos hx_pos.le hx_le1) hx_pos.le).trans
      (mul_cos_le_sin hx_pos.le (by linarith [Real.pi_gt_three]))
    have hy_pos : 0 < (j : ℝ) * t / 2 := by positivity
    have hden_pos : 0 < Real.sin ((j : ℝ) * t / 2) := by
      have hy_le : (j : ℝ) * t / 2 ≤ ((2 * s + j : ℕ) : ℝ) * t / 2 := by
        gcongr; exact_mod_cast Nat.le_add_left j (2 * s)
      exact Real.sin_pos_of_pos_of_lt_pi hy_pos (by linarith [Real.pi_gt_three])
    calc (((2 * s + j : ℕ) : ℝ) / (j : ℝ)) *
          Real.exp (-((((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2))
        = (((2 * s + j : ℕ) : ℝ) * t / 2 *
            Real.exp (-((((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2))) / ((j : ℝ) * t / 2) := by
          have hjpos : (0 : ℝ) < j := by positivity
          field_simp [hjpos.ne', ht0.ne']
      _ ≤ Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) :=
          div_le_div₀ (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])).le
            hnum hden_pos (Real.sin_lt hy_pos).le
  have hprod_le := Finset.prod_le_prod₀
    (f := fun j ↦ (((2 * s + j : ℕ) : ℝ) / (j : ℝ)) *
      Real.exp (-((((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2)))
    (fun _ _ ↦ by positivity) hbound
  have hch := prod_ratio_Icc_eq_choose (2 * s) s
  rw [show 2 * s + s = 3 * s by omega] at hch
  rw [Finset.prod_mul_distrib, hch, ← Real.exp_sum] at hprod_le
  refine le_trans ?_ hprod_le
  gcongr
  have hsum_le : ∑ j ∈ Finset.Icc 1 s, (((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2 ≤ 1 := by
    calc ∑ j ∈ Finset.Icc 1 s, (((2 * s + j : ℕ) : ℝ) * t / 2) ^ 2
        ≤ ∑ _j ∈ Finset.Icc 1 s, ((1 : ℝ) / (4 * (N : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ by
            have hNj : ((2 * s + j : ℕ) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (show 2 * s + j ≤ N by have := (Finset.mem_Icc.mp hj).2; omega)
            have h1 : ((2 * s + j : ℕ) : ℝ) * t / 2 ≤ 1 / (4 * (N : ℝ)) := by
              calc ((2 * s + j : ℕ) : ℝ) * t / 2
                  ≤ (N : ℝ) * (1 / (2 * (N : ℝ) ^ (2 : ℕ))) / 2 := by gcongr
                _ = 1 / (4 * (N : ℝ)) := by field_simp [hNpos.ne']; ring
            exact pow_le_pow_left₀ (by positivity) h1 2
      _ = (s : ℝ) / (16 * (N : ℝ) ^ (2 : ℕ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have _ : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show s ≤ N by omega)
          nlinarith
  rw [Finset.sum_neg_distrib]; linarith

private lemma main_peak_integral_lower {s : ℕ} (hs : 1 ≤ s) :
    (1 / (933120 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) ≤
      (1 / Real.pi) *
        ∫ t in (0 : ℝ)..(Real.pi / (3 * s)), halfSquareChar s t * (1 - Real.cos t) := by
  set N : ℕ := 3 * s
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by positivity
  have hspos : (0 : ℝ) < s := by positivity
  set a : ℝ := 1 / (4 * (N : ℝ) ^ (2 : ℕ))
  set b : ℝ := 1 / (2 * (N : ℝ) ^ (2 : ℕ))
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hNpos]
  have hb_pi : b ≤ Real.pi / N := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith [Real.pi_gt_three]
  have hcont : Continuous (fun t ↦ halfSquareChar s t * (1 - Real.cos t)) :=
    (continuous_halfSquareChar s).mul (continuous_const.sub Real.continuous_cos)
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / N),
      0 ≤ halfSquareChar s t * (1 - Real.cos t) := fun t ht ↦
    mul_nonneg (halfSquareChar_nonneg hs ht.1 (by simpa [N] using ht.2))
      (by linarith [Real.cos_le_one t])
  have hmono_int :
      ∫ t in a..b, halfSquareChar s t * (1 - Real.cos t) ≤
        ∫ t in (0 : ℝ)..(Real.pi / N), halfSquareChar s t * (1 - Real.cos t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) b (Real.pi / N))
    have hi1 : 0 ≤ ∫ t in (0 : ℝ)..a, halfSquareChar s t * (1 - Real.cos t) :=
      intervalIntegral.integral_nonneg ha_pos.le fun t ht ↦
        hnonneg t ⟨ht.1, ht.2.trans (hab.trans hb_pi)⟩
    have hi2 : 0 ≤ ∫ t in b..(Real.pi / N), halfSquareChar s t * (1 - Real.cos t) :=
      intervalIntegral.integral_nonneg hb_pi fun t ht ↦
        hnonneg t ⟨ha_pos.le.trans (hab.trans ht.1), ht.2⟩
    linarith
  have hpoint : ∀ t ∈ Set.Icc a b,
      ((3 * s).choose s : ℝ) * Real.exp (-1) * (a ^ 2 / 5) ≤
        halfSquareChar s t * (1 - Real.cos t) := fun t ht ↦ by
    have htpos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hchar := halfSquareChar_peak_lower hs htpos (by simpa [N, b] using ht.2)
    have ht_half : t ≤ Real.pi / 2 :=
      (ht.2.trans hb_pi).trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        (by linarith))
    have hcos : a ^ 2 / 5 ≤ 1 - Real.cos t :=
      (by gcongr; exact ht.1 : a ^ 2 / 5 ≤ t ^ 2 / 5).trans
        (sq_div_five_le_one_sub_cos htpos.le ht_half)
    have hchar_nn : 0 ≤ halfSquareChar s t :=
      halfSquareChar_nonneg hs htpos.le (by simpa [N] using ht.2.trans hb_pi)
    exact mul_le_mul hchar hcos (by positivity) hchar_nn
  have hlow_int :
      (b - a) * (((3 * s).choose s : ℝ) * Real.exp (-1) * (a ^ 2 / 5)) ≤
        ∫ t in a..b, halfSquareChar s t * (1 - Real.cos t) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b) hpoint
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  have hchoose := choose_three_mul_lower hs
  have hN_eq : (N : ℝ) = 3 * (s : ℝ) := by push_cast [N]; rfl
  have hba : b - a = 1 / (36 * (s : ℝ) ^ (2 : ℕ)) := by
    dsimp only [a, b]; rw [hN_eq]; field_simp [hspos.ne']; ring
  have ha_eq : a = 1 / (36 * (s : ℝ) ^ (2 : ℕ)) := by dsimp only [a]; rw [hN_eq]; ring
  have h1 : (b - a) * (((27 / 4 : ℝ) ^ s / (4 * (s : ℝ))) * Real.exp (-1) * (a ^ 2 / 5)) =
      (1 / (933120 * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
    rw [hba, ha_eq, Real.exp_neg]; field_simp [hspos.ne', (Real.exp_pos 1).ne']; ring
  have hfinal :
      (1 / (933120 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) ≤
        (1 / Real.pi) *
          ∫ t in (0 : ℝ)..(Real.pi / N), halfSquareChar s t * (1 - Real.cos t) :=
    calc _ = (1 / Real.pi) *
            ((1 / (933120 * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ))) := by ring
      _ = (1 / Real.pi) *
            ((b - a) * (((27 / 4 : ℝ) ^ s / (4 * (s : ℝ))) * Real.exp (-1) * (a ^ 2 / 5))) := by
            rw [h1]
      _ ≤ (1 / Real.pi) *
            ((b - a) * (((3 * s).choose s : ℝ) * Real.exp (-1) * (a ^ 2 / 5))) := by gcongr
      _ ≤ _ := by gcongr; exact hlow_int.trans hmono_int
  simpa [N] using hfinal

/-! ### Part 4: Tail upper bound via weighted $q$-Chu--Vandermonde and Chernoff estimate -/

private noncomputable def weightedQBinomNormSum (w : ℝ) (m : ℕ) (q : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), w ^ j * ‖QAnalogue.qBinom q m j‖

private lemma weightedQBinomNormSum_nonneg {w : ℝ} (hw : 0 ≤ w) (m : ℕ) (q : ℂ) :
    0 ≤ weightedQBinomNormSum w m q :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hw _) (norm_nonneg _)

private lemma norm_qBinom_le_weighted {w : ℝ} (hw : 0 < w) {m k : ℕ} (hk : k ≤ m) (q : ℂ) :
    ‖QAnalogue.qBinom q m k‖ ≤ w⁻¹ ^ k * weightedQBinomNormSum w m q := by
  have hmem := Finset.single_le_sum
    (f := fun j ↦ w ^ j * ‖QAnalogue.qBinom q m j‖)
    (fun j _ ↦ mul_nonneg (pow_nonneg hw.le j) (norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hmul := mul_le_mul_of_nonneg_left hmem (pow_nonneg (inv_nonneg.mpr hw.le) k)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hw.ne', one_pow, one_mul] at hmul

private lemma weightedQBinomNormSum_add_le {w : ℝ} (hw : 0 ≤ w) {q : ℂ} (hq : ‖q‖ = 1)
    (m n : ℕ) :
    weightedQBinomNormSum w (m + n) q ≤
      weightedQBinomNormSum w m q * weightedQBinomNormSum w n q := by
  unfold weightedQBinomNormSum
  calc ∑ k ∈ Finset.range (m + n + 1), w ^ k * ‖QAnalogue.qBinom q (m + n) k‖
      ≤ ∑ k ∈ Finset.range (m + n + 1), ∑ j ∈ Finset.range (k + 1),
          (w ^ j * ‖QAnalogue.qBinom q m j‖) *
            (w ^ (k - j) * ‖QAnalogue.qBinom q n (k - j)‖) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [PaperLib.QAnalogue.qBinom_add_eq_sum]
        have h1 : ‖∑ j ∈ Finset.range (k + 1),
              q ^ ((k - j) * (m - j)) * QAnalogue.qBinom q m j *
                QAnalogue.qBinom q n (k - j)‖ ≤
            ∑ j ∈ Finset.range (k + 1), ‖QAnalogue.qBinom q m j‖ * ‖QAnalogue.qBinom q n (k - j)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            simp only [norm_mul, norm_pow, hq, one_pow, one_mul, le_rfl])
        have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hw k)
        rw [Finset.mul_sum] at h2
        refine h2.trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show w ^ k = w ^ j * w ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjle]]; ring
    _ = (∑ j ∈ Finset.range (m + 1), w ^ j * ‖QAnalogue.qBinom q m j‖) *
          (∑ l ∈ Finset.range (n + 1), w ^ l * ‖QAnalogue.qBinom q n l‖) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product', Finset.sum_sigma']
        let S := ((Finset.range (m + n + 1)).sigma (fun k ↦ Finset.range (k + 1))).filter
          (fun p ↦ p.2 ≤ m ∧ p.1 - p.2 ≤ n)
        have hzero :
            ∑ p ∈ (Finset.range (m + n + 1)).sigma (fun k ↦ Finset.range (k + 1)),
                (w ^ p.2 * ‖QAnalogue.qBinom q m p.2‖) *
                  (w ^ (p.1 - p.2) * ‖QAnalogue.qBinom q n (p.1 - p.2)‖) =
              ∑ p ∈ S, (w ^ p.2 * ‖QAnalogue.qBinom q m p.2‖) *
                (w ^ (p.1 - p.2) * ‖QAnalogue.qBinom q n (p.1 - p.2)‖) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpS hp ↦ ?_
          rcases not_and_or.mp (fun hc ↦ hp (Finset.mem_filter.mpr ⟨hpS, hc⟩)) with h1 | h2
          · rw [QAnalogue.qBinom_eq_zero_of_lt q (not_le.mp h1), norm_zero, mul_zero, zero_mul]
          · rw [QAnalogue.qBinom_eq_zero_of_lt q (not_le.mp h2), norm_zero, mul_zero, mul_zero]
        rw [hzero]
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
          (fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have hle₁ : p₁.2 ≤ p₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2)
            have hle₂ : p₂.2 ≤ p₂.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp
              (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2)
            have h1 : p₁.2 = p₂.2 := congrArg Prod.fst heq
            have h2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (heq_of_eq h1))
          (fun ab hab ↦ by
            rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
            have ha' : ab.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hb' : ab.2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
            refine ⟨⟨ab.1 + ab.2, ab.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
              ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (by dsimp only; omega)⟩,
              ⟨ha', by dsimp only; omega⟩⟩, ?_⟩
            exact Prod.ext rfl (by dsimp only; omega))
          (fun _ _ ↦ rfl)

private lemma weightedQBinomNormSum_mul_add_le {q : ℂ} (hq : ‖q‖ = 1) (d r rem : ℕ) :
    weightedQBinomNormSum (1 / 2) (d * r + rem) q ≤
      (3 / 2 : ℝ) ^ rem * (weightedQBinomNormSum (1 / 2) r q) ^ d := by
  have hw0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmul :
      weightedQBinomNormSum (1 / 2) (d * r) q ≤ (weightedQBinomNormSum (1 / 2) r q) ^ d := by
    induction d with
    | zero => unfold weightedQBinomNormSum; simp
    | succ d ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (weightedQBinomNormSum_add_le hw0 hq (d * r) r).trans
        (mul_le_mul_of_nonneg_right ih (weightedQBinomNormSum_nonneg hw0 r q))
  have hrem (m : ℕ) : weightedQBinomNormSum (1 / 2) (m + rem) q ≤
      (3 / 2 : ℝ) ^ rem * weightedQBinomNormSum (1 / 2) m q := by
    induction rem with
    | zero => simp
    | succ k ih =>
      have h1 : weightedQBinomNormSum (1 / 2) 1 q = 3 / 2 := by
        unfold weightedQBinomNormSum; simp [Finset.sum_range_succ]; norm_num
      rw [← Nat.add_assoc, pow_succ]
      calc _ ≤ weightedQBinomNormSum (1 / 2) (m + k) q * weightedQBinomNormSum (1 / 2) 1 q :=
            weightedQBinomNormSum_add_le hw0 hq (m + k) 1
        _ = (3 / 2 : ℝ) * weightedQBinomNormSum (1 / 2) (m + k) q := by rw [h1, mul_comm]
        _ ≤ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * weightedQBinomNormSum (1 / 2) m q) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (3 / 2 : ℝ) ^ k * (3 / 2 : ℝ) * weightedQBinomNormSum (1 / 2) m q := by ring
  exact (hrem (d * r)).trans (mul_le_mul_of_nonneg_left hmul (by positivity))

private lemma norm_qBinom_exp_le {r j : ℕ} (hj : j ≤ r) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ Real.pi / (2 * r)) :
    ‖QAnalogue.qBinom (Complex.exp ((2 * u : ℂ) * Complex.I)) r j‖ ≤
      (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hrR : (0 : ℝ) < r := by have : 0 < r := lt_of_lt_of_le hjpos hj; positivity
    have hnorm := congrArg norm (qBinom_exp_mul_sin_prod j (r - j) (2 * u))
    rw [show j + (r - j) = r by omega] at hnorm
    have harg : (2 * u : ℂ) * Complex.I = (((2 * u : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [← harg] at hnorm
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp] at hnorm
    rw [show Real.exp _ = 1 by simp, show Real.exp _ = 1 by simp] at hnorm
    have hiu_le (k : ℕ) (hk : k ≤ r) : (k : ℝ) * u ≤ Real.pi / 2 :=
      calc (k : ℝ) * u ≤ (r : ℝ) * (Real.pi / (2 * (r : ℝ))) :=
            mul_le_mul (by exact_mod_cast hk) hu1 hu0.le hrR.le
        _ = Real.pi / 2 := by field_simp [hrR.ne']
    have hsin_pos : ∀ i ∈ Finset.Icc 1 j, 0 < Real.sin ((i : ℝ) * u) := fun i hi ↦
      Real.sin_pos_of_pos_of_lt_pi (by have := (Finset.mem_Icc.mp hi).1; positivity)
        (by linarith [hiu_le i ((Finset.mem_Icc.mp hi).2.trans hj), Real.pi_pos])
    have hsin_num_pos : ∀ i ∈ Finset.Icc 1 j, 0 < Real.sin (((r - j + i : ℕ) : ℝ) * u) :=
      fun i hi ↦ Real.sin_pos_of_pos_of_lt_pi (by have := (Finset.mem_Icc.mp hi).1; positivity)
        (by have := (Finset.mem_Icc.mp hi).2; linarith [hiu_le (r - j + i) (by omega), Real.pi_pos])
    have hprod_eq :
        ‖QAnalogue.qBinom (Complex.exp ((2 * u : ℂ) * Complex.I)) r j‖ =
          ∏ i ∈ Finset.Icc 1 j,
            Real.sin (((r - j + i : ℕ) : ℝ) * u) / Real.sin ((i : ℝ) * u) := by
      have harg2 (k : ℕ) : (k : ℝ) * (2 * u) / 2 = (k : ℝ) * u := by ring
      simp_rw [harg2] at hnorm
      rw [abs_of_pos (Finset.prod_pos hsin_pos), abs_of_pos (Finset.prod_pos hsin_num_pos)] at hnorm
      have hden_pos := Finset.prod_pos hsin_pos
      rw [Finset.prod_div_distrib]
      apply mul_right_cancel₀ hden_pos.ne'
      rw [div_mul_cancel₀ _ hden_pos.ne']
      have h2ne : ‖(2 : ℂ)‖ ^ j ≠ 0 := by norm_num
      exact mul_left_cancel₀ h2ne (by linear_combination hnorm)
    rw [hprod_eq]
    have hterm_le : ∀ i ∈ Finset.Icc 1 j,
        Real.sin (((r - j + i : ℕ) : ℝ) * u) / Real.sin ((i : ℝ) * u) ≤
          (((r - j + i : ℕ) : ℝ) / (i : ℝ)) *
            Real.exp (-((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6)) := fun i hi ↦ by
      have hsd := sin_div_le_sin_div_mul_exp (by have := (Finset.mem_Icc.mp hi).1; positivity :
          0 < (i : ℝ) * u)
        (by gcongr; exact_mod_cast Nat.le_add_left i (r - j))
        (hiu_le (r - j + i) (by have := (Finset.mem_Icc.mp hi).2; omega))
      have hipos : (0 : ℝ) < i := by have := (Finset.mem_Icc.mp hi).1; positivity
      have hbpos : (0 : ℝ) < ((r - j + i : ℕ) : ℝ) * u := by
        have := (Finset.mem_Icc.mp hi).1; positivity
      have hmul := mul_le_mul_of_nonneg_left hsd hbpos.le
      rw [mul_div_cancel₀ _ hbpos.ne'] at hmul
      rw [div_le_iff₀ (hsin_pos i hi)]
      refine hmul.trans_eq ?_
      rw [show -((((r - j + i : ℕ) : ℝ) * u) ^ 2 - ((i : ℝ) * u) ^ 2) / 6 =
        -((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6) by ring]
      field_simp [hu0.ne', hipos.ne']
    have hprod_bound := Finset.prod_le_prod₀
      (fun i hi ↦ div_nonneg (hsin_num_pos i hi).le (hsin_pos i hi).le) hterm_le
    have hch := prod_ratio_Icc_eq_choose (r - j) j
    rw [Nat.sub_add_cancel hj] at hch
    rw [Finset.prod_mul_distrib, hch, ← Real.exp_sum] at hprod_bound
    have hsum_i : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]; push_cast; ring
    have hsum_diff :
        ∑ i ∈ Finset.Icc 1 j, (((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) =
          ((j * (r - j) * (r + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ (by push_cast; ring :
            ((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 =
              ((r - j : ℕ) : ℝ) ^ 2 + 2 * ((r - j : ℕ) : ℝ) * (i : ℝ)),
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_i j]
      have hr_eq : (r : ℝ) = ((r - j : ℕ) : ℝ) + (j : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hj).symm
      push_cast; rw [hr_eq]; ring
    have hsum_sq :
        ∑ i ∈ Finset.Icc 1 j, -((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6) =
          -((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6 := by
      rw [← hsum_diff, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hsum_sq] at hprod_bound

private lemma sum_choose_mul_half_pow (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j = (3 / 2 : ℝ) ^ r := by
  have h := add_pow (1 / 2 : ℝ) (1 : ℝ) r
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]

private lemma chernoff_choose_half_le {r : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range (r + 1))
    {a c : ℝ} (ha0 : 0 < a) (hc0 : 0 ≤ c) (hbnd : ∀ j ∈ S, a ^ r ≤ c ^ j) :
    ∑ j ∈ S, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤ ((1 + c / 2) / a) ^ r := by
  have hmul : a ^ r * ∑ j ∈ S, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (c / 2) ^ j := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ j ∈ S, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * c ^ j := Finset.sum_le_sum fun j hj ↦ by
            calc a ^ r * ((r.choose j : ℝ) * (1 / 2 : ℝ) ^ j)
                = (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * a ^ r := by ring
              _ ≤ (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * c ^ j :=
                  mul_le_mul_of_nonneg_left (hbnd j hj) (by positivity)
      _ = ∑ j ∈ S, (r.choose j : ℝ) * (c / 2) ^ j :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_assoc, ← mul_pow, mul_comm (1 / 2 : ℝ) c]; ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
  have hbinom : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (c / 2) ^ j = (1 + c / 2) ^ r := by
    rw [add_comm (1 : ℝ) (c / 2), add_pow (c / 2) 1 r]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [hbinom] at hmul
  rw [div_pow, le_div_iff₀ (pow_pos ha0 r), mul_comm]; exact hmul

private lemma weightedQBinomNormSum_exp_le_small {r : ℕ} (hr : 2 ≤ r) (hr90 : r ≤ 90) {u : ℝ}
    (hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2)
    (hsum_le : weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)) :
    weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hsplit :
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        (8 / 9 : ℝ) * (3 / 2 : ℝ) ^ r + (1 / 9 : ℝ) * (1 + (1 / 2 : ℝ) ^ r) := by
    have hterm_bnd : ∀ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
            Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
          (8 / 9 : ℝ) * ((r.choose j : ℝ) * (1 / 2 : ℝ) ^ j) +
            (if j = 0 then (1 / 9 : ℝ) else 0) +
            (if j = r then (1 / 9 : ℝ) * (1 / 2 : ℝ) ^ r else 0) := fun j hj ↦ by
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h0 : j = 0
      · subst h0; simp [show (0 : ℕ) ≠ r by omega]; norm_num
      · by_cases hr' : j = r
        · subst hr'; simp [h0]; linarith
        · simp only [h0, hr', ↓reduceIte, add_zero]
          have hprod_ge : r - 1 ≤ j * (r - j) := by
            have hfactor : (j - 1) * (r - j - 1) ≥ 0 := Nat.zero_le _
            zify [show 1 ≤ j by omega, show 1 ≤ r - j by omega, hjle, show 1 ≤ r by omega]
              at hfactor ⊢
            nlinarith
          have hnum_ge : (3 / 4 : ℝ) * (r : ℝ) ^ 2 ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) := by
            have hR1 : (((r - 1) * (r + 1) : ℕ) : ℝ) ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right (r + 1) hprod_ge
            have hR2 : (((r - 1) * (r + 1) : ℕ) : ℝ) = (r : ℝ) ^ 2 - 1 := by
              push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
            have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
            nlinarith
          have hexp_ge : (1 / 8 : ℝ) ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6 := by
            have h1 := mul_le_mul hnum_ge hu2_ge (by positivity) (by positivity)
            rw [show (3 / 4 : ℝ) * (r : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2) = 3 / 4 by
              field_simp [hrpos.ne']] at h1
            linarith
          have hexp_le : Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤ 8 / 9 :=
            calc Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)
                ≤ Real.exp (-(1 / 8 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
              _ ≤ (1 + (1 / 8 : ℝ))⁻¹ := exp_neg_le_inv_one_add (by norm_num)
              _ = 8 / 9 := by norm_num
          calc _ ≤ (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (8 / 9 : ℝ) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = _ := by ring
    refine (Finset.sum_le_sum hterm_bnd).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_choose_mul_half_pow, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 0 < r + 1 by omega, show r < r + 1 by omega, ↓reduceIte]
    ring
  have hhalf_le : (1 / 2 : ℝ) ^ r ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr).trans_eq (by norm_num)
  have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ r :=
    (by norm_num : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ)).trans_le
      (pow_le_pow_right₀ (by norm_num) hr)
  have hstep1 : (8 / 9 : ℝ) * (3 / 2 : ℝ) ^ r + (1 / 9 : ℝ) * (1 + (1 / 2 : ℝ) ^ r) ≤
      (77 / 81 : ℝ) * (3 / 2 : ℝ) ^ r := by linarith
  have hstep2 : (77 / 81 : ℝ) ≤ 1 + (r : ℝ) * ((9995 / 10000 : ℝ) - 1) := by
    have : (r : ℝ) ≤ 90 := by exact_mod_cast hr90
    linarith
  rw [mul_pow, mul_comm ((3 / 2 : ℝ) ^ r)]
  calc _ ≤ (77 / 81 : ℝ) * (3 / 2 : ℝ) ^ r := (hsum_le.trans hsplit).trans hstep1
    _ ≤ (1 + (r : ℝ) * ((9995 / 10000 : ℝ) - 1)) * (3 / 2 : ℝ) ^ r := by gcongr
    _ ≤ (9995 / 10000 : ℝ) ^ r * (3 / 2 : ℝ) ^ r := by
        gcongr; exact one_add_mul_sub_le_pow (by norm_num) r

private lemma weightedQBinomNormSum_exp_le_large {r : ℕ} (hr91 : 91 ≤ r) {u : ℝ}
    (hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2)
    (hsum_le : weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)) :
    weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  let M := (Finset.range (r + 1)).filter (fun j ↦ r ≤ 6 * j ∧ 6 * j ≤ 5 * r)
  let TL := (Finset.range (r + 1)).filter (fun j ↦ 6 * j < r)
  let TR := (Finset.range (r + 1)).filter (fun j ↦ 5 * r < 6 * j)
  have hterm_le_one (j : ℕ) :
      (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6 := by positivity
      linarith)) (by positivity)).trans_eq (mul_one _)
  have hdisj1 : Disjoint M TL := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [M, TL, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (M ∪ TL) TR := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [M, TL, TR, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hunion : Finset.range (r + 1) = (M ∪ TL) ∪ TR := by
    ext j; simp only [M, TL, TR, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hj; by_cases h1 : 6 * j < r
      · exact Or.inl (Or.inr ⟨hj, h1⟩)
      · by_cases h2 : 5 * r < 6 * j
        · exact Or.inr ⟨hj, h2⟩
        · exact Or.inl (Or.inl ⟨hj, by omega, by omega⟩)
    · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
  have hM_bound :
      ∑ j ∈ M, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        ((3 / 2 : ℝ) * (216 / 221 : ℝ)) ^ r := by
    have hexp_mid : ∀ j ∈ M,
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤ (216 / 221 : ℝ) ^ r := by
      intro j hj; simp only [M, Finset.mem_filter, Finset.mem_range] at hj
      have h1 : (r : ℝ) ≤ 6 * (j : ℝ) := by exact_mod_cast hj.2.1
      have h2 : 6 * (j : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hj.2.2
      have hsub : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hcube : (5 / 36 : ℝ) * (r : ℝ) ^ 3 ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) := by
        push_cast
        have hprod : (5 / 36 : ℝ) * (r : ℝ) ^ 2 ≤ (j : ℝ) * ((r - j : ℕ) : ℝ) := by
          rw [hsub]; nlinarith [show 0 ≤ (6 * (j : ℝ) - (r : ℝ)) * (5 * (r : ℝ) - 6 * (j : ℝ)) by
            nlinarith]
        nlinarith [show 0 ≤ (j : ℝ) * ((r - j : ℕ) : ℝ) by positivity]
      have hm := mul_le_mul hcube hu2_ge (by positivity) (by positivity)
      rw [show (5 / 36 : ℝ) * (r : ℝ) ^ 3 * (1 / (r : ℝ) ^ 2) = (5 / 36 : ℝ) * (r : ℝ) by
        field_simp [hrpos.ne']] at hm
      calc Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)
          ≤ Real.exp (-(5 / 216 : ℝ) * (r : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(5 / 216 : ℝ))) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ((1 + (5 / 216 : ℝ))⁻¹) ^ r := by gcongr; exact exp_neg_le_inv_one_add (by norm_num)
        _ = (216 / 221 : ℝ) ^ r := by norm_num
    have hM_sub : ∑ j ∈ M, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤ (3 / 2 : ℝ) ^ r := by
      rw [← sum_choose_mul_half_pow]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity
    calc _ ≤ (∑ j ∈ M, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j) * (216 / 221 : ℝ) ^ r := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hexp_mid j hj) (by positivity)
      _ ≤ (3 / 2 : ℝ) ^ r * (216 / 221 : ℝ) ^ r := mul_le_mul_of_nonneg_right hM_sub (by positivity)
      _ = _ := by rw [← mul_pow]
  have hTL_bound : ∑ j ∈ TL, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤ (17673 / 12500 : ℝ) ^ r := by
    have hc := chernoff_choose_half_le TL (Finset.filter_subset _ _) (a := (4 / 5 : ℝ))
      (c := (4 / 5 : ℝ) ^ 6) (by norm_num) (by positivity) fun j hj ↦ by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hj).2.le
    exact hc.trans_eq (by norm_num)
  have hTR_bound : ∑ j ∈ TR, (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j ≤ (33 / 32 : ℝ) ^ r := by
    have hc := chernoff_choose_half_le TR (Finset.filter_subset _ _) (a := (32 : ℝ))
      (c := (64 : ℝ)) (by norm_num) (by norm_num) fun j hj ↦ by
        rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num,
          ← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hj).2.le
    exact hc.trans_eq (by norm_num)
  have hsplit : ∑ j ∈ Finset.range (r + 1),
      (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
      ((3 / 2 : ℝ) * (216 / 221 : ℝ)) ^ r + (17673 / 12500 : ℝ) ^ r + (33 / 32 : ℝ) ^ r := by
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hL := Finset.sum_le_sum (s := TL) fun j _ ↦ hterm_le_one j
    have hR := Finset.sum_le_sum (s := TR) fun j _ ↦ hterm_le_one j
    linarith [hM_bound, hTL_bound, hTR_bound]
  set B : ℝ := (3 / 2 : ℝ) * (9995 / 10000 : ℝ)
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hpiece (x q : ℝ) (hx : 0 ≤ x) (hq1 : x / B ≤ q) (hq2 : q ≤ 1) (hq91 : q ^ 91 ≤ 1 / 3) :
      x ^ r ≤ (1 / 3 : ℝ) * B ^ r := by
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < B ^ r), ← div_pow]
    calc (x / B) ^ r ≤ q ^ r := pow_le_pow_left₀ (div_nonneg hx hBpos.le) hq1 r
      _ ≤ q ^ (91 : ℕ) := pow_le_pow_of_le_one ((div_nonneg hx hBpos.le).trans hq1) hq2 hr91
      _ ≤ 1 / 3 := hq91
  have h1 := hpiece ((3 / 2 : ℝ) * (216 / 221 : ℝ)) (98 / 100) (by positivity)
    (by dsimp only [B]; norm_num) (by norm_num) (by norm_num)
  have h2 := hpiece (17673 / 12500 : ℝ) (95 / 100) (by positivity)
    (by dsimp only [B]; norm_num) (by norm_num) (by norm_num)
  have h3 := hpiece (33 / 32 : ℝ) (70 / 100) (by positivity)
    (by dsimp only [B]; norm_num) (by norm_num) (by norm_num)
  linarith [hsum_le.trans hsplit]

private lemma weightedQBinomNormSum_exp_le_of_mem {r : ℕ} (hr : 2 ≤ r) {u : ℝ}
    (hu0 : Real.pi / (3 * r) ≤ u) (hu1 : u ≤ Real.pi / (2 * r)) :
    weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu0
  have hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2 := by
    have hu_ge : 1 / (r : ℝ) ≤ u :=
      (by rw [div_le_div_iff₀ hrpos (by positivity)]; nlinarith [Real.pi_gt_three, hrpos] :
        1 / (r : ℝ) ≤ Real.pi / (3 * (r : ℝ))).trans hu0
    rw [show 1 / (r : ℝ) ^ 2 = (1 / (r : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hu_ge 2
  have hsum_le : weightedQBinomNormSum (1 / 2) r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) :=
    Finset.sum_le_sum fun j hj ↦
      calc (1 / 2 : ℝ) ^ j * ‖QAnalogue.qBinom (Complex.exp ((2 * u : ℂ) * Complex.I)) r j‖
          ≤ (1 / 2 : ℝ) ^ j * ((r.choose j : ℝ) *
              Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)) :=
            mul_le_mul_of_nonneg_left
              (norm_qBinom_exp_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hupos hu1)
              (by positivity)
        _ = _ := by ring
  by_cases hr90 : r ≤ 90
  · exact weightedQBinomNormSum_exp_le_small hr hr90 hu2_ge hsum_le
  · exact weightedQBinomNormSum_exp_le_large (by omega) hu2_ge hsum_le

private lemma weightedQBinomNormSum_two_le_of_pi_div_two_le {t : ℝ}
    (ht0 : Real.pi / 2 ≤ t) (ht1 : t ≤ Real.pi) :
    weightedQBinomNormSum (1 / 2) 2 (Complex.exp ((t : ℂ) * Complex.I)) ≤
      ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ (2 : ℕ) := by
  have h1 : ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) 2 1‖ =
      2 * |Real.cos (t / 2)| := by
    rw [QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    have hcos : (Real.cos (t / 2) : ℂ) =
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((t / 2 : ℝ) : ℂ) * Complex.I)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
    have hmul : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hinv : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((t / 2 : ℝ) : ℂ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    have hadd : (1 : ℂ) + Complex.exp ((t : ℂ) * Complex.I) =
        2 * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) * (Real.cos (t / 2) : ℂ) := by
      rw [hcos, ← hmul, ← hinv]; ring
    rw [hadd]
    simp only [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hcos_le : |Real.cos (t / 2)| ≤ 3 / 4 := by
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩)]
    have hdec := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith : Real.pi / 4 ≤ t / 2)
    rw [Real.cos_pi_div_four] at hdec
    have hsq : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hsum : weightedQBinomNormSum (1 / 2) 2 (Complex.exp ((t : ℂ) * Complex.I)) =
      5 / 4 + (1 / 2 : ℝ) * ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) 2 1‖ := by
    unfold weightedQBinomNormSum; simp [Finset.sum_range_succ]; ring
  rw [hsum, h1]; linarith [show ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ (2 : ℕ) =
    (5997 / 4000 : ℝ) ^ (2 : ℕ) by norm_num,
    show (2 : ℝ) ≤ (5997 / 4000 : ℝ) ^ (2 : ℕ) by norm_num]

private lemma halfSquare_tail_assemble {s r : ℕ} (hr2 : 2 ≤ r) (hr3s : r ≤ 3 * s) {t : ℝ}
    (hblk : weightedQBinomNormSum (1 / 2) r (Complex.exp ((t : ℂ) * Complex.I)) ≤
      ((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r) :
    2 ^ s * weightedQBinomNormSum (1 / 2) (3 * s) (Complex.exp ((t : ℂ) * Complex.I)) ≤
      ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s := by
  have hnorm_q : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := norm_exp_ofReal_mul_I t
  set d : ℕ := (3 * s) / r
  set rem : ℕ := (3 * s) % r
  have hdiv_eq : d * r + rem = 3 * s := by rw [mul_comm d r]; exact Nat.div_add_mod (3 * s) r
  have hrem_lt : rem < r := Nat.mod_lt (3 * s) (by omega)
  have hdr_ge_r : r ≤ d * r := Nat.le_mul_of_pos_left r (Nat.div_pos hr3s (by omega))
  have hdr_ge : s ≤ d * r := by
    linarith [calc 3 * s = d * r + rem := hdiv_eq.symm
      _ < d * r + r := Nat.add_lt_add_left hrem_lt (d * r)
      _ ≤ d * r + d * r := Nat.add_le_add_left hdr_ge_r (d * r)
      _ = 2 * (d * r) := (Nat.two_mul (d * r)).symm]
  have hq_le : weightedQBinomNormSum (1 / 2) (3 * s) (Complex.exp ((t : ℂ) * Complex.I)) ≤
      (3 / 2 : ℝ) ^ rem * (((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r) ^ d := by
    rw [← hdiv_eq]
    exact (weightedQBinomNormSum_mul_add_le hnorm_q d r rem).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (weightedQBinomNormSum_nonneg (by norm_num) r _) hblk d)
        (by positivity))
  have h27eq : (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ (3 * s) = (27 / 4 : ℝ) ^ s := by
    rw [pow_mul (3 / 2 : ℝ) 3 s, ← mul_pow]; norm_num
  have hrewrite :
      (2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ rem * (((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r) ^ d) =
        (27 / 4 : ℝ) ^ s * (9995 / 10000 : ℝ) ^ (d * r) := by
    rw [← pow_mul, mul_comm r d, mul_pow]
    calc (2 : ℝ) ^ s * ((3 / 2 : ℝ) ^ rem *
            ((3 / 2 : ℝ) ^ (d * r) * (9995 / 10000 : ℝ) ^ (d * r)))
        = (2 : ℝ) ^ s * (3 / 2 : ℝ) ^ (d * r + rem) * (9995 / 10000 : ℝ) ^ (d * r) := by
            rw [pow_add]; ring
      _ = (27 / 4 : ℝ) ^ s * (9995 / 10000 : ℝ) ^ (d * r) := by rw [hdiv_eq, h27eq]
  calc 2 ^ s * weightedQBinomNormSum (1 / 2) (3 * s) (Complex.exp ((t : ℂ) * Complex.I))
      ≤ 2 ^ s * ((3 / 2 : ℝ) ^ rem * (((3 / 2 : ℝ) * (9995 / 10000 : ℝ)) ^ r) ^ d) :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
    _ = (27 / 4 : ℝ) ^ s * (9995 / 10000 : ℝ) ^ (d * r) := hrewrite
    _ ≤ (27 / 4 : ℝ) ^ s * (9995 / 10000 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdr_ge)
          (by positivity)
    _ = ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s := (mul_pow _ _ _).symm

private lemma abs_halfSquareChar_tail_le {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : Real.pi / (3 * s) ≤ t) (ht1 : t ≤ Real.pi) :
    |halfSquareChar s t| ≤ ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s := by
  have hstep0 : |halfSquareChar s t| ≤
      2 ^ s * weightedQBinomNormSum (1 / 2) (3 * s) (Complex.exp ((t : ℂ) * Complex.I)) := by
    have h1 := norm_qBinom_le_weighted (w := (1 / 2 : ℝ)) (by norm_num) (m := 3 * s) (k := s)
      (by omega) (Complex.exp ((t : ℂ) * Complex.I))
    rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at h1
    exact (abs_halfSquareChar_le_norm s t).trans h1
  refine hstep0.trans ?_
  by_cases hthalf : Real.pi / 2 ≤ t
  · exact halfSquare_tail_assemble le_rfl (by omega)
      (weightedQBinomNormSum_two_le_of_pi_div_two_le hthalf ht1)
  · push Not at hthalf
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
    set r : ℕ := Nat.floor (Real.pi / t)
    have hr2 : 2 ≤ r := Nat.le_floor (by rw [le_div_iff₀ htpos]; norm_num; linarith)
    have hr_le_div : (r : ℝ) ≤ Real.pi / t := Nat.floor_le (by positivity)
    have hr3s : r ≤ 3 * s := by
      have h3spos : (0 : ℝ) < 3 * s := by positivity
      have hdiv_le : Real.pi / t ≤ 3 * (s : ℝ) := by
        rw [div_le_iff₀ htpos]; linarith [(div_le_iff₀ h3spos).mp ht0]
      exact_mod_cast hr_le_div.trans hdiv_le
    have hu_hi : t / 2 ≤ Real.pi / (2 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ htpos).mp hr_le_div]
    have hu_lo : Real.pi / (3 * (r : ℝ)) ≤ t / 2 := by
      have h1 := (div_lt_iff₀ htpos).mp (Nat.lt_floor_add_one (Real.pi / t))
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hblk := weightedQBinomNormSum_exp_le_of_mem hr2 hu_lo hu_hi
    have hcast : Complex.exp ((2 * ((t / 2 : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [hcast] at hblk
    exact halfSquare_tail_assemble hr2 hr3s hblk

private lemma tail_integral_upper {s : ℕ} (hs : 1 ≤ s) :
    |(1 / Real.pi) *
        ∫ t in (Real.pi / (3 * s))..Real.pi, halfSquareChar s t * (1 - Real.cos t)| ≤
      2 * ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s := by
  have hab : Real.pi / (3 * s) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ 3 * s by omega))
  have hint :
      |∫ t in (Real.pi / (3 * s))..Real.pi, halfSquareChar s t * (1 - Real.cos t)| ≤
        (2 * ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s) * |Real.pi - Real.pi / (3 * s)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ halfSquareChar s t * (1 - Real.cos t))
      (a := Real.pi / (3 * s)) (b := Real.pi)
      (C := 2 * ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s) fun t ht ↦ by
        rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_eq_abs, abs_mul]
        have h2 : |1 - Real.cos t| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [Real.cos_le_one t])]; linarith [Real.neg_one_le_cos t]
        calc |halfSquareChar s t| * |1 - Real.cos t|
            ≤ ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s * 2 :=
              mul_le_mul (abs_halfSquareChar_tail_le hs ht.1.le ht.2) h2 (abs_nonneg _)
                (by positivity)
          _ = _ := mul_comm _ _
    rwa [Real.norm_eq_abs] at h
  have hlen : |Real.pi - Real.pi / (3 * s)| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith)]; linarith [show 0 ≤ Real.pi / (3 * s) by positivity]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc _ ≤ (1 / Real.pi) * ((2 * ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s) * Real.pi) := by
        gcongr; exact hint.trans (by gcongr)
    _ = _ := by field_simp [Real.pi_pos.ne']

/-! ### Part 5: Polynomial vs exponential domination and main lower bounds -/

private lemma pow_eight_le_of_bernoulli {a c : ℝ} (hc : 0 ≤ c) (ha : 1 + c ≤ a) (s : ℕ) :
    (c * ((s / 8 : ℕ) : ℝ)) ^ (8 : ℕ) ≤ a ^ s := by
  set m : ℕ := s / 8
  have ha1 : 1 ≤ a := by linarith
  have hbern : 1 + (m : ℝ) * c ≤ (1 + c) ^ m := one_add_mul_le_pow (by linarith) m
  calc (c * (m : ℝ)) ^ (8 : ℕ) ≤ (1 + (m : ℝ) * c) ^ (8 : ℕ) := by gcongr; linarith
    _ ≤ ((1 + c) ^ m) ^ (8 : ℕ) := by gcongr
    _ ≤ (a ^ m) ^ (8 : ℕ) := by gcongr
    _ = a ^ (8 * m) := by rw [← pow_mul, mul_comm]
    _ ≤ a ^ s := pow_le_pow_right₀ ha1 (Nat.mul_div_le s 8)

private lemma poly_mul_decay_halfSquare_le {s : ℕ} (hs : 8 * 10 ^ 41 ≤ s) :
    (s : ℝ) ^ (7 : ℕ) * (9995 / 10000 : ℝ) ^ s ≤ 1 / (45000000 : ℝ) := by
  set m : ℕ := s / 8
  have hm_R : (10 : ℝ) ^ (41 : ℕ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ^ 41 ≤ m)
  have hs_le : (s : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (show s ≤ 9 * m by omega)
  have hpow8 : ((1 / 1999 : ℝ) * (m : ℝ)) ^ (8 : ℕ) ≤ (2000 / 1999 : ℝ) ^ s :=
    pow_eight_le_of_bernoulli (by norm_num) (by norm_num) s
  rw [show (9995 / 10000 : ℝ) ^ s = ((2000 / 1999 : ℝ) ^ s)⁻¹ by rw [← inv_pow]; norm_num,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hconst : (45000000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) * (1999 : ℝ) ^ (8 : ℕ) ≤
      (10 : ℝ) ^ (41 : ℕ) := by norm_num
  have h1 : (s : ℝ) ^ (7 : ℕ) ≤ (9 : ℝ) ^ (7 : ℕ) * (m : ℝ) ^ (7 : ℕ) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs_le 7
  have h2 : (45000000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) * (1999 : ℝ) ^ (8 : ℕ) * (m : ℝ) ^ (7 : ℕ) ≤
      (m : ℝ) ^ (8 : ℕ) :=
    (mul_le_mul_of_nonneg_right (hconst.trans hm_R) (by positivity)).trans_eq (by ring)
  have h3 : (9 : ℝ) ^ (7 : ℕ) * (m : ℝ) ^ (7 : ℕ) ≤
      (1 / 45000000 : ℝ) * ((1 / 1999 : ℝ) * (m : ℝ)) ^ (8 : ℕ) := by
    rw [mul_pow, div_pow, one_pow, show (1 / 45000000 : ℝ) *
        (1 / (1999 : ℝ) ^ (8 : ℕ) * (m : ℝ) ^ (8 : ℕ)) =
        (m : ℝ) ^ (8 : ℕ) / (45000000 * (1999 : ℝ) ^ (8 : ℕ)) by ring, le_div_iff₀ (by positivity)]
    linarith
  exact (h1.trans h3).trans (mul_le_mul_of_nonneg_left hpow8 (by positivity))

private lemma exp_le_halfSquare_main_div_poly {s : ℕ} (hs : 8 * 10 ^ 41 ≤ s) :
    Real.exp (s : ℝ) ≤
      (1 / (1866240 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
  have hes : Real.exp (s : ℝ) ≤ (3 : ℝ) ^ s := by
    rw [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul]; simp]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  have hdiv_ge : (1 / 22500000 : ℝ) ≤ 1 / (1866240 * Real.pi * Real.exp 1) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Real.pi_lt_four, Real.exp_one_lt_three, Real.pi_pos])
  set m : ℕ := s / 8
  have hm_R : (10 : ℝ) ^ (41 : ℕ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ^ 41 ≤ m)
  have hs_le : (s : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (show s ≤ 9 * m by omega)
  have hpow8 : ((5 / 4 : ℝ) * (m : ℝ)) ^ (8 : ℕ) ≤ (9 / 4 : ℝ) ^ s :=
    pow_eight_le_of_bernoulli (by norm_num) (by norm_num) s
  have hpoly : 22500000 * (s : ℝ) ^ (7 : ℕ) ≤ ((5 / 4 : ℝ) * (m : ℝ)) ^ (8 : ℕ) := by
    have hnum : (22500000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) ≤
        (5 / 4 : ℝ) ^ (8 : ℕ) * (10 : ℝ) ^ (41 : ℕ) := by norm_num
    have hstep1 : (s : ℝ) ^ (7 : ℕ) ≤ (9 * (m : ℝ)) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hs_le 7
    calc 22500000 * (s : ℝ) ^ (7 : ℕ) ≤ 22500000 * (9 * (m : ℝ)) ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = ((22500000 : ℝ) * (9 : ℝ) ^ (7 : ℕ)) * (m : ℝ) ^ (7 : ℕ) := by rw [mul_pow]; ring
      _ ≤ ((5 / 4 : ℝ) ^ (8 : ℕ) * (m : ℝ)) * (m : ℝ) ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_right
            (hnum.trans (mul_le_mul_of_nonneg_left hm_R (by positivity))) (by positivity)
      _ = ((5 / 4 : ℝ) * (m : ℝ)) ^ (8 : ℕ) := by rw [mul_pow, pow_succ]; ring
  have hmain : (3 : ℝ) ^ s ≤ (1 / 22500000 : ℝ) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
    rw [show (27 / 4 : ℝ) ^ s = (9 / 4 : ℝ) ^ s * (3 : ℝ) ^ s by rw [← mul_pow]; norm_num]
    have h2 : (1 : ℝ) ≤ (1 / 22500000 : ℝ) * ((9 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
      rw [show (1 / 22500000 : ℝ) * ((9 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) =
          (9 / 4 : ℝ) ^ s / (22500000 * (s : ℝ) ^ (7 : ℕ)) by ring, one_le_div (by positivity)]
      exact hpoly.trans hpow8
    calc (3 : ℝ) ^ s = 1 * (3 : ℝ) ^ s := (one_mul _).symm
      _ ≤ ((1 / 22500000 : ℝ) * ((9 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ))) * (3 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  exact (hes.trans hmain).trans (by gcongr)

/-- **Exponential lower bound for the central difference of half-square box-partition counts**:
there exist `s₀ : ℕ` and constants `c > 0`, `C > 0` such that for all `s ≥ s₀`,
`C * Real.exp (c * s) ≤ p_{s^2}(2 s, s) - p_{s^2 - 1}(2 s, s)`. -/
theorem boxPartitionCount_halfSquare_central_sub_exp_lower :
    ∃ s₀ : ℕ, ∃ c > 0, ∃ C > 0, ∀ s ≥ s₀,
      C * Real.exp (c * (s : ℝ)) ≤
        (boxPartitionCount (s ^ 2) (2 * s) s : ℝ) -
          (boxPartitionCount (s ^ 2 - 1) (2 * s) s : ℝ) := by
  refine ⟨8 * 10 ^ 41, 1, one_pos, 1, one_pos, fun s hs ↦ ?_⟩
  simp only [one_mul]
  have hs1 : 1 ≤ s := by omega
  have hcont : Continuous (fun t ↦ halfSquareChar s t * (1 - Real.cos t)) :=
    (continuous_halfSquareChar s).mul (continuous_const.sub Real.continuous_cos)
  have hsplit :
      ∫ t in (0 : ℝ)..Real.pi, halfSquareChar s t * (1 - Real.cos t) =
        (∫ t in (0 : ℝ)..(Real.pi / (3 * s)), halfSquareChar s t * (1 - Real.cos t)) +
        (∫ t in (Real.pi / (3 * s))..Real.pi, halfSquareChar s t * (1 - Real.cos t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / (3 * s)))
      (hcont.intervalIntegrable (Real.pi / (3 * s)) Real.pi)).symm
  rw [← integral_halfSquareChar_mul_one_sub_cos hs1, hsplit, mul_add]
  have hmain := main_peak_integral_lower hs1
  have htail_ge := neg_le_of_abs_le (tail_integral_upper hs1)
  have htail_half :
      2 * ((27 / 4 : ℝ) * (9995 / 10000 : ℝ)) ^ s ≤
        (1 / (1866240 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
    have hdecay := poly_mul_decay_halfSquare_le hs
    have hconst : (1 / (22500000 : ℝ)) ≤ 1 / (1866240 * Real.pi * Real.exp 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by nlinarith [Real.pi_lt_four, Real.exp_one_lt_three, Real.pi_pos])
    have hmul_pos : (0 : ℝ) < (s : ℝ) ^ (7 : ℕ) := by positivity
    have hstep1 : 2 * (9995 / 10000 : ℝ) ^ s ≤ (1 / 22500000 : ℝ) / ((s : ℝ) ^ (7 : ℕ)) := by
      rw [le_div_iff₀ hmul_pos]; linarith
    have hstep2 := hstep1.trans (div_le_div_of_nonneg_right hconst hmul_pos.le)
    rw [mul_pow]
    calc 2 * ((27 / 4 : ℝ) ^ s * (9995 / 10000 : ℝ) ^ s)
        = (2 * (9995 / 10000 : ℝ) ^ s) * (27 / 4 : ℝ) ^ s := by ring
      _ ≤ ((1 / (1866240 * Real.pi * Real.exp 1)) / ((s : ℝ) ^ (7 : ℕ))) * (27 / 4 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = _ := by ring
  have hexp := exp_le_halfSquare_main_div_poly hs
  have hdiff :
      (1 / (1866240 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) =
        (1 / (933120 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) -
        (1 / (1866240 * Real.pi * Real.exp 1)) * ((27 / 4 : ℝ) ^ s / (s : ℝ) ^ (7 : ℕ)) := by
    ring
  linarith

/-- Concrete half-square box-partition witness at $s = 2$: $p_3(4, 2) = 2$. -/
theorem boxPartitionCount_three_four_two : boxPartitionCount 3 4 2 = 2 := by
  rw [boxPartitionCount_comm, boxPartitionCount_two_left_of_le (by omega : 3 ≤ 4)]

/-- Concrete half-square box-partition witness at $s = 2$: $p_4(4, 2) = 3$. -/
theorem boxPartitionCount_four_four_two : boxPartitionCount 4 4 2 = 3 := by
  rw [boxPartitionCount_comm, boxPartitionCount_two_left_of_le (by omega : 4 ≤ 4)]

end PaperLib.YoungDiagram

namespace PaperLib.SymmetricGroup

open TauCeti PaperLib.RepresentationTheory.SymmetricGroup

/-- **Exponential lower bound for $(2 s) \times s$ rectangular-vs-two-row Kronecker coefficients**:
there exist `s₀ : ℕ` and constants `c > 0`, `C > 0` such that for all `s ≥ s₀`,
`C * Real.exp (c * s) ≤ g_{(s^{2s}), (s^{2s}), (s^2, s^2)}`. -/
theorem diagramKroneckerCoeff_twoMul_twoRow_exp_lower :
    ∃ s₀ : ℕ, ∃ c > 0, ∃ C > 0, ∀ s ≥ s₀,
      C * Real.exp (c * (s : ℝ)) ≤
        (diagramKroneckerCoeff (YoungDiagram.rectangle (2 * s) s)
          (YoungDiagram.rectangle (2 * s) s)
          (YoungDiagram.twoRowDiagram (s ^ 2) (s ^ 2)) : ℝ) := by
  obtain ⟨s₀, c, hc, C, hC, hbound⟩ :=
    PaperLib.YoungDiagram.boxPartitionCount_halfSquare_central_sub_exp_lower
  refine ⟨max s₀ 1, c, hc, C, hC, fun s hs ↦ ?_⟩
  have hs0 : s₀ ≤ s := le_of_max_le_left hs
  have hs1 : 1 ≤ s := le_of_max_le_right hs
  have h2r : 2 * (s ^ 2) ≤ (2 * s) * s := by nlinarith
  have hk := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 2 * s) (b := s) (r := s ^ 2) h2r
  have hsub : 2 * s * s - s ^ 2 = s ^ 2 := by
    have h2 : 2 * s * s = s ^ 2 + s ^ 2 := by ring
    omega
  rw [hsub, ite_eq_right (by nlinarith : s ^ 2 ≠ 0)] at hk
  have hle := boxPartitionCount_le_of_two_mul_le (a := 2 * s) (b := s) (r := s ^ 2)
    (by nlinarith) h2r
  rw [hk, Nat.cast_sub hle]
  exact hbound s hs0

/-- Concrete $s = 2$ positive witness:
$g_{(2, 2, 2, 2), (2, 2, 2, 2), (4, 4)} = p_4(4, 2) - p_3(4, 2) = 1$. -/
theorem diagramKroneckerCoeff_rectangle_four_two_four_four :
    diagramKroneckerCoeff (YoungDiagram.rectangle 4 2) (YoungDiagram.rectangle 4 2)
      (YoungDiagram.twoRowDiagram 4 4) = 1 := by
  have h := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 4) (b := 2) (r := 4) (by omega)
  norm_num [PaperLib.YoungDiagram.boxPartitionCount_four_four_two,
    PaperLib.YoungDiagram.boxPartitionCount_three_four_two] at h
  exact h

/-- Concrete $s = 1$ boundary witness:
$g_{(1, 1), (1, 1), (1, 1)} = p_1(2, 1) - p_0(2, 1) = 0$. -/
theorem diagramKroneckerCoeff_rectangle_two_one_one_one :
    diagramKroneckerCoeff (YoungDiagram.rectangle 2 1) (YoungDiagram.rectangle 2 1)
      (YoungDiagram.twoRowDiagram 1 1) = 0 := by
  have h := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 2) (b := 1) (r := 1) (by omega)
  norm_num [PaperLib.YoungDiagram.boxPartitionCount_one_right 1 2,
    PaperLib.YoungDiagram.boxPartitionCount_zero] at h
  exact h

end PaperLib.SymmetricGroup
