module

public import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.RectangularKronecker
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.RepresentationTheory.SymmetricGroup.Plethysm.TwoRow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Exponential Lower Bounds for Square Rectangular Kronecker Coefficients

Quantitative exponential lower bounds for the central difference
$p_{2 s^2}(2 s, 2 s) - p_{2 s^2 - 1}(2 s, 2 s)$ of square box-partition counts (equivalently, the
central consecutive difference of coefficients of the Gaussian $q$-binomial polynomial
$\binom{4 s}{2 s}_q$) and hence for the square-vs-two-row rectangular Kronecker coefficients
$g_{((2s)^{2s}),\, ((2s)^{2s}),\, (2s^2, 2s^2)}$.

The proof combines:
1. Exact Fourier-cosine integral recovery of $p_{2s^2}(2s, 2s) - p_{2s^2 - 1}(2s, 2s)$ from the
   centered character $f_{2s}(t) = \mathrm{Re}\bigl(\binom{4s}{2s}_{e^{it}} e^{-2i s^2 t}\bigr)$.
2. The sine-ratio product formula for $f_{2s}(t)$ derived from the polynomial product identity
   $\binom{2N}{N}_X \prod_{j=1}^N (1 - X^j) = \prod_{j=1}^N (1 - X^{N+j})$, establishing
   nonnegativity on $[0, \pi / N]$ and a main-peak lower bound $\gg 4^N / N^7$.
3. A tail upper bound $O((4\theta)^N)$ with $\theta = 999/1000 < 1$ on $[\pi / N, \pi]$ via the
   elementary decay inequality $\sin b / b \le (\sin a / a) \exp(-(b^2 - a^2) / 6)$, a Chernoff
   sum bound for $\sum_{j=0}^r |\binom{r}{j}_{e^{2iu}}|$, and submultiplicativity from the
   $q$-Chu--Vandermonde identity.

## Main declarations

* `PaperLib.QAnalogue.qBinom_add_eq_sum`: the $q$-Chu--Vandermonde identity in any commutative
  semiring.
* `PaperLib.YoungDiagram.boxPartitionCount_central_sub_exp_lower`: explicit exponential lower bound
  $C e^{c s} \le p_{2s^2}(2s, 2s) - p_{2s^2 - 1}(2s, 2s)$ for all sufficiently large $s$.
* `PaperLib.SymmetricGroup.diagramKroneckerCoeff_square_twoRow_exp_lower`: explicit exponential
  lower bound $C e^{c s} \le g_{((2s)^{2s}), ((2s)^{2s}), (2s^2, 2s^2)}$ for all sufficiently
  large $s$.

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

/-! ### Part 1: $q$-Chu--Vandermonde identity -/

namespace PaperLib.QAnalogue

open _root_.QAnalogue

/-- **$q$-Chu--Vandermonde identity** in any commutative semiring `A`:
$\binom{m + n}{k}_q = \sum_{j = 0}^k q^{(k - j)(m - j)} \binom{m}{j}_q \binom{n}{k - j}_q$. -/
theorem qBinom_add_eq_sum {A : Type*} [CommSemiring A] (q : A) (m n k : ℕ) :
    qBinom q (m + n) k =
      ∑ j ∈ Finset.range (k + 1),
        q ^ ((k - j) * (m - j)) * qBinom q m j * qBinom q n (k - j) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero, Finset.sum_eq_single k]
    · simp
    · intro j hj hne
      have hjlt : j < k := by have := Finset.mem_range.mp hj; omega
      obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
      rw [hd, qBinom_zero_left_succ, mul_zero]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_succ, qBinom_succ_succ', ih (k + 1), ih k]
      have hsplit (a : ℕ) :
          ∑ j ∈ Finset.range (k + 2),
              q ^ ((k + 1 - j) * (m - j)) * qBinom q m j * qBinom q a (k + 1 - j) =
            (∑ j ∈ Finset.range (k + 1),
              q ^ ((k + 1 - j) * (m - j)) * qBinom q m j * qBinom q a (k + 1 - j)) +
            qBinom q m (k + 1) := by
        rw [Finset.sum_range_succ]; simp
      rw [hsplit n, hsplit (n + 1), Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      rw [hsub, qBinom_succ_succ', mul_add]; congr 1
      by_cases hjm : j ≤ m
      · by_cases hkn : k - j ≤ n
        · have hexp : (k - j + 1) * (m - j) + (n - (k - j)) =
              (m + n - k) + (k - j) * (m - j) := by
            zify [hjle, hjm, hkn, show k ≤ m + n by omega]; ring
          calc q ^ (m + n - k) * (q ^ ((k - j) * (m - j)) * qBinom q m j * qBinom q n (k - j))
              = q ^ ((m + n - k) + (k - j) * (m - j)) * qBinom q m j * qBinom q n (k - j) := by
                rw [pow_add]; ring
            _ = q ^ ((k - j + 1) * (m - j) + (n - (k - j))) * qBinom q m j *
                  qBinom q n (k - j) := by rw [hexp]
            _ = q ^ ((k - j + 1) * (m - j)) * qBinom q m j *
                  (q ^ (n - (k - j)) * qBinom q n (k - j)) := by rw [pow_add]; ring
        · rw [qBinom_eq_zero_of_lt q (not_le.mp hkn)]; simp
      · rw [qBinom_eq_zero_of_lt q (not_le.mp hjm)]; simp

end PaperLib.QAnalogue

/-! ### Part 2: Elementary real and trigonometric inequalities -/

namespace PaperLib.YoungDiagram

open _root_.YoungDiagram PaperLib.RepresentationTheory.SymmetricGroup

private lemma mul_cos_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let h : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt h (t * Real.sin t) t := by
      have h1 : HasDerivAt (fun s ↦ Real.sin s - s * Real.cos s)
          (Real.cos t - (1 * Real.cos t + t * -Real.sin t)) t :=
        (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))
      convert h1 using 1; ring
    rw [hd.deriv]
    exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2]))
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only [h, Real.sin_zero, zero_mul, sub_self] at hle; linarith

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
  have hcos : Real.cos x ≤ 1 - 2 / Real.pi ^ 2 * x ^ 2 :=
    Real.cos_le_one_sub_mul_cos_sq (by rw [abs_of_nonneg hx0]; linarith)
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hcoeff : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)]; linarith
  nlinarith [sq_nonneg x]

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])

private lemma one_sub_mul_le_pow (n : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h2 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have h3 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [show 0 ≤ (k : ℝ) * x ^ 2 by positivity]
    exact h3.trans h2

private lemma sin_div_le_sin_div_mul_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) :
    Real.sin b / b ≤ (Real.sin a / a) * Real.exp (-(b ^ 2 - a ^ 2) / 6) := by
  have haux : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      0 ≤ (1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t := by
    let p : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t
    have hmono : MonotoneOn p (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (((continuous_const.sub ((continuous_pow 2).div_const 3)).mul
          Real.continuous_sin).sub (continuous_id.mul Real.continuous_cos)).continuousOn
        ((((differentiable_const _).sub ((differentiable_pow 2).div_const 3)).mul
          Real.differentiable_sin).sub
            (differentiable_id.mul Real.differentiable_cos)).differentiableOn fun t ht ↦ ?_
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
    have h0 := hmono ⟨le_rfl, by positivity⟩ ht ht.1
    simpa only [p, Real.sin_zero, mul_zero, zero_mul, sub_self] using h0
  let g : ℝ → ℝ := fun t ↦ Real.log (Real.sin t / t) + t ^ 2 / 6
  have hsin_pos : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  have hanti : AntitoneOn g (Set.Ioc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.log (Real.continuous_sin.continuousOn.div
        continuousOn_id fun t ht ↦ ne_of_gt ht.1)
        fun t ht ↦ ne_of_gt (div_pos (hsin_pos t ht) ht.1))
        ((continuous_pow 2).div_const 6).continuousOn
    · refine DifferentiableOn.add (fun t ht ↦ ?_)
        ((differentiable_pow 2).div_const 6).differentiableOn
      rw [interior_Ioc] at ht
      have hst : Real.sin t / t ≠ 0 := ne_of_gt (div_pos (hsin_pos t ⟨ht.1, ht.2.le⟩) ht.1)
      have hd := ((Real.hasDerivAt_sin t).div (hasDerivAt_id t) (ne_of_gt ht.1)).log hst
      exact hd.differentiableAt.differentiableWithinAt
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
      rw [hg.deriv]
      have heq : ((Real.cos t * t - Real.sin t * 1) / t ^ 2) / (Real.sin t / t) + t / 3 =
          -((1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t) / (t * Real.sin t) := by
        field_simp [ne_of_gt ht.1, ne_of_gt hs]; ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [haux t ⟨ht.1.le, ht.2.le⟩])
        (mul_pos ht.1 hs).le
  have hgle : g b ≤ g a := hanti ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab
  have hpos_b : 0 < Real.sin b / b := div_pos (hsin_pos b ⟨ha.trans_le hab, hb⟩) (ha.trans_le hab)
  have hpos_a : 0 < Real.sin a / a := div_pos (hsin_pos a ⟨ha, hab.trans hb⟩) ha
  have hexp := Real.exp_le_exp.mpr (by dsimp only [g] at hgle; linarith :
    Real.log (Real.sin b / b) ≤ Real.log (Real.sin a / a) + (-(b ^ 2 - a ^ 2) / 6))
  rwa [Real.exp_log hpos_b, Real.exp_add, Real.exp_log hpos_a] at hexp

/-! ### Part 3: Unit-circle evaluations, sine products, and Fourier cosine integral -/

private lemma prod_Icc_natCast (n : ℕ) : (∏ i ∈ Finset.Icc 1 n, (i : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ]; push_cast; ring

private lemma prod_ratio_Icc_eq_choose {r j : ℕ} (hj : j ≤ r) :
    ∏ i ∈ Finset.Icc 1 j, (((r - j + i : ℕ) : ℝ) / (i : ℝ)) = (r.choose j : ℝ) := by
  have hnum_eq : (∏ i ∈ Finset.Icc 1 j, ((r - j + i : ℕ) : ℝ)) * ((r - j).factorial : ℝ) =
      (r.factorial : ℝ) := by
    rw [← prod_Icc_natCast (r - j), mul_comm]
    have hdisj : Disjoint (Finset.Icc 1 (r - j)) (Finset.Icc (r - j + 1) r) := by
      rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 r = Finset.Icc 1 (r - j) ∪ Finset.Icc (r - j + 1) r := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hshift : ∏ i ∈ Finset.Icc 1 j, ((r - j + i : ℕ) : ℝ) =
        ∏ k ∈ Finset.Icc (r - j + 1) r, (k : ℝ) := by
      refine Finset.prod_bij (fun i _ ↦ r - j + i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          exact ⟨k - (r - j), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift, ← Finset.prod_union hdisj, ← hunion, prod_Icc_natCast r]
  have hch :
      (r.choose j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hrf : ((r - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  rw [Finset.prod_div_distrib, prod_Icc_natCast j, div_eq_iff hjf]
  exact mul_right_cancel₀ hrf (by linarith)

private lemma one_sub_exp_mul_I (θ : ℝ) :
    1 - Complex.exp (θ * Complex.I) =
      (-2 * Complex.I) * Complex.exp ((θ / 2) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
  have hsin : (Real.sin (θ / 2) : ℂ) =
      (Complex.exp ((θ / 2) * Complex.I) - Complex.exp (-(θ / 2) * Complex.I)) /
        (2 * Complex.I) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    rw [Complex.ofReal_sin, Complex.sin]
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hI]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsin]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hmul : Complex.exp ((θ / 2) * Complex.I) * Complex.exp ((θ / 2) * Complex.I) =
      Complex.exp (θ * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp ((θ / 2) * Complex.I) * Complex.exp (-(θ / 2) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  calc 1 - Complex.exp (θ * Complex.I)
      = -(Complex.exp ((θ / 2) * Complex.I) * Complex.exp ((θ / 2) * Complex.I) -
          Complex.exp ((θ / 2) * Complex.I) * Complex.exp (-(θ / 2) * Complex.I)) := by
        rw [hmul, hinv]; ring
    _ = (-2 * Complex.I) * Complex.exp ((θ / 2) * Complex.I) *
          ((Complex.exp ((θ / 2) * Complex.I) - Complex.exp (-(θ / 2) * Complex.I)) /
            (2 * Complex.I)) := by field_simp [hI]

private lemma norm_exp_ofReal_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp_mul_I, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma norm_one_sub_exp_mul_I (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  rw [one_sub_exp_mul_I]
  have h1 : ‖Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)‖ = 1 := norm_exp_ofReal_mul_I (θ / 2)
  push_cast at h1
  simp only [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    h1]
  norm_num

private lemma qBinom_eval_exp_prod_eq_sin_prod (N : ℕ) {t : ℝ}
    (hsin : ∀ j ∈ Finset.Icc 1 N, Real.sin (j * t / 2) ≠ 0) :
    QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (2 * N) N *
        Complex.exp (-((N * N : ℝ) * t / 2 : ℂ) * Complex.I) =
      ((∏ j ∈ Finset.Icc 1 N, Real.sin ((N + j) * t / 2) / Real.sin (j * t / 2) : ℝ) : ℂ) := by
  have heval := congrArg (Polynomial.eval (Complex.exp ((t : ℂ) * Complex.I)))
    (PaperLib.RepresentationTheory.SymmetricGroup.polyQBinom_mul_prod_one_sub_X_pow ℂ N N)
  simp only [Polynomial.eval_mul, QAnalogue.eval_polyQBinom, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_nat_mul] at heval
  rw [show N + N = 2 * N by omega] at heval
  have hfac (m : ℕ) :
      ∏ j ∈ Finset.Icc 1 N, (1 - Complex.exp ((m + j : ℕ) * ((t : ℂ) * Complex.I))) =
        (-2 * Complex.I) ^ N *
          Complex.exp (((∑ j ∈ Finset.Icc 1 N, ((m + j : ℕ) : ℝ)) * t / 2 : ℂ) * Complex.I) *
          ((∏ j ∈ Finset.Icc 1 N, Real.sin (((m + j : ℕ) : ℝ) * t / 2) : ℝ) : ℂ) := by
    have hterm (j : ℕ) :
        1 - Complex.exp ((m + j : ℕ) * ((t : ℂ) * Complex.I)) =
          (-2 * Complex.I) * Complex.exp (((((m + j : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I) *
            (Real.sin (((m + j : ℕ) : ℝ) * t / 2) : ℂ) := by
      have h1 := one_sub_exp_mul_I (((m + j : ℕ) : ℝ) * t)
      have harg1 : ((((m + j : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I =
          (m + j : ℕ) * ((t : ℂ) * Complex.I) := by push_cast; ring
      have harg2 : ((((m + j : ℕ) : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I =
          ((((m + j : ℕ) : ℝ) * t : ℝ) : ℂ) / 2 * Complex.I := by push_cast; ring
      rw [harg1] at h1; rw [harg2]; exact h1
    rw [Finset.prod_congr rfl fun j _ ↦ hterm j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Complex.exp_sum, Complex.ofReal_prod]
    congr 2; rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  have hLHS := hfac 0; simp only [zero_add] at hLHS
  rw [hLHS, hfac N] at heval
  have hsum_diff : (∑ j ∈ Finset.Icc 1 N, ((N + j : ℕ) : ℝ)) -
      (∑ j ∈ Finset.Icc 1 N, (j : ℝ)) = (N * N : ℝ) := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun j _ ↦ by push_cast; ring,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hexp_ratio :
      Complex.exp (((∑ j ∈ Finset.Icc 1 N, ((N + j : ℕ) : ℝ)) * t / 2 : ℂ) * Complex.I) *
          Complex.exp (-((N * N : ℝ) * t / 2 : ℂ) * Complex.I) =
        Complex.exp (((∑ j ∈ Finset.Icc 1 N, (j : ℝ)) * t / 2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    have hdiffC : ((∑ j ∈ Finset.Icc 1 N, ((N + j : ℕ) : ℝ) : ℝ) : ℂ) -
        ((∑ j ∈ Finset.Icc 1 N, (j : ℝ) : ℝ) : ℂ) = ((N * N : ℝ) : ℂ) := by
      exact_mod_cast hsum_diff
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hdiffC ⊢
    linear_combination (t / 2 * Complex.I) * hdiffC
  have hdiv :
      ((∏ j ∈ Finset.Icc 1 N, Real.sin ((N + j) * t / 2) / Real.sin (j * t / 2) : ℝ) : ℂ) *
          ((∏ j ∈ Finset.Icc 1 N, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ) =
        ((∏ j ∈ Finset.Icc 1 N, Real.sin (((N + j : ℕ) : ℝ) * t / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]; congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [div_mul_cancel₀ _ (hsin j hj)]; push_cast; rfl
  have hne : ((-2 * Complex.I : ℂ) ^ N *
      Complex.exp (((∑ j ∈ Finset.Icc 1 N, (j : ℝ)) * t / 2 : ℂ) * Complex.I) *
      ((∏ j ∈ Finset.Icc 1 N, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero N (mul_ne_zero (by norm_num) Complex.I_ne_zero))
      (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr hsin))
  apply mul_right_cancel₀ hne
  calc _ = (QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (2 * N) N *
            ((-2 * Complex.I) ^ N *
              Complex.exp (((∑ j ∈ Finset.Icc 1 N, (j : ℝ)) * t / 2 : ℂ) * Complex.I) *
              ((∏ j ∈ Finset.Icc 1 N, Real.sin ((j : ℝ) * t / 2) : ℝ) : ℂ))) *
            Complex.exp (-((N * N : ℝ) * t / 2 : ℂ) * Complex.I) := by ring
    _ = ((-2 * Complex.I) ^ N *
          (Complex.exp (((∑ j ∈ Finset.Icc 1 N, ((N + j : ℕ) : ℝ)) * t / 2 : ℂ) * Complex.I) *
            Complex.exp (-((N * N : ℝ) * t / 2 : ℂ) * Complex.I))) *
          ((∏ j ∈ Finset.Icc 1 N, Real.sin (((N + j : ℕ) : ℝ) * t / 2) : ℝ) : ℂ) := by
        rw [heval]; ring
    _ = _ := by rw [hexp_ratio, ← hdiv]; ring

private noncomputable def squareCenteredChar (s : ℕ) (t : ℝ) : ℝ :=
  (QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s) *
    Complex.exp (-((2 * s ^ 2 : ℝ) * t : ℂ) * Complex.I)).re

private lemma squareCenteredChar_eq_sum_cos (s : ℕ) (t : ℝ) :
    squareCenteredChar s t =
      ∑ r ∈ Finset.range (4 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) (2 * s) : ℝ) *
          Real.cos (((r : ℝ) - (2 * s ^ 2 : ℝ)) * t) := by
  unfold squareCenteredChar
  have hpoly : QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s) =
      ∑ r ∈ Finset.range (4 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) (2 * s) : ℂ) *
          Complex.exp (((r : ℝ) * t : ℂ) * Complex.I) := by
    have h1 := sum_pow_card_boxDiagram (Complex.exp ((t : ℂ) * Complex.I)) (2 * s) (2 * s)
    rw [show 2 * s + 2 * s = 4 * s by omega] at h1
    rw [← h1, ← Finset.sum_fiberwise_of_maps_to
      (g := fun lam : BoxDiagram (2 * s) (2 * s) ↦ lam.1.card)
      (t := Finset.range (4 * s ^ 2 + 1))]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_congr rfl fun lam hlam ↦ by rw [(Finset.mem_filter.mp hlam).2],
        Finset.sum_const, nsmul_eq_mul, ← boxPartitionCount_eq_card_filter, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    · intro lam _; rw [Finset.mem_range]; have := lam.card_add_card_dual; nlinarith
  rw [hpoly, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, ← Complex.exp_add,
    show (((r : ℝ) * t : ℂ) * Complex.I + -((2 * s ^ 2 : ℝ) * t : ℂ) * Complex.I) =
      ((((r : ℝ) - (2 * s ^ 2 : ℝ)) * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero,
    Complex.sin_ofReal_im, Complex.I_im, add_zero]

private lemma continuous_squareCenteredChar (s : ℕ) : Continuous (squareCenteredChar s) := by
  rw [show squareCenteredChar s = fun t ↦ ∑ r ∈ Finset.range (4 * s ^ 2 + 1),
      (boxPartitionCount r (2 * s) (2 * s) : ℝ) * Real.cos (((r : ℝ) - (2 * s ^ 2 : ℝ)) * t) from
    funext (squareCenteredChar_eq_sum_cos s)]
  exact continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

private lemma abs_squareCenteredChar_le_norm (s : ℕ) (t : ℝ) :
    |squareCenteredChar s t| ≤
      ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s)‖ := by
  unfold squareCenteredChar
  calc _ ≤ ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s) *
            Complex.exp (-((2 * s ^ 2 : ℝ) * t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    _ = ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s)‖ *
          ‖Complex.exp (-((2 * s ^ 2 : ℝ) * t : ℂ) * Complex.I)‖ := norm_mul _ _
    _ = ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) (4 * s) (2 * s)‖ := by
        have h1 := norm_exp_ofReal_mul_I (-(2 * (s : ℝ) ^ 2 * t))
        push_cast at h1
        rw [show -((2 * (s : ℝ) ^ 2 : ℝ) * t : ℂ) * Complex.I =
            -(2 * (s : ℂ) ^ 2 * (t : ℂ)) * Complex.I by push_cast; ring, h1, mul_one]

private lemma integral_cos_int_mul_zero_pi (k : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ)) (Real.cos ((k : ℝ) * t)) t := by
      intro t _
      have hlin : HasDerivAt (fun x ↦ (k : ℝ) * x) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have h1 : HasDerivAt (fun x ↦ Real.sin ((k : ℝ) * x) / (k : ℝ))
          (Real.cos ((k : ℝ) * t) * (k : ℝ) / (k : ℝ)) t :=
        ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hlin).div_const (k : ℝ)
      convert h1 using 1
      field_simp [hkR]
    have hint : IntervalIntegrable (fun t ↦ Real.cos ((k : ℝ) * t))
        MeasureTheory.volume 0 Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sin_int_mul_pi]

private lemma integral_cos_mul_one_sub_cos_zero_pi (k : ℤ) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t) * (1 - Real.cos t) =
      if k = 0 then Real.pi else if k = 1 ∨ k = -1 then -(Real.pi / 2) else 0 := by
  have htrig : ∀ t : ℝ, Real.cos ((k : ℝ) * t) * (1 - Real.cos t) =
      Real.cos ((k : ℝ) * t) - (1 / 2) * Real.cos (((k + 1 : ℤ) : ℝ) * t) -
        (1 / 2) * Real.cos (((k - 1 : ℤ) : ℝ) * t) := by
    intro t
    have hadd := Real.cos_add ((k : ℝ) * t) t
    have hsub := Real.cos_sub ((k : ℝ) * t) t
    rw [show (k : ℝ) * t + t = ((k + 1 : ℤ) : ℝ) * t by push_cast; ring] at hadd
    rw [show (k : ℝ) * t - t = ((k - 1 : ℤ) : ℝ) * t by push_cast; ring] at hsub
    linarith
  simp_rw [htrig]
  have hc (m : ℤ) : IntervalIntegrable (fun t ↦ Real.cos ((m : ℝ) * t))
      MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_sub ((hc k).sub ((hc (k + 1)).const_mul _))
      ((hc (k - 1)).const_mul _),
    intervalIntegral.integral_sub (hc k) ((hc (k + 1)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_zero_pi k, integral_cos_int_mul_zero_pi (k + 1),
    integral_cos_int_mul_zero_pi (k - 1)]
  by_cases h0 : k = 0
  · subst h0; norm_num
  · rw [ite_eq_right h0]
    by_cases h1 : k = 1
    · subst h1; simp; ring
    · by_cases hm1 : k = -1
      · subst hm1; simp; ring
      · have hor : ¬(k = 1 ∨ k = -1) := fun h ↦ h.elim h1 hm1
        have hp : k + 1 ≠ 0 := by omega
        have hm : k - 1 ≠ 0 := by omega
        simp [h0, hor, hp, hm]

private lemma integral_squareCenteredChar_mul_one_sub_cos {s : ℕ} (hs : 1 ≤ s) :
    (1 / Real.pi) *
        ∫ t in (0 : ℝ)..Real.pi, squareCenteredChar s t * (1 - Real.cos t) =
      (boxPartitionCount (2 * s ^ 2) (2 * s) (2 * s) : ℝ) -
        (boxPartitionCount (2 * s ^ 2 - 1) (2 * s) (2 * s) : ℝ) := by
  have heq : ∀ t : ℝ, squareCenteredChar s t * (1 - Real.cos t) =
      ∑ r ∈ Finset.range (4 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) (2 * s) : ℝ) *
          (Real.cos ((((r : ℤ) - (2 * s ^ 2 : ℤ) : ℤ) : ℝ) * t) * (1 - Real.cos t)) := by
    intro t; rw [squareCenteredChar_eq_sum_cos, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc]; congr 3; push_cast; ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_one_sub_cos_zero_pi]
    set M : ℕ := 2 * s ^ 2
    have hMpos : 1 ≤ M := by dsimp only [M]; nlinarith
    have h4M : 2 * s * (2 * s) = 2 * M := by dsimp only [M]; ring
    have hsymm : boxPartitionCount (M + 1) (2 * s) (2 * s) =
        boxPartitionCount (M - 1) (2 * s) (2 * s) := by
      have h := boxPartitionCount_sub_mul (M - 1) (2 * s) (2 * s) (by omega)
      rwa [show 2 * s * (2 * s) - (M - 1) = M + 1 by omega] at h
    have hterm : ∀ r ∈ Finset.range (4 * s ^ 2 + 1),
        (boxPartitionCount r (2 * s) (2 * s) : ℝ) *
            (if (r : ℤ) - (M : ℤ) = 0 then Real.pi
             else if (r : ℤ) - (M : ℤ) = 1 ∨ (r : ℤ) - (M : ℤ) = -1 then -(Real.pi / 2)
             else 0) =
          (if r = M then (boxPartitionCount r (2 * s) (2 * s) : ℝ) * Real.pi else 0) +
          (if r = M - 1 then (boxPartitionCount r (2 * s) (2 * s) : ℝ) * -(Real.pi / 2) else 0) +
          (if r = M + 1 then
            (boxPartitionCount r (2 * s) (2 * s) : ℝ) * -(Real.pi / 2) else 0) := by
      intro r _
      by_cases h0 : r = M
      · subst h0; simp [show M ≠ M - 1 by omega]
      · by_cases h1 : r = M - 1
        · subst h1
          have hz1 : ((M - 1 : ℕ) : ℤ) - (M : ℤ) = -1 := by omega
          simp [hz1, show M - 1 ≠ M by omega, show M - 1 ≠ M + 1 by omega]
        · by_cases h2 : r = M + 1
          · subst h2
            simp [show M + 1 ≠ M - 1 by omega]
          · have hz0 : (r : ℤ) - (M : ℤ) ≠ 0 := by omega
            have hz1 : ¬((r : ℤ) - (M : ℤ) = 1 ∨ (r : ℤ) - (M : ℤ) = -1) := by omega
            simp [h0, h1, h2, hz0, hz1]
    have hM_cast : (2 * (s : ℤ) ^ 2 : ℤ) = (M : ℤ) := by dsimp only [M]; push_cast; rfl
    simp_rw [hM_cast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hrange : 4 * s ^ 2 + 1 = 2 * M + 1 := by dsimp only [M]; ring
    rw [hrange]
    simp only [Finset.sum_ite_eq', Finset.mem_range, show M < 2 * M + 1 by omega,
      show M - 1 < 2 * M + 1 by omega, show M + 1 < 2 * M + 1 by omega, ↓reduceIte, hsymm]
    field_simp [Real.pi_pos.ne']; ring
  · intro _ _
    exact (continuous_const.mul ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).mul
        (continuous_const.sub Real.continuous_cos))).intervalIntegrable 0 Real.pi

/-! ### Part 4: Sine product positivity and main-peak lower bound -/

private lemma squareCenteredChar_eq_sin_prod {s : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ Real.pi / (2 * s)) :
    squareCenteredChar s t =
      ∏ j ∈ Finset.Icc 1 (2 * s),
        Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) := by
  have hsin : ∀ j ∈ Finset.Icc 1 (2 * s), Real.sin ((j : ℝ) * t / 2) ≠ 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ 2 * s := (Finset.mem_Icc.mp hj).2
    have h2s : (0 : ℝ) < 2 * (s : ℝ) := by
      have : 1 ≤ 2 * s := by omega
      have hcast : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by positivity
      simpa using hcast
    have hjt : (j : ℝ) * t ≤ Real.pi :=
      (mul_le_mul (by exact_mod_cast hj2) ht1 ht0.le h2s.le).trans_eq (mul_div_cancel₀ _ h2s.ne')
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hre := congrArg Complex.re (qBinom_eval_exp_prod_eq_sin_prod (2 * s) hsin)
  rw [Complex.ofReal_re] at hre
  unfold squareCenteredChar
  have harg : -((2 * (s : ℝ) ^ 2 : ℝ) * t : ℂ) * Complex.I =
      -((((2 * s : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ) : ℝ) * (t : ℂ) / 2) * Complex.I := by
    push_cast; ring
  rw [show 4 * s = 2 * (2 * s) by omega, harg, hre]
  exact Finset.prod_congr rfl fun j _ ↦ by push_cast; rfl

private lemma squareCenteredChar_nonneg {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / (2 * s)) :
    0 ≤ squareCenteredChar s t := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · unfold squareCenteredChar; simp [QAnalogue.qBinom_one_left]
  · rw [squareCenteredChar_eq_sin_prod htpos ht1]
    refine Finset.prod_nonneg fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ 2 * s := (Finset.mem_Icc.mp hj).2
    have h2s : (0 : ℝ) < 2 * s := by positivity
    have hden : 0 < Real.sin ((j : ℝ) * t / 2) := by
      have hjt : (j : ℝ) * t ≤ Real.pi :=
        (mul_le_mul (by exact_mod_cast hj2) ht1 htpos.le h2s.le).trans_eq
          (mul_div_cancel₀ _ h2s.ne')
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hnum : 0 ≤ Real.sin (((2 * s + j : ℕ) : ℝ) * t / 2) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have hjle : ((2 * s + j : ℕ) : ℝ) ≤ 4 * s := by
        exact_mod_cast (show 2 * s + j ≤ 4 * s by omega)
      calc ((2 * s + j : ℕ) : ℝ) * t / 2 ≤ (4 * s : ℝ) * (Real.pi / (2 * s)) / 2 := by gcongr
        _ = Real.pi := by field_simp [h2s.ne']; ring
    exact div_nonneg hnum hden.le

private lemma squareCenteredChar_peak_lower {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / (2 * ((2 * s : ℝ) ^ (2 : ℕ)))) :
    ((4 * s).choose (2 * s) : ℝ) * Real.exp (-1) ≤ squareCenteredChar s t := by
  set N : ℕ := 2 * s
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by positivity
  have hNcast : (N : ℝ) = 2 * (s : ℝ) := by push_cast [N]; rfl
  have ht_pi : t ≤ Real.pi / (2 * s) := by
    have h1 : 1 / (2 * (N : ℝ) ^ (2 : ℕ)) ≤ Real.pi / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith [Real.pi_gt_three]
    rw [← hNcast] at ht1 ⊢
    exact ht1.trans h1
  have ht1N : t ≤ 1 / (2 * (N : ℝ) ^ (2 : ℕ)) := by rwa [← hNcast] at ht1
  rw [squareCenteredChar_eq_sin_prod ht0 ht_pi]
  have hbound : ∀ j ∈ Finset.Icc 1 N,
      (((N + j : ℕ) : ℝ) / (j : ℝ)) * Real.exp (-((((N + j : ℕ) : ℝ) * t / 2) ^ 2)) ≤
        Real.sin (((N + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj2 : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hNj : ((N + j : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show N + j ≤ 2 * N by omega)
    have hx_pos : 0 < ((N + j : ℕ) : ℝ) * t / 2 := by positivity
    have hx_le1 : ((N + j : ℕ) : ℝ) * t / 2 ≤ 1 := by
      calc ((N + j : ℕ) : ℝ) * t / 2
          ≤ (2 * (N : ℝ)) * (1 / (2 * (N : ℝ) ^ (2 : ℕ))) / 2 := by
            gcongr
        _ = 1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hnum : ((N + j : ℕ) : ℝ) * t / 2 * Real.exp (-((((N + j : ℕ) : ℝ) * t / 2) ^ 2)) ≤
        Real.sin (((N + j : ℕ) : ℝ) * t / 2) :=
      (mul_le_mul_of_nonneg_left (exp_neg_sq_le_cos hx_pos.le hx_le1) hx_pos.le).trans
        (mul_cos_le_sin hx_pos.le (by linarith [Real.pi_gt_three]))
    have hy_pos : 0 < (j : ℝ) * t / 2 := by positivity
    have hden_pos : 0 < Real.sin ((j : ℝ) * t / 2) := by
      have hy_le : (j : ℝ) * t / 2 ≤ ((N + j : ℕ) : ℝ) * t / 2 := by
        gcongr; exact_mod_cast Nat.le_add_left j N
      exact Real.sin_pos_of_pos_of_lt_pi hy_pos (by linarith [Real.pi_gt_three])
    calc (((N + j : ℕ) : ℝ) / (j : ℝ)) * Real.exp (-((((N + j : ℕ) : ℝ) * t / 2) ^ 2))
        = (((N + j : ℕ) : ℝ) * t / 2 * Real.exp (-((((N + j : ℕ) : ℝ) * t / 2) ^ 2))) /
            ((j : ℝ) * t / 2) := by
          have hjpos : (0 : ℝ) < j := by positivity
          field_simp [hjpos.ne', ht0.ne']
      _ ≤ Real.sin (((N + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) :=
          div_le_div₀ (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [Real.pi_gt_three])).le
            hnum hden_pos (Real.sin_lt hy_pos).le
  have hprod_le :
      ∏ j ∈ Finset.Icc 1 N,
          (((N + j : ℕ) : ℝ) / (j : ℝ)) * Real.exp (-((((N + j : ℕ) : ℝ) * t / 2) ^ 2)) ≤
        ∏ j ∈ Finset.Icc 1 N,
          Real.sin (((N + j : ℕ) : ℝ) * t / 2) / Real.sin ((j : ℝ) * t / 2) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hbound
  have hch := prod_ratio_Icc_eq_choose (r := 2 * N) (j := N) (by omega)
  rw [show 2 * N - N = N by omega] at hch
  rw [Finset.prod_mul_distrib, hch, ← Real.exp_sum, show 2 * N = 4 * s by omega] at hprod_le
  refine le_trans ?_ hprod_le
  gcongr
  have hsum_le : ∑ j ∈ Finset.Icc 1 N, (((N + j : ℕ) : ℝ) * t / 2) ^ 2 ≤ 1 := by
    calc ∑ j ∈ Finset.Icc 1 N, (((N + j : ℕ) : ℝ) * t / 2) ^ 2
        ≤ ∑ _j ∈ Finset.Icc 1 N, ((1 : ℝ) / (2 * (N : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hNj : ((N + j : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
            exact_mod_cast (show N + j ≤ 2 * N by have := (Finset.mem_Icc.mp hj).2; omega)
          have h1 : ((N + j : ℕ) : ℝ) * t / 2 ≤ 1 / (2 * (N : ℝ)) := by
            calc ((N + j : ℕ) : ℝ) * t / 2
                ≤ (2 * (N : ℝ)) * (1 / (2 * (N : ℝ) ^ (2 : ℕ))) / 2 := by gcongr
              _ = 1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ = 1 / (4 * (N : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp [hNpos.ne']; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Finset.sum_neg_distrib]; linarith

private lemma main_peak_integral_lower {s : ℕ} (hs : 1 ≤ s) :
    (1 / (1280 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) ≤
      (1 / Real.pi) *
        ∫ t in (0 : ℝ)..(Real.pi / (2 * s)), squareCenteredChar s t * (1 - Real.cos t) := by
  set N : ℕ := 2 * s
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by positivity
  set a : ℝ := 1 / (4 * (N : ℝ) ^ (2 : ℕ))
  set b : ℝ := 1 / (2 * (N : ℝ) ^ (2 : ℕ))
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hNpos]
  have hb_pi : b ≤ Real.pi / N := by
    dsimp only [b]; rw [div_le_div_iff₀ (by positivity) hNpos]; nlinarith [Real.pi_gt_three]
  have hcont : Continuous (fun t ↦ squareCenteredChar s t * (1 - Real.cos t)) :=
    (continuous_squareCenteredChar s).mul (continuous_const.sub Real.continuous_cos)
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / N),
      0 ≤ squareCenteredChar s t * (1 - Real.cos t) := fun t ht ↦
    mul_nonneg (squareCenteredChar_nonneg hs ht.1 (by simpa [N] using ht.2))
      (by linarith [Real.cos_le_one t])
  have hmono_int :
      ∫ t in a..b, squareCenteredChar s t * (1 - Real.cos t) ≤
        ∫ t in (0 : ℝ)..(Real.pi / N), squareCenteredChar s t * (1 - Real.cos t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 a)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 b)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) b (Real.pi / N))
    have hi1 : 0 ≤ ∫ t in (0 : ℝ)..a, squareCenteredChar s t * (1 - Real.cos t) :=
      intervalIntegral.integral_nonneg ha_pos.le fun t ht ↦
        hnonneg t ⟨ht.1, ht.2.trans (hab.trans hb_pi)⟩
    have hi2 : 0 ≤ ∫ t in b..(Real.pi / N), squareCenteredChar s t * (1 - Real.cos t) :=
      intervalIntegral.integral_nonneg hb_pi fun t ht ↦
        hnonneg t ⟨ha_pos.le.trans (hab.trans ht.1), ht.2⟩
    linarith
  have hpoint : ∀ t ∈ Set.Icc a b,
      ((2 * N).choose N : ℝ) * Real.exp (-1) * (a ^ 2 / 5) ≤
        squareCenteredChar s t * (1 - Real.cos t) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hchar := squareCenteredChar_peak_lower hs htpos (by simpa [N, b] using ht.2)
    rw [show 4 * s = 2 * N by omega] at hchar
    have ht_half : t ≤ Real.pi / 2 :=
      (ht.2.trans hb_pi).trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hNR)
    have hcos : a ^ 2 / 5 ≤ 1 - Real.cos t :=
      (by gcongr; exact ht.1 : a ^ 2 / 5 ≤ t ^ 2 / 5).trans
        (sq_div_five_le_one_sub_cos htpos.le ht_half)
    have hchar_nn : 0 ≤ squareCenteredChar s t :=
      squareCenteredChar_nonneg hs htpos.le (by simpa [N] using ht.2.trans hb_pi)
    exact mul_le_mul hchar hcos (by positivity) hchar_nn
  have hlow_int :
      (b - a) * (((2 * N).choose N : ℝ) * Real.exp (-1) * (a ^ 2 / 5)) ≤
        ∫ t in a..b, squareCenteredChar s t * (1 - Real.cos t) := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h
  have hchoose : (4 : ℝ) ^ N / (2 * (N : ℝ)) ≤ ((2 * N).choose N : ℝ) := by
    have hnat := Nat.four_pow_le_two_mul_self_mul_centralBinom N (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose] at hnat
    rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast hnat
  have hba : b - a = 1 / (4 * (N : ℝ) ^ (2 : ℕ)) := by
    dsimp only [a, b]; field_simp [hNpos.ne']; ring
  have h1 : (b - a) * (((4 : ℝ) ^ N / (2 * (N : ℝ))) * Real.exp (-1) * (a ^ 2 / 5)) =
      (1 / (640 * Real.exp 1)) * ((4 : ℝ) ^ N / (N : ℝ) ^ (7 : ℕ)) := by
    rw [hba, Real.exp_neg]; dsimp only [a]; field_simp [hNpos.ne', (Real.exp_pos 1).ne']; ring
  have hc : 1 / (1280 * Real.pi * Real.exp 1) ≤ (1 / Real.pi) * (1 / (640 * Real.exp 1)) := by
    rw [show (1 / Real.pi) * (1 / (640 * Real.exp 1)) = 1 / (640 * (Real.pi * Real.exp 1)) by ring,
      show 1 / (1280 * Real.pi * Real.exp 1) = 1 / (1280 * (Real.pi * Real.exp 1)) by ring]
    gcongr; norm_num
  have hfinal :
      (1 / (1280 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ N / (N : ℝ) ^ (7 : ℕ)) ≤
        (1 / Real.pi) *
          ∫ t in (0 : ℝ)..(Real.pi / N), squareCenteredChar s t * (1 - Real.cos t) :=
    calc _ ≤ (1 / Real.pi) * ((1 / (640 * Real.exp 1)) * ((4 : ℝ) ^ N / (N : ℝ) ^ (7 : ℕ))) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (1 / Real.pi) *
            ((b - a) * (((4 : ℝ) ^ N / (2 * (N : ℝ))) * Real.exp (-1) * (a ^ 2 / 5))) := by rw [h1]
      _ ≤ (1 / Real.pi) *
            ((b - a) * (((2 * N).choose N : ℝ) * Real.exp (-1) * (a ^ 2 / 5))) := by gcongr
      _ ≤ _ := by gcongr; exact hlow_int.trans hmono_int
  simpa [N] using hfinal

/-! ### Part 5: Tail upper bound via $q$-Chu--Vandermonde and Chernoff estimate -/

private noncomputable def qBinomNormSum (m : ℕ) (q : ℂ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ‖QAnalogue.qBinom q m j‖

private lemma qBinomNormSum_nonneg (m : ℕ) (q : ℂ) : 0 ≤ qBinomNormSum m q :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_qBinom_le_qBinomNormSum {m k : ℕ} (hk : k ≤ m) (q : ℂ) :
    ‖QAnalogue.qBinom q m k‖ ≤ qBinomNormSum m q :=
  Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

private lemma qBinomNormSum_add_le {q : ℂ} (hq : ‖q‖ = 1) (m n : ℕ) :
    qBinomNormSum (m + n) q ≤ qBinomNormSum m q * qBinomNormSum n q := by
  unfold qBinomNormSum
  calc ∑ k ∈ Finset.range (m + n + 1), ‖QAnalogue.qBinom q (m + n) k‖
      ≤ ∑ k ∈ Finset.range (m + n + 1),
          ∑ j ∈ Finset.range (k + 1),
            ‖QAnalogue.qBinom q m j‖ * ‖QAnalogue.qBinom q n (k - j)‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [PaperLib.QAnalogue.qBinom_add_eq_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [norm_mul, norm_pow, hq, one_pow, one_mul, le_rfl]
    _ = (∑ j ∈ Finset.range (m + 1), ‖QAnalogue.qBinom q m j‖) *
          (∑ l ∈ Finset.range (n + 1), ‖QAnalogue.qBinom q n l‖) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product', Finset.sum_sigma']
        let S := ((Finset.range (m + n + 1)).sigma (fun k ↦ Finset.range (k + 1))).filter
          (fun p ↦ p.2 ≤ m ∧ p.1 - p.2 ≤ n)
        have hzero :
            ∑ p ∈ (Finset.range (m + n + 1)).sigma (fun k ↦ Finset.range (k + 1)),
                ‖QAnalogue.qBinom q m p.2‖ * ‖QAnalogue.qBinom q n (p.1 - p.2)‖ =
              ∑ p ∈ S, ‖QAnalogue.qBinom q m p.2‖ * ‖QAnalogue.qBinom q n (p.1 - p.2)‖ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpS hp ↦ ?_
          rcases not_and_or.mp (fun hc ↦ hp (Finset.mem_filter.mpr ⟨hpS, hc⟩)) with h1 | h2
          · rw [QAnalogue.qBinom_eq_zero_of_lt q (not_le.mp h1), norm_zero, zero_mul]
          · rw [QAnalogue.qBinom_eq_zero_of_lt q (not_le.mp h2), norm_zero, mul_zero]
        rw [hzero]
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1 - p.2))
          (fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have hle₁ : p₁.2 ≤ p₁.1 :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp
                (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2)
            have hle₂ : p₂.2 ≤ p₂.1 :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp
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

private lemma qBinomNormSum_mul_add_le {q : ℂ} (hq : ‖q‖ = 1) (d r rem : ℕ) :
    qBinomNormSum (d * r + rem) q ≤ 2 ^ rem * (qBinomNormSum r q) ^ d := by
  have hmul : qBinomNormSum (d * r) q ≤ (qBinomNormSum r q) ^ d := by
    induction d with
    | zero => unfold qBinomNormSum; simp
    | succ d ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (qBinomNormSum_add_le hq (d * r) r).trans
        (mul_le_mul_of_nonneg_right ih (qBinomNormSum_nonneg r q))
  have hrem (m : ℕ) : qBinomNormSum (m + rem) q ≤ 2 ^ rem * qBinomNormSum m q := by
    induction rem with
    | zero => simp
    | succ k ih =>
      have h1 : qBinomNormSum 1 q = 2 := by
        unfold qBinomNormSum; simp [Finset.sum_range_succ]; norm_num
      rw [← Nat.add_assoc, pow_succ]
      calc qBinomNormSum (m + k + 1) q ≤ qBinomNormSum (m + k) q * qBinomNormSum 1 q :=
            qBinomNormSum_add_le hq (m + k) 1
        _ = 2 * qBinomNormSum (m + k) q := by rw [h1, mul_comm]
        _ ≤ 2 * (2 ^ k * qBinomNormSum m q) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 ^ k * 2 * qBinomNormSum m q := by ring
  exact (hrem (d * r)).trans (mul_le_mul_of_nonneg_left hmul (by positivity))

private lemma norm_qBinom_exp_le {r j : ℕ} (hj : j ≤ r) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ Real.pi / (2 * r)) :
    ‖QAnalogue.qBinom (Complex.exp ((2 * u : ℂ) * Complex.I)) r j‖ ≤
      (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hrR : (0 : ℝ) < r := by have : 0 < r := lt_of_lt_of_le hjpos hj; positivity
    have heval := congrArg (Polynomial.eval (Complex.exp ((2 * u : ℂ) * Complex.I)))
      (PaperLib.RepresentationTheory.SymmetricGroup.polyQBinom_mul_prod_one_sub_X_pow ℂ j (r - j))
    simp only [Polynomial.eval_mul, QAnalogue.eval_polyQBinom, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
      ← Complex.exp_nat_mul] at heval
    rw [show j + (r - j) = r by omega] at heval
    have hnorm := congrArg norm heval
    simp only [norm_mul, norm_prod] at hnorm
    have hfac (m : ℕ) :
        ∏ i ∈ Finset.Icc 1 j,
            ‖1 - Complex.exp ((m + i : ℕ) * ((2 * u : ℂ) * Complex.I))‖ =
          2 ^ j * ∏ i ∈ Finset.Icc 1 j, |Real.sin (((m + i : ℕ) : ℝ) * u)| := by
      have hterm (i : ℕ) :
          ‖1 - Complex.exp ((m + i : ℕ) * ((2 * u : ℂ) * Complex.I))‖ =
            2 * |Real.sin (((m + i : ℕ) : ℝ) * u)| := by
        have h1 := norm_one_sub_exp_mul_I (2 * ((m + i : ℕ) : ℝ) * u)
        rw [show (2 * ((m + i : ℕ) : ℝ) * u) / 2 = ((m + i : ℕ) : ℝ) * u by ring] at h1
        have harg : ((2 * ((m + i : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I =
            (m + i : ℕ) * ((2 * u : ℂ) * Complex.I) := by push_cast; ring
        rw [← harg]; exact h1
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, Nat.add_sub_cancel]
    have hL := hfac 0; simp only [zero_add] at hL
    rw [hL, hfac (r - j)] at hnorm
    have hiu_le (k : ℕ) (hk : k ≤ r) : (k : ℝ) * u ≤ Real.pi / 2 :=
      calc (k : ℝ) * u ≤ (r : ℝ) * (Real.pi / (2 * (r : ℝ))) :=
            mul_le_mul (by exact_mod_cast hk) hu1 hu0.le hrR.le
        _ = Real.pi / 2 := by field_simp [hrR.ne']
    have hsin_pos : ∀ i ∈ Finset.Icc 1 j, 0 < Real.sin ((i : ℝ) * u) := fun i hi ↦
      Real.sin_pos_of_pos_of_lt_pi (by have := (Finset.mem_Icc.mp hi).1; positivity)
        (by linarith [hiu_le i ((Finset.mem_Icc.mp hi).2.trans hj), Real.pi_pos])
    have hsin_num_pos : ∀ i ∈ Finset.Icc 1 j, 0 < Real.sin (((r - j + i : ℕ) : ℝ) * u) :=
      fun i hi ↦
        Real.sin_pos_of_pos_of_lt_pi (by have := (Finset.mem_Icc.mp hi).1; positivity)
          (by have := (Finset.mem_Icc.mp hi).2
              linarith [hiu_le (r - j + i) (by omega), Real.pi_pos])
    have hprod_eq :
        ‖QAnalogue.qBinom (Complex.exp ((2 * u : ℂ) * Complex.I)) r j‖ =
          ∏ i ∈ Finset.Icc 1 j,
            Real.sin (((r - j + i : ℕ) : ℝ) * u) / Real.sin ((i : ℝ) * u) := by
      rw [Finset.prod_congr rfl fun i hi ↦ abs_of_pos (hsin_pos i hi),
        Finset.prod_congr rfl fun i hi ↦ abs_of_pos (hsin_num_pos i hi)] at hnorm
      have hden_pos : 0 < ∏ i ∈ Finset.Icc 1 j, Real.sin ((i : ℝ) * u) := Finset.prod_pos hsin_pos
      rw [Finset.prod_div_distrib]
      apply mul_right_cancel₀ hden_pos.ne'
      rw [div_mul_cancel₀ _ hden_pos.ne']
      exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ j ≠ 0) (by linarith)
    rw [hprod_eq]
    have hterm_le : ∀ i ∈ Finset.Icc 1 j,
        Real.sin (((r - j + i : ℕ) : ℝ) * u) / Real.sin ((i : ℝ) * u) ≤
          (((r - j + i : ℕ) : ℝ) / (i : ℝ)) *
            Real.exp (-((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6)) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hi2 : i ≤ j := (Finset.mem_Icc.mp hi).2
      have hsd := sin_div_le_sin_div_mul_exp (by positivity : 0 < (i : ℝ) * u)
        (by gcongr; exact_mod_cast Nat.le_add_left i (r - j)) (hiu_le (r - j + i) (by omega))
      have hipos : (0 : ℝ) < i := by positivity
      have hbpos : (0 : ℝ) < ((r - j + i : ℕ) : ℝ) * u := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsd hbpos.le
      rw [mul_div_cancel₀ _ hbpos.ne'] at hmul
      rw [div_le_iff₀ (hsin_pos i hi)]
      refine hmul.trans_eq ?_
      have hexp_eq :
          -((((r - j + i : ℕ) : ℝ) * u) ^ 2 - ((i : ℝ) * u) ^ 2) / 6 =
            -((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6) := by ring
      rw [hexp_eq]
      field_simp [hu0.ne', hipos.ne']
    have hprod_bound :
        ∏ i ∈ Finset.Icc 1 j,
            Real.sin (((r - j + i : ℕ) : ℝ) * u) / Real.sin ((i : ℝ) * u) ≤
          ∏ i ∈ Finset.Icc 1 j,
            ((((r - j + i : ℕ) : ℝ) / (i : ℝ)) *
              Real.exp (-((((r - j + i : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) * u ^ 2 / 6))) :=
      Finset.prod_le_prod₀
        (fun i hi ↦ div_nonneg (hsin_num_pos i hi).le (hsin_pos i hi).le) hterm_le
    rw [Finset.prod_mul_distrib, prod_ratio_Icc_eq_choose hj, ← Real.exp_sum] at hprod_bound
    have hsum_i : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      intro n; induction n with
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

private lemma sum_choose_quarter_le (r : ℕ) :
    ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ 4 * j < r), (r.choose j : ℝ) ≤
      (176 / 100 : ℝ) ^ r := by
  have hmul :
      (3 / 4 : ℝ) ^ r *
          ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ 4 * j < r), (r.choose j : ℝ) ≤
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * ((3 / 4 : ℝ) ^ (4 * j)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ 4 * j < r),
            (r.choose j : ℝ) * ((3 / 4 : ℝ) ^ (4 * j)) :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hj).2.le)
              (by positivity)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
  have hbinom : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * ((3 / 4 : ℝ) ^ (4 * j)) =
      (337 / 256 : ℝ) ^ r := by
    have h := add_pow ((3 / 4 : ℝ) ^ (4 : ℕ)) (1 : ℝ) r
    rw [show (3 / 4 : ℝ) ^ (4 : ℕ) + 1 = 337 / 256 by norm_num] at h
    rw [h]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, ← pow_mul, mul_comm]
  rw [hbinom] at hmul
  have hdiv : ∑ j ∈ (Finset.range (r + 1)).filter (fun j ↦ 4 * j < r), (r.choose j : ℝ) ≤
      ((337 / 256 : ℝ) / (3 / 4 : ℝ)) ^ r := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]; exact hmul
  exact hdiv.trans (pow_le_pow_left₀ (by positivity) (by norm_num) r)

private lemma qBinomNormSum_exp_le_small {r : ℕ} (hr : 2 ≤ r) (hr55 : r ≤ 55) {u : ℝ}
    (hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2)
    (hsum_le : qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)) :
    qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤ (1998 / 1000 : ℝ) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hsum_choose : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  have hsplit :
      ∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        2 + (8 / 9 : ℝ) * ((2 : ℝ) ^ r - 2) := by
    have hterm_bnd : ∀ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
          (8 / 9 : ℝ) * (r.choose j : ℝ) + (if j = 0 then (1 / 9 : ℝ) else 0) +
            (if j = r then (1 / 9 : ℝ) else 0) := by
      intro j hj
      have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases h0 : j = 0
      · subst h0; simp [show (0 : ℕ) ≠ r by omega]; norm_num
      · by_cases hr' : j = r
        · subst hr'; simp [h0]; norm_num
        · simp only [h0, hr', ↓reduceIte, add_zero]
          have hprod_ge : r - 1 ≤ j * (r - j) := by
            have hj1 : 1 ≤ j := by omega
            have hsub1 : 1 ≤ r - j := by omega
            have hfactor : (j - 1) * (r - j - 1) ≥ 0 := Nat.zero_le _
            zify [hj1, hsub1, hjle, show 1 ≤ r by omega] at hfactor ⊢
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
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (by positivity)
    refine (Finset.sum_le_sum hterm_bnd).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_choose,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_range, show 0 < r + 1 by omega, show r < r + 1 by omega, ↓reduceIte]
    ring
  have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ r :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)).trans_le (pow_le_pow_right₀ (by norm_num) hr)
  have hstep2 : (17 / 18 : ℝ) ≤ 1 - (r : ℝ) * (1 / 1000 : ℝ) := by
    have : (r : ℝ) ≤ 55 := by exact_mod_cast hr55
    linarith
  rw [show (1998 / 1000 : ℝ) ^ r = (2 : ℝ) ^ r * (1 - 1 / 1000 : ℝ) ^ r by
    rw [← mul_pow]; norm_num]
  calc _ ≤ 2 + (8 / 9 : ℝ) * ((2 : ℝ) ^ r - 2) := hsum_le.trans hsplit
    _ ≤ (17 / 18 : ℝ) * (2 : ℝ) ^ r := by linarith
    _ ≤ (1 - (r : ℝ) * (1 / 1000 : ℝ)) * (2 : ℝ) ^ r := by gcongr
    _ ≤ (1 - (1 / 1000 : ℝ)) ^ r * (2 : ℝ) ^ r := by
        gcongr; exact one_sub_mul_le_pow r (by norm_num)
    _ = _ := mul_comm _ _

private lemma qBinomNormSum_exp_le_large {r : ℕ} (hr56 : 56 ≤ r) {u : ℝ}
    (hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2)
    (hsum_le : qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)) :
    qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤ (1998 / 1000 : ℝ) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hsum_choose : ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) = (2 : ℝ) ^ r := by
    exact_mod_cast Nat.sum_range_choose r
  let M := (Finset.range (r + 1)).filter (fun j ↦ r ≤ 4 * j ∧ 4 * j ≤ 3 * r)
  let TL := (Finset.range (r + 1)).filter (fun j ↦ 4 * j < r)
  let TR := (Finset.range (r + 1)).filter (fun j ↦ 3 * r < 4 * j)
  have hterm_le_one (j : ℕ) :
      (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        (r.choose j : ℝ) :=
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
    · intro hj; by_cases h1 : 4 * j < r
      · exact Or.inl (Or.inr ⟨hj, h1⟩)
      · by_cases h2 : 3 * r < 4 * j
        · exact Or.inr ⟨hj, h2⟩
        · exact Or.inl (Or.inl ⟨hj, by omega, by omega⟩)
    · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
  have hTR_eq_TL : ∑ j ∈ TR, (r.choose j : ℝ) = ∑ j ∈ TL, (r.choose j : ℝ) :=
    Finset.sum_bij (fun j _ ↦ r - j)
      (fun j hj ↦ by simp only [TR, TL, Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ h₁ j₂ h₂ heq ↦ by
        simp only [TR, Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega)
      (fun k hk ↦ by
        simp only [TL, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨r - k, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
      (fun j hj ↦ by
        simp only [TR, Finset.mem_filter, Finset.mem_range] at hj
        rw [Nat.choose_symm (by omega)])
  have hM_bound :
      ∑ j ∈ M, (r.choose j : ℝ) *
          Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤ (64 / 33 : ℝ) ^ r := by
    have hexp_mid : ∀ j ∈ M,
        Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤ (32 / 33 : ℝ) ^ r := by
      intro j hj
      simp only [M, Finset.mem_filter, Finset.mem_range] at hj
      have h1 : (r : ℝ) ≤ 4 * (j : ℝ) := by exact_mod_cast hj.2.1
      have h2 : 4 * (j : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hj.2.2
      have hsub : ((r - j : ℕ) : ℝ) = (r : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hcube : (3 / 16 : ℝ) * (r : ℝ) ^ 3 ≤ ((j * (r - j) * (r + 1) : ℕ) : ℝ) := by
        push_cast; have hprod : (3 / 16 : ℝ) * (r : ℝ) ^ 2 ≤ (j : ℝ) * ((r - j : ℕ) : ℝ) := by
          rw [hsub]; nlinarith
        nlinarith [show 0 ≤ (j : ℝ) * ((r - j : ℕ) : ℝ) by positivity]
      have hm := mul_le_mul hcube hu2_ge (by positivity) (by positivity)
      rw [show (3 / 16 : ℝ) * (r : ℝ) ^ 3 * (1 / (r : ℝ) ^ 2) = (3 / 16 : ℝ) * (r : ℝ) by
        field_simp [hrpos.ne']] at hm
      calc Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6)
          ≤ Real.exp (-(r : ℝ) / 32) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(1 / 32 : ℝ))) ^ r := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ ((1 + (1 / 32 : ℝ))⁻¹) ^ r := by gcongr; exact exp_neg_le_inv_one_add (by norm_num)
        _ = (32 / 33 : ℝ) ^ r := by norm_num
    have hM_sub : ∑ j ∈ M, (r.choose j : ℝ) ≤ (2 : ℝ) ^ r := by
      rw [← hsum_choose]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity
    calc _ ≤ (∑ j ∈ M, (r.choose j : ℝ)) * (32 / 33 : ℝ) ^ r := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hexp_mid j hj) (by positivity)
      _ ≤ (2 : ℝ) ^ r * (32 / 33 : ℝ) ^ r := mul_le_mul_of_nonneg_right hM_sub (by positivity)
      _ = (64 / 33 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  have hsplit : ∑ j ∈ Finset.range (r + 1),
      (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) ≤
        (64 / 33 : ℝ) ^ r + 2 * (176 / 100 : ℝ) ^ r := by
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hL := Finset.sum_le_sum (s := TL) fun j _ ↦ hterm_le_one j
    have hR := Finset.sum_le_sum (s := TR) fun j _ ↦ hterm_le_one j
    linarith [hTR_eq_TL, hM_bound, sum_choose_quarter_le r]
  have h1 : (64 / 33 : ℝ) ^ r ≤ (1 / 2 : ℝ) * (1998 / 1000 : ℝ) ^ r := by
    rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (1998 / 1000 : ℝ) ^ r), ← div_pow]
    calc ((64 / 33 : ℝ) / (1998 / 1000 : ℝ)) ^ r
        ≤ (98 / 100 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by norm_num) r
      _ ≤ (98 / 100 : ℝ) ^ (56 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr56
      _ ≤ 1 / 2 := by norm_num
  have h2 : 2 * (176 / 100 : ℝ) ^ r ≤ (1 / 2 : ℝ) * (1998 / 1000 : ℝ) ^ r := by
    have hdiv : ((176 / 100 : ℝ) / (1998 / 1000 : ℝ)) ^ r ≤ 1 / 4 :=
      calc ((176 / 100 : ℝ) / (1998 / 1000 : ℝ)) ^ r
          ≤ (9 / 10 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by norm_num) r
        _ ≤ (9 / 10 : ℝ) ^ (56 : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr56
        _ ≤ 1 / 4 := by norm_num
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (1998 / 1000 : ℝ) ^ r)] at hdiv
    linarith
  linarith [hsum_le.trans hsplit]

private lemma qBinomNormSum_exp_le_of_mem {r : ℕ} (hr : 2 ≤ r) {u : ℝ}
    (hu0 : Real.pi / (3 * r) ≤ u) (hu1 : u ≤ Real.pi / (2 * r)) :
    qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤ (1998 / 1000 : ℝ) ^ r := by
  have hrpos : (0 : ℝ) < r := by positivity
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu0
  have hu2_ge : 1 / (r : ℝ) ^ 2 ≤ u ^ 2 := by
    have hu_ge : 1 / (r : ℝ) ≤ u :=
      (by rw [div_le_div_iff₀ hrpos (by positivity)]
          nlinarith [Real.pi_gt_three, hrpos] :
        1 / (r : ℝ) ≤ Real.pi / (3 * (r : ℝ))).trans hu0
    rw [show 1 / (r : ℝ) ^ 2 = (1 / (r : ℝ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hu_ge 2
  have hsum_le : qBinomNormSum r (Complex.exp ((2 * u : ℂ) * Complex.I)) ≤
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * Real.exp (-((j * (r - j) * (r + 1) : ℕ) : ℝ) * u ^ 2 / 6) :=
    Finset.sum_le_sum fun j hj ↦
      norm_qBinom_exp_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hupos hu1
  by_cases hr55 : r ≤ 55
  · exact qBinomNormSum_exp_le_small hr hr55 hu2_ge hsum_le
  · exact qBinomNormSum_exp_le_large (by omega) hu2_ge hsum_le

private lemma qBinomNormSum_two_le_of_pi_div_two_le {t : ℝ}
    (ht0 : Real.pi / 2 ≤ t) (ht1 : t ≤ Real.pi) :
    qBinomNormSum 2 (Complex.exp ((t : ℂ) * Complex.I)) ≤ (1998 / 1000 : ℝ) ^ (2 : ℕ) := by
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
  have hsum : qBinomNormSum 2 (Complex.exp ((t : ℂ) * Complex.I)) =
      2 + ‖QAnalogue.qBinom (Complex.exp ((t : ℂ) * Complex.I)) 2 1‖ := by
    unfold qBinomNormSum; simp [Finset.sum_range_succ]; ring
  rw [hsum, h1]; linarith [show (1998 / 1000 : ℝ) ^ (2 : ℕ) = 3.992004 by norm_num]

private lemma abs_squareCenteredChar_tail_le {s : ℕ} (hs : 1 ≤ s) {t : ℝ}
    (ht0 : Real.pi / (2 * s) ≤ t) (ht1 : t ≤ Real.pi) :
    |squareCenteredChar s t| ≤ (4 * (999 / 1000 : ℝ)) ^ (2 * s) := by
  set N : ℕ := 2 * s
  have hnorm_q : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := norm_exp_ofReal_mul_I t
  have hstep0 : |squareCenteredChar s t| ≤
      qBinomNormSum (2 * N) (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [show 2 * N = 4 * s by omega]
    exact (abs_squareCenteredChar_le_norm s t).trans
      (norm_qBinom_le_qBinomNormSum (by omega) _)
  refine hstep0.trans ?_
  by_cases hthalf : Real.pi / 2 ≤ t
  · have hmul := qBinomNormSum_mul_add_le hnorm_q N 2 0
    simp only [Nat.add_zero, pow_zero, one_mul, mul_comm N 2] at hmul
    calc _ ≤ (qBinomNormSum 2 (Complex.exp ((t : ℂ) * Complex.I))) ^ N := hmul
      _ ≤ ((1998 / 1000 : ℝ) ^ (2 : ℕ)) ^ N :=
          pow_le_pow_left₀ (qBinomNormSum_nonneg 2 _)
            (qBinomNormSum_two_le_of_pi_div_two_le hthalf ht1) N
      _ ≤ (4 * (999 / 1000 : ℝ)) ^ N := by gcongr; norm_num
  · push Not at hthalf
    have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
    set r : ℕ := Nat.floor (Real.pi / t)
    have hr2 : 2 ≤ r := Nat.le_floor (by rw [le_div_iff₀ htpos]; norm_num; linarith)
    have hr_le_div : (r : ℝ) ≤ Real.pi / t := Nat.floor_le (by positivity)
    have hrN : r ≤ N := by
      have hNpos : (0 : ℝ) < N := by positivity
      have hdiv_leN : Real.pi / t ≤ (N : ℝ) := by
        rw [div_le_iff₀ htpos]; linarith [(div_le_iff₀ hNpos).mp (by simpa [N] using ht0)]
      exact_mod_cast hr_le_div.trans hdiv_leN
    have hu_hi : t / 2 ≤ Real.pi / (2 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith [(le_div_iff₀ htpos).mp hr_le_div]
    have hu_lo : Real.pi / (3 * (r : ℝ)) ≤ t / 2 := by
      have h1 := (div_lt_iff₀ htpos).mp (Nat.lt_floor_add_one (Real.pi / t))
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hblk := qBinomNormSum_exp_le_of_mem hr2 hu_lo hu_hi
    have hcast : Complex.exp ((2 * ((t / 2 : ℝ) : ℂ)) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [hcast] at hblk
    set d : ℕ := (2 * N) / r
    set rem : ℕ := (2 * N) % r
    have hdiv_eq : d * r + rem = 2 * N := by
      rw [mul_comm d r]; exact Nat.div_add_mod (2 * N) r
    have hdr_ge : N ≤ d * r := by have := Nat.mod_lt (2 * N) (by omega : 0 < r); omega
    have hq_le : qBinomNormSum (2 * N) (Complex.exp ((t : ℂ) * Complex.I)) ≤
        (2 : ℝ) ^ rem * ((1998 / 1000 : ℝ) ^ r) ^ d := by
      rw [← hdiv_eq]
      exact (qBinomNormSum_mul_add_le hnorm_q d r rem).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (qBinomNormSum_nonneg r _) hblk d) (by positivity))
    refine hq_le.trans ?_
    have h4eq : (2 : ℝ) ^ (2 * N) = (4 : ℝ) ^ N := by
      rw [pow_mul]; norm_num
    have hrewrite : (2 : ℝ) ^ rem * ((1998 / 1000 : ℝ) ^ r) ^ d =
        (4 : ℝ) ^ N * (999 / 1000 : ℝ) ^ (d * r) := by
      rw [← pow_mul, mul_comm r d, show (1998 / 1000 : ℝ) = 2 * (999 / 1000 : ℝ) by norm_num,
        mul_pow, ← mul_assoc, ← pow_add, add_comm rem (d * r), hdiv_eq, h4eq]
    rw [hrewrite, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdr_ge) (by positivity)

private lemma tail_integral_upper {s : ℕ} (hs : 1 ≤ s) :
    |(1 / Real.pi) *
        ∫ t in (Real.pi / (2 * s))..Real.pi, squareCenteredChar s t * (1 - Real.cos t)| ≤
      2 * (4 * (999 / 1000 : ℝ)) ^ (2 * s) := by
  have hab : Real.pi / (2 * s) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ 2 * s by omega))
  have hint :
      |∫ t in (Real.pi / (2 * s))..Real.pi, squareCenteredChar s t * (1 - Real.cos t)| ≤
        (2 * (4 * (999 / 1000 : ℝ)) ^ (2 * s)) * |Real.pi - Real.pi / (2 * s)| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ squareCenteredChar s t * (1 - Real.cos t))
      (a := Real.pi / (2 * s)) (b := Real.pi)
      (C := 2 * (4 * (999 / 1000 : ℝ)) ^ (2 * s)) fun t ht ↦ by
        rw [Set.uIoc_of_le hab] at ht
        rw [Real.norm_eq_abs, abs_mul]
        have h2 : |1 - Real.cos t| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [Real.cos_le_one t])]; linarith [Real.neg_one_le_cos t]
        calc |squareCenteredChar s t| * |1 - Real.cos t|
            ≤ (4 * (999 / 1000 : ℝ)) ^ (2 * s) * 2 :=
              mul_le_mul (abs_squareCenteredChar_tail_le hs ht.1.le ht.2) h2 (abs_nonneg _)
                (by positivity)
          _ = _ := mul_comm _ _
    rwa [Real.norm_eq_abs] at h
  have hlen : |Real.pi - Real.pi / (2 * s)| ≤ Real.pi := by
    rw [abs_of_nonneg (by linarith)]; linarith [show 0 ≤ Real.pi / (2 * s) by positivity]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc _ ≤ (1 / Real.pi) * ((2 * (4 * (999 / 1000 : ℝ)) ^ (2 * s)) * Real.pi) := by
        gcongr; exact hint.trans (by gcongr)
    _ = _ := by field_simp [Real.pi_pos.ne']

/-! ### Part 6: Polynomial vs exponential domination and main lower bounds -/

private lemma poly_mul_decay_le {N : ℕ} (hN : 8 * 10 ^ 36 ≤ N) :
    (N : ℝ) ^ (7 : ℕ) * (999 / 1000 : ℝ) ^ N ≤ 1 / (50000 : ℝ) := by
  set m : ℕ := N / 8
  have hm_ge : 10 ^ 36 ≤ m := by omega
  have hN_le : (N : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (show N ≤ 9 * m by omega)
  have hbern : 1 + (m : ℝ) / 999 ≤ (1000 / 999 : ℝ) ^ m := by
    have h := one_add_mul_le_pow (a := (1 / 999 : ℝ)) (by norm_num) m
    rw [show (1 : ℝ) + 1 / 999 = 1000 / 999 by norm_num] at h; linarith
  have hpow8 : ((m : ℝ) / 999) ^ (8 : ℕ) ≤ (1000 / 999 : ℝ) ^ N :=
    calc ((m : ℝ) / 999) ^ (8 : ℕ) ≤ (1 + (m : ℝ) / 999) ^ (8 : ℕ) := by gcongr; linarith
      _ ≤ ((1000 / 999 : ℝ) ^ m) ^ (8 : ℕ) := by gcongr
      _ = (1000 / 999 : ℝ) ^ (8 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ (1000 / 999 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le N 8)
  rw [show (999 / 1000 : ℝ) ^ N = ((1000 / 999 : ℝ) ^ N)⁻¹ by rw [← inv_pow]; norm_num,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have hm_R : (10 : ℝ) ^ (36 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hconst : (50000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) * (999 : ℝ) ^ (8 : ℕ) ≤ (10 : ℝ) ^ (36 : ℕ) := by
    norm_num
  have h1 : (N : ℝ) ^ (7 : ℕ) ≤ (9 : ℝ) ^ (7 : ℕ) * (m : ℝ) ^ (7 : ℕ) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN_le 7
  have h2 : (50000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) * (999 : ℝ) ^ (8 : ℕ) * (m : ℝ) ^ (7 : ℕ) ≤
      (m : ℝ) ^ (8 : ℕ) := by
    calc (50000 : ℝ) * (9 : ℝ) ^ (7 : ℕ) * (999 : ℝ) ^ (8 : ℕ) * (m : ℝ) ^ (7 : ℕ)
        ≤ (m : ℝ) * (m : ℝ) ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_right (hconst.trans hm_R) (by positivity)
      _ = (m : ℝ) ^ (8 : ℕ) := by ring
  have h3 : (9 : ℝ) ^ (7 : ℕ) * (m : ℝ) ^ (7 : ℕ) ≤
      (1 / 50000 : ℝ) * ((m : ℝ) / 999) ^ (8 : ℕ) := by
    rw [div_pow, show (1 / 50000 : ℝ) * ((m : ℝ) ^ (8 : ℕ) / (999 : ℝ) ^ (8 : ℕ)) =
        (m : ℝ) ^ (8 : ℕ) / (50000 * (999 : ℝ) ^ (8 : ℕ)) by ring, le_div_iff₀ (by positivity)]
    linarith
  exact (h1.trans h3).trans (mul_le_mul_of_nonneg_left hpow8 (by positivity))

private lemma exp_le_four_pow_div_poly {s : ℕ} (hs : 4 * 10 ^ 36 ≤ s) :
    Real.exp (s : ℝ) ≤
      (1 / (2560 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) := by
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hes : Real.exp (s : ℝ) ≤ (3 : ℝ) ^ s := by
    rw [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul]; simp]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he3 s
  have hdiv_ge : (1 / 30720 : ℝ) ≤ 1 / (2560 * Real.pi * Real.exp 1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_lt_four, Real.pi_pos])
  set m : ℕ := s / 8
  have hm_ge : 5 * 10 ^ 35 ≤ m := by omega
  have hs_le : (s : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast (show s ≤ 9 * m by omega)
  have hbern : 1 + 4 * (m : ℝ) ≤ (5 : ℝ) ^ m := by
    have h := one_add_mul_le_pow (a := (4 : ℝ)) (by norm_num) m
    rw [show (1 : ℝ) + 4 = 5 by norm_num] at h; linarith
  have hpow8 : (4 * (m : ℝ)) ^ (8 : ℕ) ≤ (16 / 3 : ℝ) ^ s :=
    calc (4 * (m : ℝ)) ^ (8 : ℕ) ≤ (1 + 4 * (m : ℝ)) ^ (8 : ℕ) := by gcongr; linarith
      _ ≤ ((5 : ℝ) ^ m) ^ (8 : ℕ) := by gcongr
      _ = (5 : ℝ) ^ (8 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ (5 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le s 8)
      _ ≤ (16 / 3 : ℝ) ^ s := by gcongr; norm_num
  have hpoly : 30720 * (2 * (s : ℝ)) ^ (7 : ℕ) ≤ (4 * (m : ℝ)) ^ (8 : ℕ) := by
    have hm_R : (5 : ℝ) * (10 : ℝ) ^ (35 : ℕ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hnum :
        (30720 : ℝ) * (18 : ℝ) ^ (7 : ℕ) ≤ (4 : ℝ) ^ (8 : ℕ) * (5 * (10 : ℝ) ^ (35 : ℕ)) := by
      norm_num
    have hstep1 : (2 * (s : ℝ)) ^ (7 : ℕ) ≤ (18 * (m : ℝ)) ^ (7 : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by linarith) 7
    calc 30720 * (2 * (s : ℝ)) ^ (7 : ℕ) ≤ 30720 * (18 * (m : ℝ)) ^ (7 : ℕ) :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = (30720 * (18 : ℝ) ^ (7 : ℕ)) * (m : ℝ) ^ (7 : ℕ) := by rw [mul_pow]; ring
      _ ≤ ((4 : ℝ) ^ (8 : ℕ) * (5 * (10 : ℝ) ^ (35 : ℕ))) * (m : ℝ) ^ (7 : ℕ) := by gcongr
      _ ≤ ((4 : ℝ) ^ (8 : ℕ) * (m : ℝ)) * (m : ℝ) ^ (7 : ℕ) := by gcongr
      _ = (4 * (m : ℝ)) ^ (8 : ℕ) := by rw [mul_pow, pow_succ]; ring
  have hmain : (3 : ℝ) ^ s ≤ (1 / 30720 : ℝ) * ((4 : ℝ) ^ (2 * s) / (2 * (s : ℝ)) ^ (7 : ℕ)) := by
    rw [show (4 : ℝ) ^ (2 * s) = (16 / 3 : ℝ) ^ s * (3 : ℝ) ^ s by
      rw [← mul_pow, show (16 / 3 : ℝ) * 3 = 16 by norm_num, pow_mul]; norm_num]
    have h2 : (1 : ℝ) ≤ (1 / 30720 : ℝ) * ((16 / 3 : ℝ) ^ s / (2 * (s : ℝ)) ^ (7 : ℕ)) := by
      rw [show (1 / 30720 : ℝ) * ((16 / 3 : ℝ) ^ s / (2 * (s : ℝ)) ^ (7 : ℕ)) =
          (16 / 3 : ℝ) ^ s / (30720 * (2 * (s : ℝ)) ^ (7 : ℕ)) by ring, one_le_div (by positivity)]
      exact hpoly.trans hpow8
    calc (3 : ℝ) ^ s = 1 * (3 : ℝ) ^ s := (one_mul _).symm
      _ ≤ ((1 / 30720 : ℝ) * ((16 / 3 : ℝ) ^ s / (2 * (s : ℝ)) ^ (7 : ℕ))) * (3 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  exact (hes.trans hmain).trans (by gcongr)

/-- **Exponential lower bound for the central difference of square box-partition counts**:
there exist `s₀ : ℕ` and constants `c > 0`, `C > 0` such that for all `s ≥ s₀`,
`C * Real.exp (c * s) ≤ p_{2 s^2}(2 s, 2 s) - p_{2 s^2 - 1}(2 s, 2 s)`. -/
theorem boxPartitionCount_central_sub_exp_lower :
    ∃ s₀ : ℕ, ∃ c > 0, ∃ C > 0, ∀ s ≥ s₀,
      C * Real.exp (c * (s : ℝ)) ≤
        (boxPartitionCount (2 * s ^ 2) (2 * s) (2 * s) : ℝ) -
          (boxPartitionCount (2 * s ^ 2 - 1) (2 * s) (2 * s) : ℝ) := by
  refine ⟨4 * 10 ^ 36, 1, one_pos, 1, one_pos, fun s hs ↦ ?_⟩
  simp only [one_mul]
  have hs1 : 1 ≤ s := by omega
  have hcont : Continuous (fun t ↦ squareCenteredChar s t * (1 - Real.cos t)) :=
    (continuous_squareCenteredChar s).mul (continuous_const.sub Real.continuous_cos)
  have hsplit :
      ∫ t in (0 : ℝ)..Real.pi, squareCenteredChar s t * (1 - Real.cos t) =
        (∫ t in (0 : ℝ)..(Real.pi / (2 * s)), squareCenteredChar s t * (1 - Real.cos t)) +
        (∫ t in (Real.pi / (2 * s))..Real.pi, squareCenteredChar s t * (1 - Real.cos t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / (2 * s)))
      (hcont.intervalIntegrable (Real.pi / (2 * s)) Real.pi)).symm
  rw [← integral_squareCenteredChar_mul_one_sub_cos hs1, hsplit, mul_add]
  have hmain := main_peak_integral_lower hs1
  have htail_ge := neg_le_of_abs_le (tail_integral_upper hs1)
  have htail_half :
      2 * (4 * (999 / 1000 : ℝ)) ^ (2 * s) ≤
        (1 / (2560 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) := by
    have hdecay := poly_mul_decay_le (N := 2 * s) (by omega)
    have hconst : (1 / (25000 : ℝ)) ≤ 1 / (2560 * Real.pi * Real.exp 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9, Real.pi_pos])
    have hmul_pos : (0 : ℝ) < (2 * s : ℝ) ^ (7 : ℕ) := by positivity
    have hstep1 : 2 * (999 / 1000 : ℝ) ^ (2 * s) ≤ (1 / 25000 : ℝ) / ((2 * s : ℝ) ^ (7 : ℕ)) := by
      rw [le_div_iff₀ hmul_pos]
      rw [show ((2 * s : ℕ) : ℝ) = (2 * s : ℝ) by push_cast; rfl] at hdecay
      linarith
    have hstep2 := hstep1.trans (div_le_div_of_nonneg_right hconst hmul_pos.le)
    rw [mul_pow]
    calc 2 * ((4 : ℝ) ^ (2 * s) * (999 / 1000 : ℝ) ^ (2 * s))
        = (2 * (999 / 1000 : ℝ) ^ (2 * s)) * (4 : ℝ) ^ (2 * s) := by ring
      _ ≤ ((1 / (2560 * Real.pi * Real.exp 1)) / ((2 * s : ℝ) ^ (7 : ℕ))) * (4 : ℝ) ^ (2 * s) :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
      _ = _ := by ring
  have hexp := exp_le_four_pow_div_poly hs
  have hdiff :
      (1 / (2560 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) =
        (1 / (1280 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) -
        (1 / (2560 * Real.pi * Real.exp 1)) * ((4 : ℝ) ^ (2 * s) / ((2 * s : ℝ) ^ (7 : ℕ))) := by
    ring
  linarith

end PaperLib.YoungDiagram

namespace PaperLib.SymmetricGroup

open TauCeti PaperLib.RepresentationTheory.SymmetricGroup

/-- **Exponential lower bound for square-vs-two-row rectangular Kronecker coefficients**:
there exist `s₀ : ℕ` and constants `c > 0`, `C > 0` such that for all `s ≥ s₀`,
`C * Real.exp (c * s) ≤ g_{((2s)^{2s}), ((2s)^{2s}), (2s^2, 2s^2)}`. -/
theorem diagramKroneckerCoeff_square_twoRow_exp_lower :
    ∃ s₀ : ℕ, ∃ c > 0, ∃ C > 0, ∀ s ≥ s₀,
      C * Real.exp (c * (s : ℝ)) ≤
        (diagramKroneckerCoeff (YoungDiagram.rectangle (2 * s) (2 * s))
          (YoungDiagram.rectangle (2 * s) (2 * s))
          (YoungDiagram.twoRowDiagram (2 * s ^ 2) (2 * s ^ 2)) : ℝ) := by
  obtain ⟨s₀, c, hc, C, hC, hbound⟩ :=
    PaperLib.YoungDiagram.boxPartitionCount_central_sub_exp_lower
  refine ⟨max s₀ 1, c, hc, C, hC, fun s hs ↦ ?_⟩
  have hs0 : s₀ ≤ s := le_of_max_le_left hs
  have hs1 : 1 ≤ s := le_of_max_le_right hs
  have h2r : 2 * (2 * s ^ 2) ≤ (2 * s) * (2 * s) := by nlinarith
  have hk := diagramKroneckerCoeff_rectangle_twoRow_nat (a := 2 * s) (b := 2 * s)
    (r := 2 * s ^ 2) h2r
  have hsub : 2 * s * (2 * s) - 2 * s ^ 2 = 2 * s ^ 2 := by
    have h4 : 2 * s * (2 * s) = 2 * s ^ 2 + 2 * s ^ 2 := by ring
    omega
  rw [hsub, ite_eq_right (by nlinarith : 2 * s ^ 2 ≠ 0)] at hk
  have hle := boxPartitionCount_le_of_two_mul_le (a := 2 * s) (b := 2 * s)
    (r := 2 * s ^ 2) (by nlinarith) h2r
  rw [hk, Nat.cast_sub hle]
  exact hbound s hs0

end PaperLib.SymmetricGroup
