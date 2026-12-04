module

public import PaperLib.Analysis.MvPolynomial.SphericalZonal

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bernstein Decay Inequality for Normalized Spherical Legendre Polynomials

We establish Bernstein's pointwise trigonometric decay inequality for the normalized spherical
Legendre polynomials $P_j^n(t) = C_j^{(n-2)/2}(t) / C_j^{(n-2)/2}(1)$ (`sphericalLegendrePoly n j`)
in every dimension $n \ge 3$ and for every degree $j \in \mathbb{N}$:
$$|P_j^n(\cos \theta)| \le C_n \left(\left(j + \frac{n - 2}{2}\right) \sin \theta\right)^{-(n-2)/2}
  \qquad (\theta \in (0, \pi)),$$
with the explicit dimension constant $C_n = \sqrt{2}\,(n + 1)^{n/2} / (n - 1)$.

The proof uses elementary one-dimensional calculus: midpoint bounds at $t = 0$ via parity, the
three-term recurrence, and an exponential-product induction; the Liouville normal form
$u'' + q u = 0$ for $u(\theta) = (\sin \theta)^{(n-2)/2} P_j^n(\cos \theta)$; Sonin–Pólya energy
monotonicity on $(0, \pi/2]$; reflection $\theta \mapsto \pi - \theta$; and Jordan's inequality.

## Main declarations

* `MvPolynomial.eval_sphericalLegendrePoly_neg`: parity $P_j^n(-t) = (-1)^j P_j^n(t)$.
* `MvPolynomial.sphericalLegendreDecayConst`, `MvPolynomial.sphericalLegendreDecayConst_def`,
  `MvPolynomial.sphericalLegendreDecayConst_pos`, `MvPolynomial.sphericalLegendreDecayConst_three`:
  explicit Bernstein decay constant $C_n = \sqrt{2} (n + 1)^{n/2} / (n - 1)$, its positivity for
  `3 ≤ n`, and its concrete witness at `n = 3`.
* `MvPolynomial.abs_eval_sphericalLegendrePoly_cos_le`: Bernstein's pointwise decay inequality
  for `sphericalLegendrePoly n j` on `θ ∈ Set.Ioo 0 Real.pi`.
* `MvPolynomial.abs_eval_sphericalLegendrePoly_cos_le_rpow_theta`: corollary in terms of
  `((j : ℝ) * θ) ^ (-((n - 2) / 2))` on `θ ∈ Set.Ioc 0 (Real.pi / 2)` for `1 ≤ j`.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial

/-! ### Section 1: Decay constant and parity -/

section ConstantAndParity

/-- Explicit Bernstein decay constant $C_n = \sqrt{2}\,(n + 1)^{n/2} / (n - 1)$ for the
normalized spherical Legendre polynomials `sphericalLegendrePoly n j`. -/
def sphericalLegendreDecayConst (n : ℕ) : ℝ :=
  Real.sqrt 2 * (((n : ℝ) + 1) ^ ((n : ℝ) / 2) / ((n : ℝ) - 1))

/-- Definitional unfolding of `MvPolynomial.sphericalLegendreDecayConst`. -/
theorem sphericalLegendreDecayConst_def (n : ℕ) :
    sphericalLegendreDecayConst n =
      Real.sqrt 2 * (((n : ℝ) + 1) ^ ((n : ℝ) / 2) / ((n : ℝ) - 1)) := rfl

/-- Strict positivity of `sphericalLegendreDecayConst n` for every `3 ≤ n`. -/
theorem sphericalLegendreDecayConst_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < sphericalLegendreDecayConst n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sphericalLegendreDecayConst_def]
  exact mul_pos (Real.sqrt_pos.mpr two_pos)
    (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith))

/-- Concrete witness: `sphericalLegendreDecayConst 3 = 4 * √2`. -/
theorem sphericalLegendreDecayConst_three :
    sphericalLegendreDecayConst 3 = 4 * Real.sqrt 2 := by
  rw [sphericalLegendreDecayConst_def]; norm_num; ring

/-- Parity identity $P_j^n(-t) = (-1)^j P_j^n(t)$ for normalized spherical Legendre polynomials. -/
theorem eval_sphericalLegendrePoly_neg (n j : ℕ) (t : ℝ) :
    (sphericalLegendrePoly n j).eval (-t) = (-1 : ℝ) ^ j * (sphericalLegendrePoly n j).eval t := by
  rw [eval_sphericalLegendrePoly_eq_div, eval_sphericalLegendrePoly_eq_div,
    Polynomial.gegenbauerPoly_eval_neg]; ring

end ConstantAndParity

/-! ### Section 2: Midpoint estimates at `t = 0` -/

section MidpointBounds

private def decayBase (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ ((n : ℝ) / 2) / ((n : ℝ) - 1)

private lemma decayBase_pos {n : ℕ} (hn : 3 ≤ n) : 0 < decayBase n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)

private lemma half_sub_two_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

private lemma gamma_add_two {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) = (x + 1) * x * Real.Gamma x := by
  rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one hx.ne']; ring

private lemma eval_zero_sphericalLegendrePoly_of_odd (n : ℕ) {j : ℕ} (hj : Odd j) :
    (sphericalLegendrePoly n j).eval 0 = 0 := by
  have h := eval_sphericalLegendrePoly_neg n j 0; rw [neg_zero, hj.neg_one_pow] at h; linarith

private lemma eval_zero_derivative_sphericalLegendrePoly_of_even (n : ℕ) {j : ℕ} (hj : Even j) :
    (sphericalLegendrePoly n j).derivative.eval 0 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (sphericalLegendrePoly n j).eval (-t))
      ((sphericalLegendrePoly n j).derivative.eval 0 * (-1)) 0 := by
    simpa only [Function.comp_def, neg_zero] using
      ((sphericalLegendrePoly n j).hasDerivAt (-0 : ℝ)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (sphericalLegendrePoly n j).eval (-t))
      ((-1 : ℝ) ^ j * (sphericalLegendrePoly n j).derivative.eval 0) 0 := by
    simpa only [← eval_sphericalLegendrePoly_neg] using
      ((sphericalLegendrePoly n j).hasDerivAt (0 : ℝ)).const_mul ((-1 : ℝ) ^ j)
  have heq := h1.unique h2; rw [hj.neg_one_pow] at heq; linarith

private lemma abs_eval_zero_sphericalLegendrePoly_add_two {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    |(sphericalLegendrePoly n (k + 2)).eval 0| =
      (((k : ℝ) + 1) / ((k : ℝ) + 2 * (((n : ℝ) - 2) / 2) + 1)) *
        |(sphericalLegendrePoly n k).eval 0| := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam k 0
  rw [mul_zero, zero_mul] at hrec
  have hval : (sphericalLegendrePoly n (k + 2)).eval 0 =
      -(((k : ℝ) + 1) / ((k : ℝ) + 2 * lam + 1)) * (sphericalLegendrePoly n k).eval 0 := by
    rw [eval_sphericalLegendrePoly_eq_div, eval_sphericalLegendrePoly_eq_div]
    change (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 0 /
        (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1 =
      -(((k : ℝ) + 1) / ((k : ℝ) + 2 * lam + 1)) *
        ((Polynomial.gegenbauerPoly ℝ lam k).eval 0 / (Polynomial.gegenbauerPoly ℝ lam k).eval 1)
    rw [show (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 0 =
        -(((k : ℝ) + 2 * lam) / ((k : ℝ) + 2)) * (Polynomial.gegenbauerPoly ℝ lam k).eval 0 by
        field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]; linarith,
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam,
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam,
      show (((k + 2 : ℕ) : ℝ) + 2 * lam) = ((k : ℝ) + 2 * lam) + 2 by push_cast; ring,
      gamma_add_two (by positivity),
      show (((k + 2).factorial : ℕ) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring]
    field_simp [(Real.Gamma_pos_of_pos (show 0 < 2 * lam by linarith)).ne',
      (Real.Gamma_pos_of_pos (show 0 < (k : ℝ) + 2 * lam by positivity)).ne',
      Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : (k : ℝ) + 2 * lam ≠ 0),
      (by positivity : (k : ℝ) + 2 * lam + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0),
      (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [hval, abs_mul, abs_neg, abs_of_pos (by positivity)]

private lemma abs_eval_zero_sphericalLegendrePoly_two_mul_le {n : ℕ} (hn : 3 ≤ n) (m : ℕ) :
    |(sphericalLegendrePoly n (2 * m)).eval 0| ≤
      ((2 * (((n : ℝ) - 2) / 2) + 1) /
        (2 * (m : ℝ) + 2 * (((n : ℝ) - 2) / 2) + 1)) ^ (((n : ℝ) - 2) / 2) := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  induction m with
  | zero => simp [div_self (by linarith : 2 * lam + 1 ≠ 0)]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega,
      abs_eval_zero_sphericalLegendrePoly_add_two hn (2 * m)]
    push_cast
    set D : ℝ := 2 * (m : ℝ) + 2 * lam + 1
    have hD : 0 < D := by positivity
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    set y : ℝ := 2 / D
    have hprod : ((2 * (m : ℝ) + 1) / D) * ((D + 2) / D) ^ lam ≤ 1 := by
      rw [show (2 * (m : ℝ) + 1) / D = 1 - lam * y by dsimp only [y, D]; field_simp [hD.ne']; ring,
        show (D + 2) / D = 1 + y by dsimp only [y, D]; field_simp [hD.ne']]
      have hexp2 : (1 + y) ^ lam ≤ Real.exp (lam * y) := by
        calc (1 + y) ^ lam ≤ (Real.exp y) ^ lam :=
              Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp y]) hlam.le
          _ = Real.exp (lam * y) := by rw [← Real.exp_mul]; ring_nf
      calc (1 - lam * y) * (1 + y) ^ lam ≤ Real.exp (-(lam * y)) * Real.exp (lam * y) :=
            mul_le_mul (by linarith [Real.add_one_le_exp (-(lam * y))]) hexp2
              (by positivity) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hratio : ((2 * lam + 1) / D) ^ lam =
        ((D + 2) / D) ^ lam * ((2 * lam + 1) / (D + 2)) ^ lam := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp [hD.ne', (by linarith : D + 2 ≠ 0)]
    rw [show 2 * ((m : ℝ) + 1) + 2 * lam + 1 = D + 2 by dsimp only [D]; ring, hratio, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans (by rw [one_mul])

private lemma rpow_two_lam_add_one_le_decayBase {n : ℕ} (hn : 3 ≤ n) :
    (2 * (((n : ℝ) - 2) / 2) + 1) ^ (((n : ℝ) - 2) / 2) ≤ decayBase n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [decayBase]
  rw [show 2 * (((n : ℝ) - 2) / 2) + 1 = (n : ℝ) - 1 by ring,
    le_div_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - 1),
    ← Real.rpow_add_one (by linarith : (n : ℝ) - 1 ≠ 0),
    show ((n : ℝ) - 2) / 2 + 1 = (n : ℝ) / 2 by ring]
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)

private lemma abs_eval_zero_sphericalLegendrePoly_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    |(sphericalLegendrePoly n j).eval 0| ≤
      decayBase n * ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ (-(((n : ℝ) - 2) / 2)) := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have hB : 0 < decayBase n := decayBase_pos hn
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | hodd
  · rw [show m + m = 2 * m by omega]
    calc |(sphericalLegendrePoly n (2 * m)).eval 0|
        ≤ ((2 * lam + 1) / (2 * (m : ℝ) + 2 * lam + 1)) ^ lam :=
          abs_eval_zero_sphericalLegendrePoly_two_mul_le hn m
      _ = (2 * lam + 1) ^ lam * (2 * (m : ℝ) + 2 * lam + 1) ^ (-lam) := by
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity)]
      _ ≤ decayBase n * (((2 * m : ℕ) : ℝ) + lam) ^ (-lam) :=
          mul_le_mul (rpow_two_lam_add_one_le_decayBase hn)
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith))
            (by positivity) hB.le
  · rw [eval_zero_sphericalLegendrePoly_of_odd n hodd, abs_zero]; positivity

private lemma abs_eval_zero_derivative_sphericalLegendrePoly_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    |(sphericalLegendrePoly n j).derivative.eval 0| ≤
      decayBase n * ((j : ℝ) + ((n : ℝ) - 2) / 2) *
        ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ (-(((n : ℝ) - 2) / 2)) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn
  have hB : 0 < decayBase n := decayBase_pos hn
  rcases Nat.even_or_odd j with hev | ⟨m, rfl⟩
  · rw [eval_zero_derivative_sphericalLegendrePoly_of_even n hev, abs_zero]; positivity
  · have hlam1 : (((n + 2 : ℕ) : ℝ) - 2) / 2 = lam + 1 := by dsimp only [lam]; push_cast; ring
    have hratio : (sphericalLegendrePoly n (2 * m + 1)).derivative.eval 0 =
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) / (2 * lam + 1)) *
          (sphericalLegendrePoly (n + 2) (2 * m)).eval 0 := by
      rw [sphericalLegendrePoly_def, Polynomial.derivative_C_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.derivative_gegenbauerPoly, Polynomial.eval_mul,
        Polynomial.eval_C, eval_sphericalLegendrePoly_eq_div, hlam1]
      change ((Polynomial.gegenbauerPoly ℝ lam (2 * m + 1)).eval 1)⁻¹ *
          (2 * lam * (Polynomial.gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 0) =
        ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) / (2 * lam + 1)) *
          ((Polynomial.gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 0 /
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 1)
      have hgamma : (2 * lam + 1) * (2 * lam) *
            (Polynomial.gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 1 =
          (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) *
            (Polynomial.gegenbauerPoly ℝ lam (2 * m + 1)).eval 1 := by
        rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma (by linarith : 0 < lam + 1),
          Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam,
          show (((2 * m : ℕ) : ℝ) + 2 * (lam + 1)) = (((2 * m + 1 : ℕ) : ℝ) + 2 * lam) + 1 by
            push_cast; ring,
          Real.Gamma_add_one (by positivity),
          show 2 * (lam + 1) = 2 * lam + 2 by ring, gamma_add_two (by linarith),
          show (((2 * m + 1).factorial : ℕ) : ℝ) = (2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ) by
            rw [Nat.factorial_succ]; push_cast; ring]
        push_cast
        field_simp [(Real.Gamma_pos_of_pos (show 0 < 2 * lam by linarith)).ne',
          Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero, (by positivity : (2 * (m : ℝ) + 1) ≠ 0),
          (by linarith : 2 * lam ≠ 0), (by linarith : 2 * lam + 1 ≠ 0)]; ring
      rw [← div_eq_inv_mul, div_mul_div_comm,
        div_eq_div_iff (Polynomial.eval_one_gegenbauerPoly_pos hlam (2 * m + 1)).ne'
          (mul_ne_zero (by linarith)
            (Polynomial.eval_one_gegenbauerPoly_pos (by linarith : 0 < lam + 1) (2 * m)).ne')]
      linear_combination (Polynomial.gegenbauerPoly ℝ (lam + 1) (2 * m)).eval 0 * hgamma
    rw [hratio, abs_mul, abs_of_pos (by positivity)]
    have hbd := abs_eval_zero_sphericalLegendrePoly_two_mul_le (show 3 ≤ n + 2 by omega) m
    rw [hlam1] at hbd
    set M : ℝ := 2 * (m : ℝ) + 2 * lam + 3
    have hM : 0 < M := by positivity
    have hbd' : |(sphericalLegendrePoly (n + 2) (2 * m)).eval 0| ≤
        ((n : ℝ) + 1) ^ ((n : ℝ) / 2) / M * M ^ (-lam) := hbd.trans_eq <| by
      rw [show 2 * (lam + 1) + 1 = (n : ℝ) + 1 by dsimp only [lam]; ring,
        show 2 * (m : ℝ) + 2 * (lam + 1) + 1 = M by dsimp only [M]; ring,
        show lam + 1 = (n : ℝ) / 2 by dsimp only [lam]; ring, Real.div_rpow (by linarith) hM.le,
        show M ^ ((n : ℝ) / 2) = M * M ^ lam by
          rw [show (n : ℝ) / 2 = lam + 1 by dsimp only [lam]; ring,
            Real.rpow_add_one hM.ne']; ring, Real.rpow_neg hM.le]
      field_simp [hM.ne', (Real.rpow_pos_of_pos hM lam).ne']
    have hstep1 : ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2 * lam + 1) / (2 * lam + 1)) *
        |(sphericalLegendrePoly (n + 2) (2 * m)).eval 0| ≤
        decayBase n * ((2 * (m : ℝ) + 2 * lam + 1) / M) * (2 * (m : ℝ) + 1) * M ^ (-lam) := by
      refine (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq ?_
      dsimp only [decayBase]; rw [show 2 * lam + 1 = (n : ℝ) - 1 by dsimp only [lam]; ring]; ring
    have hstep2 : decayBase n * ((2 * (m : ℝ) + 2 * lam + 1) / M) * (2 * (m : ℝ) + 1) * M ^ (-lam) ≤
        decayBase n * 1 * (((2 * m + 1 : ℕ) : ℝ) + lam) *
          (((2 * m + 1 : ℕ) : ℝ) + lam) ^ (-lam) :=
      mul_le_mul (mul_le_mul
          (mul_le_mul_of_nonneg_left ((div_le_one hM).mpr (by dsimp only [M]; linarith)) hB.le)
          (by push_cast; linarith) (by positivity) (by positivity))
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by dsimp only [M]; push_cast; linarith)
          (by linarith)) (by positivity) (by positivity)
    exact (hstep1.trans hstep2).trans_eq (by ring)

end MidpointBounds

/-! ### Section 3: Liouville normal form ODE on `(0, π)` -/

section LiouvilleODE

private def liouvilleU (n j : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin θ) ^ (((n : ℝ) - 2) / 2) * (sphericalLegendrePoly n j).eval (Real.cos θ)

private def liouvilleU' (n j : ℕ) (θ : ℝ) : ℝ :=
  (((n : ℝ) - 2) / 2) * (Real.sin θ) ^ ((((n : ℝ) - 2) / 2) - 1) * Real.cos θ *
      (sphericalLegendrePoly n j).eval (Real.cos θ) -
    (Real.sin θ) ^ ((((n : ℝ) - 2) / 2) + 1) *
      (sphericalLegendrePoly n j).derivative.eval (Real.cos θ)

private def liouvilleQ (n j : ℕ) (θ : ℝ) : ℝ :=
  ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ 2 -
    (((n : ℝ) - 2) / 2) * ((((n : ℝ) - 2) / 2) - 1) / (Real.sin θ) ^ 2

private lemma sphericalLegendrePoly_ode_cos (n j : ℕ) (θ : ℝ) :
    (Real.sin θ) ^ 2 * (sphericalLegendrePoly n j).derivative.derivative.eval (Real.cos θ) -
      (2 * (((n : ℝ) - 2) / 2) + 1) * Real.cos θ *
        (sphericalLegendrePoly n j).derivative.eval (Real.cos θ) +
      (j : ℝ) * ((j : ℝ) + 2 * (((n : ℝ) - 2) / 2)) *
        (sphericalLegendrePoly n j).eval (Real.cos θ) = 0 := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hode := congrArg (Polynomial.eval (Real.cos θ)) (Polynomial.gegenbauerPoly_ode ℝ lam j)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode
  rw [sphericalLegendrePoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [show 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
  linear_combination ((Polynomial.gegenbauerPoly ℝ lam j).eval 1)⁻¹ * hode

private lemma hasDerivAt_sin_rpow {θ : ℝ} (hsin : 0 < Real.sin θ) (p : ℝ) :
    HasDerivAt (fun t ↦ (Real.sin t) ^ p) (p * (Real.sin θ) ^ (p - 1) * Real.cos θ) θ :=
  ((Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin.ne')).congr_deriv (by ring)

private lemma hasDerivAt_poly_cos (P : Polynomial ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ P.eval (Real.cos t)) (-(P.derivative.eval (Real.cos θ) * Real.sin θ)) θ :=
  ((P.hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

private lemma hasDerivAt_liouvilleU (n j : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleU n j) (liouvilleU' n j θ) θ := by
  refine ((hasDerivAt_sin_rpow hsin (((n : ℝ) - 2) / 2)).fun_mul
    (hasDerivAt_poly_cos (sphericalLegendrePoly n j) θ)).congr_deriv ?_
  dsimp only [liouvilleU']; rw [Real.rpow_add_one hsin.ne']; ring

private lemma hasDerivAt_liouvilleU' (n j : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleU' n j) (-(liouvilleQ n j θ) * liouvilleU n j θ) θ := by
  set lam : ℝ := ((n : ℝ) - 2) / 2; set P : Polynomial ℝ := sphericalLegendrePoly n j
  have hd1 := ((((hasDerivAt_sin_rpow hsin (lam - 1)).const_mul lam).fun_mul
    (Real.hasDerivAt_cos θ)).fun_mul (hasDerivAt_poly_cos P θ))
  have hd2 := (hasDerivAt_sin_rpow hsin (lam + 1)).fun_mul (hasDerivAt_poly_cos P.derivative θ)
  refine (hd1.fun_sub hd2).congr_deriv ?_
  set s : ℝ := Real.sin θ; set c : ℝ := Real.cos θ; have hs : s ≠ 0 := hsin.ne'
  have hcs : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hode : s ^ 2 * P.derivative.derivative.eval c - (2 * lam + 1) * c * P.derivative.eval c +
      (j : ℝ) * ((j : ℝ) + 2 * lam) * P.eval c = 0 := sphericalLegendrePoly_ode_cos n j θ
  change ((lam * ((lam - 1) * s ^ (lam - 1 - 1) * c) * c + lam * s ^ (lam - 1) * -s) * P.eval c +
      lam * s ^ (lam - 1) * c * -(P.derivative.eval c * s)) -
    ((lam + 1) * s ^ (lam + 1 - 1) * c * P.derivative.eval c +
      s ^ (lam + 1) * -(P.derivative.derivative.eval c * s)) =
    -(((j : ℝ) + lam) ^ 2 - lam * (lam - 1) / s ^ 2) * (s ^ lam * P.eval c)
  rw [show lam + 1 - 1 = lam by ring, Real.rpow_add_one hs,
    show s ^ (lam - 1) = s ^ lam / s by rw [eq_div_iff hs, ← Real.rpow_add_one hs]; ring_nf,
    show s ^ (lam - 1 - 1) = s ^ lam / s ^ 2 by
      rw [eq_div_iff (pow_ne_zero 2 hs), sq, ← mul_assoc, ← Real.rpow_add_one hs,
        ← Real.rpow_add_one hs]; ring_nf]
  field_simp [hs]
  linear_combination lam * (lam - 1) * P.eval c * hcs + s ^ 2 * hode

private lemma hasDerivAt_liouvilleQ (n j : ℕ) {θ : ℝ} (hsin : 0 < Real.sin θ) :
    HasDerivAt (liouvilleQ n j)
      (2 * (((n : ℝ) - 2) / 2) * ((((n : ℝ) - 2) / 2) - 1) * Real.cos θ / (Real.sin θ) ^ 3) θ := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hsq : HasDerivAt (fun t ↦ (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa [pow_one] using (Real.hasDerivAt_sin θ).fun_pow 2
  have hinv : HasDerivAt (fun t ↦ lam * (lam - 1) / (Real.sin t) ^ 2)
      (-(lam * (lam - 1) * (2 * Real.sin θ * Real.cos θ)) / ((Real.sin θ) ^ 2) ^ 2) θ := by
    simpa using (hasDerivAt_const θ (lam * (lam - 1))).fun_div hsq (pow_ne_zero 2 hsin.ne')
  refine ((hasDerivAt_const θ (((j : ℝ) + lam) ^ 2)).fun_sub hinv).congr_deriv ?_
  field_simp [hsin.ne']; ring

end LiouvilleODE

/-! ### Section 4: Sonin–Pólya energy monotonicity and Bernstein's decay inequality -/

section BernsteinDecay

private lemma le_at_pi_div_two_of_hasDerivAt_nonneg {G G' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin t → HasDerivAt G (G' t) t)
    (hnonneg : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin t → 0 ≤ Real.cos t → 0 ≤ G' t)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) : G θ ≤ G (Real.pi / 2) := by
  have hsub : Set.Ioc (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (0 : ℝ) Real.pi := fun t ht ↦
    ⟨ht.1, lt_of_le_of_lt ht.2 (half_lt_self Real.pi_pos)⟩
  have hhd : ∀ t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), HasDerivAt G (G' t) t := fun t ht ↦
    hderiv t (hsub ht) (Real.sin_pos_of_pos_of_lt_pi (hsub ht).1 (hsub ht).2)
  exact monotoneOn_of_deriv_nonneg (convex_Ioc 0 (Real.pi / 2))
    (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hhd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have hm := interior_subset ht; rw [(hhd t hm).deriv]
      exact hnonneg t hm (Real.sin_pos_of_pos_of_lt_pi (hsub hm).1 (hsub hm).2)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, Real.pi_pos], hm.2⟩))
    hθ ⟨half_pos Real.pi_pos, le_rfl⟩ hθ.2

private lemma abs_eval_cos_le_of_liouvilleU_sq_le {n j : ℕ} {θ C : ℝ} (hC : 0 ≤ C)
    (hjl : 0 < (j : ℝ) + ((n : ℝ) - 2) / 2) (hsin : 0 < Real.sin θ)
    (hU : (liouvilleU n j θ) ^ 2 ≤
      (C * ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ (-(((n : ℝ) - 2) / 2))) ^ 2) :
    |(sphericalLegendrePoly n j).eval (Real.cos θ)| ≤
      C * (((j : ℝ) + ((n : ℝ) - 2) / 2) * Real.sin θ) ^ (-(((n : ℝ) - 2) / 2)) := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hu : |liouvilleU n j θ| ≤ C * ((j : ℝ) + lam) ^ (-lam) := by
    rw [← sq_abs] at hU
    nlinarith [abs_nonneg (liouvilleU n j θ), mul_nonneg hC (Real.rpow_nonneg hjl.le (-lam))]
  dsimp only [liouvilleU] at hu
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsin lam)] at hu
  rw [Real.mul_rpow hjl.le hsin.le, ← mul_assoc, Real.rpow_neg hsin.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hsin lam)]
  linarith [hu]

private lemma midpoint_energy_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) {a : ℝ}
    (ha : a ≤ ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ 2) :
    a * (liouvilleU n j (Real.pi / 2)) ^ 2 + (liouvilleU' n j (Real.pi / 2)) ^ 2 ≤
      (decayBase n * ((j : ℝ) + ((n : ℝ) - 2) / 2) *
        ((j : ℝ) + ((n : ℝ) - 2) / 2) ^ (-(((n : ℝ) - 2) / 2))) ^ 2 := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hjl : 0 < (j : ℝ) + lam := by have := half_sub_two_pos hn; positivity
  simp only [liouvilleU, liouvilleU', Real.sin_pi_div_two, Real.cos_pi_div_two, Real.one_rpow,
    one_mul, mul_zero, zero_mul, zero_sub, neg_sq]
  rcases Nat.even_or_odd j with hev | hodd
  · rw [eval_zero_derivative_sphericalLegendrePoly_of_even n hev, zero_pow two_ne_zero, add_zero]
    have h1 : a * ((sphericalLegendrePoly n j).eval 0) ^ 2 ≤
        (((j : ℝ) + lam) * |(sphericalLegendrePoly n j).eval 0|) ^ 2 := by
      rw [mul_pow, sq_abs]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h0 := abs_eval_zero_sphericalLegendrePoly_le hn j; nlinarith [hjl, h0]
  · rw [eval_zero_sphericalLegendrePoly_of_odd n hodd, zero_pow two_ne_zero, mul_zero,
      zero_add, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_eval_zero_derivative_sphericalLegendrePoly_le hn j) 2

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)

private lemma abs_eval_sphericalLegendrePoly_cos_le_Ioc_three (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(sphericalLegendrePoly 3 j).eval (Real.cos θ)| ≤
      sphericalLegendreDecayConst 3 *
        (((j : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2) * Real.sin θ) ^ (-((((3 : ℕ) : ℝ) - 2) / 2)) := by
  set lam : ℝ := (((3 : ℕ) : ℝ) - 2) / 2
  have hlam : lam = 1 / 2 := by norm_num [lam]
  have hjl : 0 < (j : ℝ) + lam := by positivity
  have hQ_pos : ∀ {t : ℝ}, 0 < Real.sin t → 0 < liouvilleQ 3 j t := fun {t} hs ↦ by
    change 0 < ((j : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin t) ^ 2
    rw [show lam * (lam - 1) = -(1 / 4) by rw [hlam]; norm_num, neg_div, sub_neg_eq_add]; positivity
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_lt hθ.2 (half_lt_self Real.pi_pos))
  set E : ℝ → ℝ := fun t ↦ (liouvilleU 3 j t) ^ 2 + (liouvilleU' 3 j t) ^ 2 / liouvilleQ 3 j t
  have hE_le : (liouvilleU 3 j θ) ^ 2 ≤ E (Real.pi / 2) :=
    (show (liouvilleU 3 j θ) ^ 2 ≤ E θ by
      dsimp only [E]; linarith [div_nonneg (sq_nonneg (liouvilleU' 3 j θ)) (hQ_pos hsin).le]).trans
      (le_at_pi_div_two_of_hasDerivAt_nonneg (G := E)
        (G' := fun t ↦ -(2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) *
          (liouvilleU' 3 j t) ^ 2 / (liouvilleQ 3 j t) ^ 2)
        (fun t _ hs ↦ by
          have hq := (hQ_pos hs).ne'
          refine (((hasDerivAt_liouvilleU 3 j hs).fun_pow 2).fun_add
            (((hasDerivAt_liouvilleU' 3 j hs).fun_pow 2).fun_div
              (hasDerivAt_liouvilleQ 3 j hs) hq)).congr_deriv ?_
          simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; field_simp [hq]; ring)
        (fun t _ hs hc ↦ by
          have hq := hQ_pos hs
          rw [show -(2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) =
              (1 / 2) * Real.cos t / (Real.sin t) ^ 3 by rw [hlam]; ring]; positivity) hθ)
  have hB : 0 < decayBase 3 := decayBase_pos le_rfl
  have hE_mid : E (Real.pi / 2) ≤ (decayBase 3 * ((j : ℝ) + lam) ^ (-lam)) ^ 2 := by
    have hq_ge : ((j : ℝ) + lam) ^ 2 ≤ liouvilleQ 3 j (Real.pi / 2) := by
      simp only [liouvilleQ, Real.sin_pi_div_two, one_pow, div_one]; rw [hlam]; linarith
    have hmid := midpoint_energy_le (n := 3) le_rfl j (a := ((j : ℝ) + lam) ^ 2) le_rfl
    have h1 : E (Real.pi / 2) ≤
        (((j : ℝ) + lam) ^ 2 * (liouvilleU 3 j (Real.pi / 2)) ^ 2 +
          (liouvilleU' 3 j (Real.pi / 2)) ^ 2) / ((j : ℝ) + lam) ^ 2 := by
      rw [add_div, mul_div_cancel_left₀ _ (sq_pos_of_pos hjl).ne']; dsimp only [E]; gcongr
    refine h1.trans ((div_le_iff₀ (sq_pos_of_pos hjl)).mpr ?_)
    have : (decayBase 3 * ((j : ℝ) + lam) ^ (-lam)) ^ 2 * ((j : ℝ) + lam) ^ 2 =
        (decayBase 3 * ((j : ℝ) + lam) * ((j : ℝ) + lam) ^ (-lam)) ^ 2 := by ring
    linarith
  refine abs_eval_cos_le_of_liouvilleU_sq_le (sphericalLegendreDecayConst_pos le_rfl).le hjl hsin
    ((hE_le.trans hE_mid).trans (pow_le_pow_left₀ (by positivity) ?_ 2))
  change decayBase 3 * ((j : ℝ) + lam) ^ (-lam) ≤
    Real.sqrt 2 * decayBase 3 * ((j : ℝ) + lam) ^ (-lam)
  nlinarith [one_le_sqrt_two, mul_nonneg hB.le (Real.rpow_nonneg hjl.le (-lam))]

private lemma abs_eval_sphericalLegendrePoly_cos_le_Ioc_ge_four {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(sphericalLegendrePoly n j).eval (Real.cos θ)| ≤
      sphericalLegendreDecayConst n *
        (((j : ℝ) + ((n : ℝ) - 2) / 2) * Real.sin θ) ^ (-(((n : ℝ) - 2) / 2)) := by
  have hn3 : 3 ≤ n := by omega
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam1 : 1 ≤ lam := by dsimp only [lam]; linarith
  have hlam : 0 < lam := by linarith
  have hjl : 0 < (j : ℝ) + lam := by positivity
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_lt hθ.2 (half_lt_self Real.pi_pos))
  by_cases hlarge : 2 * lam * (lam - 1) ≤ ((j : ℝ) + lam) ^ 2 * (Real.sin θ) ^ 2
  · set F : ℝ → ℝ := fun t ↦ liouvilleQ n j t * (liouvilleU n j t) ^ 2 + (liouvilleU' n j t) ^ 2
    have hF_le : liouvilleQ n j θ * (liouvilleU n j θ) ^ 2 ≤ F (Real.pi / 2) :=
      (show liouvilleQ n j θ * (liouvilleU n j θ) ^ 2 ≤ F θ by
        dsimp only [F]; linarith [sq_nonneg (liouvilleU' n j θ)]).trans
        (le_at_pi_div_two_of_hasDerivAt_nonneg (G := F)
          (G' := fun t ↦ (2 * lam * (lam - 1) * Real.cos t / (Real.sin t) ^ 3) *
            (liouvilleU n j t) ^ 2)
          (fun t _ hs ↦ by
            refine (((hasDerivAt_liouvilleQ n j hs).fun_mul
              ((hasDerivAt_liouvilleU n j hs).fun_pow 2)).fun_add
              ((hasDerivAt_liouvilleU' n j hs).fun_pow 2)).congr_deriv ?_
            simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring)
          (fun t _ hs hc ↦ by
            have hl1 : 0 ≤ lam - 1 := by linarith
            positivity) hθ)
    have hF_mid :
        F (Real.pi / 2) ≤ (decayBase n * ((j : ℝ) + lam) * ((j : ℝ) + lam) ^ (-lam)) ^ 2 :=
      midpoint_energy_le hn3 j <| by
        change ((j : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin (Real.pi / 2)) ^ 2 ≤
          ((j : ℝ) + lam) ^ 2
        rw [Real.sin_pi_div_two, one_pow, div_one]; nlinarith [hlam, hlam1]
    have hq_ge : (1 / 2) * ((j : ℝ) + lam) ^ 2 ≤ liouvilleQ n j θ := by
      change (1 / 2) * ((j : ℝ) + lam) ^ 2 ≤
        ((j : ℝ) + lam) ^ 2 - lam * (lam - 1) / (Real.sin θ) ^ 2
      linarith [(div_le_iff₀ (sq_pos_of_pos hsin)).mpr (by linarith :
        lam * (lam - 1) ≤ (1 / 2) * ((j : ℝ) + lam) ^ 2 * (Real.sin θ) ^ 2)]
    refine abs_eval_cos_le_of_liouvilleU_sq_le (sphericalLegendreDecayConst_pos hn3).le hjl hsin ?_
    have h1 : (1 / 2) * ((j : ℝ) + lam) ^ 2 * (liouvilleU n j θ) ^ 2 ≤
        (decayBase n * ((j : ℝ) + lam) * ((j : ℝ) + lam) ^ (-lam)) ^ 2 :=
      (mul_le_mul_of_nonneg_right hq_ge (sq_nonneg _)).trans (hF_le.trans hF_mid)
    change (liouvilleU n j θ) ^ 2 ≤ (Real.sqrt 2 * decayBase n * ((j : ℝ) + lam) ^ (-lam)) ^ 2
    rw [show (Real.sqrt 2 * decayBase n * ((j : ℝ) + lam) ^ (-lam)) ^ 2 =
        2 * (decayBase n * ((j : ℝ) + lam) ^ (-lam)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring]
    nlinarith [sq_pos_of_pos hjl]
  · push Not at hlarge
    have hprod_le : ((j : ℝ) + lam) * Real.sin θ ≤ 2 * lam + 1 := by
      have : (((j : ℝ) + lam) * Real.sin θ) ^ 2 ≤ (2 * lam + 1) ^ 2 := by rw [mul_pow]; nlinarith
      nlinarith [mul_pos hjl hsin]
    refine (abs_eval_sphericalLegendrePoly_le_one hn3 j
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).trans ?_
    rw [Real.rpow_neg (mul_pos hjl hsin).le, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos (mul_pos hjl hsin) lam)]
    have h1 := Real.rpow_le_rpow (mul_pos hjl hsin).le hprod_le hlam.le
    change (((j : ℝ) + lam) * Real.sin θ) ^ lam ≤ Real.sqrt 2 * decayBase n
    nlinarith [h1, rpow_two_lam_add_one_le_decayBase hn3, one_le_sqrt_two, decayBase_pos hn3]

/-- **Bernstein's decay inequality** for normalized spherical Legendre polynomials:
for every `3 ≤ n`, `j : ℕ`, and `θ ∈ (0, π)`,
$$|P_j^n(\cos \theta)| \le C_n
  \left(\left(j + \frac{n - 2}{2}\right) \sin \theta\right)^{-(n-2)/2}.$$ -/
theorem abs_eval_sphericalLegendrePoly_cos_le {n j : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    |(sphericalLegendrePoly n j).eval (Real.cos θ)| ≤
      sphericalLegendreDecayConst n *
        (((j : ℝ) + ((n : ℝ) - 2) / 2) * Real.sin θ) ^ (-(((n : ℝ) - 2) / 2)) := by
  have hIoc (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
      |(sphericalLegendrePoly n j).eval (Real.cos t)| ≤
        sphericalLegendreDecayConst n *
          (((j : ℝ) + ((n : ℝ) - 2) / 2) * Real.sin t) ^ (-(((n : ℝ) - 2) / 2)) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · exact abs_eval_sphericalLegendrePoly_cos_le_Ioc_three j ht
    · exact abs_eval_sphericalLegendrePoly_cos_le_Ioc_ge_four (by omega) j ht
  by_cases hle : θ ≤ Real.pi / 2
  · exact hIoc θ ⟨hθ.1, hle⟩
  · simpa only [Real.cos_pi_sub, eval_sphericalLegendrePoly_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul, Real.sin_pi_sub] using
      hIoc (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩

/-- **Small-angle Bernstein decay corollary**: for every `3 ≤ n`, `1 ≤ j`, and `θ ∈ (0, π/2]`,
$$|P_j^n(\cos \theta)| \le C_n \left(\frac{\pi}{2}\right)^{(n-2)/2} (j \theta)^{-(n-2)/2}.$$ -/
theorem abs_eval_sphericalLegendrePoly_cos_le_rpow_theta {n j : ℕ} (hn : 3 ≤ n) (hj : 1 ≤ j)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2)) :
    |(sphericalLegendrePoly n j).eval (Real.cos θ)| ≤
      sphericalLegendreDecayConst n * (Real.pi / 2) ^ (((n : ℝ) - 2) / 2) *
        ((j : ℝ) * θ) ^ (-(((n : ℝ) - 2) / 2)) := by
  set lam : ℝ := ((n : ℝ) - 2) / 2
  have hlam : 0 < lam := half_sub_two_pos hn; have hpi := Real.pi_pos; have hθ_pos := hθ.1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (abs_eval_sphericalLegendrePoly_cos_le hn
    ⟨hθ.1, lt_of_le_of_lt hθ.2 (half_lt_self hpi)⟩).trans ?_
  have hprod_lb : (2 / Real.pi) * ((j : ℝ) * θ) ≤ ((j : ℝ) + lam) * Real.sin θ := by
    linarith [mul_le_mul (by linarith : (j : ℝ) ≤ (j : ℝ) + lam) (Real.mul_le_sin hθ.1.le hθ.2)
      (by positivity) (by positivity)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_nonpos (by positivity) hprod_lb (neg_nonpos.mpr hlam.le)).trans_eq ?_)
    (sphericalLegendreDecayConst_pos hn).le
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

/-- Active non-vacuity witness at `n = 3`, `j = 1`, `θ = π / 4`. -/
theorem abs_eval_sphericalLegendrePoly_cos_three_one_witness :
    |(sphericalLegendrePoly 3 1).eval (Real.cos (Real.pi / 4))| ≤
      sphericalLegendreDecayConst 3 * (Real.pi / 2) ^ (((3 : ℝ) - 2) / 2) *
        ((1 : ℝ) * (Real.pi / 4)) ^ (-(((3 : ℝ) - 2) / 2)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    abs_eval_sphericalLegendrePoly_cos_le_rpow_theta (n := 3) (j := 1) le_rfl le_rfl
      ⟨div_pos Real.pi_pos (by norm_num), by linarith [Real.pi_pos]⟩

end BernsteinDecay

end MvPolynomial
