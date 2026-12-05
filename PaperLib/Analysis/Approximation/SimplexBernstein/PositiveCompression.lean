module

public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import PaperLib.Analysis.Approximation.SimplexBernstein.SimplexOperator

import PaperLib.Analysis.Approximation.Jackson.Bernstein
import PaperLib.Analysis.MvPolynomial.SphericalKFunctional
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Positive Bernstein Compression on the Standard Simplex

Pure-proof under standard Lean axioms of **Positive Bernstein Compression** on the standard
Euclidean $m$-simplex
$\Delta^m \subset \mathbb{R}^{m+1}$: for every dimension $m \ge 1$ and order $r \ge 1$, there
exists $C_{m,r} > 0$ depending only on $(m, r)$ such that for all integers $n, k \ge 1$ and every
function $P \in C(\Delta^m, \mathbb{R})$ admitting a degree-$n$ Bernstein representation with
nonnegative coefficients,
$$E_k^{\Delta^m}(P) \le C_{m,r} \|P\|_\infty
  \min\!\left\{1, \left(\frac{\sqrt{n}}{k}\right)^r\right\}.$$

The proof lifts $P$ along the coordinate-squaring map $u \mapsto (u_0^2, \dots, u_m^2)$ to a
homogeneous polynomial $\Phi$ of degree $2n$ on the unit sphere $\mathbb{S}^m \subset
\mathbb{R}^{m+1}$:

1. **Complex planar rotations & polycircle bounds**: analytic continuation of $\Phi$ along chains
   of complex planar rotations $R_{ij}(z)$ ($|z| \le \rho \asymp ((d+1)\sqrt{n})^{-1}$) preserves
   the complex sphere $\sum_k w_k^2 = 1$ and keeps $\sum_k |w_k|^2$ close to $1$, yielding
   $|\Phi(w)| \le e \cdot \|P\|_{\infty,\Delta^m}$ by coefficient nonnegativity.
2. **Iterated Cauchy angular-derivative bounds**: applying the 1D Cauchy derivative estimate
   inductively along rotation chains gives uniform bounds
   $|(L_{i_1 j_1} \cdots L_{i_d j_d} \Phi)(u)| \le e (16(d+1))^d n^{d/2} \|P\|_{\infty,\Delta^m}$
   for all $u \in \mathbb{S}^m$.
3. **Spherical approximation ($m = 1$ and $m \ge 2$)**:
   - For $m = 1$, $\theta \mapsto \Phi(\cos \theta, \sin \theta)$ has $r$-th derivative bounded by
     $C_r n^{r/2} \|P\|$, and periodic iterated-derivative Jackson approximation
     (`AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv`) transfers to $\Delta^1$ via
     Chebyshev polynomials.
   - For $m \ge 2$ (`3 ≤ m + 1`), the Casimir operator $\frac{1}{2} \sum_{i,j} L_{ij}^2$ agrees on
     $\mathbb{S}^m$ with the weak spherical Laplace–Beltrami operator $\widetilde{\Delta}$ on
     homogeneous polynomials, giving $L^\infty$ bounds on $\widetilde{\Delta}^r \Phi$. Combining
     Ditzian–Jackson approximation (`norm_sub_sphereDeLaValleePoussinLp_le`), the direct
     Jackson–Peetre inequality (`sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional`),
     and `bestPolyError_sphere_comp_sqMap` yields $E_k^{\Delta^m}(P) \lesssim_{m,r}
     \|P\| (\sqrt{n}/k)^{2r}$.

## Main declarations

* `MvPolynomial.bestPolyError_simplex_positive_compression`: positive Bernstein compression for
  `P : C(stdSimplexEuclidean m, ℝ)` agreeing on $\Delta^m$ with a function satisfying
  `HasBernsteinCoeffsIn m n (Set.Ici 0)`.
* `MvPolynomial.bestPolyError_simplex_positive_compression_of_coeffs`: explicit-coefficient form for
  a nonnegative simplex Bernstein combination.
* `MvPolynomial.bestPolyError_simplex_positive_compression_witness`: nontrivial active witness on
  $\Delta^2$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Finset Nat Real

namespace MvPolynomial

local macro "𝔼 " n:term:arg : term => `(EuclideanSpace ℝ (Fin $n))
local macro "𝕊 " n:term:arg : term => `(sphere (0 : EuclideanSpace ℝ (Fin $n)) 1)
local macro "σₛ " n:term:arg : term =>
  `(MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin $n))))

/-! ### Section 1: Complex planar rotations and chain norms -/

section ComplexPlanarRot

/-- Complex planar rotation in the `(i, j)` coordinate plane of `Fin d → ℂ` by angle `z ∈ ℂ`,
acting as the identity when `i = j`. -/
private def complexPlanarRot {d : ℕ} (i j : Fin d) (z : ℂ) (v : Fin d → ℂ) : Fin d → ℂ :=
  if i = j then v
  else fun k ↦
    if k = i then Complex.cos z * v i - Complex.sin z * v j
    else if k = j then Complex.sin z * v i + Complex.cos z * v j
    else v k

private lemma complexPlanarRot_apply_of_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (z : ℂ)
    (v : Fin d → ℂ) (k : Fin d) :
    complexPlanarRot i j z v k =
      if k = i then Complex.cos z * v i - Complex.sin z * v j
      else if k = j then Complex.sin z * v i + Complex.cos z * v j else v k := by
  simp [complexPlanarRot, hij]

private lemma complexPlanarRot_zero {d : ℕ} (i j : Fin d) (v : Fin d → ℂ) :
    complexPlanarRot i j 0 v = v := by
  by_cases hij : i = j
  · subst hij; simp [complexPlanarRot]
  · ext k; rw [complexPlanarRot_apply_of_ne hij]
    split_ifs with h1 h2 <;> [subst h1; subst h2; rfl] <;> simp

private lemma fin_sum_erase_two_aux {α : Type*} [AddCommMonoid α] {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) (f : Fin d → α) :
    ∑ k : Fin d, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [(Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm,
    (Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm, add_assoc]

private lemma complexPlanarRot_add {d : ℕ} (i j : Fin d) (z w : ℂ) (v : Fin d → ℂ) :
    complexPlanarRot i j (z + w) v = complexPlanarRot i j z (complexPlanarRot i j w v) := by
  by_cases hij : i = j
  · subst hij; simp [complexPlanarRot]
  · have hji : j ≠ i := Ne.symm hij
    ext k; rw [complexPlanarRot_apply_of_ne hij, complexPlanarRot_apply_of_ne hij]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, complexPlanarRot_apply_of_ne hij, hji,
        Complex.cos_add, Complex.sin_add]; ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [hki, ↓reduceIte, complexPlanarRot_apply_of_ne hij,
          Complex.cos_add, Complex.sin_add]; ring
      · simp [hki, hkj, complexPlanarRot_apply_of_ne hij]

private lemma sum_sq_complexPlanarRot {d : ℕ} (i j : Fin d) (z : ℂ) (v : Fin d → ℂ) :
    ∑ k : Fin d, (complexPlanarRot i j z v k) ^ 2 = ∑ k : Fin d, (v k) ^ 2 := by
  by_cases hij : i = j
  · subst hij; simp [complexPlanarRot]
  · have hji : j ≠ i := Ne.symm hij
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (complexPlanarRot i j z v k) ^ 2 =
        ∑ k ∈ (Finset.univ.erase i).erase j, (v k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [complexPlanarRot_apply_of_ne hij, (Finset.mem_erase.mp hk).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [fin_sum_erase_two_aux hij, fin_sum_erase_two_aux hij, hrest]
    simp only [complexPlanarRot_apply_of_ne hij, ↓reduceIte, hji]
    linear_combination (v i ^ 2 + v j ^ 2) * Complex.sin_sq_add_cos_sq z

private def cNormSq {d : ℕ} (v : Fin d → ℂ) : ℝ := ∑ k : Fin d, ‖v k‖ ^ 2

private def cImNorm {d : ℕ} (v : Fin d → ℂ) : ℝ := Real.sqrt (∑ k : Fin d, (v k).im ^ 2)

private lemma cNormSq_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ cNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma cImNorm_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ cImNorm v := Real.sqrt_nonneg _

private lemma cNormSq_eq_re_add_im {d : ℕ} (v : Fin d → ℂ) :
    cNormSq v = (∑ k : Fin d, (v k).re ^ 2) + ∑ k : Fin d, (v k).im ^ 2 := by
  rw [cNormSq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

private lemma one_le_cNormSq_of_sum_sq_eq_one {d : ℕ} {v : Fin d → ℂ}
    (hv : ∑ k : Fin d, (v k) ^ 2 = 1) : 1 ≤ cNormSq v := by
  rw [show (1 : ℝ) = ‖∑ k : Fin d, (v k) ^ 2‖ by rw [hv, norm_one]]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_pow])

private lemma real_rot_preserves_cNormSq_and_cImNorm {d : ℕ} (i j : Fin d) (x : ℝ)
    (v : Fin d → ℂ) :
    cNormSq (complexPlanarRot i j (x : ℂ) v) = cNormSq v ∧
      cImNorm (complexPlanarRot i j (x : ℂ) v) = cImNorm v := by
  by_cases hij : i = j
  · subst hij; simp [complexPlanarRot]
  · have hji : j ≠ i := Ne.symm hij
    have hrest : ∀ k ∈ (Finset.univ.erase i).erase j, complexPlanarRot i j (x : ℂ) v k = v k :=
      fun k hk ↦ by
        simp [complexPlanarRot_apply_of_ne hij, (Finset.mem_erase.mp hk).1,
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    have hre : ∑ k : Fin d, (complexPlanarRot i j (x : ℂ) v k).re ^ 2 = ∑ k, (v k).re ^ 2 := by
      rw [fin_sum_erase_two_aux hij, fin_sum_erase_two_aux hij,
        Finset.sum_congr rfl fun k hk ↦ by rw [hrest k hk]]
      simp only [complexPlanarRot_apply_of_ne hij, ↓reduceIte, hji, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination ((v i).re ^ 2 + (v j).re ^ 2) * Real.sin_sq_add_cos_sq x
    have him : ∑ k : Fin d, (complexPlanarRot i j (x : ℂ) v k).im ^ 2 = ∑ k, (v k).im ^ 2 := by
      rw [fin_sum_erase_two_aux hij, fin_sum_erase_two_aux hij,
        Finset.sum_congr rfl fun k hk ↦ by rw [hrest k hk]]
      simp only [complexPlanarRot_apply_of_ne hij, ↓reduceIte, hji, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      linear_combination ((v i).im ^ 2 + (v j).im ^ 2) * Real.sin_sq_add_cos_sq x
    exact ⟨by rw [cNormSq_eq_re_add_im, cNormSq_eq_re_add_im, hre, him],
      by rw [cImNorm, cImNorm, him]⟩

private lemma real_one_le_cosh (y : ℝ) : 1 ≤ Real.cosh y := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]

private lemma real_exp_le_one_add_add_sq {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have h2 := Real.exp_bound (x := y) (n := 2) hy (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h2
  nlinarith [(abs_le.mp h2).2, sq_abs y, sq_nonneg y]

private lemma real_cosh_le_one_add_sq {y : ℝ} (hy : |y| ≤ 1) : Real.cosh y ≤ 1 + y ^ 2 := by
  rw [Real.cosh_eq]
  linarith [real_exp_le_one_add_add_sq hy,
    real_exp_le_one_add_add_sq (y := -y) (by simpa using hy), show (-y) ^ 2 = y ^ 2 by ring]

private lemma real_abs_sinh_le_two_mul {y : ℝ} (hy : |y| ≤ 1) : |Real.sinh y| ≤ 2 * |y| := by
  have hbound (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.sinh t ≤ 2 * t := by
    rw [Real.sinh_eq]
    nlinarith [real_exp_le_one_add_add_sq (y := t) (by rwa [abs_of_nonneg ht0]),
      Real.add_one_le_exp (-t)]
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg (by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ y)]),
      abs_of_nonneg hy0]
    exact hbound y hy0 (by rwa [abs_of_nonneg hy0] at hy)
  · rw [abs_of_nonpos (by rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : y ≤ -y)]),
      abs_of_nonpos hy0, ← Real.sinh_neg]
    exact hbound (-y) (neg_nonneg.mpr hy0) (by linarith [(abs_le.mp hy).1])

private lemma imag_rot_bounds {d : ℕ} (i j : Fin d) (y : ℝ) (v : Fin d → ℂ) :
    let w := complexPlanarRot i j ((y : ℂ) * Complex.I) v
    cImNorm w ≤ Real.cosh y * cImNorm v + |Real.sinh y| * Real.sqrt (cNormSq v) ∧
      cNormSq w ≤ Real.cosh (2 * y) * cNormSq v +
        2 * |Real.sinh (2 * y)| * Real.sqrt (cNormSq v) * cImNorm v := by
  intro w
  by_cases hij : i = j
  · subst hij
    have hw : w = v := by simp [w, complexPlanarRot]
    rw [hw]
    have hnn1 : 0 ≤ |Real.sinh y| * Real.sqrt (cNormSq v) := by positivity
    have hnn2 : 0 ≤ 2 * |Real.sinh (2 * y)| * Real.sqrt (cNormSq v) * cImNorm v := by
      have := cImNorm_nonneg v; positivity
    exact ⟨by nlinarith [real_one_le_cosh y, cImNorm_nonneg v],
      by nlinarith [real_one_le_cosh (2 * y), cNormSq_nonneg v]⟩
  have hji : j ≠ i := Ne.symm hij
  have hcos : Complex.cos ((y : ℂ) * Complex.I) = (Real.cosh y : ℂ) := by
    rw [Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsin : Complex.sin ((y : ℂ) * Complex.I) = (Real.sinh y : ℂ) * Complex.I := by
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  have hwi : w i = (Real.cosh y : ℂ) * v i - (Real.sinh y : ℂ) * Complex.I * v j := by
    simp [w, complexPlanarRot_apply_of_ne hij, hcos, hsin]
  have hwj : w j = (Real.sinh y : ℂ) * Complex.I * v i + (Real.cosh y : ℂ) * v j := by
    simp [w, complexPlanarRot_apply_of_ne hij, hji, hcos, hsin]
  have hw_rest : ∀ k ∈ (Finset.univ.erase i).erase j, w k = v k := fun k hk ↦ by
    simp [w, complexPlanarRot_apply_of_ne hij, (Finset.mem_erase.mp hk).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  set ai := (v i).re; set aj := (v j).re; set bi := (v i).im; set bj := (v j).im
  set c := Real.cosh y; set s := Real.sinh y
  have hwi_re : (w i).re = c * ai + s * bj := by
    rw [hwi]; simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hwi_im : (w i).im = c * bi - s * aj := by
    rw [hwi]; simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hwj_re : (w j).re = -s * bi + c * aj := by
    rw [hwj]; simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hwj_im : (w j).im = s * ai + c * bj := by
    rw [hwj]; simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hBsum : ∑ k : Fin d, (v k).im ^ 2 = cImNorm v ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  have hAsum_le : ai ^ 2 + aj ^ 2 ≤ cNormSq v := by
    rw [cNormSq_eq_re_add_im, fin_sum_erase_two_aux hij (fun k : Fin d ↦ (v k).re ^ 2)]
    linarith [Finset.sum_nonneg (s := (Finset.univ.erase i).erase j)
      (f := fun k ↦ (v k).re ^ 2) fun _ _ ↦ sq_nonneg _,
      Finset.sum_nonneg (s := Finset.univ) (f := fun k ↦ (v k).im ^ 2) fun _ _ ↦ sq_nonneg _]
  have hB2_le : bi ^ 2 + bj ^ 2 ≤ cImNorm v ^ 2 := by
    rw [← hBsum, fin_sum_erase_two_aux hij]
    linarith [Finset.sum_nonneg (s := (Finset.univ.erase i).erase j)
      (f := fun k ↦ (v k).im ^ 2) fun _ _ ↦ sq_nonneg _]
  have hcross : |aj * bi - ai * bj| ≤ Real.sqrt (cNormSq v) * cImNorm v := by
    have hsq : (aj * bi - ai * bj) ^ 2 ≤ cNormSq v * cImNorm v ^ 2 :=
      (show (aj * bi - ai * bj) ^ 2 ≤ (ai ^ 2 + aj ^ 2) * (bi ^ 2 + bj ^ 2) by
        nlinarith [sq_nonneg (ai * bi + aj * bj)]).trans
        (mul_le_mul hAsum_le hB2_le (by positivity) (cNormSq_nonneg v))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (cNormSq_nonneg v),
      Real.sqrt_sq (cImNorm_nonneg v)] at hsqrt
  have hcross_abs (α : ℝ) :
      α * (ai * bj - aj * bi) ≤ |α| * (Real.sqrt (cNormSq v) * cImNorm v) := by
    have h1 := le_abs_self (α * (ai * bj - aj * bi))
    rw [abs_mul, show |ai * bj - aj * bi| = |aj * bi - ai * bj| by
      rw [← abs_neg]; congr 1; ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcross (abs_nonneg α))
  refine ⟨?_, ?_⟩
  · rw [cImNorm, Real.sqrt_le_left (add_nonneg (mul_nonneg (Real.cosh_pos y).le (cImNorm_nonneg v))
      (mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg _))), fin_sum_erase_two_aux hij,
      Finset.sum_congr rfl fun k hk ↦ by rw [hw_rest k hk], hwi_im, hwj_im]
    have hrest_eq : ∑ k ∈ (Finset.univ.erase i).erase j, (v k).im ^ 2 =
        cImNorm v ^ 2 - (bi ^ 2 + bj ^ 2) := by
      have := fin_sum_erase_two_aux hij (fun k : Fin d ↦ (v k).im ^ 2); linarith
    rw [hrest_eq]
    have hsq_s : s ^ 2 * (ai ^ 2 + aj ^ 2) ≤ (|s| * Real.sqrt (cNormSq v)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (cNormSq_nonneg v)]
      exact mul_le_mul_of_nonneg_left hAsum_le (sq_nonneg s)
    have hcr := mul_le_mul_of_nonneg_left (hcross_abs s) (by linarith [Real.cosh_pos y] : 0 ≤ 2 * c)
    nlinarith [real_one_le_cosh y, sq_nonneg (c - 1), hB2_le]
  · rw [cNormSq, fin_sum_erase_two_aux hij,
      Finset.sum_congr rfl fun k hk ↦ by rw [hw_rest k hk]]
    have hrest_eq : ∑ k ∈ (Finset.univ.erase i).erase j, ‖v k‖ ^ 2 =
        cNormSq v - (ai ^ 2 + aj ^ 2 + bi ^ 2 + bj ^ 2) := by
      have h1 := fin_sum_erase_two_aux hij (fun k : Fin d ↦ ‖v k‖ ^ 2)
      rw [← cNormSq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        at h1
      dsimp only [ai, aj, bi, bj]; linarith
    have hrest_nonneg : 0 ≤ cNormSq v - (ai ^ 2 + aj ^ 2 + bi ^ 2 + bj ^ 2) := by
      rw [← hrest_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hrest_eq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      hwi_re, hwi_im, hwj_re, hwj_im]
    have hch2 : Real.cosh (2 * y) = c ^ 2 + s ^ 2 := by
      have h := Real.cosh_add y y; rw [show y + y = 2 * y by ring] at h
      dsimp only [c, s]; rw [h]; ring
    have hsh2 : Real.sinh (2 * y) = 2 * c * s := by
      have h := Real.sinh_add y y; rw [show y + y = 2 * y by ring] at h
      dsimp only [c, s]; rw [h]; ring
    have hcr := mul_le_mul_of_nonneg_left (hcross_abs (Real.sinh (2 * y))) zero_le_two
    have hid : (c * ai + s * bj) * (c * ai + s * bj) + (c * bi - s * aj) * (c * bi - s * aj) +
        ((-s * bi + c * aj) * (-s * bi + c * aj) + (s * ai + c * bj) * (s * ai + c * bj)) =
        (c ^ 2 + s ^ 2) * (ai ^ 2 + aj ^ 2 + bi ^ 2 + bj ^ 2) +
          2 * (2 * c * s * (ai * bj - aj * bi)) := by ring
    rw [hid, ← hch2, ← hsh2]
    nlinarith [real_one_le_cosh (2 * y), hrest_nonneg, hcr]

private lemma complexPlanarRot_step_bounds {d : ℕ} (i j : Fin d) {z : ℂ} {ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) (hz : ‖z‖ ≤ ρ) {v : Fin d → ℂ} :
    let w := complexPlanarRot i j z v
    cImNorm w ≤ (1 + ρ ^ 2) * cImNorm v + 2 * ρ * Real.sqrt (cNormSq v) ∧
      cNormSq w ≤ (1 + 4 * ρ ^ 2) * cNormSq v + 8 * ρ * Real.sqrt (cNormSq v) * cImNorm v := by
  intro w
  set x : ℝ := z.re; set y : ℝ := z.im
  have hw_eq : w = complexPlanarRot i j (x : ℂ) (complexPlanarRot i j ((y : ℂ) * Complex.I) v) := by
    dsimp only [w]; rw [← complexPlanarRot_add, Complex.re_add_im]
  have hy_le : |y| ≤ ρ := (Complex.abs_im_le_norm z).trans hz
  have hy_sq : y ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
  have hy1 : |y| ≤ 1 := hy_le.trans (by linarith)
  have h2y1 : |2 * y| ≤ 1 := by rw [abs_mul, abs_of_pos two_pos]; linarith
  have hpres := real_rot_preserves_cNormSq_and_cImNorm i j x
    (complexPlanarRot i j ((y : ℂ) * Complex.I) v)
  have him := imag_rot_bounds i j y v
  rw [hw_eq, hpres.1, hpres.2]
  have hch1 : Real.cosh y ≤ 1 + ρ ^ 2 := (real_cosh_le_one_add_sq hy1).trans (by linarith)
  have hsh1 : |Real.sinh y| ≤ 2 * ρ := (real_abs_sinh_le_two_mul hy1).trans (by linarith)
  have hch2 : Real.cosh (2 * y) ≤ 1 + 4 * ρ ^ 2 :=
    (real_cosh_le_one_add_sq h2y1).trans (by linarith)
  have hsh2 : |Real.sinh (2 * y)| ≤ 4 * ρ :=
    (real_abs_sinh_le_two_mul h2y1).trans (by rw [abs_mul, abs_of_pos two_pos]; linarith)
  refine ⟨him.1.trans (add_le_add (mul_le_mul_of_nonneg_right hch1 (cImNorm_nonneg v))
      (mul_le_mul_of_nonneg_right hsh1 (Real.sqrt_nonneg _))),
    him.2.trans (add_le_add (mul_le_mul_of_nonneg_right hch2 (cNormSq_nonneg v)) ?_)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith : 2 * |Real.sinh (2 * y)| ≤ 8 * ρ) (Real.sqrt_nonneg _)) (cImNorm_nonneg v)

/-- Chain of complex planar rotations applied to `v : Fin d → ℂ`, with `idx 0` innermost. -/
private def rotChain {d : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin d × Fin d) → (Fin k → ℂ) → (Fin d → ℂ) → (Fin d → ℂ)
  | 0, _, _, v => v
  | _ + 1, idx, z, v =>
      rotChain (fun t ↦ idx t.succ) (fun t ↦ z t.succ)
        (complexPlanarRot (idx 0).1 (idx 0).2 (z 0) v)

private lemma rotChain_step_bounds {d : ℕ} {D : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / (16 * ((D : ℝ) + 1))) :
    ∀ {k : ℕ} (j : ℕ), j + k ≤ D → ∀ (idx : Fin k → Fin d × Fin d) {z : Fin k → ℂ}
      {v : Fin d → ℂ},
      (∀ t, ‖z t‖ ≤ ρ) → ∑ l : Fin d, (v l) ^ 2 = 1 →
      cNormSq v ≤ (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ j →
      cImNorm v ≤ 5 * (j : ℝ) * ρ →
      1 ≤ cNormSq (rotChain idx z v) ∧
        cNormSq (rotChain idx z v) ≤ (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ (j + k) ∧
        cImNorm (rotChain idx z v) ≤ 5 * ((j + k : ℕ) : ℝ) * ρ
  | 0, _, _, _, _, _, _, hv1, hvN, hvI => by
    simp only [rotChain, add_zero]; exact ⟨one_le_cNormSq_of_sum_sq_eq_one hv1, hvN, hvI⟩
  | k + 1, j, hjk, idx, z, v, hz, hv1, hvN, hvI => by
    have hD_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
    have hρ_half : ρ ≤ 1 / 2 := hρ.trans (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith)
    set w := complexPlanarRot (idx 0).1 (idx 0).2 (z 0) v
    have hstep := complexPlanarRot_step_bounds (idx 0).1 (idx 0).2 hρ_half (hz 0) (v := v)
    have hw1 : ∑ l : Fin d, (w l) ^ 2 = 1 := (sum_sq_complexPlanarRot _ _ _ _).trans hv1
    have h1_le_v : 1 ≤ cNormSq v := one_le_cNormSq_of_sum_sq_eq_one hv1
    have hDρ : ((D : ℝ) + 1) * ρ ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hρ hD_pos.le
      rwa [show ((D : ℝ) + 1) * (1 / (16 * ((D : ℝ) + 1))) = 1 / 16 by field_simp [hD_pos.ne']]
        at this
    have hj_le_D1 : (j : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast (show j ≤ D + 1 by omega)
    have h84 : 84 * ((D : ℝ) + 1) * ρ ^ 2 * (j : ℝ) ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity) hDρ 2
      have h2 : ((D : ℝ) + 1) * ρ ^ 2 * (j : ℝ) ≤ (((D : ℝ) + 1) * ρ) ^ 2 := by
        rw [show (((D : ℝ) + 1) * ρ) ^ 2 = ((D : ℝ) + 1) * ρ ^ 2 * ((D : ℝ) + 1) by ring]
        exact mul_le_mul_of_nonneg_left hj_le_D1 (by positivity)
      linarith
    have hv_le_4 : cNormSq v ≤ 4 := by
      have he4 : Real.exp 1 ≤ 4 := by linarith [real_exp_le_one_add_add_sq (y := 1) (by norm_num)]
      have hexp1 : (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ j ≤
          Real.exp (84 * ((D : ℝ) + 1) * ρ ^ 2 * (j : ℝ)) := by
        calc (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ j
            ≤ (Real.exp (84 * ((D : ℝ) + 1) * ρ ^ 2)) ^ j :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (84 * ((D : ℝ) + 1) * ρ ^ 2)]) j
          _ = Real.exp (84 * ((D : ℝ) + 1) * ρ ^ 2 * (j : ℝ)) := by
              rw [← Real.exp_nat_mul]; ring_nf
      exact hvN.trans (hexp1.trans ((Real.exp_le_exp.mpr h84).trans he4))
    have hsqrt_v : Real.sqrt (cNormSq v) ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith : cNormSq v ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq zero_le_two)
    have hwI : cImNorm w ≤ 5 * ((j + 1 : ℕ) : ℝ) * ρ := by
      have hρ2 : ρ ^ 2 * (5 * (j : ℝ) * ρ) ≤ ρ := by
        have h2 : ρ * (j : ℝ) ≤ 1 / 16 :=
          (mul_le_mul_of_nonneg_left hj_le_D1 hρ0).trans (by linarith)
        have h3 : ρ * (5 * (j : ℝ) * ρ) ≤ 1 := by
          rw [show ρ * (5 * (j : ℝ) * ρ) = 5 * (ρ * (j : ℝ)) * ρ by ring]; nlinarith
        calc ρ ^ 2 * (5 * (j : ℝ) * ρ) = ρ * (ρ * (5 * (j : ℝ) * ρ)) := by ring
          _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left h3 hρ0
          _ = ρ := mul_one ρ
      calc cImNorm w ≤ (1 + ρ ^ 2) * (5 * (j : ℝ) * ρ) + 2 * ρ * 2 :=
            hstep.1.trans (add_le_add (mul_le_mul_of_nonneg_left hvI (by positivity))
              (mul_le_mul_of_nonneg_left hsqrt_v (by positivity)))
        _ = 5 * (j : ℝ) * ρ + ρ ^ 2 * (5 * (j : ℝ) * ρ) + 4 * ρ := by ring
        _ ≤ 5 * ((j + 1 : ℕ) : ℝ) * ρ := by push_cast; linarith
    have hwN : cNormSq w ≤ (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ (j + 1) := by
      have hterm2 : 8 * ρ * Real.sqrt (cNormSq v) * cImNorm v ≤
          80 * ((D : ℝ) + 1) * ρ ^ 2 * cNormSq v := by
        have hsq_le : Real.sqrt (cNormSq v) ≤ 2 * cNormSq v := by linarith
        have h1 : 8 * ρ * Real.sqrt (cNormSq v) * cImNorm v ≤
            8 * ρ * (2 * cNormSq v) * (5 * (j : ℝ) * ρ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by positivity)) hvI
            (cImNorm_nonneg v) (by positivity)
        rw [show 8 * ρ * (2 * cNormSq v) * (5 * (j : ℝ) * ρ) =
            80 * (j : ℝ) * ρ ^ 2 * cNormSq v by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hj_le_D1 (by norm_num)) (sq_nonneg ρ)) (cNormSq_nonneg v))
      calc cNormSq w
          ≤ (1 + 4 * ((D : ℝ) + 1) * ρ ^ 2) * cNormSq v +
              80 * ((D : ℝ) + 1) * ρ ^ 2 * cNormSq v :=
            hstep.2.trans (add_le_add (mul_le_mul_of_nonneg_right
              (by nlinarith [sq_nonneg ρ, Nat.cast_nonneg (α := ℝ) D]) (cNormSq_nonneg v)) hterm2)
        _ = (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) * cNormSq v := by ring
        _ ≤ (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) * (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ j :=
            mul_le_mul_of_nonneg_left hvN (by positivity)
        _ = (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ (j + 1) := (pow_succ' _ j).symm
    simpa [rotChain, w, add_assoc, add_left_comm, add_comm] using
      rotChain_step_bounds hρ0 hρ (j + 1) (by omega) (fun t ↦ idx t.succ) (fun t ↦ hz t.succ)
        hw1 hwN hwI

private lemma cNormSq_pow_le_exp_one_of_rotChain {d D n : ℕ} (hn : 1 ≤ n)
    (idx : Fin D → Fin d × Fin d) {u : Fin d → ℝ} (hu : ∑ l : Fin d, (u l) ^ 2 = 1)
    {z : Fin D → ℂ} (hz : ∀ t, ‖z t‖ ≤ 1 / (16 * ((D : ℝ) + 1) * Real.sqrt (n : ℝ))) :
    let w := rotChain idx z (fun l ↦ (u l : ℂ))
    1 ≤ cNormSq w ∧ cNormSq w ^ n ≤ Real.exp 1 := by
  intro w
  set ρ : ℝ := 1 / (16 * ((D : ℝ) + 1) * Real.sqrt (n : ℝ))
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_num; exact_mod_cast hn
  have hu1 : ∑ l : Fin d, ((u l : ℂ)) ^ 2 = 1 := by
    rw [show (∑ l : Fin d, ((u l : ℂ)) ^ 2) = ((∑ l : Fin d, (u l) ^ 2 : ℝ) : ℂ) by
      push_cast; rfl, hu, Complex.ofReal_one]
  have hbd := rotChain_step_bounds (by positivity)
    (one_div_le_one_div_of_le (by positivity) (by nlinarith) : ρ ≤ 1 / (16 * ((D : ℝ) + 1)))
    0 (by omega) idx hz hu1 (by rw [cNormSq_eq_re_add_im]; simp [hu]) (by rw [cImNorm]; simp)
  simp only [zero_add] at hbd
  refine ⟨hbd.1, ?_⟩
  have hD1 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have harg : 84 * ((D : ℝ) + 1) * ρ ^ 2 * (D : ℝ) * (n : ℝ) ≤ 1 := by
    dsimp only [ρ]
    rw [show 84 * ((D : ℝ) + 1) * (1 / (16 * ((D : ℝ) + 1) * Real.sqrt (n : ℝ))) ^ 2 *
          (D : ℝ) * (n : ℝ) = (84 / 256 : ℝ) * ((D : ℝ) / ((D : ℝ) + 1)) by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hD1.ne', hn_pos.ne']; ring]
    linarith [div_le_one_of_le₀ (show (D : ℝ) ≤ (D : ℝ) + 1 by linarith) hD1.le]
  calc cNormSq w ^ n ≤ (1 + 84 * ((D : ℝ) + 1) * ρ ^ 2) ^ (D * n) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (cNormSq_nonneg w) hbd.2.1 n
    _ ≤ (Real.exp (84 * ((D : ℝ) + 1) * ρ ^ 2)) ^ (D * n) :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (84 * ((D : ℝ) + 1) * ρ ^ 2)]) (D * n)
    _ = Real.exp (84 * ((D : ℝ) + 1) * ρ ^ 2 * (D : ℝ) * (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr harg

end ComplexPlanarRot

/-! ### Section 2: Spherical square lift and complex polycircle bound -/

section PolycircleBound

private def sqLiftPoly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ) : MvPolynomial (Fin (m + 1)) ℝ :=
  P.bind₁ fun i ↦ X i ^ 2

private lemma eval_sqLiftPoly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ) (u : Fin (m + 1) → ℝ) :
    eval u (sqLiftPoly P) = eval (fun i ↦ (u i) ^ 2) P := by
  rw [sqLiftPoly, ← aeval_eq_eval, aeval_bind₁]; simp [aeval_eq_eval]

private lemma aeval_sqLiftPoly {m : ℕ} (P : MvPolynomial (Fin (m + 1)) ℝ) (w : Fin (m + 1) → ℂ) :
    aeval w (sqLiftPoly P) = aeval (fun i ↦ (w i) ^ 2) P := by
  simp [sqLiftPoly, aeval_bind₁]

private def bernsteinPolyOfCoeffs (m n : ℕ) (c : (Fin (m + 1) → ℕ) → ℝ) :
    MvPolynomial (Fin (m + 1)) ℝ :=
  ∑ a ∈ simplexIndex m n, C (c a) * simplexBernsteinBasis m n a

private lemma eval_bernsteinPolyOfCoeffs (m n : ℕ) (c : (Fin (m + 1) → ℕ) → ℝ)
    (p : Fin (m + 1) → ℝ) :
    eval p (bernsteinPolyOfCoeffs m n c) =
      ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a) := by
  simp [bernsteinPolyOfCoeffs]

private lemma isHomogeneous_sqLiftPoly_bernsteinPolyOfCoeffs (m n : ℕ)
    (c : (Fin (m + 1) → ℕ) → ℝ) :
    (sqLiftPoly (bernsteinPolyOfCoeffs m n c)).IsHomogeneous (2 * n) := by
  rw [sqLiftPoly, bernsteinPolyOfCoeffs, map_sum]
  refine IsHomogeneous.sum _ _ _ fun a ha ↦ ?_
  rw [map_mul, bind₁_C_right, simplexBernsteinBasis_def, map_mul, bind₁_C_right, map_prod]
  have hprod : (∏ i : Fin (m + 1), (bind₁ fun k ↦ (X k : MvPolynomial (Fin (m + 1)) ℝ) ^ 2)
      (X i ^ a i)).IsHomogeneous (2 * n) := by
    rw [Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, bind₁_X_right, ← pow_mul],
      show 2 * n = ∑ i : Fin (m + 1), 2 * a i by
        rw [← Finset.mul_sum, mem_simplexIndex_iff.mp ha]]
    exact IsHomogeneous.prod Finset.univ (fun i ↦ (X i : MvPolynomial (Fin (m + 1)) ℝ) ^ (2 * a i))
      (fun i ↦ 2 * a i) fun i _ ↦ by simpa [one_mul] using (isHomogeneous_X ℝ i).pow (2 * a i)
  simpa [mul_assoc, zero_add] using ((isHomogeneous_C (Fin (m + 1)) (c a)).mul
    (isHomogeneous_C (Fin (m + 1)) (Nat.multinomial Finset.univ a : ℝ))).mul hprod

private lemma norm_aeval_sqLiftPoly_le {m n : ℕ} {c : (Fin (m + 1) → ℕ) → ℝ}
    (hc : ∀ a ∈ simplexIndex m n, 0 ≤ c a) {M : ℝ}
    (hM : ∀ p ∈ simplexDomain m, |eval p (bernsteinPolyOfCoeffs m n c)| ≤ M)
    {w : Fin (m + 1) → ℂ} (hw : 0 < cNormSq w) :
    ‖aeval w (sqLiftPoly (bernsteinPolyOfCoeffs m n c))‖ ≤ cNormSq w ^ n * M := by
  let q : Fin (m + 1) → ℝ := fun i ↦ ‖w i‖ ^ 2 / cNormSq w
  have hq : q ∈ simplexDomain m := mem_simplexDomain_iff.mpr
    ⟨fun i ↦ div_nonneg (sq_nonneg _) hw.le, by rw [← Finset.sum_div]; exact div_self hw.ne'⟩
  have haeval : aeval w (sqLiftPoly (bernsteinPolyOfCoeffs m n c)) =
      ∑ a ∈ simplexIndex m n, (c a : ℂ) * ((Nat.multinomial Finset.univ a : ℝ) : ℂ) *
        ∏ i : Fin (m + 1), ((w i) ^ 2) ^ a i := by
    rw [aeval_sqLiftPoly, bernsteinPolyOfCoeffs, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [simplexBernsteinBasis_def, map_mul, map_mul, map_prod, aeval_C, aeval_C, mul_assoc]
    congr 1; congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, aeval_X]
  rw [haeval]
  calc ‖∑ a ∈ simplexIndex m n, (c a : ℂ) * ((Nat.multinomial Finset.univ a : ℝ) : ℂ) *
          ∏ i : Fin (m + 1), ((w i) ^ 2) ^ a i‖
      ≤ ∑ a ∈ simplexIndex m n, ‖(c a : ℂ) * ((Nat.multinomial Finset.univ a : ℝ) : ℂ) *
          ∏ i : Fin (m + 1), ((w i) ^ 2) ^ a i‖ := norm_sum_le _ _
    _ = cNormSq w ^ n * eval q (bernsteinPolyOfCoeffs m n c) := by
        rw [eval_bernsteinPolyOfCoeffs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hc a ha), Real.norm_of_nonneg (Nat.cast_nonneg _), norm_prod,
          eval_simplexBernsteinBasis]
        have h1 (i : Fin (m + 1)) : ‖((w i) ^ 2) ^ a i‖ = (cNormSq w * q i) ^ a i := by
          dsimp only [q]; rw [norm_pow, norm_pow, mul_div_cancel₀ _ hw.ne']
        have hprod : ∏ i : Fin (m + 1), ‖((w i) ^ 2) ^ a i‖ =
            cNormSq w ^ n * ∏ i : Fin (m + 1), (q i) ^ a i := by
          rw [Finset.prod_congr rfl fun i _ ↦ h1 i]
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            mem_simplexIndex_iff.mp ha]
        rw [hprod]; ring
    _ ≤ cNormSq w ^ n * M :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM q hq)) (pow_nonneg hw.le n)

end PolycircleBound

/-! ### Section 3: Complex differentiation and iterated Cauchy angular-derivative bounds -/

section IteratedCauchy

private lemma hasDerivAt_aeval_complexPlanarRot {d : ℕ} (i j : Fin d)
    (Q : MvPolynomial (Fin d) ℝ) (v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (fun ζ : ℂ ↦ aeval (complexPlanarRot i j ζ v) Q)
      (aeval (complexPlanarRot i j z v) (angularDeriv i j Q)) z := by
  by_cases hij : i = j
  · subst hij; simpa [complexPlanarRot, angularDeriv_self] using hasDerivAt_const z (aeval v Q)
  have hji : j ≠ i := Ne.symm hij
  let QC : MvPolynomial (Fin d) ℂ := map (algebraMap ℝ ℂ) Q
  have haeval_eq (w : Fin d → ℂ) : aeval w Q = eval w QC := by simp [QC, aeval_def, eval_map]
  have hcoord (k : Fin d) : HasDerivAt (fun ζ : ℂ ↦ complexPlanarRot i j ζ v k)
      (if k = i then -complexPlanarRot i j z v j
       else if k = j then complexPlanarRot i j z v i else 0) z := by
    simp_rw [complexPlanarRot_apply_of_ne hij]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, hji]
      exact (((Complex.hasDerivAt_cos z).mul_const (v i)).sub
        ((Complex.hasDerivAt_sin z).mul_const (v j))).congr_deriv (by ring)
    · by_cases hkj : k = j
      · simp only [hkj, hji, ↓reduceIte]
        exact (((Complex.hasDerivAt_sin z).mul_const (v i)).add
          ((Complex.hasDerivAt_cos z).mul_const (v j))).congr_deriv (by ring)
      · simp only [hki, hkj, ↓reduceIte]; exact hasDerivAt_const z (v k)
  have hcomp := (QC.hasFDerivAt_eval (complexPlanarRot i j z v)).comp_hasDerivAt z
    (hasDerivAt_pi.mpr hcoord)
  have hfun : (fun ζ : ℂ ↦ aeval (complexPlanarRot i j ζ v) Q) =
      fun ζ : ℂ ↦ eval (complexPlanarRot i j ζ v) QC := by
    ext ζ; exact haeval_eq (complexPlanarRot i j ζ v)
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    angularDeriv_apply, map_sub, map_mul, aeval_X]
  rw [fin_sum_erase_two_aux hij, Finset.sum_eq_zero fun k hk ↦ by
    simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1],
    add_zero]
  simp only [↓reduceIte, hji]
  have hpderiv (k : Fin d) : eval (complexPlanarRot i j z v) (pderiv k QC) =
      aeval (complexPlanarRot i j z v) (pderiv k Q) := by
    simp only [QC, aeval_def, eval_map, pderiv_map]
  rw [hpderiv i, hpderiv j]; ring

/-- Iterated angular derivative `L_{idx 0} ∘ ⋯ ∘ L_{idx (k-1)} Q`. -/
private def iterAngularDeriv {d : ℕ} :
    ∀ {k : ℕ}, (Fin k → Fin d × Fin d) → MvPolynomial (Fin d) ℝ → MvPolynomial (Fin d) ℝ
  | 0, _, Q => Q
  | _ + 1, idx, Q => angularDeriv (idx 0).1 (idx 0).2 (iterAngularDeriv (fun t ↦ idx t.succ) Q)

private lemma norm_aeval_iterAngularDeriv_le {d : ℕ} {ρ B : ℝ} (hρ : 0 < ρ) :
    ∀ (k : ℕ) (idx : Fin k → Fin d × Fin d) (Q : MvPolynomial (Fin d) ℝ) (v : Fin d → ℂ),
      (∀ z : Fin k → ℂ, (∀ t, ‖z t‖ ≤ ρ) → ‖aeval (rotChain idx z v) Q‖ ≤ B) →
      ‖aeval v (iterAngularDeriv idx Q)‖ ≤ B / ρ ^ k := by
  intro k
  induction k with
  | zero => intro _ Q v hB; simpa [iterAngularDeriv, rotChain] using hB Fin.elim0 fun t ↦ t.elim0
  | succ k ih =>
    intro idx Q v hB
    have hinner (ζ : ℂ) (hζ : ‖ζ‖ ≤ ρ) :
        ‖aeval (complexPlanarRot (idx 0).1 (idx 0).2 ζ v)
          (iterAngularDeriv (fun t ↦ idx t.succ) Q)‖ ≤ B / ρ ^ k :=
      ih (fun t ↦ idx t.succ) Q (complexPlanarRot (idx 0).1 (idx 0).2 ζ v) fun z' hz' ↦ by
        let zc : Fin (k + 1) → ℂ := Fin.cons (α := fun _ ↦ ℂ) ζ z'
        have hz : ∀ t : Fin (k + 1), ‖zc t‖ ≤ ρ :=
          Fin.cases (motive := fun t ↦ ‖zc t‖ ≤ ρ)
            (by simpa [zc] using hζ) (fun s ↦ by simpa [zc] using hz' s)
        simpa [rotChain, zc] using hB zc hz
    have hdiff : Differentiable ℂ (fun ζ : ℂ ↦
        aeval (complexPlanarRot (idx 0).1 (idx 0).2 ζ v)
          (iterAngularDeriv (fun t ↦ idx t.succ) Q)) := fun ζ ↦
      (hasDerivAt_aeval_complexPlanarRot (idx 0).1 (idx 0).2 _ v ζ).differentiableAt
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (c := (0 : ℂ)) (R := ρ) (C := B / ρ ^ k) hρ hdiff.diffContOnCl fun ζ hζ ↦
        hinner ζ (by simpa [mem_sphere_zero_iff_norm] using hζ.le)
    have hderiv0 : deriv (fun ζ : ℂ ↦ aeval (complexPlanarRot (idx 0).1 (idx 0).2 ζ v)
        (iterAngularDeriv (fun t ↦ idx t.succ) Q)) 0 =
        aeval v (angularDeriv (idx 0).1 (idx 0).2 (iterAngularDeriv (fun t ↦ idx t.succ) Q)) := by
      have h := (hasDerivAt_aeval_complexPlanarRot (idx 0).1 (idx 0).2
        (iterAngularDeriv (fun t ↦ idx t.succ) Q) v 0).deriv
      rwa [complexPlanarRot_zero] at h
    rw [hderiv0] at hcauchy
    exact hcauchy.trans_eq (by rw [div_div, ← pow_succ])

private lemma abs_eval_iterAngularDeriv_sqLiftPoly_le {m n D : ℕ} (hn : 1 ≤ n)
    {c : (Fin (m + 1) → ℕ) → ℝ} (hc : ∀ a ∈ simplexIndex m n, 0 ≤ c a) {M : ℝ}
    (hM : ∀ p ∈ simplexDomain m, |eval p (bernsteinPolyOfCoeffs m n c)| ≤ M)
    (idx : Fin D → Fin (m + 1) × Fin (m + 1)) {u : Fin (m + 1) → ℝ}
    (hu : ∑ l : Fin (m + 1), (u l) ^ 2 = 1) :
    |eval u (iterAngularDeriv idx (sqLiftPoly (bernsteinPolyOfCoeffs m n c)))| ≤
      Real.exp 1 * (16 * ((D : ℝ) + 1)) ^ D * (Real.sqrt (n : ℝ)) ^ D * M := by
  have hM0 : 0 ≤ M := by
    obtain ⟨p, hp⟩ := simplexDomain_nonempty m; exact (abs_nonneg _).trans (hM p hp)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ : ℝ := 1 / (16 * ((D : ℝ) + 1) * Real.sqrt (n : ℝ))
  have hbound := norm_aeval_iterAngularDeriv_le (by positivity : 0 < ρ) D idx
    (sqLiftPoly (bernsteinPolyOfCoeffs m n c)) (fun l ↦ (u l : ℂ)) (B := Real.exp 1 * M)
    fun z hz ↦ by
      have hrc := cNormSq_pow_le_exp_one_of_rotChain hn idx hu hz
      exact (norm_aeval_sqLiftPoly_le hc hM (lt_of_lt_of_le zero_lt_one hrc.1)).trans
        (mul_le_mul_of_nonneg_right hrc.2 hM0)
  have haeval_real (P : MvPolynomial (Fin (m + 1)) ℝ) :
      aeval (fun l ↦ (u l : ℂ)) P = ((eval u P : ℝ) : ℂ) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [haeval_real, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact hbound.trans_eq (by dsimp only [ρ]; rw [one_div, inv_pow, div_inv_eq_mul, mul_pow]; ring)

end IteratedCauchy

/-! ### Section 4: Dimension `m = 1` case via periodic Jackson approximation -/

section DimOne

private lemma hasDerivAt_eval_cos_sin (Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ eval ![Real.cos t, Real.sin t] Q)
      (eval ![Real.cos θ, Real.sin θ] (angularDeriv (0 : Fin 2) 1 Q)) θ := by
  have hcoord (k : Fin 2) : HasDerivAt (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ) k)
      (![-Real.sin θ, Real.cos θ] k) θ := by
    fin_cases k <;> [simpa using Real.hasDerivAt_cos θ; simpa using Real.hasDerivAt_sin θ]
  refine ((Q.hasFDerivAt_eval ![Real.cos θ, Real.sin θ]).comp_hasDerivAt θ
    (hasDerivAt_pi.mpr hcoord)).congr_deriv ?_
  rw [sum_apply]
  simp only [Fin.sum_univ_two, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, angularDeriv_apply, map_sub, map_mul,
    eval_X]
  ring

private lemma contDiff_eval_cos_sin (Q : MvPolynomial (Fin 2) ℝ) (r : ℕ) :
    ContDiff ℝ r (fun t : ℝ ↦ (eval ![Real.cos t, Real.sin t] Q : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi : ContDiff ℝ r (fun t : ℝ ↦ (![Real.cos t, Real.sin t] : Fin 2 → ℝ) i) := by
      fin_cases i <;> [simpa using Real.contDiff_cos; simpa using Real.contDiff_sin]
    simpa [map_mul, eval_X] using hp.mul hi

private lemma iteratedDeriv_eval_cos_sin (r : ℕ) :
    ∀ (Q : MvPolynomial (Fin 2) ℝ) (θ : ℝ),
      iteratedDeriv r (fun t : ℝ ↦ (eval ![Real.cos t, Real.sin t] Q : ℂ)) θ =
        ((eval ![Real.cos θ, Real.sin θ]
          (iterAngularDeriv (fun _ : Fin r ↦ ((0 : Fin 2), (1 : Fin 2))) Q) : ℝ) : ℂ) := by
  have hcomm (k : ℕ) : ∀ P : MvPolynomial (Fin 2) ℝ,
      iterAngularDeriv (fun _ : Fin k ↦ ((0 : Fin 2), (1 : Fin 2))) (angularDeriv 0 1 P) =
        angularDeriv 0 1 (iterAngularDeriv (fun _ : Fin k ↦ ((0 : Fin 2), (1 : Fin 2))) P) := by
    induction k with
    | zero => intro P; simp [iterAngularDeriv]
    | succ l ihl =>
      intro P
      change angularDeriv 0 1 (iterAngularDeriv (fun _ : Fin l ↦ (0, 1)) (angularDeriv 0 1 P)) =
        angularDeriv 0 1 (angularDeriv 0 1 (iterAngularDeriv (fun _ : Fin l ↦ (0, 1)) P))
      rw [ihl P]
  induction r with
  | zero => intro Q θ; simp [iteratedDeriv_zero, iterAngularDeriv]
  | succ k ih =>
    intro Q θ; rw [iteratedDeriv_succ']
    have hderiv : deriv (fun t : ℝ ↦ (eval ![Real.cos t, Real.sin t] Q : ℂ)) =
        fun t : ℝ ↦ (eval ![Real.cos t, Real.sin t] (angularDeriv (0 : Fin 2) 1 Q) : ℂ) := by
      ext t; exact (hasDerivAt_eval_cos_sin Q t).ofReal_comp.deriv
    rw [hderiv, ih (angularDeriv (0 : Fin 2) 1 Q) θ, hcomm k Q]; rfl

private lemma trigPoly_even_re_mem_polySubmoduleIcc {N : ℕ}
    {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N)
    (heven : ∀ u : AddCircle (2 * Real.pi), Q (-u) = Q u) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ N ∧
      ∀ θ : ℝ, p.eval (Real.cos θ) = (Q (θ : AddCircle (2 * Real.pi))).re := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set b := AddCircle.trigPolyBasis (T := 2 * Real.pi) N
  set c := b.repr ⟨Q, hQ⟩
  have hsum : Q = ∑ k : Finset.Icc (-(N : ℤ)) N, c k • fourier (T := 2 * Real.pi) k.1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, AddCircle.coe_trigPolyBasis, b, c]
      using congrArg Subtype.val (b.sum_repr ⟨Q, hQ⟩).symm
  let p : Polynomial ℝ := ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
    Polynomial.C (fourierCoeff (T := 2 * Real.pi) Q k).re * Polynomial.Chebyshev.T ℝ k
  refine ⟨p, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦
    Polynomial.natDegree_mul_le.trans ?_), fun θ ↦ ?_⟩
  · rw [Polynomial.natDegree_C, zero_add, Polynomial.Chebyshev.natDegree_T]
    have := Finset.mem_Icc.mp hk; omega
  · have lhs_eq : (Q (θ : AddCircle (2 * Real.pi))).re = ∑ k : Finset.Icc (-(N : ℤ)) N,
        (fourierCoeff (T := 2 * Real.pi) Q k.1).re *
          (Polynomial.Chebyshev.T ℝ k.1).eval (Real.cos θ) := by
      conv_lhs => rw [show Q (θ : AddCircle (2 * Real.pi)) = ((1 / 2 : ℝ) : ℂ) *
        (Q (θ : AddCircle (2 * Real.pi)) + Q (-(θ : AddCircle (2 * Real.pi)))) by
        rw [heven]; push_cast; ring, ← AddCircle.coe_neg, hsum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
        Polynomial.Chebyshev.T_real_cos]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← AddCircle.trigPolyBasis_repr_apply (T := 2 * Real.pi) N ⟨Q, hQ⟩ k,
        fourier_coe_apply, fourier_coe_apply]
      set z : ℂ := ((k.1 : ℝ) * θ : ℂ)
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ) =
            z * Complex.I by
          dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
        show 2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * ((-θ : ℝ) : ℂ) / (2 * Real.pi : ℝ) =
            -(z * Complex.I) by
          dsimp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
        show c k * Complex.exp (z * Complex.I) + c k * Complex.exp (-(z * Complex.I)) =
            c k * (2 * Complex.cos z) by rw [Complex.cos]; field_simp,
        show Complex.cos z = (Real.cos ((k.1 : ℝ) * θ) : ℂ) by
          rw [Complex.ofReal_cos]; congr 1; dsimp only [z]; push_cast; rfl,
        show (((1 / 2 : ℝ) : ℂ) * (c k * (2 * (Real.cos ((k.1 : ℝ) * θ) : ℂ)))) =
            c k * (Real.cos ((k.1 : ℝ) * θ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [lhs_eq, Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N) fun k ↦
      (fourierCoeff (T := 2 * Real.pi) Q k).re * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos θ)]
    simp [p, Polynomial.eval_finsetSum]

private lemma trigPolySubspace_comp_neg {N : ℕ} {Q : C(AddCircle (2 * Real.pi), ℂ)}
    (hQ : Q ∈ AddCircle.trigPolySubspace (2 * Real.pi) N) :
    Q.comp ⟨Neg.neg, continuous_neg⟩ ∈ AddCircle.trigPolySubspace (2 * Real.pi) N := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let negMap : C(AddCircle (2 * Real.pi), AddCircle (2 * Real.pi)) := ⟨Neg.neg, continuous_neg⟩
  rw [AddCircle.trigPolySubspace_def] at hQ
  induction hQ using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨j, hj, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    have hcomp : (fourier (T := 2 * Real.pi) j).comp negMap = fourier (T := 2 * Real.pi) (-j) := by
      ext u; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
      change fourier (T := 2 * Real.pi) j (-(t : AddCircle (2 * Real.pi))) =
        fourier (T := 2 * Real.pi) (-j) (t : AddCircle (2 * Real.pi))
      rw [← AddCircle.coe_neg, fourier_coe_apply, fourier_coe_apply]; congr 1; push_cast; ring
    rw [show (fourier (T := 2 * Real.pi) j).comp ⟨Neg.neg, continuous_neg⟩ =
      fourier (T := 2 * Real.pi) (-j) from hcomp]
    exact AddCircle.fourier_mem_trigPolySubspace (abs_le.mpr ⟨by omega, by omega⟩)
  | zero =>
    exact (show (0 : C(AddCircle (2 * Real.pi), ℂ)).comp negMap = 0 by ext; rfl) ▸
      Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    exact (show (g₁ + g₂).comp negMap = g₁.comp negMap + g₂.comp negMap by ext; rfl) ▸
      Submodule.add_mem _ ih₁ ih₂
  | smul a g _ ih =>
    exact (show (a • g).comp negMap = a • g.comp negMap by ext; rfl) ▸
      Submodule.smul_mem _ a ih

private lemma bestPolyError_simplex_one_positive_compression {r : ℕ} :
    ∃ C > 0, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (P : C(stdSimplexEuclidean 1, ℝ)) (c : (Fin 2 → ℕ) → ℝ),
        (∀ a ∈ simplexIndex 1 n, 0 ≤ c a) →
        (∀ x : stdSimplexEuclidean 1,
          P x = ∑ a ∈ simplexIndex 1 n,
            c a * eval (fun i ↦ x.1 i) (simplexBernsteinBasis 1 n a)) →
        bestPolyError (stdSimplexEuclidean 1) k P ≤
          C * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set C₀ : ℝ := (4 * (2 + Real.sqrt 2) * Real.pi) ^ r * (Real.exp 1 * (16 * ((r : ℝ) + 1)) ^ r)
  refine ⟨C₀, by positivity, fun n k hn hk P c hc hP ↦ ?_⟩
  set Bpoly := bernsteinPolyOfCoeffs 1 n c
  set Φ := sqLiftPoly Bpoly
  have hM : ∀ p ∈ simplexDomain 1, |eval p Bpoly| ≤ ‖P‖ := fun p hp ↦ by
    let x : stdSimplexEuclidean 1 :=
      ⟨WithLp.toLp 2 p, mem_stdSimplexEuclidean_iff.mpr (mem_simplexDomain_iff.mp hp)⟩
    rw [show eval p Bpoly = P x by rw [hP x, eval_bernsteinPolyOfCoeffs], ← Real.norm_eq_abs]
    exact P.norm_coe_le_norm x
  set F : ℝ → ℂ := fun θ ↦ (eval ![Real.cos θ, Real.sin θ] Φ : ℂ)
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    simp [F, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hFcd : ContDiff ℝ r F := contDiff_eval_cos_sin Φ r
  set f := AddCircle.liftPeriodic (T := 2 * Real.pi) F hper hFcd.continuous
  have hJ := AddCircle.bestTrigError_liftPeriodic_le_norm_iteratedDeriv (T := 2 * Real.pi)
    r (2 * k) hper hFcd
  obtain ⟨Q, hQ_mem, hQ_err⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq
    (T := 2 * Real.pi) (2 * k) f
  let negMap : C(AddCircle (2 * Real.pi), AddCircle (2 * Real.pi)) := ⟨Neg.neg, continuous_neg⟩
  let Qeven : C(AddCircle (2 * Real.pi), ℂ) := ((1 / 2 : ℝ) : ℂ) • (Q + Q.comp negMap)
  have hQeven_mem : Qeven ∈ AddCircle.trigPolySubspace (2 * Real.pi) (2 * k) :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ hQ_mem (trigPolySubspace_comp_neg hQ_mem))
  have hQeven_even (u : AddCircle (2 * Real.pi)) : Qeven (-u) = Qeven u := by
    simp only [Qeven, negMap, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, neg_neg, add_comm]
  have hf_even (u : AddCircle (2 * Real.pi)) : f (-u) = f u := by
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change f (-(θ : AddCircle (2 * Real.pi))) = f (θ : AddCircle (2 * Real.pi))
    rw [← AddCircle.coe_neg]
    simp only [f, AddCircle.liftPeriodic_coe, F, Φ, eval_sqLiftPoly, Real.cos_neg, Real.sin_neg]
    have hvec : (fun i : Fin 2 ↦ (![Real.cos θ, -Real.sin θ] i) ^ 2) =
        fun i : Fin 2 ↦ (![Real.cos θ, Real.sin θ] i) ^ 2 := by ext i; fin_cases i <;> simp
    rw [hvec]
  have hQeven_err : ‖f - Qeven‖ ≤ AddCircle.bestTrigError (2 * k) f := by
    rw [← hQ_err, ContinuousMap.norm_le _ (norm_nonneg _)]; intro u
    rw [show (f - Qeven) u = ((1 / 2 : ℝ) : ℂ) * ((f - Q) u + (f - Q) (-u)) by
      simp only [ContinuousMap.sub_apply, Qeven, negMap, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf_even u,
        smul_eq_mul]; push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(f - Q) u + (f - Q) (-u)‖
        ≤ (1 / 2 : ℝ) * (‖(f - Q) u‖ + ‖(f - Q) (-u)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (‖f - Q‖ + ‖f - Q‖) :=
          mul_le_mul_of_nonneg_left (add_le_add ((f - Q).norm_coe_le_norm _)
            ((f - Q).norm_coe_le_norm _)) (by norm_num)
      _ = ‖f - Q‖ := by ring
  obtain ⟨q, hq_deg, hq_eval⟩ := trigPoly_even_re_mem_polySubmoduleIcc hQeven_mem hQeven_even
  let P_mv : MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) q
  have hP_mv_deg : P_mv.totalDegree ≤ 2 * k := by
    rw [show P_mv = ∑ j ∈ Finset.range (2 * k + 1), C (q.coeff j) * (X (0 : Fin 2)) ^ j by
      simp only [P_mv, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hq_deg), algebraMap_eq]]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦
      (totalDegree_mul _ _).trans ?_)
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)])
  have hbest : bestPolyError (stdSimplexEuclidean 1) k P ≤ ‖f - Qeven‖ := by
    have hlift := bestPolyError_sphere_comp_sqMap 1 (2 * k) P
    rw [Nat.mul_div_right k two_pos] at hlift; rw [← hlift]
    refine (bestPolyError_le_of_mem (P.comp (sqMap 1))
      (mem_polyRestrictionSubmodule_iff.mpr ⟨P_mv, hP_mv_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro u
    have hu_sq : (u.1 0) ^ 2 + (u.1 1) ^ 2 = 1 := by
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simpa [h1, Fin.sum_univ_two] using (EuclideanSpace.real_norm_sq_eq u.1).symm
    have hu0_abs : |u.1 0| ≤ 1 := by nlinarith [sq_abs (u.1 0), sq_nonneg (u.1 1)]
    set θ : ℝ := Real.arccos (u.1 0)
    have hcos : Real.cos θ = u.1 0 := Real.cos_arccos (abs_le.mp hu0_abs).1 (abs_le.mp hu0_abs).2
    have hsin_sq : (Real.sin θ) ^ 2 = (u.1 1) ^ 2 := by
      have htrig := Real.sin_sq_add_cos_sq θ; rw [hcos] at htrig; linarith
    have hPu : (P.comp (sqMap 1)) u = (f (θ : AddCircle (2 * Real.pi))).re := by
      simp only [ContinuousMap.comp_apply, f, AddCircle.liftPeriodic_coe, F, Complex.ofReal_re, Φ,
        eval_sqLiftPoly]
      rw [hP (sqMap 1 u), ← eval_bernsteinPolyOfCoeffs]
      have hvec : (fun i : Fin 2 ↦ (sqMap 1 u).1 i) =
          fun i : Fin 2 ↦ (![Real.cos θ, Real.sin θ] i) ^ 2 := by
        ext i; fin_cases i <;> simp [sqMap_apply, hcos, hsin_sq]
      rw [hvec]
    have hPmv_u : evalOnSet (𝕊 2) P_mv u = (Qeven (θ : AddCircle (2 * Real.pi))).re := by
      rw [evalOnSet_apply, ← aeval_eq_eval]; dsimp only [P_mv]; rw [← Polynomial.aeval_algHom_apply]
      simpa [Polynomial.aeval_def, hcos] using hq_eval θ
    rw [ContinuousMap.sub_apply, hPu, hPmv_u, ← Complex.sub_re,
      ← ContinuousMap.sub_apply f Qeven, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((f - Qeven).norm_coe_le_norm _)
  have hiter_norm : ‖AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv r F)
      (hper.iteratedDeriv r) (hFcd.continuous_iteratedDeriv r le_rfl)‖ ≤
      Real.exp 1 * (16 * ((r : ℝ) + 1)) ^ r * (Real.sqrt (n : ℝ)) ^ r * ‖P‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro u
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖AddCircle.liftPeriodic (T := 2 * Real.pi) (iteratedDeriv r F) _ _
      (θ : AddCircle (2 * Real.pi))‖ ≤ _
    rw [AddCircle.liftPeriodic_coe, iteratedDeriv_eval_cos_sin r Φ θ, Complex.norm_real,
      Real.norm_eq_abs]
    exact abs_eval_iterAngularDeriv_sqLiftPoly_le hn hc hM _
      (by rw [Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq])
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hstep_frac : 2 * (2 + Real.sqrt 2) * (2 * Real.pi) / (((2 * k : ℕ) : ℝ) + 1) ≤
      (4 * (2 + Real.sqrt 2) * Real.pi) / (k : ℝ) := by
    rw [show 2 * (2 + Real.sqrt 2) * (2 * Real.pi) = 4 * (2 + Real.sqrt 2) * Real.pi by ring]
    exact div_le_div_of_nonneg_left (by positivity) hk_pos (by push_cast; linarith)
  calc bestPolyError (stdSimplexEuclidean 1) k P
      ≤ AddCircle.bestTrigError (2 * k) f := hbest.trans hQeven_err
    _ ≤ ((4 * (2 + Real.sqrt 2) * Real.pi) / (k : ℝ)) ^ r *
          (Real.exp 1 * (16 * ((r : ℝ) + 1)) ^ r * (Real.sqrt (n : ℝ)) ^ r * ‖P‖) :=
        hJ.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hstep_frac r) hiter_norm
          (norm_nonneg _) (by positivity))
    _ = C₀ * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
        dsimp only [C₀]; rw [div_pow, div_pow]; ring

end DimOne

/-! ### Section 5: Higher dimensions `m ≥ 2` via Casimir operator and `SphericalJackson` -/

section DimGeTwo

/-- Half-Casimir operator `C Q = (1 / 2) ∑_{i, j} L_{ij}^2 Q` on `MvPolynomial (Fin d) ℝ`. -/
private def casimirOp {d : ℕ} (Q : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  C (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, angularDeriv i j (angularDeriv i j Q)

private lemma casimirOp_add {d : ℕ} (P Q : MvPolynomial (Fin d) ℝ) :
    casimirOp (P + Q) = casimirOp P + casimirOp Q := by
  simp only [casimirOp, map_add, Finset.sum_add_distrib, mul_add]

private lemma casimirOp_smul {d : ℕ} (c : ℝ) (Q : MvPolynomial (Fin d) ℝ) :
    casimirOp (c • Q) = c • casimirOp Q := by
  rw [casimirOp, casimirOp]
  simp only [Derivation.map_smul, ← Finset.smul_sum, mul_smul_comm]

private lemma isHomogeneous_casimirOp {d k : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : Q.IsHomogeneous k) : (casimirOp Q).IsHomogeneous k := by
  rw [casimirOp]
  have hsum : (∑ i : Fin d, ∑ j : Fin d, angularDeriv i j (angularDeriv i j Q)).IsHomogeneous k :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦
      (hQ.angularDeriv i j).angularDeriv i j
  simpa [zero_add] using (isHomogeneous_C (Fin d) (1 / 2 : ℝ)).mul hsum

private lemma angularDeriv_normSq {d : ℕ} (i j : Fin d) :
    angularDeriv i j (normSq (Fin d) ℝ) = 0 := by
  rw [angularDeriv_apply, normSq_def]
  have hpd (k : Fin d) : pderiv k (∑ l : Fin d, (X l : MvPolynomial (Fin d) ℝ) ^ 2) = 2 * X k := by
    rw [map_sum, Finset.sum_eq_single k (fun l _ hlk ↦ by
      rw [pderiv_pow, pderiv_X, Pi.single_eq_of_ne hlk]; simp)
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp [pderiv_X]
  rw [hpd j, hpd i]; ring

private lemma casimirOp_normSq_mul {d : ℕ} (k : ℕ) (h : MvPolynomial (Fin d) ℝ) :
    casimirOp (normSq (Fin d) ℝ ^ k * h) = normSq (Fin d) ℝ ^ k * casimirOp h := by
  have hL (i j : Fin d) (p : MvPolynomial (Fin d) ℝ) :
      angularDeriv i j (normSq (Fin d) ℝ ^ k * p) =
        normSq (Fin d) ℝ ^ k * angularDeriv i j p := by
    have hpow : angularDeriv i j (normSq (Fin d) ℝ ^ k) = 0 := by
      rw [Derivation.leibniz_pow, angularDeriv_normSq]; simp
    rw [Derivation.leibniz, hpow, smul_zero, add_zero, smul_eq_mul]
  rw [casimirOp, casimirOp]; simp_rw [hL, ← Finset.mul_sum]; ring

private lemma casimirOp_of_mem_harmonicSubmodule {d j : ℕ} {h : MvPolynomial (Fin d) ℝ}
    (hh : h ∈ harmonicSubmodule (Fin d) ℝ j) :
    casimirOp h = (-((j : ℝ) * ((j : ℝ) + (d : ℝ) - 2))) • h := by
  rw [casimirOp, sum_sq_angularDeriv_eq_of_mem_harmonicSubmodule hh, Fintype.card_fin,
    smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← map_mul]
  congr 1; congr 1; push_cast; ring

private lemma hasWeakSphereLaplaceBeltrami_casimirOp {d k : ℕ} (hd : 3 ≤ d)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.IsHomogeneous k) :
    HasWeakSphereLaplaceBeltrami d ∞ hd 1
      (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval Q))
      (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval (casimirOp Q))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hmem : Q ∈ homogeneousSubmodule (Fin d) ℝ k := hQ
  rw [homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow] at hmem
  let S : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    { carrier := {P | HasWeakSphereLaplaceBeltrami d ∞ hd 1
          (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval P))
          (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval (casimirOp P)))}
      zero_mem' := by
        change HasWeakSphereLaplaceBeltrami d ∞ hd 1 _ _
        simp only [casimirOp, map_zero, Finset.sum_const_zero, mul_zero]
        exact HasWeakSphereLaplaceBeltrami.zero hd 1
      add_mem' := fun {P₁ P₂} h₁ h₂ ↦ by
        change HasWeakSphereLaplaceBeltrami d ∞ hd 1 _ _
        rw [casimirOp_add, map_add, map_add, map_add, map_add]; exact h₁.add h₂
      smul_mem' := fun c {P} hP ↦ by
        change HasWeakSphereLaplaceBeltrami d ∞ hd 1 _ _
        rw [casimirOp_smul, map_smul, map_smul, map_smul, map_smul]; exact hP.smul c }
  refine (iSup_le fun j ↦ iSup_le fun _ ↦ ?_ : _ ≤ S) hmem
  rintro _ ⟨h, hh, rfl⟩
  change HasWeakSphereLaplaceBeltrami d ∞ hd 1
    (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval (normSq (Fin d) ℝ ^ j * h)))
    (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval (casimirOp (normSq (Fin d) ℝ ^ j * h))))
  rw [casimirOp_normSq_mul, casimirOp_of_mem_harmonicSubmodule hh, map_mul, map_pow,
    sphereEval_normSq, one_pow, one_mul, map_mul, map_pow, sphereEval_normSq, one_pow, one_mul,
    map_smul, map_smul]
  simpa [pow_one] using HasWeakSphereLaplaceBeltrami.of_mem_sphericalHarmonicLpSubmoduleP hd 1
    (mem_sphericalHarmonicLpSubmoduleP_iff.mpr
      ⟨sphereEval h, sphereEval_mem_sphericalHarmonicSubmodule hh, rfl⟩)

private lemma hasWeakSphereLaplaceBeltrami_casimirOp_iterate {d k : ℕ} (hd : 3 ≤ d) (r : ℕ) :
    ∀ {Q : MvPolynomial (Fin d) ℝ}, Q.IsHomogeneous k →
      HasWeakSphereLaplaceBeltrami d ∞ hd r
        (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval Q))
        (ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval (casimirOp^[r] Q))) := by
  induction r with
  | zero => intro Q _; exact HasWeakSphereLaplaceBeltrami.of_zero hd _
  | succ s ih =>
    intro Q hQ; rw [Function.iterate_succ_apply]
    simpa [add_comm] using (hasWeakSphereLaplaceBeltrami_casimirOp hd hQ).comp
      (ih (isHomogeneous_casimirOp hQ))

private lemma iterAngularDeriv_succ {d k : ℕ} (idx : Fin (k + 1) → Fin d × Fin d)
    (Q : MvPolynomial (Fin d) ℝ) :
    iterAngularDeriv idx Q =
      angularDeriv (idx 0).1 (idx 0).2 (iterAngularDeriv (fun t ↦ idx t.succ) Q) := rfl

private lemma iterAngularDeriv_snoc {d : ℕ} (k : ℕ) :
    ∀ (f : Fin k → Fin d × Fin d) (p : Fin d × Fin d) (P : MvPolynomial (Fin d) ℝ),
      iterAngularDeriv (Fin.snoc f p) P = iterAngularDeriv f (angularDeriv p.1 p.2 P) := by
  induction k with
  | zero => intro f p P; simp [iterAngularDeriv, Fin.snoc]
  | succ l ih =>
    intro f p P
    have h0 : Fin.snoc (α := fun _ ↦ Fin d × Fin d) f p 0 = f 0 :=
      Fin.snoc_apply_zero (α := fun _ ↦ Fin d × Fin d) p f
    have hs : (fun t : Fin (l + 1) ↦ Fin.snoc (α := fun _ ↦ Fin d × Fin d) f p t.succ) =
        Fin.snoc (α := fun _ ↦ Fin d × Fin d) (fun t : Fin l ↦ f t.succ) p := by
      ext t : 1
      refine Fin.lastCases (motive := fun t : Fin (l + 1) ↦
          Fin.snoc (α := fun _ ↦ Fin d × Fin d) f p t.succ =
            Fin.snoc (α := fun _ ↦ Fin d × Fin d) (fun s : Fin l ↦ f s.succ) p t)
        ?_ (fun a ↦ ?_) t
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.snoc_castSucc (α := fun _ ↦ Fin d × Fin d), ← Fin.castSucc_succ]
        exact Fin.snoc_castSucc (α := fun _ ↦ Fin d × Fin d) p f a.succ
    rw [iterAngularDeriv_succ, h0, hs, ih, ← iterAngularDeriv_succ]

private lemma abs_eval_casimirOp_iterate_le {d : ℕ} (r : ℕ) (B : ℝ) :
    ∀ (Q : MvPolynomial (Fin d) ℝ) (u : Fin d → ℝ),
      (∀ idx : Fin (2 * r) → Fin d × Fin d, |eval u (iterAngularDeriv idx Q)| ≤ B) →
      |eval u (casimirOp^[r] Q)| ≤ ((d : ℝ) ^ 2 / 2) ^ r * B := by
  let casLin : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
    { toFun := casimirOp, map_add' := casimirOp_add, map_smul' := casimirOp_smul }
  have hiter_lin (t : ℕ) : ∃ L : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ,
      ∀ P, casimirOp^[t] P = L P := by
    induction t with
    | zero => exact ⟨LinearMap.id, fun _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨L, hL⟩ := ih
      exact ⟨casLin.comp L, fun P ↦ by rw [Function.iterate_succ_apply', hL P]; rfl⟩
  induction r with
  | zero => intro Q u hQ; simpa [iterAngularDeriv] using hQ Fin.elim0
  | succ s ih =>
    intro Q u hQ
    obtain ⟨Ls, hLs⟩ := hiter_lin s
    have hcas_lin : casimirOp^[s + 1] Q = C (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        casimirOp^[s] (angularDeriv i j (angularDeriv i j Q)) := by
      rw [Function.iterate_succ_apply, hLs, casimirOp, ← smul_eq_C_mul, map_smul,
        smul_eq_C_mul, map_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hLs _).symm
    rw [hcas_lin, map_mul, eval_C, map_sum, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hrow (i : Fin d) :
        |eval u (∑ j : Fin d, casimirOp^[s] (angularDeriv i j (angularDeriv i j Q)))| ≤
          (d : ℝ) * (((d : ℝ) ^ 2 / 2) ^ s * B) := by
      rw [map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      refine ih (angularDeriv i j (angularDeriv i j Q)) u fun idx ↦ ?_
      rw [← iterAngularDeriv_snoc _ idx (i, j), ← iterAngularDeriv_snoc _ _ (i, j)]
      exact hQ _
    have hsum : |∑ i : Fin d, eval u
          (∑ j : Fin d, casimirOp^[s] (angularDeriv i j (angularDeriv i j Q)))| ≤
        (d : ℝ) * ((d : ℝ) * (((d : ℝ) ^ 2 / 2) ^ s * B)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq
      (by rw [show ((d : ℝ) ^ 2 / 2) ^ (s + 1) = ((d : ℝ) ^ 2 / 2) * ((d : ℝ) ^ 2 / 2) ^ s from
        pow_succ' _ s]; ring)

private lemma norm_toLp_top_sphere_eq {d : ℕ} (g : C(𝕊 d, ℝ)) :
    ‖ContinuousMap.toLp ∞ (σₛ d) ℝ g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · simpa using Lp.norm_le_of_ae_bound (f := ContinuousMap.toLp ∞ (σₛ d) ℝ g) (C := ‖g‖)
      (norm_nonneg g) ((ContinuousMap.coeFn_toLp (p := ∞) (σₛ d) (𝕜 := ℝ) g).mono fun x hx ↦ by
        rw [hx]; exact g.norm_coe_le_norm x)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]; intro x
    set fLp : Lp ℝ ∞ (σₛ d) := ContinuousMap.toLp ∞ (σₛ d) ℝ g
    have hae : ∀ᵐ y ∂(σₛ d), ‖g y‖ ≤ ‖fLp‖ := by
      have htop : eLpNormEssSup (fLp : 𝕊 d → ℝ) (σₛ d) ≠ ∞ := by
        simpa only [eLpNorm_exponent_top (Lp.aestronglyMeasurable fLp)] using Lp.eLpNorm_ne_top fLp
      filter_upwards [ae_le_eLpNormEssSup (f := (fLp : 𝕊 d → ℝ)) (μ := σₛ d),
        ContinuousMap.coeFn_toLp (p := ∞) (σₛ d) (𝕜 := ℝ) g] with y hy1 hy2
      rw [← hy2, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable fLp), ← toReal_eNorm]
      exact (ENNReal.toReal_le_toReal eNorm_ne_top htop).2 hy1
    have : (σₛ d).IsOpenPosMeasure := instIsOpenPosMeasureToSphereVolume
    have huniv : {y : 𝕊 d | ‖g y‖ ≤ ‖fLp‖} = Set.univ :=
      (isClosed_le g.continuous.norm continuous_const).ae_eq_univ_iff_eq.mp
        (MeasureTheory.ae_eq_univ.mpr hae)
    have hxmem : x ∈ {y : 𝕊 d | ‖g y‖ ≤ ‖fLp‖} := by rw [huniv]; trivial
    exact hxmem

private lemma exists_poly_of_mem_spherePolyLpSubmodule {d D : ℕ} (hd : 3 ≤ d)
    {f : Lp ℝ ∞ (σₛ d)} (hf : f ∈ spherePolyLpSubmodule d ∞ D) :
    ∃ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ D ∧
      ContinuousMap.toLp ∞ (σₛ d) ℝ (evalOnSet (𝕊 d) Q) = f := by
  have hdecomp : f = ∑ j ∈ Finset.range (D + 1), zonalProjectionLp d ∞ hd j f :=
    sub_eq_zero.mp <| eq_zero_of_forall_zonalProjectionLp_eq_zero hd fun k ↦ by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun j _ ↦ show zonalProjectionLp d ∞ hd k
            (zonalProjectionLp d ∞ hd j f) = if j = k then zonalProjectionLp d ∞ hd k f else 0
          by rw [zonalProjectionLp_zonalProjectionLp]; simp only [eq_comm],
        Finset.sum_ite_eq']
      by_cases hkD : k ≤ D
      · simp [Finset.mem_range, show k < D + 1 by omega]
      · simp [Finset.mem_range, show ¬(k < D + 1) by omega,
          (mem_spherePolyLpSubmodule_iff hd).mp hf k (by omega)]
  have hex (j : ℕ) : ∃ P : MvPolynomial (Fin d) ℝ, P ∈ harmonicSubmodule (Fin d) ℝ j ∧
      ContinuousMap.toLp ∞ (σₛ d) ℝ (sphereEval P) = zonalProjectionLp d ∞ hd j f := by
    obtain ⟨Y, hY, hYeq⟩ := zonalProjectionLp_mem_map_sphericalHarmonicSubmodule hd j f
    obtain ⟨P, hP, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
    exact ⟨P, hP, hYeq⟩
  choose P hPmem hPeq using hex
  refine ⟨∑ j ∈ Finset.range (D + 1), P j, totalDegree_finsetSum_le fun j hj ↦
    (mem_harmonicSubmodule_iff.mp (hPmem j)).1.totalDegree_le.trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), ?_⟩
  rw [evalOnSet_sphere_eq_sphereEval, hdecomp, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hPeq j

private lemma bestPolyError_simplex_ge_two_positive_compression {m r : ℕ} (hm : 2 ≤ m)
    (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (P : C(stdSimplexEuclidean m, ℝ)) (c : (Fin (m + 1) → ℕ) → ℝ),
        (∀ a ∈ simplexIndex m n, 0 ≤ c a) →
        (∀ x : stdSimplexEuclidean m,
          P x = ∑ a ∈ simplexIndex m n,
            c a * eval (fun i ↦ x.1 i) (simplexBernsteinBasis m n a)) →
        bestPolyError (stdSimplexEuclidean m) k P ≤
          C * ‖P‖ * min 1 ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
  have hd : 3 ≤ m + 1 := by omega
  obtain ⟨Λ, hΛ_pos, C_J, hCJ_pos, hJ⟩ := norm_sub_sphereDeLaValleePoussinLp_le hd hr
  set C_cas : ℝ := (((m + 1 : ℕ) : ℝ) ^ 2 / 2) ^ r *
    (Real.exp 1 * (16 * (((2 * r : ℕ) : ℝ) + 1)) ^ (2 * r))
  set C_big : ℝ := C_J * (2 : ℝ) ^ r * Λ ^ (2 * r) * C_cas
  set C_small : ℝ := (max 1 (Λ / Real.pi)) ^ r
  set C_tot : ℝ := max 1 (max C_big C_small)
  refine ⟨C_tot, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n k hn hk P c hc hP ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hP_nonneg : 0 ≤ ‖P‖ := norm_nonneg P
  have hratio_nonneg : 0 ≤ (Real.sqrt (n : ℝ) / (k : ℝ)) ^ r := by positivity
  by_cases hrat : 1 ≤ (Real.sqrt (n : ℝ) / (k : ℝ)) ^ r
  · rw [min_eq_left hrat, mul_one]
    exact (bestPolyError_le_norm (stdSimplexEuclidean m) k P).trans
      (le_mul_of_one_le_left hP_nonneg (le_max_left _ _))
  push Not at hrat; rw [min_eq_right hrat.le]
  by_cases hk_small : (k : ℝ) < Λ / Real.pi
  · have hsqn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt zero_le_one hn_pos.le]; norm_num; exact_mod_cast hn
    have hfrac : 1 ≤ max 1 (Λ / Real.pi) * (Real.sqrt (n : ℝ) / (k : ℝ)) := by
      rw [mul_div_assoc', one_le_div hk_pos]
      exact hk_small.le.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) hsqn1))
    have hpow : 1 ≤ C_small * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
      have h1 := pow_le_pow_left₀ zero_le_one hfrac r; rwa [one_pow, mul_pow] at h1
    calc bestPolyError (stdSimplexEuclidean m) k P
        ≤ ‖P‖ * (C_small * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r)) :=
          (bestPolyError_le_norm (stdSimplexEuclidean m) k P).trans
            (le_mul_of_one_le_right hP_nonneg hpow)
      _ = C_small * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by ring
      _ ≤ C_tot * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hP_nonneg)
            hratio_nonneg
  push Not at hk_small
  set t : ℝ := Λ / (k : ℝ)
  have ht_pos : 0 < t := div_pos hΛ_pos hk_pos
  have ht_le_pi : t ≤ Real.pi := by
    rw [div_le_iff₀ hk_pos]; linarith [(div_le_iff₀ Real.pi_pos).mp hk_small]
  have hΛ_div_t : Λ / t ≤ (k : ℝ) := by dsimp only [t]; rw [div_div_cancel₀ hΛ_pos.ne']
  set Bpoly := bernsteinPolyOfCoeffs m n c
  set Φ := sqLiftPoly Bpoly
  have hM : ∀ p ∈ simplexDomain m, |eval p Bpoly| ≤ ‖P‖ := fun p hp ↦ by
    let x : stdSimplexEuclidean m :=
      ⟨WithLp.toLp 2 p, mem_stdSimplexEuclidean_iff.mpr (mem_simplexDomain_iff.mp hp)⟩
    rw [show eval p Bpoly = P x by rw [hP x, eval_bernsteinPolyOfCoeffs], ← Real.norm_eq_abs]
    exact P.norm_coe_le_norm x
  have hΦ_eq : sphereEval Φ = P.comp (sqMap m) := by
    ext u; rw [sphereEval_apply, ContinuousMap.comp_apply, eval_sqLiftPoly, hP (sqMap m u),
      eval_bernsteinPolyOfCoeffs]; simp [sqMap_apply]
  set f : Lp ℝ ∞ (σₛ (m + 1)) := ContinuousMap.toLp ∞ (σₛ (m + 1)) ℝ (sphereEval Φ)
  set h : Lp ℝ ∞ (σₛ (m + 1)) :=
    ContinuousMap.toLp ∞ (σₛ (m + 1)) ℝ (sphereEval (casimirOp^[r] Φ))
  have hweak : HasWeakSphereLaplaceBeltrami (m + 1) ∞ hd r f h :=
    hasWeakSphereLaplaceBeltrami_casimirOp_iterate hd r
      (isHomogeneous_sqLiftPoly_bernsteinPolyOfCoeffs m n c)
  have hh_norm : ‖h‖ ≤ C_cas * (n : ℝ) ^ r * ‖P‖ := by
    rw [norm_toLp_top_sphere_eq, ContinuousMap.norm_le _ (by positivity)]; intro u
    rw [sphereEval_apply, Real.norm_eq_abs]
    have hu_sq : ∑ l : Fin (m + 1), (u.1 l) ^ 2 = 1 := by
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simpa [h1] using (EuclideanSpace.real_norm_sq_eq u.1).symm
    refine (abs_eval_casimirOp_iterate_le r
      (Real.exp 1 * (16 * (((2 * r : ℕ) : ℝ) + 1)) ^ (2 * r) * (Real.sqrt (n : ℝ)) ^ (2 * r) * ‖P‖)
      Φ (fun l ↦ u.1 l) fun idx ↦ abs_eval_iterAngularDeriv_sqLiftPoly_le hn hc hM idx hu_sq
      ).trans_eq ?_
    rw [show (Real.sqrt (n : ℝ)) ^ (2 * r) = (n : ℝ) ^ r by rw [pow_mul, Real.sq_sqrt hn_pos.le]]
    dsimp only [C_cas]; ring
  set Vk : Lp ℝ ∞ (σₛ (m + 1)) := sphereDeLaValleePoussinLp (m + 1) ∞ hd k hk f
  obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_of_mem_spherePolyLpSubmodule hd
    (sphereDeLaValleePoussinLp_mem_spherePolyLpSubmodule hd k hk f)
  have herr_Lp : ‖f - Vk‖ ≤ C_big * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ (2 * r)) := by
    have h1 := hJ ∞ k hk ⟨ht_pos, ht_le_pi⟩ hΛ_div_t f
    have h2 := sphericalModulusOfSmoothness_le_mul_spherePeetreKFunctional hd r f ht_pos.le ht_le_pi
    have h3 := spherePeetreKFunctional_le_of_hasWeak hd r f ht_pos.le hweak
    rw [sub_self, norm_zero, zero_add] at h3
    calc ‖f - Vk‖
        ≤ C_J * ((2 : ℝ) ^ r * (t ^ (2 * r) * (C_cas * (n : ℝ) ^ r * ‖P‖))) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_left hh_norm (pow_nonneg ht_pos.le _)))
            (by positivity))) hCJ_pos.le)
      _ = C_big * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ (2 * r)) := by
          dsimp only [C_big, t]
          rw [div_pow, div_pow, show (Real.sqrt (n : ℝ)) ^ (2 * r) = (n : ℝ) ^ r by
            rw [pow_mul, Real.sq_sqrt hn_pos.le]]; ring
  have hpow2r : (Real.sqrt (n : ℝ) / (k : ℝ)) ^ (2 * r) ≤ (Real.sqrt (n : ℝ) / (k : ℝ)) ^ r := by
    rw [two_mul, pow_add]; exact mul_le_of_le_one_left hratio_nonneg hrat.le
  have hlift := bestPolyError_sphere_comp_sqMap m (2 * k) P
  rw [Nat.mul_div_right k two_pos] at hlift
  calc bestPolyError (stdSimplexEuclidean m) k P
      = bestPolyError (𝕊 (m + 1)) (2 * k) (P.comp (sqMap m)) := hlift.symm
    _ ≤ ‖P.comp (sqMap m) - evalOnSet (𝕊 (m + 1)) Q‖ :=
        bestPolyError_le_of_mem _ (mem_polyRestrictionSubmodule_iff.mpr ⟨Q, hQ_deg, rfl⟩)
    _ = ‖f - Vk‖ := by rw [← norm_toLp_top_sphere_eq, map_sub, hQ_eq, ← hΦ_eq]
    _ ≤ C_big * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) :=
        herr_Lp.trans (mul_le_mul_of_nonneg_left hpow2r (by positivity))
    _ ≤ C_tot * ‖P‖ * ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hP_nonneg)
          hratio_nonneg

end DimGeTwo

/-! ### Section 6: Positive Bernstein Compression and Nontrivial Witnesses -/

section MainTheorems

/-- **Positive Bernstein compression** on the standard Euclidean $m$-simplex ($m \ge 1$, $r \ge 1$):
there exists $C_{m,r} > 0$, depending only on $m$ and $r$, such that for all integers $n, k \ge 1$
and every $P \in C(\Delta^m, \mathbb{R})$ agreeing on $\Delta^m$ with a function $f$ admitting a
degree-$n$ Bernstein representation with nonnegative coefficients,
$$E_k^{\Delta^m}(P) \le C_{m,r} \|P\|_\infty
  \min\!\left\{1, \left(\frac{\sqrt{n}}{k}\right)^r\right\}.$$ -/
theorem bestPolyError_simplex_positive_compression {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (P : C(stdSimplexEuclidean m, ℝ)) (f : (Fin (m + 1) → ℝ) → ℝ),
        HasBernsteinCoeffsIn m n (Set.Ici 0) f →
        (∀ x : stdSimplexEuclidean m, P x = f (fun i ↦ x.1 i)) →
        bestPolyError (stdSimplexEuclidean m) k P ≤
          C * ‖P‖ * min 1 ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · obtain ⟨C₁, hC₁_pos, h1⟩ := bestPolyError_simplex_one_positive_compression (r := r)
    refine ⟨max 1 C₁, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n k hn hk P f hf hPf ↦ ?_⟩
    obtain ⟨c, hc, hrep⟩ := hf
    have hP_eval : ∀ x : stdSimplexEuclidean 1,
        P x = ∑ a ∈ simplexIndex 1 n, c a * eval (fun i ↦ x.1 i) (simplexBernsteinBasis 1 n a) :=
      fun x ↦ (hPf x).trans (hrep (fun i ↦ x.1 i)
        (mem_simplexDomain_iff.mpr (mem_stdSimplexEuclidean_iff.mp x.2)))
    by_cases hrat : 1 ≤ (Real.sqrt (n : ℝ) / (k : ℝ)) ^ r
    · rw [min_eq_left hrat, mul_one]
      exact (bestPolyError_le_norm (stdSimplexEuclidean 1) k P).trans
        (le_mul_of_one_le_left (norm_nonneg P) (le_max_left _ _))
    · push Not at hrat
      rw [min_eq_right hrat.le]
      exact (h1 n k hn hk P c hc hP_eval).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg P)) (by positivity))
  · obtain ⟨C, hC_pos, hge2⟩ := bestPolyError_simplex_ge_two_positive_compression hm2 hr
    refine ⟨C, hC_pos, fun n k hn hk P f hf hPf ↦ ?_⟩
    obtain ⟨c, hc, hrep⟩ := hf
    exact hge2 n k hn hk P c hc fun x ↦ (hPf x).trans
      (hrep (fun i ↦ x.1 i) (mem_simplexDomain_iff.mpr (mem_stdSimplexEuclidean_iff.mp x.2)))

/-- Explicit-coefficient form of **Positive Bernstein compression** on `stdSimplexEuclidean m`:
for any $m \ge 1$ and $r \ge 1$, there exists $C_{m,r} > 0$ such that for all $n, k \ge 1$ and all
nonnegative coefficient arrays $c : (\mathrm{Fin}(m+1) \to \mathbb{N}) \to \mathbb{R}$, the
associated degree-$n$ Bernstein polynomial $P_c$ satisfies
$$E_k^{\Delta^m}(P_c) \le C_{m,r} \|P_c\|_\infty
  \min\!\left\{1, \left(\frac{\sqrt{n}}{k}\right)^r\right\}.$$ -/
theorem bestPolyError_simplex_positive_compression_of_coeffs {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ K > 0, ∀ (n k : ℕ), 1 ≤ n → 1 ≤ k →
      ∀ (c : (Fin (m + 1) → ℕ) → ℝ), (∀ a ∈ simplexIndex m n, 0 ≤ c a) →
        let P : C(stdSimplexEuclidean m, ℝ) :=
          evalOnSet (stdSimplexEuclidean m)
            (∑ a ∈ simplexIndex m n, MvPolynomial.C (c a) * simplexBernsteinBasis m n a)
        bestPolyError (stdSimplexEuclidean m) k P ≤
          K * ‖P‖ * min 1 ((Real.sqrt (n : ℝ) / (k : ℝ)) ^ r) := by
  obtain ⟨K, hK_pos, hmain⟩ := bestPolyError_simplex_positive_compression hm hr
  refine ⟨K, hK_pos, fun n k hn hk c hc ↦ ?_⟩
  dsimp only
  refine hmain n k hn hk _
    (fun p ↦ ∑ a ∈ simplexIndex m n, c a * eval p (simplexBernsteinBasis m n a))
    ⟨c, hc, fun _ _ ↦ rfl⟩ fun x ↦ by simp [evalOnSet_apply]

/-- Nontrivial active witness for `bestPolyError_simplex_positive_compression` on $\Delta^2$: the
degree-$2$ nonnegative Bernstein polynomial $P(p) = 2 p_0 p_1$ satisfies the hypotheses with
positive sup norm and obeys the compression bound. -/
theorem bestPolyError_simplex_positive_compression_witness :
    ∃ (P : C(stdSimplexEuclidean 2, ℝ)) (f : (Fin 3 → ℝ) → ℝ), 0 < ‖P‖ ∧
      HasBernsteinCoeffsIn 2 2 (Set.Ici 0) f ∧
      (∀ x : stdSimplexEuclidean 2, P x = f (fun i ↦ x.1 i)) ∧
      ∃ K > 0, ∀ k : ℕ, 1 ≤ k →
        bestPolyError (stdSimplexEuclidean 2) k P ≤
          K * ‖P‖ * min 1 ((Real.sqrt (2 : ℝ) / (k : ℝ)) ^ (1 : ℕ)) := by
  classical
  let a₀ : Fin 3 → ℕ := ![1, 1, 0]
  have ha₀ : a₀ ∈ simplexIndex 2 2 := by rw [mem_simplexIndex_iff, Fin.sum_univ_three]; rfl
  let c : (Fin 3 → ℕ) → ℝ := fun a ↦ if a = a₀ then 1 else 0
  let f : (Fin 3 → ℝ) → ℝ := fun p ↦
    ∑ a ∈ simplexIndex 2 2, c a * eval p (simplexBernsteinBasis 2 2 a)
  let P : C(stdSimplexEuclidean 2, ℝ) :=
    evalOnSet (stdSimplexEuclidean 2)
      (∑ a ∈ simplexIndex 2 2, MvPolynomial.C (c a) * simplexBernsteinBasis 2 2 a)
  have hP_pos : 0 < ‖P‖ := by
    let x : stdSimplexEuclidean 2 :=
      ⟨WithLp.toLp 2 ![1 / 2, 1 / 2, 0], mem_stdSimplexEuclidean_iff.mpr
        ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩⟩
    have hmult : Nat.multinomial Finset.univ a₀ = 2 := by
      have hspec := Nat.multinomial_spec Finset.univ a₀
      have hsum : ∑ i : Fin 3, a₀ i = 2 := mem_simplexIndex_iff.mp ha₀
      have hprod : ∏ i : Fin 3, (a₀ i)! = 1 := by rw [Fin.prod_univ_three]; decide
      rw [hsum, hprod, one_mul] at hspec; simpa using hspec
    have hPx : P x = 1 / 2 := by
      rw [show P x = eval (fun i ↦ x.1 i)
          (∑ a ∈ simplexIndex 2 2, MvPolynomial.C (c a) * simplexBernsteinBasis 2 2 a) from
        evalOnSet_apply _ _ x]
      rw [map_sum, Finset.sum_eq_single a₀ (fun b _ hba ↦ by simp [c, hba])
        (fun h ↦ (h ha₀).elim)]
      simp only [map_mul, eval_C, c, ↓reduceIte, one_mul, eval_simplexBernsteinBasis, hmult]
      have hprd : (∏ i : Fin 3, (x.1 i) ^ a₀ i) = 1 / 4 := by
        rw [Fin.prod_univ_three]; dsimp only [x, a₀]; norm_num
      rw [hprd]; norm_num
    have hle := P.norm_coe_le_norm x
    rw [hPx, Real.norm_of_nonneg (by norm_num)] at hle; linarith
  have hBern : HasBernsteinCoeffsIn 2 2 (Set.Ici 0) f :=
    ⟨c, fun a _ ↦ by dsimp only [c]; split_ifs <;> norm_num, fun _ _ ↦ rfl⟩
  have hPf : ∀ x : stdSimplexEuclidean 2, P x = f (fun i ↦ x.1 i) := fun x ↦ by
    simp [P, f, evalOnSet_apply]
  obtain ⟨K, hK_pos, hcomp⟩ := bestPolyError_simplex_positive_compression (m := 2) (r := 1)
    (by omega) le_rfl
  exact ⟨P, f, hP_pos, hBern, hPf, K, hK_pos, fun k hk ↦ hcomp 2 k (by omega) hk P f hBern hPf⟩

end MainTheorems

end MvPolynomial
