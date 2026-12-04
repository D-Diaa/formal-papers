module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

/-!
# Discrete Chebyshev--Gauss--Lobatto Orthogonality, Quadrature, and Transform

This module develops the discrete Chebyshev--Gauss--Lobatto (CGL) quadrature and transform calculus
on $[-1, 1]$ at the $(N + 1)$ extrema-plus-endpoints nodes
`Polynomial.Chebyshev.clenshawCurtisNode N h` $= \cos(h\pi / N)$ ($0 \le h \le N$). We prove
trapezoidal trigonometric cosine orthogonality, discrete CGL orthogonality of first-kind Chebyshev
polynomials $T_k$, degree-$(2N - 1)$ exactness of Gauss--Lobatto--Chebyshev quadrature against the
Chebyshev measure `Polynomial.Chebyshev.measureT`, exact inversion and polynomial reproduction of
the discrete Chebyshev transform, identification of the discrete Chebyshev interpolant on $[-1, 1]$
with `Polynomial.Chebyshev.clenshawCurtisProjector`, and the degree-$2N$ aliasing sharpness witness
$p = T_N^2$.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.lobattoQuadWeight`: Gauss--Lobatto--Chebyshev quadrature weights
  $w_h = \pi / (2N)$ for $h \in \{0, N\}$ and $w_h = \pi / N$ for $1 \le h \le N - 1$.
* `PaperLib.Polynomial.Chebyshev.lobattoDiscreteNorm`: discrete Chebyshev normalization constants
  $\gamma_k = \pi$ for $k \in \{0, N\}$ and $\gamma_k = \pi / 2$ for $1 \le k \le N - 1$.
* `PaperLib.Polynomial.Chebyshev.discreteChebyshevCoeff`,
  `PaperLib.Polynomial.Chebyshev.discreteChebyshevPoly`,
  `PaperLib.Polynomial.Chebyshev.discreteChebyshevInterp`: forward discrete Chebyshev transform,
  inverse Chebyshev polynomial expansion, and degree-$N$ discrete Chebyshev nodal interpolant.

## Main results

* `PaperLib.Polynomial.Chebyshev.sum_cos_int_mul_lobattoQuadWeight`: trapezoidal cosine sum
  identity $\sum_{h=0}^N \cos(m h \pi / N)\,w_h = \pi$ if $2N \mid m$ and $0$ otherwise ($N \ge 1$).
* `PaperLib.Polynomial.Chebyshev.sum_eval_T_mul_eval_T_clenshawCurtisNode`: discrete CGL
  orthogonality $\sum_{h=0}^N T_j(z_h) T_k(z_h) w_h = \gamma_k \delta_{jk}$ for $0 \le j, k \le N$
  ($N \ge 1$).
* `PaperLib.Polynomial.Chebyshev.integral_eval_eq_sum_clenshawCurtisNode`: exactness of
  Gauss--Lobatto--Chebyshev quadrature on $\deg(p) \le 2N - 1$ ($N \ge 1$).
* Coefficient inversion, nodal exactness, polynomial reproduction, discrete CGL Plancherel identity,
  and identification with Chebyshev--Lobatto Lagrange interpolation:
  `PaperLib.Polynomial.Chebyshev.discreteChebyshevCoeff_discreteChebyshevPoly`,
  `PaperLib.Polynomial.Chebyshev.eval_discreteChebyshevInterp_clenshawCurtisNode`,
  `PaperLib.Polynomial.Chebyshev.discreteChebyshevInterp_eval_eq_self`,
  `PaperLib.Polynomial.Chebyshev.sum_mul_clenshawCurtisNode_eq_sum_discreteChebyshevCoeff`, and
`PaperLib.Polynomial.Chebyshev.toContinuousMapOn_discreteChebyshevInterp_eq_clenshawCurtisProjector`
* `PaperLib.Polynomial.Chebyshev.sum_eval_T_sq_clenshawCurtisNode`,
  `PaperLib.Polynomial.Chebyshev.integral_eval_T_sq_measureT`,
  `PaperLib.Polynomial.Chebyshev.sum_eval_T_sq_clenshawCurtisNode_ne_integral`: degree-$2N$
  aliasing sharpness witness $p = T_N^2$ whose discrete Lobatto sum is $\pi$ while its
  `measureT`-integral is $\pi / 2$.

## References

* J. C. Mason and D. C. Handscomb, *Chebyshev Polynomials*, Chapman & Hall/CRC, Boca Raton, FL,
  2003, ISBN 978-0-8493-0355-5, DOI `10.1201/9781420036114`.
* J. Shen, T. Tang, and L.-L. Wang, *Spectral Methods: Algorithms, Analysis and Applications*,
  Springer Series in Computational Mathematics, vol. 41, Springer, Berlin, 2011,
  DOI `10.1007/978-3-540-71041-7`.
* D. Gottlieb and S. A. Orszag, *Numerical Analysis of Spectral Methods: Theory and Applications*,
  SIAM, Philadelphia, PA, 1977, DOI `10.1137/1.9781611970425`.
* D. A. Kopriva, *Implementing Spectral Methods for Partial Differential Equations*, Springer,
  2009, DOI `10.1007/978-90-481-2261-5`.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, DOI `10.1093/oso/9780198506720.001.0001`.

## Tags

Chebyshev polynomials, Chebyshev--Gauss--Lobatto quadrature, discrete Chebyshev transform,
discrete orthogonality, spectral methods
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial.Chebyshev

/-! ### Lobatto quadrature weights and discrete Chebyshev normalization constants -/

/-- The Gauss--Lobatto--Chebyshev quadrature weights on `Fin (N + 1)`, equal to $\pi / (2N)$ at the
endpoints $h = 0$ and $h = N$ and $\pi / N$ at interior indices $1 \le h \le N - 1$. -/
noncomputable def lobattoQuadWeight (N : ℕ) (h : Fin (N + 1)) : ℝ :=
  if h.1 = 0 ∨ h.1 = N then Real.pi / (2 * N) else Real.pi / N

/-- Definitional formula for `PaperLib.Polynomial.Chebyshev.lobattoQuadWeight`. -/
theorem lobattoQuadWeight_def (N : ℕ) (h : Fin (N + 1)) :
    lobattoQuadWeight N h =
      if h.1 = 0 ∨ h.1 = N then Real.pi / (2 * N) else Real.pi / N := by
  rfl

@[simp, grind =]
theorem lobattoQuadWeight_zero (N : ℕ) :
    lobattoQuadWeight N 0 = Real.pi / (2 * N) := by
  simp [lobattoQuadWeight_def]

@[simp, grind =]
theorem lobattoQuadWeight_last (N : ℕ) :
    lobattoQuadWeight N (Fin.last N) = Real.pi / (2 * N) := by
  simp [lobattoQuadWeight_def]

/-- At strictly interior indices $0 < h < N$, `lobattoQuadWeight N h` equals $\pi / N$. -/
theorem lobattoQuadWeight_of_pos_of_lt {N : ℕ} {h : Fin (N + 1)} (h0 : 0 < h.1) (hN : h.1 < N) :
    lobattoQuadWeight N h = Real.pi / N := by
  rw [lobattoQuadWeight_def]
  split_ifs with hc
  · omega
  · rfl

/-- Every Gauss--Lobatto--Chebyshev quadrature weight is strictly positive when $N \ge 1$. -/
theorem lobattoQuadWeight_pos {N : ℕ} (hN : 1 ≤ N) (h : Fin (N + 1)) :
    0 < lobattoQuadWeight N h := by
  have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [lobattoQuadWeight_def]
  split_ifs <;> positivity

/-- Every Gauss--Lobatto--Chebyshev quadrature weight is nonnegative. -/
theorem lobattoQuadWeight_nonneg (N : ℕ) (h : Fin (N + 1)) :
    0 ≤ lobattoQuadWeight N h := by
  rw [lobattoQuadWeight_def]
  split_ifs <;> positivity

private lemma sum_fin_lobattoQuadWeight_mul {N : ℕ} (hN : 1 ≤ N) (g : ℕ → ℝ) :
    ∑ h : Fin (N + 1), g h.1 * lobattoQuadWeight N h =
      (Real.pi / N) *
        (g 0 / 2 + (∑ j ∈ Finset.range (N - 1), g (j + 1)) + g N / 2) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one.mpr hN
  have hM_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, lobattoQuadWeight_zero, lobattoQuadWeight_last]
  simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.val_last, Nat.add_sub_cancel]
  have hint : ∀ i : Fin M,
      lobattoQuadWeight (M + 1) i.succ.castSucc = Real.pi / ((M + 1 : ℕ) : ℝ) := fun i ↦ by
    apply lobattoQuadWeight_of_pos_of_lt
    · simp
    · simp [i.isLt]
  simp_rw [hint]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ g (j + 1) * (Real.pi / ((M + 1 : ℕ) : ℝ))),
    ← Finset.sum_mul]
  field_simp [hM_ne]

/-- For $N \ge 1$, the Gauss--Lobatto--Chebyshev quadrature weights sum to $\pi$. -/
theorem sum_lobattoQuadWeight {N : ℕ} (hN : 1 ≤ N) :
    ∑ h : Fin (N + 1), lobattoQuadWeight N h = Real.pi := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have h := sum_fin_lobattoQuadWeight_mul hN (fun _ ↦ (1 : ℝ))
  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [h, Nat.cast_sub hN, Nat.cast_one]
  field_simp [hN_ne]
  ring

/-- The discrete Chebyshev--Gauss--Lobatto normalization constants on `Fin (N + 1)`, equal to
$\pi$ at $k = 0$ and $k = N$ and $\pi / 2$ for $1 \le k \le N - 1$. -/
noncomputable def lobattoDiscreteNorm (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  if k.1 = 0 ∨ k.1 = N then Real.pi else Real.pi / 2

/-- Definitional formula for `PaperLib.Polynomial.Chebyshev.lobattoDiscreteNorm`. -/
theorem lobattoDiscreteNorm_def (N : ℕ) (k : Fin (N + 1)) :
    lobattoDiscreteNorm N k = if k.1 = 0 ∨ k.1 = N then Real.pi else Real.pi / 2 := by
  rfl

@[simp, grind =]
theorem lobattoDiscreteNorm_zero (N : ℕ) :
    lobattoDiscreteNorm N 0 = Real.pi := by
  simp [lobattoDiscreteNorm_def]

@[simp, grind =]
theorem lobattoDiscreteNorm_last (N : ℕ) :
    lobattoDiscreteNorm N (Fin.last N) = Real.pi := by
  simp [lobattoDiscreteNorm_def]

/-- At strictly interior modes $0 < k < N$, `lobattoDiscreteNorm N k` equals $\pi / 2$. -/
theorem lobattoDiscreteNorm_of_pos_of_lt {N : ℕ} {k : Fin (N + 1)} (hk0 : 0 < k.1)
    (hkN : k.1 < N) :
    lobattoDiscreteNorm N k = Real.pi / 2 := by
  rw [lobattoDiscreteNorm_def]
  split_ifs with hc
  · omega
  · rfl

/-- Every discrete Chebyshev normalization constant is strictly positive. -/
theorem lobattoDiscreteNorm_pos (N : ℕ) (k : Fin (N + 1)) :
    0 < lobattoDiscreteNorm N k := by
  rw [lobattoDiscreteNorm_def]
  split_ifs <;> positivity

/-- Every discrete Chebyshev normalization constant is nonnegative. -/
theorem lobattoDiscreteNorm_nonneg (N : ℕ) (k : Fin (N + 1)) :
    0 ≤ lobattoDiscreteNorm N k :=
  (lobattoDiscreteNorm_pos N k).le

/-- Every discrete Chebyshev normalization constant is nonzero. -/
@[simp]
theorem lobattoDiscreteNorm_ne_zero (N : ℕ) (k : Fin (N + 1)) :
    lobattoDiscreteNorm N k ≠ 0 :=
  (lobattoDiscreteNorm_pos N k).ne'

/-! ### Trapezoidal cosine sum and discrete CGL orthogonality -/

/-- **Trapezoidal cosine sum identity**: for $N \ge 1$ and $m \in \mathbb{Z}$, the Lobatto-weighted
cosine sum $\sum_{h=0}^N \cos(m h \pi / N)\,w_h$ equals $\pi$ when $2N \mid m$ and $0$ otherwise. -/
theorem sum_cos_int_mul_lobattoQuadWeight {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ h : Fin (N + 1), Real.cos ((m : ℝ) * ((h : ℝ) * Real.pi / N)) * lobattoQuadWeight N h =
      if (2 * (N : ℤ)) ∣ m then Real.pi else 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  by_cases hdvd : (2 * (N : ℤ)) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hcos : ∀ h : Fin (N + 1),
        Real.cos (((2 * (N : ℤ) * q : ℤ) : ℝ) * ((h : ℝ) * Real.pi / N)) = 1 := fun h ↦ by
      have hang : (((2 * (N : ℤ) * q : ℤ) : ℝ) * ((h : ℝ) * Real.pi / N)) =
          ((2 * q * (h.1 : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast
        field_simp [hN_ne]
      rw [hang, Real.cos_int_mul_pi, mul_assoc, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
    simp_rw [hcos, one_mul]
    exact sum_lobattoQuadWeight hN
  · simp only [hdvd, ↓reduceIte]
    let α : ℝ := (m : ℝ) * Real.pi / (2 * (N : ℝ))
    have hsin_ne : Real.sin α ≠ 0 := by
      intro hsin
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨q, hq⟩ := hsin
      apply hdvd
      refine ⟨q, ?_⟩
      have hq' : (m : ℝ) = ((2 * (N : ℤ) * q : ℤ) : ℝ) := by
        dsimp [α] at hq
        push_cast
        field_simp [hN_ne, Real.pi_ne_zero] at hq
        linarith
      exact_mod_cast hq'
    have h2sin_ne : 2 * Real.sin α ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    rw [sum_fin_lobattoQuadWeight_mul hN (fun k : ℕ ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / N)))]
    suffices hmid :
        Real.cos ((m : ℝ) * ((0 : ℕ) * Real.pi / N)) / 2 +
          (∑ j ∈ Finset.range (N - 1), Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N))) +
          Real.cos ((m : ℝ) * ((N : ℝ) * Real.pi / N)) / 2 = 0 by
      rw [hmid, mul_zero]
    apply mul_left_cancel₀ h2sin_ne
    have hterm : ∀ j : ℕ,
        2 * Real.sin α * Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N)) =
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * α) -
            Real.sin ((2 * (j : ℝ) + 1) * α) := fun j ↦ by
      rw [Real.sin_sub_sin]
      have h1 : ((2 * ((j + 1 : ℕ) : ℝ) + 1) * α - (2 * (j : ℝ) + 1) * α) / 2 = α := by
        push_cast; ring
      have h2 : ((2 * ((j + 1 : ℕ) : ℝ) + 1) * α + (2 * (j : ℝ) + 1) * α) / 2 =
          (m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N) := by
        dsimp [α]
        push_cast
        field_simp [hN_ne]
        ring
      rw [h1, h2]
    have hsum :
        2 * Real.sin α *
            (∑ j ∈ Finset.range (N - 1), Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N))) =
          Real.sin ((2 * ((N - 1 : ℕ) : ℝ) + 1) * α) - Real.sin α := by
      rw [Finset.mul_sum]
      have hcongr :
          ∑ j ∈ Finset.range (N - 1),
              2 * Real.sin α * Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N)) =
            ∑ j ∈ Finset.range (N - 1),
              (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * α) -
                Real.sin ((2 * (j : ℝ) + 1) * α)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      rw [hcongr, Finset.sum_range_sub (fun j : ℕ ↦ Real.sin ((2 * (j : ℝ) + 1) * α))]
      simp
    have hend :
        Real.sin ((2 * ((N - 1 : ℕ) : ℝ) + 1) * α) =
          -Real.cos ((m : ℝ) * Real.pi) * Real.sin α := by
      have hang : (2 * ((N - 1 : ℕ) : ℝ) + 1) * α = (m : ℝ) * Real.pi - α := by
        dsimp [α]
        rw [Nat.cast_sub hN, Nat.cast_one]
        field_simp [hN_ne]
        ring
      rw [hang, Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub]
      ring
    have hcosN : Real.cos ((m : ℝ) * ((N : ℝ) * Real.pi / N)) = Real.cos ((m : ℝ) * Real.pi) := by
      congr 1
      field_simp [hN_ne]
    calc
      2 * Real.sin α *
          (Real.cos ((m : ℝ) * ((0 : ℕ) * Real.pi / N)) / 2 +
            (∑ j ∈ Finset.range (N - 1),
              Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N))) +
            Real.cos ((m : ℝ) * ((N : ℝ) * Real.pi / N)) / 2)
        = Real.sin α * Real.cos ((m : ℝ) * ((0 : ℕ) * Real.pi / N)) +
            2 * Real.sin α *
              (∑ j ∈ Finset.range (N - 1),
                Real.cos ((m : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.pi / N))) +
            Real.sin α * Real.cos ((m : ℝ) * ((N : ℝ) * Real.pi / N)) := by ring
      _ = Real.sin α + (-Real.cos ((m : ℝ) * Real.pi) * Real.sin α - Real.sin α) +
            Real.sin α * Real.cos ((m : ℝ) * Real.pi) := by
          rw [hsum, hend, hcosN]
          simp
      _ = 0 := by ring
      _ = 2 * Real.sin α * 0 := by ring

/-- Lobatto-weighted discrete moment of $T_m$ ($m \in \mathbb{Z}$) at the CGL nodes: equals $\pi$
when $2N \mid m$ and $0$ otherwise. -/
theorem sum_eval_T_clenshawCurtisNode_mul_lobattoQuadWeight {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    ∑ h : Fin (N + 1), (T ℝ m).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
      if (2 * (N : ℤ)) ∣ m then Real.pi else 0 := by
  simp_rw [clenshawCurtisNode_eq_cos, T_real_cos]
  exact sum_cos_int_mul_lobattoQuadWeight hN m

/-- **Discrete Chebyshev--Gauss--Lobatto orthogonality**: for $N \ge 1$ and $j, k \in \mathrm{Fin}
(N + 1)$, the Lobatto-weighted inner product $\sum_{h=0}^N T_j(z_h) T_k(z_h) w_h$ equals
`lobattoDiscreteNorm N k` when $j = k$ and $0$ when $j \ne k$. -/
theorem sum_eval_T_mul_eval_T_clenshawCurtisNode {N : ℕ} (hN : 1 ≤ N) (j k : Fin (N + 1)) :
    ∑ h : Fin (N + 1),
      (T ℝ j.1).eval (clenshawCurtisNode N h) *
        (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
      if j = k then lobattoDiscreteNorm N k else 0 := by
  have hprod : ∀ x : ℝ,
      (T ℝ j.1).eval x * (T ℝ k.1).eval x =
        ((T ℝ ((j.1 : ℤ) + (k.1 : ℤ))).eval x + (T ℝ ((j.1 : ℤ) - (k.1 : ℤ))).eval x) / 2 :=
    fun x ↦ by
      have h2 := congr_arg (Polynomial.eval x) (T_mul_T ℝ (j.1 : ℤ) (k.1 : ℤ))
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at h2
      linarith
  have hsum_eq :
      ∑ h : Fin (N + 1),
          (T ℝ j.1).eval (clenshawCurtisNode N h) *
            (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
        ((∑ h : Fin (N + 1),
            (T ℝ ((j.1 : ℤ) + (k.1 : ℤ))).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h) +
          (∑ h : Fin (N + 1),
            (T ℝ ((j.1 : ℤ) - (k.1 : ℤ))).eval (clenshawCurtisNode N h) *
              lobattoQuadWeight N h)) / 2 := by
    simp_rw [hprod]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ring
  rw [hsum_eq,
    sum_eval_T_clenshawCurtisNode_mul_lobattoQuadWeight hN ((j.1 : ℤ) + (k.1 : ℤ)),
    sum_eval_T_clenshawCurtisNode_mul_lobattoQuadWeight hN ((j.1 : ℤ) - (k.1 : ℤ))]
  have hj_le : j.1 ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hk_le : k.1 ≤ N := Nat.lt_succ_iff.mp k.isLt
  have : (j.1 : ℤ) ≤ N := Nat.cast_le.mpr hj_le
  have : (k.1 : ℤ) ≤ N := Nat.cast_le.mpr hk_le
  have : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg j.1
  have : (0 : ℤ) ≤ k.1 := Nat.cast_nonneg k.1
  have : (1 : ℤ) ≤ N := Nat.cast_le.mpr hN
  have hsub_iff : (2 * (N : ℤ)) ∣ ((j.1 : ℤ) - (k.1 : ℤ)) ↔ j = k := by
    constructor
    · rintro ⟨q, hq⟩
      apply Fin.ext
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      omega
    · rintro rfl
      simp
  have hadd_iff :
      (2 * (N : ℤ)) ∣ ((j.1 : ℤ) + (k.1 : ℤ)) ↔ j = k ∧ (k.1 = 0 ∨ k.1 = N) := by
    constructor
    · rintro ⟨q, hq⟩
      have hq_nonneg : 0 ≤ q := by nlinarith
      have hq_le_one : q ≤ 1 := by nlinarith
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · rw [mul_zero] at hq
        refine ⟨Fin.ext (by omega), Or.inl (by omega)⟩
      · rw [mul_one] at hq
        refine ⟨Fin.ext (by omega), Or.inr (by omega)⟩
    · rintro ⟨rfl, hk_zero | hkN⟩
      · rw [hk_zero]; simp
      · rw [hkN]; exact ⟨1, by ring⟩
  simp only [hsub_iff, hadd_iff, lobattoDiscreteNorm_def]
  by_cases hjk : j = k
  · subst hjk
    simp only [true_and, ↓reduceIte]
    split_ifs <;> ring
  · simp [hjk]

/-! ### Gauss--Lobatto--Chebyshev quadrature exactness -/

/-- **Gauss--Lobatto--Chebyshev quadrature exactness**: for $N \ge 1$ and every real polynomial $p$
with $\deg(p) \le 2N - 1$, the Chebyshev-weighted integral $\int p(x)\,\mathrm{d}\mu_T(x)$ equals
the $(N + 1)$-point Lobatto quadrature sum $\sum_{h=0}^N p(z_h)\,w_h$. -/
theorem integral_eval_eq_sum_clenshawCurtisNode {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ 2 * N - 1) :
    ∫ x, p.eval x ∂measureT =
      ∑ h : Fin (N + 1), p.eval (clenshawCurtisNode N h) * lobattoQuadWeight N h := by
  have hmem : p ∈ Polynomial.degreeLE ℝ ((2 * N - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp))
  have hunit : ∀ i ≤ 2 * N - 1, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hrange : Set.Iic (2 * N - 1) = ↑(Finset.range (2 * N)) := by
    ext i
    simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]
    omega
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit, hrange,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have heval : ∀ x : ℝ,
      (∑ m ∈ Finset.range (2 * N), c m • chebyshevTSequence ℝ m).eval x =
        ∑ m ∈ Finset.range (2 * N), c m * (T ℝ m).eval x := fun x ↦ by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (c m • T ℝ m).eval x = _
    simp
  simp_rw [heval, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum _
      (fun m _ ↦ (integrable_measureT (by fun_prop)).const_mul _),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm_mem ↦ ?_
  have hm_lt : m < 2 * N := Finset.mem_range.mp hm_mem
  have hmul : ∀ h : Fin (N + 1),
      c m * (T ℝ m).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
        c m * ((T ℝ (m : ℤ)).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h) := fun h ↦ by
    ring
  simp_rw [hmul]
  rw [MeasureTheory.integral_const_mul, ← Finset.mul_sum,
    sum_eval_T_clenshawCurtisNode_mul_lobattoQuadWeight hN (m : ℤ)]
  by_cases hm0 : m = 0
  · subst hm0
    rw [Nat.cast_zero, integral_eval_T_real_measureT_zero]
    simp
  · have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm0
    have hndvd : ¬(2 * (N : ℤ)) ∣ (m : ℤ) := by
      rintro ⟨q, hq⟩
      have : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have : (m : ℤ) < 2 * (N : ℤ) := by exact_mod_cast hm_lt
      have : (1 : ℤ) ≤ N := Nat.cast_le.mpr hN
      have : 1 ≤ q := by nlinarith
      nlinarith
    rw [integral_eval_T_real_measureT_of_ne_zero hmZ]
    simp [hndvd]

/-! ### Discrete Chebyshev transform, inverse polynomial, and nodal interpolant -/

/-- The $k$-th forward discrete Chebyshev--Gauss--Lobatto coefficient
$\bar{u}_k = \gamma_k^{-1} \sum_{h=0}^N u(z_h) T_k(z_h) w_h$ of a function $u : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def discreteChebyshevCoeff (N : ℕ) (u : ℝ → ℝ) (k : Fin (N + 1)) : ℝ :=
  (lobattoDiscreteNorm N k)⁻¹ *
    ∑ h : Fin (N + 1),
      u (clenshawCurtisNode N h) * (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h

/-- Definitional formula for `PaperLib.Polynomial.Chebyshev.discreteChebyshevCoeff`. -/
theorem discreteChebyshevCoeff_def (N : ℕ) (u : ℝ → ℝ) (k : Fin (N + 1)) :
    discreteChebyshevCoeff N u k =
      (lobattoDiscreteNorm N k)⁻¹ *
        ∑ h : Fin (N + 1),
          u (clenshawCurtisNode N h) * (T ℝ k.1).eval (clenshawCurtisNode N h) *
            lobattoQuadWeight N h := by
  rfl

@[simp, grind =]
theorem discreteChebyshevCoeff_zero_fun (N : ℕ) (k : Fin (N + 1)) :
    discreteChebyshevCoeff N 0 k = 0 := by
  simp [discreteChebyshevCoeff_def]

@[simp, grind =]
theorem discreteChebyshevCoeff_add (N : ℕ) (u v : ℝ → ℝ) (k : Fin (N + 1)) :
    discreteChebyshevCoeff N (u + v) k =
      discreteChebyshevCoeff N u k + discreteChebyshevCoeff N v k := by
  simp only [discreteChebyshevCoeff_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp, grind =]
theorem discreteChebyshevCoeff_sub (N : ℕ) (u v : ℝ → ℝ) (k : Fin (N + 1)) :
    discreteChebyshevCoeff N (u - v) k =
      discreteChebyshevCoeff N u k - discreteChebyshevCoeff N v k := by
  simp only [discreteChebyshevCoeff_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp, grind =]
theorem discreteChebyshevCoeff_smul (N : ℕ) (a : ℝ) (u : ℝ → ℝ) (k : Fin (N + 1)) :
    discreteChebyshevCoeff N (a • u) k = a * discreteChebyshevCoeff N u k := by
  simp only [discreteChebyshevCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Congruence of `discreteChebyshevCoeff` with respect to nodal values at
`clenshawCurtisNode N`. -/
theorem discreteChebyshevCoeff_congr {N : ℕ} {u v : ℝ → ℝ}
    (huv : ∀ h : Fin (N + 1), u (clenshawCurtisNode N h) = v (clenshawCurtisNode N h))
    (k : Fin (N + 1)) :
    discreteChebyshevCoeff N u k = discreteChebyshevCoeff N v k := by
  rw [discreteChebyshevCoeff_def, discreteChebyshevCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [huv h]

/-- The inverse discrete Chebyshev polynomial $\sum_{k=0}^N c_k T_k \in \mathbb{R}[X]$ associated
with a coefficient vector `c : Fin (N + 1) → ℝ`. -/
noncomputable def discreteChebyshevPoly (N : ℕ) (c : Fin (N + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (N + 1), c k • T ℝ k.1

/-- Definitional finite-sum formula for `PaperLib.Polynomial.Chebyshev.discreteChebyshevPoly`. -/
theorem discreteChebyshevPoly_def (N : ℕ) (c : Fin (N + 1) → ℝ) :
    discreteChebyshevPoly N c = ∑ k : Fin (N + 1), c k • T ℝ k.1 := by
  rfl

@[simp, grind =]
theorem discreteChebyshevPoly_zero (N : ℕ) :
    discreteChebyshevPoly N 0 = 0 := by
  simp [discreteChebyshevPoly_def]

@[simp, grind =]
theorem discreteChebyshevPoly_add (N : ℕ) (c d : Fin (N + 1) → ℝ) :
    discreteChebyshevPoly N (c + d) = discreteChebyshevPoly N c + discreteChebyshevPoly N d := by
  simp only [discreteChebyshevPoly_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem discreteChebyshevPoly_sub (N : ℕ) (c d : Fin (N + 1) → ℝ) :
    discreteChebyshevPoly N (c - d) = discreteChebyshevPoly N c - discreteChebyshevPoly N d := by
  simp only [discreteChebyshevPoly_def, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem discreteChebyshevPoly_smul (N : ℕ) (a : ℝ) (c : Fin (N + 1) → ℝ) :
    discreteChebyshevPoly N (a • c) = a • discreteChebyshevPoly N c := by
  simp only [discreteChebyshevPoly_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

@[simp, grind =]
theorem eval_discreteChebyshevPoly (N : ℕ) (c : Fin (N + 1) → ℝ) (x : ℝ) :
    (discreteChebyshevPoly N c).eval x = ∑ k : Fin (N + 1), c k * (T ℝ k.1).eval x := by
  simp [discreteChebyshevPoly_def, Polynomial.eval_finsetSum]

/-- `discreteChebyshevPoly N c` belongs to `Polynomial.degreeLE ℝ N`. -/
theorem discreteChebyshevPoly_mem_degreeLE (N : ℕ) (c : Fin (N + 1) → ℝ) :
    discreteChebyshevPoly N c ∈ Polynomial.degreeLE ℝ N := by
  rw [discreteChebyshevPoly_def]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  rw [Polynomial.mem_degreeLE, degree_T, Int.natAbs_natCast]
  exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)

/-- Every inverse discrete Chebyshev polynomial `discreteChebyshevPoly N c` has `natDegree ≤ N`. -/
theorem natDegree_discreteChebyshevPoly_le (N : ℕ) (c : Fin (N + 1) → ℝ) :
    (discreteChebyshevPoly N c).natDegree ≤ N :=
  Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (discreteChebyshevPoly_mem_degreeLE N c))

/-- The degree-$N$ discrete Chebyshev--Gauss--Lobatto nodal interpolant
$I_N u = \sum_{k=0}^N \bar{u}_k T_k \in \mathbb{R}[X]$ of $u : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def discreteChebyshevInterp (N : ℕ) (u : ℝ → ℝ) : ℝ[X] :=
  discreteChebyshevPoly N (discreteChebyshevCoeff N u)

/-- Definitional unfolding of `PaperLib.Polynomial.Chebyshev.discreteChebyshevInterp`. -/
theorem discreteChebyshevInterp_def (N : ℕ) (u : ℝ → ℝ) :
    discreteChebyshevInterp N u = discreteChebyshevPoly N (discreteChebyshevCoeff N u) := by
  rfl

@[simp, grind =]
theorem discreteChebyshevInterp_zero (N : ℕ) :
    discreteChebyshevInterp N 0 = 0 := by
  ext n
  simp [discreteChebyshevInterp_def, discreteChebyshevPoly_def]

@[simp, grind =]
theorem discreteChebyshevInterp_add (N : ℕ) (u v : ℝ → ℝ) :
    discreteChebyshevInterp N (u + v) =
      discreteChebyshevInterp N u + discreteChebyshevInterp N v := by
  rw [discreteChebyshevInterp_def, discreteChebyshevInterp_def, discreteChebyshevInterp_def,
    ← discreteChebyshevPoly_add]
  congr 1
  ext k
  exact discreteChebyshevCoeff_add N u v k

@[simp, grind =]
theorem discreteChebyshevInterp_sub (N : ℕ) (u v : ℝ → ℝ) :
    discreteChebyshevInterp N (u - v) =
      discreteChebyshevInterp N u - discreteChebyshevInterp N v := by
  rw [discreteChebyshevInterp_def, discreteChebyshevInterp_def, discreteChebyshevInterp_def,
    ← discreteChebyshevPoly_sub]
  congr 1
  ext k
  exact discreteChebyshevCoeff_sub N u v k

@[simp, grind =]
theorem discreteChebyshevInterp_smul (N : ℕ) (a : ℝ) (u : ℝ → ℝ) :
    discreteChebyshevInterp N (a • u) = a • discreteChebyshevInterp N u := by
  rw [discreteChebyshevInterp_def, discreteChebyshevInterp_def, ← discreteChebyshevPoly_smul]
  congr 1
  ext k
  exact discreteChebyshevCoeff_smul N a u k

/-- Congruence of `discreteChebyshevInterp` when two functions agree at all CGL nodes. -/
theorem discreteChebyshevInterp_congr {N : ℕ} {u v : ℝ → ℝ}
    (huv : ∀ h : Fin (N + 1), u (clenshawCurtisNode N h) = v (clenshawCurtisNode N h)) :
    discreteChebyshevInterp N u = discreteChebyshevInterp N v := by
  rw [discreteChebyshevInterp_def, discreteChebyshevInterp_def]
  congr 1
  ext k
  exact discreteChebyshevCoeff_congr huv k

/-- `discreteChebyshevInterp N u` belongs to `Polynomial.degreeLE ℝ N`. -/
theorem discreteChebyshevInterp_mem_degreeLE (N : ℕ) (u : ℝ → ℝ) :
    discreteChebyshevInterp N u ∈ Polynomial.degreeLE ℝ N :=
  discreteChebyshevPoly_mem_degreeLE N (discreteChebyshevCoeff N u)

/-- Every discrete Chebyshev interpolant `discreteChebyshevInterp N u` has `natDegree ≤ N`. -/
theorem natDegree_discreteChebyshevInterp_le (N : ℕ) (u : ℝ → ℝ) :
    (discreteChebyshevInterp N u).natDegree ≤ N :=
  natDegree_discreteChebyshevPoly_le N (discreteChebyshevCoeff N u)

/-- **Coefficient inversion for the discrete Chebyshev transform**: for $N \ge 1$ and every
coefficient vector `c : Fin (N + 1) → ℝ`, the forward discrete Chebyshev transform recovers `c`
from `discreteChebyshevPoly N c`. -/
theorem discreteChebyshevCoeff_discreteChebyshevPoly {N : ℕ} (hN : 1 ≤ N)
    (c : Fin (N + 1) → ℝ) :
    discreteChebyshevCoeff N (fun x ↦ (discreteChebyshevPoly N c).eval x) = c := by
  ext k
  rw [discreteChebyshevCoeff_def]
  have hterm : ∀ h : Fin (N + 1),
      (discreteChebyshevPoly N c).eval (clenshawCurtisNode N h) *
          (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
        ∑ j : Fin (N + 1),
          c j * ((T ℝ j.1).eval (clenshawCurtisNode N h) *
            (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h) := fun h ↦ by
    rw [eval_discreteChebyshevPoly, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (N + 1),
      ∑ h : Fin (N + 1),
          c j * ((T ℝ j.1).eval (clenshawCurtisNode N h) *
            (T ℝ k.1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h) =
        if j = k then c k * lobattoDiscreteNorm N k else 0 := fun j ↦ by
    rw [← Finset.mul_sum, sum_eval_T_mul_eval_T_clenshawCurtisNode hN j k]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hne : lobattoDiscreteNorm N k ≠ 0 := lobattoDiscreteNorm_ne_zero N k
  field_simp [hne]

private lemma exists_discreteChebyshevPoly_eq_of_natDegree_le (N : ℕ) {q : ℝ[X]}
    (hq : q.natDegree ≤ N) :
    ∃ c : Fin (N + 1) → ℝ, discreteChebyshevPoly N c = q := by
  have hmem : q ∈ Polynomial.degreeLE ℝ (N : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hq))
  have hunit : ∀ i ≤ N, IsUnit ((chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (T ℝ i).leadingCoeff
    rw [leadingCoeff_T]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  rw [← Polynomial.Sequence.span_degreeLE (chebyshevTSequence ℝ) hunit,
    show Set.Iic N = ↑(Finset.range (N + 1)) by ext i; simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hmem
  obtain ⟨c₀, rfl⟩ := hmem
  refine ⟨fun k ↦ c₀ k.1, ?_⟩
  rw [discreteChebyshevPoly_def,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c₀ k • T ℝ k)]
  rfl

/-- **Polynomial reproduction of the discrete Chebyshev interpolant**: for $N \ge 1$ and every
polynomial $p \in \mathbb{R}[X]$ with `p.natDegree ≤ N`, `discreteChebyshevInterp N p.eval` equals
$p$. -/
theorem discreteChebyshevInterp_eval_eq_self {N : ℕ} (hN : 1 ≤ N) {p : ℝ[X]}
    (hp : p.natDegree ≤ N) :
    discreteChebyshevInterp N (fun x ↦ p.eval x) = p := by
  obtain ⟨c, rfl⟩ := exists_discreteChebyshevPoly_eq_of_natDegree_le N hp
  rw [discreteChebyshevInterp_def, discreteChebyshevCoeff_discreteChebyshevPoly hN c]

/-- For $N \ge 1$, `discreteChebyshevInterp N u` coincides as a polynomial with the degree-$N$
Lagrange interpolant of `u` at `clenshawCurtisNode N`. -/
theorem discreteChebyshevInterp_eq_lagrangeInterpolate {N : ℕ} (hN : 1 ≤ N) (u : ℝ → ℝ) :
    discreteChebyshevInterp N u =
      Lagrange.interpolate Finset.univ (clenshawCurtisNode N)
        (fun h ↦ u (clenshawCurtisNode N h)) := by
  let q : ℝ[X] := Lagrange.interpolate Finset.univ (clenshawCurtisNode N)
    (fun h ↦ u (clenshawCurtisNode N h))
  have hq_deg : q.natDegree ≤ N := by
    have hdeg_le := Lagrange.degree_interpolate_le (s := Finset.univ)
      (fun h ↦ u (clenshawCurtisNode N h)) (injective_clenshawCurtisNode N).injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hdeg_le
    exact Polynomial.natDegree_le_of_degree_le hdeg_le
  have hq_nodes : ∀ h : Fin (N + 1), u (clenshawCurtisNode N h) = q.eval (clenshawCurtisNode N h) :=
    fun h ↦ (Lagrange.eval_interpolate_at_node (fun i ↦ u (clenshawCurtisNode N i))
      (injective_clenshawCurtisNode N).injOn (Finset.mem_univ h)).symm
  rw [discreteChebyshevInterp_congr (v := fun x ↦ q.eval x) hq_nodes]
  exact discreteChebyshevInterp_eval_eq_self hN hq_deg

/-- **Exact nodal inversion**: for $N \ge 1$, `discreteChebyshevInterp N u` matches `u` at every
Chebyshev--Gauss--Lobatto node `clenshawCurtisNode N h`. -/
@[simp, grind =]
theorem eval_discreteChebyshevInterp_clenshawCurtisNode {N : ℕ} (hN : 1 ≤ N) (u : ℝ → ℝ)
    (h : Fin (N + 1)) :
    (discreteChebyshevInterp N u).eval (clenshawCurtisNode N h) = u (clenshawCurtisNode N h) := by
  rw [discreteChebyshevInterp_eq_lagrangeInterpolate hN u]
  exact Lagrange.eval_interpolate_at_node (fun i ↦ u (clenshawCurtisNode N i))
    (injective_clenshawCurtisNode N).injOn (Finset.mem_univ h)

/-- If $u : \mathbb{R} \to \mathbb{R}$ agrees with $f \in C([-1, 1], \mathbb{R})$ at all CGL nodes,
the continuous restriction of `discreteChebyshevInterp N u` to $[-1, 1]$ equals
`clenshawCurtisProjector N f`. -/
theorem toContinuousMapOn_discreteChebyshevInterp_of_eq_on_nodes {N : ℕ} (hN : 1 ≤ N)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {u : ℝ → ℝ}
    (hu : ∀ h : Fin (N + 1),
      u (clenshawCurtisNode N h) = f ⟨clenshawCurtisNode N h, clenshawCurtisNode_mem_Icc N h⟩) :
    (discreteChebyshevInterp N u).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      clenshawCurtisProjector N f := by
  rw [discreteChebyshevInterp_eq_lagrangeInterpolate hN u,
    clenshawCurtisProjector_def, Lagrange.nodalProjector_def]
  congr 2
  ext h
  exact hu h

/-- **Identification with Chebyshev--Lobatto Lagrange interpolation**: for $N \ge 1$ and every
$f \in C([-1, 1], \mathbb{R})$, restricting the discrete Chebyshev interpolant of $f$ (extended via
`Set.projIcc (-1) 1`) to $[-1, 1]$ produces `clenshawCurtisProjector N f`. -/
theorem toContinuousMapOn_discreteChebyshevInterp_eq_clenshawCurtisProjector {N : ℕ} (hN : 1 ≤ N)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (discreteChebyshevInterp N (fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x))).toContinuousMapOn
        (Set.Icc (-1 : ℝ) 1) =
      clenshawCurtisProjector N f := by
  refine toContinuousMapOn_discreteChebyshevInterp_of_eq_on_nodes hN f fun h ↦ ?_
  congr 1
  exact Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (clenshawCurtisNode_mem_Icc N h)

/-- Constant reproduction for `discreteChebyshevInterp`: when $N \ge 1$, the discrete Chebyshev
interpolant of the constant function `x ↦ a` is `Polynomial.C a`. -/
@[simp]
theorem discreteChebyshevInterp_const {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    discreteChebyshevInterp N (fun _ ↦ a) = Polynomial.C a := by
  simpa using discreteChebyshevInterp_eval_eq_self hN (p := Polynomial.C a)
    (Polynomial.natDegree_C a ▸ Nat.zero_le N)

/-- **Discrete Chebyshev--Gauss--Lobatto Plancherel identity**: for $N \ge 1$ and any functions
$u, v : \mathbb{R} \to \mathbb{R}$, the Lobatto-weighted nodal inner product equals the
$\gamma_k$-weighted inner product of their discrete Chebyshev coefficients. -/
theorem sum_mul_clenshawCurtisNode_eq_sum_discreteChebyshevCoeff {N : ℕ} (hN : 1 ≤ N)
    (u v : ℝ → ℝ) :
    ∑ h : Fin (N + 1),
        u (clenshawCurtisNode N h) * v (clenshawCurtisNode N h) * lobattoQuadWeight N h =
      ∑ k : Fin (N + 1),
        discreteChebyshevCoeff N u k * discreteChebyshevCoeff N v k * lobattoDiscreteNorm N k := by
  have hv : ∀ h : Fin (N + 1),
      v (clenshawCurtisNode N h) =
        ∑ k : Fin (N + 1),
          discreteChebyshevCoeff N v k * (T ℝ k.1).eval (clenshawCurtisNode N h) := fun h ↦ by
    rw [← eval_discreteChebyshevPoly, ← discreteChebyshevInterp_def,
      eval_discreteChebyshevInterp_clenshawCurtisNode hN v h]
  simp_rw [hv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ h : Fin (N + 1),
      u (clenshawCurtisNode N h) *
          (discreteChebyshevCoeff N v k * (T ℝ k.1).eval (clenshawCurtisNode N h)) *
          lobattoQuadWeight N h =
        discreteChebyshevCoeff N v k *
          (u (clenshawCurtisNode N h) * (T ℝ k.1).eval (clenshawCurtisNode N h) *
            lobattoQuadWeight N h) := fun h ↦ by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hu_sum :
      ∑ h : Fin (N + 1),
          u (clenshawCurtisNode N h) * (T ℝ k.1).eval (clenshawCurtisNode N h) *
            lobattoQuadWeight N h =
        discreteChebyshevCoeff N u k * lobattoDiscreteNorm N k := by
    have hne : lobattoDiscreteNorm N k ≠ 0 := lobattoDiscreteNorm_ne_zero N k
    rw [discreteChebyshevCoeff_def]
    field_simp [hne]
  rw [hu_sum]
  ring

/-! ### Degree-$2N$ aliasing sharpness witness -/

/-- The squared Chebyshev polynomial $T_N^2 \in \mathbb{R}[X]$ has exact degree $2N$. -/
theorem natDegree_T_sq (N : ℕ) : (T ℝ N ^ 2).natDegree = 2 * N := by
  rw [Polynomial.natDegree_pow, natDegree_T, Int.natAbs_natCast, mul_comm]

/-- For $N \ge 1$, the Lobatto quadrature sum of the degree-$2N$ polynomial $T_N^2$ equals $\pi$. -/
theorem sum_eval_T_sq_clenshawCurtisNode {N : ℕ} (hN : 1 ≤ N) :
    ∑ h : Fin (N + 1), (T ℝ N ^ 2).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
      Real.pi := by
  have hsq : ∀ h : Fin (N + 1),
      (T ℝ N ^ 2).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h =
        (T ℝ (Fin.last N).1).eval (clenshawCurtisNode N h) *
          (T ℝ (Fin.last N).1).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h := fun h ↦ by
    simp [sq]
  simp_rw [hsq]
  rw [sum_eval_T_mul_eval_T_clenshawCurtisNode hN (Fin.last N) (Fin.last N)]
  simp

/-- For $N \ge 1$, the continuous `measureT`-integral of $T_N^2$ equals $\pi / 2$. -/
theorem integral_eval_T_sq_measureT {N : ℕ} (hN : 1 ≤ N) :
    ∫ x, (T ℝ N ^ 2).eval x ∂measureT = Real.pi / 2 := by
  have hN0 : N ≠ 0 := Nat.pos_iff_ne_zero.mp hN
  have hsq : (fun x : ℝ ↦ (T ℝ N ^ 2).eval x) =
      fun x : ℝ ↦ (T ℝ (N : ℕ)).eval x * (T ℝ (N : ℕ)).eval x := by
    ext x
    simp [sq]
  rw [hsq]
  exact integral_T_real_mul_self_measureT_of_ne_zero hN0

/-- **Degree-$2N$ quadrature sharpness witness**: for every $N \ge 1$, the polynomial $p = T_N^2$
has degree $2N$, its Gauss--Lobatto--Chebyshev quadrature sum equals $\pi$, and its continuous
`measureT`-integral equals $\pi / 2$, so the degree bound $2N - 1$ in
`integral_eval_eq_sum_clenshawCurtisNode` is sharp. -/
theorem sum_eval_T_sq_clenshawCurtisNode_ne_integral {N : ℕ} (hN : 1 ≤ N) :
    (∑ h : Fin (N + 1), (T ℝ N ^ 2).eval (clenshawCurtisNode N h) * lobattoQuadWeight N h) ≠
      ∫ x, (T ℝ N ^ 2).eval x ∂measureT := by
  rw [sum_eval_T_sq_clenshawCurtisNode hN, integral_eval_T_sq_measureT hN]
  linarith [Real.pi_pos]

end PaperLib.Polynomial.Chebyshev

end
