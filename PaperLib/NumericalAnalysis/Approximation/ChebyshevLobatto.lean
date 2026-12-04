module

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Lagrange

import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev–Lobatto Discrete Orthogonality, Least Squares, and Lebesgue Constant

This module develops the discrete Chebyshev–Lobatto (Clenshaw–Curtis) orthogonality relations,
discrete Chebyshev–Vandermonde Gram matrix identities, exact nodal interpolation and weighted
least-squares polynomial projection on $[-1, 1]$, and the sharp Rivlin–Ehlich–Zeller upper bound
$\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log n + 1$ on the Chebyshev–Lobatto Lebesgue constant.

## Main declarations

* `Polynomial.Chebyshev.chebyshevLobattoWeight`: the $(N + 1)$-point trapezoidal weights
  $w_0 = w_N = \tfrac{1}{2}$ and $w_i = 1$ for $0 < i < N$.
* `Polynomial.Chebyshev.chebyshevLobattoNormFactor`: the discrete Chebyshev–Lobatto squared norms
  $d_0 = d_N = N$ and $d_j = N / 2$ for $0 < j < N$.
* `Polynomial.Chebyshev.chebyshevLobattoVandermonde`: the $(N + 1) \times (n + 1)$ Chebyshev–Lobatto
  Vandermonde matrix $V_{i, j} = T_j(\cos(i\pi / N))$.
* `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`: discrete Chebyshev–Lobatto interpolation
  coefficients $c_j = d_j^{-1} \sum_{i=0}^N w_i T_j(x_i) y_i$.
* `Polynomial.Chebyshev.sum_chebyshevLobattoWeight_mul_eval_T`,
  `Polynomial.Chebyshev.chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self`,
  `Polynomial.Chebyshev.chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self`:
  discrete Chebyshev–Lobatto orthogonality and diagonal Gram matrix identities for $N \ge 1$.
* `Polynomial.Chebyshev.chebyshevLobattoVandermonde_mulVec_interpCoeff`,
  `Polynomial.Chebyshev.eq_chebyshevLobattoInterpCoeff_of_mulVec_eq`,
  `Polynomial.Chebyshev.weightedLS_chebyshevLobatto_sub_eq`: exact Chebyshev–Lobatto nodal
  interpolation, uniqueness, and Pythagorean weighted least-squares decomposition.
* `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_zero`,
  `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_of_pos`,
  `Polynomial.Chebyshev.lebesgueConstant_clenshawCurtisNode_le_add_one`: exact value
  $\Lambda_0^{\mathrm{CC}} = 1$ and the sharp Rivlin–Ehlich–Zeller upper bounds
  $\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log n + 1$ ($n \ge 1$) and
  $\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log(n + 1) + 1$ ($n \in \mathbb{N}$).
-/

public section

open scoped Matrix Polynomial Real

namespace Polynomial.Chebyshev

/-! ### Discrete Chebyshev–Lobatto weights, Vandermonde matrices, and coefficients -/

/-- The $(N + 1)$-point Chebyshev–Lobatto (Clenshaw–Curtis) discrete quadrature weights
$w_0 = w_N = \tfrac{1}{2}$ and $w_i = 1$ for $0 < i < N$. -/
noncomputable def chebyshevLobattoWeight (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  if i = 0 ∨ i = Fin.last N then 1 / 2 else 1

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoWeight`. -/
theorem chebyshevLobattoWeight_def (N : ℕ) (i : Fin (N + 1)) :
    chebyshevLobattoWeight N i = if i = 0 ∨ i = Fin.last N then 1 / 2 else 1 := by
  rfl

/-- At the zeroth node, `chebyshevLobattoWeight N 0 = 1 / 2`. -/
@[simp, grind =]
theorem chebyshevLobattoWeight_zero (N : ℕ) : chebyshevLobattoWeight N 0 = 1 / 2 := by
  simp [chebyshevLobattoWeight_def]

/-- At the final node, `chebyshevLobattoWeight N (Fin.last N) = 1 / 2`. -/
@[simp, grind =]
theorem chebyshevLobattoWeight_last (N : ℕ) : chebyshevLobattoWeight N (Fin.last N) = 1 / 2 := by
  simp [chebyshevLobattoWeight_def]

/-- At any interior node `i ≠ 0` and `i ≠ Fin.last N`, `chebyshevLobattoWeight N i = 1`. -/
theorem chebyshevLobattoWeight_of_ne {N : ℕ} {i : Fin (N + 1)} (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last N) : chebyshevLobattoWeight N i = 1 := by
  simp [chebyshevLobattoWeight_def, hi0, hil]

/-- Every Chebyshev–Lobatto weight is strictly positive. -/
theorem chebyshevLobattoWeight_pos (N : ℕ) (i : Fin (N + 1)) :
    0 < chebyshevLobattoWeight N i := by
  rw [chebyshevLobattoWeight_def]
  split_ifs <;> positivity

/-- The discrete Chebyshev–Lobatto squared-norm normalization factors
$d_0 = d_N = N$ and $d_j = N / 2$ for $0 < j < N$. -/
noncomputable def chebyshevLobattoNormFactor (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j = 0 ∨ j = Fin.last N then (N : ℝ) else (N : ℝ) / 2

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoNormFactor`. -/
theorem chebyshevLobattoNormFactor_def (N : ℕ) (j : Fin (N + 1)) :
    chebyshevLobattoNormFactor N j = if j = 0 ∨ j = Fin.last N then (N : ℝ) else (N : ℝ) / 2 := by
  rfl

/-- At degree `0`, `chebyshevLobattoNormFactor N 0 = N`. -/
@[simp, grind =]
theorem chebyshevLobattoNormFactor_zero (N : ℕ) :
    chebyshevLobattoNormFactor N 0 = (N : ℝ) := by
  simp [chebyshevLobattoNormFactor_def]

/-- At top degree `Fin.last N`, `chebyshevLobattoNormFactor N (Fin.last N) = N`. -/
@[simp, grind =]
theorem chebyshevLobattoNormFactor_last (N : ℕ) :
    chebyshevLobattoNormFactor N (Fin.last N) = (N : ℝ) := by
  simp [chebyshevLobattoNormFactor_def]

/-- At any interior degree `j ≠ 0` and `j ≠ Fin.last N`,
`chebyshevLobattoNormFactor N j = N / 2`. -/
theorem chebyshevLobattoNormFactor_of_ne {N : ℕ} {j : Fin (N + 1)} (hj0 : j ≠ 0)
    (hjl : j ≠ Fin.last N) : chebyshevLobattoNormFactor N j = (N : ℝ) / 2 := by
  simp [chebyshevLobattoNormFactor_def, hj0, hjl]

/-- For `1 ≤ N`, every Chebyshev–Lobatto normalization factor is strictly positive. -/
theorem chebyshevLobattoNormFactor_pos {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 1)) :
    0 < chebyshevLobattoNormFactor N j := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [chebyshevLobattoNormFactor_def]
  split_ifs <;> positivity

/-- The $(N + 1) \times (n + 1)$ Chebyshev–Lobatto Vandermonde matrix with $(i, j)$-entry
$T_j(\cos(i\pi / N))$. -/
noncomputable def chebyshevLobattoVandermonde (N n : ℕ) :
    Matrix (Fin (N + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (i : Fin (N + 1)) (j : Fin (n + 1)) ↦
    (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i)

/-- Definitional matrix formula for `Polynomial.Chebyshev.chebyshevLobattoVandermonde`. -/
theorem chebyshevLobattoVandermonde_def (N n : ℕ) :
    chebyshevLobattoVandermonde N n =
      Matrix.of fun (i : Fin (N + 1)) (j : Fin (n + 1)) ↦
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) := by
  rfl

/-- Entrywise evaluation of `Polynomial.Chebyshev.chebyshevLobattoVandermonde`. -/
@[simp, grind =]
theorem chebyshevLobattoVandermonde_apply (N n : ℕ) (i : Fin (N + 1)) (j : Fin (n + 1)) :
    chebyshevLobattoVandermonde N n i j = (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) := by
  rfl

/-- The discrete Chebyshev–Lobatto expansion coefficients
$c_j = d_j^{-1} \sum_{i=0}^N w_i T_j(x_i) y_i$ associated with nodal values
`y : Fin (N + 1) → ℝ`. -/
noncomputable def chebyshevLobattoInterpCoeff (N : ℕ) (y : Fin (N + 1) → ℝ) :
    Fin (N + 1) → ℝ :=
  fun j ↦ (1 / chebyshevLobattoNormFactor N j) *
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
      (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i

/-- Definitional formula for `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`. -/
theorem chebyshevLobattoInterpCoeff_def (N : ℕ) (y : Fin (N + 1) → ℝ) :
    chebyshevLobattoInterpCoeff N y =
      fun j ↦ (1 / chebyshevLobattoNormFactor N j) *
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i := by
  rfl

/-- Coordinate evaluation of `Polynomial.Chebyshev.chebyshevLobattoInterpCoeff`. -/
@[simp, grind =]
theorem chebyshevLobattoInterpCoeff_apply (N : ℕ) (y : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    chebyshevLobattoInterpCoeff N y j =
      (1 / chebyshevLobattoNormFactor N j) *
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * y i := by
  rfl

/-! ### Discrete Chebyshev–Lobatto orthogonality and weighted least squares -/

private lemma chebyshevLobattoWeight_eq_nat (n : ℕ) (k : Fin (n + 1)) :
    chebyshevLobattoWeight n k = if k.1 = 0 ∨ k.1 = n then 1 / 2 else 1 := by
  rw [chebyshevLobattoWeight_def]
  have hiff : (k = 0 ∨ k = Fin.last n) ↔ (k.1 = 0 ∨ k.1 = n) :=
    ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Fin.val h)) (fun h ↦ Or.inr (congrArg Fin.val h)),
     fun h ↦ h.elim (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))⟩
  by_cases h : k = 0 ∨ k = Fin.last n
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hiff.mp h) hn)]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h),
      ite_eq_right_iff.mpr (fun hy ↦ absurd (hiff.mpr hy) h)]

private noncomputable def trapCosSum (N : ℕ) (m : ℤ) : ℝ :=
  ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
    Real.cos ((m : ℝ) * (i : ℝ) * Real.pi / (N : ℝ))

private lemma two_mul_trapCosSum_eq_sum_range {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    2 * trapCosSum N m =
      ∑ r ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f : ℕ → ℝ := fun r ↦ Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ))
  change 2 * trapCosSum N m = ∑ r ∈ Finset.range (2 * N), f r
  have h1 : ∑ r ∈ Finset.range (2 * N), f r =
      (∑ i ∈ Finset.range N, f i) + ∑ i ∈ Finset.range N, f (N + i) := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add]
  have h2 : ∑ i ∈ Finset.range N, f (N + i) = f N + ∑ i ∈ Finset.Ico 1 N, f i := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN,
      Finset.sum_insert (by simp), Nat.zero_add, add_zero]
    refine congrArg (f N + ·) (Finset.sum_bij (fun i _ ↦ N - i)
      (fun i hi ↦ by simp only [Finset.mem_Ico] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun k hk ↦ ⟨N - k, by simp only [Finset.mem_Ico] at hk ⊢; omega,
        by simp only [Finset.mem_Ico] at hk; omega⟩)
      fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; dsimp [f]
    rw [show (m : ℝ) * ((N + i : ℕ) : ℝ) * Real.pi / (N : ℝ) =
        (m : ℝ) * (2 * Real.pi) - (m : ℝ) * ((N - i : ℕ) : ℝ) * Real.pi / (N : ℝ) by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]; field_simp [hNR]; ring,
      Real.cos_int_mul_two_pi_sub]
  have h3 : ∑ i ∈ Finset.range N, f i = f 0 + ∑ i ∈ Finset.Ico 1 N, f i := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN,
      Finset.sum_insert (by simp), Nat.zero_add]
  have h4 : trapCosSum N m = (1 / 2) * f 0 + (∑ i ∈ Finset.Ico 1 N, f i) + (1 / 2) * f N := by
    have hbij : trapCosSum N m = ∑ r ∈ Finset.range (N + 1),
        (if r = 0 ∨ r = N then (1 / 2 : ℝ) else 1) * f r :=
      Finset.sum_bij (fun (i : Fin (N + 1)) _ ↦ i.1)
        (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩)
        fun i _ ↦ by dsimp [f]; rw [chebyshevLobattoWeight_eq_nat]
    rw [hbij, Finset.sum_range_succ, Finset.range_eq_Ico,
      ← Finset.insert_Ico_add_one_left_eq_Ico hN, Finset.sum_insert (by simp), Nat.zero_add,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]
    congr 2
    exact Finset.sum_congr rfl fun x hx ↦ by
      simp only [Finset.mem_Ico] at hx; rw [ite_eq_right_iff.mpr (by omega), one_mul]
  rw [h1, h2, h3, h4]; ring

private lemma trapCosSum_eq_ite {N : ℕ} (hN : 1 ≤ N) (m : ℤ) :
    trapCosSum N m = if (2 * (N : ℤ)) ∣ m then (N : ℝ) else 0 := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hm : (2 * (N : ℤ)) ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]; obtain ⟨q, rfl⟩ := hm
    have hsum : 2 * trapCosSum N (2 * (N : ℤ) * q) = 2 * (N : ℝ) := by
      rw [two_mul_trapCosSum_eq_sum_range hN]
      have hterm : ∀ r ∈ Finset.range (2 * N),
          Real.cos (((2 * (N : ℤ) * q : ℤ) : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) = 1 := fun r _ ↦ by
        rw [show (((2 * (N : ℤ) * q : ℤ) : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) =
            ((q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hNR],
          Real.cos_int_mul_two_pi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    let θ : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1; rw [Complex.exp_eq_one_iff] at hζ1; obtain ⟨q, hq⟩ := hζ1
      have hθ_im : θ = (q : ℝ) * (2 * Real.pi) := by simpa [θ] using congrArg Complex.im hq
      have hdiv : (m : ℝ) / (N : ℝ) = 2 * (q : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero (by dsimp [θ] at hθ_im; ring_nf at hθ_im ⊢; linarith)
      have hmR : (m : ℝ) = ((2 * (N : ℤ) * q : ℤ) : ℝ) := by
        push_cast; rw [div_eq_iff hNR] at hdiv; linarith
      exact hm ⟨q, Int.cast_injective hmR⟩
    have hζ_pow : ζ ^ (2 * N) = 1 := by
      dsimp [ζ, θ]; rw [← Complex.exp_nat_mul]
      have hNC : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNR
      have hang : ((2 * N : ℕ) : ℂ) * ((((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNC]; exact mul_div_cancel_left₀ (m : ℂ) hNC
      rw [hang, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : ∑ r ∈ Finset.range (2 * N), ζ ^ r = 0 := by
      rw [geom_sum_eq hζ_ne (2 * N), hζ_pow, sub_self, zero_div]
    have hre : (∑ r ∈ Finset.range (2 * N), ζ ^ r).re =
        ∑ r ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ)) := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [ζ, θ]; rw [← Complex.exp_nat_mul]
      have harg : ((r : ℕ) : ℂ) * ((((m : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((m : ℝ) * (r : ℝ) * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    have hsum0 : 2 * trapCosSum N m = 0 := by
      rw [two_mul_trapCosSum_eq_sum_range hN, ← hre, hgeom, Complex.zero_re]
    linarith

/-- **Discrete Chebyshev–Lobatto orthogonality**: for $N \ge 1$ and $0 \le j, k \le N$,
$$\sum_{i=0}^N w_i T_j(x_i) T_k(x_i) = \delta_{j, k}\, d_j,$$
where $w_0 = w_N = \tfrac{1}{2}$, $w_i = 1$ ($0 < i < N$), $d_0 = d_N = N$, and
$d_j = N / 2$ ($0 < j < N$). -/
theorem sum_chebyshevLobattoWeight_mul_eval_T {N : ℕ} (hN : 1 ≤ N) (j k : Fin (N + 1)) :
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) *
        (T ℝ (k : ℕ)).eval (clenshawCurtisNode N i) =
      if j = k then chebyshevLobattoNormFactor N j else 0 := by
  have hprod : 2 * ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
      (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) *
      (T ℝ (k : ℕ)).eval (clenshawCurtisNode N i) =
      trapCosSum N ((j : ℤ) - (k : ℤ)) + trapCosSum N ((j : ℤ) + (k : ℤ)) := by
    rw [trapCosSum, trapCosSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [clenshawCurtisNode_eq_cos, T_real_cos, T_real_cos]
    have h2 := Real.two_mul_cos_mul_cos
      (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))
      (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))
    rw [show (((j : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) -
          (((k : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) =
          (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * (i : ℝ) * Real.pi / (N : ℝ) by push_cast; ring,
        show (((j : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) +
          (((k : ℕ) : ℤ) : ℝ) * ((i : ℝ) * Real.pi / (N : ℝ)) =
          (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * (i : ℝ) * Real.pi / (N : ℝ) by push_cast; ring] at h2
    calc 2 * (chebyshevLobattoWeight N i *
            Real.cos (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))) *
            Real.cos (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))))
        = chebyshevLobattoWeight N i *
            (2 * Real.cos (((j : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ))) *
              Real.cos (((k : ℕ) : ℤ) * ((i : ℝ) * Real.pi / (N : ℝ)))) := by ring
      _ = _ := by rw [h2]; ring
  rw [trapCosSum_eq_ite hN, trapCosSum_eq_ite hN] at hprod
  have hsub_div : (2 * (N : ℤ)) ∣ ((j : ℤ) - (k : ℤ)) ↔ j = k := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hj : (0 : ℤ) ≤ j.1 ∧ (j.1 : ℤ) ≤ N := ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
    have hk : (0 : ℤ) ≤ k.1 ∧ (k.1 : ℤ) ≤ N := ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
    have hq0 : q = 0 := by nlinarith
    subst hq0; ext; omega
  have hadd_div : (2 * (N : ℤ)) ∣ ((j : ℤ) + (k : ℤ)) ↔
      (j = 0 ∧ k = 0) ∨ (j = Fin.last N ∧ k = Fin.last N) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hj : (0 : ℤ) ≤ j.1 ∧ (j.1 : ℤ) ≤ N := ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
      have hk : (0 : ℤ) ≤ k.1 ∧ (k.1 : ℤ) ≤ N := ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (by omega)⟩
      have hq_range : q = 0 ∨ q = 1 := by
        have : 0 ≤ q := by nlinarith
        have : q ≤ 1 := by nlinarith
        omega
      rcases hq_range with rfl | rfl
      · left; constructor <;> (ext; simp only [Fin.val_zero]; omega)
      · right; constructor <;> (ext; simp only [Fin.val_last]; omega)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · exact ⟨1, by simp [Fin.last]; ring⟩
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, sub_self, dvd_zero] at hprod ⊢
    by_cases hbd : j = 0 ∨ j = Fin.last N
    · have h2 : (2 * (N : ℤ)) ∣ ((j : ℤ) + (j : ℤ)) :=
        hadd_div.mpr (by rcases hbd with rfl | rfl <;> simp)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hprod
      rw [chebyshevLobattoNormFactor_def, ite_eq_left_iff.mpr fun h ↦ absurd hbd h]; linarith
    · have h2 : ¬ ((2 * (N : ℤ)) ∣ ((j : ℤ) + (j : ℤ))) := by
        rw [hadd_div]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact hbd (by simp)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hprod
      rw [chebyshevLobattoNormFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hbd]; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hsub_div.mp h) hjk,
      ite_eq_right_iff.mpr fun h ↦ by
        rcases hadd_div.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hjk] at hprod
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]; linarith

/-- **Full-square Chebyshev–Lobatto Vandermonde Gram identity**: for $N \ge 1$,
$$V_{N, N}^{\mathsf{T}} \mathrm{diag}(w) V_{N, N} = \mathrm{diag}(d).$$ -/
theorem chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self {N : ℕ} (hN : 1 ≤ N) :
    (chebyshevLobattoVandermonde N N)ᵀ * Matrix.diagonal (chebyshevLobattoWeight N) *
        chebyshevLobattoVandermonde N N =
      Matrix.diagonal (chebyshevLobattoNormFactor N) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    chebyshevLobattoVandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [show ∑ x : Fin (N + 1), (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        chebyshevLobattoWeight N x * (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) =
      ∑ x : Fin (N + 1), chebyshevLobattoWeight N x *
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact sum_chebyshevLobattoWeight_mul_eval_T hN j k

/-- **Rectangular truncated Chebyshev–Lobatto Vandermonde Gram identity**: for $1 \le N$ and
$n < N$,
$$V_{N, n}^{\mathsf{T}} \mathrm{diag}(w) V_{N, n}
  = \mathrm{diag}(N, N/2, \dots, N/2).$$ -/
theorem chebyshevLobattoVandermonde_trunc_transpose_mul_diagonal_mul_self
    {N n : ℕ} (hN : 1 ≤ N) (hn : n < N) :
    (chebyshevLobattoVandermonde N n)ᵀ * Matrix.diagonal (chebyshevLobattoWeight N) *
        chebyshevLobattoVandermonde N n =
      Matrix.diagonal (fun j : Fin (n + 1) ↦ if j = 0 then (N : ℝ) else (N : ℝ) / 2) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    chebyshevLobattoVandermonde_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  let j' : Fin (N + 1) := ⟨j.1, by omega⟩
  let k' : Fin (N + 1) := ⟨k.1, by omega⟩
  rw [show ∑ x : Fin (N + 1), (T ℝ (j : ℕ)).eval (clenshawCurtisNode N x) *
        chebyshevLobattoWeight N x * (T ℝ (k : ℕ)).eval (clenshawCurtisNode N x) =
      ∑ x : Fin (N + 1), chebyshevLobattoWeight N x *
        (T ℝ (j' : ℕ)).eval (clenshawCurtisNode N x) *
        (T ℝ (k' : ℕ)).eval (clenshawCurtisNode N x) from
      Finset.sum_congr rfl fun _ _ ↦ by dsimp [j', k']; ring,
    sum_chebyshevLobattoWeight_mul_eval_T hN j' k']
  have hj'_last : j' ≠ Fin.last N := fun h ↦ by
    have := congrArg (fun x : Fin (N + 1) ↦ x.1) h; simp [j', Fin.last] at this; omega
  have hj'_zero : j' = 0 ↔ j = 0 :=
    ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.1) h), fun h ↦ by subst h; rfl⟩
  have hjk' : j' = k' ↔ j = k :=
    ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.1) h), fun h ↦ by subst h; rfl⟩
  by_cases hjk : j = k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hjk'.mpr hjk) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hjk h, chebyshevLobattoNormFactor_def]
    by_cases hj0 : j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (hj'_zero.mpr hj0)) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
    · rw [ite_eq_right_iff.mpr fun h ↦
          absurd h (by rw [hj'_zero]; exact not_or.mpr ⟨hj0, hj'_last⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hjk'.mp h) hjk,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjk]

private lemma diagonal_normFactor_mulVec_interpCoeff {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (N + 1) → ℝ) :
    Matrix.diagonal (chebyshevLobattoNormFactor N) *ᵥ chebyshevLobattoInterpCoeff N y =
      (chebyshevLobattoVandermonde N N)ᵀ *ᵥ
        (Matrix.diagonal (chebyshevLobattoWeight N) *ᵥ y) := by
  ext j
  rw [Matrix.mulVec_diagonal, chebyshevLobattoInterpCoeff_apply, ← mul_assoc,
    mul_one_div_cancel (chebyshevLobattoNormFactor_pos hN j).ne', one_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chebyshevLobattoVandermonde_apply,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact discrete Chebyshev–Lobatto nodal interpolation**: for $N \ge 1$ and any nodal vector
$y \in \mathbb{R}^{N+1}$, the discrete Chebyshev coefficients $c = \text{interpCoeff}(N, y)$
satisfy $V_{N, N} c = y$. -/
theorem chebyshevLobattoVandermonde_mulVec_interpCoeff {N : ℕ} (hN : 1 ≤ N)
    (y : Fin (N + 1) → ℝ) :
    chebyshevLobattoVandermonde N N *ᵥ chebyshevLobattoInterpCoeff N y = y := by
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  set Dinv := Matrix.diagonal (fun j : Fin (N + 1) ↦ (chebyshevLobattoNormFactor N j)⁻¹)
  set c := chebyshevLobattoInterpCoeff N y
  have hgram := chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN
  have hnorm : Vᵀ *ᵥ (W *ᵥ (V *ᵥ c - y)) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub,
      show Vᵀ *ᵥ (W *ᵥ (V *ᵥ c)) = (Vᵀ * W * V) *ᵥ c by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec],
      hgram, diagonal_normFactor_mulVec_interpCoeff hN y, sub_self]
  have hleft_inv : (Dinv * Vᵀ * W) * V = 1 := by
    have hD : Dinv * D = 1 := by
      ext j k; simp only [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases hjk : j = k
      · subst hjk; simp [(chebyshevLobattoNormFactor_pos hN j).ne']
      · simp [hjk]
    calc (Dinv * Vᵀ * W) * V = Dinv * (Vᵀ * W * V) := by simp only [Matrix.mul_assoc]
      _ = Dinv * D := by rw [hgram]
      _ = 1 := hD
  have hdiff0 : V *ᵥ c - y = 0 := by
    calc V *ᵥ c - y = (V * (Dinv * Vᵀ * W)) *ᵥ (V *ᵥ c - y) := by
          rw [mul_eq_one_comm.mp hleft_inv, Matrix.one_mulVec]
      _ = V *ᵥ (Dinv *ᵥ (Vᵀ *ᵥ (W *ᵥ (V *ᵥ c - y)))) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hnorm, Matrix.mulVec_zero, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hdiff0

/-- **Uniqueness of discrete Chebyshev–Lobatto interpolation coefficients**: if $N \ge 1$ and
$V_{N, N} c = y$, then $c = \text{interpCoeff}(N, y)$. -/
theorem eq_chebyshevLobattoInterpCoeff_of_mulVec_eq {N : ℕ} (hN : 1 ≤ N)
    {c y : Fin (N + 1) → ℝ} (hc : chebyshevLobattoVandermonde N N *ᵥ c = y) :
    c = chebyshevLobattoInterpCoeff N y := by
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  have hDc : D *ᵥ c = D *ᵥ chebyshevLobattoInterpCoeff N y := by
    calc D *ᵥ c = (Vᵀ * W * V) *ᵥ c := by
          rw [chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN]
      _ = Vᵀ *ᵥ (W *ᵥ (V *ᵥ c)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = Vᵀ *ᵥ (W *ᵥ y) := by rw [hc]
      _ = D *ᵥ chebyshevLobattoInterpCoeff N y :=
          (diagonal_normFactor_mulVec_interpCoeff hN y).symm
  ext j
  have hj := congrFun hDc j
  simp only [D, Matrix.mulVec_diagonal] at hj
  exact mul_left_cancel₀ (chebyshevLobattoNormFactor_pos hN j).ne' hj

/-- **Pythagorean decomposition for weighted discrete Chebyshev–Lobatto least squares**: for
$1 \le N$, $n \le N$, $y \in \mathbb{R}^{N+1}$, and $u \in \mathbb{R}^{n+1}$, letting
$u^*_j = c_j$ ($0 \le j \le n$) be the degree-$n$ truncation of
$c = \text{interpCoeff}(N, y)$,
$$\sum_{i=0}^N w_i \bigl((V_{N, n} u)_i - y_i\bigr)^2
  = \sum_{i=0}^N w_i \bigl((V_{N, n} u^*)_i - y_i\bigr)^2
    + \sum_{j=0}^n d_j (u_j - u^*_j)^2,$$
so $u^*$ is the unique weighted least-squares minimizer. -/
theorem weightedLS_chebyshevLobatto_sub_eq {N n : ℕ} (hN : 1 ≤ N) (hn : n ≤ N)
    (y : Fin (N + 1) → ℝ) (u : Fin (n + 1) → ℝ) :
    let uStar : Fin (n + 1) → ℝ :=
      fun j ↦ chebyshevLobattoInterpCoeff N y ⟨j.1, by omega⟩
    ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        ((chebyshevLobattoVandermonde N n *ᵥ u) i - y i) ^ 2 =
      (∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
        ((chebyshevLobattoVandermonde N n *ᵥ uStar) i - y i) ^ 2) +
      ∑ j : Fin (n + 1),
        chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ * (u j - uStar j) ^ 2 := by
  intro uStar
  set V := chebyshevLobattoVandermonde N N
  set W := Matrix.diagonal (chebyshevLobattoWeight N)
  set D := Matrix.diagonal (chebyshevLobattoNormFactor N)
  set c := chebyshevLobattoInterpCoeff N y
  have hparseval : ∀ d : Fin (N + 1) → ℝ,
      ∑ i : Fin (N + 1), chebyshevLobattoWeight N i * ((V *ᵥ d) i) ^ 2 =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (d j) ^ 2 := by
    intro d
    have hmat : d ⬝ᵥ ((Vᵀ * W * V) *ᵥ d) = d ⬝ᵥ (D *ᵥ d) := by
      rw [chebyshevLobattoVandermonde_transpose_mul_diagonal_mul_self hN]
    have hlhs : d ⬝ᵥ ((Vᵀ * W * V) *ᵥ d) =
        ∑ i : Fin (N + 1), chebyshevLobattoWeight N i * ((V *ᵥ d) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec d Vᵀ (W *ᵥ (V *ᵥ d)), Matrix.vecMul_transpose]
      simp only [W, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : d ⬝ᵥ (D *ᵥ d) =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (d j) ^ 2 := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hlhs, ← hrhs, hmat]
  let extVec : (Fin (n + 1) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun v j ↦ if hj : j.1 < n + 1 then v ⟨j.1, hj⟩ else 0
  have hext_mul : ∀ v : Fin (n + 1) → ℝ,
      chebyshevLobattoVandermonde N n *ᵥ v = V *ᵥ extVec v := by
    intro v; ext i
    simp only [Matrix.mulVec, dotProduct, chebyshevLobattoVandermonde_apply, V]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < n + 1)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.1 < n + 1),
        (T ℝ (j : ℕ)).eval (clenshawCurtisNode N i) * extVec v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp [extVec]; rw [dite_eq_right (Finset.mem_filter.mp hj).2, mul_zero]
    rw [htail, add_zero]
    exact Finset.sum_bij (fun (j : Fin (n + 1)) _ ↦ (⟨j.1, by omega⟩ : Fin (N + 1)))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (N + 1) ↦ x.1) h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun j _ ↦ by dsimp [extVec]; rw [ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]
  have hres : ∀ v : Fin (n + 1) → ℝ,
      ∑ i : Fin (N + 1), chebyshevLobattoWeight N i *
          ((chebyshevLobattoVandermonde N n *ᵥ v) i - y i) ^ 2 =
        ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (extVec v j - c j) ^ 2 := by
    intro v
    have hdiff : (chebyshevLobattoVandermonde N n *ᵥ v) - y = V *ᵥ (extVec v - c) := by
      rw [hext_mul v, Matrix.mulVec_sub, chebyshevLobattoVandermonde_mulVec_interpCoeff hN y]
    simp_rw [show ∀ i, (chebyshevLobattoVandermonde N n *ᵥ v) i - y i =
      (V *ᵥ (extVec v - c)) i from fun i ↦ congrFun hdiff i]
    exact hparseval (extVec v - c)
  have hsplit : ∀ v : Fin (n + 1) → ℝ,
      ∑ j : Fin (N + 1), chebyshevLobattoNormFactor N j * (extVec v j - c j) ^ 2 =
        (∑ j : Fin (n + 1), chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ *
          (v j - c ⟨j.1, by omega⟩) ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ ¬ j.1 < n + 1),
          chebyshevLobattoNormFactor N j * (c j) ^ 2 := by
    intro v
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (N + 1) ↦ j.1 < n + 1)]
    refine congrArg₂ (· + ·)
      (Finset.sum_bij
        (fun (j : Fin (N + 1)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (n + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin (n + 1) ↦ x.1) h))
        (fun (j : Fin (n + 1)) _ ↦ ⟨⟨j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        fun j hj ↦ by dsimp [extVec]; rw [dite_eq_left (Finset.mem_filter.mp hj).2])
      (Finset.sum_congr rfl fun j hj ↦ by
        dsimp [extVec]; rw [dite_eq_right (Finset.mem_filter.mp hj).2]; ring)
  linarith only [hres u, hres uStar, hsplit u, hsplit uStar,
    show ∑ j : Fin (n + 1),
      chebyshevLobattoNormFactor N ⟨j.1, by omega⟩ * (uStar j - c ⟨j.1, by omega⟩) ^ 2 = 0 from
      Finset.sum_eq_zero fun j _ ↦ by dsimp [uStar, c]; ring]

/-! ### Sharp Rivlin–Ehlich–Zeller Chebyshev–Lobatto Lebesgue constant bound -/

/-- For $n = 0$, the single Chebyshev–Lobatto node $x_0 = 1$ has Lebesgue constant $1$. -/
theorem lebesgueConstant_clenshawCurtisNode_zero :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode 0) = 1 := by
  refine le_antisymm ?_ (Lagrange.one_le_lebesgueConstant (clenshawCurtisNode_mem_Icc 0)
    (injective_clenshawCurtisNode 0))
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
  rw [Lagrange.lebesgueFunction_apply, Real.norm_eq_abs,
    show (Finset.univ : Finset (Fin 1)) = {0} by decide, Finset.sum_singleton,
    Lagrange.basis_singleton]
  simp

private lemma lebesgueFunction_clenshawCurtisNode_one (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode 1) t = 1 := by
  rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1),
    Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Lagrange.basisDivisor, clenshawCurtisNode_eq_cos, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, div_one, Real.cos_zero, Real.cos_pi,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have ht1 : -1 ≤ t.1 := t.2.1; have ht2 : t.1 ≤ 1 := t.2.2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

private lemma eval_basis_clenshawCurtisNode_two (k : Fin 3) (x : ℝ) :
    (Lagrange.basis Finset.univ (clenshawCurtisNode 2) k).eval x =
      if k = 0 then x * (x + 1) / 2
      else if k = 1 then 1 - x ^ 2
      else x * (x - 1) / 2 := by
  have hx0 : clenshawCurtisNode 2 0 = 1 := clenshawCurtisNode_zero 2
  have hx1 : clenshawCurtisNode 2 1 = 0 := by
    rw [clenshawCurtisNode_eq_cos]; simp [Real.cos_pi_div_two]
  have hx2 : clenshawCurtisNode 2 2 = -1 := by
    rw [clenshawCurtisNode_eq_cos, show ((2 : Fin 3) : ℝ) * Real.pi / (2 : ℕ) = Real.pi by simp,
      Real.cos_pi]
  let q : ℝ[X] :=
    if k = 0 then Polynomial.C (1 / 2 : ℝ) * (Polynomial.X * (Polynomial.X + 1))
    else if k = 1 then 1 - Polynomial.X ^ 2
    else Polynomial.C (1 / 2 : ℝ) * (Polynomial.X * (Polynomial.X - 1))
  have hdeg : q.degree < (Finset.univ : Finset (Fin 3)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat : q.natDegree ≤ 2 := by fin_cases k <;> dsimp [q] <;> compute_degree!
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hnat) (by decide)
  have hq_eq_basis : q = Lagrange.basis Finset.univ (clenshawCurtisNode 2) k := by
    rw [Lagrange.eq_interpolate (injective_clenshawCurtisNode 2).injOn hdeg]
    dsimp [Lagrange.interpolate]; rw [Finset.sum_eq_single k]
    · have hval : q.eval (clenshawCurtisNode 2 k) = 1 := by
        fin_cases k <;> simp [q, hx0, hx1, hx2] <;> norm_num
      rw [hval, Polynomial.C_1, one_mul]
    · intro i _ hik
      have hval : q.eval (clenshawCurtisNode 2 i) = 0 := by
        fin_cases k <;> fin_cases i <;> simp [q, hx0, hx1, hx2] at hik ⊢
      rw [hval, map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [← hq_eq_basis]; fin_cases k <;> simp [q] <;> ring

private lemma lebesgueFunction_clenshawCurtisNode_two (t : Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode 2) t ≤ (2 / Real.pi) * Real.log 2 + 1 := by
  rw [Lagrange.lebesgueFunction_apply, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  change |(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 0).eval t.1| +
    (|(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 1).eval t.1| +
     |(Lagrange.basis Finset.univ (clenshawCurtisNode 2) 2).eval t.1|) ≤ _
  rw [eval_basis_clenshawCurtisNode_two 0 t.1, eval_basis_clenshawCurtisNode_two 1 t.1,
    eval_basis_clenshawCurtisNode_two 2 t.1]
  simp only [↓reduceIte, one_ne_zero, Fin.reduceEq]
  have ht1 : -1 ≤ t.1 := t.2.1; have ht2 : t.1 ≤ 1 := t.2.2
  have hsum_le : |t.1 * (t.1 + 1) / 2| + |1 - t.1 ^ 2| + |t.1 * (t.1 - 1) / 2| ≤ 5 / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by linarith : 0 ≤ t.1 + 1), abs_of_nonneg (by nlinarith : 0 ≤ 1 - t.1 ^ 2),
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonpos (by linarith : t.1 - 1 ≤ 0)]
    have habs_sq : |t.1| ^ 2 = t.1 ^ 2 := sq_abs t.1
    nlinarith [sq_nonneg (|t.1| - 1 / 2)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at h; exact h
  have hpi : Real.pi < 4 := Real.pi_lt_four; have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hfrac : (1 / 4 : ℝ) ≤ (2 / Real.pi) * Real.log 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi_pos]; nlinarith
  linarith

private lemma cot_pi_div_two : Real.cot (Real.pi / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]

private lemma cot_neg (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

private lemma cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

private lemma cot_pos_of_pos_of_lt_half_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) :
    0 < Real.cot x :=
  Real.cot_eq_cos_div_sin x ▸ div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hxpi⟩)
    (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith))

private lemma sin_pi_mul_le_four_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Real.sin (δ * Real.pi) ≤ 4 * δ * (1 - δ) := by
  let t : ℝ := δ - 1 / 2
  by_cases hmid : |t| ≤ 3 / 10
  · have hcos : Real.sin (δ * Real.pi) = 1 - 2 * Real.sin (Real.pi * |t| / 2) ^ 2 := by
      rw [show δ * Real.pi = t * Real.pi + Real.pi / 2 by dsimp [t]; ring,
        Real.sin_add_pi_div_two, ← Real.cos_abs (t * Real.pi), abs_mul,
        abs_of_pos Real.pi_pos, mul_comm |t| Real.pi]
      conv_lhs => rw [show Real.pi * |t| = 2 * (Real.pi * |t| / 2) by ring, Real.cos_two_mul]
      rw [← Real.sin_sq_add_cos_sq (Real.pi * |t| / 2)]; ring
    rw [hcos, show 4 * δ * (1 - δ) = 1 - 4 * t ^ 2 by dsimp [t]; ring]
    suffices hsin_sq : 2 * t ^ 2 ≤ Real.sin (Real.pi * |t| / 2) ^ 2 by linarith
    let u : ℝ := Real.pi * |t| / 2
    by_cases ht0 : t = 0
    · simp [ht0]
    · have hu_pos : 0 < u := by have := abs_pos.mpr ht0; dsimp [u]; positivity
      have hu_lt : u < 1 / 2 := by have := Real.pi_lt_d2; dsimp [u]; nlinarith [abs_nonneg t]
      have hcube := Real.sin_gt_sub_cube hu_pos
      have hu_ge : (23 / 16 : ℝ) * |t| ≤ Real.sin u := by
        have h1 : (23 / 24 : ℝ) * u ≤ u - u ^ 3 / 6 := by nlinarith [sq_nonneg u]
        have := Real.pi_gt_three
        have h2 : (23 / 16 : ℝ) * |t| ≤ (23 / 24 : ℝ) * u := by dsimp [u]; nlinarith [abs_nonneg t]
        linarith
      have hsq := pow_le_pow_left₀ (by positivity) hu_ge 2
      have hnum : 2 * t ^ 2 ≤ ((23 / 16 : ℝ) * |t|) ^ 2 := by
        rw [mul_pow, sq_abs]; nlinarith [sq_nonneg t]
      exact hnum.trans hsq
  · push Not at hmid
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    rcases le_or_gt δ (1 / 2) with hle | hgt
    · have hδ_le : δ ≤ 1 / 5 := by
        dsimp [t] at hmid; rw [abs_of_nonpos (by linarith)] at hmid; linarith
      have hs := Real.sin_le (by positivity : 0 ≤ δ * Real.pi)
      nlinarith
    · have hδ_ge : 4 / 5 ≤ δ := by
        dsimp [t] at hmid; rw [abs_of_pos (by linarith)] at hmid; linarith
      have hs := Real.sin_le (by nlinarith [Real.pi_pos] : 0 ≤ (1 - δ) * Real.pi)
      rw [show Real.sin (δ * Real.pi) = Real.sin ((1 - δ) * Real.pi) by
        rw [show (1 - δ) * Real.pi = Real.pi - δ * Real.pi by ring, Real.sin_pi_sub]]
      nlinarith

private lemma cot_le_inv_sub_third {u : ℝ} (hu0 : 0 < u) (hupi : u ≤ Real.pi / 2) :
    Real.cot u ≤ 1 / u - u / 3 := by
  have hu2 : u < 1.575 := by nlinarith [Real.pi_lt_d2]
  have hsin_pos : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0 (lt_of_le_of_lt hupi (half_lt_self Real.pi_pos))
  have hsin_lb : u - u ^ 3 / 6 ≤ Real.sin u := (Real.sin_gt_sub_cube hu0).le
  have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    have hhalf := Real.sin_gt_sub_cube (by positivity : 0 < u / 2)
    have hsq := pow_le_pow_left₀ (by nlinarith [sq_nonneg u]) hhalf.le 2
    rw [show Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 by
      conv_lhs => rw [show u = 2 * (u / 2) by ring, Real.cos_two_mul]
      rw [← Real.sin_sq_add_cos_sq (u / 2)]; ring]
    nlinarith [sq_nonneg (u ^ 3)]
  have hpoly : 3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) ≤ (3 - u ^ 2) * (u - u ^ 3 / 6) := by
    have hu5 : 0 ≤ u ^ 5 := pow_nonneg hu0.le 5
    linarith [show (3 - u ^ 2) * (u - u ^ 3 / 6) -
      3 * u * (1 - u ^ 2 / 2 + u ^ 4 / 24) = u ^ 5 / 24 by ring]
  have h3u2 : 0 ≤ 3 - u ^ 2 := by nlinarith [sq_nonneg u]
  have hcross : 3 * u * Real.cos u ≤ (3 - u ^ 2) * Real.sin u := by nlinarith
  rw [Real.cot_eq_cos_div_sin, show 1 / u - u / 3 = (3 - u ^ 2) / (3 * u) by field_simp [hu0.ne'],
    div_le_div_iff₀ hsin_pos (by positivity)]; nlinarith [hcross]

private lemma cot_anti_Ioc {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hypi : y ≤ Real.pi / 2) :
    Real.cot y ≤ Real.cot x := by
  have hsinx := Real.sin_pos_of_pos_of_lt_pi hx0
    (lt_of_le_of_lt (hxy.trans hypi) (half_lt_self Real.pi_pos))
  have hsiny := Real.sin_pos_of_pos_of_lt_pi (hx0.trans_le hxy)
    (lt_of_le_of_lt hypi (half_lt_self Real.pi_pos))
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hx0.le (by linarith) hxy
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hypi hxy
  have hcosy_nonneg := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hypi⟩
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_le_div_iff₀ hsiny hsinx]; nlinarith

private lemma inv_sub_half_le_log_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) - 1 / 2) ≤ Real.log (m : ℝ) - Real.log ((m : ℝ) - 1) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  set u : ℝ := 1 / (2 * (m : ℝ) - 1) with hu_def
  have hu_pos : 0 < u := by rw [hu_def]; exact one_div_pos.mpr (by linarith)
  have hu_le : u ≤ 1 / 3 := by rw [hu_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hexp_ub : Real.exp (2 * u) ≤ 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 := by
    have hb := Real.exp_bound (by rw [abs_of_nonneg (by positivity)]; linarith : |2 * u| ≤ 1)
      (by decide : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      Nat.cast_ofNat, abs_of_nonneg (by positivity : 0 ≤ 2 * u)] at hb
    linarith [le_of_abs_le hb]
  have hrat : 1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3 ≤ (m : ℝ) / ((m : ℝ) - 1) := by
    rw [le_div_iff₀ hm1_pos]
    have hu_id : u * (2 * (m : ℝ) - 1) = 1 := by rw [hu_def]; exact one_div_mul_cancel (by linarith)
    have h1 : 2 * u * ((m : ℝ) - 1) = 1 - u := by
      linarith [show 2 * u * ((m : ℝ) - 1) = u * (2 * (m : ℝ) - 1) - u by ring]
    have h2 : 2 * u * (m : ℝ) = 1 + u := by
      linarith [show 2 * u * (m : ℝ) = u * (2 * (m : ℝ) - 1) + u by ring]
    have hpoly : (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (1 - u) ≤ 1 + u := by
      have hu3 : 0 ≤ (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 := by
        nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
      linarith [show (1 + u) - (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (1 - u) =
        (2 / 9) * u ^ 3 + (16 / 9) * u ^ 4 by ring]
    have hmul : 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) ≤
        2 * u * (m : ℝ) := by
      rw [show 2 * u * ((1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * ((m : ℝ) - 1)) =
        (1 + 2 * u + 2 * u ^ 2 + (16 / 9) * u ^ 3) * (2 * u * ((m : ℝ) - 1)) by ring, h1, h2]
      exact hpoly
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlog : 2 * u ≤ Real.log ((m : ℝ) / ((m : ℝ) - 1)) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (hexp_ub.trans hrat)
  rw [Real.log_div (by linarith) hm1_pos.ne'] at hlog
  linarith [show 1 / ((m : ℝ) - 1 / 2) = 2 * u by rw [hu_def]; field_simp]

private lemma sum_inv_add_half_Icc_two_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) ≤ Real.log (n : ℝ) - Real.log 2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), show (k - 1) + 1 = k by omega]
    have hstep := inv_sub_half_le_log_sub (m := k + 1) (by omega)
    rw [← show (1 : ℝ) / ((k : ℝ) + 1 / 2) = 1 / (((k + 1 : ℕ) : ℝ) - 1 / 2) by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring] at hstep; linarith

private lemma sum_odd_nat_range (n : ℕ) :
    ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) = (n : ℝ) ^ 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma abs_eval_basis_clenshawCurtisNode_eq_cot {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n + 1)) {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hne : ∀ i : Fin (n + 1), θ ≠ (i : ℝ) * Real.pi / (n : ℝ)) :
    |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| =
      chebyshevLobattoWeight n k * |Real.sin ((n : ℝ) * θ)| / (2 * (n : ℝ)) *
        |Real.cot ((θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2) +
          Real.cot ((θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2)| := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let θk : ℝ := (k : ℝ) * Real.pi / (n : ℝ)
  have hθk0 : 0 ≤ θk := by dsimp [θk]; positivity
  have hθkpi : θk ≤ Real.pi := by
    dsimp [θk]; rw [div_le_iff₀ hnR]
    have hk_le : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
    nlinarith [Real.pi_pos]
  let α : ℝ := (θ - θk) / 2
  let β : ℝ := (θ + θk) / 2
  have hα_ne : α ≠ 0 := fun h0 ↦ hne k (by dsimp [α, θk] at h0 ⊢; linarith)
  have hα_lt : |α| < Real.pi / 2 := by rw [abs_lt]; constructor <;> dsimp [α] <;> linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < Real.pi := by dsimp [β]; linarith
  have hsinα : Real.sin α ≠ 0 := by
    rcases lt_trichotomy α 0 with hneg | heq0 | hpos
    · have h1 := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -α)
        (by linarith [abs_lt.mp hα_lt])
      rw [Real.sin_neg] at h1; linarith
    · exact absurd heq0 hα_ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [abs_lt.mp hα_lt])).ne'
  have hsinβ : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt).ne'
  have hcos_diff : Real.cos θ - clenshawCurtisNode n k = -2 * Real.sin α * Real.sin β := by
    rw [clenshawCurtisNode_eq_cos, show θ = β + α by dsimp [α, β]; ring,
      show (k : ℝ) * Real.pi / (n : ℝ) = β - α by dsimp [α, β, θk]; ring,
      Real.cos_add, Real.cos_sub]; ring
  have hsin_θ : Real.sin θ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
    rw [show θ = α + β by dsimp [α, β]; ring, Real.sin_add]
  have hmul := mul_eval_basis_clenshawCurtisNode_cos hn k θ
  rw [← chebyshevLobattoWeight_eq_nat, hcos_diff] at hmul
  have hbasis : (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ) =
      (-1 : ℝ) ^ k.1 * chebyshevLobattoWeight n k * Real.sin ((n : ℝ) * θ) / (2 * (n : ℝ)) *
        (Real.cot α + Real.cot β) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      show Real.cos α / Real.sin α + Real.cos β / Real.sin β =
        Real.sin θ / (Real.sin α * Real.sin β) by rw [hsin_θ]; field_simp [hsinα, hsinβ]; ring]
    have hne_prod : -2 * Real.sin α * Real.sin β ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hsinα) hsinβ
    apply mul_left_cancel₀ hne_prod
    rw [hmul]; field_simp [hne_prod, hnR.ne']
  rw [hbasis, abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (chebyshevLobattoWeight_pos n k), abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]

private lemma cot_reindex_left {n j : ℕ} (hn : 3 ≤ n) (h2j : 2 * j ≤ n - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.1 ≤ j),
      chebyshevLobattoWeight n k *
        (Real.cot (((j - k.1 : ℕ) + δ) * Real.pi / (2 * (n : ℝ))) +
         Real.cot (((j + k.1 : ℕ) + δ) * Real.pi / (2 * (n : ℝ)))) ≤
      ∑ r ∈ Finset.range n, Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ)))
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 1 / 2 else 1
  have ha_nonneg : ∀ r < n, 0 ≤ a r := fun r hr ↦ by
    refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hrange_eq : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.1 ≤ j),
      chebyshevLobattoWeight n k * (a (j - k.1) + a (j + k.1)) =
      ∑ k ∈ Finset.Icc 0 j, w k * (a (j - k) + a (j + k)) :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Icc.mp hk).2⟩, rfl⟩)
      fun k _ ↦ by rw [chebyshevLobattoWeight_eq_nat]
  change ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ k.1 ≤ j),
      chebyshevLobattoWeight n k * (a (j - k.1) + a (j + k.1)) ≤ ∑ r ∈ Finset.range n, a r
  rw [hrange_eq]
  by_cases hj0 : j = 0
  · subst hj0; simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, add_zero]
    rw [show w 0 = 1 / 2 by simp [w], show (1 / 2 : ℝ) * (a 0 + a 0) = a 0 by ring]
    exact Finset.single_le_sum (fun r hr ↦ ha_nonneg r (Finset.mem_range.mp hr))
      (Finset.mem_range.mpr (by omega))
  · rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le j),
      Finset.sum_insert (by simp), Nat.zero_add,
      show w 0 * (a (j - 0) + a (j + 0)) = a j by
        rw [show w 0 = 1 / 2 by simp [w], Nat.sub_zero, add_zero]; ring]
    have hmid_le : ∑ k ∈ Finset.Icc 1 j, w k * (a (j - k) + a (j + k)) ≤
        (∑ k ∈ Finset.Icc 1 j, a (j - k)) + ∑ k ∈ Finset.Icc 1 j, a (j + k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact mul_le_of_le_one_left
        (add_nonneg (ha_nonneg (j - k) (by omega)) (ha_nonneg (j + k) (by omega))) (hw_le k)
    have hsub_inj : ∑ k ∈ Finset.Icc 1 j, a (j - k) = ∑ r ∈ Finset.Ico 0 j, a r :=
      Finset.sum_bij (fun k _ ↦ j - k)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun r hr ↦ ⟨j - r, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
    have hadd_inj : ∑ k ∈ Finset.Icc 1 j, a (j + k) =
        ∑ r ∈ Finset.Ico (j + 1) (2 * j + 1), a r :=
      Finset.sum_bij (fun k _ ↦ j + k)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - j, by simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢; omega,
          by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
    have hmerge : (∑ r ∈ Finset.Ico 0 j, a r) + a j +
        (∑ r ∈ Finset.Ico (j + 1) (2 * j + 1), a r) = ∑ r ∈ Finset.range (2 * j + 1), a r := by
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive a (Nat.zero_le j) (by omega : j ≤ 2 * j + 1),
        ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : j < 2 * j + 1),
        Finset.sum_insert (by simp)]; ring
    have hsub_range : ∑ r ∈ Finset.range (2 * j + 1), a r ≤ ∑ r ∈ Finset.range n, a r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 2 * j + 1 ≤ n))
        fun r hr _ ↦ ha_nonneg r (Finset.mem_range.mp hr)
    linarith

private lemma cot_reindex_right {n j : ℕ} (hn : 3 ≤ n) (h2j : 2 * j ≤ n - 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.1 ≤ j),
      chebyshevLobattoWeight n k *
        (Real.cot (((k.1 - j - 1 : ℕ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) +
         if j + k.1 < n then 0 else
           Real.cot (((2 * n - j - k.1 - 1 : ℕ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))) ≤
      ∑ r ∈ Finset.range n, Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let b : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))
  let w : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = n then 1 / 2 else 1
  have hb_nonneg : ∀ r < n, 0 ≤ b r := fun r hr ↦ by
    refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
    nlinarith [Real.pi_pos]
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by dsimp [w]; split_ifs <;> norm_num
  have hrange_eq : ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.1 ≤ j),
      chebyshevLobattoWeight n k * (b (k.1 - j - 1) +
        if j + k.1 < n then 0 else b (2 * n - j - k.1 - 1)) =
      ∑ k ∈ Finset.Ico (j + 1) (n + 1), w k *
        (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) :=
    Finset.sum_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by have := (Finset.mem_filter.mp hk).2; omega, k.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (Finset.mem_Ico.mp hk).1; dsimp; omega⟩, rfl⟩)
      fun k _ ↦ by rw [chebyshevLobattoWeight_eq_nat]
  change ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun k ↦ ¬ k.1 ≤ j),
      chebyshevLobattoWeight n k * (b (k.1 - j - 1) +
        if j + k.1 < n then 0 else b (2 * n - j - k.1 - 1)) ≤ ∑ r ∈ Finset.range n, b r
  rw [hrange_eq, Finset.sum_Ico_succ_top (by omega : j + 1 ≤ n),
    show w n * (b (n - j - 1) + if j + n < n then 0 else b (2 * n - j - n - 1)) =
      b (n - j - 1) by
      rw [show w n = 1 / 2 by simp [w], ite_eq_right_iff.mpr (by omega),
        show 2 * n - j - n - 1 = n - j - 1 by omega]; ring]
  have hmid_le : ∑ k ∈ Finset.Ico (j + 1) n,
      w k * (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) ≤
      (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
      ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) := by
    calc ∑ k ∈ Finset.Ico (j + 1) n,
          w k * (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1))
        ≤ ∑ k ∈ Finset.Ico (j + 1) n,
            (b (k - j - 1) + if j + k < n then 0 else b (2 * n - j - k - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          refine mul_le_of_le_one_left (add_nonneg (hb_nonneg _ (by omega)) ?_) (hw_le k)
          split_ifs with hjk
          · exact le_rfl
          · exact hb_nonneg _ (by omega)
      _ = (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
          ∑ k ∈ Finset.Ico (j + 1) n,
            if j + k < n then 0 else b (2 * n - j - k - 1) := Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1)) +
          ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) := by
          congr 1
          rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left (by omega : j + 1 ≤ n - j))
            fun k hk hnot ↦ by
              simp only [Finset.mem_Ico] at hk hnot; exact ite_eq_left_iff.mpr (by omega)]
          exact Finset.sum_congr rfl fun k hk ↦
            ite_eq_right_iff.mpr fun hlt ↦ by simp only [Finset.mem_Ico] at hk; omega
  have hsub1 : ∑ k ∈ Finset.Ico (j + 1) n, b (k - j - 1) =
      ∑ r ∈ Finset.Ico 0 (n - j - 1), b r :=
    Finset.sum_bij (fun k _ ↦ k - j - 1)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨r + j + 1, by simp only [Finset.mem_Ico] at hr ⊢; omega, by omega⟩)
      fun _ _ ↦ rfl
  have hsub2 : ∑ k ∈ Finset.Ico (n - j) n, b (2 * n - j - k - 1) =
      ∑ r ∈ Finset.Ico (n - j) n, b r :=
    Finset.sum_bij (fun k _ ↦ 2 * n - j - k - 1)
      (fun k hk ↦ by simp only [Finset.mem_Ico] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨2 * n - j - r - 1, by simp only [Finset.mem_Ico] at hr ⊢; omega,
        by simp only [Finset.mem_Ico] at hr; omega⟩) fun _ _ ↦ rfl
  have hmerge : (∑ r ∈ Finset.Ico 0 (n - j - 1), b r) + b (n - j - 1) +
      (∑ r ∈ Finset.Ico (n - j) n, b r) = ∑ r ∈ Finset.range n, b r := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive b (Nat.zero_le (n - j - 1)) (by omega : n - j - 1 ≤ n),
      ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : n - j - 1 < n),
      Finset.sum_insert (by simp), show n - j - 1 + 1 = n - j by omega]; ring
  linarith

private lemma cot_split_bound {n : ℕ} (hn : 3 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sin (δ * Real.pi) / (2 * (n : ℝ)) *
      ∑ r ∈ Finset.range n,
        (Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ))) +
         Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))) ≤
      (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  let a : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + δ) * Real.pi / (2 * (n : ℝ)))
  let b : ℕ → ℝ := fun r ↦ Real.cot (((r : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ)))
  change Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, (a r + b r) ≤ _
  let s : ℝ := Real.sin (δ * Real.pi) / (2 * (n : ℝ))
  have hs_pos : 0 < s := by
    have := Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left hpi hδ1)
    dsimp [s]; positivity
  have hcot_term : ∀ (r : ℕ) (t : ℝ), r < n → 0 < t → t < 1 →
      Real.cot (((r : ℝ) + t) * Real.pi / (2 * (n : ℝ))) ≤
        (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) - ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) := by
    intro r t hr ht0 ht1
    let u : ℝ := ((r : ℝ) + t) * Real.pi / (2 * (n : ℝ))
    have hupi : u ≤ Real.pi / 2 := by
      dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hr1 : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show r + 1 ≤ n by omega)
      nlinarith
    linarith [cot_le_inv_sub_third (by dsimp [u]; positivity : 0 < u) hupi,
      show 1 / u = (2 * (n : ℝ)) / (((r : ℝ) + t) * Real.pi) by dsimp [u]; rw [one_div_div],
      show u / 3 = ((r : ℝ) + t) * Real.pi / (6 * (n : ℝ)) by dsimp [u]; ring]
  have hab_le : ∀ r ∈ Finset.range n, a r + b r ≤ (2 * (n : ℝ) / Real.pi) *
      (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) -
      (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) := by
    intro r hr; rw [Finset.mem_range] at hr
    have ha_r := hcot_term r δ hr hδ0 hδ1
    have hb_r := hcot_term r (1 - δ) hr h1δ (by linarith)
    have hrew : (2 * (n : ℝ)) / (((r : ℝ) + δ) * Real.pi) +
        (2 * (n : ℝ)) / (((r : ℝ) + (1 - δ)) * Real.pi) =
        (2 * (n : ℝ) / Real.pi) * (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
      field_simp [hnR.ne', hpi.ne', (by positivity : (r : ℝ) + δ ≠ 0),
        (by positivity : (r : ℝ) + (1 - δ) ≠ 0)]
    linarith [show ((r : ℝ) + δ) * Real.pi / (6 * (n : ℝ)) +
      ((r : ℝ) + (1 - δ)) * Real.pi / (6 * (n : ℝ)) =
      (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) by ring]
  set q : ℝ := δ * (1 - δ) with hq_def
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by nlinarith [sq_nonneg (δ - 1 / 2)]
  have hsum_all : s * ∑ r ∈ Finset.range n, (a r + b r) ≤
      Real.sin (δ * Real.pi) / (Real.pi * q) + (s * (2 * (n : ℝ) / Real.pi) *
        ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
      (Real.pi / 12) * Real.sin (δ * Real.pi) := by
    have h1 : ∑ r ∈ Finset.range n, (a r + b r) ≤
        (∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
          (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)))) -
        ∑ r ∈ Finset.range n, (Real.pi / (6 * (n : ℝ))) * (2 * (r : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hab_le
    have h2 : ∑ r ∈ Finset.range n, (2 * (n : ℝ) / Real.pi) *
        (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) =
        (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) + (2 * (n : ℝ) / Real.pi) *
          ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) := by
      rw [← Finset.mul_sum, Finset.range_eq_Ico,
        ← Finset.insert_Ico_add_one_left_eq_Ico hn1, Finset.sum_insert (by simp), Nat.zero_add]
      simp only [Nat.cast_zero, zero_add]; ring
    have hterm0 : s * (2 * (n : ℝ) / Real.pi) * (1 / δ + 1 / (1 - δ)) =
        Real.sin (δ * Real.pi) / (Real.pi * q) := by
      dsimp [s]; rw [hq_def]; field_simp [hnR.ne', hpi.ne', hδ0.ne', h1δ.ne']; ring
    have hneg : s * (Real.pi / (6 * (n : ℝ))) * ∑ r ∈ Finset.range n, (2 * (r : ℝ) + 1) =
        (Real.pi / 12) * Real.sin (δ * Real.pi) := by
      rw [sum_odd_nat_range]; dsimp [s]; field_simp [hnR.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [h2, ← Finset.mul_sum] at hmul; linarith only [hmul, hterm0, hneg]
  have hico_eq : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
    rw [show n = n - 1 + 1 by omega]; exact Finset.Ico_succ_right_eq_Icc 1 (n - 1)
  have hico_half : ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
      4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    rw [hico_eq, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n - 1),
      Finset.sum_insert (by simp), show ∑ r ∈ Finset.Icc (1 + 1) (n - 1),
        (2 / ((r : ℝ) + 1 / 2)) = 2 * ∑ r ∈ Finset.Icc 2 (n - 1), 1 / ((r : ℝ) + 1 / 2) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hsum2 := sum_inv_add_half_Icc_two_le hn2
    rw [show (2 : ℝ) / (((1 : ℕ) : ℝ) + 1 / 2) = 4 / 3 by norm_num]; linarith only [hsum2]
  have hico_end : ∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) ≤
      9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    by_cases hn3 : n = 3
    · subst hn3
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h3 := inv_sub_half_le_log_sub (by decide : 2 ≤ 3); norm_num at h3 ⊢; linarith
    by_cases hn4 : n = 4
    · subst hn4
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 3), Finset.sum_Ico_succ_top (by decide : 1 ≤ 2),
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hlog4 : Real.log 4 - Real.log 2 = Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
      norm_num; linarith [Real.log_two_gt_d9]
    by_cases hn5 : n = 5
    · subst hn5
      rw [Finset.sum_Ico_succ_top (by decide : 1 ≤ 4), Finset.sum_Ico_succ_top (by decide : 1 ≤ 3),
        Finset.sum_Ico_succ_top (by decide : 1 ≤ 2), Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h5 := sum_inv_add_half_Icc_two_le (by decide : 2 ≤ 5)
      rw [Finset.sum_Icc_succ_top (by decide : 2 ≤ 4), Finset.sum_Icc_succ_top (by decide : 2 ≤ 3),
        Finset.Icc_self, Finset.sum_singleton] at h5
      norm_num at h5 ⊢; linarith
    have hn6 : 6 ≤ n := by omega
    have htel : ∑ r ∈ Finset.Ico 6 n, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
        1 / 5 - 1 / ((n : ℝ) - 1) := by
      revert hn6; generalize n = m; intro hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; push_cast; ring
    have hn6R : (6 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn6
    have hinv_pos : 0 < 1 / ((n : ℝ) - 1) := one_div_pos.mpr (by linarith)
    have hhead : ∑ r ∈ Finset.Ico (1 : ℕ) 6, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) = 56 / 15 := by
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ 5), Finset.sum_Ico_succ_top (by omega : 1 ≤ 4),
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 3), Finset.sum_Ico_succ_top (by omega : 1 ≤ 2),
        Nat.Ico_succ_singleton, Finset.sum_singleton]; norm_num
    have hpt : ∀ r ∈ Finset.Ico 6 n, 1 / (r : ℝ) + 1 / ((r : ℝ) + 1) ≤
        2 * (1 / ((r : ℝ) + 1 / 2)) + (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hr6 : (6 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr.1
      have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
      have hr_mul_pos : 0 < ((r : ℝ) - 1) * (r : ℝ) := mul_pos (by linarith) (by linarith)
      rw [div_add_div _ _ (by positivity) (by positivity), mul_one_div,
        div_sub_div _ _ hr1_ne (by positivity),
        div_add_div _ _ (by positivity) hr_mul_pos.ne',
        div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hr_mul_pos)]
      nlinarith [sq_nonneg (r : ℝ),
        mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ)) (sq_nonneg (r : ℝ))]
    have hhalf6 : ∑ r ∈ Finset.Ico 6 n, (1 / ((r : ℝ) + 1 / 2)) ≤
        Real.log (n : ℝ) - Real.log 2 - 3776 / 3465 := by
      have h2n := sum_inv_add_half_Icc_two_le hn2
      have h26_le : (2 : ℕ) ≤ 6 := by decide
      rw [← Finset.Ico_succ_right_eq_Icc 2 (n - 1), Order.succ_eq_add_one,
        show n - 1 + 1 = n by omega] at h2n
      rw [← Finset.sum_Ico_consecutive (fun r : ℕ ↦ 1 / ((r : ℝ) + 1 / 2)) h26_le hn6] at h2n
      have h26 : ∑ r ∈ Finset.Ico (2 : ℕ) 6, (1 / ((r : ℝ) + 1 / 2)) = 3776 / 3465 := by
        rw [Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 5),
          Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 4),
          Finset.sum_Ico_succ_top (by decide : (2 : ℕ) ≤ 3), Nat.Ico_succ_singleton,
          Finset.sum_singleton]; norm_num
      linarith
    have htail := (Finset.sum_le_sum hpt).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum])
    rw [← Finset.sum_Ico_consecutive (fun r : ℕ ↦ 1 / (r : ℝ) + 1 / ((r : ℝ) + 1))
      (by omega : 1 ≤ 6) hn6, hhead]; linarith
  have hconv : ∀ r ∈ Finset.Ico 1 n, 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) ≤
      (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) := by
    intro r hr; rw [Finset.mem_Ico] at hr
    have hr1 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.1
    set A : ℝ := (r : ℝ) * ((r : ℝ) + 1)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have h1 : 1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ)) = (2 * (r : ℝ) + 1) / (A + q) := by
      dsimp [A]; rw [hq_def, div_add_div _ _ (by positivity) (by positivity)]; congr 1 <;> ring
    have h2 : (1 - 4 * q) * (1 / (r : ℝ) + 1 / ((r : ℝ) + 1)) + 4 * q * (2 / ((r : ℝ) + 1 / 2)) =
        (2 * (r : ℝ) + 1) * ((1 - 4 * q) / A + 4 * q / (A + 1 / 4)) := by
      dsimp [A]; field_simp [hr1.ne', (by positivity : (r : ℝ) + 1 ≠ 0),
        (by positivity : (r : ℝ) + 1 / 2 ≠ 0)]; ring
    rw [h1, h2, div_eq_mul_inv (2 * (r : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_add_div _ _ hA_pos.ne' (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hnonneg : 0 ≤ (1 / 4) * q * (1 - 4 * q) := by nlinarith
    linarith only [hnonneg, show ((1 - 4 * q) * (A + 1 / 4) + 4 * q * A) * (A + q) -
      1 * (A * (A + 1 / 4)) = (1 / 4) * q * (1 - 4 * q) by ring]
  have hsum_ico : ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2) := by
    have h1 : ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
        (1 - 4 * q) * (∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1))) +
          4 * q * ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) :=
      (Finset.sum_le_sum hconv).trans_eq
        (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
    have h2 : (1 - 4 * q) * (∑ r ∈ Finset.Ico 1 n, (1 / (r : ℝ) + 1 / ((r : ℝ) + 1))) +
        4 * q * ∑ r ∈ Finset.Ico 1 n, (2 / ((r : ℝ) + 1 / 2)) ≤
        (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
          4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) := by
      gcongr; linarith only [hq_le]
    linarith only [h1, h2, show (1 - 4 * q) * (9 / 5 + 2 * (Real.log (n : ℝ) - Real.log 2)) +
      4 * q * (4 / 3 + 2 * (Real.log (n : ℝ) - Real.log 2)) =
      9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2) by ring]
  have hmid_le : s * (2 * (n : ℝ) / Real.pi) *
      ∑ r ∈ Finset.Ico 1 n, (1 / ((r : ℝ) + δ) + 1 / ((r : ℝ) + (1 - δ))) ≤
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
      (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) := by
    rw [show s * (2 * (n : ℝ) / Real.pi) = Real.sin (δ * Real.pi) / Real.pi by
      dsimp [s]; field_simp [hnR.ne']]
    have hlog_sub_nonneg : 0 ≤ Real.log (n : ℝ) - Real.log 2 :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hsin_nonneg : 0 ≤ Real.sin (δ * Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_left hpi.le hδ1.le)
    have hsin_le1 : Real.sin (δ * Real.pi) ≤ 1 := Real.sin_le_one _
    have h1 := mul_le_mul_of_nonneg_left hsum_ico (div_nonneg hsin_nonneg hpi.le)
    have h2 : (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) ≤
        (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) := by gcongr
    linarith only [h1, h2, show Real.sin (δ * Real.pi) / Real.pi *
        (9 / 5 - (28 / 15) * q + 2 * (Real.log (n : ℝ) - Real.log 2)) =
      Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (Real.sin (δ * Real.pi) * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) by ring,
      show (1 * (2 / Real.pi)) * (Real.log (n : ℝ) - Real.log 2) =
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2) by ring]
  have hsin_ub : Real.sin (δ * Real.pi) *
      (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) ≤
      16 / (3 * Real.pi) - Real.pi / 12 := by
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hbracket_pos :
        0 < 1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12 := by
      have hinv : 4 / Real.pi ≤ 1 / (Real.pi * q) := by
        rw [div_le_div_iff₀ hpi (by positivity)]; nlinarith
      have hnum : Real.pi / 12 < 4 / Real.pi := by
        rw [div_lt_div_iff₀ (by norm_num) hpi]; nlinarith
      have hpos : 0 < (9 / 5 - (28 / 15) * q) / Real.pi :=
        div_pos (by linarith only [hq_le]) hpi
      linarith only [hinv, hnum, hpos]
    have hsin_le4 : Real.sin (δ * Real.pi) ≤ 4 * q := by
      rw [hq_def]; nlinarith [sin_pi_mul_le_four_mul hδ0.le hδ1.le]
    have hdiff_nonneg :
        0 ≤ ((1 / 4 - q) / (15 * Real.pi)) * (80 - 5 * Real.pi ^ 2 - 112 * q) :=
      mul_nonneg (div_nonneg (by linarith only [hq_le]) (by positivity)) (by nlinarith)
    have h1 : Real.sin (δ * Real.pi) *
        (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) ≤
        (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) := by
      gcongr
    have h2 : (4 * q) * (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) =
        16 / (3 * Real.pi) - Real.pi / 12 -
          ((1 / 4 - q) / (15 * Real.pi)) * (80 - 5 * Real.pi ^ 2 - 112 * q) := by
      field_simp [hpi.ne', hq_pos.ne']; ring
    linarith only [h1, h2, hdiff_nonneg]
  have hconst_le_one : 16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2 ≤ 1 := by
    have hpi_d2 : 3.14 < Real.pi := Real.pi_gt_d2
    have hlog2_d9 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
    have hle_mul : 12 * Real.pi *
        (16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2) ≤ 12 * Real.pi * 1 := by
      rw [show 12 * Real.pi * (16 / (3 * Real.pi) - Real.pi / 12 - (2 / Real.pi) * Real.log 2) =
        64 - Real.pi ^ 2 - 24 * Real.log 2 by field_simp [hpi.ne']; ring]; nlinarith
    exact le_of_mul_le_mul_left hle_mul (by positivity)
  linarith only [hsum_all, hmid_le, hsin_ub, hconst_le_one,
    show Real.sin (δ * Real.pi) / (Real.pi * q) +
      (Real.sin (δ * Real.pi) * ((9 / 5 - (28 / 15) * q) / Real.pi) +
        (2 / Real.pi) * (Real.log (n : ℝ) - Real.log 2)) - (Real.pi / 12) * Real.sin (δ * Real.pi) =
      (2 / Real.pi) * Real.log (n : ℝ) + (Real.sin (δ * Real.pi) *
        (1 / (Real.pi * q) + (9 / 5 - (28 / 15) * q) / Real.pi - Real.pi / 12) -
        (2 / Real.pi) * Real.log 2) by ring]

private lemma eval_basis_clenshawCurtisNode_rev {n : ℕ} (hn : 1 ≤ n)
    (k : Fin (n + 1)) (x : ℝ) :
    (Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k)).eval x =
      (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (-x) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrev_node : ∀ i : Fin (n + 1),
      clenshawCurtisNode n (Fin.rev i) = -clenshawCurtisNode n i := fun i ↦ by
    rw [clenshawCurtisNode_eq_cos, clenshawCurtisNode_eq_cos,
      show (Fin.rev i).1 = n - i.1 by simp [Fin.val_rev],
      show ((n - i.1 : ℕ) : ℝ) * Real.pi / (n : ℝ) = Real.pi - (i : ℝ) * Real.pi / (n : ℝ) by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]; field_simp [hnR],
      Real.cos_pi_sub]
  let p : ℝ[X] := (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).comp (-Polynomial.X)
  have hp_deg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat1 := Polynomial.natDegree_comp_le
      (p := Lagrange.basis Finset.univ (clenshawCurtisNode n) k) (q := -Polynomial.X)
    have hnatX : (-Polynomial.X : ℝ[X]).natDegree = 1 := by simp
    have hnat2 : (Lagrange.basis Finset.univ (clenshawCurtisNode n) k).natDegree = n := by
      simpa using
        Lagrange.natDegree_basis (injective_clenshawCurtisNode n).injOn (Finset.mem_univ k)
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le (by nlinarith))
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  have hp_eq : p = Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k) := by
    rw [Lagrange.eq_interpolate (injective_clenshawCurtisNode n).injOn hp_deg]
    dsimp [Lagrange.interpolate]; rw [Finset.sum_eq_single (Fin.rev k)]
    · have hval : p.eval (clenshawCurtisNode n (Fin.rev k)) = 1 := by
        simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
          hrev_node, neg_neg]
        exact Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn (Finset.mem_univ k)
      rw [hval, Polynomial.C_1, one_mul]
    · intro i _ hik
      have hne_k : k ≠ Fin.rev i := fun h ↦ hik (by rw [h, Fin.rev_rev])
      have hval : p.eval (clenshawCurtisNode n i) = 0 := by
        simp only [p, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, ← hrev_node i]
        exact Lagrange.eval_basis_of_ne hne_k (Finset.mem_univ (Fin.rev i))
      rw [hval, map_zero, zero_mul]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  simpa [p] using (congrArg (Polynomial.eval x) hp_eq).symm

private lemma lebesgueFunction_clenshawCurtisNode_cos_le_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
        ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ ≤
      (2 / Real.pi) * Real.log (n : ℝ) + 1 := by
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hnode : ∃ i : Fin (n + 1), θ = (i : ℝ) * Real.pi / (n : ℝ)
  · obtain ⟨i, rfl⟩ := hnode
    have hle : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
        ⟨clenshawCurtisNode n i, clenshawCurtisNode_mem_Icc n i⟩ ≤ 1 := by
      rw [Lagrange.lebesgueFunction_apply, Finset.sum_eq_single i]
      · rw [Lagrange.eval_basis_self (injective_clenshawCurtisNode n).injOn (Finset.mem_univ i),
          abs_one]
      · intro j _ hji; rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), abs_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcoeff : 0 ≤ (2 / Real.pi) * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn1))
    simpa [clenshawCurtisNode_eq_cos] using hle.trans (by linarith)
  · push Not at hnode
    suffices hhalf : ∀ φ : ℝ, 0 < φ → φ ≤ Real.pi / 2 →
        (∀ i : Fin (n + 1), φ ≠ (i : ℝ) * Real.pi / (n : ℝ)) →
        Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
          ⟨Real.cos φ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ ≤
        (2 / Real.pi) * Real.log (n : ℝ) + 1 by
      rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · refine hhalf θ (lt_of_le_of_ne hθ0 fun h0 ↦ hnode 0 (by simp [← h0])) hle hnode
      · have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne hθpi fun hpi_eq ↦
          hnode (Fin.last n) (by simp [Fin.last, hpi_eq, hnR.ne'])
        have hsym : Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
            ⟨Real.cos θ, Real.neg_one_le_cos _, Real.cos_le_one _⟩ =
            Lagrange.lebesgueFunction (-1) 1 (clenshawCurtisNode n)
              ⟨Real.cos (Real.pi - θ), Real.neg_one_le_cos _, Real.cos_le_one _⟩ := by
          rw [Lagrange.lebesgueFunction_apply, Lagrange.lebesgueFunction_apply]
          refine Finset.sum_bij (fun k _ ↦ Fin.rev k) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.rev_injective h)
            (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) fun k _ ↦ ?_
          change |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| =
            |(Lagrange.basis Finset.univ (clenshawCurtisNode n) (Fin.rev k)).eval
              (Real.cos (Real.pi - θ))|
          rw [eval_basis_clenshawCurtisNode_rev hn1 k (Real.cos (Real.pi - θ)),
            Real.cos_pi_sub, neg_neg]
        rw [hsym]
        refine hhalf (Real.pi - θ) (by linarith) (by linarith) fun i hi ↦ hnode (Fin.rev i) ?_
        rw [show (Fin.rev i).1 = n - i.1 by simp [Fin.val_rev],
          Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
        have hi' : (i : ℝ) * Real.pi / (n : ℝ) = Real.pi - θ := hi.symm
        field_simp [hnR.ne'] at hi' ⊢; linarith
    intro θ hθ_pos hθ_half hne
    let jNat : ℕ := Nat.floor (θ * (n : ℝ) / Real.pi)
    have hj_le_real : (jNat : ℝ) ≤ θ * (n : ℝ) / Real.pi := Nat.floor_le (by positivity)
    have hlt_succ_real : θ * (n : ℝ) / Real.pi < (jNat : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2j_le : 2 * jNat ≤ n - 1 := by
      have hj_half : (jNat : ℝ) ≤ (n : ℝ) / 2 :=
        hj_le_real.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_half hnR.le)
          hpi_pos.le).trans_eq (by field_simp [Real.pi_ne_zero]))
      have h2j_le_n : 2 * jNat ≤ n := by
        exact_mod_cast (show ((2 * jNat : ℕ) : ℝ) ≤ (n : ℝ) by push_cast; linarith [hj_half])
      by_cases heq : 2 * jNat = n
      · exfalso
        have hjR : (jNat : ℝ) = (n : ℝ) / 2 := by
          have : ((2 * jNat : ℕ) : ℝ) = (n : ℝ) := Nat.cast_inj.mpr heq; push_cast at this; linarith
        have hθ_eq : θ = Real.pi / 2 := by
          have : (n : ℝ) / 2 ≤ θ * (n : ℝ) / Real.pi := by linarith
          rw [le_div_iff₀ Real.pi_pos] at this; nlinarith [Real.pi_pos]
        exact hne ⟨jNat, by omega⟩ (by dsimp; rw [hθ_eq, hjR]; field_simp [hnR.ne'])
      · omega
    let δ : ℝ := θ * (n : ℝ) / Real.pi - (jNat : ℝ)
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne (by dsimp [δ]; linarith) fun h0 ↦ hne ⟨jNat, by omega⟩ ?_
      have : θ * (n : ℝ) / Real.pi = (jNat : ℝ) := by dsimp [δ] at h0; linarith
      rw [div_eq_iff Real.pi_pos.ne'] at this; field_simp [hnR.ne']; linarith
    have hδ_lt : δ < 1 := by dsimp [δ]; linarith
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt
    have hθ_eq : θ = ((jNat : ℝ) + δ) * Real.pi / (n : ℝ) := by
      dsimp [δ]; field_simp [Real.pi_pos.ne', hnR.ne']; ring
    have hsin_nθ : |Real.sin ((n : ℝ) * θ)| = Real.sin (δ * Real.pi) := by
      rw [show (n : ℝ) * θ = δ * Real.pi + ((jNat : ℤ) : ℝ) * Real.pi by
            rw [hθ_eq]; push_cast; field_simp [hnR.ne']; ring,
        Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero,
        abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, mul_one,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (mul_lt_of_lt_one_left Real.pi_pos hδ_lt))]
    let c : ℕ → ℝ → ℝ := fun m t ↦ Real.cot (((m : ℝ) + t) * Real.pi / (2 * (n : ℝ)))
    have hc_arg : ∀ m t, m < n → t < 1 → ((m : ℝ) + t) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi / 2 := by
      intro m t hm ht1; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith
    have hc_nonneg : ∀ m t, m < n → 0 < t → t < 1 → 0 ≤ c m t := fun m t hm ht0 ht1 ↦ by
      refine (cot_pos_of_pos_of_lt_half_pi (by positivity) ?_).le
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hm1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
      nlinarith
    have hterm_bound : ∀ k : Fin (n + 1),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
          Real.sin (δ * Real.pi) / (2 * (n : ℝ)) *
            if k.1 ≤ jNat then chebyshevLobattoWeight n k * (c (jNat - k.1) δ + c (jNat + k.1) δ)
            else chebyshevLobattoWeight n k * (c (k.1 - jNat - 1) (1 - δ) +
              if jNat + k.1 < n then 0 else c (2 * n - jNat - k.1 - 1) (1 - δ)) := by
      intro k
      rw [abs_eval_basis_clenshawCurtisNode_eq_cot hn1 k hθ_pos
        (lt_of_le_of_lt hθ_half (half_lt_self hpi_pos)) hne, hsin_nθ]
      have hpref : Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * chebyshevLobattoWeight n k =
          chebyshevLobattoWeight n k * Real.sin (δ * Real.pi) / (2 * (n : ℝ)) := by ring
      have hpref_nonneg : 0 ≤ chebyshevLobattoWeight n k * Real.sin (δ * Real.pi) / (2 * (n : ℝ)) :=
        div_nonneg (mul_nonneg (chebyshevLobattoWeight_pos n k).le
          (Real.sin_pos_of_pos_of_lt_pi (by positivity)
            (mul_lt_of_lt_one_left hpi_pos hδ_lt)).le) (by positivity)
      split_ifs with hkj hjk_lt
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat - k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_sub hkj]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat + k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_add]; field_simp [hnR.ne']; ring
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (chebyshevLobattoWeight n k * (c _ _ + c _ _))
        dsimp [c]; rw [ha, hb, abs_of_nonneg (add_nonneg
          (hc_nonneg _ δ (by omega) hδ_pos hδ_lt) (hc_nonneg _ δ (by omega) hδ_pos hδ_lt)),
          ← mul_assoc, hpref]
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            -((((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
            Nat.cast_one]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            (((jNat + k.1 : ℕ) : ℝ) + δ) * Real.pi / (2 * (n : ℝ)) := by
          rw [hθ_eq, Nat.cast_add]; field_simp [hnR.ne']; ring
        have hcota := hc_nonneg (k.1 - jNat - 1) (1 - δ) (by omega) h1δ (by linarith)
        have hcotb := hc_nonneg (jNat + k.1) δ (by omega) hδ_pos hδ_lt
        have hle_cot : c (jNat + k.1) δ ≤ c (k.1 - jNat - 1) (1 - δ) := by
          refine cot_anti_Ioc (by positivity) ?_ (hc_arg _ δ (by omega) hδ_lt)
          have hidx : ((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ) ≤ ((jNat + k.1 : ℕ) : ℝ) + δ := by
            rw [Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
              Nat.cast_add, Nat.cast_one]; linarith
          gcongr
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (chebyshevLobattoWeight n k * (c _ _ + 0))
        rw [ha, hb, cot_neg]; dsimp [c] at hcota hcotb hle_cot ⊢
        rw [add_zero, ← mul_assoc, hpref]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hpref_nonneg
      · have ha : (θ - (k : ℝ) * Real.pi / (n : ℝ)) / 2 =
            -((((k.1 - jNat - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ k.1 - jNat), Nat.cast_sub (by omega : jNat ≤ k.1),
            Nat.cast_one]; field_simp [hnR.ne']; ring
        have hb : (θ + (k : ℝ) * Real.pi / (n : ℝ)) / 2 = Real.pi -
            ((((2 * n - jNat - k.1 - 1 : ℕ) : ℝ) + (1 - δ)) * Real.pi / (2 * (n : ℝ))) := by
          rw [hθ_eq, Nat.cast_sub (by omega : 1 ≤ 2 * n - jNat - k.1),
            Nat.cast_sub (by omega : k.1 ≤ 2 * n - jNat), Nat.cast_sub (by omega : jNat ≤ 2 * n),
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; field_simp [hnR.ne']; ring
        have hcota := hc_nonneg (k.1 - jNat - 1) (1 - δ) (by omega) h1δ (by linarith)
        have hcotb := hc_nonneg (2 * n - jNat - k.1 - 1) (1 - δ) (by omega) h1δ (by linarith)
        change _ * |Real.cot _ + Real.cot _| ≤ _ * (chebyshevLobattoWeight n k * (c _ _ + c _ _))
        rw [ha, hb, cot_neg, cot_pi_sub]; dsimp [c] at hcota hcotb ⊢
        rw [show ∀ x y : ℝ, -x + -y = -(x + y) from fun _ _ ↦ by ring,
          abs_neg, abs_of_nonneg (add_nonneg hcota hcotb), ← mul_assoc, hpref]
    have hpref_nonneg : 0 ≤ Real.sin (δ * Real.pi) / (2 * (n : ℝ)) :=
      div_nonneg (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_left Real.pi_pos hδ_lt)).le (by positivity)
    rw [Lagrange.lebesgueFunction_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ k.1 ≤ jNat)]
    have hsum1 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k.1 ≤ jNat),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
        Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, c r δ := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (cot_reindex_left hn h2j_le hδ_pos hδ_lt) hpref_nonneg))
      have h1 := hterm_bound k
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h] at h1
    have hsum2 : ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ k.1 ≤ jNat),
        |(Lagrange.basis Finset.univ (clenshawCurtisNode n) k).eval (Real.cos θ)| ≤
        Real.sin (δ * Real.pi) / (2 * (n : ℝ)) * ∑ r ∈ Finset.range n, c r (1 - δ) := by
      refine (Finset.sum_le_sum fun k hk ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (cot_reindex_right hn h2j_le hδ_pos hδ_lt) hpref_nonneg))
      have h1 := hterm_bound k
      rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hk).2] at h1
    have htot := add_le_add hsum1 hsum2; rw [← mul_add, ← Finset.sum_add_distrib] at htot
    exact htot.trans (cot_split_bound hn hδ_pos hδ_lt)

/-- **Sharp Rivlin–Ehlich–Zeller bound on the Chebyshev–Lobatto Lebesgue constant**: for every
$n \ge 1$, the Lebesgue constant of the $(n + 1)$ Chebyshev–Lobatto nodes on $[-1, 1]$ satisfies
$$\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log n + 1.$$ -/
theorem lebesgueConstant_clenshawCurtisNode_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤ (2 / Real.pi) * Real.log n + 1 := by
  rw [Lagrange.lebesgueConstant_def]
  refine (ContinuousMap.norm_le _ (by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have : 0 < Real.pi := Real.pi_pos; positivity)).mpr fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by
    rw [Lagrange.lebesgueFunction_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [lebesgueFunction_clenshawCurtisNode_one]; simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
    · exact lebesgueFunction_clenshawCurtisNode_two t
    · rw [show t = ⟨Real.cos (Real.arccos t.1), Real.neg_one_le_cos _, Real.cos_le_one _⟩ from
        Subtype.ext (Real.cos_arccos t.2.1 t.2.2).symm]
      exact lebesgueFunction_clenshawCurtisNode_cos_le_of_three_le hn3
        (Real.arccos_nonneg t.1) (Real.arccos_le_pi t.1)

/-- Unconditional Rivlin–Ehlich–Zeller upper bound
$\Lambda_n^{\mathrm{CC}} \le \frac{2}{\pi}\log(n + 1) + 1$ for all $n \in \mathbb{N}$. -/
theorem lebesgueConstant_clenshawCurtisNode_le_add_one (n : ℕ) :
    Lagrange.lebesgueConstant (-1) 1 (clenshawCurtisNode n) ≤
      (2 / Real.pi) * Real.log ((n : ℝ) + 1) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lebesgueConstant_clenshawCurtisNode_zero]; simp
  · refine (lebesgueConstant_clenshawCurtisNode_le_of_pos hn).trans ?_
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    have hpi_pos : 0 < Real.pi := Real.pi_pos; gcongr

end Polynomial.Chebyshev
end
