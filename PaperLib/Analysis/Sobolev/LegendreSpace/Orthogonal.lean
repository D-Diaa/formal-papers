module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Sobolev.LegendreSpace.Basic
public import PaperLib.Analysis.Sobolev.LegendreSpace.Representatives

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\mathcal{H}^k$-Orthogonality of Normalized Legendre Polynomials

Establishes the exact $\mathcal{H}^k((-1, 1))$ orthogonality and squared norms of the
$L^2$-normalized Legendre polynomials $p_n = \sqrt{(2n+1)/2}\, P_n$, together with two-sided
uniform weight equivalence between `legendreSobolevWeight k n` and $(n(n+1) + \lambda)^k$ for
$\lambda > 0$.

## Main declarations

* `LegendreSobolev.legendreNormedPoly`, `LegendreSobolev.legendreNormedPoly_def`,
  `LegendreSobolev.legendreNormedPoly_zero`, `LegendreSobolev.legendreNormedPoly_one`,
  `LegendreSobolev.natDegree_legendreNormedPoly`, `LegendreSobolev.legendreNormedPoly_ode`.
* `LegendreSobolev.legendreNormed`, `LegendreSobolev.legendreNormed_def`,
  `LegendreSobolev.legendreSobolevWeight`, `LegendreSobolev.legendreSobolevWeight_def`,
  `LegendreSobolev.inner_legendreNormed`, `LegendreSobolev.one_le_legendreSobolevWeight`,
  `LegendreSobolev.legendreSobolevWeight_nonneg`,
  `LegendreSobolev.legendreSobolevWeight_le_mul_pow`,
  `LegendreSobolev.pow_le_mul_legendreSobolevWeight`.
-/

public section

noncomputable section

namespace LegendreSobolev

open Filter MeasureTheory Polynomial Set TauCeti TopologicalSpace

section LegendrePolynomialOrthogonality

/-- $L^2((-1, 1))$-normalized degree-`n` Legendre polynomial $\sqrt{(2n+1)/2}\, P_n$. -/
def legendreNormedPoly (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt ((2 * (n : ℝ) + 1) / 2)) * Polynomial.legendre n

/-- Definitional unfolding of `LegendreSobolev.legendreNormedPoly`. -/
theorem legendreNormedPoly_def (n : ℕ) :
    legendreNormedPoly n =
      Polynomial.C (Real.sqrt ((2 * (n : ℝ) + 1) / 2)) * Polynomial.legendre n := by rfl

/-- Degree-`0` normalized Legendre polynomial `√(1 / 2)`. -/
theorem legendreNormedPoly_zero :
    legendreNormedPoly 0 = Polynomial.C (Real.sqrt (1 / 2)) := by
  simp [legendreNormedPoly_def]

/-- Degree-`1` normalized Legendre polynomial `√(3 / 2) * X`. -/
theorem legendreNormedPoly_one :
    legendreNormedPoly 1 = Polynomial.C (Real.sqrt (3 / 2)) * Polynomial.X := by
  simp [legendreNormedPoly_def]; ring_nf

/-- Natural degree of `LegendreSobolev.legendreNormedPoly n`. -/
@[simp] theorem natDegree_legendreNormedPoly (n : ℕ) : (legendreNormedPoly n).natDegree = n := by
  have hc : Real.sqrt ((2 * (n : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [legendreNormedPoly_def, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_legendre]

/-- Legendre Sturm–Liouville ODE for `LegendreSobolev.legendreNormedPoly n`. -/
theorem legendreNormedPoly_ode (n : ℕ) :
    (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (legendreNormedPoly n) -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative (legendreNormedPoly n) +
      Polynomial.C ((n : ℝ) * (n + 1)) * legendreNormedPoly n = 0 := by
  set c : ℝ := Real.sqrt ((2 * (n : ℝ) + 1) / 2)
  have hd1 : Polynomial.derivative (legendreNormedPoly n) =
      Polynomial.C c * Polynomial.derivative (Polynomial.legendre n) := by
    rw [legendreNormedPoly_def, Polynomial.derivative_C_mul]
  have hd2 : Polynomial.derivative^[2] (legendreNormedPoly n) =
      Polynomial.C c * Polynomial.derivative^[2] (Polynomial.legendre n) := by
    change Polynomial.derivative (Polynomial.derivative (legendreNormedPoly n)) =
      Polynomial.C c * Polynomial.derivative (Polynomial.derivative (Polynomial.legendre n))
    rw [hd1, Polynomial.derivative_C_mul]
  rw [hd1, hd2, legendreNormedPoly_def]
  have hmul :
      (1 - Polynomial.X ^ 2) *
          (Polynomial.C c * Polynomial.derivative^[2] (Polynomial.legendre n)) -
        Polynomial.C (2 : ℝ) * Polynomial.X *
          (Polynomial.C c * Polynomial.derivative (Polynomial.legendre n)) +
        Polynomial.C ((n : ℝ) * (n + 1)) * (Polynomial.C c * Polynomial.legendre n) =
      Polynomial.C c *
        ((1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] (Polynomial.legendre n) -
          Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative (Polynomial.legendre n) +
          Polynomial.C ((n : ℝ) * (n + 1)) * Polynomial.legendre n) := by ring
  rw [hmul, Polynomial.legendre_ode n, mul_zero]

/-- The $L^2((-1, 1))$-normalized Legendre polynomial embedded into `LegendreH k`. -/
def legendreNormed (k n : ℕ) : LegendreH k := ofPoly k (legendreNormedPoly n)

/-- Definitional unfolding of `LegendreSobolev.legendreNormed`. -/
theorem legendreNormed_def (k n : ℕ) :
    legendreNormed k n = ofPoly k (legendreNormedPoly n) := by rfl

/-- Exact $\mathcal{H}^k$ squared norm of `legendreNormed k n`:
$\sum_{j=0}^k \prod_{i=0}^{j-1} (n - i)(n + i + 1)$. -/
def legendreSobolevWeight (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1)

/-- Definitional unfolding of `LegendreSobolev.legendreSobolevWeight`. -/
theorem legendreSobolevWeight_def (k n : ℕ) :
    legendreSobolevWeight k n =
      ∑ j ∈ Finset.range (k + 1), ∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1) := by rfl

private lemma continuous_poly_eval (p : ℝ[X]) : Continuous (fun ζ : ℝ ↦ p.eval ζ) :=
  continuous_iff_continuousAt.mpr fun ζ ↦ (p.hasDerivAt ζ).continuousAt

private lemma integral_pow_one_sub_sq_mul_legendre_deriv (m n : ℕ) : ∀ j : ℕ,
    ∫ ζ in (-1 : ℝ)..1, (1 - ζ ^ 2) ^ j * ((Polynomial.derivative^[j] (legendre m)).eval ζ *
        (Polynomial.derivative^[j] (legendre n)).eval ζ) =
      (∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1)) *
        ∫ ζ in (-1 : ℝ)..1, (legendre m).eval ζ * (legendre n).eval ζ
  | 0 => by simp
  | j + 1 => by
    let P := Polynomial.derivative^[j] (legendre m)
    let Q := Polynomial.derivative^[j + 1] (legendre n)
    let F : ℝ → ℝ := fun ζ ↦ (1 - ζ ^ 2) ^ (j + 1) * (P.eval ζ * Q.eval ζ)
    let G : ℝ → ℝ := fun ζ ↦
      (1 - ζ ^ 2) ^ (j + 1) * ((Polynomial.derivative P).eval ζ * Q.eval ζ) -
      ((n : ℝ) - j) * (n + j + 1) * ((1 - ζ ^ 2) ^ j * (P.eval ζ *
        (Polynomial.derivative^[j] (legendre n)).eval ζ))
    have hderiv : ∀ ζ ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (G ζ) ζ := fun ζ _ ↦ by
      have hbase : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * ζ) ζ :=
        ((hasDerivAt_const ζ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ζ)).congr_deriv
          (show (0 : ℝ) - 2 * ζ ^ (2 - 1) = -2 * ζ by ring)
      have hw : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ (j + 1))
          (((j : ℝ) + 1) * (1 - ζ ^ 2) ^ j * (-2 * ζ)) ζ := by
        convert hbase.pow (j + 1) using 1; push_cast; simp
      have hF := hw.fun_mul ((P.hasDerivAt ζ).fun_mul (Q.hasDerivAt ζ))
      refine hF.congr_deriv ?_
      have hode := Polynomial.iterate_derivative_legendre_eval_ode n j ζ
      have hQ' : Polynomial.derivative Q = Polynomial.derivative^[j + 2] (legendre n) :=
        (Function.iterate_succ_apply' Polynomial.derivative (j + 1) (legendre n)).symm
      dsimp only [G]; rw [hQ']
      linear_combination (1 - ζ ^ 2) ^ j * P.eval ζ * hode
    have h1 : IntervalIntegrable (fun ζ ↦ (1 - ζ ^ 2) ^ (j + 1) *
        ((Polynomial.derivative P).eval ζ * Q.eval ζ)) volume (-1) 1 :=
      (((continuous_const.sub (continuous_id.pow 2)).pow (j + 1)).mul
        ((continuous_poly_eval _).mul (continuous_poly_eval _))).intervalIntegrable (-1) 1
    have h2 : IntervalIntegrable (fun ζ ↦ ((n : ℝ) - j) * (n + j + 1) *
        ((1 - ζ ^ 2) ^ j * (P.eval ζ * (Polynomial.derivative^[j] (legendre n)).eval ζ)))
        volume (-1) 1 :=
      (continuous_const.mul (((continuous_const.sub (continuous_id.pow 2)).pow j).mul
        ((continuous_poly_eval _).mul (continuous_poly_eval _)))).intervalIntegrable (-1) 1
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h1.sub h2)
    have hF1 : F 1 = 0 := by simp [F]
    have hFm1 : F (-1) = 0 := by simp [F]
    rw [hF1, hFm1, sub_zero, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul] at hibp
    have heq : ∫ ζ in (-1 : ℝ)..1, (1 - ζ ^ 2) ^ (j + 1) *
        ((Polynomial.derivative P).eval ζ * Q.eval ζ) =
        ((n : ℝ) - j) * (n + j + 1) * ∫ ζ in (-1 : ℝ)..1, (1 - ζ ^ 2) ^ j *
          (P.eval ζ * (Polynomial.derivative^[j] (legendre n)).eval ζ) := by linarith
    rw [show Polynomial.derivative^[j + 1] (legendre m) = Polynomial.derivative P from
        Function.iterate_succ_apply' Polynomial.derivative j (legendre m),
      heq, integral_pow_one_sub_sq_mul_legendre_deriv m n j, Finset.prod_range_succ, mul_assoc]
    ring

/-- Exact $\mathcal{H}^k$-orthogonality and norm formula for `legendreNormed k m` and
`legendreNormed k n`. -/
theorem inner_legendreNormed (k m n : ℕ) :
    inner ℝ (legendreNormed k m) (legendreNormed k n) =
      if m = n then legendreSobolevWeight k n else 0 := by
  rw [legendreNormed_def, legendreNormed_def, inner_eq]
  have hterm : ∀ j : Fin (k + 1),
      ∫ ζ in Ioo (-1 : ℝ) 1, (1 - ζ ^ 2) ^ (j : ℕ) *
        (deriv j (ofPoly k (legendreNormedPoly m)) ζ *
         deriv j (ofPoly k (legendreNormedPoly n)) ζ) =
      (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)) *
        ((∏ i ∈ Finset.range j.val, ((n : ℝ) - i) * (n + i + 1)) *
          ∫ ζ in (-1 : ℝ)..1, (legendre m).eval ζ * (legendre n).eval ζ) := fun j ↦ by
    have hCmul : ∀ (c : ℝ) (p : ℝ[X]) (t : ℕ),
        Polynomial.derivative^[t] (Polynomial.C c * p) =
          Polynomial.C c * Polynomial.derivative^[t] p := fun c p t ↦ by
      induction t with
      | zero => simp
      | succ t ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul]
    have hcongr : (fun ζ ↦ (1 - ζ ^ 2) ^ (j : ℕ) *
        (deriv j (ofPoly k (legendreNormedPoly m)) ζ *
         deriv j (ofPoly k (legendreNormedPoly n)) ζ)) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        fun ζ ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (n : ℝ) + 1) / 2)) *
          ((1 - ζ ^ 2) ^ (j : ℕ) * ((Polynomial.derivative^[j.val] (legendre m)).eval ζ *
            (Polynomial.derivative^[j.val] (legendre n)).eval ζ)) := by
      filter_upwards [deriv_ofPoly_ae k (legendreNormedPoly m) j,
        deriv_ofPoly_ae k (legendreNormedPoly n) j] with ζ hm hn
      rw [hm, hn, legendreNormedPoly_def, legendreNormedPoly_def, hCmul, hCmul,
        eval_mul, eval_mul, eval_C, eval_C]; ring
    rw [integral_congr_ae hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, integral_pow_one_sub_sq_mul_legendre_deriv]
  simp_rw [hterm, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < (2 * (m : ℝ) + 1) / 2 := by positivity
    have hsq : Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (m : ℝ) + 1) / 2) *
        (2 / (2 * (m : ℝ) + 1)) = 1 := by
      rw [Real.mul_self_sqrt hpos.le]
      have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hsimp : ∀ j : Fin (k + 1),
        (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (m : ℝ) + 1) / 2)) *
          ((∏ i ∈ Finset.range j.val, ((m : ℝ) - i) * (m + i + 1)) * (2 / (2 * (m : ℝ) + 1))) =
        ∏ i ∈ Finset.range j.val, ((m : ℝ) - i) * (m + i + 1) := fun j ↦ by
      calc _ = (Real.sqrt ((2 * (m : ℝ) + 1) / 2) * Real.sqrt ((2 * (m : ℝ) + 1) / 2) *
              (2 / (2 * (m : ℝ) + 1))) *
            (∏ i ∈ Finset.range j.val, ((m : ℝ) - i) * (m + i + 1)) := by ring
        _ = ∏ i ∈ Finset.range j.val, ((m : ℝ) - i) * (m + i + 1) := by rw [hsq, one_mul]
    simp_rw [hsimp]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∏ i ∈ Finset.range j, ((m : ℝ) - i) * (m + i + 1))
      (k + 1), ← legendreSobolevWeight_def]
  · simp

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_legendreWeight_factor_nonneg (n j : ℕ) :
    0 ≤ ∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1) := by
  rcases le_or_gt j n with hjn | hnj
  · exact Finset.prod_nonneg fun i hi ↦
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ((Finset.mem_range.mp hi).le.trans hjn)))
        (by positivity)
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hnj) (by simp)]

/-- Lower bound `1 ≤ legendreSobolevWeight k n`. -/
theorem one_le_legendreSobolevWeight (k n : ℕ) : 1 ≤ legendreSobolevWeight k n := by
  rw [legendreSobolevWeight_def, Finset.sum_range_succ']
  simp only [Finset.range_zero, Finset.prod_empty]
  have hnn : 0 ≤ ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range (j + 1), ((n : ℝ) - i) * (n + i + 1) :=
    Finset.sum_nonneg fun j _ ↦ prod_legendreWeight_factor_nonneg n (j + 1)
  linarith

/-- Nonnegativity of `legendreSobolevWeight k n`. -/
theorem legendreSobolevWeight_nonneg (k n : ℕ) : 0 ≤ legendreSobolevWeight k n :=
  zero_le_one.trans (one_le_legendreSobolevWeight k n)

private lemma prod_legendreWeight_factor_le (n j : ℕ) :
    ∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1) ≤ ((n : ℝ) * (n + 1)) ^ j := by
  rcases le_or_gt j n with hjn | hnj
  · calc ∏ i ∈ Finset.range j, ((n : ℝ) - i) * (n + i + 1)
        ≤ ∏ _ ∈ Finset.range j, ((n : ℝ) * (n + 1)) :=
          prod_le_prod_of_nonneg (Finset.range j)
            (fun i hi ↦ mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
              ((Finset.mem_range.mp hi).le.trans hjn))) (by positivity))
            (fun i _ ↦ by nlinarith [i.cast_nonneg (α := ℝ)])
      _ = ((n : ℝ) * (n + 1)) ^ j := by simp
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hnj) (by simp)]; positivity

/-- Uniform upper equivalence bound comparing `legendreSobolevWeight k n` with
`(n * (n + 1) + λ) ^ k`. -/
theorem legendreSobolevWeight_le_mul_pow (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ n : ℕ, legendreSobolevWeight k n ≤ C * ((n : ℝ) * (n + 1) + lam) ^ k := by
  refine ⟨∑ j ∈ Finset.range (k + 1), lam⁻¹ ^ (k - j),
    Finset.sum_pos (fun _ _ ↦ pow_pos (inv_pos.mpr hlam) _)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩, fun n ↦ ?_⟩
  rw [legendreSobolevWeight_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  set M : ℝ := (n : ℝ) * (n + 1) + lam
  have hM : lam ≤ M := by dsimp [M]; linarith [show (0 : ℝ) ≤ (n : ℝ) * (n + 1) by positivity]
  have hpow : M ^ j ≤ lam⁻¹ ^ (k - j) * M ^ k := by
    have h1 : lam ^ (k - j) * M ^ j ≤ M ^ (k - j) * M ^ j :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam.le hM _) (pow_nonneg (hlam.le.trans hM) _)
    rw [← pow_add, Nat.sub_add_cancel hjk] at h1
    calc M ^ j = lam⁻¹ ^ (k - j) * (lam ^ (k - j) * M ^ j) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow, one_mul]
      _ ≤ lam⁻¹ ^ (k - j) * M ^ k :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_pos.mpr hlam).le _)
  exact (prod_legendreWeight_factor_le n j).trans
    ((pow_le_pow_left₀ (by positivity) (by dsimp [M]; linarith) j).trans hpow)

/-- Uniform lower equivalence bound comparing `(n * (n + 1) + λ) ^ k` with
`legendreSobolevWeight k n`. -/
theorem pow_le_mul_legendreSobolevWeight (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ c > 0, ∀ n : ℕ, ((n : ℝ) * (n + 1) + lam) ^ k ≤ c * legendreSobolevWeight k n := by
  let c₁ : ℝ := ((k : ℝ) * (k + 1) + lam) ^ k
  let c₂ : ℝ := ((k : ℝ) * (1 + lam / 2)) ^ k
  refine ⟨max c₁ c₂, lt_max_of_lt_left (pow_pos (by positivity) k), fun n ↦ ?_⟩
  rcases lt_or_ge n k with hnk | hkn
  · have hle : ((n : ℝ) * (n + 1) + lam) ^ k ≤ c₁ := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hn : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk.le; nlinarith
    calc ((n : ℝ) * (n + 1) + lam) ^ k ≤ c₁ * 1 := by linarith
      _ ≤ max c₁ c₂ * legendreSobolevWeight k n :=
          mul_le_mul (le_max_left _ _) (one_le_legendreSobolevWeight k n) zero_le_one
            (le_trans (pow_nonneg (by positivity) k) (le_max_left _ _))
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [c₁, legendreSobolevWeight_def]
    · have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.pos_of_ne_zero hk0).trans_le hkn
      have hnn : (2 : ℝ) ≤ (n : ℝ) * (n + 1) := by nlinarith
      have hM : (n : ℝ) * (n + 1) + lam ≤ (1 + lam / 2) * ((n : ℝ) * (n + 1)) := by nlinarith
      have hterm : (n : ℝ) ^ k * ((n : ℝ) + 1) ^ k ≤
          (k : ℝ) ^ k * ∏ i ∈ Finset.range k, ((n : ℝ) - i) * (n + i + 1) := by
        calc (n : ℝ) ^ k * ((n : ℝ) + 1) ^ k
            = ∏ _ ∈ Finset.range k, ((n : ℝ) * (n + 1)) := by
                rw [← mul_pow, Finset.prod_const, Finset.card_range]
          _ ≤ ∏ i ∈ Finset.range k, ((k : ℝ) * (((n : ℝ) - i) * (n + i + 1))) := by
                refine prod_le_prod_of_nonneg (Finset.range k) (fun _ _ ↦ by positivity)
                  fun i hi ↦ ?_
                have hik_r : (i : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hi
                have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
                have h1 : (n : ℝ) ≤ k * ((n : ℝ) - i) := by nlinarith
                have h2 : (n : ℝ) + 1 ≤ (n : ℝ) + i + 1 := by linarith [i.cast_nonneg (α := ℝ)]
                calc (n : ℝ) * (n + 1) ≤ (k * ((n : ℝ) - i)) * ((n : ℝ) + i + 1) :=
                      mul_le_mul h1 h2 (by positivity) (by nlinarith)
                  _ = (k : ℝ) * (((n : ℝ) - i) * (n + i + 1)) := by ring
          _ = (k : ℝ) ^ k * ∏ i ∈ Finset.range k, ((n : ℝ) - i) * (n + i + 1) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hw_ge : ∏ i ∈ Finset.range k, ((n : ℝ) - i) * (n + i + 1) ≤
          legendreSobolevWeight k n := by
        rw [legendreSobolevWeight_def]
        exact Finset.single_le_sum (fun j _ ↦ prod_legendreWeight_factor_nonneg n j)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      calc ((n : ℝ) * (n + 1) + lam) ^ k
          ≤ ((1 + lam / 2) * ((n : ℝ) * (n + 1))) ^ k := pow_le_pow_left₀ (by positivity) hM k
        _ = (1 + lam / 2) ^ k * ((n : ℝ) ^ k * ((n : ℝ) + 1) ^ k) := by rw [mul_pow, mul_pow]
        _ ≤ (1 + lam / 2) ^ k * ((k : ℝ) ^ k *
              ∏ i ∈ Finset.range k, ((n : ℝ) - i) * (n + i + 1)) :=
            mul_le_mul_of_nonneg_left hterm (pow_nonneg (by positivity) k)
        _ = c₂ * ∏ i ∈ Finset.range k, ((n : ℝ) - i) * (n + i + 1) := by
            dsimp [c₂]; rw [mul_pow]; ring
        _ ≤ max c₁ c₂ * legendreSobolevWeight k n :=
            mul_le_mul (le_max_right _ _) hw_ge (prod_legendreWeight_factor_nonneg n k)
              (le_trans (pow_nonneg (by positivity) k) (le_max_right _ _))

end LegendrePolynomialOrthogonality

end LegendreSobolev

end
