module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Truncation, de la Vallée Poussin Means, and Quadrature

This module develops core definitions, uniform approximation bounds, and composite trapezium
quadrature for Chebyshev series of continuous functions on `[-1, 1]`:

* The Chebyshev inner product `⟨f, g⟩ = (2 / π) ∫_0^π f(cos θ) g(cos θ) dθ`, coefficients
  `c_k(f)`, partial sums (Chebyshev truncations) `S_d(f)`, and de la Vallée Poussin means
  (averaged Chebyshev truncations) `V_d(f) = (1 / d) ∑_{l=d}^{2d-1} S_l(f)`.
* The de la Vallée Poussin bound `‖f - V_d(f)‖_∞ ≤ 4 ‖f - P‖_∞` via nonnegativity of the Fejér
  kernel `F_n(φ) = |∑_{j=0}^n exp(i j φ)|² / (n + 1)`.
* Rapid-decay sufficiency: if `|f - S_d(f)| ≤ (1 + η) |c_{d+1}(f)|`, then
  `‖f - S_d(f)‖_∞ ≤ (4 / π)(1 + η) ‖f - P‖_∞`.
* The composite trapezium quadrature error bound `(b - a)³ M / (12 m²)` for `C²` integrands.

Companion leaves `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLebesgue` and
`PaperLib.Analysis.OrthogonalPolynomials.ChebyshevL1Norm` establish the Lebesgue constant bound
for `S_d(f)` and sharp `ℓ¹` coefficient-norm bounds (including Rudin–Shapiro tightness).

## Main definitions

* `PaperLib.Chebyshev.innerProd`: Chebyshev inner product `(2 / π) ∫_0^π f(cos θ) g(cos θ) dθ`.
* `PaperLib.Chebyshev.coeff`: `k`-th Chebyshev coefficient `⟨T_k, f⟩`.
* `PaperLib.Chebyshev.truncation`: degree-`d` Chebyshev partial sum `c_0/2 + ∑_{k=1}^d c_k T_k`.
* `PaperLib.Chebyshev.dvpCoeff`: de la Vallée Poussin weight `1` for `k ≤ d`, `(2d - k)/d` for
  `d < k < 2d`, and `0` otherwise.
* `PaperLib.Chebyshev.deLaValleePoussin`: degree-`d` averaged Chebyshev truncation `V_d(f)`.
* `PaperLib.Chebyshev.dvpL1Norm`: `ℓ¹` coefficient norm `∑_{k=0}^{2d-1} |dvpCoeff f d k|`.
* `PaperLib.Chebyshev.dirichletKernel`: Dirichlet kernel `D_n(φ)`.
* `PaperLib.Chebyshev.trapeziumSum`: composite trapezium rule on `[a, b]` with `m` subintervals.

## Main results

* `PaperLib.Chebyshev.truncation_poly_eq`, `PaperLib.Chebyshev.deLaValleePoussin_poly_eq`:
  exact polynomial reproduction up to degree `d`.
* `PaperLib.Chebyshev.abs_sub_deLaValleePoussin_le`: de la Vallée Poussin bound
  `|f x - V_d(f) x| ≤ 4 B`.
* `PaperLib.Chebyshev.abs_sub_truncation_le_of_coeff_decay`: asymptotically optimal Chebyshev
  truncation under coefficient decay.
* `PaperLib.Chebyshev.abs_integral_sub_trapeziumSum_le`: composite trapezium error bound.

## References

* T. J. Rivlin, *Chebyshev Polynomials: From Approximation Theory to Algebra and Number Theory*,
  2nd ed., Wiley, 1990 (ISBN `978-0-471-62896-5`), Chapter 3 (Eq. (3.44), Exercise 3.4.7).
* E. Süli, D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press, 2003
  (ISBN `978-0-521-00794-8`), Section 7.5.
-/

public section

namespace PaperLib.Chebyshev

open Real Polynomial Polynomial.Chebyshev Finset MeasureTheory intervalIntegral
open scoped BigOperators

/-! ### Chebyshev inner product, coefficients, and truncations -/

private theorem eval_finset_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem continuous_eval (P : Polynomial ℝ) : Continuous fun x : ℝ => P.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_pow n)

private theorem continuousOn_eval (P : Polynomial ℝ) (s : Set ℝ) :
    ContinuousOn (fun x : ℝ => P.eval x) s :=
  (continuous_eval P).continuousOn

private theorem intervalIntegrable_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem natDegree_sub_lt_of_eq {p q : Polynomial ℝ} (hd : p.natDegree = q.natDegree)
    (h0 : p.natDegree ≠ 0) (hl : p.leadingCoeff = q.leadingCoeff) :
    (p - q).natDegree < p.natDegree := by
  have hsub_le : (p - q).natDegree ≤ p.natDegree :=
    (Polynomial.natDegree_sub_le p q).trans (max_le le_rfl hd.ge)
  refine lt_of_le_of_ne hsub_le fun heq => ?_
  have hc : (p - q).coeff p.natDegree = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hd, Polynomial.coeff_natDegree, hl,
      sub_self]
  have hne : (p - q).coeff (p - q).natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr fun h => by
      rw [h, natDegree_zero] at heq; exact h0 heq.symm
  exact hne (heq.symm ▸ hc)

/-- The **Chebyshev inner product** `⟨f, g⟩ = (2 / π) ∫_0^π f(cos θ) g(cos θ) dθ`. -/
@[expose] noncomputable def innerProd (f g : ℝ → ℝ) : ℝ :=
  (2 / π) * ∫ θ in (0 : ℝ)..π, f (cos θ) * g (cos θ)

/-- The `k`-th **Chebyshev coefficient** `c_k(f) = ⟨T_k, f⟩`. -/
@[expose] noncomputable def coeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (2 / π) * ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * f (cos θ)

/-- The Chebyshev inner product agrees with `(2 / π) ∫ x, f x * g x ∂measureT`. -/
theorem innerProd_eq_integral_measureT (f g : ℝ → ℝ) :
    innerProd f g = (2 / π) * ∫ x, f x * g x ∂measureT := by
  rw [innerProd, integral_measureT_eq_integral_cos]

/-- `coeff f k` equals `innerProd (fun x => (T ℝ k).eval x) f`. -/
theorem coeff_eq_innerProd (f : ℝ → ℝ) (k : ℕ) :
    coeff f k = innerProd (fun x => (T ℝ (k : ℤ)).eval x) f := by
  unfold coeff innerProd
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  dsimp only
  rw [T_real_cos]; norm_cast

/-- Constant-mode Chebyshev coefficient `c_0(f) = (2 / π) ∫_0^π f(cos θ) dθ`. -/
theorem coeff_zero (f : ℝ → ℝ) :
    coeff f 0 = (2 / π) * ∫ θ in (0 : ℝ)..π, f (cos θ) := by
  simp [coeff]

/-- The Chebyshev inner product `⟨f, g⟩` also equals `(2 / π) ∫_{-π}^0 f(cos θ) g(cos θ) dθ`. -/
theorem coeff_eq_integral_neg_pi_zero (f : ℝ → ℝ) (k : ℕ) :
    coeff f k = (2 / π) * ∫ θ in (-π)..(0 : ℝ), cos ((k : ℝ) * θ) * f (cos θ) := by
  unfold coeff
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
    (fun θ => cos ((k : ℝ) * θ) * f (cos θ))
  simp only [mul_neg, cos_neg, neg_zero] at h
  exact h

/-- **Degree-`d` Chebyshev truncation** `S_d(f) = c_0 / 2 + ∑_{k=1}^d c_k T_k`. -/
@[expose] noncomputable def truncation (f : ℝ → ℝ) (d : ℕ) : Polynomial ℝ :=
  C (coeff f 0 / 2) + ∑ k ∈ Icc 1 d, C (coeff f k) * T ℝ (k : ℤ)

/-- **de la Vallée Poussin coefficient** `ĉ_k` for degree parameter `d`:
`ĉ_k = c_k` for `0 ≤ k ≤ d`, `((2d - k) / d) c_k` for `d < k < 2d`, and `0` for `k ≥ 2d`. -/
@[expose] noncomputable def dvpCoeff (f : ℝ → ℝ) (d k : ℕ) : ℝ :=
  if k ≤ d then coeff f k
  else if k < 2 * d then ((2 * d - k : ℕ) : ℝ) / (d : ℝ) * coeff f k
  else 0

/-- **Degree-`d` averaged Chebyshev truncation (de la Vallée Poussin partial sum)**
`V_d(f) = ĉ_0 / 2 + ∑_{k=1}^{2d-1} ĉ_k T_k`. -/
@[expose] noncomputable def deLaValleePoussin (f : ℝ → ℝ) (d : ℕ) : Polynomial ℝ :=
  C (dvpCoeff f d 0 / 2) + ∑ k ∈ Icc 1 (2 * d - 1), C (dvpCoeff f d k) * T ℝ (k : ℤ)

/-- The `ℓ¹` norm of the averaged Chebyshev coefficient vector `∑_{k=0}^{2d-1} |ĉ_k|`. -/
@[expose] noncomputable def dvpL1Norm (f : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∑ k ∈ range (2 * d), |dvpCoeff f d k|

/-- For `k ≤ d`, the de la Vallée Poussin weight is `1`, so `dvpCoeff f d k = coeff f k`. -/
@[simp] theorem dvpCoeff_of_le (f : ℝ → ℝ) {d k : ℕ} (hk : k ≤ d) :
    dvpCoeff f d k = coeff f k := by
  simp [dvpCoeff, hk]

/-- Constant-mode de la Vallée Poussin coefficient: `dvpCoeff f d 0 = coeff f 0`. -/
theorem dvpCoeff_zero (f : ℝ → ℝ) (d : ℕ) : dvpCoeff f d 0 = coeff f 0 :=
  dvpCoeff_of_le f (Nat.zero_le d)

/-- Vanishing of `coeff f k` implies vanishing of `dvpCoeff f d k`. -/
theorem dvpCoeff_eq_zero_of_coeff_eq_zero {f : ℝ → ℝ} (d : ℕ) {k : ℕ}
    (h : coeff f k = 0) : dvpCoeff f d k = 0 := by
  unfold dvpCoeff; split_ifs <;> simp [h]

/-- Every de la Vallée Poussin coefficient is bounded in magnitude by `|coeff f k|`. -/
theorem abs_dvpCoeff_le_abs_coeff (f : ℝ → ℝ) (d k : ℕ) :
    |dvpCoeff f d k| ≤ |coeff f k| := by
  unfold dvpCoeff
  split_ifs with h1 h2
  · exact le_rfl
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [div_le_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast (show 2 * d - k ≤ d by omega)
  · simp

/-- Pointwise evaluation of the degree-`d` Chebyshev truncation `S_d(f)`. -/
theorem truncation_eval (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    (truncation f d).eval x =
      coeff f 0 / 2 + ∑ k ∈ Icc 1 d, coeff f k * (T ℝ (k : ℤ)).eval x := by
  unfold truncation
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum, Polynomial.eval_mul]

/-- Pointwise evaluation of the de la Vallée Poussin mean `V_d(f)`. -/
theorem deLaValleePoussin_eval (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    (deLaValleePoussin f d).eval x =
      dvpCoeff f d 0 / 2 +
        ∑ k ∈ Icc 1 (2 * d - 1), dvpCoeff f d k * (T ℝ (k : ℤ)).eval x := by
  unfold deLaValleePoussin
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum, Polynomial.eval_mul]

/-- Decomposition of `dvpL1Norm f d` (`d ≥ 1`) into `|coeff f 0|` and `1 ≤ k ≤ 2d - 1`. -/
theorem dvpL1Norm_split_zero (f : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    dvpL1Norm f d = |coeff f 0| + ∑ k ∈ Icc 1 (2 * d - 1), |dvpCoeff f d k| := by
  unfold dvpL1Norm
  have hsplit : range (2 * d) = insert 0 (Icc 1 (2 * d - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), dvpCoeff_zero]

/-- Orthogonality of cosines on `[0, π]`: `∫_0^π cos(k θ) cos(m θ) dθ = 0` for `k ≠ m`. -/
theorem integral_cos_mul_cos_of_ne {k m : ℕ} (hkm : k ≠ m) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * cos ((m : ℝ) * θ) = 0 := by
  have h := integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkm
  rw [integral_measureT_eq_integral_cos] at h
  simpa only [T_real_cos, Int.cast_natCast] using h

private theorem integral_cos_mul_cos_zero :
    ∫ θ in (0 : ℝ)..π, cos ((0 : ℝ) * θ) * cos ((0 : ℝ) * θ) = π := by
  simp

/-- `∫_0^π cos(k θ) * cos(k θ) dθ = π / 2` for `k ≠ 0`. -/
theorem integral_cos_mul_cos_self {k : ℕ} (hk : k ≠ 0) :
    ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * cos ((k : ℝ) * θ) = π / 2 := by
  have h := integral_T_real_mul_self_measureT_of_ne_zero hk
  rw [integral_measureT_eq_integral_cos] at h
  simpa only [T_real_cos, Int.cast_natCast] using h

/-- Chebyshev coefficient of a Chebyshev polynomial `T_m`: `c_k(T_m) = 2` if `k = m = 0`,
`1` if `k = m ≠ 0`, and `0` if `k ≠ m`. -/
theorem coeff_T (m k : ℕ) :
    coeff (fun x => (T ℝ (m : ℤ)).eval x) k =
      if k = m then (if k = 0 then 2 else 1) else 0 := by
  unfold coeff
  have hcongr : (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * (T ℝ (m : ℤ)).eval (cos θ)) =
      ∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * cos ((m : ℝ) * θ) :=
    intervalIntegral.integral_congr fun θ _ => by rw [T_real_cos]; norm_cast
  rw [hcongr]
  by_cases hkm : k = m
  · subst hkm
    by_cases hk : k = 0
    · subst hk
      simp
    · rw [integral_cos_mul_cos_self hk]; simp [hk]
  · rw [integral_cos_mul_cos_of_ne hkm]; simp [hkm]

/-- Linearity of `coeff`: `coeff (a • f + b • g) k = a * coeff f k + b * coeff g k`. -/
theorem coeff_linear {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hg : ContinuousOn g (Set.Icc (-1) 1)) (a b : ℝ) (k : ℕ) :
    coeff (fun x => a * f x + b * g x) k = a * coeff f k + b * coeff g k := by
  unfold coeff
  have hcf : ContinuousOn (fun θ => cos ((k : ℝ) * θ) * f (cos θ)) (Set.Icc 0 π) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hf.comp continuous_cos.continuousOn fun θ _ => ⟨neg_one_le_cos θ, cos_le_one θ⟩)
  have hcg : ContinuousOn (fun θ => cos ((k : ℝ) * θ) * g (cos θ)) (Set.Icc 0 π) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hg.comp continuous_cos.continuousOn fun θ _ => ⟨neg_one_le_cos θ, cos_le_one θ⟩)
  have hif : IntervalIntegrable (fun θ => cos ((k : ℝ) * θ) * f (cos θ)) volume 0 π :=
    hcf.intervalIntegrable_of_Icc pi_nonneg
  have hig : IntervalIntegrable (fun θ => cos ((k : ℝ) * θ) * g (cos θ)) volume 0 π :=
    hcg.intervalIntegrable_of_Icc pi_nonneg
  have hrw : (∫ θ in (0 : ℝ)..π, cos ((k : ℝ) * θ) * (a * f (cos θ) + b * g (cos θ))) =
      ∫ θ in (0 : ℝ)..π,
        (a * (cos ((k : ℝ) * θ) * f (cos θ)) + b * (cos ((k : ℝ) * θ) * g (cos θ))) :=
    intervalIntegral.integral_congr fun θ _ => by ring
  rw [hrw, intervalIntegral.integral_add (hif.const_mul a) (hig.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- `coeff f k = 0` for `k > P.natDegree` when `f = P.eval`. -/
theorem coeff_poly_eq_zero_of_gt (P : Polynomial ℝ) {k : ℕ} (hk : P.natDegree < k) :
    coeff (fun x => P.eval x) k = 0 := by
  suffices ∀ n (Q : Polynomial ℝ), Q.natDegree ≤ n → ∀ k, n < k →
      coeff (fun x => Q.eval x) k = 0 from this P.natDegree P le_rfl k hk
  intro n
  induction n with
  | zero =>
    intro Q hQ k hk
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)]
    have h0 : (fun x => (C (Q.coeff 0)).eval x) =
        fun x => Q.coeff 0 * (T ℝ ((0 : ℕ) : ℤ)).eval x + 0 * (fun _ => 0) x := by
      ext x; simp
    rw [h0, coeff_linear (continuousOn_eval _ _) continuousOn_const, coeff_T 0 k]
    simp [Nat.ne_of_gt hk]
  | succ n ih =>
    intro Q hQ k hk
    by_cases hdeg : Q.natDegree ≤ n
    · exact ih Q hdeg k (by omega)
    · have hEq : Q.natDegree = n + 1 := by omega
      have hT_deg : (T ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 := by
        rw [natDegree_T]; exact Int.natAbs_natCast (n + 1)
      have hT_lead : (T ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ n := by
        rw [leadingCoeff_T]; simp; omega
      let c : ℝ := Q.leadingCoeff / (2 : ℝ) ^ n
      let R : Polynomial ℝ := Q - C c * T ℝ ((n + 1 : ℕ) : ℤ)
      have hR_deg : R.natDegree ≤ n := by
        have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (by
          intro h0; rw [h0, natDegree_zero] at hEq; omega)) (by positivity)
        have hlead_eq : (C c * T ℝ ((n + 1 : ℕ) : ℤ)).leadingCoeff = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lead]
          dsimp only [c]; field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
        have hdeg_eq : (C c * T ℝ ((n + 1 : ℕ) : ℤ)).natDegree = n + 1 := by
          rw [Polynomial.natDegree_C_mul hc0, hT_deg]
        have hlt : R.natDegree < n + 1 := by
          have hsub := natDegree_sub_lt_of_eq (by rw [hEq, hdeg_eq]) (by omega) hlead_eq.symm
          dsimp only [R]
          omega
        omega
      have hQ_eq : (fun x => Q.eval x) =
          fun x => 1 * R.eval x + c * (T ℝ ((n + 1 : ℕ) : ℤ)).eval x := by
        ext x; simp [R]
      rw [hQ_eq, coeff_linear (continuousOn_eval _ _) (continuousOn_eval _ _),
        ih R hR_deg k (by omega), coeff_T (n + 1) k]
      simp [Nat.ne_of_gt hk]

/-- **Chebyshev truncation reproduces polynomials**: for `P.natDegree ≤ d`,
`(truncation P.eval d).eval x = P.eval x`. -/
theorem truncation_poly_eq (P : Polynomial ℝ) {d : ℕ} (hP : P.natDegree ≤ d) :
    truncation (fun x => P.eval x) d = P := by
  -- Both sides have degree `≤ d` and the same Chebyshev coefficients `c_k` for `0 ≤ k ≤ d`
  -- (and `0` for `k > d`), hence their difference has all Chebyshev coefficients `0`, so it is `0`.
  suffices ∀ (Q : Polynomial ℝ), (∀ k ≤ Q.natDegree, coeff (fun x => Q.eval x) k = 0) → Q = 0 by
    have hdiff_deg : (truncation (fun x => P.eval x) d - P).natDegree ≤ d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hP)
      unfold truncation
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk => ?_⟩
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add, natDegree_T]
      exact (Finset.mem_Icc.mp hk).2
    have hcoeff_trunc (k : ℕ) (hk : k ≤ d) :
        coeff (fun x => (truncation (fun x => P.eval x) d).eval x) k =
          coeff (fun x => P.eval x) k := by
      unfold truncation
      have hsum : (fun x => (C (coeff P.eval 0 / 2) +
            ∑ j ∈ Icc 1 d, C (coeff P.eval j) * T ℝ (j : ℤ)).eval x) =
          fun x => (coeff P.eval 0 / 2) * (T ℝ ((0 : ℕ) : ℤ)).eval x +
            1 * (∑ j ∈ Icc 1 d, C (coeff P.eval j) * T ℝ (j : ℤ)).eval x := by
        ext x; simp
      rw [hsum, coeff_linear (continuousOn_eval _ _) (continuousOn_eval _ _), coeff_T 0 k]
      have hlin_sum : ∀ (s : Finset ℕ) (a : ℕ → ℝ),
          coeff (fun x => (∑ j ∈ s, C (a j) * T ℝ (j : ℤ)).eval x) k =
            ∑ j ∈ s, a j * coeff (fun x => (T ℝ (j : ℤ)).eval x) k := by
        intro s a
        induction s using Finset.cons_induction with
        | empty => simp [coeff]
        | cons j s hjs ihs =>
          have hfn : (fun x => (∑ i ∈ Finset.cons j s hjs, C (a i) * T ℝ (i : ℤ)).eval x) =
              fun x => a j * (T ℝ (j : ℤ)).eval x +
                1 * (∑ i ∈ s, C (a i) * T ℝ (i : ℤ)).eval x := by
            ext x
            simp only [Finset.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, one_mul]
          rw [hfn, coeff_linear (continuousOn_eval _ _) (continuousOn_eval _ _),
            one_mul, ihs, Finset.sum_cons]
      rw [hlin_sum, one_mul]
      simp_rw [coeff_T]
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : ∑ j ∈ Icc 1 d, coeff P.eval j *
            (if (0 : ℕ) = j then if (0 : ℕ) = 0 then (2 : ℝ) else 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have := (Finset.mem_Icc.mp hj).1; simp [show (0 : ℕ) ≠ j by omega]
        rw [h0]; simp
      · have hk_mem : k ∈ Icc 1 d := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩
        rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk])
          (fun h => absurd hk_mem h)]
        simp [hk0]
    apply sub_eq_zero.mp
    refine this (truncation (fun x => P.eval x) d - P) fun k hk => ?_
    have hkd : k ≤ d := hk.trans hdiff_deg
    have hsub : (fun x => (truncation (fun x => P.eval x) d - P).eval x) =
        fun x => 1 * (truncation (fun x => P.eval x) d).eval x + (-1) * P.eval x := by
      ext x; simp; ring
    rw [hsub, coeff_linear (continuousOn_eval _ _) (continuousOn_eval _ _), hcoeff_trunc k hkd]
    ring
  intro Q hQ
  by_contra hQ0
  set n := Q.natDegree
  have hQ_sub : ∀ (m : ℕ), m = n → Q ≠ 0 → False := by
    intro m hm hne
    rcases m with _ | m
    · have hC := Polynomial.eq_C_of_natDegree_eq_zero hm.symm
      have hc0 := hQ 0 (by omega)
      rw [hC] at hc0
      have : (fun x => (C (Q.coeff 0)).eval x) =
        fun x => Q.coeff 0 * (T ℝ ((0 : ℕ) : ℤ)).eval x + 0 * (fun _ => 0) x := by
        ext x; simp
      rw [this, coeff_linear (continuousOn_eval _ _) continuousOn_const, coeff_T 0 0] at hc0
      simp only [ite_true, zero_mul, add_zero] at hc0
      have hq0 : Q.coeff 0 = 0 := by linarith
      rw [hC, hq0, map_zero] at hne
      exact hne rfl
    · have hT_deg : (T ℝ ((m + 1 : ℕ) : ℤ)).natDegree = m + 1 := by
        rw [natDegree_T]; exact Int.natAbs_natCast (m + 1)
      have hT_lead : (T ℝ ((m + 1 : ℕ) : ℤ)).leadingCoeff = (2 : ℝ) ^ m := by
        rw [leadingCoeff_T]; simp; omega
      let c : ℝ := Q.leadingCoeff / (2 : ℝ) ^ m
      let R : Polynomial ℝ := Q - C c * T ℝ ((m + 1 : ℕ) : ℤ)
      have hR_deg : R.natDegree ≤ m := by
        have hc0 : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne) (by positivity)
        have hlead_eq : (C c * T ℝ ((m + 1 : ℕ) : ℤ)).leadingCoeff = Q.leadingCoeff := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hT_lead]
          dsimp only [c]; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
        have hdeg_eq : (C c * T ℝ ((m + 1 : ℕ) : ℤ)).natDegree = m + 1 := by
          rw [Polynomial.natDegree_C_mul hc0, hT_deg]
        have hQdeg : Q.natDegree = m + 1 := hm.symm
        have hlt := natDegree_sub_lt_of_eq (by rw [hQdeg, hdeg_eq]) (by omega) hlead_eq.symm
        dsimp only [R]
        omega
      have hQ_eq : (fun x => Q.eval x) =
          fun x => 1 * R.eval x + c * (T ℝ ((m + 1 : ℕ) : ℤ)).eval x := by
        ext x; simp [R]
      have hcm := hQ (m + 1) (by omega)
      rw [hQ_eq, coeff_linear (continuousOn_eval _ _) (continuousOn_eval _ _),
        coeff_poly_eq_zero_of_gt R (by omega), coeff_T (m + 1) (m + 1)] at hcm
      simp only [ite_true, show m + 1 ≠ 0 by omega, ite_false, mul_zero, zero_add, mul_one] at hcm
      exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne) (by positivity) hcm
  exact hQ_sub n rfl hQ0

/-- **de la Vallée Poussin reproduces polynomials** of degree `≤ d` (for `d ≥ 1`). -/
theorem deLaValleePoussin_poly_eq (P : Polynomial ℝ) {d : ℕ} (hd : 1 ≤ d) (hP : P.natDegree ≤ d) :
    deLaValleePoussin (fun x => P.eval x) d = P := by
  have htrunc := truncation_poly_eq P hP
  conv_rhs => rw [← htrunc, truncation]
  rw [deLaValleePoussin]
  have h0 : dvpCoeff (fun x => P.eval x) d 0 = coeff (fun x => P.eval x) 0 := by
    simp only [dvpCoeff, Nat.zero_le, ite_true]
  rw [h0]
  congr 1
  have hsub : Icc 1 d ⊆ Icc 1 (2 * d - 1) := by
    intro k hk; simp only [mem_Icc] at hk ⊢; omega
  symm
  calc ∑ k ∈ Icc 1 d, C (coeff P.eval k) * T ℝ (k : ℤ)
      = ∑ k ∈ Icc 1 (2 * d - 1), C (coeff P.eval k) * T ℝ (k : ℤ) := by
        rw [Finset.sum_subset hsub]
        intro k hk hkd
        simp only [mem_Icc] at hk hkd
        rw [coeff_poly_eq_zero_of_gt P (by omega), map_zero, zero_mul]
    _ = ∑ k ∈ Icc 1 (2 * d - 1), C (dvpCoeff P.eval d k) * T ℝ (k : ℤ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases hkd : k ≤ d
        · simp only [dvpCoeff, hkd, ite_true]
        · have hcp : coeff P.eval k = 0 := coeff_poly_eq_zero_of_gt P (by omega)
          simp only [dvpCoeff, hkd, hcp, mul_zero, ite_self]

/-! ### Fejér kernel and de la Vallée Poussin operator bound (`4 ε_d(f)`) -/

/-- The **Dirichlet kernel** `D_n(φ) = 1 + 2 ∑_{k=1}^n cos(k φ)`. -/
@[expose] noncomputable def dirichletKernel (n : ℕ) (φ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Icc 1 n, cos ((k : ℝ) * φ)

/-- Continuity of the Dirichlet kernel `D_n`. -/
@[fun_prop] theorem continuous_dirichletKernel (n : ℕ) : Continuous (dirichletKernel n) := by
  unfold dirichletKernel
  refine continuous_const.add (continuous_const.mul ?_)
  classical
  induction (Icc 1 n) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    exact (continuous_cos.comp (continuous_const.mul continuous_id)).add ih

/-- Even symmetry of the Dirichlet kernel: `D_n(-φ) = D_n(φ)`. -/
@[simp] theorem dirichletKernel_neg (n : ℕ) (φ : ℝ) :
    dirichletKernel n (-φ) = dirichletKernel n φ := by
  unfold dirichletKernel; simp only [mul_neg, cos_neg]

/-- Trigonometric telescoping identity `(1 + 2 ∑_{k=1}^n cos(k φ)) sin(φ/2) = sin((n + 1/2) φ)`. -/
theorem dirichletKernel_mul_sin_half (n : ℕ) (φ : ℝ) :
    dirichletKernel n φ * sin (φ / 2) = sin (((n : ℝ) + 1 / 2) * φ) := by
  unfold dirichletKernel
  have htele : 2 * (∑ k ∈ Icc 1 n, cos ((k : ℝ) * φ)) * sin (φ / 2) =
      sin (((n : ℝ) + 1 / 2) * φ) - sin (φ / 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    have hterm (k : ℕ) :
        2 * cos ((k : ℝ) * φ) * sin (φ / 2) =
          sin (((k : ℝ) + 1 / 2) * φ) - sin ((((k : ℝ) - 1 : ℝ) + 1 / 2) * φ) := by
      have := Real.sin_add_sin (((k : ℝ) + 1 / 2) * φ) (-((((k : ℝ) - 1 : ℝ) + 1 / 2) * φ))
      rw [Real.sin_neg] at this
      have h1 : (((k : ℝ) + 1 / 2) * φ + -((((k : ℝ) - 1 : ℝ) + 1 / 2) * φ)) / 2 = φ / 2 := by
        ring
      have h2 : (((k : ℝ) + 1 / 2) * φ - -((((k : ℝ) - 1 : ℝ) + 1 / 2) * φ)) / 2 =
          (k : ℝ) * φ := by ring
      rw [h1, h2] at this; linarith
    simp_rw [hterm]
    have hsum := Finset.sum_range_sub (fun k => sin (((k : ℝ) + 1 / 2) * φ)) n
    have hshift : ∑ k ∈ Icc 1 n, (sin (((k : ℝ) + 1 / 2) * φ) -
        sin ((((k : ℝ) - 1 : ℝ) + 1 / 2) * φ)) =
        ∑ k ∈ range n, (sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * φ) -
          sin (((k : ℝ) + 1 / 2) * φ)) := by
      refine Finset.sum_nbij (· - 1) (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ h => ?_)
        (fun k hk => ?_) (fun k hk => ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at h; omega
      · rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp only; omega⟩
      · rw [Finset.mem_Icc] at hk
        have hk_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk.1, Nat.cast_one]
        have hk_eq2 : (((k - 1 + 1 : ℕ) : ℝ)) = (k : ℝ) := by
          exact_mod_cast (show k - 1 + 1 = k by omega)
        rw [hk_eq2, hk_eq]
    rw [hshift, hsum]; simp [one_div]; ring_nf
  linarith

/-- The **Fejér kernel** `F_n(φ) = (1 / (n + 1)) ∑_{l=0}^n D_l(φ)`. -/
private noncomputable def fejerKernel (n : ℕ) (φ : ℝ) : ℝ :=
  (1 / (n + 1 : ℝ)) * ∑ l ∈ range (n + 1), dirichletKernel l φ

/-- **Fejér kernel identity**: `(n + 1) F_n(φ) = ‖∑_{j=0}^n exp(i j φ)‖² ≥ 0`. -/
private theorem fejerKernel_nonneg (n : ℕ) (φ : ℝ) : 0 ≤ fejerKernel n φ := by
  have hsq : ∑ l ∈ range (n + 1), dirichletKernel l φ =
      Complex.normSq (∑ j ∈ range (n + 1), Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ))) := by
    have hnorm : Complex.normSq (∑ j ∈ range (n + 1), Complex.exp (Complex.I * (j : ℂ) * (φ : ℂ))) =
        (∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1),
          Complex.exp (Complex.I * ((j : ℂ) - (m : ℂ)) * (φ : ℂ))).re := by
      rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, ← Complex.star_def,
        star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
      ring
    rw [hnorm]
    have hre : (∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1),
        Complex.exp (Complex.I * ((j : ℂ) - (m : ℂ)) * (φ : ℂ))).re =
        ∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1), cos (((j : ℝ) - (m : ℝ)) * φ) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have he : Complex.I * ((j : ℂ) - (m : ℂ)) * (φ : ℂ) =
        ((((j : ℝ) - (m : ℝ)) * φ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [he, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, zero_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hre]
    clear hnorm hre
    induction n with
    | zero => simp [dirichletKernel]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      have hsplit : ∑ j ∈ range (n + 1), ∑ m ∈ range (n + 2), cos (((j : ℝ) - (m : ℝ)) * φ) =
          (∑ j ∈ range (n + 1), ∑ m ∈ range (n + 1), cos (((j : ℝ) - (m : ℝ)) * φ)) +
            ∑ j ∈ range (n + 1), cos (((j : ℝ) - ((n + 1 : ℕ) : ℝ)) * φ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ _
      rw [hsplit]
      conv_rhs => arg 2; rw [Finset.sum_range_succ]
      rw [sub_self, zero_mul, cos_zero]
      have hsymm : ∑ x ∈ range (n + 1), cos (((x : ℝ) - ((n + 1 : ℕ) : ℝ)) * φ) =
          ∑ x ∈ range (n + 1), cos ((((n + 1 : ℕ) : ℝ) - (x : ℝ)) * φ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← cos_neg]; congr 1; ring
      rw [hsymm, show dirichletKernel (n + 1) φ =
          1 + 2 * ∑ k ∈ Icc 1 (n + 1), cos ((k : ℝ) * φ) from rfl]
      have hreidx : ∑ x ∈ range (n + 1), cos ((((n + 1 : ℕ) : ℝ) - (x : ℝ)) * φ) =
          ∑ k ∈ Icc 1 (n + 1), cos ((k : ℝ) * φ) := by
        refine Finset.sum_nbij (fun x => n + 1 - x) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_)
          (fun k hk => ?_) (fun x hx => ?_)
        · rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_coe, Finset.mem_range] at hx₁ hx₂; dsimp only at h; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hk
          refine ⟨n + 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp only; omega
        · rw [Finset.mem_range] at hx; rw [Nat.cast_sub (by omega)]
      rw [hreidx]; ring
  rw [fejerKernel, hsq]
  exact mul_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- Integral of `dirichletKernel` over `[0, π]` is `π`. -/
private theorem integral_dirichletKernel (l : ℕ) :
    ∫ φ in (0 : ℝ)..π, dirichletKernel l φ = π := by
  unfold dirichletKernel
  have hi (k : ℕ) : IntervalIntegrable (fun φ => cos ((k : ℝ) * φ)) volume 0 π :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π
  have hsum_i : IntervalIntegrable (fun φ => ∑ k ∈ Icc 1 l, cos ((k : ℝ) * φ)) volume 0 π :=
    intervalIntegrable_finset_sum (Icc 1 l) (fun k φ => cos ((k : ℝ) * φ)) fun k _ => hi k
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsum_i.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun k _ => hi k)]
  have hzero : ∑ k ∈ Icc 1 l, ∫ φ in (0 : ℝ)..π, cos ((k : ℝ) * φ) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have h := integral_cos_mul_cos_of_ne (show k ≠ 0 by omega)
    simpa only [Nat.cast_zero, zero_mul, cos_zero, mul_one] using h
  rw [hzero, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Integral of `fejerKernel` over `[0, π]` is `π`. -/
private theorem integral_fejerKernel (n : ℕ) :
    ∫ φ in (0 : ℝ)..π, fejerKernel n φ = π := by
  unfold fejerKernel
  have hi (l : ℕ) : IntervalIntegrable (dirichletKernel l) volume 0 π := by
    unfold dirichletKernel
    have hsum_i : IntervalIntegrable (fun φ => ∑ k ∈ Icc 1 l, cos ((k : ℝ) * φ)) volume 0 π :=
      intervalIntegrable_finset_sum (Icc 1 l) (fun k φ => cos ((k : ℝ) * φ)) fun k _ =>
        (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π
    exact intervalIntegrable_const.add (hsum_i.const_mul 2)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun l _ => hi l)]
  simp_rw [integral_dirichletKernel]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

/-- Integral representation of Chebyshev truncation `S_l(f)(cos θ)`. -/
theorem truncation_eval_cos {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (l : ℕ) (θ : ℝ) :
    (truncation f l).eval (cos θ) =
      (1 / (2 * π)) * ∫ φ in (-π)..π, f (cos (θ - φ)) * dirichletKernel l φ := by
  have hcont_f : Continuous (fun u : ℝ => f (cos u)) :=
    hf.comp_continuous continuous_cos fun u => ⟨neg_one_le_cos u, cos_le_one u⟩
  have hperiod (k : ℕ) :
      ∫ φ in (-π)..π, f (cos (θ - φ)) * cos ((k : ℝ) * φ) =
        2 * cos ((k : ℝ) * θ) * ∫ u in (0 : ℝ)..π, cos ((k : ℝ) * u) * f (cos u) := by
    have hshift : ∫ φ in (-π)..π, f (cos (θ - φ)) * cos ((k : ℝ) * φ) =
        ∫ u in (θ - π)..(θ + π), f (cos u) * cos ((k : ℝ) * (θ - u)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u => f (cos u) * cos ((k : ℝ) * (θ - u))) θ (a := -π) (b := π)
      simpa only [sub_sub_cancel, sub_neg_eq_add] using h1
    have hper_fn : Function.Periodic (fun u => f (cos u) * cos ((k : ℝ) * (θ - u))) (2 * π) := by
      intro u
      have h1 : cos (u + 2 * π) = cos u := Real.cos_add_two_pi u
      have h2 : cos ((k : ℝ) * (θ - (u + 2 * π))) = cos ((k : ℝ) * (θ - u)) := by
        rw [show (k : ℝ) * (θ - (u + 2 * π)) = (k : ℝ) * (θ - u) + (-((k : ℤ) : ℝ)) * (2 * π) by
          push_cast; ring]
        simpa [mul_assoc] using Real.cos_add_int_mul_two_pi ((k : ℝ) * (θ - u)) (-(k : ℤ))
      dsimp only
      rw [h1, h2]
    have hper_int : ∫ u in (θ - π)..(θ + π), f (cos u) * cos ((k : ℝ) * (θ - u)) =
        ∫ u in (-π)..π, f (cos u) * cos ((k : ℝ) * (θ - u)) := by
      have := hper_fn.intervalIntegral_add_eq (θ - π) (-π)
      have hlen1 : θ - π + 2 * π = θ + π := by ring
      have hlen2 : -π + 2 * π = π := by ring
      rw [hlen1, hlen2] at this
      exact this
    rw [hshift, hper_int]
    have hexp : ∀ u, f (cos u) * cos ((k : ℝ) * (θ - u)) =
        cos ((k : ℝ) * θ) * (cos ((k : ℝ) * u) * f (cos u)) +
          sin ((k : ℝ) * θ) * (sin ((k : ℝ) * u) * f (cos u)) := by
      intro u; rw [mul_sub, Real.cos_sub]; ring
    simp_rw [hexp]
    have hi1 : IntervalIntegrable (fun u => cos ((k : ℝ) * θ) * (cos ((k : ℝ) * u) * f (cos u)))
        volume (-π) π :=
      (continuous_const.mul
        ((continuous_cos.comp (continuous_const.mul continuous_id)).mul
          hcont_f)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u => sin ((k : ℝ) * θ) * (sin ((k : ℝ) * u) * f (cos u)))
        volume (-π) π :=
      (continuous_const.mul
        ((continuous_sin.comp (continuous_const.mul continuous_id)).mul
          hcont_f)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hodd : ∫ u in (-π)..π, sin ((k : ℝ) * u) * f (cos u) = 0 := by
      have hcsin : Continuous fun u : ℝ => sin ((k : ℝ) * u) * f (cos u) :=
        (continuous_sin.comp (continuous_const.mul continuous_id)).mul hcont_f
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hcsin.intervalIntegrable (μ := volume) (-π) 0)
        (hcsin.intervalIntegrable (μ := volume) 0 π)).symm
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun u => sin ((k : ℝ) * u) * f (cos u))
      simp only [mul_neg, sin_neg, cos_neg, neg_mul, neg_zero] at hneg
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    have heven : ∫ u in (-π)..π, cos ((k : ℝ) * u) * f (cos u) =
        2 * ∫ u in (0 : ℝ)..π, cos ((k : ℝ) * u) * f (cos u) := by
      have hccos : Continuous fun u : ℝ => cos ((k : ℝ) * u) * f (cos u) :=
        (continuous_cos.comp (continuous_const.mul continuous_id)).mul hcont_f
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hccos.intervalIntegrable (μ := volume) (-π) 0)
        (hccos.intervalIntegrable (μ := volume) 0 π)).symm
      have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
        (fun u => cos ((k : ℝ) * u) * f (cos u))
      simp only [mul_neg, cos_neg, neg_zero] at hneg
      linarith
    rw [hodd, heven, mul_zero, add_zero]; ring
  unfold truncation dirichletKernel
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum,
    Polynomial.eval_mul, T_real_cos, Int.cast_natCast]
  have hi_k (k : ℕ) : IntervalIntegrable (fun φ => f (cos (θ - φ)) * cos ((k : ℝ) * φ))
      volume (-π) π :=
    ((hcont_f.comp (continuous_const.sub continuous_id)).mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h1 : ∀ φ, f (cos (θ - φ)) * (1 + 2 * ∑ k ∈ Icc 1 l, cos ((k : ℝ) * φ)) =
      f (cos (θ - φ)) * cos (((0 : ℕ) : ℝ) * φ) +
        2 * ∑ k ∈ Icc 1 l, f (cos (θ - φ)) * cos ((k : ℝ) * φ) := by
    intro φ
    rw [Nat.cast_zero, zero_mul, cos_zero, mul_one, mul_add, mul_one, ← mul_assoc,
      mul_comm (f (cos (θ - φ))) 2, mul_assoc, Finset.mul_sum]
  simp_rw [h1]
  have hsum_i : IntervalIntegrable
      (fun φ => ∑ k ∈ Icc 1 l, f (cos (θ - φ)) * cos ((k : ℝ) * φ)) volume (-π) π :=
    intervalIntegrable_finset_sum (Icc 1 l) (fun k φ => f (cos (θ - φ)) * cos ((k : ℝ) * φ))
      fun k _ => hi_k k
  rw [intervalIntegral.integral_add (hi_k 0) (hsum_i.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun k _ => hi_k k)]
  simp_rw [hperiod]
  unfold coeff
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, one_mul, Finset.mul_sum]
  rw [mul_add]
  congr 1
  · field_simp [pi_ne_zero]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [pi_ne_zero]

/-- Integral representation of the Fejér mean `(1 / (n + 1)) ∑_{l=0}^n S_l(f)(cos θ)`. -/
private theorem fejerMean_eval_cos {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (n : ℕ) (θ : ℝ) :
    (1 / (n + 1 : ℝ)) * ∑ l ∈ range (n + 1), (truncation f l).eval (cos θ) =
      (1 / (2 * π)) * ∫ φ in (-π)..π, f (cos (θ - φ)) * fejerKernel n φ := by
  have hcont_f : Continuous (fun u : ℝ => f (cos u)) :=
    hf.comp_continuous continuous_cos fun u => ⟨neg_one_le_cos u, cos_le_one u⟩
  have hi (l : ℕ) : IntervalIntegrable (fun φ => f (cos (θ - φ)) * dirichletKernel l φ)
      volume (-π) π := by
    refine ((hcont_f.comp (continuous_const.sub continuous_id)).mul ?_).intervalIntegrable _ _
    unfold dirichletKernel
    fun_prop
  simp_rw [truncation_eval_cos hf]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun l _ => hi l)]
  unfold fejerKernel
  simp_rw [Finset.mul_sum, mul_left_comm (f (cos (θ - _))) (1 / (n + 1 : ℝ)), ← Finset.mul_sum]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Operator norm bound for the Fejér mean: `|(1/(n+1)) ∑_{l=0}^n S_l(g)(x)| ≤ B` when `|g| ≤ B`. -/
private theorem abs_fejerMean_le {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1) 1))
    {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ B) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(1 / (n + 1 : ℝ)) * ∑ l ∈ range (n + 1), (truncation g l).eval x| ≤ B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (g 0)).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  let θ := arccos x
  rw [← cos_arccos hx.1 hx.2, fejerMean_eval_cos hg n θ]
  have hpi : (-π : ℝ) ≤ π := by linarith [pi_pos]
  have hcont_g : Continuous (fun u : ℝ => g (cos u)) :=
    hg.comp_continuous continuous_cos fun u => ⟨neg_one_le_cos u, cos_le_one u⟩
  have hcont_F : Continuous (fejerKernel n) := by
    unfold fejerKernel dirichletKernel
    fun_prop
  have hle : |∫ φ in (-π)..π, g (cos (θ - φ)) * fejerKernel n φ| ≤
      ∫ φ in (-π)..π, B * fejerKernel n φ := by
    calc |∫ φ in (-π)..π, g (cos (θ - φ)) * fejerKernel n φ|
        ≤ ∫ φ in (-π)..π, |g (cos (θ - φ)) * fejerKernel n φ| :=
          intervalIntegral.abs_integral_le_integral_abs hpi
      _ ≤ ∫ φ in (-π)..π, B * fejerKernel n φ := by
          refine intervalIntegral.integral_mono_on hpi
            (((hcont_g.comp (continuous_const.sub continuous_id)).mul
              hcont_F).abs.intervalIntegrable _ _)
            ((continuous_const.mul hcont_F).intervalIntegrable _ _) fun φ _ => ?_
          rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg n φ)]
          exact mul_le_mul_of_nonneg_right
            (hB (cos (θ - φ)) ⟨neg_one_le_cos _, cos_le_one _⟩) (fejerKernel_nonneg n φ)
  have hint_F : ∫ φ in (-π)..π, fejerKernel n φ = 2 * π := by
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont_F.intervalIntegrable (μ := volume) (-π) 0)
      (hcont_F.intervalIntegrable (μ := volume) 0 π)).symm
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) (fejerKernel n)
    have heven : ∀ φ, fejerKernel n (-φ) = fejerKernel n φ := by
      intro φ; simp [fejerKernel, dirichletKernel, mul_neg, cos_neg]
    simp_rw [heven, neg_zero] at hneg
    rw [hsplit, ← hneg, integral_fejerKernel]; ring
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * π))]
  rw [intervalIntegral.integral_const_mul, hint_F] at hle
  calc (1 / (2 * π)) * |∫ φ in (-π)..π, g (cos (θ - φ)) * fejerKernel n φ|
      ≤ (1 / (2 * π)) * (B * (2 * π)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = B := by field_simp [pi_ne_zero]

/-- **de la Vallée Poussin equals `2 K_{2d-1} - K_{d-1}`** on `[-1, 1]`. -/
private theorem deLaValleePoussin_eq_fejer (f : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (x : ℝ) :
    (deLaValleePoussin f d).eval x =
      2 * ((1 / (2 * d : ℝ)) * ∑ l ∈ range (2 * d), (truncation f l).eval x) -
        ((1 / (d : ℝ)) * ∑ l ∈ range d, (truncation f l).eval x) := by
  have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- First show `deLaValleePoussin f d = (1/d) ∑_{l=d}^{2d-1} truncation f l`.
  have hsum_split : (∑ l ∈ range (2 * d), (truncation f l).eval x) -
      (∑ l ∈ range d, (truncation f l).eval x) =
      ∑ l ∈ Icc d (2 * d - 1), (truncation f l).eval x := by
    have hr : range (2 * d) = range d ∪ Icc d (2 * d - 1) := by
      ext l; simp only [mem_range, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (range d) (Icc d (2 * d - 1)) := by
      rw [Finset.disjoint_left]; intro l hl1 hl2
      simp only [mem_range, mem_Icc] at hl1 hl2; omega
    rw [hr, Finset.sum_union hdisj, add_sub_cancel_left]
  have hrhs : 2 * ((1 / (2 * d : ℝ)) * ∑ l ∈ range (2 * d), (truncation f l).eval x) -
      ((1 / (d : ℝ)) * ∑ l ∈ range d, (truncation f l).eval x) =
      (1 / (d : ℝ)) * ∑ l ∈ Icc d (2 * d - 1), (truncation f l).eval x := by
    rw [← hsum_split]; field_simp [hd_pos]
  rw [hrhs]
  unfold truncation
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum,
    Polynomial.eval_mul]
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show 2 * d - 1 + 1 - d = d by omega, nsmul_eq_mul]
  have hswap : ∑ l ∈ Icc d (2 * d - 1), ∑ k ∈ Icc 1 l, coeff f k * (T ℝ (k : ℤ)).eval x =
      ∑ k ∈ Icc 1 (2 * d - 1),
        ((if k ≤ d then (d : ℝ) else ((2 * d -
          k : ℕ) : ℝ)) * (coeff f k * (T ℝ (k : ℤ)).eval x)) := by
    have hext (l : ℕ) (hl : l ∈ Icc d (2 * d - 1)) :
        ∑ k ∈ Icc 1 l, coeff f k * (T ℝ (k : ℤ)).eval x =
          ∑ k ∈ Icc 1 (2 * d - 1), if k ≤ l then coeff f k * (T ℝ (k : ℤ)).eval x else 0 := by
      have hsub : Icc 1 l ⊆ Icc 1 (2 * d - 1) := by
        intro k hk; simp only [mem_Icc] at hk hl ⊢; omega
      rw [← Finset.sum_filter, show (Icc 1 (2 * d - 1)).filter (· ≤ l) = Icc 1 l by
        ext k; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hl).2; omega]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    by_cases hkd : k ≤ d
    · simp only [hkd, ite_true]
      have hfilt : (Icc d (2 * d - 1)).filter (fun l => k ≤ l) = Icc d (2 * d - 1) := by
        ext l; simp only [mem_filter, mem_Icc]; omega
      rw [hfilt, Nat.card_Icc, show 2 * d - 1 + 1 - d = d by omega]
    · simp only [hkd, ite_false]
      have hfilt : (Icc d (2 * d - 1)).filter (fun l => k ≤ l) = Icc k (2 * d - 1) := by
        ext l; simp only [mem_filter, mem_Icc]; omega
      rw [hfilt, Nat.card_Icc, show 2 * d - 1 + 1 - k = 2 * d - k by omega]
  rw [hswap, mul_add, Finset.mul_sum]
  unfold deLaValleePoussin
  simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum,
    Polynomial.eval_mul]
  congr 1
  · simp only [dvpCoeff, Nat.zero_le, ite_true]; field_simp [hd_pos]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 := (Finset.mem_Icc.mp hk).2
    have hklt : k < 2 * d := by omega
    by_cases hkd : k ≤ d
    · simp only [dvpCoeff, hkd, ite_true]; field_simp [hd_pos]
    · simp only [dvpCoeff, hkd, hklt, ite_false, ite_true]; field_simp [hd_pos]

/-- **de la Vallée Poussin uniform approximation bound** (Rivlin, Exercise 3.4.7):
for any continuous `f : [-1, 1] → ℝ`, degree `d ≥ 1`, and polynomial `P` of degree at most `d`
with `|f x - P.eval x| ≤ B` on `[-1, 1]`, we have `|f x - (deLaValleePoussin f d).eval x| ≤ 4 * B`
for all `x ∈ [-1, 1]`. -/
theorem abs_sub_deLaValleePoussin_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {d : ℕ} (hd : 1 ≤ d) {P : Polynomial ℝ} (hP : P.natDegree ≤ d)
    {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - (deLaValleePoussin f d).eval x| ≤ 4 * B := by
  intro x hx
  let g : ℝ → ℝ := fun y => f y - P.eval y
  have hg : ContinuousOn g (Set.Icc (-1) 1) := hf.sub (continuousOn_eval P _)
  have hdvp_lin : (deLaValleePoussin f d).eval x - P.eval x = (deLaValleePoussin g d).eval x := by
    have hPeq := deLaValleePoussin_poly_eq P hd hP
    rw [deLaValleePoussin_eq_fejer f hd x, deLaValleePoussin_eq_fejer g hd x,
      ← hPeq, deLaValleePoussin_eq_fejer P.eval hd x]
    have htr (l : ℕ) : (truncation g l).eval x =
      (truncation f l).eval x - (truncation P.eval l).eval x := by
      unfold truncation
      simp only [Polynomial.eval_add, Polynomial.eval_C, eval_finset_sum,
        Polynomial.eval_mul]
      have hc (k : ℕ) : coeff g k = coeff f k - coeff P.eval k := by
        have hg_eq : g = fun y => 1 * f y + (-1) * P.eval y := by ext y; dsimp [g]; ring
        rw [hg_eq, coeff_linear hf (continuousOn_eval P _)]
        ring
      simp_rw [hc]
      rw [sub_div]
      have : ∀ k, (coeff f k - coeff P.eval k) * (T ℝ (k : ℤ)).eval x =
          coeff f k * (T ℝ (k : ℤ)).eval x - coeff P.eval k * (T ℝ (k : ℤ)).eval x :=
            fun k => by ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib]; ring
    simp_rw [htr, Finset.sum_sub_distrib]; ring
  have hV_g : |(deLaValleePoussin g d).eval x| ≤ 3 * B := by
    rw [deLaValleePoussin_eq_fejer g hd x]
    have h1 := abs_fejerMean_le hg hB (2 * d - 1) hx
    have h2 := abs_fejerMean_le hg hB (d - 1) hx
    have he1 : 2 * d - 1 + 1 = 2 * d := by omega
    have he2 : d - 1 + 1 = d := by omega
    have he1' : ((2 * d - 1 : ℕ) : ℝ) + 1 = (2 * d : ℝ) := by exact_mod_cast he1
    have he2' : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast he2
    rw [he1, he1'] at h1
    rw [he2, he2'] at h2
    have htri := abs_sub (2 * ((1 / (2 * d : ℝ)) * ∑ l ∈ range (2 * d), (truncation g l).eval x))
      ((1 / (d : ℝ)) * ∑ l ∈ range d, (truncation g l).eval x)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have hrew : f x - (deLaValleePoussin f d).eval x = g x - (deLaValleePoussin g d).eval x := by
    dsimp only [g]; linarith [hdvp_lin]
  rw [hrew]
  calc |g x - (deLaValleePoussin g d).eval x|
      ≤ |g x| + |(deLaValleePoussin g d).eval x| := abs_sub _ _
    _ ≤ B + 3 * B := add_le_add (hB x hx) hV_g
    _ = 4 * B := by ring


/-- **Asymptotically optimal Chebyshev truncation under coefficient decay**
(Rivlin, Eq. (3.44)): if `f` has a uniformly convergent Chebyshev series on `[-1, 1]` with
`∑_{j ≥ 2} |c_{d+j}(f)| ≤ η |c_{d+1}(f)|`, then for any polynomial `P` of degree `≤ d` with
`|f - P| ≤ B` on `[-1, 1]`, we have `|f x - (truncation f d).eval x| ≤ (4 / π) * (1 + η) * B`. -/
theorem abs_sub_truncation_le_of_coeff_decay {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    {d : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (htail : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - (truncation f d).eval x| ≤ (1 + η) * |coeff f (d + 1)|)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ d)
    {B : ℝ} (hB : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x - P.eval x| ≤ B) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      |f x - (truncation f d).eval x| ≤ (4 / π) * (1 + η) * B := by
  intro x hx
  have hB_nn : 0 ≤ B := (abs_nonneg (f 0 - P.eval 0)).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  have hc : |coeff f (d + 1)| ≤ (4 / π) * B := by
    have heq : coeff f (d + 1) = coeff (fun y => f y - P.eval y) (d + 1) := by
      have hg_eq : (fun y => f y - P.eval y) = fun y => 1 * f y + (-1) * P.eval y := by
        ext y; ring
      rw [hg_eq, coeff_linear hf (continuousOn_eval P _),
        coeff_poly_eq_zero_of_gt P (by omega)]
      ring
    rw [heq]
    unfold coeff
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π)]
    have hle : |∫ θ in (0 : ℝ)..π, cos (((d + 1 : ℕ) : ℝ) * θ) * (f (cos θ) - P.eval (cos θ))| ≤
        B * ∫ θ in (0 : ℝ)..π, |cos (((d + 1 : ℕ) : ℝ) * θ)| := by
      rw [← intervalIntegral.integral_const_mul]
      calc |∫ θ in (0 : ℝ)..π, cos (((d + 1 : ℕ) : ℝ) * θ) * (f (cos θ) - P.eval (cos θ))|
          ≤ ∫ θ in (0 : ℝ)..π, |cos (((d + 1 : ℕ) : ℝ) * θ) * (f (cos θ) - P.eval (cos θ))| :=
            intervalIntegral.abs_integral_le_integral_abs pi_nonneg
        _ ≤ ∫ θ in (0 : ℝ)..π, B * |cos (((d + 1 : ℕ) : ℝ) * θ)| := by
            refine intervalIntegral.integral_mono_on pi_nonneg ?_ ?_ fun θ _ => ?_
            · exact (continuous_abs.comp_continuousOn
                ((continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.mul
                  ((hf.sub (continuousOn_eval P _)).comp continuous_cos.continuousOn
                    fun θ _ => ⟨neg_one_le_cos θ, cos_le_one θ⟩))).intervalIntegrable_of_Icc
                pi_nonneg
            · exact (continuous_const.mul
                (continuous_cos.comp (continuous_const.mul continuous_id)).abs).intervalIntegrable
                _ _
            · rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right
                (hB (cos θ) ⟨neg_one_le_cos θ, cos_le_one θ⟩) (abs_nonneg _)
    have hcos_int : ∫ θ in (0 : ℝ)..π, |cos (((d + 1 : ℕ) : ℝ) * θ)| = 2 := by
      have hm_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_left (fun u => |cos u|) hm_pos.ne'
        (a := (0 : ℝ)) (b := π)
      rw [mul_zero] at hcomp
      have hsum : ∫ u in (0 : ℝ)..(((d + 1 : ℕ) : ℝ) * π), |cos u| =
          ∑ k ∈ range (d + 1), ∫ u in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), |cos u| := by
        have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * π)
          (n := d + 1) (f := fun u => |cos u|) (fun k _ =>
            (continuous_cos.abs).intervalIntegrable (μ := volume) _ _)
        simpa using this.symm
      have hterm (k : ℕ) : ∫ u in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), |cos u| = 2 := by
        have hshift := intervalIntegral.integral_comp_add_right (fun u => |cos u|)
          ((k : ℝ) * π) (a := 0) (b := π)
        rw [zero_add, show π + (k : ℝ) * π = ((k + 1 : ℕ) : ℝ) * π by push_cast; ring] at hshift
        have hpk : Function.Periodic (fun u => |cos u|) ((k : ℝ) * π) := by
          have hp1 : Function.Periodic (fun u => |cos u|) π := fun u => by
            dsimp only
            rw [Real.cos_add_pi, abs_neg]
          simpa [nsmul_eq_mul] using hp1.nat_mul k
        rw [← hshift]
        have heq1 : ∫ u in (0 : ℝ)..π, |cos (u + (k : ℝ) * π)| = ∫ u in (0 : ℝ)..π, |cos u| :=
          intervalIntegral.integral_congr fun u _ => by simpa [add_comm] using hpk u
        rw [heq1]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (continuous_cos.abs.intervalIntegrable (μ := volume) 0 (π / 2))
          (continuous_cos.abs.intervalIntegrable (μ := volume) (π / 2) π)).symm
        have h1 : ∫ u in (0 : ℝ)..(π / 2), |cos u| = 1 := by
          have hc1 : ∫ u in (0 : ℝ)..(π / 2), |cos u| = ∫ u in (0 : ℝ)..(π / 2), cos u :=
            intervalIntegral.integral_congr fun u hu => by
              rw [Set.uIcc_of_le (by positivity)] at hu
              exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], hu.2⟩)
          rw [hc1, integral_cos]; simp
        have h2 : ∫ u in (π / 2)..π, |cos u| = 1 := by
          have hc2 : ∫ u in (π / 2)..π, |cos u| = ∫ u in (π / 2)..π, -cos u :=
            intervalIntegral.integral_congr fun u hu => by
              rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
              have hle0 : cos u ≤ 0 := by
                have := Real.cos_nonneg_of_mem_Icc (x := u - π)
                  ⟨by linarith [hu.1], by linarith [hu.2, pi_pos]⟩
                rw [Real.cos_sub_pi] at this
                linarith
              exact abs_of_nonpos hle0
          rw [hc2, intervalIntegral.integral_neg, integral_cos]; simp
        linarith
      rw [hsum, Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at hcomp
      rw [smul_eq_mul] at hcomp
      have hmul_eq : ((d + 1 : ℕ) : ℝ)⁻¹ * (((d + 1 : ℕ) : ℝ) * 2) = 2 := by
        field_simp [hm_pos.ne']
      linarith
    rw [hcos_int] at hle
    calc (2 / π) * |∫ θ in (0 : ℝ)..π, cos (((d + 1 : ℕ) : ℝ) * θ) * (f (cos θ) - P.eval (cos θ))|
        ≤ (2 / π) * (B * 2) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (4 / π) * B := by ring
  calc |f x - (truncation f d).eval x|
      ≤ (1 + η) * |coeff f (d + 1)| := htail x hx
    _ ≤ (1 + η) * ((4 / π) * B) := mul_le_mul_of_nonneg_left hc (by linarith)
    _ = (4 / π) * (1 + η) * B := by ring


/-! ### Composite trapezium quadrature error bound -/

/-- **Composite trapezium sum** on `[a, b]` with `m` equal subintervals (`m ≥ 1`). -/
@[expose] noncomputable def trapeziumSum (F : ℝ → ℝ) (a b : ℝ) (m : ℕ) : ℝ :=
  let h := (b - a) / (m : ℝ)
  h * (F a / 2 + (∑ l ∈ Icc 1 (m - 1), F (a + (l : ℝ) * h)) + F b / 2)

/-- **Composite trapezium error bound** (Süli–Mayers, Section 7.5): for any `C²` function `F`
on `[a, b]` with `|F''(t)| ≤ M`, `|∫_a^b F(t) dt - trapeziumSum F a b m| ≤ (b - a)³ M / (12 m²)`. -/
theorem abs_integral_sub_trapeziumSum_le {F F' F'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hF' : ContinuousOn F' (Set.Icc a b))
    (hF'' : ContinuousOn F'' (Set.Icc a b))
    (h1 : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t)
    (h2 : ∀ t ∈ Set.Icc a b, HasDerivAt F' (F'' t) t)
    (hM : ∀ t ∈ Set.Icc a b, |F'' t| ≤ M)
    {m : ℕ} (hm : 1 ≤ m) :
    |(∫ t in a..b, F t) - trapeziumSum F a b m| ≤ (b - a) ^ 3 * M / (12 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_nn : 0 ≤ M := (abs_nonneg (F'' a)).trans (hM a ⟨le_rfl, hab⟩)
  -- Single-interval Peano kernel bound on `[x0, x1] ⊆ [a, b]`.
  have hstep (x0 x1 : ℝ) (hx01 : x0 ≤ x1) (hxa : a ≤ x0) (hxb : x1 ≤ b) :
      |(∫ t in x0..x1, F t) - ((x1 - x0) / 2) * (F x0 + F x1)| ≤ (x1 - x0) ^ 3 * M / 12 := by
    let p : ℝ → ℝ := fun t => (t - x0) * (t - x1) / 2
    let p' : ℝ → ℝ := fun t => t - (x0 + x1) / 2
    have hp_d (t : ℝ) (_ : t ∈ Set.uIcc x0 x1) : HasDerivAt p (p' t) t := by
      have hd := (((hasDerivAt_id t).sub_const x0).mul ((hasDerivAt_id t).sub_const x1)).div_const 2
      have heq : (1 * (t - x1) + (t - x0) * 1) / 2 = p' t := by dsimp only [p']; ring
      exact hd.congr_deriv heq
    have hp'_d (t : ℝ) (_ : t ∈ Set.uIcc x0 x1) : HasDerivAt p' 1 t := by
      exact (hasDerivAt_id t).sub_const ((x0 + x1) / 2)
    have hsub_icc : Set.Icc x0 x1 ⊆ Set.Icc a b := fun t ht => ⟨hxa.trans ht.1, ht.2.trans hxb⟩
    have hF_d (t : ℝ) (ht : t ∈ Set.uIcc x0 x1) : HasDerivAt F (F' t) t := by
      rw [Set.uIcc_of_le hx01] at ht; exact h1 t (hsub_icc ht)
    have hF'_d (t : ℝ) (ht : t ∈ Set.uIcc x0 x1) : HasDerivAt F' (F'' t) t := by
      rw [Set.uIcc_of_le hx01] at ht; exact h2 t (hsub_icc ht)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp_d hF'_d
      ((continuous_id.sub continuous_const).intervalIntegrable x0 x1)
      ((hF''.mono hsub_icc).intervalIntegrable_of_Icc hx01)
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp'_d hF_d
      intervalIntegrable_const ((hF'.mono hsub_icc).intervalIntegrable_of_Icc hx01)
    have hpeano : ∫ t in x0..x1, p t * F'' t =
        (∫ t in x0..x1, F t) - ((x1 - x0) / 2) * (F x0 + F x1) := by
      have hp0 : p x0 = 0 := by simp [p]
      have hp1 : p x1 = 0 := by simp [p]
      rw [hibp1, hp0, hp1, zero_mul, zero_mul, sub_zero, zero_sub]
      have hmid : ∫ t in x0..x1, p' t * F' t =
          (p' x1 * F x1 - p' x0 * F x0) - ∫ t in x0..x1, 1 * F t := hibp2
      simp only [one_mul] at hmid
      rw [hmid]
      dsimp only [p']; ring
    rw [← hpeano]
    have hpeano_bound : |∫ t in x0..x1, p t * F'' t| ≤ ∫ t in x0..x1, (-p t) * M := by
      calc |∫ t in x0..x1, p t * F'' t|
          ≤ ∫ t in x0..x1, |p t * F'' t| := intervalIntegral.abs_integral_le_integral_abs hx01
        _ ≤ ∫ t in x0..x1, (-p t) * M := by
            refine intervalIntegral.integral_mono_on hx01 ?_ ?_ fun t ht => ?_
            · exact (continuous_abs.comp_continuousOn
                ((((continuous_id.sub continuous_const).mul
                  (continuous_id.sub continuous_const)).div_const 2).continuousOn.mul
                  (hF''.mono hsub_icc))).intervalIntegrable_of_Icc hx01
            · exact (((((continuous_id.sub continuous_const).mul
                (continuous_id.sub continuous_const)).div_const 2).neg).mul
                continuous_const).intervalIntegrable x0 x1
            · have hp_nonpos : p t ≤ 0 := by
                dsimp only [p]
                have : (t - x0) * (t - x1) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (sub_nonpos.mpr ht.2)
                linarith
              rw [abs_mul, abs_of_nonpos hp_nonpos]
              exact mul_le_mul_of_nonneg_left (hM t (hsub_icc ht)) (neg_nonneg.mpr hp_nonpos)
    have hpeano_val : ∫ t in x0..x1, (-p t) * M = (x1 - x0) ^ 3 * M / 12 := by
      have hd (t : ℝ) (_ : t ∈ Set.uIcc x0 x1) :
          HasDerivAt (fun u => (-((u - x0) ^ 3 / 6) + (x1 - x0) * (u - x0) ^ 2 / 4) * M)
            ((-p t) * M) t := by
        have h1d : HasDerivAt (fun u => (u - x0) ^ 3 / 6) ((t - x0) ^ 2 / 2) t := by
          have h := (((hasDerivAt_id t).sub_const x0).pow 3).div_const 6
          have heq : ((3 : ℕ) : ℝ) * (t - x0) ^ (3 - 1) * 1 / 6 = (t - x0) ^ 2 / 2 := by
            norm_num; ring
          exact h.congr_deriv heq
        have h2d : HasDerivAt (fun u => (x1 - x0) * (u - x0) ^ 2 / 4)
            ((x1 - x0) * (t - x0) / 2) t := by
          have h := ((((hasDerivAt_id t).sub_const x0).pow 2).const_mul (x1 - x0)).div_const 4
          have heq : (x1 - x0) * (((2 : ℕ) : ℝ) * (t - x0) ^ (2 - 1) * 1) / 4 =
              (x1 - x0) * (t - x0) / 2 := by norm_num; ring
          exact h.congr_deriv heq
        have h3d := (h1d.neg.add h2d).mul_const M
        have heq : (-((t - x0) ^ 2 / 2) + (x1 - x0) * (t - x0) / 2) * M = (-p t) * M := by
          dsimp only [p]; ring
        exact h3d.congr_deriv heq
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((((continuous_id.sub continuous_const).mul
          (continuous_id.sub continuous_const)).div_const 2).neg.mul
          continuous_const).intervalIntegrable x0 x1)]
      ring
    exact hpeano_bound.trans_eq hpeano_val
  let h := (b - a) / (m : ℝ)
  let x : ℕ → ℝ := fun l => a + (l : ℝ) * h
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
  have hx0 : x 0 = a := by simp [x]
  have hxm : x m = b := by dsimp only [x, h]; field_simp [hm_pos.ne']; ring
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (h1 t ht).continuousAt.continuousWithinAt
  have hsplit_int : ∫ t in a..b, F t = ∑ l ∈ range m, ∫ t in x l..x (l + 1), F t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := m) (f :=
      F) fun l hl => by
      have hxl : a ≤ x l := by
        dsimp only [x]; linarith [mul_nonneg (Nat.cast_nonneg l) hh_nn]
      have hxl1 : x (l + 1) ≤ b := by
        dsimp only [x, h]
        have : ((l + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hl
        have hmul := mul_le_mul_of_nonneg_right this (div_nonneg (sub_nonneg.mpr hab) hm_pos.le)
        rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
        linarith
      have hle : x l ≤ x (l + 1) := by dsimp only [x]; push_cast; linarith
      exact (hF_cont.mono (show Set.Icc (x l) (x (l + 1)) ⊆ Set.Icc a b from
        fun t ht => ⟨hxl.trans ht.1, ht.2.trans hxl1⟩)).intervalIntegrable_of_Icc (μ := volume) hle
    rw [hx0, hxm] at h
    exact h.symm
  have hsplit_trap : trapeziumSum F a b m =
      ∑ l ∈ range m, (h / 2) * (F (x l) + F (x (l + 1))) := by
    have hsum_pair : ∑ l ∈ range m, (F (x l) + F (x (l + 1))) =
        F (x 0) + 2 * (∑ l ∈ Icc 1 (m - 1), F (x l)) + F (x m) := by
      rw [Finset.sum_add_distrib]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.add_one_sub_one]
      have hshift : ∑ l ∈ range k, F (x (l + 1)) = ∑ l ∈ Icc 1 k, F (x l) := by
        refine Finset.sum_nbij (· + 1) (fun l hl => ?_) (fun _ _ _ _ h => by dsimp only at h; omega)
          (fun l hl => ?_) (fun _ _ => rfl)
        · rw [Finset.mem_range] at hl
          rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_coe, Finset.mem_Icc] at hl
          refine ⟨l - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
          dsimp only; omega
      rw [hshift]; ring
    rw [← Finset.mul_sum, hsum_pair, hx0, hxm]
    unfold trapeziumSum
    dsimp only [h]; ring
  rw [hsplit_int, hsplit_trap, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (l : ℕ) (hl : l ∈ range m) :
      |(∫ t in x l..x (l + 1), F t) - (h / 2) * (F (x l) + F (x (l + 1)))| ≤ h ^ 3 * M / 12 := by
    have hlt := Finset.mem_range.mp hl
    have hdx : x (l + 1) - x l = h := by dsimp only [x]; push_cast; ring
    have hxa : a ≤ x l := by dsimp only [x]; nlinarith
    have hxb : x (l + 1) ≤ b := by
      dsimp only [x, h]
      have : ((l + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
      have hmul := mul_le_mul_of_nonneg_right this (div_nonneg (sub_nonneg.mpr hab) hm_pos.le)
      rw [mul_div_cancel₀ _ hm_pos.ne'] at hmul
      linarith
    rw [← hdx]
    exact hstep (x l) (x (l + 1)) (by linarith) hxa hxb
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp only [h]
  have heq : (m : ℝ) * (((b - a) / (m : ℝ)) ^ 3 * M / 12) =
    (b - a) ^ 3 * M / (12 * (m : ℝ) ^ 2) := by
    field_simp [hm_pos.ne']
  exact heq.le

end PaperLib.Chebyshev
