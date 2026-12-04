/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Rescaled Chebyshev Polynomials, Cassini Identities, and Root Derivatives

Develops foundational algebraic and trigonometric properties of the rescaled Chebyshev
(Vieta–Fibonacci and Vieta–Lucas) polynomials `Polynomial.Chebyshev.S` and
`Polynomial.Chebyshev.C` alongside `Polynomial.Chebyshev.U` and `Polynomial.Chebyshev.T`, as well
as the monic rescaled second-kind (meander) Chebyshev polynomials
`PaperLib.Polynomial.Chebyshev.meanderChebyshev` (`P_r(X) = S_r(X)` for `r : ℕ`), under standard
Lean axioms: recurrence and rescaling bridges `P_r(2X) = U_r(X)`, difference bridges
`C_n = S_n - S_{n - 2}`, Cassini/Turán determinant identities `S_n^2 - S_{n + 1} S_{n - 1} = 1`
and `U_n^2 - U_{n + 1} U_{n - 1} = 1`, monicity and exact degrees over general commutative rings,
real root-product factorizations for `S_n` and `U_n`, and explicit evaluations of `U_n`,
`U_{n - 1}`, `U_n'`, and `U_{n - 1}'` at the Chebyshev nodes `cos(l * π / (n + 1))`.

## Main declarations

- **Monic rescaled second-kind (meander) Chebyshev polynomials (`PaperLib.Polynomial.Chebyshev`)**:
  `meanderChebyshev`, `meanderChebyshev_eq_S`, `meanderChebyshev_comp_two_mul_X`,
  `eval_meanderChebyshev_two_mul`, `eval_meanderChebyshev_eq_eval_U_half`,
  `meanderChebyshev_zero`, `meanderChebyshev_one`, `meanderChebyshev_add_two`.
- **Difference bridges and Cassini determinants (`PaperLib.Polynomial.Chebyshev`)**:
  `C_eq_S_sub_S`, `C_add_one_eq_S_sub_S`, `S_sq_sub_S_mul_S`, `U_sq_sub_U_mul_U`.
- **Degrees, monicity, and nonvanishing (`PaperLib.Polynomial.Chebyshev`)**:
  `degree_S_natCast`, `natDegree_S_natCast`, `monic_S_natCast`, `leadingCoeff_S_natCast`,
  `S_ne_zero`.
- **Real root-product factorizations and root derivatives (`PaperLib.Polynomial.Chebyshev`)**:
  `U_eval_cos_pi_div`, `S_eq_prod_Icc`, `U_eq_prod_Icc`, `U_pred_eval_cos_pi_div`,
  `derivative_U_eval_cos_pi_div`, `derivative_U_pred_eval_cos_pi_div`.

## References

* P. Di Francesco, *Meander determinants*, Comm. Math. Phys. **191** (1998),
  doi:10.1007/s002200050277.
* K. Dilcher and K. B. Stolarsky, *Resultants and discriminants of Chebyshev and related
  polynomials*, Trans. Amer. Math. Soc. (2004), doi:10.1090/s0002-9947-04-03687-6.
* J. Gishe and M. E. H. Ismail, *Resultants of Chebyshev Polynomials*, Z. Anal. Anwend. (2008),
  doi:10.4171/zaa/1368.
* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ. **23**, 1939,
  doi:10.1090/coll/023.
* L. N. Trefethen, *Approximation Theory and Approximation Practice, Extended Edition*, SIAM,
  2019, doi:10.1137/1.9781611975949.
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial.Chebyshev

open _root_.Polynomial.Chebyshev
open _root_.Polynomial (X)

/-! ### 1. Cassini Identities, Monicity, Degrees, and Nonvanishing for `S` and `C` -/

section RescaledChebyshev

variable (R : Type*) [CommRing R]

private lemma S_natCast_add_two (k : ℕ) :
    S R ((k + 2 : ℕ) : ℤ) = X * S R ((k + 1 : ℕ) : ℤ) - S R (k : ℤ) := by
  have h := S_add_two R (k : ℤ)
  rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
  exact h

/-- Difference expression for the rescaled first-kind Chebyshev (Vieta–Lucas) polynomial:
`C_n(X) = S_n(X) - S_{n - 2}(X)` for all `n : ℤ`. -/
theorem C_eq_S_sub_S (n : ℤ) : C R n = S R n - S R (n - 2) := by
  have h := C_mul_S R n 0
  rw [S_zero, mul_one, zero_add, zero_sub, S_neg R n] at h
  rw [h]
  ring

/-- Shifted difference expression `C_{k + 1}(X) = S_{k + 1}(X) - S_{k - 1}(X)` for all `k : ℤ`. -/
theorem C_add_one_eq_S_sub_S (k : ℤ) : C R (k + 1) = S R (k + 1) - S R (k - 1) := by
  simpa [show (k + 1 : ℤ) - 2 = k - 1 by ring] using C_eq_S_sub_S R (k + 1)

/-- Cassini / Turán determinant identity for the rescaled Chebyshev polynomials `S_n`:
`S_n^2 - S_{n + 1} * S_{n - 1} = 1` for all `n : ℤ`. -/
theorem S_sq_sub_S_mul_S (n : ℤ) : S R n ^ 2 - S R (n + 1) * S R (n - 1) = 1 := by
  have h := S_add R (n + 1) (-n - 1)
  rw [show (n + 1 : ℤ) + (-n - 1) = 0 by ring, S_zero, S_neg_sub_one, add_sub_cancel_right,
    show (-n - 1 : ℤ) - 1 = -n - 2 by ring, S_neg_sub_two] at h
  linear_combination -h

/-- Cassini / Turán determinant identity for Chebyshev polynomials of the second kind `U_n`:
`U_n^2 - U_{n + 1} * U_{n - 1} = 1` for all `n : ℤ` over any commutative ring `R`. -/
theorem U_sq_sub_U_mul_U (n : ℤ) : U R n ^ 2 - U R (n + 1) * U R (n - 1) = 1 := by
  have h := congrArg (fun p : R[X] ↦ p.comp (2 * X)) (S_sq_sub_S_mul_S R n)
  simpa [S_comp_two_mul_X] using h

/-- Exact degree of `S R (n : ℤ)` over any nontrivial commutative ring `R`. -/
theorem degree_S_natCast [Nontrivial R] (n : ℕ) : (S R (n : ℤ)).degree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hmul : (X * S R ((k + 1 : ℕ) : ℤ)).degree = ((k + 2 : ℕ) : WithBot ℕ) := by
      rw [mul_comm, Polynomial.degree_mul_X, ih1]
      norm_cast
    rw [S_natCast_add_two, Polynomial.degree_sub_eq_left_of_degree_lt]
    · exact hmul
    · rw [ih0, hmul]
      exact_mod_cast (by omega : k < k + 2)

/-- Natural degree of `S R (n : ℤ)` over any nontrivial commutative ring `R`. -/
theorem natDegree_S_natCast [Nontrivial R] (n : ℕ) : (S R (n : ℤ)).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_S_natCast R n)

/-- Every `S R (n : ℤ)` for `n : ℕ` is monic over any commutative ring `R`. -/
theorem monic_S_natCast (n : ℕ) : (S R (n : ℤ)).Monic := by
  nontriviality R
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hlt : (S R (k : ℤ)).degree < (X * S R ((k + 1 : ℕ) : ℤ)).degree := by
      rw [degree_S_natCast, mul_comm, Polynomial.degree_mul_X, degree_S_natCast]
      exact_mod_cast (by omega : k < k + 1 + 1)
    rw [S_natCast_add_two]
    exact (Polynomial.monic_X.mul ih1).sub_of_left hlt

/-- Leading coefficient of `S R (n : ℤ)` equals `1`. -/
theorem leadingCoeff_S_natCast (n : ℕ) : (S R (n : ℤ)).leadingCoeff = 1 :=
  monic_S_natCast R n

/-- Nonvanishing of `S R n` for all `n ≠ -1` over any nontrivial commutative ring `R`. -/
theorem S_ne_zero [Nontrivial R] {n : ℤ} (hn : n ≠ -1) : S R n ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact (S R (m : ℤ)).degree_ne_bot.mp (by simp [degree_S_natCast R m])
  · cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero => exact absurd rfl hn
      | succ m =>
        have hneg : S R (-((m + 1 + 1 : ℕ) : ℤ)) = -S R (m : ℤ) := by
          rw [show -((m + 1 + 1 : ℕ) : ℤ) = -((m : ℤ) + 2) by push_cast; ring, S_neg]
          simp
        rw [hneg]
        exact neg_ne_zero.mpr ((S R (m : ℤ)).degree_ne_bot.mp (by simp [degree_S_natCast R m]))

end RescaledChebyshev

/-! ### 2. Monic Rescaled Second-Kind (Meander) Chebyshev Polynomials -/

section MeanderChebyshev

/-- Monic rescaled second-kind (meander) Chebyshev polynomials `P_r ∈ R[X]`, defined directly
as `Polynomial.Chebyshev.S R (r : ℤ)` for `r : ℕ`. -/
noncomputable def meanderChebyshev (R : Type*) [CommRing R] (r : ℕ) : R[X] :=
  S R (r : ℤ)

/-- Definitional identification of `meanderChebyshev R r` with
`Polynomial.Chebyshev.S R (r : ℤ)`. -/
theorem meanderChebyshev_eq_S (R : Type*) [CommRing R] (r : ℕ) :
    meanderChebyshev R r = S R (r : ℤ) := by
  rfl

/-- Rescaling bridge `(meanderChebyshev R r).comp (2 * X) = U R (r : ℤ)`. -/
theorem meanderChebyshev_comp_two_mul_X (R : Type*) [CommRing R] (r : ℕ) :
    (meanderChebyshev R r).comp (2 * Polynomial.X) = U R (r : ℤ) := by
  rw [meanderChebyshev_eq_S, S_comp_two_mul_X]

/-- Pointwise rescaling evaluation
`(meanderChebyshev R r).eval (2 * x) = (U R (r : ℤ)).eval x`. -/
theorem eval_meanderChebyshev_two_mul (R : Type*) [CommRing R] (r : ℕ) (x : R) :
    (meanderChebyshev R r).eval (2 * x) = (U R (r : ℤ)).eval x := by
  have h := congrArg (Polynomial.eval x) (meanderChebyshev_comp_two_mul_X R r)
  simpa [Polynomial.eval_comp] using h

/-- Half-argument evaluation `(meanderChebyshev K r).eval x = (U K (r : ℤ)).eval (x / 2)`
over a characteristic-zero field `K`. -/
theorem eval_meanderChebyshev_eq_eval_U_half {K : Type*} [Field K] [CharZero K]
    (r : ℕ) (x : K) :
    (meanderChebyshev K r).eval x = (U K (r : ℤ)).eval (x / 2) := by
  simpa [mul_div_cancel₀ x (two_ne_zero)] using eval_meanderChebyshev_two_mul K r (x / 2)

/-- Base case `meanderChebyshev R 0 = 1`. -/
@[simp, grind =] theorem meanderChebyshev_zero (R : Type*) [CommRing R] :
    meanderChebyshev R 0 = 1 := by
  simp [meanderChebyshev_eq_S]

/-- Base case `meanderChebyshev R 1 = Polynomial.X`. -/
@[simp, grind =] theorem meanderChebyshev_one (R : Type*) [CommRing R] :
    meanderChebyshev R 1 = Polynomial.X := by
  simp [meanderChebyshev_eq_S]

/-- Three-term recurrence
`meanderChebyshev R (r + 2) = Polynomial.X * meanderChebyshev R (r + 1) - meanderChebyshev R r`. -/
@[simp, grind =] theorem meanderChebyshev_add_two (R : Type*) [CommRing R] (r : ℕ) :
    meanderChebyshev R (r + 2) =
      Polynomial.X * meanderChebyshev R (r + 1) - meanderChebyshev R r := by
  simpa only [meanderChebyshev_eq_S] using S_natCast_add_two R r

end MeanderChebyshev

/-! ### 3. Real Root-Product Factorizations and Chebyshev-II Root Derivatives -/

section RootProducts

private lemma rootAngle_mem_Ioo {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (l : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Ioo (0 : ℝ) Real.pi := by
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (l : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : l < n + 1)
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  nlinarith [Real.pi_pos]

private lemma two_mul_cos_rootAngle_injOn (n : ℕ) :
    Set.InjOn (fun l : ℕ ↦ 2 * Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1)))
      ↑(Finset.Icc 1 n) := by
  have hanti : StrictAntiOn (fun l : ℕ ↦ 2 * Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1)))
      ↑(Finset.Icc 1 n) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have haIoo := rootAngle_mem_Ioo ha.1 ha.2
    have hbIoo := rootAngle_mem_Ioo hb.1 hb.2
    have hlt : (a : ℝ) * Real.pi / ((n : ℝ) + 1) < (b : ℝ) * Real.pi / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos) (by positivity)
    exact mul_lt_mul_of_pos_left
      (Real.strictAntiOn_cos ⟨haIoo.1.le, haIoo.2.le⟩ ⟨hbIoo.1.le, hbIoo.2.le⟩ hlt)
      (by norm_num : (0 : ℝ) < 2)
  exact hanti.injOn

private lemma eq_prod_X_sub_C_of_monic_of_roots {p : ℝ[X]} {s : Finset ℕ} {f : ℕ → ℝ}
    (hp : p.Monic) (hdeg : p.natDegree = s.card) (hinj : Set.InjOn f ↑s)
    (hroot : ∀ l ∈ s, p.eval (f l) = 0) :
    p = ∏ l ∈ s, (X - Polynomial.C (f l)) := by
  have hdvd : (∏ l ∈ s, (X - Polynomial.C (f l))) ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ fun l hl ↦
      (Polynomial.dvd_iff_isRoot (p := p)).mpr (hroot l hl)
    intro i hi j hj hij
    have hne : f j - f i ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hij (hinj hi hj heq.symm))
    refine ⟨Polynomial.C ((f j - f i)⁻¹), -Polynomial.C ((f j - f i)⁻¹), ?_⟩
    have hmul : (Polynomial.C ((f j - f i)⁻¹) * (X - Polynomial.C (f i)) +
        -Polynomial.C ((f j - f i)⁻¹) * (X - Polynomial.C (f j))) =
        Polynomial.C ((f j - f i)⁻¹ * (f j - f i)) := by
      rw [map_mul, map_sub]
      ring
    rw [hmul, inv_mul_cancel₀ hne, map_one]
  set q : ℝ[X] := ∏ l ∈ s, (X - Polynomial.C (f l))
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hq_deg : q.natDegree = s.card := by
    dsimp [q]
    rw [Polynomial.natDegree_prod_of_monic s (fun l ↦ X - Polynomial.C (f l))
      (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := fun hr0 ↦ hp.ne_zero (by rw [hr, hr0, mul_zero])
  have hdeg_add : p.natDegree = q.natDegree + r.natDegree := by
    rw [hr, Polynomial.Monic.natDegree_mul' hq_monic hr_ne]
  have hr_deg : r.natDegree = 0 := by omega
  have hr_lead : r.leadingCoeff = 1 := by
    have h := congrArg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hp, hq_monic, one_mul] at h
    exact h.symm
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have hc : r.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hr_deg] using hr_lead
    rw [hc, map_one]
  rw [hr, hr_one, mul_one]

/-- Root evaluation of `U_n` at `cos(l * π / (n + 1))` for `1 ≤ l ≤ n`. -/
theorem U_eval_cos_pi_div (n : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (U ℝ (n : ℤ)).eval (Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) = 0 := by
  set θ : ℝ := (l : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hθ := rootAngle_mem_Ioo hl1 hln
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hU := U_real_cos θ (n : ℤ)
  have harg : (((n : ℤ) : ℝ) + 1) * θ = (l : ℝ) * Real.pi := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [θ]
    push_cast
    field_simp [hn1]
  rw [harg, Real.sin_nat_mul_pi] at hU
  exact (mul_eq_zero.mp hU).resolve_right hsin

/-- Root-product factorization of the rescaled second-kind Chebyshev polynomial:
`S_n(X) = ∏_{1 ≤ l ≤ n} (X - 2 cos(l * π / (n + 1)))` for all `n : ℕ`. -/
theorem S_eq_prod_Icc (n : ℕ) :
    S ℝ (n : ℤ) =
      ∏ l ∈ Finset.Icc 1 n,
        (X - Polynomial.C (2 * Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1)))) := by
  refine eq_prod_X_sub_C_of_monic_of_roots (monic_S_natCast ℝ n)
    (by rw [natDegree_S_natCast, Nat.card_Icc]; omega) (two_mul_cos_rootAngle_injOn n) ?_
  intro l hl
  rw [Finset.mem_Icc] at hl
  have h := congrArg (Polynomial.eval (Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1))))
    (S_comp_two_mul_X ℝ (n : ℤ))
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    U_eval_cos_pi_div n hl.1 hl.2] at h
  exact h

/-- Root-product factorization of the Chebyshev polynomial of the second kind:
`U_n(X) = ∏_{1 ≤ l ≤ n} (2 * X - 2 cos(l * π / (n + 1)))` for all `n : ℕ`. -/
theorem U_eq_prod_Icc (n : ℕ) :
    U ℝ (n : ℤ) =
      ∏ l ∈ Finset.Icc 1 n,
        (2 * X - Polynomial.C (2 * Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1)))) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.comp (2 * X)) (S_eq_prod_Icc n)
  rw [S_comp_two_mul_X, Polynomial.prod_comp] at h
  simpa [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp] using h

/-- Evaluation of `U_{n - 1}` at the roots `cos(l * π / (n + 1))` of `U_n` (`1 ≤ l ≤ n`):
`U_{n - 1}(cos(l * π / (n + 1))) = (-1) ^ (l + 1)`. -/
theorem U_pred_eval_cos_pi_div (n : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (U ℝ ((n : ℤ) - 1)).eval (Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) =
      (-1 : ℝ) ^ (l + 1) := by
  set θ : ℝ := (l : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hθ := rootAngle_mem_Ioo hl1 hln
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hU := U_real_cos θ ((n : ℤ) - 1)
  have harg : ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = (l : ℝ) * Real.pi - θ := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [θ]
    push_cast
    field_simp [hn1]
    ring
  rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, zero_mul, zero_sub] at hU
  have hpow : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
  rw [hpow]
  exact mul_right_cancel₀ hsin (by linear_combination hU)

/-- Derivative of `U_n` at its root `cos(l * π / (n + 1))` (`1 ≤ l ≤ n`):
`U_n'(cos(l * π / (n + 1))) = (-1)^(l + 1) * (n + 1) / sin(l * π / (n + 1))^2`. -/
theorem derivative_U_eval_cos_pi_div (n : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (U ℝ (n : ℤ)).derivative.eval (Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) =
      (-1 : ℝ) ^ (l + 1) * ((n : ℝ) + 1) /
        (Real.sin ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) ^ 2 := by
  set θ : ℝ := (l : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hθ := rootAngle_mem_Ioo hl1 hln
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hU0 : (U ℝ (n : ℤ)).eval (Real.cos θ) = 0 := U_eval_cos_pi_div n hl1 hln
  have hpoly := congrArg (Polynomial.eval (Real.cos θ))
    (add_one_mul_T_eq_poly_in_U (R := ℝ) (n : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_intCast,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_pow, T_real_cos, hU0, mul_zero, zero_sub] at hpoly
  have harg : ((n : ℝ) + 1) * θ = (l : ℝ) * Real.pi := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [θ]
    field_simp [hn1]
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  push_cast at hpoly
  rw [harg, Real.cos_nat_mul_pi, hsq] at hpoly
  rw [eq_div_iff (pow_ne_zero 2 hsin), mul_comm _ (Real.sin θ ^ 2)]
  have hpow : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
  rw [hpow]
  linear_combination hpoly

/-- Derivative of `U_{n - 1}` at `cos(l * π / (n + 1))` (`1 ≤ l ≤ n`):
`U_{n - 1}'(cos(l * π / (n + 1))) = (-1)^(l + 1) * (n + 1) * cos(l * π / (n + 1)) / sin^2(...)`. -/
theorem derivative_U_pred_eval_cos_pi_div (n : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (U ℝ ((n : ℤ) - 1)).derivative.eval (Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) =
      (-1 : ℝ) ^ (l + 1) * ((n : ℝ) + 1) * Real.cos ((l : ℝ) * Real.pi / ((n : ℝ) + 1)) /
        (Real.sin ((l : ℝ) * Real.pi / ((n : ℝ) + 1))) ^ 2 := by
  set θ : ℝ := (l : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hθ := rootAngle_mem_Ioo hl1 hln
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hUp : (U ℝ ((n : ℤ) - 1)).eval (Real.cos θ) = (-1 : ℝ) ^ (l + 1) :=
    U_pred_eval_cos_pi_div n hl1 hln
  have hpoly := congrArg (Polynomial.eval (Real.cos θ))
    (add_one_mul_T_eq_poly_in_U (R := ℝ) ((n : ℤ) - 1))
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_intCast,
    Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_pow, sub_add_cancel, T_real_cos, hUp] at hpoly
  have harg : (n : ℝ) * θ = (l : ℝ) * Real.pi - θ := by
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp [θ]
    field_simp [hn1]
    ring
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  push_cast at hpoly
  rw [harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, add_zero, hsq]
    at hpoly
  rw [eq_div_iff (pow_ne_zero 2 hsin), mul_comm _ (Real.sin θ ^ 2)]
  have hpow : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
  rw [hpow] at hpoly ⊢
  linear_combination hpoly

end RootProducts

end PaperLib.Polynomial.Chebyshev
