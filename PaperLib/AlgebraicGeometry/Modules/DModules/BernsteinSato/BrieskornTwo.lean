module

public import PaperLib.AlgebraicGeometry.DModules.BernsteinSato.Smooth

import PaperLib.AlgebraicGeometry.Modules.DModules.BernsteinSato.BivariateOperator
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Yano's Two-Variable Brieskorn Bernstein–Sato Polynomial Formula

This module proves Yano's explicit formula for the Bernstein–Sato polynomial of a coprime
two-variable Brieskorn polynomial `x^a + y^b` over any characteristic-zero field `K`,
unconditionally under standard Lean axioms:

`b_{x^a + y^b}(s) = (s + 1) * ∏_{1 ≤ i < a, 1 ≤ j < b} (s + i / a + j / b)`.

## Main results

- `PaperLib.DifferentialOperator.bernsteinSatoPolynomial_brieskorn_two`: Yano's two-variable
  coprime Brieskorn Bernstein–Sato polynomial formula.

## References

- T. Yano, *On the theory of $b$-functions*, Publ. Res. Inst. Math. Sci. **14** (1978), no. 1,
  111–202, DOI: 10.2977/prims/1195189282, Section 11.
- M. Kashiwara, *$D$-Modules and Microlocal Calculus*, Transl. Math. Monogr. **217**, Amer. Math.
  Soc., Providence, RI, 2003, ISBN 978-0-8218-2766-6, Example 6.19.
-/

public section

open scoped Polynomial
open DifferentialOperator

namespace PaperLib.DifferentialOperator

universe u

/-! ### 1. Upper bound via logarithmic Euler derivation -/

private noncomputable def brieskornRectPoly (K : Type u) [Field K] (a b i j : ℕ) : K[X] :=
  (Polynomial.X + 1) *
    ∏ p ∈ Finset.Ico (i + 1) a ×ˢ Finset.Ico (j + 1) b,
      (Polynomial.X + Polynomial.C ((p.1 : K) / (a : K) + (p.2 : K) / (b : K)))

private lemma pderiv_zero_brieskornTwo {K : Type u} [CommRing K] (a b : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) =
      (a : K) • MvPolynomial.X 0 ^ (a - 1) := by
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma pderiv_one_brieskornTwo {K : Type u} [CommRing K] (a b : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) =
      (b : K) • MvPolynomial.X 1 ^ (b - 1) := by
  rw [map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma brieskornTwo_euler_log {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a : K)⁻¹ • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) *
        MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) +
      ((b : K)⁻¹ • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
        MvPolynomial.pderiv 1 (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) =
      1 * (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) := by
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pderiv_zero_brieskornTwo, pderiv_one_brieskornTwo, smul_mul_smul_comm, smul_mul_smul_comm,
    inv_mul_cancel₀ ha0, inv_mul_cancel₀ hb0, one_smul, one_smul, one_mul,
    ← pow_succ', ← pow_succ', Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]

private lemma inBS_brieskornRectPoly_base_left {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (j : ℕ) :
    InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) (brieskornRectPoly K a b (a - 1) j)
      (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ j) := by
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrect : brieskornRectPoly K a b (a - 1) j = Polynomial.X + 1 := by
    simp [brieskornRectPoly, Nat.sub_add_cancel ha]
  rw [hrect]
  have hp := inBS_pderiv (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) 0
  rw [pderiv_zero_brieskornTwo] at hp
  have h1 : InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) (Polynomial.X + 1)
      (MvPolynomial.X 0 ^ (a - 1)) := by
    simpa [smul_smul, inv_mul_cancel₀ ha0] using hp.smul (a : K)⁻¹
  simpa [mul_comm] using h1.mul_left (MvPolynomial.X 1 ^ j)

private lemma inBS_brieskornRectPoly_base_right {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (hb : 1 ≤ b) (i : ℕ) :
    InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) (brieskornRectPoly K a b i (b - 1))
      (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (b - 1)) := by
  have hb0 : (b : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrect : brieskornRectPoly K a b i (b - 1) = Polynomial.X + 1 := by
    simp [brieskornRectPoly, Nat.sub_add_cancel hb]
  rw [hrect]
  have hp := inBS_pderiv (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) 1
  rw [pderiv_one_brieskornTwo] at hp
  have h1 : InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) (Polynomial.X + 1)
      (MvPolynomial.X 1 ^ (b - 1)) := by
    simpa [smul_smul, inv_mul_cancel₀ hb0] using hp.smul (b : K)⁻¹
  exact h1.mul_left (MvPolynomial.X 0 ^ i)

private lemma inBS_brieskornRectPoly {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ (d i j : ℕ), i ≤ a - 1 → j ≤ b - 1 → (a - 1 - i) + (b - 1 - j) = d →
      InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) (brieskornRectPoly K a b i j)
        (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) := by
  intro d
  induction d with
  | zero =>
    intro i j hi hj hd
    have hi' : i = a - 1 := by omega
    subst hi'; exact inBS_brieskornRectPoly_base_left ha j
  | succ d ih =>
    intro i j hi hj hd
    by_cases hi_eq : i = a - 1
    · subst hi_eq; exact inBS_brieskornRectPoly_base_left ha j
    · by_cases hj_eq : j = b - 1
      · subst hj_eq; exact inBS_brieskornRectPoly_base_right hb i
      · let S : Finset (ℕ × ℕ) := Finset.Ico (i + 1) a ×ˢ Finset.Ico (j + 1) b
        let p₀ : ℕ × ℕ := (i + 1, j + 1)
        let term : ℕ × ℕ → K[X] := fun p ↦
          Polynomial.X + Polynomial.C ((p.1 : K) / (a : K) + (p.2 : K) / (b : K))
        let Q : K[X] := (Polynomial.X + 1) * ∏ p ∈ S.erase p₀, term p
        have hp₀ : p₀ ∈ S := by
          simp only [S, p₀, Finset.mem_product, Finset.mem_Ico]; omega
        have hdvd_i : brieskornRectPoly K a b (i + 1) j ∣ Q := by
          refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ term fun p hp ↦ ?_)
          simp only [S, p₀, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico] at hp ⊢
          exact ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp only at this; omega,
            ⟨by omega, hp.1.2⟩, hp.2⟩
        have hdvd_j : brieskornRectPoly K a b i (j + 1) ∣ Q := by
          refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ term fun p hp ↦ ?_)
          simp only [S, p₀, Finset.mem_erase, Finset.mem_product, Finset.mem_Ico] at hp ⊢
          exact ⟨fun h ↦ by have := congrArg Prod.snd h; dsimp only at this; omega,
            hp.1, ⟨by omega, hp.2.2⟩⟩
        have hrect_eq : brieskornRectPoly K a b i j = term p₀ * Q := by
          dsimp only [brieskornRectPoly, Q, S, term]
          rw [← Finset.mul_prod_erase S term hp₀]; ring
        rw [hrect_eq]
        have hx : ((a : K)⁻¹ • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) *
            (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) =
            (a : K)⁻¹ • (MvPolynomial.X 0 ^ (i + 1) * MvPolynomial.X 1 ^ j) := by
          rw [smul_mul_assoc, pow_succ']; ring_nf
        have hy : ((b : K)⁻¹ • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
            (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) =
            (b : K)⁻¹ • (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (j + 1)) := by
          rw [smul_mul_assoc, pow_succ']; ring_nf
        have hau : InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) Q
            (((a : K)⁻¹ • MvPolynomial.X 0) * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) := by
          rw [hx]; exact ((ih (i + 1) j (by omega) hj (by omega)).of_dvd hdvd_i).smul (a : K)⁻¹
        have hbu : InBS K (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) Q
            (((b : K)⁻¹ • MvPolynomial.X 1) * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) := by
          rw [hy]; exact ((ih i (j + 1) hi (by omega) (by omega)).of_dvd hdvd_j).smul (b : K)⁻¹
        have hdiv :
            MvPolynomial.pderiv (0 : Fin 2)
                (((a : K)⁻¹ • (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) *
                  (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) +
              MvPolynomial.pderiv (1 : Fin 2)
                (((b : K)⁻¹ • (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
                  (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) =
              (1 : K) • ((((i + 1 : ℕ) : K) / (a : K) + ((j + 1 : ℕ) : K) / (b : K)) •
                (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)) + 0 := by
          rw [hx, hy, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
          simp only [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
            MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), Nat.add_sub_cancel,
            smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add, one_smul,
            div_eq_mul_inv]
          simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_add, map_mul, map_natCast]
          ring
        exact InBS.of_log_step one_ne_zero (brieskornTwo_euler_log ha hb) hau hbu
          InBS.zero InBS.zero hdiv (by simp)

private lemma brieskornRectPoly_mem_ideal {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    brieskornRectPoly K a b 0 0 ∈
      bernsteinSatoIdeal K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) := by
  rw [← inBS_one_iff]
  simpa using inBS_brieskornRectPoly (K := K) ha hb ((a - 1) + (b - 1)) 0 0
    (Nat.zero_le _) (Nat.zero_le _) rfl

/-! ### 2. Lower bound via normal-ordered expansion and denominator clearing -/

private def isMatch (a b : ℕ) (γ : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (a : ℤ) ∣ ((γ.2.2.1 : ℤ) - (γ.1 : ℤ)) ∧
    (b : ℤ) ∣ ((γ.2.2.2 : ℤ) - (γ.2.1 : ℤ)) ∧
    ((γ.2.2.1 : ℤ) - (γ.1 : ℤ)) / (a : ℤ) + ((γ.2.2.2 : ℤ) - (γ.2.1 : ℤ)) / (b : ℤ) = 1

private abbrev shiftU (a : ℕ) (γ : ℕ × ℕ × ℕ × ℕ) : ℤ := ((γ.2.2.1 : ℤ) - (γ.1 : ℤ)) / (a : ℤ)

private abbrev shiftV (b : ℕ) (γ : ℕ × ℕ × ℕ × ℕ) : ℤ := ((γ.2.2.2 : ℤ) - (γ.2.1 : ℤ)) / (b : ℤ)

private lemma brieskornTwo_pow_eq_sum (K : Type u) [CommRing K] (a b N : ℕ) :
    (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ^ N =
      ∑ n ∈ Finset.range (N + 1),
        (N.choose n : K) • (MvPolynomial.X 0 ^ (a * n) * MvPolynomial.X 1 ^ (b * (N - n))) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← pow_mul, ← pow_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_natCast]; ring

private lemma coeff_brieskornTwo_pow {K : Type u} [CommRing K] {a b : ℕ} (ha : 1 ≤ a)
    (k l : ℕ) :
    ((MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ^ (k + l)).coeff
        (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)) =
      ((k + l).choose k : K) := by
  rw [brieskornTwo_pow_eq_sum]
  change (MvPolynomial.lcoeff K (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)))
    (∑ n ∈ Finset.range (k + l + 1), _) = _
  rw [map_sum, Finset.sum_eq_single k]
  · rw [map_smul, MvPolynomial.lcoeff_apply, X_pow_mul_X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, Nat.add_sub_cancel_left]; simp
  · intro n _ hne
    rw [map_smul, MvPolynomial.lcoeff_apply, X_pow_mul_X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    have hneq : Finsupp.single (0 : Fin 2) (a * n) + Finsupp.single 1 (b * (k + l - n)) ≠
        Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l) := fun hEq ↦ by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
      simp at h0; exact hne (h0.resolve_right (by omega))
    simp [hneq]
  · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk

private lemma shift_bounds {d p r M : ℕ} (hd : 1 ≤ d) (hp : p ≤ M) (hr : r ≤ M)
    (hdvd : (d : ℤ) ∣ ((r : ℤ) - (p : ℤ))) :
    (d : ℤ) * (((r : ℤ) - (p : ℤ)) / (d : ℤ)) = (r : ℤ) - (p : ℤ) ∧
      -(M : ℤ) ≤ ((r : ℤ) - (p : ℤ)) / (d : ℤ) ∧ ((r : ℤ) - (p : ℤ)) / (d : ℤ) ≤ (M : ℤ) := by
  have hmul : (d : ℤ) * (((r : ℤ) - (p : ℤ)) / (d : ℤ)) = (r : ℤ) - (p : ℤ) :=
    Int.mul_ediv_cancel' hdvd
  exact ⟨hmul, by nlinarith, by nlinarith⟩

private lemma coeff_monomialDiffOp_brieskornTwo_pow_of_not_match
    {K : Type u} [CommRing K] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℕ × ℕ × ℕ × ℕ} (hnot : ¬ isMatch a b γ) (k l : ℕ) :
    ((monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 : Module.End K (MvPolynomial (Fin 2) K))
        ((MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) ^ (k + l + 1))).coeff
      (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)) = 0 := by
  rw [brieskornTwo_pow_eq_sum, map_sum]
  change (MvPolynomial.lcoeff K (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)))
    (∑ n ∈ Finset.range (k + l + 2), _) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [map_smul, map_smul, MvPolynomial.lcoeff_apply, coeff_monomialDiffOp_X_pow_mul_X_pow]
  have hcond : ¬ ((((a * n : ℕ) : ℤ) - (γ.2.2.1 : ℤ) + (γ.1 : ℤ) = ((a * k : ℕ) : ℤ)) ∧
      (((b * (k + l + 1 - n) : ℕ) : ℤ) - (γ.2.2.2 : ℤ) + (γ.2.1 : ℤ) = ((b * l : ℕ) : ℤ))) := by
    rintro ⟨h1, h2⟩
    have hnle : n ≤ k + l + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1' : (γ.2.2.1 : ℤ) - (γ.1 : ℤ) = (a : ℤ) * ((n : ℤ) - (k : ℤ)) := by
      push_cast at h1; linarith
    have h2' : (γ.2.2.2 : ℤ) - (γ.2.1 : ℤ) = (b : ℤ) * (1 - ((n : ℤ) - (k : ℤ))) := by
      have hsub : ((k + l + 1 - n : ℕ) : ℤ) = (k : ℤ) + (l : ℤ) + 1 - (n : ℤ) := by omega
      rw [Nat.cast_mul, hsub, Nat.cast_mul] at h2; linarith
    apply hnot
    refine ⟨⟨(n : ℤ) - (k : ℤ), h1'⟩, ⟨1 - ((n : ℤ) - (k : ℤ)), h2'⟩, ?_⟩
    rw [h1', h2', Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)]
    ring
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), smul_zero]

private lemma coeff_monomialDiffOp_brieskornTwo_pow_of_match
    {K : Type u} [CommRing K] {a b M : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {γ : ℕ × ℕ × ℕ × ℕ} (hγ : γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2 ≤ M)
    (hm : isMatch a b γ) {k l : ℕ} (hk : M ≤ k) (hl : M ≤ l) :
    ((monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 : Module.End K (MvPolynomial (Fin 2) K))
        ((MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) ^ (k + l + 1))).coeff
      (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)) =
      ((k + l + 1).choose ((k : ℤ) + shiftU a γ).toNat : K) *
        (((a * ((k : ℤ) + shiftU a γ).toNat).descFactorial γ.2.2.1 : ℕ) : K) *
        (((b * ((l : ℤ) + shiftV b γ).toNat).descFactorial γ.2.2.2 : ℕ) : K) := by
  obtain ⟨hu_mul, hu_lo, hu_hi⟩ := shift_bounds (M := M) ha (by omega) (by omega) hm.1
  obtain ⟨hv_mul, hv_lo, hv_hi⟩ := shift_bounds (M := M) hb (by omega) (by omega) hm.2.1
  have huv : shiftU a γ + shiftV b γ = 1 := hm.2.2
  set n₀ : ℕ := ((k : ℤ) + shiftU a γ).toNat
  set n₁ : ℕ := ((l : ℤ) + shiftV b γ).toNat
  have hn₀_cast : (n₀ : ℤ) = (k : ℤ) + shiftU a γ :=
    Int.toNat_of_nonneg (by dsimp only [shiftU]; omega)
  have hn₁_cast : (n₁ : ℤ) = (l : ℤ) + shiftV b γ :=
    Int.toNat_of_nonneg (by dsimp only [shiftV]; omega)
  have hsum_n : n₀ + n₁ = k + l + 1 := by omega
  rw [brieskornTwo_pow_eq_sum, map_sum]
  change (MvPolynomial.lcoeff K (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)))
    (∑ n ∈ Finset.range (k + l + 2), _) = _
  rw [map_sum, Finset.sum_eq_single n₀]
  · rw [map_smul, map_smul, MvPolynomial.lcoeff_apply, coeff_monomialDiffOp_X_pow_mul_X_pow,
      show k + l + 1 - n₀ = n₁ by omega]
    have hcond : (((a * n₀ : ℕ) : ℤ) - (γ.2.2.1 : ℤ) + (γ.1 : ℤ) = ((a * k : ℕ) : ℤ)) ∧
        (((b * n₁ : ℕ) : ℤ) - (γ.2.2.2 : ℤ) + (γ.2.1 : ℤ) = ((b * l : ℕ) : ℤ)) :=
      ⟨by rw [Nat.cast_mul, Nat.cast_mul, hn₀_cast]; dsimp only [shiftU] at *; linarith,
       by rw [Nat.cast_mul, Nat.cast_mul, hn₁_cast]; dsimp only [shiftV] at *; linarith⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), smul_eq_mul, Nat.cast_mul, mul_assoc]
  · intro n _ hne
    rw [map_smul, map_smul, MvPolynomial.lcoeff_apply, coeff_monomialDiffOp_X_pow_mul_X_pow]
    have hcond : ¬ ((((a * n : ℕ) : ℤ) - (γ.2.2.1 : ℤ) + (γ.1 : ℤ) = ((a * k : ℕ) : ℤ)) ∧
        (((b * (k + l + 1 - n) : ℕ) : ℤ) - (γ.2.2.2 : ℤ) + (γ.2.1 : ℤ) = ((b * l : ℕ) : ℤ))) := by
      rintro ⟨h1, _⟩
      have h1' : (a : ℤ) * ((n : ℤ) - (k : ℤ)) = (a : ℤ) * shiftU a γ := by
        push_cast at h1; dsimp only [shiftU] at *; linarith
      have := mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) h1'
      exact hne (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), smul_zero]
  · intro hn₀; exact absurd (Finset.mem_range.mpr (by omega)) hn₀

private lemma eval_aeval_poly {K : Type u} [CommRing K] (x y : K)
    (g : MvPolynomial (Fin 2) K) (p : K[X]) :
    MvPolynomial.eval ![x, y] (Polynomial.aeval g p) = p.eval (MvPolynomial.eval ![x, y] g) := by
  induction p using Polynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial n c _ => simp [map_mul, map_pow]

private noncomputable def denomPoly (K : Type u) [CommRing K] (M : ℕ) : K[X] :=
  ∏ i ∈ Finset.Icc 1 M, (Polynomial.X + Polynomial.C (i : K))

private lemma eval_denomPoly {K : Type u} [CommRing K] (M : ℕ) (z : K) :
    (denomPoly K M).eval z = ∏ i ∈ Finset.Icc 1 M, (z + (i : K)) := by
  rw [denomPoly, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma brieskornTwo_poly_identity {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {poly : K[X]}
    (hpoly : poly ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K)
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b)) :
    ∃ (M : ℕ) (s : Finset (ℕ × ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ × ℕ → K[X]),
      (∀ γ ∈ s, γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2 ≤ M) ∧
      (∀ γ ∈ s, isMatch a b γ) ∧
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) (denomPoly K M) *
          Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) (denomPoly K M) *
          Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) poly =
        (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) *
          ∑ γ ∈ s,
            Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) (c γ) *
              Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                (shiftedFactorialPoly K M (shiftU a γ)) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
                (shiftedFactorialPoly K M (shiftV b γ)) *
              Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                (descFactorialPoly
                  (Polynomial.C (a : K) * (Polynomial.X + Polynomial.C (shiftU a γ : K)))
                  γ.2.2.1) *
              Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)
                (descFactorialPoly
                  (Polynomial.C (b : K) * (Polynomial.X + Polynomial.C (shiftV b γ : K)))
                  γ.2.2.2) := by
  classical
  rw [mem_bernsteinSatoIdeal_iff] at hpoly
  obtain ⟨P, hP⟩ := hpoly
  obtain ⟨s₀, c, hc⟩ := exists_finset_monomialDiffOp_poly P
  let M : ℕ := s₀.sup (fun γ ↦ γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) + 1
  let s : Finset (ℕ × ℕ × ℕ × ℕ) := s₀.filter (isMatch a b)
  have hs₀_le : ∀ γ ∈ s₀, γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2 ≤ M := fun γ hγ ↦
    Nat.le_trans (Finset.le_sup (f := fun γ ↦ γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2) hγ) (by omega)
  have hs_le : ∀ γ ∈ s, γ.1 + γ.2.1 + γ.2.2.1 + γ.2.2.2 ≤ M := fun γ hγ ↦
    hs₀_le γ (Finset.mem_filter.mp hγ).1
  have hs_match : ∀ γ ∈ s, isMatch a b γ := fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
  refine ⟨M, s, c, hs_le, hs_match, sub_eq_zero.mp ?_⟩
  refine mvPolynomial_fin2_eq_zero_of_eval_ge (N := M) fun k l hk hl ↦ ?_
  rw [map_sub, sub_eq_zero]
  have hPkl := congrArg
    (fun g : MvPolynomial (Fin 2) K ↦ g.coeff (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)))
    (hP (k + l))
  have hrhs_coeff :
      (poly.eval ((k + l : ℕ) : K) •
          (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) K) ^ (k + l)).coeff
        (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)) =
      poly.eval ((k + l : ℕ) : K) * ((k + l).choose k : K) := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_brieskornTwo_pow ha k l]
  have hlhs_coeff :
      ((evalBaseScalar P ((k + l : ℕ) : K) : Module.End K (MvPolynomial (Fin 2) K))
          ((MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) ^ (k + l + 1))).coeff
        (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)) =
      ∑ γ ∈ s, (c γ).eval ((k + l : ℕ) : K) *
        (((k + l + 1).choose ((k : ℤ) + shiftU a γ).toNat : K) *
          (((a * ((k : ℤ) + shiftU a γ).toNat).descFactorial γ.2.2.1 : ℕ) : K) *
          (((b * ((l : ℤ) + shiftV b γ).toNat).descFactorial γ.2.2.2 : ℕ) : K)) := by
    rw [hc ((k + l : ℕ) : K)]
    have hsum_val :
        ((∑ γ ∈ s₀, (c γ).eval ((k + l : ℕ) : K) • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 :
          derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
          Module.End K (MvPolynomial (Fin 2) K)) =
        ∑ γ ∈ s₀, (((c γ).eval ((k + l : ℕ) : K) • monomialDiffOp K γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 :
            derivationMulSubalgebra K (MvPolynomial (Fin 2) K)) :
            Module.End K (MvPolynomial (Fin 2) K)) :=
      map_sum (derivationMulSubalgebra K (MvPolynomial (Fin 2) K)).val _ s₀
    rw [hsum_val, LinearMap.sum_apply]
    change (MvPolynomial.lcoeff K (Finsupp.single 0 (a * k) + Finsupp.single 1 (b * l)))
      (∑ γ ∈ s₀, _) = _
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Subalgebra.coe_smul, LinearMap.smul_apply, map_smul, MvPolynomial.lcoeff_apply, smul_eq_mul]
    by_cases hm : isMatch a b γ
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
        coeff_monomialDiffOp_brieskornTwo_pow_of_match ha hb (hs₀_le γ hγ) hm hk hl]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        coeff_monomialDiffOp_brieskornTwo_pow_of_not_match ha hb hm k l, mul_zero]
  rw [hlhs_coeff, hrhs_coeff] at hPkl
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + l)) :
    (((k + l).factorial : ℕ) : K) ≠ 0)
  have hchoose_kl :
      (((k + l).choose k : ℕ) : K) * ((k.factorial : ℕ) : K) * ((l.factorial : ℕ) : K) =
        (((k + l).factorial : ℕ) : K) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  simp only [map_mul, map_add, map_one, map_sum, eval_aeval_poly, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, eval_denomPoly]
  set Dk : K := ∏ i ∈ Finset.Icc 1 M, ((k : K) + (i : K))
  set Dl : K := ∏ i ∈ Finset.Icc 1 M, ((l : K) + (i : K))
  have hlhs_eq :
      (((k + l).factorial : ℕ) : K) * (Dk * Dl * poly.eval ((k : K) + (l : K))) =
        (poly.eval ((k + l : ℕ) : K) * (((k + l).choose k : ℕ) : K)) *
          (((k.factorial : ℕ) : K) * Dk * (((l.factorial : ℕ) : K) * Dl)) := by
    rw [Nat.cast_add, ← hchoose_kl]; ring
  rw [hlhs_eq, ← hPkl, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hγM := hs_le γ hγ; have hm := hs_match γ hγ
  obtain ⟨_, hu_lo, hu_hi⟩ := shift_bounds (M := M) ha (by omega) (by omega) hm.1
  obtain ⟨_, hv_lo, hv_hi⟩ := shift_bounds (M := M) hb (by omega) (by omega) hm.2.1
  have huv : shiftU a γ + shiftV b γ = 1 := hm.2.2
  set n₀ : ℕ := ((k : ℤ) + shiftU a γ).toNat
  set n₁ : ℕ := ((l : ℤ) + shiftV b γ).toNat
  have hn₀_cast : (n₀ : ℤ) = (k : ℤ) + shiftU a γ :=
    Int.toNat_of_nonneg (by dsimp only [shiftU]; omega)
  have hn₁_cast : (n₁ : ℤ) = (l : ℤ) + shiftV b γ :=
    Int.toNat_of_nonneg (by dsimp only [shiftV]; omega)
  have hsum_n : n₀ + n₁ = k + l + 1 := by omega
  have hshift_k := factorial_mul_eval_shiftedFactorialPoly (K := K) hk hu_lo hu_hi
  have hshift_l := factorial_mul_eval_shiftedFactorialPoly (K := K) hl hv_lo hv_hi
  have hchoose_n :
      (((k + l + 1).choose n₀ : ℕ) : K) * ((n₀.factorial : ℕ) : K) * ((n₁.factorial : ℕ) : K) =
        (((k + l).factorial : ℕ) : K) * ((k : K) + (l : K) + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show n₀ ≤ k + l + 1 by omega)
    rw [show k + l + 1 - n₀ = n₁ by omega, Nat.factorial_succ] at h1
    have h1K : (((k + l + 1).choose n₀ : ℕ) : K) * ((n₀.factorial : ℕ) : K) *
        ((n₁.factorial : ℕ) : K) = (((k + l + 1 : ℕ) : K)) * (((k + l).factorial : ℕ) : K) := by
      exact_mod_cast h1
    rw [h1K]; push_cast; ring
  have hdesc_k :
      (descFactorialPoly
          (Polynomial.C (a : K) * (Polynomial.X + Polynomial.C (shiftU a γ : K)))
          γ.2.2.1).eval (k : K) = (((a * n₀).descFactorial γ.2.2.1 : ℕ) : K) := by
    refine eval_descFactorialPoly_nat _ _ (a * n₀) (k : K) ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hn₀K : (n₀ : K) = (k : K) + (shiftU a γ : K) := by exact_mod_cast hn₀_cast
    rw [Nat.cast_mul, hn₀K]
  have hdesc_l :
      (descFactorialPoly
          (Polynomial.C (b : K) * (Polynomial.X + Polynomial.C (shiftV b γ : K)))
          γ.2.2.2).eval (l : K) = (((b * n₁).descFactorial γ.2.2.2 : ℕ) : K) := by
    refine eval_descFactorialPoly_nat _ _ (b * n₁) (l : K) ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have hn₁K : (n₁ : K) = (l : K) + (shiftV b γ : K) := by exact_mod_cast hn₁_cast
    rw [Nat.cast_mul, hn₁K]
  rw [hdesc_k, hdesc_l, ← hshift_k, ← hshift_l, Nat.cast_add]
  linear_combination
    (c γ).eval ((k : K) + (l : K)) *
      (shiftedFactorialPoly K M (shiftU a γ)).eval (k : K) *
      (shiftedFactorialPoly K M (shiftV b γ)).eval (l : K) *
      (((a * n₀).descFactorial γ.2.2.1 : ℕ) : K) *
      (((b * n₁).descFactorial γ.2.2.2 : ℕ) : K) * hchoose_n

private lemma eval_denomPoly_neg_div_ne_zero {K : Type u} [Field K] [CharZero K] (M : ℕ)
    {i a : ℕ} (hi : i < a) :
    (denomPoly K M).eval (-((i : K) / (a : K))) ≠ 0 := by
  rw [eval_denomPoly]
  refine Finset.prod_ne_zero_iff.mpr fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have ha0 : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have hia : (i : ℚ) / (a : ℚ) < 1 := by rw [div_lt_one ha0]; exact_mod_cast hi
  have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
  have hcast : ((-((i : ℚ) / (a : ℚ)) + (n : ℚ) : ℚ) : K) =
      -((i : K) / (a : K)) + (n : K) := by push_cast; rfl
  rw [← hcast]
  exact Rat.cast_ne_zero.mpr (by linarith)

private lemma eval_descFactorialPoly_neg_div_eq_zero {K : Type u} [Field K] [CharZero K]
    {a i p r : ℕ} {u : ℤ} (hi1 : 1 ≤ i) (hia : i < a) (hu1 : 1 ≤ u)
    (hmul : (a : ℤ) * u = (r : ℤ) - (p : ℤ)) :
    (descFactorialPoly (Polynomial.C (a : K) * (Polynomial.X + Polynomial.C (u : K))) r).eval
        (-((i : K) / (a : K))) = 0 := by
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set uN : ℕ := u.toNat
  have huN_cast : (uN : ℤ) = u := Int.toNat_of_nonneg (by omega)
  have hmul_le : a * uN ≤ r := by nlinarith
  have hia_le : i ≤ a * uN := le_trans (le_of_lt hia) (Nat.le_mul_of_pos_right a (by omega))
  refine eval_descFactorialPoly_eq_zero_of_lt _ r (a * uN - i) (by omega) _ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  have huK : (u : K) = (uN : K) := by exact_mod_cast huN_cast.symm
  rw [huK, Nat.cast_sub hia_le, Nat.cast_mul]; field_simp; ring

private lemma eval_neg_one_eq_zero_of_mem_ideal {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {poly : K[X]}
    (hpoly : poly ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K)
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b)) :
    poly.eval (-1) = 0 := by
  obtain ⟨M, _, _, _, _, hEq⟩ := brieskornTwo_poly_identity ha hb hpoly
  have hev := congrArg (MvPolynomial.eval ![-((1 : K) / (2 : K)), -((1 : K) / (2 : K))]) hEq
  simp only [map_mul, map_add, map_one, eval_aeval_poly, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hhalf : -((1 : K) / (2 : K)) + -((1 : K) / (2 : K)) = -1 := by field_simp; ring
  rw [hhalf, neg_add_cancel, zero_mul] at hev
  have hD : (denomPoly K M).eval (-((1 : K) / (2 : K))) ≠ 0 := by
    simpa using eval_denomPoly_neg_div_ne_zero (K := K) M (show (1 : ℕ) < 2 by omega)
  exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hD hD)

private lemma eval_neg_root_eq_zero_of_mem_ideal {K : Type u} [Field K] [CharZero K] {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) {poly : K[X]}
    (hpoly : poly ∈ bernsteinSatoIdeal K (MvPolynomial (Fin 2) K)
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b))
    {i j : ℕ} (hi1 : 1 ≤ i) (hia : i < a) (hj1 : 1 ≤ j) (hjb : j < b) :
    poly.eval (-((i : K) / (a : K) + (j : K) / (b : K))) = 0 := by
  obtain ⟨M, s, c, _, hs_match, hEq⟩ := brieskornTwo_poly_identity ha hb hpoly
  have hev := congrArg (MvPolynomial.eval ![-((i : K) / (a : K)), -((j : K) / (b : K))]) hEq
  simp only [map_mul, map_add, map_one, map_sum, eval_aeval_poly, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  have hsum0 :
      ∑ γ ∈ s,
        (c γ).eval (-((i : K) / (a : K)) + -((j : K) / (b : K))) *
          (shiftedFactorialPoly K M (shiftU a γ)).eval (-((i : K) / (a : K))) *
          (shiftedFactorialPoly K M (shiftV b γ)).eval (-((j : K) / (b : K))) *
          (descFactorialPoly
            (Polynomial.C (a : K) * (Polynomial.X + Polynomial.C (shiftU a γ : K)))
            γ.2.2.1).eval (-((i : K) / (a : K))) *
          (descFactorialPoly
            (Polynomial.C (b : K) * (Polynomial.X + Polynomial.C (shiftV b γ : K)))
            γ.2.2.2).eval (-((j : K) / (b : K))) = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have hm := hs_match γ hγ
    have hu_mul : (a : ℤ) * shiftU a γ = (γ.2.2.1 : ℤ) - (γ.1 : ℤ) := Int.mul_ediv_cancel' hm.1
    have hv_mul : (b : ℤ) * shiftV b γ = (γ.2.2.2 : ℤ) - (γ.2.1 : ℤ) := Int.mul_ediv_cancel' hm.2.1
    have huv : shiftU a γ + shiftV b γ = 1 := hm.2.2
    rcases (by omega : 1 ≤ shiftU a γ ∨ 1 ≤ shiftV b γ) with hu1 | hv1
    · rw [eval_descFactorialPoly_neg_div_eq_zero hi1 hia hu1 hu_mul, mul_zero, zero_mul]
    · rw [eval_descFactorialPoly_neg_div_eq_zero hj1 hjb hv1 hv_mul, mul_zero]
  rw [hsum0, mul_zero, show -((i : K) / (a : K)) + -((j : K) / (b : K)) =
    -((i : K) / (a : K) + (j : K) / (b : K)) by ring] at hev
  exact (mul_eq_zero.mp hev).resolve_left
    (mul_ne_zero (eval_denomPoly_neg_div_ne_zero M hia) (eval_denomPoly_neg_div_ne_zero M hjb))

/-! ### 3. Distinctness of rational roots and Yano's formula -/

private lemma brieskornTwo_root_injOn {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 : ℚ) / (a : ℚ) + (p.2 : ℚ) / (b : ℚ))
      ((Finset.Ico 1 a ×ˢ Finset.Ico 1 b : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p hp q hq hEq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at hp hq
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmulQ : (p.1 : ℚ) * (b : ℚ) + (p.2 : ℚ) * (a : ℚ) =
      (q.1 : ℚ) * (b : ℚ) + (q.2 : ℚ) * (a : ℚ) := by
    have h1 := congrArg (fun z : ℚ ↦ z * ((a : ℚ) * (b : ℚ))) hEq
    dsimp only at h1; field_simp at h1; linarith
  have hmulZ : ((p.1 : ℤ) - (q.1 : ℤ)) * (b : ℤ) = ((q.2 : ℤ) - (p.2 : ℤ)) * (a : ℤ) := by
    have h1 : (p.1 : ℤ) * (b : ℤ) + (p.2 : ℤ) * (a : ℤ) =
        (q.1 : ℤ) * (b : ℤ) + (q.2 : ℤ) * (a : ℤ) := by exact_mod_cast hmulQ
    linarith
  have hdvdZ : (a : ℤ) ∣ ((p.1 : ℤ) - (q.1 : ℤ)) * (b : ℤ) := ⟨(q.2 : ℤ) - (p.2 : ℤ), by linarith⟩
  have hdvdN : a ∣ ((p.1 : ℤ) - (q.1 : ℤ)).natAbs * b := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hzero : ((p.1 : ℤ) - (q.1 : ℤ)).natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvdN) (by omega)
  have hfst : p.1 = q.1 := by omega
  have hmulN : p.1 * b + p.2 * a = q.1 * b + q.2 * a := by exact_mod_cast hmulQ
  rw [hfst] at hmulN
  exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_right (by omega : 0 < a) (by omega))

private lemma brieskornTwo_one_not_mem_roots {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    (1 : ℚ) ∉ (Finset.Ico 1 a ×ˢ Finset.Ico 1 b).image
      (fun p : ℕ × ℕ ↦ (p.1 : ℚ) / (a : ℚ) + (p.2 : ℚ) / (b : ℚ)) := by
  intro hmem
  obtain ⟨p, hp, hEq⟩ := Finset.mem_image.mp hmem
  simp only [Finset.mem_product, Finset.mem_Ico] at hp
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmulQ : (p.1 : ℚ) * (b : ℚ) + (p.2 : ℚ) * (a : ℚ) = (a : ℚ) * (b : ℚ) := by
    have h1 := congrArg (fun z : ℚ ↦ z * ((a : ℚ) * (b : ℚ))) hEq
    field_simp at h1; linarith
  have hmulN : p.1 * b + p.2 * a = a * b := by exact_mod_cast hmulQ
  have hdvd : a ∣ p.1 * b := ⟨b - p.2, by rw [Nat.mul_sub_left_distrib, mul_comm a p.2]; omega⟩
  have hle : a ≤ p.1 := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)
  omega

/-- **Yano's two-variable Brieskorn formula**: for coprime positive integers `a, b ≥ 1` over any
characteristic-zero field `K`, the Bernstein–Sato polynomial of `X 0 ^ a + X 1 ^ b` is
`(X + 1) * ∏_{1 ≤ i < a, 1 ≤ j < b} (X + C (i / a + j / b))`. -/
theorem bernsteinSatoPolynomial_brieskorn_two
    (K : Type u) [Field K] [CharZero K] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
        (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) =
      (Polynomial.X + 1) *
        ∏ p ∈ Finset.Ico 1 a ×ˢ Finset.Ico 1 b,
          (Polynomial.X + Polynomial.C ((p.1 : K) / (a : K) + (p.2 : K) / (b : K))) := by
  classical
  change bernsteinSatoPolynomial K (MvPolynomial (Fin 2) K)
      (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b) = brieskornRectPoly K a b 0 0
  symm
  refine eq_bernsteinSatoPolynomial_of_monic_of_span ?_ ?_
  · dsimp only [brieskornRectPoly]
    exact (Polynomial.monic_X_add_C (1 : K)).mul
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_add_C _)
  · refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      exact brieskornRectPoly_mem_ideal ha hb
    · intro poly hpoly
      rw [Ideal.mem_span_singleton]
      let φ : ℕ × ℕ → ℚ := fun p ↦ (p.1 : ℚ) / (a : ℚ) + (p.2 : ℚ) / (b : ℚ)
      let S : Finset ℚ := insert (1 : ℚ) ((Finset.Ico 1 a ×ˢ Finset.Ico 1 b).image φ)
      have hroots : ∀ β ∈ S, poly.eval (-(β : K)) = 0 := by
        intro β hβ
        rcases Finset.mem_insert.mp hβ with rfl | hmem
        · simpa using eval_neg_one_eq_zero_of_mem_ideal ha hb hpoly
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
          simp only [Finset.mem_product, Finset.mem_Ico] at hp
          rw [show ((φ p : ℚ) : K) = (p.1 : K) / (a : K) + (p.2 : K) / (b : K) by simp [φ]]
          exact eval_neg_root_eq_zero_of_mem_ideal ha hb hpoly hp.1.1 hp.1.2 hp.2.1 hp.2.2
      have hdvd := prod_X_add_C_dvd_of_eval_neg_eq_zero S hroots
      have hprod : ∏ β ∈ S, (Polynomial.X + Polynomial.C (β : K)) =
        brieskornRectPoly K a b 0 0 := by
        dsimp only [S, brieskornRectPoly]
        rw [Finset.prod_insert (brieskornTwo_one_not_mem_roots ha hb hcop),
          Finset.prod_image (brieskornTwo_root_injOn ha hb hcop)]
        simp only [Rat.cast_one, map_one, zero_add]
        congr 1
        exact Finset.prod_congr rfl fun _ _ ↦ by simp
      rwa [hprod] at hdvd

end PaperLib.DifferentialOperator

end
