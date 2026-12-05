module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralDomain

/-!
# $\ell$-adic Adams Weight Splitting and Primitive-Root Projectors

This module develops integral Adams weight eigenspace decompositions over the $\ell$-adic integers
$\mathbb{Z}_\ell$ (`PadicInt ℓ`, denoted `ℤ_[ℓ]`) following C. Soulé (*Opérations en $K$-théorie
algébrique*, Canad. J. Math. 37 (1985), 488–550, §§1.4 and 2.2) and M. F. Atiyah and D. O. Tall
(*Group representations, $\lambda$-rings and the $J$-homomorphism*, Topology 8 (1969), 253–297),
formalized under standard Lean axioms:

1. **Unit Arithmetic in $\mathbb{Z}_\ell$**: Reduction-modulo-$\ell$ unit criteria via
   `PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ`, non-divisibility characterizations of integer and natural
   units, and the large-prime factorial unit theorem `IsUnit (N.factorial : ℤ_[ℓ]) ↔ N < ℓ`.
2. **Regime I ($\ell > N$ — Complete Polynomial Adams Weight Splitting)**: Scaled consecutive-node
   Lagrange interpolation at $k = 1, \dots, N + 1$ with $(N!)^{-1} \in \mathbb{Z}_\ell^\times$
   yields orthogonal idempotent projectors `padicWeightProjector` satisfying partition of unity,
   simultaneous Adams eigenvalue action $\psi^k \circ P_j = k^j P_j$ for *all* $k \ge 1$ (including
   $k = \ell$), coefficient uniqueness, and `M ≃ₗ[ℤ_[ℓ]] ∀ j : Fin (N + 1), PadicWeightSpace`.
3. **Regime II (Arbitrary Prime $\ell$, Including $\ell \le N$ — Primitive-Root Projectors)**:
   Cyclicity of `(ZMod ℓ)ˣ` yields a multiplier $k_0 \ge 2$ of residue order $\ell - 1$ satisfying
   `IsUnit ((k₀ ^ j : ℤ_[ℓ]) - (k₀ ^ i : ℤ_[ℓ])) ↔ ¬ Nat.ModEq (ℓ - 1) i j`, giving integral
   Lagrange projectors `padicWindowProjector` and `padicWindowDecomposition`, plus periodic
   mod-$(\ell - 1)$ splitting for $\ell$-torsion polynomial Adams modules of arbitrary degree $N$.
4. **Concrete Witnesses and Sharpness Counterexamples**: Concrete `ℤ_[5]` witnesses in both regimes,
   Fermat non-invertibility of $k_0^{\ell - 1} - 1$ in `ℤ_[ℓ]`, complete indistinguishability of
   weights $1$ and $\ell$ on $\mathbb{Z}_\ell / \mathfrak{m}_\ell$ across all $\psi^k$ ($k \ge 1$),
   and dyadic non-invertibility of $2!$ in `ℤ_[2]`.

## Main declarations

* Unit criteria: `isUnit_iff_toZMod_ne_zero`, `isUnit_factorial_padicInt_of_lt`
* Regime I ($\ell > N$): `PadicPolynomialAdamsModule`, `PadicWeightSpace`, `padicWeightProjector`,
  `padicWeightDecomposition`
* Regime II (arbitrary $\ell$): `exists_primitiveRoot_multiplier`,
  `isUnit_pow_sub_pow_iff_not_modEq`, `padicWindowProjector`, `padicWindowDecomposition`,
  `padicTorsionModDecomposition`
* Sharpness: `not_isUnit_pow_card_sub_one_sub_one`, `padicResidue_weight_one_eq_weight_prime`,
  `padicResidue_nonunique_degree_prime_expansion`, `not_isUnit_two_factorial_padicInt`
-/

public section

namespace PaperLib.KTheory.AdamsProjector.PadicWeightSplitting

/-! ### 1. Unit Arithmetic in the Ring of $\ell$-adic Integers $\mathbb{Z}_\ell$ -/

section PadicUnitArithmetic
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]

/-- An $\ell$-adic integer $x \in \mathbb{Z}_\ell$ is a unit iff `PadicInt.toZMod x ≠ 0`. -/
theorem isUnit_iff_toZMod_ne_zero (x : ℤ_[ℓ]) : IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- An $\ell$-adic integer $x \in \mathbb{Z}_\ell$ is a unit iff `PadicInt.toZMod x` is a unit. -/
theorem isUnit_iff_isUnit_toZMod (x : ℤ_[ℓ]) : IsUnit x ↔ IsUnit (PadicInt.toZMod x) := by
  rw [isUnit_iff_toZMod_ne_zero, isUnit_iff_ne_zero]

/-- A difference $x - y \in \mathbb{Z}_\ell$ is a unit iff $x \not\equiv y \pmod{\ell}$. -/
theorem isUnit_sub_iff_toZMod_ne (x y : ℤ_[ℓ]) :
    IsUnit (x - y) ↔ PadicInt.toZMod x ≠ PadicInt.toZMod y := by
  rw [isUnit_iff_toZMod_ne_zero, map_sub, sub_ne_zero]

/-- An integer $n \in \mathbb{Z}$ cast into `ℤ_[ℓ]` is a unit iff $\ell \nmid n$ in $\mathbb{Z}$. -/
theorem isUnit_intCast_iff_not_dvd (n : ℤ) : IsUnit (n : ℤ_[ℓ]) ↔ ¬ ((ℓ : ℤ) ∣ n) := by
  rw [isUnit_iff_toZMod_ne_zero, map_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A natural number $n \in \mathbb{N}$ cast into `ℤ_[ℓ]` is a unit iff $\ell \nmid n$. -/
theorem isUnit_natCast_iff_not_dvd (n : ℕ) : IsUnit (n : ℤ_[ℓ]) ↔ ¬ (ℓ ∣ n) := by
  rw [isUnit_iff_toZMod_ne_zero, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

/-- Every positive natural number strictly smaller than $\ell$ casts to a unit in `ℤ_[ℓ]`. -/
theorem isUnit_natCast_of_pos_of_lt {n : ℕ} (hpos : 0 < n) (hlt : n < ℓ) : IsUnit (n : ℤ_[ℓ]) :=
  (isUnit_natCast_iff_not_dvd n).mpr (Nat.not_dvd_of_pos_of_lt hpos hlt)

/-- **Large-Prime Factorial Unit Theorem**: For $N < \ell$, $(N! : \mathbb{Z}_\ell)$ is a unit. -/
theorem isUnit_factorial_padicInt_of_lt {N : ℕ} (hN : N < ℓ) : IsUnit (N.factorial : ℤ_[ℓ]) := by
  rw [isUnit_natCast_iff_not_dvd, Nat.Prime.dvd_factorial (Fact.out : Nat.Prime ℓ)]
  exact not_le_of_gt hN

/-- Exact factorial unit criterion: $(N! : \mathbb{Z}_\ell)$ is a unit iff $N < \ell$. -/
theorem isUnit_factorial_padicInt_iff (N : ℕ) : IsUnit (N.factorial : ℤ_[ℓ]) ↔ N < ℓ := by
  rw [isUnit_natCast_iff_not_dvd, Nat.Prime.dvd_factorial (Fact.out : Nat.Prime ℓ), not_le]

/-- Whenever $N \ge \ell$, $(N! : \mathbb{Z}_\ell)$ is not a unit in `ℤ_[ℓ]`. -/
theorem not_isUnit_factorial_padicInt_of_le {N : ℕ} (hN : ℓ ≤ N) :
    ¬ IsUnit (N.factorial : ℤ_[ℓ]) :=
  mt (isUnit_factorial_padicInt_iff N).mp (not_lt_of_ge hN)

/-- Explicit $\ell$-adic inverse of `(N.factorial : ℤ_[ℓ])` under $N < \ell$. -/
noncomputable def factorialInvPadic {N : ℕ} (hN : N < ℓ) : ℤ_[ℓ] :=
  (((isUnit_factorial_padicInt_of_lt (ℓ := ℓ) hN).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

@[simp] lemma factorial_mul_factorialInvPadic {N : ℕ} (hN : N < ℓ) :
    (N.factorial : ℤ_[ℓ]) * factorialInvPadic hN = 1 :=
  (isUnit_factorial_padicInt_of_lt (ℓ := ℓ) hN).mul_val_inv

@[simp] lemma factorialInvPadic_mul_factorial {N : ℕ} (hN : N < ℓ) :
    factorialInvPadic hN * (N.factorial : ℤ_[ℓ]) = 1 :=
  (isUnit_factorial_padicInt_of_lt (ℓ := ℓ) hN).val_inv_mul
end PadicUnitArithmetic

/-! ### 2. Regime I: Complete Adams Weight Splitting for $\ell > N$ (Soulé §1.4) -/

section ScaledConsecutiveLagrange
open Polynomial

private lemma degree_C_mul_le_of_ring {R : Type*} [CommRing R] (c : R) (p : R[X]) :
    (C c * p).degree ≤ p.degree := by
  refine le_trans (Polynomial.degree_mul_le (C c) p) ?_
  simpa only [zero_add] using add_le_add_left (Polynomial.degree_C_le (a := c)) p.degree

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ r ∈ s, f r).coeff n = ∑ r ∈ s, (f r).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma prod_range_sub_eq_factorial (k : ℕ) :
    (∏ m ∈ Finset.range k, ((k : ℤ) - (m : ℤ))) = (k.factorial : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ']
    have hshift : (∏ m ∈ Finset.range k, (((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ))) =
        ∏ m ∈ Finset.range k, ((k : ℤ) - (m : ℤ)) := Finset.prod_congr rfl fun _ _ ↦ by omega
    rw [hshift, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_erase_consec_sub {N r : ℕ} (hr : r ≤ N) :
    (∏ m ∈ (Finset.range (N + 1)).erase r, ((r : ℤ) - (m : ℤ))) =
      (-1 : ℤ) ^ (N - r) * (r.factorial : ℤ) * ((N - r).factorial : ℤ) := by
  induction N with
  | zero => simp [Nat.eq_zero_of_le_zero hr]
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hr with rfl | hlt
    · have herase : (Finset.range (N + 2)).erase (N + 1) = Finset.range (N + 1) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [herase, prod_range_sub_eq_factorial]
      simp
    · have hr' : r ≤ N := Nat.lt_succ_iff.mp hlt
      have herase : (Finset.range (N + 2)).erase r =
          insert (N + 1) ((Finset.range (N + 1)).erase r) := by
        ext m
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hnotmem : N + 1 ∉ (Finset.range (N + 1)).erase r := by
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [herase, Finset.prod_insert hnotmem, ih hr', Nat.succ_sub hr', pow_succ,
        Nat.factorial_succ, show ((r : ℤ) - ((N + 1 : ℕ) : ℤ)) = -(((N - r : ℕ) : ℤ) + 1) by omega]
      push_cast
      ring

/-- Integral scaled Lagrange basis polynomial in `ℤ[X]` at consecutive nodes $1, \dots, N + 1$:
$L_{N, r}(X) = (-1)^{N - r} \binom{N}{r} \prod_{m \ne r} (X - (m + 1))$. -/
noncomputable def scaledLagrangeBasisPoly (N : ℕ) (r : Fin (N + 1)) : ℤ[X] :=
  C ((-1 : ℤ) ^ (N - r.val) * (Nat.choose N r.val : ℤ)) *
    ∏ m ∈ (Finset.range (N + 1)).erase r.val, (X - C ((m + 1 : ℕ) : ℤ))

/-- At any distinct node $s + 1 \ne r + 1$, `scaledLagrangeBasisPoly N r` evaluates to $0$. -/
theorem eval_scaledLagrangeBasisPoly_of_ne {N : ℕ} (r s : Fin (N + 1)) (hrs : s ≠ r) :
    (scaledLagrangeBasisPoly N r).eval ((s.val + 1 : ℕ) : ℤ) = 0 := by
  rw [scaledLagrangeBasisPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hmem : s.val ∈ (Finset.range (N + 1)).erase r.val :=
    Finset.mem_erase.mpr ⟨fun hv ↦ hrs (Fin.ext hv), Finset.mem_range.mpr s.isLt⟩
  rw [Finset.prod_eq_zero hmem (by simp), mul_zero]

/-- At its own node $r + 1$, `scaledLagrangeBasisPoly N r` evaluates to $N!$ in $\mathbb{Z}$. -/
theorem eval_scaledLagrangeBasisPoly_self (N : ℕ) (r : Fin (N + 1)) :
    (scaledLagrangeBasisPoly N r).eval ((r.val + 1 : ℕ) : ℤ) = (N.factorial : ℤ) := by
  rw [scaledLagrangeBasisPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod_eq : (∏ m ∈ (Finset.range (N + 1)).erase r.val,
        (X - C ((m + 1 : ℕ) : ℤ)).eval ((r.val + 1 : ℕ) : ℤ)) =
      ∏ m ∈ (Finset.range (N + 1)).erase r.val, ((r.val : ℤ) - (m : ℤ)) :=
    Finset.prod_congr rfl fun _ _ ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      omega
  have hr_le : r.val ≤ N := Nat.le_of_lt_succ r.isLt
  rw [hprod_eq, prod_erase_consec_sub hr_le]
  have hsign : (-1 : ℤ) ^ (N - r.val) * (-1 : ℤ) ^ (N - r.val) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    ((-1 : ℤ) ^ (N - r.val) * (Nat.choose N r.val : ℤ)) *
        ((-1 : ℤ) ^ (N - r.val) * (r.val.factorial : ℤ) * ((N - r.val).factorial : ℤ))
      = ((-1 : ℤ) ^ (N - r.val) * (-1 : ℤ) ^ (N - r.val)) *
          (((Nat.choose N r.val * r.val.factorial * (N - r.val).factorial : ℕ) : ℤ)) := by
        push_cast
        ring
    _ = (N.factorial : ℤ) := by rw [hsign, one_mul, Nat.choose_mul_factorial_mul_factorial hr_le]

/-- Every `scaledLagrangeBasisPoly N r` has polynomial degree strictly less than $N + 1$. -/
theorem degree_scaledLagrangeBasisPoly_lt (N : ℕ) (r : Fin (N + 1)) :
    (scaledLagrangeBasisPoly N r).degree < ((N + 1 : ℕ) : WithBot ℕ) := by
  rw [scaledLagrangeBasisPoly]
  refine lt_of_le_of_lt (degree_C_mul_le_of_ring _ _)
    (lt_of_le_of_lt (Polynomial.degree_prod_le ((Finset.range (N + 1)).erase r.val) _) ?_)
  have hdeg1 : ∀ m ∈ (Finset.range (N + 1)).erase r.val,
      (X - C ((m + 1 : ℕ) : ℤ)).degree = (1 : WithBot ℕ) := fun _ _ ↦ Polynomial.degree_X_sub_C _
  rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, nsmul_one,
    Finset.card_erase_of_mem (Finset.mem_range.mpr r.isLt), Finset.card_range, Nat.add_sub_cancel]
  exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self N)

/-- **Integral Scaled Lagrange Monomial Identity**:
$N! \cdot X^j = \sum_{r = 0}^N (r + 1)^j L_{N, r}(X)$ in `ℤ[X]`. -/
theorem factorial_mul_X_pow_eq_sum_scaledLagrange (N : ℕ) (j : Fin (N + 1)) :
    C (N.factorial : ℤ) * X ^ j.val =
      ∑ r : Fin (N + 1), C (((r.val + 1 : ℕ) : ℤ) ^ j.val) * scaledLagrangeBasisPoly N r := by
  let v : Fin (N + 1) → ℤ := fun s ↦ ((s.val + 1 : ℕ) : ℤ)
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (N + 1))) := fun _ _ _ _ hEq ↦
    Fin.ext (Nat.succ.inj (Int.ofNat.inj hEq))
  have hcard : (Finset.card (Finset.univ : Finset (Fin (N + 1))) : WithBot ℕ) =
      ((N + 1 : ℕ) : WithBot ℕ) := by rw [Finset.card_fin]
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin (N + 1))) hv
    ?_ ?_ ?_
  · rw [hcard]
    refine lt_of_le_of_lt (degree_C_mul_le_of_ring _ _) ?_
    rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  · rw [hcard]
    exact lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (N + 1))).mpr fun r _ ↦
        lt_of_le_of_lt (degree_C_mul_le_of_ring _ _) (degree_scaledLagrangeBasisPoly_lt N r))
  · intro s _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have heval_sum : (∑ r : Fin (N + 1),
          C (((r.val + 1 : ℕ) : ℤ) ^ j.val) * scaledLagrangeBasisPoly N r).eval (v s) =
        ∑ r : Fin (N + 1),
          (C (((r.val + 1 : ℕ) : ℤ) ^ j.val) * scaledLagrangeBasisPoly N r).eval (v s) := by
      simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom (v s))
        (fun r : Fin (N + 1) ↦ C (((r.val + 1 : ℕ) : ℤ) ^ j.val) * scaledLagrangeBasisPoly N r) _
    rw [heval_sum, Finset.sum_eq_single s]
    · simp only [v, Polynomial.eval_mul, Polynomial.eval_C, eval_scaledLagrangeBasisPoly_self,
        mul_comm]
    · exact fun r _ hrs ↦ by simp only [v, Polynomial.eval_mul, Polynomial.eval_C,
        eval_scaledLagrangeBasisPoly_of_ne r s hrs.symm, mul_zero]
    · exact fun hs_not ↦ False.elim (hs_not (Finset.mem_univ s))

/-- The $X^i$-coefficient of `scaledLagrangeBasisPoly N r` in $\mathbb{Z}$. -/
noncomputable def scaledLagrangeCoeff (N : ℕ) (r i : Fin (N + 1)) : ℤ :=
  (scaledLagrangeBasisPoly N r).coeff i.val

/-- **Integral Vandermonde Duality**:
$\sum_{r = 0}^N \alpha_{N, r, i} (r + 1)^j = N! \cdot \delta_{i, j}$ in $\mathbb{Z}$. -/
theorem sum_scaledLagrangeCoeff_mul_pow (N : ℕ) (i j : Fin (N + 1)) :
    (∑ r : Fin (N + 1), scaledLagrangeCoeff N r i * (((r.val + 1 : ℕ) : ℤ) ^ j.val)) =
      if i = j then (N.factorial : ℤ) else 0 := by
  have hpoly := congr_arg (fun p : ℤ[X] ↦ p.coeff i.val)
    (factorial_mul_X_pow_eq_sum_scaledLagrange N j)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, coeff_finset_sum] at hpoly
  have hsum : (∑ r : Fin (N + 1),
        (C (((r.val + 1 : ℕ) : ℤ) ^ j.val) * scaledLagrangeBasisPoly N r).coeff i.val) =
      ∑ r : Fin (N + 1), scaledLagrangeCoeff N r i * (((r.val + 1 : ℕ) : ℤ) ^ j.val) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.coeff_C_mul, scaledLagrangeCoeff, mul_comm]
  rw [hsum] at hpoly
  rw [← hpoly]
  by_cases h : i = j
  · simp [h]
  · simp [h, show i.val ≠ j.val from fun hv ↦ h (Fin.ext hv)]

/-- Cast of the integral Vandermonde duality identity into $\mathbb{Z}_\ell$. -/
theorem sum_scaledLagrangeCoeff_mul_pow_padic {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (N : ℕ) (i j : Fin (N + 1)) :
    (∑ r : Fin (N + 1),
      (scaledLagrangeCoeff N r i : ℤ_[ℓ]) * (((r.val + 1 : ℕ) : ℤ_[ℓ]) ^ j.val)) =
      if i = j then (N.factorial : ℤ_[ℓ]) else 0 := by
  have hZ := congr_arg (Int.cast : ℤ → ℤ_[ℓ]) (sum_scaledLagrangeCoeff_mul_pow N i j)
  have hcast : (∑ r : Fin (N + 1),
      (scaledLagrangeCoeff N r i : ℤ_[ℓ]) * (((r.val + 1 : ℕ) : ℤ_[ℓ]) ^ j.val)) =
      (((∑ r : Fin (N + 1),
        scaledLagrangeCoeff N r i * (((r.val + 1 : ℕ) : ℤ) ^ j.val)) : ℤ) : ℤ_[ℓ]) := by
    push_cast
    rfl
  rw [hcast, hZ]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]
end ScaledConsecutiveLagrange

section RegimeOneLargePrime

/-- A $\mathbb{Z}_\ell$-module $M$ equipped with multiplicative $\mathbb{Z}_\ell$-linear Adams
operations $\psi^k$ ($k \ge 1$) expanding polynomially in $1, k, \dots, k^N$. -/
structure PadicPolynomialAdamsModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (N : ℕ)
    (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] where
  /-- The family of $\mathbb{Z}_\ell$-linear Adams endomorphisms indexed by $k \in \mathbb{N}$. -/
  psi : ℕ → (M →ₗ[ℤ_[ℓ]] M)
  /-- Normalization at $k = 1$: $\psi^1 = \mathrm{id}_M$. -/
  psi_one : psi 1 = LinearMap.id
  /-- Multiplicativity for positive multipliers: $\psi^k \circ \psi^m = \psi^{k m}$. -/
  psi_mul : ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m → (psi k).comp (psi m) = psi (k * m)
  /-- Degree-$\le N$ polynomial expansion of $\psi^k(x)$ for all $k \ge 1$. -/
  poly_sum : ∀ x : M, ∃ c : Fin (N + 1) → M,
    ∀ {k : ℕ}, 1 ≤ k → psi k x = ∑ j : Fin (N + 1), (((k : ℤ_[ℓ]) ^ j.val) • c j)

/-- Simultaneous Adams weight-$j$ eigenspace $M^{(j)} = \{x \in M \mid \forall k \ge 1, \psi^k(x) =
k^j x\}$. -/
def PadicWeightSpace {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M)) (j : ℕ) : Submodule ℤ_[ℓ] M where
  carrier := {x : M | ∀ k : ℕ, 1 ≤ k → psi k x = ((k : ℤ_[ℓ]) ^ j) • x}
  zero_mem' _ _ := by simp
  add_mem' hx hy k hk := by rw [map_add, hx k hk, hy k hk, smul_add]
  smul_mem' _ _ hx k hk := by rw [map_smul, hx k hk, smul_comm]

/-- Membership characterization for `PadicWeightSpace`. -/
lemma mem_padicWeightSpace_iff {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] {psi : ℕ → (M →ₗ[ℤ_[ℓ]] M)} {j : ℕ} {x : M} :
    x ∈ PadicWeightSpace psi j ↔ ∀ k : ℕ, 1 ≤ k → psi k x = ((k : ℤ_[ℓ]) ^ j) • x := by
      exact Iff.rfl

section LargePrimeProjectors
variable {ℓ N : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]

@[simp] lemma PadicPolynomialAdamsModule.psi_one_apply
    (A : PadicPolynomialAdamsModule ℓ N M) (x : M) : A.psi 1 x = x := by
  rw [A.psi_one, LinearMap.id_apply]

lemma PadicPolynomialAdamsModule.psi_comp_apply
    (A : PadicPolynomialAdamsModule ℓ N M) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (x : M) :
    A.psi k (A.psi m x) = A.psi (k * m) x := LinearMap.congr_fun (A.psi_mul hk hm) x

/-- Positive Adams operations on a `PadicPolynomialAdamsModule` commute pairwise. -/
theorem PadicPolynomialAdamsModule.psi_comm
    (A : PadicPolynomialAdamsModule ℓ N M) {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (A.psi k).comp (A.psi m) = (A.psi m).comp (A.psi k) := by
  rw [A.psi_mul hk hm, A.psi_mul hm hk, mul_comm]

/-- Integral scaled weight-$i$ endomorphism $Q_i = \sum_{r=0}^N \alpha_{N, r, i} \psi^{r+1}$. -/
noncomputable def scaledWeightOperator (A : PadicPolynomialAdamsModule ℓ N M)
    (i : Fin (N + 1)) : M →ₗ[ℤ_[ℓ]] M :=
  ∑ r : Fin (N + 1), (scaledLagrangeCoeff N r i : ℤ_[ℓ]) • A.psi (r.val + 1)

lemma scaledWeightOperator_apply (A : PadicPolynomialAdamsModule ℓ N M) (i : Fin (N + 1)) (x : M) :
    scaledWeightOperator A i x =
      ∑ r : Fin (N + 1), (scaledLagrangeCoeff N r i : ℤ_[ℓ]) • A.psi (r.val + 1) x := by
  simp [scaledWeightOperator]

private lemma sum_scaledLagrange_smul_eq_factorial_smul (i : Fin (N + 1)) (f : ℕ → M)
    (d : Fin (N + 1) → M)
    (hf : ∀ {m : ℕ}, 1 ≤ m → f m = ∑ j : Fin (N + 1), (((m : ℤ_[ℓ]) ^ j.val) • d j)) :
    (∑ r : Fin (N + 1), (scaledLagrangeCoeff N r i : ℤ_[ℓ]) • f (r.val + 1)) =
      (N.factorial : ℤ_[ℓ]) • d i := by
  have hexp : ∀ r : Fin (N + 1), (scaledLagrangeCoeff N r i : ℤ_[ℓ]) • f (r.val + 1) =
      ∑ j : Fin (N + 1),
        ((scaledLagrangeCoeff N r i : ℤ_[ℓ]) * (((r.val + 1 : ℕ) : ℤ_[ℓ]) ^ j.val)) • d j := by
    intro r
    rw [hf (Nat.succ_le_succ (Nat.zero_le r.val)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (N + 1), (∑ r : Fin (N + 1),
        ((scaledLagrangeCoeff N r i : ℤ_[ℓ]) * (((r.val + 1 : ℕ) : ℤ_[ℓ]) ^ j.val)) • d j) =
      (if i = j then (N.factorial : ℤ_[ℓ]) else 0) • d j := fun _ ↦ by
    rw [← Finset.sum_smul, sum_scaledLagrangeCoeff_mul_pow_padic]
  simp_rw [hinner]
  rw [Finset.sum_eq_single i]
  · simp
  · exact fun _ _ hji ↦ by simp [hji.symm]
  · exact fun hi_not ↦ False.elim (hi_not (Finset.mem_univ i))

/-- On any expansion $\psi^k(y) = \sum_{j=0}^N k^j d_j$ ($k \ge 1$), $Q_i(y) = N! \cdot d_i$. -/
theorem scaledWeightOperator_eq_factorial_smul_of_expansion
    (A : PadicPolynomialAdamsModule ℓ N M) (i : Fin (N + 1)) (y : M) (d : Fin (N + 1) → M)
    (hd : ∀ {k : ℕ}, 1 ≤ k → A.psi k y = ∑ j : Fin (N + 1), (((k : ℤ_[ℓ]) ^ j.val) • d j)) :
    scaledWeightOperator A i y = (N.factorial : ℤ_[ℓ]) • d i := by
  rw [scaledWeightOperator_apply]
  exact sum_scaledLagrange_smul_eq_factorial_smul i (fun m ↦ A.psi m y) d hd

/-- **$\ell$-adic Adams Weight Projector (Soulé §1.4)**:
$P_i = (N!)^{-1} \sum_{r=0}^N \alpha_{N, r, i} \psi^{r+1}$ for $N < \ell$. -/
noncomputable def padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) : M →ₗ[ℤ_[ℓ]] M :=
  factorialInvPadic (ℓ := ℓ) hN • scaledWeightOperator A i

lemma padicWeightProjector_apply (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) (x : M) :
    padicWeightProjector A hN i x = factorialInvPadic (ℓ := ℓ) hN • scaledWeightOperator A i x := by
  rfl

/-- Explicit extraction of polynomial Adams weight components: $P_i(x) = c_i$ when $N < \ell$. -/
theorem padicWeightProjector_eq_coeff_of_expansion (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) (x : M) (c : Fin (N + 1) → M)
    (hc : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ j : Fin (N + 1), (((k : ℤ_[ℓ]) ^ j.val) • c j)) :
    padicWeightProjector A hN i x = c i := by
  rw [padicWeightProjector_apply, scaledWeightOperator_eq_factorial_smul_of_expansion A i x c hc,
    ← mul_smul, factorialInvPadic_mul_factorial, one_smul]

/-- **Uniqueness of Polynomial Weight Coefficients**: When $N < \ell$, the expansion tuple $c$ is
unique. -/
theorem poly_coeff_unique_of_lt (A : PadicPolynomialAdamsModule ℓ N M) (hN : N < ℓ) (x : M)
    (c₁ c₂ : Fin (N + 1) → M)
    (hc₁ : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ j : Fin (N + 1), (((k : ℤ_[ℓ]) ^ j.val) • c₁ j))
    (hc₂ : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ j : Fin (N + 1), (((k : ℤ_[ℓ]) ^ j.val) • c₂ j)) :
    c₁ = c₂ := funext fun i ↦ by
  rw [← padicWeightProjector_eq_coeff_of_expansion A hN i x c₁ hc₁,
    padicWeightProjector_eq_coeff_of_expansion A hN i x c₂ hc₂]

/-- **Partition of Unity**: $\sum_{i = 0}^N P_i = \mathrm{id}_M$ for $N < \ell$. -/
theorem sum_padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M) (hN : N < ℓ) :
    (∑ i : Fin (N + 1), padicWeightProjector A hN i) = LinearMap.id := by
  ext x
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  obtain ⟨c, hc⟩ := A.poly_sum x
  have h1 := hc (le_refl 1)
  rw [Finset.sum_congr rfl fun i _ ↦ padicWeightProjector_eq_coeff_of_expansion A hN i x c hc]
  rw [A.psi_one_apply] at h1
  simpa using h1.symm

/-- Pointwise partition of unity $x = \sum_{i=0}^N P_i(x)$ for $N < \ell$. -/
theorem sum_padicWeightProjector_apply (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (x : M) : (∑ i : Fin (N + 1), padicWeightProjector A hN i x) = x := by
  simpa only [LinearMap.sum_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (sum_padicWeightProjector A hN) x

/-- **Simultaneous Adams Eigenvalue Action**: $\psi^k(P_i(x)) = k^i P_i(x)$ for *all* $k \ge 1$
(including $k = \ell$). -/
theorem psi_padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) {k : ℕ} (hk : 1 ≤ k) (x : M) :
    A.psi k (padicWeightProjector A hN i x) =
      ((k : ℤ_[ℓ]) ^ i.val) • padicWeightProjector A hN i x := by
  obtain ⟨c, hc⟩ := A.poly_sum x
  have hci : padicWeightProjector A hN i x = c i :=
    padicWeightProjector_eq_coeff_of_expansion A hN i x c hc
  have hshift : ∀ {m : ℕ}, 1 ≤ m → A.psi k (A.psi m x) =
      ∑ j : Fin (N + 1), (((m : ℤ_[ℓ]) ^ j.val) • (((k : ℤ_[ℓ]) ^ j.val) • c j)) := fun {m} hm ↦ by
    rw [A.psi_comp_apply hk hm, mul_comm k m, hc (Nat.mul_le_mul hm hk)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_mul, mul_pow, mul_smul]
  calc
    A.psi k (padicWeightProjector A hN i x) = factorialInvPadic (ℓ := ℓ) hN •
        ∑ r : Fin (N + 1), (scaledLagrangeCoeff N r i : ℤ_[ℓ]) • A.psi k (A.psi (r.val + 1) x) := by
      rw [padicWeightProjector_apply, scaledWeightOperator_apply, map_smul, map_sum]
      simp_rw [map_smul]
    _ = ((k : ℤ_[ℓ]) ^ i.val) • c i := by
      rw [sum_scaledLagrange_smul_eq_factorial_smul i (fun m ↦ A.psi k (A.psi m x))
        (fun j ↦ ((k : ℤ_[ℓ]) ^ j.val) • c j) hshift,
        ← mul_smul, factorialInvPadic_mul_factorial, one_smul]
    _ = ((k : ℤ_[ℓ]) ^ i.val) • padicWeightProjector A hN i x := by rw [hci]

/-- Operator form of the simultaneous Adams eigenvalue relation: $\psi^k \circ P_i = k^i P_i$. -/
theorem psi_comp_padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) {k : ℕ} (hk : 1 ≤ k) :
    (A.psi k).comp (padicWeightProjector A hN i) =
      ((k : ℤ_[ℓ]) ^ i.val) • padicWeightProjector A hN i :=
  LinearMap.ext fun x ↦ psi_padicWeightProjector A hN i hk x

/-- **Frobenius-Adams Prime Specialization ($k = \ell$)**: $\psi^\ell(P_i(x)) = \ell^i P_i(x)$. -/
theorem psi_prime_padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) (x : M) :
    A.psi ℓ (padicWeightProjector A hN i x) =
      ((ℓ : ℤ_[ℓ]) ^ i.val) • padicWeightProjector A hN i x :=
  psi_padicWeightProjector A hN i (Fact.out : Nat.Prime ℓ).one_le x

/-- Every projected vector $P_i(x)$ lies in `PadicWeightSpace A.psi i.val`. -/
theorem padicWeightProjector_mem_weightSpace (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) (x : M) :
    padicWeightProjector A hN i x ∈ PadicWeightSpace A.psi i.val :=
  fun _ hk ↦ psi_padicWeightProjector A hN i hk x

/-- On $y \in M^{(j)}$, $P_i(y) = \delta_{i, j} y$. -/
theorem padicWeightProjector_apply_of_mem_weightSpace (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i j : Fin (N + 1)) {y : M} (hy : y ∈ PadicWeightSpace A.psi j.val) :
    padicWeightProjector A hN i y = if i = j then y else 0 := by
  let d : Fin (N + 1) → M := fun m ↦ if m = j then y else 0
  have hd : ∀ {k : ℕ}, 1 ≤ k → A.psi k y = ∑ m : Fin (N + 1), (((k : ℤ_[ℓ]) ^ m.val) • d m) := by
    intro k hk
    rw [hy k hk, Finset.sum_eq_single j]
    · simp [d]
    · exact fun _ _ hmj ↦ by simp [d, hmj]
    · exact fun hj_not ↦ False.elim (hj_not (Finset.mem_univ j))
  simpa only [d] using padicWeightProjector_eq_coeff_of_expansion A hN i y d hd

/-- **Idempotence**: $P_i \circ P_i = P_i$. -/
@[simp] theorem padicWeightProjector_comp_self (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) :
    (padicWeightProjector A hN i).comp (padicWeightProjector A hN i) =
      padicWeightProjector A hN i := by
  ext x
  rw [LinearMap.comp_apply, padicWeightProjector_apply_of_mem_weightSpace A hN i i
    (padicWeightProjector_mem_weightSpace A hN i x)]
  simp

/-- **Mutual Orthogonality**: $P_i \circ P_j = 0$ for $i \ne j$. -/
theorem padicWeightProjector_comp_of_ne (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) {i j : Fin (N + 1)} (hij : i ≠ j) :
    (padicWeightProjector A hN i).comp (padicWeightProjector A hN j) = 0 := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, padicWeightProjector_apply_of_mem_weightSpace A
    hN i j (padicWeightProjector_mem_weightSpace A hN j x)]
  simp [hij]

/-- Unified Kronecker-delta composition identity $P_i \circ P_j = \delta_{i, j} P_j$. -/
theorem padicWeightProjector_comp (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i j : Fin (N + 1)) :
    (padicWeightProjector A hN i).comp (padicWeightProjector A hN j) =
      if i = j then padicWeightProjector A hN j else 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, padicWeightProjector_comp_of_ne A hN hij]

/-- An element $x \in M$ belongs to $M^{(i)}$ iff $P_i(x) = x$. -/
theorem mem_padicWeightSpace_iff_projector_eq (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) (x : M) :
    x ∈ PadicWeightSpace A.psi i.val ↔ padicWeightProjector A hN i x = x := by
  refine ⟨fun hx ↦ ?_, fun hfix ↦ hfix ▸ padicWeightProjector_mem_weightSpace A hN i x⟩
  rw [padicWeightProjector_apply_of_mem_weightSpace A hN i i hx]
  simp

/-- The $\mathbb{Z}_\ell$-linear range of $P_i$ equals `PadicWeightSpace A.psi i.val`. -/
theorem range_padicWeightProjector (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (i : Fin (N + 1)) :
    LinearMap.range (padicWeightProjector A hN i) = PadicWeightSpace A.psi i.val := by
  ext x
  rw [LinearMap.mem_range, mem_padicWeightSpace_iff_projector_eq A hN i x]
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩
  simpa only [LinearMap.comp_apply] using
    LinearMap.congr_fun (padicWeightProjector_comp_self A hN i) y

/-- **Complete $\ell$-adic Adams Weight Decomposition (Soulé §1.4)**: For $N < \ell$,
$M \simeq_{\mathbb{Z}_\ell} \bigoplus_{j = 0}^N M^{(j)}$. -/
noncomputable def padicWeightDecomposition (A : PadicPolynomialAdamsModule ℓ N M) (hN : N < ℓ) :
    M ≃ₗ[ℤ_[ℓ]] ∀ j : Fin (N + 1), PadicWeightSpace A.psi j.val where
  toFun x j := ⟨padicWeightProjector A hN j x, padicWeightProjector_mem_weightSpace A hN j x⟩
  map_add' x y := funext fun j ↦ Subtype.ext (map_add (padicWeightProjector A hN j) x y)
  map_smul' a x := funext fun j ↦ Subtype.ext (map_smul (padicWeightProjector A hN j) a x)
  invFun f := ∑ j : Fin (N + 1), (f j : M)
  left_inv x := sum_padicWeightProjector_apply A hN x
  right_inv f := by
    ext i
    simp only [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [padicWeightProjector_apply_of_mem_weightSpace A hN i i (f i).property]
      simp
    · intro j _ hji
      rw [padicWeightProjector_apply_of_mem_weightSpace A hN i j (f j).property]
      simp [hji.symm]
    · exact fun hi_not ↦ False.elim (hi_not (Finset.mem_univ i))

@[simp] lemma padicWeightDecomposition_apply_coe (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (x : M) (j : Fin (N + 1)) :
    ((padicWeightDecomposition A hN x j) : M) = padicWeightProjector A hN j x := by rfl

@[simp] lemma padicWeightDecomposition_symm_apply (A : PadicPolynomialAdamsModule ℓ N M)
    (hN : N < ℓ) (f : ∀ j : Fin (N + 1), PadicWeightSpace A.psi j.val) :
    (padicWeightDecomposition A hN).symm f = ∑ j : Fin (N + 1), (f j : M) := by rfl
end LargePrimeProjectors
end RegimeOneLargePrime

/-! ### 3. Regime II: Primitive-Root Projectors for Arbitrary $\ell$ (Soulé §2.2) -/

section RegimeTwoPrimitiveRoot
open Polynomial

/-- A positive integer $k_0 \ge 2$ is a primitive-root Adams multiplier for $\ell$ if its residue
modulo $\ell$ lifts to a generator of `(ZMod ℓ)ˣ` of multiplicative order $\ell - 1$. -/
def IsPrimitiveRootMultiplier (ℓ k₀ : ℕ) [Fact (Nat.Prime ℓ)] : Prop :=
  2 ≤ k₀ ∧ ∃ u : (ZMod ℓ)ˣ, (u : ZMod ℓ) = (k₀ : ZMod ℓ) ∧ orderOf u = ℓ - 1

/-- Pairwise incongruence modulo $\ell - 1$ on a finite weight subset $W \subseteq \mathbb{N}$. -/
abbrev IsModIncongruentWindow (ℓ : ℕ) (W : Finset ℕ) : Prop :=
  (W : Set ℕ).Pairwise fun i j ↦ ¬ Nat.ModEq (ℓ - 1) i j

/-- **Existence of a Primitive-Root Adams Multiplier**: Cyclicity of `(ZMod ℓ)ˣ` produces an
integer $k_0 \ge 2$ whose residue modulo $\ell$ has multiplicative order $\ell - 1$. -/
theorem exists_primitiveRoot_multiplier (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    ∃ k₀ : ℕ, IsPrimitiveRootMultiplier ℓ k₀ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units ℓ] at hu
  let k₀ : ℕ := (u : ZMod ℓ).val + ℓ
  have h2 : 2 ≤ k₀ := le_trans (Fact.out : Nat.Prime ℓ).two_le (Nat.le_add_left ℓ _)
  exact ⟨k₀, h2, u, by simp [k₀, Nat.cast_add], hu⟩

/-- For every odd prime $\ell > 2$, there exists a primitive-root multiplier $2 \le k_0 < \ell$. -/
theorem exists_lt_primitiveRoot_multiplier {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 2 < ℓ) :
    ∃ k₀ : ℕ, k₀ < ℓ ∧ IsPrimitiveRootMultiplier ℓ k₀ := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units ℓ] at hu
  let k₀ : ℕ := (u : ZMod ℓ).val
  have hcoe : (u : ZMod ℓ) = (k₀ : ZMod ℓ) := (ZMod.natCast_zmod_val (u : ZMod ℓ)).symm
  have hk0 : k₀ ≠ 0 := fun h0 ↦ Units.ne_zero u (by rw [hcoe, h0, Nat.cast_zero])
  have hk1 : k₀ ≠ 1 := fun h1 ↦ by
    have hu1 : u = 1 := Units.ext (by rw [hcoe, h1, Nat.cast_one, Units.val_one])
    rw [hu1, orderOf_one] at hu
    omega
  exact ⟨k₀, ZMod.val_lt (u : ZMod ℓ), by omega, u, hcoe, hu⟩

section MultiplierArithmetic
variable {ℓ k₀ : ℕ} [Fact (Nat.Prime ℓ)]

lemma IsPrimitiveRootMultiplier.two_le (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) : 2 ≤ k₀ := hk₀.1

lemma IsPrimitiveRootMultiplier.one_le (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) : 1 ≤ k₀ :=
  le_trans (by decide : 1 ≤ 2) hk₀.1

lemma IsPrimitiveRootMultiplier.pos (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) : 0 < k₀ :=
  lt_of_lt_of_le (by decide : 0 < 2) hk₀.1

/-- Every primitive-root multiplier $k_0$ has nonzero residue in `ZMod ℓ`. -/
theorem IsPrimitiveRootMultiplier.toZMod_ne_zero (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) :
    (k₀ : ZMod ℓ) ≠ 0 := by
  rcases hk₀ with ⟨_, u, hu_coe, _⟩
  exact hu_coe ▸ Units.ne_zero u

/-- Every primitive-root multiplier $k_0$ satisfies $\ell \nmid k_0$. -/
theorem IsPrimitiveRootMultiplier.not_dvd (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) : ¬ (ℓ ∣ k₀) :=
  (ZMod.natCast_eq_zero_iff k₀ ℓ).not.mp hk₀.toZMod_ne_zero

/-- Every primitive-root multiplier $k_0$ casts to a unit in `ℤ_[ℓ]`. -/
theorem IsPrimitiveRootMultiplier.isUnit_padicInt (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) :
    IsUnit (k₀ : ℤ_[ℓ]) := (isUnit_natCast_iff_not_dvd k₀).mpr hk₀.not_dvd

private lemma isUnit_pow_sub_pow_iff_of_le
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {i j : ℕ} (hij : i ≤ j) :
    IsUnit (((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i)) ↔ ¬ Nat.ModEq (ℓ - 1) i j := by
  rcases hk₀ with ⟨_, u, hu_coe, hu_ord⟩
  rw [isUnit_iff_toZMod_ne_zero]
  have hmap : PadicInt.toZMod (((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i)) =
      (u : ZMod ℓ) ^ i * ((u : ZMod ℓ) ^ (j - i) - 1) := by
    simp only [map_sub, map_pow, map_natCast, ← hu_coe]
    conv_lhs => rw [(Nat.add_sub_of_le hij).symm]
    rw [pow_add]
    ring
  rw [hmap]
  have hzero_iff : (u : ZMod ℓ) ^ i * ((u : ZMod ℓ) ^ (j - i) - 1) = 0 ↔
      Nat.ModEq (ℓ - 1) i j := by
    rw [mul_eq_zero, or_iff_right (pow_ne_zero i (Units.ne_zero u)), sub_eq_zero,
      ← Units.val_pow_eq_pow_val, ← Units.val_one, ← Units.ext_iff, ← orderOf_dvd_iff_pow_eq_one,
      hu_ord, ← Nat.modEq_iff_dvd' hij]
  exact not_congr hzero_iff

/-- **Exact Primitive-Root Power-Difference Unit Criterion**:
`IsUnit ((k₀ ^ j : ℤ_[ℓ]) - (k₀ ^ i : ℤ_[ℓ])) ↔ ¬ Nat.ModEq (ℓ - 1) i j`. -/
theorem isUnit_pow_sub_pow_iff_not_modEq (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) (i j : ℕ) :
    IsUnit (((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i)) ↔ ¬ Nat.ModEq (ℓ - 1) i j := by
  rcases le_total i j with hij | hji
  · exact isUnit_pow_sub_pow_iff_of_le hk₀ hij
  · have hneg : ((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i) =
        -(((k₀ : ℤ_[ℓ]) ^ i) - ((k₀ : ℤ_[ℓ]) ^ j)) := by ring
    rw [hneg, IsUnit.neg_iff, isUnit_pow_sub_pow_iff_of_le hk₀ hji]
    exact not_congr Nat.ModEq.comm

/-- On any finite weight subset $W \subseteq \mathbb{N}$ pairwise incongruent modulo $\ell - 1$, all
distinct power differences $k_0^j - k_0^i$ ($i, j \in W$, $i \ne j$) are units in `ℤ_[ℓ]`. -/
theorem isUnit_pow_sub_pow_of_pairwise_not_modEq (hk₀ : IsPrimitiveRootMultiplier ℓ k₀)
    {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W) {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W)
    (hij : i ≠ j) : IsUnit (((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i)) :=
  (isUnit_pow_sub_pow_iff_not_modEq hk₀ i j).mpr (hW hi hj hij)

/-- `Finset.range (ℓ - 1) = {0, ..., ℓ - 2}` is pairwise incongruent modulo $\ell - 1$. -/
theorem pairwise_not_modEq_range (ℓ : ℕ) : IsModIncongruentWindow ℓ (Finset.range (ℓ - 1)) := by
  intro i hi j hj hij hmod
  rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at hmod
  exact hij hmod

/-- Any contiguous window `Finset.Ico a (a + w)` of width $w \le \ell - 1$ is pairwise incongruent
modulo $\ell - 1$. -/
theorem pairwise_not_modEq_Ico_window (ℓ a w : ℕ) (hw : w ≤ ℓ - 1) :
    IsModIncongruentWindow ℓ (Finset.Ico a (a + w)) := by
  intro i hi j hj hij hmod
  rw [Finset.mem_coe, Finset.mem_Ico] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (by omega)
      ((Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod)
  · exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hgt) (by omega)
      ((Nat.modEq_iff_dvd' (le_of_lt hgt)).mp hmod.symm)

end MultiplierArithmetic

section WindowProjectors

/-- Denominator $\prod_{j \in W \setminus \{i\}} (k_0^i - k_0^j) \in \mathbb{Z}_\ell$. -/
noncomputable def windowDenom (ℓ k₀ : ℕ) [Fact (Nat.Prime ℓ)] (W : Finset ℕ) (i : ℕ) : ℤ_[ℓ] :=
  ∏ j ∈ W.erase i, (((k₀ : ℤ_[ℓ]) ^ i) - ((k₀ : ℤ_[ℓ]) ^ j))

/-- Monic nodal annihilator polynomial $\prod_{j \in W} (X - k_0^j) \in \mathbb{Z}_\ell[X]$. -/
noncomputable def windowAnnihilatorPoly (ℓ k₀ : ℕ) [Fact (Nat.Prime ℓ)] (W : Finset ℕ) : ℤ_[ℓ][X] :=
  ∏ j ∈ W, (X - C ((k₀ : ℤ_[ℓ]) ^ j))

section WindowLagrangeBasis
variable {ℓ k₀ : ℕ} [Fact (Nat.Prime ℓ)]

/-- `windowDenom ℓ k₀ W i` is a unit in `ℤ_[ℓ]` for every $i \in W$. -/
theorem isUnit_windowDenom (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) : IsUnit (windowDenom ℓ k₀ W i) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun _ hj ↦
    isUnit_pow_sub_pow_of_pairwise_not_modEq hk₀ hW
      (Finset.mem_erase.mp hj).2 hi (Finset.mem_erase.mp hj).1

/-- Explicit $\ell$-adic inverse of `windowDenom ℓ k₀ W i` for $i \in W$. -/
noncomputable def windowDenomInv (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) : ℤ_[ℓ] :=
  (((isUnit_windowDenom hk₀ hW hi).unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

@[simp] lemma windowDenomInv_mul (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) :
    windowDenomInv hk₀ hW hi * windowDenom ℓ k₀ W i = 1 :=
  (isUnit_windowDenom hk₀ hW hi).val_inv_mul

/-- Integral Lagrange basis polynomial in `ℤ_[ℓ][X]` at the nodes $k_0^j$ ($j \in W$). -/
noncomputable def windowLagrangePoly (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (i : ℕ) : ℤ_[ℓ][X] :=
  if hi : i ∈ W then
    C (windowDenomInv hk₀ hW hi) * ∏ j ∈ W.erase i, (X - C ((k₀ : ℤ_[ℓ]) ^ j))
  else 0

lemma windowLagrangePoly_of_mem (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) :
    windowLagrangePoly hk₀ hW i =
      C (windowDenomInv hk₀ hW hi) * ∏ j ∈ W.erase i, (X - C ((k₀ : ℤ_[ℓ]) ^ j)) := by
  simp [windowLagrangePoly, hi]

/-- `windowLagrangePoly` evaluates to $1$ at $k_0^i$ ($i \in W$). -/
theorem eval_windowLagrangePoly_self (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) :
    (windowLagrangePoly hk₀ hW i).eval ((k₀ : ℤ_[ℓ]) ^ i) = 1 := by
  rw [windowLagrangePoly_of_mem hk₀ hW hi, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  have hprod : (∏ j ∈ W.erase i, (X - C ((k₀ : ℤ_[ℓ]) ^ j)).eval ((k₀ : ℤ_[ℓ]) ^ i)) =
      windowDenom ℓ k₀ W i := Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hprod, windowDenomInv_mul]

/-- `windowLagrangePoly` evaluates to $0$ at $k_0^j$ for $j \in W$ with $i \ne j$. -/
theorem eval_windowLagrangePoly_of_ne (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W) (hij : i ≠ j) :
    (windowLagrangePoly hk₀ hW i).eval ((k₀ : ℤ_[ℓ]) ^ j) = 0 := by
  rw [windowLagrangePoly_of_mem hk₀ hW hi, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, hj⟩) (by simp),
    mul_zero]

/-- $(X - k_0^i) \cdot E_i(X) = d_i^{-1} \prod_{j \in W} (X - k_0^j)$ in `ℤ_[ℓ][X]`. -/
theorem X_sub_C_mul_windowLagrangePoly (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) {i : ℕ} (hi : i ∈ W) :
    (X - C ((k₀ : ℤ_[ℓ]) ^ i)) * windowLagrangePoly hk₀ hW i =
      C (windowDenomInv hk₀ hW hi) * windowAnnihilatorPoly ℓ k₀ W := by
  rw [windowLagrangePoly_of_mem hk₀ hW hi, windowAnnihilatorPoly, mul_left_comm,
    Finset.mul_prod_erase W (fun j ↦ X - C ((k₀ : ℤ_[ℓ]) ^ j)) hi]

/-- For every nonempty pairwise-incongruent set $W$, $\sum_{i \in W} E_i(X) = 1$ in `ℤ_[ℓ][X]`. -/
theorem sum_windowLagrangePoly_eq_one (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (hWne : W.Nonempty) :
    (∑ i ∈ W, windowLagrangePoly hk₀ hW i) = 1 := by
  let v : ℕ → ℤ_[ℓ] := fun j ↦ (k₀ : ℤ_[ℓ]) ^ j
  have hv : Set.InjOn v W := fun i hi j hj hEq ↦ by
    by_contra hij
    have hunit := isUnit_pow_sub_pow_of_pairwise_not_modEq hk₀ hW hi hj hij
    rw [sub_eq_zero.mpr hEq.symm] at hunit
    exact not_isUnit_zero hunit
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq W hv ?_ ?_ ?_
  · refine lt_of_le_of_lt (Polynomial.degree_sum_le W _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (Finset.card W))).mpr fun i hi ↦ ?_)
    rw [windowLagrangePoly_of_mem hk₀ hW hi]
    refine lt_of_le_of_lt (degree_C_mul_le_of_ring _ _)
      (lt_of_le_of_lt (Polynomial.degree_prod_le (W.erase i) _) ?_)
    have hdeg1 : ∀ j ∈ W.erase i, (X - C ((k₀ : ℤ_[ℓ]) ^ j)).degree = (1 : WithBot ℕ) :=
      fun _ _ ↦ Polynomial.degree_X_sub_C _
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, nsmul_one]
    exact WithBot.coe_lt_coe.mpr (Finset.card_erase_lt_of_mem hi)
  · rw [Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr (Finset.card_pos.mpr hWne)
  · intro j hj
    rw [Polynomial.eval_one]
    have heval_sum : (∑ i ∈ W, windowLagrangePoly hk₀ hW i).eval (v j) =
        ∑ i ∈ W, (windowLagrangePoly hk₀ hW i).eval (v j) := by
      simpa only [Polynomial.coe_evalRingHom] using
        map_sum (Polynomial.evalRingHom (v j)) (fun i ↦ windowLagrangePoly hk₀ hW i) W
    rw [heval_sum, Finset.sum_eq_single j]
    · exact eval_windowLagrangePoly_self hk₀ hW hj
    · exact fun i hi hij ↦ eval_windowLagrangePoly_of_ne hk₀ hW hi hj hij
    · exact fun hj_not ↦ False.elim (hj_not hj)

end WindowLagrangeBasis

/-- Eigenspace $\ker(T - \mu \cdot \mathrm{id}_M)$ of a single $\mathbb{Z}_\ell$-linear operator. -/
noncomputable def PadicSingleEigenspace {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] (T : M →ₗ[ℤ_[ℓ]] M) (μ : ℤ_[ℓ]) : Submodule ℤ_[ℓ] M :=
  LinearMap.ker (T - μ • LinearMap.id)

@[simp] lemma mem_padicSingleEigenspace_iff {ℓ : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] {T : M →ₗ[ℤ_[ℓ]] M} {μ : ℤ_[ℓ]} {x : M} :
    x ∈ PadicSingleEigenspace T μ ↔ T x = μ • x := by
  rw [PadicSingleEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

/-- Window annihilator endomorphism $\prod_{j \in W} (\psi^{k_0} - k_0^j \cdot \mathrm{id}_M)$. -/
noncomputable def windowAnnihilatorOp {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M)) (k₀ : ℕ) (W : Finset ℕ) : M →ₗ[ℤ_[ℓ]] M :=
  Polynomial.aeval (psi k₀) (windowAnnihilatorPoly ℓ k₀ W)

/-- **$\ell$-adic Primitive-Root Window Projector (Soulé §2.2)**: $\Pi_i = E_i(\psi^{k_0})$. -/
noncomputable def padicWindowProjector {ℓ k₀ : ℕ} [Fact (Nat.Prime ℓ)]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (i : ℕ) : M →ₗ[ℤ_[ℓ]] M :=
  Polynomial.aeval (psi k₀) (windowLagrangePoly hk₀ hW i)

private lemma linearMap_pow_apply_of_eigen {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (T : M →ₗ[ℤ_[ℓ]] M) (μ : ℤ_[ℓ]) {y : M} (hy : T y = μ • y) (n : ℕ) :
    ((T ^ n : M →ₗ[ℤ_[ℓ]] M) y) = (μ ^ n) • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hy,
      ← mul_smul, ← pow_succ]

/-- Evaluation of any polynomial $p(T)$ on a $\mu$-eigenvector $y$ of $T$. -/
theorem aeval_linearMap_apply_of_eigen {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]
    (T : M →ₗ[ℤ_[ℓ]] M) (μ : ℤ_[ℓ]) {y : M} (hy : T y = μ • y) (p : ℤ_[ℓ][X]) :
    (Polynomial.aeval T p) y = (p.eval μ) • y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, linearMap_pow_apply_of_eigen T μ hy n,
      ← mul_smul]

section AnnihilatedSplitting
variable {ℓ k₀ : ℕ} [Fact (Nat.Prime ℓ)] {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]

/-- For nonempty $W$, the window projectors sum to $\mathrm{id}_M$ unconditionally on $M$. -/
theorem sum_padicWindowProjector_of_nonempty (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (hWne : W.Nonempty) :
    (∑ i ∈ W, padicWindowProjector psi hk₀ hW i) = LinearMap.id := by
  change (∑ i ∈ W, Polynomial.aeval (psi k₀) (windowLagrangePoly hk₀ hW i)) = LinearMap.id
  rw [← map_sum, sum_windowLagrangePoly_eq_one hk₀ hW hWne, map_one]
  rfl

/-- **Partition of Unity on Annihilated Modules**: $\sum_{i \in W} \Pi_i = \mathrm{id}_M$. -/
theorem sum_padicWindowProjector_of_annihilated (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (hAnn : windowAnnihilatorOp psi k₀ W = 0) :
    (∑ i ∈ W, padicWindowProjector psi hk₀ hW i) = LinearMap.id := by
  by_cases hWne : W.Nonempty
  · exact sum_padicWindowProjector_of_nonempty psi hk₀ hW hWne
  · rw [Finset.not_nonempty_iff_eq_empty] at hWne
    subst hWne
    ext x
    simpa [windowAnnihilatorOp, windowAnnihilatorPoly] using (LinearMap.congr_fun hAnn x).symm

/-- For annihilated $M$, every $\Pi_i(x)$ ($i \in W$) lies in $\ker(\psi^{k_0} - k_0^i)$. -/
theorem padicWindowProjector_mem_singleEigenspace (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ}
    (hW : IsModIncongruentWindow ℓ W) (hAnn : windowAnnihilatorOp psi k₀ W = 0)
    {i : ℕ} (hi : i ∈ W) (x : M) :
    padicWindowProjector psi hk₀ hW i x ∈ PadicSingleEigenspace (psi k₀) ((k₀ : ℤ_[ℓ]) ^ i) := by
  rw [PadicSingleEigenspace, LinearMap.mem_ker]
  have haeval_lin : (psi k₀ - ((k₀ : ℤ_[ℓ]) ^ i) • LinearMap.id : Module.End ℤ_[ℓ] M) =
      Polynomial.aeval (psi k₀) (X - C ((k₀ : ℤ_[ℓ]) ^ i)) := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rfl
  change ((psi k₀ - ((k₀ : ℤ_[ℓ]) ^ i) • LinearMap.id).comp
    (padicWindowProjector psi hk₀ hW i)) x = 0
  have hcomp_op : (psi k₀ - ((k₀ : ℤ_[ℓ]) ^ i) • LinearMap.id).comp
      (padicWindowProjector psi hk₀ hW i) =
      windowDenomInv hk₀ hW hi • windowAnnihilatorOp psi k₀ W := by
    rw [← Module.End.mul_eq_comp, haeval_lin, padicWindowProjector, ← map_mul,
      X_sub_C_mul_windowLagrangePoly hk₀ hW hi, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rfl
  rw [hcomp_op, hAnn, smul_zero, LinearMap.zero_apply]

/-- On $y \in \ker(\psi^{k_0} - k_0^j)$ ($j \in W$), $\Pi_i(y) = \delta_{i, j} y$ for $i \in W$. -/
theorem padicWindowProjector_apply_of_mem_eigenspace (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W)
    {y : M} (hy : y ∈ PadicSingleEigenspace (psi k₀) ((k₀ : ℤ_[ℓ]) ^ j)) :
    padicWindowProjector psi hk₀ hW i y = if i = j then y else 0 := by
  rw [mem_padicSingleEigenspace_iff] at hy
  rw [padicWindowProjector, aeval_linearMap_apply_of_eigen (psi k₀) ((k₀ : ℤ_[ℓ]) ^ j) hy]
  by_cases hij : i = j
  · subst hij
    simp [eval_windowLagrangePoly_self hk₀ hW hi]
  · simp [hij, eval_windowLagrangePoly_of_ne hk₀ hW hi hj hij]

/-- **Idempotence on Annihilated Modules**: $\Pi_i \circ \Pi_i = \Pi_i$ for $i \in W$. -/
theorem padicWindowProjector_comp_self_of_annihilated (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    (hAnn : windowAnnihilatorOp psi k₀ W = 0) {i : ℕ} (hi : i ∈ W) :
    (padicWindowProjector psi hk₀ hW i).comp (padicWindowProjector psi hk₀ hW i) =
      padicWindowProjector psi hk₀ hW i := by
  ext x
  rw [LinearMap.comp_apply, padicWindowProjector_apply_of_mem_eigenspace psi hk₀ hW hi hi
    (padicWindowProjector_mem_singleEigenspace psi hk₀ hW hAnn hi x)]
  simp

/-- **Mutual Orthogonality on Annihilated Modules**: $\Pi_i \circ \Pi_j = 0$ for distinct $i, j$. -/
theorem padicWindowProjector_comp_of_ne_of_annihilated (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    (hAnn : windowAnnihilatorOp psi k₀ W = 0) {i j : ℕ} (hi : i ∈ W) (hj : j ∈ W) (hij : i ≠ j) :
    (padicWindowProjector psi hk₀ hW i).comp (padicWindowProjector psi hk₀ hW j) = 0 := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, padicWindowProjector_apply_of_mem_eigenspace
    psi hk₀ hW hi hj (padicWindowProjector_mem_singleEigenspace psi hk₀ hW hAnn hj x)]
  simp [hij]

/-- **Primitive-Root Window Direct-Sum Decomposition (Soulé §2.2)**:
$M \simeq_{\mathbb{Z}_\ell} \bigoplus_{j \in W} \ker(\psi^{k_0} - k_0^j)$. -/
noncomputable def padicWindowDecomposition (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    (hAnn : windowAnnihilatorOp psi k₀ W = 0) :
    M ≃ₗ[ℤ_[ℓ]] ∀ j : W, PadicSingleEigenspace (psi k₀) ((k₀ : ℤ_[ℓ]) ^ j.val) where
  toFun x j := ⟨padicWindowProjector psi hk₀ hW j.val x,
    padicWindowProjector_mem_singleEigenspace psi hk₀ hW hAnn j.property x⟩
  map_add' x y := funext fun j ↦ Subtype.ext (map_add (padicWindowProjector psi hk₀ hW j.val) x y)
  map_smul' a x := funext fun j ↦ Subtype.ext (map_smul (padicWindowProjector psi hk₀ hW j.val) a x)
  invFun f := ∑ j ∈ W.attach, (f j : M)
  left_inv x := by
    have hattach := Finset.sum_attach W (fun j ↦ padicWindowProjector psi hk₀ hW j x)
    simpa only [hattach, LinearMap.sum_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (sum_padicWindowProjector_of_annihilated psi hk₀ hW hAnn) x
  right_inv f := by
    ext i
    simp only [map_sum]
    rw [Finset.sum_eq_single i]
    · rw [padicWindowProjector_apply_of_mem_eigenspace psi hk₀ hW
        i.property i.property (f i).property]
      simp
    · intro j _ hji
      rw [padicWindowProjector_apply_of_mem_eigenspace psi hk₀ hW
        i.property j.property (f j).property]
      simp [show i.val ≠ j.val from fun hv ↦ hji (Subtype.ext hv.symm)]
    · exact fun hi_not ↦ False.elim (hi_not (Finset.mem_attach W i))

@[simp] lemma padicWindowDecomposition_apply_coe (psi : ℕ → (M →ₗ[ℤ_[ℓ]] M))
    (hk₀ : IsPrimitiveRootMultiplier ℓ k₀) {W : Finset ℕ} (hW : IsModIncongruentWindow ℓ W)
    (hAnn : windowAnnihilatorOp psi k₀ W = 0) (x : M) (j : W) :
    ((padicWindowDecomposition psi hk₀ hW hAnn x j) : M) =
      padicWindowProjector psi hk₀ hW j.val x := by rfl

/-- Polynomial Adams evaluation formula: $(P(\psi^{k_0}))(x) = \sum_{m=0}^N P(k_0^m) c_m$. -/
theorem aeval_psi_eq_sum_eval_smul {N : ℕ}
    (A : PadicPolynomialAdamsModule ℓ N M) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) (x : M) (c : Fin (N + 1) → M)
    (hc : ∀ {k : ℕ}, 1 ≤ k → A.psi k x = ∑ m : Fin (N + 1), (((k : ℤ_[ℓ]) ^ m.val) • c m))
    (P : ℤ_[ℓ][X]) :
    (Polynomial.aeval (A.psi k₀) P) x =
      ∑ m : Fin (N + 1), (P.eval ((k₀ : ℤ_[ℓ]) ^ m.val)) • c m := by
  have hiter : ∀ t : ℕ, ((A.psi k₀) ^ t : M →ₗ[ℤ_[ℓ]] M) = A.psi (k₀ ^ t) := fun t ↦ by
    induction t with
    | zero => rw [pow_zero, pow_zero, Module.End.one_eq_id, A.psi_one]
    | succ t iht =>
      rw [pow_succ', Module.End.mul_eq_comp, iht, A.psi_mul hk₀ (Nat.one_le_pow t k₀ hk₀),
        ← pow_succ']
  have hpow : ∀ n : ℕ, (((A.psi k₀) ^ n : M →ₗ[ℤ_[ℓ]] M) x) =
      ∑ m : Fin (N + 1), ((((k₀ : ℤ_[ℓ]) ^ m.val) ^ n) • c m) := fun n ↦ by
    rw [hiter n, hc (Nat.one_le_pow n k₀ hk₀)]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.cast_pow, pow_right_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow n, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.eval_monomial, mul_smul]

/-- **Arbitrary-Degree Mod-$\ell$ Torsion Annihilation**: On any $\ell$-torsion polynomial Adams
module of *arbitrary* degree $N$ (including $N \ge \ell$), $\prod_{r = 0}^{\ell - 2} (\psi^{k_0} -
k_0^r) = 0$. -/
theorem windowAnnihilatorOp_range_eq_zero_of_torsion {N : ℕ}
    (A : PadicPolynomialAdamsModule ℓ N M) (hk₀ : IsPrimitiveRootMultiplier ℓ k₀)
    (hTors : ∀ y : M, (ℓ : ℤ_[ℓ]) • y = 0) :
    windowAnnihilatorOp A.psi k₀ (Finset.range (ℓ - 1)) = 0 := by
  have hpos : 0 < ℓ - 1 := Nat.sub_pos_of_lt (Fact.out : Nat.Prime ℓ).one_lt
  ext x
  obtain ⟨c, hc⟩ := A.poly_sum x
  rw [LinearMap.zero_apply, windowAnnihilatorOp, aeval_psi_eq_sum_eval_smul A hk₀.one_le x c hc]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  let r : ℕ := m.val % (ℓ - 1)
  have hr_mem : r ∈ Finset.range (ℓ - 1) := Finset.mem_range.mpr (Nat.mod_lt m.val hpos)
  have hpow_zmod : (k₀ : ZMod ℓ) ^ m.val = (k₀ : ZMod ℓ) ^ r := by
    conv_lhs => rw [(Nat.mod_add_div m.val (ℓ - 1)).symm]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hk₀.toZMod_ne_zero, one_pow, mul_one]
  have hker : (windowAnnihilatorPoly ℓ k₀ (Finset.range (ℓ - 1))).eval ((k₀ : ℤ_[ℓ]) ^ m.val) ∈
      RingHom.ker (PadicInt.toZMod (p := ℓ)) := by
    rw [RingHom.mem_ker, windowAnnihilatorPoly, Polynomial.eval_prod, map_prod]
    exact Finset.prod_eq_zero hr_mem (by simp [hpow_zmod])
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  rcases hker with ⟨q, hq⟩
  rw [hq, mul_comm, mul_smul, hTors (c m), smul_zero]

/-- **Periodic Mod-$(\ell - 1)$ Decomposition for Arbitrary-Degree Torsion Adams Modules**:
Every $\ell$-torsion `PadicPolynomialAdamsModule ℓ N M` (even for $\ell \le N$) splits canonically
into $\ell - 1$ periodic eigenspaces of $\psi^{k_0}$. -/
noncomputable def padicTorsionModDecomposition {N : ℕ}
    (A : PadicPolynomialAdamsModule ℓ N M) (hk₀ : IsPrimitiveRootMultiplier ℓ k₀)
    (hTors : ∀ y : M, (ℓ : ℤ_[ℓ]) • y = 0) :
    M ≃ₗ[ℤ_[ℓ]] ∀ j : Finset.range (ℓ - 1),
      PadicSingleEigenspace (A.psi k₀) ((k₀ : ℤ_[ℓ]) ^ j.val) :=
  padicWindowDecomposition A.psi hk₀ (pairwise_not_modEq_range ℓ)
    (windowAnnihilatorOp_range_eq_zero_of_torsion A hk₀ hTors)

@[simp] lemma padicTorsionModDecomposition_apply_coe {N : ℕ}
    (A : PadicPolynomialAdamsModule ℓ N M) (hk₀ : IsPrimitiveRootMultiplier ℓ k₀)
    (hTors : ∀ y : M, (ℓ : ℤ_[ℓ]) • y = 0) (x : M) (j : Finset.range (ℓ - 1)) :
    ((padicTorsionModDecomposition A hk₀ hTors x j) : M) =
      padicWindowProjector A.psi hk₀ (pairwise_not_modEq_range ℓ) j.val x := by rfl

end AnnihilatedSplitting
end WindowProjectors
end RegimeTwoPrimitiveRoot

/-! ### 4. Concrete $\mathbb{Z}_\ell$ Witnesses and Sharpness Counterexamples -/

section ConcreteWitnessesAndSharpness
open Polynomial

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Diagonal weight-$(0, 1, 2)$ Adams operation $\psi^k(x_0, x_1, x_2) = (x_0, k x_1, k^2 x_2)$ on
`ℤ_[5] × ℤ_[5] × ℤ_[5]`. -/
noncomputable def padicFiveCubePsi (k : ℕ) :
    (ℤ_[5] × ℤ_[5] × ℤ_[5]) →ₗ[ℤ_[5]] (ℤ_[5] × ℤ_[5] × ℤ_[5]) where
  toFun v := (v.1, (k : ℤ_[5]) * v.2.1, ((k : ℤ_[5]) ^ 2) * v.2.2)
  map_add' _ _ := Prod.ext (by simp) (Prod.ext (by simp [mul_add]) (by simp [mul_add]))
  map_smul' _ _ := Prod.ext (by simp) (Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm]))

/-- Explicit weight components of $v = (x_0, x_1, x_2) \in \mathbb{Z}_5^3$ at weights $0, 1, 2$. -/
noncomputable def padicFiveCubeCoeff (v : ℤ_[5] × ℤ_[5] × ℤ_[5]) :
    Fin 3 → (ℤ_[5] × ℤ_[5] × ℤ_[5])
  | ⟨0, _⟩ => (v.1, 0, 0)
  | ⟨1, _⟩ => (0, v.2.1, 0)
  | ⟨2, _⟩ => (0, 0, v.2.2)

lemma padicFiveCube_expansion (v : ℤ_[5] × ℤ_[5] × ℤ_[5]) (k : ℕ) :
    padicFiveCubePsi k v = ∑ j : Fin 3, (((k : ℤ_[5]) ^ j.val) • padicFiveCubeCoeff v j) := by
  rw [Fin.sum_univ_three]
  exact Prod.ext (by simp [padicFiveCubePsi, padicFiveCubeCoeff])
    (Prod.ext (by simp [padicFiveCubePsi, padicFiveCubeCoeff])
      (by simp [padicFiveCubePsi, padicFiveCubeCoeff]))

/-- Concrete $0$-axiom `PadicPolynomialAdamsModule` witness on `ℤ_[5] × ℤ_[5] × ℤ_[5]`
($N = 2 < 5$). -/
noncomputable def padicFiveCubeAdams :
    PadicPolynomialAdamsModule 5 2 (ℤ_[5] × ℤ_[5] × ℤ_[5]) where
  psi := padicFiveCubePsi
  psi_one := LinearMap.ext fun _ ↦ Prod.ext (by simp [padicFiveCubePsi])
    (Prod.ext (by simp [padicFiveCubePsi]) (by simp [padicFiveCubePsi]))
  psi_mul := fun _ _ ↦ LinearMap.ext fun _ ↦ Prod.ext (by simp [padicFiveCubePsi])
    (Prod.ext (by simp [padicFiveCubePsi, mul_assoc]) (by
      simp [padicFiveCubePsi]
      ring))
  poly_sum v := ⟨padicFiveCubeCoeff v, fun {_} _ ↦ padicFiveCube_expansion v _⟩

/-- Weight-$0$ projector on `ℤ_[5] × ℤ_[5] × ℤ_[5]` recovers $(x_0, 0, 0)$. -/
theorem padicFiveCube_projector_zero (v : ℤ_[5] × ℤ_[5] × ℤ_[5]) :
    padicWeightProjector padicFiveCubeAdams (by decide : 2 < 5) 0 v = (v.1, 0, 0) :=
  padicWeightProjector_eq_coeff_of_expansion padicFiveCubeAdams _ 0 v _
    (fun {_} _ ↦ padicFiveCube_expansion v _)

/-- Weight-$1$ projector on `ℤ_[5] × ℤ_[5] × ℤ_[5]` recovers $(0, x_1, 0)$. -/
theorem padicFiveCube_projector_one (v : ℤ_[5] × ℤ_[5] × ℤ_[5]) :
    padicWeightProjector padicFiveCubeAdams (by decide : 2 < 5) 1 v = (0, v.2.1, 0) :=
  padicWeightProjector_eq_coeff_of_expansion padicFiveCubeAdams _ 1 v _
    (fun {_} _ ↦ padicFiveCube_expansion v _)

/-- Weight-$2$ projector on `ℤ_[5] × ℤ_[5] × ℤ_[5]` recovers $(0, 0, x_2)$. -/
theorem padicFiveCube_projector_two (v : ℤ_[5] × ℤ_[5] × ℤ_[5]) :
    padicWeightProjector padicFiveCubeAdams (by decide : 2 < 5) 2 v = (0, 0, v.2.2) :=
  padicWeightProjector_eq_coeff_of_expansion padicFiveCubeAdams _ 2 v _
    (fun {_} _ ↦ padicFiveCube_expansion v _)

/-- Concrete verification that $k_0 = 2$ is a primitive-root multiplier at $\ell = 5$. -/
theorem isPrimitiveRootMultiplier_five_two : IsPrimitiveRootMultiplier 5 2 :=
  ⟨le_refl 2, Units.mk0 (2 : ZMod 5) (by decide), rfl,
    (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨by decide, by decide⟩⟩

/-- Concrete $5$-adic weight set $W = \{0, 1, 2, 7\}$ with maximum weight $N = 7 > 5$. -/
def highWeightWindowFive : Finset ℕ := {0, 1, 2, 7}

/-- In `ℤ_[5]`, $7!$ is not a unit, obstructing Regime I at degree $N = 7$. -/
theorem not_isUnit_seven_factorial_padicFive : ¬ IsUnit ((Nat.factorial 7 : ℤ_[5])) :=
  not_isUnit_factorial_padicInt_of_le (ℓ := 5) (by decide : 5 ≤ 7)

/-- The high-weight set $\{0, 1, 2, 7\}$ is pairwise incongruent modulo $5 - 1 = 4$. -/
theorem pairwise_not_modEq_highWeightWindowFive :
    IsModIncongruentWindow 5 highWeightWindowFive := by
  intro i hi j hj hij hmod
  simp only [highWeightWindowFive, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hi hj
  rw [Nat.ModEq] at hmod
  omega

/-- Weight lookup for the concrete rank-$4$ `ℤ_[5]`-module with weights $(0, 1, 2, 7)$. -/
def highWeightExpFive : Fin 4 → ℕ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 7

/-- Diagonal Adams action on `Fin 4 → ℤ_[5]` with weights $(0, 1, 2, 7)$. -/
noncomputable def padicFiveHighWeightPsi (k : ℕ) : (Fin 4 → ℤ_[5]) →ₗ[ℤ_[5]] (Fin 4 → ℤ_[5]) where
  toFun f r := ((k : ℤ_[5]) ^ highWeightExpFive r) * f r
  map_add' _ _ := funext fun _ ↦ by simp [mul_add]
  map_smul' _ _ := funext fun _ ↦ by simp [mul_left_comm]

theorem windowAnnihilatorOp_highWeightFive_eq_zero :
    windowAnnihilatorOp padicFiveHighWeightPsi 2 highWeightWindowFive = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have hf_sum : f = ∑ r : Fin 4, Pi.single r (f r) :=
    funext fun s ↦ by simp [Finset.sum_apply, Pi.single_apply]
  rw [hf_sum, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have heig : padicFiveHighWeightPsi 2 (Pi.single r (f r)) =
      ((2 : ℤ_[5]) ^ highWeightExpFive r) • Pi.single r (f r) := funext fun s ↦ by
    by_cases hrs : s = r
    · subst hrs
      simp [padicFiveHighWeightPsi]
    · simp [padicFiveHighWeightPsi, Pi.single_eq_of_ne hrs]
  rw [windowAnnihilatorOp, aeval_linearMap_apply_of_eigen (padicFiveHighWeightPsi 2) _ heig]
  have hr_mem : highWeightExpFive r ∈ highWeightWindowFive :=
    (by decide : ∀ q : Fin 4, highWeightExpFive q ∈ highWeightWindowFive) r
  have heval0 : (windowAnnihilatorPoly 5 2 highWeightWindowFive).eval
      ((2 : ℤ_[5]) ^ highWeightExpFive r) = 0 := by
    rw [windowAnnihilatorPoly, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hr_mem (by simp)
  rw [heval0, zero_smul]

/-- Concrete $0$-axiom `ℤ_[5]`-linear splitting of `Fin 4 → ℤ_[5]` at $\{0, 1, 2, 7\}$. -/
noncomputable def padicFiveHighWindowDecomposition :
    (Fin 4 → ℤ_[5]) ≃ₗ[ℤ_[5]] ∀ j : highWeightWindowFive,
      PadicSingleEigenspace (padicFiveHighWeightPsi 2) ((2 : ℤ_[5]) ^ j.val) :=
  padicWindowDecomposition padicFiveHighWeightPsi isPrimitiveRootMultiplier_five_two
    pairwise_not_modEq_highWeightWindowFive windowAnnihilatorOp_highWeightFive_eq_zero

/-- Concrete partition-of-unity verification on `{0, 1, 2, 7}` and `Finset.range (5 - 1)`. -/
theorem padicFiveWindow_partition_of_unity (f : Fin 4 → ℤ_[5]) :
    padicFiveHighWindowDecomposition.symm (padicFiveHighWindowDecomposition f) = f ∧
      (∑ i ∈ Finset.range (5 - 1), padicWindowProjector padicFiveHighWeightPsi
        isPrimitiveRootMultiplier_five_two (pairwise_not_modEq_range 5) i) = LinearMap.id :=
  ⟨padicFiveHighWindowDecomposition.symm_apply_apply f, sum_padicWindowProjector_of_nonempty
    padicFiveHighWeightPsi isPrimitiveRootMultiplier_five_two (pairwise_not_modEq_range 5)
    (by decide)⟩

/-- **Sharpness Counterexample 1A — Fermat Collapse Modulo $\ell - 1$**: For every prime $\ell$ and
every integer $k_0$ with $\ell \nmid k_0$, $(k_0^{\ell - 1} : \mathbb{Z}_\ell) - 1$ is **never** a
unit in `ℤ_[ℓ]`. -/
theorem not_isUnit_pow_card_sub_one_sub_one {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
    (k₀ : ℤ) (hk₀ : ¬ ((ℓ : ℤ) ∣ k₀)) : ¬ IsUnit (((k₀ : ℤ_[ℓ]) ^ (ℓ - 1)) - 1) := by
  rw [isUnit_iff_toZMod_ne_zero, not_not, map_sub, map_pow, map_intCast, map_one]
  have hne : (k₀ : ZMod ℓ) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

/-- General mod-$(\ell - 1)$ Fermat non-unit obstruction whenever $i \equiv j \pmod{\ell - 1}$. -/
theorem not_isUnit_pow_sub_pow_of_modEq {ℓ k₀ : ℕ} [Fact (Nat.Prime ℓ)]
    (hk₀ : ¬ (ℓ ∣ k₀)) {i j : ℕ} (hmod : Nat.ModEq (ℓ - 1) i j) :
    ¬ IsUnit (((k₀ : ℤ_[ℓ]) ^ j) - ((k₀ : ℤ_[ℓ]) ^ i)) := by
  rw [isUnit_iff_toZMod_ne_zero, not_not, map_sub, map_pow, map_pow, map_natCast]
  have hne : (k₀ : ZMod ℓ) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have hpow_eq : ∀ {a b : ℕ}, a ≤ b → Nat.ModEq (ℓ - 1) a b →
      (k₀ : ZMod ℓ) ^ b = (k₀ : ZMod ℓ) ^ a := fun {a b} hab hab_mod ↦ by
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hab).mp hab_mod
    rw [show b = a + (ℓ - 1) * q by omega, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hne,
      one_pow, mul_one]
  rcases le_total i j with hij | hji
  · rw [hpow_eq hij hmod, sub_self]
  · rw [hpow_eq hji hmod.symm, sub_self]

/-- Canonical $\ell$-torsion residue `ℤ_[ℓ]`-module $\mathbb{Z}_\ell / \mathfrak{m}_\ell$. -/
abbrev PadicResidueModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] : Type :=
  ℤ_[ℓ] ⧸ IsLocalRing.maximalIdeal ℤ_[ℓ]

/-- Pure weight-$1$ Adams action $\psi^k(x) = k \cdot x$ on `PadicResidueModule ℓ`. -/
noncomputable def padicResidueAdamsOne (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (k : ℕ) :
    PadicResidueModule ℓ →ₗ[ℤ_[ℓ]] PadicResidueModule ℓ := (k : ℤ_[ℓ]) • LinearMap.id

/-- Pure weight-$\ell$ Adams action $\psi^k(x) = k^\ell \cdot x$ on `PadicResidueModule ℓ`. -/
noncomputable def padicResidueAdamsPrime (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (k : ℕ) :
    PadicResidueModule ℓ →ₗ[ℤ_[ℓ]] PadicResidueModule ℓ := ((k : ℤ_[ℓ]) ^ ℓ) • LinearMap.id

/-- **Sharpness Counterexample 1B — Complete Indistinguishability of Weights $1$ and $\ell$**:
On `PadicResidueModule ℓ`, weight $1$ and weight $\ell$ have **identical** action for *every*
$k \in \mathbb{N}$ (both $\ell \nmid k$ and $\ell \mid k$). -/
theorem padicResidue_weight_one_eq_weight_prime (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (k : ℕ) :
    padicResidueAdamsOne ℓ k = padicResidueAdamsPrime ℓ k := by
  have hmem : ((k : ℤ_[ℓ]) - ((k : ℤ_[ℓ]) ^ ℓ)) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_natCast, ZMod.pow_card,
      sub_self]
  have hquot : Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[ℓ]) ((k : ℤ_[ℓ]) - (k : ℤ_[ℓ]) ^ ℓ) =
      0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hscalar : algebraMap ℤ_[ℓ] (PadicResidueModule ℓ) (k : ℤ_[ℓ]) =
      algebraMap ℤ_[ℓ] (PadicResidueModule ℓ) ((k : ℤ_[ℓ]) ^ ℓ) :=
    sub_eq_zero.mp (by simpa only [Ideal.Quotient.algebraMap_eq, map_sub] using hquot)
  refine LinearMap.ext fun x ↦ ?_
  rw [padicResidueAdamsOne, padicResidueAdamsPrime, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.id_apply, Algebra.smul_def, Algebra.smul_def, hscalar]

/-- Simultaneous weight-$1$ and weight-$\ell$ eigenspaces on `PadicResidueModule ℓ` fail to be
disjoint (`≠ ⊥`). -/
theorem padicResidue_weightSpaces_not_disjoint (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    PadicWeightSpace (padicResidueAdamsOne ℓ) 1 ⊓
      PadicWeightSpace (padicResidueAdamsOne ℓ) ℓ ≠ ⊥ := by
  intro hbot
  have he1 : (1 : PadicResidueModule ℓ) ∈ PadicWeightSpace (padicResidueAdamsOne ℓ) 1 :=
    fun _ _ ↦ by simp [padicResidueAdamsOne]
  have heℓ : (1 : PadicResidueModule ℓ) ∈ PadicWeightSpace (padicResidueAdamsOne ℓ) ℓ :=
    fun k _ ↦ by
      rw [padicResidue_weight_one_eq_weight_prime ℓ k]
      simp [padicResidueAdamsPrime]
  have hmem_bot : (1 : PadicResidueModule ℓ) ∈ (⊥ : Submodule ℤ_[ℓ] (PadicResidueModule ℓ)) :=
    hbot ▸ ⟨he1, heℓ⟩
  rw [Submodule.mem_bot] at hmem_bot
  exact one_ne_zero hmem_bot

/-- Boundary degree-$N = \ell$ `PadicPolynomialAdamsModule` on `PadicResidueModule ℓ`. -/
noncomputable def padicResidueBoundaryModule (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    PadicPolynomialAdamsModule ℓ ℓ (PadicResidueModule ℓ) where
  psi := padicResidueAdamsOne ℓ
  psi_one := LinearMap.ext fun _ ↦ by simp [padicResidueAdamsOne]
  psi_mul := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [padicResidueAdamsOne, mul_smul]
  poly_sum x := by
    let idx1 : Fin (ℓ + 1) := ⟨1, Nat.lt_succ_of_lt (Fact.out : Nat.Prime ℓ).one_lt⟩
    refine ⟨fun j ↦ if j = idx1 then x else 0, fun _ ↦ ?_⟩
    rw [Finset.sum_eq_single idx1]
    · simp [idx1, padicResidueAdamsOne]
    · exact fun _ _ hj ↦ by simp [hj]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ idx1))

/-- **Failure of Weight-Coefficient Uniqueness at $N = \ell$**: At $N = \ell$, $(1 :
\mathrm{PadicResidueModule}\,\ell)$ admits two distinct degree-$\le \ell$ weight expansions, proving
$N < \ell$ in `poly_coeff_unique_of_lt` and `padicWeightDecomposition` is strictly sharp. -/
theorem padicResidue_nonunique_degree_prime_expansion (ℓ : ℕ) [Fact (Nat.Prime ℓ)] :
    ∃ (x : PadicResidueModule ℓ) (c₁ c₂ : Fin (ℓ + 1) → PadicResidueModule ℓ), c₁ ≠ c₂ ∧
      (∀ {k : ℕ}, 1 ≤ k → (padicResidueBoundaryModule ℓ).psi k x =
        ∑ j : Fin (ℓ + 1), (((k : ℤ_[ℓ]) ^ j.val) • c₁ j)) ∧
      (∀ {k : ℕ}, 1 ≤ k → (padicResidueBoundaryModule ℓ).psi k x =
        ∑ j : Fin (ℓ + 1), (((k : ℤ_[ℓ]) ^ j.val) • c₂ j)) := by
  let idx1 : Fin (ℓ + 1) := ⟨1, Nat.lt_succ_of_lt (Fact.out : Nat.Prime ℓ).one_lt⟩
  let idxℓ : Fin (ℓ + 1) := ⟨ℓ, Nat.lt_succ_self ℓ⟩
  let c₁ : Fin (ℓ + 1) → PadicResidueModule ℓ := fun j ↦ if j = idx1 then 1 else 0
  let c₂ : Fin (ℓ + 1) → PadicResidueModule ℓ := fun j ↦ if j = idxℓ then 1 else 0
  refine ⟨1, c₁, c₂, fun hEq ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have hval := congr_fun hEq idx1
    have hne : idx1 ≠ idxℓ := fun h ↦
      (ne_of_lt (Fact.out : Nat.Prime ℓ).one_lt) (congr_arg Fin.val h)
    simp only [c₁, c₂, hne, ↓reduceIte] at hval
    exact one_ne_zero hval
  · rw [Finset.sum_eq_single idx1]
    · simp [padicResidueBoundaryModule, padicResidueAdamsOne, c₁, idx1]
    · exact fun _ _ hj ↦ by simp [c₁, hj]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ idx1))
  · rw [Finset.sum_eq_single idxℓ]
    · change padicResidueAdamsOne ℓ _ 1 =
        ((_ : ℤ_[ℓ]) ^ idxℓ.val) • (if idxℓ = idxℓ then (1 : PadicResidueModule ℓ) else 0)
      rw [padicResidue_weight_one_eq_weight_prime ℓ _]
      simp [padicResidueAdamsPrime, idxℓ]
    · exact fun _ _ hj ↦ by simp [c₂, hj]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ idxℓ))

/-- **Sharpness Counterexample 2 — Dyadic Factorial Non-Invertibility at $\ell = 2$**:
`(2! : ℤ_[2]) = 2` is not a unit in `ℤ_[2]`. -/
theorem not_isUnit_two_factorial_padicInt : ¬ IsUnit ((Nat.factorial 2 : ℤ_[2])) :=
  not_isUnit_factorial_padicInt_of_le (ℓ := 2) (le_refl 2)

end ConcreteWitnessesAndSharpness

end PaperLib.KTheory.AdamsProjector.PadicWeightSplitting
