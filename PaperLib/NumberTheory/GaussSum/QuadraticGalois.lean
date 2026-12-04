/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Galois Action on Cyclotomic Quadratic Gauss Sums

This module develops cyclotomic quadratic Gauss sums over $\mathbb{Q}(\zeta_p)$ for primes $p$,
establishes the quadratic evaluation $g_p^2 = p^*$ for odd primes, computes the Galois action of
$\mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q}) \cong (\mathbb{Z}/p\mathbb{Z})^\times$ on $\zeta_p$,
the canonical additive character $\psi_p$, and the quadratic Gauss sum $g_p$, proves the cyclotomic
Galois trace identity for $g_p^r \psi_p(z)$, and constructs the canonical complex embedding
$\mathbb{Q}(\zeta_p) \hookrightarrow \mathbb{C}$ identifying $\psi_p$ with `ZMod.stdAddChar`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `GaussSum.signedPrime`: the signed prime $p^* = (-1)^{(p - 1)/2} p \in \mathbb{Z}$.
- `GaussSum.upsilon`: the punctured additive character sum weight $\Upsilon_p(z) \in \{-1, p - 1\}$.
- `GaussSum.cycloZeta`, `GaussSum.cycloAddChar`: the distinguished primitive $p$-th root of
  unity $\zeta_p \in \mathbb{Q}(\zeta_p)$ and its associated primitive additive character
  $\psi_p : \mathbb{Z}/p\mathbb{Z} \to \mathbb{Q}(\zeta_p)$.
- `GaussSum.quadGauss`: the cyclotomic quadratic Gauss sum $g_p \in \mathbb{Q}(\zeta_p)$.
- `GaussSum.galoisAut`: the Galois automorphism $\sigma_y$ for
  $y \in (\mathbb{Z}/p\mathbb{Z})^\times$.
- `GaussSum.toComplexHom`: the canonical $\mathbb{Q}$-algebra embedding
  $\mathbb{Q}(\zeta_p) \hookrightarrow \mathbb{C}$ sending $\zeta_p \mapsto \exp(2\pi i / p)$.

## Main results

- `GaussSum.signedPrime_def`, `GaussSum.signedPrime_ne_zero`, `GaussSum.upsilon_zero`,
  `GaussSum.upsilon_of_ne_zero`, `GaussSum.upsilon_le`, `GaussSum.upsilon_lt`,
  `GaussSum.neg_one_le_upsilon`: basic arithmetic and bounds for $p^*$ and $\Upsilon_p(z)$.
- `GaussSum.isCyclotomicExtension_rat`, `GaussSum.cycloZeta_spec`, `GaussSum.cycloZeta_pow`,
  `GaussSum.cycloAddChar_apply`, `GaussSum.isPrimitive_cycloAddChar`, `GaussSum.quadGauss_sq`:
  cyclotomic structure, primitivity of $\psi_p$, and the square evaluation $g_p^2 = p^*$ for odd
  primes $p$.
- `GaussSum.galoisAut_cycloZeta`, `GaussSum.galoisAut_cycloAddChar`, `GaussSum.galoisAut_quadGauss`:
  action of $\sigma_y$ on $\zeta_p$, $\psi_p$, and $g_p$ ($\sigma_y(g_p) = (y/p)\,g_p$).
- `GaussSum.sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar`,
  `GaussSum.sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar_eq_ratCast`,
  `GaussSum.sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar`,
  `GaussSum.sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar_eq_ratCast`,
  `GaussSum.sum_galoisAut_quadGauss_pow_mul_cycloAddChar`,
  `GaussSum.sum_galoisAut_quadGauss_pow_mul_cycloAddChar_eq_intCast`: Galois trace identities for
  $g_p^r \psi_p(z)$ across odd, even, and general exponents $r \in \mathbb{N}$.
- `GaussSum.toComplexHom_cycloZeta`, `GaussSum.toComplexHom_cycloAddChar`,
  `GaussSum.toComplexHom_injective`, `GaussSum.toComplexHom_quadGauss`: properties of the canonical
  complex embedding $\mathbb{Q}(\zeta_p) \hookrightarrow \mathbb{C}$.

## References

- K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed.,
  Graduate Texts in Mathematics 84, Springer, New York, 1990, `doi:10.1007/978-1-4757-2103-4`.
- B. C. Berndt, R. J. Evans, and K. S. Williams, *Gauss and Jacobi Sums*, Canadian Mathematical
  Society Series of Monographs and Advanced Texts, John Wiley & Sons, New York, 1998.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322,
  Springer, Berlin, 1999, `doi:10.1007/978-3-662-03983-0`.
-/

public section

namespace GaussSum

open Finset

/-! ### Signed prime and punctured character sum weight -/

section BasicArithmetic

/-- The signed prime $p^* := (-1)^{(p - 1) / 2} p \in \mathbb{Z}$ attached to a natural number
`p`. -/
@[expose] def signedPrime (p : ℕ) : ℤ :=
  (-1) ^ ((p - 1) / 2) * (p : ℤ)

/-- Unfolding identity for `GaussSum.signedPrime`. -/
@[simp]
theorem signedPrime_def (p : ℕ) :
    signedPrime p = (-1) ^ ((p - 1) / 2) * (p : ℤ) :=
  rfl

/-- For any nonzero natural number `p` (in particular any odd prime), `signedPrime p ≠ 0`. -/
theorem signedPrime_ne_zero (p : ℕ) [NeZero p] : signedPrime p ≠ 0 := by
  rw [signedPrime_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (NeZero.ne p))

/-- The punctured additive character sum weight $\Upsilon_p(z)$, taking the value $p - 1$ at
$z = 0$ and $-1$ at $z \ne 0$. -/
@[expose] def upsilon (p : ℕ) (z : ZMod p) : ℤ :=
  if z = 0 then (p : ℤ) - 1 else -1

/-- Unfolding identity for `GaussSum.upsilon`. -/
theorem upsilon_def (p : ℕ) (z : ZMod p) :
    upsilon p z = if z = 0 then (p : ℤ) - 1 else -1 :=
  rfl

/-- At $z = 0$, `upsilon p 0 = (p : ℤ) - 1`. -/
@[simp]
theorem upsilon_zero (p : ℕ) : upsilon p 0 = (p : ℤ) - 1 := by
  simp [upsilon_def]

/-- For $z \ne 0$, `upsilon p z = -1`. -/
@[simp]
theorem upsilon_of_ne_zero (p : ℕ) {z : ZMod p} (hz : z ≠ 0) : upsilon p z = -1 := by
  simp [upsilon_def, hz]

/-- Upper bound `upsilon p z ≤ (p : ℤ) - 1` for every `p : ℕ` and `z : ZMod p`. -/
theorem upsilon_le (p : ℕ) (z : ZMod p) : upsilon p z ≤ (p : ℤ) - 1 := by
  by_cases hz : z = 0
  · rw [hz, upsilon_zero]
  · rw [upsilon_of_ne_zero p hz]
    omega

/-- Strict upper bound `upsilon p z < (p : ℤ)` for every `p : ℕ` and `z : ZMod p`. -/
@[simp]
theorem upsilon_lt (p : ℕ) (z : ZMod p) : upsilon p z < (p : ℤ) :=
  Order.le_sub_one_iff.mp (upsilon_le p z)

/-- Lower bound `-1 ≤ upsilon p z` for every `p : ℕ` and `z : ZMod p`. -/
@[simp]
theorem neg_one_le_upsilon (p : ℕ) (z : ZMod p) : -1 ≤ upsilon p z := by
  by_cases hz : z = 0
  · rw [hz, upsilon_zero]
    omega
  · rw [upsilon_of_ne_zero p hz]

end BasicArithmetic

/-! ### Cyclotomic root of unity, additive character, and quadratic Gauss sum -/

section CyclotomicGaussSum

/-- Canonical `IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)` instance witness for any
nonzero `p : ℕ`. -/
theorem isCyclotomicExtension_rat (p : ℕ) [NeZero p] :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  @CyclotomicField.isCyclotomicExtension p inferInstance ℚ inferInstance
    ⟨Nat.cast_ne_zero.mpr (NeZero.ne p)⟩

/-- The distinguished primitive $p$-th root of unity $\zeta_p \in \mathbb{Q}(\zeta_p)$. -/
@[expose] noncomputable def cycloZeta (p : ℕ) [NeZero p] : CyclotomicField p ℚ :=
  have := isCyclotomicExtension_rat p
  IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)

/-- Unfolding identity for `GaussSum.cycloZeta`. -/
theorem cycloZeta_def (p : ℕ) [NeZero p] :
    cycloZeta p =
      have := isCyclotomicExtension_rat p
      IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ) :=
  rfl

/-- `cycloZeta p` is a primitive $p$-th root of unity in `CyclotomicField p ℚ`. -/
theorem cycloZeta_spec (p : ℕ) [NeZero p] : IsPrimitiveRoot (cycloZeta p) p :=
  have := isCyclotomicExtension_rat p
  IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)

/-- Raising `cycloZeta p` to the $p$-th power yields `1`. -/
@[simp, grind =]
theorem cycloZeta_pow (p : ℕ) [NeZero p] : cycloZeta p ^ p = 1 :=
  have := isCyclotomicExtension_rat p
  IsCyclotomicExtension.zeta_pow p ℚ (CyclotomicField p ℚ)

/-- The canonical additive character $\psi_p : \mathbb{Z}/p\mathbb{Z} \to \mathbb{Q}(\zeta_p)$
sending $a \mapsto \zeta_p^a$. -/
@[expose] noncomputable def cycloAddChar (p : ℕ) [NeZero p] :
    AddChar (ZMod p) (CyclotomicField p ℚ) :=
  AddChar.zmodChar p (cycloZeta_pow p)

/-- Unfolding identity for `GaussSum.cycloAddChar`. -/
theorem cycloAddChar_def (p : ℕ) [NeZero p] :
    cycloAddChar p = AddChar.zmodChar p (cycloZeta_pow p) :=
  rfl

/-- Evaluation of `cycloAddChar p` at `a : ZMod p`: `cycloAddChar p a = cycloZeta p ^ a.val`. -/
@[simp, grind =]
theorem cycloAddChar_apply (p : ℕ) [NeZero p] (a : ZMod p) :
    cycloAddChar p a = cycloZeta p ^ a.val :=
  rfl

/-- For any prime `p` (indeed any `NeZero p`), `cycloAddChar p` is a primitive additive
character. -/
theorem isPrimitive_cycloAddChar (p : ℕ) [Fact p.Prime] :
    (cycloAddChar p).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root p (cycloZeta_spec p)

/-- The cyclotomic quadratic Gauss sum
$g_p = \sum_{x \in \mathbb{Z}/p\mathbb{Z}} \left(\frac{x}{p}\right) \zeta_p^x$
in $\mathbb{Q}(\zeta_p)$. -/
@[expose] noncomputable def quadGauss (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ :=
  gaussSum
    (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom (CyclotomicField p ℚ)))
    (cycloAddChar p)

/-- Unfolding identity for `GaussSum.quadGauss`. -/
theorem quadGauss_def (p : ℕ) [Fact p.Prime] :
    quadGauss p =
      gaussSum
        (MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom (CyclotomicField p ℚ)))
        (cycloAddChar p) :=
  rfl

private lemma quadraticChar_neg_one_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadraticChar (ZMod p) (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp
    · exact hodd
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [quadraticChar_neg_one hchar, ZMod.card p, ZMod.χ₄_eq_neg_one_pow hp_odd]
  congr 1
  omega

/-- For every odd prime `p`, the square of the cyclotomic quadratic Gauss sum `quadGauss p` equals
`(signedPrime p : CyclotomicField p ℚ)`. -/
theorem quadGauss_sq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    quadGauss p ^ 2 = (signedPrime p : CyclotomicField p ℚ) := by
  let χ : MulChar (ZMod p) (CyclotomicField p ℚ) :=
    MulChar.ringHomComp (quadraticChar (ZMod p)) (Int.castRingHom (CyclotomicField p ℚ))
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hχ₁ : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective)).mpr (quadraticChar_ne_one hchar)
  have hχ₂ : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  have hsq := gaussSum_sq hχ₁ hχ₂ (isPrimitive_cycloAddChar p)
  rw [quadGauss_def]
  change gaussSum χ (cycloAddChar p) ^ 2 = _
  rw [hsq, ZMod.card p]
  simp only [χ, MulChar.ringHomComp_apply, Int.coe_castRingHom]
  rw [quadraticChar_neg_one_zmod p hp, signedPrime_def, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]

private lemma quadGauss_pow_two_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) :
    quadGauss p ^ (2 * k) =
      (((-1 : ℤ) ^ (k * ((p - 1) / 2)) * (p : ℤ) ^ k : ℤ) : CyclotomicField p ℚ) := by
  rw [pow_mul, quadGauss_sq p hp, ← Int.cast_pow, signedPrime_def, mul_pow, ← pow_mul,
    mul_comm ((p - 1) / 2) k]

end CyclotomicGaussSum

/-! ### Galois action on roots of unity, additive characters, and quadratic Gauss sums -/

section GaloisAction

/-- The canonical Galois automorphism $\sigma_y \in \mathrm{Gal}(\mathbb{Q}(\zeta_p)/\mathbb{Q})$
corresponding to $y \in (\mathbb{Z}/p\mathbb{Z})^\times$, sending $\zeta_p \mapsto \zeta_p^y$. -/
@[expose] noncomputable def galoisAut (p : ℕ) [Fact p.Prime] (y : (ZMod p)ˣ) :
    CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
  have := isCyclotomicExtension_rat p
  (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm y

/-- Unfolding identity for `GaussSum.galoisAut`. -/
theorem galoisAut_def (p : ℕ) [Fact p.Prime] (y : (ZMod p)ˣ) :
    galoisAut p y =
      have := isCyclotomicExtension_rat p
      (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ)
        (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm y :=
  rfl

/-- Action of `galoisAut p y` on the primitive root `cycloZeta p`:
`galoisAut p y (cycloZeta p) = cycloZeta p ^ (y : ZMod p).val`. -/
@[simp, grind =]
theorem galoisAut_cycloZeta (p : ℕ) [Fact p.Prime] (y : (ZMod p)ˣ) :
    galoisAut p y (cycloZeta p) = cycloZeta p ^ (y : ZMod p).val :=
  have := isCyclotomicExtension_rat p
  IsCyclotomicExtension.autEquivPow_symm_apply_zeta (CyclotomicField p ℚ)
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) y

/-- Action of `galoisAut p y` on the additive character `cycloAddChar p`:
`galoisAut p y (cycloAddChar p z) = cycloAddChar p ((y : ZMod p) * z)`. -/
@[grind =]
theorem galoisAut_cycloAddChar (p : ℕ) [Fact p.Prime] (y : (ZMod p)ˣ) (z : ZMod p) :
    galoisAut p y (cycloAddChar p z) = cycloAddChar p ((y : ZMod p) * z) := by
  rw [cycloAddChar_apply, cycloAddChar_apply, map_pow, galoisAut_cycloZeta, ← pow_mul,
    ZMod.val_mul, ← pow_eq_pow_mod _ (cycloZeta_pow p)]

/-- Action of `galoisAut p y` on the quadratic Gauss sum `quadGauss p`:
$\sigma_y(g_p) = \left(\frac{y}{p}\right) g_p$. -/
theorem galoisAut_quadGauss (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (y : (ZMod p)ˣ) :
    galoisAut p y (quadGauss p) =
      (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) * quadGauss p := by
  rw [quadGauss_def, gaussSum, map_sum, mul_sum]
  refine Fintype.sum_bijective (fun x : ZMod p ↦ (y : ZMod p) * x) y.mulLeft_bijective _ _
    fun x ↦ ?_
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, map_mul, map_intCast,
    galoisAut_cycloAddChar, ← mul_assoc]
  congr 1
  rw [← sq, ← Int.cast_pow, quadraticChar_sq_one (Units.ne_zero y), Int.cast_one, one_mul]

end GaloisAction

/-! ### Galois trace identity for powers of cyclotomic quadratic Gauss sums -/

section GaloisTrace

private lemma sum_units_eq_sum_erase_zero {M : Type*} [AddCommMonoid M]
    (p : ℕ) [Fact p.Prime] (f : ZMod p → M) :
    ∑ y : (ZMod p)ˣ, f (y : ZMod p) = ∑ x ∈ univ.erase (0 : ZMod p), f x := by
  classical
  exact Finset.sum_bij (fun y _ ↦ (y : ZMod p))
    (fun y _ ↦ mem_erase.mpr ⟨Units.ne_zero y, mem_univ _⟩)
    (fun _ _ _ _ h ↦ Units.ext h)
    (fun x hx ↦ ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_units_cycloAddChar_mul (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, cycloAddChar p ((y : ZMod p) * z) =
      (upsilon p z : CyclotomicField p ℚ) := by
  classical
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, AddChar.map_zero_eq_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, upsilon_zero, Int.cast_sub,
      Int.cast_natCast, Int.cast_one]
    rw [Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · let uz : (ZMod p)ˣ := Units.mk0 z hz
    have hshift : ∑ y : (ZMod p)ˣ, cycloAddChar p ((y : ZMod p) * z) =
        ∑ y : (ZMod p)ˣ, cycloAddChar p (y : ZMod p) :=
      Fintype.sum_bijective (fun y : (ZMod p)ˣ ↦ y * uz) (Group.mulRight_bijective uz) _ _
        fun y ↦ by simp [uz]
    have hne1 : cycloAddChar p ≠ 1 := by
      have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
      simpa [AddChar.mulShift_one] using isPrimitive_cycloAddChar p h10
    have hfull : ∑ x : ZMod p, cycloAddChar p x = 0 :=
      AddChar.sum_eq_zero_of_ne_one hne1
    have hsplit : cycloAddChar p 0 + ∑ x ∈ univ.erase (0 : ZMod p), cycloAddChar p x =
        ∑ x : ZMod p, cycloAddChar p x :=
      Finset.add_sum_erase univ (fun x ↦ cycloAddChar p x) (mem_univ (0 : ZMod p))
    rw [AddChar.map_zero_eq_one, hfull] at hsplit
    rw [hshift, sum_units_eq_sum_erase_zero p (fun x ↦ cycloAddChar p x),
      upsilon_of_ne_zero p hz, Int.cast_neg, Int.cast_one]
    linear_combination hsplit

private lemma sum_units_quadraticChar_mul_cycloAddChar (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (z : ZMod p) :
    ∑ y : (ZMod p)ˣ,
        (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) *
          cycloAddChar p ((y : ZMod p) * z) =
      (quadraticChar (ZMod p) z : CyclotomicField p ℚ) * quadGauss p := by
  classical
  have hfull : ∑ y : (ZMod p)ˣ,
      (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) *
        cycloAddChar p ((y : ZMod p) * z) =
      ∑ x : ZMod p,
        (quadraticChar (ZMod p) x : CyclotomicField p ℚ) * cycloAddChar p (x * z) := by
    have herase := sum_units_eq_sum_erase_zero p
      (fun x ↦ (quadraticChar (ZMod p) x : CyclotomicField p ℚ) * cycloAddChar p (x * z))
    have hsplit := Finset.add_sum_erase univ
      (fun x : ZMod p ↦ (quadraticChar (ZMod p) x : CyclotomicField p ℚ) * cycloAddChar p (x * z))
      (mem_univ (0 : ZMod p))
    rw [quadraticChar_zero, Int.cast_zero, zero_mul, zero_add] at hsplit
    exact herase.trans hsplit
  rw [hfull]
  by_cases hz : z = 0
  · subst hz
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero,
      zero_mul]
    rw [← Int.cast_sum]
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    rw [quadraticChar_sum_zero hchar, Int.cast_zero]
  · let uz : (ZMod p)ˣ := Units.mk0 z hz
    rw [quadGauss_def, gaussSum, mul_sum]
    refine Fintype.sum_bijective (fun x : ZMod p ↦ x * z) uz.mulRight_bijective _ _
      fun x ↦ ?_
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    rw [← mul_assoc]
    congr 1
    rw [map_mul (quadraticChar (ZMod p)) x z,
      mul_comm (quadraticChar (ZMod p) x) (quadraticChar (ZMod p) z),
      Int.cast_mul, ← mul_assoc, ← sq, ← Int.cast_pow, quadraticChar_sq_one hz,
      Int.cast_one, one_mul]

private lemma ratCast_signedPrime_zpow_neg (p : ℕ) (k : ℕ) :
    (signedPrime p : ℚ) ^ (-(k : ℤ)) =
      (-1 : ℚ) ^ (k * ((p - 1) / 2)) * ((p : ℚ) ^ k)⁻¹ := by
  rw [zpow_neg, zpow_natCast, signedPrime_def, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, mul_pow, mul_inv, ← pow_mul, mul_comm ((p - 1) / 2) k,
    ← inv_pow, inv_neg, inv_one]

/-- Galois trace identity for odd powers $r = 2 k + 1$ of the cyclotomic quadratic Gauss sum
(integer-cast form):
$$\sum_{y \in (\mathbb{Z}/p\mathbb{Z})^\times} \sigma_y\bigl(g_p^{2k+1} \psi_p(z)\bigr)
  = \left(\frac{-z}{p}\right) (-1)^{k \frac{p-1}{2}} p^{k+1}.$$ -/
theorem sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ (2 * k + 1) * cycloAddChar p z) =
      ((quadraticChar (ZMod p) (-z) * (-1) ^ (k * ((p - 1) / 2)) *
        (p : ℤ) ^ (k + 1) : ℤ) : CyclotomicField p ℚ) := by
  have hterm : ∀ y : (ZMod p)ˣ,
      galoisAut p y (quadGauss p ^ (2 * k + 1) * cycloAddChar p z) =
        quadGauss p ^ (2 * k + 1) *
          ((quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) *
            cycloAddChar p ((y : ZMod p) * z)) := by
    intro y
    have hy2 : (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) ^ (2 * k + 1) =
        (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) := by
      rw [pow_add, pow_mul, ← Int.cast_pow, quadraticChar_sq_one (Units.ne_zero y), Int.cast_one,
        one_pow, one_mul, pow_one]
    rw [map_mul, map_pow, galoisAut_quadGauss p hp y, galoisAut_cycloAddChar, mul_pow, hy2]
    ring
  simp_rw [hterm, ← mul_sum, sum_units_quadraticChar_mul_cycloAddChar p hp z]
  rw [pow_add, pow_one,
    show quadGauss p ^ (2 * k) * quadGauss p *
        ((quadraticChar (ZMod p) z : CyclotomicField p ℚ) * quadGauss p) =
      quadGauss p ^ (2 * k) *
        ((quadraticChar (ZMod p) z : CyclotomicField p ℚ) * quadGauss p ^ 2) by ring,
    quadGauss_pow_two_mul p hp k, quadGauss_sq p hp, ← Int.cast_mul, ← Int.cast_mul,
    signedPrime_def, ← quadraticChar_neg_one_zmod p hp]
  congr 1
  have hneg : quadraticChar (ZMod p) z * quadraticChar (ZMod p) (-1) =
      quadraticChar (ZMod p) (-z) := by
    rw [← map_mul, mul_neg_one]
  calc
    (-1 : ℤ) ^ (k * ((p - 1) / 2)) * (p : ℤ) ^ k *
        (quadraticChar (ZMod p) z * (quadraticChar (ZMod p) (-1) * (p : ℤ)))
      = (quadraticChar (ZMod p) z * quadraticChar (ZMod p) (-1)) *
          (-1 : ℤ) ^ (k * ((p - 1) / 2)) * ((p : ℤ) ^ k * (p : ℤ)) := by ring
    _ = quadraticChar (ZMod p) (-z) * (-1 : ℤ) ^ (k * ((p - 1) / 2)) *
          (p : ℤ) ^ (k + 1) := by rw [hneg, ← pow_succ]

/-- Galois trace identity for odd powers $r = 2 k + 1$ of the cyclotomic quadratic Gauss sum
($p^{2k+1} (p^*)^{-k}$ form). -/
theorem sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar_eq_ratCast
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ (2 * k + 1) * cycloAddChar p z) =
      (((quadraticChar (ZMod p) (-z) : ℚ) * (p : ℚ) ^ (2 * k + 1) *
        (signedPrime p : ℚ) ^ (-(k : ℤ)) : ℚ) : CyclotomicField p ℚ) := by
  rw [sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar p hp k z, ← Rat.cast_intCast]
  congr 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ratCast_signedPrime_zpow_neg p k]
  push_cast
  rw [show (p : ℚ) ^ (2 * k + 1) = (p : ℚ) ^ (k + 1) * (p : ℚ) ^ k by
    rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring]]
  field_simp

/-- Galois trace identity for even powers $r = 2 k$ of the cyclotomic quadratic Gauss sum
(integer-cast form):
$$\sum_{y \in (\mathbb{Z}/p\mathbb{Z})^\times} \sigma_y\bigl(g_p^{2k} \psi_p(z)\bigr)
  = \Upsilon_p(z) (-1)^{k \frac{p-1}{2}} p^k.$$ -/
theorem sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ (2 * k) * cycloAddChar p z) =
      ((upsilon p z * (-1) ^ (k * ((p - 1) / 2)) * (p : ℤ) ^ k : ℤ) :
        CyclotomicField p ℚ) := by
  have hterm : ∀ y : (ZMod p)ˣ,
      galoisAut p y (quadGauss p ^ (2 * k) * cycloAddChar p z) =
        quadGauss p ^ (2 * k) * cycloAddChar p ((y : ZMod p) * z) := by
    intro y
    have hy2 : (quadraticChar (ZMod p) (y : ZMod p) : CyclotomicField p ℚ) ^ (2 * k) = 1 := by
      rw [pow_mul, ← Int.cast_pow, quadraticChar_sq_one (Units.ne_zero y), Int.cast_one, one_pow]
    rw [map_mul, map_pow, galoisAut_quadGauss p hp y, galoisAut_cycloAddChar, mul_pow, hy2,
      one_mul]
  simp_rw [hterm, ← mul_sum, sum_units_cycloAddChar_mul, quadGauss_pow_two_mul p hp k,
    ← Int.cast_mul]
  congr 1
  ring

/-- Galois trace identity for even powers $r = 2 k$ of the cyclotomic quadratic Gauss sum
($p^{2k} (p^*)^{-k}$ form). -/
theorem sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar_eq_ratCast
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (k : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ (2 * k) * cycloAddChar p z) =
      (((upsilon p z : ℚ) * (p : ℚ) ^ (2 * k) *
        (signedPrime p : ℚ) ^ (-(k : ℤ)) : ℚ) : CyclotomicField p ℚ) := by
  rw [sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar p hp k z, ← Rat.cast_intCast]
  congr 1
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ratCast_signedPrime_zpow_neg p k]
  push_cast
  rw [show (p : ℚ) ^ (2 * k) = (p : ℚ) ^ k * (p : ℚ) ^ k by rw [← pow_add, two_mul]]
  field_simp

/-- Unified Galois trace identity for arbitrary powers $r \in \mathbb{N}$ of the cyclotomic
quadratic Gauss sum $g_p$: for any odd prime $p$, $r \in \mathbb{N}$, and
$z \in \mathbb{Z}/p\mathbb{Z}$,
$$\sum_{y \in (\mathbb{Z}/p\mathbb{Z})^\times} \sigma_y\bigl(g_p^r \psi_p(z)\bigr)
  = \begin{cases}
      \Upsilon_p(z)\,p^r (p^*)^{-r/2} & \text{if } r \text{ is even}, \\
      \left(\frac{-z}{p}\right) p^r (p^*)^{-\lfloor r/2 \rfloor} & \text{if } r \text{ is odd}.
    \end{cases}$$ -/
theorem sum_galoisAut_quadGauss_pow_mul_cycloAddChar
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ r * cycloAddChar p z) =
      (((if Even r then (upsilon p z : ℚ) else (quadraticChar (ZMod p) (-z) : ℚ)) *
        (p : ℚ) ^ r * (signedPrime p : ℚ) ^ (-((r / 2 : ℕ) : ℤ)) : ℚ) :
        CyclotomicField p ℚ) := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have hk : (2 * k) / 2 = k := Nat.mul_div_right k two_pos
    simp only [even_two_mul, ↓reduceIte, hk]
    exact sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar_eq_ratCast p hp k z
  · have hk : (2 * k + 1) / 2 = k := by omega
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, hk]
    exact sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar_eq_ratCast p hp k z

/-- Unified integer-cast Galois trace identity for arbitrary powers $r \in \mathbb{N}$ of
`quadGauss p`. -/
theorem sum_galoisAut_quadGauss_pow_mul_cycloAddChar_eq_intCast
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (r : ℕ) (z : ZMod p) :
    ∑ y : (ZMod p)ˣ, galoisAut p y (quadGauss p ^ r * cycloAddChar p z) =
      ((if Even r then
          upsilon p z * (-1) ^ ((r / 2) * ((p - 1) / 2)) * (p : ℤ) ^ (r / 2)
        else
          quadraticChar (ZMod p) (-z) * (-1) ^ ((r / 2) * ((p - 1) / 2)) *
            (p : ℤ) ^ (r / 2 + 1) : ℤ) : CyclotomicField p ℚ) := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have hk : (2 * k) / 2 = k := Nat.mul_div_right k two_pos
    simp only [even_two_mul, ↓reduceIte, hk]
    exact sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar p hp k z
  · have hk : (2 * k + 1) / 2 = k := by omega
    simp only [Nat.not_even_two_mul_add_one, ↓reduceIte, hk]
    exact sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar p hp k z

end GaloisTrace

/-! ### Canonical complex embedding of `CyclotomicField p ℚ` -/

section ComplexEmbedding

/-- The canonical $\mathbb{Q}$-algebra embedding `CyclotomicField p ℚ →ₐ[ℚ] ℂ` sending
`cycloZeta p` to `Complex.exp (2 * Real.pi * Complex.I / p)`. -/
noncomputable def toComplexHom (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
  have := isCyclotomicExtension_rat p
  ((cycloZeta_spec p).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)).symm
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr
        (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)⟩

/-- `toComplexHom p` sends `cycloZeta p` to `Complex.exp (2 * Real.pi * Complex.I / p)`. -/
@[simp, grind =]
theorem toComplexHom_cycloZeta (p : ℕ) [Fact p.Prime] :
    toComplexHom p (cycloZeta p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  have := isCyclotomicExtension_rat p
  let e := (cycloZeta_spec p).embeddingsEquivPrimitiveRoots ℂ
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)
  let μ : primitiveRoots p ℂ :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr
        (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)⟩
  change (e.symm μ) (cycloZeta p) = (μ : ℂ)
  rw [← IsPrimitiveRoot.embeddingsEquivPrimitiveRoots_apply_coe (cycloZeta_spec p) ℂ
    (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos) (e.symm μ),
    e.apply_symm_apply μ]

/-- Under `toComplexHom p`, the cyclotomic additive character `cycloAddChar p` maps to
`ZMod.stdAddChar`. -/
@[grind =]
theorem toComplexHom_cycloAddChar (p : ℕ) [Fact p.Prime] (z : ZMod p) :
    toComplexHom p (cycloAddChar p z) = ZMod.stdAddChar z := by
  rw [cycloAddChar_apply, map_pow, toComplexHom_cycloZeta, ← Complex.exp_nat_mul]
  conv_rhs => rw [← ZMod.natCast_zmod_val z, ← Int.cast_natCast z.val, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The canonical embedding `toComplexHom p : CyclotomicField p ℚ →ₐ[ℚ] ℂ` is injective. -/
theorem toComplexHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (toComplexHom p) :=
  RingHom.injective (toComplexHom p).toRingHom

/-- Under `toComplexHom p`, the cyclotomic quadratic Gauss sum `quadGauss p` maps to the complex
quadratic Gauss sum `gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
ZMod.stdAddChar`. -/
theorem toComplexHom_quadGauss (p : ℕ) [Fact p.Prime] :
    toComplexHom p (quadGauss p) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  rw [quadGauss_def, gaussSum, gaussSum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, map_mul, map_intCast,
    toComplexHom_cycloAddChar]

end ComplexEmbedding

/-! ### Concrete verification witness for `p = 3, r = 1, z = 1` -/

section Examples

example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    signedPrime 3 = -3 ∧
      upsilon 3 0 = 2 ∧
      upsilon 3 1 = -1 ∧
      ∑ y : (ZMod 3)ˣ, galoisAut 3 y (quadGauss 3 ^ 1 * cycloAddChar 3 1) =
        (-3 : CyclotomicField 3 ℚ) ∧
      ∑ y : (ZMod 3)ˣ, galoisAut 3 y (quadGauss 3 ^ 2 * cycloAddChar 3 1) =
        (3 : CyclotomicField 3 ℚ) := by
  intro _
  have hp : (3 : ℕ) ≠ 2 := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · have h1 := sum_galoisAut_quadGauss_pow_two_mul_add_one_mul_cycloAddChar 3 hp 0 1
    have hval : (quadraticChar (ZMod 3) (-1) * (-1 : ℤ) ^ (0 * ((3 - 1) / 2)) *
        ((3 : ℕ) : ℤ) ^ (0 + 1) : ℤ) = -3 := by decide
    rw [hval] at h1
    simpa using h1
  · have h2 := sum_galoisAut_quadGauss_pow_two_mul_mul_cycloAddChar 3 hp 1 1
    have hval : (upsilon 3 1 * (-1 : ℤ) ^ (1 * ((3 - 1) / 2)) *
        ((3 : ℕ) : ℤ) ^ 1 : ℤ) = 3 := by decide
    rw [hval] at h2
    simpa using h2

end Examples

end GaussSum
