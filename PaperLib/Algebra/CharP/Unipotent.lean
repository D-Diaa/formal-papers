/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.DualNumber.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.CharP
import TauCeti.Algebra.CharP.LinearMaps
import TauCeti.Algebra.CharP.Unipotent

/-!
# Unipotence, `p`-Power Multiplicative Order, and Commuting Jordan Uniqueness

This module develops the two-way dictionary between additive unipotence (`IsNilpotent (x - 1)`)
and multiplicative `p`-power order in exponential characteristic `p > 1` and prime characteristic
`p`, together with coprime torsion rigidity, uniqueness of commuting coprime–unipotent
multiplicative decompositions, and the characteristic-zero dual-number counterexample over `ℚ`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Units.IsCoprimeUnipotentDecomp`: commuting coprime–unipotent multiplicative decomposition
  `u = s * v` of a unit `u : Rˣ` at `p : ℕ`.
* `DualNumber.epsUnit`: the canonical unipotent unit `1 + DualNumber.eps` in `(DualNumber R)ˣ`.

## Main results

* `ExpChar.sub_one_pow_expChar_pow`, `ExpChar.add_one_pow_expChar_pow`,
  `ExpChar.sub_one_pow_expChar_pow_eq_zero_iff`,
  `ExpChar.pow_expChar_pow_eq_one_of_sub_one_pow_eq_zero`,
  `ExpChar.isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one`: binomial identities and
  `p`-power unipotence equivalence in exponential characteristic `p`.
* `Units.isNilpotent_inv_sub_one_iff`, `Commute.isNilpotent_mul_sub_one`: inversion and commuting
  product stability of unipotence in arbitrary associative unital rings.
* `ExpChar.eq_one_of_isNilpotent_sub_one_of_pow_eq_one`: coprime torsion rigidity of unipotents.
* `CharP.isNilpotent_unit_sub_one_iff_exists_orderOf_eq_prime_pow`: prime-power `orderOf`
  characterization of unipotent units in prime characteristic `p`.
* `Module.End.isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one`,
  `Module.End.isNilpotent_unit_sub_one_iff_exists_orderOf_eq_prime_pow`: unconditional endomorphism
  transfers over a field `k`.
* `Units.IsCoprimeUnipotentDecomp.eq_of_commute`: uniqueness of commuting coprime–unipotent
  decompositions in exponential characteristic `p > 1`, with positive and negative witnesses on
  `Matrix (Fin 2) (Fin 2) (ZMod 3)`.
* `DualNumber.isNilpotent_epsUnit_sub_one`, `DualNumber.epsUnit_pow`,
  `DualNumber.epsUnit_pow_ne_one_rat`, `DualNumber.orderOf_epsUnit_rat`: characteristic-zero
  failure of `p`-power order on `DualNumber ℚ`.

## References

* A. Borel, *Linear Algebraic Groups*, Springer (1975), doi:10.1007/978-1-4684-9443-3.
* S. Lang, *Algebra*, Springer (2002), doi:10.1007/978-1-4613-0041-0.
* N. Jacobson, *Basic algebra. II*, 2nd ed., W. H. Freeman and Company, New York (1989),
  ISBN 0-7167-1933-9.

## Tags

characteristic p, exponential characteristic, unipotent, nilpotent, multiplicative order,
Jordan decomposition, dual numbers
-/

public section

section GeneralRing

variable {R : Type*} [Ring R]

/-- For any unit `u : Rˣ` in an associative unital ring `R`, `u⁻¹ - 1` is nilpotent in `R` if and
only if `u - 1` is nilpotent in `R`. -/
theorem Units.isNilpotent_inv_sub_one_iff (u : Rˣ) :
    IsNilpotent (((u⁻¹ : Rˣ) : R) - 1) ↔ IsNilpotent ((u : R) - 1) := by
  have aux : ∀ v : Rˣ, IsNilpotent ((v : R) - 1) → IsNilpotent (((v⁻¹ : Rˣ) : R) - 1) := by
    intro v hv
    have heq : ((v⁻¹ : Rˣ) : R) - 1 = -((v⁻¹ : Rˣ) : R) * ((v : R) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    have hcomm : Commute (-((v⁻¹ : Rˣ) : R)) ((v : R) - 1) :=
      ((show Commute ((v⁻¹ : Rˣ) : R) (v : R) by simp [Commute, SemiconjBy]).sub_right
        (.one_right _)).neg_left
    rw [heq]
    exact hcomm.isNilpotent_mul_left hv
  exact ⟨fun h ↦ by simpa using aux u⁻¹ h, aux u⟩

/-- If `x, y : R` commute and both `x - 1` and `y - 1` are nilpotent in `R`, then `x * y - 1` is
nilpotent in `R`. -/
theorem Commute.isNilpotent_mul_sub_one {x y : R} (hxy : Commute x y)
    (hx : IsNilpotent (x - 1)) (hy : IsNilpotent (y - 1)) :
    IsNilpotent (x * y - 1) := by
  have hab : Commute (x - 1) (y - 1) :=
    (hxy.sub_left (Commute.one_left y)).sub_right (Commute.one_right (x - 1))
  have hprod : IsNilpotent ((x - 1) * (y - 1)) := hab.isNilpotent_mul_right hx
  have hcomm1 : Commute ((x - 1) * (y - 1)) (x - 1) :=
    Commute.mul_left rfl hab.symm
  have hsum1 : IsNilpotent ((x - 1) * (y - 1) + (x - 1)) :=
    hcomm1.isNilpotent_add hprod hx
  have hcomm2 : Commute ((x - 1) * (y - 1) + (x - 1)) (y - 1) :=
    (Commute.mul_left hab rfl).add_left hab
  have hident : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by
    rw [mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [hident]
  exact hcomm2.isNilpotent_add hsum1 hy

end GeneralRing

namespace ExpChar

section RingExplicit

variable {R : Type*} [Ring R] (p : ℕ) [ExpChar R p]

/-- In a ring of exponential characteristic `p`, `(x - 1) ^ p ^ n = x ^ p ^ n - 1`. -/
theorem sub_one_pow_expChar_pow (x : R) (n : ℕ) :
    (x - 1) ^ p ^ n = x ^ p ^ n - 1 := by
  rw [sub_pow_expChar_pow_of_commute p n (Commute.one_right x), one_pow]

/-- In a ring of exponential characteristic `p`, `(x + 1) ^ p ^ n = x ^ p ^ n + 1`. -/
theorem add_one_pow_expChar_pow (x : R) (n : ℕ) :
    (x + 1) ^ p ^ n = x ^ p ^ n + 1 := by
  rw [add_pow_expChar_pow_of_commute p n (Commute.one_right x), one_pow]

/-- In a ring of exponential characteristic `p`, `(x - 1) ^ p ^ n = 0` if and only if
`x ^ p ^ n = 1`. -/
@[simp, grind =]
theorem sub_one_pow_expChar_pow_eq_zero_iff (x : R) (n : ℕ) :
    (x - 1) ^ p ^ n = 0 ↔ x ^ p ^ n = 1 := by
  rw [sub_one_pow_expChar_pow p x n, sub_eq_zero]

end RingExplicit

section RingImplicit

variable {R : Type*} [Ring R] {p : ℕ} [ExpChar R p]

/-- In a ring of exponential characteristic `p`, if `(x - 1) ^ m = 0` and `m ≤ p ^ n`, then
`x ^ p ^ n = 1`. -/
theorem pow_expChar_pow_eq_one_of_sub_one_pow_eq_zero {x : R} {m n : ℕ}
    (hm : (x - 1) ^ m = 0) (hmn : m ≤ p ^ n) :
    x ^ p ^ n = 1 := by
  rw [← sub_one_pow_expChar_pow_eq_zero_iff p x n]
  exact pow_eq_zero_of_le hmn hm

/-- In an associative unital ring `R` of exponential characteristic `p > 1`, `x - 1` is nilpotent if
and only if `x ^ p ^ n = 1` for some `n : ℕ`. -/
theorem isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one (hp : 1 < p) (x : R) :
    IsNilpotent (x - 1) ↔ ∃ n : ℕ, x ^ p ^ n = 1 := by
  refine ⟨?_, fun ⟨n, hn⟩ ↦ TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one hn⟩
  rintro ⟨m, hm⟩
  exact ⟨m, pow_expChar_pow_eq_one_of_sub_one_pow_eq_zero hm (Nat.lt_pow_self hp).le⟩

/-- **Coprime torsion rigidity of unipotent elements**: in an associative unital ring `R` of
exponential characteristic `p > 1`, if `x - 1` is nilpotent, `x ^ m = 1`, and `m.Coprime p`, then
`x = 1`. -/
theorem eq_one_of_isNilpotent_sub_one_of_pow_eq_one (hp : 1 < p) {x : R} {m : ℕ}
    (hunip : IsNilpotent (x - 1)) (hm : x ^ m = 1) (hcop : m.Coprime p) :
    x = 1 := by
  obtain ⟨n, hxn⟩ := (isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one hp x).mp hunip
  have hm_ne : m ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hcop
    lia
  let u : Rˣ :=
    { val := x
      inv := x ^ (m - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne), hm]
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne), hm] }
  have hum : u ^ m = 1 := Units.ext (by simpa [u] using hm)
  have hup : u ^ p ^ n = 1 := Units.ext (by simpa [u] using hxn)
  have hdvd : orderOf u ∣ 1 := by
    rw [← (hcop.pow_right n).gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hum) (orderOf_dvd_of_pow_eq_one hup)
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  exact congrArg Units.val hu1

end RingImplicit

end ExpChar

namespace CharP

/-- In an associative unital ring `R` of prime characteristic `p`, a unit `u : Rˣ` is unipotent
(`IsNilpotent ((u : R) - 1)`) if and only if `orderOf u = p ^ n` for some `n : ℕ`. -/
theorem isNilpotent_unit_sub_one_iff_exists_orderOf_eq_prime_pow {R : Type*} [Ring R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (u : Rˣ) :
    IsNilpotent ((u : R) - 1) ↔ ∃ n : ℕ, orderOf u = p ^ n := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · refine ⟨fun _ ↦ ⟨0, ?_⟩, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    rw [pow_zero, orderOf_eq_one_iff]
    exact Subsingleton.elim u 1
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    rw [ExpChar.isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one hp (u : R)]
    refine ⟨?_, ?_⟩
    · rintro ⟨N, hN⟩
      have huN : u ^ p ^ N = 1 := Units.ext (by simpa using hN)
      obtain ⟨n, _, hn⟩ :=
        (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one huN)
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hu : u ^ p ^ n = 1 := hn ▸ pow_orderOf_eq_one u
      exact congrArg Units.val hu

end CharP

namespace Module.End

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Over a field `k` of exponential characteristic `p > 1`, an endomorphism `f : Module.End k V` has
`f - 1` nilpotent if and only if `f ^ p ^ n = 1` for some `n : ℕ` (extending
`Module.End.isNilpotent_sub_one_of_pow_expChar_pow_eq_one` from `TauCeti.Algebra.CharP.LinearMaps`).
-/
theorem isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one (p : ℕ) [ExpChar k p] (hp : 1 < p)
    (f : Module.End k V) :
    IsNilpotent (f - 1) ↔ ∃ n : ℕ, f ^ p ^ n = 1 := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · refine ⟨fun _ ↦ ⟨0, LinearMap.ext fun v ↦ Subsingleton.elim _ _⟩,
      fun ⟨n, hn⟩ ↦ Module.End.isNilpotent_sub_one_of_pow_expChar_pow_eq_one hn⟩
  · have : ExpChar (Module.End k V) p :=
      expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (Module.End k V)) p
    exact ExpChar.isNilpotent_sub_one_iff_exists_pow_expChar_pow_eq_one hp f

/-- Over a field `k` of prime characteristic `p`, an invertible linear endomorphism
`g : (Module.End k V)ˣ` has `g - 1` nilpotent if and only if `orderOf g = p ^ n` for some `n : ℕ`.
-/
theorem isNilpotent_unit_sub_one_iff_exists_orderOf_eq_prime_pow (p : ℕ) [Fact p.Prime] [CharP k p]
    (g : (Module.End k V)ˣ) :
    IsNilpotent ((g : Module.End k V) - 1) ↔ ∃ n : ℕ, orderOf g = p ^ n := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · have hsubEnd : Subsingleton (Module.End k V) :=
      ⟨fun a b ↦ LinearMap.ext fun v ↦ Subsingleton.elim _ _⟩
    refine ⟨fun _ ↦ ⟨0, ?_⟩, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    rw [pow_zero, orderOf_eq_one_iff]
    exact Subsingleton.elim g 1
  · have : CharP (Module.End k V) p :=
      charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k (Module.End k V)) p
    exact CharP.isNilpotent_unit_sub_one_iff_exists_orderOf_eq_prime_pow p g

end Module.End

namespace Units

section JordanDecomp

variable {R : Type*} [Ring R]

/-- A pair `(s, v)` of units in `Rˣ` is a *commuting coprime–unipotent decomposition* of `u : Rˣ`
at `p : ℕ` if `s` and `v` commute, `u = s * v`, `s` has finite multiplicative order coprime to `p`
(`∃ m : ℕ, m.Coprime p ∧ s ^ m = 1`), and `v - 1` is nilpotent in `R`. -/
@[expose]
def IsCoprimeUnipotentDecomp (p : ℕ) (u s v : Rˣ) : Prop :=
  Commute s v ∧ u = s * v ∧ (∃ m : ℕ, m.Coprime p ∧ s ^ m = 1) ∧ IsNilpotent ((v : R) - 1)

/-- Defining equivalence for `Units.IsCoprimeUnipotentDecomp`. -/
@[grind =]
theorem isCoprimeUnipotentDecomp_iff {p : ℕ} {u s v : Rˣ} :
    IsCoprimeUnipotentDecomp p u s v ↔
      Commute s v ∧ u = s * v ∧ (∃ m : ℕ, m.Coprime p ∧ s ^ m = 1) ∧ IsNilpotent ((v : R) - 1) :=
  Iff.rfl

/-- **Uniqueness of commuting coprime–unipotent decompositions**: in an associative unital ring `R`
of exponential characteristic `p > 1`, if `(s₁, v₁)` and `(s₂, v₂)` are commuting coprime–unipotent
decompositions of `u : Rˣ` at `p` whose coprime factors commute (`Commute s₁ s₂`), then `s₁ = s₂`
and `v₁ = v₂`. -/
theorem IsCoprimeUnipotentDecomp.eq_of_commute {p : ℕ} [ExpChar R p] (hp : 1 < p)
    {u s₁ v₁ s₂ v₂ : Rˣ} (h₁ : IsCoprimeUnipotentDecomp p u s₁ v₁)
    (h₂ : IsCoprimeUnipotentDecomp p u s₂ v₂) (hcomm : Commute s₁ s₂) :
    s₁ = s₂ ∧ v₁ = v₂ := by
  rcases h₁ with ⟨hsv₁, rfl, ⟨m₁, hm₁p, hs₁m⟩, hv₁⟩
  rcases h₂ with ⟨hsv₂, heq, ⟨m₂, hm₂p, hs₂m⟩, hv₂⟩
  -- Step 1: Deduce that `s₁` commutes with `v₂`, hence `v₁` commutes with `v₂`.
  have hs₁_prod : Commute s₁ (s₂ * v₂) := heq ▸ Commute.mul_right rfl hsv₁
  have hs₁v₂ : Commute s₁ v₂ := by
    have h1 : s₂ * (s₁ * v₂) = s₂ * (v₂ * s₁) := by
      calc
        s₂ * (s₁ * v₂) = (s₂ * s₁) * v₂ := (mul_assoc s₂ s₁ v₂).symm
        _ = (s₁ * s₂) * v₂ := by rw [hcomm.symm.eq]
        _ = s₁ * (s₂ * v₂) := mul_assoc s₁ s₂ v₂
        _ = (s₂ * v₂) * s₁ := hs₁_prod.eq
        _ = s₂ * (v₂ * s₁) := mul_assoc s₂ v₂ s₁
    exact mul_left_cancel h1
  have hv₁_eq : v₁ = s₁⁻¹ * (s₂ * v₂) := by
    rw [← heq, ← mul_assoc, inv_mul_cancel, one_mul]
  have hv₁v₂ : Commute v₁ v₂ := by
    rw [hv₁_eq]
    exact (hs₁v₂.inv_left).mul_left (hsv₂.mul_left rfl)
  -- Step 2: Show `w = s₁⁻¹ * s₂ = v₁ * v₂⁻¹` is both prime-to-`p` torsion and unipotent.
  have hw_eq : s₁⁻¹ * s₂ = v₁ * v₂⁻¹ := by
    calc
      s₁⁻¹ * s₂ = s₁⁻¹ * (s₂ * (v₂ * v₂⁻¹)) := by rw [mul_inv_cancel, mul_one]
      _ = (s₁⁻¹ * (s₂ * v₂)) * v₂⁻¹ := by rw [← mul_assoc s₂ v₂, mul_assoc s₁⁻¹]
      _ = v₁ * v₂⁻¹ := by rw [← hv₁_eq]
  let w : Rˣ := s₁⁻¹ * s₂
  have hw_pow : (w : R) ^ (m₁ * m₂) = 1 := by
    have hwu : w ^ (m₁ * m₂) = 1 := by
      rw [(hcomm.inv_left).mul_pow, pow_mul, inv_pow, hs₁m, inv_one, one_pow, one_mul,
        mul_comm m₁ m₂, pow_mul, hs₂m, one_pow]
    exact congrArg Units.val hwu
  have hw_unip : IsNilpotent ((w : R) - 1) := by
    have hw_val : (w : R) = (v₁ : R) * ((v₂⁻¹ : Rˣ) : R) := by
      simpa [w] using congrArg Units.val hw_eq
    have hv₁v₂_val : Commute (v₁ : R) ((v₂⁻¹ : Rˣ) : R) :=
      Units.ext_iff.mp (hv₁v₂.inv_right)
    rw [hw_val]
    exact hv₁v₂_val.isNilpotent_mul_sub_one hv₁ ((Units.isNilpotent_inv_sub_one_iff v₂).mpr hv₂)
  -- Step 3: Coprime torsion rigidity forces `w = 1`, whence `s₁ = s₂` and `v₁ = v₂`.
  have hw1 : w = 1 := Units.ext <|
    ExpChar.eq_one_of_isNilpotent_sub_one_of_pow_eq_one hp hw_unip hw_pow (hm₁p.mul_left hm₂p)
  have hs_eq : s₁ = s₂ := _root_.inv_mul_eq_one.mp hw1
  have hv_eq : v₁ = v₂ := mul_left_cancel (a := s₁) (by rw [heq, hs_eq])
  exact ⟨hs_eq, hv_eq⟩

end JordanDecomp

section MatrixWitnesses

private def negIdMat3 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = j then (-1 : ZMod 3) else 0

private def shearMat3 (a : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then a else 0

private lemma negIdMat3_mul_negIdMat3 : negIdMat3 * negIdMat3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negIdMat3, Matrix.mul_apply]

private lemma negIdMat3_ne_one : negIdMat3 ≠ 1 := by
  intro hval
  have h00 : negIdMat3 0 0 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0 :=
    congrFun (congrFun hval 0) 0
  have hne : (-1 : ZMod 3) ≠ 1 := by decide
  exact hne (by simpa [negIdMat3] using h00)

private lemma shearMat3_zero : shearMat3 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMat3]

private lemma shearMat3_mul_shearMat3 (a b : ZMod 3) :
    shearMat3 a * shearMat3 b = shearMat3 (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMat3, Matrix.mul_apply, add_comm]

private def negIdUnit3 : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ where
  val := negIdMat3
  inv := negIdMat3
  val_inv := negIdMat3_mul_negIdMat3
  inv_val := negIdMat3_mul_negIdMat3

private def shearUnit3 : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ where
  val := shearMat3 1
  inv := shearMat3 (-1)
  val_inv := by rw [shearMat3_mul_shearMat3, add_neg_cancel, shearMat3_zero]
  inv_val := by rw [shearMat3_mul_shearMat3, neg_add_cancel, shearMat3_zero]

/-- Positive non-vacuity witness on the noncommutative ring `Matrix (Fin 2) (Fin 2) (ZMod 3)`: the
Jordan block `-I + E₀₁` admits an explicit nontrivial commuting coprime–unipotent decomposition at
`p = 3` with `s ≠ 1` and `v ≠ 1`. -/
theorem exists_isCoprimeUnipotentDecomp_matrix_zmod_three :
    ∃ u s v : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ,
      s ≠ 1 ∧ v ≠ 1 ∧ IsCoprimeUnipotentDecomp 3 u s v := by
  refine ⟨negIdUnit3 * shearUnit3, negIdUnit3, shearUnit3, ?_, ?_, ?_⟩
  · exact fun hs ↦ negIdMat3_ne_one (congrArg Units.val hs)
  · intro hv
    have hval : (shearUnit3 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 := congrArg Units.val hv
    have h01 : shearMat3 1 0 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 :=
      congrFun (congrFun hval 0) 1
    simp [shearMat3] at h01
  · refine ⟨?_, rfl, ⟨2, by decide, ?_⟩, ⟨2, ?_⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [negIdUnit3, shearUnit3, negIdMat3, shearMat3, Matrix.mul_apply]
    · ext i j
      rw [sq]
      exact congrFun (congrFun negIdMat3_mul_negIdMat3 i) j
    · rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shearUnit3, shearMat3, Matrix.mul_apply]

/-- Negative non-tautology witness on `Matrix (Fin 2) (Fin 2) (ZMod 3)`: `(1, negIdUnit3)` is not a
commuting coprime–unipotent decomposition of `negIdUnit3` at `p = 3` because `negIdUnit3 - 1` is not
nilpotent. -/
theorem exists_not_isCoprimeUnipotentDecomp_matrix_zmod_three :
    ∃ u s v : (Matrix (Fin 2) (Fin 2) (ZMod 3))ˣ,
      ¬ IsCoprimeUnipotentDecomp 3 u s v := by
  refine ⟨negIdUnit3, 1, negIdUnit3, ?_⟩
  intro h
  rcases h with ⟨_, _, _, hv⟩
  refine negIdMat3_ne_one ?_
  refine ExpChar.eq_one_of_isNilpotent_sub_one_of_pow_eq_one (p := 3) (by decide) hv
    (m := 2) ?_ (by decide)
  rw [sq]
  exact negIdMat3_mul_negIdMat3

end MatrixWitnesses

end Units

namespace DualNumber

section CharZeroCounterexample

/-- The canonical unipotent unit `1 + DualNumber.eps` in `(DualNumber R)ˣ` with inverse
`1 - DualNumber.eps`, obtained by evaluating `DualNumber.expEps R` at `Multiplicative.ofAdd 1`. -/
@[expose]
def epsUnit (R : Type*) [Ring R] : (DualNumber R)ˣ :=
  DualNumber.expEps R (Multiplicative.ofAdd 1)

/-- Explicit definition of `DualNumber.epsUnit` in terms of `DualNumber.expEps`. -/
theorem epsUnit_def (R : Type*) [Ring R] :
    epsUnit R = DualNumber.expEps R (Multiplicative.ofAdd 1) :=
  rfl

/-- Underlying dual number of `DualNumber.epsUnit R`, equal to `1 + DualNumber.eps`. -/
@[simp, grind =]
theorem val_epsUnit (R : Type*) [Ring R] :
    ((epsUnit R : (DualNumber R)ˣ) : DualNumber R) = 1 + DualNumber.eps :=
  rfl

/-- Underlying dual number of `(DualNumber.epsUnit R)⁻¹`, equal to `1 - DualNumber.eps`. -/
@[simp, grind =]
theorem val_inv_epsUnit (R : Type*) [Ring R] :
    (((epsUnit R)⁻¹ : (DualNumber R)ˣ) : DualNumber R) = 1 - DualNumber.eps := by
  rw [epsUnit_def, DualNumber.coe_expEps_inv]
  rfl

/-- Over any ring `R`, `DualNumber.epsUnit R - 1 = DualNumber.eps` is nilpotent of exponent `2`. -/
theorem isNilpotent_epsUnit_sub_one (R : Type*) [Ring R] :
    IsNilpotent (((epsUnit R : (DualNumber R)ˣ) : DualNumber R) - 1) :=
  ⟨2, by simp⟩

/-- Over any ring `R`, `(DualNumber.epsUnit R) ^ n = 1 + n • DualNumber.eps`. -/
@[grind =]
theorem epsUnit_pow (R : Type*) [Ring R] (n : ℕ) :
    ((epsUnit R ^ n : (DualNumber R)ˣ) : DualNumber R) = 1 + n • DualNumber.eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, val_epsUnit]
    ext
    · simp
    · simp [add_comm]

/-- **Characteristic-zero failure of `p`-power order**: in `DualNumber ℚ` (which has exponential
characteristic `1`), `(DualNumber.epsUnit ℚ) ^ n ≠ 1` for every `n ≥ 1`. -/
theorem epsUnit_pow_ne_one_rat {n : ℕ} (hn : 1 ≤ n) :
    epsUnit ℚ ^ n ≠ 1 := by
  intro h
  have hsnd : (((epsUnit ℚ ^ n : (DualNumber ℚ)ˣ) : DualNumber ℚ)).snd =
      ((1 : (DualNumber ℚ)ˣ) : DualNumber ℚ).snd :=
    congrArg TrivSqZeroExt.snd (congrArg Units.val h)
  rw [epsUnit_pow, Units.val_one, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, zero_add,
    TrivSqZeroExt.snd_smul, snd_eps, nsmul_eq_mul, mul_one] at hsnd
  have hn0 : n = 0 := Nat.cast_eq_zero.mp hsnd
  lia

/-- In `DualNumber ℚ`, the unipotent unit `DualNumber.epsUnit ℚ` has infinite multiplicative order
(`orderOf (DualNumber.epsUnit ℚ) = 0`). -/
@[simp]
theorem orderOf_epsUnit_rat : orderOf (epsUnit ℚ) = 0 :=
  orderOf_eq_zero_iff'.mpr fun _ hn ↦ epsUnit_pow_ne_one_rat hn

end CharZeroCounterexample

end DualNumber
