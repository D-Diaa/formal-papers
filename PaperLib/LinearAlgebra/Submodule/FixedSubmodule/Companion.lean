/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.LinearAlgebra.FixedSubmodule.OrderThree

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.LinearAlgebra.Matrix.BaseChange

/-!
# Fixed Submodules and Coinvariants of Frobenius Companion Matrices

This module classifies the fixed submodule, coinvariant quotient, and integral scalar-extension
obstruction of `(d + 1) × (d + 1)` Frobenius companion matrices `Matrix.companion (d + 1) p`
over arbitrary commutative rings, reconciles `TauCeti.OrderThreeCartan` with the third cyclotomic
companion matrix, and establishes the prime-power versus composite dichotomy for cyclotomic
companion actions:

- **Fixed submodule (`PaperLib.Matrix.companionFixedEquiv`)**: Via the monic tail weights
  `PaperLib.Matrix.companionTailWeight`, $C(p) x = x$ holds iff $p(1) x_d = 0$ and
  $x_i = w_p(i) x_d$, giving a constructive isomorphism onto `Submodule.torsionBy R R (p.eval 1)`.
- **Coinvariants (`PaperLib.Matrix.companionCoinvariantEquiv`)**: Coordinate summation
  `PaperLib.Matrix.companionCoinvariantEval` maps $(C(p) - I) x$ to $-p(1) x_d$, cutting out
  $\mathrm{im}(C(p) - I)$ as the preimage of $p(1) R$ and inducing a constructive isomorphism onto
  `QuotSMulTop (p.eval 1) R`; $C(p) - I$ is bijective iff $p(1) \in R^\times$.
- **Scalar extension (`PaperLib.Matrix.surjective_fixedSubmoduleBaseChange_companion_iff`)**: For
  monic $p \in \mathbb{Z}[X]$ of degree $d + 1$ with $p(1) \neq 0$, the integral fixed lattice is
  $\{0\}$ and `LinearMap.fixedSubmoduleBaseChange` is surjective over $R$ iff $R[p(1)] = \{0\}$.
- **Cartan bridge and cyclotomic dichotomy**: $C(\Phi_3)$ agrees with
  `TauCeti.OrderThreeCartan.matrix R` (`PaperLib.Matrix.orderThreeCartanCoinvariantEquiv`);
  prime-power $C(\Phi_{p^{k + 1}})$ has invariants $R[p]$, coinvariants $R / p R$, and
  non-surjective mod-$p$ base change (witnessed at $p = 5$), whereas composite non-prime-power
  $C(\Phi_m)$ has $\Phi_m(1) = 1$ and universal rigidity over every commutative ring (witnessed at
  $m = 6$).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.companionTailWeight`, `PaperLib.Matrix.companionFixedEquiv`: monic tail
  weights and `R`-linear isomorphism from `(companion (d + 1) p).mulVecLin.fixedSubmodule` onto
  `Submodule.torsionBy R R (p.eval 1)`.
* `PaperLib.Matrix.companionCoinvariantEval`, `PaperLib.Matrix.companionCoinvariantEquiv`:
  coordinate-sum evaluation functional and `R`-linear coinvariant isomorphism onto
  `QuotSMulTop (p.eval 1) R`.
* `PaperLib.Matrix.orderThreeCartanCoinvariantEquiv`: `R`-linear isomorphism from the
  coinvariant quotient of `TauCeti.OrderThreeCartan.automorphism R` onto `QuotSMulTop (3 : R) R`.
* `PaperLib.Matrix.cyclotomicPrimePowFixedEquiv`,
  `PaperLib.Matrix.cyclotomicPrimePowCoinvariantEquiv`: `p`-torsion fixed-submodule and
  `R / p R` coinvariant isomorphisms for prime-power cyclotomic companion matrices.

## Main results

* `PaperLib.Matrix.mem_fixedSubmodule_companion_iff`,
  `PaperLib.Matrix.fixedSubmodule_companion_eq_bot_iff`: fixed-vector coordinate system and
  non-zero-divisor vanishing criterion for Frobenius companion matrices.
* `PaperLib.Matrix.surjective_companionCoinvariantEval`,
  `PaperLib.Matrix.companionCoinvariantEval_sub_id`,
  `PaperLib.Matrix.mem_range_companion_sub_id_iff`,
  `PaperLib.Matrix.bijective_companion_sub_id_iff`: coinvariant surjectivity, coboundary range
  characterization, and unit invertibility criterion.
* `PaperLib.Matrix.piScalarRight_comp_baseChange_companion`,
  `PaperLib.Matrix.fixedSubmodule_companion_int_eq_bot`,
  `PaperLib.Matrix.surjective_fixedSubmoduleBaseChange_companion_iff`: integral base-change
  intertwining and `p(1)`-torsion-free surjectivity criterion.
* `PaperLib.Matrix.companion_cyclotomic_three_eq_orderThreeCartan_matrix`,
  `PaperLib.Matrix.toLinearMap_orderThreeCartan_automorphism`,
  `PaperLib.Matrix.fixedSubmodule_companion_cyclotomic_three_eq`: identification of
  `C(Φ_3)` with `TauCeti.OrderThreeCartan`.
* `PaperLib.Matrix.surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_iff`,
  `PaperLib.Matrix.not_surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_zmod`,
  `PaperLib.Matrix.orderOf_companionGL_cyclotomic_five_zmod`,
  `PaperLib.Matrix.mem_fixedSubmodule_companion_cyclotomic_five_zmod`,
  `PaperLib.Matrix.fixedSubmodule_companion_cyclotomic_five_zmod_ne_bot`,
  `PaperLib.Matrix.not_surjective_fixedSubmoduleBaseChange_cyclotomic_five`: prime-power
  cyclotomic modular jumps and rank-4 order-5 `ZMod 5` witnesses.
* `PaperLib.Matrix.fixedSubmodule_companion_cyclotomic_not_prime_pow_eq_bot`,
  `PaperLib.Matrix.subsingleton_coinvariant_companion_cyclotomic_not_prime_pow`,
  `PaperLib.Matrix.bijective_companion_cyclotomic_sub_id_of_not_prime_pow`,
  `PaperLib.Matrix.bijective_fixedSubmoduleBaseChange_companion_cyclotomic_not_prime_pow`,
  `PaperLib.Matrix.orderOf_companionGL_cyclotomic_six`,
  `PaperLib.Matrix.fixedSubmodule_companion_cyclotomic_six_eq_bot`,
  `PaperLib.Matrix.bijective_companion_cyclotomic_six_sub_id`,
  `PaperLib.Matrix.bijective_fixedSubmoduleBaseChange_cyclotomic_six`: composite non-prime-power
  cyclotomic universal rigidity and `m = 6` witnesses.

## References

* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][w4229706427] (2013), Cambridge University
  Press, Ch. 3, doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI, §3 & Ch. XIV,
  §2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

companion matrix, fixed submodule, coinvariants, cyclotomic polynomial, base change
-/

public section

open Polynomial
open scoped Pointwise

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Monic tail weights and coordinate evaluation -/

section TailWeightSemiring

variable {R : Type*} [Semiring R]

/-- The monic tail sum $w_p(i) = 1 + \sum_{k = i + 1}^d p_k \in R$ associated to $p \in R[X]$ and
$i \in \mathrm{Fin}(d + 1)$ over a semiring `R`. -/
def companionTailWeight (d : ℕ) (p : R[X]) (i : Fin (d + 1)) : R :=
  1 + ∑ k ∈ Finset.Ioc i.1 d, p.coeff k

/-- Unfolding identity for `companionTailWeight`. -/
lemma companionTailWeight_def (d : ℕ) (p : R[X]) (i : Fin (d + 1)) :
    companionTailWeight d p i = 1 + ∑ k ∈ Finset.Ioc i.1 d, p.coeff k := by
  rfl

/-- At the last index `Fin.last d`, the monic tail weight `companionTailWeight d p (Fin.last d)`
equals `1`. -/
@[simp, grind =]
lemma companionTailWeight_last (d : ℕ) (p : R[X]) :
    companionTailWeight d p (Fin.last d) = 1 := by
  rw [companionTailWeight_def, Fin.val_last, Finset.Ioc_self, Finset.sum_empty, add_zero]

/-- Stepwise additive recurrence $w_p(j) = w_p(j + 1) + p_{j + 1}$ for `j : Fin d`. -/
lemma companionTailWeight_castSucc_eq_succ_add (d : ℕ) (p : R[X]) (j : Fin d) :
    companionTailWeight d p j.castSucc = companionTailWeight d p j.succ + p.coeff (j.1 + 1) := by
  have hIoc : Finset.Ioc j.1 d = insert (j.1 + 1) (Finset.Ioc (j.1 + 1) d) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hmem : j.1 + 1 ∉ Finset.Ioc (j.1 + 1) d := by
    simp only [Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true]
  rw [companionTailWeight_def, companionTailWeight_def, Fin.val_castSucc, Fin.val_succ, hIoc,
    Finset.sum_insert hmem, add_comm (p.coeff (j.1 + 1)), ← add_assoc]

/-- `PaperLib.Matrix.companionTailWeight` commutes with applying a semiring homomorphism
`φ : R →+* S`. -/
theorem companionTailWeight_map {S : Type*} [Semiring S] (φ : R →+* S) (d : ℕ) (p : R[X])
    (i : Fin (d + 1)) :
    companionTailWeight d (p.map φ) i = φ (companionTailWeight d p i) := by
  rw [companionTailWeight_def, companionTailWeight_def, map_add, map_one, map_sum]
  simp_rw [Polynomial.coeff_map]

private lemma companionTailWeight_zero_add_coeff_zero_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) :
    companionTailWeight d p 0 + p.coeff 0 = p.eval 1 := by
  have hlt : p.natDegree < d + 1 + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le hle)
  rw [Polynomial.eval_eq_sum_range' hlt]
  simp_rw [one_pow, mul_one]
  have hrange : Finset.range (d + 1) = insert 0 (Finset.Ioc 0 d) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hmem : (0 : ℕ) ∉ Finset.Ioc 0 d := by
    simp only [Finset.mem_Ioc, lt_self_iff_false, false_and, not_false_eq_true]
  rw [Finset.sum_range_succ, hc, hrange, Finset.sum_insert hmem, companionTailWeight_def,
    Fin.val_zero]
  ac_rfl

private lemma coeff_of_monic_degree_eq {n : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (n : ℕ)) : p.coeff n = 1 := by
  rw [← natDegree_eq_of_degree_eq_some hdeg, coeff_natDegree, hp.leadingCoeff]

/-- For monic $p \in R[X]$ of degree $d + 1$ over a semiring `R`, adding `p.coeff 0` to
`companionTailWeight d p 0` recovers `p.eval 1`. -/
theorem companionTailWeight_zero_add_coeff_zero {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) :
    companionTailWeight d p 0 + p.coeff 0 = p.eval 1 :=
  companionTailWeight_zero_add_coeff_zero_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le

end TailWeightSemiring

section TailWeightRing

variable {R : Type*} [Ring R]

/-- Stepwise difference identity $w_p(j) - w_p(j + 1) = p_{j + 1}$ for `j : Fin d` over a ring
`R`. -/
theorem companionTailWeight_castSucc_sub_succ (d : ℕ) (p : R[X]) (j : Fin d) :
    companionTailWeight d p j.castSucc - companionTailWeight d p j.succ = p.coeff (j.1 + 1) := by
  rw [companionTailWeight_castSucc_eq_succ_add, add_sub_cancel_left]

/-- Entrywise evaluation of `companion (d + 1) p *ᵥ x` at index `0` over a ring `R`. -/
theorem companion_mulVec_zero (d : ℕ) (p : R[X]) (x : Fin (d + 1) → R) :
    (companion (d + 1) p *ᵥ x) 0 = -p.coeff 0 * x (Fin.last d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, companion_last_apply, Fin.val_zero]
  have hzero : ∑ j : Fin d, companion (d + 1) p 0 j.castSucc * x j.castSucc = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [companion_castSucc_apply, ite_eq_right (Fin.succ_ne_zero j).symm, zero_mul]
  rw [hzero, zero_add]

/-- Entrywise evaluation of `companion (d + 1) p *ᵥ x` at `j.succ` over a ring `R`. -/
theorem companion_mulVec_succ (d : ℕ) (p : R[X]) (x : Fin (d + 1) → R) (j : Fin d) :
    (companion (d + 1) p *ᵥ x) j.succ = x j.castSucc - p.coeff (j.1 + 1) * x (Fin.last d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, companion_last_apply, Fin.val_succ, neg_mul,
    ← sub_eq_add_neg, Finset.sum_eq_single j]
  · rw [companion_castSucc_apply, ite_eq_left rfl, one_mul]
  · intro k _ hkj
    rw [companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hkj.symm), zero_mul]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end TailWeightRing

/-! ### Fixed-submodule classification and $p(1)$-torsion isomorphism -/

section FixedSubmodule

variable {R : Type*} [CommRing R]

private lemma mem_fixedSubmodule_companion_iff_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) (x : Fin (d + 1) → R) :
    x ∈ (companion (d + 1) p).mulVecLin.fixedSubmodule ↔
      p.eval 1 * x (Fin.last d) = 0 ∧
        ∀ i : Fin (d + 1), x i = companionTailWeight d p i * x (Fin.last d) := by
  have htail0 := companionTailWeight_zero_add_coeff_zero_of_coeff hc hle
  rw [LinearMap.mem_fixedSubmodule_iff, mulVecLin_apply, funext_iff, Fin.forall_iff_succ,
    companion_mulVec_zero]
  simp_rw [companion_mulVec_succ]
  constructor
  · rintro ⟨h0, hsucc⟩
    have hcoord : ∀ i : Fin (d + 1), x i = companionTailWeight d p i * x (Fin.last d) :=
      Fin.reverseInduction (by rw [companionTailWeight_last, one_mul]) fun j ih ↦ by
        linear_combination hsucc j + ih -
          companionTailWeight_castSucc_sub_succ d p j * x (Fin.last d)
    exact ⟨by linear_combination -htail0 * x (Fin.last d) - h0 - hcoord 0, hcoord⟩
  · rintro ⟨heval, hcoord⟩
    refine ⟨by linear_combination -heval - htail0 * x (Fin.last d) - hcoord 0, fun j ↦ ?_⟩
    rw [hcoord j.castSucc, hcoord j.succ]
    linear_combination companionTailWeight_castSucc_sub_succ d p j * x (Fin.last d)

private def companionFixedEquivOfCoeff {d : ℕ} {p : R[X]} (hc : p.coeff (d + 1) = 1)
    (hle : p.degree ≤ (d + 1 : ℕ)) :
    (companion (d + 1) p).mulVecLin.fixedSubmodule ≃ₗ[R]
      Submodule.torsionBy R R (p.eval 1) where
  toFun x := ⟨x.1 (Fin.last d), by
    rw [Submodule.mem_torsionBy_iff, smul_eq_mul]
    exact ((mem_fixedSubmodule_companion_iff_of_coeff hc hle x.1).mp x.2).1⟩
  invFun a := ⟨fun i ↦ companionTailWeight d p i * a.1,
    (mem_fixedSubmodule_companion_iff_of_coeff hc hle _).mpr
      ⟨by rw [companionTailWeight_last, one_mul, ← smul_eq_mul, ← Submodule.mem_torsionBy_iff]
          exact a.2,
       fun _ ↦ by rw [companionTailWeight_last, one_mul]⟩⟩
  left_inv x := Subtype.ext <| funext fun i ↦
    (((mem_fixedSubmodule_companion_iff_of_coeff hc hle x.1).mp x.2).2 i).symm
  right_inv _ := Subtype.ext <| by dsimp only; rw [companionTailWeight_last, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fixedSubmodule_companion_eq_bot_iff_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) :
    (companion (d + 1) p).mulVecLin.fixedSubmodule = ⊥ ↔
      ∀ a : R, p.eval 1 * a = 0 → a = 0 := by
  rw [← Submodule.subsingleton_iff_eq_bot,
    (companionFixedEquivOfCoeff hc hle).toEquiv.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot]
  simp only [Submodule.eq_bot_iff, Submodule.mem_torsionBy_iff, smul_eq_mul]

/-- For monic $p \in R[X]$ of degree $d + 1$ over a commutative ring `R`, `x : Fin (d + 1) → R` is
fixed by `(companion (d + 1) p).mulVecLin` iff `p.eval 1 * x (Fin.last d) = 0` and
`x i = companionTailWeight d p i * x (Fin.last d)` for all `i`. -/
theorem mem_fixedSubmodule_companion_iff {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (x : Fin (d + 1) → R) :
    x ∈ (companion (d + 1) p).mulVecLin.fixedSubmodule ↔
      p.eval 1 * x (Fin.last d) = 0 ∧
        ∀ i : Fin (d + 1), x i = companionTailWeight d p i * x (Fin.last d) :=
  mem_fixedSubmodule_companion_iff_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le x

/-- Constructive `R`-linear isomorphism from `(companion (d + 1) p).mulVecLin.fixedSubmodule` onto
`Submodule.torsionBy R R (p.eval 1)` for monic $p \in R[X]$ of degree $d + 1$, evaluating at
`Fin.last d` with inverse `a ↦ fun i ↦ companionTailWeight d p i * a`. -/
def companionFixedEquiv {d : ℕ} {p : R[X]} (hp : p.Monic) (hdeg : p.degree = (d + 1 : ℕ)) :
    (companion (d + 1) p).mulVecLin.fixedSubmodule ≃ₗ[R]
      Submodule.torsionBy R R (p.eval 1) :=
  companionFixedEquivOfCoeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le

/-- The forward map of `companionFixedEquiv` evaluates a fixed vector at `Fin.last d`. -/
@[simp, grind =]
theorem coe_companionFixedEquiv_apply {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (x : (companion (d + 1) p).mulVecLin.fixedSubmodule) :
    (companionFixedEquiv hp hdeg x : R) = x.1 (Fin.last d) := by
  rfl

/-- The inverse map of `companionFixedEquiv` scales the tail weights `companionTailWeight d p`. -/
@[simp, grind =]
theorem companionFixedEquiv_symm_apply {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (a : Submodule.torsionBy R R (p.eval 1)) :
    ((companionFixedEquiv hp hdeg).symm a : Fin (d + 1) → R) =
      fun i ↦ companionTailWeight d p i * (a : R) := by
  rfl

/-- For monic $p \in R[X]$ of degree $d + 1$ over a commutative ring `R`, the fixed submodule of
`(companion (d + 1) p).mulVecLin` vanishes iff `p.eval 1` is a non-zero-divisor in `R`. -/
theorem fixedSubmodule_companion_eq_bot_iff {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) :
    (companion (d + 1) p).mulVecLin.fixedSubmodule = ⊥ ↔
      ∀ a : R, p.eval 1 * a = 0 → a = 0 :=
  fixedSubmodule_companion_eq_bot_iff_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le

end FixedSubmodule

/-! ### Coinvariant evaluation and $R / p(1) R$ isomorphism -/

section CoinvariantSemiring

variable {R : Type*} [Semiring R]

/-- The $R$-linear coordinate-sum functional $(\mathrm{Fin}(d + 1) \to R) \to R$ sending
$y \mapsto \sum_{i = 0}^d y_i$ over a semiring `R`. -/
def companionCoinvariantEval (d : ℕ) : (Fin (d + 1) → R) →ₗ[R] R where
  toFun y := ∑ i : Fin (d + 1), y i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

/-- Evaluation formula for `companionCoinvariantEval`. -/
@[grind =]
lemma companionCoinvariantEval_apply (d : ℕ) (y : Fin (d + 1) → R) :
    companionCoinvariantEval d y = ∑ i : Fin (d + 1), y i := by
  rfl

/-- Coordinate summation `companionCoinvariantEval` sends `Pi.single i r` to `r`. -/
@[simp]
theorem companionCoinvariantEval_single (d : ℕ) (i : Fin (d + 1)) (r : R) :
    companionCoinvariantEval d (Pi.single i r) = r := by
  rw [companionCoinvariantEval_apply, Fintype.sum_eq_single i]
  · exact Pi.single_eq_same (M := fun _ ↦ R) i r
  · exact fun j hj ↦ Pi.single_eq_of_ne (M := fun _ ↦ R) hj r

/-- Coordinate summation `PaperLib.Matrix.companionCoinvariantEval d` is surjective over any
semiring `R`. -/
theorem surjective_companionCoinvariantEval (d : ℕ) :
    Function.Surjective (companionCoinvariantEval d : (Fin (d + 1) → R) →ₗ[R] R) :=
  fun r ↦ ⟨Pi.single 0 r, companionCoinvariantEval_single d 0 r⟩

end CoinvariantSemiring

section CoinvariantCommRing

variable {R : Type*} [CommRing R]

private lemma companionCoinvariantEval_sub_id_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) (x : Fin (d + 1) → R) :
    companionCoinvariantEval d
      (((companion (d + 1) p).mulVecLin -
        LinearMap.id (R := R) (M := Fin (d + 1) → R)) x) =
      -p.eval 1 * x (Fin.last d) := by
  have htail0 := companionTailWeight_zero_add_coeff_zero_of_coeff hc hle
  rw [LinearMap.sub_apply, map_sub, LinearMap.id_apply, mulVecLin_apply,
    companionCoinvariantEval_apply, companionCoinvariantEval_apply, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc x, companion_mulVec_zero]
  simp_rw [companion_mulVec_succ, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hIoc : ∑ j : Fin d, p.coeff (j.1 + 1) = ∑ k ∈ Finset.Ioc 0 d, p.coeff k :=
    Finset.sum_bij (fun (j : Fin d) _ ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Ioc.mpr ⟨Nat.succ_pos j.1, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
      (fun k hk ↦ by
        rcases Finset.mem_Ioc.mp hk with ⟨_, _⟩
        exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hIoc]
  rw [companionTailWeight_def, Fin.val_zero] at htail0
  linear_combination -htail0 * x (Fin.last d)

private lemma mem_range_companion_sub_id_of_eval_eq_zero (d : ℕ) (p : R[X])
    {z : Fin (d + 1) → R} (hz : companionCoinvariantEval d z = 0) :
    z ∈ LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id) := by
  let u : Fin (d + 1) → R := fun i ↦ -∑ k : Fin (d + 1), if k.1 ≤ i.1 then z k else 0
  have hu_last : u (Fin.last d) = 0 := by
    have hall : (∑ k : Fin (d + 1), if k.1 ≤ (Fin.last d).1 then z k else 0) =
        companionCoinvariantEval d z := by
      rw [companionCoinvariantEval_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Fin.val_last, ite_eq_left (Nat.le_of_lt_succ k.2)]
    dsimp only [u]; rw [hall, hz, neg_zero]
  refine ⟨u, funext fun i ↦ ?_⟩
  rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply, mulVecLin_apply]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [companion_mulVec_zero_of_last_eq_zero p hu_last, zero_sub]
    dsimp only [u]
    rw [neg_neg, Finset.sum_eq_single 0]
    · rw [Fin.val_zero, ite_eq_left (le_refl 0)]
    · intro k _ hk0
      exact ite_eq_right (by rw [Fin.val_zero, Nat.le_zero]; exact fun h ↦ hk0 (Fin.ext h))
    · exact fun hmem ↦ absurd (Finset.mem_univ 0) hmem
  · rw [companion_mulVec_succ_of_last_eq_zero p hu_last j]
    dsimp only [u]
    rw [neg_sub_neg, ← Finset.sum_sub_distrib, Finset.sum_eq_single j.succ]
    · rw [Fin.val_succ, Fin.val_castSucc, ite_eq_left (le_refl _),
        ite_eq_right (Nat.not_succ_le_self j.1), sub_zero]
    · intro k _ hkj
      have hne : k.1 ≠ j.1 + 1 := fun h ↦ hkj (Fin.ext (by rw [Fin.val_succ]; exact h))
      rw [Fin.val_succ, Fin.val_castSucc]
      by_cases hle : k.1 ≤ j.1
      · rw [ite_eq_left (Nat.le_succ_of_le hle), ite_eq_left hle, sub_self]
      · rw [ite_eq_right (by omega), ite_eq_right hle, sub_self]
    · exact fun hmem ↦ absurd (Finset.mem_univ j.succ) hmem

private lemma mem_range_companion_sub_id_iff_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) (y : Fin (d + 1) → R) :
    y ∈ LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id) ↔
      ∃ b : R, companionCoinvariantEval d y = p.eval 1 * b := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-x (Fin.last d), by rw [companionCoinvariantEval_sub_id_of_coeff hc hle, mul_neg,
      neg_mul]⟩
  · rintro ⟨b, hb⟩
    let f : (Fin (d + 1) → R) →ₗ[R] Fin (d + 1) → R :=
      (companion (d + 1) p).mulVecLin - LinearMap.id
    let w : Fin (d + 1) → R := Pi.single (Fin.last d) (-b)
    have hz : companionCoinvariantEval d (y - f w) = 0 := by
      rw [map_sub, hb]
      dsimp only [f]
      rw [companionCoinvariantEval_sub_id_of_coeff hc hle]
      dsimp only [w]
      rw [Pi.single_eq_same]; ring
    obtain ⟨u, hu⟩ := mem_range_companion_sub_id_of_eval_eq_zero d p hz
    exact ⟨u + w, by change f (u + w) = y; rw [map_add, hu, sub_add_cancel]⟩

private def companionCoinvariantEquivOfCoeff {d : ℕ} {p : R[X]} (hc : p.coeff (d + 1) = 1)
    (hle : p.degree ≤ (d + 1 : ℕ)) :
    ((Fin (d + 1) → R) ⧸
      LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id)) ≃ₗ[R]
      QuotSMulTop (p.eval 1) R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id))
      (Submodule.mkQ (p.eval 1 • (⊤ : Submodule R R)) ∘ₗ companionCoinvariantEval d)
      (fun y hy ↦ by
        obtain ⟨b, hb⟩ := (mem_range_companion_sub_id_iff_of_coeff hc hle y).mp hy
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, hb, ← smul_eq_mul]
        exact Submodule.smul_mem_pointwise_smul b (p.eval 1) ⊤ Submodule.mem_top))
    (Submodule.liftQ (p.eval 1 • (⊤ : Submodule R R))
      (Submodule.mkQ (LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id)) ∘ₗ
        LinearMap.single R (fun _ : Fin (d + 1) ↦ R) 0)
      (by
        rw [← Submodule.ideal_span_singleton_smul, Submodule.smul_le]
        intro a ha b _
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.single_apply,
          mem_range_companion_sub_id_iff_of_coeff hc hle]
        exact ⟨c * b, by rw [companionCoinvariantEval_single, smul_eq_mul, mul_assoc]⟩))
    (Submodule.linearMap_qext _ <| LinearMap.ext fun r ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
        Submodule.mkQ_apply, LinearMap.single_apply, companionCoinvariantEval_single])
    (Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.liftQ_apply,
        Submodule.mkQ_apply, LinearMap.single_apply]
      rw [Submodule.Quotient.eq, mem_range_companion_sub_id_iff_of_coeff hc hle]
      exact ⟨0, by rw [map_sub, companionCoinvariantEval_single, sub_self, mul_zero]⟩)

private lemma bijective_companion_sub_id_iff_of_coeff {d : ℕ} {p : R[X]}
    (hc : p.coeff (d + 1) = 1) (hle : p.degree ≤ (d + 1 : ℕ)) :
    Function.Bijective
      ((companion (d + 1) p).mulVecLin -
        LinearMap.id (R := R) (M := Fin (d + 1) → R)) ↔ IsUnit (p.eval 1) := by
  constructor
  · rintro ⟨_, hsurj⟩
    obtain ⟨x, hx⟩ := hsurj (Pi.single 0 1)
    obtain ⟨b, hb⟩ := (mem_range_companion_sub_id_iff_of_coeff hc hle (Pi.single 0 1)).mp ⟨x, hx⟩
    rw [companionCoinvariantEval_single] at hb
    exact IsUnit.of_mul_eq_one b hb.symm
  · intro hu
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, ← LinearMap.fixedSubmodule_eq_ker,
        fixedSubmodule_companion_eq_bot_iff_of_coeff hc hle]
      exact fun _ ha ↦ hu.mul_right_eq_zero.mp ha
    · rw [← LinearMap.mem_range, mem_range_companion_sub_id_iff_of_coeff hc hle]
      exact ⟨↑hu.unit⁻¹ * companionCoinvariantEval d y,
        by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩

/-- Summing the coordinates of `((companion (d + 1) p).mulVecLin - LinearMap.id) x` for monic
$p \in R[X]$ of degree $d + 1$ over a commutative ring `R` yields `-p.eval 1 * x (Fin.last d)`. -/
theorem companionCoinvariantEval_sub_id {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (x : Fin (d + 1) → R) :
    companionCoinvariantEval d
      (((companion (d + 1) p).mulVecLin -
        LinearMap.id (R := R) (M := Fin (d + 1) → R)) x) =
      -p.eval 1 * x (Fin.last d) :=
  companionCoinvariantEval_sub_id_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le x

/-- For monic $p \in R[X]$ of degree $d + 1$ over a commutative ring `R`, `y : Fin (d + 1) → R` lies
in `LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id)` iff
`companionCoinvariantEval d y`
is a multiple of `p.eval 1`. -/
theorem mem_range_companion_sub_id_iff {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (y : Fin (d + 1) → R) :
    y ∈ LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id) ↔
      ∃ b : R, companionCoinvariantEval d y = p.eval 1 * b :=
  mem_range_companion_sub_id_iff_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le y

/-- Constructive `R`-linear isomorphism from the coinvariant quotient
`(Fin (d + 1) → R) ⧸ LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id)` onto
`QuotSMulTop (p.eval 1) R` for monic $p \in R[X]$ of degree $d + 1$, with explicit inverse
`Submodule.Quotient.mk r ↦ Submodule.Quotient.mk (Pi.single 0 r)`. -/
def companionCoinvariantEquiv {d : ℕ} {p : R[X]} (hp : p.Monic) (hdeg : p.degree = (d + 1 : ℕ)) :
    ((Fin (d + 1) → R) ⧸
      LinearMap.range ((companion (d + 1) p).mulVecLin - LinearMap.id)) ≃ₗ[R]
      QuotSMulTop (p.eval 1) R :=
  companionCoinvariantEquivOfCoeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le

/-- Evaluation of `companionCoinvariantEquiv` on a quotient class `Submodule.Quotient.mk y`. -/
@[simp, grind =]
theorem companionCoinvariantEquiv_mk {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (y : Fin (d + 1) → R) :
    companionCoinvariantEquiv hp hdeg (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk (companionCoinvariantEval d y) : QuotSMulTop (p.eval 1) R) := by
  rfl

/-- Evaluation of `(companionCoinvariantEquiv hp hdeg).symm` on `Ideal.Quotient.mk _ r`. -/
@[simp, grind =]
theorem companionCoinvariantEquiv_symm_mk {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (r : R) :
    (companionCoinvariantEquiv hp hdeg).symm (Ideal.Quotient.mk (p.eval 1 • ⊤) r) =
      Submodule.Quotient.mk (Pi.single 0 r) := by
  rfl

/-- For monic $p \in R[X]$ of degree $d + 1$ over a commutative ring `R`,
`(companion (d + 1) p).mulVecLin - LinearMap.id` is bijective on `Fin (d + 1) → R` iff `p.eval 1`
is a unit in `R`. -/
theorem bijective_companion_sub_id_iff {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) :
    Function.Bijective
      ((companion (d + 1) p).mulVecLin -
        LinearMap.id (R := R) (M := Fin (d + 1) → R)) ↔ IsUnit (p.eval 1) :=
  bijective_companion_sub_id_iff_of_coeff (coeff_of_monic_degree_eq hp hdeg) hdeg.le

end CoinvariantCommRing

/-! ### Integral scalar-extension jump criterion -/

section BaseChange

/-- Standard coordinate tensor equivalence `TensorProduct.piScalarRight ℤ R R (Fin n)` intertwines
`(companion n p).mulVecLin.baseChange R` with
`(companion n (p.map (Int.castRingHom R))).mulVecLin`. -/
theorem piScalarRight_comp_baseChange_companion (R : Type*) [CommRing R] (n : ℕ) (p : ℤ[X]) :
    (TensorProduct.piScalarRight ℤ R R (Fin n)).toLinearMap ∘ₗ
        (companion n p).mulVecLin.baseChange R =
      (companion n (p.map (Int.castRingHom R))).mulVecLin ∘ₗ
        (TensorProduct.piScalarRight ℤ R R (Fin n)).toLinearMap := by
  simpa only [algebraMap_int_eq, companion_map] using
    piScalarRight_comp_baseChange_mulVecLin (S := R) (companion n p)

/-- Over `ℤ`, a monic polynomial $p \in \mathbb{Z}[X]$ of degree $d + 1$ with `p.eval 1 ≠ 0` has
trivial integral fixed lattice under `(companion (d + 1) p).mulVecLin`. -/
theorem fixedSubmodule_companion_int_eq_bot {d : ℕ} {p : ℤ[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (heval : p.eval 1 ≠ 0) :
    (companion (d + 1) p).mulVecLin.fixedSubmodule = ⊥ := by
  rw [fixedSubmodule_companion_eq_bot_iff hp hdeg]
  exact fun _ ha ↦ (mul_eq_zero.mp ha).resolve_left heval

/-- For monic $p \in \mathbb{Z}[X]$ of degree $d + 1$ with `p.eval 1 ≠ 0` and any commutative ring
`R`, `((companion (d + 1) p).mulVecLin).fixedSubmoduleBaseChange R` is surjective iff `R` has no
nonzero `p.eval 1`-torsion. -/
theorem surjective_fixedSubmoduleBaseChange_companion_iff (R : Type*) [CommRing R] {d : ℕ}
    {p : ℤ[X]} (hp : p.Monic) (hdeg : p.degree = (d + 1 : ℕ)) (heval : p.eval 1 ≠ 0) :
    Function.Surjective ((companion (d + 1) p).mulVecLin.fixedSubmoduleBaseChange R) ↔
      ∀ a : R, (↑(p.eval 1) : R) * a = 0 → a = 0 := by
  have hcR : (p.map (Int.castRingHom R)).coeff (d + 1) = 1 := by
    rw [Polynomial.coeff_map, coeff_of_monic_degree_eq hp hdeg, map_one]
  have hleR : (p.map (Int.castRingHom R)).degree ≤ (d + 1 : ℕ) :=
    Polynomial.degree_map_le.trans hdeg.le
  have hevalR : (p.map (Int.castRingHom R)).eval 1 = (↑(p.eval 1) : R) := by
    simpa only [Int.cast_one, Int.coe_castRingHom] using
      Polynomial.eval_intCast_map (Int.castRingHom R) p (1 : ℤ)
  rw [← hevalR, ← fixedSubmodule_companion_eq_bot_iff_of_coeff hcR hleR,
    ← Submodule.subsingleton_iff_eq_bot]
  let e := (TensorProduct.piScalarRight ℤ R R (Fin (d + 1))).fixedSubmoduleCongr
    (piScalarRight_comp_baseChange_companion R (d + 1) p)
  have : Subsingleton (companion (d + 1) p).mulVecLin.fixedSubmodule :=
    Submodule.subsingleton_iff_eq_bot.mpr (fixedSubmodule_companion_int_eq_bot hp hdeg heval)
  refine ⟨fun hs ↦ (e.surjective.comp hs).subsingleton, fun _ ↦ ?_⟩
  have : Subsingleton ((companion (d + 1) p).mulVecLin.baseChange R).fixedSubmodule :=
    e.injective.subsingleton
  exact Function.surjective_to_subsingleton _

end BaseChange

/-! ### Cyclotomic helper bounds and the rank-two order-three Cartan bridge -/

private lemma cyclotomic_coeff_of_totient_eq (R : Type*) [CommRing R] {m n : ℕ}
    (hφ : Nat.totient m = n) :
    (Polynomial.cyclotomic m R).coeff n = 1 := by
  have hdegZ : (Polynomial.cyclotomic m ℤ).degree = (n : ℕ) := by
    rw [Polynomial.degree_cyclotomic, hφ]
  have hcZ : (Polynomial.cyclotomic m ℤ).coeff n = 1 :=
    coeff_of_monic_degree_eq (Polynomial.cyclotomic.monic m ℤ) hdegZ
  rw [← Polynomial.map_cyclotomic_int m R, Polynomial.coeff_map, hcZ, map_one]

private lemma cyclotomic_degree_le_of_totient_eq (R : Type*) [CommRing R] {m n : ℕ}
    (hφ : Nat.totient m = n) :
    (Polynomial.cyclotomic m R).degree ≤ (n : ℕ) := by
  have hdegZ : (Polynomial.cyclotomic m ℤ).degree = (n : ℕ) := by
    rw [Polynomial.degree_cyclotomic, hφ]
  rw [← Polynomial.map_cyclotomic_int m R]
  exact Polynomial.degree_map_le.trans hdegZ.le

section OrderThreeBridge

/-- Over any commutative ring `R`, `companion 2 (Polynomial.cyclotomic 3 R)` coincides with
`TauCeti.OrderThreeCartan.matrix R`. -/
theorem companion_cyclotomic_three_eq_orderThreeCartan_matrix (R : Type*) [CommRing R] :
    companion 2 (Polynomial.cyclotomic 3 R) = TauCeti.OrderThreeCartan.matrix R := by
  have hpoly : Polynomial.cyclotomic 3 R = X ^ 2 - C (-1 : R) * X + C 1 := by
    rw [Polynomial.cyclotomic_three, map_neg, map_one]; ring
  rw [hpoly, companion_two_eq_companionFinTwo, TauCeti.companionFinTwo_def]

/-- The underlying `R`-linear map of `TauCeti.OrderThreeCartan.automorphism R` coincides with
`(companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin`. -/
theorem toLinearMap_orderThreeCartan_automorphism (R : Type*) [CommRing R] :
    (TauCeti.OrderThreeCartan.automorphism R).toLinearMap =
      (companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin := by
  rw [companion_cyclotomic_three_eq_orderThreeCartan_matrix,
    ← toLin'_toMatrix' (TauCeti.OrderThreeCartan.automorphism R).toLinearMap,
    TauCeti.OrderThreeCartan.toMatrix'_automorphism]
  rfl

/-- Over any commutative ring `R`, the fixed submodule of
`(companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin` equals that of
`TauCeti.OrderThreeCartan.automorphism R`. -/
theorem fixedSubmodule_companion_cyclotomic_three_eq (R : Type*) [CommRing R] :
    (companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin.fixedSubmodule =
      (TauCeti.OrderThreeCartan.automorphism R).toLinearMap.fixedSubmodule := by
  rw [toLinearMap_orderThreeCartan_automorphism]

private noncomputable def cyclotomicThreeCoinvariantEquiv (R : Type*) [CommRing R] :
    ((Fin 2 → R) ⧸
      LinearMap.range
        ((companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin - LinearMap.id)) ≃ₗ[R]
      QuotSMulTop ((Polynomial.cyclotomic 3 R).eval 1) R :=
  companionCoinvariantEquivOfCoeff
    (cyclotomic_coeff_of_totient_eq R (m := 3) (n := 2) (by decide))
    (cyclotomic_degree_le_of_totient_eq R (m := 3) (n := 2) (by decide))

/-- Canonical `R`-linear isomorphism from the coinvariant quotient of
`TauCeti.OrderThreeCartan.automorphism R` onto `QuotSMulTop (3 : R) R`, induced by coordinate
summation with inverse `Submodule.Quotient.mk r ↦ Submodule.Quotient.mk (Pi.single 0 r)`. -/
noncomputable def orderThreeCartanCoinvariantEquiv (R : Type*) [CommRing R] :
    ((Fin 2 → R) ⧸
      LinearMap.range ((TauCeti.OrderThreeCartan.automorphism R).toLinearMap - LinearMap.id)) ≃ₗ[R]
      QuotSMulTop (3 : R) R :=
  have hrange :
      LinearMap.range ((TauCeti.OrderThreeCartan.automorphism R).toLinearMap - LinearMap.id) =
      LinearMap.range
        ((companion 2 (Polynomial.cyclotomic 3 R)).mulVecLin - LinearMap.id) := by
    rw [toLinearMap_orderThreeCartan_automorphism]
  have heval : (Polynomial.cyclotomic 3 R).eval 1 • (⊤ : Submodule R R) =
      (3 : R) • (⊤ : Submodule R R) := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Polynomial.eval_one_cyclotomic_prime (R := R) (p := 3), Nat.cast_ofNat]
  Submodule.quotEquivOfEq _ _ hrange ≪≫ₗ
    cyclotomicThreeCoinvariantEquiv R ≪≫ₗ
    Submodule.quotEquivOfEq _ _ heval

/-- Evaluation of `orderThreeCartanCoinvariantEquiv` on a quotient class
`Submodule.Quotient.mk y`. -/
@[simp, grind =]
theorem orderThreeCartanCoinvariantEquiv_mk (R : Type*) [CommRing R] (y : Fin 2 → R) :
    orderThreeCartanCoinvariantEquiv R (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk (companionCoinvariantEval 1 y) : QuotSMulTop (3 : R) R) := by
  rfl

/-- Evaluation of `(orderThreeCartanCoinvariantEquiv R).symm` on `Ideal.Quotient.mk _ r`. -/
@[simp, grind =]
theorem orderThreeCartanCoinvariantEquiv_symm_mk (R : Type*) [CommRing R] (r : R) :
    (orderThreeCartanCoinvariantEquiv R).symm (Ideal.Quotient.mk ((3 : R) • ⊤) r) =
      Submodule.Quotient.mk (Pi.single 0 r) := by
  rfl

end OrderThreeBridge

/-! ### Prime-power cyclotomic companion actions -/

section CyclotomicPrimePow

/-- `R`-linear isomorphism from the fixed submodule of
`companion (d + 1) (Polynomial.cyclotomic (p ^ (k + 1)) R)` ($\varphi(p^{k + 1}) = d + 1$) onto
`Submodule.torsionBy R R (p : R)` over any commutative ring `R`. -/
noncomputable def cyclotomicPrimePowFixedEquiv (R : Type*) [CommRing R] {p d : ℕ} [Fact p.Prime]
    (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) :
    (companion (d + 1) (Polynomial.cyclotomic (p ^ (k + 1)) R)).mulVecLin.fixedSubmodule ≃ₗ[R]
      Submodule.torsionBy R R (p : R) :=
  companionFixedEquivOfCoeff
    (cyclotomic_coeff_of_totient_eq R hφ)
    (cyclotomic_degree_le_of_totient_eq R hφ) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by rw [Polynomial.eval_one_cyclotomic_prime_pow])

/-- The forward map of `cyclotomicPrimePowFixedEquiv` evaluates a fixed vector at `Fin.last d`. -/
@[simp, grind =]
theorem coe_cyclotomicPrimePowFixedEquiv_apply (R : Type*) [CommRing R] {p d : ℕ} [Fact p.Prime]
    (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1)
    (x : (companion (d + 1)
      (Polynomial.cyclotomic (p ^ (k + 1)) R)).mulVecLin.fixedSubmodule) :
    (cyclotomicPrimePowFixedEquiv R k hφ x : R) = x.1 (Fin.last d) := by
  rfl

/-- The inverse map of `cyclotomicPrimePowFixedEquiv` scales the tail weights
`companionTailWeight d (Polynomial.cyclotomic (p ^ (k + 1)) R)`. -/
@[simp, grind =]
theorem cyclotomicPrimePowFixedEquiv_symm_apply (R : Type*) [CommRing R] {p d : ℕ} [Fact p.Prime]
    (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1)
    (a : Submodule.torsionBy R R (p : R)) :
    ((cyclotomicPrimePowFixedEquiv R k hφ).symm a : Fin (d + 1) → R) =
      fun i ↦ companionTailWeight d (Polynomial.cyclotomic (p ^ (k + 1)) R) i * (a : R) := by
  rfl

/-- `R`-linear isomorphism from the coinvariant quotient of
`companion (d + 1) (Polynomial.cyclotomic (p ^ (k + 1)) R)` ($\varphi(p^{k + 1}) = d + 1$) onto
`QuotSMulTop (p : R) R` over any commutative ring `R`. -/
noncomputable def cyclotomicPrimePowCoinvariantEquiv (R : Type*) [CommRing R] {p d : ℕ}
    [Fact p.Prime] (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) :
    ((Fin (d + 1) → R) ⧸
      LinearMap.range
        ((companion (d + 1) (Polynomial.cyclotomic (p ^ (k + 1)) R)).mulVecLin -
          LinearMap.id)) ≃ₗ[R]
      QuotSMulTop (p : R) R :=
  companionCoinvariantEquivOfCoeff
    (cyclotomic_coeff_of_totient_eq R hφ)
    (cyclotomic_degree_le_of_totient_eq R hφ) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by rw [Polynomial.eval_one_cyclotomic_prime_pow])

/-- Evaluation of `cyclotomicPrimePowCoinvariantEquiv` on a quotient class
`Submodule.Quotient.mk y`. -/
@[simp, grind =]
theorem cyclotomicPrimePowCoinvariantEquiv_mk (R : Type*) [CommRing R] {p d : ℕ} [Fact p.Prime]
    (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) (y : Fin (d + 1) → R) :
    cyclotomicPrimePowCoinvariantEquiv R k hφ (Submodule.Quotient.mk y) =
      (Submodule.Quotient.mk (companionCoinvariantEval d y) : QuotSMulTop (p : R) R) := by
  rfl

/-- Evaluation of `(cyclotomicPrimePowCoinvariantEquiv R k hφ).symm` on
`Ideal.Quotient.mk _ r`. -/
@[simp, grind =]
theorem cyclotomicPrimePowCoinvariantEquiv_symm_mk (R : Type*) [CommRing R] {p d : ℕ}
    [Fact p.Prime] (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) (r : R) :
    (cyclotomicPrimePowCoinvariantEquiv R k hφ).symm (Ideal.Quotient.mk ((p : R) • ⊤) r) =
      Submodule.Quotient.mk (Pi.single 0 r) := by
  rfl

/-- For prime `p`, `k : ℕ` with $\varphi(p^{k + 1}) = d + 1$, and any commutative ring `R`, the
integral scalar-extension comparison for `companion (d + 1) (Polynomial.cyclotomic (p ^ (k + 1)) ℤ)`
is surjective over `R` iff `R` has no nonzero `p`-torsion. -/
theorem surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_iff (R : Type*) [CommRing R]
    {p d : ℕ} [Fact p.Prime] (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) :
    Function.Surjective
      ((companion (d + 1)
        (Polynomial.cyclotomic (p ^ (k + 1)) ℤ)).mulVecLin.fixedSubmoduleBaseChange R) ↔
      ∀ a : R, (p : R) * a = 0 → a = 0 := by
  have hdeg : (Polynomial.cyclotomic (p ^ (k + 1)) ℤ).degree = (d + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic, hφ]
  have hp0 : ((Polynomial.cyclotomic (p ^ (k + 1)) ℤ).eval 1 : ℤ) ≠ 0 := by
    rw [Polynomial.eval_one_cyclotomic_prime_pow]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [surjective_fixedSubmoduleBaseChange_companion_iff R
    (Polynomial.cyclotomic.monic _ ℤ) hdeg hp0,
    Polynomial.eval_one_cyclotomic_prime_pow, Int.cast_natCast]

/-- Reduction modulo `p` creates nonzero modular fixed vectors for every prime-power cyclotomic
companion lattice: `fixedSubmoduleBaseChange (ZMod p)` fails to be surjective. -/
theorem not_surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_zmod
    {p d : ℕ} [Fact p.Prime] (k : ℕ) (hφ : Nat.totient (p ^ (k + 1)) = d + 1) :
    ¬ Function.Surjective
      ((companion (d + 1)
        (Polynomial.cyclotomic (p ^ (k + 1)) ℤ)).mulVecLin.fixedSubmoduleBaseChange (ZMod p)) := by
  rw [surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_iff (ZMod p) k hφ]
  exact fun h ↦ one_ne_zero (h 1 (by rw [CharP.cast_eq_zero, zero_mul]))

/-- Concrete rank-4 order-5 modular witness (`p = 5, k = 0`): on `Fin 4 → ZMod 5`,
`companionGL 3 (Polynomial.cyclotomic 5 (ZMod 5)) _` has exact multiplicative order `5`. -/
theorem orderOf_companionGL_cyclotomic_five_zmod :
    orderOf (companionGL 3 (Polynomial.cyclotomic 5 (ZMod 5))
      (isUnit_cyclotomic_coeff_zero (by decide))) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · ext : 1
    rw [Units.val_pow_eq_pow_val, Units.val_one, coe_companionGL]
    exact companion_cyclotomic_pow_eq_one (by decide) (by decide)
  · intro h
    have hmat : companion 4 (Polynomial.cyclotomic 5 (ZMod 5)) = 1 := by
      simpa only [Units.ext_iff, Units.val_one, coe_companionGL] using h
    have hent : companion 4 (Polynomial.cyclotomic 5 (ZMod 5)) (0 : Fin 3).succ
        (0 : Fin 3).castSucc =
        (1 : Matrix (Fin 4) (Fin 4) (ZMod 5)) (0 : Fin 3).succ (0 : Fin 3).castSucc := by
      rw [hmat]
    rw [companion_castSucc_apply, ite_eq_left rfl,
      one_apply_ne Fin.castSucc_lt_succ.ne.symm] at hent
    exact one_ne_zero hent

/-- Concrete rank-4 order-5 modular fixed-vector witness (`p = 5, k = 0`): `![4, 3, 2, 1]` in
`Fin 4 → ZMod 5` is fixed by `(companion 4 (Polynomial.cyclotomic 5 (ZMod 5))).mulVecLin`. -/
theorem mem_fixedSubmodule_companion_cyclotomic_five_zmod :
    (![4, 3, 2, 1] : Fin 4 → ZMod 5) ∈
      (companion 4 (Polynomial.cyclotomic 5 (ZMod 5))).mulVecLin.fixedSubmodule := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdeg : (Polynomial.cyclotomic 5 (ZMod 5)).degree = (3 + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic]; rfl
  rw [mem_fixedSubmodule_companion_iff (Polynomial.cyclotomic.monic 5 (ZMod 5)) hdeg]
  refine ⟨by rw [Polynomial.eval_one_cyclotomic_prime, CharP.cast_eq_zero, zero_mul], fun i ↦ ?_⟩
  have hcoeff : ∀ k < 5, (Polynomial.cyclotomic 5 (ZMod 5)).coeff k = 1 := fun k hk ↦ by
    rw [Polynomial.cyclotomic_prime (R := ZMod 5) (p := 5), finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single k (fun b _ hbk ↦ ite_eq_right hbk.symm)
      (fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem), ite_eq_left rfl]
  have hsum : companionTailWeight 3 (Polynomial.cyclotomic 5 (ZMod 5)) i =
      1 + ∑ _k ∈ Finset.Ioc i.1 3, (1 : ZMod 5) := by
    rw [companionTailWeight_def]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun k hk ↦
      hcoeff k (by rw [Finset.mem_Ioc] at hk; omega))
  rw [hsum]
  fin_cases i <;> decide

/-- Concrete rank-4 order-5 modular jump witness (`p = 5, k = 0`): the fixed submodule of
`(companion 4 (Polynomial.cyclotomic 5 (ZMod 5))).mulVecLin` on `Fin 4 → ZMod 5` is nontrivial. -/
theorem fixedSubmodule_companion_cyclotomic_five_zmod_ne_bot :
    (companion 4 (Polynomial.cyclotomic 5 (ZMod 5))).mulVecLin.fixedSubmodule ≠ ⊥ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hbot
  have hmem := mem_fixedSubmodule_companion_cyclotomic_five_zmod
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (by rw [show (1 : ZMod 5) = (![4, 3, 2, 1] : Fin 4 → ZMod 5) (Fin.last 3) from
    rfl, hmem, Pi.zero_apply])

/-- Concrete rank-4 order-5 scalar-extension non-surjectivity witness (`p = 5, k = 0`):
`((companion 4 (Polynomial.cyclotomic 5 ℤ)).mulVecLin).fixedSubmoduleBaseChange (ZMod 5)` is not
surjective. -/
theorem not_surjective_fixedSubmoduleBaseChange_cyclotomic_five :
    ¬ Function.Surjective
      ((companion 4 (Polynomial.cyclotomic 5 ℤ)).mulVecLin.fixedSubmoduleBaseChange (ZMod 5)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_surjective_fixedSubmoduleBaseChange_cyclotomic_prime_pow_zmod (p := 5) (d := 3) 0
    (by decide)

end CyclotomicPrimePow

/-! ### Composite non-prime-power cyclotomic rigidity -/

section CyclotomicComposite

/-- When $m$ is not a prime power (`∀ p, p.Prime → ∀ k, p ^ k ≠ m`) and $\varphi(m) = d + 1$,
`companion (d + 1) (Polynomial.cyclotomic m R)` has trivial fixed submodule over every commutative
ring `R`. -/
theorem fixedSubmodule_companion_cyclotomic_not_prime_pow_eq_bot (R : Type*) [CommRing R]
    {m d : ℕ} (hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m)
    (hφ : Nat.totient m = d + 1) :
    (companion (d + 1) (Polynomial.cyclotomic m R)).mulVecLin.fixedSubmodule = ⊥ := by
  rw [fixedSubmodule_companion_eq_bot_iff_of_coeff
    (cyclotomic_coeff_of_totient_eq R hφ) (cyclotomic_degree_le_of_totient_eq R hφ),
    Polynomial.eval_one_cyclotomic_not_prime_pow hnot]
  exact fun _ ha ↦ by rwa [one_mul] at ha

/-- When $m$ is not a prime power and $\varphi(m) = d + 1$, the coinvariant quotient of
`companion (d + 1) (Polynomial.cyclotomic m R)` is a subsingleton over every commutative ring
`R`. -/
theorem subsingleton_coinvariant_companion_cyclotomic_not_prime_pow (R : Type*) [CommRing R]
    {m d : ℕ} (hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m)
    (hφ : Nat.totient m = d + 1) :
    Subsingleton
      ((Fin (d + 1) → R) ⧸
        LinearMap.range
          ((companion (d + 1) (Polynomial.cyclotomic m R)).mulVecLin - LinearMap.id)) := by
  have e := companionCoinvariantEquivOfCoeff
    (cyclotomic_coeff_of_totient_eq R hφ) (cyclotomic_degree_le_of_totient_eq R hφ)
  rw [e.toEquiv.subsingleton_congr, Polynomial.eval_one_cyclotomic_not_prime_pow hnot]
  have htop := one_smul R (⊤ : Submodule R R)
  exact (Submodule.quotEquivOfEq _ _ htop).toEquiv.subsingleton_congr.mpr inferInstance

/-- When $m$ is not a prime power and $\varphi(m) = d + 1$,
`(companion (d + 1) (Polynomial.cyclotomic m R)).mulVecLin - LinearMap.id` is bijective on
`Fin (d + 1) → R` over every commutative ring `R`. -/
theorem bijective_companion_cyclotomic_sub_id_of_not_prime_pow (R : Type*) [CommRing R]
    {m d : ℕ} (hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m)
    (hφ : Nat.totient m = d + 1) :
    Function.Bijective
      ((companion (d + 1) (Polynomial.cyclotomic m R)).mulVecLin -
        LinearMap.id (R := R) (M := Fin (d + 1) → R)) := by
  rw [bijective_companion_sub_id_iff_of_coeff
    (cyclotomic_coeff_of_totient_eq R hφ) (cyclotomic_degree_le_of_totient_eq R hφ),
    Polynomial.eval_one_cyclotomic_not_prime_pow hnot]
  exact isUnit_one

/-- When $m$ is not a prime power and $\varphi(m) = d + 1$,
`((companion (d + 1) (Polynomial.cyclotomic m ℤ)).mulVecLin).fixedSubmoduleBaseChange R` is
bijective over every commutative ring `R`. -/
theorem bijective_fixedSubmoduleBaseChange_companion_cyclotomic_not_prime_pow
    (R : Type*) [CommRing R] {m d : ℕ}
    (hnot : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ m)
    (hφ : Nat.totient m = d + 1) :
    Function.Bijective
      ((companion (d + 1)
        (Polynomial.cyclotomic m ℤ)).mulVecLin.fixedSubmoduleBaseChange R) := by
  have : Subsingleton (companion (d + 1)
      (Polynomial.cyclotomic m ℤ)).mulVecLin.fixedSubmodule :=
    Submodule.subsingleton_iff_eq_bot.mpr
      (fixedSubmodule_companion_cyclotomic_not_prime_pow_eq_bot ℤ hnot hφ)
  have hdeg : (Polynomial.cyclotomic m ℤ).degree = (d + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic, hφ]
  have heval : (Polynomial.cyclotomic m ℤ).eval 1 = 1 :=
    Polynomial.eval_one_cyclotomic_not_prime_pow hnot
  refine ⟨Function.injective_of_subsingleton _, ?_⟩
  rw [surjective_fixedSubmoduleBaseChange_companion_iff R
    (Polynomial.cyclotomic.monic m ℤ) hdeg (by rw [heval]; exact one_ne_zero),
    heval, Int.cast_one]
  exact fun _ ha ↦ by rwa [one_mul] at ha

private lemma not_prime_pow_six : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ 6 := by
  intro p hp k hk
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (hk.symm ▸ (by decide : 2 ∣ 6)))
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow (hk.symm ▸ (by decide : 3 ∣ 6)))
  omega

/-- Concrete composite cyclotomic witness (`m = 6, d = 1`): in `GL (Fin 2) ℤ`,
`companionGL 1 (Polynomial.cyclotomic 6 ℤ) _` has exact multiplicative order `6`. -/
theorem orderOf_companionGL_cyclotomic_six :
    orderOf (companionGL 1 (Polynomial.cyclotomic 6 ℤ)
      (isUnit_cyclotomic_coeff_zero (by decide))) = 6 :=
  orderOf_companionGL_cyclotomic (by decide) (by decide) _

/-- Concrete composite cyclotomic rigidity witness (`m = 6, d = 1`): over every commutative ring
`R`, `companion 2 (Polynomial.cyclotomic 6 R)` has trivial fixed submodule. -/
theorem fixedSubmodule_companion_cyclotomic_six_eq_bot (R : Type*) [CommRing R] :
    (companion 2 (Polynomial.cyclotomic 6 R)).mulVecLin.fixedSubmodule = ⊥ :=
  fixedSubmodule_companion_cyclotomic_not_prime_pow_eq_bot R not_prime_pow_six (by decide)

/-- Concrete composite cyclotomic rigidity witness (`m = 6, d = 1`): over every commutative ring
`R`, `(companion 2 (Polynomial.cyclotomic 6 R)).mulVecLin - LinearMap.id` is bijective on
`Fin 2 → R`. -/
theorem bijective_companion_cyclotomic_six_sub_id (R : Type*) [CommRing R] :
    Function.Bijective
      ((companion 2 (Polynomial.cyclotomic 6 R)).mulVecLin -
        LinearMap.id (R := R) (M := Fin 2 → R)) :=
  bijective_companion_cyclotomic_sub_id_of_not_prime_pow R not_prime_pow_six (by decide)

/-- Concrete composite cyclotomic rigidity witness (`m = 6, d = 1`): over every commutative ring
`R`, `((companion 2 (Polynomial.cyclotomic 6 ℤ)).mulVecLin).fixedSubmoduleBaseChange R` is
bijective. -/
theorem bijective_fixedSubmoduleBaseChange_cyclotomic_six (R : Type*) [CommRing R] :
    Function.Bijective
      ((companion 2 (Polynomial.cyclotomic 6 ℤ)).mulVecLin.fixedSubmoduleBaseChange R) :=
  bijective_fixedSubmoduleBaseChange_companion_cyclotomic_not_prime_pow R not_prime_pow_six
    (by decide)

end CyclotomicComposite

end PaperLib.Matrix
