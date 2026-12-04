/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kolyvagin Derivative Operator Algebra and Euler-System Descent

This module develops the textbook algebra of cyclic group-ring norm elements and Kolyvagin
derivative operators, their exact telescoping identities, squarefree product derivatives on
commuting cyclic operators, exact comparison under cyclic generator changes, and Kolyvagin's
descent theorem producing Galois-invariant cohomology classes modulo `M` from norm-compatible
Euler families (K. Rubin, *Euler Systems*, Chapter IV §4.4; V. A. Kolyvagin, *Euler Systems*,
1990), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Cyclic norm & Kolyvagin derivative operators in any ring `R`**: defines
   `cyclicNormOp d σ = ∑ i ∈ Finset.range d, σ ^ i` and
   `kolyvaginDerivOp d σ = ∑ i ∈ Finset.range d, (i : R) * σ ^ i`. Proves general ring
   telescoping `(σ - 1) * D_d(σ) = ((d : R) - 1) * σ ^ d + 1 - N_d(σ)`, the exact cyclic
   Kolyvagin telescoping identities `(σ - 1) * D_d(σ) = d - N_d(σ)` and
   `D_d(σ) * (σ - 1) = d - N_d(σ)` whenever `σ ^ d = 1`, arbitrary-power telescoping
   `(σ ^ k - 1) * D_d(σ) = d * N_k(σ) - k * N_d(σ)`, norm-squared and derivative-norm products,
   and the exact integral generator-change law
   `u * D_d(σ ^ u) = D_d(σ) + d * ∑ j < d, ⌊u * j / d⌋ * σ ^ (u * j)` for `Nat.Coprime u d`,
   yielding exact scalar scaling `D_d(σ ^ u) = v * D_d(σ)` modulo any `M ∣ d` with
   `u * v ≡ 1 [MOD d]`.
2. **Integral & modular group-ring and endomorphism realizations**: specializes `cyclicNormOp`
   and `kolyvaginDerivOp` to `MonoidAlgebra R G` (`groupRingNorm`, `groupRingDeriv`), proves
   augmentation formulas, coefficient reduction `ℤ[G] →+* (ZMod M)[G]`, and `Module.End R A`
   operator actions.
3. **Squarefree product derivatives `D_S = ∏_{ℓ ∈ S} D_ℓ`**: defines `prodKolyvaginDeriv` on
   finite sets of commuting cyclic operators and `squarefreeKolyvaginDeriv n` on `n.primeFactors`,
   proves multiplicativity for coprime indices, exact single-prime product telescoping
   `(σ_ℓ - 1) * D_S = d_ℓ * D_{S \ {ℓ}} - N_ℓ * D_{S \ {ℓ}}`, permutation invariance in
   noncommutative rings for pairwise commuting operators (`listKolyvaginDeriv_perm`), and
   product generator-change covariance modulo `M`.
4. **Euler-system norm compatibility & Kolyvagin descent to `G_n`-fixed classes**: defines
   `EulerNormFamily` encoding cyclic generators `σ_ℓ` of order `d_ℓ`, Euler factors `P_ℓ`, lower-
   level invariance, and norm compatibility `N_ℓ • c(T) = P_ℓ • c(T \ {ℓ})`. Proves exact
   integral derivative telescoping, direct `G_T`-invariance modulo `M` whenever `M ∣ d_ℓ` and
   `M ∣ P_ℓ`, and the full inductive polynomial-Euler-factor descent theorem (Rubin Ch. IV
   §4.4, Lemma 4.4.2) requiring only `M ∣ f_ℓ(1)` with `P_ℓ = f_ℓ(Fr_ℓ)` where `Fr_ℓ` fixes
   `G_S`-invariant classes, plus canonical generator-change covariance of derived classes in
   `A / M A`.
5. **Closed `0`-binder realizations and sharp counterexamples**: verifies explicit `d = 2, 3, 4,
   5, 6` cyclic group rings, the product `ℤ/3 × ℤ/5`, concrete mod-`3` and polynomial-Euler-factor
   mod-`5` descents, and three sharp counterexamples proving necessity of `M ∣ d_ℓ`, Euler norm
   compatibility, and commutativity of distinct-prime operators.

## Main definitions

* `cyclicNormOp`, `kolyvaginDerivOp`, `groupRingNorm`, `groupRingDeriv`,
  `groupRingAugmentation`, `groupRingModRed`, `endCyclicNorm`, `endKolyvaginDeriv`,
  `prodCyclicNorm`, `prodKolyvaginDeriv`, `squarefreeKolyvaginDeriv`, `listKolyvaginDeriv`,
  `modSubmodule`, `fixedSubmodule`, `EulerNormFamily`, `EulerNormFamily.derivClass`,
  `EulerNormFamily.derivClassMod`, `cyclicGen`.

## Main results

* `sub_one_mul_kolyvaginDerivOp_general`, `sub_one_mul_kolyvaginDerivOp`,
  `kolyvaginDerivOp_mul_sub_one`, `pow_sub_one_mul_kolyvaginDerivOp`,
  `kolyvaginDerivOp_mul_cyclicNormOp`, `cyclicNormOp_pow_of_coprime`,
  `kolyvaginDerivOp_pow_exact`, `kolyvaginDerivOp_pow_mod_eq`,
  `kolyvaginDerivOp_pow_eq_mul_of_mod`, `kolyvaginDerivOp_add_inv`,
  `sub_one_mul_prodKolyvaginDeriv`, `squarefreeKolyvaginDeriv_mul_of_coprime`,
  `sub_one_mul_squarefreeKolyvaginDeriv`, `listKolyvaginDeriv_perm`,
  `EulerNormFamily.sub_one_smul_derivClass`, `EulerNormFamily.derivClassMod_fixed_of_dvd`,
  `EulerNormFamily.derivClassMod_fixed_of_poly_eulerFactor`,
  `EulerNormFamily.derivClassMod_fixed_of_frob_in_group`,
  `EulerNormFamily.derivClassMod_changeGen`, `cyclic_telescoping_d2_d3_d4_d5_d6`,
  `prodCyclic_z3_z5_telescoping_and_commutativity`, `kolyvaginDescent_mod3_concrete`,
  `kolyvaginDescent_mod5_poly_eulerFactor_concrete`, `counterexample_modulus_not_dividing_order`,
  `counterexample_missing_norm_compatibility`, `counterexample_noncommuting_operators`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), Chapter IV §4.4, ISBN 978-0-691-05076-8.
* V. A. Kolyvagin, "Euler systems", in *The Grothendieck Festschrift*, Vol. II, Progr. Math.
  **87**, Birkhäuser Boston (1990), pp. 435–483, ISBN 0-8176-3428-2.

## Tags

Euler system, Kolyvagin derivative, group ring, cyclic norm, telescoping identity, Galois descent
-/

public section

open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.RubinEulerSystem

/-! ### 1. Cyclic Norm and Kolyvagin Derivative Operators in Arbitrary Rings -/

section CyclicSemiringOperators

variable {R S : Type*} [Semiring R] [Semiring S]

/-- **Cyclic norm operator** `N_d(σ) = ∑_{i=0}^{d-1} σ ^ i` in an arbitrary semiring `R`. -/
@[expose] def cyclicNormOp (d : ℕ) (σ : R) : R :=
  ∑ i ∈ Finset.range d, σ ^ i

/-- The cyclic norm operator of order `0` is `0`. -/
@[simp] theorem cyclicNormOp_zero (σ : R) : cyclicNormOp 0 σ = 0 := by simp [cyclicNormOp]

/-- The cyclic norm operator of order `1` is `1`. -/
@[simp] theorem cyclicNormOp_one (σ : R) : cyclicNormOp 1 σ = 1 := by simp [cyclicNormOp]

/-- The cyclic norm operator of order `2` is `1 + σ`. -/
theorem cyclicNormOp_two (σ : R) : cyclicNormOp 2 σ = 1 + σ := by
  simp [cyclicNormOp, Finset.sum_range_succ]

/-- Recursive step `N_{d+1}(σ) = N_d(σ) + σ ^ d`. -/
theorem cyclicNormOp_succ (d : ℕ) (σ : R) : cyclicNormOp (d + 1) σ = cyclicNormOp d σ + σ ^ d := by
  simp [cyclicNormOp, Finset.sum_range_succ]

/-- The cyclic norm of the identity element is `(d : R)`. -/
@[simp] theorem cyclicNormOp_one_elem (d : ℕ) : cyclicNormOp d (1 : R) = (d : R) := by
  simp [cyclicNormOp]

/-- Any ring homomorphism preserves `cyclicNormOp`. -/
theorem map_cyclicNormOp (f : R →+* S) (d : ℕ) (σ : R) :
    f (cyclicNormOp d σ) = cyclicNormOp d (f σ) := by
  simp [cyclicNormOp, map_sum, map_pow]

/-- Any element `σ` commutes with `cyclicNormOp d σ`. -/
theorem commute_self_cyclicNormOp (d : ℕ) (σ : R) : Commute σ (cyclicNormOp d σ) := by
  unfold cyclicNormOp
  exact Commute.sum_right _ _ _ fun i _ ↦ Commute.pow_right (Commute.refl σ) i

/-- `cyclicNormOp d₁ σ` commutes with `cyclicNormOp d₂ τ` whenever `σ` and `τ` commute. -/
theorem commute_cyclicNormOp_of_commute {σ τ : R} (h : Commute σ τ) (d₁ d₂ : ℕ) :
    Commute (cyclicNormOp d₁ σ) (cyclicNormOp d₂ τ) := by
  unfold cyclicNormOp
  exact Commute.sum_left _ _ _ fun i _ ↦
    Commute.sum_right _ _ _ fun j _ ↦ (h.pow_left i).pow_right j

/-- Helper: when `σ ^ d = 1`, `σ ^ n = σ ^ (n % d)` for all `n : ℕ`. -/
private theorem pow_eq_pow_mod_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (n : ℕ) :
    σ ^ n = σ ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hσ, one_pow, one_mul]

/-- Helper bijection on `Finset.range d`: `j ↦ (u * j) % d` when `Nat.Coprime u d`. -/
private theorem sum_range_mul_mod_of_coprime {α : Type*} [AddCommMonoid α] {d u : ℕ}
    (hud : Nat.Coprime u d) (f : ℕ → α) :
    ∑ j ∈ Finset.range d, f ((u * j) % d) = ∑ i ∈ Finset.range d, f i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have : NeZero d := ⟨hd.ne'⟩
    refine Finset.sum_bij (fun j _ ↦ (u * j) % d) (fun _ _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hd))
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · have hcancel : j₁ ≡ j₂ [MOD d] := Nat.ModEq.cancel_left_of_coprime hud.symm hEq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] at hcancel
    · let uinv : ZMod d := (ZMod.unitOfCoprime u hud)⁻¹
      refine ⟨(uinv * (i : ZMod d)).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      have hz : ((u * (uinv * (i : ZMod d)).val : ℕ) : ZMod d) = (i : ZMod d) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
        have huinv : (u : ZMod d) * uinv = 1 := Units.mul_inv (ZMod.unitOfCoprime u hud)
        rw [huinv, one_mul]
      have hval := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)] at hval

/-- **Generator-change invariance of the cyclic norm**: whenever `σ ^ d = 1` and
`Nat.Coprime u d`, `N_d(σ ^ u) = N_d(σ)`. -/
theorem cyclicNormOp_pow_of_coprime {d u : ℕ} {σ : R} (hσ : σ ^ d = 1) (hud : Nat.Coprime u d) :
    cyclicNormOp d (σ ^ u) = cyclicNormOp d σ := by
  simp only [cyclicNormOp, ← pow_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ pow_eq_pow_mod_of_pow_eq_one hσ (u * j)]
  exact sum_range_mul_mod_of_coprime hud (fun i ↦ σ ^ i)

end CyclicSemiringOperators

section CyclicRingOperators

variable {R S : Type*} [Ring R] [Ring S]

/-- **Kolyvagin derivative operator** `D_d(σ) = ∑_{i=0}^{d-1} i · σ ^ i` in any ring `R`. -/
@[expose] def kolyvaginDerivOp (d : ℕ) (σ : R) : R :=
  ∑ i ∈ Finset.range d, (i : R) * σ ^ i

/-- The Kolyvagin derivative operator of order `0` is `0`. -/
@[simp] theorem kolyvaginDerivOp_zero (σ : R) : kolyvaginDerivOp 0 σ = 0 := by
  simp [kolyvaginDerivOp]

/-- The Kolyvagin derivative operator of order `1` is `0`. -/
@[simp] theorem kolyvaginDerivOp_one (σ : R) : kolyvaginDerivOp 1 σ = 0 := by
  simp [kolyvaginDerivOp]

/-- The Kolyvagin derivative operator of order `2` is `σ`. -/
theorem kolyvaginDerivOp_two (σ : R) : kolyvaginDerivOp 2 σ = σ := by
  simp [kolyvaginDerivOp, Finset.sum_range_succ]

/-- Recursive step `D_{d+1}(σ) = D_d(σ) + d · σ ^ d`. -/
theorem kolyvaginDerivOp_succ (d : ℕ) (σ : R) :
    kolyvaginDerivOp (d + 1) σ = kolyvaginDerivOp d σ + (d : R) * σ ^ d := by
  simp [kolyvaginDerivOp, Finset.sum_range_succ]

/-- The Kolyvagin derivative at `σ = 1` evaluates to the triangular number `d * (d - 1) / 2`. -/
theorem kolyvaginDerivOp_one_elem (d : ℕ) :
    kolyvaginDerivOp d (1 : R) = ((d * (d - 1) / 2 : ℕ) : R) := by
  rw [kolyvaginDerivOp]
  simp only [one_pow, mul_one]
  rw [← Nat.cast_sum, Finset.sum_range_id]

/-- Any ring homomorphism preserves `kolyvaginDerivOp`. -/
theorem map_kolyvaginDerivOp (f : R →+* S) (d : ℕ) (σ : R) :
    f (kolyvaginDerivOp d σ) = kolyvaginDerivOp d (f σ) := by
  simp [kolyvaginDerivOp, map_sum, map_mul, map_pow]

/-- Any element `σ` commutes with `kolyvaginDerivOp d σ`. -/
theorem commute_self_kolyvaginDerivOp (d : ℕ) (σ : R) : Commute σ (kolyvaginDerivOp d σ) := by
  unfold kolyvaginDerivOp
  exact Commute.sum_right _ _ _ fun i _ ↦
    (Nat.cast_commute i σ).symm.mul_right (Commute.pow_right (Commute.refl σ) i)

/-- `kolyvaginDerivOp d₁ σ` commutes with `kolyvaginDerivOp d₂ τ` whenever `σ` and `τ` commute. -/
theorem commute_kolyvaginDerivOp_of_commute {σ τ : R} (h : Commute σ τ) (d₁ d₂ : ℕ) :
    Commute (kolyvaginDerivOp d₁ σ) (kolyvaginDerivOp d₂ τ) := by
  unfold kolyvaginDerivOp
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  exact (Nat.cast_commute i _).mul_left
    ((Nat.cast_commute j (σ ^ i)).symm.mul_right ((h.pow_left i).pow_right j))

/-- `kolyvaginDerivOp d₁ σ` commutes with `cyclicNormOp d₂ τ` whenever `σ` and `τ` commute. -/
theorem commute_kolyvaginDerivOp_cyclicNormOp_of_commute {σ τ : R} (h : Commute σ τ) (d₁ d₂ : ℕ) :
    Commute (kolyvaginDerivOp d₁ σ) (cyclicNormOp d₂ τ) := by
  unfold kolyvaginDerivOp cyclicNormOp
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    (Nat.cast_commute i (τ ^ j)).mul_left ((h.pow_left i).pow_right j)

/-- `cyclicNormOp d₁ σ` and `kolyvaginDerivOp d₂ σ` commute for any `σ : R`. -/
theorem commute_cyclicNormOp_kolyvaginDerivOp (d₁ d₂ : ℕ) (σ : R) :
    Commute (cyclicNormOp d₁ σ) (kolyvaginDerivOp d₂ σ) :=
  (commute_kolyvaginDerivOp_cyclicNormOp_of_commute (Commute.refl σ) d₂ d₁).symm

/-- Left telescoping identity for the cyclic norm operator: `(σ - 1) * N_d(σ) = σ ^ d - 1`. -/
theorem sub_one_mul_cyclicNormOp (d : ℕ) (σ : R) : (σ - 1) * cyclicNormOp d σ = σ ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [cyclicNormOp_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel

/-- Right telescoping identity for the cyclic norm operator: `N_d(σ) * (σ - 1) = σ ^ d - 1`. -/
theorem cyclicNormOp_mul_sub_one (d : ℕ) (σ : R) : cyclicNormOp d σ * (σ - 1) = σ ^ d - 1 := by
  rw [← ((commute_self_cyclicNormOp d σ).sub_left (Commute.one_left _)).eq,
    sub_one_mul_cyclicNormOp]

/-- When `σ ^ d = 1`, `σ` fixes `cyclicNormOp d σ` on the left. -/
theorem mul_cyclicNormOp_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    σ * cyclicNormOp d σ = cyclicNormOp d σ := by
  have h := sub_one_mul_cyclicNormOp d σ
  rw [hσ, sub_self, sub_mul, one_mul] at h
  exact sub_eq_zero.mp h

/-- When `σ ^ d = 1`, `σ` fixes `cyclicNormOp d σ` on the right. -/
theorem cyclicNormOp_mul_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    cyclicNormOp d σ * σ = cyclicNormOp d σ := by
  rw [← (commute_self_cyclicNormOp d σ).eq, mul_cyclicNormOp_of_pow_eq_one hσ]

/-- When `σ ^ d = 1`, every power `σ ^ k` fixes `cyclicNormOp d σ` on the left. -/
theorem pow_mul_cyclicNormOp_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (k : ℕ) :
    σ ^ k * cyclicNormOp d σ = cyclicNormOp d σ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, mul_cyclicNormOp_of_pow_eq_one hσ]

/-- When `σ ^ d = 1`, every power `σ ^ k` fixes `cyclicNormOp d σ` on the right. -/
theorem cyclicNormOp_mul_pow_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (k : ℕ) :
    cyclicNormOp d σ * σ ^ k = cyclicNormOp d σ := by
  rw [← ((commute_self_cyclicNormOp d σ).pow_left k).eq, pow_mul_cyclicNormOp_of_pow_eq_one hσ]

/-- When `σ ^ d = 1`, `N_k(σ) * N_d(σ) = k * N_d(σ)` for all `k : ℕ`. -/
theorem cyclicNormOp_mul_cyclicNormOp_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (k : ℕ) :
    cyclicNormOp k σ * cyclicNormOp d σ = (k : R) * cyclicNormOp d σ := by
  rw [cyclicNormOp, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ pow_mul_cyclicNormOp_of_pow_eq_one hσ i,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- When `σ ^ d = 1`, the cyclic norm satisfies `N_d(σ) ^ 2 = d * N_d(σ)`. -/
theorem cyclicNormOp_mul_self_of_pow_eq_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    cyclicNormOp d σ * cyclicNormOp d σ = (d : R) * cyclicNormOp d σ :=
  cyclicNormOp_mul_cyclicNormOp_of_pow_eq_one hσ d

/-- **Unconditional Kolyvagin telescoping identity (left)**: in any ring `R`, without assuming
`σ ^ d = 1`, `(σ - 1) * D_d(σ) = ((d : R) - 1) * σ ^ d + 1 - N_d(σ)`. -/
theorem sub_one_mul_kolyvaginDerivOp_general (d : ℕ) (σ : R) :
    (σ - 1) * kolyvaginDerivOp d σ = ((d : R) - 1) * σ ^ d + 1 - cyclicNormOp d σ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [kolyvaginDerivOp_succ, cyclicNormOp_succ, mul_add, ih]
    have hstep : (σ - 1) * ((d : R) * σ ^ d) = (d : R) * σ ^ (d + 1) - (d : R) * σ ^ d := by
      rw [sub_mul, one_mul, ← mul_assoc, (Nat.cast_commute d σ).symm.eq, mul_assoc, ← pow_succ']
    have h1 : ((d : R) - 1) * σ ^ d = (d : R) * σ ^ d - σ ^ d := by rw [sub_mul, one_mul]
    rw [hstep, Nat.cast_succ, add_sub_cancel_right, h1]
    abel

/-- **Unconditional Kolyvagin telescoping identity (right)**: in any ring `R`,
`D_d(σ) * (σ - 1) = ((d : R) - 1) * σ ^ d + 1 - N_d(σ)`. -/
theorem kolyvaginDerivOp_mul_sub_one_general (d : ℕ) (σ : R) :
    kolyvaginDerivOp d σ * (σ - 1) = ((d : R) - 1) * σ ^ d + 1 - cyclicNormOp d σ := by
  rw [← ((commute_self_kolyvaginDerivOp d σ).sub_left (Commute.one_left _)).eq,
    sub_one_mul_kolyvaginDerivOp_general]

/-- **Exact Kolyvagin telescoping identity (left)** (Rubin 2000, Ch. IV §4.4, Lemma 4.4.2):
whenever `σ ^ d = 1`, `(σ - 1) * D_d(σ) = d - N_d(σ)`. -/
theorem sub_one_mul_kolyvaginDerivOp {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    (σ - 1) * kolyvaginDerivOp d σ = (d : R) - cyclicNormOp d σ := by
  rw [sub_one_mul_kolyvaginDerivOp_general, hσ, mul_one, sub_add_cancel]

/-- **Exact Kolyvagin telescoping identity (right)**:
whenever `σ ^ d = 1`, `D_d(σ) * (σ - 1) = d - N_d(σ)`. -/
theorem kolyvaginDerivOp_mul_sub_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    kolyvaginDerivOp d σ * (σ - 1) = (d : R) - cyclicNormOp d σ := by
  rw [kolyvaginDerivOp_mul_sub_one_general, hσ, mul_one, sub_add_cancel]

/-- **Arbitrary-power Kolyvagin telescoping identity (left)**: whenever `σ ^ d = 1`, for every
`k : ℕ`, `(σ ^ k - 1) * D_d(σ) = d * N_k(σ) - k * N_d(σ)`. -/
theorem pow_sub_one_mul_kolyvaginDerivOp {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (k : ℕ) :
    (σ ^ k - 1) * kolyvaginDerivOp d σ =
      (d : R) * cyclicNormOp k σ - (k : R) * cyclicNormOp d σ := by
  rw [← cyclicNormOp_mul_sub_one k σ, mul_assoc, sub_one_mul_kolyvaginDerivOp hσ, mul_sub,
    (Nat.cast_commute d (cyclicNormOp k σ)).symm.eq,
    cyclicNormOp_mul_cyclicNormOp_of_pow_eq_one hσ k]

/-- **Arbitrary-power Kolyvagin telescoping identity (right)**: whenever `σ ^ d = 1`, for every
`k : ℕ`, `D_d(σ) * (σ ^ k - 1) = d * N_k(σ) - k * N_d(σ)`. -/
theorem kolyvaginDerivOp_mul_pow_sub_one {d : ℕ} {σ : R} (hσ : σ ^ d = 1) (k : ℕ) :
    kolyvaginDerivOp d σ * (σ ^ k - 1) =
      (d : R) * cyclicNormOp k σ - (k : R) * cyclicNormOp d σ := by
  rw [← (((commute_self_kolyvaginDerivOp d σ).pow_left k).sub_left (Commute.one_left _)).eq,
    pow_sub_one_mul_kolyvaginDerivOp hσ k]

/-- **Derivative-norm product identity**: whenever `σ ^ d = 1`,
`D_d(σ) * N_d(σ) = (d * (d - 1) / 2) * N_d(σ)`. -/
theorem kolyvaginDerivOp_mul_cyclicNormOp {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    kolyvaginDerivOp d σ * cyclicNormOp d σ =
      ((d * (d - 1) / 2 : ℕ) : R) * cyclicNormOp d σ := by
  rw [kolyvaginDerivOp, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, pow_mul_cyclicNormOp_of_pow_eq_one hσ i],
    ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id]

/-- Doubled derivative-norm product: `2 * (D_d(σ) * N_d(σ)) = d * (d - 1) * N_d(σ)`. -/
theorem two_mul_kolyvaginDerivOp_mul_cyclicNormOp {d : ℕ} {σ : R} (hσ : σ ^ d = 1) :
    (2 : R) * (kolyvaginDerivOp d σ * cyclicNormOp d σ) =
      (d : R) * ((d : R) - 1) * cyclicNormOp d σ := by
  rw [kolyvaginDerivOp_mul_cyclicNormOp hσ, ← mul_assoc, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
  cases d with
  | zero => simp
  | succ m => simp [Nat.cast_mul, Nat.cast_succ]

/-- **Exact integral generator-change law for Kolyvagin derivatives** (Rubin 2000, Ch. IV §4.4):
whenever `σ ^ d = 1` and `Nat.Coprime u d`,
`u * D_d(σ ^ u) = D_d(σ) + d * ∑ j ∈ range d, ⌊u * j / d⌋ * σ ^ (u * j)`. -/
theorem kolyvaginDerivOp_pow_exact {d u : ℕ} {σ : R} (hσ : σ ^ d = 1) (hud : Nat.Coprime u d) :
    (u : R) * kolyvaginDerivOp d (σ ^ u) =
      kolyvaginDerivOp d σ +
        (d : R) * ∑ j ∈ Finset.range d, ((u * j / d : ℕ) : R) * σ ^ (u * j) := by
  rw [kolyvaginDerivOp, Finset.mul_sum, Finset.mul_sum]
  have hsplit : ∀ j ∈ Finset.range d,
      (u : R) * ((j : R) * (σ ^ u) ^ j) =
        (((u * j) % d : ℕ) : R) * σ ^ ((u * j) % d) +
          (d : R) * (((u * j / d : ℕ) : R) * σ ^ (u * j)) := fun j _ ↦ by
    rw [← pow_mul, ← mul_assoc, ← Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
      ← pow_eq_pow_mod_of_pow_eq_one hσ (u * j), ← add_mul, ← Nat.cast_add, add_comm,
      Nat.div_add_mod (u * j) d]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  exact sum_range_mul_mod_of_coprime hud (fun i ↦ (i : R) * σ ^ i)

/-- **Generator-change scaling modulo `M ∣ d`**: in any ring `R` with `(M : R) = 0` and `M ∣ d`,
if `σ ^ d = 1` and `Nat.Coprime u d`, then `u * D_d(σ ^ u) = D_d(σ)`. -/
theorem kolyvaginDerivOp_pow_mod_eq {M d u : ℕ} {σ : R} (hM : (M : R) = 0)
    (hMd : M ∣ d) (hσ : σ ^ d = 1) (hud : Nat.Coprime u d) :
    (u : R) * kolyvaginDerivOp d (σ ^ u) = kolyvaginDerivOp d σ := by
  obtain ⟨q, rfl⟩ := hMd
  rw [kolyvaginDerivOp_pow_exact hσ hud, Nat.cast_mul, hM, zero_mul, zero_mul, add_zero]

/-- **Explicit inverse-generator scaling modulo `M ∣ d`**: if `(M : R) = 0`, `M ∣ d`, `σ ^ d = 1`,
`Nat.Coprime u d`, and `u * v ≡ 1 [MOD d]`, then `D_d(σ ^ u) = v * D_d(σ)`. -/
theorem kolyvaginDerivOp_pow_eq_mul_of_mod {M d u v : ℕ} {σ : R} (hM : (M : R) = 0)
    (hMd : M ∣ d) (hσ : σ ^ d = 1) (hud : Nat.Coprime u d) (huv : u * v ≡ 1 [MOD d]) :
    kolyvaginDerivOp d (σ ^ u) = (v : R) * kolyvaginDerivOp d σ := by
  have hcast : ((u * v : ℕ) : R) = 1 := by
    have hMuv : u * v ≡ 1 [MOD M] := huv.of_dvd hMd
    have hrem : ∀ n : ℕ, (n : R) = ((n % M : ℕ) : R) := fun n ↦ by
      conv_lhs => rw [← Nat.div_add_mod n M]
      rw [Nat.cast_add, Nat.cast_mul, hM, zero_mul, zero_add]
    rw [hrem (u * v), hMuv, ← hrem 1, Nat.cast_one]
  calc kolyvaginDerivOp d (σ ^ u)
      = ((u * v : ℕ) : R) * kolyvaginDerivOp d (σ ^ u) := by rw [hcast, one_mul]
    _ = (v : R) * ((u : R) * kolyvaginDerivOp d (σ ^ u)) := by
      rw [Nat.cast_mul, (Nat.cast_commute u (v : R)).eq, mul_assoc]
    _ = (v : R) * kolyvaginDerivOp d σ := by rw [kolyvaginDerivOp_pow_mod_eq hM hMd hσ hud]

/-- **Inverse-generator reflection identity**: for `0 < d` and `σ ^ d = 1`,
`D_d(σ) + D_d(σ ^ (d - 1)) = d * (N_d(σ) - 1)`. -/
theorem kolyvaginDerivOp_add_inv {d : ℕ} {σ : R} (hd : 0 < d) (hσ : σ ^ d = 1) :
    kolyvaginDerivOp d σ + kolyvaginDerivOp d (σ ^ (d - 1)) =
      (d : R) * (cyclicNormOp d σ - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  simp only [Nat.succ_sub_one, kolyvaginDerivOp, cyclicNormOp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
    pow_zero, Nat.cast_zero, zero_mul, add_zero, zero_mul, add_zero, add_sub_cancel_right]
  have hrev : ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : R) * (σ ^ m) ^ (i + 1) =
      ∑ i ∈ Finset.range m, ((m - i : ℕ) : R) * σ ^ (i + 1) := by
    refine Finset.sum_bij (fun i _ ↦ m - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨m - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun i hi ↦ ?_)
    have hi' : i < m := Finset.mem_range.mp hi
    rw [show m - (m - 1 - i) = i + 1 by omega]
    congr 1
    rw [← pow_mul, pow_eq_pow_mod_of_pow_eq_one hσ]
    have h1 : m * (i + 1) = m * i + m := by ring
    have h2 : (m + 1) * i = m * i + i := by ring
    rw [show m * (i + 1) = (m + 1) * i + (m - 1 - i + 1) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]
  rw [hrev, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < m := Finset.mem_range.mp hi
  rw [← add_mul, ← Nat.cast_add]
  congr 1
  exact congrArg (Nat.cast (R := R)) (by omega)

end CyclicRingOperators

/-! ### 2. Group-Ring (`MonoidAlgebra R G`) and Endomorphism (`Module.End R A`) Realizations -/

section GroupRingOperators

/-- Cyclic norm element `N_d(g) = ∑_{i=0}^{d-1} [g ^ i]` in the group/monoid ring `R[G]`. -/
@[expose] noncomputable def groupRingNorm (R : Type*) [Semiring R] {G : Type*} [Monoid G] (d : ℕ)
    (g : G) : MonoidAlgebra R G :=
  cyclicNormOp d (MonoidAlgebra.single g (1 : R))

/-- Kolyvagin derivative element `D_d(g) = ∑_{i=0}^{d-1} i · [g ^ i]` in `R[G]`. -/
@[expose] noncomputable def groupRingDeriv (R : Type*) [Ring R] {G : Type*} [Monoid G] (d : ℕ)
    (g : G) : MonoidAlgebra R G :=
  kolyvaginDerivOp d (MonoidAlgebra.single g (1 : R))

/-- Explicit basis expansion of `groupRingNorm R d g`. -/
theorem groupRingNorm_eq_sum_single (R : Type*) [Semiring R] {G : Type*} [Monoid G] (d : ℕ)
    (g : G) :
    groupRingNorm R d g = ∑ i ∈ Finset.range d, MonoidAlgebra.single (g ^ i) (1 : R) := by
  simp [groupRingNorm, cyclicNormOp, MonoidAlgebra.single_pow]

/-- Explicit basis expansion of `groupRingDeriv R d g`. -/
theorem groupRingDeriv_eq_sum_single (R : Type*) [Ring R] {G : Type*} [Monoid G] (d : ℕ) (g : G) :
    groupRingDeriv R d g = ∑ i ∈ Finset.range d, MonoidAlgebra.single (g ^ i) (i : R) := by
  simp only [groupRingDeriv, kolyvaginDerivOp, MonoidAlgebra.single_pow, one_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcast : (i : MonoidAlgebra R G) = MonoidAlgebra.single (1 : G) (i : R) := by
    rw [← map_natCast (MonoidAlgebra.singleOneRingHom (R := R) (M := G)) i]; rfl
  rw [hcast, MonoidAlgebra.single_mul_single, one_mul, mul_one]

/-- Exact left telescoping in `MonoidAlgebra R G` when `g ^ d = 1`. -/
theorem groupRingDeriv_telescope_left (R : Type*) [Ring R] {G : Type*} [Monoid G] {d : ℕ} {g : G}
    (hg : g ^ d = 1) :
    (MonoidAlgebra.single g (1 : R) - 1) * groupRingDeriv R d g =
      (d : MonoidAlgebra R G) - groupRingNorm R d g :=
  sub_one_mul_kolyvaginDerivOp (by rw [MonoidAlgebra.single_pow, hg, one_pow]; rfl)

/-- Exact right telescoping in `MonoidAlgebra R G` when `g ^ d = 1`. -/
theorem groupRingDeriv_telescope_right (R : Type*) [Ring R] {G : Type*} [Monoid G] {d : ℕ} {g : G}
    (hg : g ^ d = 1) :
    groupRingDeriv R d g * (MonoidAlgebra.single g (1 : R) - 1) =
      (d : MonoidAlgebra R G) - groupRingNorm R d g :=
  kolyvaginDerivOp_mul_sub_one (by rw [MonoidAlgebra.single_pow, hg, one_pow]; rfl)

/-- Augmentation algebra homomorphism `ε : R[G] →ₐ[R] R` sending every group element `g` to `1`. -/
@[expose] noncomputable def groupRingAugmentation (R : Type*) [CommSemiring R] {G : Type*}
    [Monoid G] : MonoidAlgebra R G →ₐ[R] R :=
  MonoidAlgebra.lift R R G (1 : G →* R)

/-- Augmentation of `groupRingNorm R d g` equals `(d : R)`. -/
theorem groupRingAugmentation_norm (R : Type*) [CommSemiring R] {G : Type*} [Monoid G] (d : ℕ)
    (g : G) : groupRingAugmentation R (groupRingNorm R d g) = (d : R) := by
  change (groupRingAugmentation R).toRingHom (cyclicNormOp d (MonoidAlgebra.single g (1 : R))) = _
  rw [map_cyclicNormOp, show (groupRingAugmentation R).toRingHom (MonoidAlgebra.single g 1) = 1 by
    simp [groupRingAugmentation], cyclicNormOp_one_elem]

/-- Augmentation of `groupRingDeriv R d g` equals `(d * (d - 1) / 2 : R)`. -/
theorem groupRingAugmentation_deriv (R : Type*) [CommRing R] {G : Type*} [Monoid G] (d : ℕ)
    (g : G) : groupRingAugmentation R (groupRingDeriv R d g) = ((d * (d - 1) / 2 : ℕ) : R) := by
  change (groupRingAugmentation R).toRingHom
      (kolyvaginDerivOp d (MonoidAlgebra.single g (1 : R))) = _
  rw [map_kolyvaginDerivOp, show (groupRingAugmentation R).toRingHom (MonoidAlgebra.single g 1) = 1
    by simp [groupRingAugmentation], kolyvaginDerivOp_one_elem]

/-- Coefficient reduction ring homomorphism `ℤ[G] →+* (ZMod M)[G]`. -/
@[expose] noncomputable def groupRingModRed (M : ℕ) {G : Type*} [Monoid G] :
    MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod M) G :=
  MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (R := ZMod M) (M := G)).comp (Int.castRingHom (ZMod M)))
    (MonoidAlgebra.of (ZMod M) G)
    (fun z g ↦ by
      change Commute (MonoidAlgebra.single (1 : G) (z : ZMod M))
        (MonoidAlgebra.single g (1 : ZMod M))
      simp [Commute, SemiconjBy, MonoidAlgebra.single_mul_single])

/-- Coefficient reduction sends `single g 1` to `single g 1`. -/
@[simp] theorem groupRingModRed_single_one (M : ℕ) {G : Type*} [Monoid G] (g : G) :
    groupRingModRed M (MonoidAlgebra.single g (1 : ℤ)) = MonoidAlgebra.single g (1 : ZMod M) := by
  simp [groupRingModRed, MonoidAlgebra.liftNCRingHom_single]

/-- Coefficient reduction sends `groupRingNorm ℤ d g` to `groupRingNorm (ZMod M) d g`. -/
theorem groupRingModRed_norm (M : ℕ) {G : Type*} [Monoid G] (d : ℕ) (g : G) :
    groupRingModRed M (groupRingNorm ℤ d g) = groupRingNorm (ZMod M) d g := by
  rw [groupRingNorm, map_cyclicNormOp, groupRingModRed_single_one, groupRingNorm]

/-- Coefficient reduction sends `groupRingDeriv ℤ d g` to `groupRingDeriv (ZMod M) d g`. -/
theorem groupRingModRed_deriv (M : ℕ) {G : Type*} [Monoid G] (d : ℕ) (g : G) :
    groupRingModRed M (groupRingDeriv ℤ d g) = groupRingDeriv (ZMod M) d g := by
  rw [groupRingDeriv, map_kolyvaginDerivOp, groupRingModRed_single_one, groupRingDeriv]

/-- Exact generator-change scaling in `(ZMod M)[G]` whenever `M ∣ d` and `Nat.Coprime u d`. -/
theorem groupRingDeriv_zmod_pow_eq {G : Type*} [Monoid G] {M d u v : ℕ} {g : G}
    (hMd : M ∣ d) (hg : g ^ d = 1) (hud : Nat.Coprime u d) (huv : u * v ≡ 1 [MOD d]) :
    groupRingDeriv (ZMod M) d (g ^ u) =
      (v : MonoidAlgebra (ZMod M) G) * groupRingDeriv (ZMod M) d g := by
  have hM : (M : MonoidAlgebra (ZMod M) G) = 0 := by
    rw [← map_natCast (MonoidAlgebra.singleOneRingHom (R := ZMod M) (M := G)) M,
      ZMod.natCast_self, map_zero]
  have hsing : MonoidAlgebra.single (g ^ u) (1 : ZMod M) =
      MonoidAlgebra.single g (1 : ZMod M) ^ u := by rw [MonoidAlgebra.single_pow, one_pow]
  have hpow : MonoidAlgebra.single g (1 : ZMod M) ^ d = 1 := by
    rw [MonoidAlgebra.single_pow, hg, one_pow]; rfl
  rw [groupRingDeriv, hsing, kolyvaginDerivOp_pow_eq_mul_of_mod hM hMd hpow hud huv,
    ← groupRingDeriv]

/-- Cyclic norm linear endomorphism `N_d(f) = ∑_{i=0}^{d-1} f ^ i` on an `R`-module `A`. -/
@[expose] def endCyclicNorm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (d : ℕ) (f : Module.End R A) : Module.End R A :=
  cyclicNormOp d f

/-- Kolyvagin derivative linear endomorphism `D_d(f) = ∑_{i=0}^{d-1} i · f ^ i`. -/
@[expose] def endKolyvaginDeriv {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (d : ℕ) (f : Module.End R A) : Module.End R A :=
  kolyvaginDerivOp d f

/-- Pointwise Kolyvagin telescoping for a cyclic linear endomorphism `f : Module.End R A` of
order dividing `d`: `f (D_d(f) x) - D_d(f) x = d • x - N_d(f) x`. -/
theorem endKolyvaginDeriv_telescope_apply {R A : Type*} [CommRing R] [AddCommGroup A]
    [Module R A] {d : ℕ} {f : Module.End R A} (hf : f ^ d = 1) (x : A) :
    f (endKolyvaginDeriv d f x) - endKolyvaginDeriv d f x = d • x - endCyclicNorm d f x := by
  have h := congrArg (fun T : Module.End R A ↦ T x) (sub_one_mul_kolyvaginDerivOp hf)
  simpa [endKolyvaginDeriv, endCyclicNorm, mul_apply_eq_comp, LinearMap.sub_apply] using h

end GroupRingOperators

/-! ### 3. Squarefree Product Derivatives and Commuting Operator Products -/

section SquarefreeProductDerivatives

variable {ι R S' : Type*} [CommRing R] [CommRing S']

/-- Product cyclic norm `N_S = ∏_{ℓ ∈ S} N_{d_ℓ}(σ_ℓ)` over `S` in a commutative ring `R`. -/
@[expose] def prodCyclicNorm (S : Finset ι) (d : ι → ℕ) (σ : ι → R) : R :=
  ∏ ℓ ∈ S, cyclicNormOp (d ℓ) (σ ℓ)

/-- Product Kolyvagin derivative `D_S = ∏_{ℓ ∈ S} D_{d_ℓ}(σ_ℓ)` in a commutative ring `R`. -/
@[expose] def prodKolyvaginDeriv (S : Finset ι) (d : ι → ℕ) (σ : ι → R) : R :=
  ∏ ℓ ∈ S, kolyvaginDerivOp (d ℓ) (σ ℓ)

/-- Empty-set product derivative equals `1`. -/
@[simp] theorem prodKolyvaginDeriv_empty (d : ι → ℕ) (σ : ι → R) :
    prodKolyvaginDeriv (∅ : Finset ι) d σ = 1 := by simp [prodKolyvaginDeriv]

/-- Singleton product derivative equals `kolyvaginDerivOp (d ℓ) (σ ℓ)`. -/
@[simp] theorem prodKolyvaginDeriv_singleton (ℓ : ι) (d : ι → ℕ) (σ : ι → R) :
    prodKolyvaginDeriv ({ℓ} : Finset ι) d σ = kolyvaginDerivOp (d ℓ) (σ ℓ) := by
  simp [prodKolyvaginDeriv]

/-- Insertion law `D_{insert ℓ S} = D_{d_ℓ}(σ_ℓ) * D_S` for `ℓ ∉ S`. -/
theorem prodKolyvaginDeriv_insert [DecidableEq ι] {S : Finset ι} {ℓ : ι} (hℓ : ℓ ∉ S)
    (d : ι → ℕ) (σ : ι → R) :
    prodKolyvaginDeriv (insert ℓ S) d σ =
      kolyvaginDerivOp (d ℓ) (σ ℓ) * prodKolyvaginDeriv S d σ := by
  simp [prodKolyvaginDeriv, Finset.prod_insert hℓ]

/-- Disjoint-union multiplicativity `D_{S ∪ T} = D_S * D_T`. -/
theorem prodKolyvaginDeriv_union_disjoint [DecidableEq ι] {S T : Finset ι} (hST : Disjoint S T)
    (d : ι → ℕ) (σ : ι → R) :
    prodKolyvaginDeriv (S ∪ T) d σ = prodKolyvaginDeriv S d σ * prodKolyvaginDeriv T d σ := by
  simp [prodKolyvaginDeriv, Finset.prod_union hST]

/-- Ring homomorphisms preserve `prodKolyvaginDeriv`. -/
theorem map_prodKolyvaginDeriv (f : R →+* S') (S : Finset ι) (d : ι → ℕ) (σ : ι → R) :
    f (prodKolyvaginDeriv S d σ) = prodKolyvaginDeriv S d (fun ℓ ↦ f (σ ℓ)) := by
  simp [prodKolyvaginDeriv, map_prod, map_kolyvaginDerivOp]

/-- **Single-prime product telescoping identity**: for `ℓ ∈ S` with `(σ ℓ) ^ (d ℓ) = 1`,
`(σ ℓ - 1) * D_S = d_ℓ * D_{S \ {ℓ}} - N_{d_ℓ}(σ ℓ) * D_{S \ {ℓ}}`. -/
theorem sub_one_mul_prodKolyvaginDeriv [DecidableEq ι] {S : Finset ι} {ℓ : ι} (hℓ : ℓ ∈ S)
    {d : ι → ℕ} {σ : ι → R} (hσ : σ ℓ ^ d ℓ = 1) :
    (σ ℓ - 1) * prodKolyvaginDeriv S d σ =
      (d ℓ : R) * prodKolyvaginDeriv (S.erase ℓ) d σ -
        cyclicNormOp (d ℓ) (σ ℓ) * prodKolyvaginDeriv (S.erase ℓ) d σ := by
  have hfac : prodKolyvaginDeriv S d σ =
      kolyvaginDerivOp (d ℓ) (σ ℓ) * prodKolyvaginDeriv (S.erase ℓ) d σ := by
    rw [prodKolyvaginDeriv, ← Finset.mul_prod_erase S _ hℓ, prodKolyvaginDeriv]
  rw [hfac, ← mul_assoc, sub_one_mul_kolyvaginDerivOp hσ, sub_mul]

/-- **Arbitrary-power product telescoping identity** for `ℓ ∈ S` with `(σ ℓ) ^ (d ℓ) = 1`. -/
theorem pow_sub_one_mul_prodKolyvaginDeriv [DecidableEq ι] {S : Finset ι} {ℓ : ι} (hℓ : ℓ ∈ S)
    {d : ι → ℕ} {σ : ι → R} (hσ : σ ℓ ^ d ℓ = 1) (k : ℕ) :
    (σ ℓ ^ k - 1) * prodKolyvaginDeriv S d σ =
      ((d ℓ : R) * cyclicNormOp k (σ ℓ) - (k : R) * cyclicNormOp (d ℓ) (σ ℓ)) *
        prodKolyvaginDeriv (S.erase ℓ) d σ := by
  have hfac : prodKolyvaginDeriv S d σ =
      kolyvaginDerivOp (d ℓ) (σ ℓ) * prodKolyvaginDeriv (S.erase ℓ) d σ := by
    rw [prodKolyvaginDeriv, ← Finset.mul_prod_erase S _ hℓ, prodKolyvaginDeriv]
  rw [hfac, ← mul_assoc, pow_sub_one_mul_kolyvaginDerivOp hσ k]

/-- **Product generator-change law modulo `M`**: if `(M : R) = 0`, and for every `ℓ ∈ S`,
`M ∣ d ℓ`, `(σ ℓ) ^ (d ℓ) = 1`, `Nat.Coprime (u ℓ) (d ℓ)`, and `u ℓ * v ℓ ≡ 1 [MOD d ℓ]`, then
`D_S(σ ^ u) = (∏ ℓ ∈ S, v ℓ) * D_S(σ)`. -/
theorem prodKolyvaginDeriv_pow_eq_mul_of_mod {M : ℕ} (hM : (M : R) = 0) (S : Finset ι)
    {d u v : ι → ℕ} {σ : ι → R} (hMd : ∀ ℓ ∈ S, M ∣ d ℓ) (hσ : ∀ ℓ ∈ S, σ ℓ ^ d ℓ = 1)
    (hud : ∀ ℓ ∈ S, Nat.Coprime (u ℓ) (d ℓ)) (huv : ∀ ℓ ∈ S, u ℓ * v ℓ ≡ 1 [MOD d ℓ]) :
    prodKolyvaginDeriv S d (fun ℓ ↦ σ ℓ ^ u ℓ) =
      (∏ ℓ ∈ S, (v ℓ : R)) * prodKolyvaginDeriv S d σ := by
  simp only [prodKolyvaginDeriv, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ℓ hℓ ↦
    kolyvaginDerivOp_pow_eq_mul_of_mod hM (hMd ℓ hℓ) (hσ ℓ hℓ) (hud ℓ hℓ) (huv ℓ hℓ)

/-- **Squarefree conductor Kolyvagin derivative** `D_n = ∏_{ℓ ∈ n.primeFactors} D_{d_ℓ}(σ_ℓ)`. -/
@[expose] def squarefreeKolyvaginDeriv (n : ℕ) (d : ℕ → ℕ) (σ : ℕ → R) : R :=
  prodKolyvaginDeriv n.primeFactors d σ

/-- For `n = 1`, `squarefreeKolyvaginDeriv 1 d σ = 1`. -/
@[simp] theorem squarefreeKolyvaginDeriv_one (d : ℕ → ℕ) (σ : ℕ → R) :
    squarefreeKolyvaginDeriv 1 d σ = 1 := by simp [squarefreeKolyvaginDeriv]

/-- For a prime `ℓ`, `squarefreeKolyvaginDeriv ℓ d σ = kolyvaginDerivOp (d ℓ) (σ ℓ)`. -/
theorem squarefreeKolyvaginDeriv_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (d : ℕ → ℕ) (σ : ℕ → R) :
    squarefreeKolyvaginDeriv ℓ d σ = kolyvaginDerivOp (d ℓ) (σ ℓ) := by
  simp [squarefreeKolyvaginDeriv, hℓ.primeFactors]

/-- **Coprime multiplicativity** of `squarefreeKolyvaginDeriv`: if `Nat.Coprime m n`, then
`D_{m * n} = D_m * D_n` (for nonzero `m, n`). -/
theorem squarefreeKolyvaginDeriv_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : Nat.Coprime m n) (d : ℕ → ℕ) (σ : ℕ → R) :
    squarefreeKolyvaginDeriv (m * n) d σ =
      squarefreeKolyvaginDeriv m d σ * squarefreeKolyvaginDeriv n d σ := by
  rw [squarefreeKolyvaginDeriv, Nat.primeFactors_mul hm hn]
  exact prodKolyvaginDeriv_union_disjoint hmn.disjoint_primeFactors d σ

/-- **Squarefree single-prime telescoping**: if `Squarefree n`, `ℓ.Prime`, `ℓ ∣ n`, and
`(σ ℓ) ^ (d ℓ) = 1`, then `(σ ℓ - 1) * D_n = d_ℓ * D_{n / ℓ} - N_{d_ℓ}(σ ℓ) * D_{n / ℓ}`. -/
theorem sub_one_mul_squarefreeKolyvaginDeriv {n ℓ : ℕ} (hn : Squarefree n) (hℓ : ℓ.Prime)
    (hℓn : ℓ ∣ n) {d : ℕ → ℕ} {σ : ℕ → R} (hσ : σ ℓ ^ d ℓ = 1) :
    (σ ℓ - 1) * squarefreeKolyvaginDeriv n d σ =
      (d ℓ : R) * squarefreeKolyvaginDeriv (n / ℓ) d σ -
        cyclicNormOp (d ℓ) (σ ℓ) * squarefreeKolyvaginDeriv (n / ℓ) d σ := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hmem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓn, hn0⟩
  have hdiv_mul : ℓ * (n / ℓ) = n := Nat.mul_div_cancel' hℓn
  have hcop : Nat.Coprime ℓ (n / ℓ) := hℓ.coprime_iff_not_dvd.mpr fun hdvd ↦
    hℓ.not_isUnit (hn ℓ (hdiv_mul ▸ mul_dvd_mul_left ℓ hdvd))
  have hq0 : n / ℓ ≠ 0 := fun h0 ↦ hn0 (by rw [← hdiv_mul, h0, mul_zero])
  have herase : n.primeFactors.erase ℓ = (n / ℓ).primeFactors := by
    have hmul_pf : n.primeFactors = insert ℓ (n / ℓ).primeFactors := by
      conv_lhs => rw [← hdiv_mul]
      rw [Nat.primeFactors_mul hℓ.ne_zero hq0, hℓ.primeFactors, Finset.singleton_union]
    have hnotmem : ℓ ∉ (n / ℓ).primeFactors := fun hm ↦
      (hℓ.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hm)
    rw [hmul_pf, Finset.erase_insert hnotmem]
  rw [squarefreeKolyvaginDeriv, sub_one_mul_prodKolyvaginDeriv hmem hσ, herase,
    ← squarefreeKolyvaginDeriv]

/-- Ordered product of Kolyvagin derivative operators in a possibly noncommutative ring `R`. -/
@[expose] def listKolyvaginDeriv {A : Type*} [Ring A] (ops : List (ℕ × A)) : A :=
  (ops.map fun p ↦ kolyvaginDerivOp p.1 p.2).prod

/-- **Permutation invariance for commuting operators in a noncommutative ring**: if the elements
in `ops` pairwise commute, then `listKolyvaginDeriv` is invariant under permutations of `ops`. -/
theorem listKolyvaginDeriv_perm {A : Type*} [Ring A] {l₁ l₂ : List (ℕ × A)}
    (hp : l₁.Perm l₂) (hcomm : l₁.Pairwise fun a b ↦ Commute a.2 b.2) :
    listKolyvaginDeriv l₁ = listKolyvaginDeriv l₂ := by
  unfold listKolyvaginDeriv
  have hcomm' : (l₁.map fun p ↦ kolyvaginDerivOp p.1 p.2).Pairwise Commute := by
    rw [List.pairwise_map]
    exact hcomm.imp fun h ↦ commute_kolyvaginDerivOp_of_commute h _ _
  exact (hp.map _).prod_eq' hcomm'

end SquarefreeProductDerivatives

/-! ### 4. Euler-System Norm Compatibility and Exact Kolyvagin Descent Mod `M` -/

section EulerNormDescent

/-- The submodule `M • A ⊆ A` of `M`-multiples in an `R`-module `A`. The quotient
`A ⧸ modSubmodule R M A` inherits a canonical `R`-module structure on which `M` acts as `0`. -/
@[expose] def modSubmodule (R : Type*) [CommRing R] (M : ℕ) (A : Type*) [AddCommGroup A]
    [Module R A] : Submodule R A where
  carrier := {x : A | ∃ y : A, (M : R) • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, smul_add _ _ _⟩
  smul_mem' := by rintro r _ ⟨y, rfl⟩; exact ⟨r • y, smul_comm _ _ _⟩

/-- **Norm-compatible Euler family** over a finite index set `S : Finset ι`, encoding cyclic
Galois generators `gen ℓ` of order dividing `order ℓ`, Euler factors `eulerFactor ℓ`
(representing `P_ℓ(Fr_ℓ⁻¹)`), and classes `classAt T` (`T ⊆ S`) fixed by `gen ℓ` for `ℓ ∉ T`
and satisfying Euler-system norm compatibility `N_ℓ • c(T) = P_ℓ • c(T \ {ℓ})`. -/
structure EulerNormFamily {ι : Type*} [DecidableEq ι] (S : Finset ι) (R A : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] where
  /-- Cyclic order `d_ℓ` of the generator `gen ℓ`. -/
  order : ι → ℕ
  /-- Cyclic generator `σ_ℓ ∈ R` for each `ℓ`. -/
  gen : ι → R
  /-- Euler factor `P_ℓ ∈ R` appearing in the norm relation at `ℓ`. -/
  eulerFactor : ι → R
  /-- Class `c(T) ∈ A` indexed by subsets `T ⊆ S`. -/
  classAt : Finset ι → A
  /-- Each generator `σ_ℓ` (`ℓ ∈ S`) has order dividing `d_ℓ`. -/
  gen_pow_eq_one : ∀ ℓ ∈ S, gen ℓ ^ order ℓ = 1
  /-- Lower-level invariance: `σ_ℓ` acts trivially on `c(T)` whenever `ℓ ∉ T`. -/
  lower_fixed : ∀ T ⊆ S, ∀ ℓ ∈ S, ℓ ∉ T → gen ℓ • classAt T = classAt T
  /-- Euler-system norm compatibility: `N_ℓ • c(T) = P_ℓ • c(T \ {ℓ})` for `ℓ ∈ T ⊆ S`. -/
  norm_compat : ∀ T ⊆ S, ∀ ℓ ∈ T,
    cyclicNormOp (order ℓ) (gen ℓ) • classAt T = eulerFactor ℓ • classAt (T.erase ℓ)

variable {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Membership criterion for `modSubmodule R M A`: `x ∈ M • A ↔ ∃ y : A, (M : R) • y = x`. -/
theorem mem_modSubmodule_iff {M : ℕ} {x : A} :
    x ∈ modSubmodule R M A ↔ ∃ y : A, (M : R) • y = x := Iff.rfl

/-- Any `(M : R)`-multiple vanishes in the quotient `A ⧸ modSubmodule R M A`. -/
theorem modSubmodule_mk_natCast_smul (M : ℕ) (x : A) :
    (Submodule.Quotient.mk ((M : R) • x) : A ⧸ modSubmodule R M A) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩

/-- Any multiple by `d` with `M ∣ d` vanishes in `A ⧸ modSubmodule R M A`. -/
theorem modSubmodule_mk_dvd_smul {M d : ℕ} (hMd : M ∣ d) (x : A) :
    (Submodule.Quotient.mk ((d : R) • x) : A ⧸ modSubmodule R M A) = 0 := by
  obtain ⟨q, rfl⟩ := hMd
  rw [Nat.cast_mul, mul_smul]
  exact modSubmodule_mk_natCast_smul M ((q : R) • x)

/-- Scalar multiplication by `(M : R)` vanishes identically on `A ⧸ modSubmodule R M A`. -/
@[simp] theorem natCast_smul_modSubmodule_eq_zero (M : ℕ) (q : A ⧸ modSubmodule R M A) :
    (M : R) • q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | _ x => exact modSubmodule_mk_natCast_smul M x

/-- Submodule of `G_S`-fixed classes `{a ∈ A | ∀ ℓ ∈ S, σ ℓ • a = a}`. -/
@[expose] def fixedSubmodule (S : Finset ι) (σ : ι → R) : Submodule R A where
  carrier := {a : A | ∀ ℓ ∈ S, σ ℓ • a = a}
  zero_mem' _ _ := smul_zero _
  add_mem' ha hb ℓ hℓ := by rw [smul_add, ha ℓ hℓ, hb ℓ hℓ]
  smul_mem' r a ha ℓ hℓ := by rw [smul_comm, ha ℓ hℓ]

/-- Membership criterion for `fixedSubmodule S σ`. -/
theorem mem_fixedSubmodule_iff {S : Finset ι} {σ : ι → R} {a : A} :
    a ∈ fixedSubmodule S σ ↔ ∀ ℓ ∈ S, σ ℓ • a = a := Iff.rfl

/-- If `a ∈ fixedSubmodule S σ`, then every generator power `(σ ℓ) ^ k` fixes `a`. -/
theorem pow_smul_eq_of_mem_fixedSubmodule {S : Finset ι} {σ : ι → R} {a : A}
    (ha : a ∈ fixedSubmodule S σ) {ℓ : ι} (hℓ : ℓ ∈ S) (k : ℕ) : σ ℓ ^ k • a = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, ha ℓ hℓ]

/-- If `a ∈ fixedSubmodule S σ`, then every group-monomial `∏ ℓ ∈ S, (σ ℓ) ^ (e ℓ)` fixes `a`. -/
theorem prod_pow_smul_eq_of_mem_fixedSubmodule {S : Finset ι} {σ : ι → R} {a : A}
    (ha : a ∈ fixedSubmodule S σ) (e : ι → ℕ) : (∏ ℓ ∈ S, σ ℓ ^ e ℓ) • a = a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert ℓ T hℓ ih =>
    rw [Finset.prod_insert hℓ, mul_smul, ih fun q hq ↦ ha q (Finset.mem_insert_of_mem hq),
      pow_smul_eq_of_mem_fixedSubmodule ha (Finset.mem_insert_self ℓ T)]

/-- If `r : R` fixes `a : A`, then any integer polynomial `f ∈ ℤ[X]` acts on `a` via
`Polynomial.aeval r f • a = (f.eval 1 : ℤ) • a`. -/
theorem aeval_smul_eq_eval_one_smul {r : R} {a : A} (hr : r • a = a) (f : Polynomial ℤ) :
    Polynomial.aeval r f • a = (f.eval 1 : ℤ) • a := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_smul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, one_pow, mul_one,
      algebraMap_int_eq, eq_intCast, mul_smul]
    have hpow : r ^ n • a = a := by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', mul_smul, ih, hr]
    rw [hpow, Int.cast_smul_eq_zsmul R]

variable [DecidableEq ι]

/-- Extensionality for `EulerNormFamily`. -/
@[ext] theorem EulerNormFamily.ext {S : Finset ι} {E₁ E₂ : EulerNormFamily S R A}
    (ho : E₁.order = E₂.order) (hg : E₁.gen = E₂.gen) (he : E₁.eulerFactor = E₂.eulerFactor)
    (hc : E₁.classAt = E₂.classAt) : E₁ = E₂ := by
  cases E₁; cases E₂; congr

/-- **Integral Kolyvagin derivative class** `κ_T = D_T • c(T) ∈ A` of an `EulerNormFamily`. -/
@[expose] def EulerNormFamily.derivClass {S : Finset ι} (E : EulerNormFamily S R A)
    (T : Finset ι) : A :=
  prodKolyvaginDeriv T E.order E.gen • E.classAt T

/-- **Mod-`M` Kolyvagin derivative class** `κ̄_T ∈ A / M A` of an `EulerNormFamily`. -/
@[expose] def EulerNormFamily.derivClassMod {S : Finset ι} (E : EulerNormFamily S R A)
    (M : ℕ) (T : Finset ι) : A ⧸ modSubmodule R M A :=
  Submodule.Quotient.mk (E.derivClass T)

/-- At `T = ∅`, the Kolyvagin derivative class is the base class `c(∅)`. -/
@[simp] theorem EulerNormFamily.derivClass_empty {S : Finset ι} (E : EulerNormFamily S R A) :
    E.derivClass ∅ = E.classAt ∅ := by simp [EulerNormFamily.derivClass]

/-- **Exact integral telescoping identity on Kolyvagin derivative classes**:
for `T ⊆ S` and `ℓ ∈ T`, `(σ_ℓ - 1) • κ_T = d_ℓ • (D_{T \ {ℓ}} • c(T)) - P_ℓ • κ_{T \ {ℓ}}`. -/
theorem EulerNormFamily.sub_one_smul_derivClass {S : Finset ι} (E : EulerNormFamily S R A)
    {T : Finset ι} (hTS : T ⊆ S) {ℓ : ι} (hℓ : ℓ ∈ T) :
    (E.gen ℓ - 1) • E.derivClass T =
      (E.order ℓ : R) • (prodKolyvaginDeriv (T.erase ℓ) E.order E.gen • E.classAt T) -
        E.eulerFactor ℓ • E.derivClass (T.erase ℓ) := by
  rw [EulerNormFamily.derivClass, ← mul_smul,
    sub_one_mul_prodKolyvaginDeriv hℓ (E.gen_pow_eq_one ℓ (hTS hℓ)), sub_smul, mul_smul,
    mul_comm (cyclicNormOp (E.order ℓ) (E.gen ℓ)), mul_smul, E.norm_compat T hTS ℓ hℓ,
    smul_comm (prodKolyvaginDeriv (T.erase ℓ) E.order E.gen) (E.eulerFactor ℓ),
    EulerNormFamily.derivClass]

/-- **Exact mod-`M` Galois-action formula on Kolyvagin derivative classes**:
whenever `M ∣ d_ℓ`, `(σ_ℓ - 1) • κ̄_T = -(P_ℓ • κ̄_{T \ {ℓ}})` in `A ⧸ M A`. -/
theorem EulerNormFamily.sub_one_smul_derivClassMod_of_dvd {S : Finset ι}
    (E : EulerNormFamily S R A) {M : ℕ} {T : Finset ι} (hTS : T ⊆ S) {ℓ : ι} (hℓ : ℓ ∈ T)
    (hMd : M ∣ E.order ℓ) :
    (E.gen ℓ - 1) • E.derivClassMod M T = -(E.eulerFactor ℓ • E.derivClassMod M (T.erase ℓ)) := by
  change Submodule.Quotient.mk ((E.gen ℓ - 1) • E.derivClass T) =
    Submodule.Quotient.mk (-(E.eulerFactor ℓ • E.derivClass (T.erase ℓ)))
  rw [E.sub_one_smul_derivClass hTS hℓ, Submodule.Quotient.mk_sub,
    modSubmodule_mk_dvd_smul hMd, zero_sub]
  rfl

/-- **Direct Kolyvagin descent to `G_T`-fixed classes mod `M`**:
if `M ∣ d_ℓ` and `(M : R) ∣ P_ℓ` for every `ℓ ∈ T`, then `κ̄_T ∈ (A / M A)^{G_T}`. -/
theorem EulerNormFamily.derivClassMod_fixed_of_dvd {S : Finset ι} (E : EulerNormFamily S R A)
    {M : ℕ} {T : Finset ι} (hTS : T ⊆ S) (hMd : ∀ ℓ ∈ T, M ∣ E.order ℓ)
    (hMP : ∀ ℓ ∈ T, (M : R) ∣ E.eulerFactor ℓ) :
    E.derivClassMod M T ∈ fixedSubmodule T E.gen := by
  intro ℓ hℓ
  have hsub : (E.gen ℓ - 1) • E.derivClassMod M T = 0 := by
    rw [E.sub_one_smul_derivClassMod_of_dvd hTS hℓ (hMd ℓ hℓ)]
    obtain ⟨Q, hQ⟩ := hMP ℓ hℓ
    rw [hQ, mul_smul, natCast_smul_modSubmodule_eq_zero, neg_zero]
  rw [sub_smul, one_smul] at hsub
  exact sub_eq_zero.mp hsub

/-- Lower-level generators `σ_q` (`q ∈ S \ T`) automatically fix `E.derivClass T`. -/
theorem EulerNormFamily.lower_fixed_derivClass {S : Finset ι} (E : EulerNormFamily S R A)
    {T : Finset ι} (hTS : T ⊆ S) {q : ι} (hqS : q ∈ S) (hqT : q ∉ T) :
    E.gen q • E.derivClass T = E.derivClass T := by
  rw [EulerNormFamily.derivClass, smul_comm, E.lower_fixed T hTS q hqS hqT]

/-- Lower-level generators `σ_q` (`q ∈ S \ T`) automatically fix `E.derivClassMod M T`. -/
theorem EulerNormFamily.lower_fixed_derivClassMod {S : Finset ι} (E : EulerNormFamily S R A)
    (M : ℕ) {T : Finset ι} (hTS : T ⊆ S) {q : ι} (hqS : q ∈ S) (hqT : q ∉ T) :
    E.gen q • E.derivClassMod M T = E.derivClassMod M T := by
  change Submodule.Quotient.mk (E.gen q • E.derivClass T) = Submodule.Quotient.mk (E.derivClass T)
  rw [E.lower_fixed_derivClass hTS hqS hqT]

/-- **Full inductive Kolyvagin descent theorem (Rubin 2000, Ch. IV §4.4, Lemma 4.4.2)**:
if for every `ℓ ∈ S` we have `M ∣ d_ℓ`, `P_ℓ = f_ℓ(Fr_ℓ)` for a polynomial `f_ℓ ∈ ℤ[X]` with
`(M : ℤ) ∣ f_ℓ(1)`, and `Fr_ℓ` fixes every `G_S`-invariant class in `A / M A`, then by induction
on `T.card`, every Kolyvagin derivative class `κ̄_T` (`T ⊆ S`) lies in `(A / M A)^{G_S}`. -/
theorem EulerNormFamily.derivClassMod_fixed_of_poly_eulerFactor {S : Finset ι}
    (E : EulerNormFamily S R A) {M : ℕ} (f : ι → Polynomial ℤ) (frob : ι → R)
    (hMd : ∀ ℓ ∈ S, M ∣ E.order ℓ)
    (hP : ∀ ℓ ∈ S, E.eulerFactor ℓ = Polynomial.aeval (frob ℓ) (f ℓ))
    (hf1 : ∀ ℓ ∈ S, (M : ℤ) ∣ (f ℓ).eval 1)
    (hfrob : ∀ ℓ ∈ S, ∀ q ∈ fixedSubmodule S E.gen,
      (frob ℓ) • (q : A ⧸ modSubmodule R M A) = q) :
    ∀ T ⊆ S, E.derivClassMod M T ∈ fixedSubmodule S E.gen := by
  suffices hcard : ∀ n : ℕ, ∀ T ⊆ S, T.card = n →
      E.derivClassMod M T ∈ fixedSubmodule S E.gen from fun T hTS ↦ hcard T.card T hTS rfl
  intro n
  induction n with
  | zero =>
    intro T hTS hcard0 q hqS
    have hnot : q ∉ T := Finset.card_eq_zero.mp hcard0 ▸ Finset.notMem_empty q
    exact E.lower_fixed_derivClassMod M hTS hqS hnot
  | succ n ih =>
    intro T hTS hcard q hqS
    by_cases hqT : q ∈ T
    · have hTeCard : (T.erase q).card = n := by rw [Finset.card_erase_of_mem hqT, hcard]; rfl
      have hfix_prev := ih (T.erase q) ((Finset.erase_subset q T).trans hTS) hTeCard
      have hPzero : E.eulerFactor q • E.derivClassMod M (T.erase q) = 0 := by
        rw [hP q hqS, aeval_smul_eq_eval_one_smul (hfrob q hqS _ hfix_prev) (f q)]
        obtain ⟨c, hc⟩ := hf1 q hqS
        rw [hc, mul_comm (M : ℤ) c, mul_smul, ← Int.cast_smul_eq_zsmul R (M : ℤ), Int.cast_natCast,
          natCast_smul_modSubmodule_eq_zero, smul_zero]
      have hsub : (E.gen q - 1) • E.derivClassMod M T = 0 := by
        rw [E.sub_one_smul_derivClassMod_of_dvd hTS hqT (hMd q hqS), hPzero, neg_zero]
      rw [sub_smul, one_smul] at hsub
      exact sub_eq_zero.mp hsub
    · exact E.lower_fixed_derivClassMod M hTS hqS hqT

/-- **Specialization where each Frobenius `Fr_ℓ` lies in the group `G_S`**: if `M ∣ d_ℓ`,
`P_ℓ = f_ℓ(Fr_ℓ)` with `(M : ℤ) ∣ f_ℓ(1)`, and each `Fr_ℓ = ∏ q ∈ S, σ_q ^ (e q)`, then
`κ̄_T ∈ (A / M A)^{G_S}` for every `T ⊆ S`. -/
theorem EulerNormFamily.derivClassMod_fixed_of_frob_in_group {S : Finset ι}
    (E : EulerNormFamily S R A) {M : ℕ} (f : ι → Polynomial ℤ) (frob : ι → R)
    (hMd : ∀ ℓ ∈ S, M ∣ E.order ℓ)
    (hP : ∀ ℓ ∈ S, E.eulerFactor ℓ = Polynomial.aeval (frob ℓ) (f ℓ))
    (hf1 : ∀ ℓ ∈ S, (M : ℤ) ∣ (f ℓ).eval 1)
    (hfrob_grp : ∀ ℓ ∈ S, ∃ e : ι → ℕ, frob ℓ = ∏ q ∈ S, E.gen q ^ e q) :
    ∀ T ⊆ S, E.derivClassMod M T ∈ fixedSubmodule S E.gen := by
  refine E.derivClassMod_fixed_of_poly_eulerFactor f frob hMd hP hf1 fun ℓ hℓ q hq ↦ ?_
  obtain ⟨e, he⟩ := hfrob_grp ℓ hℓ
  rw [he]
  exact prod_pow_smul_eq_of_mem_fixedSubmodule hq e

/-- **Full `G_T`-invariance under every group product** `∏ ℓ ∈ T, σ_ℓ ^ (e ℓ)`. -/
theorem EulerNormFamily.prod_pow_smul_derivClassMod_eq {S : Finset ι} (E : EulerNormFamily S R A)
    {M : ℕ} {T : Finset ι} (hfix : E.derivClassMod M T ∈ fixedSubmodule T E.gen) (e : ι → ℕ) :
    (∏ ℓ ∈ T, E.gen ℓ ^ e ℓ) • E.derivClassMod M T = E.derivClassMod M T :=
  prod_pow_smul_eq_of_mem_fixedSubmodule hfix e

/-- **Canonical generator-change covariance of mod-`M` Kolyvagin derivative classes**:
replacing each cyclic generator `σ_ℓ` by `σ_ℓ ^ (u ℓ)` (`Nat.Coprime (u ℓ) (d ℓ)`, `M ∣ d ℓ`)
scales the mod-`M` Kolyvagin derivative class by `∏ ℓ ∈ T, v ℓ` where `u ℓ * v ℓ ≡ 1 [MOD d ℓ]`. -/
theorem EulerNormFamily.derivClassMod_changeGen {S : Finset ι} (E : EulerNormFamily S R A)
    {M : ℕ} {T : Finset ι} (hTS : T ⊆ S) {u v : ι → ℕ}
    (hMd : ∀ ℓ ∈ T, M ∣ E.order ℓ) (hud : ∀ ℓ ∈ T, Nat.Coprime (u ℓ) (E.order ℓ))
    (huv : ∀ ℓ ∈ T, u ℓ * v ℓ ≡ 1 [MOD E.order ℓ]) :
    (Submodule.Quotient.mk
        (prodKolyvaginDeriv T E.order (fun ℓ ↦ E.gen ℓ ^ u ℓ) • E.classAt T) :
        A ⧸ modSubmodule R M A) =
      (∏ ℓ ∈ T, (v ℓ : R)) • E.derivClassMod M T := by
  have hsingle : ∀ ℓ ∈ T, ∀ q : A ⧸ modSubmodule R M A,
      kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q =
        (v ℓ : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ) • q) := by
    intro ℓ hℓ q
    have hu_smul : (u ℓ : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q) =
        kolyvaginDerivOp (E.order ℓ) (E.gen ℓ) • q := by
      rw [← mul_smul, kolyvaginDerivOp_pow_exact (E.gen_pow_eq_one ℓ (hTS hℓ)) (hud ℓ hℓ),
        add_smul, mul_smul]
      obtain ⟨c, hc⟩ := hMd ℓ hℓ
      rw [hc, Nat.cast_mul, mul_smul, natCast_smul_modSubmodule_eq_zero, add_zero]
    have hrem : ∀ n : ℕ, ∀ x : A ⧸ modSubmodule R M A, (n : R) • x = ((n % M : ℕ) : R) • x :=
      fun n x ↦ by
        conv_lhs => rw [← Nat.div_add_mod n M]
        rw [Nat.cast_add, add_smul, Nat.cast_mul, mul_smul, natCast_smul_modSubmodule_eq_zero,
          zero_add]
    have hcast : ((u ℓ * v ℓ : ℕ) : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q) =
        kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q := by
      rw [hrem (u ℓ * v ℓ), (huv ℓ hℓ).of_dvd (hMd ℓ hℓ), ← hrem 1, Nat.cast_one, one_smul]
    calc kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q
        = ((u ℓ * v ℓ : ℕ) : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q) :=
          hcast.symm
      _ = (v ℓ : R) • ((u ℓ : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ) • q)) := by
          rw [Nat.cast_mul, mul_comm (u ℓ : R), mul_smul]
      _ = (v ℓ : R) • (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ) • q) := by rw [hu_smul]
  have hprod : ∀ U ⊆ T, ∀ q : A ⧸ modSubmodule R M A,
      prodKolyvaginDeriv U E.order (fun ℓ ↦ E.gen ℓ ^ u ℓ) • q =
        (∏ ℓ ∈ U, (v ℓ : R)) • (prodKolyvaginDeriv U E.order E.gen • q) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _ q; simp
    | @insert ℓ U' hℓ ih =>
      intro hUT q
      rw [prodKolyvaginDeriv_insert hℓ, prodKolyvaginDeriv_insert hℓ, Finset.prod_insert hℓ,
        mul_smul, ih (fun x hx ↦ hUT (Finset.mem_insert_of_mem hx)) q,
        smul_comm (kolyvaginDerivOp (E.order ℓ) (E.gen ℓ ^ u ℓ)),
        hsingle ℓ (hUT (Finset.mem_insert_self ℓ U')), ← mul_smul, ← mul_smul,
        mul_comm (∏ x ∈ U', (v x : R)) (v ℓ : R), mul_smul, mul_smul, ← mul_smul (v ℓ : R),
        ← mul_smul (kolyvaginDerivOp (E.order ℓ) _)]
  exact hprod T (Finset.Subset.refl T) (Submodule.Quotient.mk (E.classAt T))

end EulerNormDescent

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteRealizationsAndCounterexamples

/-- Canonical generator of the multiplicative cyclic group `Multiplicative (ZMod d)`. -/
@[expose] def cyclicGen (d : ℕ) : Multiplicative (ZMod d) :=
  Multiplicative.ofAdd (1 : ZMod d)

/-- The canonical generator `cyclicGen d` has order dividing `d`. -/
theorem cyclicGen_pow_eq_one (d : ℕ) : cyclicGen d ^ d = 1 := by
  change Multiplicative.ofAdd (d • (1 : ZMod d)) = Multiplicative.ofAdd (0 : ZMod d)
  simp

/-- **Concrete Realization 1**: Closed `0`-binder verification in `ℤ[ℤ/dℤ]` for `d = 2, 3, 4, 5, 6`
of exact Kolyvagin telescoping `(σ - 1) D_d = d - N_d` (left and right), norm-squared
`N_d ^ 2 = d N_d`, derivative-norm product `D_d N_d = (d(d-1)/2) N_d`, and exact generator-change
scaling for `d = 5, u = 2, v = 3` in `(ZMod 5)[ℤ/5ℤ]`. -/
theorem cyclic_telescoping_d2_d3_d4_d5_d6 :
    ((MonoidAlgebra.single (cyclicGen 2) (1 : ℤ) - 1) * groupRingDeriv ℤ 2 (cyclicGen 2) =
        (2 : MonoidAlgebra ℤ (Multiplicative (ZMod 2))) - groupRingNorm ℤ 2 (cyclicGen 2)) ∧
    ((MonoidAlgebra.single (cyclicGen 3) (1 : ℤ) - 1) * groupRingDeriv ℤ 3 (cyclicGen 3) =
        (3 : MonoidAlgebra ℤ (Multiplicative (ZMod 3))) - groupRingNorm ℤ 3 (cyclicGen 3)) ∧
    ((MonoidAlgebra.single (cyclicGen 4) (1 : ℤ) - 1) * groupRingDeriv ℤ 4 (cyclicGen 4) =
        (4 : MonoidAlgebra ℤ (Multiplicative (ZMod 4))) - groupRingNorm ℤ 4 (cyclicGen 4)) ∧
    ((MonoidAlgebra.single (cyclicGen 5) (1 : ℤ) - 1) * groupRingDeriv ℤ 5 (cyclicGen 5) =
        (5 : MonoidAlgebra ℤ (Multiplicative (ZMod 5))) - groupRingNorm ℤ 5 (cyclicGen 5)) ∧
    (groupRingDeriv ℤ 6 (cyclicGen 6) * (MonoidAlgebra.single (cyclicGen 6) (1 : ℤ) - 1) =
        (6 : MonoidAlgebra ℤ (Multiplicative (ZMod 6))) - groupRingNorm ℤ 6 (cyclicGen 6)) ∧
    (groupRingNorm ℤ 5 (cyclicGen 5) * groupRingNorm ℤ 5 (cyclicGen 5) =
        (5 : MonoidAlgebra ℤ (Multiplicative (ZMod 5))) * groupRingNorm ℤ 5 (cyclicGen 5)) ∧
    (groupRingDeriv ℤ 5 (cyclicGen 5) * groupRingNorm ℤ 5 (cyclicGen 5) =
        (10 : MonoidAlgebra ℤ (Multiplicative (ZMod 5))) * groupRingNorm ℤ 5 (cyclicGen 5)) ∧
    (groupRingDeriv (ZMod 5) 5 (cyclicGen 5 ^ 2) =
        (3 : MonoidAlgebra (ZMod 5) (Multiplicative (ZMod 5))) *
          groupRingDeriv (ZMod 5) 5 (cyclicGen 5)) := by
  have h5sing : MonoidAlgebra.single (cyclicGen 5) (1 : ℤ) ^ 5 = 1 := by
    rw [MonoidAlgebra.single_pow, cyclicGen_pow_eq_one 5, one_pow]; rfl
  refine ⟨groupRingDeriv_telescope_left ℤ (cyclicGen_pow_eq_one 2),
    groupRingDeriv_telescope_left ℤ (cyclicGen_pow_eq_one 3),
    groupRingDeriv_telescope_left ℤ (cyclicGen_pow_eq_one 4),
    groupRingDeriv_telescope_left ℤ (cyclicGen_pow_eq_one 5),
    groupRingDeriv_telescope_right ℤ (cyclicGen_pow_eq_one 6),
    cyclicNormOp_mul_self_of_pow_eq_one h5sing, ?_, ?_⟩
  · simpa [groupRingDeriv, groupRingNorm] using kolyvaginDerivOp_mul_cyclicNormOp h5sing
  · exact groupRingDeriv_zmod_pow_eq (dvd_refl 5) (cyclicGen_pow_eq_one 5)
      (by decide) (by decide)

/-- **Concrete Realization 2**: Closed `0`-binder verification in `ℤ[ℤ/3ℤ × ℤ/5ℤ]` of
commutativity `D_3(σ_3) * D_5(σ_5) = D_5(σ_5) * D_3(σ_3)`, squarefree multiplicativity
`D_{15} = D_3 * D_5`, and exact product telescoping at both primes `3` and `5`. -/
theorem prodCyclic_z3_z5_telescoping_and_commutativity :
    let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
    let σ₃ : MonoidAlgebra ℤ G := MonoidAlgebra.single (cyclicGen 3, 1) 1
    let σ₅ : MonoidAlgebra ℤ G := MonoidAlgebra.single (1, cyclicGen 5) 1
    let d : ℕ → ℕ := fun ℓ ↦ if ℓ = 3 then 3 else 5
    let σ : ℕ → MonoidAlgebra ℤ G := fun ℓ ↦ if ℓ = 3 then σ₃ else σ₅
    kolyvaginDerivOp 3 σ₃ * kolyvaginDerivOp 5 σ₅ =
        kolyvaginDerivOp 5 σ₅ * kolyvaginDerivOp 3 σ₃ ∧
      squarefreeKolyvaginDeriv 15 d σ = kolyvaginDerivOp 3 σ₃ * kolyvaginDerivOp 5 σ₅ ∧
      (σ₃ - 1) * squarefreeKolyvaginDeriv 15 d σ =
        (3 : MonoidAlgebra ℤ G) * kolyvaginDerivOp 5 σ₅ -
          cyclicNormOp 3 σ₃ * kolyvaginDerivOp 5 σ₅ ∧
      (σ₅ - 1) * squarefreeKolyvaginDeriv 15 d σ =
        (5 : MonoidAlgebra ℤ G) * kolyvaginDerivOp 3 σ₃ -
          cyclicNormOp 5 σ₅ * kolyvaginDerivOp 3 σ₃ := by
  intro G σ₃ σ₅ d σ
  have hσ₃_pow : σ₃ ^ 3 = 1 := by
    change MonoidAlgebra.single (cyclicGen 3, (1 : Multiplicative (ZMod 5))) (1 : ℤ) ^ 3 = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, cyclicGen_pow_eq_one 3, one_pow, one_pow]; rfl
  have hσ₅_pow : σ₅ ^ 5 = 1 := by
    change MonoidAlgebra.single ((1 : Multiplicative (ZMod 3)), cyclicGen 5) (1 : ℤ) ^ 5 = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, one_pow, cyclicGen_pow_eq_one 5, one_pow]; rfl
  have h15 : squarefreeKolyvaginDeriv 15 d σ = kolyvaginDerivOp 3 σ₃ * kolyvaginDerivOp 5 σ₅ := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num,
      squarefreeKolyvaginDeriv_mul_of_coprime (by norm_num) (by norm_num) (by decide),
      squarefreeKolyvaginDeriv_prime (by decide), squarefreeKolyvaginDeriv_prime (by decide)]
    simp [d, σ]
  have hsq15 : Squarefree (15 : ℕ) := by
    intro x hx
    have hxle : x * x ≤ 15 := Nat.le_of_dvd (by norm_num) hx
    have hx4 : x ≤ 3 := by nlinarith
    interval_cases x <;> simp_all
  refine ⟨mul_comm _ _, h15, ?_, ?_⟩
  · have ht := sub_one_mul_squarefreeKolyvaginDeriv hsq15 (by decide : Nat.Prime 3)
      (by decide : 3 ∣ 15) (d := d) (σ := σ) (by simpa [d, σ] using hσ₃_pow)
    rw [show (15 : ℕ) / 3 = 5 by norm_num,
      squarefreeKolyvaginDeriv_prime (ℓ := 5) (by decide)] at ht
    simpa [d, σ] using ht
  · have ht := sub_one_mul_squarefreeKolyvaginDeriv hsq15 (by decide : Nat.Prime 5)
      (by decide : 5 ∣ 15) (d := d) (σ := σ) (by simpa [d, σ] using hσ₅_pow)
    rw [show (15 : ℕ) / 5 = 3 by norm_num,
      squarefreeKolyvaginDeriv_prime (ℓ := 3) (by decide)] at ht
    simpa [d, σ] using ht

/-- Helper: in `ℤ[ℤ/d₀ × ℤ/d₁]` (`d₀, d₁ ≥ 1`), the coefficient of `1` in `N_{d₀}(σ₀) * N_{d₁}(σ₁)`
equals `1`. -/
private theorem coeff_one_prod_cyclicNorm_pair {d₀ d₁ : ℕ} [NeZero d₀] [NeZero d₁] :
    let G := Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)
    let σ₀ : MonoidAlgebra ℤ G := MonoidAlgebra.single (cyclicGen d₀, 1) 1
    let σ₁ : MonoidAlgebra ℤ G := MonoidAlgebra.single (1, cyclicGen d₁) 1
    (cyclicNormOp d₀ σ₀ * cyclicNormOp d₁ σ₁).coeff 1 = 1 := by
  intro G σ₀ σ₁
  have hmul : cyclicNormOp d₀ σ₀ * cyclicNormOp d₁ σ₁ =
      ∑ i ∈ Finset.range d₀, ∑ j ∈ Finset.range d₁,
        MonoidAlgebra.single (cyclicGen d₀ ^ i, cyclicGen d₁ ^ j) (1 : ℤ) := by
    simp only [cyclicNormOp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change MonoidAlgebra.single (cyclicGen d₀, (1 : Multiplicative (ZMod d₁))) (1 : ℤ) ^ i *
      MonoidAlgebra.single ((1 : Multiplicative (ZMod d₀)), cyclicGen d₁) (1 : ℤ) ^ j = _
    rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, one_pow, one_pow,
      MonoidAlgebra.single_mul_single, Prod.pow_def, Prod.pow_def, one_pow, one_pow,
      Prod.mk_mul_mk, mul_one, one_mul, mul_one]
  rw [hmul, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have hd₀ : 0 < d₀ := Nat.pos_of_ne_zero (NeZero.ne d₀)
  have hd₁ : 0 < d₁ := Nat.pos_of_ne_zero (NeZero.ne d₁)
  have hzero_gen : ∀ {d : ℕ} [NeZero d] {k : ℕ}, k < d → (cyclicGen d ^ k = 1 ↔ k = 0) := by
    intro d _ k hk
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, pow_zero]⟩
    have hadd : (k : ZMod d) = 0 := by
      have h' : Multiplicative.ofAdd (k • (1 : ZMod d)) = Multiplicative.ofAdd (0 : ZMod d) := h
      simpa [nsmul_eq_mul, mul_one] using Multiplicative.ofAdd.injective h'
    have hval := congrArg ZMod.val hadd
    rwa [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hval
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [pow_zero]
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    · intro j hj hj0
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (hj0 ((hzero_gen (Finset.mem_range.mp hj)).mp (congrArg Prod.snd h)))
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hd₁))
  · intro i hi hi0
    refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hi0 ((hzero_gen (Finset.mem_range.mp hi)).mp (congrArg Prod.fst h)))
  · intro h0; exact False.elim (h0 (Finset.mem_range.mpr hd₀))

/-- Helper: if `x ∈ ℤ[G]` has `x.coeff 1 = 1` and `1 < M`, then `mk x ≠ 0` in `ℤ[G] ⧸ M • ℤ[G]`. -/
private theorem mk_ne_zero_modSubmodule_of_coeff_one {G : Type*} [CommMonoid G] {M : ℕ}
    (hM : 1 < M) {x : MonoidAlgebra ℤ G} (hx : x.coeff 1 = 1) :
    (Submodule.Quotient.mk x :
        MonoidAlgebra ℤ G ⧸ modSubmodule (MonoidAlgebra ℤ G) M (MonoidAlgebra ℤ G)) ≠ 0 := by
  intro h0
  rw [Submodule.Quotient.mk_eq_zero, mem_modSubmodule_iff] at h0
  obtain ⟨y, hy⟩ := h0
  have hcast : (M : MonoidAlgebra ℤ G) * y = (M : ℤ) • y := by
    rw [show (M : MonoidAlgebra ℤ G) = ((M : ℤ) : MonoidAlgebra ℤ G) by simp, zsmul_eq_mul]
  rw [smul_eq_mul, hcast] at hy
  have hcoeff := congrArg (fun f : MonoidAlgebra ℤ G ↦ f.coeff 1) hy
  rw [hx, show ((M : ℤ) • y).coeff 1 = (M : ℤ) * y.coeff 1 from zsmul_eq_mul _ _] at hcoeff
  have hMle : (M : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨y.coeff 1, hcoeff.symm⟩
  omega

/-- Helper constructing a `Fin 2`-indexed `EulerNormFamily` on `ℤ[ℤ/d₀ × ℤ/d₁]` with Euler
factors `P 0 = M` and `P 1 = P₁` satisfying `P₁ * N₀ = M * N₀`. -/
private noncomputable def mkPairEulerNormFamily (d₀ d₁ M : ℕ)
    (P₁ : MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)))
    (hP₁N₀ :
      P₁ * cyclicNormOp d₀ (MonoidAlgebra.single (cyclicGen d₀, 1) (1 : ℤ)) =
        (M : MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁))) *
          cyclicNormOp d₀ (MonoidAlgebra.single (cyclicGen d₀, 1) (1 : ℤ))) :
    EulerNormFamily (Finset.univ : Finset (Fin 2))
      (MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)))
      (MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁))) :=
  let G := Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)
  let R := MonoidAlgebra ℤ G
  let σ₀ : R := MonoidAlgebra.single (cyclicGen d₀, 1) 1
  let σ₁ : R := MonoidAlgebra.single (1, cyclicGen d₁) 1
  let N₀ : R := cyclicNormOp d₀ σ₀
  let N₁ : R := cyclicNormOp d₁ σ₁
  have hσ₀ : σ₀ ^ d₀ = 1 := by
    change MonoidAlgebra.single (cyclicGen d₀, (1 : Multiplicative (ZMod d₁))) (1 : ℤ) ^ d₀ = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, cyclicGen_pow_eq_one d₀, one_pow, one_pow]; rfl
  have hσ₁ : σ₁ ^ d₁ = 1 := by
    change MonoidAlgebra.single ((1 : Multiplicative (ZMod d₀)), cyclicGen d₁) (1 : ℤ) ^ d₁ = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, one_pow, cyclicGen_pow_eq_one d₁, one_pow]; rfl
  have hN₀σ₀ : N₀ * (σ₀ - 1) = 0 := by rw [cyclicNormOp_mul_sub_one, hσ₀, sub_self]
  have hN₁σ₁ : N₁ * (σ₁ - 1) = 0 := by rw [cyclicNormOp_mul_sub_one, hσ₁, sub_self]
  { order := ![d₀, d₁]
    gen := ![σ₀, σ₁]
    eulerFactor := ![(M : R), P₁]
    classAt := fun T ↦
      if (0 : Fin 2) ∈ T then
        if (1 : Fin 2) ∈ T then (M : R) * P₁ + (σ₀ - 1) * (σ₁ - 1) else (M : R) * N₁
      else
        if (1 : Fin 2) ∈ T then (M : R) * N₀ else N₀ * N₁
    gen_pow_eq_one := fun ℓ _ ↦ by
      fin_cases ℓ
      · exact hσ₀
      · exact hσ₁
    lower_fixed := fun T _ ℓ _ hℓ ↦ by
      fin_cases ℓ
      · have h0 : (0 : Fin 2) ∉ T := hℓ
        simp only [Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul, h0, ↓reduceIte]
        split_ifs
        · rw [mul_left_comm, mul_cyclicNormOp_of_pow_eq_one hσ₀]
        · rw [← mul_assoc, mul_cyclicNormOp_of_pow_eq_one hσ₀]
      · have h1 : (1 : Fin 2) ∉ T := hℓ
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, h1,
          ↓reduceIte]
        split_ifs
        · rw [mul_left_comm, mul_cyclicNormOp_of_pow_eq_one hσ₁]
        · rw [mul_comm N₀ N₁, ← mul_assoc, mul_cyclicNormOp_of_pow_eq_one hσ₁]
    norm_compat := fun T _ ℓ hℓ ↦ by
      fin_cases ℓ
      · have h0 : (0 : Fin 2) ∈ T := hℓ
        have h0e : (0 : Fin 2) ∉ T.erase 0 := Finset.notMem_erase 0 T
        by_cases h1 : (1 : Fin 2) ∈ T
        · have h1e : (1 : Fin 2) ∈ T.erase 0 := Finset.mem_erase.mpr ⟨by decide, h1⟩
          simp only [Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul, h0, h1, h0e, h1e, ↓reduceIte]
          change N₀ * ((M : R) * P₁ + (σ₀ - 1) * (σ₁ - 1)) = (M : R) * ((M : R) * N₀)
          rw [mul_add, ← mul_assoc N₀ (σ₀ - 1), hN₀σ₀, zero_mul, add_zero]
          calc N₀ * ((M : R) * P₁) = (M : R) * (P₁ * N₀) := by ring
            _ = (M : R) * ((M : R) * N₀) := by rw [hP₁N₀]
        · have h1e : (1 : Fin 2) ∉ T.erase 0 := fun hm ↦ h1 (Finset.mem_of_mem_erase hm)
          simp only [Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul, h0, h1, h0e, h1e, ↓reduceIte]
          change N₀ * ((M : R) * N₁) = (M : R) * (N₀ * N₁); ring
      · have h1 : (1 : Fin 2) ∈ T := hℓ
        have h1e : (1 : Fin 2) ∉ T.erase 1 := Finset.notMem_erase 1 T
        by_cases h0 : (0 : Fin 2) ∈ T
        · have h0e : (0 : Fin 2) ∈ T.erase 1 := Finset.mem_erase.mpr ⟨by decide, h0⟩
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, h1, h0,
            h1e, h0e, ↓reduceIte]
          change N₁ * ((M : R) * P₁ + (σ₀ - 1) * (σ₁ - 1)) = P₁ * ((M : R) * N₁)
          rw [mul_add, mul_left_comm N₁ (σ₀ - 1), hN₁σ₁, mul_zero, add_zero]; ring
        · have h0e : (0 : Fin 2) ∉ T.erase 1 := fun hm ↦ h0 (Finset.mem_of_mem_erase hm)
          simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, h1, h0,
            h1e, h0e, ↓reduceIte]
          change N₁ * ((M : R) * N₀) = P₁ * (N₀ * N₁)
          rw [← mul_assoc P₁ N₀ N₁, hP₁N₀]; ring }

/-- Helper: when `M ∣ d₀`, `M ∣ d₁`, and `1 < M`, the top Kolyvagin derivative class mod `M`
of `mkPairEulerNormFamily d₀ d₁ M P₁ hP₁N₀` equals `mk (N₀ * N₁)` and is nonzero. -/
private theorem mkPairEulerNormFamily_derivClassMod_ne_zero {d₀ d₁ M : ℕ} [NeZero d₀] [NeZero d₁]
    (hM : 1 < M) (hd₀ : M ∣ d₀) (hd₁ : M ∣ d₁)
    (P₁ : MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)))
    (hP₁N₀ :
      P₁ * cyclicNormOp d₀ (MonoidAlgebra.single (cyclicGen d₀, 1) (1 : ℤ)) =
        (M : MonoidAlgebra ℤ (Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁))) *
          cyclicNormOp d₀ (MonoidAlgebra.single (cyclicGen d₀, 1) (1 : ℤ))) :
    (mkPairEulerNormFamily d₀ d₁ M P₁ hP₁N₀).derivClassMod M Finset.univ ≠ 0 := by
  let G := Multiplicative (ZMod d₀) × Multiplicative (ZMod d₁)
  let R := MonoidAlgebra ℤ G
  let σ₀ : R := MonoidAlgebra.single (cyclicGen d₀, 1) 1
  let σ₁ : R := MonoidAlgebra.single (1, cyclicGen d₁) 1
  let N₀ : R := cyclicNormOp d₀ σ₀
  let N₁ : R := cyclicNormOp d₁ σ₁
  have hσ₀ : σ₀ ^ d₀ = 1 := by
    change MonoidAlgebra.single (cyclicGen d₀, (1 : Multiplicative (ZMod d₁))) (1 : ℤ) ^ d₀ = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, cyclicGen_pow_eq_one d₀, one_pow, one_pow]; rfl
  have hσ₁ : σ₁ ^ d₁ = 1 := by
    change MonoidAlgebra.single ((1 : Multiplicative (ZMod d₀)), cyclicGen d₁) (1 : ℤ) ^ d₁ = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, one_pow, cyclicGen_pow_eq_one d₁, one_pow]; rfl
  obtain ⟨q₀, hq₀⟩ := hd₀
  obtain ⟨q₁, hq₁⟩ := hd₁
  have hd₀' : (d₀ : R) = (M : R) * (q₀ : R) := by
    rw [← Nat.cast_mul]; exact congrArg (Nat.cast (R := R)) hq₀
  have hd₁' : (d₁ : R) = (M : R) * (q₁ : R) := by
    rw [← Nat.cast_mul]; exact congrArg (Nat.cast (R := R)) hq₁
  have hprod_eq : (mkPairEulerNormFamily d₀ d₁ M P₁ hP₁N₀).derivClassMod M Finset.univ =
      (Submodule.Quotient.mk (N₀ * N₁) : R ⧸ modSubmodule R M R) := by
    have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hD : (mkPairEulerNormFamily d₀ d₁ M P₁ hP₁N₀).derivClass Finset.univ =
        kolyvaginDerivOp d₀ σ₀ * kolyvaginDerivOp d₁ σ₁ *
          ((M : R) * P₁ + (σ₀ - 1) * (σ₁ - 1)) := by
      simp only [EulerNormFamily.derivClass, mkPairEulerNormFamily, prodKolyvaginDeriv, hU,
        Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), Finset.mem_insert, Finset.mem_singleton,
        true_or, or_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      rfl
    have htel : kolyvaginDerivOp d₀ σ₀ * kolyvaginDerivOp d₁ σ₁ * ((σ₀ - 1) * (σ₁ - 1)) =
        ((d₀ : R) - N₀) * ((d₁ : R) - N₁) := by
      calc kolyvaginDerivOp d₀ σ₀ * kolyvaginDerivOp d₁ σ₁ * ((σ₀ - 1) * (σ₁ - 1))
          = (kolyvaginDerivOp d₀ σ₀ * (σ₀ - 1)) * (kolyvaginDerivOp d₁ σ₁ * (σ₁ - 1)) := by ring
        _ = ((d₀ : R) - N₀) * ((d₁ : R) - N₁) := by
            rw [kolyvaginDerivOp_mul_sub_one hσ₀, kolyvaginDerivOp_mul_sub_one hσ₁]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk (N₀ * N₁)
    rw [Submodule.Quotient.eq, mem_modSubmodule_iff]
    refine ⟨kolyvaginDerivOp d₀ σ₀ * kolyvaginDerivOp d₁ σ₁ * P₁ +
      (q₀ : R) * ((M : R) * (q₁ : R)) - (q₀ : R) * N₁ - (q₁ : R) * N₀, ?_⟩
    rw [hD, mul_add, htel, hd₀', hd₁', smul_eq_mul]; ring
  rw [hprod_eq]
  exact mk_ne_zero_modSubmodule_of_coeff_one hM
    (coeff_one_prod_cyclicNorm_pair (d₀ := d₀) (d₁ := d₁))

/-- **Concrete Realization 3**: Explicit non-trivial mod-`3` Kolyvagin descent on
`ℤ[ℤ/3ℤ × ℤ/6ℤ]` (`d_0 = 3`, `d_1 = 6`, `M = 3 ∣ 3, 6`, `P_0 = P_1 = 3`), verifying Euler-system
norm compatibility, exact `G_{0,1}`-invariance of `κ̄_{0,1}` modulo `3`, and `κ̄_{0,1} ≠ 0`. -/
theorem kolyvaginDescent_mod3_concrete :
    let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 6)
    let R := MonoidAlgebra ℤ G
    ∃ E : EulerNormFamily (Finset.univ : Finset (Fin 2)) R R,
      E.order = ![3, 6] ∧ E.eulerFactor = ![(3 : R), (3 : R)] ∧
      E.derivClassMod 3 Finset.univ ∈ fixedSubmodule Finset.univ E.gen ∧
      E.derivClassMod 3 Finset.univ ≠ 0 := by
  intro G R
  let E := mkPairEulerNormFamily 3 6 3 (3 : R) rfl
  refine ⟨E, rfl, rfl, ?_, ?_⟩
  · refine E.derivClassMod_fixed_of_dvd Finset.Subset.rfl ?_ ?_
    · intro ℓ _; fin_cases ℓ <;> simp [E, mkPairEulerNormFamily]
    · intro ℓ _; fin_cases ℓ <;> exact ⟨1, by simp [E, mkPairEulerNormFamily]⟩
  · exact mkPairEulerNormFamily_derivClassMod_ne_zero (by decide) (by decide)
      (by decide) (3 : R) rfl

/-- **Concrete Realization 4**: Explicit mod-`5` polynomial-Euler-factor Kolyvagin descent on
`ℤ[ℤ/5ℤ × ℤ/5ℤ]` with non-constant Euler factor `P_1 = f_1(σ_0) = 6 - σ_0` (`5 ∣ f_1(1)` yet
`5 ∤ P_1` in `ℤ[G]`), verifying Rubin's inductive Lemma 4.4.2, non-vanishing of `κ̄_{0,1}` mod `5`,
and exact generator-change scaling for `(u_0, u_1) = (2, 2)`, `(v_0, v_1) = (3, 3)`. -/
theorem kolyvaginDescent_mod5_poly_eulerFactor_concrete :
    let G := Multiplicative (ZMod 5) × Multiplicative (ZMod 5)
    let R := MonoidAlgebra ℤ G
    let σ₀ : R := MonoidAlgebra.single (cyclicGen 5, 1) 1
    ∃ E : EulerNormFamily (Finset.univ : Finset (Fin 2)) R R,
      E.order = ![5, 5] ∧ E.eulerFactor = ![(5 : R), (6 : R) - σ₀] ∧
      ¬ ((5 : R) ∣ E.eulerFactor 1) ∧
      (∀ T ⊆ Finset.univ, E.derivClassMod 5 T ∈ fixedSubmodule Finset.univ E.gen) ∧
      E.derivClassMod 5 Finset.univ ≠ 0 ∧
      ((Submodule.Quotient.mk
          (prodKolyvaginDeriv Finset.univ E.order (fun ℓ ↦ E.gen ℓ ^ 2) • E.classAt Finset.univ) :
          R ⧸ modSubmodule R 5 R) =
        (9 : R) • E.derivClassMod 5 Finset.univ) := by
  intro G R σ₀
  have hσ₀ : σ₀ ^ 5 = 1 := by
    change MonoidAlgebra.single (cyclicGen 5, (1 : Multiplicative (ZMod 5))) (1 : ℤ) ^ 5 = 1
    rw [MonoidAlgebra.single_pow, Prod.pow_def, cyclicGen_pow_eq_one 5, one_pow, one_pow]; rfl
  have hP₁N₀ : ((6 : R) - σ₀) * cyclicNormOp 5 σ₀ = (5 : R) * cyclicNormOp 5 σ₀ := by
    rw [sub_mul, mul_cyclicNormOp_of_pow_eq_one hσ₀]; ring
  let E := mkPairEulerNormFamily 5 5 5 ((6 : R) - σ₀) hP₁N₀
  have hndvd : ¬ ((5 : R) ∣ E.eulerFactor 1) := by
    rintro ⟨y, hy⟩
    let g₀ : G := (cyclicGen 5, 1)
    have hcoeff := congrArg (fun f : R ↦ f.coeff g₀) hy
    have hlhs : (E.eulerFactor 1).coeff g₀ = -1 := by
      have hg₀_ne : (1 : G) ≠ g₀ := fun h ↦
        (by decide : (0 : ZMod 5) ≠ 1) (Multiplicative.ofAdd.injective (congrArg Prod.fst h))
      have h6 : (6 : MonoidAlgebra ℤ G) = MonoidAlgebra.single (1 : G) (6 : ℤ) := by
        rw [← map_ofNat (MonoidAlgebra.singleOneRingHom (R := ℤ) (M := G)) 6]; rfl
      change ((6 : MonoidAlgebra ℤ G) - MonoidAlgebra.single g₀ 1).coeff g₀ = -1
      rw [h6]; simp [hg₀_ne]
    have hrhs : ((5 : R) * y).coeff g₀ = 5 * y.coeff g₀ := by
      rw [show (5 : R) * y = (5 : ℤ) • y by
        rw [show (5 : R) = ((5 : ℤ) : R) by simp, zsmul_eq_mul]]
      exact zsmul_eq_mul (y.coeff g₀) (5 : ℤ)
    rw [hlhs, hrhs] at hcoeff; omega
  let f : Fin 2 → Polynomial ℤ := ![Polynomial.C 5, Polynomial.C 6 - Polynomial.X]
  let frob : Fin 2 → R := ![(1 : R), σ₀]
  have hfix : ∀ T ⊆ (Finset.univ : Finset (Fin 2)),
      E.derivClassMod 5 T ∈ fixedSubmodule Finset.univ E.gen := by
    refine E.derivClassMod_fixed_of_frob_in_group f frob ?_ ?_ ?_ ?_
    · intro ℓ _; fin_cases ℓ <;> simp [E, mkPairEulerNormFamily]
    · intro ℓ _; fin_cases ℓ <;> simp [E, mkPairEulerNormFamily, f, frob, map_ofNat]
    · intro ℓ _; fin_cases ℓ <;> simp [f]
    · intro ℓ _
      fin_cases ℓ
      · exact ⟨fun _ ↦ 0, by simp [frob]⟩
      · refine ⟨fun q ↦ if q = 0 then 1 else 0, ?_⟩
        have hU : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        simp [frob, hU, E, mkPairEulerNormFamily, σ₀]
  have hne : E.derivClassMod 5 Finset.univ ≠ 0 :=
    mkPairEulerNormFamily_derivClassMod_ne_zero (by decide) (by decide) (by decide)
      ((6 : R) - σ₀) hP₁N₀
  have hchg : (Submodule.Quotient.mk
        (prodKolyvaginDeriv Finset.univ E.order (fun ℓ ↦ E.gen ℓ ^ 2) • E.classAt Finset.univ) :
        R ⧸ modSubmodule R 5 R) =
      (9 : R) • E.derivClassMod 5 Finset.univ := by
    have hch := E.derivClassMod_changeGen (M := 5) (T := Finset.univ) Finset.Subset.rfl
      (u := fun _ ↦ 2) (v := fun _ ↦ 3)
      (fun ℓ _ ↦ by dsimp only [E, mkPairEulerNormFamily]; fin_cases ℓ <;> decide)
      (fun ℓ _ ↦ by dsimp only [E, mkPairEulerNormFamily]; fin_cases ℓ <;> decide)
      (fun ℓ _ ↦ by dsimp only [E, mkPairEulerNormFamily]; fin_cases ℓ <;> decide)
    have hprod9 : (∏ _ℓ ∈ (Finset.univ : Finset (Fin 2)), (3 : R)) = (9 : R) := by
      rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
        Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    simpa [hprod9] using hch
  exact ⟨E, rfl, rfl, hndvd, hfix, hne, hchg⟩

/-- **Sharp Counterexample 1**: When `M ∤ d_ℓ` (`M = 2`, `d = 3`), even with exact Euler norm
vanishing `N_3 • c = 0`, Kolyvagin's derivative class fails `G`-invariance modulo `2`:
`(σ - 1) * D_3(σ) * (1 - σ) ≠ 0` in `(ZMod 2)[ℤ/3ℤ]`. -/
theorem counterexample_modulus_not_dividing_order :
    let G := Multiplicative (ZMod 3)
    let σ : MonoidAlgebra (ZMod 2) G := MonoidAlgebra.single (cyclicGen 3) 1
    let c : MonoidAlgebra (ZMod 2) G := 1 - σ
    cyclicNormOp 3 σ * c = 0 ∧ (σ - 1) * (kolyvaginDerivOp 3 σ * c) ≠ 0 := by
  intro G σ c
  have hpow : σ ^ 3 = 1 := by
    change MonoidAlgebra.single (cyclicGen 3) (1 : ZMod 2) ^ 3 = 1
    rw [MonoidAlgebra.single_pow, cyclicGen_pow_eq_one 3, one_pow]; rfl
  have hnorm0 : cyclicNormOp 3 σ * c = 0 := by
    have h := cyclicNormOp_mul_sub_one 3 σ
    rw [hpow, sub_self] at h
    calc cyclicNormOp 3 σ * (1 - σ) = -(cyclicNormOp 3 σ * (σ - 1)) := by ring
      _ = 0 := by rw [h, neg_zero]
  refine ⟨hnorm0, ?_⟩
  have h3 : ((3 : ℕ) : MonoidAlgebra (ZMod 2) G) = 1 := by
    rw [← map_natCast (MonoidAlgebra.singleOneRingHom (R := ZMod 2) (M := G)) 3,
      show ((3 : ℕ) : ZMod 2) = 1 by decide, map_one]
  rw [← mul_assoc, sub_one_mul_kolyvaginDerivOp hpow, sub_mul, hnorm0, sub_zero, h3, one_mul]
  intro h0
  have hc := congrArg (fun f : MonoidAlgebra (ZMod 2) G ↦ f.coeff (1 : G)) h0
  have h1ne : cyclicGen 3 ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h)
  have h1 : (1 : MonoidAlgebra (ZMod 2) G).coeff (1 : G) = 1 := by
    change (MonoidAlgebra.single (1 : G) (1 : ZMod 2)).coeff (1 : G) = 1; simp
  have hσ1 : σ.coeff (1 : G) = 0 := by
    change (MonoidAlgebra.single (cyclicGen 3) (1 : ZMod 2)).coeff (1 : G) = 0; simp [h1ne]
  rw [show c.coeff (1 : G) = 1 by
    change (1 - σ).coeff (1 : G) = 1
    rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h1, hσ1, sub_zero]] at hc
  exact (by decide : (1 : ZMod 2) ≠ 0) hc

/-- **Sharp Counterexample 2**: Even when `M ∣ d_ℓ` (`M = 3`, `d = 3`), omitting Euler norm
compatibility (`N_3 • c ≢ 0 mod 3`) breaks `G`-invariance of `D_3(σ) • c` modulo `3`:
`(σ - 1) * D_3(σ) * 1 ≠ 0` in `(ZMod 3)[ℤ/3ℤ]`. -/
theorem counterexample_missing_norm_compatibility :
    let G := Multiplicative (ZMod 3)
    let σ : MonoidAlgebra (ZMod 3) G := MonoidAlgebra.single (cyclicGen 3) 1
    cyclicNormOp 3 σ * (1 : MonoidAlgebra (ZMod 3) G) ≠ 0 ∧
      (σ - 1) * (kolyvaginDerivOp 3 σ * (1 : MonoidAlgebra (ZMod 3) G)) ≠ 0 := by
  intro G σ
  have hpow : σ ^ 3 = 1 := by
    change MonoidAlgebra.single (cyclicGen 3) (1 : ZMod 3) ^ 3 = 1
    rw [MonoidAlgebra.single_pow, cyclicGen_pow_eq_one 3, one_pow]; rfl
  have h3 : ((3 : ℕ) : MonoidAlgebra (ZMod 3) G) = 0 := by
    rw [← map_natCast (MonoidAlgebra.singleOneRingHom (R := ZMod 3) (M := G)) 3,
      ZMod.natCast_self, map_zero]
  have hNne : cyclicNormOp 3 σ ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : MonoidAlgebra (ZMod 3) G ↦ f.coeff (1 : G)) h0
    have h1ne : cyclicGen 3 ≠ 1 := fun h ↦
      (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h)
    have h2ne : cyclicGen 3 ^ 2 ≠ 1 := fun h ↦
      (by decide : (2 : ZMod 3) ≠ 0)
        (by simpa [cyclicGen, nsmul_eq_mul] using Multiplicative.ofAdd.injective h)
    have hsum : (cyclicNormOp 3 σ).coeff (1 : G) = 1 := by
      simp only [cyclicNormOp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, pow_zero, pow_one, MonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [show (1 : MonoidAlgebra (ZMod 3) G).coeff (1 : G) = 1 by
          change (MonoidAlgebra.single (1 : G) (1 : ZMod 3)).coeff (1 : G) = 1; simp,
        show σ.coeff (1 : G) = 0 by
          change (MonoidAlgebra.single (cyclicGen 3) (1 : ZMod 3)).coeff (1 : G) = 0; simp [h1ne],
        show (σ ^ 2).coeff (1 : G) = 0 by
          change (MonoidAlgebra.single (cyclicGen 3) (1 : ZMod 3) ^ 2).coeff (1 : G) = 0
          rw [MonoidAlgebra.single_pow, one_pow]; simp [h2ne]]
      decide
    rw [hsum] at hc; exact (by decide : (1 : ZMod 3) ≠ 0) hc
  refine ⟨by simpa using hNne, ?_⟩
  rw [mul_one, sub_one_mul_kolyvaginDerivOp hpow, h3, zero_sub, neg_ne_zero]
  exact hNne

/-- **Sharp Counterexample 3**: Non-commuting finite-order operators fail product derivative
symmetry: `A = ![![1, 0], ![0, -1]]` (`A ^ 2 = 1`) and `B = ![![0, -1], ![1, -1]]` (`B ^ 3 = 1`)
satisfy `D_2(A) * D_3(B) ≠ D_3(B) * D_2(A)`. -/
theorem counterexample_noncommuting_operators :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℤ := ![![0, -1], ![1, -1]]
    A ^ 2 = 1 ∧ B ^ 3 = 1 ∧
      kolyvaginDerivOp 2 A * kolyvaginDerivOp 3 B ≠
        kolyvaginDerivOp 3 B * kolyvaginDerivOp 2 A := by
  intro A B
  refine ⟨by rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide,
    by rw [pow_succ, pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide, fun hEq ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hEq
  revert h01; decide

end ConcreteRealizationsAndCounterexamples

end PaperLib.NumberTheory.Iwasawa.RubinEulerSystem
