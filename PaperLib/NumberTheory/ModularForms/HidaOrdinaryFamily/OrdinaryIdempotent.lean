/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hida's Ordinary Idempotent, Exact Fitting Decomposition, Inverse Limits, and Slope-0 Criterion

Algebraic theory of Hida's ordinary projector `e_ord = lim_{n → ∞} U^{n!}` on finite `R`-modules,
projective limits of finite `R`-modules, and finite-rank `ℤ_[p]`-modules, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Eventual constancy of `U^{n!}`**: pure pigeonhole on finite power orbits proves
   `eventually_pow_factorial_const` and stabilization of `u^{n!}` for `n ≥ max a d` (and
   `n ≥ Nat.card A`), defines `hidaIdemp U`, and identifies `hidaIdemp U = U ^ m` for any positive
   idempotent power `U ^ m`.
2. **Idempotence, commutation, and functoriality**: `hidaIdemp U ∘ₗ hidaIdemp U = hidaIdemp U`,
   commutation with `U` and every `T` commuting with `U`, unit/nilpotent/power/product laws, and
   equivariant functoriality `f ∘ₗ hidaIdemp U = hidaIdemp V ∘ₗ f`.
3. **Exact Hida ordinary–nilpotent decomposition**: splits `M = ordinarySubmodule U ⊕
   nilpotentSubmodule U`, constructs the `R`-linear automorphism `ordinaryAut U`, proves nilpotence
   on `M^nil`, characterizes `M^ord = ⨅ k, range (U ^ k)` and `M^nil = ⨆ k, ker (U ^ k)` with
   uniqueness, and proves exactness of Hida's ordinary functor.
4. **Inverse-limit compatibility & `ℤ_[p]`-lifting**: proves `π_k ∘ₗ e_{k + 1} = e_k ∘ₗ π_k`,
   splits `projLimit M π = M^ord ⊕ M^nil` (`U_∞` invertible on `M^ord`, topologically nilpotent on
   `M^nil`), and lifts to `padicHidaIdemp` on `Fin d → ℤ_[p]` via `ℤ_[p] ≃ lim_k ZMod (p ^ k)`.
5. **Slope-`0` eigenform criterion**: over `ZMod (p ^ k)` (`k ≥ 1`) and `ℤ_[p]`, a nonzero
   eigenvector `U v = a • v` lies in the ordinary submodule iff `IsUnit a` (`‖a‖ = 1`), while
   positive slope `p ∣ a` forces `e_ord v = 0`.
6. **Concrete realizations & sharp counterexamples**: `2 × 2` and `3 × 3` mixed-slope matrices over
   `ZMod 9`, `ZMod 25`, `ZMod 27`, `ZMod 49`, the `ZMod (3 ^ k)` / `ℤ_[3]` tower, non-stabilization
   on `ℤ[X]`, positive-slope annihilation, and non-commutation failure.

## References

* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, Ann. Sci. ÉNS **19** (1986),
  231–273.
* H. Hida, *Galois representations into `GL_2(ℤ_p[[X]])` attached to ordinary cusp forms*,
  Invent. Math. **85** (1986), 545–613.
* A. Wiles, *On ordinary `λ`-adic representations associated to modular forms*, Invent. Math.
  **94** (1988), 529–573.

## Tags

Hida theory, ordinary projector, Fitting decomposition, inverse limit, p-adic lifting, slope zero
-/

public noncomputable section

open scoped BigOperators
open Filter

namespace PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily

/-! ### 1. Eventual Constancy of `u^{n!}` in Finite Monoids and Endomorphism Rings -/

section FiniteMonoidStabilization

variable {A : Type*} [Monoid A]

/-- If `u ^ (a + d) = u ^ a`, shifting by any multiple of `d` preserves `u ^ k` for `k ≥ a`. -/
theorem pow_add_mul_eq {u : A} {a d : ℕ} (h : u ^ (a + d) = u ^ a) {k : ℕ} (hk : a ≤ k)
    (q : ℕ) : u ^ (k + q * d) = u ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : k + (q + 1) * d = (k - a) + (a + d) + q * d := by rw [add_mul, one_mul]; omega
    rw [h1, pow_add, pow_add, h, ← pow_add, show k - a + a = k by omega, ← pow_add]; exact ih

/-- If `u ^ (a + d) = u ^ a` with `a ≤ m` and `d ∣ m`, then `u ^ m` is idempotent. -/
theorem pow_mul_self_of_dvd {u : A} {a d m : ℕ} (h : u ^ (a + d) = u ^ a) (ham : a ≤ m)
    (hdm : d ∣ m) : u ^ m * u ^ m = u ^ m := by
  rcases hdm with ⟨q, rfl⟩
  rw [← pow_add, show d * q = q * d from mul_comm d q]
  exact pow_add_mul_eq h (by rwa [mul_comm]) q

/-- Any two factorials `m!` and `n!` above `max a d` give the same power of `u` whenever
`u ^ (a + d) = u ^ a` and `0 < d`. -/
theorem pow_factorial_eq_of_le {u : A} {a d m n : ℕ} (h : u ^ (a + d) = u ^ a) (hd : 0 < d)
    (hm : max a d ≤ m) (hn : max a d ≤ n) : u ^ m.factorial = u ^ n.factorial := by
  rcases Nat.dvd_factorial hd (le_trans (le_max_right a d) hm) with ⟨qm, hqm⟩
  rcases Nat.dvd_factorial hd (le_trans (le_max_right a d) hn) with ⟨qn, hqn⟩
  have h1 : u ^ (m.factorial + n.factorial) = u ^ m.factorial := by
    rw [hqn, mul_comm]
    exact pow_add_mul_eq h ((le_trans (le_max_left a d) hm).trans (Nat.self_le_factorial m)) qn
  have h2 : u ^ (n.factorial + m.factorial) = u ^ n.factorial := by
    rw [hqm, mul_comm]
    exact pow_add_mul_eq h ((le_trans (le_max_left a d) hn).trans (Nat.self_le_factorial n)) qm
  rw [← h1, add_comm, h2]

/-- In a finite monoid `A`, every element `u : A` satisfies `u ^ (a + d) = u ^ a` with
`a < Nat.card A` and `0 < d ≤ Nat.card A`. -/
theorem exists_pow_add_eq_of_finite [Finite A] (u : A) :
    ∃ a d : ℕ, a < Nat.card A ∧ 0 < d ∧ d ≤ Nat.card A ∧ u ^ (a + d) = u ^ a := by
  have _ : Fintype A := Fintype.ofFinite A
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card A + 1) ↦ u ^ k.val) (by simp)
  rw [Nat.card_eq_fintype_card]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨i.val, j.val - i.val, by omega, by omega, by omega, by
      rw [Nat.add_sub_of_le (le_of_lt hlt), hij.symm]⟩
  · exact ⟨j.val, i.val - j.val, by omega, by omega, by omega, by
      rw [Nat.add_sub_of_le (le_of_lt hgt), hij]⟩

/-- Quantitative stabilization bound: for every `n ≥ Nat.card A`, `u ^ n! = u ^ (Nat.card A)!`. -/
theorem pow_factorial_eq_pow_card_factorial [Finite A] (u : A) {n : ℕ} (hn : Nat.card A ≤ n) :
    u ^ n.factorial = u ^ (Nat.card A).factorial := by
  obtain ⟨a, d, ha, hd, hdle, heq⟩ := exists_pow_add_eq_of_finite u
  have hmax : max a d ≤ Nat.card A := max_le (le_of_lt ha) hdle
  exact pow_factorial_eq_of_le heq hd (hmax.trans hn) hmax

/-- In a finite monoid `A`, `u ^ (Nat.card A)!` is idempotent. -/
theorem isIdempotentElem_pow_card_factorial [Finite A] (u : A) :
    IsIdempotentElem (u ^ (Nat.card A).factorial) := by
  obtain ⟨a, d, ha, hd, hdle, heq⟩ := exists_pow_add_eq_of_finite u
  exact pow_mul_self_of_dvd heq ((le_of_lt ha).trans (Nat.self_le_factorial _))
    (Nat.dvd_factorial hd hdle)

/-- Uniqueness of the idempotent positive power in a finite monoid: if `0 < m` and `u ^ m` is
idempotent, then `u ^ m = u ^ (Nat.card A)!`. -/
theorem pow_card_factorial_eq_of_isIdempotentElem [Finite A] {u : A} {m : ℕ} (hm : 0 < m)
    (hidem : IsIdempotentElem (u ^ m)) : u ^ (Nat.card A).factorial = u ^ m := by
  set N := max m (Nat.card A)
  rcases Nat.dvd_factorial hm (le_max_left m (Nat.card A)) with ⟨q, hq⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h ↦
    (Nat.factorial_pos N).ne' (by rw [h, mul_zero] at hq; exact hq)
  rw [← pow_factorial_eq_pow_card_factorial u (le_max_right m (Nat.card A)), hq, pow_mul,
    show q = q - 1 + 1 from (Nat.sub_add_cancel hqpos).symm]
  exact hidem.pow_succ_eq (q - 1)

/-- Eventual constancy of `u ^ n!` in any finite monoid `A`. -/
theorem exists_stabilization_threshold_factorial [Finite A] (u : A) :
    ∃ N : ℕ, ∀ n ≥ N, u ^ n.factorial = u ^ N.factorial :=
  ⟨Nat.card A, fun _ hn ↦ pow_factorial_eq_pow_card_factorial u hn⟩

/-- Filter formulation of eventual constancy of `u ^ n!` in a finite monoid `A`. -/
theorem eventually_pow_factorial_const [Finite A] (u : A) :
    ∀ᶠ n : ℕ in atTop, u ^ n.factorial = u ^ (Nat.card A).factorial :=
  Filter.eventually_atTop.mpr ⟨Nat.card A, fun _ hn ↦ pow_factorial_eq_pow_card_factorial u hn⟩

end FiniteMonoidStabilization

/-! ### 2. Hida's Ordinary Projector `hidaIdemp` on Finite `R`-Modules -/

section HidaIdempotentCore

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The endomorphism ring `Module.End R M` of a finite `R`-module `M` is finite. -/
private theorem finite_moduleEnd [Finite M] : Finite (Module.End R M) :=
  Finite.of_injective (fun f : Module.End R M ↦ (f : M → M)) DFunLike.coe_injective

/-- **Hida's ordinary projector `e_ord = lim_{n → ∞} U^{n!}`** on any finite `R`-module `M`,
defined canonically as the stabilized factorial power `U ^ (Fintype.card (Module.End R M))!`. -/
@[expose] def hidaIdemp [Finite M] (U : Module.End R M) : Module.End R M :=
  U ^ (@Fintype.card (Module.End R M)
    (@Fintype.ofFinite _ (Finite.of_injective (fun f : Module.End R M ↦ (f : M → M))
      DFunLike.coe_injective))).factorial

private theorem hidaIdemp_eq_natCard [Finite M] (U : Module.End R M) :
    hidaIdemp U = U ^ (Nat.card (Module.End R M)).factorial := by
  let _ : Fintype (Module.End R M) := @Fintype.ofFinite _ finite_moduleEnd
  rw [hidaIdemp, Nat.card_eq_fintype_card]

/-- **Complementary nilpotent projector `1 - e_ord`** on a finite `R`-module `M`. -/
@[expose] def nilpotentIdemp [Finite M] (U : Module.End R M) : Module.End R M := 1 - hidaIdemp U

/-- Explicit factorial stabilization: `n ≥ Nat.card (Module.End R M) → U ^ n! = hidaIdemp U`. -/
theorem hidaIdemp_eq_pow_factorial_of_ge [Finite M] (U : Module.End R M) {n : ℕ}
    (hn : Nat.card (Module.End R M) ≤ n) : U ^ n.factorial = hidaIdemp U := by
  let _ : Finite (Module.End R M) := finite_moduleEnd
  rw [hidaIdemp_eq_natCard]; exact pow_factorial_eq_pow_card_factorial U hn

/-- Eventual constancy of `U ^ n!` to `hidaIdemp U` along `Filter.atTop`. -/
theorem hidaIdemp_eventually_eq_pow_factorial [Finite M] (U : Module.End R M) :
    ∀ᶠ n : ℕ in atTop, U ^ n.factorial = hidaIdemp U :=
  Filter.eventually_atTop.mpr ⟨_, fun _ hn ↦ hidaIdemp_eq_pow_factorial_of_ge U hn⟩

/-- If `U ^ (a + d) = U ^ a` with `0 < d`, then `U ^ n! = hidaIdemp U` for every `n ≥ max a d`. -/
theorem hidaIdemp_eq_pow_factorial_of_period [Finite M] {U : Module.End R M} {a d n : ℕ}
    (h : U ^ (a + d) = U ^ a) (hd : 0 < d) (hn : max a d ≤ n) :
    U ^ n.factorial = hidaIdemp U :=
  (pow_factorial_eq_of_le h hd hn (le_max_left _ _)).trans
    (hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _))

/-- **Exact finite-power identification**: `0 < m` and `U ^ m` idempotent imply `e_ord = U ^ m`. -/
theorem hidaIdemp_eq_pow_of_isIdempotentElem [Finite M] {U : Module.End R M} {m : ℕ} (hm : 0 < m)
    (hidem : IsIdempotentElem (U ^ m)) : hidaIdemp U = U ^ m := by
  let _ : Finite (Module.End R M) := finite_moduleEnd
  rw [hidaIdemp_eq_natCard]; exact pow_card_factorial_eq_of_isIdempotentElem hm hidem

/-- `hidaIdemp U` is an idempotent element of `Module.End R M`. -/
theorem isIdempotentElem_hidaIdemp [Finite M] (U : Module.End R M) :
    IsIdempotentElem (hidaIdemp U) := by
  let _ : Finite (Module.End R M) := finite_moduleEnd
  rw [hidaIdemp_eq_natCard]; exact isIdempotentElem_pow_card_factorial U

/-- Compositional idempotence `hidaIdemp U ∘ₗ hidaIdemp U = hidaIdemp U`. -/
@[simp] theorem hidaIdemp_comp_self [Finite M] (U : Module.End R M) :
    hidaIdemp U ∘ₗ hidaIdemp U = hidaIdemp U := isIdempotentElem_hidaIdemp U

/-- Pointwise idempotence `hidaIdemp U (hidaIdemp U v) = hidaIdemp U v`. -/
@[simp] theorem hidaIdemp_apply_hidaIdemp [Finite M] (U : Module.End R M) (v : M) :
    hidaIdemp U (hidaIdemp U v) = hidaIdemp U v := LinearMap.congr_fun (hidaIdemp_comp_self U) v

/-- `hidaIdemp U` commutes with `U`. -/
theorem hidaIdemp_commute_self [Finite M] (U : Module.End R M) : Commute (hidaIdemp U) U :=
  Commute.pow_left (Commute.refl U) _

/-- Pointwise commutation `hidaIdemp U (U v) = U (hidaIdemp U v)`. -/
theorem hidaIdemp_apply_end [Finite M] (U : Module.End R M) (v : M) :
    hidaIdemp U (U v) = U (hidaIdemp U v) := LinearMap.congr_fun (hidaIdemp_commute_self U) v

/-- `hidaIdemp U` commutes with every endomorphism `T` that commutes with `U`. -/
theorem hidaIdemp_commute_of_commute [Finite M] {T U : Module.End R M} (hTU : Commute T U) :
    Commute T (hidaIdemp U) := Commute.pow_right hTU _

/-- Operator form: `T ∘ₗ U = U ∘ₗ T → T ∘ₗ hidaIdemp U = hidaIdemp U ∘ₗ T`. -/
theorem comp_hidaIdemp_of_commute [Finite M] {T U : Module.End R M} (hTU : T ∘ₗ U = U ∘ₗ T) :
    T ∘ₗ hidaIdemp U = hidaIdemp U ∘ₗ T := hidaIdemp_commute_of_commute hTU

/-- `hidaIdemp 0 = 0`. -/
@[simp] theorem hidaIdemp_zero [Finite M] : hidaIdemp (0 : Module.End R M) = 0 := by
  simpa using hidaIdemp_eq_pow_of_isIdempotentElem (U := (0 : Module.End R M)) (m := 1)
    Nat.one_pos (by simp [IsIdempotentElem])

/-- `hidaIdemp 1 = 1`. -/
@[simp] theorem hidaIdemp_one [Finite M] : hidaIdemp (1 : Module.End R M) = 1 := by
  simpa using hidaIdemp_eq_pow_of_isIdempotentElem (U := (1 : Module.End R M)) (m := 1)
    Nat.one_pos (by simp [IsIdempotentElem])

/-- `hidaIdemp U = 1 ↔ IsUnit U`. -/
theorem hidaIdemp_eq_one_iff_isUnit [Finite M] {U : Module.End R M} :
    hidaIdemp U = 1 ↔ IsUnit U := by
  refine ⟨fun h ↦ ?_, fun hU ↦ ?_⟩
  · set N := max 2 (Nat.card (Module.End R M))
    have hN : U ^ N.factorial = 1 := (hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _)).trans h
    have hf : 1 ≤ N.factorial := Nat.factorial_pos N
    exact ⟨⟨U, U ^ (N.factorial - 1), by rw [← pow_succ', Nat.sub_add_cancel hf, hN],
      by rw [← pow_succ, Nat.sub_add_cancel hf, hN]⟩, rfl⟩
  · rcases hU.pow (Nat.card (Module.End R M)).factorial with ⟨e, he⟩
    rw [← hidaIdemp_eq_natCard] at he
    have hmul : (e : Module.End R M) * e = e := he ▸ isIdempotentElem_hidaIdemp U
    exact he.symm.trans (by
      simpa [mul_assoc] using congr_arg (((e⁻¹ : (Module.End R M)ˣ) : Module.End R M) * ·) hmul)

/-- `hidaIdemp U = 0 ↔ IsNilpotent U`. -/
theorem hidaIdemp_eq_zero_iff_isNilpotent [Finite M] {U : Module.End R M} :
    hidaIdemp U = 0 ↔ IsNilpotent U := by
  refine ⟨fun h ↦ ⟨(Nat.card (Module.End R M)).factorial, (hidaIdemp_eq_natCard U).symm.trans h⟩,
    fun ⟨k, hk⟩ ↦ ?_⟩
  cases k with
  | zero =>
    have _ : Subsingleton (Module.End R M) := subsingleton_of_zero_eq_one (by simpa using hk.symm)
    exact Subsingleton.elim _ _
  | succ k =>
    rw [hidaIdemp_eq_pow_of_isIdempotentElem (Nat.succ_pos k) (by simp [IsIdempotentElem, hk]), hk]

/-- Positive powers share the same Hida idempotent: `hidaIdemp (U ^ k) = hidaIdemp U` (`0 < k`). -/
theorem hidaIdemp_pow [Finite M] (U : Module.End R M) {k : ℕ} (hk : 0 < k) :
    hidaIdemp (U ^ k) = hidaIdemp U := by
  have heq : (U ^ k) ^ (Nat.card (Module.End R M)).factorial = hidaIdemp U := by
    rw [← pow_mul, mul_comm, pow_mul, ← hidaIdemp_eq_natCard]
    simpa [Nat.sub_add_cancel hk] using (isIdempotentElem_hidaIdemp U).pow_succ_eq (k - 1)
  rw [hidaIdemp_eq_pow_of_isIdempotentElem (Nat.factorial_pos _)
    (heq ▸ isIdempotentElem_hidaIdemp U), heq]

/-- `hidaIdemp` is idempotent on `Module.End R M`. -/
@[simp] theorem hidaIdemp_hidaIdemp [Finite M] (U : Module.End R M) :
    hidaIdemp (hidaIdemp U) = hidaIdemp U := by
  rw [hidaIdemp_eq_pow_of_isIdempotentElem (m := 1) Nat.one_pos
    (by simpa [pow_one] using isIdempotentElem_hidaIdemp U), pow_one]

/-- `Commute U V → hidaIdemp (U * V) = hidaIdemp U * hidaIdemp V`. -/
theorem hidaIdemp_mul_of_commute [Finite M] {U V : Module.End R M} (hUV : Commute U V) :
    hidaIdemp (U * V) = hidaIdemp U * hidaIdemp V := by
  set m := (Nat.card (Module.End R M)).factorial
  have hm : (U * V) ^ m = hidaIdemp U * hidaIdemp V := by
    rw [hidaIdemp_eq_natCard, hidaIdemp_eq_natCard]; exact hUV.mul_pow m
  rw [hidaIdemp_eq_pow_of_isIdempotentElem (Nat.factorial_pos _)
    (hm ▸ (isIdempotentElem_hidaIdemp U).mul_of_commute
      (by rw [hidaIdemp_eq_natCard, hidaIdemp_eq_natCard]; exact (hUV.pow_left m).pow_right m)
      (isIdempotentElem_hidaIdemp V)), hm]

/-- Idempotence and orthogonality of `nilpotentIdemp U = 1 - hidaIdemp U`. -/
theorem nilpotentIdemp_props [Finite M] (U : Module.End R M) :
    nilpotentIdemp U * nilpotentIdemp U = nilpotentIdemp U ∧
      hidaIdemp U * nilpotentIdemp U = 0 ∧ nilpotentIdemp U * hidaIdemp U = 0 ∧
      hidaIdemp U + nilpotentIdemp U = 1 := by
  have he : hidaIdemp U * hidaIdemp U = hidaIdemp U := isIdempotentElem_hidaIdemp U
  refine ⟨?_, ?_, ?_, add_sub_cancel _ _⟩ <;>
    simp only [nilpotentIdemp, mul_sub, sub_mul, mul_one, one_mul, he, sub_self, sub_zero]

/-- Pointwise evaluation of `nilpotentIdemp U`. -/
@[simp] theorem nilpotentIdemp_apply [Finite M] (U : Module.End R M) (v : M) :
    nilpotentIdemp U v = v - hidaIdemp U v := rfl

/-- **Functoriality of `hidaIdemp`**: any equivariant `R`-linear map `f : M →ₗ[R] N` with
`f ∘ₗ U = V ∘ₗ f` intertwines the ordinary projectors: `f ∘ₗ hidaIdemp U = hidaIdemp V ∘ₗ f`. -/
theorem comp_hidaIdemp_eq {N : Type*} [AddCommGroup N] [Module R N] [Finite M] [Finite N]
    {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : f ∘ₗ U = V ∘ₗ f) :
    f ∘ₗ hidaIdemp U = hidaIdemp V ∘ₗ f := by
  have hpow : ∀ k : ℕ, f ∘ₗ (U ^ k) = (V ^ k) ∘ₗ f := fun k ↦ by
    induction k with
    | zero => simp [Module.End.one_eq_id]
    | succ k ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc]
  set n := max (Nat.card (Module.End R M)) (Nat.card (Module.End R N))
  rw [← hidaIdemp_eq_pow_factorial_of_ge U (le_max_left _ _),
    ← hidaIdemp_eq_pow_factorial_of_ge V (le_max_right _ _)]
  exact hpow n.factorial

/-- Pointwise functoriality: `(∀ v, f (U v) = V (f v)) → f (hidaIdemp U v) = hidaIdemp V (f v)`. -/
theorem map_hidaIdemp_apply {N : Type*} [AddCommGroup N] [Module R N] [Finite M] [Finite N]
    {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : ∀ v, f (U v) = V (f v))
    (v : M) : f (hidaIdemp U v) = hidaIdemp V (f v) :=
  LinearMap.congr_fun (comp_hidaIdemp_eq f (LinearMap.ext hf)) v

/-- Compatibility of `hidaIdemp` with conjugation by a linear equivalence `e : M ≃ₗ[R] N`. -/
theorem hidaIdemp_conj {N : Type*} [AddCommGroup N] [Module R N] [Finite M] [Finite N]
    (e : M ≃ₗ[R] N) (U : Module.End R M) :
    hidaIdemp ((e : M →ₗ[R] N) ∘ₗ U ∘ₗ (e.symm : N →ₗ[R] M)) =
      (e : M →ₗ[R] N) ∘ₗ hidaIdemp U ∘ₗ (e.symm : N →ₗ[R] M) :=
  LinearMap.ext fun y ↦ by
    have hf : (e : M →ₗ[R] N) ∘ₗ U =
        ((e : M →ₗ[R] N) ∘ₗ U ∘ₗ (e.symm : N →ₗ[R] M)) ∘ₗ (e : M →ₗ[R] N) := by ext x; simp
    simpa using (LinearMap.congr_fun (comp_hidaIdemp_eq (e : M →ₗ[R] N) hf) (e.symm y)).symm

/-- Compatibility of `hidaIdemp` with direct products `U.prodMap V`. -/
theorem hidaIdemp_prodMap {N : Type*} [AddCommGroup N] [Module R N] [Finite M] [Finite N]
    (U : Module.End R M) (V : Module.End R N) :
    hidaIdemp (U.prodMap V) = (hidaIdemp U).prodMap (hidaIdemp V) :=
  LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
    (by simpa using map_hidaIdemp_apply (LinearMap.fst R M N) (fun _ ↦ rfl) (x, y))
    (by simpa using map_hidaIdemp_apply (LinearMap.snd R M N) (fun _ ↦ rfl) (x, y))

/-- Compatibility of `hidaIdemp` with restriction to a `U`-invariant submodule `W`. -/
theorem hidaIdemp_restrict [Finite M] {U : Module.End R M} {W : Submodule R M}
    (hW : ∀ v ∈ W, U v ∈ W) (w : W) :
    ((hidaIdemp (U.restrict hW) w : W) : M) = hidaIdemp U (w : M) :=
  map_hidaIdemp_apply W.subtype (fun _ ↦ rfl) w

/-- Compatibility of `hidaIdemp` with the quotient endomorphism on `M ⧸ W`. -/
theorem hidaIdemp_mapQ [Finite M] {U : Module.End R M} {W : Submodule R M} [Finite (M ⧸ W)]
    (hW : W ≤ W.comap U) (v : M) :
    hidaIdemp (Submodule.mapQ W W U hW) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (hidaIdemp U v) :=
  (map_hidaIdemp_apply W.mkQ (fun _ ↦ rfl) v).symm

end HidaIdempotentCore

/-! ### 3. Exact Hida Ordinary–Nilpotent (Fitting) Decomposition -/

section OrdinaryNilpotentDecomposition

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Powers of a restricted endomorphism agree with powers of the ambient endomorphism. -/
private theorem restrict_pow_apply {U : Module.End R M} {W : Submodule R M}
    (hW : ∀ v ∈ W, U v ∈ W) (k : ℕ) (w : W) :
    (((U.restrict hW) ^ k) w : M) = (U ^ k) (w : M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact congr_arg U ih

/-- **Hida's ordinary submodule** `M^ord = e_ord(M) = range (hidaIdemp U)`. -/
@[expose] def ordinarySubmodule [Finite M] (U : Module.End R M) : Submodule R M :=
  LinearMap.range (hidaIdemp U)

/-- **Hida's nilpotent (non-ordinary) submodule** `M^nil = ker (hidaIdemp U)`. -/
@[expose] def nilpotentSubmodule [Finite M] (U : Module.End R M) : Submodule R M :=
  LinearMap.ker (hidaIdemp U)

/-- Membership in `ordinarySubmodule U` is characterized by `hidaIdemp U v = v`. -/
theorem mem_ordinarySubmodule_iff [Finite M] {U : Module.End R M} {v : M} :
    v ∈ ordinarySubmodule U ↔ hidaIdemp U v = v :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ hidaIdemp_apply_hidaIdemp U w, fun hv ↦ ⟨v, hv⟩⟩

/-- Membership in `nilpotentSubmodule U` is characterized by `hidaIdemp U v = 0`. -/
theorem mem_nilpotentSubmodule_iff [Finite M] {U : Module.End R M} {v : M} :
    v ∈ nilpotentSubmodule U ↔ hidaIdemp U v = 0 := Iff.rfl

/-- `nilpotentSubmodule U` coincides with `range (nilpotentIdemp U)`. -/
theorem nilpotentSubmodule_eq_range_nilpotentIdemp [Finite M] (U : Module.End R M) :
    nilpotentSubmodule U = LinearMap.range (nilpotentIdemp U) := by
  ext v; refine ⟨fun hv ↦ ⟨v, by simp [mem_nilpotentSubmodule_iff.mp hv]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  rw [← hw, mem_nilpotentSubmodule_iff, nilpotentIdemp_apply, map_sub, hidaIdemp_apply_hidaIdemp,
    sub_self]

/-- **Exact Hida ordinary–nilpotent complementarity**:
`ordinarySubmodule U` and `nilpotentSubmodule U` are complementary submodules of `M`. -/
theorem isCompl_ordinarySubmodule_nilpotentSubmodule [Finite M] (U : Module.End R M) :
    IsCompl (ordinarySubmodule U) (nilpotentSubmodule U) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun v ⟨ho, hn⟩ ↦ (Submodule.mem_bot R).mpr <|
      (mem_ordinarySubmodule_iff.mp ho).symm.trans (mem_nilpotentSubmodule_iff.mp hn),
    fun v _ ↦ by
      rw [show v = hidaIdemp U v + nilpotentIdemp U v by simp]
      exact Submodule.add_mem_sup ⟨v, rfl⟩
        ((nilpotentSubmodule_eq_range_nilpotentIdemp U).symm ▸ ⟨v, rfl⟩)⟩

/-- Explicit `R`-linear direct-sum splitting `M ≃ₗ[R] ordinarySubmodule U × nilpotentSubmodule U`.
-/
@[expose] def ordinaryNilpotentEquiv [Finite M] (U : Module.End R M) :
    M ≃ₗ[R] ordinarySubmodule U × nilpotentSubmodule U where
  toFun v := (⟨hidaIdemp U v, ⟨v, rfl⟩⟩,
    ⟨nilpotentIdemp U v, (nilpotentSubmodule_eq_range_nilpotentIdemp U).symm ▸ ⟨v, rfl⟩⟩)
  invFun p := p.1.1 + p.2.1
  map_add' _ _ := by ext <;> simp [map_add]
  map_smul' _ _ := by ext <;> simp [map_smul]
  left_inv _ := by simp
  right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
    rw [mem_ordinarySubmodule_iff] at hx; rw [mem_nilpotentSubmodule_iff] at hy
    ext <;> simp [map_add, hx, hy]

/-- Cardinality factorization `Nat.card M = Nat.card M^ord * Nat.card M^nil`. -/
theorem card_eq_mul_card_ordinary_nilpotent [Finite M] (U : Module.End R M) :
    Nat.card M = Nat.card (ordinarySubmodule U) * Nat.card (nilpotentSubmodule U) := by
  rw [Nat.card_congr (ordinaryNilpotentEquiv U).toEquiv, Nat.card_prod]

/-- `ordinarySubmodule U` is stable under `U`. -/
theorem mapsTo_ordinarySubmodule [Finite M] (U : Module.End R M) :
    ∀ v ∈ ordinarySubmodule U, U v ∈ ordinarySubmodule U := fun v hv ↦ by
  rw [mem_ordinarySubmodule_iff] at hv ⊢; rw [hidaIdemp_apply_end, hv]

/-- `nilpotentSubmodule U` is stable under `U`. -/
theorem mapsTo_nilpotentSubmodule [Finite M] (U : Module.End R M) :
    ∀ v ∈ nilpotentSubmodule U, U v ∈ nilpotentSubmodule U := fun v hv ↦ by
  rw [mem_nilpotentSubmodule_iff] at hv ⊢; rw [hidaIdemp_apply_end, hv, map_zero]

/-- Any operator `T` commuting with `U` preserves `ordinarySubmodule U` & `nilpotentSubmodule U`.
-/
theorem mapsTo_ordinary_nilpotent_of_commute [Finite M] {T U : Module.End R M}
    (hTU : T ∘ₗ U = U ∘ₗ T) :
    (∀ v ∈ ordinarySubmodule U, T v ∈ ordinarySubmodule U) ∧
      (∀ v ∈ nilpotentSubmodule U, T v ∈ nilpotentSubmodule U) :=
  ⟨fun v hv ↦ by
      rw [mem_ordinarySubmodule_iff] at hv ⊢
      simpa [LinearMap.comp_apply, hv] using
        (LinearMap.congr_fun (comp_hidaIdemp_of_commute hTU) v).symm,
    fun v hv ↦ by
      rw [mem_nilpotentSubmodule_iff] at hv ⊢
      simpa [LinearMap.comp_apply, hv] using
        (LinearMap.congr_fun (comp_hidaIdemp_of_commute hTU) v).symm⟩

/-- Restriction of `U` to `ordinarySubmodule U`. -/
@[expose] def ordinaryRestriction [Finite M] (U : Module.End R M) :
    Module.End R (ordinarySubmodule U) := U.restrict (mapsTo_ordinarySubmodule U)

/-- Restriction of `U` to `nilpotentSubmodule U`. -/
@[expose] def nilpotentRestriction [Finite M] (U : Module.End R M) :
    Module.End R (nilpotentSubmodule U) := U.restrict (mapsTo_nilpotentSubmodule U)

/-- **Automorphism on the ordinary part**: `U` restricts to an `R`-linear automorphism
`ordinaryAut U : ordinarySubmodule U ≃ₗ[R] ordinarySubmodule U`. -/
@[expose] def ordinaryAut [Finite M] (U : Module.End R M) :
    ordinarySubmodule U ≃ₗ[R] ordinarySubmodule U :=
  let N := max 2 (Nat.card (Module.End R M))
  let k := N.factorial - 1
  have hk : k + 1 = N.factorial := Nat.sub_add_cancel (Nat.factorial_pos N)
  have hN : U ^ N.factorial = hidaIdemp U := hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _)
  { toLinearMap := ordinaryRestriction U
    invFun := fun v ↦ (ordinaryRestriction U ^ k) v
    left_inv := fun v ↦ Subtype.ext <| by
      change ((U.restrict _ ^ k) (U.restrict _ v) : M) = v.1
      rw [restrict_pow_apply]; change (U ^ k * U) v.1 = v.1
      rw [← pow_succ, hk, hN]; exact mem_ordinarySubmodule_iff.mp v.2
    right_inv := fun v ↦ Subtype.ext <| by
      change U ((U.restrict _ ^ k) v : M) = v.1
      rw [restrict_pow_apply]; change (U * U ^ k) v.1 = v.1
      rw [← pow_succ', hk, hN]; exact mem_ordinarySubmodule_iff.mp v.2 }

/-- `ordinaryRestriction U` is bijective and a unit in `Module.End R (ordinarySubmodule U)`. -/
theorem isUnit_ordinaryRestriction [Finite M] (U : Module.End R M) :
    IsUnit (ordinaryRestriction U) :=
  ⟨⟨ordinaryRestriction U, (ordinaryAut U).symm.toLinearMap,
    LinearMap.ext fun v ↦ (ordinaryAut U).apply_symm_apply v,
    LinearMap.ext fun v ↦ (ordinaryAut U).symm_apply_apply v⟩, rfl⟩

/-- `nilpotentRestriction U` is nilpotent, annihilated by `(Nat.card (Module.End R M))!`. -/
theorem isNilpotent_nilpotentRestriction [Finite M] (U : Module.End R M) :
    IsNilpotent (nilpotentRestriction U) :=
  ⟨(Nat.card (Module.End R M)).factorial, by
    ext v; rw [nilpotentRestriction, restrict_pow_apply, ← hidaIdemp_eq_natCard]
    exact mem_nilpotentSubmodule_iff.mp v.2⟩

/-- Uniform vanishing of `U ^ m` on `nilpotentSubmodule U` for `m ≥ (Nat.card (End R M))!`. -/
theorem pow_apply_eq_zero_of_mem_nilpotentSubmodule [Finite M] {U : Module.End R M} {v : M}
    (hv : v ∈ nilpotentSubmodule U) {m : ℕ}
    (hm : (Nat.card (Module.End R M)).factorial ≤ m) : (U ^ m) v = 0 := by
  rw [show m = (m - (Nat.card (Module.End R M)).factorial) + (Nat.card (Module.End R M)).factorial
    from (Nat.sub_add_cancel hm).symm, pow_add, mul_apply_eq_comp, ← hidaIdemp_eq_natCard,
    mem_nilpotentSubmodule_iff.mp hv, map_zero]

/-- **Intrinsic characterization of the ordinary submodule**:
`ordinarySubmodule U = ⨅ k : ℕ, LinearMap.range (U ^ k)`. -/
theorem ordinarySubmodule_eq_iInf_range_pow [Finite M] (U : Module.End R M) :
    ordinarySubmodule U = ⨅ k : ℕ, LinearMap.range (U ^ k) := by
  refine le_antisymm (le_iInf fun k v hv ↦ ?_) (by
    rw [ordinarySubmodule, hidaIdemp_eq_natCard]
    exact iInf_le (fun k : ℕ ↦ LinearMap.range (U ^ k)) (Nat.card (Module.End R M)).factorial)
  set n := max k (Nat.card (Module.End R M))
  refine ⟨(U ^ (n.factorial - k)) v, ?_⟩
  change (U ^ k * U ^ (n.factorial - k)) v = v
  rw [← pow_add, Nat.add_sub_of_le ((le_max_left _ _).trans (Nat.self_le_factorial n)),
    hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _)]
  exact mem_ordinarySubmodule_iff.mp hv

/-- **Intrinsic characterization of the nilpotent submodule**:
`nilpotentSubmodule U = ⨆ k : ℕ, LinearMap.ker (U ^ k)`. -/
theorem nilpotentSubmodule_eq_iSup_ker_pow [Finite M] (U : Module.End R M) :
    nilpotentSubmodule U = ⨆ k : ℕ, LinearMap.ker (U ^ k) := by
  refine le_antisymm (by
    rw [nilpotentSubmodule, hidaIdemp_eq_natCard]
    exact le_iSup (fun k : ℕ ↦ LinearMap.ker (U ^ k)) (Nat.card (Module.End R M)).factorial)
    (iSup_le fun k v hv ↦ ?_)
  set n := max k (Nat.card (Module.End R M))
  have hkn : k ≤ n.factorial := (le_max_left _ _).trans (Nat.self_le_factorial n)
  rw [mem_nilpotentSubmodule_iff, ← hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _),
    show n.factorial = (n.factorial - k) + k from (Nat.sub_add_cancel hkn).symm,
    pow_add, mul_apply_eq_comp, LinearMap.mem_ker.mp hv, map_zero]

/-- Two pairs of complementary submodules with componentwise inclusion must coincide. -/
private theorem eq_of_isCompl_of_le {A₁ A₂ B₁ B₂ : Submodule R M}
    (hA : IsCompl A₁ A₂) (hB : IsCompl B₁ B₂) (h1 : A₁ ≤ B₁) (h2 : A₂ ≤ B₂) : A₁ = B₁ := by
  refine le_antisymm h1 fun v hv ↦ ?_
  rcases Submodule.mem_sup.mp (hA.sup_eq_top.symm ▸ Submodule.mem_top (x := v)) with
    ⟨a₁, ha₁, a₂, ha₂, rfl⟩
  have ha₂B : a₂ ∈ B₁ ⊓ B₂ := ⟨by simpa using Submodule.sub_mem B₁ hv (h1 ha₁), h2 ha₂⟩
  rw [hB.inf_eq_bot, Submodule.mem_bot] at ha₂B; simpa [ha₂B] using ha₁

/-- **Uniqueness of the Hida/Fitting decomposition**: any `U`-invariant complementary submodules
`W₁, W₂` with `U` bijective on `W₁` and nilpotent on `W₂` coincide with `ordinarySubmodule U` and
`nilpotentSubmodule U`. -/
theorem ordinary_nilpotent_unique [Finite M] (U : Module.End R M)
    (W₁ W₂ : Submodule R M) (hcompl : IsCompl W₁ W₂)
    (hW₁ : ∀ v ∈ W₁, U v ∈ W₁) (hW₂ : ∀ v ∈ W₂, U v ∈ W₂)
    (hbij : Function.Bijective (U.restrict hW₁)) (hnil : IsNilpotent (U.restrict hW₂)) :
    W₁ = ordinarySubmodule U ∧ W₂ = nilpotentSubmodule U := by
  have h1le : W₁ ≤ ordinarySubmodule U := by
    rw [ordinarySubmodule_eq_iInf_range_pow, le_iInf_iff]; intro k v hv
    have hbp : Function.Bijective ((U.restrict hW₁) ^ k) := by
      induction k with
      | zero => simpa using Function.bijective_id
      | succ k ih => rw [pow_succ']; exact hbij.comp ih
    obtain ⟨w, hw⟩ := hbp.2 ⟨v, hv⟩
    exact ⟨w.1, by rw [← restrict_pow_apply hW₁ k w, hw]⟩
  have h2le : W₂ ≤ nilpotentSubmodule U := by
    rcases hnil with ⟨k, hk⟩; rw [nilpotentSubmodule_eq_iSup_ker_pow]
    refine le_trans (fun v hv ↦ ?_) (le_iSup (fun r : ℕ ↦ LinearMap.ker (U ^ r)) k)
    rw [LinearMap.mem_ker, ← restrict_pow_apply hW₂ k ⟨v, hv⟩, hk]; rfl
  have hON := isCompl_ordinarySubmodule_nilpotentSubmodule U
  exact ⟨eq_of_isCompl_of_le hcompl hON h1le h2le,
    eq_of_isCompl_of_le hcompl.symm hON.symm h2le h1le⟩

/-- Equivariant `R`-linear maps preserve `ordinarySubmodule`. -/
theorem map_ordinarySubmodule_le {N : Type*} [AddCommGroup N] [Module R N] [Finite M] [Finite N]
    {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N) (hf : f ∘ₗ U = V ∘ₗ f) :
    (ordinarySubmodule U).map f ≤ ordinarySubmodule V := by
  rintro _ ⟨v, hv, rfl⟩; rw [mem_ordinarySubmodule_iff]
  simpa [LinearMap.comp_apply, mem_ordinarySubmodule_iff.mp hv] using
    (LinearMap.congr_fun (comp_hidaIdemp_eq f hf) v).symm

/-- **Surjectivity preservation of Hida's ordinary functor**: a surjective equivariant map
`f : M →ₗ[R] N` maps `ordinarySubmodule U` onto `ordinarySubmodule V`. -/
theorem map_ordinarySubmodule_eq_of_surjective {N : Type*} [AddCommGroup N] [Module R N]
    [Finite M] [Finite N] {U : Module.End R M} {V : Module.End R N} (f : M →ₗ[R] N)
    (hf : f ∘ₗ U = V ∘ₗ f) (hsurj : Function.Surjective f) :
    (ordinarySubmodule U).map f = ordinarySubmodule V := by
  refine le_antisymm (map_ordinarySubmodule_le f hf) fun w hw ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj w
  exact ⟨hidaIdemp U v, ⟨v, rfl⟩, by
    simpa [LinearMap.comp_apply, mem_ordinarySubmodule_iff.mp hw] using
      LinearMap.congr_fun (comp_hidaIdemp_eq f hf) v⟩

/-- **Exactness of Hida's ordinary functor**: an exact pair `f : M₁ →ₗ[R] M₂`, `g : M₂ →ₗ[R] M₃`
with `f` equivariant restricts to an exact pair on ordinary submodules. -/
theorem ordinarySubmodule_exact {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Finite M₁] [AddCommGroup M₂] [Module R M₂] [Finite M₂]
    [AddCommGroup M₃] [Module R M₃] {U₁ : Module.End R M₁} {U₂ : Module.End R M₂}
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : f ∘ₗ U₁ = U₂ ∘ₗ f) (hexact : LinearMap.range f = LinearMap.ker g) :
    ∀ x : M₂, x ∈ ordinarySubmodule U₂ → g x = 0 →
      ∃ y ∈ ordinarySubmodule U₁, f y = x := fun x hx hgx ↦ by
  rcases (hexact.symm ▸ hgx : x ∈ LinearMap.range f) with ⟨y, rfl⟩
  exact ⟨hidaIdemp U₁ y, ⟨y, rfl⟩, by
    simpa [LinearMap.comp_apply, mem_ordinarySubmodule_iff.mp hx] using
      LinearMap.congr_fun (comp_hidaIdemp_eq f hf) y⟩

end OrdinaryNilpotentDecomposition

/-! ### 4. Inverse-Limit Compatibility and Projective-Limit Hida Decomposition -/

section InverseLimitHida

variable {R : Type*} [Ring R]

/-- **Projective limit `lim ← M_k`** of a sequential inverse system `(M_k, π_k)` of `R`-modules,
realized as an `R`-submodule of `∀ k, M k`. -/
@[expose] def projLimit (M : ℕ → Type*) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (π : ∀ k, M (k + 1) →ₗ[R] M k) : Submodule R (∀ k, M k) where
  carrier := { x | ∀ k, π k (x (k + 1)) = x k }
  add_mem' hx hy k := by simp [map_add, hx k, hy k]
  zero_mem' k := by simp
  smul_mem' r x hx k := by simp [map_smul, hx k]

/-- Extensionality for elements of `projLimit M π`. -/
theorem projLimit_ext {M : ℕ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    {π : ∀ k, M (k + 1) →ₗ[R] M k} {x y : projLimit M π} (h : ∀ k, x.1 k = y.1 k) : x = y :=
  Subtype.ext (funext h)

/-- Compatible endomorphism `U_∞` induced on `projLimit M π` by a compatible family `(U_k)`. -/
@[expose] def projLimitEnd {M : ℕ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (π : ∀ k, M (k + 1) →ₗ[R] M k) (U : ∀ k, Module.End R (M k))
    (hU : ∀ k, π k ∘ₗ U (k + 1) = U k ∘ₗ π k) : Module.End R (projLimit M π) where
  toFun x :=
    ⟨fun k ↦ U k (x.1 k), fun k ↦ by
      simpa [LinearMap.comp_apply, x.2 k] using LinearMap.congr_fun (hU k) (x.1 (k + 1))⟩
  map_add' x y := projLimit_ext fun k ↦ map_add (U k) (x.1 k) (y.1 k)
  map_smul' r x := projLimit_ext fun k ↦ map_smul (U k) r (x.1 k)

/-- Powers of `projLimitEnd` act coordinatewise. -/
theorem projLimitEnd_pow_apply {M : ℕ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]
    (π : ∀ k, M (k + 1) →ₗ[R] M k) (U : ∀ k, Module.End R (M k))
    (hU : ∀ k, π k ∘ₗ U (k + 1) = U k ∘ₗ π k) (m : ℕ) (x : projLimit M π) (k : ℕ) :
    ((projLimitEnd π U hU ^ m) x).1 k = (U k ^ m) (x.1 k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]; exact congr_arg (U k) ih

section FiniteLevels

variable {M : ℕ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)] [∀ k, Finite (M k)]
variable (π : ∀ k, M (k + 1) →ₗ[R] M k) (U : ∀ k, Module.End R (M k))
variable (hU : ∀ k, π k ∘ₗ U (k + 1) = U k ∘ₗ π k)
include hU

/-- `hidaIdemp_compat`: `π_k ∘ₗ hidaIdemp (U_{k + 1}) = hidaIdemp (U_k) ∘ₗ π_k`. -/
theorem hidaIdemp_compat (k : ℕ) : π k ∘ₗ hidaIdemp (U (k + 1)) = hidaIdemp (U k) ∘ₗ π k :=
  comp_hidaIdemp_eq (π k) (hU k)

/-- **Projective-limit Hida ordinary idempotent `e_ord`** on `projLimit M π`. -/
@[expose] def projLimitHidaIdemp : Module.End R (projLimit M π) :=
  projLimitEnd π (fun k ↦ hidaIdemp (U k)) (hidaIdemp_compat π U hU)

/-- `projLimitHidaIdemp` acts by `hidaIdemp (U k)` at each coordinate `k`. -/
@[simp] theorem projLimitHidaIdemp_apply_coord (x : projLimit M π) (k : ℕ) :
    (projLimitHidaIdemp π U hU x).1 k = hidaIdemp (U k) (x.1 k) := rfl

/-- `projLimitHidaIdemp` is idempotent. -/
@[simp] theorem projLimitHidaIdemp_comp_self :
    projLimitHidaIdemp π U hU ∘ₗ projLimitHidaIdemp π U hU = projLimitHidaIdemp π U hU :=
  LinearMap.ext fun x ↦ projLimit_ext fun k ↦ hidaIdemp_apply_hidaIdemp (U k) (x.1 k)

/-- `projLimitHidaIdemp` commutes with `projLimitEnd`. -/
theorem projLimitHidaIdemp_commute_self :
    projLimitHidaIdemp π U hU ∘ₗ projLimitEnd π U hU =
      projLimitEnd π U hU ∘ₗ projLimitHidaIdemp π U hU :=
  LinearMap.ext fun x ↦ projLimit_ext fun k ↦ hidaIdemp_apply_end (U k) (x.1 k)

/-- `projLimitHidaIdemp` commutes with every compatible family `(T_k)` commuting with `(U_k)`. -/
theorem projLimitHidaIdemp_commute_of_commute (T : ∀ k, Module.End R (M k))
    (hT : ∀ k, π k ∘ₗ T (k + 1) = T k ∘ₗ π k) (hTU : ∀ k, T k ∘ₗ U k = U k ∘ₗ T k) :
    projLimitEnd π T hT ∘ₗ projLimitHidaIdemp π U hU =
      projLimitHidaIdemp π U hU ∘ₗ projLimitEnd π T hT :=
  LinearMap.ext fun x ↦ projLimit_ext fun k ↦
    LinearMap.congr_fun (comp_hidaIdemp_of_commute (hTU k)) (x.1 k)

/-- Ordinary submodule `M^ord = range e_ord` of `projLimit M π`. -/
@[expose] def projLimitOrdinarySubmodule : Submodule R (projLimit M π) :=
  LinearMap.range (projLimitHidaIdemp π U hU)

/-- Nilpotent submodule `M^nil = ker e_ord` of `projLimit M π`. -/
@[expose] def projLimitNilpotentSubmodule : Submodule R (projLimit M π) :=
  LinearMap.ker (projLimitHidaIdemp π U hU)

/-- Membership in `projLimitOrdinarySubmodule` iff every coordinate lies in `M_k^ord`. -/
theorem mem_projLimitOrdinarySubmodule_iff {x : projLimit M π} :
    x ∈ projLimitOrdinarySubmodule π U hU ↔ ∀ k, x.1 k ∈ ordinarySubmodule (U k) :=
  ⟨fun ⟨y, hy⟩ k ↦ hy ▸ ⟨y.1 k, rfl⟩,
    fun hx ↦ ⟨x, projLimit_ext fun k ↦ mem_ordinarySubmodule_iff.mp (hx k)⟩⟩

/-- Membership in `projLimitNilpotentSubmodule` iff every coordinate lies in `M_k^nil`. -/
theorem mem_projLimitNilpotentSubmodule_iff {x : projLimit M π} :
    x ∈ projLimitNilpotentSubmodule π U hU ↔ ∀ k, x.1 k ∈ nilpotentSubmodule (U k) :=
  ⟨fun hx k ↦ by
      simpa [mem_nilpotentSubmodule_iff] using congr_arg (fun z : projLimit M π ↦ z.1 k) hx,
    fun hx ↦ projLimit_ext fun k ↦ mem_nilpotentSubmodule_iff.mp (hx k)⟩

/-- **Projective-limit Hida splitting**: `projLimit M π = M^ord ⊕ M^nil`. -/
theorem isCompl_projLimitOrdinary_nilpotent :
    IsCompl (projLimitOrdinarySubmodule π U hU) (projLimitNilpotentSubmodule π U hU) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun x ⟨ho, hn⟩ ↦ (Submodule.mem_bot R).mpr <| projLimit_ext fun k ↦ ?_, fun x _ ↦ ?_⟩
  · have hmem : x.1 k ∈ ordinarySubmodule (U k) ⊓ nilpotentSubmodule (U k) :=
      ⟨(mem_projLimitOrdinarySubmodule_iff π U hU).mp ho k,
        (mem_projLimitNilpotentSubmodule_iff π U hU).mp hn k⟩
    rwa [(isCompl_ordinarySubmodule_nilpotentSubmodule (U k)).inf_eq_bot, Submodule.mem_bot] at hmem
  · rw [show x = projLimitHidaIdemp π U hU x + (x - projLimitHidaIdemp π U hU x) by abel]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ((mem_projLimitNilpotentSubmodule_iff π U hU).mpr fun k ↦
      by change hidaIdemp (U k) (x.1 k - hidaIdemp (U k) (x.1 k)) = 0
         rw [map_sub, hidaIdemp_apply_hidaIdemp, sub_self])

/-- `U_∞` preserves `projLimitOrdinarySubmodule`. -/
theorem mapsTo_projLimitOrdinary :
    ∀ x ∈ projLimitOrdinarySubmodule π U hU,
      projLimitEnd π U hU x ∈ projLimitOrdinarySubmodule π U hU := fun x hx ↦
  (mem_projLimitOrdinarySubmodule_iff π U hU).mpr fun k ↦
    mapsTo_ordinarySubmodule (U k) (x.1 k) ((mem_projLimitOrdinarySubmodule_iff π U hU).mp hx k)

/-- **Invertibility of `U_∞` on the projective-limit ordinary part**: `U_∞` restricts to an
`R`-linear automorphism of `projLimitOrdinarySubmodule π U hU`. -/
@[expose] def projLimitOrdinaryAut :
    projLimitOrdinarySubmodule π U hU ≃ₗ[R] projLimitOrdinarySubmodule π U hU where
  toLinearMap := (projLimitEnd π U hU).restrict (mapsTo_projLimitOrdinary π U hU)
  invFun x :=
    let y : ∀ k, ordinarySubmodule (U k) := fun k ↦
      (ordinaryAut (U k)).symm ⟨x.1.1 k, (mem_projLimitOrdinarySubmodule_iff π U hU).mp x.2 k⟩
    ⟨⟨fun k ↦ (y k).1, fun k ↦ by
      have hmem : π k (y (k + 1)).1 ∈ ordinarySubmodule (U k) :=
        map_ordinarySubmodule_le (π k) (hU k) ⟨(y (k + 1)).1, (y (k + 1)).2, rfl⟩
      have happly : ordinaryAut (U k) ⟨π k (y (k + 1)).1, hmem⟩ = ordinaryAut (U k) (y k) :=
        Subtype.ext <| by
          change U k (π k (y (k + 1)).1) = U k (y k).1
          have hcomm := LinearMap.congr_fun (hU k) (y (k + 1)).1
          simp only [LinearMap.comp_apply] at hcomm
          rw [← hcomm,
            show U (k + 1) (y (k + 1)).1 = x.1.1 (k + 1) from
              congr_arg Subtype.val ((ordinaryAut (U (k + 1))).apply_symm_apply _),
            show U k (y k).1 = x.1.1 k from
              congr_arg Subtype.val ((ordinaryAut (U k)).apply_symm_apply _), x.1.2 k]
      exact congr_arg Subtype.val ((ordinaryAut (U k)).injective happly)⟩,
      (mem_projLimitOrdinarySubmodule_iff π U hU).mpr fun k ↦ (y k).2⟩
  left_inv x := Subtype.ext <| projLimit_ext fun k ↦ congr_arg Subtype.val <|
    (ordinaryAut (U k)).symm_apply_apply
      ⟨x.1.1 k, (mem_projLimitOrdinarySubmodule_iff π U hU).mp x.2 k⟩
  right_inv x := Subtype.ext <| projLimit_ext fun k ↦ congr_arg Subtype.val <|
    (ordinaryAut (U k)).apply_symm_apply
      ⟨x.1.1 k, (mem_projLimitOrdinarySubmodule_iff π U hU).mp x.2 k⟩

/-- **Topological nilpotence of `U_∞` on `projLimitNilpotentSubmodule`**: for every level `k`,
`((U_∞ ^ m) x).1 k = 0` for all sufficiently large `m` and all `x ∈ M^nil`. -/
theorem projLimitNilpotent_topologicallyNilpotent (k : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ projLimitNilpotentSubmodule π U hU,
      ((projLimitEnd π U hU ^ m) x).1 k = 0 :=
  ⟨(Nat.card (Module.End R (M k))).factorial, fun m hm x hx ↦ by
    rw [projLimitEnd_pow_apply]
    exact pow_apply_eq_zero_of_mem_nilpotentSubmodule
      ((mem_projLimitNilpotentSubmodule_iff π U hU).mp hx k) hm⟩

end FiniteLevels

end InverseLimitHida

/-! ### 5. Canonical `ℤ_[p]`-Lifting of Hida's Projector on Finite-Rank `ℤ_[p]`-Modules -/

section PadicLifting

variable (p : ℕ)

/-- Canonical one-step projection `ZMod (p ^ (k + 1)) →ₗ[ℤ] ZMod (p ^ k)`. -/
@[expose] def zmodPowStepProj (k : ℕ) : ZMod (p ^ (k + 1)) →ₗ[ℤ] ZMod (p ^ k) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))).toIntLinearMap

/-- Coordinatewise one-step projection on `(Fin d → ZMod (p ^ (k + 1)))`. -/
@[expose] def zmodPowFinStepProj (d k : ℕ) :
    (Fin d → ZMod (p ^ (k + 1))) →ₗ[ℤ] (Fin d → ZMod (p ^ k)) where
  toFun v i := zmodPowStepProj p k (v i)
  map_add' v w := funext fun i ↦ map_add (zmodPowStepProj p k) (v i) (w i)
  map_smul' r v := funext fun i ↦ map_smul (zmodPowStepProj p k) r (v i)

/-- Multi-step compatibility in `projLimit (ZMod (p ^ k))`. -/
theorem projLimit_zmodPow_compat_le {x : projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p)}
    {m n : ℕ} (hmn : m ≤ n) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (x.1 n) = x.1 m := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    have _ : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp
    · have hmle : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [show ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) =
          (ZMod.castHom (pow_dvd_pow p hmle) (ZMod (p ^ m))).comp
            (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))) from
          (ZMod.castHom_comp _ _).symm, RingHom.comp_apply,
        show ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) (x.1 (n + 1)) = x.1 n from
          x.2 n, ih hmle]

variable [Fact p.Prime]

/-- Casting `(x.1 n).val` down to `ZMod (p ^ m)` (`m ≤ n`) recovers `x.1 m`. -/
private theorem natCast_val_projLimit_zmodPow
    (x : projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p)) {m n : ℕ} (hmn : m ≤ n) :
    ((x.1 n).val : ZMod (p ^ m)) = x.1 m := by
  rw [← map_natCast (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))),
    ZMod.natCast_zmod_val, projLimit_zmodPow_compat_le p (x := x) hmn]

/-- A compatible sequence in `projLimit (ZMod (p ^ k))` yields a `p`-adic Cauchy sequence. -/
theorem isCauSeq_projLimit_zmodPow (x : projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p)) :
    IsCauSeq (padicNorm p) (fun k ↦ ((x.1 k).val : ℤ)) := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℚ) < p))
  refine ⟨N, fun j hj ↦ lt_of_le_of_lt (b := (p : ℚ) ^ (-N : ℤ)) ?_
    (by simpa [zpow_neg, inv_pow] using hN)⟩
  rw [← Int.cast_sub, ← padicNorm.dvd_iff_norm_le, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_natCast, natCast_val_projLimit_zmodPow p x hj,
    ZMod.natCast_zmod_val, sub_self]

/-- Reconstruct a `p`-adic integer from a compatible sequence in `projLimit (ZMod (p ^ k))`. -/
@[expose] def ofProjLimitZModPow
    (x : projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p)) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun k ↦ ((x.1 k).val : ℤ)) (isCauSeq_projLimit_zmodPow p x)

/-- Reduction of `ofProjLimitZModPow p x` modulo `p ^ k` recovers `x.1 k`. -/
theorem toZModPow_ofProjLimitZModPow
    (x : projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p)) (k : ℕ) :
    PadicInt.toZModPow k (ofProjLimitZModPow p x) = x.1 k := by
  have hmem : ofProjLimitZModPow p x - ((x.1 k).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    obtain ⟨ε', hε'0, hε'⟩ : ∃ v : ℚ, (0 : ℝ) < v ∧ (v : ℝ) < (p : ℝ) ^ (-k : ℤ) :=
      exists_rat_btwn (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _)
    norm_cast at hε'0
    obtain ⟨N, hN⟩ := padicNormE.defn
      (⟨fun j ↦ ((x.1 j).val : ℚ), isCauSeq_projLimit_zmodPow p x⟩ : PadicSeq p) hε'0
    set M := max k N
    have h1 : ofProjLimitZModPow p x - ((x.1 M).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp <| le_of_lt <| lt_trans
        (by change (padicNormE _ : ℝ) < _; norm_cast; exact hN M (le_max_right _ _)) hε'
    have h2 : ((x.1 M).val : ℤ_[p]) - ((x.1 k).val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
      rw [Ideal.mem_span_singleton]
      have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (((x.1 M).val : ℤ) - ((x.1 k).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hv : ((x.1 M).val : ZMod (p ^ k)) = x.1 k :=
          natCast_val_projLimit_zmodPow p x (le_max_left k N)
        simp only [Int.cast_sub, Int.cast_natCast, hv, ZMod.natCast_zmod_val, sub_self]
      simpa using map_dvd (Int.castRingHom ℤ_[p]) hdvd
    simpa [sub_add_sub_cancel] using Ideal.add_mem _ h1 h2
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
    sub_eq_zero] at hmem; exact hmem

/-- **Canonical `ℤ`-linear isomorphism `ℤ_[p] ≃ₗ[ℤ] lim_k ZMod (p ^ k)`**. -/
@[expose] def padicIntProjLimitEquiv :
    ℤ_[p] ≃ₗ[ℤ] projLimit (fun k ↦ ZMod (p ^ k)) (zmodPowStepProj p) where
  toFun z := ⟨fun k ↦ PadicInt.toZModPow k z, fun k ↦ PadicInt.cast_toZModPow k _ (Nat.le_succ k) z⟩
  invFun := ofProjLimitZModPow p
  map_add' _ _ := projLimit_ext fun k ↦ map_add (PadicInt.toZModPow k) _ _
  map_smul' _ _ := projLimit_ext fun k ↦ map_zsmul (PadicInt.toZModPow k) _ _
  left_inv _ := PadicInt.ext_of_toZModPow.mp fun k ↦ toZModPow_ofProjLimitZModPow p _ k
  right_inv _ := projLimit_ext fun k ↦ toZModPow_ofProjLimitZModPow p _ k

/-- **Canonical `ℤ`-linear isomorphism `(Fin d → ℤ_[p]) ≃ₗ[ℤ] lim_k (Fin d → ZMod (p ^ k))`**. -/
@[expose] def padicFinProjLimitEquiv (d : ℕ) :
    (Fin d → ℤ_[p]) ≃ₗ[ℤ] projLimit (fun k ↦ Fin d → ZMod (p ^ k)) (zmodPowFinStepProj p d) where
  toFun v := ⟨fun k i ↦ PadicInt.toZModPow k (v i),
    fun k ↦ funext fun i ↦ PadicInt.cast_toZModPow k _ (Nat.le_succ k) (v i)⟩
  invFun x i := ofProjLimitZModPow p ⟨fun k ↦ x.1 k i, fun k ↦ congr_fun (x.2 k) i⟩
  map_add' _ _ := projLimit_ext fun k ↦ funext fun _ ↦ map_add (PadicInt.toZModPow k) _ _
  map_smul' _ _ := projLimit_ext fun k ↦ funext fun _ ↦ map_zsmul (PadicInt.toZModPow k) _ _
  left_inv _ := funext fun _ ↦ PadicInt.ext_of_toZModPow.mp fun k ↦
    toZModPow_ofProjLimitZModPow p _ k
  right_inv _ := projLimit_ext fun k ↦ funext fun _ ↦ toZModPow_ofProjLimitZModPow p _ k

/-- Coordinatewise reduction of `(padicFinProjLimitEquiv p d).symm x` modulo `p ^ k`. -/
@[simp] theorem toZModPow_padicFinProjLimitEquiv_symm {d : ℕ}
    (x : projLimit (fun k ↦ Fin d → ZMod (p ^ k)) (zmodPowFinStepProj p d)) (k : ℕ) (i : Fin d) :
    PadicInt.toZModPow k ((padicFinProjLimitEquiv p d).symm x i) = x.1 k i :=
  toZModPow_ofProjLimitZModPow p ⟨fun j ↦ x.1 j i, fun j ↦ congr_fun (x.2 j) i⟩ k

variable {p}

/-- Restricting scalars from `R` to `ℤ` leaves `hidaIdemp` unchanged pointwise. -/
theorem hidaIdemp_restrictScalars_apply {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Finite M] (U : Module.End R M) (x : M) :
    hidaIdemp (U.restrictScalars ℤ) x = hidaIdemp U x := by
  have hpow : ∀ m, (U.restrictScalars ℤ ^ m) x = (U ^ m) x := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]; rfl
  set N := max (Nat.card (Module.End ℤ M)) (Nat.card (Module.End R M))
  rw [← hidaIdemp_eq_pow_factorial_of_ge (U.restrictScalars ℤ) (le_max_left _ _),
    ← hidaIdemp_eq_pow_factorial_of_ge U (le_max_right _ _)]
  exact hpow N.factorial

section PadicEndLift

variable {d : ℕ}

/-- Reduction modulo `p ^ k` of a `ℤ_[p]`-linear endomorphism `U` of `Fin d → ℤ_[p]`. -/
@[expose] def padicEndModPow (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ) :
    Module.End (ZMod (p ^ k)) (Fin d → ZMod (p ^ k)) :=
  Matrix.toLin' ((LinearMap.toMatrix' U).map (PadicInt.toZModPow k))

/-- Action of `padicEndModPow U k` agrees with reducing `U v` modulo `p ^ k`. -/
theorem padicEndModPow_apply_toZModPow (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ)
    (v : Fin d → ℤ_[p]) (i : Fin d) :
    padicEndModPow U k (fun j ↦ PadicInt.toZModPow k (v j)) i =
      PadicInt.toZModPow k (U v i) := by
  have hU : U v = Matrix.toLin' (LinearMap.toMatrix' U) v := by rw [Matrix.toLin'_toMatrix']
  rw [hU, padicEndModPow, Matrix.toLin'_apply, Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- Compatibility of `padicEndModPow U` with `zmodPowFinStepProj p d`. -/
theorem padicEndModPow_compat (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ) :
    zmodPowFinStepProj p d k ∘ₗ (padicEndModPow U (k + 1)).restrictScalars ℤ =
      (padicEndModPow U k).restrictScalars ℤ ∘ₗ zmodPowFinStepProj p d k := by
  apply LinearMap.ext; intro v; funext i
  change ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))
      (∑ j, PadicInt.toZModPow (k + 1) (LinearMap.toMatrix' U i j) * v j) =
    ∑ j, PadicInt.toZModPow k (LinearMap.toMatrix' U i j) *
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) (v j)
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ZMod.castHom_apply, PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k)]

/-- `padicEndModPow` commutes with composition. -/
theorem padicEndModPow_comp (T U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ) :
    padicEndModPow (T ∘ₗ U) k = padicEndModPow T k ∘ₗ padicEndModPow U k := by
  rw [padicEndModPow, padicEndModPow, padicEndModPow, ← Matrix.toLin'_mul,
    ← Matrix.map_mul, LinearMap.toMatrix'_comp]

/-- `padicEndModPow` commutes with powers. -/
theorem padicEndModPow_pow (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (m k : ℕ) :
    padicEndModPow (U ^ m) k = padicEndModPow U k ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, padicEndModPow,
      show LinearMap.toMatrix' (1 : Module.End ℤ_[p] (Fin d → ℤ_[p])) = 1 from
        LinearMap.toMatrix'_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]; rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      padicEndModPow_comp, ih]

/-- **Lifted Hida ordinary projector `padicHidaIdemp U`** on `Fin d → ℤ_[p]`, characterized
uniquely by reducing modulo `p ^ k` to `hidaIdemp (padicEndModPow U k)`. -/
@[expose] def padicHidaIdemp (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    Module.End ℤ_[p] (Fin d → ℤ_[p]) where
  toFun v :=
    (padicFinProjLimitEquiv p d).symm
      (projLimitHidaIdemp (zmodPowFinStepProj p d)
        (fun k ↦ (padicEndModPow U k).restrictScalars ℤ) (padicEndModPow_compat U)
        (padicFinProjLimitEquiv p d v))
  map_add' _ _ := by simp only [map_add]
  map_smul' c v := by
    funext i; apply PadicInt.ext_of_toZModPow.mp; intro k
    rw [toZModPow_padicFinProjLimitEquiv_symm, projLimitHidaIdemp_apply_coord,
      hidaIdemp_restrictScalars_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      toZModPow_padicFinProjLimitEquiv_symm, projLimitHidaIdemp_apply_coord,
      hidaIdemp_restrictScalars_apply]
    have hsmul : (padicFinProjLimitEquiv p d (c • v)).1 k =
        PadicInt.toZModPow k c • (padicFinProjLimitEquiv p d v).1 k :=
      funext fun j ↦ map_mul (PadicInt.toZModPow k) c (v j)
    rw [hsmul, map_smul]; rfl

/-- Exact reduction: `padicHidaIdemp U` reduces mod `p ^ k` to `hidaIdemp (padicEndModPow U k)`. -/
theorem toZModPow_padicHidaIdemp (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ)
    (v : Fin d → ℤ_[p]) (i : Fin d) :
    PadicInt.toZModPow k (padicHidaIdemp U v i) =
      hidaIdemp (padicEndModPow U k) (fun j ↦ PadicInt.toZModPow k (v j)) i := by
  change PadicInt.toZModPow k ((padicFinProjLimitEquiv p d).symm _ i) = _
  rw [toZModPow_padicFinProjLimitEquiv_symm, projLimitHidaIdemp_apply_coord,
    hidaIdemp_restrictScalars_apply]; rfl

/-- `padicHidaIdemp U` is idempotent. -/
@[simp] theorem padicHidaIdemp_comp_self (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    padicHidaIdemp U ∘ₗ padicHidaIdemp U = padicHidaIdemp U := by
  apply LinearMap.ext; intro v; funext i; apply PadicInt.ext_of_toZModPow.mp; intro k
  have h1 : (fun j ↦ PadicInt.toZModPow k (padicHidaIdemp U v j)) =
      hidaIdemp (padicEndModPow U k) (fun j ↦ PadicInt.toZModPow k (v j)) :=
    funext fun j ↦ toZModPow_padicHidaIdemp U k v j
  rw [LinearMap.comp_apply, toZModPow_padicHidaIdemp, toZModPow_padicHidaIdemp, h1]
  exact congr_fun (hidaIdemp_apply_hidaIdemp (padicEndModPow U k) _) i

/-- `padicHidaIdemp U` commutes with `U`. -/
theorem padicHidaIdemp_commute_self (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    padicHidaIdemp U ∘ₗ U = U ∘ₗ padicHidaIdemp U := by
  apply LinearMap.ext; intro v; funext i; apply PadicInt.ext_of_toZModPow.mp; intro k
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toZModPow_padicHidaIdemp,
    ← padicEndModPow_apply_toZModPow,
    funext fun j ↦ (padicEndModPow_apply_toZModPow U k v j).symm,
    funext fun j ↦ toZModPow_padicHidaIdemp U k v j]
  exact congr_fun (hidaIdemp_apply_end (padicEndModPow U k) _) i

/-- `padicHidaIdemp U` commutes with every `ℤ_[p]`-linear endomorphism `T` commuting with `U`. -/
theorem padicHidaIdemp_commute_of_commute {T U : Module.End ℤ_[p] (Fin d → ℤ_[p])}
    (hTU : T ∘ₗ U = U ∘ₗ T) :
    T ∘ₗ padicHidaIdemp U = padicHidaIdemp U ∘ₗ T := by
  apply LinearMap.ext; intro v; funext i; apply PadicInt.ext_of_toZModPow.mp; intro k
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← padicEndModPow_apply_toZModPow,
    toZModPow_padicHidaIdemp, funext fun j ↦ toZModPow_padicHidaIdemp U k v j,
    funext fun j ↦ (padicEndModPow_apply_toZModPow T k v j).symm]
  have hcomm : padicEndModPow T k ∘ₗ padicEndModPow U k =
      padicEndModPow U k ∘ₗ padicEndModPow T k := by
    rw [← padicEndModPow_comp, ← padicEndModPow_comp, hTU]
  exact congr_fun (LinearMap.congr_fun (comp_hidaIdemp_of_commute hcomm) _) i

/-- Ordinary `ℤ_[p]`-submodule `range (padicHidaIdemp U)`. -/
@[expose] def padicOrdinarySubmodule (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    Submodule ℤ_[p] (Fin d → ℤ_[p]) := LinearMap.range (padicHidaIdemp U)

/-- Nilpotent `ℤ_[p]`-submodule `ker (padicHidaIdemp U)`. -/
@[expose] def padicNilpotentSubmodule (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    Submodule ℤ_[p] (Fin d → ℤ_[p]) := LinearMap.ker (padicHidaIdemp U)

/-- Membership in `padicOrdinarySubmodule U` iff `padicHidaIdemp U v = v`. -/
theorem mem_padicOrdinarySubmodule_iff {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} :
    v ∈ padicOrdinarySubmodule U ↔ padicHidaIdemp U v = v :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ LinearMap.congr_fun (padicHidaIdemp_comp_self U) w, fun hv ↦ ⟨v, hv⟩⟩

/-- Membership in `padicNilpotentSubmodule U` iff `padicHidaIdemp U v = 0`. -/
theorem mem_padicNilpotentSubmodule_iff {U : Module.End ℤ_[p] (Fin d → ℤ_[p])}
    {v : Fin d → ℤ_[p]} : v ∈ padicNilpotentSubmodule U ↔ padicHidaIdemp U v = 0 := Iff.rfl

/-- Exact complementarity of `padicOrdinarySubmodule U` and `padicNilpotentSubmodule U`. -/
theorem isCompl_padicOrdinary_nilpotent (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    IsCompl (padicOrdinarySubmodule U) (padicNilpotentSubmodule U) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
  refine ⟨fun v ⟨ho, hn⟩ ↦ (Submodule.mem_bot ℤ_[p]).mpr <|
      (mem_padicOrdinarySubmodule_iff.mp ho).symm.trans (mem_padicNilpotentSubmodule_iff.mp hn),
    fun v _ ↦ by
      rw [show v = padicHidaIdemp U v + (v - padicHidaIdemp U v) by abel]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [mem_padicNilpotentSubmodule_iff, map_sub,
        show padicHidaIdemp U (padicHidaIdemp U v) = padicHidaIdemp U v from
          LinearMap.congr_fun (padicHidaIdemp_comp_self U) v, sub_self]⟩

/-- `padicOrdinarySubmodule U` is stable under `U`. -/
theorem mapsTo_padicOrdinarySubmodule (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    ∀ v ∈ padicOrdinarySubmodule U, U v ∈ padicOrdinarySubmodule U := fun v hv ↦ by
  rw [mem_padicOrdinarySubmodule_iff] at hv ⊢
  simpa [LinearMap.comp_apply, hv] using LinearMap.congr_fun (padicHidaIdemp_commute_self U) v

/-- `U` acts bijectively on `padicOrdinarySubmodule U`. -/
theorem bijective_padicOrdinaryRestriction (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    Function.Bijective (U.restrict (mapsTo_padicOrdinarySubmodule U)) := by
  have hmodOrd : ∀ (v : padicOrdinarySubmodule U) (k : ℕ),
      (fun j ↦ PadicInt.toZModPow k (v.1 j)) ∈ ordinarySubmodule (padicEndModPow U k) :=
    fun v k ↦ mem_ordinarySubmodule_iff.mpr <| funext fun i ↦ by
      have h1 := toZModPow_padicHidaIdemp U k v.1 i
      rw [mem_padicOrdinarySubmodule_iff.mp v.2] at h1; exact h1.symm
  refine ⟨fun x y hxy ↦ Subtype.ext <| funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ ?_,
    fun y ↦ ?_⟩
  · have heq : ordinaryAut (padicEndModPow U k) ⟨_, hmodOrd x k⟩ =
        ordinaryAut (padicEndModPow U k) ⟨_, hmodOrd y k⟩ := Subtype.ext <| funext fun j ↦ by
      change padicEndModPow U k (fun i ↦ PadicInt.toZModPow k (x.1 i)) j =
        padicEndModPow U k (fun i ↦ PadicInt.toZModPow k (y.1 i)) j
      rw [padicEndModPow_apply_toZModPow, padicEndModPow_apply_toZModPow]
      exact congr_arg (PadicInt.toZModPow k) (congr_fun (congr_arg Subtype.val hxy) j)
    exact congr_fun (congr_arg Subtype.val ((ordinaryAut (padicEndModPow U k)).injective heq)) i
  · let xk : ∀ k, ordinarySubmodule (padicEndModPow U k) :=
      fun k ↦ (ordinaryAut (padicEndModPow U k)).symm ⟨_, hmodOrd y k⟩
    have hcompat : ∀ k, zmodPowFinStepProj p d k (xk (k + 1)).1 = (xk k).1 := fun k ↦ by
      have hcomm := padicEndModPow_compat U k
      have hmem : zmodPowFinStepProj p d k (xk (k + 1)).1 ∈
          ordinarySubmodule (padicEndModPow U k) := by
        rw [mem_ordinarySubmodule_iff, ← hidaIdemp_restrictScalars_apply]
        have hf := LinearMap.congr_fun (comp_hidaIdemp_eq (zmodPowFinStepProj p d k) hcomm)
          (xk (k + 1)).1
        simp only [LinearMap.comp_apply] at hf
        rw [← hf, hidaIdemp_restrictScalars_apply, mem_ordinarySubmodule_iff.mp (xk (k + 1)).2]
      have happly : ordinaryAut (padicEndModPow U k) ⟨_, hmem⟩ =
          ordinaryAut (padicEndModPow U k) (xk k) := Subtype.ext <| by
        change padicEndModPow U k (zmodPowFinStepProj p d k (xk (k + 1)).1) =
          padicEndModPow U k (xk k).1
        have hs := LinearMap.congr_fun hcomm (xk (k + 1)).1
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hs
        rw [← hs, show padicEndModPow U (k + 1) (xk (k + 1)).1 =
            fun j ↦ PadicInt.toZModPow (k + 1) (y.1 j) from
            congr_arg Subtype.val ((ordinaryAut (padicEndModPow U (k + 1))).apply_symm_apply _),
          show padicEndModPow U k (xk k).1 = fun j ↦ PadicInt.toZModPow k (y.1 j) from
            congr_arg Subtype.val ((ordinaryAut (padicEndModPow U k)).apply_symm_apply _)]
        funext i; exact PadicInt.cast_toZModPow k (k + 1) (Nat.le_succ k) (y.1 i)
      exact congr_arg Subtype.val ((ordinaryAut (padicEndModPow U k)).injective happly)
    let x : Fin d → ℤ_[p] := (padicFinProjLimitEquiv p d).symm ⟨fun k ↦ (xk k).1, hcompat⟩
    have hxMod : ∀ k, (fun j ↦ PadicInt.toZModPow k (x j)) = (xk k).1 := fun k ↦
      funext fun j ↦ toZModPow_padicFinProjLimitEquiv_symm p ⟨fun m ↦ (xk m).1, hcompat⟩ k j
    have hxOrd : x ∈ padicOrdinarySubmodule U := mem_padicOrdinarySubmodule_iff.mpr <|
      funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ by
        rw [toZModPow_padicHidaIdemp, hxMod k, mem_ordinarySubmodule_iff.mp (xk k).2,
          ← congr_fun (hxMod k) i]
    refine ⟨⟨x, hxOrd⟩, Subtype.ext <| funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ ?_⟩
    change PadicInt.toZModPow k (U x i) = PadicInt.toZModPow k (y.1 i)
    rw [← padicEndModPow_apply_toZModPow, hxMod k]
    exact congr_fun
      (congr_arg Subtype.val ((ordinaryAut (padicEndModPow U k)).apply_symm_apply _)) i

/-- **Invertibility on the `ℤ_[p]`-ordinary part**: `U` restricts to a `ℤ_[p]`-linear automorphism
`padicOrdinaryAut U : padicOrdinarySubmodule U ≃ₗ[ℤ_[p]] padicOrdinarySubmodule U`. -/
@[expose] def padicOrdinaryAut (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) :
    padicOrdinarySubmodule U ≃ₗ[ℤ_[p]] padicOrdinarySubmodule U :=
  LinearEquiv.ofBijective (U.restrict (mapsTo_padicOrdinarySubmodule U))
    (bijective_padicOrdinaryRestriction U)

/-- **`p`-adic topological nilpotence on `padicNilpotentSubmodule U`**: for every `k : ℕ`,
there exists `N` such that `p ^ k ∣ (U ^ m) v i` for all `m ≥ N`, `v ∈ M^nil`, `i : Fin d`. -/
theorem padicNilpotent_dvd_pow (U : Module.End ℤ_[p] (Fin d → ℤ_[p])) (k : ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ v ∈ padicNilpotentSubmodule U, ∀ i : Fin d,
      (p : ℤ_[p]) ^ k ∣ (U ^ m) v i :=
  ⟨(Nat.card (Module.End (ZMod (p ^ k)) (Fin d → ZMod (p ^ k)))).factorial, fun m hm v hv i ↦ by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      ← padicEndModPow_apply_toZModPow, padicEndModPow_pow]
    have hvmod : (fun j ↦ PadicInt.toZModPow k (v j)) ∈
        nilpotentSubmodule (padicEndModPow U k) := mem_nilpotentSubmodule_iff.mpr <| funext fun j ↦
      by have h0 := toZModPow_padicHidaIdemp U k v j
         rw [mem_padicNilpotentSubmodule_iff.mp hv, Pi.zero_apply, map_zero] at h0; exact h0.symm
    exact congr_fun (pow_apply_eq_zero_of_mem_nilpotentSubmodule hvmod hm) i⟩

end PadicEndLift

end PadicLifting

/-! ### 6. Slope-`0` Eigenform Criterion over Commutative Rings, `ZMod (p ^ k)`, and `ℤ_[p]` -/

section SlopeZeroCriterion

/-- Eigenvector power law `(U ^ r) v = a ^ r • v`. -/
private theorem end_pow_apply_of_eigenvec {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {U : Module.End R M} {v : M} {a : R} (hv : U v = a • v) (r : ℕ) :
    (U ^ r) v = (a ^ r) • v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, mul_comm]

/-- Over any commutative ring `R`, an eigenvector `U v = a • v` with unit eigenvalue `a` lies in
`ordinarySubmodule U`. -/
theorem mem_ordinarySubmodule_of_eigenvec_isUnit {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite M] {U : Module.End R M} {v : M} {a : R}
    (hv : U v = a • v) (ha : IsUnit a) : v ∈ ordinarySubmodule U := by
  rw [ordinarySubmodule_eq_iInf_range_pow, Submodule.mem_iInf]
  rcases ha with ⟨u, rfl⟩
  intro k
  refine ⟨((u⁻¹ : Rˣ) : R) ^ k • v, ?_⟩
  rw [map_smul, end_pow_apply_of_eigenvec hv k, smul_smul, ← mul_pow]; simp

/-- Over any commutative ring `R`, an eigenvector `U v = a • v` with nilpotent eigenvalue `a` lies
in `nilpotentSubmodule U` (so `hidaIdemp U v = 0`). -/
theorem mem_nilpotentSubmodule_of_eigenvec_isNilpotent {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Finite M] {U : Module.End R M} {v : M} {a : R}
    (hv : U v = a • v) (ha : IsNilpotent a) : v ∈ nilpotentSubmodule U := by
  rcases ha with ⟨k, hk⟩
  rw [nilpotentSubmodule_eq_iSup_ker_pow]
  refine Submodule.mem_iSup_of_mem k ?_
  rw [LinearMap.mem_ker, end_pow_apply_of_eigenvec hv k, hk, zero_smul]

/-- In `ZMod (p ^ k)` (`p` prime, `k ≥ 1`), an element `a` is divisible by `p` iff `p ∣ a.val`. -/
theorem prime_dvd_zmodPow_iff_dvd_val {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    (p : ZMod (p ^ k)) ∣ a ↔ p ∣ a.val := by
  have _ : NeZero (p ^ k) := ⟨(pow_pos (Fact.out : p.Prime).pos k).ne'⟩
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨c, hc⟩ ↦
    ⟨(c : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val a, hc, Nat.cast_mul]⟩⟩
  have hmod : a.val = (p * b.val) % p ^ k := by
    simpa [Nat.mod_eq_of_lt (ZMod.val_lt a)] using
      (ZMod.natCast_eq_natCast_iff' a.val (p * b.val) (p ^ k)).mp (by simp [hb])
  exact Nat.dvd_of_mod_eq_zero <| by
    rw [hmod, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega)), Nat.mul_mod_right]

/-- In `ZMod (p ^ k)` (`p` prime, `k ≥ 1`), `IsUnit a ↔ ¬ ((p : ZMod (p ^ k)) ∣ a)`. -/
theorem isUnit_iff_not_dvd_zmodPow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    IsUnit a ↔ ¬ ((p : ZMod (p ^ k)) ∣ a) := by
  rw [prime_dvd_zmodPow_iff_dvd_val hk a]
  simpa [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := a.val) (Fact.out : p.Prime) (by omega : 0 < k))

/-- In `ZMod (p ^ k)` (`p` prime, `k ≥ 1`), `IsNilpotent a ↔ (p : ZMod (p ^ k)) ∣ a`. -/
theorem isNilpotent_iff_dvd_zmodPow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    IsNilpotent a ↔ (p : ZMod (p ^ k)) ∣ a :=
  ⟨fun ⟨m, hm⟩ ↦ by_contra fun hndvd ↦ by
      have hu : IsUnit (a ^ m) := ((isUnit_iff_not_dvd_zmodPow hk a).mpr hndvd).pow m
      rw [hm] at hu
      have _ : Nontrivial (ZMod (p ^ k)) :=
        ZMod.nontrivial_iff.mpr (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)).ne'
      exact not_isUnit_zero hu,
    fun ⟨b, hb⟩ ↦ ⟨k, by rw [hb, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩⟩

/-- **Slope-`0` eigenform criterion over `ZMod (p ^ k)`**: for a nonzero eigenvector `U v = a • v`
in a finite `ZMod (p ^ k)`-module (`k ≥ 1`), `v ∈ ordinarySubmodule U ↔ IsUnit a`. -/
theorem mem_ordinarySubmodule_iff_isUnit_of_eigenvec_zmodPow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M] [Finite M]
    {U : Module.End (ZMod (p ^ k)) M} {v : M} {a : ZMod (p ^ k)}
    (hv : U v = a • v) (hv0 : v ≠ 0) : v ∈ ordinarySubmodule U ↔ IsUnit a := by
  refine ⟨fun hord ↦ by_contra fun hnu ↦ hv0 ?_, mem_ordinarySubmodule_of_eigenvec_isUnit hv⟩
  have hdvd : (p : ZMod (p ^ k)) ∣ a :=
    not_not.mp fun hnd ↦ hnu ((isUnit_iff_not_dvd_zmodPow hk a).mpr hnd)
  have hmem : v ∈ ordinarySubmodule U ⊓ nilpotentSubmodule U :=
    ⟨hord, mem_nilpotentSubmodule_of_eigenvec_isNilpotent hv
      ((isNilpotent_iff_dvd_zmodPow hk a).mpr hdvd)⟩
  rwa [(isCompl_ordinarySubmodule_nilpotentSubmodule U).inf_eq_bot, Submodule.mem_bot] at hmem

/-- Positive slope (`p ∣ a`) forces `hidaIdemp U v = 0` over `ZMod (p ^ k)`. -/
theorem hidaIdemp_apply_eq_zero_of_dvd_eigenval_zmodPow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {M : Type*} [AddCommGroup M] [Module (ZMod (p ^ k)) M] [Finite M]
    {U : Module.End (ZMod (p ^ k)) M} {v : M} {a : ZMod (p ^ k)}
    (hv : U v = a • v) (hdvd : (p : ZMod (p ^ k)) ∣ a) : hidaIdemp U v = 0 :=
  mem_nilpotentSubmodule_of_eigenvec_isNilpotent hv ((isNilpotent_iff_dvd_zmodPow hk a).mpr hdvd)

/-- Reduction of a `ℤ_[p]`-eigenvector modulo `p ^ k`. -/
private theorem padicEndModPow_eigenvec {p d : ℕ} [Fact p.Prime]
    {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} {a : ℤ_[p]}
    (hv : U v = a • v) (k : ℕ) :
    padicEndModPow U k (fun j ↦ PadicInt.toZModPow k (v j)) =
      PadicInt.toZModPow k a • (fun j ↦ PadicInt.toZModPow k (v j)) := funext fun j ↦ by
  rw [padicEndModPow_apply_toZModPow, hv, Pi.smul_apply, smul_eq_mul, map_mul,
    Pi.smul_apply, smul_eq_mul]

/-- Over `ℤ_[p]`, a slope-`0` (`IsUnit a`) eigenvector satisfies `padicHidaIdemp U v = v`. -/
theorem padicHidaIdemp_apply_eq_self_of_isUnit_eigenval {p d : ℕ} [Fact p.Prime]
    {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} {a : ℤ_[p]}
    (hv : U v = a • v) (ha : IsUnit a) : padicHidaIdemp U v = v :=
  funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ by
    rw [toZModPow_padicHidaIdemp]
    exact congr_fun (mem_ordinarySubmodule_iff.mp (mem_ordinarySubmodule_of_eigenvec_isUnit
      (padicEndModPow_eigenvec hv k) (ha.map (PadicInt.toZModPow k)))) i

/-- Over `ℤ_[p]`, a positive-slope (`p ∣ a`) eigenvector satisfies `padicHidaIdemp U v = 0`. -/
theorem padicHidaIdemp_apply_eq_zero_of_dvd_eigenval {p d : ℕ} [Fact p.Prime]
    {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} {a : ℤ_[p]}
    (hv : U v = a • v) (hdvd : (p : ℤ_[p]) ∣ a) : padicHidaIdemp U v = 0 :=
  funext fun i ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ by
    rw [toZModPow_padicHidaIdemp, Pi.zero_apply, map_zero]
    cases k with
    | zero =>
      have _ : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ k =>
      rcases hdvd with ⟨b, rfl⟩
      exact congr_fun (hidaIdemp_apply_eq_zero_of_dvd_eigenval_zmodPow (Nat.succ_pos k)
        (padicEndModPow_eigenvec hv (k + 1)) ⟨PadicInt.toZModPow (k + 1) b, by simp⟩) i

/-- **Exact slope-`0` eigenform criterion over `ℤ_[p]`**: for a nonzero eigenvector `U v = a • v`
in `Fin d → ℤ_[p]`, `v ∈ padicOrdinarySubmodule U ↔ IsUnit a`. -/
theorem mem_padicOrdinarySubmodule_iff_isUnit {p d : ℕ} [Fact p.Prime]
    {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} {a : ℤ_[p]}
    (hv : U v = a • v) (hv0 : v ≠ 0) : v ∈ padicOrdinarySubmodule U ↔ IsUnit a :=
  ⟨fun hord ↦ by_contra fun hnu ↦ hv0 <| by
      have hdvd : (p : ℤ_[p]) ∣ a :=
        (PadicInt.norm_lt_one_iff_dvd a).mp (PadicInt.not_isUnit_iff.mp hnu)
      have h0 := padicHidaIdemp_apply_eq_zero_of_dvd_eigenval hv hdvd
      rwa [mem_padicOrdinarySubmodule_iff.mp hord] at h0,
    fun ha ↦ mem_padicOrdinarySubmodule_iff.mpr
      (padicHidaIdemp_apply_eq_self_of_isUnit_eigenval hv ha)⟩

/-- Norm formulation: `v ∈ padicOrdinarySubmodule U ↔ ‖a‖ = 1`. -/
theorem mem_padicOrdinarySubmodule_iff_norm_eq_one {p d : ℕ} [Fact p.Prime]
    {U : Module.End ℤ_[p] (Fin d → ℤ_[p])} {v : Fin d → ℤ_[p]} {a : ℤ_[p]}
    (hv : U v = a • v) (hv0 : v ≠ 0) : v ∈ padicOrdinarySubmodule U ↔ ‖a‖ = 1 :=
  (mem_padicOrdinarySubmodule_iff_isUnit hv hv0).trans PadicInt.isUnit_iff

end SlopeZeroCriterion

/-! ### 7. Concrete 0-Binder Realizations and Sharp Counterexamples -/

section ConcreteRealizations

/-- Helper identifying `hidaIdemp (Matrix.toLin' A)` with `Matrix.toLin' E` whenever `A ^ m = E`
and `E * E = E` for `0 < m`. -/
private theorem hidaIdemp_toLin'_eq {R : Type*} [CommRing R] [Finite R] {d : ℕ}
    (A E : Matrix (Fin d) (Fin d) R) (m : ℕ) (hm : 0 < m)
    (hpow : A ^ m = E) (hidem : E * E = E) :
    hidaIdemp (Matrix.toLin' A) = Matrix.toLin' E := by
  have hlinpow : ∀ r : ℕ, (Matrix.toLin' A) ^ r = Matrix.toLin' (A ^ r) := fun r ↦ by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ r ih => rw [pow_succ', pow_succ', Module.End.mul_eq_comp, ih, ← Matrix.toLin'_mul]
  rw [hidaIdemp_eq_pow_of_isIdempotentElem hm (by
    change ((Matrix.toLin' A) ^ m) * ((Matrix.toLin' A) ^ m) = (Matrix.toLin' A) ^ m
    rw [hlinpow m, hpow, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hidem]), hlinpow m, hpow]

/-- Helper computing `Nat.card M^ord` and `Nat.card M^nil` for a `2 × 2` idempotent whose second
row is zero and `(0, 0)` entry is `1`. -/
private theorem card_twoByTwo_rankOne {R : Type*} [CommRing R] [Finite R]
    (U : Matrix (Fin 2) (Fin 2) R) (b : R)
    (heq : hidaIdemp (Matrix.toLin' U) = Matrix.toLin' !![1, b; 0, 0]) :
    Nat.card (ordinarySubmodule (Matrix.toLin' U)) = Nat.card R ∧
      Nat.card R * Nat.card (nilpotentSubmodule (Matrix.toLin' U)) = Nat.card R ^ 2 := by
  let e : R ≃ ordinarySubmodule (Matrix.toLin' U) :=
    { toFun := fun c ↦ ⟨![c, 0], by
        rw [mem_ordinarySubmodule_iff, heq]
        ext i; fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
      invFun := fun w ↦ w.1 0, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        rw [mem_ordinarySubmodule_iff, heq] at hw
        have h1 : w 1 = 0 := by
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using (congr_fun hw 1).symm
        ext i; fin_cases i <;> simp [h1] }
  have hc : Nat.card (ordinarySubmodule (Matrix.toLin' U)) = Nat.card R := (Nat.card_congr e).symm
  have htot := card_eq_mul_card_ordinary_nilpotent (Matrix.toLin' U)
  rw [hc, Nat.card_fun, Nat.card_fin] at htot; exact ⟨hc, htot.symm⟩

/-- **Concrete `2 × 2` mixed-slope Hecke realizations over `ZMod 9` (`p = 3`) and `ZMod 25`
(`p = 5`)**: slope-`0` and slope-`1` eigenvalues, exact Hida idempotents, and cardinalities. -/
theorem zmod9_zmod25_twoByTwo_hidaIdemp_realization :
    let U₉ : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![2, 1; 0, 3]
    let E₉ : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![1, 8; 0, 0]
    let U₂₅ : Matrix (Fin 2) (Fin 2) (ZMod 25) := !![2, 3; 0, 5]
    let E₂₅ : Matrix (Fin 2) (Fin 2) (ZMod 25) := !![1, 24; 0, 0]
    (hidaIdemp (Matrix.toLin' U₉) = Matrix.toLin' E₉ ∧
      Matrix.toLin' U₉ ![1, 0] = (2 : ZMod 9) • ![1, 0] ∧
      Matrix.toLin' U₉ ![1, 1] = (3 : ZMod 9) • ![1, 1] ∧
      hidaIdemp (Matrix.toLin' U₉) ![1, 0] = ![1, 0] ∧ hidaIdemp (Matrix.toLin' U₉) ![1, 1] = 0 ∧
      Nat.card (ordinarySubmodule (Matrix.toLin' U₉)) = 9 ∧
      Nat.card (nilpotentSubmodule (Matrix.toLin' U₉)) = 9) ∧
    (hidaIdemp (Matrix.toLin' U₂₅) = Matrix.toLin' E₂₅ ∧
      Matrix.toLin' U₂₅ ![1, 0] = (2 : ZMod 25) • ![1, 0] ∧
      Matrix.toLin' U₂₅ ![1, 1] = (5 : ZMod 25) • ![1, 1] ∧
      hidaIdemp (Matrix.toLin' U₂₅) ![1, 0] = ![1, 0] ∧ hidaIdemp (Matrix.toLin' U₂₅) ![1, 1] = 0 ∧
      Nat.card (ordinarySubmodule (Matrix.toLin' U₂₅)) = 25 ∧
      Nat.card (nilpotentSubmodule (Matrix.toLin' U₂₅)) = 25) := by
  intro U₉ E₉ U₂₅ E₂₅
  have h9 := hidaIdemp_toLin'_eq U₉ E₉ 6 (by decide) (by decide) (by decide)
  have h25 := hidaIdemp_toLin'_eq U₂₅ E₂₅ 20 (by decide) (by
    have h5 : U₂₅ ^ 5 = !![7, 18; 0, 0] := by decide
    rw [show (20 : ℕ) = 5 * 4 by rfl, pow_mul, h5]; decide) (by decide)
  have hc9 := card_twoByTwo_rankOne U₉ (8 : ZMod 9) h9; rw [Nat.card_zmod] at hc9
  have hc25 := card_twoByTwo_rankOne U₂₅ (24 : ZMod 25) h25; rw [Nat.card_zmod] at hc25
  exact ⟨⟨h9, by decide, by decide, by rw [h9]; decide, by rw [h9]; decide, hc9.1, by omega⟩,
    ⟨h25, by decide, by decide, by rw [h25]; decide, by rw [h25]; decide, hc25.1, by omega⟩⟩

/-- **Concrete `3 × 3` mixed-slope Hecke realizations over `ZMod 27` (`p = 3`) and `ZMod 49`
(`p = 7`)**: rank-`2` ordinary part over `ZMod 27` and rank-`1` ordinary part coupled to a `2 × 2`
slope-`1` Jordan block over `ZMod 49`. -/
theorem zmod27_zmod49_threeByThree_hidaIdemp_realization :
    let U₂₇ : Matrix (Fin 3) (Fin 3) (ZMod 27) := !![2, 0, 1; 0, 5, 2; 0, 0, 3]
    let E₂₇ : Matrix (Fin 3) (Fin 3) (ZMod 27) := !![1, 0, 26; 0, 1, 1; 0, 0, 0]
    let U₄₉ : Matrix (Fin 3) (Fin 3) (ZMod 49) := !![3, 4, 0; 0, 7, 1; 0, 0, 7]
    let E₄₉ : Matrix (Fin 3) (Fin 3) (ZMod 49) := !![1, 48, 37; 0, 0, 0; 0, 0, 0]
    (hidaIdemp (Matrix.toLin' U₂₇) = Matrix.toLin' E₂₇ ∧
      Matrix.toLin' U₂₇ ![1, 0, 0] = (2 : ZMod 27) • ![1, 0, 0] ∧
      Matrix.toLin' U₂₇ ![0, 1, 0] = (5 : ZMod 27) • ![0, 1, 0] ∧
      Matrix.toLin' U₂₇ ![1, 26, 1] = (3 : ZMod 27) • ![1, 26, 1] ∧
      hidaIdemp (Matrix.toLin' U₂₇) ![1, 0, 0] = ![1, 0, 0] ∧
      hidaIdemp (Matrix.toLin' U₂₇) ![0, 1, 0] = ![0, 1, 0] ∧
      hidaIdemp (Matrix.toLin' U₂₇) ![1, 26, 1] = 0 ∧
      Nat.card (ordinarySubmodule (Matrix.toLin' U₂₇)) = 729 ∧
      Nat.card (nilpotentSubmodule (Matrix.toLin' U₂₇)) = 27) ∧
    (hidaIdemp (Matrix.toLin' U₄₉) = Matrix.toLin' E₄₉ ∧
      Matrix.toLin' U₄₉ ![1, 0, 0] = (3 : ZMod 49) • ![1, 0, 0] ∧
      Matrix.toLin' U₄₉ ![1, 1, 0] = (7 : ZMod 49) • ![1, 1, 0] ∧
      hidaIdemp (Matrix.toLin' U₄₉) ![1, 0, 0] = ![1, 0, 0] ∧
      hidaIdemp (Matrix.toLin' U₄₉) ![1, 1, 0] = 0 ∧ hidaIdemp (Matrix.toLin' U₄₉) ![12, 0, 1] = 0 ∧
      Nat.card (ordinarySubmodule (Matrix.toLin' U₄₉)) = 49 ∧
      Nat.card (nilpotentSubmodule (Matrix.toLin' U₄₉)) = 2401) := by
  intro U₂₇ E₂₇ U₄₉ E₄₉
  have h27 := hidaIdemp_toLin'_eq U₂₇ E₂₇ 18 (by decide) (by decide) (by decide)
  have h49 := hidaIdemp_toLin'_eq U₄₉ E₄₉ 42 (by decide) (by
    have h6 : U₄₉ ^ 6 = !![43, 6, 23; 0, 0, 0; 0, 0, 0] := by decide
    rw [show (42 : ℕ) = 6 * 7 by rfl, pow_mul, h6]; decide) (by decide)
  let e27 : ZMod 27 × ZMod 27 ≃ ordinarySubmodule (Matrix.toLin' U₂₇) :=
    ⟨fun p ↦ ⟨![p.1, p.2, 0], mem_ordinarySubmodule_iff.mpr <| by
        rw [h27]; ext i; fin_cases i <;>
          simp [E₂₇, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩,
      fun w ↦ (w.1 0, w.1 1), fun ⟨_, _⟩ ↦ rfl, fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        rw [mem_ordinarySubmodule_iff, h27] at hw
        have h2 : w 2 = 0 := by
          simpa [E₂₇, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            using (congr_fun hw 2).symm
        ext i; fin_cases i <;> simp [h2]⟩
  let e49 : ZMod 49 ≃ ordinarySubmodule (Matrix.toLin' U₄₉) :=
    ⟨fun c ↦ ⟨![c, 0, 0], mem_ordinarySubmodule_iff.mpr <| by
        rw [h49]; ext i; fin_cases i <;>
          simp [E₄₉, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩,
      fun w ↦ w.1 0, fun _ ↦ rfl, fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        rw [mem_ordinarySubmodule_iff, h49] at hw
        have h12 : w 1 = 0 ∧ w 2 = 0 := ⟨by
          simpa [E₄₉, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            using (congr_fun hw 1).symm, by
          simpa [E₄₉, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
            using (congr_fun hw 2).symm⟩
        ext i; fin_cases i <;> simp [h12.1, h12.2]⟩
  have hc27 : Nat.card (ordinarySubmodule (Matrix.toLin' U₂₇)) = 729 :=
    (Nat.card_congr e27).symm.trans (by rw [Nat.card_prod, Nat.card_zmod])
  have hc49 : Nat.card (ordinarySubmodule (Matrix.toLin' U₄₉)) = 49 :=
    (Nat.card_congr e49).symm.trans (Nat.card_zmod 49)
  have ht27 := card_eq_mul_card_ordinary_nilpotent (Matrix.toLin' U₂₇)
  rw [hc27, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at ht27
  have ht49 := card_eq_mul_card_ordinary_nilpotent (Matrix.toLin' U₄₉)
  rw [hc49, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at ht49
  exact ⟨⟨h27, by decide, by decide, by decide, by rw [h27]; decide, by rw [h27]; decide,
      by rw [h27]; decide, hc27, by omega⟩,
    ⟨h49, by decide, by decide, by rw [h49]; decide, by rw [h49]; decide, by rw [h49]; decide,
      hc49, by omega⟩⟩

/-- **Concrete `ZMod (3 ^ k)` / `ℤ_[3]` tower realization**: for `U = !![2, 1; 0, 3]` over `ℤ_[3]`,
`padicHidaIdemp U = !![1, -1; 0, 0]`, fixing `(1, 0)` (slope `0`), annihilating `(1, 1)`
(slope `1`), and matching `hidaIdemp (U mod 3 ^ k)` at every level `k`. -/
theorem padicThree_tower_hidaIdemp_realization :
    let U : Matrix (Fin 2) (Fin 2) ℤ_[3] := !![2, 1; 0, 3]
    let E : Matrix (Fin 2) (Fin 2) ℤ_[3] := !![1, -1; 0, 0]
    let v₀ : Fin 2 → ℤ_[3] := ![1, 0]; let v₁ : Fin 2 → ℤ_[3] := ![1, 1]
    padicHidaIdemp (Matrix.toLin' U) = Matrix.toLin' E ∧
      Matrix.toLin' U v₀ = (2 : ℤ_[3]) • v₀ ∧ Matrix.toLin' U v₁ = (3 : ℤ_[3]) • v₁ ∧
      v₀ ∈ padicOrdinarySubmodule (Matrix.toLin' U) ∧
      v₁ ∈ padicNilpotentSubmodule (Matrix.toLin' U) ∧
      (∀ k : ℕ, hidaIdemp (padicEndModPow (Matrix.toLin' U) k) =
        Matrix.toLin' (E.map (PadicInt.toZModPow k))) := by
  intro U E v₀ v₁
  have hv0 : Matrix.toLin' U v₀ = (2 : ℤ_[3]) • v₀ := funext fun i ↦ by
    fin_cases i <;> simp [U, v₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hv1 : Matrix.toLin' U v₁ = (3 : ℤ_[3]) • v₁ := funext fun i ↦ by
    fin_cases i <;> simp [U, v₁, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; norm_num
  have h2unit : IsUnit (2 : ℤ_[3]) := by_contra fun h ↦ by
    have := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) 2).mp (PadicInt.not_isUnit_iff.mp h); omega
  have hev0 := padicHidaIdemp_apply_eq_self_of_isUnit_eigenval hv0 h2unit
  have hev1 := padicHidaIdemp_apply_eq_zero_of_dvd_eigenval hv1 (dvd_refl _)
  have heq : padicHidaIdemp (Matrix.toLin' U) = Matrix.toLin' E := LinearMap.ext fun v ↦
    funext fun i ↦ by
      have hvsplit : v = (v 0 - v 1) • v₀ + (v 1) • v₁ := funext fun j ↦ by
        fin_cases j <;> simp [v₀, v₁]
      rw [show padicHidaIdemp (Matrix.toLin' U) v = (v 0 - v 1) • v₀ by
        conv_lhs => rw [hvsplit]
        rw [map_add, map_smul, map_smul, hev0, hev1, smul_zero, add_zero]]
      fin_cases i <;> simp [E, v₀, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]; ring
  refine ⟨heq, hv0, hv1, mem_padicOrdinarySubmodule_iff.mpr hev0,
    mem_padicNilpotentSubmodule_iff.mpr hev1, fun k ↦ LinearMap.ext fun w ↦ funext fun i ↦ by
      let z : Fin 2 → ℤ_[3] := ![(w 0).val, (w 1).val]
      have hred := toZModPow_padicHidaIdemp (Matrix.toLin' U) k z i
      rw [show (fun j ↦ PadicInt.toZModPow k (z j)) = w from funext fun j ↦ by
        fin_cases j <;> simp [z], heq] at hred
      rw [← hred]; fin_cases i <;> simp [E, z, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩

/-- **Sharp counterexample (non-finite module)**: on `Polynomial ℤ` with multiplication by `X`,
`U ^ m! ≠ U ^ n!` for all `1 ≤ m < n`, so `U ^ n!` never stabilizes. -/
theorem nonFinite_polyInt_no_stabilization_counterexample :
    let U : Module.End ℤ (Polynomial ℤ) := LinearMap.mulLeft ℤ Polynomial.X
    (∀ m n : ℕ, 1 ≤ m → m < n → U ^ m.factorial ≠ U ^ n.factorial) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, U ^ n.factorial = U ^ N.factorial) := by
  intro U
  have hpow : ∀ k : ℕ, (U ^ k) (1 : Polynomial ℤ) = Polynomial.X ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]; rfl
  have hne : ∀ m n : ℕ, 1 ≤ m → m < n → U ^ m.factorial ≠ U ^ n.factorial := fun m n hm hmn heq ↦ by
    have hdeg := congr_arg Polynomial.natDegree (LinearMap.congr_fun heq (1 : Polynomial ℤ))
    rw [hpow, hpow, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at hdeg
    have hlt : m.factorial < n.factorial := lt_of_lt_of_le
      (by rw [Nat.factorial_succ]; exact lt_mul_of_one_lt_left (Nat.factorial_pos m) (by omega))
      (Nat.factorial_le hmn)
    omega
  exact ⟨hne, fun ⟨N, hN⟩ ↦ hne (max 1 N) (max 1 N + 1) (le_max_left 1 N) (Nat.lt_succ_self _)
    ((hN _ (le_max_right 1 N)).trans (hN _ ((le_max_right 1 N).trans (Nat.le_succ _))).symm)⟩

/-- **Sharp counterexamples (positive slope and non-commuting operator)** over `ZMod 9`:
the slope-`1` eigenvector `(1, 1)` of `U = !![2, 1; 0, 3]` is killed by `hidaIdemp U`, while
`T = !![0, 0; 1, 0]` fails to commute with both `U` and `hidaIdemp U`. -/
theorem positiveSlope_and_nonCommuting_counterexamples :
    let U : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![2, 1; 0, 3]
    let T : Matrix (Fin 2) (Fin 2) (ZMod 9) := !![0, 0; 1, 0]
    let v₁ : Fin 2 → ZMod 9 := ![1, 1]
    (v₁ ≠ 0 ∧ Matrix.toLin' U v₁ = (3 : ZMod 9) • v₁ ∧ hidaIdemp (Matrix.toLin' U) v₁ = 0 ∧
      v₁ ∉ ordinarySubmodule (Matrix.toLin' U)) ∧
      (Matrix.toLin' T ∘ₗ Matrix.toLin' U ≠ Matrix.toLin' U ∘ₗ Matrix.toLin' T ∧
        Matrix.toLin' T ∘ₗ hidaIdemp (Matrix.toLin' U) ≠
          hidaIdemp (Matrix.toLin' U) ∘ₗ Matrix.toLin' T) := by
  intro U T v₁; have hreal := zmod9_zmod25_twoByTwo_hidaIdemp_realization.1
  have hv1ne : v₁ ≠ 0 := by decide
  refine ⟨⟨hv1ne, hreal.2.2.1, hreal.2.2.2.2.1, fun hmem ↦
      hv1ne (by rw [mem_ordinarySubmodule_iff, hreal.2.2.2.2.1] at hmem; exact hmem.symm)⟩,
    ⟨fun h ↦ (show Matrix.toLin' T (Matrix.toLin' U ![1, 0]) ≠
        Matrix.toLin' U (Matrix.toLin' T ![1, 0]) by decide) (LinearMap.congr_fun h ![1, 0]),
      fun h ↦ by
        rw [hreal.1] at h
        exact (show Matrix.toLin' T (Matrix.toLin' (!![1, 8; 0, 0] : Matrix _ _ (ZMod 9)) ![1, 0]) ≠
          Matrix.toLin' (!![1, 8; 0, 0] : Matrix _ _ (ZMod 9)) (Matrix.toLin' T ![1, 0]) by decide)
          (LinearMap.congr_fun h ![1, 0])⟩⟩

end ConcreteRealizations

end PaperLib.NumberTheory.ModularForms.HidaOrdinaryFamily
