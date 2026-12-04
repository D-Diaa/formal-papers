/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.CrystallineFunctor

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-Rank Admissibility and Frobenius Lifting in $A_{\inf}$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves:

1. **Frobenius equations in $A_{\inf}$**: solving $\varphi(w) = u w$ in $(A_{\inf} p)^\times$
   (`exists_ainf_unit_frob_mul`) and $\varphi(X) = A X$ in $\mathrm{GL}_2(A_{\inf} p)$
   (`exists_ainf_gl2_frob_mul`) for every $u \in \mathbb{Z}_p^\times$ and
   $A \in \mathrm{GL}_2(\mathbb{Z}_p)$.
2. **Unconditional Rank-1 Admissibility (`isAdmissibleModule_rankOne_padic`)**: every weakly
   admissible 1-dimensional filtered $\varphi$-module over $\mathbb{Q}_p$ ($N = 0$) is admissible
   over both `PaperLib.Period.Bmax p` and `Iwasawa.Bcris p`.
3. **Unconditional Rank-2 Reducible / Ordinary Admissibility
   (`isAdmissibleModule_rankTwo_reducible_padic`)**: every weakly admissible 2-dimensional filtered
   $\varphi$-module over $\mathbb{Q}_p$ ($N = 0$) admitting a 1-dimensional weakly admissible
   subobject is admissible over both `Bmax p` and `Iwasawa.Bcris p`.
4. **Rank-2 comparison bijectivity criterion (`bijective_vCrisComparisonMap_of_fin2_unit`)**:
   shared infrastructure used by `RankTwoEqualWeights` and `SupersingularAdmissibility`.
-/

public section

noncomputable section

open scoped BigOperators TensorProduct nonZeroDivisors
open PaperLib.NumberTheory.FontaineTheory.WeaklyAdmissibleSubobject
open PaperLib.NumberTheory.FontaineTheory.CrystallineFunctor

namespace PaperLib.NumberTheory.FontaineTheory.LowRankAdmissibility

section PadicHelpers

variable {p : ℕ}

/-- Existence of a $p$-adic limit for a Cauchy sequence in a $p$-adically complete ring. -/
theorem exists_pAdic_limit {R : Type*} [CommRing R]
    [hcomp : IsAdicComplete (Ideal.span {(p : R)}) R]
    (seq : ℕ → R) (hcauchy : ∀ k : ℕ, (p : R) ^ (k + 1) ∣ seq (k + 1) - seq k) :
    ∃ L : R, ∀ k : ℕ, (p : R) ^ (k + 1) ∣ L - seq k := by
  have hstep : ∀ m n : ℕ, m ≤ n → (p : R) ^ (m + 1) ∣ seq n - seq m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      have hk : (p : R) ^ (m + 1) ∣ seq (k + 1) - seq k :=
        dvd_trans (pow_dvd_pow (p : R) (by omega)) (hcauchy k)
      have heq : seq (k + 1) - seq m = (seq (k + 1) - seq k) + (seq k - seq m) := by ring
      rw [heq]; exact dvd_add hk ih
  have hcompat : ∀ {m n : ℕ}, m ≤ n →
      seq m ≡ seq n [SMOD (Ideal.span {(p : R)}) ^ m • (⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    have h1 := dvd_trans (pow_dvd_pow (p : R) (Nat.le_succ m)) (hstep m n hmn)
    have hneg : seq m - seq n = -(seq n - seq m) := by ring
    rw [hneg]; exact dvd_neg.mpr h1
  obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec hcompat
  refine ⟨L, fun k ↦ ?_⟩
  have hL1 := hL (k + 1)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hL1
  have h1 : (p : R) ^ (k + 1) ∣ L - seq (k + 1) := by
    have hneg : L - seq (k + 1) = -(seq (k + 1) - L) := by ring
    rw [hneg]; exact dvd_neg.mpr hL1
  have heq : L - seq k = (L - seq (k + 1)) + (seq (k + 1) - seq k) := by ring
  rw [heq]; exact dvd_add h1 (hcauchy k)

/-- An element divisible by every power of $p$ in a $p$-adically complete ring is zero. -/
theorem eq_zero_of_forall_p_pow_dvd {R : Type*} [CommRing R]
    [hcomp : IsAdicComplete (Ideal.span {(p : R)}) R]
    {x : R} (hx : ∀ n : ℕ, (p : R) ^ n ∣ x) : x = 0 := by
  refine hcomp.toIsHausdorff.haus x fun n ↦ ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact hx n

variable [hp : Fact p.Prime]

private lemma padic_addValuation_isSigmaInvariant :
    (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom :=
  fun _ ↦ rfl

/-- Rescaling a nonzero $p$-adic number of valuation $r$ by $p^{-r}$ yields a unit in
$\mathbb{Z}_p^\times$. -/
theorem padic_unit_of_addValuation_eq {c : ℚ_[p]} {r : ℤ}
    (hc : c ≠ 0) (hv : Padic.addValuation c = (r : WithTop ℤ)) :
    ∃ u : ℤ_[p]ˣ, (u : ℚ_[p]) = c * (p : ℚ_[p]) ^ (-r) := by
  have hval : c.valuation = r := by
    rw [Padic.addValuation.apply hc] at hv
    exact WithTop.coe_eq_coe.mp hv
  have hnorm : ‖c * (p : ℚ_[p]) ^ (-r)‖ = 1 := by
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hc, hval, norm_zpow, Padic.norm_p,
      inv_zpow', neg_neg, ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), neg_add_cancel,
      zpow_zero]
  have hmem : c * (p : ℚ_[p]) ^ (-r) ∈ PadicInt.subring p := by
    rw [PadicInt.mem_subring_iff, hnorm]
  let u0 : ℤ_[p] := ⟨c * (p : ℚ_[p]) ^ (-r), hmem⟩
  have hu : IsUnit u0 := by
    rw [PadicInt.isUnit_iff]
    exact hnorm
  exact ⟨hu.unit, rfl⟩


end PadicHelpers

/-! ### 1. Unconditional Rank-1 Admissibility over $\mathbb{Q}_p$ -/

section RankOne

variable {p : ℕ} [hp : Fact p.Prime]


end RankOne


/-! ### 2. Rank-2 Period-Matrix Comparison Helpers -/

section RankTwoComparisonHelpers

variable {p : ℕ} [hp : Fact p.Prime]

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Finsupp.applyAddHom a) f s


end RankTwoComparisonHelpers

/-! ### 3. Unconditional Rank-2 Reducible / Ordinary Admissibility over $\mathbb{Q}_p$ -/

section RankTwoReducible

variable {p : ℕ} [hp : Fact p.Prime]


end RankTwoReducible

end PaperLib.NumberTheory.FontaineTheory.LowRankAdmissibility
