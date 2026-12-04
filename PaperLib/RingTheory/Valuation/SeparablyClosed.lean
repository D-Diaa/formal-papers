/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Valuation.MinimalPairResidue
public import Mathlib.FieldTheory.Finite.Basic

import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.LocalRing.Etale
import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# Valuations on Separably Closed Fields

This module establishes the fundamental valuation-theoretic properties of separably closed fields,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Separable closure of the residue field**: every valuation subring of a separably closed field
   has a separably closed residue field, and hence so does every additive valuation on a separably
   closed field.
2. **Divisibility of the value group**: the value group of any additive valuation on a separably
   closed field into a linearly ordered abelian group is divisible.
3. **Rationality of minimal-pair centers**: for a residue-transcendental valuation on a simple
   transcendental extension `k(X) / k` whose base field `k` is separably closed, any minimal pair
   of definition `(α, γ)` has its center `α` in `k`.
4. **Characteristic-`2` non-algebraically-closed example**: an explicit non-trivial additive
   valuation on `SeparableClosure (RatFunc (ZMod 2))` demonstrating that these theorems apply to a
   genuinely separably closed, non-algebraically-closed valued field with non-trivial divisible
   value group.

## Main results

* `ValuationSubring.isSepClosed_residueField`: the residue field of any valuation subring of a
  separably closed field is separably closed.
* `AddValuation.isSepClosed_residueField`: the residue field of any additive valuation on a
  separably closed field is separably closed.
* `AddValuation.forall_exists_nsmul_eq_of_isSepClosed`: the value group of any additive valuation
  on a separably closed field is divisible by every positive natural number.
* `AddValuation.divisibleBy_valueGroup_of_isSepClosed`: `Nonempty (DivisibleBy v.valueGroup ℕ)`
  for any additive valuation `v` on a separably closed field.
* `AddValuation.IsMinimalPair.mem_bot_of_isSepClosed`: for a residue-transcendental valuation on
  `k(X) / k` with `k` separably closed and `Ω` algebraically closed, every minimal-pair center
  lies in `(⊥ : IntermediateField k Ω)`.
* `AddValuation.isSepClosed_ratFunc_witness`: a non-trivial additive valuation on the imperfect
  separably closed field `SeparableClosure (RatFunc (ZMod 2))` instantiating residue-field
  separable closure and value-group divisibility while `¬ IsAlgClosed`.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer-Verlag, Berlin, 2005,
  doi:10.1007/3-540-30035-x.
* O. Endler, *Valuation Theory*, Springer-Verlag, Berlin, 1972,
  doi:10.1007/978-3-642-65505-0.
* P. Ribenboim, *The Theory of Classical Valuations*, Springer-Verlag, New York, 1999,
  doi:10.1007/978-1-4612-0551-7.
* V. Alexandru, N. Popescu, and A. Zaharescu, *A theorem of characterization of residual
  transcendental extensions of a valuation*, J. Math. Kyoto Univ., 1988,
  doi:10.1215/kjm/1250520346.
-/

public section

open Polynomial
open scoped IntermediateField

/-! ### 1. Residue Fields of Separably Closed Fields -/

namespace ValuationSubring

/-- The residue field of any valuation subring of a separably closed field is separably closed. -/
theorem isSepClosed_residueField {K : Type*} [Field K] [IsSepClosed K]
    (A : ValuationSubring K) : IsSepClosed (IsLocalRing.ResidueField A) := by
  refine IsSepClosed.of_exists_root (IsLocalRing.ResidueField A) fun p hp_mon hp_irr hp_sep ↦ ?_
  -- Step 1: Lift `p` along `A ↠ κ(A)` to a monic separable `P ∈ A[X]` of the same degree.
  obtain ⟨P, hP_map, hP_deg, hP_mon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts p).mpr fun n ↦ IsLocalRing.residue_surjective (p.coeff n))
    hp_mon
  have hP_sep : P.Separable :=
    hP_mon.separable_of_separable_map_residue (hP_map.symm ▸ hp_sep)
  -- Step 2: Find a root `x ∈ K` of `P` using separable closure of `K`.
  have hPK_deg : (P.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective A.subtype_injective, hP_deg]
    exact hp_irr.degree_pos.ne'
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (P.map A.subtype) hPK_deg hP_sep.map
  -- Step 3: Since `A` is integrally closed in `K`, the integral root `x` lies in `A`.
  have hx_int : IsIntegral A x := ⟨P, hP_mon, by rwa [Polynomial.eval₂_eq_eval_map]⟩
  have hInt : A.valuation.Integers A :=
    { hom_inj := A.subtype_injective
      map_le_one := fun a ↦ (A.valuation_le_one_iff a.1).mpr a.2
      exists_of_le_one := fun {y} hy ↦ ⟨⟨y, (A.valuation_le_one_iff y).mp hy⟩, rfl⟩ }
  have hIC : IsIntegrallyClosedIn A K := Valuation.Integers.isIntegrallyClosedIn hInt
  obtain ⟨a, ha⟩ := hIC.isIntegral_iff.mp hx_int
  -- Step 4: Project `a ∈ A` to a root of `p` in `κ(A)`.
  refine ⟨IsLocalRing.residue A a, ?_⟩
  have hPa : P.eval a = 0 := by
    apply A.subtype_injective
    rw [map_zero, ← Polynomial.eval_map_apply]
    change Polynomial.eval (algebraMap A K a) (P.map A.subtype) = 0
    rw [ha]
    exact hx
  rw [← hP_map, Polynomial.eval_map_apply, hPa, map_zero]

end ValuationSubring

/-! ### 2. Residue Fields and Value-Group Divisibility for Additive Valuations -/

namespace AddValuation

/-- The residue field of any additive valuation on a separably closed field is separably closed. -/
theorem isSepClosed_residueField {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] [IsSepClosed K] (v : AddValuation K (WithTop Γ)) :
    IsSepClosed v.ResidueField :=
  ValuationSubring.isSepClosed_residueField v.valuationSubring

section ValueGroupDivisibility

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [IsSepClosed K]

private lemma nsmul_eq_iff_of_pos {n : ℕ} (hn : 0 < n) {a b : Γ} :
    n • a = n • b ↔ a = b :=
  (StrictMono.injective fun _ _ h ↦ nsmul_lt_nsmul_right hn.ne' h).eq_iff

private lemma exists_unit_prime_nsmul_eq_of_pos (v : AddValuation K (WithTop Γ)) {p : ℕ}
    (hp : p.Prime) (hpK : (p : K) = 0) {x : K} (hx0 : x ≠ 0) {γx : Γ}
    (hvx : v x = (γx : WithTop Γ)) (hγx : 0 < γx) :
    ∃ y : K, y ≠ 0 ∧ p • v y = v x := by
  have hxp_ne : x ^ (p - 1) ≠ 0 := pow_ne_zero _ hx0
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (1 : K) (x ^ (p - 1)) (-x) hpK hp.two_le hxp_ne
  have hy_eq : y ^ p + x ^ (p - 1) * y = x := by
    rwa [one_mul, add_neg_eq_zero] at hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero, mul_zero, add_zero] at hy_eq
    exact hx0 hy_eq.symm
  obtain ⟨γy, hvy⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hy0)
  have hvy_eq : v y = (γy : WithTop Γ) := hvy.symm
  have hterm1 : v (y ^ p) = ((p • γy : Γ) : WithTop Γ) := by
    rw [v.map_pow, hvy_eq, ← WithTop.coe_nsmul]
  have hterm2 : v (x ^ (p - 1) * y) = (((p - 1) • γx + γy : Γ) : WithTop Γ) := by
    rw [v.map_mul, v.map_pow, hvx, hvy_eq, ← WithTop.coe_nsmul, ← WithTop.coe_add]
  have hlt : p • γy < (p - 1) • γx + γy := by
    rcases lt_trichotomy (p • γy) ((p - 1) • γx + γy) with h | heq | hgt
    · exact h
    · have hsub : (p - 1) • γy = (p - 1) • γx := by
        have h1 : p • γy = (p - 1) • γy + γy := by
          rw [← succ_nsmul, Nat.sub_add_cancel hp.one_le]
        rw [h1] at heq
        exact add_right_cancel heq
      have hγ_eq : γy = γx :=
        (nsmul_eq_iff_of_pos (Nat.sub_pos_of_lt hp.one_lt)).mp hsub
      have hmin : ((p • γx : Γ) : WithTop Γ) ≤ (γx : WithTop Γ) := by
        rw [← hvx, ← hy_eq]
        have hle := v.map_add (y ^ p) (x ^ (p - 1) * y)
        rw [hterm1, hterm2, hγ_eq] at hle
        have hsum : (p - 1) • γx + γx = p • γx := by
          rw [← succ_nsmul, Nat.sub_add_cancel hp.one_le]
        rwa [hsum, min_self] at hle
      have hle_γ : p • γx ≤ γx := WithTop.coe_le_coe.mp hmin
      have hlt_γ : γx < p • γx := by
        calc γx = 1 • γx := (one_nsmul γx).symm
          _ < p • γx := nsmul_lt_nsmul_left hγx hp.one_lt
      exact absurd hle_γ (not_le.mpr hlt_γ)
    · have hne : v (y ^ p) ≠ v (x ^ (p - 1) * y) := by
        rw [hterm1, hterm2]
        exact (WithTop.coe_lt_coe.mpr hgt).ne'
      have hval_x : v x = (((p - 1) • γx + γy : Γ) : WithTop Γ) := by
        rw [← hy_eq, v.map_add_of_distinct_val hne, hterm1, hterm2,
          min_eq_right (WithTop.coe_le_coe.mpr hgt.le)]
      have hγx_eq : γx = (p - 1) • γx + γy := WithTop.coe_injective (hvx.symm.trans hval_x)
      have hγy_le : γy ≤ 0 := by
        have h1 : γx + (p - 2) • γx = (p - 1) • γx := by
          rw [add_comm, ← succ_nsmul, show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
        have h2 : (p - 2) • γx + γy = 0 := by
          have : γx + ((p - 2) • γx + γy) = γx + 0 := by
            rw [← add_assoc, h1, ← hγx_eq, add_zero]
          exact add_left_cancel this
        rw [eq_neg_of_add_eq_zero_right h2]
        exact neg_nonpos.mpr (nsmul_nonneg hγx.le (p - 2))
      have hγy_pos : 0 < γy := by
        have hlt2 : 0 < p • γy := lt_trans hγx (hγx_eq.symm ▸ hgt)
        by_contra hle0
        exact not_lt.mpr (nsmul_nonpos (not_lt.mp hle0) p) hlt2
      exact absurd hγy_pos (not_lt.mpr hγy_le)
  have hne : v (y ^ p) ≠ v (x ^ (p - 1) * y) := by
    rw [hterm1, hterm2]
    exact (WithTop.coe_lt_coe.mpr hlt).ne
  have hval_x : v x = ((p • γy : Γ) : WithTop Γ) := by
    rw [← hy_eq, v.map_add_of_distinct_val hne, hterm1, hterm2,
      min_eq_left (WithTop.coe_le_coe.mpr hlt.le)]
  exact ⟨y, hy0, by rw [hvy_eq, ← WithTop.coe_nsmul, hval_x]⟩

private lemma exists_prime_nsmul_eq_of_isSepClosed (v : AddValuation K (WithTop Γ)) {p : ℕ}
    (hp : p.Prime) {γ : Γ} (hγ : γ ∈ v.valueGroup) :
    ∃ δ ∈ v.valueGroup, p • δ = γ := by
  obtain ⟨x, hx0, hvx⟩ := (v.mem_valueGroup_field_iff γ).mp hγ
  have hmain : ∃ y : K, y ≠ 0 ∧ p • v y = v x := by
    by_cases hpK : (p : K) = 0
    · rcases lt_trichotomy (0 : Γ) γ with hpos | rfl | hneg
      · exact exists_unit_prime_nsmul_eq_of_pos v hp hpK hx0 hvx hpos
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [v.map_one, nsmul_zero, hvx, WithTop.coe_zero]
      · have hv_inv : v x⁻¹ = ((-γ : Γ) : WithTop Γ) := by
          rw [v.map_inv, hvx]; rfl
        obtain ⟨y₀, hy₀, hpy₀⟩ := exists_unit_prime_nsmul_eq_of_pos v hp hpK (inv_ne_zero hx0)
          hv_inv (neg_pos.mpr hneg)
        obtain ⟨δ₀, hδ₀⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hy₀)
        have hpy₀_eq : p • δ₀ = -γ := by
          rw [← hδ₀, ← WithTop.coe_nsmul, hv_inv] at hpy₀
          exact WithTop.coe_injective hpy₀
        refine ⟨y₀⁻¹, inv_ne_zero hy₀, ?_⟩
        have hv_yinv : v y₀⁻¹ = ((-δ₀ : Γ) : WithTop Γ) := by
          rw [v.map_inv, ← hδ₀]; rfl
        rw [hv_yinv, ← WithTop.coe_nsmul, smul_neg, hpy₀_eq, neg_neg, hvx]
    · have : NeZero (p : K) := ⟨hpK⟩
      obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq x p
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at hy
        exact hx0 hy.symm
      exact ⟨y, hy0, by rw [← v.map_pow, hy]⟩
  obtain ⟨y, hy0, hpy⟩ := hmain
  obtain ⟨δ, hδ⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr hy0)
  refine ⟨δ, (v.mem_valueGroup_field_iff δ).mpr ⟨y, hy0, hδ.symm⟩, ?_⟩
  rw [← hδ, ← WithTop.coe_nsmul, hvx] at hpy
  exact WithTop.coe_injective hpy

/-- The value group of any additive valuation on a separably closed field is divisible by every
positive natural number. -/
theorem forall_exists_nsmul_eq_of_isSepClosed (v : AddValuation K (WithTop Γ)) :
    ∀ n : ℕ, 0 < n → ∀ γ ∈ v.valueGroup, ∃ δ ∈ v.valueGroup, n • δ = γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn γ hγ
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨γ, hγ, one_nsmul γ⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn)
      have hm_lt : m < n := hm ▸ lt_mul_of_one_lt_left hm_pos hp.one_lt
      obtain ⟨δ₁, hδ₁_mem, hδ₁⟩ := exists_prime_nsmul_eq_of_isSepClosed v hp hγ
      obtain ⟨δ, hδ_mem, hδ⟩ := ih m hm_lt hm_pos δ₁ hδ₁_mem
      refine ⟨δ, hδ_mem, ?_⟩
      rw [hm, mul_comm, mul_nsmul, hδ, hδ₁]

/-- The value group of any additive valuation on a separably closed field admits a `DivisibleBy`
structure over `ℕ`. -/
theorem divisibleBy_valueGroup_of_isSepClosed (v : AddValuation K (WithTop Γ)) :
    Nonempty (DivisibleBy v.valueGroup ℕ) := by
  classical
  have hdiv := forall_exists_nsmul_eq_of_isSepClosed v
  refine ⟨{
    div := fun g n ↦
      if hn : 0 < n then
        ⟨Classical.choose (hdiv n hn g.1 g.2), (Classical.choose_spec (hdiv n hn g.1 g.2)).1⟩
      else 0
    div_zero := fun g ↦ by simp
    div_cancel := fun {n} g hn ↦ by
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul]
      split_ifs
      exact (Classical.choose_spec (hdiv n hpos g.1 g.2)).2
  }⟩

end ValueGroupDivisibility

/-! ### 3. Rationality of Minimal-Pair Centers over Separably Closed Base Fields -/

namespace IsMinimalPair

section SeparablyClosedBase

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [IsSepClosed k] [IsAlgClosed Ω]

private lemma mem_valueGroup_of_pos_nsmul_mem {v : AddValuation k (WithTop Γ)} {n : ℕ}
    (hn : 0 < n) {γ : Γ} (hγ : n • γ ∈ v.valueGroup) : γ ∈ v.valueGroup := by
  obtain ⟨δ, hδ_mem, hδ⟩ := forall_exists_nsmul_eq_of_isSepClosed v n hn (n • γ) hγ
  rwa [(nsmul_eq_iff_of_pos hn).mp hδ] at hδ_mem

omit [IsSepClosed k] [IsAlgClosed Ω] in
private lemma mem_bot_of_exists_bot_sub_le {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hmin : w.IsMinimalPair k X α γ)
    {β : _root_.algebraicClosure k Ω} (hβ : (β : Ω) ∈ (⊥ : IntermediateField k Ω))
    (hsub : (γ : WithTop Γ) ≤ w ((β : Ω) - (α : Ω))) :
    (α : Ω) ∈ (⊥ : IntermediateField k Ω) := by
  have hminβ := hmin.of_sub_le_of_mem_bot β hsub hβ
  have hdeg : Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
      Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω) :=
    hmin.finrank_le hminβ.val_sub_eq
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hβ, IntermediateField.finrank_bot] at hdeg
  have hfin : FiniteDimensional k (k⟮(α : Ω)⟯ : IntermediateField k Ω) :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp α.2)
  have h1 : Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) = 1 :=
    le_antisymm hdeg Module.finrank_pos
  have hbot : (k⟮(α : Ω)⟯ : IntermediateField k Ω) = ⊥ :=
    IntermediateField.finrank_eq_one_iff.mp h1
  exact IntermediateField.adjoin_simple_eq_bot_iff.mp hbot

omit [IsAlgClosed Ω] in
private lemma mem_valueGroup_radius_of_isSepClosed {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) {p : ℕ} (hprime : p.Prime) [ExpChar k p]
    (hPI : IsPurelyInseparable k (_root_.algebraicClosure k Ω)) :
    γ ∈ (w.comap (algebraMap k Ω)).valueGroup := by
  let vk := w.comap (algebraMap k Ω)
  have _ : Algebra.IsAlgebraic k (k⟮(α : Ω)⟯ : IntermediateField k Ω) :=
    IntermediateField.isAlgebraic_adjoin_simple (mem_algebraicClosure_iff'.mp α.2)
  obtain ⟨e, he_pos, heγ⟩ := hmin.exists_pos_nsmul_mem_valueGroup hX hres
    (k⟮(α : Ω)⟯ : IntermediateField k Ω) (IntermediateField.mem_adjoin_simple_self k (α : Ω))
  let wF := w.comap (k⟮(α : Ω)⟯ : IntermediateField k Ω).val.toRingHom
  obtain ⟨y, hy0, hwy⟩ := (wF.mem_valueGroup_field_iff (e • γ)).mp heγ
  have hy_ac : (y : Ω) ∈ _root_.algebraicClosure k Ω :=
    le_algebraicClosure k Ω (k⟮(α : Ω)⟯ : IntermediateField k Ω) y.2
  obtain ⟨m, b, hb⟩ :=
    IsPurelyInseparable.pow_mem k p (⟨(y : Ω), hy_ac⟩ : _root_.algebraicClosure k Ω)
  have hy_pow : (y : Ω) ^ (p ^ m) = algebraMap k Ω b := by
    have := congrArg (algebraMap (_root_.algebraicClosure k Ω) Ω) hb
    simpa [_root_.map_pow] using this.symm
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, _root_.map_zero] at hy_pow
    exact hy0 (Subtype.ext (eq_zero_of_pow_eq_zero hy_pow))
  have hval_b : vk b = (((p ^ m * e) • γ : Γ) : WithTop Γ) := by
    change w (algebraMap k Ω b) = _
    rw [← hy_pow, w.map_pow]
    have hwy' : w (y : Ω) = ((e • γ : Γ) : WithTop Γ) := hwy
    rw [hwy', ← WithTop.coe_nsmul, ← mul_nsmul, mul_comm]
  exact mem_valueGroup_of_pos_nsmul_mem (mul_pos (pow_pos hprime.pos m) he_pos)
    ((vk.mem_valueGroup_field_iff _).mpr ⟨b, hb0, hval_b⟩)

private lemma exists_pos_mem_of_ne_bot {H : AddSubgroup Γ} (hH : H ≠ ⊥) :
    ∃ δ₀ ∈ H, 0 < δ₀ := by
  have hne : ∃ x ∈ H, x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hH
    ext x
    exact ⟨fun hx ↦ AddSubgroup.mem_bot.mpr (hall x hx),
      fun hx ↦ (AddSubgroup.mem_bot.mp hx) ▸ H.zero_mem⟩
  obtain ⟨x, hx_mem, hx0⟩ := hne
  rcases lt_or_gt_of_ne hx0 with hlt | hgt
  · exact ⟨-x, H.neg_mem hx_mem, neg_pos.mpr hlt⟩
  · exact ⟨x, hx_mem, hgt⟩

omit [IsSepClosed k] [IsAlgClosed Ω] in
private lemma val_root_eq_of_pow_add_mul_eq {w : AddValuation Ω (WithTop Γ)} {q : ℕ}
    (hq_ge2 : 2 ≤ q) {a π β : k} (hβ_sum : β ^ q + π * β = a) {vα vβ u : Γ}
    (hwa : w (algebraMap k Ω a) = ((q • vα : Γ) : WithTop Γ))
    (hvβ : w (algebraMap k Ω β) = (vβ : WithTop Γ))
    (hwπ : w (algebraMap k Ω π) = (u : WithTop Γ))
    (hlt_u : (q - 1) • vα < u) : vβ = vα := by
  have hq_pos : 0 < q := by omega
  have hq1_pos : 0 < q - 1 := by omega
  have hterm1 : w (algebraMap k Ω (β ^ q)) = ((q • vβ : Γ) : WithTop Γ) := by
    rw [_root_.map_pow, w.map_pow, hvβ, ← WithTop.coe_nsmul]
  have hterm2 : w (algebraMap k Ω (π * β)) = ((u + vβ : Γ) : WithTop Γ) := by
    rw [_root_.map_mul, w.map_mul, hwπ, hvβ, ← WithTop.coe_add]
  rcases lt_trichotomy vβ vα with hlt | heq | hgt
  · have hstep : q • vβ < u + vβ := by
      have hlt3 : (q - 1) • vβ < u :=
        lt_trans (nsmul_lt_nsmul_right hq1_pos.ne' hlt) hlt_u
      have hq_split : q • vβ = (q - 1) • vβ + vβ := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [hq_split]
      gcongr
    have hne : w (algebraMap k Ω (β ^ q)) ≠ w (algebraMap k Ω (π * β)) := by
      rw [hterm1, hterm2]
      exact (WithTop.coe_lt_coe.mpr hstep).ne
    have hwa_eq : w (algebraMap k Ω a) = ((q • vβ : Γ) : WithTop Γ) := by
      rw [← hβ_sum, _root_.map_add, w.map_add_of_distinct_val hne, hterm1, hterm2,
        min_eq_left (WithTop.coe_le_coe.mpr hstep.le)]
    exact ((nsmul_eq_iff_of_pos hq_pos).mp (WithTop.coe_injective (hwa.symm.trans hwa_eq))).symm
  · exact heq
  · have hlt1 : q • vα < q • vβ := nsmul_lt_nsmul_right hq_pos.ne' hgt
    have hlt2 : q • vα < u + vβ := by
      have hq_split : q • vα = (q - 1) • vα + vα := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
      rw [hq_split]
      exact add_lt_add hlt_u hgt
    have hmin_lt : ((q • vα : Γ) : WithTop Γ) <
        min (w (algebraMap k Ω (β ^ q))) (w (algebraMap k Ω (π * β))) := by
      rw [hterm1, hterm2]
      exact lt_min (WithTop.coe_lt_coe.mpr hlt1) (WithTop.coe_lt_coe.mpr hlt2)
    have hle_sum : min (w (algebraMap k Ω (β ^ q))) (w (algebraMap k Ω (π * β))) ≤
        ((q • vα : Γ) : WithTop Γ) := by
      rw [← hwa, ← hβ_sum, _root_.map_add]
      exact w.map_add _ _
    exact absurd (lt_of_lt_of_le hmin_lt hle_sum) (lt_irrefl _)

/-- If `k` is separably closed and `Ω` is algebraically closed, then for any residue-transcendental
valuation `w` on `k(X) / k` and any minimal pair of definition `(α, γ)` for `(w, X)` over `k`,
the center `α` lies in `k` (i.e. `(α : Ω) ∈ (⊥ : IntermediateField k Ω)`). -/
theorem mem_bot_of_isSepClosed {w : AddValuation Ω (WithTop Γ)} {X : Ω}
    {α : _root_.algebraicClosure k Ω} {γ : Γ} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k)
    (hmin : w.IsMinimalPair k X α γ) :
    (α : Ω) ∈ (⊥ : IntermediateField k Ω) := by
  -- Step 1: If `α` is separable over `k`, separable closure of `k` gives `α ∈ k` immediately.
  by_cases hsep : IsSeparable k (α : Ω)
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (IsSeparable.mem_bot_of_isSepClosed hsep)
    exact IntermediateField.mem_bot.mpr ⟨c, hc⟩
  -- Step 2: Otherwise `char k = p > 0` and `α ^ (p ^ n) = a ∈ k` for some `n ≥ 1`, `a ≠ 0`.
  have hnot_charZero : ¬ CharZero k := by
    intro hcz
    have _ : PerfectField k := PerfectField.ofCharZero
    exact hsep (PerfectField.separable_of_irreducible
      (minpoly.irreducible (mem_algebraicClosure_iff'.mp α.2)))
  obtain ⟨p, hp, hchar_k⟩ := (CharP.exists' k).resolve_left hnot_charZero
  have hprime : p.Prime := hp.out
  have hchar_Ω : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hExp_k : ExpChar k p := ExpChar.prime hprime
  have hPI : IsPurelyInseparable k (_root_.algebraicClosure k Ω) :=
    (isSepClosed_iff_isPurelyInseparable_algebraicClosure (F := k)
      (E := _root_.algebraicClosure k Ω)).mp inferInstance
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem k p α
  have hα_pow : (α : Ω) ^ (p ^ n) = algebraMap k Ω a := by
    have := congrArg (algebraMap (_root_.algebraicClosure k Ω) Ω) ha
    simpa [_root_.map_pow] using this.symm
  by_cases hn0 : n = 0
  · subst hn0
    rw [pow_zero, pow_one] at hα_pow
    exact IntermediateField.mem_bot.mpr ⟨a, hα_pow.symm⟩
  by_cases ha0 : a = 0
  · rw [ha0, _root_.map_zero] at hα_pow
    rw [eq_zero_of_pow_eq_zero hα_pow]
    exact IntermediateField.zero_mem _
  let q := p ^ n
  have hq_pos : 0 < q := pow_pos hprime.pos n
  have hq_ge2 : 2 ≤ q := le_trans hprime.two_le (Nat.le_self_pow hn0 p)
  have hq_zero_k : (q : k) = 0 := by
    rw [CharP.cast_eq_zero_iff k p q]
    exact dvd_pow_self p hn0
  -- Step 3: Both `γ` and `vα := w α` lie in the divisible base value group `vk.valueGroup`.
  let vk := w.comap (algebraMap k Ω)
  have hγ_mem : γ ∈ vk.valueGroup :=
    mem_valueGroup_radius_of_isSepClosed hX hres hmin hprime hPI
  have hα0 : (α : Ω) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hq_pos.ne'] at hα_pow
    exact ha0 ((algebraMap k Ω).injective (by rw [← hα_pow, _root_.map_zero]))
  obtain ⟨vα, hvα_eq⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff w).mpr hα0)
  have hvα : w (α : Ω) = (vα : WithTop Γ) := hvα_eq.symm
  have hwa : w (algebraMap k Ω a) = ((q • vα : Γ) : WithTop Γ) := by
    rw [← hα_pow, w.map_pow, hvα, ← WithTop.coe_nsmul]
  have hvα_mem : vα ∈ vk.valueGroup :=
    mem_valueGroup_of_pos_nsmul_mem hq_pos ((vk.mem_valueGroup_field_iff _).mpr ⟨a, ha0, hwa⟩)
  -- Step 4: If `vk` is trivial, `(0, γ)` lies in the radius ball around `α`, so `α ∈ k`.
  by_cases htriv : vk.valueGroup = ⊥
  · have hγ0 : γ = 0 := AddSubgroup.mem_bot.mp (htriv ▸ hγ_mem)
    have hvα0 : vα = 0 := AddSubgroup.mem_bot.mp (htriv ▸ hvα_mem)
    refine mem_bot_of_exists_bot_sub_le hmin (β := 0) (IntermediateField.zero_mem _) ?_
    rw [ZeroMemClass.coe_zero, zero_sub, w.map_neg, hvα, hvα0, hγ0]
  -- Step 5: For non-trivial `vk`, perturb `T^q - a` by a high-valuation linear term `π T` to get
  -- a separable root `β ∈ k` with `w (β - α) ≥ γ`, forcing `[k(α) : k] = 1`.
  obtain ⟨δ₀, hδ₀_mem, hδ₀_pos⟩ := exists_pos_mem_of_ne_bot htriv
  let u : Γ := max ((q - 1) • vα + δ₀) (q • γ - vα)
  have hu_mem : u ∈ vk.valueGroup := by
    dsimp only [u]
    rcases le_total ((q - 1) • vα + δ₀) (q • γ - vα) with hle | hle
    · rw [max_eq_right hle]
      exact vk.valueGroup.sub_mem (vk.valueGroup.nsmul_mem hγ_mem q) hvα_mem
    · rw [max_eq_left hle]
      exact vk.valueGroup.add_mem (vk.valueGroup.nsmul_mem hvα_mem (q - 1)) hδ₀_mem
  obtain ⟨π, hπ0, hwπ⟩ := (vk.mem_valueGroup_field_iff u).mp hu_mem
  obtain ⟨β, hβ_eq⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
    (1 : k) π (-a) hq_zero_k hq_ge2 hπ0
  have hβ_sum : β ^ q + π * β = a := by
    rwa [one_mul, add_neg_eq_zero] at hβ_eq
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq_pos.ne', mul_zero, add_zero] at hβ_sum
    exact ha0 hβ_sum.symm
  have hwβ_ne_top : w (algebraMap k Ω β) ≠ ⊤ :=
    (AddValuation.ne_top_iff w).mpr (map_ne_zero_of_mem_nonZeroDivisors _
      (algebraMap k Ω).injective (mem_nonZeroDivisors_of_ne_zero hβ0))
  obtain ⟨vβ, hvβ_eq⟩ := WithTop.ne_top_iff_exists.mp hwβ_ne_top
  have hvβ : w (algebraMap k Ω β) = (vβ : WithTop Γ) := hvβ_eq.symm
  have hlt_u : (q - 1) • vα < u :=
    lt_of_lt_of_le (lt_add_of_pos_right _ hδ₀_pos) (le_max_left _ _)
  have hvβ_eq_vα : vβ = vα :=
    val_root_eq_of_pow_add_mul_eq hq_ge2 hβ_sum hwa hvβ hwπ hlt_u
  have hpow_diff : (algebraMap k Ω β - (α : Ω)) ^ q = algebraMap k Ω (-(π * β)) := by
    rw [sub_pow_char_pow, ← _root_.map_pow, hα_pow, ← _root_.map_sub]
    congr 1
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, hβ_sum, sub_self])
  have hval_diff_pow : q • w (algebraMap k Ω β - (α : Ω)) = ((u + vα : Γ) : WithTop Γ) := by
    have hwπ' : w (algebraMap k Ω π) = (u : WithTop Γ) := hwπ
    rw [← w.map_pow, hpow_diff, _root_.map_neg, w.map_neg, _root_.map_mul, w.map_mul,
      hwπ', hvβ, ← WithTop.coe_add, hvβ_eq_vα]
  have hqγ_le : ((q • γ : Γ) : WithTop Γ) ≤ q • w (algebraMap k Ω β - (α : Ω)) := by
    rw [hval_diff_pow, WithTop.coe_le_coe]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  have hsub : (γ : WithTop Γ) ≤ w (algebraMap k Ω β - (α : Ω)) := by
    cases hval : w (algebraMap k Ω β - (α : Ω)) with
    | top => exact le_top
    | coe δ =>
      rw [hval, ← WithTop.coe_nsmul, WithTop.coe_le_coe] at hqγ_le
      rw [WithTop.coe_le_coe]
      by_contra hlt
      exact not_lt.mpr hqγ_le (nsmul_lt_nsmul_right hq_pos.ne' (not_le.mp hlt))
  let β' : _root_.algebraicClosure k Ω := algebraMap k (_root_.algebraicClosure k Ω) β
  have hβ'_coe : (β' : Ω) = algebraMap k Ω β := rfl
  refine mem_bot_of_exists_bot_sub_le hmin (β := β')
    (IntermediateField.mem_bot.mpr ⟨β, hβ'_coe.symm⟩) ?_
  rwa [hβ'_coe]

end SeparablyClosedBase

end IsMinimalPair

/-! ### 4. Concrete Characteristic-2 Separably Closed Valued-Field Example -/

section Witness

private lemma not_isAlgClosed_separableClosure_ratFunc_zmod2 :
    ¬ IsAlgClosed (SeparableClosure (RatFunc (ZMod 2))) := by
  classical
  intro halgClosed
  let F := RatFunc (ZMod 2)
  let K := SeparableClosure F
  have hcharF : CharP F 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F K RatFunc.X) two_pos
  have hsep_y : IsSeparable F y := Algebra.IsSeparable.isSeparable F y
  have hmem : y ∈ (⊥ : IntermediateField F K) := by
    have hmin_dvd : minpoly F y ∣ X ^ 2 - C (RatFunc.X : F) := by
      refine minpoly.dvd F y ?_
      simp [hy]
    have hmin_split : ((X ^ 2 - C (RatFunc.X : F)).map (algebraMap F K)) = (X - C y) ^ 2 := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hy]
      have hsub : (X - C y) ^ 2 = X ^ 2 - C y ^ 2 := by
        simpa using (sub_pow_char_pow (R := K[X]) (p := 2) (n := 1) X (C y))
      rw [hsub, ← _root_.map_pow]
    have hdvd_K : (minpoly F y).map (algebraMap F K) ∣ (X - C y) ^ 2 := by
      rw [← hmin_split]
      exact Polynomial.map_dvd (algebraMap F K) hmin_dvd
    have hdeg_le : (minpoly F y).natDegree ≤ 1 := by
      have hnodup : ((minpoly F y).map (algebraMap F K)).roots.Nodup :=
        Polynomial.nodup_roots (Polynomial.Separable.map hsep_y)
      have hle_roots : ((minpoly F y).map (algebraMap F K)).roots ≤ ((X - C y) ^ 2).roots :=
        Polynomial.roots.le_of_dvd (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero y)) hdvd_K
      have hsub_roots : ((minpoly F y).map (algebraMap F K)).roots ≤ {y} := by
        rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C] at hle_roots
        exact Multiset.le_iff_count.mpr fun a ↦ by
          by_cases ha : a = y
          · subst ha
            exact (Multiset.nodup_iff_count_le_one.mp hnodup a).trans (by simp)
          · have h0 : Multiset.count a (2 • ({y} : Multiset K)) = 0 := by simp [ha]
            have hle := Multiset.le_iff_count.mp hle_roots a
            omega
      have hcard_le : ((minpoly F y).map (algebraMap F K)).roots.card ≤ 1 :=
        (Multiset.card_le_card hsub_roots).trans (by simp)
      have hcard_eq : ((minpoly F y).map (algebraMap F K)).roots.card =
          ((minpoly F y).map (algebraMap F K)).natDegree :=
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
      rwa [hcard_eq,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective] at hcard_le
    have hdeg_eq : (minpoly F y).natDegree = 1 :=
      le_antisymm hdeg_le (minpoly.natDegree_pos hsep_y.isIntegral)
    have hfin : Module.finrank F (F⟮y⟯ : IntermediateField F K) = 1 := by
      rw [IntermediateField.adjoin.finrank hsep_y.isIntegral, hdeg_eq]
    have hbot : (F⟮y⟯ : IntermediateField F K) = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp hfin
    exact hbot ▸ IntermediateField.mem_adjoin_simple_self F y
  obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hmem
  have hsq : f ^ 2 = RatFunc.X := by
    apply (algebraMap F K).injective
    rw [_root_.map_pow, hf, hy]
  have hq0 : f.denom ≠ 0 := f.denom_ne_zero
  have hq0F : algebraMap (ZMod 2)[X] F f.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (ZMod 2)[X] F)).mpr hq0
  have hf_eq : algebraMap (ZMod 2)[X] F f.num = f * algebraMap (ZMod 2)[X] F f.denom := by
    calc algebraMap (ZMod 2)[X] F f.num
        = (algebraMap (ZMod 2)[X] F f.num / algebraMap (ZMod 2)[X] F f.denom) *
            algebraMap (ZMod 2)[X] F f.denom := (div_mul_cancel₀ _ hq0F).symm
      _ = f * algebraMap (ZMod 2)[X] F f.denom := by rw [f.num_div_denom]
  have hpoly : f.num ^ 2 = Polynomial.X * f.denom ^ 2 := by
    apply IsFractionRing.injective (ZMod 2)[X] F
    rw [_root_.map_pow, _root_.map_mul, _root_.map_pow, hf_eq, mul_pow, hsq]
    change RatFunc.X * algebraMap (ZMod 2)[X] F f.denom ^ 2 =
      algebraMap (ZMod 2)[X] F Polynomial.X * algebraMap (ZMod 2)[X] F f.denom ^ 2
    rw [RatFunc.algebraMap_X]
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

/-- Concrete non-degenerate example in characteristic `2`: the field
`K := SeparableClosure (RatFunc (ZMod 2))` is separably closed and **not** algebraically closed,
and admits a non-trivial additive valuation `w : AddValuation K (WithTop ℚ)` extending the
shifted Gauß valuation at `(0, 1)` on `RatFunc (ZMod 2)` such that `w.ResidueField` is separably
closed, `w.valueGroup` is divisible, and `w (algebraMap (RatFunc (ZMod 2)) K RatFunc.X) = 1`. -/
theorem isSepClosed_ratFunc_witness :
    let K := SeparableClosure (RatFunc (ZMod 2))
    IsSepClosed K ∧ ¬ IsAlgClosed K ∧
      ∃ w : AddValuation K (WithTop ℚ),
        IsSepClosed w.ResidueField ∧
        Nonempty (DivisibleBy w.valueGroup ℕ) ∧
        w (algebraMap (RatFunc (ZMod 2)) K RatFunc.X) = (1 : WithTop ℚ) := by
  intro K
  have hsep : IsSepClosed K := inferInstance
  have hnot_alg : ¬ IsAlgClosed K := not_isAlgClosed_separableClosure_ratFunc_zmod2
  let vZ : AddValuation (ZMod 2) (WithTop ℚ) :=
    AddValuation.ofValuation (1 : Valuation (ZMod 2) (Multiplicative (WithTop ℚ)ᵒᵈ))
  let v0 : AddValuation (RatFunc (ZMod 2)) (WithTop ℚ) := vZ.shiftedGauss 0 (1 : ℚ)
  have _ : Algebra.IsAlgebraic (RatFunc (ZMod 2)) K :=
    (IsSepClosure.separable (k := RatFunc (ZMod 2)) (K := K)).isAlgebraic
  have _ : DivisibleBy ℚ ℕ :=
    { div := fun q n ↦ q / (n : ℚ)
      div_zero := fun q ↦ by simp
      div_cancel := fun {n} q hn ↦ by
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)] }
  obtain ⟨w, hw⟩ := AddValuation.exists_comap_eq_of_isAlgebraic (L := K) v0
  refine ⟨hsep, hnot_alg, w, isSepClosed_residueField w,
    divisibleBy_valueGroup_of_isSepClosed w, ?_⟩
  have hX : w (algebraMap (RatFunc (ZMod 2)) K RatFunc.X) = v0 RatFunc.X :=
    DFunLike.congr_fun hw RatFunc.X
  rw [hX]
  simpa using vZ.shiftedGauss_X_sub_C 0 (1 : ℚ)

end Witness

end AddValuation

end
