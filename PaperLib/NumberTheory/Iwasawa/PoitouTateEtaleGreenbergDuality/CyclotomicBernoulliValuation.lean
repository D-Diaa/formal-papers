/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Evaluation

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cyclotomic Twisted Invariants, Lifting-the-Exponent, and Bernoulli Valuations

For a prime $\ell$ and integer $i \ge 1$, this module formalizes elementary $\ell$-adic unit and
cyclotomic arithmetic over $\mathbb{Z}_\ell$ and $\mathbb{Q}$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Principal $\ell$-adic units, the canonical diamond generator
   $1 + \ell \in \mathbb{Z}_\ell^\times$, and cyclotomic specialization points $u^{1-i} - 1$.
2. Cardinalities $|\mathbb{Z}_\ell / \ell^k \mathbb{Z}_\ell| = \ell^k$ and odd-prime
   Lifting-the-Exponent valuation laws for $(1 + \ell)^i - 1$.
3. Finite quotient realizations `TwistedH0Quot` and exact cardinalities of
   $H^0(\Gamma, (\mathbb{Q}_\ell / \mathbb{Z}_\ell)(i))$ and rational cyclotomic root orders
   $w_i(\mathbb{Q})$.
4. Rational odd zeta values $\zeta_\mathbb{Q}(1 - i) = -B_i / i$, explicit Bernoulli values
   $B_4, \dots, B_{12}$, and von Staudt--Clausen cancellation
   $v_\ell(w_i(\mathbb{Q}) \zeta_\mathbb{Q}(1 - i)) = 0$.
-/

@[expose] public section

open scoped BigOperators Topology

namespace PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CyclotomicBernoulliValuation

/-! ### 1. Principal Padic Units, Negative Odd Exponents, and Deligne-Ribet Denominators -/

/-- The `(l)`-adic norm topology on `ℤ_[l]` is linear, enabling `PowerSeries` evaluation. -/
scoped instance instPadicTop {l : ℕ} [hp : Fact l.Prime] : IsLinearTopology ℤ_[l] ℤ_[l] where
  hasBasis_submodule' := Filter.hasBasis_iff.mpr fun s ↦
    ⟨fun hs ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
      have hpos : (0 : ℝ) < (l : ℝ) ^ (-(n : ℤ)) := zpow_pos (mod_cast hp.out.pos) _
      refine ⟨Ideal.span {(l : ℤ_[l]) ^ n}, Filter.mem_of_superset (Metric.ball_mem_nhds 0 hpos)
        fun x hx ↦ ?_, fun x hx ↦ hball ?_⟩
      · rw [Metric.mem_ball, dist_zero_right] at hx
        exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).mp (le_of_lt hx)
      · rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt ((PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr hx) hn,
    fun ⟨_, hN, hsub⟩ ↦ Filter.mem_of_superset hN hsub⟩

/-- Negative odd integer argument `1 - i ∈ ℤ` associated to a Tate twist index `i : ℕ`. -/
def negOddArg (i : ℕ) : ℤ := (1 : ℤ) - (i : ℤ)

/-- Unfolding formula for `negOddArg`. -/
@[scoped simp]
theorem negOddArg_eq (i : ℕ) : negOddArg i = (1 : ℤ) - (i : ℤ) := rfl

/-- For even `i ≥ 2`, `negOddArg i = 1 - i` satisfies `negOddArg i ≤ -1` and is odd. -/
theorem negOddArg_odd_of_even {i : ℕ} (hi : 2 ≤ i) (heven : Even i) :
    negOddArg i ≤ -1 ∧ Odd (negOddArg i) := by
  rcases heven with ⟨k, rfl⟩
  refine ⟨by simp only [negOddArg_eq] at *
             omega, -(k : ℤ), ?_⟩
  push_cast [negOddArg_eq]
  ring

/-- For odd `i ≥ 3`, `negOddArg i = 1 - i` satisfies `negOddArg i ≤ -2` and is even. -/
theorem negOddArg_even_of_odd {i : ℕ} (hi : 3 ≤ i) (hodd : Odd i) :
    negOddArg i ≤ -2 ∧ Even (negOddArg i) := by
  rcases hodd with ⟨k, rfl⟩
  refine ⟨by simp only [negOddArg_eq] at *
             omega, -(k : ℤ), ?_⟩
  push_cast [negOddArg_eq]
  ring

/-- Canonical diamond cyclotomic generator `1 + l ∈ ℤ_[l]ˣ`. -/
noncomputable def diamondUnit (l : ℕ) [hp : Fact l.Prime] : ℤ_[l]ˣ :=
  PadicInt.mkUnits (u := 1 + (l : ℚ_[l])) (by
    have hlt1 : ‖(l : ℚ_[l])‖ < 1 :=
      Padic.norm_p.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))
    rw [Padic.add_eq_max_of_ne (ne_of_gt (by simpa only [norm_one] using hlt1))]
    simpa only [norm_one] using max_eq_left (le_of_lt hlt1))

/-- Coercion of `diamondUnit l` to `ℤ_[l]` equals `1 + (l : ℤ_[l])`. -/
@[scoped simp]
theorem diamondUnit_val (l : ℕ) [Fact l.Prime] :
    ((diamondUnit l : ℤ_[l]ˣ) : ℤ_[l]) = 1 + (l : ℤ_[l]) :=
  PadicInt.ext (by simp [diamondUnit])

/-- Natural power of `diamondUnit l` in `ℤ_[l]` equals `((1 + l) ^ m : ℕ)`. -/
theorem diamondUnit_pow_val (l : ℕ) [Fact l.Prime] (m : ℕ) :
    (((diamondUnit l ^ m : ℤ_[l]ˣ) : ℤ_[l])) = (((1 + l) ^ m : ℕ) : ℤ_[l]) := by
  rw [Units.val_pow_eq_pow_val, diamondUnit_val]
  norm_cast

/-- Predicate characterizing a principal `l`-adic unit `u ∈ 1 + lℤ_[l]` of infinite order. -/
def IsPrincipalUnit {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) : Prop :=
  ‖(u : ℤ_[l]) - 1‖ < 1 ∧ ∀ m : ℕ, 1 ≤ m → u ^ m ≠ 1

/-- Positive witness: `diamondUnit l = 1 + l` satisfies `IsPrincipalUnit` for every prime `l`. -/
theorem isPrincipalUnit_diamondUnit (l : ℕ) [hp : Fact l.Prime] :
    IsPrincipalUnit (diamondUnit l) := by
  refine ⟨?_, fun m hm hpow ↦ ?_⟩
  · rw [show ((diamondUnit l : ℤ_[l]) - 1) = (l : ℤ_[l]) by rw [diamondUnit_val]
                                                            ring, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt)
  · have hval : (((diamondUnit l ^ m : ℤ_[l]ˣ) : ℤ_[l])) = 1 := by rw [hpow, Units.val_one]
    rw [diamondUnit_pow_val] at hval
    have hnat : (1 + l) ^ m = 1 := Nat.cast_injective (R := ℤ_[l]) (by simpa using hval)
    have hl2 : 2 ≤ l := hp.out.two_le
    have hgt : 1 < (1 + l) ^ m := one_lt_pow₀ (by omega) (by omega)
    omega

/-- Negation counterexample: `-1 ∈ ℤ_[l]ˣ` has finite order `2`, failing `IsPrincipalUnit`. -/
theorem not_isPrincipalUnit_neg_one {l : ℕ} [Fact l.Prime] :
    ¬ IsPrincipalUnit (-1 : ℤ_[l]ˣ) := fun h ↦ h.2 2 (by omega) (Units.ext (by simp))

private theorem norm_zpow_sub_one_lt_one {l : ℕ} [Fact l.Prime] {u : ℤ_[l]ˣ}
    (hu : ‖(u : ℤ_[l]) - 1‖ < 1) (s : ℤ) : ‖((u ^ s : ℤ_[l]ˣ) : ℤ_[l]) - 1‖ < 1 := by
  have hmem : (u : ℤ_[l]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  let φ : ℤ_[l]ˣ →* (ZMod l)ˣ := Units.map PadicInt.toZMod.toMonoidHom
  have hφ1 : φ u = 1 := Units.ext hmem
  have hφs : φ (u ^ s) = 1 := by rw [map_zpow, hφ1, one_zpow]
  have hvals : PadicInt.toZMod ((u ^ s : ℤ_[l]ˣ) : ℤ_[l]) = 1 := congr_arg Units.val hφs
  have hmem_s : ((u ^ s : ℤ_[l]ˣ) : ℤ_[l]) - 1 ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, hvals, sub_self]
  rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hmem_s

private theorem hasEval_of_norm_lt_one {l : ℕ} [Fact l.Prime] {a : ℤ_[l]} (ha : ‖a‖ < 1) :
    PowerSeries.HasEval a := by
  rw [PowerSeries.hasEval_def, IsTopologicallyNilpotent, tendsto_zero_iff_norm_tendsto_zero]
  simpa [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg a) ha

/-- Cyclotomic specialization point `u^{1 - i} - 1 ∈ ℤ_[l]` at negative odd integer `1 - i`. -/
noncomputable def cycEvalPoint {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) (i : ℕ) : ℤ_[l] :=
  ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - 1

/-- Unfolding formula for `cycEvalPoint`. -/
@[scoped simp]
theorem cycEvalPoint_eq {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) (i : ℕ) :
    cycEvalPoint u i = ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - 1 := rfl

/-- Whenever `‖(u : ℤ_[l]) - 1‖ < 1`, `cycEvalPoint u i` satisfies `PowerSeries.HasEval`. -/
theorem hasEval_cycEvalPoint {l : ℕ} [Fact l.Prime] {u : ℤ_[l]ˣ}
    (hu : ‖(u : ℤ_[l]) - 1‖ < 1) (i : ℕ) :
    ‖cycEvalPoint u i‖ < 1 ∧ PowerSeries.HasEval (cycEvalPoint u i) :=
  ⟨norm_zpow_sub_one_lt_one hu (negOddArg i),
    hasEval_of_norm_lt_one (norm_zpow_sub_one_lt_one hu (negOddArg i))⟩

/-- Deligne-Ribet denominator polynomial `(1 + X) - u ∈ Polynomial ℤ_[l]`. -/
noncomputable def bncDenomPoly {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) : Polynomial ℤ_[l] :=
  1 + Polynomial.X - Polynomial.C (u : ℤ_[l])

/-- Deligne-Ribet denominator power series `h_u(T) = (1 + T) - u ∈ PowerSeries ℤ_[l]`. -/
noncomputable def bncDenomSeries {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) : PowerSeries ℤ_[l] :=
  (bncDenomPoly u : PowerSeries ℤ_[l])

/-- Factorization `h_u(u^{1-i} - 1) = u^{1-i} - u = u(u^{-i} - 1) = -u^{1-i}(u^i - 1)`. -/
theorem eval_bncDenomSeries_factor {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) (i : ℕ) :
    PowerSeries.eval₂ (RingHom.id ℤ_[l]) (cycEvalPoint u i) (bncDenomSeries u) =
      ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - (u : ℤ_[l]) ∧
    ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - (u : ℤ_[l]) =
      (u : ℤ_[l]) * (((u ^ (-(i : ℤ)) : ℤ_[l]ˣ) : ℤ_[l]) - 1) ∧
    ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - (u : ℤ_[l]) =
      - ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) * ((u : ℤ_[l]) ^ i - 1) := by
  have heval : PowerSeries.eval₂ (RingHom.id ℤ_[l]) (cycEvalPoint u i) (bncDenomSeries u) =
      ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) - (u : ℤ_[l]) := by
    rw [bncDenomSeries, PowerSeries.eval₂_coe, bncDenomPoly]
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.id_apply, cycEvalPoint_eq]
    ring
  have hzpow1 : u ^ negOddArg i = u * u ^ (-(i : ℤ)) := by
    rw [negOddArg_eq, sub_eq_add_neg, zpow_add, zpow_one]
  have hzpow2 : u ^ negOddArg i * u ^ i = u := by
    rw [← zpow_natCast u i, ← zpow_add, negOddArg_eq, sub_add_cancel, zpow_one]
  refine ⟨heval, ?_, ?_⟩
  · rw [show ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) =
      (u : ℤ_[l]) * ((u ^ (-(i : ℤ)) : ℤ_[l]ˣ) : ℤ_[l]) from mod_cast congr_arg Units.val hzpow1]
    ring
  · have hval2 : ((u ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) * (u : ℤ_[l]) ^ i = (u : ℤ_[l]) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, hzpow2]
    linear_combination hval2

/-- Nonvanishing of `h_u(u^{1-i} - 1) ≠ 0` at every `i ≥ 2` for principal `u`. -/
theorem eval_bncDenomSeries_ne_zero {l : ℕ} [Fact l.Prime] {u : ℤ_[l]ˣ}
    (hu : IsPrincipalUnit u) {i : ℕ} (hi : 2 ≤ i) :
    PowerSeries.eval₂ (RingHom.id ℤ_[l]) (cycEvalPoint u i) (bncDenomSeries u) ≠ 0 := by
  obtain ⟨heval, _, hfac⟩ := eval_bncDenomSeries_factor u i
  rw [heval, hfac]
  intro hzero
  rcases mul_eq_zero.mp hzero with hleft | hright
  · exact (u ^ negOddArg i).ne_zero (neg_eq_zero.mp hleft)
  · refine hu.2 i (by omega) (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.mp hright

/-- At `i = 0` (`s = 1`), `cycEvalPoint u 0 = u - 1` and both denominator forms vanish. -/
theorem eval_bncDenomSeries_zero {l : ℕ} [Fact l.Prime] (u : ℤ_[l]ˣ) :
    cycEvalPoint u 0 = (u : ℤ_[l]) - 1 ∧
    Polynomial.eval (cycEvalPoint u 0) (bncDenomPoly u) = 0 ∧
    PowerSeries.eval₂ (RingHom.id ℤ_[l]) (cycEvalPoint u 0) (bncDenomSeries u) = 0 := by
  obtain ⟨heval, _, _⟩ := eval_bncDenomSeries_factor u 0
  refine ⟨by simp [cycEvalPoint], by simp [bncDenomPoly, cycEvalPoint, negOddArg], ?_⟩
  rw [heval]
  simp [negOddArg]

/-! ### 2. Padic Quotient Cardinalities and Lifting-the-Exponent Valuation Laws -/

private theorem padicValNat_eq_fact {l : ℕ} [hp : Fact l.Prime] (n : ℕ) :
    padicValNat l n = n.factorization l :=
  Nat.padicValNat_def.trans (Nat.factorization_def n hp.out).symm

private theorem padicValNat_mul_eq {l a b : ℕ} [Fact l.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat l (a * b) = padicValNat l a + padicValNat l b := by
  rw [padicValNat_eq_fact, padicValNat_eq_fact, padicValNat_eq_fact,
    Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]

private theorem padicValNat_prime_pow_eq {l : ℕ} [hp : Fact l.Prime] (k : ℕ) :
    padicValNat l (l ^ k) = k := by rw [Nat.padicValNat_def, multiplicity_base_pow hp.out.one_lt k]

private theorem padicValNat_self_eq {l : ℕ} [hp : Fact l.Prime] : padicValNat l l = 1 := by
  rw [Nat.padicValNat_def, Nat.multiplicity_self hp.out.one_lt]

private theorem padicValNat_of_not_dvd {l n : ℕ} (h : ¬ l ∣ n) : padicValNat l n = 0 := by
  rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd h]

private theorem padicInt_coe_ne_zero {l : ℕ} [Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    (x : ℚ_[l]) ≠ 0 := fun h0 ↦ hx (PadicInt.ext h0)

private theorem padicValRat_nat (l n : ℕ) :
    padicValRat l (n : ℚ) = (padicValNat l n : ℤ) := by
  rw [padicValRat.of_nat, ← Nat.padicValNat_def]

private theorem padicValRat_int_eq_zero {l : ℕ} {z : ℤ} (h : ¬ (l : ℤ) ∣ z) :
    padicValRat l (z : ℚ) = 0 := by simp [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd h]

private theorem padic_norm_inv_rat {l : ℕ} [Fact l.Prime] {q : ℚ} (hq : q ≠ 0) :
    ‖(q : ℚ_[l])‖⁻¹ = (l : ℝ) ^ (padicValRat l q) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast,
    ← zpow_neg, neg_neg]

/-- Canonical ring isomorphism `(ℤ_[l] ⧸ Ideal.span {x}) ≃+* ZMod (l ^ x.valuation)` for `x ≠ 0`. -/
noncomputable def padicQuotEquiv {l : ℕ} [Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    (ℤ_[l] ⧸ Ideal.span {x}) ≃+* ZMod (l ^ x.valuation) :=
  have hspan : Ideal.span {x} = Ideal.span {(l : ℤ_[l]) ^ x.valuation} := by
    have hspec := PadicInt.unitCoeff_spec hx
    refine le_antisymm (Ideal.span_singleton_le_span_singleton.mpr
      ⟨(PadicInt.unitCoeff hx : ℤ_[l]), by rw [mul_comm, ← hspec]⟩)
      (Ideal.span_singleton_le_span_singleton.mpr ⟨((PadicInt.unitCoeff hx)⁻¹ : ℤ_[l]ˣ), ?_⟩)
    calc
      (l : ℤ_[l]) ^ x.valuation
        = (((PadicInt.unitCoeff hx)⁻¹ * PadicInt.unitCoeff hx : ℤ_[l]ˣ) : ℤ_[l]) *
            (l : ℤ_[l]) ^ x.valuation := by simp
      _ = x * (((PadicInt.unitCoeff hx)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) := by
        rw [Units.val_mul]
        linear_combination (((PadicInt.unitCoeff hx)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * hspec.symm
  (Ideal.quotEquivOfEq hspan).trans <|
    (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow x.valuation).symm).trans <|
      RingHom.quotientKerEquivOfSurjective
        (ZMod.ringHom_surjective (PadicInt.toZModPow x.valuation))

/-- Finiteness, unit preservation, cardinality `l ^ x.valuation`, and `padicValNat` of quotient. -/
theorem card_padicQuot {l : ℕ} [hp : Fact l.Prime] {x : ℤ_[l]} (hx : x ≠ 0) :
    Finite (ℤ_[l] ⧸ Ideal.span {x}) ∧
    padicQuotEquiv hx 1 = 1 ∧
    Nat.card (ℤ_[l] ⧸ Ideal.span {x}) = l ^ x.valuation ∧
    padicValNat l (Nat.card (ℤ_[l] ⧸ Ideal.span {x})) = x.valuation := by
  let hnz : NeZero (l ^ x.valuation) := ⟨ne_of_gt (pow_pos hp.out.pos x.valuation)⟩
  have hfin : Finite (ℤ_[l] ⧸ Ideal.span {x}) :=
    Finite.of_equiv (ZMod (l ^ x.valuation)) (padicQuotEquiv hx).symm.toEquiv
  have hcard : Nat.card (ℤ_[l] ⧸ Ideal.span {x}) = l ^ x.valuation := by
    rw [Nat.card_congr (padicQuotEquiv hx).toEquiv, Nat.card_zmod]
  exact ⟨hfin, map_one (padicQuotEquiv hx), hcard, by rw [hcard, padicValNat_prime_pow_eq]⟩

private theorem valuation_unit_mul {l : ℕ} [Fact l.Prime] (v : ℤ_[l]ˣ) {x : ℤ_[l]} (hx : x ≠ 0) :
    ((v : ℤ_[l]) * x).valuation = x.valuation := by
  have hpow := PadicInt.norm_eq_zpow_neg_valuation v.ne_zero
  rw [PadicInt.norm_units v] at hpow
  have hlt : (1 : ℝ) < (l : ℝ) := mod_cast (Fact.out : l.Prime).one_lt
  have hneg := (zpow_right_inj₀ (by positivity) (ne_of_gt hlt)).mp
    (show (l : ℝ) ^ (-(v : ℤ_[l]).valuation : ℤ) = (l : ℝ) ^ (0 : ℤ) by simpa using hpow.symm)
  rw [PadicInt.valuation_mul v.ne_zero hx, show (v : ℤ_[l]).valuation = 0 by omega, zero_add]

private theorem valuation_natCast_padicInt {l : ℕ} [hp : Fact l.Prime] {n : ℕ} (hn : n ≠ 0) :
    ((n : ℤ_[l]).valuation) = padicValNat l n := by
  set e := padicValNat l n
  set m := n / l ^ e
  have hfact_eq : n.factorization l = e := (padicValNat_eq_fact n).symm
  have hdecomp : l ^ e * m = n := by simpa [hfact_eq, m] using Nat.ordProj_mul_ordCompl_eq_self n l
  have hcop : l.Coprime m := by simpa [hfact_eq, m] using Nat.coprime_ordCompl hp.out hn
  have hm_ne_zero : (m : ℤ_[l]) ≠ 0 := fun hm0 ↦ by
    have hm_zero : m = 0 := Nat.cast_injective (R := ℤ_[l]) (by simpa using hm0)
    exact hn (by rw [← hdecomp, hm_zero, mul_zero])
  let u : ℤ_[l]ˣ := PadicInt.mkUnits (u := (m : ℚ_[l])) (Padic.norm_natCast_eq_one_iff.mpr hcop)
  have hm_val : ((m : ℤ_[l]).valuation) = 0 := by
    simpa [show (u : ℤ_[l]) = (m : ℤ_[l]) from PadicInt.ext (by simp [u])] using
      valuation_unit_mul u (one_ne_zero (α := ℤ_[l]))
  have hcast : (n : ℤ_[l]) = (l : ℤ_[l]) ^ e * (m : ℤ_[l]) := by
    rw [← hdecomp]
    push_cast
    rfl
  rw [hcast, PadicInt.valuation_p_pow_mul e (m : ℤ_[l]) hm_ne_zero, hm_val, add_zero]

private theorem padicValNat_pow_sub_one_coprime {l a m : ℕ} [hp : Fact l.Prime] (ha : 2 ≤ a)
    (hdvd : l ∣ a - 1) (hm : 1 ≤ m) (hcop : l.Coprime m) :
    padicValNat l (a ^ m - 1) = padicValNat l (a - 1) := by
  let S : ℕ := ∑ j ∈ Finset.range m, a ^ j
  have hgeom_int : ((a : ℤ) ^ m - 1) = ((a - 1 : ℕ) : ℤ) * (S : ℤ) := by
    rw [show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega, mul_comm]
    simpa [S] using (geom_sum_mul (a : ℤ) m).symm
  have hgeom : a ^ m - 1 = (a - 1) * S := by
    zify [Nat.one_le_pow m a (by omega), show 1 ≤ a by omega] at hgeom_int ⊢
    exact hgeom_int
  have ha_mod : (a : ZMod l) = 1 := by
    have hsub : ((a - 1 : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff (a - 1) l).mpr hdvd
    rwa [Nat.cast_sub (by omega), Nat.cast_one, sub_eq_zero] at hsub
  have hnot_dvd_S : ¬ l ∣ S := fun hdvdS ↦ by
    have hzero : ((∑ j ∈ Finset.range m, a ^ j : ℕ) : ZMod l) = 0 :=
      (ZMod.natCast_eq_zero_iff S l).mpr hdvdS
    simp only [Nat.cast_sum, Nat.cast_pow, ha_mod, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hzero
    exact hp.out.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl l) hzero)
  have hS_ge : 1 ≤ S := by
    simpa [S] using Finset.single_le_sum (f := fun j ↦ a ^ j) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega) : (0 : ℕ) ∈ Finset.range m)
  rw [hgeom, padicValNat_mul_eq (by omega) (by omega), padicValNat_of_not_dvd hnot_dvd_S, add_zero]

private theorem padicValNat_pow_prime_sub_one {l a : ℕ} [hp : Fact l.Prime] (hl : 3 ≤ l)
    (ha : 2 ≤ a) (hdvd : l ∣ a - 1) : padicValNat l (a ^ l - 1) = padicValNat l (a - 1) + 1 := by
  set d := a - 1
  have hd_pos : 0 < d := by omega
  set k := padicValNat l d with hk_def
  have hk_ge : 1 ≤ k := by
    rw [hk_def, Nat.padicValNat_def,
      ← Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (ne_of_gt hd_pos), pow_one]
    exact hdvd
  set b := d / l ^ k
  have hfact_eq : d.factorization l = k := (padicValNat_eq_fact d).symm
  have hd_eq : l ^ k * b = d := by simpa [hfact_eq, b] using Nat.ordProj_mul_ordCompl_eq_self d l
  have hb_not_dvd : ¬ l ∣ b := (hp.out.coprime_iff_not_dvd).mp
    (by simpa [hfact_eq, b] using Nat.coprime_ordCompl hp.out (ne_of_gt hd_pos))
  let tail : ℕ := ∑ i ∈ Finset.range (l - 1), d ^ (i + 2) * l.choose (i + 2)
  have hexp : a ^ l = 1 + l * d + tail := by
    rw [show a = d + 1 by omega, add_pow, show l + 1 = (l - 1) + 2 by omega,
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, zero_add, pow_one,
      Nat.choose_one_right, Nat.cast_id]
    dsimp only [tail]
    ring
  obtain ⟨m, hm⟩ : l ^ (k + 2) ∣ tail := Finset.dvd_sum fun i hi ↦ by
    rw [Finset.mem_range] at hi
    by_cases hil : i + 2 < l
    · have hch : l ∣ l.choose (i + 2) := Nat.Prime.dvd_choose_self hp.out (by omega) hil
      have hsq : (l ^ k) ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd ⟨b, hd_eq.symm⟩ 2
      rw [← pow_mul, mul_comm k 2] at hsq
      have hmul : l ^ (2 * k + 1) ∣ d ^ (i + 2) * l.choose (i + 2) := by
        rw [pow_succ]
        exact mul_dvd_mul (dvd_trans hsq (pow_dvd_pow d (by omega))) hch
      exact dvd_trans (pow_dvd_pow l (by omega)) hmul
    · rw [show i + 2 = l by omega]
      have hdl : (l ^ k) ^ l ∣ d ^ l := pow_dvd_pow_of_dvd ⟨b, hd_eq.symm⟩ l
      rw [← pow_mul] at hdl
      exact dvd_trans (pow_dvd_pow l (show k + 2 ≤ k * l by nlinarith)) (dvd_mul_of_dvd_left hdl _)
  have hexp2 : a ^ l = l ^ (k + 1) * (b + l * m) + 1 := by
    rw [hexp, ← hd_eq, hm, pow_succ, pow_succ]
    ring
  have hnot_dvd_bm : ¬ l ∣ b + l * m := fun hbm ↦
    hb_not_dvd ((Nat.dvd_add_iff_left (dvd_mul_right l m)).mpr hbm)
  have hbm_ne : b + l * m ≠ 0 := by
    rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
    · rw [hb0, mul_zero] at hd_eq
      omega
    · omega
  rw [show a ^ l - 1 = l ^ (k + 1) * (b + l * m) by omega,
    padicValNat_mul_eq (pow_ne_zero _ hp.out.ne_zero) hbm_ne, padicValNat_prime_pow_eq,
    padicValNat_of_not_dvd hnot_dvd_bm, add_zero]

private theorem padicValNat_pow_prime_pow_sub_one {l a : ℕ} [Fact l.Prime] (hl : 3 ≤ l)
    (ha : 2 ≤ a) (hdvd : l ∣ a - 1) (r : ℕ) :
    padicValNat l (a ^ (l ^ r) - 1) = padicValNat l (a - 1) + r ∧
    2 ≤ a ^ (l ^ r) ∧ l ∣ a ^ (l ^ r) - 1 := by
  induction r with
  | zero => simp [ha, hdvd]
  | succ r ih =>
    obtain ⟨ih_val, ih_ge, ih_dvd⟩ := ih
    rw [pow_succ, pow_mul, padicValNat_pow_prime_sub_one hl ih_ge ih_dvd, ih_val]
    have hge_next : 2 ≤ (a ^ (l ^ r)) ^ l := le_trans ih_ge (Nat.le_self_pow (by omega) _)
    have hgeom_int : (((a ^ (l ^ r) : ℕ) : ℤ) ^ l - 1) =
        (((a ^ (l ^ r) - 1 : ℕ) : ℤ)) * (∑ j ∈ Finset.range l, ((a ^ (l ^ r) : ℕ) : ℤ) ^ j) := by
      rw [show (((a ^ (l ^ r) - 1 : ℕ) : ℤ)) = ((a ^ (l ^ r) : ℕ) : ℤ) - 1 by omega, mul_comm]
      exact (geom_sum_mul _ l).symm
    have hdvd_next : l ∣ (a ^ (l ^ r)) ^ l - 1 := by
      refine dvd_trans ih_dvd ⟨∑ j ∈ Finset.range l, (a ^ (l ^ r)) ^ j, ?_⟩
      zify [show 1 ≤ (a ^ (l ^ r)) ^ l by omega, show 1 ≤ a ^ (l ^ r) by omega] at hgeom_int ⊢
      simpa using hgeom_int
    exact ⟨by omega, hge_next, hdvd_next⟩

/-- **Lifting-the-Exponent theorem** for odd primes `l ≥ 3`. -/
theorem padicValNat_pow_sub_one_lte {l a i : ℕ} [hp : Fact l.Prime] (hl : 3 ≤ l) (ha : 2 ≤ a)
    (hdvd : l ∣ a - 1) (hi : 1 ≤ i) :
    padicValNat l (a ^ i - 1) = padicValNat l (a - 1) + padicValNat l i := by
  have hi_ne : i ≠ 0 := by omega
  set r := padicValNat l i
  set m := i / l ^ r
  have hfact_eq : i.factorization l = r := (padicValNat_eq_fact i).symm
  have hi_eq : l ^ r * m = i := by simpa [hfact_eq, m] using Nat.ordProj_mul_ordCompl_eq_self i l
  have hcop : l.Coprime m := by simpa [hfact_eq, m] using Nat.coprime_ordCompl hp.out hi_ne
  have hm_ge : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mul_zero] at hi_eq
      omega
    · exact hm_pos
  obtain ⟨hval_r, hge_r, hdvd_r⟩ := padicValNat_pow_prime_pow_sub_one hl ha hdvd r
  rw [← hi_eq, pow_mul, padicValNat_pow_sub_one_coprime hge_r hdvd_r hm_ge hcop, hval_r]

/-- Specialization of Lifting-the-Exponent to the cyclotomic base `1 + l` (`l ≥ 3`, `i ≥ 1`). -/
theorem padicValNat_one_add_prime_pow {l i : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hi : 1 ≤ i) :
    padicValNat l ((1 + l) ^ i - 1) = 1 + padicValNat l i := by
  have hsub : (1 + l) - 1 = l := by omega
  rw [padicValNat_pow_sub_one_lte hl (by omega) (by simp [hsub]) hi, hsub, padicValNat_self_eq]

/-- Padic valuation of `(diamondUnit l) ^ i - 1` in `ℤ_[l]` for an odd prime `l ≥ 3` and `i ≥ 1`. -/
theorem valuation_diamondUnit_pow_sub_one {l i : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hi : 1 ≤ i) :
    (((diamondUnit l : ℤ_[l]) ^ i - 1).valuation) = 1 + padicValNat l i := by
  have hpow_gt : 1 < (1 + l) ^ i := one_lt_pow₀ (by omega) (by omega)
  have hcast : ((diamondUnit l : ℤ_[l]) ^ i - 1) = (((1 + l) ^ i - 1 : ℕ) : ℤ_[l]) := by
    rw [Nat.cast_sub (le_of_lt hpow_gt), Nat.cast_one, ← Units.val_pow_eq_pow_val,
      diamondUnit_pow_val]
  rw [hcast, valuation_natCast_padicInt (by omega), padicValNat_one_add_prime_pow hl hi]

/-- Valuation of `bncDenomSeries (diamondUnit l)` at `cycEvalPoint (diamondUnit l) i` (`i ≥ 2`). -/
theorem valuation_eval_bncDenomSeries_diamond {l i : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hi : 2 ≤ i) :
    (PowerSeries.eval₂ (RingHom.id ℤ_[l]) (cycEvalPoint (diamondUnit l) i)
      (bncDenomSeries (diamondUnit l))).valuation = 1 + padicValNat l i := by
  obtain ⟨heval, _, hfac⟩ := eval_bncDenomSeries_factor (diamondUnit l) i
  let v : ℤ_[l]ˣ := -(diamondUnit l ^ negOddArg i)
  have hne : ((diamondUnit l : ℤ_[l]) ^ i - 1) ≠ 0 := fun h0 ↦
    (isPrincipalUnit_diamondUnit l).2 i (by omega) (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact sub_eq_zero.mp h0))
  rw [heval, hfac, show - ((diamondUnit l ^ negOddArg i : ℤ_[l]ˣ) : ℤ_[l]) *
      ((diamondUnit l : ℤ_[l]) ^ i - 1) = (v : ℤ_[l]) * ((diamondUnit l : ℤ_[l]) ^ i - 1) by
    simp [v], valuation_unit_mul v hne, valuation_diamondUnit_pow_sub_one hl (by omega)]

/-! ### 3. Twisted Galois Invariants and Tame-Diamond Cyclotomic Decomposition -/

/-- Quotient realization `ℤ_[l] ⧸ Ideal.span {γ ^ i - 1}` of `H^0(F, ℚ_l / ℤ_l(i))`. -/
def TwistedH0Quot (l : ℕ) [Fact l.Prime] (γ : ℤ_[l]ˣ) (i : ℕ) : Type :=
  ℤ_[l] ⧸ Ideal.span {((γ : ℤ_[l]) ^ i - 1)}

/-- Commutative ring structure on `TwistedH0Quot l γ i`. -/
noncomputable scoped instance instH0Ring (l : ℕ) [Fact l.Prime] (γ : ℤ_[l]ˣ) (i : ℕ) :
    CommRing (TwistedH0Quot l γ i) := Ideal.Quotient.commRing (Ideal.span {((γ : ℤ_[l]) ^ i - 1)})

/-- Whenever `γ ^ i ≠ 1`, `TwistedH0Quot l γ i` is finite of order `l ^ v_l(γ^i - 1)`. -/
theorem card_twistedH0Quot {l : ℕ} [Fact l.Prime] {γ : ℤ_[l]ˣ} {i : ℕ} (hγ : γ ^ i ≠ 1) :
    Finite (TwistedH0Quot l γ i) ∧
    Nat.card (TwistedH0Quot l γ i) = l ^ (((γ : ℤ_[l]) ^ i - 1).valuation) ∧
    padicValNat l (Nat.card (TwistedH0Quot l γ i)) = (((γ : ℤ_[l]) ^ i - 1).valuation) := by
  obtain ⟨hfin, _, hcard, hval⟩ := card_padicQuot (x := (γ : ℤ_[l]) ^ i - 1) fun h0 ↦
    hγ (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]
                      exact sub_eq_zero.mp h0))
  exact ⟨hfin, hcard, hval⟩

/-- Nontrivial tame character branch: if `(PadicInt.toZMod γ)^i ≠ 1`, `#TwistedH0Quot = 1`. -/
theorem card_twistedH0Quot_eq_one_of_toZMod {l : ℕ} [Fact l.Prime] {γ : ℤ_[l]ˣ} {i : ℕ}
    (htame : (PadicInt.toZMod (γ : ℤ_[l])) ^ i ≠ 1) :
    γ ^ i ≠ 1 ∧ Finite (TwistedH0Quot l γ i) ∧
    (((γ : ℤ_[l]) ^ i - 1).valuation) = 0 ∧ Nat.card (TwistedH0Quot l γ i) = 1 := by
  have hγ : γ ^ i ≠ 1 := fun h1 ↦ htame (by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one])
  have hnot_mem : ((γ : ℤ_[l]) ^ i - 1) ∉ IsLocalRing.maximalIdeal ℤ_[l] := by
    rwa [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one, sub_eq_zero]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hnot_mem
  obtain ⟨u0, hu0⟩ := not_not.mp hnot_mem
  have hval0 : (((γ : ℤ_[l]) ^ i - 1).valuation) = 0 := by
    rw [← hu0]
    simpa using valuation_unit_mul u0 (one_ne_zero (α := ℤ_[l]))
  obtain ⟨hfin, hcard, _⟩ := card_twistedH0Quot hγ
  exact ⟨hγ, hfin, hval0, by rw [hcard, hval0, pow_zero]⟩

/-- Chosen cyclic generator of the multiplicative group `(ZMod l)ˣ` via `IsCyclic (ZMod l)ˣ`. -/
noncomputable def zmodPrimUnit (l : ℕ) [Fact l.Prime] : (ZMod l)ˣ :=
  Classical.choose (IsCyclic.exists_monoid_generator (α := (ZMod l)ˣ))

/-- `zmodPrimUnit l` has exact multiplicative order `l - 1` in `(ZMod l)ˣ`. -/
theorem orderOf_zmodPrimUnit (l : ℕ) [hp : Fact l.Prime] :
    orderOf (zmodPrimUnit l) = l - 1 := by
  have hgen := Classical.choose_spec (IsCyclic.exists_monoid_generator (α := (ZMod l)ˣ))
  have hzgen : ∀ z : (ZMod l)ˣ, z ∈ Subgroup.zpowers (zmodPrimUnit l) := fun z ↦ by
    obtain ⟨n, hn⟩ := hgen z
    exact ⟨(n : ℤ), by simpa [zmodPrimUnit] using hn⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hzgen, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime hp.out]

/-- Lift of `zmodPrimUnit l` to `ℤ_[l]ˣ`, reducing modulo `l` to a primitive root in `(ZMod l)ˣ`. -/
noncomputable def tamePrimLift (l : ℕ) [hp : Fact l.Prime] : ℤ_[l]ˣ :=
  PadicInt.mkUnits (u := ((((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l).val : ℕ) : ℚ_[l])) (by
    have hcast : ((((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l).val : ℕ) : ZMod l) =
        ((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l) := ZMod.natCast_zmod_val _
    have hne0 : ((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l).val ≠ 0 := fun h0 ↦
      (zmodPrimUnit l).ne_zero (by simpa [h0] using hcast.symm)
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((hp.out.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (ZMod.val_lt _))))

/-- Effective tame twist factor over `ℚ` at index `i`: `1` on `(l - 1) ∣ i`, else `tamePrimLift`. -/
noncomputable def ratTameUnit (l i : ℕ) [Fact l.Prime] : ℤ_[l]ˣ :=
  if (l - 1) ∣ i then 1 else tamePrimLift l

/-- Effective cyclotomic Frobenius unit `ratTameUnit l i * diamondUnit l ∈ ℤ_[l]ˣ` over `ℚ`. -/
noncomputable def ratCycGen (l i : ℕ) [Fact l.Prime] : ℤ_[l]ˣ := ratTameUnit l i * diamondUnit l

/-- Exact valuation and cardinality of `TwistedH0Quot l (ratCycGen l i) i` for `l ≥ 3`, `i ≥ 1`. -/
theorem card_ratTwistedH0 {l i : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hi : 1 ≤ i) :
    (ratCycGen l i) ^ i ≠ 1 ∧ Finite (TwistedH0Quot l (ratCycGen l i) i) ∧
    (((ratCycGen l i : ℤ_[l]) ^ i - 1).valuation) =
      (if (l - 1) ∣ i then 1 + padicValNat l i else 0) ∧
    Nat.card (TwistedH0Quot l (ratCycGen l i) i) =
      (if (l - 1) ∣ i then l ^ (1 + padicValNat l i) else 1) := by
  by_cases hdvd : (l - 1) ∣ i
  · rw [show ratCycGen l i = diamondUnit l by simp [ratCycGen, ratTameUnit, hdvd]]
    have hne1 : (diamondUnit l) ^ i ≠ 1 := (isPrincipalUnit_diamondUnit l).2 i hi
    have hval := valuation_diamondUnit_pow_sub_one hl hi
    obtain ⟨hfin, hcard, _⟩ := card_twistedH0Quot hne1
    simp only [hdvd, ↓reduceIte]
    exact ⟨hne1, hfin, hval, by rw [hcard, hval]⟩
  · rw [show ratCycGen l i = tamePrimLift l * diamondUnit l by simp [ratCycGen, ratTameUnit, hdvd]]
    have hto_diam : PadicInt.toZMod (diamondUnit l : ℤ_[l]) = 1 := by
      rw [diamondUnit_val, map_add, map_one, show (l : ℤ_[l]) = ((l : ℕ) : ℤ_[l]) from rfl,
        map_natCast, ZMod.natCast_self, add_zero]
    have hto_tame : PadicInt.toZMod (tamePrimLift l : ℤ_[l]) =
        ((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l) := by
      let n : ℕ := ((zmodPrimUnit l : (ZMod l)ˣ) : ZMod l).val
      have hcoe : (tamePrimLift l : ℤ_[l]) = (n : ℤ_[l]) := by
        apply PadicInt.ext
        change (n : ℚ_[l]) = ((n : ℤ_[l]) : ℚ_[l])
        norm_cast
      rw [hcoe, map_natCast]
      exact ZMod.natCast_zmod_val _
    have htame : (PadicInt.toZMod ((tamePrimLift l * diamondUnit l : ℤ_[l]ˣ) : ℤ_[l])) ^ i ≠ 1 := by
      rw [Units.val_mul, map_mul, hto_tame, hto_diam, mul_one, ← Units.val_pow_eq_pow_val]
      intro h1
      have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1))
      rw [orderOf_zmodPrimUnit] at hord_dvd
      exact hdvd hord_dvd
    obtain ⟨hne1, hfin, hval0, hcard1⟩ := card_twistedH0Quot_eq_one_of_toZMod htame
    simp only [hdvd, ↓reduceIte]
    exact ⟨hne1, hfin, hval0, hcard1⟩


/-! ### 4. Rational Bernoulli Values, Cyclotomic Root Orders, and Von Staudt-Clausen Cancellation -/

/-- `Fact` instance witnessing that `2` is prime. -/
scoped instance instPrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- `Fact` instance witnessing that `3` is prime. -/
scoped instance instPrime3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- `Fact` instance witnessing that `5` is prime. -/
scoped instance instPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Fact` instance witnessing that `7` is prime. -/
scoped instance instPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `Fact` instance witnessing that `691` is prime. -/
scoped instance instPrime691 : Fact (Nat.Prime 691) := ⟨by norm_num⟩

/-- Hurwitz-Euler rational zeta value `ζ_ℚ(1 - i) = - B_i / i ∈ ℚ` (`CharZero ℚ`, `i ≥ 2`). -/
def ratZetaOdd (i : ℕ) : ℚ := - bernoulli i / (i : ℚ)

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  norm_num [bernoulli, bernoulli'_four]

private theorem b3_eq : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem b5_eq : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem b7_eq : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem b9_eq : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem b11_eq : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [show Nat.choose 7 2 = 21 from rfl, show Nat.choose 7 4 = 35 from rfl,
    show Nat.choose 7 6 = 7 from rfl, b3_eq, bernoulli_four_eq, b5_eq] at h
  norm_num at h
  linarith

private theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [show Nat.choose 9 2 = 36 from rfl, show Nat.choose 9 4 = 126 from rfl,
    show Nat.choose 9 6 = 84 from rfl, show Nat.choose 9 8 = 9 from rfl, b3_eq, bernoulli_four_eq,
    b5_eq, bernoulli_six_eq, b7_eq] at h
  norm_num at h
  linarith

private theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [show Nat.choose 11 2 = 55 from rfl, show Nat.choose 11 4 = 330 from rfl,
    show Nat.choose 11 6 = 462 from rfl, show Nat.choose 11 8 = 165 from rfl,
    show Nat.choose 11 10 = 11 from rfl, b3_eq, bernoulli_four_eq, b5_eq, bernoulli_six_eq, b7_eq,
    bernoulli_eight_eq, b9_eq] at h
  norm_num at h
  linarith

private theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [show Nat.choose 13 2 = 78 from rfl, show Nat.choose 13 4 = 715 from rfl,
    show Nat.choose 13 6 = 1716 from rfl, show Nat.choose 13 8 = 1287 from rfl,
    show Nat.choose 13 10 = 286 from rfl, show Nat.choose 13 12 = 13 from rfl, b3_eq,
    bernoulli_four_eq, b5_eq, bernoulli_six_eq, b7_eq, bernoulli_eight_eq, b9_eq, bernoulli_ten_eq,
    b11_eq] at h
  norm_num at h
  linarith

/-- Special values `ζ_ℚ(-1) = -1/12`, `ζ_ℚ(-3) = 1/120`, `ζ_ℚ(-11) = 691/32760`, and odd zeros. -/
theorem ratZetaOdd_values :
    ratZetaOdd 2 = -1 / 12 ∧ ratZetaOdd 4 = 1 / 120 ∧ ratZetaOdd 12 = 691 / 32760 ∧
    ∀ i : ℕ, 3 ≤ i → Odd i → ratZetaOdd i = 0 := by
  refine ⟨by norm_num [ratZetaOdd, bernoulli_two], by norm_num [ratZetaOdd, bernoulli_four_eq],
    by norm_num [ratZetaOdd, bernoulli_twelve_eq], fun i hi hodd ↦ ?_⟩
  rw [ratZetaOdd, bernoulli_eq_zero_of_odd hodd (by omega), neg_zero, zero_div]

/-- Global root-of-unity order `w_i(ℚ)` for `1 ≤ i` (defaulting to `w_0 = 2` at `i = 0`). -/
def ratRootOrder (i : ℕ) : ℕ := if 1 ≤ i then 2 ^ (2 + padicValNat 2 i) *
  ∏ p ∈ (Finset.Icc 3 (i + 1)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ i),
    p ^ (1 + padicValNat p i) else 2

/-- Exact values `w_2(ℚ) = 24`, `w_4(ℚ) = 240`, `w_{12}(ℚ) = 65520`, and nonvanishing. -/
theorem ratRootOrder_values :
    ratRootOrder 2 = 24 ∧ ratRootOrder 4 = 240 ∧ ratRootOrder 12 = 65520 ∧
    ∀ i : ℕ, ratRootOrder i ≠ 0 := by
  have hf2 : (Finset.Icc 3 3).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 2) = {3} := by decide
  have hf4 : (Finset.Icc 3 5).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 4) = {3, 5} := by decide
  have hf12 : (Finset.Icc 3 13).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ 12) = {3, 5, 7, 13} := by
    decide
  have h2 : ratRootOrder 2 = 24 := by
    rw [ratRootOrder, ite_eq_left (by decide), hf2, Finset.prod_singleton, padicValNat_self_eq,
      padicValNat_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
    norm_num
  have h4 : ratRootOrder 4 = 240 := by
    have hv2 : padicValNat 2 4 = 2 := padicValNat_prime_pow_eq (l := 2) 2
    rw [ratRootOrder, ite_eq_left (by decide), hf4, Finset.prod_pair (by decide), hv2,
      padicValNat_of_not_dvd (by norm_num : ¬ 3 ∣ 4),
      padicValNat_of_not_dvd (by norm_num : ¬ 5 ∣ 4)]
    norm_num
  have h12 : ratRootOrder 12 = 65520 := by
    have hv2 : padicValNat 2 12 = 2 := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by rfl, padicValNat_mul_eq (by decide) (by decide),
        padicValNat_prime_pow_eq, padicValNat_of_not_dvd (by norm_num : ¬ 2 ∣ 3), add_zero]
    have hv3 : padicValNat 3 12 = 1 := by
      rw [show (12 : ℕ) = 3 * 4 by rfl, padicValNat_mul_eq (by decide) (by decide),
        padicValNat_self_eq, padicValNat_of_not_dvd (by norm_num : ¬ 3 ∣ 4), add_zero]
    rw [ratRootOrder, ite_eq_left (by decide), hf12, Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton, hv2,
      hv3, padicValNat_of_not_dvd (by norm_num : ¬ 5 ∣ 12),
      padicValNat_of_not_dvd (by norm_num : ¬ 7 ∣ 12),
      padicValNat_of_not_dvd (by norm_num : ¬ 13 ∣ 12)]
    norm_num
  refine ⟨h2, h4, h12, fun i ↦ ?_⟩
  rw [ratRootOrder]
  split_ifs
  · exact mul_ne_zero (pow_ne_zero _ (by decide))
      (Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (Finset.mem_filter.mp hp).2.1.ne_zero)
  · decide

/-- Odd-prime `l`-adic valuation of `ratRootOrder i`, matching `TwistedH0Quot` over `ℚ`. -/
theorem padicValNat_ratRootOrder {l i : ℕ} [hp : Fact l.Prime] (hl : 3 ≤ l) (hi : 1 ≤ i) :
    padicValNat l (ratRootOrder i) = (if (l - 1) ∣ i then 1 + padicValNat l i else 0) ∧
    padicValNat l (ratRootOrder i) = (((ratCycGen l i : ℤ_[l]) ^ i - 1).valuation) := by
  let S := (Finset.Icc 3 (i + 1)).filter (fun p ↦ p.Prime ∧ (p - 1) ∣ i)
  have hprod_ne : (∏ p ∈ S, p ^ (1 + padicValNat p i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpS ↦ pow_ne_zero _ (Finset.mem_filter.mp hpS).2.1.ne_zero
  have hnot_dvd_2pow : ¬ l ∣ 2 ^ (2 + padicValNat 2 i) := fun hd ↦ by
    have hle : l ≤ 2 := Nat.le_of_dvd (by omega) (hp.out.dvd_of_dvd_pow hd)
    omega
  have hl_fact : padicValNat l (ratRootOrder i) =
      ∑ p ∈ S, (p ^ (1 + padicValNat p i)).factorization l := by
    rw [ratRootOrder, ite_eq_left hi, padicValNat_mul_eq (pow_ne_zero _ (by omega)) hprod_ne,
      padicValNat_of_not_dvd hnot_dvd_2pow, zero_add, padicValNat_eq_fact,
      Nat.factorization_prod (fun p hpS ↦ pow_ne_zero _ (Finset.mem_filter.mp hpS).2.1.ne_zero)]
    simp
  have hterm : ∀ p ∈ S, (p ^ (1 + padicValNat p i)).factorization l =
      if p = l then 1 + padicValNat l i else 0 := fun p hpS ↦ by
    rw [Nat.Prime.factorization_pow (Finset.mem_filter.mp hpS).2.1, Finsupp.single_apply]
    by_cases hpl : p = l
    · simp [hpl]
    · simp [hpl]
  have hmem_iff : l ∈ S ↔ (l - 1) ∣ i := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ h.2.2, fun hdvd ↦ ⟨⟨hl, ?_⟩, hp.out, hdvd⟩⟩
    have hle : l - 1 ≤ i := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfirst : padicValNat l (ratRootOrder i) =
      (if (l - 1) ∣ i then 1 + padicValNat l i else 0) := by
    rw [hl_fact, Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S l]
    by_cases hd : (l - 1) ∣ i
    · simp [hmem_iff.mpr hd, hd]
    · simp [show l ∉ S from fun hm ↦ hd (hmem_iff.mp hm), hd]
  exact ⟨hfirst, hfirst.trans (card_ratTwistedH0 hl hi).2.2.1.symm⟩

/-- Von Staudt-Clausen cancellation: when `(l - 1) ∣ i` (`l ≥ 3`, even `i ≥ 2`),
`padicValRat l (w_i(ℚ) * ζ_ℚ(1 - i)) = 0`. -/
theorem padicValRat_ratRoot_mul_zeta {l i : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hi : 2 ≤ i)
    (heven : Even i) (hdvd : (l - 1) ∣ i) :
    ratZetaOdd i ≠ 0 ∧
    padicValRat l (ratZetaOdd i) = -1 - (padicValNat l i : ℤ) ∧
    padicValRat l ((ratRootOrder i : ℚ) * ratZetaOdd i) = 0 := by
  rcases even_iff_two_dvd.mp heven with ⟨k, rfl⟩
  have hb_val : padicValRat l (bernoulli (2 * k)) = -1 :=
    Bernoulli.padicValRat_bernoulli (by omega) hdvd
  have hb_ne : bernoulli (2 * k) ≠ 0 := fun h0 ↦ by simp [h0] at hb_val
  have hi_ne : ((2 * k : ℕ) : ℚ) ≠ 0 := by positivity
  have hz_ne : ratZetaOdd (2 * k) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb_ne) hi_ne
  have hz_val : padicValRat l (ratZetaOdd (2 * k)) = -1 - (padicValNat l (2 * k) : ℤ) := by
    rw [ratZetaOdd, padicValRat.div (neg_ne_zero.mpr hb_ne) hi_ne, padicValRat.neg, hb_val,
      padicValRat_nat]
  refine ⟨hz_ne, hz_val, ?_⟩
  rw [padicValRat.mul (Nat.cast_ne_zero.mpr (ratRootOrder_values.2.2.2 (2 * k))) hz_ne,
    padicValRat_nat, (padicValNat_ratRootOrder hl (by omega)).1, ite_eq_left hdvd, hz_val]
  omega


end PaperLib.NumberTheory.Iwasawa.PoitouTateEtaleGreenbergDuality.CyclotomicBernoulliValuation
