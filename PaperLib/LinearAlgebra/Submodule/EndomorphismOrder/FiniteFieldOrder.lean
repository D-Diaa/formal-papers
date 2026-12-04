module

public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PolynomialOrder
public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.PrimaryCentralizer
public import TauCeti.Algebra.Module.ZMod.MulAut

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.GCD.Basic

/-!
# Multiplicative Orders of Endomorphisms over Finite Fields and Large-Order Classification

This module combines primary Frobenius decompositions (`PrimaryCentralizer`) with polynomial
quotient unit orders (`PolynomialOrder`) to compute the multiplicative order of companion matrices
and linear automorphisms over finite fields, establish universal order bounds, and classify all
automorphisms of finite-dimensional vector spaces over `ZMod p` (and finite elementary abelian
`p`-groups) whose multiplicative order exceeds half the cardinality of the ambient space.

## Main declarations

- `PaperLib.Polynomial.orderOf_mulXLinearEquiv_pow_eq_orderOf_quotientXUnit`,
  `PaperLib.Polynomial.orderOf_companion_pow_eq_orderOf_quotientXUnit`,
  `PaperLib.Polynomial.orderOf_companion_irreducible_pow_eq_quotientXUnit`,
  `PaperLib.Polynomial.orderOf_companion_irreducible_pow`,
  `PaperLib.Module.End.IsPrimaryFrobeniusDecomp.orderOf_eq_lcm_quotientXUnit`,
  `PaperLib.LinearEquiv.orderOf_le_natCard_pow_finrank`,
  `PaperLib.LinearEquiv.orderOf_lt_natCard_pow_finrank`.
- `PaperLib.Module.End.IsSingerCycle`, `PaperLib.Module.End.IsPrimitiveLinearSqBlock`,
  `PaperLib.Module.End.IsLargeCoprimeSingerProduct` with `_def`/`_iff`, conjugation invariance,
  primary decomposition characterizations, dimension formulas, and exact `orderOf` formulas.
- `PaperLib.LinearEquiv.two_mul_orderOf_gt_pow_finrank_iff`,
  `PaperLib.LinearEquiv.injective_poly_of_two_mul_orderOf_gt`,
  `PaperLib.LinearEquiv.ker_sub_id_eq_bot_of_two_mul_orderOf_gt`,
  `PaperLib.LinearEquiv.exponent_centralizer_eq_orderOf_of_two_mul_orderOf_gt`,
  `PaperLib.MulAut.orderOf_lt_natCard_of_module_zmod`,
  `PaperLib.MulAut.two_mul_orderOf_gt_natCard_iff`.
- Concrete witnesses:
  `PaperLib.Module.End.isSingerCycle_companion_X_sq_add_X_add_one_zmod_two`,
  `PaperLib.Module.End.isSingerCycle_companion_X_sub_two_zmod_three`,
  `PaperLib.Module.End.isPrimitiveLinearSqBlock_companion_X_sub_two_sq_zmod_three`,
  `PaperLib.Module.End.not_largeOrder_id_zmod_two`.
-/

public section

open _root_.Polynomial PaperLib

/-! ### 1. Companion matrix and primary Frobenius orders over finite fields -/

namespace PaperLib.Polynomial

section CompanionOrder

variable {K : Type*} [Field K]

/-- On `K[X] ⧸ Ideal.span {P ^ e}`, `orderOf (mulXLinearEquiv h0)` equals
`orderOf (quotientXUnit P e hP0)`. -/
theorem orderOf_mulXLinearEquiv_pow_eq_orderOf_quotientXUnit {P : K[X]} {e : ℕ}
    (hP0 : P.eval 0 ≠ 0) (h0 : IsUnit ((P ^ e).coeff 0)) :
    orderOf (mulXLinearEquiv h0) = orderOf (quotientXUnit P e hP0) := by
  rw [orderOf_mulXLinearEquiv_eq_orderOf_mk_X, ← orderOf_units, quotientXUnit_val]

/-- For monic `P : K[X]` with `P.eval 0 ≠ 0`, `orderOf (Matrix.companion (P ^ e).natDegree (P ^ e))`
equals `orderOf (quotientXUnit P e hP0)`. -/
theorem orderOf_companion_pow_eq_orderOf_quotientXUnit {P : K[X]} (hPm : P.Monic)
    (hP0 : P.eval 0 ≠ 0) (e : ℕ) :
    orderOf (Matrix.companion (P ^ e).natDegree (P ^ e)) = orderOf (quotientXUnit P e hP0) := by
  have h0 : IsUnit ((P ^ e).coeff 0) := by
    rw [isUnit_coeff_zero_iff_eval_zero_ne_zero, eval_pow]; exact pow_ne_zero e hP0
  rw [← orderOf_mulXLinearEquiv_eq_orderOf_companion (hPm.pow e) h0,
    orderOf_mulXLinearEquiv_pow_eq_orderOf_quotientXUnit hP0 h0]

/-- Over a finite field `K` of prime characteristic `p`, for monic irreducible `P : K[X]` with
`P.eval 0 ≠ 0` and `0 < e`, `Matrix.companion (P ^ e).natDegree (P ^ e)` has order
`orderOf (quotientXUnit P 1 hP0) * p ^ Nat.clog p e`. -/
theorem orderOf_companion_irreducible_pow_eq_quotientXUnit [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e) :
    orderOf (Matrix.companion (P ^ e).natDegree (P ^ e)) =
      orderOf (quotientXUnit P 1 hP0) * p ^ Nat.clog p e := by
  rw [orderOf_companion_pow_eq_orderOf_quotientXUnit hPm hP0 e, orderOf_quotientXUnit hPi hP0 he]

/-- Over a finite field `K` of prime characteristic `p`, for monic irreducible `P : K[X]` with
`P.eval 0 ≠ 0`, `0 < e`, and any root `α` of `P` in any field extension `L / K`,
`orderOf (Matrix.companion (P ^ e).natDegree (P ^ e)) = orderOf α * p ^ Nat.clog p e`. -/
theorem orderOf_companion_irreducible_pow [Finite K] {L : Type*} [Field L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [CharP K p] {P : K[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e) {α : L} (hα : _root_.Polynomial.aeval α P = 0) :
    orderOf (Matrix.companion (P ^ e).natDegree (P ^ e)) = orderOf α * p ^ Nat.clog p e := by
  rw [orderOf_companion_pow_eq_orderOf_quotientXUnit hPm hP0 e,
    orderOf_quotientXUnit_eq_orderOf_root_mul_pow_clog hPi hP0 he hα]

end CompanionOrder

end PaperLib.Polynomial

namespace PaperLib.Module.End

/-- For `α : V ≃ₗ[K] V` over a finite field `K` of characteristic `p` with primary Frobenius
decomposition `(P, exp)`, `orderOf α` is the LCM of
`orderOf (PaperLib.Polynomial.quotientXUnit (P i) 1 _) * p ^ Nat.clog p (exp i)`. -/
theorem IsPrimaryFrobeniusDecomp.orderOf_eq_lcm_quotientXUnit {K V : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p] [AddCommGroup V] [Module K V]
    {s : ℕ} {P : Fin s → K[X]} {exp : Fin s → ℕ}
    (α : V ≃ₗ[K] V) (h : IsPrimaryFrobeniusDecomp α.toLinearMap P exp) :
    orderOf α = Finset.univ.lcm fun i : Fin s ↦
      orderOf (Polynomial.quotientXUnit (P i) 1 (h.eval_zero_ne_zero α i)) *
        p ^ Nat.clog p (exp i) := by
  rw [h.orderOf_eq_lcm_companion α]
  exact Finset.lcm_congr rfl fun i _ ↦ Polynomial.orderOf_companion_irreducible_pow_eq_quotientXUnit
    (h.monic i) (h.irreducible i) (h.eval_zero_ne_zero α i) (h.pos i)

end PaperLib.Module.End

/-! ### Private arithmetic helpers for order bounds and LCM comparisons -/

private lemma char_le_natCard {K : Type*} [Field K] [Finite K] {p : ℕ} [CharP K p] :
    p ≤ Nat.card K := by
  let _ := Fintype.ofFinite K; obtain ⟨n, -, hn⟩ := FiniteField.card K p
  exact Nat.le_of_dvd Nat.card_pos
    (by rw [Nat.card_eq_fintype_card, hn]; exact dvd_pow_self p n.ne_zero)

private lemma add_pred_le_mul {e d : ℕ} (he : 1 ≤ e) (hd : 1 ≤ d) : d + (e - 1) ≤ e * d := by
  have := Nat.mul_le_mul_left (e - 1) hd
  have : (e - 1) * d + d = e * d := by
    calc (e - 1) * d + d = (e - 1 + 1) * d := by ring
      _ = e * d := by rw [Nat.sub_add_cancel he]
  omega

private lemma block_order_pos {K : Type*} [Field K] [Finite K] {p : ℕ} [Fact p.Prime]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) (e : ℕ) :
    0 < orderOf (Polynomial.quotientXUnit P 1 hP0) * p ^ Nat.clog p e := by
  have hp : p.Prime := Fact.out; have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hpow : 2 ≤ Nat.card K ^ P.natDegree :=
    le_trans (by simpa using hq) (Nat.pow_le_pow_right (by omega) hirr.natDegree_pos)
  exact Nat.mul_pos (Nat.pos_of_dvd_of_pos
    (Polynomial.orderOf_quotientXUnit_one_dvd hirr hP0) (by omega)) (pow_pos hp.pos _)

private lemma block_order_lt_pow {K : Type*} [Field K] [Finite K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {P : K[X]} (hirr : Irreducible P) (hP0 : P.eval 0 ≠ 0) {e : ℕ} (he : 0 < e) :
    orderOf (Polynomial.quotientXUnit P 1 hP0) * p ^ Nat.clog p e <
      Nat.card K ^ (e * P.natDegree) := by
  have hp : p.Prime := Fact.out; have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hd : 1 ≤ P.natDegree := hirr.natDegree_pos
  have hpow2 : 2 ≤ Nat.card K ^ P.natDegree :=
    le_trans (by simpa using hq) (Nat.pow_le_pow_right (by omega) hd)
  have hm_le : orderOf (Polynomial.quotientXUnit P 1 hP0) ≤ Nat.card K ^ P.natDegree - 1 :=
    Nat.le_of_dvd (by omega) (Polynomial.orderOf_quotientXUnit_one_dvd hirr hP0)
  have hclog : p ^ Nat.clog p e ≤ Nat.card K ^ (e - 1) :=
    (Nat.pow_clog_le_pow_pred hp.two_le he).trans (Nat.pow_le_pow_left (char_le_natCard (K := K)) _)
  calc orderOf (Polynomial.quotientXUnit P 1 hP0) * p ^ Nat.clog p e
      ≤ (Nat.card K ^ P.natDegree - 1) * Nat.card K ^ (e - 1) := Nat.mul_le_mul hm_le hclog
    _ < Nat.card K ^ P.natDegree * Nat.card K ^ (e - 1) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
    _ = Nat.card K ^ (P.natDegree + (e - 1)) := (pow_add _ _ _).symm
    _ ≤ Nat.card K ^ (e * P.natDegree) := Nat.pow_le_pow_right (by omega) (add_pred_le_mul he hd)

private lemma lcm_le_prod_of_pos {s : ℕ} {a : Fin s → ℕ} (ha : ∀ i, 0 < a i) :
    Finset.univ.lcm a ≤ ∏ i : Fin s, a i :=
  Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ ha i) (Finset.lcm_dvd_prod Finset.univ a)

private lemma prod_lt_prod_of_nonempty_nat {s : ℕ} (hs : 0 < s) {a b : Fin s → ℕ}
    (hlt : ∀ i, a i < b i) : ∏ i : Fin s, a i < ∏ i : Fin s, b i := by
  let i0 : Fin s := ⟨0, hs⟩
  calc ∏ i : Fin s, a i = a i0 * ∏ k ∈ Finset.univ.erase i0, a k :=
        (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i0)).symm
    _ ≤ a i0 * ∏ k ∈ Finset.univ.erase i0, b k :=
        Nat.mul_le_mul_left _ (Finset.prod_le_prod fun k _ ↦ (hlt k).le)
    _ < b i0 * ∏ k ∈ Finset.univ.erase i0, b k := Nat.mul_lt_mul_of_pos_right (hlt i0)
        (Finset.prod_pos fun k _ ↦ Nat.zero_lt_of_lt (hlt k))
    _ = ∏ i : Fin s, b i := Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i0)

private lemma mul_lcm_le_prod_of_dvd_of_ne {s : ℕ} {a : Fin s → ℕ} (ha : ∀ k, 0 < a k)
    {i j : Fin s} (hij : i ≠ j) {d : ℕ} (hdi : d ∣ a i) (hdj : d ∣ a j) :
    d * Finset.univ.lcm a ≤ ∏ k : Fin s, a k := by
  set S : Finset (Fin s) := (Finset.univ.erase i).erase j
  have hiS : i ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hjS : j ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have huniv : Finset.univ = insert i (insert j S) := by
    ext k; simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]; tauto
  have hprod : ∏ k : Fin s, a k = (a i * a j) * ∏ k ∈ S, a k := by
    rw [huniv, Finset.prod_insert (by simp [hij, hiS]), Finset.prod_insert hjS, mul_assoc]
  have hlcm_eq : Finset.univ.lcm a = Nat.lcm (Nat.lcm (a i) (a j)) (S.lcm a) := by
    rw [huniv, Finset.lcm_insert, Finset.lcm_insert]; exact (Nat.lcm_assoc _ _ _).symm
  have hS_pos : 0 < ∏ k ∈ S, a k := Finset.prod_pos fun k _ ↦ ha k
  have hS_le : S.lcm a ≤ ∏ k ∈ S, a k := Nat.le_of_dvd hS_pos (Finset.lcm_dvd_prod S a)
  have hd_le : d ≤ Nat.gcd (a i) (a j) :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (a j) (ha i)) (Nat.dvd_gcd hdi hdj)
  have hSlcm_pos : 0 < S.lcm a := Nat.pos_of_ne_zero fun hz ↦
    hS_pos.ne' (zero_dvd_iff.mp (hz ▸ Finset.lcm_dvd_prod S a))
  calc d * Finset.univ.lcm a = d * Nat.lcm (Nat.lcm (a i) (a j)) (S.lcm a) := by rw [hlcm_eq]
    _ ≤ d * (Nat.lcm (a i) (a j) * S.lcm a) := Nat.mul_le_mul_left d (Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcm_pos (ha i) (ha j)) hSlcm_pos) (Nat.lcm_dvd_mul _ _))
    _ = (d * Nat.lcm (a i) (a j)) * S.lcm a := (mul_assoc _ _ _).symm
    _ ≤ (Nat.gcd (a i) (a j) * Nat.lcm (a i) (a j)) * ∏ k ∈ S, a k :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hd_le) hS_le
    _ = ∏ k : Fin s, a k := by rw [Nat.gcd_mul_lcm, ← hprod]

private lemma two_mul_prod_le_prod {s : ℕ} {a b : Fin s → ℕ}
    (hle : ∀ k, a k ≤ b k) {i : Fin s} (hi : 2 * a i ≤ b i) :
    2 * ∏ k : Fin s, a k ≤ ∏ k : Fin s, b k := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), ← mul_assoc]
  exact Nat.mul_le_mul hi (Finset.prod_le_prod fun k _ ↦ hle k)

private lemma two_pow_sub_one_coprime_iff {a b : ℕ} :
    Nat.Coprime (2 ^ a - 1) (2 ^ b - 1) ↔ Nat.Coprime a b := by
  rw [Nat.Coprime, Nat.Coprime, Nat.pow_sub_one_gcd_pow_sub_one]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [show Nat.gcd a b = 0 by omega] at h; simp at h
  · have : 4 ≤ 2 ^ Nat.gcd a b :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hgt)
    omega

private lemma half_lt_prod_one_sub_inv_two_pow_iff {s : ℕ} (d : Fin s → ℕ) :
    (1 / 2 : ℝ) < ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ d i) ↔
      2 ^ (∑ i : Fin s, d i) < 2 * ∏ i : Fin s, (2 ^ d i - 1) := by
  have hprod : ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ d i) =
      ((∏ i : Fin s, (2 ^ d i - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (∑ i : Fin s, d i) := by
    calc ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ d i)
        = ∏ i : Fin s, (((2 ^ d i - 1 : ℕ) : ℝ) / (2 : ℝ) ^ d i) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat,
              Nat.cast_one, sub_div, div_self (pow_ne_zero _ two_ne_zero)]
      _ = ((∏ i : Fin s, (2 ^ d i - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (∑ i : Fin s, d i) := by
            rw [Finset.prod_div_distrib, Nat.cast_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, lt_div_iff₀ (pow_pos (by positivity) _)]
  have hcast : (2 : ℝ) ^ (∑ i : Fin s, d i) < 2 * ((∏ i : Fin s, (2 ^ d i - 1) : ℕ) : ℝ) ↔
      2 ^ (∑ i : Fin s, d i) < 2 * ∏ i : Fin s, (2 ^ d i - 1) := by exact_mod_cast Iff.rfl
  rw [← hcast]; constructor <;> intro h <;> linarith

private lemma exponent_pi_eq_lcm {s : ℕ} (G : Fin s → Type*) [∀ i, Monoid (G i)] :
    Monoid.exponent (∀ i : Fin s, G i) = Finset.univ.lcm fun i : Fin s ↦ Monoid.exponent (G i) := by
  classical
  apply Nat.dvd_antisymm
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro g; ext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact (Monoid.order_dvd_exponent (g i)).trans (Finset.dvd_lcm (Finset.mem_univ i))
  · refine Finset.lcm_dvd fun i _ ↦ Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ ?_
    simpa [Pi.pow_apply, Pi.mulSingle_eq_same] using
      congr_fun (Monoid.pow_exponent_eq_one (Pi.mulSingle i x)) i

private lemma exponent_units_quotient_eq_of_eq {K : Type*} [Field K] {f g : K[X]} (h : f = g) :
    Monoid.exponent (K[X] ⧸ Ideal.span {f})ˣ = Monoid.exponent (K[X] ⧸ Ideal.span {g})ˣ :=
  h ▸ rfl

/-! ### Universal order bounds for finite-field linear automorphisms -/

namespace PaperLib.LinearEquiv

/-- Every `α : V ≃ₗ[K] V` of a finite-dimensional positive-dimensional vector space over a finite
field `K` satisfies `orderOf α < Nat.card K ^ Module.finrank K V`. -/
theorem orderOf_lt_natCard_pow_finrank {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (hdim : 0 < _root_.Module.finrank K V) (α : V ≃ₗ[K] V) :
    orderOf α < Nat.card K ^ _root_.Module.finrank K V := by
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨s, P, exp, h⟩ := Module.End.exists_isPrimaryFrobeniusDecomp α.toLinearMap
  have hfin : _root_.Module.finrank K V = ∑ i : Fin s, exp i * (P i).natDegree := h.finrank_eq
  have hs_pos : 0 < s := by
    by_contra hs0; obtain rfl : s = 0 := by omega
    simp at hfin; omega
  rw [h.orderOf_eq_lcm_quotientXUnit α, hfin, ← Finset.prod_pow_eq_pow_sum]
  exact lt_of_le_of_lt
    (lcm_le_prod_of_pos fun i ↦ block_order_pos (h.irreducible i) (h.eval_zero_ne_zero α i) _)
    (prod_lt_prod_of_nonempty_nat hs_pos fun i ↦
      block_order_lt_pow (h.irreducible i) (h.eval_zero_ne_zero α i) (h.pos i))

/-- Every `α : V ≃ₗ[K] V` of a finite-dimensional vector space over a finite field `K` satisfies
`orderOf α ≤ Nat.card K ^ Module.finrank K V`. -/
theorem orderOf_le_natCard_pow_finrank {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (α : V ≃ₗ[K] V) :
    orderOf α ≤ Nat.card K ^ _root_.Module.finrank K V := by
  rcases Nat.eq_zero_or_pos (_root_.Module.finrank K V) with h0 | hpos
  · have : Subsingleton V := _root_.Module.finrank_zero_iff.mp h0
    rw [show α = 1 from _root_.LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _, orderOf_one, h0,
      pow_zero]
  · exact (orderOf_lt_natCard_pow_finrank hpos α).le

end PaperLib.LinearEquiv

/-! ### 2. Predicates for large-order primary Frobenius block types -/

namespace PaperLib.Module.End

section SingerCycle

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An endomorphism `φ : Module.End K V` is a *Singer cycle* if its primary Frobenius decomposition
consists of a single block `(P, 1)` where `P : K[X]` is primitive irreducible (which includes
`Finite K`). -/
@[expose] def IsSingerCycle (φ : _root_.Module.End K V) : Prop :=
  ∃ P : K[X], Polynomial.IsPrimitiveIrreducible P ∧ IsPrimaryFrobeniusDecomp φ ![P] ![1]

@[grind =] theorem isSingerCycle_def {φ : _root_.Module.End K V} :
    IsSingerCycle φ ↔
      ∃ P : K[X], Polynomial.IsPrimitiveIrreducible P ∧ IsPrimaryFrobeniusDecomp φ ![P] ![1] :=
  Iff.rfl

theorem isSingerCycle_iff {φ : _root_.Module.End K V} :
    IsSingerCycle φ ↔
      ∃ (P : Fin 1 → K[X]) (e : Fin 1 → ℕ),
        IsPrimaryFrobeniusDecomp φ P e ∧ e 0 = 1 ∧ Polynomial.IsPrimitiveIrreducible (P 0) := by
  refine ⟨fun ⟨P, hP, hdec⟩ ↦ ⟨![P], ![1], hdec, rfl, hP⟩, fun ⟨P, e, hdec, he0, hP0⟩ ↦ ?_⟩
  have hPeq : P = ![P 0] := funext fun i ↦ by fin_cases i; rfl
  have heeq : e = ![1] := funext fun i ↦ by fin_cases i; exact he0
  exact ⟨P 0, hP0, hPeq ▸ heeq ▸ hdec⟩

/-- Being a Singer cycle is invariant under `K`-linear conjugation. -/
@[simp] theorem isSingerCycle_conj_iff {W : Type*} [AddCommGroup W] [Module K W]
    (E : V ≃ₗ[K] W) (φ : _root_.Module.End K V) :
    IsSingerCycle (E.conj φ) ↔ IsSingerCycle φ := by
  simp only [isSingerCycle_def, isPrimaryFrobeniusDecomp_conj_iff]

/-- Characterization of `PaperLib.Module.End.IsSingerCycle` in terms of any primary Frobenius
decomposition `(P, e)`. -/
theorem IsPrimaryFrobeniusDecomp.isSingerCycle_iff {φ : _root_.Module.End K V} {s : ℕ}
    {P : Fin s → K[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e) :
    IsSingerCycle φ ↔ s = 1 ∧ ∀ i : Fin s, e i = 1 ∧ Polynomial.IsPrimitiveIrreducible (P i) := by
  constructor
  · rintro ⟨Q, hQ, hdec⟩
    obtain ⟨σ, hPσ, heσ⟩ := h.exists_perm_equiv hdec
    have hs : s = 1 := by simpa using Fintype.card_congr σ
    refine ⟨hs, fun i ↦ ?_⟩
    have hσ0 : σ i = 0 := Subsingleton.elim _ _
    have hPi : P i = Q := by simpa [hσ0] using (hPσ i).symm
    exact ⟨by simpa [hσ0] using (heσ i).symm, hPi ▸ hQ⟩
  · rintro ⟨rfl, hall⟩
    exact PaperLib.Module.End.isSingerCycle_iff.mpr ⟨P, e, h, (hall 0).1, (hall 0).2⟩

/-- Every Singer cycle acts on a positive-dimensional vector space. -/
theorem IsSingerCycle.finrank_pos {φ : _root_.Module.End K V} (h : IsSingerCycle φ) :
    0 < _root_.Module.finrank K V := by
  obtain ⟨P, hP, hdec⟩ := h; rw [hdec.finrank_eq]; simpa using hP.irreducible.natDegree_pos

/-- A Singer cycle `α : V ≃ₗ[K] V` has multiplicative order
`Nat.card K ^ Module.finrank K V - 1`. -/
theorem IsSingerCycle.orderOf_eq {α : V ≃ₗ[K] V} (h : IsSingerCycle α.toLinearMap) :
    orderOf α = Nat.card K ^ _root_.Module.finrank K V - 1 := by
  obtain ⟨P, hP, hdec⟩ := h
  have : Finite K := hP.finite
  obtain ⟨p, _⟩ := CharP.exists K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hfin : _root_.Module.finrank K V = P.natDegree := by simpa using hdec.finrank_eq
  rw [hdec.orderOf_eq_lcm_quotientXUnit α, Finset.univ_unique, Finset.lcm_singleton,
    Fin.default_eq_zero, normalize_eq, hfin]
  change orderOf (Polynomial.quotientXUnit P 1 _) * p ^ Nat.clog p 1 = _
  rw [Nat.clog_one_right, pow_zero, mul_one]; exact hP.orderOf_quotientXUnit_one

/-- A Singer cycle `α : V ≃ₗ[ZMod p] V` has order `p ^ Module.finrank (ZMod p) V - 1`. -/
theorem IsSingerCycle.orderOf_eq_zmod {p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] {α : W ≃ₗ[ZMod p] W} (h : IsSingerCycle α.toLinearMap) :
    orderOf α = p ^ _root_.Module.finrank (ZMod p) W - 1 := by
  simpa [Nat.card_zmod] using h.orderOf_eq

/-- The companion matrix endomorphism of a primitive irreducible polynomial is a Singer cycle. -/
theorem isSingerCycle_companion {P : K[X]} (hP : Polynomial.IsPrimitiveIrreducible P) :
    IsSingerCycle (Matrix.mulVecLin (Matrix.companion P.natDegree P)) := by
  refine ⟨P, hP, ?_⟩
  have h1 := isPrimaryFrobeniusDecomp_companion hP.monic hP.irreducible Nat.zero_lt_one
  rwa [pow_one] at h1

end SingerCycle

section ZModLargeOrderBlocks

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- An endomorphism `φ : Module.End (ZMod p) V` has a *primitive linear squared block* if `p > 2`
and its primary Frobenius decomposition consists of a single block `(X - C a, 2)` where
`a : ZMod p` is a nonzero generator of `(ZMod p)ˣ` (`orderOf a = p - 1`). -/
@[expose] def IsPrimitiveLinearSqBlock (φ : _root_.Module.End (ZMod p) V) : Prop :=
  2 < p ∧ ∃ a : ZMod p, a ≠ 0 ∧ orderOf a = p - 1 ∧ IsPrimaryFrobeniusDecomp φ ![X - C a] ![2]

@[grind =] theorem isPrimitiveLinearSqBlock_def {φ : _root_.Module.End (ZMod p) V} :
    IsPrimitiveLinearSqBlock φ ↔
      2 < p ∧ ∃ a : ZMod p, a ≠ 0 ∧ orderOf a = p - 1 ∧
        IsPrimaryFrobeniusDecomp φ ![X - C a] ![2] := Iff.rfl

theorem isPrimitiveLinearSqBlock_iff {φ : _root_.Module.End (ZMod p) V} :
    IsPrimitiveLinearSqBlock φ ↔
      2 < p ∧ ∃ (P : Fin 1 → (ZMod p)[X]) (e : Fin 1 → ℕ),
        IsPrimaryFrobeniusDecomp φ P e ∧ e 0 = 2 ∧
          ∃ a : ZMod p, a ≠ 0 ∧ orderOf a = p - 1 ∧ P 0 = X - C a := by
  refine ⟨fun ⟨hp2, a, ha0, haord, hdec⟩ ↦ ⟨hp2, ![X - C a], ![2], hdec, rfl, a, ha0, haord, rfl⟩,
    fun ⟨hp2, P, e, hdec, he0, a, ha0, haord, hP0⟩ ↦ ?_⟩
  have hPeq : P = ![X - C a] := funext fun i ↦ by fin_cases i; exact hP0
  have heeq : e = ![2] := funext fun i ↦ by fin_cases i; exact he0
  exact ⟨hp2, a, ha0, haord, hPeq ▸ heeq ▸ hdec⟩

/-- Being a primitive linear squared block is invariant under `(ZMod p)`-linear conjugation. -/
@[simp] theorem isPrimitiveLinearSqBlock_conj_iff {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (E : V ≃ₗ[ZMod p] W) (φ : _root_.Module.End (ZMod p) V) :
    IsPrimitiveLinearSqBlock (E.conj φ) ↔ IsPrimitiveLinearSqBlock φ := by
  simp only [isPrimitiveLinearSqBlock_def, isPrimaryFrobeniusDecomp_conj_iff]

/-- Characterization of `PaperLib.Module.End.IsPrimitiveLinearSqBlock` in terms of any primary
Frobenius decomposition `(P, e)`. -/
theorem IsPrimaryFrobeniusDecomp.isPrimitiveLinearSqBlock_iff {φ : _root_.Module.End (ZMod p) V}
    {s : ℕ} {P : Fin s → (ZMod p)[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e) :
    IsPrimitiveLinearSqBlock φ ↔
      2 < p ∧ s = 1 ∧ ∀ i : Fin s, e i = 2 ∧
        ∃ a : ZMod p, a ≠ 0 ∧ orderOf a = p - 1 ∧ P i = X - C a := by
  constructor
  · rintro ⟨hp2, a, ha0, haord, hdec⟩
    obtain ⟨σ, hPσ, heσ⟩ := h.exists_perm_equiv hdec
    refine ⟨hp2, by simpa using Fintype.card_congr σ, fun i ↦ ?_⟩
    have hσ0 : σ i = 0 := Subsingleton.elim _ _
    exact ⟨by simpa [hσ0] using (heσ i).symm, a, ha0, haord, by simpa [hσ0] using (hPσ i).symm⟩
  · rintro ⟨hp2, rfl, hall⟩
    exact PaperLib.Module.End.isPrimitiveLinearSqBlock_iff.mpr
      ⟨hp2, P, e, h, (hall 0).1, (hall 0).2⟩

/-- A space carrying a primitive linear squared block has dimension `2`. -/
theorem IsPrimitiveLinearSqBlock.finrank_eq {φ : _root_.Module.End (ZMod p) V}
    (h : IsPrimitiveLinearSqBlock φ) : _root_.Module.finrank (ZMod p) V = 2 := by
  obtain ⟨_, a, _, _, hdec⟩ := h; rw [hdec.finrank_eq]; simp

/-- A linear automorphism with a primitive linear squared block has order `p * (p - 1)`. -/
theorem IsPrimitiveLinearSqBlock.orderOf_eq {α : V ≃ₗ[ZMod p] V}
    (h : IsPrimitiveLinearSqBlock α.toLinearMap) : orderOf α = p * (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, a, _, haord, hdec⟩ := h
  rw [hdec.orderOf_eq_lcm_quotientXUnit α, Finset.univ_unique, Finset.lcm_singleton,
    Fin.default_eq_zero, normalize_eq,
    Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root (hdec.irreducible 0)
      (hdec.eval_zero_ne_zero α 0) (by simp : _root_.Polynomial.aeval a (![X - C a] 0) = 0),
    haord, Matrix.cons_val_zero, Nat.clog_two hp.two_le, pow_one, mul_comm]

/-- An endomorphism `φ : Module.End (ZMod p) V` is a *large coprime Singer product* if `p = 2` and
its primary Frobenius blocks are primitive irreducible polynomials `P i` with exponent `1`, degrees
`1 < (P i).natDegree` that are pairwise coprime, and
`(1 / 2 : ℝ) < ∏ i, (1 - 1 / (2 : ℝ) ^ (P i).natDegree)`. -/
@[expose] def IsLargeCoprimeSingerProduct (φ : _root_.Module.End (ZMod p) V) : Prop :=
  p = 2 ∧ ∃ (s : ℕ) (P : Fin s → (ZMod p)[X]),
    IsPrimaryFrobeniusDecomp φ P (fun _ ↦ 1) ∧
    (∀ i, Polynomial.IsPrimitiveIrreducible (P i) ∧ 1 < (P i).natDegree) ∧
    (∀ i j, i ≠ j → Nat.Coprime (P i).natDegree (P j).natDegree) ∧
    (1 / 2 : ℝ) < ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ (P i).natDegree)

@[grind =] theorem isLargeCoprimeSingerProduct_def {φ : _root_.Module.End (ZMod p) V} :
    IsLargeCoprimeSingerProduct φ ↔
      p = 2 ∧ ∃ (s : ℕ) (P : Fin s → (ZMod p)[X]),
        IsPrimaryFrobeniusDecomp φ P (fun _ ↦ 1) ∧
        (∀ i, Polynomial.IsPrimitiveIrreducible (P i) ∧ 1 < (P i).natDegree) ∧
        (∀ i j, i ≠ j → Nat.Coprime (P i).natDegree (P j).natDegree) ∧
        (1 / 2 : ℝ) < ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ (P i).natDegree) := Iff.rfl

/-- Being a large coprime Singer product is invariant under `(ZMod p)`-linear conjugation. -/
@[simp] theorem isLargeCoprimeSingerProduct_conj_iff {W : Type*} [AddCommGroup W]
    [Module (ZMod p) W] (E : V ≃ₗ[ZMod p] W) (φ : _root_.Module.End (ZMod p) V) :
    IsLargeCoprimeSingerProduct (E.conj φ) ↔ IsLargeCoprimeSingerProduct φ := by
  simp only [isLargeCoprimeSingerProduct_def, isPrimaryFrobeniusDecomp_conj_iff]

/-- Characterization of `PaperLib.Module.End.IsLargeCoprimeSingerProduct` in terms of any primary
Frobenius decomposition `(P, e)`. -/
theorem IsPrimaryFrobeniusDecomp.isLargeCoprimeSingerProduct_iff {φ : _root_.Module.End (ZMod p) V}
    {s : ℕ} {P : Fin s → (ZMod p)[X]} {e : Fin s → ℕ} (h : IsPrimaryFrobeniusDecomp φ P e) :
    IsLargeCoprimeSingerProduct φ ↔
      p = 2 ∧ (∀ i, e i = 1 ∧ Polynomial.IsPrimitiveIrreducible (P i) ∧ 1 < (P i).natDegree) ∧
        (∀ i j, i ≠ j → Nat.Coprime (P i).natDegree (P j).natDegree) ∧
        (1 / 2 : ℝ) < ∏ i : Fin s, (1 - 1 / (2 : ℝ) ^ (P i).natDegree) := by
  constructor
  · rintro ⟨hp2, s', P', hdec', hprim', hcop', hprod'⟩
    obtain ⟨σ, hPσ, heσ⟩ := h.exists_perm_equiv hdec'
    refine ⟨hp2, fun i ↦ ⟨(heσ i).symm, (hPσ i) ▸ (hprim' (σ i)).1, (hPσ i) ▸ (hprim' (σ i)).2⟩,
      fun i j hij ↦ by rw [← hPσ i, ← hPσ j]; exact hcop' (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    rwa [Fintype.prod_equiv σ _ (fun j ↦ (1 : ℝ) - 1 / (2 : ℝ) ^ (P' j).natDegree)
      fun i ↦ by rw [hPσ i]]
  · rintro ⟨hp2, hall, hcop, hprod⟩
    exact ⟨hp2, s, P, (funext fun i ↦ (hall i).1 : e = fun _ ↦ 1) ▸ h, fun i ↦ (hall i).2,
      hcop, hprod⟩

/-- In a large coprime Singer product, the primary block polynomials `P i` are pairwise distinct. -/
theorem IsLargeCoprimeSingerProduct.injective_of_decomp {φ : _root_.Module.End (ZMod p) V} {s : ℕ}
    {P : Fin s → (ZMod p)[X]} {e : Fin s → ℕ}
    (h : IsPrimaryFrobeniusDecomp φ P e) (hl : IsLargeCoprimeSingerProduct φ) :
    Function.Injective P := by
  obtain ⟨_, hall, hcop, _⟩ := h.isLargeCoprimeSingerProduct_iff.mp hl
  intro i j hPij; by_contra hij
  have hc := hcop i j hij; rw [hPij, Nat.coprime_self] at hc; have := (hall j).2.2; omega

/-- For a large coprime Singer product `α` with primary Frobenius decomposition `(P, e)`,
`orderOf α = ∏ i, (2 ^ (P i).natDegree - 1)`. -/
theorem IsLargeCoprimeSingerProduct.orderOf_eq_of_decomp {α : V ≃ₗ[ZMod p] V} {s : ℕ}
    {P : Fin s → (ZMod p)[X]} {e : Fin s → ℕ}
    (h : IsPrimaryFrobeniusDecomp α.toLinearMap P e)
    (hl : IsLargeCoprimeSingerProduct α.toLinearMap) :
    orderOf α = ∏ i : Fin s, (2 ^ (P i).natDegree - 1) := by
  obtain ⟨rfl, hall, hcop, _⟩ := h.isLargeCoprimeSingerProduct_iff.mp hl
  rw [h.orderOf_eq_lcm_quotientXUnit α, Finset.lcm_congr rfl fun i _ ↦ (by
    rw [(hall i).1, Nat.clog_one_right, pow_zero, mul_one]
    simpa [Nat.card_zmod] using (hall i).2.1.orderOf_quotientXUnit_one :
    orderOf (Polynomial.quotientXUnit (P i) 1 (h.eval_zero_ne_zero α i)) * 2 ^ Nat.clog 2 (e i) =
      2 ^ (P i).natDegree - 1)]
  exact Finset.lcm_eq_prod fun i _ j _ hij ↦ two_pow_sub_one_coprime_iff.mpr (hcop i j hij)

end ZModLargeOrderBlocks

end PaperLib.Module.End

/-! ### 3. Classification of large-order linear automorphisms over `ZMod p` -/

namespace PaperLib.LinearEquiv

private lemma eq_X_sub_C_neg_coeff_zero {p : ℕ} [Fact p.Prime]
    {P : (ZMod p)[X]} (hPm : P.Monic) (hdeg1 : P.natDegree = 1) : P = X - C (-P.coeff 0) := by
  have hlin := _root_.Polynomial.eq_X_add_C_of_degree_le_one
    (_root_.Polynomial.degree_le_of_natDegree_le hdeg1.le)
  have hc1 : P.coeff 1 = 1 := by
    have := hPm.leadingCoeff; rwa [_root_.Polynomial.leadingCoeff, hdeg1] at this
  rw [hc1, map_one, one_mul] at hlin
  calc P = X + C (P.coeff 0) := hlin
    _ = X - C (-P.coeff 0) := by rw [map_neg, sub_neg_eq_add]

private lemma isLargeCoprimeSingerProduct_of_char_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {α : V ≃ₗ[ZMod 2] V}
    {s : ℕ} {P : Fin s → (ZMod 2)[X]} {exp a b : Fin s → ℕ}
    (h : Module.End.IsPrimaryFrobeniusDecomp α.toLinearMap P exp)
    (hgt : 2 ^ _root_.Module.finrank (ZMod 2) V < 2 * orderOf α)
    (hord_lcm : orderOf α = Finset.univ.lcm a)
    (ha_pos : ∀ i, 0 < a i) (hab_le : ∀ i, a i ≤ b i)
    (hb_prod : ∏ i : Fin s, b i = 2 ^ _root_.Module.finrank (ZMod 2) V)
    (hprim : ∀ i : Fin s, Polynomial.IsPrimitiveIrreducible (P i))
    (ha_eq : ∀ i : Fin s, a i = (2 ^ (P i).natDegree - 1) * 2 ^ Nat.clog 2 (exp i))
    (hb_eq : ∀ i : Fin s, b i = 2 ^ (exp i * (P i).natDegree))
    (hno_half : ∀ i : Fin s, ¬ (2 * a i ≤ b i)) :
    Module.End.IsLargeCoprimeSingerProduct α.toLinearMap := by
  have hexp1 : ∀ i : Fin s, exp i = 1 := fun i ↦ by
    by_contra hne; have he2 : 2 ≤ exp i := by have := h.pos i; omega
    apply hno_half i
    have hclog : Nat.clog 2 (exp i) ≤ exp i - 1 := Nat.clog_le_pred le_rfl (h.pos i)
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (h.irreducible i).natDegree_pos.ne') with
      hd_eq | hd2
    · rw [ha_eq i, hb_eq i, ← hd_eq, pow_one, mul_one, show 2 - 1 = 1 by decide, one_mul,
        ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · rw [ha_eq i, hb_eq i]
      calc 2 * ((2 ^ (P i).natDegree - 1) * 2 ^ Nat.clog 2 (exp i))
          ≤ 2 * (2 ^ (P i).natDegree * 2 ^ (exp i - 1)) := Nat.mul_le_mul_left 2
              (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hclog))
        _ = 2 ^ ((P i).natDegree + exp i) := by
              rw [show (P i).natDegree + exp i = 1 + (P i).natDegree + (exp i - 1) by omega,
                pow_add, pow_add, pow_one, mul_assoc]
        _ ≤ 2 ^ (exp i * (P i).natDegree) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hdeg_gt1 : ∀ i : Fin s, 1 < (P i).natDegree := fun i ↦ by
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (h.irreducible i).natDegree_pos.ne') with
      hd_eq | hd2
    · exact absurd (by simp [ha_eq i, hb_eq i, hexp1 i, ← hd_eq]) (hno_half i)
    · exact hd2
  have hcop : ∀ i j : Fin s, i ≠ j → Nat.Coprime (P i).natDegree (P j).natDegree := by
    intro i j hij; by_contra hnc
    have hg2 : 2 ≤ Nat.gcd (P i).natDegree (P j).natDegree := by
      have := Nat.gcd_pos_of_pos_left (P j).natDegree (h.irreducible i).natDegree_pos
      have : Nat.gcd (P i).natDegree (P j).natDegree ≠ 1 := hnc
      omega
    set g := 2 ^ Nat.gcd (P i).natDegree (P j).natDegree - 1
    have hg_ge2 : 2 ≤ g := by
      have := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hg2); omega
    have hgcd_eq : g = Nat.gcd (a i) (a j) := by
      rw [show a i = 2 ^ (P i).natDegree - 1 by simp [ha_eq i, hexp1 i],
        show a j = 2 ^ (P j).natDegree - 1 by simp [ha_eq j, hexp1 j],
        Nat.pow_sub_one_gcd_pow_sub_one]
    have hle : 2 * orderOf α ≤ 2 ^ _root_.Module.finrank (ZMod 2) V :=
      calc 2 * orderOf α = 2 * Finset.univ.lcm a := by rw [hord_lcm]
        _ ≤ g * Finset.univ.lcm a := Nat.mul_le_mul_right _ hg_ge2
        _ ≤ ∏ k : Fin s, a k := mul_lcm_le_prod_of_dvd_of_ne ha_pos hij
            (hgcd_eq ▸ Nat.gcd_dvd_left _ _) (hgcd_eq ▸ Nat.gcd_dvd_right _ _)
        _ ≤ ∏ k : Fin s, b k := Finset.prod_le_prod fun k _ ↦ hab_le k
        _ = 2 ^ _root_.Module.finrank (ZMod 2) V := hb_prod
    omega
  rw [h.isLargeCoprimeSingerProduct_iff]
  refine ⟨rfl, fun i ↦ ⟨hexp1 i, hprim i, hdeg_gt1 i⟩, hcop, ?_⟩
  rw [half_lt_prod_one_sub_inv_two_pow_iff,
    show ∑ i : Fin s, (P i).natDegree = _root_.Module.finrank (ZMod 2) V by
      rw [h.finrank_eq]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hexp1 i, one_mul]]
  have hord_prod : orderOf α = ∏ i : Fin s, (2 ^ (P i).natDegree - 1) := by
    rw [hord_lcm, Finset.lcm_congr rfl fun i _ ↦ (by simp [ha_eq i, hexp1 i] :
      a i = 2 ^ (P i).natDegree - 1)]
    exact Finset.lcm_eq_prod fun i _ j _ hij ↦ two_pow_sub_one_coprime_iff.mpr (hcop i j hij)
  rwa [← hord_prod]

/-- **Classification of large-order linear automorphisms over `ZMod p`**: for a prime `p`, a
finite-dimensional vector space `V` over `ZMod p` with `0 < Module.finrank (ZMod p) V`, and
`α : V ≃ₗ[ZMod p] V`, we have `p ^ Module.finrank (ZMod p) V < 2 * orderOf α` if and only if
either `2 < p` and `α` is a Singer cycle, `α` has a single primitive linear squared block
(`2 < p`, `n = 2`), or `α` is a large coprime Singer product over `ZMod 2`. -/
theorem two_mul_orderOf_gt_pow_finrank_iff {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hdim : 0 < _root_.Module.finrank (ZMod p) V) (α : V ≃ₗ[ZMod p] V) :
    p ^ _root_.Module.finrank (ZMod p) V < 2 * orderOf α ↔
      (2 < p ∧ Module.End.IsSingerCycle α.toLinearMap) ∨
      Module.End.IsPrimitiveLinearSqBlock α.toLinearMap ∨
      Module.End.IsLargeCoprimeSingerProduct α.toLinearMap := by
  have hp : p.Prime := Fact.out
  obtain ⟨s, P, exp, h⟩ := Module.End.exists_isPrimaryFrobeniusDecomp α.toLinearMap
  have hfin : _root_.Module.finrank (ZMod p) V = ∑ i : Fin s, exp i * (P i).natDegree :=
    h.finrank_eq
  have hord_lcm := h.orderOf_eq_lcm_quotientXUnit α
  set a : Fin s → ℕ := fun i ↦
    orderOf (Polynomial.quotientXUnit (P i) 1 (h.eval_zero_ne_zero α i)) * p ^ Nat.clog p (exp i)
  set b : Fin s → ℕ := fun i ↦ p ^ (exp i * (P i).natDegree)
  have ha_pos : ∀ i, 0 < a i := fun i ↦
    block_order_pos (h.irreducible i) (h.eval_zero_ne_zero α i) (exp i)
  have hab_lt : ∀ i, a i < b i := fun i ↦ by
    simpa [a, b, Nat.card_zmod] using
      block_order_lt_pow (h.irreducible i) (h.eval_zero_ne_zero α i) (h.pos i)
  have hb_prod : ∏ i : Fin s, b i = p ^ _root_.Module.finrank (ZMod p) V := by
    rw [hfin, ← Finset.prod_pow_eq_pow_sum]
  constructor
  · intro hgt
    have hs_pos : 0 < s := by
      by_contra hs0; obtain rfl : s = 0 := by omega
      simp at hfin; omega
    have hno_half : ∀ i : Fin s, ¬ (2 * a i ≤ b i) := fun i hi ↦ by
      have hle : 2 * orderOf α ≤ p ^ _root_.Module.finrank (ZMod p) V :=
        calc 2 * orderOf α = 2 * Finset.univ.lcm a := by rw [hord_lcm]
          _ ≤ 2 * ∏ k : Fin s, a k := Nat.mul_le_mul_left 2 (lcm_le_prod_of_pos ha_pos)
          _ ≤ ∏ k : Fin s, b k := two_mul_prod_le_prod (fun k ↦ (hab_lt k).le) hi
          _ = p ^ _root_.Module.finrank (ZMod p) V := hb_prod
      omega
    have hprim : ∀ i : Fin s, Polynomial.IsPrimitiveIrreducible (P i) := fun i ↦ by
      refine ⟨inferInstance, h.monic i, h.irreducible i, h.eval_zero_ne_zero α i, ?_⟩
      rw [Nat.card_zmod]
      set m := orderOf (Polynomial.quotientXUnit (P i) 1 (h.eval_zero_ne_zero α i))
      rcases (by simpa [Nat.card_zmod] using
          Polynomial.orderOf_quotientXUnit_one_dvd (h.irreducible i) (h.eval_zero_ne_zero α i) :
          m ∣ p ^ (P i).natDegree - 1) with ⟨q, hq⟩
      have hpow2 : 2 ≤ p ^ (P i).natDegree :=
        le_trans hp.two_le (Nat.le_self_pow (h.irreducible i).natDegree_pos.ne' p)
      have hq_pos : 1 ≤ q := by
        by_contra hq0; obtain rfl : q = 0 := by omega
        rw [mul_zero] at hq; omega
      rcases eq_or_lt_of_le hq_pos with rfl | hq2
      · rw [mul_one] at hq; exact hq.symm
      · exfalso; apply hno_half i
        have h2m : 2 * m ≤ p ^ (P i).natDegree - 1 := by
          rw [hq, mul_comm 2 m]; exact Nat.mul_le_mul_left m hq2
        calc 2 * a i = (2 * m) * p ^ Nat.clog p (exp i) := by rw [mul_assoc]
          _ ≤ (p ^ (P i).natDegree - 1) * p ^ (exp i - 1) :=
              Nat.mul_le_mul h2m (Nat.pow_clog_le_pow_pred hp.two_le (h.pos i))
          _ ≤ p ^ (P i).natDegree * p ^ (exp i - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = p ^ ((P i).natDegree + (exp i - 1)) := (pow_add _ _ _).symm
          _ ≤ b i := Nat.pow_le_pow_right hp.pos
              (add_pred_le_mul (h.pos i) (h.irreducible i).natDegree_pos)
    have ha_eq : ∀ i : Fin s, a i = (p ^ (P i).natDegree - 1) * p ^ Nat.clog p (exp i) := fun i ↦ by
      simp only [a]
      rw [show orderOf (Polynomial.quotientXUnit (P i) 1 (h.eval_zero_ne_zero α i)) =
        p ^ (P i).natDegree - 1 by simpa [Nat.card_zmod] using (hprim i).orderOf_quotientXUnit_one]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact Or.inr (Or.inr (isLargeCoprimeSingerProduct_of_char_two h hgt hord_lcm ha_pos
        (fun i ↦ (hab_lt i).le) hb_prod hprim ha_eq (fun _ ↦ rfl) hno_half))
    · have hp2 : 2 < p := by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega
      have hs1 : s = 1 := by
        by_contra hs_ne
        let i0 : Fin s := ⟨0, by omega⟩; let i1 : Fin s := ⟨1, by omega⟩
        have h2dvd : ∀ k : Fin s, 2 ∣ a k := fun k ↦ by
          rw [ha_eq k]; rcases hodd.pow (n := (P k).natDegree) with ⟨t, ht⟩
          exact dvd_mul_of_dvd_left ⟨t, by omega⟩ _
        have hle : 2 * orderOf α ≤ p ^ _root_.Module.finrank (ZMod p) V :=
          calc 2 * orderOf α = 2 * Finset.univ.lcm a := by rw [hord_lcm]
            _ ≤ ∏ k : Fin s, a k := mul_lcm_le_prod_of_dvd_of_ne ha_pos
                (fun heq ↦ by simp [i0, i1] at heq) (h2dvd i0) (h2dvd i1)
            _ ≤ ∏ k : Fin s, b k := Finset.prod_le_prod fun k _ ↦ (hab_lt k).le
            _ = p ^ _root_.Module.finrank (ZMod p) V := hb_prod
        omega
      subst hs1
      have ha0_gt : b 0 < 2 * a 0 := by
        rwa [show orderOf α = a 0 by rw [hord_lcm]; simp,
          show p ^ _root_.Module.finrank (ZMod p) V = b 0 by rw [← hb_prod]; simp] at hgt
      set d := (P 0).natDegree; set e := exp 0
      have hd1 : 1 ≤ d := (h.irreducible 0).natDegree_pos; have he1 : 1 ≤ e := h.pos 0
      rcases (show e = 1 ∨ e = 2 ∨ 3 ≤ e by omega) with he_eq | he_eq | he3
      · left; refine ⟨hp2, h.isSingerCycle_iff.mpr ⟨rfl, fun i ↦ ?_⟩⟩
        have hi : i = 0 := Subsingleton.elim _ _; exact ⟨hi ▸ he_eq, hi ▸ hprim 0⟩
      · have hd_eq1 : d = 1 := by
          by_contra hd_ne
          have hle : 2 * a 0 ≤ b 0 := by
            rw [ha_eq 0, show exp 0 = 2 from he_eq, Nat.clog_two hp.two_le, pow_one]
            calc 2 * ((p ^ d - 1) * p)
                ≤ p * (p ^ d * p) := Nat.mul_le_mul hp2.le (Nat.mul_le_mul_right p (Nat.sub_le _ _))
              _ = p ^ (d + 2) := by rw [pow_add, pow_two]; ring
              _ ≤ p ^ (2 * d) := Nat.pow_le_pow_right hp.pos (by omega)
              _ = b 0 := by simp [b, show exp 0 = 2 from he_eq, d]
          omega
        right; left; rw [h.isPrimitiveLinearSqBlock_iff]
        have hP0eq : P 0 = X - C (-(P 0).coeff 0) := eq_X_sub_C_neg_coeff_zero (h.monic 0) hd_eq1
        refine ⟨hp2, rfl, fun i ↦ ⟨(Subsingleton.elim i 0) ▸ he_eq, -(P 0).coeff 0,
          by rw [neg_ne_zero, _root_.Polynomial.coeff_zero_eq_eval_zero]
             exact h.eval_zero_ne_zero α 0,
          ?_, (Subsingleton.elim i 0) ▸ hP0eq⟩⟩
        rw [← Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root (h.irreducible 0)
          (h.eval_zero_ne_zero α 0) (by rw [hP0eq]; simp)]
        simpa [Nat.card_zmod, d, hd_eq1] using (hprim 0).orderOf_quotientXUnit_one
      · exfalso
        have hclog : Nat.clog p e ≤ e - 2 :=
          (Nat.clog_le_sub_two_iff hp.two_le (by omega)).mpr (Or.inr ⟨hp2, he3⟩)
        have hle : 2 * a 0 ≤ b 0 := by
          rw [ha_eq 0]
          calc 2 * ((p ^ d - 1) * p ^ Nat.clog p e)
              ≤ p * (p ^ d * p ^ (e - 2)) := Nat.mul_le_mul hp2.le
                (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right hp.pos hclog))
            _ = p ^ (d + (e - 2) + 1) := by rw [pow_add, pow_add, pow_one]; ring
            _ ≤ p ^ (e * d) := Nat.pow_le_pow_right hp.pos
                (by have := add_pred_le_mul he1 hd1; omega)
        omega
  · rintro (⟨hp2, hS⟩ | hSq | hProd)
    · rw [hS.orderOf_eq_zmod]
      have : 3 ≤ p ^ _root_.Module.finrank (ZMod p) V := le_trans hp2 (Nat.le_self_pow hdim.ne' p)
      omega
    · rw [hSq.finrank_eq, hSq.orderOf_eq]; have hp2 : 2 < p := hSq.1
      calc p ^ 2 = p * p := sq p
        _ < p * (2 * (p - 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        _ = 2 * (p * (p - 1)) := by ring
    · obtain ⟨rfl, hall, _, hprod⟩ := h.isLargeCoprimeSingerProduct_iff.mp hProd
      rw [hProd.orderOf_eq_of_decomp h,
        show _root_.Module.finrank (ZMod 2) V = ∑ i : Fin s, (P i).natDegree by
          rw [hfin]; exact Finset.sum_congr rfl fun i _ ↦ by rw [(hall i).1, one_mul]]
      exact (half_lt_prod_one_sub_inv_two_pow_iff (fun i ↦ (P i).natDegree)).mp hprod

/-- If `p ^ Module.finrank (ZMod p) V < 2 * orderOf α`, then the primary block polynomials `P i`
of any primary Frobenius decomposition of `α` are pairwise distinct. -/
theorem injective_poly_of_two_mul_orderOf_gt {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hdim : 0 < _root_.Module.finrank (ZMod p) V) {α : V ≃ₗ[ZMod p] V}
    (hgt : p ^ _root_.Module.finrank (ZMod p) V < 2 * orderOf α) {s : ℕ} {P : Fin s → (ZMod p)[X]}
    {e : Fin s → ℕ} (h : Module.End.IsPrimaryFrobeniusDecomp α.toLinearMap P e) :
    Function.Injective P := by
  rcases (two_mul_orderOf_gt_pow_finrank_iff hdim α).mp hgt with ⟨_, hS⟩ | hSq | hProd
  · obtain ⟨rfl, _⟩ := h.isSingerCycle_iff.mp hS; exact fun i j _ ↦ Subsingleton.elim i j
  · obtain ⟨_, rfl, _⟩ := h.isPrimitiveLinearSqBlock_iff.mp hSq
    exact fun i j _ ↦ Subsingleton.elim i j
  · exact hProd.injective_of_decomp h

/-- If `p ^ Module.finrank (ZMod p) V < 2 * orderOf α` with `0 < Module.finrank (ZMod p) V`, then
`α` has no nonzero fixed points (`LinearMap.ker (α.toLinearMap - LinearMap.id) = ⊥`). -/
theorem ker_sub_id_eq_bot_of_two_mul_orderOf_gt {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hdim : 0 < _root_.Module.finrank (ZMod p) V) {α : V ≃ₗ[ZMod p] V}
    (hgt : p ^ _root_.Module.finrank (ZMod p) V < 2 * orderOf α) :
    LinearMap.ker (α.toLinearMap - LinearMap.id) = ⊥ := by
  obtain ⟨s, P, e, h⟩ := Module.End.exists_isPrimaryFrobeniusDecomp α.toLinearMap
  have hdegX1 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_sub_C (1 : ZMod p)
  have hno1 : ∀ i : Fin s, P i ≠ X - 1 := by
    rcases (two_mul_orderOf_gt_pow_finrank_iff hdim α).mp hgt with ⟨hp2, hS⟩ | hSq | hProd
    · obtain ⟨rfl, hall⟩ := h.isSingerCycle_iff.mp hS; intro i hP1
      have hord := (hall i).2.orderOf_quotientXUnit_one
      have hord1 : orderOf (Polynomial.quotientXUnit (P i) 1 (hall i).2.eval_zero_ne_zero) = 1 := by
        rw [Polynomial.orderOf_quotientXUnit_one_eq_orderOf_root (h.irreducible i) _
          (by rw [hP1]; simp : _root_.Polynomial.aeval (1 : ZMod p) (P i) = 0), orderOf_one]
      rw [hord1, Nat.card_zmod, hP1, hdegX1, pow_one] at hord; omega
    · obtain ⟨hp2, rfl, hall⟩ := h.isPrimitiveLinearSqBlock_iff.mp hSq
      intro i hP1; obtain ⟨_, a, _, haord, hPa⟩ := hall i
      have ha1 : a = 1 := by
        have hev := congr_arg (_root_.Polynomial.eval (1 : ZMod p)) (hPa.symm.trans hP1)
        simp [sub_eq_zero] at hev; exact hev.symm
      rw [ha1, orderOf_one] at haord; omega
    · obtain ⟨_, hall, _, _⟩ := h.isLargeCoprimeSingerProduct_iff.mp hProd
      intro i hP1; have := (hall i).2.2; rw [hP1, hdegX1] at this; omega
  rw [← Submodule.finrank_eq_zero, h.finrank_ker_sub_id]
  have : IsEmpty {i : Fin s // P i = X - 1} := ⟨fun ⟨i, hi⟩ ↦ hno1 i hi⟩
  simp

/-- If `p ^ Module.finrank (ZMod p) V < 2 * orderOf α` with `0 < Module.finrank (ZMod p) V`, then
the exponent of `Subgroup.centralizer {α}` in `V ≃ₗ[ZMod p] V` equals `orderOf α`. -/
theorem exponent_centralizer_eq_orderOf_of_two_mul_orderOf_gt {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hdim : 0 < _root_.Module.finrank (ZMod p) V) {α : V ≃ₗ[ZMod p] V}
    (hgt : p ^ _root_.Module.finrank (ZMod p) V < 2 * orderOf α) :
    Monoid.exponent (Subgroup.centralizer ({α} : Set (V ≃ₗ[ZMod p] V))) = orderOf α := by
  obtain ⟨s, P, e, h⟩ := Module.End.exists_isPrimaryFrobeniusDecomp α.toLinearMap
  have hinj := injective_poly_of_two_mul_orderOf_gt hdim hgt h
  rw [Monoid.exponent_eq_of_mulEquiv (h.autCentralizerMulEquiv α hinj), exponent_pi_eq_lcm]
  rcases (two_mul_orderOf_gt_pow_finrank_iff hdim α).mp hgt with ⟨_, hS⟩ | hSq | hProd
  · obtain ⟨rfl, hall⟩ := h.isSingerCycle_iff.mp hS
    rw [hS.orderOf_eq_zmod, Finset.univ_unique, Finset.lcm_singleton, Fin.default_eq_zero,
      normalize_eq,
      show _root_.Module.finrank (ZMod p) V = (P 0).natDegree by
        simpa [(hall 0).1] using h.finrank_eq,
      exponent_units_quotient_eq_of_eq (show P 0 ^ e 0 = P 0 by rw [(hall 0).1, pow_one])]
    simpa [Nat.card_zmod] using
      Polynomial.exponent_units_quotient_span_irreducible (h.irreducible 0)
  · obtain ⟨_, rfl, hall⟩ := h.isPrimitiveLinearSqBlock_iff.mp hSq
    obtain ⟨he0, a, _, _, hPa⟩ := hall 0
    rw [hSq.orderOf_eq, Finset.univ_unique, Finset.lcm_singleton, Fin.default_eq_zero, normalize_eq,
      exponent_units_quotient_eq_of_eq (show P 0 ^ e 0 = (X - C a) ^ 2 by rw [hPa, he0])]
    exact Polynomial.exponent_units_quotient_span_X_sub_C_sq_zmod a
  · obtain ⟨rfl, hall, hcop, _⟩ := h.isLargeCoprimeSingerProduct_iff.mp hProd
    rw [hProd.orderOf_eq_of_decomp h,
      Finset.lcm_congr rfl fun i _ ↦ (by
        rw [exponent_units_quotient_eq_of_eq (show P i ^ e i = P i by rw [(hall i).1, pow_one])]
        simpa [Nat.card_zmod] using
          Polynomial.exponent_units_quotient_span_irreducible (h.irreducible i) :
        Monoid.exponent ((ZMod 2)[X] ⧸ Ideal.span {P i ^ e i})ˣ = 2 ^ (P i).natDegree - 1)]
    exact Finset.lcm_eq_prod fun i _ j _ hij ↦ two_pow_sub_one_coprime_iff.mpr (hcop i j hij)

end PaperLib.LinearEquiv

/-! ### Bridge to `MulAut G` on finite elementary abelian `p`-groups -/

namespace PaperLib.MulAut

private lemma natCard_and_finrank_pos_of_module_zmod {p : ℕ} [Fact p.Prime] {G : Type*}
    [CommGroup G] [Finite G] [Nontrivial G] [Module (ZMod p) (Additive G)] :
    Nat.card G = p ^ _root_.Module.finrank (ZMod p) (Additive G) ∧
      0 < _root_.Module.finrank (ZMod p) (Additive G) := by
  have hcard : Nat.card G = p ^ _root_.Module.finrank (ZMod p) (Additive G) := by
    rw [Nat.card_congr Additive.ofMul, _root_.Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  refine ⟨hcard, ?_⟩
  have : 1 < Nat.card G := Finite.one_lt_card
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_zero] at hcard; omega

/-- Every automorphism of a nontrivial finite elementary abelian `p`-group `G` (with `ZMod p`-space
structure on `Additive G`) has order strictly less than `Nat.card G`. -/
theorem orderOf_lt_natCard_of_module_zmod {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    [Finite G] [Nontrivial G] [Module (ZMod p) (Additive G)] (σ : _root_.MulAut G) :
    orderOf σ < Nat.card G := by
  obtain ⟨hcard, hdim⟩ := natCard_and_finrank_pos_of_module_zmod (p := p) (G := G)
  rw [← (TauCeti.mulAutEquivZModLinearEquiv p G).orderOf_eq σ, hcard]
  simpa [Nat.card_zmod] using
    LinearEquiv.orderOf_lt_natCard_pow_finrank hdim (TauCeti.mulAutEquivZModLinearEquiv p G σ)

/-- Classification of automorphisms `σ : MulAut G` of a nontrivial finite elementary abelian
`p`-group `G` with `Nat.card G < 2 * orderOf σ` via `TauCeti.mulAutEquivZModLinearEquiv`. -/
theorem two_mul_orderOf_gt_natCard_iff {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    [Finite G] [Nontrivial G] [Module (ZMod p) (Additive G)] (σ : _root_.MulAut G) :
    Nat.card G < 2 * orderOf σ ↔
      (2 < p ∧ Module.End.IsSingerCycle (TauCeti.mulAutEquivZModLinearEquiv p G σ).toLinearMap) ∨
      Module.End.IsPrimitiveLinearSqBlock
        (TauCeti.mulAutEquivZModLinearEquiv p G σ).toLinearMap ∨
      Module.End.IsLargeCoprimeSingerProduct
        (TauCeti.mulAutEquivZModLinearEquiv p G σ).toLinearMap := by
  obtain ⟨hcard, hdim⟩ := natCard_and_finrank_pos_of_module_zmod (p := p) (G := G)
  rw [hcard, ← (TauCeti.mulAutEquivZModLinearEquiv p G).orderOf_eq σ]
  exact LinearEquiv.two_mul_orderOf_gt_pow_finrank_iff hdim
    (TauCeti.mulAutEquivZModLinearEquiv p G σ)

end PaperLib.MulAut

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

namespace PaperLib.Module.End

private lemma orderOf_companion_of_isPrimitiveIrreducible {p : ℕ} [Fact p.Prime]
    {P : (ZMod p)[X]} (hP : Polynomial.IsPrimitiveIrreducible P) :
    orderOf (Matrix.companion P.natDegree P) = p ^ P.natDegree - 1 := by
  have heq : ∀ Q : (ZMod p)[X], Q = P ^ 1 →
      orderOf (Matrix.companion Q.natDegree Q) =
        orderOf (Matrix.companion (P ^ 1).natDegree (P ^ 1)) := by rintro _ rfl; rfl
  rw [heq P (pow_one P).symm,
    Polynomial.orderOf_companion_irreducible_pow_eq_quotientXUnit (p := p)
      hP.monic hP.irreducible hP.eval_zero_ne_zero Nat.zero_lt_one,
    Nat.clog_one_right, pow_zero, mul_one, hP.orderOf_quotientXUnit_one, Nat.card_zmod]

/-- Positive witness for `PaperLib.Module.End.IsSingerCycle` and
`PaperLib.Module.End.IsLargeCoprimeSingerProduct` on `Fin 2 → ZMod 2`: the companion matrix of
`X ^ 2 + X + 1` has order `3 > 4 / 2`. -/
theorem isSingerCycle_companion_X_sq_add_X_add_one_zmod_two :
    let P : (ZMod 2)[X] := X ^ 2 + X + 1
    let φ : _root_.Module.End (ZMod 2) (Fin P.natDegree → ZMod 2) :=
      Matrix.mulVecLin (Matrix.companion P.natDegree P)
    IsSingerCycle φ ∧ IsLargeCoprimeSingerProduct φ ∧ ¬ IsPrimitiveLinearSqBlock φ ∧
      orderOf (Matrix.companion P.natDegree P) = 3 := by
  intro P φ
  have hprim := Polynomial.isPrimitiveIrreducible_X_sq_add_X_add_one_zmod_two
  have hdeg : P.natDegree = 2 := by
    rw [show P = X ^ 2 + (X + 1) by ring, natDegree_add_eq_left_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_add_le X 1) (by simp)), natDegree_X_pow]
  have hdec : IsPrimaryFrobeniusDecomp φ ![P] ![1] := by
    have h1 := isPrimaryFrobeniusDecomp_companion hprim.monic hprim.irreducible Nat.zero_lt_one
    rwa [pow_one] at h1
  have hProd : IsLargeCoprimeSingerProduct φ := by
    rw [hdec.isLargeCoprimeSingerProduct_iff]
    refine ⟨rfl, fun i ↦ by fin_cases i; exact ⟨rfl, hprim, by change 1 < P.natDegree; omega⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [Finset.univ_unique, hdeg]; norm_num⟩
  exact ⟨isSingerCycle_companion hprim, hProd, fun h ↦ by have := h.1; omega,
    by rw [orderOf_companion_of_isPrimitiveIrreducible hprim, hdeg]; norm_num⟩

/-- Positive witness for Case 1 (`2 < p ∧ PaperLib.Module.End.IsSingerCycle`) on `Fin 1 → ZMod 3`:
the companion matrix of `X - C 2` over `ZMod 3` has order `2 > 3 / 2`. -/
theorem isSingerCycle_companion_X_sub_two_zmod_three :
    let P : (ZMod 3)[X] := X - C 2
    let φ : _root_.Module.End (ZMod 3) (Fin P.natDegree → ZMod 3) :=
      Matrix.mulVecLin (Matrix.companion P.natDegree P)
    IsSingerCycle φ ∧ ¬ IsPrimitiveLinearSqBlock φ ∧ ¬ IsLargeCoprimeSingerProduct φ ∧
      orderOf (Matrix.companion P.natDegree P) = 2 := by
  intro P φ
  have hord2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hprim : Polynomial.IsPrimitiveIrreducible P := by
    rw [Polynomial.isPrimitiveIrreducible_iff_orderOf_root (monic_X_sub_C 2) (irreducible_X_sub_C 2)
      (by simp [P] : _root_.Polynomial.aeval (2 : ZMod 3) P = 0), Nat.card_zmod, natDegree_X_sub_C]
    exact hord2
  exact ⟨isSingerCycle_companion hprim, fun h ↦ by have := h.finrank_eq; simp [P] at this,
    fun h ↦ by have := h.1; omega,
    by rw [orderOf_companion_of_isPrimitiveIrreducible hprim]; simp [P]⟩

/-- Positive witness for Case 2 (`PaperLib.Module.End.IsPrimitiveLinearSqBlock`) on
`Fin 2 → ZMod 3`: the companion matrix of `(X - C 2) ^ 2` over `ZMod 3` has order `6 > 9 / 2`. -/
theorem isPrimitiveLinearSqBlock_companion_X_sub_two_sq_zmod_three :
    let Q : (ZMod 3)[X] := (X - C 2) ^ 2
    let φ : _root_.Module.End (ZMod 3) (Fin Q.natDegree → ZMod 3) :=
      Matrix.mulVecLin (Matrix.companion Q.natDegree Q)
    IsPrimitiveLinearSqBlock φ ∧ ¬ IsSingerCycle φ ∧ ¬ IsLargeCoprimeSingerProduct φ ∧
      orderOf (Matrix.companion Q.natDegree Q) = 6 := by
  intro Q φ
  have hord2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hdec : IsPrimaryFrobeniusDecomp φ ![X - C (2 : ZMod 3)] ![2] :=
    isPrimaryFrobeniusDecomp_companion (monic_X_sub_C 2) (irreducible_X_sub_C 2) (by decide)
  have hord : orderOf (Matrix.companion Q.natDegree Q) = 6 := by
    have hP0 : (X - C (2 : ZMod 3) : (ZMod 3)[X]).eval 0 ≠ 0 := by
      simp only [eval_sub, eval_X, eval_C, zero_sub, ne_eq, neg_eq_zero]; decide
    have h1 := Polynomial.orderOf_companion_irreducible_pow (L := ZMod 3) (p := 3)
      (monic_X_sub_C (2 : ZMod 3)) (irreducible_X_sub_C 2) hP0 (by decide : 0 < 2)
      (α := (2 : ZMod 3)) (by rw [map_sub, aeval_X, aeval_C]; simp)
    rw [hord2, Nat.clog_two (by decide)] at h1; exact h1
  exact ⟨⟨by decide, 2, by decide, hord2, hdec⟩,
    fun hS ↦ absurd ((hdec.isSingerCycle_iff.mp hS).2 0).1 (by decide),
    fun h ↦ by have := h.1; omega, hord⟩

/-- Negative separation witness on `Fin 2 → ZMod 2`: the identity automorphism has order `1` and
satisfies none of `PaperLib.Module.End.IsSingerCycle`,
`PaperLib.Module.End.IsPrimitiveLinearSqBlock`, or
`PaperLib.Module.End.IsLargeCoprimeSingerProduct`. -/
theorem not_largeOrder_id_zmod_two :
    let α : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) := _root_.LinearEquiv.refl (ZMod 2) _
    ¬ IsSingerCycle α.toLinearMap ∧ ¬ IsPrimitiveLinearSqBlock α.toLinearMap ∧
      ¬ IsLargeCoprimeSingerProduct α.toLinearMap := by
  intro α
  have hdim : 0 < _root_.Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := by simp
  have hord1 : orderOf α = 1 := by rw [show α = 1 from rfl, orderOf_one]
  have hnotgt : ¬ (2 ^ _root_.Module.finrank (ZMod 2) (Fin 2 → ZMod 2) < 2 * orderOf α) := by
    rw [hord1]; simp
  exact ⟨fun hS ↦ by have := hS.orderOf_eq_zmod; rw [hord1] at this; simp at this,
    fun hSq ↦ by have := hSq.1; omega, fun hProd ↦
      hnotgt ((LinearEquiv.two_mul_orderOf_gt_pow_finrank_iff hdim α).mpr (Or.inr (Or.inr hProd)))⟩

end PaperLib.Module.End

end
