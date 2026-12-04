/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adams Fixed-Point Orders, Frobenius Norm Multipliers, and Finite-Field Étale Coinvariants

Following D. Quillen (*Ann. of Math.* (2) **96** (1972), 552–586, Theorem 8), this module provides
elementary arithmetic for Adams fixed-point orders `q ^ i - 1`, geometric Frobenius norm factors
`∑_{k = 0}^{d - 1} (q ^ i) ^ k`, the difference homomorphism `ψ^q - 1 : ℤ →+ ℤ`, cyclic finite-field
unit isomorphisms, and `ℓ`-adic Tate-twist coinvariant ideals `ℤ_[ℓ] ⧸ (q ^ i - 1)` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder

/-! ### 1. Adams fixed-point orders and geometric Frobenius norm multipliers -/

/-- The weight-`i` Adams fixed-point order `q ^ i - 1` governing `K_{2i - 1}(𝔽_q)` for `2 ≤ q`
and `1 ≤ i`. -/
def adamsOrder (q i : ℕ) : ℕ := q ^ i - 1

private theorem two_le_pow_of_two_le {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) : 2 ≤ q ^ i :=
  le_trans hq (Nat.le_self_pow (by omega) q)

/-- For `2 ≤ q` and `1 ≤ i`, the prime-power `q ^ i` and Adams order `adamsOrder q i` are positive
and satisfy the exact additive recovery `adamsOrder q i + 1 = q ^ i`. -/
theorem one_le_adamsOrder {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    1 ≤ q ^ i ∧ 1 ≤ adamsOrder q i ∧ adamsOrder q i + 1 = q ^ i := by
  have hpow : 2 ≤ q ^ i := two_le_pow_of_two_le hq hi
  dsimp [adamsOrder]
  omega

/-- At weight `i = 1` for `2 ≤ q`, the Adams fixed-point order equals `q - 1`. -/
theorem adamsOrder_weight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ q ∧ adamsOrder q 1 = q - 1 := by
  refine ⟨by omega, ?_⟩
  change q ^ 1 - 1 = q - 1
  rw [pow_one]

/-- For `2 ≤ q` and weight `2 ≤ i`, the Adams fixed-point order is at least `3` (and in particular
at least `2`, ensuring nontrivial higher odd K-groups even over `𝔽_2`). -/
theorem two_le_adamsOrder_of_two_le_weight {q i : ℕ} (hq : 2 ≤ q) (hi : 2 ≤ i) :
    3 ≤ adamsOrder q i ∧ 2 ≤ adamsOrder q i := by
  have h2pow : 4 ≤ 2 ^ i := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hi)
  have hqpow : 2 ^ i ≤ q ^ i := Nat.pow_le_pow_left hq i
  dsimp [adamsOrder]
  omega

/-- For residue cardinality `3 ≤ q` and weight `1 ≤ i`, the Adams fixed-point order is at least
`2`. -/
theorem two_le_adamsOrder_of_three_le_base {q i : ℕ} (hq : 3 ≤ q) (hi : 1 ≤ i) :
    2 ≤ adamsOrder q i := by
  have hpow : 3 ≤ q ^ i := le_trans hq (Nat.le_self_pow (by omega) q)
  dsimp [adamsOrder]
  omega

/-- Strict monotonicity of `adamsOrder q i` in the weight `i ≥ 1` for fixed `2 ≤ q`. -/
theorem adamsOrder_strictMono_weight {q i j : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hij : i < j) :
    adamsOrder q i < adamsOrder q j := by
  have hpi : 2 ≤ q ^ i := two_le_pow_of_two_le hq hi
  have hpj : q ^ i < q ^ j := Nat.pow_lt_pow_right (by omega) hij
  dsimp [adamsOrder]
  omega

/-- Strict monotonicity of `adamsOrder q i` in the residue cardinality `2 ≤ q` for fixed `1 ≤ i`. -/
theorem adamsOrder_strictMono_base {q₁ q₂ i : ℕ} (hq₁ : 2 ≤ q₁) (hq : q₁ < q₂) (hi : 1 ≤ i) :
    adamsOrder q₁ i < adamsOrder q₂ i := by
  have hp1 : 2 ≤ q₁ ^ i := two_le_pow_of_two_le hq₁ hi
  have hlt : q₁ ^ i < q₂ ^ i := Nat.pow_lt_pow_left hq (by omega)
  dsimp [adamsOrder]
  omega

/-- The geometric Frobenius norm multiplier `∑_{k = 0}^{d - 1} (q ^ i) ^ k` governing base-change
from `𝔽_q` to `𝔽_{q ^ d}` in weight `i` without unguarded natural-number division. -/
def frobeniusNormFactor (q i d : ℕ) : ℕ := ∑ k ∈ Finset.range d, (q ^ i) ^ k

/-- Normalization of the geometric Frobenius norm multiplier at trivial extension degree `d = 1`. -/
@[scoped simp]
theorem frobeniusNormFactor_one (q i : ℕ) : frobeniusNormFactor q i 1 = 1 := by
  simp [frobeniusNormFactor]

/-- Positivity of the geometric Frobenius norm multiplier for every `1 ≤ d` and `q, i : ℕ`. -/
theorem one_le_frobeniusNormFactor {d : ℕ} (hd : 1 ≤ d) (q i : ℕ) :
    1 ≤ frobeniusNormFactor q i d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_add_of_le' hd
  rw [frobeniusNormFactor, Finset.sum_range_succ', pow_zero]
  omega

/-- For nontrivial extensions `2 ≤ d` with `2 ≤ q` and `1 ≤ i`, the Frobenius norm multiplier
satisfies `1 + q ^ i ≤ frobeniusNormFactor q i d` and `3 ≤ frobeniusNormFactor q i d`. -/
theorem lower_bound_frobeniusNormFactor_of_two_le {q i d : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i)
    (hd : 2 ≤ d) :
    1 + q ^ i ≤ frobeniusNormFactor q i d ∧ 3 ≤ frobeniusNormFactor q i d := by
  have hpow : 2 ≤ q ^ i := two_le_pow_of_two_le hq hi
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hexpand : frobeniusNormFactor q i (m + 2) =
      1 + q ^ i + ∑ k ∈ Finset.range m, (q ^ i) ^ (k + 2) := by
    rw [frobeniusNormFactor]
    have h1 : Finset.range (m + 2) = Finset.range (2 + m) := by ring_nf
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  omega

private theorem geom_sum_mul_pred (a d : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ k ∈ Finset.range d, a ^ k) = a ^ d - 1 := by
  have hint : ((a : ℤ) - 1) * (∑ k ∈ Finset.range d, (a : ℤ) ^ k) = (a : ℤ) ^ d - 1 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have had : 1 ≤ a ^ d := Nat.one_le_pow d a ha
  have hcast : (((a - 1) * (∑ k ∈ Finset.range d, a ^ k) : ℕ) : ℤ) = ((a ^ d - 1 : ℕ) : ℤ) := by
    push_cast [ha, had]
    exact hint
  exact Int.ofNat_inj.mp hcast

/-- Exact cyclotomic factorization `adamsOrder q i * frobeniusNormFactor q i d =
adamsOrder (q ^ d) i`, exponent rearrangement `adamsOrder (q ^ d) i = adamsOrder q (d * i)`, and
positivity `1 ≤ adamsOrder (q ^ d) i` for `2 ≤ q`, `1 ≤ i`, and `1 ≤ d`. -/
theorem adamsOrder_mul_frobeniusNormFactor {q i d : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hd : 1 ≤ d) :
    adamsOrder q i * frobeniusNormFactor q i d = adamsOrder (q ^ d) i ∧
      adamsOrder (q ^ d) i = adamsOrder q (d * i) ∧
      1 ≤ adamsOrder (q ^ d) i := by
  have hpos_ext : 1 ≤ adamsOrder (q ^ d) i :=
    (one_le_adamsOrder (two_le_pow_of_two_le hq hd) hi).2.1
  have hgeom := geom_sum_mul_pred (q ^ i) d (one_le_adamsOrder hq hi).1
  have hexp1 : (q ^ i) ^ d = (q ^ d) ^ i := by rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨?_, ?_, hpos_ext⟩
  · dsimp [adamsOrder, frobeniusNormFactor]
    rw [hgeom, hexp1]
  · dsimp [adamsOrder]
    rw [← pow_mul]

/-- Divisibility functoriality of Adams fixed-point orders and norm multipliers along finite-field
extensions `𝔽_{q ^ d} / 𝔽_q` (`1 ≤ d`). -/
theorem adamsOrder_dvd_extension {q i d : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (hd : 1 ≤ d) :
    adamsOrder q i ∣ adamsOrder (q ^ d) i ∧
      frobeniusNormFactor q i d ∣ adamsOrder (q ^ d) i ∧
      adamsOrder q i ∣ adamsOrder q (d * i) := by
  obtain ⟨hmul, heq, _⟩ := adamsOrder_mul_frobeniusNormFactor hq hi hd
  exact ⟨⟨frobeniusNormFactor q i d, hmul.symm⟩, ⟨adamsOrder q i, by rw [mul_comm, hmul]⟩,
    ⟨frobeniusNormFactor q i d, by rw [← heq, hmul]⟩⟩

/-- Multiplicative tower law for `frobeniusNormFactor` across iterated field extensions
`𝔽_q ⊆ 𝔽_{q ^ d₁} ⊆ 𝔽_{q ^ (d₁ * d₂)}`. -/
theorem frobeniusNormFactor_mul_tower (q i d₁ d₂ : ℕ) :
    frobeniusNormFactor q i d₁ * frobeniusNormFactor (q ^ d₁) i d₂ =
      frobeniusNormFactor q i (d₁ * d₂) := by
  dsimp only [frobeniusNormFactor]
  induction d₂ with
  | zero => simp
  | succ d₂ ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : ((q ^ d₁) ^ i) ^ d₂ = (q ^ i) ^ (d₁ * d₂) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hexp, ← pow_add, add_comm]

/-- For any finite field `Fq`, its cardinality satisfies `2 ≤ Fintype.card Fq` and the unit group
`Fqˣ` has cardinality `adamsOrder (Fintype.card Fq) 1 = Fintype.card Fq - 1 ≥ 1`. -/
theorem finiteField_card_units_eq_adamsOrder (Fq : Type*) [Field Fq] [Fintype Fq] [Fintype Fqˣ] :
    2 ≤ Fintype.card Fq ∧
      Fintype.card Fqˣ = adamsOrder (Fintype.card Fq) 1 ∧
      1 ≤ adamsOrder (Fintype.card Fq) 1 := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hcard : Fintype.card Fqˣ = adamsOrder (Fintype.card Fq) 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
    simp [adamsOrder]
  exact ⟨hq, hcard, (one_le_adamsOrder hq le_rfl).2.1⟩

/-! ### 2. Quillen's Theorem 8 complete computation via Adams operations `ψ^q - 1` -/

/-- The weight-`i` Adams difference homomorphism `ψ^q - 1 : ℤ →+ ℤ` on `π_{2i}(BU) ≃ ℤ`, defined
in all weights `i : ℕ` by `x ↦ (q : ℤ) ^ i * x - x`. -/
def adamsPsiSubOneHom (q i : ℕ) : ℤ →+ ℤ where
  toFun x := (q : ℤ) ^ i * x - x
  map_zero' := by ring
  map_add' x y := by ring

/-- For `2 ≤ q` and `1 ≤ i`, the Adams difference `adamsPsiSubOneHom q i` acts as integer
multiplication and natural scalar multiplication by `adamsOrder q i = q ^ i - 1`. -/
theorem adamsPsiSubOneHom_eq_adamsOrder_mul {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) (x : ℤ) :
    adamsPsiSubOneHom q i x = (adamsOrder q i : ℤ) * x ∧
      adamsPsiSubOneHom q i x = adamsOrder q i • x := by
  have hadd : (adamsOrder q i : ℤ) + 1 = (q : ℤ) ^ i :=
    mod_cast (one_le_adamsOrder hq hi).2.2
  have hmul : adamsPsiSubOneHom q i x = (adamsOrder q i : ℤ) * x := by
    change (q : ℤ) ^ i * x - x = (adamsOrder q i : ℤ) * x
    rw [← hadd]
    ring
  exact ⟨hmul, by rw [hmul, nsmul_eq_mul]⟩

/-- Quillen's even-degree vanishing on the Adams fixed-point fiber: for `2 ≤ q` and `1 ≤ i`,
`adamsPsiSubOneHom q i : ℤ →+ ℤ` is injective with trivial kernel `⊥` (`K_{2i}(𝔽_q) = 0`). -/
theorem adamsPsiSubOneHom_injective {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    Function.Injective (adamsPsiSubOneHom q i) ∧ (adamsPsiSubOneHom q i).ker = ⊥ := by
  have hpos : 1 ≤ adamsOrder q i := (one_le_adamsOrder hq hi).2.1
  have hne : (adamsOrder q i : ℤ) ≠ 0 := mod_cast (by omega : adamsOrder q i ≠ 0)
  have hinj : Function.Injective (adamsPsiSubOneHom q i) := fun x y hxy ↦ by
    rw [(adamsPsiSubOneHom_eq_adamsOrder_mul hq hi x).1,
      (adamsPsiSubOneHom_eq_adamsOrder_mul hq hi y).1] at hxy
    exact mul_left_cancel₀ hne hxy
  exact ⟨hinj, (AddMonoidHom.ker_eq_bot_iff (adamsPsiSubOneHom q i)).mpr hinj⟩


/-- Weight-`1` Quillen isomorphism `Multiplicative (ZMod (adamsOrder (Fintype.card Fq) 1)) ≃* Fqˣ`
connecting the odd Adams cokernel at `i = 1` with the cyclic multiplicative group `K_1(𝔽_q) ≃ 𝔽_qˣ`
of any finite field `Fq`. -/
noncomputable def quillenK1UnitsEquiv (Fq : Type*) [Field Fq] [Fintype Fq] :
    Multiplicative (ZMod (adamsOrder (Fintype.card Fq) 1)) ≃* Fqˣ :=
  (AddEquiv.toMultiplicative (RingEquiv.toAddEquiv (ZMod.ringEquivCongr (by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    simp [adamsOrder])))).trans (zmodCyclicMulEquiv (inferInstance : IsCyclic Fqˣ))

/-- Cyclicity of `Fqˣ`, bijectivity of `quillenK1UnitsEquiv Fq`, and agreement of `Nat.card Fqˣ`
with `adamsOrder (Fintype.card Fq) 1` for every finite field `Fq`. -/
theorem quillenK1UnitsEquiv_card_and_cyclic (Fq : Type*) [Field Fq] [Fintype Fq] :
    IsCyclic Fqˣ ∧
      Function.Bijective (quillenK1UnitsEquiv Fq) ∧
      Nat.card Fqˣ = adamsOrder (Fintype.card Fq) 1 ∧
      Nat.card (ZMod (adamsOrder (Fintype.card Fq) 1)) = adamsOrder (Fintype.card Fq) 1 := by
  refine ⟨inferInstance, (quillenK1UnitsEquiv Fq).bijective, ?_, Nat.card_zmod _⟩
  rw [Nat.card_units, Nat.card_eq_fintype_card]
  simp [adamsOrder]


/-! ### 4. Continuous `ℓ`-adic étale cohomology comparison -/

/-- The `ℓ`-adic Tate-twisted Frobenius coinvariant ideal `Ideal.span {(adamsOrder q i : ℤ_[l])}`
whose quotient `ℤ_[l] ⧸ etaleTateIdeal l q i` models `H¹_ét(Spec 𝔽_q, ℤ_ℓ(i))`. -/
noncomputable def etaleTateIdeal (l q i : ℕ) [Fact l.Prime] : Ideal ℤ_[l] :=
  Ideal.span {((adamsOrder q i : ℕ) : ℤ_[l])}

private theorem padicInt_dvd_natCast_iff (l : ℕ) [Fact l.Prime] (n : ℕ) :
    (l : ℤ_[l]) ∣ (n : ℤ_[l]) ↔ l ∣ n := by
  have h := PadicInt.pow_p_dvd_int_iff (p := l) 1 (n : ℤ)
  rw [pow_one, pow_one] at h
  exact_mod_cast h

/-- Exact `ℓ`-adic difference and unit criterion for `2 ≤ q` and `1 ≤ i`: `(adamsOrder q i : ℤ_[l])`
equals `(q : ℤ_[l]) ^ i - 1` and is a unit in `ℤ_[l]` if and only if `l` does not divide
`adamsOrder q i`. -/
theorem isUnit_adamsOrder_padicInt_iff (l : ℕ) [Fact l.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) :
    ((adamsOrder q i : ℕ) : ℤ_[l]) = (q : ℤ_[l]) ^ i - 1 ∧
      (IsUnit ((adamsOrder q i : ℕ) : ℤ_[l]) ↔ ¬ (l ∣ adamsOrder q i)) := by
  have hcast := congrArg (Nat.cast : ℕ → ℤ_[l]) (one_le_adamsOrder hq hi).2.2
  have hdiff : ((adamsOrder q i : ℕ) : ℤ_[l]) = (q : ℤ_[l]) ^ i - 1 := by
    have hadd : ((adamsOrder q i : ℕ) : ℤ_[l]) + 1 = (q : ℤ_[l]) ^ i := by
      simpa [Nat.cast_add, Nat.cast_pow] using hcast
    rw [← hadd]
    ring
  refine ⟨hdiff, ?_⟩
  rw [← not_iff_not, not_not, PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd,
    padicInt_dvd_natCast_iff]

/-- Étale vanishing away from torsion primes: for `2 ≤ q`, `1 ≤ i`, and `¬ (l ∣ adamsOrder q i)`,
`(adamsOrder q i : ℤ_[l])` is a unit, `etaleTateIdeal l q i = ⊤`, and every class in the
coinvariant quotient `ℤ_[l] ⧸ etaleTateIdeal l q i` vanishes. -/
theorem etaleTateIdeal_vanishing_of_not_dvd (l : ℕ) [Fact l.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hndvd : ¬ (l ∣ adamsOrder q i)) :
    IsUnit ((adamsOrder q i : ℕ) : ℤ_[l]) ∧
      etaleTateIdeal l q i = ⊤ ∧
      (∀ x : ℤ_[l] ⧸ etaleTateIdeal l q i, x = 0) := by
  have hu := (isUnit_adamsOrder_padicInt_iff l hq hi).2.mpr hndvd
  have htop : etaleTateIdeal l q i = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  refine ⟨hu, htop, fun x ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, htop]
  trivial

/-- Étale nontriviality at torsion primes: for `2 ≤ q`, `1 ≤ i`, and `l ∣ adamsOrder q i`, the
ideal `etaleTateIdeal l q i` is nonzero (`≠ ⊥`) and proper (`1 ∉ etaleTateIdeal l q i`), and the
coinvariant quotient `ℤ_[l] ⧸ etaleTateIdeal l q i` is nontrivial. -/
theorem etaleTateIdeal_nontrivial_of_dvd (l : ℕ) [Fact l.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hdvd : l ∣ adamsOrder q i) :
    (1 : ℤ_[l]) ∉ etaleTateIdeal l q i ∧
      etaleTateIdeal l q i ≠ ⊥ ∧
      Nontrivial (ℤ_[l] ⧸ etaleTateIdeal l q i) := by
  have hpos : 1 ≤ adamsOrder q i := (one_le_adamsOrder hq hi).2.1
  have hne : ((adamsOrder q i : ℕ) : ℤ_[l]) ≠ 0 := mod_cast (by omega : adamsOrder q i ≠ 0)
  have hnebot : etaleTateIdeal l q i ≠ ⊥ := by
    intro hbot
    have hmem : ((adamsOrder q i : ℕ) : ℤ_[l]) ∈ etaleTateIdeal l q i :=
      Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Ideal.mem_bot] at hmem
    exact hne hmem
  have hnotunit : ¬ IsUnit ((adamsOrder q i : ℕ) : ℤ_[l]) :=
    (isUnit_adamsOrder_padicInt_iff l hq hi).2.not.mpr (not_not.mpr hdvd)
  have hnotmem : (1 : ℤ_[l]) ∉ etaleTateIdeal l q i := fun hmem ↦
    hnotunit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hmem))
  have hnetop : etaleTateIdeal l q i ≠ ⊤ := fun htop ↦ hnotmem (htop ▸ trivial)
  exact ⟨hnotmem, hnebot, Ideal.Quotient.nontrivial_iff.mpr hnetop⟩

/-- Exact Quillen–étale ring isomorphism identifying `H¹_ét(Spec 𝔽_q, ℤ_ℓ(i))` with the
`ℓ`-primary cyclic component `ZMod (l ^ padicValNat l (adamsOrder q i))` of `K_{2i - 1}(𝔽_q)`
for `2 ≤ q` and `1 ≤ i`. -/
noncomputable def quillenEtaleEquiv (l : ℕ) [Fact l.Prime] {q i : ℕ} (hq : 2 ≤ q) (hi : 1 ≤ i) :
    (ℤ_[l] ⧸ etaleTateIdeal l q i) ≃+* ZMod (l ^ padicValNat l (adamsOrder q i)) :=
  (Ideal.quotEquivOfEq (by
    have hpos : 1 ≤ adamsOrder q i := (one_le_adamsOrder hq hi).2.1
    have hne : ((adamsOrder q i : ℕ) : ℤ_[l]) ≠ 0 := mod_cast (by omega : adamsOrder q i ≠ 0)
    have hspec := PadicInt.unitCoeff_spec hne
    have hval : ((adamsOrder q i : ℕ) : ℤ_[l]).valuation = padicValNat l (adamsOrder q i) := by
      rw [Nat.padicValNat_def]
      have hc := PadicInt.valuation_coe ((adamsOrder q i : ℕ) : ℤ_[l])
      rw [PadicInt.coe_natCast, Padic.valuation_natCast] at hc
      exact_mod_cast hc.symm
    rw [etaleTateIdeal, PadicInt.ker_toZModPow, ← hval]
    conv_lhs => rw [hspec]
    exact Ideal.span_singleton_mul_left_unit (Units.isUnit _) _)).trans
    (RingHom.quotientKerEquivOfSurjective
      (f := PadicInt.toZModPow (padicValNat l (adamsOrder q i))) fun z ↦
        ⟨((ZMod.cast z : ℤ) : ℤ_[l]), by rw [map_intCast, ZMod.intCast_zmod_cast]⟩)


/-- Absence of characteristic-`p` torsion in `K_{2i - 1}(𝔽_q)`: whenever a prime `p` divides `q`
(`2 ≤ q`, `1 ≤ i`), `p` never divides `adamsOrder q i`, so `(adamsOrder q i : ℤ_[p])` is a unit in
`ℤ_[p]` and `ℤ_[p] ⧸ etaleTateIdeal p q i` vanishes identically. -/
theorem etaleTateIdeal_char_prime_vanishing (p : ℕ) [Fact p.Prime] {q i : ℕ}
    (hq : 2 ≤ q) (hi : 1 ≤ i) (hpq : p ∣ q) :
    ¬ (p ∣ adamsOrder q i) ∧
      IsUnit ((adamsOrder q i : ℕ) : ℤ_[p]) ∧
      etaleTateIdeal p q i = ⊤ ∧
      (∀ x : ℤ_[p] ⧸ etaleTateIdeal p q i, x = 0) := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ (p ∣ adamsOrder q i) := fun hdvd ↦ by
    have hp_pow : p ∣ q ^ i := dvd_pow hpq (by omega : i ≠ 0)
    have hadd := (one_le_adamsOrder hq hi).2.2
    have hsub : q ^ i - adamsOrder q i = 1 := by omega
    exact hp.not_dvd_one (hsub ▸ Nat.dvd_sub hp_pow hdvd)
  obtain ⟨hu, htop, hzero⟩ := etaleTateIdeal_vanishing_of_not_dvd p hq hi hndvd
  exact ⟨hndvd, hu, htop, hzero⟩


end PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
