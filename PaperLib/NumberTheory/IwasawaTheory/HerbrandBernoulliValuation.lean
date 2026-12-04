module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum.Prime

/-!
# Herbrand-Ribet Bernoulli Valuations, Adams Integrality, and Etale Twist Cohomology

This file develops the `l`-adic valuation arithmetic of even-index Bernoulli numbers `B_{2m}`,
normalized Riemann zeta factors `B_{2m} / (4m)`, cyclotomic `H^1` torsion cardinalities
`w_{2m}(Q)^{(l)}`, and second etale cohomology cardinalities over `Spec Z[1 / l]` for odd primes
`l >= 3` and positive half-weights `m >= 1`.

## Mathematical overview

1. **Normalized Bernoulli-zeta factor and cyclotomic torsion**: `zetaBernRatio m` encodes
   `B_{2m} / (4m)`, proved nonzero for `m >= 1` via `2 | den(B_{2m})` (`bernoulli_even_ne_zero`,
   `zetaBernRatio_ne_zero`). For odd prime `l >= 3`, `cycTorsionExp l m` and `cycTorsionCard l m`
   give the `l`-primary order `w_{2m}(Q)^{(l)}` of `H^1_et(Spec Z[1 / l], Z_l(2m))`.
2. **Von Staudt-Clausen pole cancellation and non-pole coprimality**: When `(l - 1) | 2m`,
   `zetaBernRatio m` has `l`-adic valuation `-(1 + v_l(2m))` (`zetaBernRatio_val_pole`), cancelling
   `cycTorsionCard l m` to an `l`-adic unit (`pole_cancel_padicVal`, `pole_cancel_not_dvd_den`,
   `pole_cancel_not_dvd_num`). When `¬ ((l - 1) | 2m)`, `l` does not divide `den(B_{2m})`
   (`not_dvd_bernoulli_den`), giving `v_l(B_{2m}) = v_l(num(B_{2m}))` (`bernoulli_val_of_ndvd`).
3. **Adams' theorem and unconditional non-pole integrality**: Via Faulhaber's power-sum formula and
   primitive-root multiplication on `Z / l^(e+1) Z`, `l ^ e | m` and `¬ ((l - 1) | 2m)` imply
   `l ^ e | num(B_{2m})` (`adams_dvd_bernoulli_num`, `adams_bernoulli_val_ge`), whence
   `0 <= v_l(B_{2m} / (4m))` unconditionally (`zetaBernRatio_val_nonneg`).
4. **Etale `H^2` valuation and Herbrand-Ribet criterion**:
   `herbrandEtaleExp l m` unifies the Birch-Tate and Mazur-Wiles `l`-adic valuation formulas
   (`birchTate_prod_padicVal`, `herbrandEtaleExp_sub_eq`) and yields `herbrand_ribet_pos_iff`
   and `herbrand_ribet_zero_iff` for `2 * m + 3 <= l`.
5. **Benchmarks, low-weight vanishing, `691` irregularity, and sharpness**: Exact values
   `bernoulli_two_eq`, `bernoulli_four_eq`, `bernoulli_six_eq`, `bernoulli_eight_eq`,
   `bernoulli_ten_eq`, `bernoulli_twelve_eq`, and `prime_691` establish `herbrandEtaleExp_le_five`,
   `herbrandEtaleExp_691_six`, `sharp_range_five_ten`, and `sharp_pole_five_four`.

## References

* C. Adams (1878), *Amer. J. Math.* 1, 381-385.
* K. A. Ribet (1976), *Invent. Math.* 34, 151-162, Thm. 1.1.
* B. Mazur and A. Wiles (1984), *Invent. Math.* 76, 179-330, Thm. 2.
* M. Kurihara (1992), *Compos. Math.* 81, 223-236, Thm. 1.1 and Cor. 1.2.
* L. C. Washington (1997), *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer,
  Prop. 5.10, Thm. 6.17, and Thm. 10.9.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.HerbrandBernoulliValuation

open scoped BigOperators

/-! ### Part 1: Normalized Bernoulli-Zeta Factor and Cyclotomic Torsion -/

/-- Normalized Bernoulli-zeta factor `B_{2m} / (4m)` for `1 <= m` (and `0` at `m = 0`). -/
noncomputable def zetaBernRatio (m : ℕ) : ℚ :=
  if 1 ≤ m then bernoulli (2 * m) / (4 * (m : ℚ)) else 0

/-- At weight zero (`m = 0`), `zetaBernRatio 0` vanishes by convention. -/
@[scoped simp]
theorem zetaBernRatio_zero : zetaBernRatio 0 = 0 := by simp [zetaBernRatio]

/-- For every positive half-weight `1 <= m`, `zetaBernRatio m` equals `bernoulli (2 * m) / (4m)`. -/
theorem zetaBernRatio_eq {m : ℕ} (hm : 1 ≤ m) :
    zetaBernRatio m = bernoulli (2 * m) / (4 * (m : ℚ)) := by simp [zetaBernRatio, hm]

/-- Every positive even Bernoulli number `B_{2m}` (`1 <= m`) is nonzero via `2 | den(B_{2m})`. -/
theorem bernoulli_even_ne_zero {m : ℕ} (hm : 1 ≤ m) : bernoulli (2 * m) ≠ 0 := by
  intro hzero
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd := Bernoulli.dvd_den_bernoulli (p := 2) (by omega) (one_dvd (2 * m))
  rw [hzero, Rat.den_zero] at hdvd
  omega

/-- For every positive half-weight `1 <= m`, `zetaBernRatio m` is nonzero. -/
theorem zetaBernRatio_ne_zero {m : ℕ} (hm : 1 ≤ m) : zetaBernRatio m ≠ 0 := by
  rw [zetaBernRatio_eq hm]
  exact div_ne_zero (bernoulli_even_ne_zero hm) (by positivity)

/-- For every odd prime `l >= 3`, the `l`-adic valuation of `4` in `ℚ` vanishes. -/
theorem padicValRat_four_zero {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) : padicValRat l 4 = 0 := by
  rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl, padicValRat.of_nat]
  have hp : l.Prime := Fact.out
  have hndvd : ¬ (l ∣ 4) := fun hd => by
    have h2 : l ∣ 2 ^ 2 := hd
    have hle := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)
    omega
  rw [multiplicity_eq_zero_of_not_dvd hndvd]
  rfl

/-- For every odd prime `l >= 3` and positive `m >= 1`, `v_l(2m) = v_l(m)`. -/
theorem padicValNat_two_mul {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    padicValNat l (2 * m) = padicValNat l m := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by omega)]
  have hnd2 : ¬ (l ∣ 2) := fun hd => by
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  rw [multiplicity_eq_zero_of_not_dvd hnd2, zero_add]

/-- The von Staudt-Clausen pole condition `3 <= l` and `(l - 1) | 2m` for an odd prime `l` and
half-weight `m`. -/
def IsPoleWeight (l m : ℕ) : Prop :=
  3 ≤ l ∧ (l - 1) ∣ (2 * m)

/-- Characterization of `IsPoleWeight l m` for `3 <= l` as `(l - 1) | 2m`. -/
theorem isPoleWeight_iff {l m : ℕ} (hl : 3 ≤ l) :
    IsPoleWeight l m ↔ (l - 1) ∣ (2 * m) :=
  ⟨fun h => h.2, fun hd => ⟨hl, hd⟩⟩

/-- The `l`-adic exponent of `H^1_et(Spec Z[1 / l], Z_l(2m))` for an odd prime `l >= 3`:
`1 + v_l(2m)` on the pole locus `IsPoleWeight l m`, and `0` otherwise. -/
def cycTorsionExp (l m : ℕ) : ℕ :=
  if 3 ≤ l ∧ (l - 1) ∣ (2 * m) then 1 + padicValNat l (2 * m) else 0

/-- The `l`-primary cyclotomic torsion cardinality `w_{2m}(Q)^{(l)} = l ^ (cycTorsionExp l m)`. -/
def cycTorsionCard (l m : ℕ) : ℕ :=
  l ^ cycTorsionExp l m

/-- In the pole case `(l - 1) | 2m` for `3 <= l`, `cycTorsionExp l m` is `1 + v_l(2m)`. -/
theorem cycTorsionExp_of_dvd {l m : ℕ} (hl : 3 ≤ l) (hd : (l - 1) ∣ (2 * m)) :
    cycTorsionExp l m = 1 + padicValNat l (2 * m) := by
  simp [cycTorsionExp, hl, hd]

/-- Outside the pole locus `¬ IsPoleWeight l m`, the cyclotomic torsion exponent vanishes. -/
@[scoped simp]
theorem cycTorsionExp_of_not_pole {l m : ℕ} (hnp : ¬ IsPoleWeight l m) :
    cycTorsionExp l m = 0 := by
  rw [IsPoleWeight] at hnp
  simp [cycTorsionExp, hnp]

/-- Outside the pole locus `¬ IsPoleWeight l m`, `cycTorsionCard l m` equals `1`. -/
@[scoped simp]
theorem cycTorsionCard_of_not_pole {l m : ℕ} (hnp : ¬ IsPoleWeight l m) :
    cycTorsionCard l m = 1 := by
  rw [cycTorsionCard, cycTorsionExp_of_not_pole hnp, pow_zero]

/-- For every prime `l`, `cycTorsionCard l m` is strictly positive. -/
theorem cycTorsionCard_pos {l m : ℕ} [Fact l.Prime] : 0 < cycTorsionCard l m := by
  have hp : l.Prime := Fact.out
  exact Nat.pow_pos hp.pos

/-- For every prime `l`, the `l`-adic valuation of `cycTorsionCard l m` recovers
`cycTorsionExp l m`. -/
theorem padicVal_cycTorsionCard {l m : ℕ} [Fact l.Prime] :
    padicValNat l (cycTorsionCard l m) = cycTorsionExp l m := by
  rw [cycTorsionCard, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-! ### Part 2: Von Staudt-Clausen Pole Cancellation and Non-Pole Coprimality -/

/-- When `l >= 3` is prime, `1 <= m`, and `(l - 1) | 2m`, the normalized Bernoulli-zeta factor has
exact `l`-adic pole valuation `-(1 + v_l(2m))`. -/
theorem zetaBernRatio_val_pole {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hd : (l - 1) ∣ (2 * m)) :
    padicValRat l (zetaBernRatio m) = -(1 + (padicValNat l (2 * m) : ℤ)) := by
  rw [zetaBernRatio_eq hm]
  have hnum : bernoulli (2 * m) ≠ 0 := bernoulli_even_ne_zero hm
  have h4_ne : (4 : ℚ) ≠ 0 := by norm_num
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  have hden : (4 * (m : ℚ)) ≠ 0 := mul_ne_zero h4_ne hm_ne
  rw [padicValRat.div hnum hden, Bernoulli.padicValRat_bernoulli (by omega) hd]
  rw [padicValRat.mul h4_ne hm_ne, padicValRat_four_zero hl, zero_add]
  rw [padicValRat.of_nat, ← Nat.padicValNat_def, padicValNat_two_mul hl hm]
  omega

/-- Exact von Staudt-Clausen pole cancellation: when `(l - 1) | 2m` for an odd prime `l >= 3` and
`1 <= m`, multiplying `zetaBernRatio m` by `cycTorsionCard l m` yields `l`-adic valuation `0`. -/
theorem pole_cancel_padicVal {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hd : (l - 1) ∣ (2 * m)) :
    padicValRat l ((cycTorsionCard l m : ℚ) * zetaBernRatio m) = 0 := by
  have hc_pos : 0 < cycTorsionCard l m := cycTorsionCard_pos
  have hc_ne : (cycTorsionCard l m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hz_ne : zetaBernRatio m ≠ 0 := zetaBernRatio_ne_zero hm
  rw [padicValRat.mul hc_ne hz_ne, padicValRat.of_nat, ← Nat.padicValNat_def]
  rw [padicVal_cycTorsionCard, cycTorsionExp_of_dvd hl hd, zetaBernRatio_val_pole hl hm hd]
  push_cast
  omega

private theorem unit_den_num_of_padicVal_zero {l : ℕ} [Fact l.Prime] {q : ℚ}
    (hq : q ≠ 0) (hv : padicValRat l q = 0) :
    ¬ (l ∣ q.den) ∧ ¬ ((l : ℤ) ∣ q.num) := by
  have hp : l.Prime := Fact.out
  have hqnum : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hboth : padicValInt l q.num = 0 ∧ multiplicity l q.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal q hp with hnum0 | hden0
    · rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub, neg_eq_zero, Int.natCast_eq_zero] at hv
      exact ⟨hnum0, hv⟩
    · rw [padicValRat_def, hden0, Nat.cast_zero, sub_zero, Int.natCast_eq_zero] at hv
      exact ⟨hv, hden0⟩
  refine ⟨fun hdvd => (dvd_iff_multiplicity_ne_zero q.den_nz).mp hdvd hboth.2, fun hdvd => ?_⟩
  rcases padicValInt.eq_zero_iff.mp hboth.1 with hp1 | hz0 | hnd
  · exact hp.ne_one hp1
  · exact hqnum hz0
  · exact hnd hdvd

/-- In the pole case `(l - 1) | 2m`, `l` does not divide the denominator of the cancelled product
`cycTorsionCard l m * zetaBernRatio m`. -/
theorem pole_cancel_not_dvd_den {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hd : (l - 1) ∣ (2 * m)) :
    ¬ (l ∣ ((cycTorsionCard l m : ℚ) * zetaBernRatio m).den) := by
  have hc_ne : (cycTorsionCard l m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr cycTorsionCard_pos.ne'
  have hprod_ne : (cycTorsionCard l m : ℚ) * zetaBernRatio m ≠ 0 :=
    mul_ne_zero hc_ne (zetaBernRatio_ne_zero hm)
  exact (unit_den_num_of_padicVal_zero hprod_ne (pole_cancel_padicVal hl hm hd)).1

/-- In the pole case `(l - 1) | 2m`, `l` does not divide the numerator of the cancelled product
`cycTorsionCard l m * zetaBernRatio m`, so the product is an `l`-adic unit. -/
theorem pole_cancel_not_dvd_num {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hd : (l - 1) ∣ (2 * m)) :
    ¬ ((l : ℤ) ∣ ((cycTorsionCard l m : ℚ) * zetaBernRatio m).num) := by
  have hc_ne : (cycTorsionCard l m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr cycTorsionCard_pos.ne'
  have hprod_ne : (cycTorsionCard l m : ℚ) * zetaBernRatio m ≠ 0 :=
    mul_ne_zero hc_ne (zetaBernRatio_ne_zero hm)
  exact (unit_den_num_of_padicVal_zero hprod_ne (pole_cancel_padicVal hl hm hd)).2

/-- Von Staudt-Clausen non-pole integrality: if `l` is prime and `¬ ((l - 1) | 2m)`, then `l`
does not divide the denominator of `bernoulli (2 * m)`. -/
theorem not_dvd_bernoulli_den {l m : ℕ} [Fact l.Prime]
    (hnd : ¬ ((l - 1) ∣ (2 * m))) : ¬ (l ∣ (bernoulli (2 * m)).den) := by
  have hp : l.Prime := Fact.out
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  let S := (Finset.range (2 * m + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * m
  have hsum_mem : (∑ q ∈ S, (1 : ℚ) / q) ∈ (Rat.padicValuation l).integer := by
    refine Subring.sum_mem _ fun q hq => ?_
    simp only [S, Finset.mem_filter] at hq
    have hql : q ≠ l := by
      intro heq
      subst heq
      exact hnd hq.2.2
    rw [Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff]
    have hden : ((1 : ℚ) / q).den = q := by
      simp [hq.2.1.ne_zero]
    rw [hden]
    refine (Nat.dvd_prime hq.2.1).not.mpr ?_
    push Not
    exact ⟨hp.ne_one, hql.symm⟩
  have hz_mem : (z : ℚ) ∈ (Rat.padicValuation l).integer := intCast_mem _ z
  have hbern_eq : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    have hz' : bernoulli (2 * m) + ∑ q ∈ S, (1 : ℚ) / q = (z : ℚ) := hz.symm
    linarith
  have hbern_mem : bernoulli (2 * m) ∈ (Rat.padicValuation l).integer := by
    rw [hbern_eq]
    exact Subring.sub_mem _ hz_mem hsum_mem
  exact Rat.padicValuation_le_one_iff.mp ((Valuation.mem_integer_iff _ _).mp hbern_mem)

/-- When `¬ ((l - 1) | 2m)`, the rational `l`-adic valuation of `bernoulli (2 * m)` equals the
integer `l`-adic valuation of its numerator `(bernoulli (2 * m)).num`. -/
theorem bernoulli_val_of_ndvd {l m : ℕ} [Fact l.Prime]
    (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    padicValRat l (bernoulli (2 * m)) = (padicValInt l (bernoulli (2 * m)).num : ℤ) := by
  have hden : ¬ (l ∣ (bernoulli (2 * m)).den) := not_dvd_bernoulli_den hnd
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero]

/-- When `¬ ((l - 1) | 2m)`, the `l`-adic valuation of `bernoulli (2 * m)` is nonnegative. -/
theorem bernoulli_val_nonneg {l m : ℕ} [Fact l.Prime]
    (hnd : ¬ ((l - 1) ∣ (2 * m))) : 0 ≤ padicValRat l (bernoulli (2 * m)) := by
  rw [bernoulli_val_of_ndvd hnd]
  exact Int.natCast_nonneg _

/-- Whenever `l >= 3` is prime, `1 <= m`, `¬ ((l - 1) | 2m)`, and `¬ (l | m)`, the `l`-adic
valuation of `zetaBernRatio m` equals `padicValInt l (bernoulli (2 * m)).num`. -/
theorem ratio_val_of_not_dvd_m {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hnd : ¬ ((l - 1) ∣ (2 * m))) (hnm : ¬ (l ∣ m)) :
    padicValRat l (zetaBernRatio m) = (padicValInt l (bernoulli (2 * m)).num : ℤ) := by
  rw [zetaBernRatio_eq hm]
  have hnum : bernoulli (2 * m) ≠ 0 := bernoulli_even_ne_zero hm
  have h4_ne : (4 : ℚ) ≠ 0 := by norm_num
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  rw [padicValRat.div hnum (mul_ne_zero h4_ne hm_ne)]
  rw [padicValRat.mul h4_ne hm_ne, padicValRat_four_zero hl, zero_add]
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnm, Nat.cast_zero, sub_zero]
  exact bernoulli_val_of_ndvd hnd

/-! ### Part 3: Adams' Theorem and Unconditional Non-Pole Integrality of `B_{2m} / (4m)` -/

private theorem mul_bernoulli_mem_integer {l j : ℕ} [Fact l.Prime] (hj : 1 ≤ j) :
    ((l : ℚ) * bernoulli (2 * j)) ∈ (Rat.padicValuation l).integer := by
  by_cases hdvd : (l - 1) ∣ (2 * j)
  · rw [Valuation.mem_integer_iff]
    simp [Bernoulli.padicValuation_bernoulli (p := l) (by omega : 0 < j) hdvd,
      ← WithZero.exp_add]
  · have hmem : bernoulli (2 * j) ∈ (Rat.padicValuation l).integer :=
      (Valuation.mem_integer_iff _ _).mpr
        (Rat.padicValuation_le_one_iff.mpr (not_dvd_bernoulli_den hdvd))
    exact Subring.mul_mem _ (natCast_mem _ l) hmem

private theorem pow_div_mem_integer {l M N : ℕ} [Fact l.Prime] (hM : M ≠ 0)
    (hv : multiplicity l M ≤ N) :
    ((l : ℚ) ^ N / (M : ℚ)) ∈ (Rat.padicValuation l).integer := by
  have hp : l.Prime := Fact.out
  let e := multiplicity l M
  let M' := M.divMaxPow l
  have hdecomp : l ^ e * M' = M := Nat.pow_multiplicity_mul_divMaxPow l M
  have hndvd : ¬ (l ∣ M') := Nat.not_dvd_divMaxPow hp.one_lt hM
  have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hM_eq : (M : ℚ) = (l : ℚ) ^ e * (M' : ℚ) := by
    rw [← hdecomp]
    push_cast
    rfl
  have hrw : (l : ℚ) ^ N / (M : ℚ) = (l : ℚ) ^ (N - e) / (M' : ℚ) := by
    rw [hM_eq, div_mul_eq_div_div]
    congr 1
    rw [div_eq_iff (pow_ne_zero e hl_ne), ← pow_add, Nat.sub_add_cancel hv]
  rw [hrw, Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff]
  have hdiv : ((l : ℚ) ^ (N - e) / (M' : ℚ)) = Rat.divInt (l ^ (N - e) : ℤ) (M' : ℤ) := by
    norm_cast
    simp
  rw [hdiv]
  intro hd
  have hd' : (l : ℤ) ∣ (M' : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Rat.den_dvd _ _)
  exact hndvd (Int.natCast_dvd_natCast.mp hd')

private theorem multiplicity_succ_le_pred {l d : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hd : 2 ≤ d) :
    multiplicity l (d + 1) ≤ d - 1 := by
  have hp : l.Prime := Fact.out
  have hpow : d + 1 ≤ l ^ (d - 1) := by
    induction hd with
    | refl =>
      simp only [Nat.reduceSub, pow_one]
      omega
    | @step t ht ih =>
      have ht_ge : 2 ≤ t := ht
      have hih : t + 1 ≤ l ^ (t - 1) := ih
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ]
      have hpos : 1 ≤ l ^ (t - 1) := Nat.one_le_pow (t - 1) l hp.pos
      have hmul : l ^ (t - 1) * 3 ≤ l ^ (t - 1) * l := Nat.mul_le_mul_left _ hl
      omega
  by_contra hgt
  have hlt : d - 1 < multiplicity l (d + 1) := Nat.lt_of_not_ge hgt
  have hdvd : l ^ d ∣ (d + 1) := (multiplicity_dvd_iff_le (by omega)).mpr (by omega)
  have hle : l ^ d ≤ d + 1 := Nat.le_of_dvd (by omega) hdvd
  have hpow2 : l ^ d = l ^ (d - 1) * l := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hpos : 1 ≤ l ^ (d - 1) := Nat.one_le_pow (d - 1) l hp.pos
  have hmul : l ^ (d - 1) * 3 ≤ l ^ (d - 1) * l := Nat.mul_le_mul_left _ hl
  omega

private theorem exists_coprime_pow_not_cong {l m : ℕ} [Fact l.Prime]
    (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    ∃ a : ℕ, Nat.Coprime a l ∧ ¬ ((l : ℤ) ∣ ((a : ℤ) ^ (2 * m) - 1)) := by
  have hp : l.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  have hord : orderOf g = l - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hpow_ne_one : g ^ (2 * m) ≠ 1 := fun heq =>
    hnd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr heq)
  let a : ℕ := (g : ZMod l).val
  have ha_cast : (a : ZMod l) = (g : ZMod l) := ZMod.natCast_zmod_val (g : ZMod l)
  have ha_ne_zero : (a : ZMod l) ≠ 0 := ha_cast ▸ Units.ne_zero g
  refine ⟨a, Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr fun hd =>
      ha_ne_zero ((ZMod.natCast_eq_zero_iff a l).mpr hd)), fun hdvd => ?_⟩
  have hz : (((a : ℤ) ^ (2 * m) - 1 : ℤ) : ZMod l) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hdvd
  push_cast at hz
  rw [ha_cast] at hz
  have hval : ((g ^ (2 * m) : (ZMod l)ˣ) : ZMod l) = 1 := by
    rw [Units.val_pow_eq_pow_val]
    exact sub_eq_zero.mp hz
  exact hpow_ne_one (Units.ext hval)

private theorem power_sum_dvd_of_not_dvd {l m e : ℕ} [Fact l.Prime]
    (hnd : ¬ ((l - 1) ∣ (2 * m))) (hmdvd : l ^ e ∣ m) :
    ((l : ℤ) ^ ((e + 1) + e)) ∣ ∑ k ∈ Finset.range (l ^ (e + 1)), (k : ℤ) ^ (2 * m) := by
  have hp : l.Prime := Fact.out
  let r := e + 1
  let M := l ^ r
  have hM_pos : 0 < M := Nat.pow_pos hp.pos
  have hNeZero : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨a, hacop, hancong⟩ := exists_coprime_pow_not_cong (l := l) (m := m) hnd
  have hacopM : Nat.Coprime a M := hacop.pow_right r
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime a hacopM
  let b : ℕ := ((u⁻¹ : (ZMod M)ˣ) : ZMod M).val
  have hu_val : (u : ZMod M) = (a : ZMod M) := ZMod.coe_unitOfCoprime a hacopM
  have hb_val : (b : ZMod M) = ((u⁻¹ : (ZMod M)ˣ) : ZMod M) := ZMod.natCast_zmod_val _
  have hmod_cancel : ∀ x y : ℕ, (x : ZMod M) * (y : ZMod M) = 1 →
      ∀ k ∈ Finset.range M, (x * ((y * k) % M)) % M = k := by
    intro x y hxy k hk
    have hzmod : (((x * ((y * k) % M)) % M : ℕ) : ZMod M) = (k : ZMod M) := by
      simp only [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hxy, one_mul]
    have hv := congrArg ZMod.val hzmod
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hM_pos),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)] at hv
  have hba1 : (b : ZMod M) * (a : ZMod M) = 1 := by rw [hb_val, ← hu_val, Units.inv_mul]
  have hab1 : (a : ZMod M) * (b : ZMod M) = 1 := by rw [hb_val, ← hu_val, Units.mul_inv]
  have hbij_sum :
      (∑ k ∈ Finset.range M, (((a * k) % M : ℕ) : ℤ) ^ (2 * m)) =
        ∑ k ∈ Finset.range M, (k : ℤ) ^ (2 * m) :=
    Finset.sum_bij' (fun k _ => (a * k) % M) (fun k _ => (b * k) % M)
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hM_pos))
      (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hM_pos))
      (hmod_cancel b a hba1) (hmod_cancel a b hab1) (fun _ _ => rfl)
  have hterm_dvd : ∀ k : ℕ,
      ((l : ℤ) ^ (r + e)) ∣ ((a * k : ℤ) ^ (2 * m) - (((a * k) % M : ℕ) : ℤ) ^ (2 * m)) := by
    intro k
    let y : ℕ := (a * k) % M
    let q : ℕ := (a * k) / M
    have hdivZ : ((M : ℤ) * (q : ℤ) + (y : ℤ)) = (a * k : ℤ) := by
      exact_mod_cast Nat.div_add_mod (a * k) M
    change ((l : ℤ) ^ (r + e)) ∣ ((a * k : ℤ) ^ (2 * m) - (y : ℤ) ^ (2 * m))
    rw [← hdivZ, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun i _ => ?_
    have hMZ : (M : ℤ) = (l : ℤ) ^ r := by simp [M]
    rcases i with _ | j
    · simp only [zero_add, pow_one, Nat.choose_one_right]
      obtain ⟨c, hc⟩ := hmdvd
      have hmZ : ((2 * m : ℕ) : ℤ) = (l : ℤ) ^ e * (2 * (c : ℤ)) := by
        rw [hc]
        push_cast
        ring
      rw [hMZ, hmZ]
      refine ⟨(q : ℤ) * (y : ℤ) ^ (2 * m - 1) * (2 * (c : ℤ)), ?_⟩
      rw [pow_add]
      ring
    · rw [hMZ, mul_pow, ← pow_mul]
      have hexp : r + e ≤ r * (j + 2) := by
        have hr : r = e + 1 := rfl
        nlinarith
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow (l : ℤ) hexp) _) _) _
  let S : ℤ := ∑ k ∈ Finset.range M, (k : ℤ) ^ (2 * m)
  have hmul_dvd : ((l : ℤ) ^ (r + e)) ∣ (((a : ℤ) ^ (2 * m) - 1) * S) := by
    have hdiff : ((a : ℤ) ^ (2 * m) - 1) * S =
        ∑ k ∈ Finset.range M, ((a * k : ℤ) ^ (2 * m) - (((a * k) % M : ℕ) : ℤ) ^ (2 * m)) := by
      rw [Finset.sum_sub_distrib, hbij_sum, sub_mul, one_mul, Finset.mul_sum]
      exact congrArg (· - S) (Finset.sum_congr rfl fun _ _ => (mul_pow _ _ _).symm)
    rw [hdiff]
    exact Finset.dvd_sum fun k _ => hterm_dvd k
  have hp_int : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact ((Prime.coprime_iff_not_dvd hp_int).mpr hancong).pow_left.dvd_of_dvd_mul_left hmul_dvd

open Nat in
private theorem choose_succ_mul_eq {m j d : ℕ} (hd : 2 * j + d = 2 * m) :
    ((choose (2 * m + 1) (2 * j) : ℚ) * ((d + 1 : ℕ) : ℚ)) =
      ((choose (2 * m) (2 * j) : ℚ) * (2 * (m : ℚ) + 1)) := by
  have hnat : choose (2 * m + 1) (2 * j) * (d + 1) =
      choose (2 * m) (2 * j) * (2 * m + 1) := by
    rw [show d + 1 = 2 * m + 1 - 2 * j by omega, mul_comm,
      choose_mul_succ_eq (2 * m) (2 * j), mul_comm]
  have hrat : ((choose (2 * m + 1) (2 * j) : ℚ) * ((d + 1 : ℕ) : ℚ)) =
      ((choose (2 * m) (2 * j) : ℚ) * ((2 * m + 1 : ℕ) : ℚ)) := by exact_mod_cast hnat
  rw [hrat]
  push_cast
  ring

private theorem adams_div_pow_mem_integer {l m e : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) (hmdvd : l ^ e ∣ m) :
    (bernoulli (2 * m) / (l : ℚ) ^ e) ∈ (Rat.padicValuation l).integer := by
  have hp : l.Prime := Fact.out
  have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases Nat.eq_zero_or_pos e with rfl | he_pos
  · simp only [pow_zero, div_one]
    exact (Valuation.mem_integer_iff _ _).mpr
      (Rat.padicValuation_le_one_iff.mpr (not_dvd_bernoulli_den hnd))
  let r := e + 1
  let M := l ^ r
  obtain ⟨T, hT⟩ := power_sum_dvd_of_not_dvd (l := l) (m := m) (e := e) hnd hmdvd
  have hfaul := sum_range_pow M (2 * m)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, show 2 * m + 1 - 2 * m = 1 by omega,
    pow_one] at hfaul
  have h2m1_ne : (((2 * m : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hlast : bernoulli (2 * m) * ((2 * m + 1 : ℕ) : ℚ) * (M : ℚ) / (((2 * m : ℕ) : ℚ) + 1) =
      bernoulli (2 * m) * (M : ℚ) := by
    rw [Nat.cast_add_one (2 * m)]
    field_simp [h2m1_ne]
  rw [hlast] at hfaul
  have hTQ : (∑ k ∈ Finset.range M, (k : ℚ) ^ (2 * m)) = (l : ℚ) ^ (r + e) * (T : ℚ) := by
    exact_mod_cast hT
  rw [hTQ, show (M : ℚ) = (l : ℚ) ^ r by simp [M]] at hfaul
  have hisol : bernoulli (2 * m) / (l : ℚ) ^ e =
      (T : ℚ) - ∑ i ∈ Finset.range (2 * m),
        (bernoulli i * ((2 * m + 1).choose i : ℚ) *
          (l : ℚ) ^ (r * (2 * m + 1 - i)) / (((2 * m : ℕ) : ℚ) + 1)) / (l : ℚ) ^ (r + e) := by
    have hpow_ne : (l : ℚ) ^ (r + e) ≠ 0 := pow_ne_zero _ hl_ne
    have he_ne : (l : ℚ) ^ e ≠ 0 := pow_ne_zero _ hl_ne
    rw [eq_sub_iff_add_eq, ← Finset.sum_div]
    refine (mul_left_inj' hpow_ne).mp ?_
    rw [add_mul, div_mul_cancel₀ _ hpow_ne, mul_comm (T : ℚ), pow_add _ r e]
    have hcancel : bernoulli (2 * m) / (l : ℚ) ^ e * ((l : ℚ) ^ r * (l : ℚ) ^ e) =
        bernoulli (2 * m) * (l : ℚ) ^ r := by field_simp [he_ne]
    rw [hcancel, add_comm, ← pow_add _ r e, hfaul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by rw [pow_mul])
  rw [hisol]
  refine Subring.sub_mem _ (intCast_mem _ T) (Subring.sum_mem _ fun i hi => ?_)
  have hi_lt : i < 2 * m := Finset.mem_range.mp hi
  have hcast2m1 : (((2 * m : ℕ) : ℚ) + 1) = ((2 * m + 1 : ℕ) : ℚ) :=
    (Nat.cast_add_one (2 * m)).symm
  rw [hcast2m1]
  have h2m1_ne' : ((2 * m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rcases i with _ | _ | k
  · simp only [bernoulli_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    have hexp : r + e ≤ r * (2 * m + 1) := by
      have hr : r = e + 1 := rfl
      nlinarith
    have hrw0 : ((l : ℚ) ^ (r * (2 * m + 1)) / ((2 * m + 1 : ℕ) : ℚ)) / (l : ℚ) ^ (r + e) =
        (l : ℚ) ^ (r * (2 * m + 1) - (r + e)) / ((2 * m + 1 : ℕ) : ℚ) := by
      rw [div_right_comm]
      exact congrArg (· / _) (by rw [div_eq_iff (pow_ne_zero _ hl_ne), ← pow_add,
        Nat.sub_add_cancel hexp])
    rw [hrw0]
    refine pow_div_mem_integer (by omega) (le_trans (multiplicity_succ_le_pred hl (by omega)) ?_)
    have hadd_le : (2 * m - 1) + (r + e) ≤ r * (2 * m + 1) := by
      have hr : r = e + 1 := rfl
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      nlinarith
    omega
  · simp only [zero_add, bernoulli_one, Nat.choose_one_right, show 2 * m + 1 - 1 = 2 * m by omega]
    have hexp : r + e ≤ r * (2 * m) := by
      have hr : r = e + 1 := rfl
      nlinarith
    have hrw1 : (-1 / 2 * ((2 * m + 1 : ℕ) : ℚ) * (l : ℚ) ^ (r * (2 * m)) /
          ((2 * m + 1 : ℕ) : ℚ)) / (l : ℚ) ^ (r + e) =
        -((l : ℚ) ^ (r * (2 * m) - (r + e)) / ((2 : ℕ) : ℚ)) := by
      have hpow_ne : (l : ℚ) ^ (r + e) ≠ 0 := pow_ne_zero _ hl_ne
      rw [show (l : ℚ) ^ (r * (2 * m)) =
          (l : ℚ) ^ (r * (2 * m) - (r + e)) * (l : ℚ) ^ (r + e) by
        rw [← pow_add, Nat.sub_add_cancel hexp]]
      field_simp [h2m1_ne', hpow_ne]
      ring
    rw [hrw1]
    refine Subring.neg_mem _ (pow_div_mem_integer (by decide) ?_)
    have hnd2 : ¬ (l ∣ 2) := fun hd2 => by
      have hle2 := Nat.le_of_dvd (by decide) hd2
      omega
    rw [multiplicity_eq_zero_of_not_dvd hnd2]
    exact Nat.zero_le _
  · rcases Nat.even_or_odd (k + 2) with ⟨j, hj⟩ | hodd
    · have hj_eq : k + 2 = 2 * j := by omega
      rw [hj_eq]
      let d := 2 * m - 2 * j
      have hd_ge : 2 ≤ d := by omega
      rw [show 2 * m + 1 - 2 * j = d + 1 by omega]
      let N := r * (d + 1) - (r + e + 1)
      have hexp : r + e + 1 ≤ r * (d + 1) := by
        have hr : r = e + 1 := rfl
        nlinarith
      have hpow_split : (l : ℚ) ^ (r * (d + 1)) =
          (l : ℚ) * (l : ℚ) ^ N * (l : ℚ) ^ (r + e) := by
        rw [show r * (d + 1) = 1 + N + (r + e) by omega, pow_add, pow_add, pow_one]
      have hpow_ne : (l : ℚ) ^ (r + e) ≠ 0 := pow_ne_zero _ hl_ne
      have hch := choose_succ_mul_eq (m := m) (j := j) (d := d) (by omega)
      have hrw_even :
          (bernoulli (2 * j) * ((2 * m + 1).choose (2 * j) : ℚ) *
            (l : ℚ) ^ (r * (d + 1)) / ((2 * m + 1 : ℕ) : ℚ)) / (l : ℚ) ^ (r + e) =
          ((l : ℚ) * bernoulli (2 * j)) *
            (((2 * m).choose (2 * j) : ℚ) * ((l : ℚ) ^ N / ((d + 1 : ℕ) : ℚ))) := by
        have hd_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hcast_d : ((2 * m + 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 1 := by
          push_cast
          ring
        rw [hpow_split, hcast_d]
        field_simp [hpow_ne, hd_ne]
        calc bernoulli (2 * j) * ((2 * m + 1).choose (2 * j) : ℚ) * ((d + 1 : ℕ) : ℚ)
            = bernoulli (2 * j) * (((2 * m + 1).choose (2 * j) : ℚ) * ((d + 1 : ℕ) : ℚ)) := by ring
          _ = bernoulli (2 * j) * (((2 * m).choose (2 * j) : ℚ) * (2 * (m : ℚ) + 1)) := by rw [hch]
          _ = bernoulli (2 * j) * (2 * (m : ℚ) + 1) * ((2 * m).choose (2 * j) : ℚ) := by ring
      rw [hrw_even]
      refine Subring.mul_mem _ (mul_bernoulli_mem_integer (by omega)) ?_
      refine Subring.mul_mem _ (natCast_mem _ _) (pow_div_mem_integer (by omega) ?_)
      refine le_trans (multiplicity_succ_le_pred hl hd_ge) ?_
      have hadd_le : (d - 1) + (r + e + 1) ≤ r * (d + 1) := by
        have hr : r = e + 1 := rfl
        have hd1 : d - 1 + 1 = d := by omega
        nlinarith
      have hN_def : N = r * (d + 1) - (r + e + 1) := rfl
      omega
    · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
      simp

/-- Adams' denominator theorem: for an odd prime `l >= 3`, `1 <= m`, `¬ ((l - 1) | 2m)`, and
`l ^ e | m`, the prime `l` does not divide the denominator of `bernoulli (2 * m) / l ^ e`. -/
theorem adams_div_pow_not_dvd_den {l m e : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) (hmdvd : l ^ e ∣ m) :
    ¬ (l ∣ (bernoulli (2 * m) / (l : ℚ) ^ e).den) := by
  have hmem := adams_div_pow_mem_integer hl hm hnd hmdvd
  exact Rat.padicValuation_le_one_iff.mp ((Valuation.mem_integer_iff _ _).mp hmem)

/-- Adams' valuation inequality: for an odd prime `l >= 3` and `1 <= m` with `¬ ((l - 1) | 2m)`,
`padicValNat l m <= padicValRat l (bernoulli (2 * m))`. -/
theorem adams_bernoulli_val_ge {l m : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    (padicValNat l m : ℤ) ≤ padicValRat l (bernoulli (2 * m)) := by
  have hp : l.Prime := Fact.out
  let e := padicValNat l m
  have hmdvd : l ^ e ∣ m := by
    dsimp [e]
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd l m
  have hden : ¬ (l ∣ (bernoulli (2 * m) / (l : ℚ) ^ e).den) :=
    adams_div_pow_not_dvd_den hl hm hnd hmdvd
  have hnonneg : 0 ≤ padicValRat l (bernoulli (2 * m) / (l : ℚ) ^ e) := by
    rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hden, Nat.cast_zero, sub_zero]
    exact Int.natCast_nonneg _
  have hnum_ne : bernoulli (2 * m) ≠ 0 := bernoulli_even_ne_zero hm
  have hpow_ne : (l : ℚ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [padicValRat.div hnum_ne hpow_ne, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]
    at hnonneg
  omega

/-- Adams' theorem (1878): if `l >= 3` is prime, `1 <= m`, `¬ ((l - 1) | 2m)`, and `l ^ e | m`,
then `l ^ e` divides the numerator of `bernoulli (2 * m)`. -/
theorem adams_dvd_bernoulli_num {l m e : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) (hmdvd : l ^ e ∣ m) :
    ((l : ℤ) ^ e) ∣ (bernoulli (2 * m)).num := by
  have hp : l.Prime := Fact.out
  have hden : ¬ (l ∣ (bernoulli (2 * m) / (l : ℚ) ^ e).den) :=
    adams_div_pow_not_dvd_den hl hm hnd hmdvd
  let q := bernoulli (2 * m) / (l : ℚ) ^ e
  have hber : bernoulli (2 * m) = q * (l : ℚ) ^ e := by
    have hl_ne : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    dsimp [q]
    rw [div_mul_cancel₀ _ (pow_ne_zero e hl_ne)]
  have hcross : (bernoulli (2 * m)).num * (q.den : ℤ) =
      (bernoulli (2 * m)).den * q.num * (l : ℤ) ^ e := by
    have hrat : ((bernoulli (2 * m)).num : ℚ) / ((bernoulli (2 * m)).den : ℚ) =
        ((q.num : ℚ) / (q.den : ℚ)) * (l : ℚ) ^ e := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    have hb_den : ((bernoulli (2 * m)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    have hrat' : ((bernoulli (2 * m)).num : ℚ) * (q.den : ℚ) =
        ((bernoulli (2 * m)).den : ℚ) * (q.num : ℚ) * (l : ℚ) ^ e := by
      rw [div_eq_iff hb_den] at hrat
      rw [hrat]
      field_simp [hq_den]
    exact_mod_cast hrat'
  have hdvd_prod : ((l : ℤ) ^ e) ∣ ((bernoulli (2 * m)).num * (q.den : ℤ)) :=
    ⟨(bernoulli (2 * m)).den * q.num, by linarith⟩
  have hcop_int : IsCoprime ((l : ℤ) ^ e) (q.den : ℤ) := by
    have hcast : ((l ^ e : ℕ) : ℤ) = (l : ℤ) ^ e := Nat.cast_pow l e
    rw [← hcast]
    exact ((hp.coprime_iff_not_dvd.mpr hden).pow_left e).isCoprime
  exact hcop_int.dvd_of_dvd_mul_right hdvd_prod

/-- Unconditional non-pole integrality of `zetaBernRatio m`: for every odd prime `l >= 3` and
`1 <= m` with `¬ ((l - 1) | 2m)`, `0 <= padicValRat l (zetaBernRatio m)` (even when `l | m`). -/
theorem zetaBernRatio_val_nonneg {l m : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    0 ≤ padicValRat l (zetaBernRatio m) := by
  rw [zetaBernRatio_eq hm]
  have hnum : bernoulli (2 * m) ≠ 0 := bernoulli_even_ne_zero hm
  have h4_ne : (4 : ℚ) ≠ 0 := by norm_num
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  rw [padicValRat.div hnum (mul_ne_zero h4_ne hm_ne)]
  rw [padicValRat.mul h4_ne hm_ne, padicValRat_four_zero hl, zero_add]
  rw [padicValRat.of_nat, ← Nat.padicValNat_def]
  have hadams := adams_bernoulli_val_ge (l := l) hl hm hnd
  omega

/-- For every odd prime `l >= 3` and `1 <= m` with `¬ ((l - 1) | 2m)`, `l` does not divide the
denominator of `zetaBernRatio m`. -/
theorem zetaBernRatio_not_dvd_den {l m : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hm : 1 ≤ m) (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    ¬ (l ∣ (zetaBernRatio m).den) := by
  have hp : l.Prime := Fact.out
  have hval : 0 ≤ padicValRat l (zetaBernRatio m) := zetaBernRatio_val_nonneg hl hm hnd
  intro hdvd
  have hmul_pos : 1 ≤ multiplicity l (zetaBernRatio m).den :=
    one_le_multiplicity_of_dvd (Rat.den_nz _) hdvd
  rcases Rat.num_or_den_zero_padicVal (zetaBernRatio m) hp with hnum0 | hden0
  · rw [padicValRat_def, hnum0, Nat.cast_zero, zero_sub] at hval
    omega
  · omega

/-! ### Part 4: Etale `H^2` Valuation Exponent, Herbrand-Ribet Criterion, and Birch-Tate Ratio -/

/-- The Mazur-Wiles and Kurihara `l`-adic valuation exponent of `H^2_et(Spec Z[1 / l], Z_l(2m))`
for an odd prime `l >= 3` and half-weight `m >= 1`: zero on `IsPoleWeight l m`, and
`|v_l(B_{2m} / (4m))|` (which equals `v_l(B_{2m} / (4m))` by Adams' theorem) outside it. -/
noncomputable def herbrandEtaleExp (l m : ℕ) : ℕ :=
  if 3 ≤ l ∧ ¬ ((l - 1) ∣ (2 * m)) then (padicValRat l (zetaBernRatio m)).natAbs else 0

/-- On the von Staudt-Clausen pole locus `IsPoleWeight l m`, `herbrandEtaleExp l m` vanishes. -/
@[scoped simp]
theorem herbrandEtaleExp_of_pole {l m : ℕ} (hp : IsPoleWeight l m) :
    herbrandEtaleExp l m = 0 := by
  simp [herbrandEtaleExp, hp.2]

/-- Outside the pole locus `¬ ((l - 1) | 2m)` for an odd prime `l >= 3` and `1 <= m`, casting
`herbrandEtaleExp l m` to `ℤ` recovers `padicValRat l (zetaBernRatio m)` without truncation. -/
theorem herbrandEtaleExp_cast_eq {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m)
    (hnd : ¬ ((l - 1) ∣ (2 * m))) :
    (herbrandEtaleExp l m : ℤ) = padicValRat l (zetaBernRatio m) := by
  have hnonneg : 0 ≤ padicValRat l (zetaBernRatio m) := zetaBernRatio_val_nonneg hl hm hnd
  rw [herbrandEtaleExp, ite_eq_left ⟨hl, hnd⟩, Int.natAbs_of_nonneg hnonneg]

/-- Unified Mazur-Wiles / Birch-Tate product valuation identity: for every odd prime `l >= 3` and
every `1 <= m`, `v_l(cycTorsionCard l m * zetaBernRatio m) = herbrandEtaleExp l m`. -/
theorem birchTate_prod_padicVal {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    padicValRat l ((cycTorsionCard l m : ℚ) * zetaBernRatio m) = (herbrandEtaleExp l m : ℤ) := by
  by_cases hd : (l - 1) ∣ (2 * m)
  · rw [pole_cancel_padicVal hl hm hd, herbrandEtaleExp_of_pole ⟨hl, hd⟩, Nat.cast_zero]
  · have hnp : ¬ IsPoleWeight l m := fun hp => hd hp.2
    rw [cycTorsionCard_of_not_pole hnp, Nat.cast_one, one_mul, herbrandEtaleExp_cast_eq hl hm hd]

/-- Universal `l`-integrality of the Birch-Tate product `w_{2m}(Q)^{(l)} * B_{2m} / (4m)`: for
every odd prime `l >= 3` and `1 <= m`, `l` never divides `den(cycTorsionCard * zetaBernRatio)`. -/
theorem birchTate_prod_not_dvd_den {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    ¬ (l ∣ ((cycTorsionCard l m : ℚ) * zetaBernRatio m).den) := by
  by_cases hd : (l - 1) ∣ (2 * m)
  · exact pole_cancel_not_dvd_den hl hm hd
  · have hnp : ¬ IsPoleWeight l m := fun hp => hd hp.2
    rw [cycTorsionCard_of_not_pole hnp, Nat.cast_one, one_mul]
    exact zetaBernRatio_not_dvd_den hl hm hd

/-- Global Euler-characteristic exponent identity: for every odd prime `l >= 3` and `1 <= m`, the
difference `herbrandEtaleExp l m - cycTorsionExp l m` equals `padicValRat l (zetaBernRatio m)`. -/
theorem herbrandEtaleExp_sub_eq {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm : 1 ≤ m) :
    (herbrandEtaleExp l m : ℤ) - (cycTorsionExp l m : ℤ) = padicValRat l (zetaBernRatio m) := by
  by_cases hd : (l - 1) ∣ (2 * m)
  · rw [herbrandEtaleExp_of_pole ⟨hl, hd⟩, cycTorsionExp_of_dvd hl hd,
      zetaBernRatio_val_pole hl hm hd]
    push_cast
    omega
  · have hnp : ¬ IsPoleWeight l m := fun hp => hd hp.2
    rw [cycTorsionExp_of_not_pole hnp, Nat.cast_zero, sub_zero]
    exact herbrandEtaleExp_cast_eq hl hm hd

/-- Herbrand-Ribet positivity criterion in the fundamental range `1 <= m` and `2 * m + 3 <= l`:
`1 <= herbrandEtaleExp l m` if and only if `l` divides the numerator of `bernoulli (2 * m)`. -/
theorem herbrand_ribet_pos_iff {l m : ℕ} [Fact l.Prime] (hm : 1 ≤ m) (hml : 2 * m + 3 ≤ l) :
    1 ≤ herbrandEtaleExp l m ↔ (l : ℤ) ∣ (bernoulli (2 * m)).num := by
  have hp : l.Prime := Fact.out
  have hl : 3 ≤ l := by omega
  have hnd : ¬ ((l - 1) ∣ (2 * m)) := by
    intro hd
    have hle : l - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hd
    omega
  have hnm : ¬ (l ∣ m) := by
    intro hd
    have hle : l ≤ m := Nat.le_of_dvd (by omega) hd
    omega
  have hcast : (herbrandEtaleExp l m : ℤ) = (padicValInt l (bernoulli (2 * m)).num : ℤ) := by
    rw [herbrandEtaleExp_cast_eq hl hm hnd, ratio_val_of_not_dvd_m hl hm hnd hnm]
  have heq : herbrandEtaleExp l m = padicValInt l (bernoulli (2 * m)).num :=
    Int.ofNat.inj hcast
  rw [heq]
  have hnum_ne : (bernoulli (2 * m)).num ≠ 0 :=
    Rat.num_ne_zero.mpr (bernoulli_even_ne_zero hm)
  constructor
  · intro hge
    by_contra hnot
    have hzero : padicValInt l (bernoulli (2 * m)).num = 0 :=
      padicValInt.eq_zero_of_not_dvd hnot
    omega
  · intro hdvd
    by_contra hlt
    have hzero : padicValInt l (bernoulli (2 * m)).num = 0 := by omega
    rw [padicValInt.eq_zero_iff] at hzero
    rcases hzero with hp1 | hz0 | hndvd
    · exact hp.ne_one hp1
    · exact hnum_ne hz0
    · exact hndvd hdvd

/-- Regular-prime vanishing criterion in the fundamental range `1 <= m` and `2 * m + 3 <= l`:
`herbrandEtaleExp l m = 0` if and only if `l` does not divide `(bernoulli (2 * m)).num`. -/
theorem herbrand_ribet_zero_iff {l m : ℕ} [Fact l.Prime] (hm : 1 ≤ m) (hml : 2 * m + 3 ≤ l) :
    herbrandEtaleExp l m = 0 ↔ ¬ ((l : ℤ) ∣ (bernoulli (2 * m)).num) := by
  have hpos := herbrand_ribet_pos_iff (l := l) hm hml
  constructor
  · intro hz hdvd
    have h1 : 1 ≤ herbrandEtaleExp l m := hpos.mpr hdvd
    omega
  · intro hndvd
    by_contra hne
    have h1 : 1 ≤ herbrandEtaleExp l m := by omega
    exact hndvd (hpos.mp h1)

/-! ### Part 5: Concrete Bernoulli Benchmarks, Low-Weight Vanishing, `691`, and Sharpness -/

/-- Exact rational value `B_2 = 1 / 6`. -/
theorem bernoulli_two_eq : bernoulli 2 = 1 / 6 := by norm_num [bernoulli_two]

/-- Normalized weight-`2` zeta ratio `zetaBernRatio 1 = 1 / 24` (encoding `-zeta(-1) / 2`). -/
theorem zetaBernRatio_one : zetaBernRatio 1 = 1 / 24 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 1), bernoulli_two_eq]

/-- Exact rational value `B_4 = -1 / 30`. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

/-- Normalized weight-`4` zeta ratio `zetaBernRatio 2 = -1 / 240`. -/
theorem zetaBernRatio_two : zetaBernRatio 2 = -1 / 240 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 2), bernoulli_four_eq]

private theorem bernoulli_odd_three_to_nine :
    bernoulli 3 = 0 ∧ bernoulli 5 = 0 ∧ bernoulli 7 = 0 ∧ bernoulli 9 = 0 :=
  ⟨bernoulli_eq_zero_of_odd (by decide) (by decide),
    bernoulli_eq_zero_of_odd (by decide) (by decide),
    bernoulli_eq_zero_of_odd (by decide) (by decide),
    bernoulli_eq_zero_of_odd (by decide) (by decide)⟩

/-- Exact rational value `B_6 = 1 / 42`. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  rcases bernoulli_odd_three_to_nine with ⟨h3, h5, _, _⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Normalized weight-`6` zeta ratio `zetaBernRatio 3 = 1 / 504`. -/
theorem zetaBernRatio_three : zetaBernRatio 3 = 1 / 504 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 3), bernoulli_six_eq]

/-- Exact rational value `B_8 = -1 / 30`. -/
theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have hsum := sum_bernoulli 9
  rcases bernoulli_odd_three_to_nine with ⟨h3, h5, h7, _⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Normalized weight-`8` zeta ratio `zetaBernRatio 4 = -1 / 480`. -/
theorem zetaBernRatio_four : zetaBernRatio 4 = -1 / 480 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 4), bernoulli_eight_eq]

/-- Exact rational value `B_{10} = 5 / 66`. -/
theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have hsum := sum_bernoulli 11
  rcases bernoulli_odd_three_to_nine with ⟨h3, h5, h7, h9⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7, bernoulli_eight_eq, h9] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Normalized weight-`10` zeta ratio `zetaBernRatio 5 = 1 / 264`. -/
theorem zetaBernRatio_five : zetaBernRatio 5 = 1 / 264 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 5), bernoulli_ten_eq]

/-- Exact rational value `B_{12} = -691 / 2730`. -/
theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have hsum := sum_bernoulli 13
  rcases bernoulli_odd_three_to_nine with ⟨h3, h5, h7, h9⟩
  have h11 : bernoulli 11 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7, bernoulli_eight_eq, h9, bernoulli_ten_eq, h11] at hsum
  norm_num [Nat.choose] at hsum
  linarith

/-- Normalized weight-`12` zeta ratio `zetaBernRatio 6 = -691 / 65520`. -/
theorem zetaBernRatio_six : zetaBernRatio 6 = -691 / 65520 := by
  norm_num [zetaBernRatio_eq (by decide : 1 ≤ 6), bernoulli_twelve_eq]

private theorem padicValRat_nat_zero {l d : ℕ}
    (hnd : ¬ (l ∣ d)) : padicValRat l (d : ℚ) = 0 := by
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hnd]
  rfl

private theorem not_dvd_two_pow_mul_primes {l d a b p q : ℕ} [Fact l.Prime]
    (hl : 3 ≤ l) (hp : p.Prime) (hq : q.Prime) (hfac : d = 2 ^ a * (p ^ b * q))
    (hlp : l ≠ p) (hlq : l ≠ q) : ¬ (l ∣ d) := by
  have hl_prime : l.Prime := Fact.out
  intro hd
  rw [hfac] at hd
  rcases hl_prime.dvd_mul.mp hd with hd2 | hdpq
  · have hle := Nat.le_of_dvd (by decide) (hl_prime.dvd_of_dvd_pow hd2)
    omega
  · rcases hl_prime.dvd_mul.mp hdpq with hdp | hdq
    · rcases (Nat.dvd_prime hp).mp (hl_prime.dvd_of_dvd_pow hdp) with rfl | rfl
      · omega
      · exact hlp rfl
    · rcases (Nat.dvd_prime hq).mp hdq with rfl | rfl
      · omega
      · exact hlq rfl

/-- Universal `K_2(Z)` odd-prime vanishing (`m = 1`): `herbrandEtaleExp l 1 = 0` for `3 <= l`. -/
theorem herbrandEtaleExp_one {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) :
    herbrandEtaleExp l 1 = 0 := by
  by_cases hd : (l - 1) ∣ (2 * 1)
  · exact herbrandEtaleExp_of_pole ⟨hl, hd⟩
  · have hl3 : l ≠ 3 := by
      rintro rfl
      exact hd (by decide)
    have hnd24 : ¬ (l ∣ 24) :=
      not_dvd_two_pow_mul_primes hl (by decide) (by decide) (by decide : 24 = 2 ^ 3 * (3 ^ 0 * 3))
        hl3 hl3
    have hcast := herbrandEtaleExp_cast_eq (l := l) hl (by decide) hd
    rw [zetaBernRatio_one, show (1 / 24 : ℚ) = (((24 : ℕ) : ℚ))⁻¹ by norm_num,
      padicValRat.inv, padicValRat_nat_zero hnd24, neg_zero] at hcast
    exact Int.ofNat.inj hcast

/-- Universal weight-`4` odd-prime vanishing (`m = 2`): `herbrandEtaleExp l 2 = 0` for `3 <= l`. -/
theorem herbrandEtaleExp_two {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) :
    herbrandEtaleExp l 2 = 0 := by
  by_cases hd : (l - 1) ∣ (2 * 2)
  · exact herbrandEtaleExp_of_pole ⟨hl, hd⟩
  · have hl3 : l ≠ 3 := by
      rintro rfl
      exact hd (by decide)
    have hl5 : l ≠ 5 := by
      rintro rfl
      exact hd (by decide)
    have hnd240 : ¬ (l ∣ 240) :=
      not_dvd_two_pow_mul_primes hl (by decide) (by decide)
        (by decide : 240 = 2 ^ 4 * (3 ^ 1 * 5)) hl3 hl5
    have hcast := herbrandEtaleExp_cast_eq (l := l) hl (by decide) hd
    rw [zetaBernRatio_two, show (-1 / 240 : ℚ) = -(((240 : ℕ) : ℚ))⁻¹ by norm_num,
      padicValRat.neg, padicValRat.inv, padicValRat_nat_zero hnd240, neg_zero] at hcast
    exact Int.ofNat.inj hcast

/-- Universal weight-`6` odd-prime vanishing (`m = 3`): `herbrandEtaleExp l 3 = 0` for `3 <= l`. -/
theorem herbrandEtaleExp_three {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) :
    herbrandEtaleExp l 3 = 0 := by
  by_cases hd : (l - 1) ∣ (2 * 3)
  · exact herbrandEtaleExp_of_pole ⟨hl, hd⟩
  · have hl3 : l ≠ 3 := by
      rintro rfl
      exact hd (by decide)
    have hl7 : l ≠ 7 := by
      rintro rfl
      exact hd (by decide)
    have hnd504 : ¬ (l ∣ 504) :=
      not_dvd_two_pow_mul_primes hl (by decide) (by decide)
        (by decide : 504 = 2 ^ 3 * (3 ^ 2 * 7)) hl3 hl7
    have hcast := herbrandEtaleExp_cast_eq (l := l) hl (by decide) hd
    rw [zetaBernRatio_three, show (1 / 504 : ℚ) = (((504 : ℕ) : ℚ))⁻¹ by norm_num,
      padicValRat.inv, padicValRat_nat_zero hnd504, neg_zero] at hcast
    exact Int.ofNat.inj hcast

/-- Universal weight-`8` odd-prime vanishing (`m = 4`): `herbrandEtaleExp l 4 = 0` for `3 <= l`. -/
theorem herbrandEtaleExp_four {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) :
    herbrandEtaleExp l 4 = 0 := by
  by_cases hd : (l - 1) ∣ (2 * 4)
  · exact herbrandEtaleExp_of_pole ⟨hl, hd⟩
  · have hl3 : l ≠ 3 := by
      rintro rfl
      exact hd (by decide)
    have hl5 : l ≠ 5 := by
      rintro rfl
      exact hd (by decide)
    have hnd480 : ¬ (l ∣ 480) :=
      not_dvd_two_pow_mul_primes hl (by decide) (by decide)
        (by decide : 480 = 2 ^ 5 * (3 ^ 1 * 5)) hl3 hl5
    have hcast := herbrandEtaleExp_cast_eq (l := l) hl (by decide) hd
    rw [zetaBernRatio_four, show (-1 / 480 : ℚ) = -(((480 : ℕ) : ℚ))⁻¹ by norm_num,
      padicValRat.neg, padicValRat.inv, padicValRat_nat_zero hnd480, neg_zero] at hcast
    exact Int.ofNat.inj hcast

/-- Universal weight-`10` odd-prime vanishing (`m = 5`): `herbrandEtaleExp l 5 = 0` for `3 <= l`. -/
theorem herbrandEtaleExp_five {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) :
    herbrandEtaleExp l 5 = 0 := by
  by_cases hd : (l - 1) ∣ (2 * 5)
  · exact herbrandEtaleExp_of_pole ⟨hl, hd⟩
  · have hl3 : l ≠ 3 := by
      rintro rfl
      exact hd (by decide)
    have hl11 : l ≠ 11 := by
      rintro rfl
      exact hd (by decide)
    have hnd264 : ¬ (l ∣ 264) :=
      not_dvd_two_pow_mul_primes hl (by decide) (by decide)
        (by decide : 264 = 2 ^ 3 * (3 ^ 1 * 11)) hl3 hl11
    have hcast := herbrandEtaleExp_cast_eq (l := l) hl (by decide) hd
    rw [zetaBernRatio_five, show (1 / 264 : ℚ) = (((264 : ℕ) : ℚ))⁻¹ by norm_num,
      padicValRat.inv, padicValRat_nat_zero hnd264, neg_zero] at hcast
    exact Int.ofNat.inj hcast

/-- Complete low-weight vanishing: `herbrandEtaleExp l m = 0` for `3 <= l` and `1 <= m <= 5`. -/
theorem herbrandEtaleExp_le_five {l m : ℕ} [Fact l.Prime] (hl : 3 ≤ l) (hm1 : 1 ≤ m)
    (hm5 : m ≤ 5) : herbrandEtaleExp l m = 0 := by
  interval_cases m
  · exact herbrandEtaleExp_one hl
  · exact herbrandEtaleExp_two hl
  · exact herbrandEtaleExp_three hl
  · exact herbrandEtaleExp_four hl
  · exact herbrandEtaleExp_five hl

/-- Primality of the irregular Ramanujan-Bernoulli prime `691`. -/
theorem prime_691 : Nat.Prime 691 := by
  norm_num

/-- The irregular prime `691` divides the numerator `-691` of `B_{12}`. -/
theorem dvd_num_bernoulli_twelve : (691 : ℤ) ∣ (bernoulli 12).num := by
  rw [bernoulli_twelve_eq]
  norm_num

/-- Exact `691`-adic valuation of `zetaBernRatio 6 = -691 / 65520`: `v_{691}(B_{12} / 24) = 1`. -/
theorem padicVal_ratio_691_six : padicValRat 691 (zetaBernRatio 6) = 1 := by
  have hp691 : Fact (Nat.Prime 691) := ⟨prime_691⟩
  rw [zetaBernRatio_six]
  have hsplit : (-691 / 65520 : ℚ) = -(((691 : ℕ) : ℚ) / ((65520 : ℕ) : ℚ)) := by norm_num
  rw [hsplit, padicValRat.neg]
  have h691_ne : ((691 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hden_ne : ((65520 : ℕ) : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.div h691_ne hden_ne, padicValRat.self (by decide), padicValRat.of_nat]
  rw [multiplicity_eq_zero_of_not_dvd (by decide), Nat.cast_zero, sub_zero]

/-- At the irregular pair `(l, m) = (691, 6)` (weight `12`), `herbrandEtaleExp 691 6 = 1`. -/
theorem herbrandEtaleExp_691_six : herbrandEtaleExp 691 6 = 1 := by
  have hp691 : Fact (Nat.Prime 691) := ⟨prime_691⟩
  have hnd : ¬ ((691 - 1) ∣ (2 * 6)) := by decide
  have hcast := herbrandEtaleExp_cast_eq (l := 691) (m := 6) (by decide) (by decide) hnd
  rw [padicVal_ratio_691_six] at hcast
  exact Int.ofNat.inj hcast

/-- Sharpness of `2 * m + 3 <= l` in `herbrand_ribet_pos_iff` at `(l, m) = (5, 5)`. -/
theorem sharp_range_five_ten :
    ¬ ((5 - 1) ∣ (2 * 5)) ∧ (5 : ℤ) ∣ (bernoulli 10).num ∧ herbrandEtaleExp 5 5 = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, ?_, herbrandEtaleExp_five (by decide)⟩
  rw [bernoulli_ten_eq]
  norm_num

/-- Sharpness of `¬ ((l - 1) | 2m)` in `zetaBernRatio_val_nonneg` at `(l, m) = (5, 2)`. -/
theorem sharp_pole_five_four :
    IsPoleWeight 5 2 ∧ padicValRat 5 (zetaBernRatio 2) = -1 ∧ 5 ∣ (zetaBernRatio 2).den := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv5 : padicValNat 5 4 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · rw [zetaBernRatio_val_pole (by decide) (by decide) (by decide), hv5]
    norm_num
  · rw [zetaBernRatio_two]
    norm_num

/-- Sharpness of `cycTorsionCard 3 1 = 3` at `(l, m) = (3, 1)` for `zetaBernRatio 1 = 1 / 24`. -/
theorem sharp_pole_three_two :
    cycTorsionCard 3 1 = 3 ∧ padicValRat 3 (zetaBernRatio 1) = -1 ∧
      padicValRat 3 ((cycTorsionCard 3 1 : ℚ) * zetaBernRatio 1) = 0 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hv3 : padicValNat 3 2 = 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by decide)]
  refine ⟨?_, ?_, pole_cancel_padicVal (by decide) (by decide) (by decide)⟩
  · rw [cycTorsionCard, cycTorsionExp_of_dvd (by decide) (by decide), hv3, add_zero, pow_one]
  · rw [zetaBernRatio_val_pole (by decide) (by decide) (by decide), hv3]
    norm_num

end NumberTheory.IwasawaTheory.HerbrandBernoulliValuation
