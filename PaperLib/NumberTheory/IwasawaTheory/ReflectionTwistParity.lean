module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.ZMod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum.Prime

/-!
# Kummer–Spiegelung Twist Reflection and Cyclotomic Parity Splitting

This module develops the algebraic Kummer–Spiegelung twist-reflection formalism, Hensel–Teichmüller
character lifting from `(ZMod l)ˣ` to `(ZMod (l ^ k))ˣ`, involution plus/minus eigenspace
decomposition, `(ZMod l)ˣ`-isotypic group-ring projectors, Pontryagin-dual cardinality reflection,
and Stickelberger–Bernoulli regular-prime vanishing over concrete modular rings.

## Mathematical overview

Let `l` be an odd prime and `k ≥ 1`. In cyclotomic Iwasawa theory, the Galois group of the `l`-th
cyclotomic extension identifies canonically with `(ZMod l)ˣ`, and its action on `l ^ k`-torsion
modules factors through the Hensel–Teichmüller character `teichLift : (ZMod l)ˣ →* (ZMod (l ^ k))ˣ`.
Under `-1 ∈ (ZMod l)ˣ`, every `ZMod (l ^ k)`-module splits into `plusSub` and `minusSub` and into
`(ZMod l)ˣ`-eigenspaces `eigenSub` cut out by `isotypicEndo`. Under `SpiegelungPairing` with
`IsSpiegelungEquiv` and `IsLeftNondegen`, Pontryagin duality (`natCard_dual_zmod`) shows that the
cardinality of a weight-`2 * m` module `M` divides the cardinality of the `(1 - 2 * m)`-minus
component of `N` (`card_dvd_spiegelDual_eigen`), with equality under `IsPerfectSpiegelung`
(`card_eq_of_perfectSpiegelung`), yielding unconditional vanishing at every `IsRegularPair l m`
(`spiegel_card_eq_one_of_reg`), universally at weights `2` and `4`, and failing sharply at `l = 2`
(`sharpness_char_two_involution`) and `(l, m) = (691, 6)` (`sharpness_irreg_691_nonvanish`).

## Main declarations

- `neg_one_sq_units`, `neg_one_ne_one_units`, `teichLift`, `teichLift_val_def`,
  `teichLift_cast_mod`, `teichLift_injective`, `teichLift_pow_pred`, `teichLift_neg_one`: units
  parity and the Hensel–Teichmüller multiplicative lift `(ZMod l)ˣ →* (ZMod (l ^ k))ˣ`.
- `spiegelDual`, `spiegelDual_involutive`, `spiegelDual_even_iff_odd`, `spiegelDual_zpow_mul`,
  `neg_one_zpow_even_weight`, `neg_one_zpow_spiegelDual`, `teichLift_spiegel_parity`: integer
  Kummer–Spiegelung exponent duality `i ↦ 1 - i` and parity reversal at `-1`.
- `ordModUnit`, `twoModUnit`, `IsInvolutionEndo`, `isInvolutionEndo_neg_one`, `plusProj`,
  `minusProj`, `plusSub`, `minusSub`, `isCompl_plusSub_minusSub`, `eigenSub`, `HasEigenWeight`,
  `isotypicEndo`, `isotypicEndo_equivariant`, `teichLift_char_sum_dvd`,
  `teichLift_char_sum_eq_zero`, `isotypicEndo_idem`, `isotypicEndo_orthog`,
  `isotypicEndo_sum_range`, `range_isotypicEndo_eq`, `isotypicEndo_spiegel_minus`: plus/minus
  splitting, `(ZMod l)ˣ`-isotypic projectors, and minus-submodule containment.
- `SpiegelungPairing`, `IsSpiegelungEquiv`, `IsLeftNondegen`, `IsPerfectSpiegelung`,
  `spiegelung_eigen_orthog`, `spiegelung_teich_orthog`, `spiegelung_pair_proj_eq`,
  `spiegelDualMap`, `spiegelDualMap_injective`, `subsingleton_of_spiegel_zero`,
  `card_eq_one_of_spiegel_zero`, `natCard_dual_zmod`, `card_dvd_spiegelDual_eigen`,
  `spiegelDualEquiv`, `card_eq_of_perfectSpiegelung`: Kummer–Spiegelung bilinear duality.
- `IsRegularPair`, `regBernoulliUnit`, `eigenSub_bot_of_stickelberger`,
  `spiegel_subsingleton_of_reg`, `spiegel_card_eq_one_of_reg`, `isRegularPair_one`,
  `isRegularPair_two`, `spiegel_card_one_weight_two`, `spiegel_card_one_weight_four`,
  `scalarTwistAct`, `prodTwistAct`, `spiegelFivePair`, `spiegelSevenSq`, `spiegelIrregPair`,
  `sharpness_char_two_involution`, `sharpness_irreg_691_nonvanish`: regular-prime vanishing,
  closed producers, and sharpness counterexamples.

## References

- K. Iwasawa (1972), *Lectures on p-Adic L-Functions*, Ann. of Math. Stud. 74, Princeton Univ.
  Press, Ch. 6.
- L. C. Washington (1997), *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer,
  Thm. 6.17 and Thm. 10.9.
- M. Kurihara (1992), *Compos. Math.* 81, 223–236, §1, and *Invent. Math.* 110, 223–236, §2.
-/

@[expose] public section

namespace NumberTheory.IwasawaTheory.ReflectionTwistParity

/-! ### Section 1: Hensel–Teichmüller Multiplicative Lift and Spiegelung Dual Exponents -/

/-- Complex conjugation `-1` in `(ZMod l)ˣ` squares to `1`. -/
@[scoped simp] theorem neg_one_sq_units (l : ℕ) : ((-1 : (ZMod l)ˣ) ^ 2) = 1 :=
  Units.ext (by simp)

/-- For every modulus `l ≥ 3`, the unit `-1` in `(ZMod l)ˣ` is distinct from `1`. -/
theorem neg_one_ne_one_units {l : ℕ} (hl : 3 ≤ l) : (-1 : (ZMod l)ˣ) ≠ 1 := by
  intro h_eq
  have hval : (-1 : ZMod l) = 1 := congrArg Units.val h_eq
  have htwo : ((2 : ℕ) : ZMod l) = 0 := by
    rw [Nat.cast_ofNat]
    calc (2 : ZMod l) = 1 + 1 := by ring
      _ = (-1 : ZMod l) + 1 := by rw [hval]
      _ = 0 := neg_add_cancel 1
  have hle : l ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 l).mp htwo)
  omega

/-- Hensel congruence for `l`-powerth powers modulo `l ^ (j + 1)`. -/
private theorem hensel_pow_dvd {l : ℕ} (hl : 1 ≤ l) {a b : ℤ} (hab : (l : ℤ) ∣ a - b) :
    ∀ j : ℕ, ((l : ℤ) ^ (j + 1)) ∣ a ^ (l ^ j) - b ^ (l ^ j)
  | 0 => by simpa using hab
  | j + 1 => by
      set A : ℤ := a ^ (l ^ j)
      set B : ℤ := b ^ (l ^ j)
      obtain ⟨q, hq⟩ := hensel_pow_dvd hl hab j
      have hl_AB : (l : ℤ) ∣ A - B :=
        dvd_trans ⟨(l : ℤ) ^ j, by rw [pow_succ, mul_comm]⟩ ⟨q, hq⟩
      have hAB_mod : (A : ZMod l) = (B : ZMod l) := by
        have hz : ((A - B : ℤ) : ZMod l) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) l).mpr hl_AB
        rw [Int.cast_sub] at hz
        exact sub_eq_zero.mp hz
      set S : ℤ := ∑ i ∈ Finset.range l, A ^ i * B ^ (l - 1 - i)
      have hS_mod : (S : ZMod l) = 0 := by
        simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, hAB_mod]
        have hterm : ∀ i ∈ Finset.range l,
            (B : ZMod l) ^ i * (B : ZMod l) ^ (l - 1 - i) = (B : ZMod l) ^ (l - 1) := by
          intro i hi
          rw [← pow_add]
          have hi_lt : i < l := Finset.mem_range.mp hi
          have hexp : i + (l - 1 - i) = l - 1 := by omega
          rw [hexp]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          CharP.cast_eq_zero (ZMod l) l, zero_mul]
      obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd S l).mp hS_mod
      have hfac : a ^ (l ^ (j + 1)) - b ^ (l ^ (j + 1)) = S * (A - B) := by
        have hexp : a ^ (l ^ (j + 1)) - b ^ (l ^ (j + 1)) = A ^ l - B ^ l := by
          simp only [A, B, pow_succ, pow_mul]
        rw [hexp, ← geom_sum₂_mul A B l]
      rw [hfac, hr, hq]
      refine ⟨r * q, ?_⟩
      rw [pow_succ ((l : ℤ)) (j + 1)]
      ring

/-- Independence of integer representative for the `l ^ (k - 1)`-th power in `ZMod (l ^ k)`. -/
private theorem teich_int_congr {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) (u : (ZMod l)ˣ) (a : ℤ) (ha :
    (a : ZMod l) = u.val) : (a : ZMod (l ^ k)) ^ (l ^ (k - 1)) = (u.val.val : ZMod (l ^ k)) ^ (l ^
    (k - 1)) := by
  have _ : NeZero l := ⟨by omega⟩
  have hu_cast : (((u.val.val : ℕ) : ℤ) : ZMod l) = u.val := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz : ((a - (u.val.val : ℤ) : ℤ) : ZMod l) = 0 := by
    rw [Int.cast_sub, ha, hu_cast, sub_self]
  have hdvd_lk : ((l ^ k : ℕ) : ℤ) ∣ a ^ (l ^ (k - 1)) - (u.val.val : ℤ) ^ (l ^ (k - 1)) := by
    rw [Nat.cast_pow]
    have hstep := hensel_pow_dvd hl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp hz) (k - 1)
    rwa [Nat.sub_add_cancel hk] at hstep
  have hmod : (((a ^ (l ^ (k - 1)) - (u.val.val : ℤ) ^ (l ^ (k - 1)) : ℤ)) : ZMod (l ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ k)).mpr hdvd_lk
  rw [Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_natCast] at hmod
  exact sub_eq_zero.mp hmod

/-- Multiplicativity of the `l ^ (k - 1)`-th power lift on `(ZMod l)ˣ`. -/
private theorem teich_pow_mul {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) (u v : (ZMod l)ˣ) : (((u *
    v).val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))) = ((u.val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))) *
    ((v.val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))) := by
  have _ : NeZero l := ⟨by omega⟩
  set a : ℤ := (u.val.val : ℤ) * (v.val.val : ℤ)
  have ha : (a : ZMod l) = (u * v).val := by
    simp only [a, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_mul]
  rw [← teich_int_congr hl hk (u * v) a ha]
  simp only [a, Int.cast_mul, Int.cast_natCast, mul_pow]

/-- Identity preservation of the `l ^ (k - 1)`-th power lift on `(ZMod l)ˣ`. -/
private theorem teich_pow_one {l k : ℕ} (hl : 1 ≤ l) (hk : 1 ≤ k) : (((1 : (ZMod l)ˣ).val.val :
    ZMod (l ^ k)) ^ (l ^ (k - 1))) = 1 := by
  rw [← teich_int_congr hl hk 1 1 (by simp)]
  simp

/-- Canonical Hensel–Teichmüller multiplicative character lifting `(ZMod l)ˣ` into `(ZMod (l ^
k))ˣ` for any prime `l` and level `k ≥ 1`. -/
def teichLift (l k : ℕ) [Fact l.Prime] (hk : 1 ≤ k) : (ZMod l)ˣ →* (ZMod (l ^ k))ˣ :=
  let _ := hk
  { toFun := fun u =>
      { val := (u.val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))
        inv := ((u⁻¹).val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))
        val_inv := by
          have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
          rw [← teich_pow_mul hl1 hk u u⁻¹, mul_inv_cancel, teich_pow_one hl1 hk]
        inv_val := by
          have hl1 : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
          rw [← teich_pow_mul hl1 hk u⁻¹ u, inv_mul_cancel, teich_pow_one hl1 hk] }
    map_one' := by exact Units.ext (teich_pow_one (Fact.out : l.Prime).one_lt.le hk)
    map_mul' := fun u v => by
      exact Units.ext (teich_pow_mul (Fact.out : l.Prime).one_lt.le hk u v) }

/-- Underlying `ZMod (l ^ k)` value of `teichLift l k hk u`. -/
@[scoped simp] theorem teichLift_val_def (l k : ℕ) [Fact l.Prime] (hk : 1 ≤ k) (u : (ZMod l)ˣ) :
    (teichLift l k hk u).val = (u.val.val : ZMod (l ^ k)) ^ (l ^ (k - 1)) := rfl

/-- Iterating the Frobenius `l`-th power on `ZMod l` fixes every element. -/
private theorem zmod_pow_prime_pow (l : ℕ) [Fact l.Prime] (x : ZMod l) :
    ∀ j : ℕ, x ^ (l ^ j) = x
  | 0 => by simp
  | j + 1 => by rw [pow_succ, pow_mul, zmod_pow_prime_pow l x j, ZMod.pow_card]

/-- Reducing `teichLift l k hk u` modulo `l` via `ZMod.castHom` recovers `u.val : ZMod l`. -/
theorem teichLift_cast_mod (l k : ℕ) [Fact l.Prime] (hk : 1 ≤ k) (u : (ZMod l)ˣ) : ZMod.castHom
    (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l) (teichLift l k hk u).val = u.val := by
  rw [teichLift_val_def, map_pow, map_natCast, ZMod.natCast_zmod_val]
  exact zmod_pow_prime_pow l u.val (k - 1)

/-- The Hensel–Teichmüller homomorphism `teichLift l k hk` is injective for every `k ≥ 1`. -/
theorem teichLift_injective (l k : ℕ) [Fact l.Prime] (hk : 1 ≤ k) : Function.Injective (teichLift
    l k hk) := by
  intro u v huv
  ext
  have hmod := congrArg (ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l))
    (congrArg Units.val huv)
  rwa [teichLift_cast_mod, teichLift_cast_mod] at hmod

/-- Every value in the image of `teichLift l k hk` has multiplicative exponent dividing `l - 1`. -/
theorem teichLift_pow_pred (l k : ℕ) [Fact l.Prime] (hl : 2 ≤ l) (hk : 1 ≤ k) (u : (ZMod l)ˣ) :
    (teichLift l k hk u) ^ (l - 1) = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, teichLift_val_def]
  have hfermat : (u.val : ZMod l) ^ (l - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (Units.ne_zero u)
  set a : ℤ := (u.val.val : ℤ) ^ (l - 1)
  have ha_mod : ((a - 1 : ℤ) : ZMod l) = 0 := by
    simp only [a, Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
      Int.cast_one, hfermat, sub_self]
  have hdvd_nat : ((l ^ k : ℕ) : ℤ) ∣ a ^ (l ^ (k - 1)) - 1 := by
    rw [Nat.cast_pow]
    have hstep := hensel_pow_dvd (Nat.one_le_of_lt hl)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp ha_mod) (k - 1)
    rwa [Nat.sub_add_cancel hk, one_pow] at hstep
  have hmod_lk : (((a ^ (l ^ (k - 1)) - 1 : ℤ)) : ZMod (l ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (l ^ k)).mpr hdvd_nat
  rw [Int.cast_sub, Int.cast_one] at hmod_lk
  calc ((u.val.val : ZMod (l ^ k)) ^ (l ^ (k - 1))) ^ (l - 1)
      = ((u.val.val : ZMod (l ^ k)) ^ (l - 1)) ^ (l ^ (k - 1)) := by
          rw [← pow_mul, mul_comm, pow_mul]
    _ = ((a ^ (l ^ (k - 1)) : ℤ) : ZMod (l ^ k)) := by simp [a]
    _ = 1 := sub_eq_zero.mp hmod_lk

/-- For every odd prime `l ≥ 3` and `k ≥ 1`, `teichLift l k hk` maps `-1` to `-1`. -/
theorem teichLift_neg_one (l k : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (hk : 1 ≤ k) : teichLift l k hk
    (-1) = -1 := by
  ext
  rw [teichLift_val_def, ← teich_int_congr (by omega) hk (-1) (-1) (by simp)]
  have hl_odd : Odd l := (Fact.out : l.Prime).eq_two_or_odd'.resolve_left (by omega)
  rw [Int.cast_neg, Int.cast_one, (Odd.pow hl_odd).neg_one_pow, Units.val_neg, Units.val_one]

/-- Integer Kummer–Spiegelung dual exponent `i ↦ 1 - i`. -/
def spiegelDual (i : ℤ) : ℤ := 1 - i

/-- `spiegelDual` is an involution on `ℤ`. -/
@[scoped simp]
theorem spiegelDual_involutive (i : ℤ) : spiegelDual (spiegelDual i) = i := by simp [spiegelDual]

/-- Kummer–Spiegelung duality reverses integer parity: `i` is even iff `spiegelDual i` is odd. -/
theorem spiegelDual_even_iff_odd (i : ℤ) : Even i ↔ Odd (spiegelDual i) := by
  refine ⟨fun ⟨m, hm⟩ => ⟨-m, ?_⟩, fun ⟨m, hm⟩ => ⟨-m, ?_⟩⟩
  · rw [hm, spiegelDual]
    ring
  · have hi : i = 1 - spiegelDual i := by simp [spiegelDual]
    rw [hi, hm]
    ring

/-- Complementary powers `u ^ i` and `u ^ spiegelDual i` multiply to `u` in a commutative group. -/
theorem spiegelDual_zpow_mul {G : Type*} [CommGroup G] (u : G) (i : ℤ) : u ^ i * u ^ spiegelDual i
    = u := by
  rw [spiegelDual, ← zpow_add, add_sub_cancel, zpow_one]

/-- If `u : Rˣ` satisfies `u.val = -1`, then every even power `u ^ (2 * m)` has value `1`. -/
theorem neg_one_zpow_even_weight {R : Type*} [CommRing R] (u : Rˣ) (hu : u.val = -1) (m : ℤ) : (u
    ^ (2 * m)).val = 1 := by
  have hsq : u ^ (2 : ℤ) = 1 := Units.ext (by
    rw [zpow_two, Units.val_mul, hu, Units.val_one]
    ring)
  rw [zpow_mul, hsq, one_zpow, Units.val_one]

/-- If `u : Rˣ` satisfies `u.val = -1`, then `u ^ spiegelDual (2 * m)` has value `-1`. -/
theorem neg_one_zpow_spiegelDual {R : Type*} [CommRing R] (u : Rˣ) (hu : u.val = -1) (m : ℤ) : (u
    ^ spiegelDual (2 * m)).val = -1 := by
  have hprod : u ^ (2 * m) * u ^ spiegelDual (2 * m) = u := spiegelDual_zpow_mul u (2 * m)
  have hev : u ^ (2 * m) = 1 := Units.ext (neg_one_zpow_even_weight u hu m)
  rw [hev, one_mul] at hprod
  rw [hprod, hu]

/-- Kummer–Spiegelung parity split of `teichLift l k hk (-1)` for odd primes `l ≥ 3`. -/
theorem teichLift_spiegel_parity (l k : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (hk : 1 ≤ k) (m : ℤ) :
    ((teichLift l k hk (-1)) ^ (2 * m)).val = 1 ∧ ((teichLift l k hk (-1)) ^ spiegelDual (2 *
    m)).val = -1 ∧ (teichLift l k hk (-1)) ^ (2 * m) * (teichLift l k hk (-1)) ^ spiegelDual (2 *
    m) = -1 := by
  have hneg : (teichLift l k hk (-1)).val = -1 := by
    rw [teichLift_neg_one l k hl hk, Units.val_neg, Units.val_one]
  refine ⟨neg_one_zpow_even_weight _ hneg m, neg_one_zpow_spiegelDual _ hneg m, ?_⟩
  rw [spiegelDual_zpow_mul, teichLift_neg_one l k hl hk]

/-! ### Section 2: Plus/Minus Involution Splitting and `(ZMod l)ˣ`-Isotypic Projectors -/

/-- Any `z : ZMod (l ^ k)` with nonzero residue in `ZMod l` is a unit. -/
private theorem isUnit_of_castMod_ne_zero {l k : ℕ} [Fact l.Prime] (hk : 1 ≤ k) (z : ZMod (l ^ k))
    (hz : ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l) z ≠ 0) : IsUnit z := by
  have hp : l.Prime := Fact.out
  have _ : NeZero (l ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hn_mod : ((z.val : ℕ) : ZMod l) ≠ 0 := fun hzero => hz (by
    rw [← ZMod.natCast_zmod_val z, map_natCast, hzero])
  have hndvd : ¬ (l ∣ z.val) := fun hd => hn_mod ((ZMod.natCast_eq_zero_iff z.val l).mpr hd)
  refine ⟨ZMod.unitOfCoprime z.val (((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k), ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Canonical unit in `(ZMod (l ^ k))ˣ` representing `(l - 1 : ℕ)` for `l ≥ 2` and `k ≥ 1`. -/
def ordModUnit (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) : (ZMod (l ^ k))ˣ :=
  let _ := hk
  ZMod.unitOfCoprime (l - 1) (by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hcop : (l - 1).Coprime l := by
      rw [hm, Nat.add_sub_cancel, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right m
    exact hcop.pow_right k)

/-- Underlying value of `ordModUnit l k hl hk` in `ZMod (l ^ k)`. -/
@[scoped simp] theorem ordModUnit_val (l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) : (ordModUnit l k hl
    hk).val = ((l - 1 : ℕ) : ZMod (l ^ k)) := by
  unfold ordModUnit
  exact ZMod.coe_unitOfCoprime _ _

/-- Canonical unit in `(ZMod (l ^ k))ˣ` representing `2` for any odd prime `l ≥ 3` and `k ≥ 1`. -/
def twoModUnit (l k : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (hk : 1 ≤ k) : (ZMod (l ^ k))ˣ :=
  let _ := hk
  ZMod.unitOfCoprime 2 (by
    have hndvd : ¬ (l ∣ 2) := fun hd => by
      have hle : l ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    exact (((Fact.out : l.Prime).coprime_iff_not_dvd.mpr hndvd).symm).pow_right k)

/-- Underlying value of `twoModUnit l k hl hk` in `ZMod (l ^ k)`. -/
@[scoped simp] theorem twoModUnit_val (l k : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (hk : 1 ≤ k) :
    (twoModUnit l k hl hk).val = 2 := by
  unfold twoModUnit
  rw [ZMod.coe_unitOfCoprime, Nat.cast_ofNat]

section InvolutionSplitting

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate expressing that an `R`-linear endomorphism `J : A →ₗ[R] A` is an involution. -/
def IsInvolutionEndo (J : A →ₗ[R] A) : Prop := J ∘ₗ J = LinearMap.id

/-- Evaluating `ρ (-1)` for any `(ZMod l)ˣ`-representation yields an `R`-linear involution. -/
theorem isInvolutionEndo_neg_one {l : ℕ} (ρ : (ZMod l)ˣ →* (A →ₗ[R] A)) : IsInvolutionEndo (ρ
    (-1)) := by
  unfold IsInvolutionEndo
  ext x
  change (ρ (-1) * ρ (-1)) x = x
  rw [← map_mul, ← sq, neg_one_sq_units, map_one]
  rfl

/-- Plus-space linear projector `x ↦ u2⁻¹ • (x + J x)` associated to `J` and `u2 : Rˣ`. -/
def plusProj (J : A →ₗ[R] A) (u2 : Rˣ) : A →ₗ[R] A where
  toFun x := u2.inv • (x + J x)
  map_add' x y := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, ← smul_add, smul_comm u2.inv r]

/-- Minus-space linear projector `x ↦ u2⁻¹ • (x - J x)` associated to `J` and `u2 : Rˣ`. -/
def minusProj (J : A →ₗ[R] A) (u2 : Rˣ) : A →ₗ[R] A where
  toFun x := u2.inv • (x - J x)
  map_add' x y := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, ← smul_sub, smul_comm u2.inv r]

/-- Pointwise formula for `plusProj`. -/
@[scoped simp] theorem plusProj_apply (J : A →ₗ[R] A) (u2 : Rˣ) (x : A) : plusProj J u2 x = u2.inv
    • (x + J x) := rfl

/-- Pointwise formula for `minusProj`. -/
@[scoped simp] theorem minusProj_apply (J : A →ₗ[R] A) (u2 : Rˣ) (x : A) : minusProj J u2 x =
    u2.inv • (x - J x) := rfl

/-- The `+1`-eigenspace submodule `{ x : A | J x = x }` cut out as `ker (J - id)`. -/
def plusSub (J : A →ₗ[R] A) : Submodule R A := LinearMap.ker (J - LinearMap.id)

/-- The `-1`-eigenspace submodule `{ x : A | J x = -x }` cut out as `ker (J + id)`. -/
def minusSub (J : A →ₗ[R] A) : Submodule R A := LinearMap.ker (J + LinearMap.id)

/-- Membership in `plusSub J` holds if and only if `J x = x`. -/
@[scoped simp] theorem mem_plusSub_iff (J : A →ₗ[R] A) (x : A) : x ∈ plusSub J ↔ J x = x := by
  simp [plusSub, sub_eq_zero]

/-- Membership in `minusSub J` holds if and only if `J x = -x`. -/
@[scoped simp] theorem mem_minusSub_iff (J : A →ₗ[R] A) (x : A) : x ∈ minusSub J ↔ J x = -x := by
  simp [minusSub, add_eq_zero_iff_eq_neg]

/-- When `u2.val = 2`, `plusProj J u2` and `minusProj J u2` sum to `LinearMap.id`. -/
theorem plusProj_add_minusProj (J : A →ₗ[R] A) (u2 : Rˣ) (hu2 : u2.val = 2) : plusProj J u2 +
    minusProj J u2 = LinearMap.id := by
  ext x
  simp only [LinearMap.add_apply, plusProj_apply, minusProj_apply, LinearMap.id_apply, ← smul_add]
  have hsum : (x + J x) + (x - J x) = (2 : R) • x := by
    rw [two_smul]
    abel
  rw [hsum, ← hu2, smul_smul, u2.inv_val, one_smul]

/-- Pointwise involution evaluation helper `J (J x) = x`. -/
private theorem involution_apply_apply {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (x : A) : J (J x)
    = x := by simpa using LinearMap.congr_fun hJ x

/-- Idempotency of `plusProj J u2` for any involution `J` and invertible `2`. -/
theorem plusProj_idem {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) (hu2 : u2.val = 2) :
    plusProj J u2 ∘ₗ plusProj J u2 = plusProj J u2 := by
  ext x
  simp only [LinearMap.comp_apply, plusProj_apply, map_smul, map_add, involution_apply_apply hJ]
  have htwice : (x + J x) + (J x + x) = (2 : R) • (x + J x) := by
    rw [two_smul]
    abel
  have hu_inv : u2.inv * u2.inv * u2.val = u2.inv := by rw [mul_assoc, u2.inv_val, mul_one]
  rw [← smul_add, htwice, ← hu2, smul_smul, smul_smul, hu_inv]

/-- Idempotency of `minusProj J u2` for any involution `J` and invertible `2`. -/
theorem minusProj_idem {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) (hu2 : u2.val = 2) :
    minusProj J u2 ∘ₗ minusProj J u2 = minusProj J u2 := by
  ext x
  simp only [LinearMap.comp_apply, minusProj_apply, map_smul, map_sub, involution_apply_apply hJ]
  have htwice : (x - J x) - (J x - x) = (2 : R) • (x - J x) := by
    rw [two_smul]
    abel
  have hu_inv : u2.inv * u2.inv * u2.val = u2.inv := by rw [mul_assoc, u2.inv_val, mul_one]
  rw [← smul_sub, htwice, ← hu2, smul_smul, smul_smul, hu_inv]

/-- Orthogonality `plusProj ∘ₗ minusProj = 0` for any involution `J`. -/
theorem plusProj_comp_minusProj {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) : plusProj J
    u2 ∘ₗ minusProj J u2 = 0 := by
  ext x
  rw [LinearMap.comp_apply, plusProj_apply, minusProj_apply, map_smul, map_sub,
    involution_apply_apply hJ, ← smul_add]
  have hcancel : (x - J x) + (J x - x) = 0 := by abel
  rw [hcancel, smul_zero, smul_zero, LinearMap.zero_apply]

/-- The image of `plusProj J u2` equals the `+1`-eigenspace `plusSub J`. -/
theorem range_plusProj_eq_plusSub {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) (hu2 :
    u2.val = 2) : LinearMap.range (plusProj J u2) = plusSub J := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    rw [mem_plusSub_iff, plusProj_apply, map_smul, map_add, involution_apply_apply hJ, add_comm]
  · rw [mem_plusSub_iff] at hx
    exact ⟨x, by rw [plusProj_apply, hx, ← two_smul R x, ← hu2, smul_smul, u2.inv_val, one_smul]⟩

/-- The image of `minusProj J u2` equals the `-1`-eigenspace `minusSub J`. -/
theorem range_minusProj_eq_minusSub {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) (hu2 :
    u2.val = 2) : LinearMap.range (minusProj J u2) = minusSub J := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    rw [mem_minusSub_iff, minusProj_apply, map_smul, map_sub, involution_apply_apply hJ,
      ← smul_neg, neg_sub]
  · rw [mem_minusSub_iff] at hx
    have hsub : x - -x = (2 : R) • x := by
      rw [two_smul]
      abel
    exact ⟨x, by rw [minusProj_apply, hx, hsub, ← hu2, smul_smul, u2.inv_val, one_smul]⟩

/-- Whenever `J` is an involution and `2` is invertible in `R`, `plusSub J` and `minusSub J` are
complementary submodules (`IsCompl (plusSub J) (minusSub J)`). -/
theorem isCompl_plusSub_minusSub {J : A →ₗ[R] A} (hJ : IsInvolutionEndo J) (u2 : Rˣ) (hu2 : u2.val
    = 2) : IsCompl (plusSub J) (minusSub J) := by
  rw [isCompl_iff]
  refine ⟨Submodule.disjoint_def.mpr fun x hxp hxm => ?_, ?_⟩
  · rw [mem_plusSub_iff] at hxp
    rw [mem_minusSub_iff] at hxm
    have htwo_zero : (2 : R) • x = 0 := by
      rw [two_smul]
      calc x + x = J x + x := by nth_rw 1 [← hxp]
        _ = 0 := by rw [hxm, neg_add_cancel]
    calc x = u2.inv • ((2 : R) • x) := by rw [← mul_smul, ← hu2, u2.inv_val, one_smul]
      _ = 0 := by rw [htwo_zero, smul_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hdec : plusProj J u2 x + minusProj J u2 x = x :=
      LinearMap.congr_fun (plusProj_add_minusProj J u2 hu2) x
    rw [← hdec]
    exact Submodule.add_mem_sup
      ((range_plusProj_eq_plusSub hJ u2 hu2) ▸ ⟨x, rfl⟩)
      ((range_minusProj_eq_minusSub hJ u2 hu2) ▸ ⟨x, rfl⟩)

end InvolutionSplitting

section IsotypicProjectors

/-- The `ω ^ j`-isotypic eigenspace `{ x : A | ∀ g : (ZMod l)ˣ, ρ g x = ((ω g) ^ j) • x }`. -/
def eigenSub {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (ρ : (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) : Submodule R A :=
  ⨅ g : (ZMod l)ˣ, LinearMap.ker
    ({ toFun := fun x => ρ g x - ((ω g) ^ j).val • x
       map_add' := fun x y => by
         rw [map_add, smul_add]
         abel
       map_smul' := fun r x => by
         dsimp only [RingHom.id_apply]
         rw [map_smul, smul_sub, smul_comm ((ω g) ^ j).val r] } : A →ₗ[R] A)

/-- Membership in `eigenSub ρ ω j` holds iff every `g : (ZMod l)ˣ` acts by `((ω g) ^ j).val`. -/
@[scoped simp]
theorem mem_eigenSub_iff {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (ρ :
    (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) (x : A) : x ∈ eigenSub ρ ω j ↔ ∀ g :
    (ZMod l)ˣ, ρ g x = ((ω g) ^ j).val • x := by
  simp only [eigenSub, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk,
    sub_eq_zero]

/-- Predicate asserting that the entire module `A` transforms purely by the `j`-th power of `ω`. -/
def HasEigenWeight {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (ρ : (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) : Prop :=
  ∀ (g : (ZMod l)ˣ) (x : A), ρ g x = ((ω g) ^ j).val • x

/-- `eigenSub ρ ω j` equals `⊤` if and only if `HasEigenWeight ρ ω j` holds on `A`. -/
theorem eigenSub_eq_top_iff {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (ρ :
    (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) : eigenSub ρ ω j = ⊤ ↔ HasEigenWeight
    ρ ω j := by
  rw [Submodule.eq_top_iff']
  exact ⟨fun h g x => (mem_eigenSub_iff ρ ω j x).mp (h x) g,
    fun h x => (mem_eigenSub_iff ρ ω j x).mpr fun g => h g x⟩

/-- Group-ring `(ZMod l)ˣ`-isotypic projector `u_ord⁻¹ • ∑ g : (ZMod l)ˣ, (ω g) ^ (-j) • ρ g`. -/
def isotypicEndo {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] [NeZero l]
    (ρ : (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (u_ord : Rˣ) (j : ℤ) : A →ₗ[R] A :=
  u_ord.inv • ∑ g : (ZMod l)ˣ, ((ω g) ^ (-j)).val • ρ g

/-- `(ZMod l)ˣ`-equivariance of `isotypicEndo`. -/
theorem isotypicEndo_equivariant {l : ℕ} {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [NeZero l] (ρ : (ZMod l)ˣ →* (A →ₗ[R] A)) (ω : (ZMod l)ˣ →* Rˣ) (u_ord : Rˣ) (j : ℤ) (h :
    (ZMod l)ˣ) : ρ h ∘ₗ isotypicEndo ρ ω u_ord j = ((ω h) ^ j).val • isotypicEndo ρ ω u_ord j :=
    by
  ext x
  simp only [isotypicEndo, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum]
  rw [smul_comm ((ω h) ^ j).val u_ord.inv]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  change ((ω g) ^ (-j)).val • ρ h (ρ g x) =
    ((ω h) ^ j).val • (((ω (h * g)) ^ (-j)).val • ρ (h * g) x)
  have hact : ρ h (ρ g x) = ρ (h * g) x := by
    change (ρ h * ρ g) x = ρ (h * g) x
    rw [← map_mul]
  rw [hact, smul_smul]
  congr 1
  symm
  calc ((ω h) ^ j).val * ((ω (h * g)) ^ (-j)).val
      = (((ω h) ^ j * (ω h) ^ (-j)) * (ω g) ^ (-j)).val := by
          rw [← Units.val_mul, map_mul, mul_zpow, mul_assoc]
    _ = ((ω g) ^ (-j)).val := by rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul]

/-- Cardinality of `(ZMod l)ˣ` for any prime `l` equals `l - 1`. -/
private theorem card_units_zmod_prime (l : ℕ) [Fact l.Prime] : Fintype.card (ZMod l)ˣ = l - 1 :=
    by
  rw [ZMod.card_units_eq_totient l, Nat.totient_prime (Fact.out : l.Prime)]

/-- Existence of a unit `γ : (ZMod l)ˣ` with `γ ^ d ≠ 1` whenever `¬ ((l - 1 : ℤ) ∣ d)`. -/
private theorem exists_unit_zpow_ne_one {l : ℕ} [Fact l.Prime] {d : ℤ} (hd : ¬ (((l - 1 : ℕ) : ℤ)
    ∣ d)) : ∃ γ : (ZMod l)ˣ, γ ^ d ≠ 1 := by
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := (ZMod l)ˣ)
  refine ⟨γ, fun hpow => hd ?_⟩
  have hord_dvd : ((orderOf γ : ℕ) : ℤ) ∣ d := orderOf_dvd_iff_zpow_eq_one.mpr hpow
  rwa [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card,
    card_units_zmod_prime l] at hord_dvd

/-- Reduction of integer powers of `teichLift l k hk g` modulo `l`. -/
private theorem teichLift_zpow_cast_mod (l k : ℕ) [Fact l.Prime] (hk : 1 ≤ k) (g : (ZMod l)ˣ) (d :
    ℤ) : ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l) (((teichLift l k hk g) ^ d).val)
    = (g ^ d).val := by
  let πu : (ZMod (l ^ k))ˣ →* (ZMod l)ˣ :=
    Units.map (ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l)).toMonoidHom
  have hbase : πu (teichLift l k hk g) = g := Units.ext (teichLift_cast_mod l k hk g)
  exact congrArg Units.val (by rw [map_zpow πu, hbase] : πu ((teichLift l k hk g) ^ d) = g ^ d)

/-- Divisible character sum for `teichLift`: whenever `(l - 1 : ℤ) ∣ d`, summing `(teichLift l k
hk g) ^ d` over `g : (ZMod l)ˣ` yields `(l - 1 : ZMod (l ^ k))`. -/
theorem teichLift_char_sum_dvd (l k : ℕ) [Fact l.Prime] (hl : 2 ≤ l) (hk : 1 ≤ k) {d : ℤ} (hd :
    ((l - 1 : ℕ) : ℤ) ∣ d) : (∑ g : (ZMod l)ˣ, ((teichLift l k hk g) ^ d).val) = ((l - 1 : ℕ) :
    ZMod (l ^ k)) := by
  obtain ⟨q, rfl⟩ := hd
  have hterm : ∀ g : (ZMod l)ˣ, ((teichLift l k hk g) ^ (((l - 1 : ℕ) : ℤ) * q)).val = 1 := by
    intro g
    rw [zpow_mul, zpow_natCast, teichLift_pow_pred l k hl hk g, one_zpow, Units.val_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_units_zmod_prime l, nsmul_eq_mul,
    mul_one]

/-- Orthogonal character sum for `teichLift`: whenever `¬ ((l - 1 : ℤ) ∣ d)`, summing `(teichLift
l k hk g) ^ d` over `g : (ZMod l)ˣ` vanishes in `ZMod (l ^ k)`. -/
theorem teichLift_char_sum_eq_zero (l k : ℕ) [Fact l.Prime] (hl : 2 ≤ l) (hk : 1 ≤ k) {d : ℤ} (hd
    : ¬ (((l - 1 : ℕ) : ℤ) ∣ d)) : (∑ g : (ZMod l)ˣ, ((teichLift l k hk g) ^ d).val) = 0 := by
  have _ : NeZero l := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hl)⟩
  obtain ⟨γ, hγ⟩ := exists_unit_zpow_ne_one hd
  set S : ZMod (l ^ k) := ∑ g : (ZMod l)ˣ, ((teichLift l k hk g) ^ d).val
  have hshift : ((teichLift l k hk γ) ^ d).val * S = S := by
    simp only [S, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun g => ?_
    change ((teichLift l k hk γ) ^ d).val * ((teichLift l k hk g) ^ d).val =
      ((teichLift l k hk (γ * g)) ^ d).val
    rw [map_mul, mul_zpow, Units.val_mul]
  have hmul_zero : (((teichLift l k hk γ) ^ d).val - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  have hmod_ne : ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l)
      (((teichLift l k hk γ) ^ d).val - 1) ≠ 0 := by
    rw [map_sub, map_one, teichLift_zpow_cast_mod l k hk γ d, sub_ne_zero]
    exact fun hval => hγ (Units.ext hval)
  obtain ⟨u_diff, hu_diff⟩ := isUnit_of_castMod_ne_zero hk _ hmod_ne
  have hmul_u : u_diff.val * S = 0 := by rwa [hu_diff]
  calc S = u_diff.inv * (u_diff.val * S) := by rw [← mul_assoc, u_diff.inv_val, one_mul]
    _ = 0 := by rw [hmul_u, mul_zero]

section TeichIsotypic

variable (l k : ℕ) {A : Type*} [AddCommGroup A] [Module (ZMod (l ^ k)) A] [Fact l.Prime]

/-- Product expansion helper for two `isotypicEndo` projectors over `ZMod (l ^ k)`. -/
private theorem isotypicEndo_comp_sum (hl : 2 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^
    k)] A)) (j₁ j₂ : ℤ) (x : A) : isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j₁
    (isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j₂ x) = ((ordModUnit l k hl hk).inv
    * (ordModUnit l k hl hk).inv * (∑ h : (ZMod l)ˣ, ((teichLift l k hk h) ^ (j₂ - j₁)).val)) • (∑
    t : (ZMod l)ˣ, ((teichLift l k hk t) ^ (-j₂)).val • ρ t x) := by
  set u_ord := ordModUnit l k hl hk
  set ω := teichLift l k hk
  dsimp only [isotypicEndo]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  have hterm : ∀ h : (ZMod l)ˣ,
      ((ω h) ^ (-j₁)).val • ρ h (u_ord.inv • ∑ g : (ZMod l)ˣ, ((ω g) ^ (-j₂)).val • ρ g x) =
        u_ord.inv • (((ω h) ^ (j₂ - j₁)).val •
          ∑ t : (ZMod l)ˣ, ((ω t) ^ (-j₂)).val • ρ t x) := by
    intro h
    rw [map_smul, map_sum (ρ h), smul_comm ((ω h) ^ (-j₁)).val u_ord.inv]
    congr 1
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    change ((ω h) ^ (-j₁)).val • ρ h (((ω g) ^ (-j₂)).val • ρ g x) =
      ((ω h) ^ (j₂ - j₁)).val • (((ω (h * g)) ^ (-j₂)).val • ρ (h * g) x)
    rw [map_smul]
    have hact : ρ h (ρ g x) = ρ (h * g) x := by
      change (ρ h * ρ g) x = ρ (h * g) x
      rw [← map_mul]
    rw [hact, smul_smul, smul_smul]
    congr 1
    calc ((ω h) ^ (-j₁)).val * ((ω g) ^ (-j₂)).val
        = ((ω h) ^ (-j₁) * ((ω h) ^ j₂ * (ω h) ^ (-j₂)) * (ω g) ^ (-j₂)).val := by
            rw [← zpow_add (ω h) j₂ (-j₂), add_neg_cancel, zpow_zero, mul_one, Units.val_mul]
      _ = (((ω h) ^ (-j₁) * (ω h) ^ j₂) * ((ω h) ^ (-j₂) * (ω g) ^ (-j₂))).val := by
            simp only [mul_assoc]
      _ = ((ω h) ^ (j₂ - j₁)).val * ((ω (h * g)) ^ (-j₂)).val := by
            rw [← zpow_add, ← mul_zpow, ← map_mul, Units.val_mul]
            congr 3
            ring
  simp_rw [hterm, ← Finset.smul_sum, smul_smul]
  rw [← Finset.sum_smul, smul_smul]

/-- Idempotency of the `(ZMod l)ˣ`-isotypic projector `isotypicEndo` over `ZMod (l ^ k)`. -/
theorem isotypicEndo_idem (hl : 2 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^ k)] A)) (j :
    ℤ) : isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j ∘ₗ isotypicEndo ρ (teichLift l
    k hk) (ordModUnit l k hl hk) j = isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j :=
    by
  ext x
  rw [LinearMap.comp_apply, isotypicEndo_comp_sum l k hl hk ρ j j x, sub_self,
    teichLift_char_sum_dvd l k hl hk (dvd_zero _), ← ordModUnit_val l k hl hk]
  have hunit : (ordModUnit l k hl hk).inv * (ordModUnit l k hl hk).inv *
      (ordModUnit l k hl hk).val = (ordModUnit l k hl hk).inv := by
    rw [mul_assoc, (ordModUnit l k hl hk).inv_val, mul_one]
  rw [hunit]
  simp [isotypicEndo]

/-- Pairwise orthogonality of `isotypicEndo` projectors when `j₁ ≢ j₂ (mod l - 1)`. -/
theorem isotypicEndo_orthog (hl : 2 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^ k)] A))
    {j₁ j₂ : ℤ} (hne : ¬ (((l - 1 : ℕ) : ℤ) ∣ j₁ - j₂)) :
    isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j₁ ∘ₗ
        isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j₂ = 0 := by
  ext x
  have hne_rev : ¬ (((l - 1 : ℕ) : ℤ) ∣ j₂ - j₁) := fun hd =>
    hne (by
      have hneg : j₁ - j₂ = -(j₂ - j₁) := by ring
      rw [hneg]
      exact dvd_neg.mpr hd)
  rw [LinearMap.comp_apply, LinearMap.zero_apply, isotypicEndo_comp_sum l k hl hk ρ j₁ j₂ x,
    teichLift_char_sum_eq_zero l k hl hk hne_rev, mul_zero, zero_smul]

/-- Dual character sum over `t ∈ Finset.range (l - 1)` for `g ≠ 1`. -/
private theorem teichLift_dual_sum_ne_one (hl : 2 ≤ l) (hk : 1 ≤ k) {g : (ZMod l)ˣ} (hg : g ≠ 1) :
    (∑ t ∈ Finset.range (l - 1), ((teichLift l k hk g) ^ (-(t : ℤ))).val) = 0 := by
  set r : ZMod (l ^ k) := ((teichLift l k hk g)⁻¹).val
  have hrew : ∀ t ∈ Finset.range (l - 1),
      ((teichLift l k hk g) ^ (-(t : ℤ))).val = r ^ t := fun t _ => by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [Finset.sum_congr rfl hrew]
  have hr_pow : r ^ (l - 1) = 1 := by
    dsimp only [r]
    rw [← Units.val_pow_eq_pow_val, inv_pow, teichLift_pow_pred l k hl hk g, inv_one, Units.val_one]
  have hgeom : (∑ t ∈ Finset.range (l - 1), r ^ t) * (r - 1) = 0 := by
    rw [geom_sum_mul, hr_pow, sub_self]
  have hmod_ne : ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l) (r - 1) ≠ 0 := by
    have hr_eq : r = ((teichLift l k hk g) ^ (-1 : ℤ)).val := by rw [zpow_neg_one]
    rw [hr_eq, map_sub, map_one, teichLift_zpow_cast_mod l k hk g (-1), zpow_neg_one, sub_ne_zero]
    exact fun hinv => hg (inv_injective (Units.ext hinv))
  obtain ⟨u_r, hu_r⟩ := isUnit_of_castMod_ne_zero hk (r - 1) hmod_ne
  have hgeom_u : (∑ t ∈ Finset.range (l - 1), r ^ t) * u_r.val = 0 := by rwa [hu_r]
  calc (∑ t ∈ Finset.range (l - 1), r ^ t)
      = ((∑ t ∈ Finset.range (l - 1), r ^ t) * u_r.val) * u_r.inv := by
          rw [mul_assoc, u_r.val_inv, mul_one]
    _ = 0 := by rw [hgeom_u, zero_mul]

/-- Completeness of `(ZMod l)ˣ`-isotypic projectors over `t ∈ Finset.range (l - 1)`. -/
theorem isotypicEndo_sum_range (hl : 2 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^ k)] A))
    : (∑ t ∈ Finset.range (l - 1), isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) (t :
    ℤ)) = LinearMap.id := by
  ext x
  simp only [isotypicEndo, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← Finset.smul_sum]
  have hswap : (∑ t ∈ Finset.range (l - 1),
      ∑ g : (ZMod l)ˣ, (((teichLift l k hk g) ^ (-(t : ℤ))).val • ρ g x)) =
      ∑ g : (ZMod l)ˣ,
        (∑ t ∈ Finset.range (l - 1), ((teichLift l k hk g) ^ (-(t : ℤ))).val) • ρ g x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_smul.symm
  rw [hswap]
  have hsplit : (∑ g : (ZMod l)ˣ,
      (∑ t ∈ Finset.range (l - 1), ((teichLift l k hk g) ^ (-(t : ℤ))).val) • ρ g x) =
      ((l - 1 : ℕ) : ZMod (l ^ k)) • x := by
    rw [Fintype.sum_eq_single (1 : (ZMod l)ˣ)]
    · simp only [map_one, one_zpow, Units.val_one, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      rfl
    · intro g hg
      rw [teichLift_dual_sum_ne_one l k hl hk hg, zero_smul]
  rw [hsplit, ← ordModUnit_val l k hl hk, smul_smul, (ordModUnit l k hl hk).inv_val, one_smul]

/-- The image `LinearMap.range` of `isotypicEndo` at weight `j` equals `eigenSub`. -/
theorem range_isotypicEndo_eq (hl : 2 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^ k)] A))
    (j : ℤ) : LinearMap.range (isotypicEndo ρ (teichLift l k hk) (ordModUnit l k hl hk) j) =
    eigenSub ρ (teichLift l k hk) j := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, rfl⟩
    rw [mem_eigenSub_iff]
    exact fun g => by
      simpa using LinearMap.congr_fun
        (isotypicEndo_equivariant ρ (teichLift l k hk) (ordModUnit l k hl hk) j g) x
  · rw [mem_eigenSub_iff] at hx
    refine ⟨x, ?_⟩
    simp only [isotypicEndo, LinearMap.smul_apply, LinearMap.sum_apply]
    have hterm : ∀ g : (ZMod l)ˣ, ((teichLift l k hk g) ^ (-j)).val • ρ g x = x := fun g => by
      rw [hx g, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
        Units.val_one, one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, card_units_zmod_prime l]
    rw [← Nat.cast_smul_eq_nsmul (ZMod (l ^ k)), ← ordModUnit_val l k hl hk, smul_smul,
      (ordModUnit l k hl hk).inv_val, one_smul]

/-- For every odd prime `l ≥ 3`, the image of `isotypicEndo` at odd Spiegelung dual weight
`spiegelDual (2 * m)` is contained in `minusSub (ρ (-1))`. -/
theorem isotypicEndo_spiegel_minus (hl : 3 ≤ l) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (A →ₗ[ZMod (l ^ k)]
    A)) (m : ℤ) : LinearMap.range (isotypicEndo ρ (teichLift l k hk) (ordModUnit l k (by omega)
    hk) (spiegelDual (2 * m))) ≤ minusSub (ρ (-1)) := by
  rw [range_isotypicEndo_eq l k (by omega) hk ρ (spiegelDual (2 * m))]
  intro x hx
  rw [mem_eigenSub_iff] at hx
  rw [mem_minusSub_iff]
  have hneg := hx (-1)
  rwa [(teichLift_spiegel_parity l k hl hk m).2.1, neg_one_smul] at hneg

end TeichIsotypic
end IsotypicProjectors

/-! ### Section 3: Kummer–Spiegelung Bilinear Pairing, Twist Orthogonality, and Duality -/

/-- Pure-data Kummer–Spiegelung bilinear pairing between `R`-modules `M` and `N`. -/
structure SpiegelungPairing (l : ℕ) (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  /-- Left `(ZMod l)ˣ`-action on `M`. -/
  leftAct : (ZMod l)ˣ →* (M →ₗ[R] M)
  /-- Right `(ZMod l)ˣ`-action on `N`. -/
  rightAct : (ZMod l)ˣ →* (N →ₗ[R] N)
  /-- Cyclotomic character `(ZMod l)ˣ →* Rˣ` governing Kummer equivariance. -/
  cycChar : (ZMod l)ˣ →* Rˣ
  /-- `R`-bilinear Kummer pairing `M →ₗ[R] N →ₗ[R] R`. -/
  pair : M →ₗ[R] N →ₗ[R] R

section GeneralSpiegelung

variable {l : ℕ} {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
/-- Kummer–Spiegelung equivariance law `⟨g • x, g • y⟩ = cycChar(g) * ⟨x, y⟩`. -/
def IsSpiegelungEquiv (P : SpiegelungPairing l R M N) : Prop :=
  ∀ (g : (ZMod l)ˣ) (x : M) (y : N),
    P.pair (P.leftAct g x) (P.rightAct g y) = (P.cycChar g).val * P.pair x y

/-- Left nondegeneracy of a `SpiegelungPairing`. -/
def IsLeftNondegen (P : SpiegelungPairing l R M N) : Prop :=
  ∀ x : M, (∀ y : N, P.pair x y = 0) → x = 0

/-- Perfect Kummer–Spiegelung pairing: equivariant, left-nondegenerate, and dual-surjective. -/
def IsPerfectSpiegelung (P : SpiegelungPairing l R M N) : Prop :=
  IsSpiegelungEquiv P ∧ IsLeftNondegen P ∧ Function.Surjective P.pair

/-- Kummer–Spiegelung twist orthogonality when `(P.cycChar g₀) ^ (i + j - 1) - 1` is a unit. -/
theorem spiegelung_eigen_orthog {P : SpiegelungPairing l R M N} (hEq : IsSpiegelungEquiv P)
    {i j : ℤ} {x : M} {y : N} (hx : x ∈ eigenSub P.leftAct P.cycChar i)
    (hy : y ∈ eigenSub P.rightAct P.cycChar j) {g₀ : (ZMod l)ˣ}
    (hu : IsUnit (((P.cycChar g₀) ^ (i + j - 1)).val - 1)) : P.pair x y = 0 := by
  have heq := hEq g₀ x y
  rw [(mem_eigenSub_iff P.leftAct P.cycChar i x).mp hx g₀,
    (mem_eigenSub_iff P.rightAct P.cycChar j y).mp hy g₀] at heq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at heq
  have heq_pow : ((P.cycChar g₀) ^ (i + j)).val * P.pair x y = (P.cycChar g₀).val * P.pair x y := by
    calc ((P.cycChar g₀) ^ (i + j)).val * P.pair x y
        = ((P.cycChar g₀) ^ j).val * (((P.cycChar g₀) ^ i).val * P.pair x y) := by
            rw [zpow_add, Units.val_mul]
            ring
      _ = (P.cycChar g₀).val * P.pair x y := heq
  have hshift : ((P.cycChar g₀) ^ (i + j - 1)).val * P.pair x y = P.pair x y := by
    have hexp : (P.cycChar g₀) ^ (i + j - 1) = (P.cycChar g₀)⁻¹ * (P.cycChar g₀) ^ (i + j) := by
      calc (P.cycChar g₀) ^ (i + j - 1) = (P.cycChar g₀) ^ (-1 + (i + j)) := by
            congr 1
            ring
        _ = (P.cycChar g₀)⁻¹ * (P.cycChar g₀) ^ (i + j) := by rw [zpow_add, zpow_neg_one]
    calc ((P.cycChar g₀) ^ (i + j - 1)).val * P.pair x y
        = (((P.cycChar g₀)⁻¹ * P.cycChar g₀).val) * P.pair x y := by
            rw [hexp, Units.val_mul, mul_assoc, heq_pow, ← mul_assoc, ← Units.val_mul]
      _ = P.pair x y := by rw [inv_mul_cancel, Units.val_one, one_mul]
  obtain ⟨u, h_u⟩ := hu
  have hmul_u : u.val * P.pair x y = 0 := by rw [h_u, sub_mul, one_mul, hshift, sub_self]
  calc P.pair x y = u.inv * (u.val * P.pair x y) := by rw [← mul_assoc, u.inv_val, one_mul]
    _ = 0 := by rw [hmul_u, mul_zero]

/-- Projection invariance: if `M` has pure weight `i`, pairing `x : M` against `y : N` equals
pairing `x` against its `spiegelDual i`-isotypic projection. -/
theorem spiegelung_pair_proj_eq [NeZero l] {P : SpiegelungPairing l R M N} (hEq :
    IsSpiegelungEquiv P) {i : ℤ} (hM : HasEigenWeight P.leftAct P.cycChar i) (u_ord : Rˣ) (hu_ord
    : u_ord.val = (Fintype.card (ZMod l)ˣ : R)) (x : M) (y : N) : P.pair x (isotypicEndo
    P.rightAct P.cycChar u_ord (spiegelDual i) y) = P.pair x y := by
  simp only [isotypicEndo, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    smul_eq_mul]
  have hterm : ∀ g : (ZMod l)ˣ,
      ((P.cycChar g) ^ (-spiegelDual i)).val * P.pair x (P.rightAct g y) = P.pair x y := by
    intro g
    have hleft : ((P.cycChar g) ^ i).val * P.pair x (P.rightAct g y) =
        (P.cycChar g).val * P.pair x y := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← hM g x, hEq g x y]
    have hunit_one : (P.cycChar g) ^ (i - 1) * (P.cycChar g) ^ (-i) * P.cycChar g = 1 := by
      calc (P.cycChar g) ^ (i - 1) * (P.cycChar g) ^ (-i) * P.cycChar g
          = (P.cycChar g) ^ ((i - 1) + (-i)) * (P.cycChar g) ^ (1 : ℤ) := by
              rw [← zpow_add, zpow_one]
        _ = (P.cycChar g) ^ (((i - 1) + (-i)) + 1) := (zpow_add _ _ _).symm
        _ = 1 := by
              have hexp : ((i - 1) + (-i)) + 1 = 0 := by ring
              rw [hexp, zpow_zero]
    calc ((P.cycChar g) ^ (-spiegelDual i)).val * P.pair x (P.rightAct g y)
        = (((P.cycChar g) ^ (i - 1) * (P.cycChar g) ^ (-i)).val) *
            (((P.cycChar g) ^ i).val * P.pair x (P.rightAct g y)) := by
            rw [← mul_assoc, ← Units.val_mul, mul_assoc ((P.cycChar g) ^ (i - 1)),
              ← zpow_add (P.cycChar g) (-i) i, neg_add_cancel, zpow_zero, mul_one]
            congr 3
            simp [spiegelDual]
      _ = (((P.cycChar g) ^ (i - 1) * (P.cycChar g) ^ (-i) * P.cycChar g).val) * P.pair x y := by
            rw [hleft, ← mul_assoc, ← Units.val_mul]
      _ = P.pair x y := by rw [hunit_one, Units.val_one, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hu_ord, ← mul_assoc,
    u_ord.inv_val, one_mul]

/-- Canonical `R`-linear Kummer–Spiegelung map into `Module.Dual R` of the `(1 - i)`-eigenspace. -/
def spiegelDualMap (P : SpiegelungPairing l R M N) (i : ℤ) : M →ₗ[R] Module.Dual R (eigenSub
    P.rightAct P.cycChar (spiegelDual i)) where
  toFun x := (P.pair x).comp (eigenSub P.rightAct P.cycChar (spiegelDual i)).subtype
  map_add' _ _ := LinearMap.ext fun _ => by simp [LinearMap.comp_apply]
  map_smul' _ _ := LinearMap.ext fun _ => by simp [LinearMap.comp_apply]

/-- Pointwise evaluation of `spiegelDualMap`. -/
@[scoped simp] theorem spiegelDualMap_apply (P : SpiegelungPairing l R M N) (i : ℤ) (x : M) (y :
    eigenSub P.rightAct P.cycChar (spiegelDual i)) : spiegelDualMap P i x y = P.pair x y.val :=
    rfl

/-- Under `IsPerfectSpiegelung P`, `P.pair` induces an `R`-linear equivalence `M ≃ₗ[R] Dual R N`. -/
noncomputable def spiegelDualEquiv (P : SpiegelungPairing l R M N) (hP : IsPerfectSpiegelung P) :
    M ≃ₗ[R] Module.Dual R N :=
  LinearEquiv.ofBijective P.pair ⟨fun x₁ x₂ h_eq => by
    have hsub : P.pair (x₁ - x₂) = 0 := by rw [map_sub, h_eq, sub_self]
    exact sub_eq_zero.mp (hP.2.1 (x₁ - x₂) fun y => LinearMap.congr_fun hsub y), hP.2.2⟩

/-- Pointwise evaluation of `spiegelDualEquiv` coincides with `P.pair`. -/
@[scoped simp] theorem spiegelDualEquiv_apply (P : SpiegelungPairing l R M N)
    (hP : IsPerfectSpiegelung P) (x : M) (y : N) : spiegelDualEquiv P hP x y = P.pair x y := rfl

end GeneralSpiegelung

section TeichSpiegelung

variable (l k : ℕ) {M N : Type*} [AddCommGroup M] [Module (ZMod (l ^ k)) M]
  [AddCommGroup N] [Module (ZMod (l ^ k)) N] [Fact l.Prime]
/-- Teichmüller twist orthogonality over `ZMod (l ^ k)` when `i + j ≢ 1 (mod l - 1)`. -/
theorem spiegelung_teich_orthog (hl : 2 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hChar : P.cycChar = teichLift l k hk) {i j : ℤ} {x : M} {y : N}
    (hx : x ∈ eigenSub P.leftAct P.cycChar i) (hy : y ∈ eigenSub P.rightAct P.cycChar j)
    (hndvd : ¬ (((l - 1 : ℕ) : ℤ) ∣ i + j - 1)) : P.pair x y = 0 := by
  have _ : NeZero l := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt hl)⟩
  obtain ⟨γ, hγ⟩ := exists_unit_zpow_ne_one hndvd
  apply spiegelung_eigen_orthog hEq hx hy (g₀ := γ)
  rw [hChar]
  apply isUnit_of_castMod_ne_zero hk
  rw [map_sub, map_one, teichLift_zpow_cast_mod l k hk γ (i + j - 1), sub_ne_zero]
  exact fun hval => hγ (Units.ext hval)

/-- Kummer–Spiegelung dual embedding: `spiegelDualMap P i` is injective on pure weight `i`. -/
theorem spiegelDualMap_injective (hl : 2 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    {i : ℤ} (hM : HasEigenWeight P.leftAct P.cycChar i) :
    Function.Injective (spiegelDualMap P i) := by
  intro x₁ x₂ h_eq
  have hdiff : spiegelDualMap P i (x₁ - x₂) = 0 := by rw [map_sub, h_eq, sub_self]
  refine sub_eq_zero.mp (hNondeg (x₁ - x₂) fun y => ?_)
  set u_ord := ordModUnit l k hl hk
  have hu_card : u_ord.val = (Fintype.card (ZMod l)ˣ : ZMod (l ^ k)) := by
    rw [card_units_zmod_prime l, ordModUnit_val]
  rw [← spiegelung_pair_proj_eq hEq hM u_ord hu_card (x₁ - x₂) y]
  set y_proj := isotypicEndo P.rightAct P.cycChar u_ord (spiegelDual i) y
  have hy_mem : y_proj ∈ eigenSub P.rightAct P.cycChar (spiegelDual i) := by
    rw [hChar, ← range_isotypicEndo_eq l k hl hk P.rightAct (spiegelDual i)]
    exact ⟨y, by simp [y_proj, hChar, u_ord]⟩
  have heval : spiegelDualMap P i (x₁ - x₂) ⟨y_proj, hy_mem⟩ = 0 := by
    rw [hdiff]
    rfl
  exact heval

/-- Vanishing reflection: if the `spiegelDual i`-eigenspace of `N` is `⊥`, `M` is `Subsingleton`. -/
theorem subsingleton_of_spiegel_zero (hl : 2 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    {i : ℤ} (hM : HasEigenWeight P.leftAct P.cycChar i)
    (hBot : eigenSub P.rightAct P.cycChar (spiegelDual i) = ⊥) : Subsingleton M := by
  have hinj := spiegelDualMap_injective l k hl hk hEq hNondeg hChar hM
  refine Subsingleton.intro fun x₁ x₂ => hinj ?_
  ext ⟨y, hy⟩
  have hy0 : y = 0 := (Submodule.mem_bot _).mp (hBot ▸ hy)
  subst hy0
  simp only [spiegelDualMap_apply, map_zero]

/-- Finite cardinality reflection: if `eigenSub P.rightAct P.cycChar (spiegelDual i) = ⊥`, then
`Nat.card M = 1`. -/
theorem card_eq_one_of_spiegel_zero [Finite M] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    {i : ℤ} (hM : HasEigenWeight P.leftAct P.cycChar i)
    (hBot : eigenSub P.rightAct P.cycChar (spiegelDual i) = ⊥) : Nat.card M = 1 := by
  have _ : Subsingleton M := subsingleton_of_spiegel_zero l k hl hk hEq hNondeg hChar hM hBot
  let _ : Unique M := uniqueOfSubsingleton (0 : M)
  let _ : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_unique

end TeichSpiegelung

/-- Symmetry of the canonical additive character pairing on `ZMod n`. -/
private theorem zmod_char_symm {n : ℕ} [NeZero n] (x y : ZMod n) : (AddChar.zmodAddEquiv (n := n)
    x) y = (AddChar.zmodAddEquiv (n := n) y) x := by
  have hcircle : AddChar.zmod n x y = AddChar.zmod n y x := by
    obtain ⟨ix, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨iy, rfl⟩ := ZMod.intCast_surjective y
    rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
    ring_nf
  simp only [AddChar.zmodAddEquiv_apply, AddChar.circleEquivComplex]
  exact congrArg Subtype.val hcircle

/-- Injectivity of the generating additive character `AddChar.zmodAddEquiv 1` on `ZMod n`. -/
private theorem zmod_unit_char_injective {n : ℕ} [NeZero n] : Function.Injective
    (AddChar.zmodAddEquiv (n := n) 1) := by
  intro a b hab
  refine (AddChar.zmodAddEquiv (n := n)).injective (DFunLike.ext _ _ fun z => ?_)
  obtain ⟨kz, rfl⟩ : ∃ k : ℕ, (k : ZMod n) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
  rw [← Nat.smul_one_eq_cast, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow,
    zmod_char_symm a 1, zmod_char_symm b 1, hab]

/-- Pontryagin duality for finite `ZMod n`-modules: `Nat.card (Dual (ZMod n) N) = Nat.card N`. -/
theorem natCard_dual_zmod (n : ℕ) [NeZero n] (N : Type*) [AddCommGroup N] [Module (ZMod n) N]
    [Finite N] : Nat.card (Module.Dual (ZMod n) N) = Nat.card N := by
  let φ₀ : AddChar (ZMod n) ℂ := AddChar.zmodAddEquiv (n := n) 1
  have hφ_inj : Function.Injective φ₀ := zmod_unit_char_injective
  let toChar : Module.Dual (ZMod n) N → AddChar N ℂ :=
    fun f => φ₀.compAddMonoidHom f.toAddMonoidHom
  have h_bij : Function.Bijective toChar := by
    refine ⟨fun f g hfg => LinearMap.ext fun y => hφ_inj (DFunLike.congr_fun hfg y), fun ψ => ?_⟩
    let evChar : N → AddChar (ZMod n) ℂ := fun y =>
      { toFun := fun r => ψ (r • y)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun r s => by rw [add_smul, AddChar.map_add_eq_mul] }
    let c : N → ZMod n := fun y => (AddChar.zmodAddEquiv (n := n)).symm (evChar y)
    have hc : ∀ y : N, φ₀ (c y) = ψ y := fun y => by
      change (AddChar.zmodAddEquiv (n := n) 1) (c y) = ψ y
      rw [zmod_char_symm 1 (c y)]
      change ((AddChar.zmodAddEquiv (n := n))
        ((AddChar.zmodAddEquiv (n := n)).symm (evChar y))) 1 = ψ y
      simp [evChar]
    have hc_add : ∀ x y : N, c (x + y) = c x + c y := fun x y =>
      hφ_inj (by rw [hc (x + y), AddChar.map_add_eq_mul, ← hc x, ← hc y, AddChar.map_add_eq_mul])
    let f_add : N →+ ZMod n :=
      { toFun := c
        map_zero' := hφ_inj (by rw [hc 0, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one])
        map_add' := hc_add }
    let f_lin : Module.Dual (ZMod n) N :=
      { toFun := c
        map_add' := hc_add
        map_smul' := fun r y => by
          have hr : (r.val : ZMod n) = r := ZMod.natCast_zmod_val r
          calc c (r • y) = c ((r.val : ZMod n) • y) := by rw [hr]
            _ = c (r.val • y) := by rw [Nat.cast_smul_eq_nsmul]
            _ = f_add (r.val • y) := rfl
            _ = r.val • f_add y := map_nsmul f_add r.val y
            _ = (r.val : ZMod n) * c y := nsmul_eq_mul r.val (c y)
            _ = r • c y := by rw [hr, smul_eq_mul] }
    exact ⟨f_lin, DFunLike.ext _ _ hc⟩
  let _ : Fintype N := Fintype.ofFinite N
  calc Nat.card (Module.Dual (ZMod n) N) = Nat.card (AddChar N ℂ) :=
        Nat.card_eq_of_bijective toChar h_bij
    _ = Fintype.card N := by rw [Nat.card_eq_fintype_card, AddChar.card_eq]
    _ = Nat.card N := Nat.card_eq_fintype_card.symm

/-- Kummer–Leopoldt Spiegelungssatz cardinality divisibility over `ZMod (l ^ k)`. -/
theorem card_dvd_spiegelDual_eigen (l k : ℕ) {M N : Type*}
    [AddCommGroup M] [Module (ZMod (l ^ k)) M] [Finite M]
    [AddCommGroup N] [Module (ZMod (l ^ k)) N] [Finite N] [Fact l.Prime]
    (hl : 2 ≤ l) (hk : 1 ≤ k) {P : SpiegelungPairing l (ZMod (l ^ k)) M N}
    (hEq : IsSpiegelungEquiv P) (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    {i : ℤ} (hM : HasEigenWeight P.leftAct P.cycChar i) :
    Nat.card M ∣ Nat.card (eigenSub P.rightAct P.cycChar (spiegelDual i)) := by
  have _ : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  let _ : Fintype M := Fintype.ofFinite M
  set S := eigenSub P.rightAct P.cycChar (spiegelDual i)
  have hdvd : Fintype.card M ∣ Nat.card (Module.Dual (ZMod (l ^ k)) S) := by
    rw [← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_dvd_of_injective (spiegelDualMap P i).toAddMonoidHom
      (spiegelDualMap_injective l k hl hk hEq hNondeg hChar hM)
  rw [Nat.card_eq_fintype_card]
  rwa [natCard_dual_zmod (l ^ k) S] at hdvd

/-- Exact cardinality duality `Nat.card M = Nat.card N` for a perfect Spiegelung pairing. -/
theorem card_eq_of_perfectSpiegelung (l k : ℕ) {M N : Type*}
    [AddCommGroup M] [Module (ZMod (l ^ k)) M] [Finite M]
    [AddCommGroup N] [Module (ZMod (l ^ k)) N] [Finite N] [Fact l.Prime]
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hP : IsPerfectSpiegelung P) :
    Nat.card M = Nat.card N := by
  have _ : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype (Module.Dual (ZMod (l ^ k)) N) :=
    Fintype.ofEquiv M (spiegelDualEquiv P hP).toEquiv
  calc Nat.card M = Fintype.card M := Nat.card_eq_fintype_card
    _ = Fintype.card (Module.Dual (ZMod (l ^ k)) N) :=
          Fintype.card_congr (spiegelDualEquiv P hP).toEquiv
    _ = Nat.card N := by rw [← Nat.card_eq_fintype_card, natCard_dual_zmod (l ^ k) N]

/-! ### Section 4: Stickelberger–Bernoulli Annihilation and Regular-Prime Parity Vanishing -/

/-- Regularity predicate `3 ≤ l ∧ 1 ≤ m ∧ ¬ ((l : ℤ) ∣ (bernoulli (2 * m)).num)`. -/
def IsRegularPair (l m : ℕ) : Prop :=
  3 ≤ l ∧ 1 ≤ m ∧ ¬ ((l : ℤ) ∣ (bernoulli (2 * m)).num)

/-- Under `IsRegularPair l m`, `(bernoulli (2 * m)).num` projects to a unit in `(ZMod (l ^ k))ˣ`. -/
noncomputable def regBernoulliUnit (l k m : ℕ) [Fact l.Prime] (hk : 1 ≤ k)
    (hReg : IsRegularPair l m) : (ZMod (l ^ k))ˣ :=
  let z : ZMod (l ^ k) := (((bernoulli (2 * m)).num : ℤ) : ZMod (l ^ k))
  ZMod.unitOfCoprime z.val (by
    let _ := hk
    have hp : l.Prime := Fact.out
    have _ : NeZero (l ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    have hn_mod : ((z.val : ℕ) : ZMod l) ≠ 0 := fun hz0 => by
      have hcast : ZMod.castHom (dvd_pow_self l (Nat.ne_of_gt hk)) (ZMod l) z = 0 := by
        rw [← ZMod.natCast_zmod_val z, map_natCast, hz0]
      rw [map_intCast] at hcast
      exact hReg.2.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp hcast)
    have hndvd : ¬ (l ∣ z.val) := fun hd => hn_mod ((ZMod.natCast_eq_zero_iff z.val l).mpr hd)
    exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k)

/-- Underlying `ZMod (l ^ k)` value of `regBernoulliUnit`. -/
@[scoped simp]
theorem regBernoulliUnit_val (l k m : ℕ) [Fact l.Prime] (hk : 1 ≤ k) (hReg : IsRegularPair l m) :
    (regBernoulliUnit l k m hk hReg).val = (((bernoulli (2 * m)).num : ℤ) : ZMod (l ^ k)) := by
  have _ : NeZero (l ^ k) := ⟨pow_ne_zero k (Fact.out : l.Prime).ne_zero⟩
  unfold regBernoulliUnit
  rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

/-- Every modulus `l ≥ 3` is regular at `m = 1` (`bernoulli 2 = 1 / 6`, numerator `1`). -/
theorem isRegularPair_one {l : ℕ} (hl : 3 ≤ l) : IsRegularPair l 1 := by
  refine ⟨hl, le_rfl, fun hdvd => ?_⟩
  have hb2 : (bernoulli (2 * 1)).num = 1 := by
    change (bernoulli 2).num = 1
    rw [bernoulli_two]
    norm_num
  rw [hb2] at hdvd
  have hle : (l : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hdvd
  omega

/-- Every modulus `l ≥ 3` is regular at `m = 2` (`bernoulli 4 = -1 / 30`, numerator `-1`). -/
theorem isRegularPair_two {l : ℕ} (hl : 3 ≤ l) : IsRegularPair l 2 := by
  refine ⟨hl, by decide, fun hdvd => ?_⟩
  have hb4 : (bernoulli (2 * 2)).num = -1 := by
    change (bernoulli 4).num = -1
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
    norm_num
  rw [hb4] at hdvd
  have hle : (l : ℤ) ≤ 1 := Int.le_of_dvd (by decide) (dvd_neg.mp hdvd)
  omega

section RegularVanishing

variable (l k : ℕ) {M N : Type*} [AddCommGroup M] [Module (ZMod (l ^ k)) M]
  [AddCommGroup N] [Module (ZMod (l ^ k)) N] [Fact l.Prime]
/-- Stickelberger–Bernoulli minus-component vanishing at a regular pair `IsRegularPair l m`. -/
theorem eigenSub_bot_of_stickelberger (m : ℕ) (hk : 1 ≤ k) (ρ : (ZMod l)ˣ →* (N →ₗ[ZMod (l ^ k)]
    N)) (hReg : IsRegularPair l m) (hStick : ∀ y ∈ eigenSub ρ (teichLift l k hk) (spiegelDual (2 *
    (m : ℤ))), (((bernoulli (2 * m)).num : ℤ) : ZMod (l ^ k)) • y = 0) : eigenSub ρ (teichLift l k
    hk) (spiegelDual (2 * (m : ℤ))) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  set uB := regBernoulliUnit l k m hk hReg
  have hann : uB.val • y = 0 := (regBernoulliUnit_val l k m hk hReg).symm ▸ hStick y hy
  calc y = uB.inv • (uB.val • y) := by rw [← mul_smul, uB.inv_val, one_smul]
    _ = 0 := by rw [hann, smul_zero]

/-- Kummer–Spiegelung regular-index `Subsingleton` vanishing on pure even weight `2 * m`. -/
theorem spiegel_subsingleton_of_reg (m : ℕ) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    (hM : HasEigenWeight P.leftAct P.cycChar (2 * (m : ℤ))) (hReg : IsRegularPair l m)
    (hStick : ∀ y ∈ eigenSub P.rightAct P.cycChar (spiegelDual (2 * (m : ℤ))),
      (((bernoulli (2 * m)).num : ℤ) : ZMod (l ^ k)) • y = 0) : Subsingleton M := by
  apply subsingleton_of_spiegel_zero l k (Nat.le_of_lt hReg.1) hk hEq hNondeg hChar hM
  rw [hChar] at hStick ⊢
  exact eigenSub_bot_of_stickelberger l k m hk P.rightAct hReg hStick

/-- Kummer–Spiegelung regular-index finite cardinality vanishing `Nat.card M = 1`. -/
theorem spiegel_card_eq_one_of_reg [Finite M] (m : ℕ) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    (hM : HasEigenWeight P.leftAct P.cycChar (2 * (m : ℤ))) (hReg : IsRegularPair l m)
    (hStick : ∀ y ∈ eigenSub P.rightAct P.cycChar (spiegelDual (2 * (m : ℤ))),
      (((bernoulli (2 * m)).num : ℤ) : ZMod (l ^ k)) • y = 0) : Nat.card M = 1 := by
  apply card_eq_one_of_spiegel_zero l k (Nat.le_of_lt hReg.1) hk hEq hNondeg hChar hM
  rw [hChar] at hStick ⊢
  exact eigenSub_bot_of_stickelberger l k m hk P.rightAct hReg hStick

/-- Universal weight-`2` parity vanishing across all odd primes `l ≥ 3`. -/
theorem spiegel_card_one_weight_two [Finite M] (hl : 3 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    (hM : HasEigenWeight P.leftAct P.cycChar 2)
    (hStick : ∀ y ∈ eigenSub P.rightAct P.cycChar (-1),
      (((bernoulli 2).num : ℤ) : ZMod (l ^ k)) • y = 0) : Nat.card M = 1 := by
  apply spiegel_card_eq_one_of_reg l k 1 hk hEq hNondeg hChar (by simpa using hM)
    (isRegularPair_one hl)
  simpa [spiegelDual] using hStick

/-- Universal weight-`4` parity vanishing across all odd primes `l ≥ 3`. -/
theorem spiegel_card_one_weight_four [Finite M] (hl : 3 ≤ l) (hk : 1 ≤ k)
    {P : SpiegelungPairing l (ZMod (l ^ k)) M N} (hEq : IsSpiegelungEquiv P)
    (hNondeg : IsLeftNondegen P) (hChar : P.cycChar = teichLift l k hk)
    (hM : HasEigenWeight P.leftAct P.cycChar 4)
    (hStick : ∀ y ∈ eigenSub P.rightAct P.cycChar (-3),
      (((bernoulli 4).num : ℤ) : ZMod (l ^ k)) • y = 0) : Nat.card M = 1 := by
  apply spiegel_card_eq_one_of_reg l k 2 hk hEq hNondeg hChar (by simpa using hM)
    (isRegularPair_two hl)
  simpa [spiegelDual] using hStick

end RegularVanishing

/-! ### Section 5: Closed Ground Producers, Non-Vacuity Witnesses, and Sharpness -/

/-- Rank-one `(ZMod l)ˣ`-twist action `g • x = ((ω g) ^ j).val * x` on a commutative ring `R`. -/
def scalarTwistAct {l : ℕ} {R : Type*} [CommRing R] (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) : (ZMod l)ˣ →*
    (R →ₗ[R] R) where
  toFun g :=
    { toFun := fun x => ((ω g) ^ j).val * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply, smul_eq_mul]
        ring }
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by
    change ((ω (g * h)) ^ j).val * x = ((ω g) ^ j).val * (((ω h) ^ j).val * x)
    rw [map_mul, mul_zpow, Units.val_mul, mul_assoc]

/-- Pointwise evaluation of `scalarTwistAct` on `R`. -/
@[scoped simp] theorem scalarTwistAct_apply {l : ℕ} {R : Type*} [CommRing R]
    (ω : (ZMod l)ˣ →* Rˣ) (j : ℤ) (g : (ZMod l)ˣ) (x : R) :
    scalarTwistAct ω j g x = ((ω g) ^ j).val * x := rfl

/-- Rank-two product `(ZMod l)ˣ`-twist action of weights `(j₁, j₂)` on `R × R`. -/
def prodTwistAct {l : ℕ} {R : Type*} [CommRing R] (ω : (ZMod l)ˣ →* Rˣ) (j₁ j₂ : ℤ) : (ZMod l)ˣ →*
    ((R × R) →ₗ[R] (R × R)) where
  toFun g :=
    { toFun := fun y => (((ω g) ^ j₁).val * y.1, ((ω g) ^ j₂).val * y.2)
      map_add' := fun y₁ y₂ => Prod.ext (mul_add _ y₁.1 y₂.1) (mul_add _ y₁.2 y₂.2)
      map_smul' := fun r y => Prod.ext
        (by
          dsimp only [Prod.smul_fst, smul_eq_mul, RingHom.id_apply]
          ring)
        (by
          dsimp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
          ring) }
  map_one' := LinearMap.ext fun _ => Prod.ext (by simp) (by simp)
  map_mul' g h := LinearMap.ext fun y => Prod.ext
    (by
      change ((ω (g * h)) ^ j₁).val * y.1 = ((ω g) ^ j₁).val * (((ω h) ^ j₁).val * y.1)
      rw [map_mul, mul_zpow, Units.val_mul, mul_assoc])
    (by
      change ((ω (g * h)) ^ j₂).val * y.2 = ((ω g) ^ j₂).val * (((ω h) ^ j₂).val * y.2)
      rw [map_mul, mul_zpow, Units.val_mul, mul_assoc])

/-- Pointwise evaluation of `prodTwistAct` on `R × R`. -/
@[scoped simp] theorem prodTwistAct_apply {l : ℕ} {R : Type*} [CommRing R]
    (ω : (ZMod l)ˣ →* Rˣ) (j₁ j₂ : ℤ) (g : (ZMod l)ˣ) (y : R × R) :
    prodTwistAct ω j₁ j₂ g y = (((ω g) ^ j₁).val * y.1, ((ω g) ^ j₂).val * y.2) := rfl

/-- Complementary character values `u ^ i` and `u ^ (1 - i)` multiply to `u.val`. -/
private theorem spiegel_zpow_val {R : Type*} [CommRing R] (u : Rˣ) (i : ℤ) : (u ^ i).val * (u ^ (1
    - i)).val = u.val := by
  rw [← Units.val_mul, ← zpow_add, add_sub_cancel, zpow_one]

/-- Closed `0`-binder `SpiegelungPairing` at `l = 5` over `ZMod 5` with mixed-parity `N`. -/
def spiegelFivePair : SpiegelungPairing 5 (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5) :=
  let h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ω : (ZMod 5)ˣ →* (ZMod 5)ˣ := @teichLift 5 1 h5 le_rfl
  { leftAct := scalarTwistAct ω 2
    rightAct := prodTwistAct ω (-1) 2
    cycChar := ω
    pair :=
      (LinearMap.mul (ZMod 5) (ZMod 5)).compl₂ (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)) }

/-- Closed `0`-binder ground evaluation exercising all four fields of `spiegelFivePair`. -/
theorem spiegelFivePair_ground :
    let u2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
    (spiegelFivePair.cycChar u2).val = 2 ∧ spiegelFivePair.leftAct u2 3 = 2 ∧
      spiegelFivePair.rightAct (-1) (1, 2) = (4, 2) ∧ spiegelFivePair.pair 3 (4, 1) = 2 := by
  decide

/-- `spiegelFivePair` satisfies `IsSpiegelungEquiv`, `IsLeftNondegen`, and pure weight `2`. -/
theorem spiegelFivePair_props : IsSpiegelungEquiv spiegelFivePair ∧ IsLeftNondegen spiegelFivePair
    ∧ HasEigenWeight spiegelFivePair.leftAct spiegelFivePair.cycChar 2 := by
  refine ⟨fun g x y => ?_, fun x hx => by simpa [spiegelFivePair] using hx (1, 0), fun _ _ => rfl⟩
  calc (((spiegelFivePair.cycChar g) ^ (2 : ℤ)).val * x) *
        (((spiegelFivePair.cycChar g) ^ (1 - (2 : ℤ))).val * y.1)
      = (((spiegelFivePair.cycChar g) ^ (2 : ℤ)).val *
          ((spiegelFivePair.cycChar g) ^ (1 - (2 : ℤ))).val) * (x * y.1) := by ring
    _ = (spiegelFivePair.cycChar g).val * (x * y.1) := by
          rw [spiegel_zpow_val (spiegelFivePair.cycChar g) 2]

/-- `spiegelFivePair` is not perfect because `(0, y₂)` lies in the right radical of `pair`. -/
theorem not_perfect_spiegelFivePair : ¬ IsPerfectSpiegelung spiegelFivePair := by
  intro hPerf
  obtain ⟨x, hx⟩ := hPerf.2.2 (LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5))
  have heval := LinearMap.congr_fun hx (0, 1)
  have hzero : spiegelFivePair.pair x (0, 1) = 0 := by simp [spiegelFivePair]
  have hone : LinearMap.snd (ZMod 5) (ZMod 5) (ZMod 5) (0, 1) = (1 : ZMod 5) := rfl
  rw [hzero, hone] at heval
  exact (by decide : (0 : ZMod 5) ≠ 1) heval

/-- Closed `0`-binder rank-two `SpiegelungPairing` at `l = 7, k = 2` over `ZMod 49`. -/
def spiegelSevenSq : SpiegelungPairing 7 (ZMod 49) (ZMod 49 × ZMod 49) (ZMod 49 × ZMod 49) :=
  let h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  let ω : (ZMod 7)ˣ →* (ZMod (7 ^ 2))ˣ := @teichLift 7 2 h7 (by decide)
  { leftAct := prodTwistAct ω 4 4
    rightAct := prodTwistAct ω (-3) (-3)
    cycChar := ω
    pair :=
      { toFun := fun x =>
          { toFun := fun y => x.1 * y.1 + x.1 * y.2 + x.2 * y.2
            map_add' := fun y₁ y₂ => by
              dsimp only [Prod.fst_add, Prod.snd_add]
              ring
            map_smul' := fun r y => by
              dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
              ring }
        map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
          change (x₁.1 + x₂.1) * y.1 + (x₁.1 + x₂.1) * y.2 + (x₁.2 + x₂.2) * y.2 =
            (x₁.1 * y.1 + x₁.1 * y.2 + x₁.2 * y.2) + (x₂.1 * y.1 + x₂.1 * y.2 + x₂.2 * y.2)
          ring
        map_smul' := fun r x => LinearMap.ext fun y => by
          change (r * x.1) * y.1 + (r * x.1) * y.2 + (r * x.2) * y.2 =
            r * (x.1 * y.1 + x.1 * y.2 + x.2 * y.2)
          ring } }

/-- Closed `0`-binder ground evaluation exercising all four fields of `spiegelSevenSq`. -/
theorem spiegelSevenSq_ground :
    let u3 : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by decide)
    (spiegelSevenSq.cycChar u3).val = 31 ∧ spiegelSevenSq.leftAct u3 (1, 0) = (18, 0) ∧
      spiegelSevenSq.rightAct (-1) (1, 2) = (48, 47) ∧ spiegelSevenSq.pair (2, 5) (3, 4) = 34 := by
  decide

/-- `spiegelSevenSq` is a perfect Kummer–Spiegelung pairing over `ZMod 49`. -/
theorem spiegelSevenSq_perfect : IsPerfectSpiegelung spiegelSevenSq := by
  refine ⟨fun g x y => ?_, fun x hx => ?_, fun f => ?_⟩
  · calc (((spiegelSevenSq.cycChar g) ^ (4 : ℤ)).val * x.1) *
            (((spiegelSevenSq.cycChar g) ^ (1 - (4 : ℤ))).val * y.1) +
          (((spiegelSevenSq.cycChar g) ^ (4 : ℤ)).val * x.1) *
            (((spiegelSevenSq.cycChar g) ^ (1 - (4 : ℤ))).val * y.2) +
          (((spiegelSevenSq.cycChar g) ^ (4 : ℤ)).val * x.2) *
            (((spiegelSevenSq.cycChar g) ^ (1 - (4 : ℤ))).val * y.2)
        = (((spiegelSevenSq.cycChar g) ^ (4 : ℤ)).val *
            ((spiegelSevenSq.cycChar g) ^ (1 - (4 : ℤ))).val) *
            (x.1 * y.1 + x.1 * y.2 + x.2 * y.2) := by ring
      _ = (spiegelSevenSq.cycChar g).val * (x.1 * y.1 + x.1 * y.2 + x.2 * y.2) := by
            rw [spiegel_zpow_val (spiegelSevenSq.cycChar g) 4]
  · have h10 : x.1 = 0 := by simpa [spiegelSevenSq] using hx (1, 0)
    have h01 : x.1 + x.2 = 0 := by simpa [spiegelSevenSq] using hx (0, 1)
    rw [h10, zero_add] at h01
    exact Prod.ext h10 h01
  · refine ⟨(f (1, 0), f (0, 1) - f (1, 0)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ZMod 49), (0 : ZMod 49)) + y.2 • ((0 : ZMod 49), (1 : ZMod 49)) :=
      Prod.ext (by simp) (by simp)
    calc spiegelSevenSq.pair (f (1, 0), f (0, 1) - f (1, 0)) y
        = y.1 * f (1, 0) + y.2 * f (0, 1) := by
            change f (1, 0) * y.1 + f (1, 0) * y.2 + (f (0, 1) - f (1, 0)) * y.2 = _
            ring
      _ = f y := by
            rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, ← hy]

/-- Closed `0`-binder `SpiegelungPairing` at Kummer's irregular prime `l = 691` (`m = 6`). -/
def spiegelIrregPair : SpiegelungPairing 691 (ZMod 691) (ZMod 691) (ZMod 691) :=
  let h691 : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  let ω : (ZMod 691)ˣ →* (ZMod 691)ˣ := @teichLift 691 1 h691 le_rfl
  { leftAct := scalarTwistAct ω 12
    rightAct := scalarTwistAct ω (-11)
    cycChar := ω
    pair := LinearMap.mul (ZMod 691) (ZMod 691) }

/-- Closed `0`-binder ground evaluation exercising all four fields of `spiegelIrregPair`. -/
theorem spiegelIrregPair_ground : (spiegelIrregPair.cycChar (-1)).val = -1 ∧
    spiegelIrregPair.leftAct (-1) 1 = 1 ∧ spiegelIrregPair.rightAct (-1) 1 = -1 ∧
    spiegelIrregPair.pair 23 30 = -1 := by
  have h691 : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  have hcyc : spiegelIrregPair.cycChar (-1) = -1 :=
    @teichLift_neg_one 691 1 h691 (by decide) le_rfl
  refine ⟨by rw [hcyc, Units.val_neg, Units.val_one], ?_, ?_, by decide⟩
  · change (((spiegelIrregPair.cycChar (-1)) ^ (12 : ℤ)).val * (1 : ZMod 691)) = 1
    rw [hcyc, mul_one]
    exact @neg_one_zpow_even_weight (ZMod 691) _ (-1) rfl 6
  · change (((spiegelIrregPair.cycChar (-1)) ^ (-11 : ℤ)).val * (1 : ZMod 691)) = -1
    rw [hcyc, mul_one]
    exact @neg_one_zpow_spiegelDual (ZMod 691) _ (-1) rfl 6

/-- Non-vacuity witness for `IsInvolutionEndo` via a non-scalar involution on `ZMod 5 × ZMod 5`. -/
theorem exists_isInvolutionEndo : ∃ J : (ZMod 5 × ZMod 5) →ₗ[ZMod 5] (ZMod 5 × ZMod 5),
    IsInvolutionEndo J ∧ J ≠ LinearMap.id ∧ J ≠ -LinearMap.id := by
  refine ⟨spiegelFivePair.rightAct (-1), isInvolutionEndo_neg_one spiegelFivePair.rightAct,
    fun hid => ?_, fun hneg => ?_⟩
  · have h1 : (spiegelFivePair.rightAct (-1) (1, 2)).1 =
        ((LinearMap.id : (ZMod 5 × ZMod 5) →ₗ[ZMod 5] (ZMod 5 × ZMod 5)) (1, 2)).1 :=
      congrArg Prod.fst (LinearMap.congr_fun hid (1, 2))
    rw [spiegelFivePair_ground.2.2.1] at h1
    exact (by decide : (4 : ZMod 5) ≠ 1) h1
  · have h2 : (spiegelFivePair.rightAct (-1) (1, 2)).2 =
        ((-LinearMap.id : (ZMod 5 × ZMod 5) →ₗ[ZMod 5] (ZMod 5 × ZMod 5)) (1, 2)).2 :=
      congrArg Prod.snd (LinearMap.congr_fun hneg (1, 2))
    rw [spiegelFivePair_ground.2.2.1] at h2
    exact (by decide : (2 : ZMod 5) ≠ -2) h2

/-- Explicit non-vacuity witness for `HasEigenWeight`. -/
theorem exists_hasEigenWeight :
    ∃ (ρ : (ZMod 5)ˣ →* (ZMod 5 →ₗ[ZMod 5] ZMod 5)) (ω : (ZMod 5)ˣ →* (ZMod 5)ˣ),
      HasEigenWeight ρ ω 2 :=
  ⟨spiegelFivePair.leftAct, spiegelFivePair.cycChar, spiegelFivePair_props.2.2⟩

/-- Explicit non-vacuity witness for `IsSpiegelungEquiv`. -/
theorem exists_isSpiegelungEquiv :
    ∃ P : SpiegelungPairing 5 (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5), IsSpiegelungEquiv P :=
  ⟨spiegelFivePair, spiegelFivePair_props.1⟩

/-- Explicit non-vacuity witness for `IsLeftNondegen`. -/
theorem exists_isLeftNondegen :
    ∃ P : SpiegelungPairing 5 (ZMod 5) (ZMod 5) (ZMod 5 × ZMod 5), IsLeftNondegen P :=
  ⟨spiegelFivePair, spiegelFivePair_props.2.1⟩

/-- Explicit non-vacuity witness for `IsPerfectSpiegelung`. -/
theorem exists_isPerfectSpiegelung :
    ∃ P : SpiegelungPairing 7 (ZMod 49) (ZMod 49 × ZMod 49) (ZMod 49 × ZMod 49),
      IsPerfectSpiegelung P :=
  ⟨spiegelSevenSq, spiegelSevenSq_perfect⟩

/-- Explicit non-vacuity witness for `IsRegularPair`. -/
theorem exists_isRegularPair : ∃ l m : ℕ, IsRegularPair l m :=
  ⟨5, 1, isRegularPair_one (by decide)⟩

/-- Kummer's numerator identity `(bernoulli 12).num = -691` (`bernoulli 12 = -691 / 2730`). -/
private theorem bernoulli_twelve_num : (bernoulli 12).num = -691 := by
  have ho : ∀ m : ℕ, 1 ≤ m → bernoulli' (2 * m + 1) = 0 := fun m hm =>
    bernoulli'_eq_zero_of_odd ⟨m, rfl⟩ (by omega)
  have hc6 : Nat.choose 6 2 = 15 ∧ Nat.choose 6 4 = 15 := by decide
  have hb6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
      bernoulli'_two, bernoulli'_three, bernoulli'_four, ho 2 (by decide), hc6.1, hc6.2]
    norm_num
  have hc8 : Nat.choose 8 2 = 28 ∧ Nat.choose 8 4 = 70 ∧ Nat.choose 8 6 = 28 := by decide
  have hb8 : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
      bernoulli'_two, bernoulli'_three, bernoulli'_four, ho 2 (by decide), hb6, ho 3 (by decide),
      hc8.1, hc8.2.1, hc8.2.2]
    norm_num
  have hc10 : Nat.choose 10 2 = 45 ∧ Nat.choose 10 4 = 210 ∧ Nat.choose 10 6 = 210 ∧
      Nat.choose 10 8 = 45 := by decide
  have hb10 : bernoulli' 10 = 5 / 66 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
      bernoulli'_two, bernoulli'_three, bernoulli'_four, ho 2 (by decide), hb6, ho 3 (by decide),
      hb8, ho 4 (by decide), hc10.1, hc10.2.1, hc10.2.2.1, hc10.2.2.2]
    norm_num
  have hc12 : Nat.choose 12 2 = 66 ∧ Nat.choose 12 4 = 495 ∧ Nat.choose 12 6 = 924 ∧
      Nat.choose 12 8 = 495 ∧ Nat.choose 12 10 = 66 := by decide
  have hb12 : bernoulli 12 = -691 / 2730 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
      bernoulli'_two, bernoulli'_three, bernoulli'_four, ho 2 (by decide), hb6,
      ho 3 (by decide), hb8, ho 4 (by decide), hb10, ho 5 (by decide),
      hc12.1, hc12.2.1, hc12.2.2.1, hc12.2.2.2.1, hc12.2.2.2.2]
    norm_num
  rw [hb12]
  norm_num

/-- Characteristic-two sharpness counterexample (`l = 2`): `-1 = 1` in `(ZMod 2)ˣ`, `teichLift 2
2` fails to map `-1` to `-1` in `(ZMod 4)ˣ`, and `plusSub` and `minusSub` fail to be complementary
on `ZMod 2`. -/
theorem sharpness_char_two_involution : (-1 : (ZMod 2)ˣ) = 1 ∧ @teichLift 2 2 ⟨Nat.prime_two⟩ (by
    decide) (-1) ≠ (-1 : (ZMod (2 ^ 2))ˣ) ∧ ¬ IsCompl (plusSub (LinearMap.id : ZMod 2 →ₗ[ZMod 2]
    ZMod 2)) (minusSub (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) := by
  refine ⟨by decide, by decide, fun hCompl => ?_⟩
  have hdisj := Submodule.disjoint_def.mp hCompl.disjoint
  have hplus : (1 : ZMod 2) ∈ plusSub (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) := by
    rw [mem_plusSub_iff]
    rfl
  have hminus : (1 : ZMod 2) ∈ minusSub (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2) := by
    rw [mem_minusSub_iff]
    decide
  exact one_ne_zero (hdisj 1 hplus hminus)

/-- Irregular-prime sharpness counterexample at `(l, m) = (691, 6)`: `¬ IsRegularPair 691 6`, and
`spiegelIrregPair` satisfies `IsPerfectSpiegelung` and Stickelberger annihilation while `Nat.card
(ZMod 691) = 691 ≠ 1`. -/
theorem sharpness_irreg_691_nonvanish : ¬ IsRegularPair 691 6 ∧ IsPerfectSpiegelung
    spiegelIrregPair ∧ (∀ y ∈ eigenSub spiegelIrregPair.rightAct spiegelIrregPair.cycChar
    (spiegelDual (2 * (6 : ℤ))), (((bernoulli (2 * 6)).num : ℤ) : ZMod 691) • y = 0) ∧ Nat.card
    (ZMod 691) = 691 := by
  refine ⟨fun hReg => hReg.2.2 ?_, ⟨fun g x y => ?_, fun x hx => ?_, fun f => ?_⟩,
    fun y _ => ?_, ?_⟩
  · change (691 : ℤ) ∣ (bernoulli 12).num
    rw [bernoulli_twelve_num]
    exact ⟨-1, by norm_num⟩
  · calc (((spiegelIrregPair.cycChar g) ^ (12 : ℤ)).val * x) *
          (((spiegelIrregPair.cycChar g) ^ (1 - (12 : ℤ))).val * y)
        = (((spiegelIrregPair.cycChar g) ^ (12 : ℤ)).val *
            ((spiegelIrregPair.cycChar g) ^ (1 - (12 : ℤ))).val) * (x * y) := by ring
      _ = (spiegelIrregPair.cycChar g).val * (x * y) := by
            rw [spiegel_zpow_val (spiegelIrregPair.cycChar g) 12]
  · simpa [spiegelIrregPair] using hx 1
  · refine ⟨f 1, LinearMap.ext fun y => ?_⟩
    calc spiegelIrregPair.pair (f 1) y = y * f 1 := mul_comm (f 1) y
      _ = f y := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · change (((bernoulli 12).num : ℤ) : ZMod 691) • y = 0
    rw [bernoulli_twelve_num]
    have hzero : ((-691 : ℤ) : ZMod 691) = 0 := by decide
    rw [hzero, zero_smul]
  · have _ : NeZero 691 := ⟨by decide⟩
    rw [Nat.card_eq_fintype_card, ZMod.card 691]

/-- Positive perfection witness for the irregular `691` pairing `spiegelIrregPair`. -/
theorem isPerfect_spiegelIrregPair : IsPerfectSpiegelung spiegelIrregPair :=
  sharpness_irreg_691_nonvanish.2.1

end NumberTheory.IwasawaTheory.ReflectionTwistParity
