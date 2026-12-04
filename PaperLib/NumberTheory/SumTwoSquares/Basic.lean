module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Sums of Two Squares: Integer Criteria, Coprime Representations, and Prime-Power Decomposition

This module extends Mathlib's `Mathlib.NumberTheory.SumTwoSquares` with:

- **Integer two-square criterion**: `Int.eq_sq_add_sq_iff` characterizing integers `n : ℤ`
  representable as `a ^ 2 + b ^ 2` (`a, b : ℤ`).
- **Coprime (primitive) two-square representations**:
  `Nat.exists_sq_add_sq_coprime_of_padicValNat_le_one`, `Nat.exists_sq_add_sq_coprime_iff`,
  `Int.exists_sq_add_sq_isCoprime_iff`, and `Int.exists_sq_add_sq_isCoprime_of_padicValNat_le_one`,
  proved via unique factorization in `GaussianInt`.
- **Canonical two-square prime-power decomposition**: `Nat.inertTwoSqPart`,
  `Nat.splitTwoSqPart`, and `Nat.halfInertTwoSqPart`, together with their definitional APIs,
  positivity, the factorization identity `Nat.inertTwoSqPart_mul_splitTwoSqPart`, prime-factor
  congruences for `Nat.splitTwoSqPart`, square / twice-square identities for
  `Nat.inertTwoSqPart`, and universal GCD divisibility (`Nat.halfInertTwoSqPart_dvd_gcd` and
  `Int.halfInertTwoSqPart_dvd_gcd`).

## Main declarations

- `Int.eq_sq_add_sq_iff`
- `Nat.exists_sq_add_sq_coprime_of_padicValNat_le_one`, `Nat.exists_sq_add_sq_coprime_iff`,
  `Int.exists_sq_add_sq_isCoprime_iff`, `Int.exists_sq_add_sq_isCoprime_of_padicValNat_le_one`
- `Nat.inertTwoSqPart`, `Nat.splitTwoSqPart`, `Nat.halfInertTwoSqPart`
- `Nat.inertTwoSqPart_def`, `Nat.splitTwoSqPart_def`, `Nat.halfInertTwoSqPart_def`
- `Nat.inertTwoSqPart_pos`, `Nat.splitTwoSqPart_pos`, `Nat.halfInertTwoSqPart_pos`
- `Nat.inertTwoSqPart_mul_splitTwoSqPart`,
  `Nat.mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart`,
  `Nat.inertTwoSqPart_eq_sq_of_even`, `Nat.inertTwoSqPart_eq_two_mul_sq_of_odd`,
  `Nat.halfInertTwoSqPart_dvd_gcd`, `Int.halfInertTwoSqPart_dvd_gcd`
-/

@[expose] public section

namespace Int

/-- An integer `n` is a sum of two integer squares if and only if `n ≥ 0` and every prime
factor `q ≡ 3 [MOD 4]` of `n.natAbs` divides `n.natAbs` to an even power. -/
theorem eq_sq_add_sq_iff {n : ℤ} :
    (∃ a b : ℤ, n = a ^ 2 + b ^ 2) ↔
      0 ≤ n ∧ ∀ q ∈ n.natAbs.primeFactors, q % 4 = 3 → Even (padicValNat q n.natAbs) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨add_nonneg (sq_nonneg a) (sq_nonneg b), ?_⟩
    have hnat : (a ^ 2 + b ^ 2).natAbs = a.natAbs ^ 2 + b.natAbs ^ 2 := by
      refine Int.natCast_inj.mp ?_
      rw [Int.natAbs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
      push_cast
      rw [sq_abs, sq_abs]
    rw [hnat]
    exact Nat.eq_sq_add_sq_iff.mp ⟨a.natAbs, b.natAbs, rfl⟩
  · rintro ⟨hn, hq⟩
    obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hq
    refine ⟨a, b, ?_⟩
    have hcast : ((n.natAbs : ℕ) : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab
    rwa [Int.natAbs_of_nonneg hn] at hcast

end Int

namespace Nat

private lemma prime_dvd_finset_prod {R ι : Type*} [CommMonoidWithZero R] {p : R}
    (hp : _root_.Prime p) {s : Finset ι} {f : ι → R} (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma nat_prod_dvd_of_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ} {g : ℕ}
    (hcop : (s : Set ι).Pairwise (fun i j ↦ (f i).Coprime (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ g) :
    (∏ i ∈ s, f i) ∣ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    exact Nat.Coprime.prod_right fun i hi ↦
      hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm

private lemma gaussianInt_isUnit_iff {u : GaussianInt} :
    IsUnit u ↔ u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  rw [← Zsqrtd.norm_eq_one_iff' (by decide)]
  refine ⟨fun hn ↦ ?_, by rintro (rfl | rfl | rfl | rfl) <;> rfl⟩
  have hn' : u.re * u.re + u.im * u.im = 1 := by simpa [Zsqrtd.norm] using hn
  have hcoord : ∀ a b : ℤ, a * a + b * b = 1 → a = 0 ∨ a = 1 ∨ a = -1 := fun a b h ↦ by
    rcases lt_trichotomy a 0 with hlt | h0 | hgt
    · exact Or.inr (Or.inr (by nlinarith [mul_self_nonneg b]))
    · exact Or.inl h0
    · exact Or.inr (Or.inl (by nlinarith [mul_self_nonneg b]))
  rcases hcoord u.re u.im hn' with hre | hre | hre <;>
    rcases hcoord u.im u.re (by omega) with him | him | him <;>
    simp_all [Zsqrtd.ext_iff]

private lemma exists_gaussianInt_prime_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p % 4 ≠ 3) :
    ∃ π : GaussianInt,
      π.norm = p ∧ _root_.Prime π ∧ _root_.Prime (star π) ∧ ¬ Associated π (star π) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq hp3
  let π : GaussianInt := ⟨x, y⟩
  have hnorm : π.norm = p := by
    rw [Zsqrtd.norm_def]
    have hxy' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hxy
    linear_combination hxy'
  have hirr_of_norm : ∀ z : GaussianInt, z.norm = p → Irreducible z := by
    intro z hz
    refine ⟨?_, fun u v huv ↦ ?_⟩
    · rw [← Zsqrtd.norm_eq_one_iff' (by decide), hz]
      exact_mod_cast hp.ne_one
    · have hmul : u.norm.natAbs * v.norm.natAbs = p := by
        refine Int.natCast_inj.mp ?_
        rw [Int.natCast_mul, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) u),
          Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) v),
          ← Zsqrtd.norm_mul, ← huv, hz]
      rcases hp.eq_one_or_self_of_dvd u.norm.natAbs ⟨v.norm.natAbs, hmul.symm⟩ with hu1 | hup
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hu1)
      · rw [hup] at hmul
        have hv1 : v.norm.natAbs = 1 := mul_left_cancel₀ hp.ne_zero (by simpa using hmul)
        exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hv1)
  have hprime : _root_.Prime π := _root_.irreducible_iff_prime.mp (hirr_of_norm π hnorm)
  have hprime_star : _root_.Prime (star π) :=
    _root_.irreducible_iff_prime.mp (hirr_of_norm (star π) (by simpa using hnorm))
  refine ⟨π, hnorm, hprime, hprime_star, ?_⟩
  rintro ⟨u, hu⟩
  have hnot_sq : ∀ k : ℕ, p ≠ k ^ 2 := fun k hk ↦ by
    have hk_dvd : k ∣ p := ⟨k, by simpa [sq] using hk⟩
    rcases hp.eq_one_or_self_of_dvd k hk_dvd with hk1 | hkp
    · rw [hk1] at hk
      exact hp.ne_one (by simpa using hk)
    · rw [hkp] at hk
      have : p < p ^ 2 := lt_self_pow₀ hp.one_lt (by decide)
      omega
  rcases gaussianInt_isUnit_iff.mp u.isUnit with hu1 | hu1 | hu1 | hu1 <;>
    have hu' : (u : GaussianInt) = _ := hu1 <;>
    rw [hu'] at hu
  · have him : (y : ℤ) = -(y : ℤ) := by simpa [π] using congrArg Zsqrtd.im hu
    have hy0 : y = 0 := by omega
    rw [hy0] at hxy
    exact hnot_sq x (by simpa using hxy.symm)
  · have hre : -(x : ℤ) = (x : ℤ) := by simpa [π] using congrArg Zsqrtd.re hu
    have hx0 : x = 0 := by omega
    rw [hx0] at hxy
    exact hnot_sq y (by simpa using hxy.symm)
  · have hre : -(y : ℤ) = (x : ℤ) := by simpa [π] using congrArg Zsqrtd.re hu
    have hxy0 : x = 0 ∧ y = 0 := by omega
    rw [hxy0.1, hxy0.2] at hxy
    exact hp.ne_zero (by simpa using hxy.symm)
  · have hre : (y : ℤ) = (x : ℤ) := by simpa [π] using congrArg Zsqrtd.re hu
    have hyx : y = x := by omega
    rw [hyx] at hxy
    have h2p : 2 ∣ p := ⟨x ^ 2, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2p with h21 | h2p'
    · exact absurd h21 (by decide)
    · exact hp2 h2p'.symm

/-- Every positive natural number `n` with `v₂(n) ≤ 1` and no prime factor `q ≡ 3 [MOD 4]`
can be written as `n = a ^ 2 + b ^ 2` with `a` and `b` coprime. -/
theorem exists_sq_add_sq_coprime_of_padicValNat_le_one {n : ℕ} (hn : 0 < n)
    (h2 : padicValNat 2 n ≤ 1) (h3 : ∀ q ∈ n.primeFactors, q % 4 ≠ 3) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 ∧ a.Coprime b := by
  classical
  let π : ℕ → GaussianInt := fun p ↦
    if h : p.Prime ∧ p ≠ 2 ∧ p % 4 ≠ 3 then
      Classical.choose (exists_gaussianInt_prime_of_prime_ne_two h.1 h.2.1 h.2.2)
    else ⟨1, 1⟩
  have hπ_norm : ∀ p ∈ n.primeFactors, (π p).norm = p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2
      simp [π, Zsqrtd.norm_def]
    · have hcond : p.Prime ∧ p ≠ 2 ∧ p % 4 ≠ 3 := ⟨hp_prime, hp2, h3 p hp⟩
      simpa [π, hcond] using
        (Classical.choose_spec
          (exists_gaussianInt_prime_of_prime_ne_two hcond.1 hcond.2.1 hcond.2.2)).1
  let z : ℕ → GaussianInt := fun p ↦ (π p) ^ padicValNat p n
  let Z : GaussianInt := ∏ p ∈ n.primeFactors, z p
  have hZ_norm : Z.norm = n := by
    change Zsqrtd.normMonoidHom Z = n
    rw [map_prod]
    have hprod : ∏ p ∈ n.primeFactors, Zsqrtd.normMonoidHom (z p) =
        ∏ p ∈ n.primeFactors, (p : ℤ) ^ padicValNat p n := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      change (z p).norm = (p : ℤ) ^ padicValNat p n
      rw [show (z p).norm = Zsqrtd.normMonoidHom ((π p) ^ padicValNat p n) from rfl,
        map_pow]
      exact congrArg (· ^ padicValNat p n) (hπ_norm p hp)
    rw [hprod]
    have hnat : ∏ p ∈ n.primeFactors, p ^ padicValNat p n = n := by
      have hcongr : ∏ p ∈ n.primeFactors, p ^ padicValNat p n =
          ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [Nat.padicValNat_def, Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
      rw [hcongr, ← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p ^ k)]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    exact_mod_cast hnat
  let a : ℕ := Z.re.natAbs
  let b : ℕ := Z.im.natAbs
  refine ⟨a, b, ?_, ?_⟩
  · have hnat_norm : Z.norm.natAbs = n := by rw [hZ_norm, Int.natAbs_natCast]
    rw [GaussianInt.natAbs_norm_eq] at hnat_norm
    simpa [a, b, sq] using hnat_norm.symm
  · by_contra hcop
    let q : ℕ := (Nat.gcd a b).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hcop
    have hq_gcd : q ∣ Nat.gcd a b := Nat.minFac_dvd (Nat.gcd a b)
    have hq_re : (q : ℤ) ∣ Z.re :=
      Int.natCast_dvd.mpr (dvd_trans hq_gcd (Nat.gcd_dvd_left a b))
    have hq_im : (q : ℤ) ∣ Z.im :=
      Int.natCast_dvd.mpr (dvd_trans hq_gcd (Nat.gcd_dvd_right a b))
    have hq_dvd_Z : (q : GaussianInt) ∣ Z := (Zsqrtd.intCast_dvd (q : ℤ) Z).mpr ⟨hq_re, hq_im⟩
    have hq_sq_dvd : q ^ 2 ∣ n := by
      obtain ⟨W, hW⟩ := hq_dvd_Z
      have hnW := congrArg Zsqrtd.norm hW
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hZ_norm] at hnW
      have hW_nonneg : 0 ≤ W.norm := Zsqrtd.norm_nonneg (by decide) W
      refine ⟨W.norm.natAbs, Int.natCast_inj.mp ?_⟩
      rw [Int.natCast_mul, Int.natCast_pow, Int.natAbs_of_nonneg hW_nonneg]
      linear_combination hnW
    have hq_dvd_n : q ∣ n := dvd_trans (dvd_pow_self q two_ne_zero) hq_sq_dvd
    have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, hn.ne'⟩
    have hq_val : 2 ≤ padicValNat q n := by
      rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hq_prime.ne_one hn.ne']
      exact hq_sq_dvd
    have hq2 : q ≠ 2 := fun hq2' ↦ by rw [hq2'] at hq_val; omega
    have hcond : q.Prime ∧ q ≠ 2 ∧ q % 4 ≠ 3 := ⟨hq_prime, hq2, h3 q hq_mem⟩
    have hspec := Classical.choose_spec
      (exists_gaussianInt_prime_of_prime_ne_two hcond.1 hcond.2.1 hcond.2.2)
    have hπq_norm : (π q).norm = q := by simpa [π, hcond] using hspec.1
    have hπq_star_prime : _root_.Prime (star (π q)) := by simpa [π, hcond] using hspec.2.2.1
    have hπq_not_assoc : ¬ Associated (π q) (star (π q)) := by
      simpa [π, hcond] using hspec.2.2.2
    have hq_eq_mul : (q : GaussianInt) = π q * star (π q) := by
      have hm := Zsqrtd.norm_eq_mul_conj (π q)
      rw [hπq_norm] at hm
      simpa using hm
    have hstar_dvd_Z : star (π q) ∣ Z :=
      dvd_trans ⟨π q, by rw [hq_eq_mul, mul_comm]⟩ hq_dvd_Z
    obtain ⟨p, hp_mem, hp_dvd⟩ := prime_dvd_finset_prod hπq_star_prime hstar_dvd_Z
    have hstar_dvd_πp : star (π q) ∣ π p := hπq_star_prime.dvd_of_dvd_pow hp_dvd
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨w, hw⟩ := hstar_dvd_πp
      have hwnorm : w.norm = 1 := by
        have h1 := congrArg Zsqrtd.norm hw
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπq_norm] at h1
        have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
        exact mul_left_cancel₀ hq0 (by linarith)
      obtain ⟨u, hu⟩ := (Zsqrtd.norm_eq_one_iff' (by decide) w).mp hwnorm
      refine hπq_not_assoc ⟨u⁻¹, ?_⟩
      nth_rw 1 [hw]
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    · obtain ⟨w, hw⟩ := hstar_dvd_πp
      have hdiv : q ∣ p := by
        have h1 := congrArg Zsqrtd.norm hw
        rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπq_norm, hπ_norm p hp_mem] at h1
        refine ⟨w.norm.natAbs, Int.natCast_inj.mp ?_⟩
        rw [Int.natCast_mul, Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) w)]
        exact h1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rcases hp_prime.eq_one_or_self_of_dvd q hdiv with hq1 | hqp
      · exact hq_prime.ne_one hq1
      · exact hpq hqp.symm

/-- A positive natural number `n` is a sum of two coprime squares if and only if
`v₂(n) ≤ 1` and `n` has no prime factor `q ≡ 3 [MOD 4]`. -/
theorem exists_sq_add_sq_coprime_iff {n : ℕ} (hn : 0 < n) :
    (∃ a b : ℕ, n = a ^ 2 + b ^ 2 ∧ a.Coprime b) ↔
      padicValNat 2 n ≤ 1 ∧ ∀ q ∈ n.primeFactors, q % 4 ≠ 3 := by
  constructor
  · rintro ⟨a, b, rfl, hab⟩
    refine ⟨?_, fun q hq ↦ Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq
      (ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hab)⟩
    by_contra! h2
    rw [Nat.padicValNat_def] at h2
    have h4dvd : 4 ∣ a ^ 2 + b ^ 2 :=
      (Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne').mpr h2
    have hsq_mod : ∀ x : ℕ, x ^ 2 % 4 = (x % 2) ^ 2 := fun x ↦ by
      conv_lhs => rw [← Nat.div_add_mod x 2]
      have hx : (2 * (x / 2) + x % 2) ^ 2 = 4 * ((x / 2) ^ 2 + x / 2 * (x % 2)) + (x % 2) ^ 2 := by
        ring
      rw [hx, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h])
    have ha_sq : a ^ 2 % 4 = (a % 2) ^ 2 := hsq_mod a
    have hb_sq : b ^ 2 % 4 = (b % 2) ^ 2 := hsq_mod b
    have hmod0 : ((a % 2) ^ 2 + (b % 2) ^ 2) % 4 = 0 := by
      rw [← ha_sq, ← hb_sq, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h4dvd
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] at hmod0
    exact Nat.prime_two.not_dvd_one
      (hab ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb))
  · rintro ⟨h2, h3⟩
    exact exists_sq_add_sq_coprime_of_padicValNat_le_one hn h2 h3

end Nat

namespace Int

/-- A positive integer `n` is a sum of two coprime integer squares if and only if
`v₂(|n|) ≤ 1` and `|n|` has no prime factor `q ≡ 3 [MOD 4]`. -/
theorem exists_sq_add_sq_isCoprime_iff {n : ℤ} (hn : 0 < n) :
    (∃ a b : ℤ, n = a ^ 2 + b ^ 2 ∧ IsCoprime a b) ↔
      padicValNat 2 n.natAbs ≤ 1 ∧ ∀ q ∈ n.natAbs.primeFactors, q % 4 ≠ 3 := by
  have hn_abs : 0 < n.natAbs := Int.natAbs_pos.mpr hn.ne'
  rw [← Nat.exists_sq_add_sq_coprime_iff hn_abs]
  constructor
  · rintro ⟨a, b, rfl, hab⟩
    refine ⟨a.natAbs, b.natAbs, Int.natCast_inj.mp ?_, ?_⟩
    · rw [Int.natAbs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
      push_cast
      rw [sq_abs, sq_abs]
    · rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def, ← Int.isCoprime_iff_gcd_eq_one]
      exact hab
  · rintro ⟨a, b, hab, hcop⟩
    refine ⟨a, b, ?_, hcop.isCoprime⟩
    have hcast : ((n.natAbs : ℕ) : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast hab
    rwa [Int.natAbs_of_nonneg hn.le] at hcast

/-- Every positive integer `n` with `v₂(|n|) ≤ 1` and no prime factor `q ≡ 3 [MOD 4]` of `|n|`
can be written as `n = a ^ 2 + b ^ 2` with `a` and `b` coprime integers. -/
theorem exists_sq_add_sq_isCoprime_of_padicValNat_le_one {n : ℤ} (hn : 0 < n)
    (h2 : padicValNat 2 n.natAbs ≤ 1) (h3 : ∀ q ∈ n.natAbs.primeFactors, q % 4 ≠ 3) :
    ∃ a b : ℤ, n = a ^ 2 + b ^ 2 ∧ IsCoprime a b :=
  (exists_sq_add_sq_isCoprime_iff hn).mpr ⟨h2, h3⟩

end Int

namespace Nat

/-- The inert-and-dyadic part of `n : ℕ` with respect to sums of two squares, defined as
`2 ^ v₂(n) * ∏_{q ∈ primeFactors n, q ≡ 3 [MOD 4]} q ^ v_q(n)`. -/
def inertTwoSqPart (n : ℕ) : ℕ :=
  2 ^ padicValNat 2 n * ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q n

/-- The split part of `n : ℕ` with respect to sums of two squares, defined as
`∏_{p ∈ primeFactors n, p ≡ 1 [MOD 4]} p ^ v_p(n)`. -/
def splitTwoSqPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· % 4 = 1), p ^ padicValNat p n

/-- The half-inert-and-dyadic part of `n : ℕ` with respect to sums of two squares, defined as
`2 ^ (v₂(n) / 2) * ∏_{q ∈ primeFactors n, q ≡ 3 [MOD 4]} q ^ (v_q(n) / 2)`. -/
def halfInertTwoSqPart (n : ℕ) : ℕ :=
  2 ^ (padicValNat 2 n / 2) *
    ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ (padicValNat q n / 2)

/-- Definitional formula for `Nat.inertTwoSqPart`. -/
theorem inertTwoSqPart_def (n : ℕ) :
    n.inertTwoSqPart =
      2 ^ padicValNat 2 n * ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q n :=
  rfl

/-- Definitional formula for `Nat.splitTwoSqPart`. -/
theorem splitTwoSqPart_def (n : ℕ) :
    n.splitTwoSqPart = ∏ p ∈ n.primeFactors.filter (· % 4 = 1), p ^ padicValNat p n :=
  rfl

/-- Definitional formula for `Nat.halfInertTwoSqPart`. -/
theorem halfInertTwoSqPart_def (n : ℕ) :
    n.halfInertTwoSqPart =
      2 ^ (padicValNat 2 n / 2) *
        ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ (padicValNat q n / 2) :=
  rfl

/-- At `n = 0`, `Nat.inertTwoSqPart 0 = 1`. -/
@[simp]
theorem inertTwoSqPart_zero : inertTwoSqPart 0 = 1 := by
  simp [inertTwoSqPart_def, padicValNat_def]

/-- At `n = 0`, `Nat.splitTwoSqPart 0 = 1`. -/
@[simp]
theorem splitTwoSqPart_zero : splitTwoSqPart 0 = 1 := by
  simp [splitTwoSqPart_def]

/-- At `n = 0`, `Nat.halfInertTwoSqPart 0 = 1`. -/
@[simp]
theorem halfInertTwoSqPart_zero : halfInertTwoSqPart 0 = 1 := by
  simp [halfInertTwoSqPart_def, padicValNat_def]

/-- At `n = 1`, `Nat.inertTwoSqPart 1 = 1`. -/
@[simp]
theorem inertTwoSqPart_one : inertTwoSqPart 1 = 1 := by
  simp [inertTwoSqPart_def, padicValNat_def]

/-- At `n = 1`, `Nat.splitTwoSqPart 1 = 1`. -/
@[simp]
theorem splitTwoSqPart_one : splitTwoSqPart 1 = 1 := by
  simp [splitTwoSqPart_def]

/-- At `n = 1`, `Nat.halfInertTwoSqPart 1 = 1`. -/
@[simp]
theorem halfInertTwoSqPart_one : halfInertTwoSqPart 1 = 1 := by
  simp [halfInertTwoSqPart_def, padicValNat_def]

/-- For `n > 0`, `n.inertTwoSqPart` is positive. -/
theorem inertTwoSqPart_pos {n : ℕ} (hn : 0 < n) : 0 < n.inertTwoSqPart := by
  rw [inertTwoSqPart_def]
  refine mul_pos (pow_pos (by decide) _) (Finset.prod_pos fun q hq ↦ pow_pos ?_ _)
  exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hn

/-- For `n > 0`, `n.splitTwoSqPart` is positive. -/
theorem splitTwoSqPart_pos {n : ℕ} (hn : 0 < n) : 0 < n.splitTwoSqPart := by
  rw [splitTwoSqPart_def]
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ _
  exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hn

/-- For `n > 0`, `n.halfInertTwoSqPart` is positive. -/
theorem halfInertTwoSqPart_pos {n : ℕ} (hn : 0 < n) : 0 < n.halfInertTwoSqPart := by
  rw [halfInertTwoSqPart_def]
  refine mul_pos (pow_pos (by decide) _) (Finset.prod_pos fun q hq ↦ pow_pos ?_ _)
  exact Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1) hn

/-- `n.inertTwoSqPart` is never zero. -/
theorem inertTwoSqPart_ne_zero (n : ℕ) : n.inertTwoSqPart ≠ 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (inertTwoSqPart_pos hn).ne'

/-- `n.splitTwoSqPart` is never zero. -/
theorem splitTwoSqPart_ne_zero (n : ℕ) : n.splitTwoSqPart ≠ 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (splitTwoSqPart_pos hn).ne'

/-- `n.halfInertTwoSqPart` is never zero. -/
theorem halfInertTwoSqPart_ne_zero (n : ℕ) : n.halfInertTwoSqPart ≠ 0 := by
  rcases eq_zero_or_pos n with rfl | hn
  · simp
  · exact (halfInertTwoSqPart_pos hn).ne'

/-- Every positive natural number factors as `n.inertTwoSqPart * n.splitTwoSqPart = n`. -/
theorem inertTwoSqPart_mul_splitTwoSqPart {n : ℕ} (hn : 0 < n) :
    n.inertTwoSqPart * n.splitTwoSqPart = n := by
  rw [inertTwoSqPart_def, splitTwoSqPart_def]
  let f : ℕ → ℕ := fun p ↦ p ^ padicValNat p n
  have h2_prod : 2 ^ padicValNat 2 n = ∏ p ∈ n.primeFactors.filter (· = 2), f p := by
    rw [Finset.filter_eq' n.primeFactors 2]
    split_ifs with h2
    · exact (Finset.prod_singleton f 2).symm
    · have hndvd : ¬ 2 ∣ n := fun hdvd ↦
        h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn.ne'⟩)
      have hv0 : padicValNat 2 n = 0 := by
        rw [Nat.padicValNat_def]
        exact multiplicity_eq_zero_of_not_dvd hndvd
      rw [Finset.prod_empty, hv0, pow_zero]
  have hfilter3 : (n.primeFactors.filter (· ≠ 2)).filter (· % 4 = 3) =
      n.primeFactors.filter (· % 4 = 3) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hp4⟩
      exact ⟨hp, hp4⟩
    · rintro ⟨hp, hp4⟩
      exact ⟨⟨hp, fun h ↦ by omega⟩, hp4⟩
  have hfilter1 : (n.primeFactors.filter (· ≠ 2)).filter (· % 4 ≠ 3) =
      n.primeFactors.filter (· % 4 = 1) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hp2⟩, hp4⟩
      refine ⟨hp, ?_⟩
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · omega
    · rintro ⟨hp, hp4⟩
      exact ⟨⟨hp, fun h ↦ by omega⟩, fun h ↦ by omega⟩
  have hsplit_odd :
      (∏ q ∈ n.primeFactors.filter (· % 4 = 3), f q) *
        (∏ p ∈ n.primeFactors.filter (· % 4 = 1), f p) =
        ∏ p ∈ n.primeFactors.filter (· ≠ 2), f p := by
    rw [← hfilter3, ← hfilter1]
    exact Finset.prod_filter_mul_prod_filter_not (n.primeFactors.filter (· ≠ 2)) (· % 4 = 3) f
  rw [h2_prod, mul_assoc, hsplit_odd,
    Finset.prod_filter_mul_prod_filter_not n.primeFactors (· = 2) f]
  have hcongr : ∏ p ∈ n.primeFactors, f p = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp only [f]
    rw [Nat.padicValNat_def, Nat.factorization_def n (Nat.prime_of_mem_primeFactors hp)]
  rw [hcongr, ← Nat.prod_factorization_eq_prod_primeFactors (fun p k ↦ p ^ k)]
  exact Nat.prod_factorization_pow_eq_self hn.ne'

/-- For `n > 0`, `n.inertTwoSqPart` divides `n`. -/
theorem inertTwoSqPart_dvd {n : ℕ} (hn : 0 < n) : n.inertTwoSqPart ∣ n :=
  ⟨n.splitTwoSqPart, (inertTwoSqPart_mul_splitTwoSqPart hn).symm⟩

/-- For `n > 0`, `n.splitTwoSqPart` divides `n`. -/
theorem splitTwoSqPart_dvd {n : ℕ} (hn : 0 < n) : n.splitTwoSqPart ∣ n :=
  ⟨n.inertTwoSqPart, by rw [mul_comm, inertTwoSqPart_mul_splitTwoSqPart hn]⟩

/-- `n.inertTwoSqPart` and `n.splitTwoSqPart` are coprime. -/
theorem coprime_inertTwoSqPart_splitTwoSqPart (n : ℕ) :
    n.inertTwoSqPart.Coprime n.splitTwoSqPart := by
  rw [inertTwoSqPart_def, splitTwoSqPart_def]
  refine Nat.Coprime.mul_left ?_ ?_
  · refine Nat.Coprime.prod_right fun p hp ↦ ?_
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp4 := (Finset.mem_filter.mp hp).2
    have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      rcases hp_prime.eq_one_or_self_of_dvd 2 hdvd with h21 | h2p
      · exact absurd h21 (by decide)
      · rw [← h2p] at hp4
        exact absurd hp4 (by decide)).pow _ _
  · refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun p hp ↦ ?_
    have hq_mem := (Finset.mem_filter.mp hq).1
    have hq4 := (Finset.mem_filter.mp hq).2
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp4 := (Finset.mem_filter.mp hp).2
    have hqp : q ≠ p := fun h ↦ by omega
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq_mem)
      (Nat.prime_of_mem_primeFactors hp_mem) |>.mpr hqp).pow _ _

/-- Every prime factor of `n.splitTwoSqPart` is congruent to `1` modulo `4`. -/
theorem mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart {n p : ℕ}
    (hp : p ∈ n.splitTwoSqPart.primeFactors) : p % 4 = 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n.splitTwoSqPart := Nat.dvd_of_mem_primeFactors hp
  rw [splitTwoSqPart_def] at hp_dvd
  obtain ⟨q, hq, hdvd⟩ := prime_dvd_finset_prod hp_prime.prime hp_dvd
  have hq_mem := (Finset.mem_filter.mp hq).1
  have hq4 := (Finset.mem_filter.mp hq).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hqp : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.prime.dvd_of_dvd_pow hdvd)
  rwa [hqp]

/-- For `n > 0`, the prime factors of `n.splitTwoSqPart` are precisely the prime factors of `n`
congruent to `1` modulo `4`. -/
theorem mem_primeFactors_splitTwoSqPart_iff {n p : ℕ} (hn : 0 < n) :
    p ∈ n.splitTwoSqPart.primeFactors ↔ p ∈ n.primeFactors ∧ p % 4 = 1 := by
  constructor
  · intro hp
    exact ⟨Nat.primeFactors_mono (splitTwoSqPart_dvd hn) hn.ne' hp,
      mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart hp⟩
  · rintro ⟨hp, hp4⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : 0 < padicValNat p n := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def n hp_prime]
      exact hp_prime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hdvd : p ∣ n.splitTwoSqPart := by
      rw [splitTwoSqPart_def]
      exact dvd_trans (dvd_pow_self p hp_pos.ne')
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp4⟩))
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, splitTwoSqPart_ne_zero n⟩

/-- The `2`-adic valuation of `n.splitTwoSqPart` is `0`. -/
theorem padicValNat_two_splitTwoSqPart (n : ℕ) : padicValNat 2 n.splitTwoSqPart = 0 := by
  rw [Nat.padicValNat_def]
  refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ ?_
  have hmem : 2 ∈ n.splitTwoSqPart.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, splitTwoSqPart_ne_zero n⟩
  have h1 := mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart hmem
  exact absurd h1 (by decide)

/-- For every `n > 0`, `n.splitTwoSqPart` is a sum of two coprime squares. -/
theorem exists_sq_add_sq_coprime_splitTwoSqPart {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℕ, n.splitTwoSqPart = a ^ 2 + b ^ 2 ∧ a.Coprime b := by
  refine exists_sq_add_sq_coprime_of_padicValNat_le_one (splitTwoSqPart_pos hn) ?_ ?_
  · rw [padicValNat_two_splitTwoSqPart]
    exact zero_le_one
  · intro q hq
    rw [mod_four_eq_one_of_mem_primeFactors_splitTwoSqPart hq]
    decide

/-- When `v₂(n)` is even and every prime factor `q ≡ 3 [MOD 4]` of `n` has even valuation,
`n.inertTwoSqPart` is the square of `n.halfInertTwoSqPart`. -/
theorem inertTwoSqPart_eq_sq_of_even {n : ℕ} (h2 : Even (padicValNat 2 n))
    (h3 : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) :
    n.inertTwoSqPart = n.halfInertTwoSqPart ^ 2 := by
  rw [inertTwoSqPart_def, halfInertTwoSqPart_def, mul_pow, ← pow_mul, ← Finset.prod_pow]
  obtain ⟨k2, hk2⟩ := h2
  have h2exp : padicValNat 2 n / 2 * 2 = padicValNat 2 n := by omega
  rw [h2exp]
  congr 1
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [← pow_mul]
  obtain ⟨kq, hkq⟩ := h3 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hqexp : padicValNat q n / 2 * 2 = padicValNat q n := by omega
  rw [hqexp]

/-- When `v₂(n)` is odd and every prime factor `q ≡ 3 [MOD 4]` of `n` has even valuation,
`n.inertTwoSqPart` equals `2 * n.halfInertTwoSqPart ^ 2`. -/
theorem inertTwoSqPart_eq_two_mul_sq_of_odd {n : ℕ} (h2 : Odd (padicValNat 2 n))
    (h3 : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) :
    n.inertTwoSqPart = 2 * n.halfInertTwoSqPart ^ 2 := by
  rw [inertTwoSqPart_def, halfInertTwoSqPart_def, mul_pow, ← pow_mul, ← Finset.prod_pow]
  obtain ⟨k2, hk2⟩ := h2
  have h2exp : padicValNat 2 n = padicValNat 2 n / 2 * 2 + 1 := by omega
  have hprod : ∏ q ∈ n.primeFactors.filter (· % 4 = 3), (q ^ (padicValNat q n / 2)) ^ 2 =
      ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q n := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [← pow_mul]
    obtain ⟨kq, hkq⟩ := h3 q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    rw [show padicValNat q n / 2 * 2 = padicValNat q n by omega]
  nth_rw 1 [h2exp]
  rw [pow_succ', hprod]
  ring

/-- When every prime factor `q ≡ 3 [MOD 4]` of `n > 0` has even valuation,
`n.halfInertTwoSqPart ^ 2` divides `n`. -/
theorem halfInertTwoSqPart_sq_dvd {n : ℕ} (hn : 0 < n)
    (h3 : ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)) :
    n.halfInertTwoSqPart ^ 2 ∣ n := by
  refine dvd_trans ?_ (inertTwoSqPart_dvd hn)
  rcases Nat.even_or_odd (padicValNat 2 n) with h2 | h2
  · rw [inertTwoSqPart_eq_sq_of_even h2 h3]
  · rw [inertTwoSqPart_eq_two_mul_sq_of_odd h2 h3]
    exact dvd_mul_left _ _

/-- For any positive natural number `n = a ^ 2 + b ^ 2`, `n.halfInertTwoSqPart` divides
`Nat.gcd a b`. -/
theorem halfInertTwoSqPart_dvd_gcd {n a b : ℕ} (hn : 0 < n) (h : n = a ^ 2 + b ^ 2) :
    n.halfInertTwoSqPart ∣ Nat.gcd a b := by
  let g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero (mt Nat.gcd_eq_zero_iff.mp ?_)
    rintro ⟨rfl, rfl⟩
    simp at h
    omega
  let a₀ : ℕ := a / g
  let b₀ : ℕ := b / g
  have hcop : a₀.Coprime b₀ := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha : a = g * a₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb : b = g * b₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  let m : ℕ := a₀ ^ 2 + b₀ ^ 2
  have hngm : n = g ^ 2 * m := by
    rw [h, ha, hb]
    simp only [m]
    ring
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', mul_zero] at hngm
    omega
  obtain ⟨hm2, hm3⟩ := (exists_sq_add_sq_coprime_iff hm_pos).mp ⟨a₀, b₀, rfl, hcop⟩
  have hval_eq : ∀ p : ℕ, p.Prime →
      padicValNat p n = 2 * padicValNat p g + padicValNat p m := by
    intro p hp
    rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
      ← Nat.factorization_def n hp, ← Nat.factorization_def g hp, ← Nat.factorization_def m hp,
      hngm, Nat.factorization_mul (pow_ne_zero 2 hg_pos.ne') hm_pos.ne',
      Nat.factorization_pow]
    simp
  have h2_div : padicValNat 2 n / 2 = padicValNat 2 g := by
    rw [hval_eq 2 Nat.prime_two]
    omega
  have hq_div : ∀ q ∈ n.primeFactors.filter (· % 4 = 3),
      padicValNat q n / 2 = padicValNat q g := by
    intro q hq
    have hq_mem := (Finset.mem_filter.mp hq).1
    have hq4 := (Finset.mem_filter.mp hq).2
    have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ndvd : ¬ q ∣ m := fun hdvd ↦
      hm3 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hm_pos.ne'⟩) hq4
    have hqm0 : padicValNat q m = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hq_ndvd
    rw [hval_eq q hq_prime, hqm0, add_zero]
    omega
  have hhalf_eq : n.halfInertTwoSqPart =
      2 ^ padicValNat 2 g * ∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q g := by
    rw [halfInertTwoSqPart_def, h2_div]
    congr 1
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hq_div q hq]
  rw [hhalf_eq]
  have h2_dvd_g : 2 ^ padicValNat 2 g ∣ g := by
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 g
  have hq_dvd_g : ∀ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q g ∣ g := by
    intro q _
    rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd q g
  have hprod_dvd_g : (∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q g) ∣ g := by
    refine nat_prod_dvd_of_coprime ?_ hq_dvd_g
    intro q₁ hq₁ q₂ hq₂ hne
    exact Nat.Coprime.pow (padicValNat q₁ g) (padicValNat q₂ g)
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₁).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq₂).1)).mpr hne)
  have hcop_2_prod :
      Nat.Coprime (2 ^ padicValNat 2 g)
        (∏ q ∈ n.primeFactors.filter (· % 4 = 3), q ^ padicValNat q g) := by
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq4 := (Finset.mem_filter.mp hq).2
    exact (Nat.coprime_primes Nat.prime_two hq_prime |>.mpr fun h2q ↦ by omega).pow _ _
  exact hcop_2_prod.mul_dvd_of_dvd_of_dvd h2_dvd_g hprod_dvd_g

end Nat

namespace Int

/-- For any positive natural number `n` with `(n : ℤ) = c ^ 2 + d ^ 2`, `n.halfInertTwoSqPart`
divides `Int.gcd c d`. -/
theorem halfInertTwoSqPart_dvd_gcd {n : ℕ} {c d : ℤ} (hn : 0 < n)
    (h : (n : ℤ) = c ^ 2 + d ^ 2) : n.halfInertTwoSqPart ∣ Int.gcd c d := by
  have hnat : n = c.natAbs ^ 2 + d.natAbs ^ 2 := by
    refine Int.natCast_inj.mp ?_
    push_cast
    rw [sq_abs, sq_abs, ← h]
  rw [Int.gcd_def]
  exact Nat.halfInertTwoSqPart_dvd_gcd hn hnat

end Int
