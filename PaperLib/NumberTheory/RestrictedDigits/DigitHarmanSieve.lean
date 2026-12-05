module

public import PaperLib.NumberTheory.RestrictedDigits.Basic
public import PaperLib.NumberTheory.Sieve.Buchstab
public import PaperLib.NumberTheory.Sieve.FundamentalLemma

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.LFunctions.Mertens
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Coprime Decimal Blocks, Almost-Prime Sieving, and Harman Comparison Reduction

This module develops the coprime-units decimal block decomposition, Type I beta-sieve almost-prime
extraction, and Harman's comparison sieve reduction for primes omitting a decimal digit:
* **Coprime-units decimal blocks**: `coprimeUnitsDigits d`, `restrictedCoreFinset d k`, and
  `restrictedCoprimeBlock d k` (`d < 10`, `1 ≤ k`), with cardinality, coprimality, digit omission,
  non-coprime modulus vanishing, and factor-`4` progression error transfer.
* **Type I almost-prime extraction**: prime-factor bounds from `Nat.primorialLt z`, sieve dimension
  and Mertens bounds for `coprimeTenLocalDensity`, and infinitude of almost-primes omitting `d < 10`
  under `HasCoprimeCoreEquidistribution` (including `θ = 502 / 1000`).
* **Reference block and Harman reduction**: `referenceCoprimeBlock d k`, its unconditional
  `≫ 10 ^ k / k` prime count, Buchstab decompositions, and
  `infinite_primes_omitsDigit_ten_of_harmanBalance`.

## Source correspondence
* J. Maynard, *Primes with restricted digits*, Invent. Math. **217** (2019), 127–218, §§4–6;
  companion blueprint subsections on coprime-units decimal blocks, Type I beta-sieve almost-prime
  extraction, and Harman's comparison sieve reduction.
-/

@[expose] public section

namespace Nat.RestrictedDigits.HarmanSieve

/-! ### 1. Coprime-Units Decimal Digits and Restricted Coprime Blocks -/

/-- Trailing decimal digits in `{1, 3, 7, 9}` distinct from the forbidden digit `d`. -/
def coprimeUnitsDigits (d : ℕ) : Finset ℕ := ({1, 3, 7, 9} : Finset ℕ).erase d

/-- Membership characterization for `coprimeUnitsDigits`. -/
@[scoped simp] theorem mem_coprimeUnitsDigits {d r : ℕ} :
    r ∈ coprimeUnitsDigits d ↔ r ≠ d ∧ (r = 1 ∨ r = 3 ∨ r = 7 ∨ r = 9) := by
  simp [coprimeUnitsDigits]

/-- For every `d : ℕ`, at least `3` coprime decimal units differ from `d`. -/
theorem three_le_card_coprimeUnitsDigits (d : ℕ) : 3 ≤ (coprimeUnitsDigits d).card := by
  by_cases hd : d ∈ ({1, 3, 7, 9} : Finset ℕ)
  · exact (by decide : ∀ x ∈ ({1, 3, 7, 9} : Finset ℕ), 3 ≤ (coprimeUnitsDigits x).card) d hd
  · rw [coprimeUnitsDigits, Finset.erase_eq_of_notMem hd]
    decide

/-- For every `d : ℕ`, `coprimeUnitsDigits d` has at most `4` elements. -/
theorem card_coprimeUnitsDigits_le_four (d : ℕ) : (coprimeUnitsDigits d).card ≤ 4 :=
  (Finset.card_le_card (Finset.erase_subset d ({1, 3, 7, 9} : Finset ℕ))).trans (by decide)

private lemma coprimeUnitsDigits_nonempty (d : ℕ) : (coprimeUnitsDigits d).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (three_le_card_coprimeUnitsDigits d))

/-- Every `r ∈ coprimeUnitsDigits d` satisfies `1 ≤ r`. -/
theorem one_le_of_mem_coprimeUnitsDigits {d r : ℕ} (hr : r ∈ coprimeUnitsDigits d) : 1 ≤ r :=
  (by decide : ∀ x ∈ ({1, 3, 7, 9} : Finset ℕ), 1 ≤ x) r (Finset.mem_of_mem_erase hr)

/-- Every `r ∈ coprimeUnitsDigits d` satisfies `r < 10`. -/
theorem lt_ten_of_mem_coprimeUnitsDigits {d r : ℕ} (hr : r ∈ coprimeUnitsDigits d) : r < 10 :=
  (by decide : ∀ x ∈ ({1, 3, 7, 9} : Finset ℕ), x < 10) r (Finset.mem_of_mem_erase hr)

/-- Every `r ∈ coprimeUnitsDigits d` is distinct from `d`. -/
theorem ne_of_mem_coprimeUnitsDigits {d r : ℕ} (hr : r ∈ coprimeUnitsDigits d) : r ≠ d :=
  (mem_coprimeUnitsDigits.mp hr).1

/-- Every `r ∈ coprimeUnitsDigits d` is coprime to `10`. -/
theorem coprime_ten_of_mem_coprimeUnitsDigits {d r : ℕ} (hr : r ∈ coprimeUnitsDigits d) :
    r.Coprime 10 :=
  (by decide : ∀ x ∈ ({1, 3, 7, 9} : Finset ℕ), x.Coprime 10) r (Finset.mem_of_mem_erase hr)

/-- Prefix decimal core finset of length `k` omitting digit `d` in base `10`. -/
def restrictedCoreFinset (d k : ℕ) : Finset ℕ :=
  if d = 0 then (Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)
  else (Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 d)

/-- Every element of `restrictedCoreFinset d k` is strictly less than `10 ^ k`. -/
theorem lt_ten_pow_of_mem_restrictedCoreFinset {d k m : ℕ} (hm : m ∈ restrictedCoreFinset d k) :
    m < 10 ^ k := by
  unfold restrictedCoreFinset at hm
  split_ifs at hm
  · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1

/-- Every element of `restrictedCoreFinset d k` omits digit `d` in base `10`. -/
theorem omitsDigit_of_mem_restrictedCoreFinset {d k m : ℕ} (hm : m ∈ restrictedCoreFinset d k) :
    Nat.OmitsDigit 10 d m := by
  unfold restrictedCoreFinset at hm
  split_ifs at hm with hd0
  · exact hd0 ▸ (Finset.mem_filter.mp hm).2
  · exact (Finset.mem_filter.mp hm).2

/-- Uniform exact cardinality `(restrictedCoreFinset d k).card = 9 ^ k` for `d < 10` and `1 ≤ k`. -/
theorem card_restrictedCoreFinset {d k : ℕ} (hd : d < 10) (hk : 1 ≤ k) :
    (restrictedCoreFinset d k).card = 9 ^ k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp only [restrictedCoreFinset, ↓reduceIte]
    let A := (Finset.range (10 ^ (k - 1))).filter (Nat.OmitsDigit 10 0)
    let B := (Finset.Ico (10 ^ (k - 1)) (10 ^ k)).filter (Nat.OmitsDigit 10 0)
    let C := (Finset.range (10 ^ k)).filter (Nat.OmitsDigit 10 0)
    have hpow_le : 10 ^ (k - 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun m hmA hmB ↦ by
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hmA).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmB).1).1
      omega
    have hunion : A ∪ B = C := by
      ext m
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      refine ⟨fun h ↦ ?_, fun ⟨hlt, homit⟩ ↦ ?_⟩
      · rcases h with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩
        · exact ⟨lt_of_lt_of_le h1 hpow_le, h2⟩
        · exact ⟨h1, h2⟩
      · by_cases hge : 10 ^ (k - 1) ≤ m
        · exact Or.inr ⟨⟨hge, hlt⟩, homit⟩
        · exact Or.inl ⟨by omega, homit⟩
    have hcard_union : A.card + B.card = C.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hA : A.card = ∑ i ∈ Finset.range k, 9 ^ i := by
      have hk1 : k - 1 + 1 = k := by omega
      simpa [A, hk1] using Nat.card_filter_omitsDigit_zero_range_pow (by decide : 2 ≤ 10) (k - 1)
    have hC : C.card = (∑ i ∈ Finset.range k, 9 ^ i) + 9 ^ k := by
      rw [← Finset.sum_range_succ]
      simpa [C] using Nat.card_filter_omitsDigit_zero_range_pow (by decide : 2 ≤ 10) k
    change B.card = 9 ^ k
    omega
  · have hd0 : d ≠ 0 := by omega
    simp only [restrictedCoreFinset, hd0, ↓reduceIte]
    exact Nat.card_filter_omitsDigit_ten_range_pow hd_pos hd k

/-- Coprime-units restricted decimal block `{10 * m + r}` omitting digit `d`. -/
def restrictedCoprimeBlock (d k : ℕ) : Finset ℕ :=
  (restrictedCoreFinset d k ×ˢ coprimeUnitsDigits d).image (fun p ↦ 10 * p.1 + p.2)

/-- Euclidean injectivity of `(m, r) ↦ 10 * m + r` on `S ×ˢ coprimeUnitsDigits d`. -/
theorem injOn_decimalAppend (d : ℕ) (S : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ 10 * p.1 + p.2)
      (((S ×ˢ coprimeUnitsDigits d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hr₁ := lt_ten_of_mem_coprimeUnitsDigits (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
  have hr₂ := lt_ten_of_mem_coprimeUnitsDigits (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
  have hmod : (10 * p₁.1 + p₁.2) % 10 = (10 * p₂.1 + p₂.2) % 10 := congrArg (· % 10) heq
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂] at hmod
  dsimp only at heq
  exact Prod.ext (by omega) hmod

/-- Product cardinality formula for `restrictedCoprimeBlock d k`. -/
theorem card_restrictedCoprimeBlock_eq_mul (d k : ℕ) :
    (restrictedCoprimeBlock d k).card =
      (restrictedCoreFinset d k).card * (coprimeUnitsDigits d).card := by
  rw [restrictedCoprimeBlock,
    Finset.card_image_of_injOn (injOn_decimalAppend d (restrictedCoreFinset d k)),
    Finset.card_product]

/-- Exact cardinality `(coprimeUnitsDigits d).card * 9 ^ k` of `restrictedCoprimeBlock`. -/
theorem card_restrictedCoprimeBlock {d k : ℕ} (hd : d < 10) (hk : 1 ≤ k) :
    (restrictedCoprimeBlock d k).card = (coprimeUnitsDigits d).card * 9 ^ k := by
  rw [card_restrictedCoprimeBlock_eq_mul, card_restrictedCoreFinset hd hk, mul_comm]

/-- Lower bound `3 * 9 ^ k ≤ (restrictedCoprimeBlock d k).card` for `d < 10`, `1 ≤ k`. -/
theorem three_mul_nine_pow_le_card_restrictedCoprimeBlock {d k : ℕ} (hd : d < 10) (hk : 1 ≤ k) :
    3 * 9 ^ k ≤ (restrictedCoprimeBlock d k).card :=
  card_restrictedCoprimeBlock hd hk ▸
    Nat.mul_le_mul_right (9 ^ k) (three_le_card_coprimeUnitsDigits d)

/-- Upper bound `(restrictedCoprimeBlock d k).card ≤ 4 * 9 ^ k` for `d < 10`, `1 ≤ k`. -/
theorem card_restrictedCoprimeBlock_le_four_mul_nine_pow {d k : ℕ} (hd : d < 10) (hk : 1 ≤ k) :
    (restrictedCoprimeBlock d k).card ≤ 4 * 9 ^ k :=
  card_restrictedCoprimeBlock hd hk ▸
    Nat.mul_le_mul_right (9 ^ k) (card_coprimeUnitsDigits_le_four d)

/-- Every `n ∈ restrictedCoprimeBlock d k` is positive (`1 ≤ n`). -/
theorem one_le_of_mem_restrictedCoprimeBlock {d k n : ℕ} (hn : n ∈ restrictedCoprimeBlock d k) :
    1 ≤ n := by
  rcases Finset.mem_image.mp hn with ⟨⟨m, r⟩, hmr, rfl⟩
  have hr : 1 ≤ r := one_le_of_mem_coprimeUnitsDigits (Finset.mem_product.mp hmr).2
  omega

/-- Every `n ∈ restrictedCoprimeBlock d k` satisfies `n < 10 ^ (k + 1)`. -/
theorem lt_ten_pow_succ_of_mem_restrictedCoprimeBlock {d k n : ℕ}
    (hn : n ∈ restrictedCoprimeBlock d k) : n < 10 ^ (k + 1) := by
  rcases Finset.mem_image.mp hn with ⟨⟨m, r⟩, hmr, rfl⟩
  obtain ⟨hm_core, hr_units⟩ := Finset.mem_product.mp hmr
  have hm_lt : m < 10 ^ k := lt_ten_pow_of_mem_restrictedCoreFinset hm_core
  have hr_lt : r < 10 := lt_ten_of_mem_coprimeUnitsDigits hr_units
  have h10k : 10 * (m + 1) ≤ 10 ^ (k + 1) := Nat.pow_succ' ▸ Nat.mul_le_mul_left 10 hm_lt
  omega

/-- Every `n ∈ restrictedCoprimeBlock d k` is coprime to `10`. -/
theorem coprime_ten_of_mem_restrictedCoprimeBlock {d k n : ℕ}
    (hn : n ∈ restrictedCoprimeBlock d k) : n.Coprime 10 := by
  rcases Finset.mem_image.mp hn with ⟨⟨m, r⟩, hmr, rfl⟩
  have hr_u := (Finset.mem_product.mp hmr).2
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec 10 (10 * m + r), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (lt_ten_of_mem_coprimeUnitsDigits hr_u)]
  exact coprime_ten_of_mem_coprimeUnitsDigits hr_u

/-- Every `n ∈ restrictedCoprimeBlock d k` omits digit `d` in base `10`. -/
theorem omitsDigit_of_mem_restrictedCoprimeBlock {d k n : ℕ}
    (hn : n ∈ restrictedCoprimeBlock d k) : Nat.OmitsDigit 10 d n := by
  rcases Finset.mem_image.mp hn with ⟨⟨m, r⟩, hmr, rfl⟩
  obtain ⟨hm_core, hr_u⟩ := Finset.mem_product.mp hmr
  have hm_omit := omitsDigit_of_mem_restrictedCoreFinset hm_core
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact (Nat.omitsDigit_zero_mul_add_iff (by decide) (one_le_of_mem_coprimeUnitsDigits hr_u)
      (lt_ten_of_mem_coprimeUnitsDigits hr_u)).mpr hm_omit
  · exact (Nat.omitsDigit_mul_add_iff (by decide) hd_pos
      (lt_ten_of_mem_coprimeUnitsDigits hr_u)).mpr ⟨ne_of_mem_coprimeUnitsDigits hr_u, hm_omit⟩

/-- Digit-list reformulation: `d ∉ Nat.digits 10 n` for `n ∈ restrictedCoprimeBlock d k`. -/
theorem notMem_digits_of_mem_restrictedCoprimeBlock {d k n : ℕ}
    (hn : n ∈ restrictedCoprimeBlock d k) : d ∉ Nat.digits 10 n :=
  Nat.omitsDigit_iff.mp (omitsDigit_of_mem_restrictedCoprimeBlock hn)

/-- Whenever `¬ q.Coprime 10`, no element of `restrictedCoprimeBlock d k` is divisible by `q`. -/
theorem filter_dvd_restrictedCoprimeBlock_eq_empty {d k q : ℕ} (hq : ¬ q.Coprime 10) :
    (restrictedCoprimeBlock d k).filter (q ∣ ·) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hn hdvd ↦
    hq ((coprime_ten_of_mem_restrictedCoprimeBlock hn).coprime_dvd_left hdvd)

/-- Local vanishing at `p = 2` on `restrictedCoprimeBlock d k`. -/
@[scoped simp] theorem card_filter_dvd_two_restrictedCoprimeBlock (d k : ℕ) :
    ((restrictedCoprimeBlock d k).filter (2 ∣ ·)).card = 0 := by
  rw [filter_dvd_restrictedCoprimeBlock_eq_empty (by decide : ¬ Nat.Coprime 2 10),
    Finset.card_empty]

/-- Local vanishing at `p = 5` on `restrictedCoprimeBlock d k`. -/
@[scoped simp] theorem card_filter_dvd_five_restrictedCoprimeBlock (d k : ℕ) :
    ((restrictedCoprimeBlock d k).filter (5 ∣ ·)).card = 0 := by
  rw [filter_dvd_restrictedCoprimeBlock_eq_empty (by decide : ¬ Nat.Coprime 5 10),
    Finset.card_empty]

/-- Fiber decomposition of multiples of `q` in `restrictedCoprimeBlock d k` over trailing units. -/
theorem card_filter_dvd_restrictedCoprimeBlock_eq_sum (d k q : ℕ) :
    ((restrictedCoprimeBlock d k).filter (q ∣ ·)).card =
      ∑ r ∈ coprimeUnitsDigits d,
        ((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card := by
  rw [restrictedCoprimeBlock, Finset.filter_image]
  have hinj := (injOn_decimalAppend d (restrictedCoreFinset d k)).mono
    (Finset.coe_subset.mpr (Finset.filter_subset
      (fun p : ℕ × ℕ ↦ q ∣ 10 * p.1 + p.2) (restrictedCoreFinset d k ×ˢ coprimeUnitsDigits d)))
  rw [Finset.card_image_of_injOn hinj, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Nat.dvd_iff_mod_eq_zero)

/-- For `1 ≤ q` with `q.Coprime 10`, `(10 * m + r) % q = 0` reduces to `m % q = a` (`a < q`). -/
theorem exists_mod_iff_of_coprime_ten {q : ℕ} (hq1 : 1 ≤ q) (hq : q.Coprime 10) (r : ℕ) :
    ∃ a < q, ∀ m : ℕ, (10 * m + r) % q = 0 ↔ m % q = a := by
  have hne : NeZero q := ⟨by omega⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime 10 hq.symm
  let x : ZMod q := -(r : ZMod q) * (↑u⁻¹ : ZMod q)
  refine ⟨x.val, ZMod.val_lt x, fun m ↦ ?_⟩
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  have hx_iff : (m % q = x.val) ↔ ((m : ZMod q) = x) := by
    rw [← ZMod.val_natCast q m]
    exact ⟨fun h ↦ ZMod.val_injective q h, congrArg ZMod.val⟩
  rw [hx_iff, Nat.cast_add, Nat.cast_mul, show ((10 : ℕ) : ZMod q) = (u : ZMod q) by simp [u]]
  refine ⟨fun h0 ↦ ?_, fun hm_eq ↦ ?_⟩
  · have hm_eq : (u : ZMod q) * (m : ZMod q) = -(r : ZMod q) := eq_neg_of_add_eq_zero_left h0
    calc
      (m : ZMod q) = (↑u⁻¹ : ZMod q) * ((u : ZMod q) * (m : ZMod q)) := by simp
      _ = -(r : ZMod q) * (↑u⁻¹ : ZMod q) := by rw [hm_eq, mul_comm]
  · rw [hm_eq]
    dsimp only [x]
    calc
      (u : ZMod q) * (-(r : ZMod q) * (↑u⁻¹ : ZMod q)) + (r : ZMod q) =
          -(r : ZMod q) * ((u : ZMod q) * (↑u⁻¹ : ZMod q)) + (r : ZMod q) := by ring
      _ = -(r : ZMod q) * 1 + (r : ZMod q) := by simp
      _ = 0 := by ring

/-- Mod-`q` progression error transfer from `restrictedCoreFinset` to `restrictedCoprimeBlock`. -/
theorem abs_card_filter_dvd_restrictedCoprimeBlock_sub_le {d k q : ℕ} {E : ℝ}
    (hE : ∀ r ∈ coprimeUnitsDigits d,
      |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
        ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤ E) :
    |(((restrictedCoprimeBlock d k).filter (q ∣ ·)).card : ℝ) -
      ((restrictedCoprimeBlock d k).card : ℝ) / (q : ℝ)| ≤ 4 * E := by
  obtain ⟨r₀, hr₀⟩ := coprimeUnitsDigits_nonempty d
  have hE_nn : 0 ≤ E := (abs_nonneg _).trans (hE r₀ hr₀)
  have hdecomp : (((restrictedCoprimeBlock d k).filter (q ∣ ·)).card : ℝ) -
      ((restrictedCoprimeBlock d k).card : ℝ) / (q : ℝ) =
      ∑ r ∈ coprimeUnitsDigits d,
        ((((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)) := by
    rw [card_filter_dvd_restrictedCoprimeBlock_eq_sum, Nat.cast_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, card_restrictedCoprimeBlock_eq_mul, Nat.cast_mul]
    ring
  rw [hdecomp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hE).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard4 : ((coprimeUnitsDigits d).card : ℝ) ≤ 4 := by
    exact_mod_cast card_coprimeUnitsDigits_le_four d
  nlinarith

/-! ### 2. Sifted Primality, Almost-Prime Extraction, and Type I Sieve Infinitude -/

private lemma pow_le_cast_prod_of_forall_le {z : ℝ} (hz : 0 ≤ z) :
    ∀ {L : List ℕ}, (∀ p ∈ L, z ≤ (p : ℝ)) → z ^ L.length ≤ (L.prod : ℝ)
  | [], _ => by simp
  | p :: t, hall => by
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, _root_.pow_succ']
    exact mul_le_mul (hall p List.mem_cons_self)
      (pow_le_cast_prod_of_forall_le hz fun q hq ↦ hall q (List.mem_cons_of_mem p hq))
      (pow_nonneg hz t.length) (Nat.cast_nonneg p)

/-- Bound `n.primeFactorsList.length ≤ r` for `1 ≤ n < z ^ (r + 1)` coprime to `primorialLt`. -/
theorem length_primeFactorsList_le_of_coprime_primorialLt {n r : ℕ} {z : ℝ} (hn : 1 ≤ n)
    (hz : 1 ≤ z) (hcop : n.Coprime (Nat.primorialLt z)) (hlt : (n : ℝ) < z ^ (r + 1)) :
    n.primeFactorsList.length ≤ r := by
  by_contra hgt
  have hall : ∀ p ∈ n.primeFactorsList, z ≤ (p : ℝ) := fun p hp ↦
    Nat.coprime_primorialLt_iff.mp hcop p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
  have hpow1 : z ^ (r + 1) ≤ z ^ n.primeFactorsList.length := pow_le_pow_right₀ hz (by omega)
  have hpow2 := pow_le_cast_prod_of_forall_le (zero_le_one.trans hz) hall
  rw [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at hpow2
  linarith

/-- Almost-prime bound `n.primeFactorsList.length ≤ r` on `restrictedCoprimeBlock d k`. -/
theorem length_primeFactorsList_le_of_mem_restrictedCoprimeBlock {d k n r : ℕ} {z : ℝ}
    (hn : n ∈ restrictedCoprimeBlock d k) (hcop : n.Coprime (Nat.primorialLt z))
    (hz : ((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ z) :
    n.primeFactorsList.length ≤ r := by
  have hn_lt : (n : ℝ) < ((10 ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast lt_ten_pow_succ_of_mem_restrictedCoprimeBlock hn
  have h10_ge1 : (1 : ℝ) ≤ ((10 ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (k + 1) 10 (by decide)
  have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hrpow_ge1 : 1 ≤ ((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) :=
    Real.one_le_rpow h10_ge1 (by positivity)
  refine length_primeFactorsList_le_of_coprime_primorialLt
    (one_le_of_mem_restrictedCoprimeBlock hn) (hrpow_ge1.trans hz) hcop ?_
  have heq : (((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) =
      ((10 ^ (k + 1) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans h10_ge1),
      one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  linarith [pow_le_pow_left₀ (zero_le_one.trans hrpow_ge1) hz (r + 1)]

/-- `P_3` specialization for `n ∈ restrictedCoprimeBlock d k` above `(10 ^ (k + 1)) ^ (1 / 4)`. -/
theorem length_primeFactorsList_le_three_of_mem_coprimeBlock {d k n : ℕ} {z : ℝ}
    (hn : n ∈ restrictedCoprimeBlock d k) (hcop : n.Coprime (Nat.primorialLt z))
    (hz : ((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ z) :
    n.primeFactorsList.length ≤ 3 :=
  length_primeFactorsList_le_of_mem_restrictedCoprimeBlock (r := 3) hn hcop
    (by simpa [show ((3 + 1 : ℕ) : ℝ) = 4 by norm_num] using hz)

private lemma prime_of_coprime_primorialLt_of_lt {n M : ℕ} {z : ℝ} (hn2 : 2 ≤ n) (hlt : n < M)
    (hcop : n.Coprime (Nat.primorialLt z)) (hz : Real.sqrt (M : ℝ) ≤ z) : n.Prime := by
  by_contra hnp
  have hm_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hcast_lt : ((n.minFac : ℝ)) ^ 2 < (M : ℝ) := by exact_mod_cast lt_of_le_of_lt hsq hlt
  have hmin_lt : (n.minFac : ℝ) < Real.sqrt (M : ℝ) :=
    Real.sqrt_sq (Nat.cast_nonneg n.minFac) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hcast_lt
  linarith [Nat.coprime_primorialLt_iff.mp hcop n.minFac hm_pr (Nat.minFac_dvd n)]

/-- Primality of `n ∈ restrictedCoprimeBlock d k` (`2 ≤ n`) sifted up to `√(10 ^ (k + 1))`. -/
theorem prime_of_mem_restrictedCoprimeBlock_of_sqrt_le {d k n : ℕ} {z : ℝ}
    (hn : n ∈ restrictedCoprimeBlock d k) (hn2 : 2 ≤ n) (hcop : n.Coprime (Nat.primorialLt z))
    (hz : Real.sqrt ((10 ^ (k + 1) : ℕ) : ℝ) ≤ z) : n.Prime :=
  prime_of_coprime_primorialLt_of_lt hn2 (lt_ten_pow_succ_of_mem_restrictedCoprimeBlock hn) hcop hz

/-- Indicator sieve numerator `ν(q) = 1` for `q.Coprime 10` and `0` otherwise. -/
def coprimeTenSieveNu (q : ℕ) : ℝ := if q.Coprime 10 then 1 else 0

/-- Local sieve density `g(q) = 1 / q` for `q.Coprime 10` and `0` otherwise. -/
noncomputable def coprimeTenLocalDensity (q : ℕ) : ℝ := coprimeTenSieveNu q / (q : ℝ)

/-- Evaluation `coprimeTenSieveNu 1 = 1`. -/
@[scoped simp]
theorem coprimeTenSieveNu_one : coprimeTenSieveNu 1 = 1 := by simp [coprimeTenSieveNu]

/-- Local density vanishing when `¬ q.Coprime 10`. -/
@[scoped simp] theorem coprimeTenLocalDensity_of_not_coprime {q : ℕ} (hq : ¬ q.Coprime 10) :
    coprimeTenLocalDensity q = 0 := by
  rw [coprimeTenLocalDensity, coprimeTenSieveNu,
    ite_eq_right_iff.mpr fun h ↦ False.elim (hq h), zero_div]

/-- Local density formula `1 / q` when `q.Coprime 10`. -/
theorem coprimeTenLocalDensity_of_coprime {q : ℕ} (hq : q.Coprime 10) :
    coprimeTenLocalDensity q = 1 / (q : ℝ) := by
  rw [coprimeTenLocalDensity, coprimeTenSieveNu,
    ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hq)]

/-- Multiplicativity of `coprimeTenLocalDensity` on divisors of any modulus `P`. -/
theorem isMultiplicativeOnDivisors_coprimeTenLocalDensity (P : ℕ) :
    Nat.IsMultiplicativeOnDivisors P coprimeTenLocalDensity := by
  refine Nat.isMultiplicativeOnDivisors_iff.mpr
    ⟨by rw [coprimeTenLocalDensity_of_coprime (by decide), Nat.cast_one, div_one],
      fun a b _ _ _ ↦ ?_⟩
  by_cases ha : a.Coprime 10
  · by_cases hb : b.Coprime 10
    · rw [coprimeTenLocalDensity_of_coprime (Nat.Coprime.mul_left ha hb),
        coprimeTenLocalDensity_of_coprime ha, coprimeTenLocalDensity_of_coprime hb, Nat.cast_mul]
      ring
    · rw [coprimeTenLocalDensity_of_not_coprime (fun h ↦ hb (Nat.coprime_mul_iff_left.mp h).2),
        coprimeTenLocalDensity_of_not_coprime hb, mul_zero]
  · rw [coprimeTenLocalDensity_of_not_coprime (fun h ↦ ha (Nat.coprime_mul_iff_left.mp h).1),
      coprimeTenLocalDensity_of_not_coprime ha, zero_mul]

private lemma absNorm_rat_injective :
    Function.Injective
      (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
        Ideal.absNorm v.asIdeal) := fun v w hvw ↦ by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
    ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self w.asIdeal]
  exact congrArg (Ideal.span ∘ Set.singleton ∘ Nat.cast) hvw

private lemma prime_absNorm_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :
    (Ideal.absNorm v.asIdeal).Prime :=
  Rat.HeightOneSpectrum.absNorm_asIdeal v ▸ Rat.HeightOneSpectrum.prime_natGenerator v

private lemma image_primesLE_rat_eq {x : ℝ} (hx : 0 ≤ x) :
    (TauCeti.primesLE ℚ x).image (fun v ↦ Ideal.absNorm v.asIdeal) =
      (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_image, TauCeti.mem_normLE, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ ⟨⟨(prime_absNorm_rat v).one_le, Nat.le_floor hv⟩,
    prime_absNorm_rat v⟩, fun ⟨⟨_, hp_le⟩, hp⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  exact ⟨v, hv.symm ▸ (Nat.le_floor_iff hx).mp hp_le, hv⟩

private lemma primeFactors_primorialLt (z : ℝ) :
    (Nat.primorialLt z).primeFactors = Nat.primesLt z :=
  Nat.primorialLt_eq_prod_primesLt z ▸ Nat.primeFactors_prod fun _ hp ↦ (Nat.mem_primesLt.mp hp).1

private lemma one_le_prod_real {T : Finset ℕ} {f : ℕ → ℝ} (hf1 : ∀ p ∈ T, 1 ≤ f p) :
    1 ≤ ∏ p ∈ T, f p := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hf1 a (Finset.mem_cons_self a s))
      (ih fun p hp ↦ hf1 p (Finset.mem_cons_of_mem hp))

private lemma prod_le_prod_of_subset_real {S₁ S₂ : Finset ℕ} {f : ℕ → ℝ} (hsub : S₁ ⊆ S₂)
    (hf1 : ∀ p ∈ S₂, 1 ≤ f p) : ∏ p ∈ S₁, f p ≤ ∏ p ∈ S₂, f p := by
  rw [← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint]
  exact le_mul_of_one_le_left
    (Finset.prod_nonneg fun p hp ↦ zero_le_one.trans (hf1 p (hsub hp)))
    (one_le_prod_real fun p hp ↦ hf1 p (Finset.sdiff_subset hp))

private lemma prod_le_prod_real {T : Finset ℕ} {f g : ℕ → ℝ} (hf0 : ∀ p ∈ T, 0 ≤ f p)
    (hfg : ∀ p ∈ T, f p ≤ g p) : ∏ p ∈ T, f p ≤ ∏ p ∈ T, g p := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a s ha_not ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_mem : a ∈ Finset.cons a s ha_not := Finset.mem_cons_self a s
    exact mul_le_mul (hfg a ha_mem)
      (ih (fun p hp ↦ hf0 p (Finset.mem_cons_of_mem hp))
        (fun p hp ↦ hfg p (Finset.mem_cons_of_mem hp)))
      (Finset.prod_nonneg fun p hp ↦ hf0 p (Finset.mem_cons_of_mem hp))
      ((hf0 a ha_mem).trans (hfg a ha_mem))

private lemma lt_cast_of_ceil_add_one_le {x : ℝ} {k : ℕ} (hk : ⌈x⌉₊ + 1 ≤ k) : x < (k : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self ⌈x⌉₊) hk)

private lemma exists_gt_of_card_gt_add_two {S : Finset ℕ} {N : ℕ} (h : N + 2 < S.card) :
    ∃ n ∈ S, 2 ≤ n ∧ N < n := by
  have hnot_sub : ¬ S ⊆ Finset.range (N + 2) := fun hsub ↦ by
    have hle : S.card ≤ N + 2 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨n, hnS, hn_not⟩ := Finset.not_subset.mp hnot_sub
  have hn_ge : N + 2 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn_not)
  exact ⟨n, hnS, by omega, by omega⟩

private lemma exists_abs_sum_primesLE_log_div_sub_log_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 1 ≤ w →
      |(∑ p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log w| ≤ C := by
  obtain ⟨B, hB_nn, hB⟩ :=
    (TauCeti.LFunctions.isBigO_primeSummatory_log_absNorm_div_sub_log ℚ).exists_nonneg
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hB
  obtain ⟨W₀, hW₀⟩ := hB
  let W₁ : ℝ := max W₀ 1
  let M₁ : ℝ :=
    (∑ p ∈ (Finset.Icc 1 ⌊W₁⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) + Real.log W₁
  have hterm_nn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := fun p ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp)) (by positivity)
  refine ⟨max B M₁, le_max_of_le_left hB_nn, fun w hw ↦ ?_⟩
  by_cases hw_ge : W₁ ≤ w
  · have hspec := hW₀ w ((le_max_left W₀ 1).trans hw_ge)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one,
      TauCeti.primeSummatory_apply] at hspec
    rw [← image_primesLE_rat_eq (zero_le_one.trans hw),
      Finset.sum_image fun _ _ _ _ h ↦ absNorm_rat_injective h]
    exact hspec.trans (le_max_left B M₁)
  · have hw_le : w ≤ W₁ := le_of_not_ge hw_ge
    have hsub : (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊W₁⌋₊).filter Nat.Prime :=
      fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (Nat.floor_mono hw_le)⟩,
          (Finset.mem_filter.mp hp).2⟩
    have hsum_nn := Finset.sum_nonneg fun p (_ : p ∈ (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime) ↦
      hterm_nn p
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hterm_nn p
    have hlog_nn := Real.log_nonneg hw
    have hlog_le := Real.log_le_log (zero_lt_one.trans_le hw) hw_le
    refine (abs_le.mpr ?_).trans (le_max_right B M₁)
    dsimp only [M₁]
    exact ⟨by linarith, by linarith⟩

/-- Uniform Koukoulopoulos sieve density of dimension `κ = 1` for `coprimeTenSieveNu`. -/
theorem exists_isKoukoulopoulosSieveDensity_coprimeTenSieveNu :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ z : ℝ,
      Nat.IsKoukoulopoulosSieveDensity (Nat.primorialLt z) coprimeTenSieveNu 1 1 (1 / 2) C₂ := by
  obtain ⟨C, hC_nn, hC⟩ := exists_abs_sum_primesLE_log_div_sub_log_le
  refine ⟨C + 2, by linarith, fun z ↦ Nat.isKoukoulopoulosSieveDensity_iff.mpr
    ⟨zero_le_one, zero_le_one, by norm_num, by norm_num, by linarith,
      isMultiplicativeOnDivisors_coprimeTenLocalDensity (Nat.primorialLt z), ?_, ?_⟩⟩
  · intro p hp
    rw [primeFactors_primorialLt, Nat.mem_primesLt] at hp
    simp only [coprimeTenSieveNu]
    split_ifs with hcop
    · have hp_ne2 : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hcop) (by decide)
      have hp2 := hp.1.two_le
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      exact ⟨zero_le_one, le_min le_rfl (by linarith)⟩
    · exact ⟨le_rfl, le_min zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg p))⟩
  · intro w hw ⟨p₀, hp₀, hwp₀⟩
    rw [primeFactors_primorialLt] at hp₀ ⊢
    have hwz : w < z := hwp₀.trans_lt (Nat.mem_primesLt.mp hp₀).2
    have hflt_eq : (Nat.primesLt z).filter (fun p : ℕ ↦ (p : ℝ) ≤ w) =
        (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLt, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hp_pr, _⟩, hpw⟩ ↦ ⟨⟨hp_pr.one_le, Nat.le_floor hpw⟩, hp_pr⟩,
        fun ⟨⟨_, hpw⟩, hp_pr⟩ ↦ ?_⟩
      have hpw_r : (p : ℝ) ≤ w := (Nat.le_floor_iff (zero_le_one.trans hw)).mp hpw
      exact ⟨⟨hp_pr, hpw_r.trans_lt hwz⟩, hpw_r⟩
    rw [hflt_eq, one_mul]
    let S := (Finset.Icc 1 ⌊w⌋₊).filter Nat.Prime
    have hdiff_eq : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ S, coprimeTenSieveNu p * Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ S.filter (fun p : ℕ ↦ ¬ p.Coprime 10), Real.log (p : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_sub_distrib,
        Finset.sum_filter (p := fun p : ℕ ↦ ¬ p.Coprime 10)
          (f := fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hc : p.Coprime 10
      · rw [coprimeTenSieveNu, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hc),
          ite_eq_right_iff.mpr fun hnc ↦ False.elim (hnc hc), one_mul, sub_self]
      · rw [coprimeTenSieveNu, ite_eq_right_iff.mpr fun h ↦ False.elim (hc h),
          ite_eq_left_iff.mpr fun hnn ↦ False.elim (hnn hc), zero_mul, zero_div, sub_zero]
    have hbad_sub : S.filter (fun p : ℕ ↦ ¬ p.Coprime 10) ⊆ ({2, 5} : Finset ℕ) := fun p hp ↦ by
      obtain ⟨hpS, hncop⟩ := Finset.mem_filter.mp hp
      have hp_pr : p.Prime := (Finset.mem_filter.mp hpS).2
      have hdvd10 : p ∣ 10 := not_not.mp (hp_pr.coprime_iff_not_dvd.not.mp hncop)
      have hmem10 : p ∈ (10 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd10, by decide⟩
      rw [show (10 : ℕ).divisors = {1, 2, 5, 10} by decide] at hmem10
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem10 ⊢
      rcases hmem10 with rfl | rfl | rfl | rfl
      · exact False.elim (Nat.not_prime_one hp_pr)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim ((by decide : ¬ Nat.Prime 10) hp_pr)
    have hbad_nn : 0 ≤ ∑ p ∈ S.filter (fun p : ℕ ↦ ¬ p.Coprime 10), Real.log (p : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun p hp ↦ div_nonneg
        (Real.log_nonneg
          (Nat.one_le_cast.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
        (by positivity)
    have hbad_le2 :
        ∑ p ∈ S.filter (fun p : ℕ ↦ ¬ p.Coprime 10), Real.log (p : ℝ) / (p : ℝ) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun p _ _ ↦ ?_).trans ?_
      · rcases Nat.eq_zero_or_pos p with rfl | hp_pos
        · simp
        · exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hp_pos)) (by positivity)
      · rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 5)]
        have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have hlog5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
        linarith
    have hbase := abs_le.mp (hC w hw)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform one-sided sieve dimension `(1, K)` for `coprimeTenLocalDensity` across all `z`. -/
theorem exists_isOneSidedSieveDimension_coprimeTenLocalDensity :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : ℝ,
      Nat.IsOneSidedSieveDimension (Nat.primorialLt z) coprimeTenLocalDensity 1 K := by
  obtain ⟨C₂, hC₂_nn, hkouk⟩ := exists_isKoukoulopoulosSieveDensity_coprimeTenSieveNu
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.exp (1 + 2 * C₂ / Real.log 2 + 1 ^ 2 / (1 / 2)),
    Real.one_le_exp (by positivity), fun z ↦ ?_⟩
  have h := Nat.isOneSidedSieveDimension_of_isKoukoulopoulosSieveDensity (hkouk z)
  rw [max_self] at h
  exact h

/-- Uniform Mertens lower bound `c₀ / log z` for the `coprimeTenLocalDensity` Euler product. -/
theorem exists_eulerProd_coprimeTenLocalDensity_ge_div_log :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z : ℝ, 2 ≤ z →
      c₀ / Real.log z ≤
        ∏ p ∈ (Nat.primorialLt z).primeFactors, (1 - coprimeTenLocalDensity p) := by
  have htend := TauCeti.LFunctions.tendsto_prod_one_sub_inv_absNorm_div_log ℚ
  let γc : ℝ := Real.exp Real.eulerMascheroniConstant * NumberField.dedekindZeta_residue ℚ
  have hγc_pos : 0 < γc := mul_pos (Real.exp_pos _) (NumberField.dedekindZeta_residue_pos ℚ)
  have hev := (tendsto_order.mp htend).2 2 one_lt_two
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Z₀, hZ₀⟩ := hev
  let Z₁ : ℝ := max Z₀ 2
  let P₁ : ℝ := ∏ p ∈ Nat.primesLt Z₁, (1 - (p : ℝ)⁻¹)⁻¹
  have hfac_ge1 : ∀ p : ℕ, p.Prime → 1 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    exact (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))).mpr
      (sub_le_self 1 (by positivity))
  have hP₁_pos : 0 < P₁ :=
    Finset.prod_pos fun p hp ↦ zero_lt_one.trans_le (hfac_ge1 p (Nat.mem_primesLt.mp hp).1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M : ℝ := max (2 * γc) (P₁ / Real.log 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨1 / M, one_div_pos.mpr hM_pos, fun z hz ↦ ?_⟩
  have hlogz_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le one_lt_two hz)
  have hprod_inv_le : ∏ p ∈ Nat.primesLt z, (1 - (p : ℝ)⁻¹)⁻¹ ≤ M * Real.log z := by
    by_cases hz_ge : Z₁ ≤ z
    · have hspec := hZ₀ z ((le_max_left Z₀ 2).trans hz_ge)
      have hfinprod :
          (∏ᶠ 𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
            if (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ z then (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ)⁻¹)⁻¹
            else 1) =
          ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [finprod_eq_prod_of_mulSupport_subset (s := TauCeti.primesLE ℚ z)]
        · rw [← image_primesLE_rat_eq (by linarith),
            Finset.prod_image fun _ _ _ _ h ↦ absNorm_rat_injective h]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvz : (Ideal.absNorm v.asIdeal : ℝ) ≤ z :=
            (TauCeti.mem_normLE
              (fun w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) ↦
                Ideal.absNorm w.asIdeal)).mp hv
          rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hvz)]
        · intro v hv
          rw [Finset.mem_coe, TauCeti.mem_normLE]
          by_contra hvz
          exact hv (ite_eq_right_iff.mpr fun h ↦ False.elim (hvz h))
      rw [hfinprod, div_lt_iff₀ (mul_pos hγc_pos hlogz_pos)] at hspec
      have hsub_lt : Nat.primesLt z ⊆ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.mem_primesLt.mp hp).1.one_le,
          Nat.le_floor (Nat.mem_primesLt.mp hp).2.le⟩, (Nat.mem_primesLt.mp hp).1⟩
      have hle_fl := prod_le_prod_of_subset_real hsub_lt fun p hp ↦
        hfac_ge1 p (Finset.mem_filter.mp hp).2
      have hmul_le : 2 * (γc * Real.log z) ≤ M * Real.log z :=
        mul_assoc 2 γc (Real.log z) ▸ mul_le_mul_of_nonneg_right (le_max_left _ _) hlogz_pos.le
      exact (hle_fl.trans hspec.le).trans hmul_le
    · have hz_le : z ≤ Z₁ := le_of_not_ge hz_ge
      have hsub_Z : Nat.primesLt z ⊆ Nat.primesLt Z₁ := fun p hp ↦
        Nat.mem_primesLt.mpr ⟨(Nat.mem_primesLt.mp hp).1, (Nat.mem_primesLt.mp hp).2.trans_le hz_le⟩
      have hle_P₁ := prod_le_prod_of_subset_real hsub_Z fun p hp ↦
        hfac_ge1 p (Nat.mem_primesLt.mp hp).1
      calc
        ∏ p ∈ Nat.primesLt z, (1 - (p : ℝ)⁻¹)⁻¹ ≤ (P₁ / Real.log 2) * Real.log 2 := by
          rw [div_mul_cancel₀ P₁ hlog2_pos.ne']
          exact hle_P₁
        _ ≤ (P₁ / Real.log 2) * Real.log z :=
          mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hz)
            (div_nonneg hP₁_pos.le hlog2_pos.le)
        _ ≤ M * Real.log z := mul_le_mul_of_nonneg_right (le_max_right _ _) hlogz_pos.le
  rw [primeFactors_primorialLt]
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLt z, (1 - (p : ℝ)⁻¹) := Finset.prod_pos fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLt.mp hp).1.two_le
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hinv_le : (1 / M) / Real.log z ≤ ∏ p ∈ Nat.primesLt z, (1 - (p : ℝ)⁻¹) := by
    rw [div_div, one_div_le (mul_pos hM_pos hlogz_pos) hprod_pos, one_div,
      ← Finset.prod_inv_distrib]
    exact hprod_inv_le
  refine hinv_le.trans (prod_le_prod_real (fun p hp ↦ ?_) (fun p _ ↦ ?_))
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLt.mp hp).1.two_le
    exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))).le
  · by_cases hc : p.Coprime 10
    · rw [coprimeTenLocalDensity_of_coprime hc, one_div]
    · rw [coprimeTenLocalDensity_of_not_coprime hc, sub_zero]
      exact sub_le_self 1 (inv_nonneg.mpr (Nat.cast_nonneg p))

/-- Type I coprime progression equidistribution for `restrictedCoreFinset` up to `(10 ^ k) ^ θ`. -/
def HasCoprimeCoreEquidistribution (d : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10),
      ∑ r ∈ coprimeUnitsDigits d,
        |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤
      C * (9 : ℝ) ^ k / ((k : ℝ) ^ 2)

/-- Constructor for `HasCoprimeCoreEquidistribution` from `O(9 ^ k / k ^ 3)` saving. -/
theorem hasCoprimeCoreEquidistribution_of_cube_saving {d : ℕ} {θ C : ℝ} (hC : 0 < C) {k₀ : ℕ}
    (hbound : ∀ k : ℕ, k₀ ≤ k → ∀ a : ℕ → ℕ,
      ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10),
        |(((restrictedCoreFinset d k).filter (fun m ↦ m % q = a q % q)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤
        C * (9 : ℝ) ^ k / ((k : ℝ) ^ 3)) :
    HasCoprimeCoreEquidistribution d θ := by
  refine ⟨4 * C, by positivity, max k₀ 1, fun k hk ↦ ?_⟩
  let Qset := (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10)
  rw [Finset.sum_comm]
  have hper_r : ∀ r ∈ coprimeUnitsDigits d,
      ∑ q ∈ Qset,
        |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤
        C * (9 : ℝ) ^ k / ((k : ℝ) ^ 3) := fun r _ ↦ by
    have hex : ∀ q : ℕ, ∃ b : ℕ,
        1 ≤ q → q.Coprime 10 → b < q ∧ ∀ m : ℕ, (10 * m + r) % q = 0 ↔ m % q = b := fun q ↦ by
      by_cases hq : 1 ≤ q ∧ q.Coprime 10
      · obtain ⟨b, hbq, hiff⟩ := exists_mod_iff_of_coprime_ten hq.1 hq.2 r
        exact ⟨b, fun _ _ ↦ ⟨hbq, hiff⟩⟩
      · exact ⟨0, fun h1 hc ↦ False.elim (hq ⟨h1, hc⟩)⟩
    choose a ha using hex
    refine (le_of_eq (Finset.sum_congr rfl fun q hq ↦ ?_)).trans
      (hbound k ((le_max_left k₀ 1).trans hk) a)
    obtain ⟨hqI, hq_cop⟩ := Finset.mem_filter.mp hq
    obtain ⟨hbq, hiff⟩ := ha q (Finset.mem_Icc.mp hqI).1 hq_cop
    rw [show (restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0) =
        (restrictedCoreFinset d k).filter (fun m ↦ m % q = a q % q) by
      ext m
      simp only [Finset.mem_filter, Nat.mod_eq_of_lt hbq]
      exact and_congr_right fun _ ↦ hiff m]
  have hsum_le : ∑ r ∈ coprimeUnitsDigits d,
      ∑ q ∈ Qset,
        |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤
      4 * (C * (9 : ℝ) ^ k / ((k : ℝ) ^ 3)) := by
    refine (Finset.sum_le_sum hper_r).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : ((coprimeUnitsDigits d).card : ℝ) ≤ 4 := by
      exact_mod_cast card_coprimeUnitsDigits_le_four d
    have hnn : 0 ≤ C * (9 : ℝ) ^ k / ((k : ℝ) ^ 3) := by positivity
    nlinarith
  refine hsum_le.trans ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_max_right k₀ 1).trans hk
  rw [show 4 * (C * (9 : ℝ) ^ k / ((k : ℝ) ^ 3)) = (4 * C * (9 : ℝ) ^ k) / ((k : ℝ) ^ 3) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (by nlinarith : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3) (by positivity)

/-- Constructor for `HasCoprimeCoreEquidistribution` from `O(9 ^ k * exp(-c * √k))` saving. -/
theorem hasCoprimeCoreEquidistribution_of_exp_sqrt {d : ℕ} {θ C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    {k₀ : ℕ} (hbound : ∀ k : ℕ, k₀ ≤ k → ∀ a : ℕ → ℕ,
      ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10),
        |(((restrictedCoreFinset d k).filter (fun m ↦ m % q = a q % q)).card : ℝ) -
          ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| ≤
        C * (9 : ℝ) ^ k * Real.exp (-c * Real.sqrt (k : ℝ))) :
    HasCoprimeCoreEquidistribution d θ := by
  refine hasCoprimeCoreEquidistribution_of_cube_saving (C := C * (720 / c ^ 6)) (by positivity)
    (k₀ := max k₀ 1) fun k hk a ↦ (hbound k ((le_max_left k₀ 1).trans hk) a).trans ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    zero_lt_one.trans_le (by exact_mod_cast (le_max_right k₀ 1).trans hk)
  let y : ℝ := c * Real.sqrt (k : ℝ)
  have hy_nn : 0 ≤ y := by positivity
  have hy6_eq : y ^ 6 = c ^ 6 * (k : ℝ) ^ 3 := by
    dsimp only [y]
    rw [mul_pow, show (Real.sqrt (k : ℝ)) ^ 6 = ((Real.sqrt (k : ℝ)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt hk_pos.le]
  have hexp_ge : c ^ 6 * (k : ℝ) ^ 3 / 720 ≤ Real.exp y := by
    rw [← hy6_eq]
    have hterm := Finset.single_le_sum (f := fun i : ℕ ↦ y ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 6 < 7))
    rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]] at hterm
    exact hterm.trans (Real.sum_le_exp_of_nonneg hy_nn 7)
  have hexp_neg_le : Real.exp (-y) ≤ (720 / c ^ 6) / ((k : ℝ) ^ 3) := by
    rw [Real.exp_neg, show (720 / c ^ 6) / ((k : ℝ) ^ 3) = (c ^ 6 * (k : ℝ) ^ 3 / 720)⁻¹ by
      field_simp [hc.ne', hk_pos.ne']]
    exact inv_anti₀ (by positivity) hexp_ge
  have hy_neg : -c * Real.sqrt (k : ℝ) = -y := by
    dsimp only [y]
    ring
  rw [hy_neg]
  exact (mul_le_mul_of_nonneg_left hexp_neg_le (by positivity)).trans_eq (by ring)

/-- Unconditional producer for `HasCoprimeCoreEquidistribution` at `10 ≤ d` and `θ ≤ 0`. -/
theorem hasCoprimeCoreEquidistribution_of_ten_le {d : ℕ} (hd : 10 ≤ d) {θ : ℝ}
    (hθ : θ ≤ 0) : HasCoprimeCoreEquidistribution d θ := by
  refine hasCoprimeCoreEquidistribution_of_cube_saving (C := 1) zero_lt_one (k₀ := 1) fun k _ a ↦ ?_
  have hd0 : d ≠ 0 := by omega
  have hcore_eq : restrictedCoreFinset d k = Finset.range (10 ^ k) := by
    simp only [restrictedCoreFinset, hd0, ↓reduceIte, Finset.filter_eq_self]
    exact fun m _ ↦ Nat.omitsDigit_of_base_le (by decide) hd m
  have h10_ge1 : (1 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 10 (by decide)
  have hfl_le1 : ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊ ≤ 1 :=
    (Nat.floor_mono (Real.rpow_le_one_of_one_le_of_nonpos h10_ge1 hθ)).trans (by norm_num)
  have hsub : (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10) ⊆ {1} :=
    fun q hq ↦ Finset.mem_singleton.mpr (by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      omega)
  have hsum_zero : ∑ q ∈ (Finset.Icc 1 ⌊((10 ^ k : ℕ) : ℝ) ^ θ⌋₊).filter (Nat.Coprime · 10),
      |(((restrictedCoreFinset d k).filter (fun m ↦ m % q = a q % q)).card : ℝ) -
        ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
    rw [Finset.sum_singleton, hcore_eq]
    simp [Nat.mod_one]
  rw [hsum_zero]
  positivity

private lemma sq_le_nine_pow {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) ^ 2 ≤ (9 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hstep : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

/-- Infinitely many `r`-almost-primes omitting `d` from unbounded sifted counts. -/
theorem infinite_almostPrimes_omitsDigit_of_siftedCount_unbounded {d r : ℕ}
    (hunb : ∀ B : ℕ, ∃ k : ℕ, ∃ z : ℝ,
      ((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ z ∧
        B < (restrictedCoprimeBlock d k).siftedCount z) :
    {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r ∧ d ∉ Nat.digits 10 n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨k, z, hz, hcard⟩ := hunb (N + 2)
  rw [Finset.siftedCount_eq_card_filter_coprime] at hcard
  obtain ⟨n, hnS, hn2, hnN⟩ := exists_gt_of_card_gt_add_two hcard
  obtain ⟨hn_block, hn_cop⟩ := Finset.mem_filter.mp hnS
  exact ⟨n, ⟨hn2, length_primeFactorsList_le_of_mem_restrictedCoprimeBlock hn_block hn_cop hz,
    notMem_digits_of_mem_restrictedCoprimeBlock hn_block⟩, hnN⟩

/-- `P_3` specialization at sifting exponent `2502 / 10000 > 1 / 4`. -/
theorem infinite_threeAlmostPrimes_omitsDigit_of_siftedCount {d : ℕ}
    (hunb : ∀ B : ℕ, ∃ k : ℕ,
      B < (restrictedCoprimeBlock d k).siftedCount
        (((10 ^ (k + 1) : ℕ) : ℝ) ^ (2502 / 10000 : ℝ))) :
    {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ 3 ∧ d ∉ Nat.digits 10 n}.Infinite :=
  infinite_almostPrimes_omitsDigit_of_siftedCount_unbounded fun B ↦ by
    obtain ⟨k, hk⟩ := hunb B
    have h10_ge1 : (1 : ℝ) ≤ ((10 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow (k + 1) 10 (by decide)
    exact ⟨k, _, Real.rpow_le_rpow_of_exponent_le h10_ge1 (by norm_num), hk⟩

/-- Explicit `(K, θ)`-quantitative beta-sieve almost-prime theorem for digits `d < 10`. -/
theorem infinite_almostPrimes_omitsDigit_of_sieveDimension {d r : ℕ} (hd : d < 10) {θ K : ℝ}
    (hθ : 0 < θ) (hK : 1 ≤ K)
    (hdim : ∀ z : ℝ, Nat.IsOneSidedSieveDimension (Nat.primorialLt z) coprimeTenLocalDensity 1 K)
    (hr : (10 + 10 * Real.log K) / θ < ((r + 1 : ℕ) : ℝ))
    (heq : HasCoprimeCoreEquidistribution d θ) :
    {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r ∧ d ∉ Nat.digits 10 n}.Infinite := by
  obtain ⟨c₀, hc₀_pos, heuler⟩ := exists_eulerProd_coprimeTenLocalDensity_ge_div_log
  obtain ⟨C, hC_pos, k₀, hcore⟩ := heq
  let s : ℝ := 10 + 10 * Real.log K
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have hs_ge10 : 9 * (1 : ℝ) + 1 ≤ s := by
    dsimp only [s]
    linarith
  have hs_pos : 0 < s := by linarith
  have hexp_half : 1 / 2 ≤ 1 - Real.exp (9 * (1 : ℝ) - s) * K ^ 10 := by
    have hsub : 9 * (1 : ℝ) - s = -1 - 10 * Real.log K := by
      dsimp only [s]
      ring
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hzero_exp : -(10 * Real.log K) + Real.log K * (10 : ℕ) = 0 := by
      push_cast
      ring
    have hrew : Real.exp (9 * (1 : ℝ) - s) * K ^ 10 = Real.exp (-1) := by
      rw [hsub, sub_eq_add_neg, Real.exp_add, mul_assoc, ← Real.rpow_natCast K 10,
        Real.rpow_def_of_pos hK_pos, ← Real.exp_add, hzero_exp, Real.exp_zero, mul_one]
    rw [hrew, Real.exp_neg]
    have hinv_le : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  let α : ℝ := θ / s
  have hα_pos : 0 < α := _root_.div_pos hθ hs_pos
  have hr_mul : 1 < ((r + 1 : ℕ) : ℝ) * α := by
    have h1 : s < ((r + 1 : ℕ) : ℝ) * θ := (div_lt_iff₀ hθ).mp hr
    dsimp only [α]
    rw [mul_div_assoc']
    exact (lt_div_iff₀ hs_pos).mpr (by linarith)
  refine infinite_almostPrimes_omitsDigit_of_siftedCount_unbounded fun B ↦ ?_
  let c_main : ℝ := 3 * c₀ / (2 * α * Real.log 10)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hc_main_pos : 0 < c_main := by positivity
  let k_z : ℕ := ⌈1 / α⌉₊ + 1
  let k_r : ℕ := ⌈1 / (((r + 1 : ℕ) : ℝ) * α - 1)⌉₊ + 1
  let k_err : ℕ := ⌈8 * C / c_main⌉₊ + 1
  let k_B : ℕ := ⌈2 * ((B + 1 : ℕ) : ℝ) / c_main⌉₊ + 1
  let k : ℕ := max (max (max k₀ 1) (max k_z k_r)) (max k_err k_B)
  have hk_ge_k0 : k₀ ≤ k := ((le_max_left k₀ 1).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hk1 : 1 ≤ k := ((le_max_right k₀ 1).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hk_ge_kz : k_z ≤ k :=
    ((le_max_left k_z k_r).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk_ge_kr : k_r ≤ k :=
    ((le_max_right k_z k_r).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hk_ge_kerr : k_err ≤ k := (le_max_left k_err k_B).trans (le_max_right _ _)
  have hk_ge_kB : k_B ≤ k := (le_max_right k_err k_B).trans (le_max_right _ _)
  let z : ℝ := ((10 ^ k : ℕ) : ℝ) ^ α
  let D : ℝ := ((10 ^ k : ℕ) : ℝ) ^ θ
  have h10k_pos : (0 : ℝ) < ((10 ^ k : ℕ) : ℝ) := by positivity
  have hD_eq : z ^ s = D := by
    dsimp only [z, D, α]
    rw [← Real.rpow_mul h10k_pos.le, div_mul_cancel₀ θ hs_pos.ne']
  have hz_ge2 : 2 ≤ z := by
    have hαk_ge1 : 1 ≤ α * (k : ℝ) := by
      linarith [(div_lt_iff₀ hα_pos).mp (lt_cast_of_ceil_add_one_le hk_ge_kz)]
    have h10_le : (10 : ℝ) ≤ z := by
      dsimp only [z]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 10 k,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      conv_lhs => rw [← Real.rpow_one 10]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hz_rpow : ((10 ^ (k + 1) : ℕ) : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)) ≤ z := by
    dsimp only [z]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_natCast 10 (k + 1), ← Real.rpow_natCast 10 k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    rw [mul_one_div, div_le_iff₀ hr1_pos, Nat.cast_add, Nat.cast_one]
    have hdiff_pos : 0 < ((r + 1 : ℕ) : ℝ) * α - 1 := sub_pos.mpr hr_mul
    nlinarith [(div_lt_iff₀ hdiff_pos).mp (lt_cast_of_ceil_add_one_le hk_ge_kr)]
  refine ⟨k, z, hz_rpow, ?_⟩
  let N := 10 ^ (k + 1)
  let M_blk := restrictedCoprimeBlock d k
  let a : ℕ → ℝ := (M_blk : Set ℕ).indicator 1
  have hM_sub : M_blk ⊆ Finset.Icc 1 N := fun n hn ↦
    Finset.mem_Icc.mpr ⟨one_le_of_mem_restrictedCoprimeBlock hn,
      (lt_ten_pow_succ_of_mem_restrictedCoprimeBlock hn).le⟩
  have hsift_eq : (Finset.Icc 1 N).siftedSum a (Nat.gcd · (Nat.primorialLt z)) =
      (M_blk.siftedCount z : ℝ) := by
    rw [Finset.siftedCount_eq_card_filter_coprime, Finset.siftedSum_def,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_subset hM_sub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [show a n = 1 from Set.indicator_of_mem (Finset.mem_coe.mpr hn) 1]
      simp [Nat.Coprime]
    · intro n _ hn_not
      rw [show a n = 0 from Set.indicator_of_notMem (Finset.mem_coe.not.mpr hn_not) 1]
      simp
  have hmult_eq : ∀ q : ℕ, (∑ n ∈ Finset.Icc 1 N with q ∣ n, a n) =
      ((M_blk.filter (q ∣ ·)).card : ℝ) := fun q ↦ by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_subset hM_sub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [show a n = 1 from Set.indicator_of_mem (Finset.mem_coe.mpr hn) 1]
      simp
    · intro n _ hn_not
      rw [show a n = 0 from Set.indicator_of_notMem (Finset.mem_coe.not.mpr hn_not) 1]
      simp
  have hpz : ∀ p ∈ (Nat.primorialLt z).primeFactors, (p : ℝ) < z := fun p hp ↦
    (Nat.mem_primesLt.mp (primeFactors_primorialLt z ▸ hp)).2
  have hbeta := Finset.betaSieve_lower_le_siftedSum_Icc (Nat.squarefree_primorialLt z)
    (a := a) (g := coprimeTenLocalDensity) (N := N)
    (fun n _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n)
    (X := (M_blk.card : ℝ)) (Nat.cast_nonneg _) (hdim z) hz_ge2 hpz hs_ge10 hD_eq
  rw [hsift_eq] at hbeta
  have hrem_bound : ∑ q ∈ (Nat.primorialLt z).divisors.filter (fun q : ℕ ↦ (q : ℝ) ≤ D),
      |(∑ n ∈ Finset.Icc 1 N with q ∣ n, a n) - coprimeTenLocalDensity q * (M_blk.card : ℝ)| ≤
      4 * (C * (9 : ℝ) ^ k / ((k : ℝ) ^ 2)) := by
    simp_rw [hmult_eq]
    let Qdiv := (Nat.primorialLt z).divisors.filter (fun q : ℕ ↦ (q : ℝ) ≤ D)
    let Qcop := Qdiv.filter (Nat.Coprime · 10)
    have hdrop_ncop : ∑ q ∈ Qdiv,
        |((M_blk.filter (q ∣ ·)).card : ℝ) - coprimeTenLocalDensity q * (M_blk.card : ℝ)| =
        ∑ q ∈ Qcop,
          |((M_blk.filter (q ∣ ·)).card : ℝ) - coprimeTenLocalDensity q * (M_blk.card : ℝ)| := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hq_not ↦ ?_).symm
      have hncop : ¬ q.Coprime 10 := fun hc ↦ hq_not (Finset.mem_filter.mpr ⟨hq, hc⟩)
      rw [filter_dvd_restrictedCoprimeBlock_eq_empty hncop, Finset.card_empty, Nat.cast_zero,
        coprimeTenLocalDensity_of_not_coprime hncop, zero_mul, sub_self, abs_zero]
    rw [hdrop_ncop]
    have hQcop_sub : Qcop ⊆ (Finset.Icc 1 ⌊D⌋₊).filter (Nat.Coprime · 10) := fun q hq ↦ by
      obtain ⟨hqD, hq_cop⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_div, hq_le⟩ := Finset.mem_filter.mp hqD
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq_div,
        Nat.le_floor hq_le⟩, hq_cop⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hQcop_sub fun _ _ _ ↦ abs_nonneg _).trans ?_
    have hstep2 : ∑ q ∈ (Finset.Icc 1 ⌊D⌋₊).filter (Nat.Coprime · 10),
        |((M_blk.filter (q ∣ ·)).card : ℝ) - coprimeTenLocalDensity q * (M_blk.card : ℝ)| ≤
        ∑ q ∈ (Finset.Icc 1 ⌊D⌋₊).filter (Nat.Coprime · 10),
          4 * ∑ r ∈ coprimeUnitsDigits d,
            |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
              ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)| :=
      Finset.sum_le_sum fun q hq ↦ by
        rw [coprimeTenLocalDensity_of_coprime (Finset.mem_filter.mp hq).2, one_div_mul_eq_div]
        exact abs_card_filter_dvd_restrictedCoprimeBlock_sub_le fun r hr ↦
          Finset.single_le_sum (f := fun r ↦
            |(((restrictedCoreFinset d k).filter (fun m ↦ (10 * m + r) % q = 0)).card : ℝ) -
              ((restrictedCoreFinset d k).card : ℝ) / (q : ℝ)|)
            (fun _ _ ↦ abs_nonneg _) hr
    rw [← Finset.mul_sum] at hstep2
    exact hstep2.trans (mul_le_mul_of_nonneg_left (hcore k hk_ge_k0) (by norm_num))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h1sub_nn : 0 ≤ 1 - Real.exp (9 * (1 : ℝ) - s) * K ^ 10 :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hexp_half
  have hmain_ge : c_main * ((9 : ℝ) ^ k / (k : ℝ)) ≤
      (M_blk.card : ℝ) * (1 - Real.exp (9 * (1 : ℝ) - s) * K ^ 10) *
        (∏ p ∈ (Nat.primorialLt z).primeFactors, (1 - coprimeTenLocalDensity p)) := by
    have hcard_ge : 3 * (9 : ℝ) ^ k ≤ (M_blk.card : ℝ) := by
      exact_mod_cast three_mul_nine_pow_le_card_restrictedCoprimeBlock hd hk1
    have hlogz_eq : Real.log z = α * (k : ℝ) * Real.log 10 := by
      dsimp only [z]
      rw [Real.log_rpow h10k_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      ring
    have heul_z := hlogz_eq ▸ heuler z hz_ge2
    calc
      c_main * ((9 : ℝ) ^ k / (k : ℝ)) =
          (3 * (9 : ℝ) ^ k) * (1 / 2) * (c₀ / (α * (k : ℝ) * Real.log 10)) := by
        dsimp only [c_main]
        field_simp [hα_pos.ne', hk_pos.ne', hlog10_pos.ne']
      _ ≤ (M_blk.card : ℝ) * (1 - Real.exp (9 * (1 : ℝ) - s) * K ^ 10) *
          (∏ p ∈ (Nat.primorialLt z).primeFactors, (1 - coprimeTenLocalDensity p)) :=
        mul_le_mul (mul_le_mul hcard_ge hexp_half (by norm_num) (Nat.cast_nonneg _)) heul_z
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) h1sub_nn)
  have herr_half : 4 * (C * (9 : ℝ) ^ k / ((k : ℝ) ^ 2)) ≤
      (c_main / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by
    have h8C : 8 * C ≤ c_main * (k : ℝ) := by
      linarith [(div_lt_iff₀ hc_main_pos).mp (lt_cast_of_ceil_add_one_le hk_ge_kerr)]
    rw [show 4 * (C * (9 : ℝ) ^ k / ((k : ℝ) ^ 2)) =
        (4 * C) * (9 : ℝ) ^ k / ((k : ℝ) ^ 2) by ring,
      show (c_main / 2) * ((9 : ℝ) ^ k / (k : ℝ)) =
        (c_main * (k : ℝ) / 2) * (9 : ℝ) ^ k / ((k : ℝ) ^ 2) by field_simp [hk_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h9_nn : (0 : ℝ) ≤ (9 : ℝ) ^ k := by positivity
    nlinarith
  have h9k_ge_k : (k : ℝ) ≤ (9 : ℝ) ^ k / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by simpa [sq] using sq_le_nine_pow hk1)
  have hB1_lt : ((B + 1 : ℕ) : ℝ) < (c_main / 2) * (k : ℝ) := by
    linarith [(div_lt_iff₀ hc_main_pos).mp (lt_cast_of_ceil_add_one_le hk_ge_kB)]
  have hm_grow : (c_main / 2) * (k : ℝ) ≤ (c_main / 2) * ((9 : ℝ) ^ k / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left h9k_ge_k (by positivity)
  have hhalf_sub : c_main * ((9 : ℝ) ^ k / (k : ℝ)) - (c_main / 2) * ((9 : ℝ) ^ k / (k : ℝ)) =
      (c_main / 2) * ((9 : ℝ) ^ k / (k : ℝ)) := by ring
  have hB_lt_sift : ((B + 1 : ℕ) : ℝ) ≤ (M_blk.siftedCount z : ℝ) :=
    (hB1_lt.le.trans hm_grow).trans
      ((hhalf_sub.symm.trans_le (sub_le_sub hmain_ge (hrem_bound.trans herr_half))).trans hbeta)
  have hnat_le : B + 1 ≤ M_blk.siftedCount z := by exact_mod_cast hB_lt_sift
  exact lt_of_lt_of_le (Nat.lt_succ_self B) hnat_le

/-- Infinitely many bounded-factor almost-primes omitting `d < 10` under Type I bounds. -/
theorem infinite_almostPrimes_omitsDigit_of_coreEquidistribution {d : ℕ} (hd : d < 10)
    {θ : ℝ} (hθ : 0 < θ) (heq : HasCoprimeCoreEquidistribution d θ) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r₀ ∧ d ∉ Nat.digits 10 n}.Infinite := by
  obtain ⟨K, hK, hdim⟩ := exists_isOneSidedSieveDimension_coprimeTenLocalDensity
  let r₀ : ℕ := ⌊(10 + 10 * Real.log K) / θ⌋₊ + 1
  refine ⟨r₀, Nat.le_add_left 1 _,
    infinite_almostPrimes_omitsDigit_of_sieveDimension hd hθ hK hdim ?_ heq⟩
  dsimp only [r₀]
  have hlt := Nat.lt_floor_add_one ((10 + 10 * Real.log K) / θ)
  push_cast
  linarith

/-- Specialization at Type I level exponent `θ = 502 / 1000 > 1 / 2`. -/
theorem infinite_almostPrimes_omitsDigit_of_maynardTypeI {d : ℕ} (hd : d < 10)
    (heq : HasCoprimeCoreEquidistribution d (502 / 1000)) :
    ∃ r₀ : ℕ, 1 ≤ r₀ ∧
      {n : ℕ | 2 ≤ n ∧ n.primeFactorsList.length ≤ r₀ ∧ d ∉ Nat.digits 10 n}.Infinite :=
  infinite_almostPrimes_omitsDigit_of_coreEquidistribution hd (by norm_num) heq

/-! ### 3. Reference Coprime Block, Unconditional Prime Growth, and Harman Reduction -/

/-- Full coprime decimal reference block `{10 * m + r : m ∈ [10 ^ (k - 1), 10 ^ k)}`. -/
def referenceCoprimeBlock (d k : ℕ) : Finset ℕ :=
  (Finset.Ico (10 ^ (k - 1)) (10 ^ k) ×ˢ coprimeUnitsDigits d).image (fun p ↦ 10 * p.1 + p.2)

/-- Exact cardinality formula for `referenceCoprimeBlock d k` (`1 ≤ k`). -/
theorem card_referenceCoprimeBlock {d k : ℕ} (hk : 1 ≤ k) :
    (referenceCoprimeBlock d k).card = (coprimeUnitsDigits d).card * (9 * 10 ^ (k - 1)) := by
  rw [referenceCoprimeBlock,
    Finset.card_image_of_injOn (injOn_decimalAppend d (Finset.Ico (10 ^ (k - 1)) (10 ^ k))),
    Finset.card_product, Nat.card_Ico, mul_comm]
  have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [hpow]
  congr 1
  omega

/-- Membership characterization for `referenceCoprimeBlock d k` when `1 ≤ k`. -/
theorem mem_referenceCoprimeBlock_iff {d k n : ℕ} (hk : 1 ≤ k) :
    n ∈ referenceCoprimeBlock d k ↔
      10 ^ k ≤ n ∧ n < 10 ^ (k + 1) ∧ n % 10 ∈ coprimeUnitsDigits d := by
  have hpow : 10 * 10 ^ (k - 1) = 10 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [referenceCoprimeBlock, Finset.mem_image]
  refine ⟨?_, fun ⟨hn_ge, hn_lt, hn_mod⟩ ↦ ?_⟩
  · rintro ⟨⟨m, r⟩, hmr, rfl⟩
    obtain ⟨hmI, hr_u⟩ := Finset.mem_product.mp hmr
    obtain ⟨hm_ge, hm_lt⟩ := Finset.mem_Ico.mp hmI
    have hr1 : 1 ≤ r := one_le_of_mem_coprimeUnitsDigits hr_u
    have hr10 : r < 10 := lt_ten_of_mem_coprimeUnitsDigits hr_u
    have hge_mul : 10 ^ k ≤ 10 * m := hpow.symm ▸ Nat.mul_le_mul_left 10 hm_ge
    have hlt_mul : 10 * (m + 1) ≤ 10 ^ (k + 1) := Nat.pow_succ' ▸ Nat.mul_le_mul_left 10 hm_lt
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr10]
    exact ⟨by omega, by omega, hr_u⟩
  · refine ⟨(n / 10, n % 10), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hn_mod⟩,
      Nat.div_add_mod n 10⟩
    · exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by linarith [hpow.symm ▸ hn_ge])
    · exact Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ'] using hn_lt)

/-- Every `n ∈ referenceCoprimeBlock d k` is positive (`1 ≤ n`). -/
theorem one_le_of_mem_referenceCoprimeBlock {d k n : ℕ} (hn : n ∈ referenceCoprimeBlock d k) :
    1 ≤ n := by
  rcases Finset.mem_image.mp hn with ⟨⟨m, r⟩, hmr, rfl⟩
  have hr : 1 ≤ r := one_le_of_mem_coprimeUnitsDigits (Finset.mem_product.mp hmr).2
  omega

/-- Exact prime-count identity for `(referenceCoprimeBlock d k).siftedCount (√(10 ^ (k + 1)))`. -/
theorem siftedCount_referenceCoprimeBlock_sqrt {d k : ℕ} (hk : 1 ≤ k) :
    (referenceCoprimeBlock d k).siftedCount (Real.sqrt ((10 ^ (k + 1) : ℕ) : ℝ)) =
      ((referenceCoprimeBlock d k).filter Nat.Prime).card := by
  rw [Finset.siftedCount_eq_card_filter_coprime]
  refine congrArg Finset.card (Finset.filter_congr fun n hn ↦ ?_)
  obtain ⟨hn_ge, hn_lt, _⟩ := (mem_referenceCoprimeBlock_iff hk).mp hn
  have hn10 : 10 ≤ n := (Nat.le_self_pow (by omega : k ≠ 0) 10).trans hn_ge
  have hsqrt_le_n : Real.sqrt ((10 ^ (k + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hpow_le : 10 ^ (k + 1) ≤ (10 ^ k) ^ 2 :=
      pow_mul 10 k 2 ▸ Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ k * 2)
    have hsqrt_le : Real.sqrt ((10 ^ (k + 1) : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) :=
      Real.sqrt_sq (Nat.cast_nonneg (10 ^ k)) ▸ Real.sqrt_le_sqrt (by exact_mod_cast hpow_le)
    exact hsqrt_le.trans (by exact_mod_cast hn_ge)
  refine ⟨fun hcop ↦ prime_of_coprime_primorialLt_of_lt (by omega) hn_lt hcop le_rfl,
    fun hpr ↦ Nat.coprime_primorialLt_iff.mpr fun p hp hpn ↦ ?_⟩
  exact (((Nat.dvd_prime hpr).mp hpn).resolve_left hp.ne_one).symm ▸ hsqrt_le_n

/-- Fiber decomposition of primes in `referenceCoprimeBlock d k` (`1 ≤ k`) modulo `10`. -/
theorem card_filter_prime_referenceCoprimeBlock_eq_sum {d k : ℕ} (hk : 1 ≤ k) :
    ((referenceCoprimeBlock d k).filter Nat.Prime).card =
      ∑ r ∈ coprimeUnitsDigits d,
        ((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter (fun p ↦ p.Prime ∧ p % 10 = r)).card := by
  have heq : (referenceCoprimeBlock d k).filter Nat.Prime =
      (coprimeUnitsDigits d).biUnion
        (fun r ↦ (Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter (fun p ↦ p.Prime ∧ p % 10 = r)) := by
    ext p
    simp only [Finset.mem_filter, mem_referenceCoprimeBlock_iff hk, Finset.mem_biUnion,
      Finset.mem_Ico]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, hpr⟩ ↦ ⟨p % 10, h3, ⟨h1, h2⟩, hpr, rfl⟩,
      fun ⟨_, hr, ⟨h1, h2⟩, hpr, rfl⟩ ↦ ⟨⟨h1, h2, hr⟩, hpr⟩⟩
  rw [heq, Finset.card_biUnion]
  exact fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
    hne ((Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2)

private lemma not_prime_ten_pow {k : ℕ} (hk : 1 ≤ k) : ¬ (10 ^ k).Prime := fun hpr ↦ by
  have hdvd2 : 2 ∣ 10 ^ k := dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega))
  have h2_eq : 2 = 10 ^ k := ((Nat.dvd_prime hpr).mp hdvd2).resolve_left (by decide)
  have h10_le : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10
  omega

/-- Unconditional prime lower bound `c * 10 ^ k / k` on `referenceCoprimeBlock d k`. -/
theorem exists_card_prime_referenceCoprimeBlock_ge (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      c * (10 : ℝ) ^ k / (k : ℝ) ≤ (((referenceCoprimeBlock d k).filter Nat.Prime).card : ℝ) := by
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hper_r : ∀ r ∈ coprimeUnitsDigits d, ∃ kr : ℕ, ∀ k : ℕ, kr ≤ k →
      (7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ) ≤
        (((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter
          (fun p ↦ p.Prime ∧ p % 10 = r)).card : ℝ) := fun r hr ↦ by
    have hr10 : r < 10 := lt_ten_of_mem_coprimeUnitsDigits hr
    have hr_unit : IsUnit (r : ZMod 10) :=
      (ZMod.isUnit_iff_coprime r 10).mpr (coprime_ten_of_mem_coprimeUnitsDigits hr)
    have htend := NumberField.Chebotarev.tendsto_primeCount_primesCongruent 10 r hr_unit
    rw [show Nat.totient 10 = 4 by decide, Nat.cast_ofNat, Nat.mod_eq_of_lt hr10] at htend
    let S_rat : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
      {𝔭 | Ideal.absNorm 𝔭.asIdeal % 10 = r}
    have hboth := ((tendsto_order.mp htend).1 (9 / 40 : ℝ) (by norm_num)).and
      ((tendsto_order.mp htend).2 (11 / 40 : ℝ) (by norm_num))
    rw [Filter.eventually_atTop] at hboth
    obtain ⟨X₀, hX₀⟩ := hboth
    refine ⟨max 9 (⌈max X₀ 10⌉₊ + 1), fun k hk ↦ ?_⟩
    have hk9 : 9 ≤ k := (le_max_left 9 _).trans hk
    have hk1 : 1 ≤ k := by omega
    have h10k_ge_X0 : X₀ ≤ ((10 ^ k : ℕ) : ℝ) := by
      have hk_gt : max X₀ 10 < (k : ℝ) := lt_cast_of_ceil_add_one_le ((le_max_right 9 _).trans hk)
      have hk_le_pow : k ≤ 10 ^ k := (Nat.lt_pow_self (by decide : 1 < 10)).le
      exact (le_max_left X₀ 10).trans (hk_gt.le.trans (by exact_mod_cast hk_le_pow))
    have h10k1_ge_X0 : X₀ ≤ ((10 ^ (k + 1) : ℕ) : ℝ) :=
      h10k_ge_X0.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.le_succ k))
    have hcount_eq : ∀ m : ℕ,
        TauCeti.primeCount ℚ S_rat (m : ℝ) =
          (((Finset.Icc 1 m).filter (fun p ↦ p.Prime ∧ p % 10 = r)).card : ℝ) := fun m ↦ by
      classical
      rw [TauCeti.primeCount_eq_card]
      congr 1
      rw [← Finset.card_image_of_injOn fun _ _ _ _ h ↦ absNorm_rat_injective h]
      congr 1
      ext p
      dsimp only [S_rat]
      simp only [Finset.mem_image, Finset.mem_filter, TauCeti.mem_normLE, Finset.mem_Icc,
        Set.mem_ofPred]
      refine ⟨fun ⟨v, ⟨hv_le, hv_mod⟩, heq⟩ ↦ heq ▸
        ⟨⟨(prime_absNorm_rat v).one_le, by exact_mod_cast hv_le⟩, prime_absNorm_rat v, hv_mod⟩,
        fun ⟨⟨_, hpm⟩, hp_pr, hp_mod⟩ ↦ ?_⟩
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp_pr
      exact ⟨v, ⟨hv.symm ▸ by exact_mod_cast hpm, hv.symm ▸ hp_mod⟩, hv⟩
    let A₁ := (Finset.Icc 1 (10 ^ k)).filter (fun p ↦ p.Prime ∧ p % 10 = r)
    let A₂ := (Finset.Icc 1 (10 ^ (k + 1))).filter (fun p ↦ p.Prime ∧ p % 10 = r)
    let B_iv := (Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter (fun p ↦ p.Prime ∧ p % 10 = r)
    have hdisj : Disjoint A₁ B_iv := Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      have hp_eq : p = 10 ^ k := le_antisymm
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).2
        (Finset.mem_Ico.mp (Finset.mem_filter.mp hp₂).1).1
      exact not_prime_ten_pow hk1 (hp_eq ▸ (Finset.mem_filter.mp hp₁).2.1)
    have hunion : A₁ ∪ B_iv = A₂ := by
      ext p
      simp only [A₁, A₂, B_iv, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      refine ⟨fun h ↦ ?_, fun ⟨⟨hp1, hple⟩, hpr⟩ ↦ ?_⟩
      · rcases h with ⟨⟨hp1, hple⟩, hpr⟩ | ⟨⟨hpge, hplt⟩, hpr⟩
        · exact ⟨⟨hp1, hple.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩, hpr⟩
        · exact ⟨⟨(Nat.one_le_pow k 10 (by decide)).trans hpge, hplt.le⟩, hpr⟩
      · rcases lt_or_eq_of_le hple with hplt | rfl
        · by_cases hpge : 10 ^ k ≤ p
          · exact Or.inr ⟨⟨hpge, hplt⟩, hpr⟩
          · exact Or.inl ⟨⟨hp1, by omega⟩, hpr⟩
        · exact False.elim (not_prime_ten_pow (by omega : 1 ≤ k + 1) hpr.1)
    have hcard_diff : (B_iv.card : ℝ) = (A₂.card : ℝ) - (A₁.card : ℝ) := by
      have hnat : A₁.card + B_iv.card = A₂.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hreal : (A₁.card : ℝ) + (B_iv.card : ℝ) = (A₂.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hb₁ := hcount_eq (10 ^ k) ▸ (hX₀ ((10 ^ k : ℕ) : ℝ) h10k_ge_X0).2
    have hb₂ := hcount_eq (10 ^ (k + 1)) ▸ (hX₀ ((10 ^ (k + 1) : ℕ) : ℝ) h10k1_ge_X0).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hq₁_pos : 0 < ((10 ^ k : ℕ) : ℝ) / Real.log ((10 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      positivity
    have hq₂_pos : 0 < ((10 ^ (k + 1) : ℕ) : ℝ) / Real.log ((10 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      positivity
    have hA₁_le : (A₁.card : ℝ) ≤ (11 / 40 : ℝ) * ((10 : ℝ) ^ k / ((k : ℝ) * Real.log 10)) := by
      have h := (div_lt_iff₀ hq₁_pos).mp hb₁
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
      exact h.le
    have hA₂_ge : (9 / 40 : ℝ) * ((10 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * Real.log 10)) ≤
        (A₂.card : ℝ) := by
      have h := (lt_div_iff₀ hq₂_pos).mp hb₂
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
      exact h.le
    have hk9_real : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk9
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (10 / 9 : ℝ) * (k : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hA₂_ge' : (81 / 40 : ℝ) * ((10 : ℝ) ^ k / ((k : ℝ) * Real.log 10)) ≤ (A₂.card : ℝ) := by
      refine le_trans ?_ hA₂_ge
      rw [_root_.pow_succ,
        show (9 / 40 : ℝ) * ((10 : ℝ) ^ k * 10 / (((k + 1 : ℕ) : ℝ) * Real.log 10)) =
          (9 / 4 : ℝ) * (10 : ℝ) ^ k / (((k + 1 : ℕ) : ℝ) * Real.log 10) by ring,
        show (81 / 40 : ℝ) * ((10 : ℝ) ^ k / ((k : ℝ) * Real.log 10)) =
          (9 / 4 : ℝ) * (10 : ℝ) ^ k / ((10 / 9 : ℝ) * (k : ℝ) * Real.log 10) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hk1_le hlog10_pos.le)
    change (7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ) ≤ (B_iv.card : ℝ)
    rw [hcard_diff, show (7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ) =
        ((81 / 40 : ℝ) - (11 / 40 : ℝ)) * ((10 : ℝ) ^ k / ((k : ℝ) * Real.log 10)) by ring]
    linarith
  choose kr_fn hkr_fn using hper_r
  let k₀ : ℕ := max 1 ((coprimeUnitsDigits d).attach.sup fun x ↦ kr_fn x.1 x.2)
  refine ⟨21 / (4 * Real.log 10), by positivity, k₀, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (le_max_left 1 _).trans hk
  rw [card_filter_prime_referenceCoprimeBlock_eq_sum hk1, Nat.cast_sum]
  calc
    (21 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ) =
        3 * ((7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ)) := by ring
    _ ≤ ((coprimeUnitsDigits d).card : ℝ) *
          ((7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast three_le_card_coprimeUnitsDigits d)
        (by positivity)
    _ = ∑ _r ∈ coprimeUnitsDigits d, ((7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ coprimeUnitsDigits d,
          (((Finset.Ico (10 ^ k) (10 ^ (k + 1))).filter
            (fun p ↦ p.Prime ∧ p % 10 = r)).card : ℝ) := by
      rw [← Finset.sum_attach (s := coprimeUnitsDigits d)
        (f := fun _ ↦ (7 / (4 * Real.log 10)) * (10 : ℝ) ^ k / (k : ℝ)),
        ← Finset.sum_attach (s := coprimeUnitsDigits d)]
      exact Finset.sum_le_sum fun x _ ↦ hkr_fn x.1 x.2 k
        ((Finset.le_sup (f := fun y ↦ kr_fn y.1 y.2) (Finset.mem_attach _ x)).trans
          ((le_max_right 1 _).trans hk))

/-- Harman mass-comparison ratio `#(restrictedCoprimeBlock d k) / #(referenceCoprimeBlock d k)`. -/
noncomputable def harmanBlockRatio (d k : ℕ) : ℝ :=
  ((restrictedCoprimeBlock d k).card : ℝ) / ((referenceCoprimeBlock d k).card : ℝ)

/-- For `d < 10` and `1 ≤ k`, `harmanBlockRatio d k = (9 / 10) ^ (k - 1)`. -/
theorem harmanBlockRatio_eq_pow {d k : ℕ} (hd : d < 10) (hk : 1 ≤ k) :
    harmanBlockRatio d k = (9 / 10 : ℝ) ^ (k - 1) := by
  rw [harmanBlockRatio, card_restrictedCoprimeBlock hd hk, card_referenceCoprimeBlock hk]
  have hc_pos : (0 : ℝ) < ((coprimeUnitsDigits d).card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (three_le_card_coprimeUnitsDigits d)
  have h9k : (9 ^ k : ℕ) = 9 * 9 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  rw [h9k]
  push_cast
  rw [div_pow]
  field_simp [hc_pos.ne']

/-- Lower Buchstab sifting cutoff `z₀(k) = (10 ^ (k + 1)) ^ (32 / 100)`. -/
noncomputable def harmanLowerCutoff (k : ℕ) : ℝ := ((10 ^ (k + 1) : ℕ) : ℝ) ^ (32 / 100 : ℝ)

/-- Upper Buchstab primality cutoff `z₁(k) = √(10 ^ (k + 1))`. -/
noncomputable def harmanUpperCutoff (k : ℕ) : ℝ := Real.sqrt ((10 ^ (k + 1) : ℕ) : ℝ)

/-- Cutoff ordering `harmanLowerCutoff k ≤ harmanUpperCutoff k` for all `k : ℕ`. -/
theorem harmanLowerCutoff_le_harmanUpperCutoff (k : ℕ) :
    harmanLowerCutoff k ≤ harmanUpperCutoff k := by
  rw [harmanLowerCutoff, harmanUpperCutoff, Real.sqrt_eq_rpow]
  have h10_ge1 : (1 : ℝ) ≤ ((10 ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (k + 1) 10 (by decide)
  exact Real.rpow_le_rpow_of_exponent_le h10_ge1 (by norm_num)

/-- Exact `minFac` Buchstab decomposition for the weighted Harman sifted difference. -/
theorem harmanSiftedDiff_eq_sum_minFac (d k : ℕ) :
    (((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ) -
        ((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)) -
      harmanBlockRatio d k *
        (((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ) -
          ((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)) =
      ∑ p ∈ (Nat.primesLt (harmanUpperCutoff k)).filter
          (fun p : ℕ ↦ harmanLowerCutoff k ≤ (p : ℝ)),
        ((((restrictedCoprimeBlock d k).filter (fun n : ℕ ↦ 2 ≤ n ∧ n.minFac = p)).card : ℝ) -
          harmanBlockRatio d k *
            (((referenceCoprimeBlock d k).filter
              (fun n : ℕ ↦ 2 ≤ n ∧ n.minFac = p)).card : ℝ)) := by
  have hpos_res : ∀ n ∈ restrictedCoprimeBlock d k, 0 < n :=
    fun _ hn ↦ one_le_of_mem_restrictedCoprimeBlock hn
  have hpos_ref : ∀ n ∈ referenceCoprimeBlock d k, 0 < n :=
    fun _ hn ↦ one_le_of_mem_referenceCoprimeBlock hn
  have hz := harmanLowerCutoff_le_harmanUpperCutoff k
  rw [Finset.siftedCount_sub_eq_sum_minFac hpos_res hz,
    Finset.siftedCount_sub_eq_sum_minFac hpos_ref hz, Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Exact Type I (`buchstabSharpSum`) + Type II (`buchstabFlatSum`) Harman decomposition. -/
theorem siftedCount_sub_harmanBlockRatio_eq_sharp_add_flat (d k : ℕ) (z M : ℝ) :
    ((restrictedCoprimeBlock d k).siftedCount z : ℝ) -
      harmanBlockRatio d k * ((referenceCoprimeBlock d k).siftedCount z : ℝ) =
      Nat.buchstabSharpSum ((restrictedCoprimeBlock d k : Set ℕ).indicator 1)
          ((referenceCoprimeBlock d k : Set ℕ).indicator (fun _ ↦ harmanBlockRatio d k)) z M +
        Nat.buchstabFlatSum ((restrictedCoprimeBlock d k : Set ℕ).indicator 1)
          ((referenceCoprimeBlock d k : Set ℕ).indicator (fun _ ↦ harmanBlockRatio d k)) z M := by
  let ω := (restrictedCoprimeBlock d k : Set ℕ).indicator (1 : ℕ → ℝ)
  let ω' := (referenceCoprimeBlock d k : Set ℕ).indicator (fun _ : ℕ ↦ harmanBlockRatio d k)
  have hpos_res : ∀ n ∈ restrictedCoprimeBlock d k, 0 < n :=
    fun _ hn ↦ one_le_of_mem_restrictedCoprimeBlock hn
  have hpos_ref : ∀ n ∈ referenceCoprimeBlock d k, 0 < n :=
    fun _ hn ↦ one_le_of_mem_referenceCoprimeBlock hn
  have h1 : Nat.primorialSiftedSeries ω z = ((restrictedCoprimeBlock d k).siftedCount z : ℝ) :=
    Nat.primorialSiftedSeries_indicator_one hpos_res z
  have h2 : Nat.primorialSiftedSeries ω' z =
      harmanBlockRatio d k * ((referenceCoprimeBlock d k).siftedCount z : ℝ) := by
    rw [Nat.primorialSiftedSeries_indicator_eq_siftedSum hpos_ref, Finset.siftedSum_const,
      Finset.siftedCount_eq_card_filter_coprime, mul_comm]
  rw [← h1, ← h2]
  exact Nat.primorialSiftedSeries_sub_eq_buchstabSharpSum_add_buchstabFlatSum
    ((restrictedCoprimeBlock d k).summable_indicator 1)
    ((referenceCoprimeBlock d k).summable_indicator _) z M

/-- Harman Type I + Type II comparison balance condition at `z₀(k)` and `z₁(k)`. -/
def HasMaynardTypeIIHarmanBalance (d : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    |(((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) -
        ((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)) -
      harmanBlockRatio d k *
        (((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) -
          ((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ))| +
    |((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ) -
      harmanBlockRatio d k *
        ((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)| ≤
    (1 - δ) * harmanBlockRatio d k *
      ((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)

/-- Quantitative lower bound on `(restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k)`. -/
theorem le_siftedCount_restrictedCoprimeBlock_of_balance {d k : ℕ} {δ : ℝ}
    (hbal :
      |(((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) -
          ((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)) -
        harmanBlockRatio d k *
          (((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) -
            ((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ))| +
      |((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ) -
        harmanBlockRatio d k *
          ((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)| ≤
      (1 - δ) * harmanBlockRatio d k *
        ((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)) :
    δ * harmanBlockRatio d k *
      ((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) ≤
      ((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) := by
  let A₁ : ℝ := ((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)
  let A₀ : ℝ := ((restrictedCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)
  let B₁ : ℝ := ((referenceCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ)
  let B₀ : ℝ := ((referenceCoprimeBlock d k).siftedCount (harmanLowerCutoff k) : ℝ)
  let ω : ℝ := harmanBlockRatio d k
  have hid : ω * B₁ - A₁ = -(((A₁ - A₀) - ω * (B₁ - B₀)) + (A₀ - ω * B₀)) := by ring
  have htri : ω * B₁ - A₁ ≤ |((A₁ - A₀) - ω * (B₁ - B₀))| + |A₀ - ω * B₀| := by
    refine (le_abs_self _).trans ?_
    rw [hid, abs_neg]
    exact abs_add_le _ _
  change δ * ω * B₁ ≤ A₁
  change |((A₁ - A₀) - ω * (B₁ - B₀))| + |A₀ - ω * B₀| ≤ (1 - δ) * ω * B₁ at hbal
  linarith

/-- Harman comparison reduction from `HasMaynardTypeIIHarmanBalance d` to prime infinitude. -/
theorem infinite_primes_omitsDigit_ten_of_harmanBalance {d : ℕ} (hd : d < 10)
    (hbal : HasMaynardTypeIIHarmanBalance d) :
    {p : ℕ | p.Prime ∧ d ∉ Nat.digits 10 p}.Infinite := by
  obtain ⟨δ, hδ_pos, k₁, hbal_k⟩ := hbal
  obtain ⟨c, hc_pos, k₂, href_k⟩ := exists_card_prime_referenceCoprimeBlock_ge d
  rw [Set.infinite_iff_exists_gt]
  intro N
  let c₁ : ℝ := 10 * δ * c / 9
  have hc₁_pos : 0 < c₁ := by positivity
  let k_N : ℕ := ⌈((N + 3 : ℕ) : ℝ) / c₁⌉₊ + 1
  let k : ℕ := max (max 1 k_N) (max k₁ k₂)
  have hk1 : 1 ≤ k := (le_max_left 1 k_N).trans (le_max_left _ _)
  have hk_N : k_N ≤ k := (le_max_right 1 k_N).trans (le_max_left _ _)
  have hk_1 : k₁ ≤ k := (le_max_left k₁ k₂).trans (le_max_right _ _)
  have hk_2 : k₂ ≤ k := (le_max_right k₁ k₂).trans (le_max_right _ _)
  have hsift_ge := le_siftedCount_restrictedCoprimeBlock_of_balance (hbal_k k hk_1)
  rw [harmanBlockRatio_eq_pow hd hk1, harmanUpperCutoff,
    siftedCount_referenceCoprimeBlock_sqrt hk1] at hsift_ge
  have href_ge := href_k k hk_2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hprod_ge : c₁ * ((9 : ℝ) ^ k / (k : ℝ)) ≤
      δ * (9 / 10 : ℝ) ^ (k - 1) * (((referenceCoprimeBlock d k).filter Nat.Prime).card : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left href_ge
      (show 0 ≤ δ * (9 / 10 : ℝ) ^ (k - 1) by positivity))
    have hpow10 : (10 : ℝ) ^ k = 10 * (10 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
    have hpow9 : (9 : ℝ) ^ k = 9 * (9 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
    have h10_pos : (0 : ℝ) < (10 : ℝ) ^ (k - 1) := by positivity
    rw [hpow10, hpow9, div_pow]
    dsimp only [c₁]
    field_simp [hk_pos.ne', h10_pos.ne']
    exact le_rfl
  have h9k_ge_k : (k : ℝ) ≤ (9 : ℝ) ^ k / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by simpa [sq] using sq_le_nine_pow hk1)
  have hN3_lt : ((N + 3 : ℕ) : ℝ) < c₁ * (k : ℝ) := by
    linarith [(div_lt_iff₀ hc₁_pos).mp (lt_cast_of_ceil_add_one_le hk_N)]
  have hm_grow : c₁ * (k : ℝ) ≤ c₁ * ((9 : ℝ) ^ k / (k : ℝ)) :=
    mul_le_mul_of_nonneg_left h9k_ge_k hc₁_pos.le
  have hN3_le_sift : ((N + 3 : ℕ) : ℝ) ≤
      ((restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) : ℝ) := by
    rw [harmanUpperCutoff]
    linarith
  have hcard_gt : N + 2 < (restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) := by
    have hle : N + 3 ≤ (restrictedCoprimeBlock d k).siftedCount (harmanUpperCutoff k) := by
      exact_mod_cast hN3_le_sift
    omega
  rw [Finset.siftedCount_eq_card_filter_coprime] at hcard_gt
  obtain ⟨p, hpS, hp2, hpN⟩ := exists_gt_of_card_gt_add_two hcard_gt
  obtain ⟨hp_block, hp_cop⟩ := Finset.mem_filter.mp hpS
  exact ⟨p, ⟨prime_of_mem_restrictedCoprimeBlock_of_sqrt_le hp_block hp2 hp_cop le_rfl,
    notMem_digits_of_mem_restrictedCoprimeBlock hp_block⟩, hpN⟩

end Nat.RestrictedDigits.HarmanSieve
