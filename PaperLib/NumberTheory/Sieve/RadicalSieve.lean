module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Radical Sieving on Integer Intervals

Arithmetic foundations, modular stride indexing, pointwise and interval radical sieving,
optimization criteria, and complexity bounds for `UniqueFactorizationMonoid.radical` on
`[start, start + length)`.

## Main declarations

- Radical equivalence & power laws: `PaperLib.Nat.samePrimeFactors_iff_radical_eq`,
  `PaperLib.Nat.radical_eq_iff_forall_prime_dvd`, `PaperLib.Nat.coprime_radical_succ`,
  `PaperLib.Nat.radical_ne_radical_succ`, `PaperLib.Nat.radical_eq_self_iff_squarefree`,
  `PaperLib.Nat.radical_pow_eq`, `PaperLib.Nat.radical_mul_pow_eq`
- Modular offsets & interval multiples: `PaperLib.Nat.firstMultipleOffset`,
  `PaperLib.Nat.firstMultipleOffset_def`, `PaperLib.Nat.firstMultipleOffset_eq_sub_res`,
  `PaperLib.Nat.firstMultipleOffset_lt`, `PaperLib.Nat.dvd_add_firstMultipleOffset`,
  `PaperLib.Nat.add_firstMultipleOffset_le`, `PaperLib.Nat.add_firstMultipleOffset_min`,
  `PaperLib.Nat.mem_Ico_and_dvd_iff`, `PaperLib.Nat.card_filter_Ico_dvd_le`
- Radical sieving algorithms: `PaperLib.Nat.sieveRadicalStep`, `PaperLib.Nat.sieveRadicalPrime`,
  `PaperLib.Nat.sieveRadicalAt`, `PaperLib.Nat.sieveRadicalStride`,
  `PaperLib.Nat.sieveRadicalInterval`, `PaperLib.Nat.sieveRadicalAt_eq_radical`,
  `PaperLib.Nat.sieveRadicalInterval_length`,
  `PaperLib.Nat.sieveRadicalInterval_getElem_eq_radical`
- Optimizations: `PaperLib.Nat.not_sq_dvd_both_of_lt_pow_four`,
  `PaperLib.Nat.not_pow_dvd_of_lt_pow_three`, `PaperLib.Nat.factorization_div_two_pow_pred`,
  `PaperLib.Nat.four_dvd_iff_two_le_factorization_two`, `PaperLib.Nat.mul_add_mod_eq`
- Complexity & prime-sum bounds: `PaperLib.Nat.sum_inv_mul_pred_eq`,
  `PaperLib.Nat.sum_prime_pow_inv_lt_one`, `PaperLib.Nat.sum_prime_pow_inv_lt_zeta_two`,
  `PaperLib.Nat.sum_prime_pow_inv_lt_pi_sq_div_six`, `PaperLib.Nat.sieveRadicalDivCount`,
  `PaperLib.Nat.sieveRadicalDivCount_le`, `PaperLib.Nat.primeCounting_sqrt_le_sieveLoops`
-/

public section

open UniqueFactorizationMonoid

namespace PaperLib.Nat

/-! ### Radical Equivalence, Consecutive Coprimality, and Power Invariance -/

section RadicalEquivalence

/-- Two natural numbers have the same prime factors iff they have the same radical. -/
theorem samePrimeFactors_iff_radical_eq (m n : ℕ) :
    m.primeFactors = n.primeFactors ↔ radical m = radical n := by
  rw [UniqueFactorizationMonoid.radical_eq_iff_primeFactors_eq,
    UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]

/-- Positive natural numbers have equal radicals iff they share the exact same prime divisors. -/
theorem radical_eq_iff_forall_prime_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    radical m = radical n ↔ ∀ p, p.Prime → (p ∣ m ↔ p ∣ n) := by
  rw [← samePrimeFactors_iff_radical_eq, Finset.ext_iff]
  refine forall_congr' fun p ↦ ?_
  simp only [Nat.mem_primeFactors, hm.ne', hn.ne', ne_eq, not_false_eq_true, and_true]
  exact ⟨fun h hp ↦ ⟨fun hpm ↦ (h.mp ⟨hp, hpm⟩).2, fun hpn ↦ (h.mpr ⟨hp, hpn⟩).2⟩,
    fun h ↦ ⟨fun ⟨hp, hpm⟩ ↦ ⟨hp, (h hp).mp hpm⟩, fun ⟨hp, hpn⟩ ↦ ⟨hp, (h hp).mpr hpn⟩⟩⟩

/-- Radicals of consecutive natural numbers are coprime. -/
theorem coprime_radical_succ (n : ℕ) : (radical n).Coprime (radical (n + 1)) :=
  (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)).coprime_dvd_left
    radical_dvd_self |>.coprime_dvd_right radical_dvd_self

/-- Consecutive positive integers ($n \ge 1$) have distinct radicals. -/
theorem radical_ne_radical_succ {n : ℕ} (hn : 1 ≤ n) : radical n ≠ radical (n + 1) := by
  intro heq
  have hcop : (radical (n + 1)).Coprime (radical (n + 1)) := by
    simpa only [heq] using coprime_radical_succ n
  have h1 : radical (n + 1) = 1 := Nat.gcd_self (radical (n + 1)) ▸ hcop.gcd_eq_one
  have h2 : 2 ≤ radical (n + 1) := Nat.two_le_radical_iff.mpr (by omega)
  omega

/-- A natural number equals its radical iff it is squarefree. -/
theorem radical_eq_self_iff_squarefree (n : ℕ) : radical n = n ↔ Squarefree n := by
  refine ⟨fun heq ↦ heq ▸ squarefree_radical, fun hsq ↦ ?_⟩
  refine (Nat.Squarefree.ext_iff squarefree_radical hsq).mpr fun p hp ↦
    ⟨fun h ↦ h.trans radical_dvd_self, fun h ↦ ?_⟩
  rw [Nat.radical_eq_prod_primeFactors]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hsq.ne_zero⟩)

/-- Raising a natural number to a positive power leaves its radical unchanged. -/
theorem radical_pow_eq {n k : ℕ} (hk : 0 < k) : radical (n ^ k) = radical n :=
  UniqueFactorizationMonoid.radical_pow n hk.ne'

/-- Multiplying $m$ by $p^k$ for a divisor $p \mid m$ leaves $\mathrm{rad}(m)$ unchanged. -/
theorem radical_mul_pow_eq {p m : ℕ} (k : ℕ) (hdvd : p ∣ m) : radical (p ^ k * m) = radical m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, radical_mul_of_dvd (dvd_mul_of_dvd_right hdvd _), ih]

end RadicalEquivalence

/-! ### Modular First-Multiple Offset and Interval Divisibility -/

section FirstMultipleOffset

/-- Smallest nonnegative offset `s` such that `m ∣ start + s` (`0` when `m = 0`). -/
def firstMultipleOffset (start m : ℕ) : ℕ := (m - start % m) % m

/-- Definitional formula for `PaperLib.Nat.firstMultipleOffset`. -/
theorem firstMultipleOffset_def (start m : ℕ) :
    firstMultipleOffset start m = (m - start % m) % m := by rfl

@[simp, grind =]
theorem firstMultipleOffset_zero_right (start : ℕ) : firstMultipleOffset start 0 = 0 := by
  simp [firstMultipleOffset_def]

@[simp, grind =]
theorem firstMultipleOffset_one (start : ℕ) : firstMultipleOffset start 1 = 0 := by
  rw [firstMultipleOffset_def, Nat.mod_one]

@[simp, grind =]
theorem firstMultipleOffset_zero_left (m : ℕ) : firstMultipleOffset 0 m = 0 := by
  simp [firstMultipleOffset_def]

/-- For `0 < m`, `PaperLib.Nat.firstMultipleOffset start m` equals `m - res` where `res = m` when
`start % m = 0` and `res = start % m` otherwise. -/
theorem firstMultipleOffset_eq_sub_res {start m : ℕ} (hm : 0 < m) :
    firstMultipleOffset start m =
      let res := if start % m = 0 then m else start % m; m - res := by
  rw [firstMultipleOffset_def]; dsimp only
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h))

/-- For `0 < m`, `PaperLib.Nat.firstMultipleOffset start m` is strictly less than `m`. -/
theorem firstMultipleOffset_lt (start : ℕ) {m : ℕ} (hm : 0 < m) :
    firstMultipleOffset start m < m := firstMultipleOffset_def start m ▸ Nat.mod_lt _ hm

/-- For `0 < m`, `m` divides `start + firstMultipleOffset start m`. -/
theorem dvd_add_firstMultipleOffset (start : ℕ) {m : ℕ} (hm : 0 < m) :
    m ∣ start + firstMultipleOffset start m := by
  rw [firstMultipleOffset_eq_sub_res hm]; dsimp only
  split_ifs with h
  · simpa using Nat.dvd_of_mod_eq_zero h
  · have hmod := Nat.mod_lt start hm
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
      Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero h)),
      Nat.add_sub_cancel' hmod.le, Nat.mod_self]

@[simp, grind =]
theorem firstMultipleOffset_eq_zero_iff {start m : ℕ} (hm : 0 < m) :
    firstMultipleOffset start m = 0 ↔ m ∣ start := by
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · have hd := dvd_add_firstMultipleOffset start hm; rwa [h, add_zero] at hd
  · rw [firstMultipleOffset_eq_sub_res hm]; simp [Nat.mod_eq_zero_of_dvd hd]

/-- `start + firstMultipleOffset start m` is at most any multiple `x` of `m` with `start ≤ x`. -/
theorem add_firstMultipleOffset_le {start m x : ℕ} (hx : start ≤ x) (hmx : m ∣ x) :
    start + firstMultipleOffset start m ≤ x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [zero_dvd_iff] at hmx; subst hmx
    have h0 : start = 0 := by omega
    rw [h0]; simp
  · by_contra! hlt
    have hd := Nat.dvd_sub (dvd_add_firstMultipleOffset start hm) hmx
    have hltm : (start + firstMultipleOffset start m) - x < m :=
      by have := firstMultipleOffset_lt start hm; omega
    exact absurd (Nat.le_of_dvd (by omega) hd) (not_le_of_gt hltm)

/-- No integer strictly between `start` and `start + firstMultipleOffset start m` is a multiple
of `m`. -/
theorem not_dvd_of_lt_add_firstMultipleOffset {start m x : ℕ} (hx : start ≤ x)
    (hlt : x < start + firstMultipleOffset start m) : ¬ m ∣ x :=
  fun hmx ↦ not_le_of_gt hlt (add_firstMultipleOffset_le hx hmx)

/-- For `0 < m`, `start + firstMultipleOffset start m` is the least `x ≥ start` with `m ∣ x`. -/
theorem add_firstMultipleOffset_min (start : ℕ) {m : ℕ} (hm : 0 < m) :
    IsLeast {x : ℕ | start ≤ x ∧ m ∣ x} (start + firstMultipleOffset start m) :=
  ⟨⟨Nat.le_add_right _ _, dvd_add_firstMultipleOffset start hm⟩,
    fun _ hx ↦ add_firstMultipleOffset_le hx.1 hx.2⟩

/-- Equivalence between `shift + k * m < length` and `shift < length ∧ k ≤ (length - 1 - shift) / m`
for `0 < m`. -/
theorem add_mul_lt_iff_le_div {shift length m k : ℕ} (hm : 0 < m) :
    shift + k * m < length ↔ shift < length ∧ k ≤ (length - 1 - shift) / m := by
  refine ⟨fun hlt ↦ ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hlt,
    (Nat.le_div_iff_mul_le hm).mpr (by omega)⟩, fun ⟨hshift, hk⟩ ↦ ?_⟩
  have hkm := (Nat.le_div_iff_mul_le hm).mp hk; omega

/-- For `0 < m`, `x ∈ [start, start + length)` is divisible by `m` iff
`x = start + firstMultipleOffset start m + k * m` with
`firstMultipleOffset start m + k * m < length`. -/
theorem mem_Ico_and_dvd_iff {start length m x : ℕ} (hm : 0 < m) :
    (x ∈ Finset.Ico start (start + length) ∧ m ∣ x) ↔
      ∃ k : ℕ, firstMultipleOffset start m + k * m < length ∧
        x = start + firstMultipleOffset start m + k * m := by
  constructor
  · rintro ⟨hx, hmx⟩; rw [Finset.mem_Ico] at hx
    have hle := add_firstMultipleOffset_le hx.1 hmx
    obtain ⟨k, hk⟩ := Nat.dvd_sub hmx (dvd_add_firstMultipleOffset start hm)
    rw [mul_comm] at hk; exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, hlt, rfl⟩
    exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      dvd_add (dvd_add_firstMultipleOffset start hm) (dvd_mul_left m k)⟩

/-- The number of multiples of `m > 0` in `[start, start + length)` is at most
`length / m + 1`. -/
theorem card_filter_Ico_dvd_le (start length : ℕ) {m : ℕ} (hm : 0 < m) :
    ((Finset.Ico start (start + length)).filter (m ∣ ·)).card ≤ length / m + 1 := by
  set shift := firstMultipleOffset start m
  by_cases hshift : shift < length
  · let upper := (length - 1 - shift) / m + 1
    have hsub : (Finset.Ico start (start + length)).filter (m ∣ ·) ⊆
        (Finset.range upper).image (fun k ↦ start + shift + k * m) := by
      intro x hx
      obtain ⟨k, hklt, rfl⟩ := (mem_Ico_and_dvd_iff hm).mp (Finset.mem_filter.mp hx)
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ((add_mul_lt_iff_le_div hm).mp hklt).2), rfl⟩
    exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
      rw [Finset.card_range]; exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  · have hempty : (Finset.Ico start (start + length)).filter (m ∣ ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx hmx
      obtain ⟨k, hklt, _⟩ := (mem_Ico_and_dvd_iff hm).mp ⟨hx, hmx⟩
      exact hshift (lt_of_le_of_lt (Nat.le_add_right _ _) hklt)
    simp [hempty]

end FirstMultipleOffset

/-! ### Pointwise and Interval Radical-Sieving Algorithms and Correctness -/

section RadicalSieveAlgorithms

/-- Single-step radical sieve operator: divides `x` by `p` if `p ^ e ∣ x`, else leaves `x`. -/
def sieveRadicalStep (p e x : ℕ) : ℕ := if p ^ e ∣ x then x / p else x

/-- Explicit definition of `PaperLib.Nat.sieveRadicalStep`. -/
theorem sieveRadicalStep_def (p e x : ℕ) :
    sieveRadicalStep p e x = if p ^ e ∣ x then x / p else x := by rfl

@[simp, grind =]
theorem sieveRadicalStep_of_dvd {p e x : ℕ} (h : p ^ e ∣ x) :
    sieveRadicalStep p e x = x / p := by simp [sieveRadicalStep_def, h]

@[simp, grind =]
theorem sieveRadicalStep_of_not_dvd {p e x : ℕ} (h : ¬ p ^ e ∣ x) :
    sieveRadicalStep p e x = x := by simp [sieveRadicalStep_def, h]

@[grind =]
theorem sieveRadicalStep_zero_right (p e : ℕ) : sieveRadicalStep p e 0 = 0 := by simp

/-- Prime-stage radical sieve operator: applies `PaperLib.Nat.sieveRadicalStep p e` across
`2 ≤ e` with `p ^ e ≤ B` in descending exponent order. -/
def sieveRadicalPrime (p B x : ℕ) : ℕ :=
  ((List.range' 2 (Nat.log p B - 1)).reverse).foldl (fun acc e ↦ sieveRadicalStep p e acc) x

/-- Explicit definition of `PaperLib.Nat.sieveRadicalPrime`. -/
theorem sieveRadicalPrime_def (p B x : ℕ) :
    sieveRadicalPrime p B x =
      ((List.range' 2 (Nat.log p B - 1)).reverse).foldl
        (fun acc e ↦ sieveRadicalStep p e acc) x := by rfl

@[simp, grind =]
theorem sieveRadicalPrime_zero_right (p B : ℕ) : sieveRadicalPrime p B 0 = 0 := by
  rw [sieveRadicalPrime_def]
  induction (List.range' 2 (Nat.log p B - 1)).reverse with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl_cons] using ih

theorem sieveRadicalPrime_of_log_le_one {p B x : ℕ} (h : Nat.log p B ≤ 1) :
    sieveRadicalPrime p B x = x := by
  rw [sieveRadicalPrime_def, Nat.sub_eq_zero_of_le h]; rfl

private lemma foldl_reverse_range'_succ (p m x : ℕ) :
    ((List.range' 2 (m + 1)).reverse).foldl (fun acc e ↦ sieveRadicalStep p e acc) x =
      ((List.range' 2 m).reverse).foldl (fun acc e ↦ sieveRadicalStep p e acc)
        (sieveRadicalStep p (m + 2) x) := by
  rw [List.range'_concat, List.reverse_append]; simp [Nat.add_comm, List.foldl_cons]

private lemma factorization_foldl_reverse_range' {p : ℕ} (hp : p.Prime) :
    ∀ (m x : ℕ), 0 < x → x.factorization p ≤ m + 1 →
      0 < ((List.range' 2 m).reverse).foldl (fun acc e ↦ sieveRadicalStep p e acc) x ∧
      (((List.range' 2 m).reverse).foldl (fun acc e ↦ sieveRadicalStep p e acc) x).factorization
          p = min (x.factorization p) 1 ∧
      ∀ q : ℕ, q ≠ p →
        (((List.range' 2 m).reverse).foldl
          (fun acc e ↦ sieveRadicalStep p e acc) x).factorization q = x.factorization q
  | 0, x, hx, _ => ⟨hx, by simp only [List.range'_zero, List.reverse_nil, List.foldl_nil]; omega,
      fun _ _ ↦ rfl⟩
  | m + 1, x, hx, _ => by
    rw [foldl_reverse_range'_succ]
    by_cases hdvd : p ^ (m + 2) ∣ x
    · have hge := (hp.pow_dvd_iff_le_factorization hx.ne').mp hdvd
      have hxval : x.factorization p = m + 2 := by omega
      have hpx := (dvd_pow_self p (by omega : m + 2 ≠ 0)).trans hdvd
      have hxp_pos := Nat.div_pos (Nat.le_of_dvd hx hpx) hp.pos
      have hxp_fac : (x / p).factorization = x.factorization - Finsupp.single p 1 := by
        rw [Nat.factorization_div hpx, hp.factorization]
      have hxp_p : (x / p).factorization p = m + 1 := by simp [hxp_fac, hxval]
      obtain ⟨hpos, hp_eq, hq_eq⟩ :=
        factorization_foldl_reverse_range' hp m (x / p) hxp_pos (by omega)
      rw [sieveRadicalStep_of_dvd hdvd]
      exact ⟨hpos, by rw [hp_eq, hxp_p, hxval]; omega,
        fun q hqp ↦ by rw [hq_eq q hqp]; simp [hxp_fac, hqp]⟩
    · have hlt : x.factorization p < m + 2 := by
        contrapose! hdvd; exact (hp.pow_dvd_iff_le_factorization hx.ne').mpr hdvd
      rw [sieveRadicalStep_of_not_dvd hdvd]
      exact factorization_foldl_reverse_range' hp m x hx (by omega)

/-- Pointwise radical sieve: applies `PaperLib.Nat.sieveRadicalPrime p B` for primes
`p ≤ Nat.sqrt B`. -/
def sieveRadicalAt (B n : ℕ) : ℕ :=
  ((List.range (Nat.sqrt B + 1)).filter Nat.Prime).foldl
    (fun acc p ↦ sieveRadicalPrime p B acc) n

/-- Explicit definition of `PaperLib.Nat.sieveRadicalAt`. -/
theorem sieveRadicalAt_def (B n : ℕ) :
    sieveRadicalAt B n =
      ((List.range (Nat.sqrt B + 1)).filter Nat.Prime).foldl
        (fun acc p ↦ sieveRadicalPrime p B acc) n := by rfl

@[simp, grind =]
theorem sieveRadicalAt_zero_right (B : ℕ) : sieveRadicalAt B 0 = 0 := by
  rw [sieveRadicalAt_def]
  induction (List.range (Nat.sqrt B + 1)).filter Nat.Prime with
  | nil => rfl
  | cons _ _ ih => simpa [List.foldl_cons] using ih

private lemma factorization_sieveRadicalPrime {p B x : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hle : x.factorization p ≤ Nat.log p B) :
    0 < sieveRadicalPrime p B x ∧
      (sieveRadicalPrime p B x).factorization p = min (x.factorization p) 1 ∧
      ∀ q : ℕ, q ≠ p → (sieveRadicalPrime p B x).factorization q = x.factorization q := by
  rw [sieveRadicalPrime_def]
  rcases Nat.eq_zero_or_pos (Nat.log p B) with hlog | hlog
  · rw [hlog]; refine ⟨hx, ?_, fun _ _ ↦ rfl⟩; simp [show x.factorization p = 0 by omega]
  · exact factorization_foldl_reverse_range' hp (Nat.log p B - 1) x hx (by omega)

private lemma factorization_foldl_sieveRadicalPrime (B : ℕ) :
    ∀ (ps : List ℕ) (x : ℕ), (∀ p ∈ ps, p.Prime) → 0 < x →
      (∀ p ∈ ps, x.factorization p ≤ Nat.log p B) →
      0 < ps.foldl (fun acc p ↦ sieveRadicalPrime p B acc) x ∧
      ∀ q : ℕ, (ps.foldl (fun acc p ↦ sieveRadicalPrime p B acc) x).factorization q =
        if q ∈ ps then min (x.factorization q) 1 else x.factorization q
  | [], x, _, hx, _ => ⟨hx, fun q ↦ by simp⟩
  | p :: ps, x, hps, hx, hle => by
    have hp := hps p (by simp); have hpx := hle p (by simp)
    obtain ⟨hx'_pos, hx'_p, hx'_q⟩ := factorization_sieveRadicalPrime hp hx hpx
    have hle' : ∀ r ∈ ps, (sieveRadicalPrime p B x).factorization r ≤ Nat.log r B := fun r hr ↦ by
      by_cases hrp : r = p
      · subst hrp; rw [hx'_p]; exact (min_le_left _ _).trans hpx
      · rw [hx'_q r hrp]; exact hle r (by simp [hr])
    obtain ⟨hres_pos, hres_fac⟩ := factorization_foldl_sieveRadicalPrime B ps
      (sieveRadicalPrime p B x) (fun r hr ↦ hps r (by simp [hr])) hx'_pos hle'
    refine ⟨hres_pos, fun q ↦ ?_⟩
    rw [List.foldl_cons, hres_fac q]; simp only [List.mem_cons]
    by_cases hqp : q = p
    · subst hqp; by_cases hmem : q ∈ ps <;> simp [hmem, hx'_p]
    · by_cases hmem : q ∈ ps <;> simp [hmem, hqp, hx'_q q hqp]

private lemma factorization_radical_eq_min {n q : ℕ} (hn : 1 ≤ n) :
    (radical n).factorization q = min (n.factorization q) 1 := by
  by_cases hq : q.Prime
  · by_cases hqn : q ∣ n
    · have hqrad : q ∣ radical n := by
        rw [Nat.radical_eq_prod_primeFactors]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hq, hqn, by omega⟩)
      have h1 := Nat.factorization_eq_one_of_squarefree squarefree_radical hq hqrad
      have h2 := (hq.dvd_iff_one_le_factorization (by omega)).mp hqn
      omega
    · have hqrad : ¬ q ∣ radical n := fun h ↦ hqn (h.trans radical_dvd_self)
      rw [Nat.factorization_eq_zero_of_not_dvd hqrad, Nat.factorization_eq_zero_of_not_dvd hqn]; rfl
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq,
      Nat.factorization_eq_zero_of_not_prime _ hq]; rfl

/-- Correctness of the pointwise radical sieve: for `1 ≤ n ≤ B`,
`PaperLib.Nat.sieveRadicalAt B n` equals `radical n`. -/
theorem sieveRadicalAt_eq_radical {B n : ℕ} (hn : 1 ≤ n) (hnB : n ≤ B) :
    sieveRadicalAt B n = radical n := by
  rw [sieveRadicalAt_def]
  set ps := (List.range (Nat.sqrt B + 1)).filter Nat.Prime
  have hps : ∀ p ∈ ps, p.Prime := fun p hp ↦ of_decide_eq_true (List.mem_filter.mp hp).2
  have hle : ∀ p ∈ ps, n.factorization p ≤ Nat.log p B := fun p hp ↦
    Nat.le_log_of_pow_le (hps p hp).one_lt ((Nat.ordProj_le p (by omega)).trans hnB)
  obtain ⟨hpos, hfac⟩ := factorization_foldl_sieveRadicalPrime B ps n hps hn hle
  refine Nat.eq_of_factorization_eq hpos.ne' (Nat.radical_pos n).ne' fun q ↦ ?_
  rw [hfac q, factorization_radical_eq_min hn]
  split_ifs with hmem
  · rfl
  · by_cases hq : q.Prime
    · have hgt : Nat.sqrt B < q := by
        by_contra! hle_q
        exact hmem (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hle_q), by simpa⟩)
      have hnot : ¬ q ^ 2 ∣ n := fun hdvd ↦ not_le_of_gt
        (hnB.trans_lt ((Nat.lt_succ_sqrt' B).trans_le (Nat.pow_le_pow_left hgt 2)))
        (Nat.le_of_dvd hn hdvd)
      have hq_le : n.factorization q ≤ 1 := by
        contrapose! hnot; exact (hq.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime n hq]

/-- Inner prime-power stride pass of the interval radical sieve: divides every entry of `xs`
corresponding to a multiple of `p ^ e` in `[start, start + length)` by `p`. -/
def sieveRadicalStride (start length p e : ℕ) (xs : List ℕ) : List ℕ :=
  let stride := p ^ e; let shift := firstMultipleOffset start stride
  if shift < length then
    (List.range ((length - 1 - shift) / stride + 1)).foldl
      (fun zs k ↦ zs.modify (shift + k * stride) (· / p)) xs
  else xs

/-- Explicit definition of `PaperLib.Nat.sieveRadicalStride`. -/
theorem sieveRadicalStride_def (start length p e : ℕ) (xs : List ℕ) :
    sieveRadicalStride start length p e xs =
      let stride := p ^ e; let shift := firstMultipleOffset start stride
      if shift < length then
        (List.range ((length - 1 - shift) / stride + 1)).foldl
          (fun zs k ↦ zs.modify (shift + k * stride) (· / p)) xs
      else xs := by rfl

/-- Interval radical sieve: initializes `[start, ..., start + length - 1]` and performs stride
divisions by `p` over primes `p ≤ Nat.sqrt (start + length - 1)` and exponents `2 ≤ e` with
`p ^ e ≤ start + length - 1`, stepping via `PaperLib.Nat.firstMultipleOffset start (p ^ e)` and
`k * p ^ e`. -/
def sieveRadicalInterval (start length : ℕ) : List ℕ :=
  let init := (List.range length).map (start + ·)
  let bound := start + length - 1
  let primes := (List.range (Nat.sqrt bound + 1)).filter Nat.Prime
  primes.foldl (fun xs p ↦
    (List.range' 2 (Nat.log p bound - 1)).foldl
      (fun ys e ↦ sieveRadicalStride start length p e ys) xs) init

/-- Explicit definition of `PaperLib.Nat.sieveRadicalInterval`. -/
theorem sieveRadicalInterval_def (start length : ℕ) :
    sieveRadicalInterval start length =
      let init := (List.range length).map (start + ·); let bound := start + length - 1
      let primes := (List.range (Nat.sqrt bound + 1)).filter Nat.Prime
      primes.foldl (fun xs p ↦
        (List.range' 2 (Nat.log p bound - 1)).foldl
          (fun ys e ↦ sieveRadicalStride start length p e ys) xs) init := by rfl

private lemma length_foldl_modify (p shift stride count : ℕ) (xs : List ℕ) :
    ((List.range count).foldl (fun zs k ↦ zs.modify (shift + k * stride) (· / p)) xs).length =
      xs.length := by
  induction count with
  | zero => rfl
  | succ _ ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_modify, ih]

private lemma getElem_foldl_modify (p shift stride : ℕ) (hstride : 0 < stride) :
    ∀ (count : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
      ((List.range count).foldl (fun zs k ↦ zs.modify (shift + k * stride) (· / p)) xs)[i]'(by
          rw [length_foldl_modify]; exact hi) =
        if ∃ k < count, i = shift + k * stride then xs[i] / p else xs[i]
  | 0, _, _, _ => by simp
  | count + 1, xs, i, hi => by
    have ih := getElem_foldl_modify p shift stride hstride count xs i hi
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.getElem_modify]
    by_cases hcur : shift + count * stride = i
    · have hno : ¬ ∃ k < count, i = shift + k * stride := by
        rintro ⟨k, hk, heq⟩; exact Nat.ne_of_lt hk (Nat.eq_of_mul_eq_mul_right hstride (by omega))
      have hex : ∃ k < count + 1, i = shift + k * stride := ⟨count, Nat.lt_succ_self _, hcur.symm⟩
      simp only [hcur, ↓reduceIte, hex, ih, hno]
    · have hequiv : (∃ k < count + 1, i = shift + k * stride) ↔
          ∃ k < count, i = shift + k * stride :=
        ⟨fun ⟨k, hk, heq⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (fun hk' ↦ ⟨k, hk', heq⟩)
          (fun h ↦ False.elim (hcur (h ▸ heq.symm))),
         fun ⟨k, hk, heq⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, heq⟩⟩
      simp only [hcur, ↓reduceIte, hequiv, ih]

@[simp, grind =]
theorem sieveRadicalStride_length (start length p e : ℕ) (xs : List ℕ) :
    (sieveRadicalStride start length p e xs).length = xs.length := by
  dsimp only [sieveRadicalStride]
  split_ifs
  · exact length_foldl_modify _ _ _ _ _
  · rfl

private lemma length_foldl_sieveRadicalStride (start length p : ℕ) (es xs : List ℕ) :
    (es.foldl (fun ys e ↦ sieveRadicalStride start length p e ys) xs).length = xs.length := by
  induction es generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, ih, sieveRadicalStride_length]

private lemma length_foldl_sievePrimes (start length bound : ℕ) (ps xs : List ℕ) :
    (ps.foldl (fun zs p ↦
      (List.range' 2 (Nat.log p bound - 1)).foldl
        (fun ys e ↦ sieveRadicalStride start length p e ys) zs) xs).length = xs.length := by
  induction ps generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons, ih, length_foldl_sieveRadicalStride]

/-- The output of `PaperLib.Nat.sieveRadicalInterval start length` has exact length `length`. -/
@[simp, grind =]
theorem sieveRadicalInterval_length (start length : ℕ) :
    (sieveRadicalInterval start length).length = length := by
  rw [sieveRadicalInterval, length_foldl_sievePrimes]; simp

@[simp, grind =]
theorem sieveRadicalInterval_zero_right (start : ℕ) :
    sieveRadicalInterval start 0 = [] := by
  rw [← List.length_eq_zero_iff, sieveRadicalInterval_length]

private lemma getElem_sieveRadicalStride (start length : ℕ) {p e : ℕ} (hp : p.Prime)
    (xs : List ℕ) (hxs : xs.length = length) (i : ℕ) (hi : i < length) :
    (sieveRadicalStride start length p e xs)[i]'(by
        rw [sieveRadicalStride_length, hxs]; exact hi) =
      if p ^ e ∣ start + i then xs[i]'(hxs ▸ hi) / p else xs[i]'(hxs ▸ hi) := by
  have hstride : 0 < p ^ e := pow_pos hp.pos e
  have hico : start + i ∈ Finset.Ico start (start + length) :=
    Finset.mem_Ico.mpr ⟨Nat.le_add_right start i, by omega⟩
  by_cases hshift : firstMultipleOffset start (p ^ e) < length
  · simp only [sieveRadicalStride, hshift, ↓reduceIte]
    rw [getElem_foldl_modify p (firstMultipleOffset start (p ^ e)) (p ^ e) hstride _ xs i
      (hxs ▸ hi)]
    by_cases hdvd : p ^ e ∣ start + i
    · have hex : ∃ k < (length - 1 - firstMultipleOffset start (p ^ e)) / (p ^ e) + 1,
          i = firstMultipleOffset start (p ^ e) + k * p ^ e := by
        obtain ⟨k, hklt, _⟩ := (mem_Ico_and_dvd_iff hstride).mp ⟨hico, hdvd⟩
        exact ⟨k, Nat.lt_succ_of_le ((add_mul_lt_iff_le_div hstride).mp hklt).2, by omega⟩
      simp only [hdvd, hex, ↓reduceIte]
    · have hno : ¬ ∃ k < (length - 1 - firstMultipleOffset start (p ^ e)) / (p ^ e) + 1,
          i = firstMultipleOffset start (p ^ e) + k * p ^ e := by
        rintro ⟨k, hk, _⟩
        have hklt := (add_mul_lt_iff_le_div hstride).mpr ⟨hshift, Nat.lt_succ_iff.mp hk⟩
        exact hdvd ((mem_Ico_and_dvd_iff hstride).mpr ⟨k, hklt, by omega⟩).2
      simp only [hdvd, hno, ↓reduceIte]
  · simp only [sieveRadicalStride, hshift, ↓reduceIte]
    by_cases hdvd : p ^ e ∣ start + i
    · obtain ⟨k, hklt, _⟩ := (mem_Ico_and_dvd_iff hstride).mp ⟨hico, hdvd⟩
      exact False.elim (hshift (lt_of_le_of_lt (Nat.le_add_right _ _) hklt))
    · simp only [hdvd, ↓reduceIte]

private lemma getElem_foldl_sieveRadicalStride (start length : ℕ) {p : ℕ} (hp : p.Prime)
    (es xs : List ℕ) (hxs : xs.length = length) (i : ℕ) (hi : i < length) :
    (es.foldl (fun ys e ↦ sieveRadicalStride start length p e ys) xs)[i]'(by
        rw [length_foldl_sieveRadicalStride, hxs]; exact hi) =
      es.foldl (fun acc e ↦ if p ^ e ∣ start + i then acc / p else acc) (xs[i]'(hxs ▸ hi)) := by
  induction es generalizing xs with
  | nil => rfl
  | cons e es ih =>
    have hlen' : (sieveRadicalStride start length p e xs).length = length := by
      rw [sieveRadicalStride_length, hxs]
    simp only [List.foldl_cons]
    rw [ih _ hlen', getElem_sieveRadicalStride start length hp xs hxs i hi]

private lemma foldl_div_range' (p n : ℕ) :
    ∀ (m x : ℕ),
      (List.range' 2 m).foldl (fun acc e ↦ if p ^ e ∣ n then acc / p else acc) x =
        x / p ^ ((List.range' 2 m).countP (fun e ↦ decide (p ^ e ∣ n)))
  | 0, _ => by simp
  | m + 1, x => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.countP_append, List.countP_cons, List.countP_nil, foldl_div_range' p n m x]
    by_cases h : p ^ (2 + m) ∣ n
    · simp only [Nat.one_mul, h, ↓reduceIte, decide_true, zero_add]
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · simp [h]

private lemma countP_range'_pow_dvd {p n bound : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hnB : n ≤ bound) :
    (List.range' 2 (Nat.log p bound - 1)).countP (fun e ↦ decide (p ^ e ∣ n)) =
      n.factorization p - 1 := by
  have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p (by omega)).trans hnB)
  have hset :
      ((List.range' 2 (Nat.log p bound - 1)).filter (fun e ↦ decide (p ^ e ∣ n))).toFinset =
        Finset.Icc 2 (n.factorization p) := by
    ext e; simp only [List.mem_toFinset, List.mem_filter, List.mem_range', decide_eq_true_eq,
      Finset.mem_Icc]
    exact ⟨fun ⟨⟨_, _, _⟩, hd⟩ ↦
        ⟨by omega, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hd⟩,
      fun ⟨_, hf⟩ ↦ ⟨⟨e - 2, by omega, by omega⟩,
        (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mpr hf⟩⟩
  have hnodup := (List.nodup_range' (s := 2) (n := Nat.log p bound - 1) (step := 1)).filter
    (fun e ↦ decide (p ^ e ∣ n))
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup, hset, Nat.card_Icc]; omega

private lemma getElem_foldl_sievePrimes (start length bound : ℕ) (hn0 : 1 ≤ start)
    (hbound : start + length - 1 ≤ bound) :
    ∀ (ps xs : List ℕ), (∀ p ∈ ps, p.Prime) → ∀ (hxs : xs.length = length) (i : ℕ)
      (hi : i < length),
      (ps.foldl (fun zs p ↦
        (List.range' 2 (Nat.log p bound - 1)).foldl
          (fun ys e ↦ sieveRadicalStride start length p e ys) zs) xs)[i]'(by
            rw [length_foldl_sievePrimes, hxs]; exact hi) =
        xs[i]'(hxs ▸ hi) / (ps.map fun p ↦ p ^ ((start + i).factorization p - 1)).prod
  | [], _, _, _, _, _ => by simp
  | p :: ps, xs, hps, hxs, i, hi => by
    have hp := hps p (by simp)
    have hstep_len : ((List.range' 2 (Nat.log p bound - 1)).foldl
        (fun ys e ↦ sieveRadicalStride start length p e ys) xs).length = length := by
      rw [length_foldl_sieveRadicalStride, hxs]
    simp only [List.foldl_cons]
    rw [getElem_foldl_sievePrimes start length bound hn0 hbound ps _
        (fun q hq ↦ hps q (by simp [hq])) hstep_len i hi,
      getElem_foldl_sieveRadicalStride start length hp _ xs hxs i hi,
      foldl_div_range', countP_range'_pow_dvd hp (by omega) (by omega),
      Nat.div_div_eq_div_mul, List.map_cons, List.prod_cons]

/-- Correctness of the interval radical sieve: for `1 ≤ start`, every index `i < length` of
`PaperLib.Nat.sieveRadicalInterval start length` equals `radical (start + i)`. -/
theorem sieveRadicalInterval_getElem_eq_radical {start length : ℕ} (hstart : 1 ≤ start) :
    ∀ i (hi : i < length),
      (sieveRadicalInterval start length)[i]'(by rw [sieveRadicalInterval_length]; exact hi) =
        radical (start + i) := by
  intro i hi
  set bound := start + length - 1
  set ps := (List.range (Nat.sqrt bound + 1)).filter Nat.Prime
  have hps : ∀ p ∈ ps, p.Prime := fun p hp ↦ of_decide_eq_true (List.mem_filter.mp hp).2
  have hinit_len : ((List.range length).map (start + ·)).length = length := by simp
  simp only [sieveRadicalInterval]
  rw [getElem_foldl_sievePrimes start length bound hstart le_rfl ps _ hps hinit_len i hi]
  simp only [List.getElem_map, List.getElem_range]
  set n := start + i
  have hn1 : 1 ≤ n := by omega
  have hnB : n ≤ bound := by omega
  have hprod_eq : (ps.map fun p ↦ p ^ (n.factorization p - 1)).prod =
      ∏ p ∈ Nat.primesLE (Nat.sqrt bound), p ^ (n.factorization p - 1) := by
    rw [← List.prod_toFinset _ ((List.nodup_range).filter _)]
    congr 1; ext p; simp [Nat.primesLE_eq_filter_range]
  have hprimes_eq : ∏ p ∈ Nat.primesLE (Nat.sqrt bound), p ^ (n.factorization p - 1) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
    refine Finset.prod_bij_ne_one (fun p _ _ ↦ p) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ (fun _ _ _ ↦ rfl)
    · intro p hp hne
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,
        Nat.dvd_of_factorization_pos fun h0 ↦ hne (by simp [h0]), Nat.ne_of_gt hn1⟩
    · intro p hp hne
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hexp : 2 ≤ n.factorization p := by
        by_contra! hle1; apply hne; simp [show n.factorization p - 1 = 0 by omega]
      have hsq := Nat.le_of_dvd hn1
        ((hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn1)).mpr hexp)
      exact ⟨p, Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (hsq.trans hnB), hp_prime⟩, hne, rfl⟩
  have hn_factor : radical n * ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) = n := by
    rw [Nat.radical_eq_prod_primeFactors, ← Finset.prod_mul_distrib]
    calc
      ∏ p ∈ n.primeFactors, p * p ^ (n.factorization p - 1)
          = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization
          (Nat.ne_of_gt hn1)).mp (Nat.dvd_of_mem_primeFactors hp)
        rw [← pow_succ', Nat.sub_add_cancel hp_pos]
      _ = n := (Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hn1)).symm
  have hD_pos : 0 < ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.pos_of_mem_primeFactors hp) _
  rw [hprod_eq, hprimes_eq]; nth_rw 1 [← hn_factor]; rw [Nat.mul_div_cancel _ hD_pos]

end RadicalSieveAlgorithms

/-! ### Prime-Power Disjointness, `2`-Adic Reduction, and Multi-Word Splitting -/

section Optimizations

/-- Disjointness of square-prime hits below `p ^ 4`: if `p < q` are primes and `1 ≤ n < p ^ 4`,
then `p ^ 2` and `q ^ 2` cannot both divide `n`. -/
theorem not_sq_dvd_both_of_lt_pow_four {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 1 ≤ n) (hlt : n < p ^ 4) : ¬ (p ^ 2 ∣ n ∧ q ^ 2 ∣ n) := by
  rintro ⟨hp2, hq2⟩
  have hcop : (p ^ 2).Coprime (q ^ 2) := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow 2 2
  have hmul_le := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hp2 hq2)
  have hp4_le : p ^ 4 ≤ p ^ 2 * q ^ 2 :=
    (show p ^ 4 = p ^ 2 * p ^ 2 by ring).le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq.le 2))
  omega

/-- No prime power `p ^ e` with `e ≥ 3` can divide a positive integer `n < p ^ 3`. -/
theorem not_pow_dvd_of_lt_pow_three {p e n : ℕ} (hp : p.Prime) (he : 3 ≤ e) (hn : 1 ≤ n)
    (hlt : n < p ^ 3) : ¬ (p ^ e ∣ n) := by
  intro hdvd
  have hle : p ^ 3 ≤ n := (Nat.pow_le_pow_right hp.pos he).trans (Nat.le_of_dvd hn hdvd)
  omega

/-- `2 ^ (n.factorization 2 - 1)` divides `n`. -/
theorem two_pow_pred_dvd (n : ℕ) : 2 ^ (n.factorization 2 - 1) ∣ n :=
  (Nat.pow_dvd_pow 2 (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd n 2)

/-- For `1 ≤ n`, `4 ∣ n` if and only if `2 ≤ n.factorization 2`. -/
theorem four_dvd_iff_two_le_factorization_two {n : ℕ} (hn : 1 ≤ n) :
    4 ∣ n ↔ 2 ≤ n.factorization 2 := by
  simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num] using
    Nat.prime_two.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)

/-- Dividing `n ≥ 1` by `2 ^ (n.factorization 2 - 1)` truncates the `2`-adic valuation to
`min (n.factorization 2) 1` and preserves `n.factorization p` at every prime `p ≠ 2`. -/
theorem factorization_div_two_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    (n / 2 ^ (n.factorization 2 - 1)).factorization 2 = min (n.factorization 2) 1 ∧
      ∀ p : ℕ, p ≠ 2 →
        (n / 2 ^ (n.factorization 2 - 1)).factorization p = n.factorization p := by
  have hdvd := two_pow_pred_dvd n
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd hn hdvd) (pow_pos (by decide) _)
  have hmul : (n / 2 ^ (n.factorization 2 - 1) * 2 ^ (n.factorization 2 - 1)).factorization =
      n.factorization := by rw [Nat.div_mul_cancel hdvd]
  rw [Nat.factorization_mul hdiv_pos.ne' (pow_ne_zero _ (by decide)),
    Nat.prime_two.factorization_pow] at hmul
  have hfac := eq_tsub_of_add_eq hmul
  exact ⟨by simp only [hfac, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega,
    fun p hp ↦ by simp [hfac, hp.symm]⟩

/-- If `¬ 4 ∣ n`, then `2`-adic trailing-zero reduction leaves `n` unchanged. -/
theorem div_two_pow_pred_eq_self_of_not_four_dvd {n : ℕ} (h : ¬ 4 ∣ n) :
    n / 2 ^ (n.factorization 2 - 1) = n := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h (dvd_zero 4))
  have hle : n.factorization 2 ≤ 1 := by
    contrapose! h; exact (four_dvd_iff_two_le_factorization_two hn1).mpr h
  simp [show n.factorization 2 - 1 = 0 by omega]

/-- Odd integers are left unchanged by `2`-adic trailing-zero reduction. -/
theorem div_two_pow_pred_eq_self_of_odd {n : ℕ} (hn : Odd n) :
    n / 2 ^ (n.factorization 2 - 1) = n :=
  div_two_pow_pred_eq_self_of_not_four_dvd fun h4 ↦
    hn.not_two_dvd_nat ((by decide : 2 ∣ 4).trans h4)

/-- Integers congruent to `2 (mod 4)` are left unchanged by `2`-adic trailing-zero reduction. -/
theorem div_two_pow_pred_eq_self_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    n / 2 ^ (n.factorization 2 - 1) = n :=
  div_two_pow_pred_eq_self_of_not_four_dvd fun h4 ↦ by omega

/-- After `2`-adic trailing-zero reduction, the result is no longer divisible by `4`. -/
theorem not_four_dvd_div_two_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    ¬ 4 ∣ (n / 2 ^ (n.factorization 2 - 1)) := by
  have hpos := Nat.div_pos (Nat.le_of_dvd hn (two_pow_pred_dvd n)) (pow_pos (by decide) _)
  rw [four_dvd_iff_two_le_factorization_two hpos, (factorization_div_two_pow_pred hn).1]; omega

/-- `2`-adic trailing-zero reduction preserves `radical n` for every `n ≥ 1`. -/
theorem radical_div_two_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    radical (n / 2 ^ (n.factorization 2 - 1)) = radical n := by
  have hpos := Nat.div_pos (Nat.le_of_dvd hn (two_pow_pred_dvd n)) (pow_pos (by decide) _)
  rw [radical_eq_iff_forall_prime_dvd hpos hn]
  intro p hp
  have ⟨h2, hne⟩ := factorization_div_two_pow_pred hn
  rw [hp.dvd_iff_one_le_factorization hpos.ne', hp.dvd_iff_one_le_factorization (Nat.ne_of_gt hn)]
  by_cases hp2 : p = 2
  · subst hp2; rw [h2]; omega
  · rw [hne p hp2]

/-- Multi-word modular reduction: reduces `a₁ * B + a₀ (mod p)` limbwise. -/
theorem mul_add_mod_eq (a₁ B a₀ p : ℕ) :
    (a₁ * B + a₀) % p = ((a₁ % p) * (B % p) + a₀ % p) % p := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_add_mod]

end Optimizations

/-! ### Telescoping Sum, Prime-Power Reciprocal Bounds, and Sieve Complexity -/

section ComplexityBounds

private lemma sum_inv_mul_pred_ge_two {K : ℕ} (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Ico 2 (K + 1), (1 : ℝ) / ((k : ℝ) * (k - 1)) = 1 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => rw [show Finset.Ico 2 (2 + 1) = {2} by decide, Finset.sum_singleton]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1), ih]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [add_sub_cancel_right]; field_simp; ring

/-- Exact telescoping identity $\sum_{k=2}^{K} \frac{1}{k(k - 1)} = 1 - \frac{1}{K}$ for
$K \ge 2$ (and $0$ for $K \le 1$). -/
theorem sum_inv_mul_pred_eq (K : ℕ) :
    ∑ k ∈ Finset.Ico 2 (K + 1), (1 : ℝ) / ((k : ℝ) * (k - 1)) =
      if K ≤ 1 then 0 else 1 - 1 / (K : ℝ) := by
  split_ifs with hK
  · simp [Finset.Ico_eq_empty_of_le (by omega : K + 1 ≤ 2)]
  · exact sum_inv_mul_pred_ge_two (by omega)

private lemma sum_Icc_two_inv_pow_lt {p : ℕ} (hp : 2 ≤ p) (E : ℕ) :
    ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e < (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hE : E ≤ 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · let r : ℝ := (p : ℝ)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hp_pos
    have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hIcc : Finset.Icc 2 E = (Finset.range (E - 1)).image (· + 2) := by
      ext e; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨e - 2, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    have hreindex : ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e =
        r ^ 2 * ∑ j ∈ Finset.range (E - 1), r ^ j := by
      rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [r, pow_add, mul_comm]
    rw [hreindex, geom_sum_eq hr_lt.ne]
    have hdiv_lt : (r ^ (E - 1) - 1) / (r - 1) < 1 / (1 - r) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_lt_div_of_pos_right (sub_lt_self 1 (pow_pos hr_pos _)) (sub_pos.mpr hr_lt)
    calc
      r ^ 2 * ((r ^ (E - 1) - 1) / (r - 1))
          < r ^ 2 * (1 / (1 - r)) := mul_lt_mul_of_pos_left hdiv_lt (pow_pos hr_pos 2)
      _ = (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by dsimp only [r]; field_simp

/-- Strict sub-unit upper bound on the finite prime-power reciprocal sum:
$\sum_{p \le K} \sum_{e=2}^{E} p^{-e} < 1$ for all $K, E \in \mathbb{N}$. -/
theorem sum_prime_pow_inv_lt_one (K E : ℕ) :
    ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e < 1 := by
  by_cases hK : K ≤ 1
  · have hempty : (Finset.range (K + 1)).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp hp_prime
      have := Finset.mem_range.mp hp; have := hp_prime.two_le; omega
    simp [hempty]
  · have hne : ((Finset.range (K + 1)).filter Nat.Prime).Nonempty :=
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
    have hlt_sum := Finset.sum_lt_sum_of_nonempty hne fun p hp ↦
      sum_Icc_two_inv_pow_lt (Finset.mem_filter.mp hp).2.two_le E
    have hsub : (Finset.range (K + 1)).filter Nat.Prime ⊆ Finset.Ico 2 (K + 1) := fun p hp ↦
      Finset.mem_Ico.mpr
        ⟨(Finset.mem_filter.mp hp).2.two_le, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩
    have hle_ico :
        ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
          ∑ k ∈ Finset.Ico 2 (K + 1), (1 : ℝ) / ((k : ℝ) * (k - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg k) hk1)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    calc
      ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
          ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e
          < ∑ k ∈ Finset.Ico 2 (K + 1), (1 : ℝ) / ((k : ℝ) * (k - 1)) := hlt_sum.trans_le hle_ico
      _ = 1 - 1 / (K : ℝ) := sum_inv_mul_pred_ge_two (by omega)
      _ < 1 := sub_lt_self 1 (one_div_pos.mpr hK_pos)

private lemma hasSum_zeta_two_shifted :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr hasSum_zeta_two

/-- Strict comparison against $\zeta(2) = \sum_{n=0}^{\infty} (n + 1)^{-2}$. -/
theorem sum_prime_pow_inv_lt_zeta_two (K E : ℕ) :
    ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e <
        ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2 := by
  have h1_lt : (1 : ℝ) < ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ 2 := by
    have hpart := hasSum_zeta_two_shifted.summable.sum_le_tsum (Finset.range 2)
      fun _ _ ↦ by positivity
    have hval : ∑ n ∈ Finset.range 2, (1 : ℝ) / (n + 1 : ℝ) ^ 2 = 5 / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    linarith
  exact (sum_prime_pow_inv_lt_one K E).trans h1_lt

/-- Strict comparison against $\pi^2 / 6$. -/
theorem sum_prime_pow_inv_lt_pi_sq_div_six (K E : ℕ) :
    ∑ p ∈ (Finset.range (K + 1)).filter Nat.Prime,
      ∑ e ∈ Finset.Icc 2 E, (1 : ℝ) / (p : ℝ) ^ e < Real.pi ^ 2 / 6 := by
  simpa only [hasSum_zeta_two_shifted.tsum_eq] using sum_prime_pow_inv_lt_zeta_two K E

/-- Exact number of division operations performed by
`PaperLib.Nat.sieveRadicalInterval start length`. -/
def sieveRadicalDivCount (start length : ℕ) : ℕ :=
  let bound := start + length - 1
  ∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
    ∑ e ∈ Finset.Icc 2 (Nat.log p bound),
      let shift := firstMultipleOffset start (p ^ e)
      if shift < length then (length - 1 - shift) / p ^ e + 1 else 0

/-- Explicit definition of `PaperLib.Nat.sieveRadicalDivCount`. -/
theorem sieveRadicalDivCount_def (start length : ℕ) :
    sieveRadicalDivCount start length =
      let bound := start + length - 1
      ∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 2 (Nat.log p bound),
          let shift := firstMultipleOffset start (p ^ e)
          if shift < length then (length - 1 - shift) / p ^ e + 1 else 0 := by rfl

@[simp, grind =]
theorem sieveRadicalDivCount_zero_right (start : ℕ) : sieveRadicalDivCount start 0 = 0 := by
  simp [sieveRadicalDivCount_def]

/-- `PaperLib.Nat.sieveRadicalDivCount` equals the sum over primes `p ≤ √bound` and
`2 ≤ e ≤ log p bound` of the exact number of multiples of `p ^ e` in `[start, start + length)`. -/
theorem sieveRadicalDivCount_eq_sum_card_filter (start length : ℕ) :
    sieveRadicalDivCount start length =
      let bound := start + length - 1
      ∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 2 (Nat.log p bound),
          ((Finset.Ico start (start + length)).filter (p ^ e ∣ ·)).card := by
  rw [sieveRadicalDivCount_def]; dsimp only
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  have hpe_pos : 0 < p ^ e := pow_pos (Finset.mem_filter.mp hp).2.pos e
  set shift := firstMultipleOffset start (p ^ e)
  split_ifs with hshift
  · have himg : (Finset.Ico start (start + length)).filter (p ^ e ∣ ·) =
        (Finset.range ((length - 1 - shift) / p ^ e + 1)).image
          (fun k ↦ start + shift + k * p ^ e) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      rw [mem_Ico_and_dvd_iff hpe_pos]
      exact ⟨fun ⟨k, hklt, hx⟩ ↦
          ⟨k, Nat.lt_succ_of_le ((add_mul_lt_iff_le_div hpe_pos).mp hklt).2, hx.symm⟩,
        fun ⟨k, hk, hx⟩ ↦
          ⟨k, (add_mul_lt_iff_le_div hpe_pos).mpr ⟨hshift, Nat.lt_succ_iff.mp hk⟩, hx.symm⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦
        Nat.eq_of_mul_eq_mul_right hpe_pos (by omega)), Finset.card_range]
  · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hmx
    obtain ⟨k, hklt, _⟩ := (mem_Ico_and_dvd_iff hpe_pos).mp ⟨hx, hmx⟩
    exact hshift (lt_of_le_of_lt (Nat.le_add_right _ _) hklt)

/-- Linear-plus-loop upper bound on `PaperLib.Nat.sieveRadicalDivCount start length`: at most
`length + ∑_{p ≤ √bound} (Nat.log p bound - 1)`. -/
theorem sieveRadicalDivCount_le (start length : ℕ) :
    sieveRadicalDivCount start length ≤
      length + ∑ p ∈ (Finset.range (Nat.sqrt (start + length - 1) + 1)).filter Nat.Prime,
        (Nat.log p (start + length - 1) - 1) := by
  set bound := start + length - 1
  have hsplit :
      sieveRadicalDivCount start length ≤
        (∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
          ∑ e ∈ Finset.Icc 2 (Nat.log p bound), length / p ^ e) +
        ∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
          (Nat.log p bound - 1) := by
    rw [sieveRadicalDivCount_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hinner : ∑ e ∈ Finset.Icc 2 (Nat.log p bound),
          (let shift := firstMultipleOffset start (p ^ e)
            if shift < length then (length - 1 - shift) / p ^ e + 1 else 0) ≤
        ∑ e ∈ Finset.Icc 2 (Nat.log p bound), (length / p ^ e + 1) := by
      refine Finset.sum_le_sum fun e _ ↦ ?_; dsimp only
      split_ifs
      · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
      · exact Nat.zero_le _
    refine hinner.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      show Nat.log p bound + 1 - 2 = Nat.log p bound - 1 by omega]
  have hdiv_le :
      (∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 2 (Nat.log p bound), length / p ^ e) ≤ length := by
    suffices hreal : ((∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
        ∑ e ∈ Finset.Icc 2 (Nat.log p bound), length / p ^ e : ℕ) : ℝ) ≤ (length : ℝ) by
      exact_mod_cast hreal
    have hcast_le :
        ((∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
          ∑ e ∈ Finset.Icc 2 (Nat.log p bound), length / p ^ e : ℕ) : ℝ) ≤
          (length : ℝ) * ∑ p ∈ (Finset.range (Nat.sqrt bound + 1)).filter Nat.Prime,
            ∑ e ∈ Finset.Icc 2 bound, (1 : ℝ) / (p : ℝ) ^ e := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_; rw [Finset.mul_sum]
      have hsub_e : Finset.Icc 2 (Nat.log p bound) ⊆ Finset.Icc 2 bound := fun e he ↦
        Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp he).1, (Finset.mem_Icc.mp he).2.trans (Nat.log_le_self p bound)⟩
      have hterm_le : ∑ e ∈ Finset.Icc 2 (Nat.log p bound), ((length / p ^ e : ℕ) : ℝ) ≤
          ∑ e ∈ Finset.Icc 2 (Nat.log p bound), (length : ℝ) * ((1 : ℝ) / (p : ℝ) ^ e) :=
        Finset.sum_le_sum fun e _ ↦ (Nat.cast_div_le).trans_eq (by push_cast; ring)
      exact hterm_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ ↦ by positivity)
    exact hcast_le.trans
      (mul_le_of_le_one_right (Nat.cast_nonneg length)
        (sum_prime_pow_inv_lt_one (Nat.sqrt bound) bound).le)
  exact hsplit.trans (Nat.add_le_add_right hdiv_le _)

/-- For `4 ≤ S`, the number of primes up to `√S` is a lower bound for the total number of
inner prime-power exponent-loop iterations `∑_{p ≤ √S} (Nat.log p S - 1)`. -/
theorem primeCounting_sqrt_le_sieveLoops {S : ℕ} (hS : 4 ≤ S) :
    Nat.primeCounting (Nat.sqrt S) ≤
      ∑ p ∈ (Finset.range (Nat.sqrt S + 1)).filter Nat.Prime, (Nat.log p S - 1) := by
  have h2_mem : 2 ∈ (Finset.range (Nat.sqrt S + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr hS)), Nat.prime_two⟩
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, Finset.card_eq_sum_ones,
    ← Finset.add_sum_erase _ _ h2_mem, ← Finset.add_sum_erase _ _ h2_mem]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun p hp ↦ ?_)
  · have hlog2 := Nat.le_log_of_pow_le Nat.one_lt_two (show 2 ^ 2 ≤ S by omega); omega
  · have hp_mem := Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)
    have hlog := Nat.le_log_of_pow_le hp_mem.2.one_lt
      ((Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_mem.1)) 2).trans
        (Nat.sqrt_le' S))
    omega

end ComplexityBounds

end PaperLib.Nat
