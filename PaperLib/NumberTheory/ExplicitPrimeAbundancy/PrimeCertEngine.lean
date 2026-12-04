module

public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`Nat` Primorial Modular-Inverse Prime Certificate Engine

This module provides a (under standard Lean axioms) kernel-verifiable prime certification engine for
primes up to
`877^2 - 1 = 769128` using the primorial `primorial863 = ∏_{p ≤ 863} p`. Any candidate `q` in
`(863, 877^2)` coprime to `primorial863` is prime; coprimality of a batch product `M` is
certified in one GMP multiplication and remainder via a precomputed modular inverse `u`
satisfying `(u * M) % primorial863 = 1`.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

/-! ### 1. Multi-limb integer constructor and `primorial863` -/

/-- Reconstructs a natural number from five base-`10 ^ 75` limbs (most-significant first). -/
def bigNat5 (a4 a3 a2 a1 a0 : ℕ) : ℕ :=
  (((a4 * 10 ^ 75 + a3) * 10 ^ 75 + a2) * 10 ^ 75 + a1) * 10 ^ 75 + a0

/-- Five blocks of 30 primes partitioning all 150 primes up to `863`. -/
def smallPrimesBlocks : List (List ℕ) :=
  [[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113],
   [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281],
   [283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463],
   [467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
    599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659],
   [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
    797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]]

/-- The 150 primes up to `863`. -/
def smallPrimes : List ℕ :=
  smallPrimesBlocks.flatten

/-- Number of primes in `smallPrimes` that are `≤ m`, evaluated block-by-block for low depth. -/
def smallPrimesCount (m : ℕ) : ℕ :=
  (smallPrimesBlocks.map (fun l ↦ (l.filter (· ≤ m)).length)).sum

/-- The primorial `∏_{p ≤ 863, p prime} p` (362 digits). -/
def primorial863 : ℕ :=
  bigNat5
    64727760444696869327356262173332069296794997878059775294531545
    224069262035627514157021036248727312907391583027586384787638010120014791853
    884159885279757108688900117388240170662109471830215312607019519181001085017
    860303682461265538530471552259609648478688137893546325349699378594307518434
    401199342207086253794155107313022934822862053013778470993217559803389936430

/-- Fast trial-division primality test exact for all `n < 31 ^ 2 = 961` (hence all `n < 877`). -/
def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
  (n == 2 || n % 2 != 0) && (n == 3 || n % 3 != 0) &&
  (n == 5 || n % 5 != 0) && (n == 7 || n % 7 != 0) &&
  (n == 11 || n % 11 != 0) && (n == 13 || n % 13 != 0) &&
  (n == 17 || n % 17 != 0) && (n == 19 || n % 19 != 0) &&
  (n == 23 || n % 23 != 0) && (n == 29 || n % 29 != 0)

/-- Binary-tree range checker of recursion depth at most `fuel`. -/
def checkRange : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, hi, _ => decide (hi ≤ lo)
  | k + 1, lo, hi, f =>
    if hi ≤ lo then true
    else if lo + 1 == hi then f lo
    else
      let mid := (lo + hi) / 2
      checkRange k lo mid f && checkRange k mid hi f

private theorem checkRange_sound :
    ∀ (fuel lo hi : ℕ) (f : ℕ → Bool),
      checkRange fuel lo hi f = true → ∀ n, lo ≤ n → n < hi → f n = true
  | 0, lo, hi, _, h, n, h1, h2 => by
      simp only [checkRange, decide_eq_true_eq] at h; omega
  | k + 1, lo, hi, f, h, n, h1, h2 => by
      simp only [checkRange] at h
      split_ifs at h with hle heq
      · omega
      · have hne : lo + 1 = hi := by simpa using heq
        have : n = lo := by omega
        subst this; exact h
      · simp only [Bool.and_eq_true] at h
        by_cases hlt : n < (lo + hi) / 2
        · exact checkRange_sound k lo ((lo + hi) / 2) f h.1 n h1 hlt
        · exact checkRange_sound k ((lo + hi) / 2) hi f h.2 n (by omega) h2

private def isSmallPrime30 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
    p == 13 || p == 17 || p == 19 || p == 23 || p == 29

private def checkSmallPrime30Fn (n : ℕ) : Bool :=
  !(decide (2 ≤ n) && (n == 2 || n % 2 != 0) &&
    (decide (n ≤ 3) || n % 3 != 0) && (decide (n ≤ 5) || n % 5 != 0)) ||
    isSmallPrime30 n

private theorem check_small_prime30 :
    checkRange 6 0 31 checkSmallPrime30Fn = true := rfl

private theorem prime_le_30_cases {p : ℕ} (hp : p.Prime) (hp30 : p ≤ 30) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨
      p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
  have hchk := checkRange_sound 6 0 31 checkSmallPrime30Fn check_small_prime30 p
    (Nat.zero_le p) (by omega)
  have h2 := hp.two_le
  have hne : ∀ d : ℕ, 1 < d → d < p → p % d ≠ 0 := fun d hd1 hdp h0 ↦ by
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2c : p = 2 ∨ p % 2 ≠ 0 :=
    if h2p : 2 < p then Or.inr (hne 2 (by omega) h2p) else Or.inl (by omega)
  have h3c : p ≤ 3 ∨ p % 3 ≠ 0 :=
    if h3p : 3 < p then Or.inr (hne 3 (by omega) h3p) else Or.inl (by omega)
  have h5c : p ≤ 5 ∨ p % 5 ≠ 0 :=
    if h5p : 5 < p then Or.inr (hne 5 (by omega) h5p) else Or.inl (by omega)
  simp only [checkSmallPrime30Fn, isSmallPrime30, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, or_assoc] at hchk
  rcases hchk with h | h | h | h | h
  · omega
  · rcases h2c with h2' | h2' <;> omega
  · rcases h3c with h3' | h3' <;> omega
  · rcases h5c with h5' | h5' <;> omega
  · exact h

theorem isPrimeSmall_iff {n : ℕ} (hn : n < 877) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, decide_eq_true_eq] at h
    rcases h with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, c2⟩, c3⟩, c5⟩, c7⟩, c11⟩, c13⟩, c17⟩, c19⟩,
        c23⟩, c29⟩
    by_contra hnp
    have hne1 : n ≠ 1 := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hlt : p < n :=
      lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun heq ↦ hnp (heq ▸ hp))
    have hsq : p * p ≤ n := by
      have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      simpa [sq] using this
    have hp30 : p ≤ 30 := by nlinarith
    have hmod : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rcases prime_le_30_cases hp hp30 with
      h | h | h | h | h | h | h | h | h | h <;> (rw [h] at hlt hmod; omega)
  · intro hp
    have h2 : 2 ≤ n := hp.two_le
    have hchk : ∀ d : ℕ, d.Prime → n = d ∨ n % d ≠ 0 := by
      intro d hd
      by_cases h0 : n % d = 0
      · left
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
        · exact absurd h1 hd.ne_one
        · exact hself.symm
      · exact Or.inr h0
    simp only [isPrimeSmall, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2,
      hchk 2 (by decide)⟩, hchk 3 (by decide)⟩, hchk 5 (by decide)⟩, hchk 7 (by decide)⟩,
      hchk 11 (by decide)⟩, hchk 13 (by decide)⟩, hchk 17 (by decide)⟩,
      hchk 19 (by decide)⟩, hchk 23 (by decide)⟩, hchk 29 (by decide)⟩

private theorem primorial863_dvd_check :
    checkRange 11 0 877 (fun n ↦ !isPrimeSmall n || (primorial863 % n == 0)) = true := rfl

/-- Every prime `< 877` divides `primorial863`. -/
theorem prime_dvd_primorial863 {p : ℕ} (hp : p.Prime) (hp_lt : p < 877) :
    p ∣ primorial863 := by
  have h := checkRange_sound 11 0 877 _ primorial863_dvd_check p (Nat.zero_le p) hp_lt
  have hsm : isPrimeSmall p = true := (isPrimeSmall_iff hp_lt).mpr hp
  simp only [hsm, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact Nat.dvd_of_mod_eq_zero h

/-- Any integer in `(863, 877 ^ 2)` coprime to `primorial863` is prime. -/
theorem prime_of_coprime_primorial863 {q : ℕ} (hlo : 863 < q) (hhi : q < 877 * 877)
    (hcop : Nat.Coprime q primorial863) : q.Prime := by
  by_contra hnp
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd_q : p ∣ q := Nat.minFac_dvd q
  have hsq : p * p ≤ q := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
    simpa [sq] using this
  have hp_lt : p < 877 := by nlinarith
  have hdvd_P : p ∣ primorial863 := prime_dvd_primorial863 hp hp_lt
  have hdvd_one : p ∣ 1 := by
    have := Nat.dvd_gcd hdvd_q hdvd_P
    rwa [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one hdvd_one

/-- Modular-inverse coprimality certificate for `primorial863`. -/
theorem coprime_of_mul_mod_primorial863 {a u : ℕ} (h : (u * a) % primorial863 = 1) :
    Nat.Coprime a primorial863 := by
  rw [Nat.Coprime]
  set d := Nat.gcd a primorial863
  have hda : d ∣ a := Nat.gcd_dvd_left a primorial863
  have hdP : d ∣ primorial863 := Nat.gcd_dvd_right a primorial863
  have hd_ua : d ∣ u * a := dvd_mul_of_dvd_right hda u
  have hd_mul : d ∣ primorial863 * (u * a / primorial863) := dvd_mul_of_dvd_left hdP _
  have hdiv := Nat.div_add_mod (u * a) primorial863
  rw [h] at hdiv
  have hd1 : d ∣ 1 := (Nat.dvd_add_right hd_mul).mp (hdiv.symm ▸ hd_ua)
  exact Nat.eq_one_of_dvd_one hd1

/-! ### 2. Small primes up to `863` -/

/-- Checks that a list is strictly increasing and consists of small primes `≤ 863`. -/
def checkSmallSorted (prev : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
      decide (prev < p) && decide (p ≤ 863) && isPrimeSmall p && checkSmallSorted p rest

private theorem checkSmallSorted_sound :
    ∀ (prev : ℕ) (l : List ℕ), checkSmallSorted prev l = true →
      l.Pairwise (· < ·) ∧ ∀ p ∈ l, prev < p ∧ p ≤ 863 ∧ p.Prime
  | _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | prev, p :: rest, h => by
      simp only [checkSmallSorted, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hprev, hle⟩, hsm⟩, hrest⟩ := h
      have hp : p.Prime := (isPrimeSmall_iff (by omega)).mp hsm
      obtain ⟨hpw, hall⟩ := checkSmallSorted_sound p rest hrest
      refine ⟨List.pairwise_cons.mpr ⟨fun q hq ↦ (hall q hq).1, hpw⟩, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hprev, hle, hp⟩
      · obtain ⟨h1, h2, h3⟩ := hall q hq'
        exact ⟨hprev.trans h1, h2, h3⟩

private def checkSmallBlocks : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | prev, b :: rest =>
      checkSmallSorted prev b &&
      match b.getLast? with
      | none => checkSmallBlocks prev rest
      | some hi => b.all (fun p ↦ decide (p ≤ hi)) && checkSmallBlocks hi rest

private theorem checkSmallBlocks_sound :
    ∀ (prev : ℕ) (bs : List (List ℕ)), checkSmallBlocks prev bs = true →
      bs.flatten.Pairwise (· < ·) ∧ ∀ p ∈ bs.flatten, prev < p ∧ p ≤ 863 ∧ p.Prime
  | _, [], _ => ⟨List.Pairwise.nil, by simp⟩
  | prev, b :: rest, h => by
      simp only [checkSmallBlocks, Bool.and_eq_true] at h
      obtain ⟨hb, htail⟩ := h
      obtain ⟨hpwb, hallb⟩ := checkSmallSorted_sound prev b hb
      cases hlast : b.getLast? with
      | none =>
        have hbnil : b = [] := List.getLast?_eq_none_iff.mp hlast
        subst hbnil
        simp only [hlast] at htail
        simpa using checkSmallBlocks_sound prev rest htail
      | some hi =>
        simp only [hlast, Bool.and_eq_true] at htail
        obtain ⟨hle, hrest⟩ := htail
        obtain ⟨hpwr, hallr⟩ := checkSmallBlocks_sound hi rest hrest
        have hm1 : ∀ p ∈ b, p ≤ hi := fun p hp ↦ by
          simpa only [decide_eq_true_eq] using List.all_eq_true.mp hle p hp
        have hprev_le : prev ≤ hi := by
          have hmem : hi ∈ b := List.mem_of_getLast? hlast
          exact le_of_lt (hallb hi hmem).1
        refine ⟨List.pairwise_append.mpr ⟨hpwb, hpwr, fun x hx y hy ↦
          lt_of_le_of_lt (hm1 x hx) (hallr y hy).1⟩, ?_⟩
        intro p hp
        simp only [List.flatten_cons, List.mem_append] at hp
        rcases hp with hp1 | hp2
        · exact hallb p hp1
        · obtain ⟨a, c, d⟩ := hallr p hp2
          exact ⟨lt_of_le_of_lt hprev_le a, c, d⟩

private theorem smallPrimesBlocks_ok : checkSmallBlocks 0 smallPrimesBlocks = true := rfl

private theorem smallPrimes_spec :
    smallPrimes.Pairwise (· < ·) ∧ ∀ p ∈ smallPrimes, 0 < p ∧ p ≤ 863 ∧ p.Prime :=
  checkSmallBlocks_sound 0 smallPrimesBlocks smallPrimesBlocks_ok

private theorem primeCounting_eq_card_filter (m : ℕ) :
    m.primeCounting = (Finset.filter Nat.Prime (Finset.range (m + 1))).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Any strictly increasing list of primes in `(lo, hi]` certifies
`lo.primeCounting + l.length ≤ hi.primeCounting`. -/
theorem primeCounting_add_le_of_list {lo hi : ℕ} {l : List ℕ} (hle : lo ≤ hi)
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ p ∈ l, lo < p ∧ p ≤ hi ∧ p.Prime) :
    lo.primeCounting + l.length ≤ hi.primeCounting := by
  have hnodup : l.Nodup := hpw.imp (fun h ↦ ne_of_lt h)
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnodup
  rw [primeCounting_eq_card_filter lo, primeCounting_eq_card_filter hi, ← hcard]
  have hdisj : Disjoint (Finset.filter Nat.Prime (Finset.range (lo + 1))) l.toFinset := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range] at hp1
    rw [List.mem_toFinset] at hp2
    have := (hmem p hp2).1
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hp ⊢
  rcases hp with ⟨hr, hpr⟩ | hl
  · exact ⟨by omega, hpr⟩
  · obtain ⟨_, hhi, hpr⟩ := hmem p hl
    exact ⟨by omega, hpr⟩

/-- Every prefix count of `smallPrimes` is a valid lower bound on `m.primeCounting`. -/
theorem smallPrimes_filter_le_primeCounting (m : ℕ) :
    (smallPrimes.filter (· ≤ m)).length ≤ m.primeCounting := by
  obtain ⟨hpw, hall⟩ := smallPrimes_spec
  have h := primeCounting_add_le_of_list (lo := 0) (hi := m) (l := smallPrimes.filter (· ≤ m))
    (Nat.zero_le m) (hpw.filter _) (by
      intro p hp
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨h0, _, hpr⟩ := hall p hp.1
      exact ⟨h0, hp.2, hpr⟩)
  simpa using h

/-- Low-depth block count `smallPrimesCount m` equals `(smallPrimes.filter (· ≤ m)).length`. -/
theorem smallPrimesCount_eq_filter_length (m : ℕ) :
    smallPrimesCount m = (smallPrimes.filter (· ≤ m)).length := by
  simp only [smallPrimesCount, smallPrimes, List.filter_flatten, List.length_flatten,
    List.map_map, Function.comp_def]

/-- Block-wise small prime count is a lower bound on `m.primeCounting`. -/
theorem smallPrimesCount_le_primeCounting (m : ℕ) :
    smallPrimesCount m ≤ m.primeCounting := by
  rw [smallPrimesCount_eq_filter_length]
  exact smallPrimes_filter_le_primeCounting m

/-- Exact lower bound `150 ≤ (863 : ℕ).primeCounting`. -/
theorem primeCounting_863_ge : 150 ≤ (863 : ℕ).primeCounting := by
  have h := smallPrimesCount_le_primeCounting 863
  have heq : smallPrimesCount 863 = 150 := rfl
  omega

/-! ### 3. Packed prime leaves, batched segment evaluator, and soundness -/

/-- Unpacks 8 half-gaps (each `2 * (1 + d)` with `d < 64`) starting after `p`. -/
def step8 (p m w : ℕ) : ℕ × ℕ × ℕ :=
  let p1 := p + 2 * (1 + w % 64); let w := w / 64
  let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
  let p3 := p2 + 2 * (1 + w % 64); let w := w / 64
  let p4 := p3 + 2 * (1 + w % 64); let w := w / 64
  let p5 := p4 + 2 * (1 + w % 64); let w := w / 64
  let p6 := p5 + 2 * (1 + w % 64); let w := w / 64
  let p7 := p6 + 2 * (1 + w % 64); let w := w / 64
  let p8 := p7 + 2 * (1 + w % 64); let w := w / 64
  let mm := ((p1 * p2) * (p3 * p4)) * ((p5 * p6) * (p7 * p8))
  (p8, m * mm, w)

/-- Unpacks 7 half-gaps starting after `p`. -/
def step7 (p m w : ℕ) : ℕ × ℕ :=
  let p1 := p + 2 * (1 + w % 64); let w := w / 64
  let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
  let p3 := p2 + 2 * (1 + w % 64); let w := w / 64
  let p4 := p3 + 2 * (1 + w % 64); let w := w / 64
  let p5 := p4 + 2 * (1 + w % 64); let w := w / 64
  let p6 := p5 + 2 * (1 + w % 64); let w := w / 64
  let p7 := p6 + 2 * (1 + w % 64)
  let mm := ((p1 * p2) * (p3 * p4)) * ((p5 * p6) * p7)
  (p7, m * mm)

/-- Evaluates a 32-prime packed leaf `(p0, w)` returning `(pLast, prod % primorial863)`. -/
def evalLeaf32 (p0 w : ℕ) : ℕ × ℕ :=
  let r1 := step8 p0 p0 w
  let r2 := step8 r1.1 r1.2.1 r1.2.2
  let r3 := step8 r2.1 r2.2.1 r2.2.2
  let r4 := step7 r3.1 r3.2.1 r3.2.2
  (r4.1, r4.2 % primorial863)

/-- Evaluates a 4-prime packed leaf `(p0, w)` returning `(pLast, prod % primorial863)`. -/
def evalLeaf4 (p0 w : ℕ) : ℕ × ℕ :=
  let p1 := p0 + 2 * (1 + w % 64); let w := w / 64
  let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
  let p3 := p2 + 2 * (1 + w % 64)
  (p3, ((p0 * p1) * (p2 * p3)) % primorial863)

/-- A compact leaf representing `1`, `4`, or `32` strictly increasing prime candidates. -/
inductive PrimeLeaf
  | s (p : ℕ)
  | l4 (p0 w : ℕ)
  | l32 (p0 w : ℕ)

/-- Summary record produced when evaluating a leaf, run, or batch of leaves. -/
structure PrimeRes where
  /-- Whether strict monotonicity holds throughout. -/
  ok : Bool
  /-- Smallest prime candidate in the block. -/
  lo : ℕ
  /-- Largest prime candidate in the block. -/
  hi : ℕ
  /-- Number of prime candidates in the block. -/
  cnt : ℕ
  /-- Product of all prime candidates modulo `primorial863`. -/
  prod : ℕ

/-- Evaluates a single `PrimeLeaf`. -/
def evalLeaf : PrimeLeaf → PrimeRes
  | .s p => ⟨true, p, p, 1, p % primorial863⟩
  | .l4 p0 w => let r := evalLeaf4 p0 w; ⟨true, p0, r.1, 4, r.2⟩
  | .l32 p0 w => let r := evalLeaf32 p0 w; ⟨true, p0, r.1, 32, r.2⟩

/-- Combines two adjacent `PrimeRes` summaries, checking strict separation `rl.hi < rr.lo`. -/
def combineRes (rl rr : PrimeRes) : PrimeRes :=
  ⟨rl.ok && rr.ok && decide (rl.hi < rr.lo), rl.lo, rr.hi, rl.cnt + rr.cnt,
    (rl.prod * rr.prod) % primorial863⟩

/-- Evaluates a short run (list of `≤ 12` leaves). -/
def evalRun : List PrimeLeaf → PrimeRes
  | [] => ⟨false, 0, 0, 0, 1⟩
  | [x] => evalLeaf x
  | x :: y :: rest => combineRes (evalLeaf x) (evalRun (y :: rest))

/-- Evaluates a list of runs (two-level list keeping kernel WHNF depth small). -/
def evalBatches : List (List PrimeLeaf) → PrimeRes
  | [] => ⟨false, 0, 0, 0, 1⟩
  | [b] => evalRun b
  | b :: b' :: rest => combineRes (evalRun b) (evalBatches (b' :: rest))

/-- A certified prime-counting segment `(lo, hi]` with claimed prime count `cnt`. -/
structure PrimeSeg where
  /-- Exclusive lower endpoint of the segment. -/
  lo : ℕ
  /-- Inclusive upper endpoint of the segment. -/
  hi : ℕ
  /-- Claimed number of certified primes in `(lo, hi]`. -/
  cnt : ℕ
  /-- Batched prime leaves covering the segment. -/
  batches : List (List PrimeLeaf)

/-- Evaluates a list of segments, returning `(allOk, totalProd % primorial863)`. -/
def evalSegs : List PrimeSeg → Bool × ℕ
  | [] => (true, 1)
  | s :: rest =>
    let r := evalBatches s.batches
    let ok1 := r.ok && decide (s.lo < r.lo) && decide (r.hi ≤ s.hi) && (r.cnt == s.cnt)
    let t := evalSegs rest
    (ok1 && t.1, (r.prod * t.2) % primorial863)

/-- Verifies all segments in `segs` and certifies coprimality with `primorial863` via `u`. -/
def checkSegs (u : ℕ) (segs : List PrimeSeg) : Bool :=
  let t := evalSegs segs
  t.1 && (u * t.2) % primorial863 == 1

/-- Checks that segment endpoints chain contiguously starting from `lo0`. -/
def checkContiguous (lo0 : ℕ) : List PrimeSeg → Bool
  | [] => true
  | s :: rest => (s.lo == lo0) && checkContiguous s.hi rest

/-- Cumulative `(endpoint, lowerBound)` checkpoints produced by a contiguous chain of segments. -/
def segTotals (c0 : ℕ) : List PrimeSeg → List (ℕ × ℕ)
  | [] => []
  | s :: rest => (s.hi, c0 + s.cnt) :: segTotals (c0 + s.cnt) rest

@[simp]
theorem bigNat5_zero : bigNat5 0 0 0 0 0 = 0 := rfl

@[simp]
theorem segTotals_nil (c0 : ℕ) : segTotals c0 [] = [] := rfl

@[simp]
theorem segTotals_cons (c0 : ℕ) (s : PrimeSeg) (rest : List PrimeSeg) :
    segTotals c0 (s :: rest) = (s.hi, c0 + s.cnt) :: segTotals (c0 + s.cnt) rest := rfl

/-! ### 4. Under standard Lean axioms, soundness of `checkSegs` and `segTotals` -/

private def list8 (p w : ℕ) : List ℕ :=
  let p1 := p + 2 * (1 + w % 64); let w := w / 64
  let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
  let p3 := p2 + 2 * (1 + w % 64); let w := w / 64
  let p4 := p3 + 2 * (1 + w % 64); let w := w / 64
  let p5 := p4 + 2 * (1 + w % 64); let w := w / 64
  let p6 := p5 + 2 * (1 + w % 64); let w := w / 64
  let p7 := p6 + 2 * (1 + w % 64); let w := w / 64
  let p8 := p7 + 2 * (1 + w % 64)
  [p1, p2, p3, p4, p5, p6, p7, p8]

private def list7 (p w : ℕ) : List ℕ :=
  let p1 := p + 2 * (1 + w % 64); let w := w / 64
  let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
  let p3 := p2 + 2 * (1 + w % 64); let w := w / 64
  let p4 := p3 + 2 * (1 + w % 64); let w := w / 64
  let p5 := p4 + 2 * (1 + w % 64); let w := w / 64
  let p6 := p5 + 2 * (1 + w % 64); let w := w / 64
  let p7 := p6 + 2 * (1 + w % 64)
  [p1, p2, p3, p4, p5, p6, p7]

private def leafList : PrimeLeaf → List ℕ
  | .s p => [p]
  | .l4 p0 w =>
    let p1 := p0 + 2 * (1 + w % 64); let w := w / 64
    let p2 := p1 + 2 * (1 + w % 64); let w := w / 64
    let p3 := p2 + 2 * (1 + w % 64)
    [p0, p1, p2, p3]
  | .l32 p0 w =>
    let r1 := step8 p0 p0 w
    let r2 := step8 r1.1 r1.2.1 r1.2.2
    let r3 := step8 r2.1 r2.2.1 r2.2.2
    [p0] ++ list8 p0 w ++ list8 r1.1 r1.2.2 ++ list8 r2.1 r2.2.2 ++ list7 r3.1 r3.2.2

private def runList : List PrimeLeaf → List ℕ
  | [] => []
  | [x] => leafList x
  | x :: y :: rest => leafList x ++ runList (y :: rest)

private def batchesList : List (List PrimeLeaf) → List ℕ
  | [] => []
  | [b] => runList b
  | b :: b' :: rest => runList b ++ batchesList (b' :: rest)

private theorem pairwise_append_of_lt {l1 l2 : List ℕ} {m : ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hm1 : ∀ x ∈ l1, x ≤ m) (hm2 : ∀ y ∈ l2, m < y) :
    (l1 ++ l2).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨h1, h2, fun x hx y hy ↦ lt_of_le_of_lt (hm1 x hx) (hm2 y hy)⟩

private theorem chain4_spec {a0 a1 a2 a3 : ℕ}
    (g1 : a0 < a1) (g2 : a1 < a2) (g3 : a2 < a3) :
    [a0, a1, a2, a3].Pairwise (· < ·) ∧
    (∀ x ∈ [a0, a1, a2, a3], a0 ≤ x ∧ x ≤ a3) ∧
    a0 ≤ a3 := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_imp_iff, forall_const, List.Pairwise.nil, and_true]
    repeat' (first | constructor | omega)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega

private theorem chain7_spec {p a1 a2 a3 a4 a5 a6 a7 : ℕ}
    (g0 : p < a1) (g1 : a1 < a2) (g2 : a2 < a3) (g3 : a3 < a4)
    (g4 : a4 < a5) (g5 : a5 < a6) (g6 : a6 < a7) :
    [a1, a2, a3, a4, a5, a6, a7].Pairwise (· < ·) ∧
    (∀ x ∈ [a1, a2, a3, a4, a5, a6, a7], p < x ∧ x ≤ a7) ∧
    p < a7 := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_imp_iff, forall_const, List.Pairwise.nil, and_true]
    repeat' (first | constructor | omega)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem chain8_spec {p a1 a2 a3 a4 a5 a6 a7 a8 : ℕ}
    (g0 : p < a1) (g1 : a1 < a2) (g2 : a2 < a3) (g3 : a3 < a4)
    (g4 : a4 < a5) (g5 : a5 < a6) (g6 : a6 < a7) (g7 : a7 < a8) :
    [a1, a2, a3, a4, a5, a6, a7, a8].Pairwise (· < ·) ∧
    (∀ x ∈ [a1, a2, a3, a4, a5, a6, a7, a8], p < x ∧ x ≤ a8) ∧
    p < a8 := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_imp_iff, forall_const, List.Pairwise.nil, and_true]
    repeat' (first | constructor | omega)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem prod4_eq (a0 a1 a2 a3 : ℕ) :
    [a0, a1, a2, a3].prod = (a0 * a1) * (a2 * a3) := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ring

private theorem prod7_eq (m a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    m * (((a1 * a2) * (a3 * a4)) * ((a5 * a6) * a7)) =
      m * [a1, a2, a3, a4, a5, a6, a7].prod := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ring

private theorem prod8_eq (m a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    m * (((a1 * a2) * (a3 * a4)) * ((a5 * a6) * (a7 * a8))) =
      m * [a1, a2, a3, a4, a5, a6, a7, a8].prod := by
  simp only [List.prod_cons, List.prod_nil, mul_one]; ring

private theorem lt_gap_step (p d : ℕ) : p < p + 2 * (1 + d) := by omega

private theorem step8_spec (p m w : ℕ) :
    (list8 p w).Pairwise (· < ·) ∧
    (∀ x ∈ list8 p w, p < x ∧ x ≤ (step8 p m w).1) ∧
    p < (step8 p m w).1 ∧
    (list8 p w).length = 8 ∧
    (step8 p m w).2.1 = m * (list8 p w).prod := by
  let w0 := w
  let p1 := p + 2 * (1 + w0 % 64); let w1 := w0 / 64
  let p2 := p1 + 2 * (1 + w1 % 64); let w2 := w1 / 64
  let p3 := p2 + 2 * (1 + w2 % 64); let w3 := w2 / 64
  let p4 := p3 + 2 * (1 + w3 % 64); let w4 := w3 / 64
  let p5 := p4 + 2 * (1 + w4 % 64); let w5 := w4 / 64
  let p6 := p5 + 2 * (1 + w5 % 64); let w6 := w5 / 64
  let p7 := p6 + 2 * (1 + w6 % 64); let w7 := w6 / 64
  let p8 := p7 + 2 * (1 + w7 % 64)
  have h := chain8_spec (lt_gap_step p (w0 % 64)) (lt_gap_step p1 (w1 % 64))
    (lt_gap_step p2 (w2 % 64)) (lt_gap_step p3 (w3 % 64)) (lt_gap_step p4 (w4 % 64))
    (lt_gap_step p5 (w5 % 64)) (lt_gap_step p6 (w6 % 64)) (lt_gap_step p7 (w7 % 64))
  exact ⟨h.1, h.2.1, h.2.2, rfl, prod8_eq m p1 p2 p3 p4 p5 p6 p7 p8⟩

private theorem step7_spec (p m w : ℕ) :
    (list7 p w).Pairwise (· < ·) ∧
    (∀ x ∈ list7 p w, p < x ∧ x ≤ (step7 p m w).1) ∧
    p < (step7 p m w).1 ∧
    (list7 p w).length = 7 ∧
    (step7 p m w).2 = m * (list7 p w).prod := by
  let w0 := w
  let p1 := p + 2 * (1 + w0 % 64); let w1 := w0 / 64
  let p2 := p1 + 2 * (1 + w1 % 64); let w2 := w1 / 64
  let p3 := p2 + 2 * (1 + w2 % 64); let w3 := w2 / 64
  let p4 := p3 + 2 * (1 + w3 % 64); let w4 := w3 / 64
  let p5 := p4 + 2 * (1 + w4 % 64); let w5 := w4 / 64
  let p6 := p5 + 2 * (1 + w5 % 64); let w6 := w5 / 64
  let p7 := p6 + 2 * (1 + w6 % 64)
  have h := chain7_spec (lt_gap_step p (w0 % 64)) (lt_gap_step p1 (w1 % 64))
    (lt_gap_step p2 (w2 % 64)) (lt_gap_step p3 (w3 % 64)) (lt_gap_step p4 (w4 % 64))
    (lt_gap_step p5 (w5 % 64)) (lt_gap_step p6 (w6 % 64))
  exact ⟨h.1, h.2.1, h.2.2, rfl, prod7_eq m p1 p2 p3 p4 p5 p6 p7⟩

private theorem l32_combine_spec {p0 a1 a2 a3 a4 : ℕ} {l1 l2 l3 l4 : List ℕ}
    (hlt1 : p0 < a1) (hlt2 : a1 < a2) (hlt3 : a2 < a3) (hlt4 : a3 < a4)
    (hpw1 : l1.Pairwise (· < ·)) (hm1 : ∀ x ∈ l1, p0 < x ∧ x ≤ a1)
    (hpw2 : l2.Pairwise (· < ·)) (hm2 : ∀ x ∈ l2, a1 < x ∧ x ≤ a2)
    (hpw3 : l3.Pairwise (· < ·)) (hm3 : ∀ x ∈ l3, a2 < x ∧ x ≤ a3)
    (hpw4 : l4.Pairwise (· < ·)) (hm4 : ∀ x ∈ l4, a3 < x ∧ x ≤ a4) :
    ([p0] ++ l1 ++ l2 ++ l3 ++ l4).Pairwise (· < ·) ∧
    (∀ x ∈ [p0] ++ l1 ++ l2 ++ l3 ++ l4, p0 ≤ x ∧ x ≤ a4) ∧
    p0 ≤ a4 := by
  have h01 : ([p0] ++ l1).Pairwise (· < ·) :=
    pairwise_append_of_lt (by simp) hpw1 (by simp) (fun y hy ↦ (hm1 y hy).1)
  have h01_le : ∀ x ∈ [p0] ++ l1, x ≤ a1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx0 | hx1
    · simp only [List.mem_singleton] at hx0; subst hx0; omega
    · exact (hm1 x hx1).2
  have h012 : ([p0] ++ l1 ++ l2).Pairwise (· < ·) :=
    pairwise_append_of_lt h01 hpw2 h01_le (fun y hy ↦ (hm2 y hy).1)
  have h012_le : ∀ x ∈ [p0] ++ l1 ++ l2, x ≤ a2 := by
    intro x hx
    rcases List.mem_append.mp hx with hx01 | hx2
    · have := h01_le x hx01; omega
    · exact (hm2 x hx2).2
  have h0123 : ([p0] ++ l1 ++ l2 ++ l3).Pairwise (· < ·) :=
    pairwise_append_of_lt h012 hpw3 h012_le (fun y hy ↦ (hm3 y hy).1)
  have h0123_le : ∀ x ∈ [p0] ++ l1 ++ l2 ++ l3, x ≤ a3 := by
    intro x hx
    rcases List.mem_append.mp hx with hx012 | hx3
    · have := h012_le x hx012; omega
    · exact (hm3 x hx3).2
  have hpw : ([p0] ++ l1 ++ l2 ++ l3 ++ l4).Pairwise (· < ·) :=
    pairwise_append_of_lt h0123 hpw4 h0123_le (fun y hy ↦ (hm4 y hy).1)
  refine ⟨hpw, ?_, by omega⟩
  intro x hx
  rcases List.mem_append.mp hx with hx0123 | hx4
  · rcases List.mem_append.mp hx0123 with hx012 | hx3
    · rcases List.mem_append.mp hx012 with hx01 | hx2
      · rcases List.mem_append.mp hx01 with hx0 | hx1
        · simp only [List.mem_singleton] at hx0; subst hx0; omega
        · have := hm1 x hx1; omega
      · have := hm2 x hx2; omega
    · have := hm3 x hx3; omega
  · have := hm4 x hx4; omega

private theorem evalLeaf_spec (lf : PrimeLeaf) :
    (leafList lf).Pairwise (· < ·) ∧
    (∀ x ∈ leafList lf, (evalLeaf lf).lo ≤ x ∧ x ≤ (evalLeaf lf).hi) ∧
    (evalLeaf lf).lo ≤ (evalLeaf lf).hi ∧
    (leafList lf).length = (evalLeaf lf).cnt ∧
    (leafList lf).prod % primorial863 = (evalLeaf lf).prod := by
  cases lf with
  | s p =>
    refine ⟨by simp [leafList], ?_, le_rfl, rfl, by simp [leafList, evalLeaf]⟩
    intro x hx; simp only [leafList, List.mem_singleton] at hx; subst hx; exact ⟨le_rfl, le_rfl⟩
  | l4 p0 w =>
    let w0 := w
    let p1 := p0 + 2 * (1 + w0 % 64); let w1 := w0 / 64
    let p2 := p1 + 2 * (1 + w1 % 64); let w2 := w1 / 64
    let p3 := p2 + 2 * (1 + w2 % 64)
    have h := chain4_spec (lt_gap_step p0 (w0 % 64)) (lt_gap_step p1 (w1 % 64))
      (lt_gap_step p2 (w2 % 64))
    refine ⟨h.1, h.2.1, h.2.2, rfl, ?_⟩
    exact congrArg (· % primorial863) (prod4_eq p0 p1 p2 p3)
  | l32 p0 w =>
    let r1 := step8 p0 p0 w
    let r2 := step8 r1.1 r1.2.1 r1.2.2
    let r3 := step8 r2.1 r2.2.1 r2.2.2
    let r4 := step7 r3.1 r3.2.1 r3.2.2
    obtain ⟨hpw1, hm1, hlt1, hlen1, hprod1⟩ := step8_spec p0 p0 w
    obtain ⟨hpw2, hm2, hlt2, hlen2, hprod2⟩ := step8_spec r1.1 r1.2.1 r1.2.2
    obtain ⟨hpw3, hm3, hlt3, hlen3, hprod3⟩ := step8_spec r2.1 r2.2.1 r2.2.2
    obtain ⟨hpw4, hm4, hlt4, hlen4, hprod4⟩ := step7_spec r3.1 r3.2.1 r3.2.2
    obtain ⟨hpw, hmem, hle⟩ :=
      l32_combine_spec hlt1 hlt2 hlt3 hlt4 hpw1 hm1 hpw2 hm2 hpw3 hm3 hpw4 hm4
    have hlen : (leafList (.l32 p0 w)).length = 32 := by
      change ([p0] ++ list8 p0 w ++ list8 r1.1 r1.2.2 ++ list8 r2.1 r2.2.2 ++
        list7 r3.1 r3.2.2).length = 32
      simp only [List.length_append, List.length_singleton, hlen1, hlen2, hlen3, hlen4]
    have hprod_eq : (leafList (.l32 p0 w)).prod = r4.2 := by
      change ([p0] ++ list8 p0 w ++ list8 r1.1 r1.2.2 ++ list8 r2.1 r2.2.2 ++
        list7 r3.1 r3.2.2).prod = r4.2
      simp only [List.prod_append, List.prod_singleton]
      rw [hprod4, hprod3, hprod2, hprod1]
    exact ⟨hpw, hmem, hle, hlen, congrArg (· % primorial863) hprod_eq⟩

private theorem combineRes_spec {rl rr : PrimeRes} {l1 l2 : List ℕ}
    (hok : (combineRes rl rr).ok = true)
    (h1 : rl.ok = true → l1.Pairwise (· < ·) ∧ (∀ x ∈ l1, rl.lo ≤ x ∧ x ≤ rl.hi) ∧
      rl.lo ≤ rl.hi ∧ l1.length = rl.cnt ∧ l1.prod % primorial863 = rl.prod)
    (h2 : rr.ok = true → l2.Pairwise (· < ·) ∧ (∀ x ∈ l2, rr.lo ≤ x ∧ x ≤ rr.hi) ∧
      rr.lo ≤ rr.hi ∧ l2.length = rr.cnt ∧ l2.prod % primorial863 = rr.prod) :
    (l1 ++ l2).Pairwise (· < ·) ∧
    (∀ x ∈ l1 ++ l2, (combineRes rl rr).lo ≤ x ∧ x ≤ (combineRes rl rr).hi) ∧
    (combineRes rl rr).lo ≤ (combineRes rl rr).hi ∧
    (l1 ++ l2).length = (combineRes rl rr).cnt ∧
    (l1 ++ l2).prod % primorial863 = (combineRes rl rr).prod := by
  simp only [combineRes, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
  obtain ⟨⟨hok1, hok2⟩, hsep⟩ := hok
  obtain ⟨hpw1, hm1, hle1, hlen1, hprod1⟩ := h1 hok1
  obtain ⟨hpw2, hm2, hle2, hlen2, hprod2⟩ := h2 hok2
  refine ⟨pairwise_append_of_lt hpw1 hpw2 (fun x hx ↦ (hm1 x hx).2)
      (fun y hy ↦ lt_of_lt_of_le hsep (hm2 y hy).1), ?_, by omega, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · obtain ⟨a, b⟩ := hm1 x hx1; omega
    · obtain ⟨a, b⟩ := hm2 x hx2; omega
  · simp only [List.length_append, hlen1, hlen2]
  · rw [List.prod_append, Nat.mul_mod, hprod1, hprod2]

private theorem evalRun_spec :
    ∀ (run : List PrimeLeaf), (evalRun run).ok = true →
      (runList run).Pairwise (· < ·) ∧
      (∀ x ∈ runList run, (evalRun run).lo ≤ x ∧ x ≤ (evalRun run).hi) ∧
      (evalRun run).lo ≤ (evalRun run).hi ∧
      (runList run).length = (evalRun run).cnt ∧
      (runList run).prod % primorial863 = (evalRun run).prod
  | [], h => by simp [evalRun] at h
  | [x], _ => evalLeaf_spec x
  | x :: y :: rest, h =>
      combineRes_spec h (fun _ ↦ evalLeaf_spec x) (evalRun_spec (y :: rest))

private theorem evalBatches_spec :
    ∀ (bs : List (List PrimeLeaf)), (evalBatches bs).ok = true →
      (batchesList bs).Pairwise (· < ·) ∧
      (∀ x ∈ batchesList bs, (evalBatches bs).lo ≤ x ∧ x ≤ (evalBatches bs).hi) ∧
      (evalBatches bs).lo ≤ (evalBatches bs).hi ∧
      (batchesList bs).length = (evalBatches bs).cnt ∧
      (batchesList bs).prod % primorial863 = (evalBatches bs).prod
  | [], h => by simp [evalBatches] at h
  | [b], h => evalRun_spec b h
  | b :: b' :: rest, h =>
      combineRes_spec h (evalRun_spec b) (evalBatches_spec (b' :: rest))

private theorem evalSegs_spec :
    ∀ (segs : List PrimeSeg), (evalSegs segs).1 = true →
      (∀ s ∈ segs,
        let l := batchesList s.batches
        l.Pairwise (· < ·) ∧ (∀ x ∈ l, s.lo < x ∧ x ≤ s.hi) ∧
          s.lo ≤ s.hi ∧ l.length = s.cnt) ∧
      (segs.map (fun s ↦ (batchesList s.batches).prod)).prod % primorial863 =
        (evalSegs segs).2 % primorial863
  | [], _ => ⟨by simp, by simp [evalSegs]⟩
  | s :: rest, h => by
      simp only [evalSegs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hok, hlo⟩, hhi⟩, hcnt⟩, hrest⟩ := h
      obtain ⟨hpw, hm, hle_r, hlen, hprod⟩ := evalBatches_spec s.batches hok
      obtain ⟨hrec_all, hrec_prod⟩ := evalSegs_spec rest hrest
      refine ⟨?_, ?_⟩
      · intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | hs''
        · refine ⟨hpw, fun x hx ↦ ?_, by omega, hlen.trans hcnt⟩
          obtain ⟨a, b⟩ := hm x hx
          exact ⟨lt_of_lt_of_le hlo a, le_trans b hhi⟩
        · exact hrec_all s' hs''
      · simp only [List.map_cons, List.prod_cons, evalSegs]
        rw [Nat.mul_mod, hprod, hrec_prod, Nat.mul_mod_mod, Nat.mod_mod]

/-- **Main soundness theorem for `checkSegs`**: if `checkSegs u segs = true` and every segment lies
in `[863, 877 ^ 2)`, then every segment `s ∈ segs` satisfies
`s.lo.primeCounting + s.cnt ≤ s.hi.primeCounting`. -/
theorem checkSegs_sound {u : ℕ} {segs : List PrimeSeg}
    (hbounds : ∀ s ∈ segs, 863 ≤ s.lo ∧ s.hi < 877 * 877)
    (hchk : checkSegs u segs = true) :
    ∀ s ∈ segs, s.lo.primeCounting + s.cnt ≤ s.hi.primeCounting := by
  simp only [checkSegs, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hok, hinv⟩ := hchk
  obtain ⟨hall, hprod⟩ := evalSegs_spec segs hok
  set totalProd := (segs.map (fun s ↦ (batchesList s.batches).prod)).prod
  have hmod1 : (u * totalProd) % primorial863 = 1 := by
    rw [Nat.mul_mod, hprod, ← Nat.mul_mod, hinv]
  have hcop_all : Nat.Coprime totalProd primorial863 :=
    coprime_of_mul_mod_primorial863 hmod1
  intro s hs
  obtain ⟨hlo863, hhi877⟩ := hbounds s hs
  obtain ⟨hpw, hm, hle, hlen⟩ := hall s hs
  have hdvd_seg : (batchesList s.batches).prod ∣ totalProd :=
    List.dvd_prod (List.mem_map_of_mem hs)
  have hcop_seg : Nat.Coprime (batchesList s.batches).prod primorial863 :=
    hcop_all.coprime_dvd_left hdvd_seg
  rw [← hlen]
  refine primeCounting_add_le_of_list hle hpw ?_
  intro p hp
  obtain ⟨h1, h2⟩ := hm p hp
  have hcop_p : Nat.Coprime p primorial863 := hcop_seg.coprime_dvd_left (List.dvd_prod hp)
  exact ⟨h1, h2, prime_of_coprime_primorial863 (by omega) (by omega) hcop_p⟩

/-- Accumulates segment prime-counting lower bounds across a contiguous chain of segments. -/
theorem contiguous_primeCounting_ge :
    ∀ {lo0 c0 : ℕ} {segs : List PrimeSeg},
      c0 ≤ lo0.primeCounting →
      (∀ s ∈ segs, s.lo.primeCounting + s.cnt ≤ s.hi.primeCounting) →
      checkContiguous lo0 segs = true →
      ∀ p ∈ segTotals c0 segs, p.2 ≤ p.1.primeCounting
  | _, _, [], _, _, _, _, hp => by simp at hp
  | lo0, c0, s :: rest, h0, hstep, hcont, p, hp => by
      simp only [checkContiguous, Bool.and_eq_true, beq_iff_eq] at hcont
      obtain ⟨hlo_eq, hcont_rest⟩ := hcont
      have h1 : c0 + s.cnt ≤ s.hi.primeCounting := by
        have hs := hstep s (List.mem_cons_self ..)
        rw [hlo_eq] at hs
        omega
      simp only [segTotals_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact h1
      · exact contiguous_primeCounting_ge h1
          (fun s' hs' ↦ hstep s' (List.mem_cons_of_mem _ hs')) hcont_rest p hp'

/-- Helper lifting `checkSegs` across a list of `(u, chunk)` pairs. -/
theorem checkChunkList_sound :
    ∀ (chunks : List (ℕ × List PrimeSeg)),
      (∀ c ∈ chunks,
        (∀ s ∈ c.2, 863 ≤ s.lo ∧ s.hi < 877 * 877) ∧ checkSegs c.1 c.2 = true) →
      ∀ s ∈ (chunks.map Prod.snd).flatten, s.lo.primeCounting + s.cnt ≤ s.hi.primeCounting
  | [], _, _, hs => by simp at hs
  | c :: rest, hall, s, hs => by
      simp only [List.map_cons, List.flatten_cons, List.mem_append] at hs
      rcases hs with h1 | h2
      · obtain ⟨hb, hok⟩ := hall c (List.mem_cons_self ..)
        exact checkSegs_sound hb hok s h1
      · exact checkChunkList_sound rest
          (fun c' hc' ↦ hall c' (List.mem_cons_of_mem _ hc')) s h2

end ExplicitPrimeAbundancy
