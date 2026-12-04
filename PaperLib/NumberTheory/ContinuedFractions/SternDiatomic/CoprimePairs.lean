module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Coprime Pair Representations and Stern–Brocot Bijections for Dijkstra's `fusc` Function

This module develops dyadic block-shift identities, dyadic coprimality, surjectivity, unit-value
characterization, strict monotonicity across dyadic intervals, and the canonical Stern–Brocot
bijection parametrizing all positive coprime pairs of natural numbers via Dijkstra's
`PaperLib.Nat.fusc` sequence.

## Main declarations

* `PaperLib.Nat.fusc_two_pow_sub_one`: evaluation at Mersenne numbers, $\mathrm{fusc}(2^r - 1) = r$.
* `PaperLib.Nat.fusc_two_pow_mul_add`: dyadic block linear combination identity
  $\mathrm{fusc}(2^r n + k) =
  \mathrm{fusc}(2^r - k)\mathrm{fusc}(n) + \mathrm{fusc}(k)\mathrm{fusc}(n + 1)$
  for $k \le 2^r$.
* `PaperLib.Nat.fusc_coprime_two_pow_sub`, `PaperLib.Nat.fusc_coprime_two_pow_add`: dyadic
  coprimality of $\mathrm{fusc}(k)$ with $\mathrm{fusc}(2^r - k)$ and $\mathrm{fusc}(2^r + k)$
  for $k \le 2^r$.
* `PaperLib.Nat.surjective_fusc`: surjectivity of `PaperLib.Nat.fusc` onto $\mathbb{N}$.
* `PaperLib.Nat.fusc_eq_one_iff`: characterization $\mathrm{fusc}(n) = 1 \iff \exists k,\, n = 2^k$.
* `PaperLib.Nat.fusc_lt_two_pow_add`: strict increase $\mathrm{fusc}(k) < \mathrm{fusc}(2^r + k)$
  for $0 < k < 2^r$.
* `PaperLib.Nat.existsUnique_fusc_coprime_pair`: unique representation of every positive coprime
  pair $(x, y)$ as $(\mathrm{fusc}(2^r - k), \mathrm{fusc}(k))$ with $r \ge 1$, $k$ odd, and
  $k < 2^r$.
* `PaperLib.Nat.existsUnique_fusc_pair_of_lt_of_coprime`: unique representation of every positive
  ordered coprime pair $0 < a < b$ as $(\mathrm{fusc}(k), \mathrm{fusc}(2^r + k))$ with $r \ge 1$,
  $k$ odd, and $k < 2^r$.
* `PaperLib.Nat.not_exists_fusc_pair_zero_one`, `PaperLib.Nat.not_exists_fusc_pair_lt_two_one`:
  boundary and sharpness results for the positivity and ordering hypotheses.

## References

* N. Calkin and H. S. Wilf, *Recounting the Rationals*, Amer. Math. Monthly **107** (2000),
  360–363, `doi:10.1080/00029890.2000.12005205`.
* S. Northshield, *Stern's Diatomic Sequence 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...*, Amer. Math.
  Monthly **117** (2010), 581–598, `doi:10.4169/000298910x496714`.
-/

public section

namespace PaperLib

namespace Nat

/-- Evaluation of `Nat.fusc` at $2^r - 1$: $\mathrm{fusc}(2^r - 1) = r$ for every
$r \in \mathbb{N}$. -/
@[simp, grind =]
theorem fusc_two_pow_sub_one (r : ℕ) : fusc (2 ^ r - 1) = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h1 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by
      rw [pow_succ']
      omega
    have h2 : (2 ^ r - 1) + 1 = 2 ^ r := Nat.sub_add_cancel hpow
    rw [h1, fusc_two_mul_add_one, h2, ih, fusc_two_pow]

/-- Dyadic block linear combination identity: for all $r, k, n \in \mathbb{N}$ with $k \le 2^r$,
$\mathrm{fusc}(2^r n + k) = \mathrm{fusc}(2^r - k)\,\mathrm{fusc}(n) +
\mathrm{fusc}(k)\,\mathrm{fusc}(n + 1)$. -/
theorem fusc_two_pow_mul_add {r k : ℕ} (n : ℕ) (hk : k ≤ 2 ^ r) :
    fusc (2 ^ r * n + k) = fusc (2 ^ r - k) * fusc n + fusc k * fusc (n + 1) := by
  induction r generalizing k with
  | zero =>
    have hcases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hcases with rfl | rfl <;> simp
  | succ r ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm : m ≤ 2 ^ r := by rw [pow_succ'] at hk; omega
      have h1 : 2 ^ (r + 1) * n + 2 * m = 2 * (2 ^ r * n + m) := by
        rw [pow_succ', mul_assoc, ← mul_add]
      have h2 : 2 ^ (r + 1) - 2 * m = 2 * (2 ^ r - m) := by
        rw [pow_succ']
        omega
      rw [h1, h2, fusc_two_mul, fusc_two_mul, fusc_two_mul, ih hm]
    · have : m < 2 ^ r := by rw [pow_succ'] at hk; omega
      have h1 : 2 ^ (r + 1) * n + (2 * m + 1) = 2 * (2 ^ r * n + m) + 1 := by
        rw [pow_succ', mul_assoc, ← add_assoc, ← mul_add]
      have h2 : 2 ^ (r + 1) - (2 * m + 1) = 2 * (2 ^ r - (m + 1)) + 1 := by
        rw [pow_succ']
        omega
      have h3 : 2 ^ r * n + m + 1 = 2 ^ r * n + (m + 1) := by omega
      have h4 : 2 ^ r - (m + 1) + 1 = 2 ^ r - m := by omega
      rw [h1, h2, fusc_two_mul_add_one, fusc_two_mul_add_one, fusc_two_mul_add_one, h3, h4,
        ih (by omega), ih (by omega)]
      simp only [Nat.add_mul]
      omega

/-- Dyadic reflection coprimality: for every $r, k \in \mathbb{N}$ with $k \le 2^r$,
$\gcd(\mathrm{fusc}(k), \mathrm{fusc}(2^r - k)) = 1$. -/
theorem fusc_coprime_two_pow_sub {r k : ℕ} (hk : k ≤ 2 ^ r) :
    Nat.Coprime (fusc k) (fusc (2 ^ r - k)) := by
  induction r generalizing k with
  | zero =>
    have hcases : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hcases with rfl | rfl <;> simp
  | succ r ih =>
    have hle : ∀ {l : ℕ}, l ≤ 2 ^ r → Nat.Coprime (fusc l) (fusc (2 ^ (r + 1) - l)) := by
      intro l hl
      rw [fusc_two_pow_succ_sub hl, fusc_two_pow_add_eq hl, Nat.Coprime, add_comm,
        Nat.gcd_self_add_right]
      exact ih hl
    by_cases hkr : k ≤ 2 ^ r
    · exact hle hkr
    · have hk' : 2 ^ (r + 1) - k ≤ 2 ^ r := by rw [pow_succ'] at hk; omega
      have hk_eq : 2 ^ (r + 1) - (2 ^ (r + 1) - k) = k := Nat.sub_sub_self hk
      simpa [hk_eq] using (hle hk').symm

/-- Dyadic shift coprimality: for every $r, k \in \mathbb{N}$ with $k \le 2^r$,
$\gcd(\mathrm{fusc}(k), \mathrm{fusc}(2^r + k)) = 1$. -/
theorem fusc_coprime_two_pow_add {r k : ℕ} (hk : k ≤ 2 ^ r) :
    Nat.Coprime (fusc k) (fusc (2 ^ r + k)) := by
  rw [fusc_two_pow_add_eq hk, add_comm, Nat.Coprime, Nat.gcd_self_add_right]
  exact fusc_coprime_two_pow_sub hk

/-- Surjectivity of `Nat.fusc`: every $r \in \mathbb{N}$ occurs as $\mathrm{fusc}(2^r - 1)$. -/
theorem surjective_fusc : Function.Surjective fusc :=
  fun r ↦ ⟨2 ^ r - 1, fusc_two_pow_sub_one r⟩

/-- Characterization of preimages of $1$: $\mathrm{fusc}(n) = 1$ if and only if $n = 2^k$ for
some $k \in \mathbb{N}$. -/
theorem fusc_eq_one_iff {n : ℕ} : fusc n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rcases m with _ | m
        · simp at hn
        · rw [fusc_two_mul] at hn
          obtain ⟨k, hk⟩ := ih (m + 1) (by omega) hn
          exact ⟨k + 1, by rw [hk, pow_succ']⟩
      · rw [fusc_two_mul_add_one] at hn
        have hpos : 0 < fusc (m + 1) := fusc_pos (Nat.succ_pos m)
        have hm0 : fusc m = 0 := by omega
        rw [fusc_eq_zero_iff] at hm0
        subst hm0
        exact ⟨0, rfl⟩
  · rintro ⟨k, rfl⟩
    exact fusc_two_pow k

/-- Strict growth under dyadic shift on $(0, 2^r)$: for $0 < k < 2^r$,
$\mathrm{fusc}(k) < \mathrm{fusc}(2^r + k)$. -/
theorem fusc_lt_two_pow_add {r k : ℕ} (hk0 : 0 < k) (hk : k < 2 ^ r) :
    fusc k < fusc (2 ^ r + k) := by
  induction r generalizing k with
  | zero =>
    simp at hk
    omega
  | succ r ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hm0 : 0 < m := by omega
      have hm : m < 2 ^ r := by rw [pow_succ'] at hk; omega
      have harg : 2 ^ (r + 1) + 2 * m = 2 * (2 ^ r + m) := by rw [pow_succ']; omega
      rw [harg, fusc_two_mul, fusc_two_mul]
      exact ih hm0 hm
    · have hm : m < 2 ^ r := by rw [pow_succ'] at hk; omega
      have harg : 2 ^ (r + 1) + (2 * m + 1) = 2 * (2 ^ r + m) + 1 := by rw [pow_succ']; omega
      have harg' : 2 ^ r + m + 1 = 2 ^ r + (m + 1) := by omega
      rw [harg, fusc_two_mul_add_one, fusc_two_mul_add_one, harg']
      rcases m with _ | m
      · have hpos : 0 < fusc (2 ^ r + 1) :=
          fusc_pos (by have := Nat.one_le_two_pow (n := r); omega)
        simp only [fusc_zero, zero_add, fusc_one, add_zero, fusc_two_pow]
        omega
      · have hlt : fusc (m + 1) < fusc (2 ^ r + (m + 1)) := ih (Nat.succ_pos m) (by omega)
        have hle : fusc (m + 2) ≤ fusc (2 ^ r + (m + 2)) := by
          by_cases heq : m + 2 = 2 ^ r
          · rw [heq]
            have hpow : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']; omega
            rw [hpow, fusc_two_pow, fusc_two_pow]
          · exact Nat.le_of_lt (ih (Nat.succ_pos _) (by omega))
        have hsum : m + 1 + 1 = m + 2 := by omega
        rw [hsum]
        omega

private theorem fusc_coprime_pair_eq_one {r k : ℕ} (hodd : Odd k)
    (hsub : fusc (2 ^ r - k) = 1) (hk : fusc k = 1) : r = 1 ∧ k = 1 := by
  obtain ⟨j, rfl⟩ := fusc_eq_one_iff.mp hk
  rcases j with _ | j
  · simp only [pow_zero, fusc_two_pow_sub_one] at hsub
    exact ⟨hsub, rfl⟩
  · rcases hodd with ⟨t, ht⟩
    rw [pow_succ'] at ht
    omega

private theorem fusc_coprime_pair_exists_add_two {x y r k : ℕ} (hne : x ≠ y)
    (hr1 : 1 ≤ r) (hodd : Odd k) (hkr : k < 2 ^ r)
    (hsub : fusc (2 ^ r - k) = x) (hk : fusc k = y) :
    ∃ s : ℕ, r = s + 2 := by
  rcases r with _ | _ | s
  · omega
  · have hk1 : k = 1 := by rcases hodd with ⟨t, rfl⟩; simp at hkr; omega
    subst hk1
    have h1 : 2 ^ 1 - 1 = 1 := rfl
    rw [h1, fusc_one] at hsub
    rw [fusc_one] at hk
    exact absurd (hsub.symm.trans hk) hne
  · exact ⟨s, rfl⟩

private theorem fusc_coprime_pair_sub_left_iff {x y r k : ℕ} (hyx : y < x) :
    (1 ≤ r ∧ Odd k ∧ k < 2 ^ r ∧ fusc (2 ^ r - k) = x ∧ fusc k = y) ↔
      ∃ r' : ℕ, r = r' + 1 ∧ 1 ≤ r' ∧ Odd k ∧ k < 2 ^ r' ∧
        fusc (2 ^ r' - k) = x - y ∧ fusc k = y := by
  constructor
  · rintro ⟨hr1, hodd, hkr, hsub, hk⟩
    obtain ⟨s, rfl⟩ :=
      fusc_coprime_pair_exists_add_two (Nat.ne_of_gt hyx) hr1 hodd hkr hsub hk
    have hpow : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [pow_succ']
    have hkr' : k < 2 ^ (s + 1) := by
      by_contra hge
      have hle : 2 ^ (s + 1) ≤ k := Nat.le_of_not_lt hge
      have hne : k ≠ 2 ^ (s + 1) := by
        intro heq
        rcases hodd with ⟨t, ht⟩
        rw [heq, pow_succ'] at ht
        omega
      have hlt : 2 ^ (s + 1) < k := Nat.lt_of_le_of_ne hle hne.symm
      have hjle : k - 2 ^ (s + 1) ≤ 2 ^ (s + 1) := by omega
      have hsum : 2 ^ (s + 1) + (k - 2 ^ (s + 1)) = k := by omega
      have hsub' : 2 ^ (s + 1) - (k - 2 ^ (s + 1)) = 2 ^ (s + 2) - k := by omega
      have hk' := hk
      rw [← hsum, fusc_two_pow_add_eq hjle, hsub', hsub] at hk'
      omega
    have hsub1 : 2 ^ (s + 2) - k = 2 ^ (s + 1) + (2 ^ (s + 1) - k) := by omega
    have hsub2 : 2 ^ (s + 1) - (2 ^ (s + 1) - k) = k := Nat.sub_sub_self (Nat.le_of_lt hkr')
    rw [hsub1, fusc_two_pow_add_eq (Nat.sub_le _ _), hsub2, hk] at hsub
    exact ⟨s + 1, rfl, Nat.succ_pos s, hodd, hkr', by omega, hk⟩
  · rintro ⟨r', rfl, _hr1, hodd, hkr', hsub, hk⟩
    refine ⟨Nat.succ_pos r', hodd, by rw [pow_succ']; omega, ?_, hk⟩
    have hsub1 : 2 ^ (r' + 1) - k = 2 ^ r' + (2 ^ r' - k) := by rw [pow_succ']; omega
    have hsub2 : 2 ^ r' - (2 ^ r' - k) = k := Nat.sub_sub_self (Nat.le_of_lt hkr')
    rw [hsub1, fusc_two_pow_add_eq (Nat.sub_le _ _), hsub2, hsub, hk]
    omega

private theorem fusc_coprime_pair_sub_right_iff {x y r k : ℕ} (hxy : x < y) :
    (1 ≤ r ∧ Odd k ∧ k < 2 ^ r ∧ fusc (2 ^ r - k) = x ∧ fusc k = y) ↔
      ∃ r' j : ℕ, r = r' + 1 ∧ k = 2 ^ r' + j ∧ 1 ≤ r' ∧ Odd j ∧ j < 2 ^ r' ∧
        fusc (2 ^ r' - j) = x ∧ fusc j = y - x := by
  constructor
  · rintro ⟨hr1, hodd, hkr, hsub, hk⟩
    obtain ⟨s, rfl⟩ :=
      fusc_coprime_pair_exists_add_two (Nat.ne_of_lt hxy) hr1 hodd hkr hsub hk
    have hpow : 2 ^ (s + 2) = 2 * 2 ^ (s + 1) := by rw [pow_succ']
    have hlt : 2 ^ (s + 1) < k := by
      by_contra hle
      have hle' : k ≤ 2 ^ (s + 1) := Nat.le_of_not_lt hle
      have hne : k ≠ 2 ^ (s + 1) := by
        intro heq
        rcases hodd with ⟨t, ht⟩
        rw [heq, pow_succ'] at ht
        omega
      have hkr' : k < 2 ^ (s + 1) := Nat.lt_of_le_of_ne hle' hne
      have hsub1 : 2 ^ (s + 2) - k = 2 ^ (s + 1) + (2 ^ (s + 1) - k) := by omega
      have hsub2 : 2 ^ (s + 1) - (2 ^ (s + 1) - k) = k := Nat.sub_sub_self (Nat.le_of_lt hkr')
      have hsub' := hsub
      rw [hsub1, fusc_two_pow_add_eq (Nat.sub_le _ _), hsub2, hk] at hsub'
      omega
    refine ⟨s + 1, k - 2 ^ (s + 1), rfl, by omega, Nat.succ_pos s, ?_, ?_, ?_, ?_⟩
    · rcases hodd with ⟨t, ht⟩
      refine ⟨t - 2 ^ s, ?_⟩
      rw [pow_succ']
      omega
    · omega
    · have hsub' : 2 ^ (s + 1) - (k - 2 ^ (s + 1)) = 2 ^ (s + 2) - k := by omega
      rw [hsub', hsub]
    · have hjle : k - 2 ^ (s + 1) ≤ 2 ^ (s + 1) := by omega
      have hsum : 2 ^ (s + 1) + (k - 2 ^ (s + 1)) = k := by omega
      have hsub' : 2 ^ (s + 1) - (k - 2 ^ (s + 1)) = 2 ^ (s + 2) - k := by omega
      rw [← hsum, fusc_two_pow_add_eq hjle, hsub', hsub] at hk
      omega
  · rintro ⟨r', j, rfl, rfl, hr1, hoddj, hjr', hsub, hj⟩
    refine ⟨Nat.succ_pos r', ?_, by rw [pow_succ']; omega, ?_, ?_⟩
    · rcases r' with _ | s
      · omega
      · rcases hoddj with ⟨t, rfl⟩
        refine ⟨2 ^ s + t, ?_⟩
        rw [pow_succ']
        omega
    · have hsub' : 2 ^ (r' + 1) - (2 ^ r' + j) = 2 ^ r' - j := by rw [pow_succ']; omega
      rw [hsub', hsub]
    · rw [fusc_two_pow_add_eq (Nat.le_of_lt hjr'), hsub, hj]
      omega

/-- Unique Stern–Brocot / `fusc` representation of positive coprime pairs: for every
$x, y \in \mathbb{N}$ with $x, y > 0$ and $\gcd(x, y) = 1$, there exists a unique pair
$(r, k) \in \mathbb{N} \times \mathbb{N}$ with $r \ge 1$, $k$ odd, $k < 2^r$,
$\mathrm{fusc}(2^r - k) = x$, and $\mathrm{fusc}(k) = y$. -/
theorem existsUnique_fusc_coprime_pair {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ Odd p.2 ∧ p.2 < 2 ^ p.1 ∧
      fusc (2 ^ p.1 - p.2) = x ∧ fusc p.2 = y := by
  have hmain : ∀ s x y : ℕ, x + y = s → 0 < x → 0 < y → Nat.Coprime x y →
      ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ Odd p.2 ∧ p.2 < 2 ^ p.1 ∧
        fusc (2 ^ p.1 - p.2) = x ∧ fusc p.2 = y := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro x y hsum hx hy hcop
      rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
      · have hcop' : Nat.Coprime x (y - x) := by
          have hadd : x + (y - x) = y := Nat.add_sub_of_le (Nat.le_of_lt hxy)
          rw [← hadd, Nat.Coprime, Nat.gcd_self_add_right] at hcop
          exact hcop
        obtain ⟨⟨r', j⟩, hp, huniq⟩ :=
          ih y (by omega) x (y - x) (by omega) hx (by omega) hcop'
        refine ⟨(r' + 1, 2 ^ r' + j),
          (fusc_coprime_pair_sub_right_iff hxy).mpr ⟨r', j, rfl, rfl, hp⟩, ?_⟩
        rintro ⟨r, k⟩ hrk
        obtain ⟨r₀, j₀, rfl, rfl, hr0⟩ := (fusc_coprime_pair_sub_right_iff hxy).mp hrk
        have heq : (r₀, j₀) = (r', j) := huniq (r₀, j₀) hr0
        cases heq
        rfl
      · have hx1 : x = 1 := by simpa using hcop
        subst hx1
        refine ⟨(1, 1), ⟨le_rfl, ⟨0, rfl⟩, by decide, by simp, by simp⟩, ?_⟩
        rintro ⟨r, k⟩ ⟨_, hodd, _, hsub, hk⟩
        obtain ⟨rfl, rfl⟩ := fusc_coprime_pair_eq_one hodd hsub hk
        rfl
      · have hcop' : Nat.Coprime (x - y) y := by
          have hadd : (x - y) + y = x := Nat.sub_add_cancel (Nat.le_of_lt hyx)
          rw [← hadd, Nat.Coprime, Nat.gcd_add_self_left] at hcop
          exact hcop
        obtain ⟨⟨r', k⟩, hp, huniq⟩ :=
          ih x (by omega) (x - y) y (by omega) (by omega) hy hcop'
        refine ⟨(r' + 1, k), (fusc_coprime_pair_sub_left_iff hyx).mpr ⟨r', rfl, hp⟩, ?_⟩
        rintro ⟨r, k₀⟩ hrk
        obtain ⟨r₀, rfl, hr0⟩ := (fusc_coprime_pair_sub_left_iff hyx).mp hrk
        have heq : (r₀, k₀) = (r', k) := huniq (r₀, k₀) hr0
        cases heq
        rfl
  exact hmain (x + y) x y rfl hx hy hcop

/-- Unique Stern–Brocot / `fusc` representation of ordered positive coprime pairs: for every
$a, b \in \mathbb{N}$ with $0 < a < b$ and $\gcd(a, b) = 1$, there exists a unique pair
$(r, k) \in \mathbb{N} \times \mathbb{N}$ with $r \ge 1$, $k$ odd, $k < 2^r$,
$\mathrm{fusc}(k) = a$, and $\mathrm{fusc}(2^r + k) = b$. -/
theorem existsUnique_fusc_pair_of_lt_of_coprime {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ Odd p.2 ∧ p.2 < 2 ^ p.1 ∧
      fusc p.2 = a ∧ fusc (2 ^ p.1 + p.2) = b := by
  have hba : 0 < b - a := Nat.sub_pos_of_lt hab
  have hcop' : Nat.Coprime (b - a) a := by
    have hadd : a + (b - a) = b := Nat.add_sub_of_le (Nat.le_of_lt hab)
    rw [← hadd, Nat.Coprime, Nat.gcd_self_add_right] at hcop
    exact Nat.Coprime.symm hcop
  have hequiv : ∀ p : ℕ × ℕ,
      (1 ≤ p.1 ∧ Odd p.2 ∧ p.2 < 2 ^ p.1 ∧ fusc (2 ^ p.1 - p.2) = b - a ∧ fusc p.2 = a) ↔
      (1 ≤ p.1 ∧ Odd p.2 ∧ p.2 < 2 ^ p.1 ∧ fusc p.2 = a ∧ fusc (2 ^ p.1 + p.2) = b) := by
    intro ⟨r, k⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨hr1, hodd, hkr, hsub, hk⟩
      refine ⟨hr1, hodd, hkr, hk, ?_⟩
      rw [fusc_two_pow_add_eq (Nat.le_of_lt hkr), hsub, hk]
      omega
    · rintro ⟨hr1, hodd, hkr, hk, hadd⟩
      refine ⟨hr1, hodd, hkr, ?_, hk⟩
      rw [fusc_two_pow_add_eq (Nat.le_of_lt hkr), hk] at hadd
      omega
  obtain ⟨p, hp, huniq⟩ := existsUnique_fusc_coprime_pair hba ha hcop'
  exact ⟨p, (hequiv p).mp hp, fun q hq ↦ huniq q ((hequiv q).mpr hq)⟩

/-- Sharpness of $a > 0$: the coprime ordered pair $(0, 1)$ has no odd-index representation
$\mathrm{fusc}(k) = 0$ and $\mathrm{fusc}(2^r + k) = 1$. -/
theorem not_exists_fusc_pair_zero_one :
    ¬ ∃ r k : ℕ, Odd k ∧ fusc k = 0 ∧ fusc (2 ^ r + k) = 1 := by
  rintro ⟨r, k, hodd, hk0, _⟩
  rw [fusc_eq_zero_iff] at hk0
  subst hk0
  simp at hodd

/-- Sharpness of the dyadic interval bound $k < 2^r$: dropping $k < 2^r$ permits multiple pairs
$(r, k)$ with $k$ odd representing $(2, 3)$, as witnessed by $(1, 3)$ and $(2, 3)$. -/
private theorem fusc_pair_two_three_witnesses :
    Odd 3 ∧ fusc 3 = 2 ∧ fusc (2 ^ 1 + 3) = 3 ∧ fusc (2 ^ 2 + 3) = 3 := by
  refine ⟨⟨1, rfl⟩, fusc_three, ?_, ?_⟩
  · have h5 : 2 ^ 1 + 3 = 2 * 2 + 1 := rfl
    rw [h5, fusc_two_mul_add_one, fusc_two, fusc_three]
  · have h7 : 2 ^ 2 + 3 = 2 * 3 + 1 := rfl
    have h4 : 3 + 1 = 2 ^ 2 := rfl
    rw [h7, fusc_two_mul_add_one, fusc_three, h4, fusc_two_pow]

/-- Sharpness of the ordering condition $a < b$: the coprime pair $(2, 1)$ has no representation
$(\mathrm{fusc}(k), \mathrm{fusc}(2^r + k))$ with $k$ odd and $k < 2^r$. -/
theorem not_exists_fusc_pair_lt_two_one :
    ¬ ∃ r k : ℕ, Odd k ∧ k < 2 ^ r ∧ fusc k = 2 ∧ fusc (2 ^ r + k) = 1 := by
  rintro ⟨r, k, hodd, hkr, hk2, hadd1⟩
  have hk0 : 0 < k := by rcases hodd with ⟨t, rfl⟩; omega
  have hlt := fusc_lt_two_pow_add hk0 hkr
  omega

end Nat

end PaperLib
