module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Small-Exponent Results for Catalan's Equation

Classical small-exponent and structural theorems for Catalan's equation $x^p - y^q = 1$,
proved unconditionally under standard Lean axioms: prime-exponent reduction, equal-exponent
and $(2, 2)$ exclusions, Lebesgue's theorem ($q = 2$, 1850), Euler's theorem ($p = 2, q = 3$,
1738), Nagell's divisibility and factorization theorem ($p = 2$, 1921), and Ko Chao's
quadratic reciprocity obstruction ($q \equiv \pm 1 \pmod 8$ for $q \ge 5$), together with
domain and sharpness witnesses (`euler_catalan_witness`, `lebesgue_sharpness_y_zero`,
`euler_sharpness_x_zero`, `nagell_two_three_witness`).
-/

public section

namespace CatalanFoundation

/-! ### Section 1: Prime-exponent reduction and elementary exclusions -/

/-- Any nontrivial natural-number solution `X ^ m = Y ^ n + 1` with `1 < X, Y, m, n` reduces
to a solution with prime exponents `p ∣ m` and `q ∣ n`. -/
theorem exists_prime_exponents_of_catalan_nat {X Y m n : ℕ}
    (hX : 1 < X) (hY : 1 < Y) (hm : 1 < m) (hn : 1 < n) (heq : X ^ m = Y ^ n + 1) :
    ∃ p q x y : ℕ, p.Prime ∧ q.Prime ∧ 1 < x ∧ 1 < y ∧
      x ^ p = y ^ q + 1 ∧ p ∣ m ∧ q ∣ n ∧ x = X ^ (m / p) ∧ y = Y ^ (n / q) := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hmp : 0 < m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
  have hnq : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos
  refine ⟨p, q, X ^ (m / p), Y ^ (n / q), hp, hq,
    one_lt_pow₀ hX hmp.ne', one_lt_pow₀ hY hnq.ne', ?_, hpm, hqn, rfl, rfl⟩
  rw [← pow_mul, ← pow_mul, Nat.div_mul_cancel hpm, Nat.div_mul_cancel hqn, heq]

private lemma nat_pow_sub_pow_gt {a b p : ℕ} (ha : 0 < a) (hab : a < b) (hp : 2 ≤ p) :
    a ^ p + 2 * a ^ (p - 1) < b ^ p := by
  have h1 : (a + 1) ^ 2 * a ^ (p - 2) ≤ (a + 1) ^ p := by
    calc (a + 1) ^ 2 * a ^ (p - 2) ≤ (a + 1) ^ 2 * (a + 1) ^ (p - 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)
      _ = (a + 1) ^ p := by rw [← pow_add, show 2 + (p - 2) = p by omega]
  have h2 : a ^ p = a ^ 2 * a ^ (p - 2) := by rw [← pow_add, show 2 + (p - 2) = p by omega]
  have h3 : a ^ (p - 1) = a * a ^ (p - 2) := by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  nlinarith [Nat.pow_le_pow_left hab p, Nat.one_le_pow (p - 2) a ha]

/-- For nonzero integers `x, y` and `2 ≤ p`, we cannot have `x ^ p - y ^ p = 1`. -/
theorem catalan_ne_of_eq_prime {x y : ℤ} {p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hp : 2 ≤ p) :
    x ^ p - y ^ p ≠ 1 := by
  intro h
  have hxa : 0 < x.natAbs := Int.natAbs_pos.mpr hx
  have hya : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hxp : (x ^ p).natAbs = x.natAbs ^ p := Int.natAbs_pow x p
  have hyp : (y ^ p).natAbs = y.natAbs ^ p := Int.natAbs_pow y p
  rcases lt_trichotomy x.natAbs y.natAbs with hlt | heq | hgt
  · have := nat_pow_sub_pow_gt hxa hlt hp; have := Nat.one_le_pow (p - 1) x.natAbs hxa; omega
  · have h1 : (x ^ p).natAbs = (y ^ p).natAbs := by rw [hxp, hyp, heq]
    rcases Int.natAbs_eq_natAbs_iff.mp h1 with h2 | h2 <;> omega
  · have := nat_pow_sub_pow_gt hya hgt hp; have := Nat.one_le_pow (p - 1) y.natAbs hya; omega

/-- For integers `x, y` with `y ≠ 0`, we cannot have `x ^ 2 - y ^ 2 = 1`. -/
theorem catalan_ne_of_two_two {x y : ℤ} (hy : y ≠ 0) : x ^ 2 - y ^ 2 ≠ 1 := by
  intro h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (by linarith : (x - y) * (x + y) = 1) with
    ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-! ### Section 2: Lebesgue's theorem (1850) -/

private lemma exists_two_pow_mul_odd {n : ℕ} (hn : 0 < n) : ∃ v w : ℕ, Odd w ∧ n = 2 ^ v * w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
      obtain ⟨v, w, hw, hmw⟩ := ih m (by omega) (by omega)
      exact ⟨v + 1, w, hw, by rw [hm, hmw, pow_succ]; ring⟩
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by simp⟩

private lemma isCoprime_of_isUnit_euclideanGcd {R : Type*} [EuclideanDomain R] [DecidableEq R]
    {a b : R} (hu : IsUnit (EuclideanDomain.gcd a b)) : IsCoprime a b := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA a b, ↑u⁻¹ * EuclideanDomain.gcdB a b, ?_⟩
  calc ↑u⁻¹ * EuclideanDomain.gcdA a b * a + ↑u⁻¹ * EuclideanDomain.gcdB a b * b
      = ↑u⁻¹ * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by ring
    _ = ↑u⁻¹ * EuclideanDomain.gcd a b := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = 1 := by rw [← hu, Units.inv_mul]

private lemma gaussianInt_unit_pow_four {u : GaussianInt} (hu : IsUnit u) : u ^ 4 = 1 := by
  have hnorm : u.norm = 1 := by
    have := (Zsqrtd.norm_eq_one_iff (x := u)).mpr hu; have := GaussianInt.norm_nonneg u; omega
  have hsq : u.re ^ 2 + u.im ^ 2 = 1 := by
    change u.re * u.re - (-1) * u.im * u.im = 1 at hnorm; nlinarith
  have h1 : -1 ≤ u.re := by nlinarith
  have h2 : u.re ≤ 1 := by nlinarith
  have h3 : -1 ≤ u.im := by nlinarith
  have h4 : u.im ≤ 1 := by nlinarith
  have : u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
    interval_cases hre : u.re <;> interval_cases him : u.im <;> try nlinarith
    · right; left; ext <;> simp [hre, him]
    · right; right; right; ext <;> simp [hre, him]
    · right; right; left; ext <;> simp [hre, him]
    · left; ext <;> simp [hre, him]
  rcases this with rfl | rfl | rfl | rfl <;> decide

private lemma gaussianInt_pow_im_dvd (a b : ℤ) (n : ℕ) : b ∣ ((⟨a, b⟩ : GaussianInt) ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change b ∣ ((⟨a, b⟩ : GaussianInt) ^ n).re * b + ((⟨a, b⟩ : GaussianInt) ^ n).im * a
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

private lemma gaussianInt_pow_im_unit_im (a b : ℤ) (hb : b ^ 2 = 1) (m : ℕ) :
    ((⟨a, b⟩ : GaussianInt) ^ (2 * m + 1)).im =
      b * ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - k) * ((2 * m + 1).choose (2 * k) : ℤ) * a ^ (2 * k) := by
  rw [show (⟨a, b⟩ : GaussianInt) = (a : GaussianInt) + (b : GaussianInt) * ⟨0, 1⟩ by
    ext <;> simp, add_pow]
  have him_sum : ∀ s : Finset ℕ, ∀ f : ℕ → GaussianInt,
      (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [him_sum]
  have hi_e : ∀ j : ℕ, (⟨0, 1⟩ : GaussianInt) ^ (2 * j) = (-1 : GaussianInt) ^ j := fun j => by
    rw [pow_mul, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide]
  have hi_o : ∀ j : ℕ, (⟨0, 1⟩ : GaussianInt) ^ (2 * j + 1) = (-1 : GaussianInt) ^ j * ⟨0, 1⟩ :=
    fun j => by rw [pow_succ, hi_e]
  have him_mul : ∀ c : ℤ, ((c : GaussianInt) * ⟨0, 1⟩).im = c := fun c => by
    change c * 1 + 0 * 0 = c; ring
  have hterm : ∀ i ∈ Finset.range (2 * m + 2),
      (((a : GaussianInt) ^ i * ((b : GaussianInt) * ⟨0, 1⟩) ^ (2 * m + 1 - i) *
        ((2 * m + 1).choose i : GaussianInt)).im) =
      if Even i then
        b * ((-1 : ℤ) ^ (m - i / 2) * ((2 * m + 1).choose i : ℤ) * a ^ i)
      else 0 := by
    intro i hi; have hi_le : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_pow]; split_ifs with he
    · obtain ⟨k, rfl⟩ := he
      rw [show 2 * m + 1 - (k + k) = 2 * (m - k) + 1 by omega, show (k + k) / 2 = k by omega, hi_o]
      have hcast : (a : GaussianInt) ^ (k + k) *
            ((b : GaussianInt) ^ (2 * (m - k) + 1) * ((-1 : GaussianInt) ^ (m - k) * ⟨0, 1⟩)) *
            (((2 * m + 1).choose (k + k) : ℕ) : GaussianInt) =
          (((a ^ (k + k) * b ^ (2 * (m - k) + 1) * (-1 : ℤ) ^ (m - k) *
            ((2 * m + 1).choose (k + k) : ℤ) : ℤ) : GaussianInt)) * ⟨0, 1⟩ := by push_cast; ring
      rw [hcast, him_mul, pow_succ, pow_mul, hb, one_pow, one_mul]; ring
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
      rw [show 2 * m + 1 - (2 * k + 1) = 2 * (m - k) by omega, hi_e]
      have hcast : (a : GaussianInt) ^ (2 * k + 1) *
            ((b : GaussianInt) ^ (2 * (m - k)) * (-1 : GaussianInt) ^ (m - k)) *
            (((2 * m + 1).choose (2 * k + 1) : ℕ) : GaussianInt) =
          (((a ^ (2 * k + 1) * b ^ (2 * (m - k)) * (-1 : ℤ) ^ (m - k) *
            ((2 * m + 1).choose (2 * k + 1) : ℤ) : ℤ) : GaussianInt)) := by push_cast; ring
      rw [hcast]; rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]; symm
  refine Finset.sum_nbij (fun k => 2 * k) ?_ (fun _ _ _ _ h => by dsimp only at h; omega) ?_
    (fun k _ => by rw [show 2 * k / 2 = k by omega])
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; exact ⟨by omega, k,
    by omega⟩
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨k, rfl⟩ := hi.2
    exact ⟨k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩

private lemma two_pow_dvd_choose_mul_pow {P v j a : ℕ} (hP : 2 ≤ P) (hj : 2 ≤ j) (h2a : 2 ∣ a)
    (hv : 2 ^ v ∣ P.choose 2 * a ^ 2) : 2 ^ (v + 1) ∣ P.choose (2 * j) * a ^ (2 * j) := by
  have hch_id : P.choose (2 * j) * (j * (2 * j - 1)) = P.choose 2 * (P - 2).choose (2 * j - 2) := by
    have h1 := Nat.add_one_mul_choose_eq (P - 2) (2 * j - 2)
    have h2 := Nat.add_one_mul_choose_eq (P - 1) (2 * j - 1)
    rw [show P - 2 + 1 = P - 1 by omega, show 2 * j - 2 + 1 = 2 * j - 1 by omega] at h1
    rw [show P - 1 + 1 = P by omega, show 2 * j - 1 + 1 = 2 * j by omega] at h2
    have h3 : P * (P - 1) = 2 * P.choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (by
        rcases Nat.even_or_odd P with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _)).symm
    have : 2 * (P.choose (2 * j) * (j * (2 * j - 1))) =
        2 * (P.choose 2 * (P - 2).choose (2 * j - 2)) := by nlinarith
    omega
  obtain ⟨r, u', hu'_odd, hj_eq⟩ := exists_two_pow_mul_odd (show 0 < j by omega)
  have hr_lt : r < 2 * j - 2 := by
    have haux : ∀ n : ℕ, n + 2 < 2 ^ (2 * n + 2) := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, pow_add,
          show (2 : ℕ) ^ 2 = 4 by norm_num]; omega
    have hlt := haux (j - 2)
    rw [show j - 2 + 2 = j by omega, show 2 * (j - 2) + 2 = 2 * j - 2 by omega] at hlt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
      (lt_of_le_of_lt (Nat.le_of_dvd (by omega) ⟨u', hj_eq⟩) hlt)
  set T := P.choose (2 * j) * a ^ (2 * j)
  have hTid : T * (j * (2 * j - 1)) =
      (P.choose 2 * a ^ 2) * ((P - 2).choose (2 * j - 2) * a ^ (2 * j - 2)) := by
    have hpa : a ^ (2 * j) = a ^ 2 * a ^ (2 * j - 2) := by
      rw [← pow_add, show 2 + (2 * j - 2) = 2 * j by omega]
    calc T * (j * (2 * j - 1)) = (P.choose (2 * j) * (j * (2 * j - 1))) * a ^ (2 * j) := by ring
      _ = (P.choose 2 * (P - 2).choose (2 * j - 2)) * (a ^ 2 * a ^ (2 * j - 2)) := by
          rw [hch_id, hpa]
      _ = _ := by ring
  have h2_rhs : 2 ^ (v + 1 + r) ∣ T * (u' * (2 * j - 1)) * 2 ^ r := by
    rw [show T * (u' * (2 * j - 1)) * 2 ^ r = T * (j * (2 * j - 1)) by rw [hj_eq]; ring, hTid]
    refine dvd_trans (pow_dvd_pow 2 (by omega : v + 1 + r ≤ v + (2 * j - 2))) ?_
    rw [pow_add]; exact mul_dvd_mul hv (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h2a _) _)
  have h2_v1 : 2 ^ (v + 1) ∣ T * (u' * (2 * j - 1)) :=
    (mul_dvd_mul_iff_right (by positivity : 2 ^ r ≠ 0)).mp (by rwa [pow_add] at h2_rhs)
  have hcop2 : Nat.Coprime (2 ^ (v + 1)) (u' * (2 * j - 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      (Nat.not_even_iff_odd.mpr (hu'_odd.mul ⟨j - 1, by omega⟩))
        (even_iff_two_dvd.mpr h)).pow_left _
  exact hcop2.dvd_of_dvd_mul_right h2_v1

/-- **Lebesgue's theorem (1850)**: for every odd prime `p` and integers `x, y` with `y ≠ 0`,
we cannot have `x ^ p - y ^ 2 = 1`. -/
theorem lebesgue_catalan {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x y : ℤ} (hy : y ≠ 0) :
    x ^ p - y ^ 2 ≠ 1 := by
  intro heq
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hxp : x ^ p = y ^ 2 + 1 := by linarith
  have hx_odd : Odd x := by
    by_contra hxe
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hxe)
    have h4 : (4 : ℤ) ∣ y ^ 2 + 1 := hxp ▸ by
      rw [mul_pow]; exact dvd_mul_of_dvd_left
        (by rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hp.two_le) _
    have hmod : ((y % 4) ^ 2 + 1) % 4 = 0 := by
      rw [← Int.emod_eq_zero_of_dvd h4]; simp [sq, Int.add_emod, Int.mul_emod]
    have hge : 0 ≤ y % 4 := Int.emod_nonneg _ (by decide)
    have hlt : y % 4 < 4 := Int.emod_lt_of_pos _ (by decide)
    interval_cases (y % 4) <;> norm_num at hmod
  have hfac : (⟨y, 1⟩ : GaussianInt) * ⟨y, -1⟩ = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, hxp]; ext
    · change y * y + (-1) * (1 * -1) = y ^ 2 + 1; ring
    · change y * -1 + 1 * y = 0; ring
  have hcop : IsCoprime (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩ := by
    apply isCoprime_of_isUnit_euclideanGcd
    set d := EuclideanDomain.gcd (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩
    have hd1 := EuclideanDomain.gcd_dvd_left (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩
    have hd2 := EuclideanDomain.gcd_dvd_right (⟨y, 1⟩ : GaussianInt) ⟨y, -1⟩
    have hnd : ∀ {z w : GaussianInt}, z ∣ w → z.norm ∣ w.norm := by
      rintro z w ⟨q, rfl⟩; rw [Zsqrtd.norm_mul]; exact dvd_mul_right _ _
    have hnd1 : d.norm ∣ x ^ p := by
      simpa [show (⟨y, 1⟩ : GaussianInt).norm = x ^ p by
        change y * y - (-1) * 1 * 1 = x ^ p; linarith] using hnd hd1
    have hnd2 : d.norm ∣ 4 := by
      have : d ∣ ⟨0, 2⟩ := by convert dvd_sub hd1 hd2 using 1; ext <;> simp
      simpa [show (⟨0, 2⟩ : GaussianInt).norm = 4 by decide] using hnd this
    have hnd_odd : Odd d.norm := by
      by_contra he
      exact (Int.not_even_iff_odd.mpr hx_odd.pow)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)) hnd1))
    have hle : d.norm ≤ 4 := Int.le_of_dvd (by decide) hnd2
    have hnn : 0 ≤ d.norm := GaussianInt.norm_nonneg d
    have hnd1' : d.norm = 1 := by rcases hnd_odd with ⟨t, ht⟩; interval_cases d.norm <;> omega
    exact (Zsqrtd.norm_eq_one_iff (x := d)).mp (by rw [hnd1']; norm_num)
  obtain ⟨γ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hfac
  have hu_pow : ((u : GaussianInt) ^ (p % 4)) ^ p = (u : GaussianInt) := by
    rw [← pow_mul]
    have hmod4 : (p % 4) * p % 4 = 1 := by
      obtain ⟨k, hk⟩ := hp_odd; have h1 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [Nat.mul_mod]; rcases h1 with h | h <;> simp [h]
    rw [← Nat.div_add_mod ((p % 4) * p) 4, hmod4, pow_add, pow_mul,
      gaussianInt_unit_pow_four u.isUnit, one_pow, one_mul, pow_one]
  set α : GaussianInt := γ * (u : GaussianInt) ^ (p % 4)
  have hα : α ^ p = ⟨y, 1⟩ := by rw [mul_pow, hu_pow, hu]
  set a : ℤ := α.re; set b : ℤ := α.im; set m : ℕ := (p - 1) / 2
  have hpm : p = 2 * m + 1 := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hb_cases : b = 1 ∨ b = -1 := Int.isUnit_iff.mp <| isUnit_of_dvd_one <| by
    have := gaussianInt_pow_im_dvd a b p; rwa [show (⟨a, b⟩ : GaussianInt) = α from rfl, hα] at this
  have hb_sq : b ^ 2 = 1 := by rcases hb_cases with h | h <;> simp [h]
  have ha_ne : a ≠ 0 := by
    intro ha0; have hre := congrArg Zsqrtd.re hα
    have hi_o : (⟨0, 1⟩ : GaussianInt) ^ (2 * m + 1) = (-1 : GaussianInt) ^ m * ⟨0, 1⟩ := by
      rw [pow_succ, pow_mul, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide]
    rw [show α = (b : GaussianInt) * ⟨0, 1⟩ by ext <;> simp [a, b, ha0], mul_pow, hpm, hi_o] at hre
    have hc : (b : GaussianInt) ^ (2 * m + 1) * ((-1 : GaussianInt) ^ m * ⟨0, 1⟩) =
        (((b ^ (2 * m + 1) * (-1 : ℤ) ^ m : ℤ) : GaussianInt)) * ⟨0, 1⟩ := by push_cast; ring
    rw [hc] at hre; change _ * 0 + (-1) * (0 * 1) = y at hre; exact hy (by linarith)
  have ha_even : (2 : ℤ) ∣ a := by
    have hnp : ∀ (z : GaussianInt) (n : ℕ), (z ^ n).norm = z.norm ^ n := fun z n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ, Zsqrtd.norm_mul, ih]
    have hnorm := congrArg Zsqrtd.norm hα
    rw [hnp, show α.norm = a ^ 2 + 1 by change a * a - (-1) * b * b = a ^ 2 + 1; nlinarith [hb_sq],
      show (⟨y, 1⟩ : GaussianInt).norm = x ^ p by
        change y * y - (-1) * 1 * 1 = x ^ p; linarith] at hnorm
    have ha2_odd : Odd (a ^ 2 + 1) := by
      by_contra he
      exact (Int.not_even_iff_odd.mpr hx_odd.pow) (even_iff_two_dvd.mpr
        (hnorm ▸ dvd_pow (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)) hp.ne_zero))
    exact even_iff_two_dvd.mp ((Int.even_pow (n := 2)).mp
      (by rcases ha2_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩)).1
  have him : 1 = b * ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) * ((2 * m + 1).choose (2 * k) : ℤ) * a ^ (2 * k) := by
    have h1 := congrArg Zsqrtd.im hα
    rw [hpm, show α = ⟨a, b⟩ from rfl, gaussianInt_pow_im_unit_im a b hb_sq m] at h1; exact h1.symm
  rw [Finset.sum_range_succ'] at him
  simp only [Nat.sub_zero, mul_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    mul_add] at him
  have hsign : b * (-1 : ℤ) ^ m = 1 ∨ b * (-1 : ℤ) ^ m = -1 := by
    rcases hb_cases with h | h <;> rcases neg_one_pow_eq_or ℤ m with h' | h' <;> simp [h, h']
  rcases hsign with hpos | hneg
  · have hsum0 : ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ (k + 1) * ((2 * m + 1).choose (2 * k + 2) : ℤ) * a ^ (2 * k + 2) = 0 := by
      have h0 : ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ (m - (k + 1)) * ((2 * m + 1).choose (2 * k + 2) : ℤ) * a ^ (2 * k + 2) = 0 :=
        (mul_eq_zero.mp (by linarith : b * _ = 0)).resolve_left
          (by rcases hb_cases with h | h <;> omega)
      have h1 : (-1 : ℤ) ^ m * ∑ k ∈ Finset.range m,
          (-1 : ℤ) ^ (m - (k + 1)) * ((2 * m + 1).choose (2 * k + 2) : ℤ) * a ^ (2 * k + 2) = 0 :=
        by rw [h0, mul_zero]
      rw [Finset.mul_sum] at h1; rw [← h1]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have hexp : (-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - (k + 1)) = (-1 : ℤ) ^ (k + 1) := by
        rw [← pow_add, show m + (m - (k + 1)) = 2 * (m - (k + 1)) + (k + 1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
      calc _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (m - (k + 1))) *
              ↑((2 * m + 1).choose (2 * k + 2)) * a ^ (2 * k + 2) := by rw [hexp]
        _ = _ := by ring
    set m' : ℕ := m - 1; have hmm' : m = m' + 1 := by have := hp.two_le; omega
    rw [hmm', Finset.sum_range_succ'] at hsum0
    have hlead : ((2 * (m' + 1) + 1).choose 2 : ℤ) * a ^ 2 = ∑ k ∈ Finset.range m',
        (-1 : ℤ) ^ (k + 2) * ((2 * (m' + 1) + 1).choose (2 * (k + 2)) : ℤ) * a ^ (2 * (k + 2)) := by
      simp only [zero_add, pow_one, neg_one_mul, mul_zero] at hsum0
      simp_rw [show ∀ k : ℕ, 2 * (k + 1) + 2 = 2 * (k + 2) by intro k; omega] at hsum0; linarith
    set N : ℕ := (2 * (m' + 1) + 1).choose 2 * a.natAbs ^ 2
    obtain ⟨v, w, hw_odd, hN_eq⟩ := exists_two_pow_mul_odd
      (mul_pos (Nat.choose_pos (by omega)) (pow_pos (Int.natAbs_pos.mpr ha_ne) 2) : 0 < N)
    have h2a : 2 ∣ a.natAbs := by
      obtain ⟨t, ht⟩ := ha_even; exact ⟨t.natAbs, by rw [ht, Int.natAbs_mul]; simp⟩
    have h2v1_N : 2 ^ (v + 1) ∣ N := Int.natCast_dvd_natCast.mp <| by
      have hsum_dvd : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ ((2 * (m' + 1) + 1).choose 2 : ℤ) * a ^ 2 := by
        rw [hlead]; refine Finset.dvd_sum fun k _ => ?_
        have hd := two_pow_dvd_choose_mul_pow (P := 2 * (m' + 1) + 1) (j := k + 2)
          (by omega) (by omega) h2a ⟨w, hN_eq⟩
        have ha2 : a ^ (2 * (k + 2)) = ((a.natAbs ^ (2 * (k + 2)) : ℕ) : ℤ) := by
          rw [pow_mul, pow_mul]; simp
        rw [mul_assoc, ha2]; exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
      simpa [N] using hsum_dvd
    have h2v1_w : 2 ^ (v + 1) ∣ 2 ^ v * w := hN_eq ▸ h2v1_N
    rw [pow_succ] at h2v1_w
    exact (Nat.not_even_iff_odd.mpr hw_odd)
      (even_iff_two_dvd.mpr ((mul_dvd_mul_iff_left (by positivity : 2 ^ v ≠ 0)).mp h2v1_w))
  · have h4a : (4 : ℤ) ∣ a ^ 2 := by obtain ⟨t, ht⟩ := ha_even; exact ⟨t ^ 2, by rw [ht]; ring⟩
    have h4sum : (4 : ℤ) ∣ ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ (m - (k + 1)) * ((2 * m + 1).choose (2 * k + 2) : ℤ) * a ^ (2 * k + 2) :=
      Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (dvd_trans h4a (pow_dvd_pow a (by omega))) _
    have h42 : (4 : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = b * ∑ k ∈ Finset.range m,
        (-1 : ℤ) ^ (m - (k + 1)) * ((2 * m + 1).choose (2 * k + 2) : ℤ) *
          a ^ (2 * k + 2) by linarith]
      exact dvd_mul_of_dvd_right h4sum b
    norm_num at h42

/-! ### Section 3: Euler's theorem (1738) -/

@[ext]
private structure EisenInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

private def EisenInt.norm (x : EisenInt) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

private def EisenInt.conj (x : EisenInt) : EisenInt := ⟨x.a - x.b, -x.b⟩

private def eMul (x y : EisenInt) : EisenInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

private instance instEisenIntCommRing : CommRing EisenInt where
  zero := ⟨0, 0⟩; one := ⟨1, 0⟩
  add x y := ⟨x.a + y.a, x.b + y.b⟩; neg x := ⟨-x.a, -x.b⟩; sub x y := ⟨x.a - y.a, x.b - y.b⟩
  mul := eMul; nsmul n x := ⟨n * x.a, n * x.b⟩; zsmul n x := ⟨n * x.a, n * x.b⟩
  natCast n := ⟨n, 0⟩; intCast n := ⟨n, 0⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc x y z := show eMul (eMul x y) z = eMul x (eMul y z) by ext <;> (simp only [eMul]; ring)
  one_mul x := show eMul ⟨1, 0⟩ x = x by ext <;> (simp only [eMul]; ring)
  mul_one x := show eMul x ⟨1, 0⟩ = x by ext <;> (simp only [eMul]; ring)
  mul_comm x y := show eMul x y = eMul y x by ext <;> (simp only [eMul]; ring)
  left_distrib x y z := show eMul x ⟨y.a + z.a, y.b + z.b⟩ =
      ⟨(eMul x y).a + (eMul x z).a, (eMul x y).b + (eMul x z).b⟩ by ext <;> (simp only [eMul]; ring)
  right_distrib x y z := show eMul ⟨x.a + y.a, x.b + y.b⟩ z =
      ⟨(eMul x z).a + (eMul y z).a, (eMul x z).b + (eMul y z).b⟩ by ext <;> (simp only [eMul]; ring)
  zero_mul x := show eMul ⟨0, 0⟩ x = ⟨0, 0⟩ by ext <;> (simp only [eMul]; ring)
  mul_zero x := show eMul x ⟨0, 0⟩ = ⟨0, 0⟩ by ext <;> (simp only [eMul]; ring)
  nsmul_zero _ := by ext <;> exact zero_mul _
  nsmul_succ n x := by ext <;> (change ((n + 1 : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_zero' _ := by ext <;> exact zero_mul _
  zsmul_succ' n x := by ext <;> (change ((n.succ : ℕ) : ℤ) * _ = (n : ℤ) * _ + _; push_cast; ring)
  zsmul_neg' n x := by
    ext <;> (change Int.negSucc n * _ =
      -(((n + 1 : ℕ) : ℤ) * _); rw [Int.negSucc_eq]; push_cast; ring)
  natCast_zero := rfl
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; push_cast; ring
    · exact (add_zero 0).symm
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -(((n + 1 : ℕ) : ℤ)); rw [Int.negSucc_eq]; push_cast; ring
    · exact neg_zero.symm

private lemma EisenInt.add_a (x y : EisenInt) : (x + y).a = x.a + y.a := rfl

private lemma EisenInt.add_b (x y : EisenInt) : (x + y).b = x.b + y.b := rfl

private lemma EisenInt.sub_a (x y : EisenInt) : (x - y).a = x.a - y.a := rfl

private lemma EisenInt.sub_b (x y : EisenInt) : (x - y).b = x.b - y.b := rfl

private lemma EisenInt.mul_a (x y : EisenInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl

private lemma EisenInt.mul_b (x y : EisenInt) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

private lemma EisenInt.norm_mul (x y : EisenInt) : (x * y).norm = x.norm * y.norm := by
  simp only [EisenInt.norm, EisenInt.mul_a, EisenInt.mul_b]; ring

private lemma EisenInt.norm_nonneg (x : EisenInt) : 0 ≤ x.norm := by
  unfold EisenInt.norm; nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

private lemma EisenInt.norm_eq_zero {x : EisenInt} : x.norm = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; decide⟩
  unfold EisenInt.norm at h
  have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
  have ha : x.a = 0 := by nlinarith
  exact EisenInt.ext ha hb

private def EisenInt.ediv (x y : EisenInt) : EisenInt :=
  if y = 0 then 0 else let z := x * y.conj; let d := y.norm
  ⟨(2 * z.a + d) / (2 * d), (2 * z.b + d) / (2 * d)⟩

private instance instEisenIntEuclideanDomain : EuclideanDomain EisenInt :=
  { instEisenIntCommRing with
    exists_pair_ne := ⟨0, 1, by decide⟩
    quotient := EisenInt.ediv
    quotient_zero := fun _ => by simp [EisenInt.ediv]
    remainder := fun x y => x - y * EisenInt.ediv x y
    quotient_mul_add_remainder_eq := fun _ _ => by ring
    r := fun x y => x.norm.natAbs < y.norm.natAbs
    r_wellFounded := (measure (fun x : EisenInt => x.norm.natAbs)).wf
    remainder_lt := fun x y hy => by
      have hd_pos : 0 < y.norm := lt_of_le_of_ne (EisenInt.norm_nonneg y)
        (Ne.symm (mt EisenInt.norm_eq_zero.mp hy))
      set q := EisenInt.ediv x y; set r := x - y * q; set z := x * y.conj; set d := y.norm
      have hq : q = ⟨(2 * z.a + d) / (2 * d), (2 * z.b + d) / (2 * d)⟩ := by
        simp [q, EisenInt.ediv, hy, z, d]
      have hyc : y * y.conj = ⟨d, 0⟩ := by
        ext <;> simp only [EisenInt.mul_a, EisenInt.mul_b, EisenInt.conj, d, EisenInt.norm] <;> ring
      have hrz : r * y.conj = ⟨z.a - d * q.a, z.b - d * q.b⟩ := by
        rw [show r * y.conj = z - ⟨d, 0⟩ * q by rw [← hyc]; ring]
        ext <;> simp only [EisenInt.sub_a, EisenInt.sub_b, EisenInt.mul_a, EisenInt.mul_b] <;> ring
      have hmb : ∀ p : ℤ, -d ≤ 2 * (p - d * ((2 * p + d) / (2 * d))) ∧
          2 * (p - d * ((2 * p + d) / (2 * d))) ≤ d := fun p => by
        have h2d : 0 < 2 * d := by omega
        have := Int.emod_add_mul_ediv (2 * p + d) (2 * d)
        have : 2 * d * ((2 * p + d) / (2 * d)) = 2 * (d * ((2 * p + d) / (2 * d))) := by ring
        have := Int.emod_nonneg (2 * p + d) h2d.ne'
        have := Int.emod_lt_of_pos (2 * p + d) h2d; omega
      set u := z.a - d * q.a; set v := z.b - d * q.b
      have hu : -d ≤ 2 * u ∧ 2 * u ≤ d := by simpa [u, hq] using hmb z.a
      have hv : -d ≤ 2 * v ∧ 2 * v ≤ d := by simpa [v, hq] using hmb z.b
      have h4b : 4 * (u ^ 2 - u * v + v ^ 2) ≤ 3 * d ^ 2 := by
        have h1 : (2 * u) ^ 2 ≤ d ^ 2 := by nlinarith
        have h2 : (2 * v) ^ 2 ≤ d ^ 2 := by nlinarith
        have h3 : -(2 * u * (2 * v)) ≤ d ^ 2 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ d + 2 * u) (by linarith : 0 ≤ d + 2 * v),
            mul_nonneg (by linarith : 0 ≤ d - 2 * u) (by linarith : 0 ≤ d - 2 * v)]
        nlinarith
      have hmul : r.norm * d = u ^ 2 - u * v + v ^ 2 := by
        have hc : y.conj.norm = d := by
          change (y.a - y.b) ^ 2 - (y.a - y.b) * (-y.b) + (-y.b) ^ 2 = y.a ^ 2 - y.a * y.b + y.b ^ 2
          ring
        rw [← show (r * y.conj).norm =
          u ^ 2 - u * v + v ^ 2 by rw [hrz]; rfl, EisenInt.norm_mul, hc]
      have hnorm_lt : r.norm < d := by nlinarith
      have := EisenInt.norm_nonneg r; omega
    mul_left_not_lt := fun x y hy => by
      have hd_pos : 1 ≤ y.norm := lt_of_le_of_ne (EisenInt.norm_nonneg y)
        (Ne.symm (mt EisenInt.norm_eq_zero.mp hy))
      have := EisenInt.norm_nonneg x; have := EisenInt.norm_nonneg (x * y)
      have := EisenInt.norm_mul x y; have hle : x.norm ≤ (x * y).norm := by nlinarith
      omega }

private lemma eisenInt_isUnit_iff {u : EisenInt} : IsUnit u ↔ u.norm = 1 := by
  refine ⟨fun ⟨⟨u, v, huv, _⟩, hu⟩ => ?_, fun h => isUnit_iff_exists_inv.mpr ⟨u.conj, ?_⟩⟩
  · subst hu; have h1 : u.norm * v.norm = 1 := by
      have := congrArg EisenInt.norm huv; rw [EisenInt.norm_mul] at this; exact this
    exact Int.eq_one_of_mul_eq_one_right (EisenInt.norm_nonneg u) h1
  · ext
    · change u.a * (u.a - u.b) - u.b * (-u.b) = 1; unfold EisenInt.norm at h; linarith
    · change u.a * (-u.b) + u.b * (u.a - u.b) - u.b * (-u.b) = 0; ring

private lemma sq_add_three_mul_sq_eq_cube {u v w : ℤ} (hcop : Int.gcd u v = 1)
    (hpar : Odd (u + v)) (h3 : ¬ 3 ∣ u) (heq : u ^ 2 + 3 * v ^ 2 = w ^ 3) :
    ∃ m n : ℤ, u = m * (m ^ 2 - 9 * n ^ 2) ∧ v = 3 * n * (m ^ 2 - n ^ 2) := by
  set α : EisenInt := ⟨u + v, 2 * v⟩; set β : EisenInt := ⟨u - v, -2 * v⟩
  have hfac : α * β = (⟨w, 0⟩ : EisenInt) ^ 3 := by
    rw [pow_succ, pow_succ, pow_one]; ext
    · simp only [EisenInt.mul_a, EisenInt.mul_b, α, β]; linarith
    · simp only [EisenInt.mul_a, EisenInt.mul_b, α, β]; ring
  have hcopE : IsCoprime α β := by
    apply isCoprime_of_isUnit_euclideanGcd; rw [eisenInt_isUnit_iff]
    set d := EuclideanDomain.gcd α β
    have hd1 := EuclideanDomain.gcd_dvd_left α β; have hd2 := EuclideanDomain.gcd_dvd_right α β
    have hnd : ∀ {x y : EisenInt}, x ∣ y → x.norm ∣ y.norm := by
      rintro x y ⟨q, rfl⟩; rw [EisenInt.norm_mul]; exact dvd_mul_right _ _
    have hnd_α : d.norm ∣ u ^ 2 + 3 * v ^ 2 :=
      (show α.norm = u ^ 2 + 3 * v ^ 2 by unfold EisenInt.norm α; ring) ▸ hnd hd1
    have hnd_u : d.norm ∣ 4 * u ^ 2 := by
      have hsum : α + β = ⟨2 * u, 0⟩ := by
        ext <;> simp only [EisenInt.add_a, EisenInt.add_b, α, β] <;> ring
      have h1 := hnd (hsum ▸ dvd_add hd1 hd2)
      rwa [show (⟨2 * u, 0⟩ : EisenInt).norm = 4 * u ^ 2 by unfold EisenInt.norm; ring] at h1
    have hnd_v : d.norm ∣ 12 * v ^ 2 := by
      have hsub : α - β = ⟨2 * v, 4 * v⟩ := by
        ext <;> simp only [EisenInt.sub_a, EisenInt.sub_b, α, β] <;> ring
      have h1 := hnd (hsub ▸ dvd_sub hd1 hd2)
      rwa [show (⟨2 * v, 4 * v⟩ : EisenInt).norm = 12 * v ^ 2 by unfold EisenInt.norm; ring] at h1
    have hα_odd : Odd (u ^ 2 + 3 * v ^ 2) := by
      rcases hpar with ⟨t, ht⟩
      exact ⟨2 * t ^ 2 + 2 * t - u * v + v ^ 2, by rw [show u = 2 * t + 1 - v by omega]; ring⟩
    have hcop_2 : IsCoprime d.norm 4 := by
      have hnd_odd : ¬ (2 : ℤ) ∣ d.norm := fun h2 =>
        (Int.not_even_iff_odd.mpr hα_odd) (even_iff_two_dvd.mpr (dvd_trans h2 hnd_α))
      have h2 := ((Int.prime_two.coprime_iff_not_dvd.mpr hnd_odd).symm).pow_right (n := 2)
      norm_num at h2; exact h2
    have hcop_12 : IsCoprime d.norm 12 := by
      have hnd3 : ¬ (3 : ℤ) ∣ d.norm := fun h3d =>
        h3 (Int.prime_three.dvd_of_dvd_pow
          ((dvd_add_left (dvd_mul_right 3 _)).mp (dvd_trans h3d hnd_α)))
      exact show IsCoprime d.norm (4 * 3) from
        hcop_2.mul_right (Int.prime_three.coprime_iff_not_dvd.mpr hnd3).symm
    obtain ⟨r, s, hrs⟩ := ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow_left (m :=
      2)).pow_right (n := 2)
    have hd1_dvd : d.norm ∣ 1 := hrs ▸ dvd_add
      (dvd_mul_of_dvd_right (hcop_2.dvd_of_dvd_mul_left hnd_u) r)
      (dvd_mul_of_dvd_right (hcop_12.dvd_of_dvd_mul_left hnd_v) s)
    have := EisenInt.norm_nonneg d
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd1_dvd) with h | h <;> omega
  obtain ⟨γ, η, hη⟩ := exists_associated_pow_of_mul_eq_pow' hcopE hfac
  have hη_norm : (η : EisenInt).norm = 1 := eisenInt_isUnit_iff.mp η.isUnit
  have hγ3 : ∀ z : EisenInt, z ^ 3 =
      ⟨z.a ^ 3 - 3 * z.a * z.b ^ 2 + z.b ^ 3, 3 * z.a * z.b * (z.a - z.b)⟩ := fun z => by
    rw [pow_succ, pow_succ, pow_one]; ext <;> simp only [EisenInt.mul_a, EisenInt.mul_b] <;> ring
  have h2_γ3b : (γ ^ 3).b % 2 = 0 := by
    rw [hγ3]; change (3 * γ.a * γ.b * (γ.a - γ.b)) % 2 = 0
    have : γ.a % 2 = 0 ∨ γ.a % 2 = 1 := by omega
    have : γ.b % 2 = 0 ∨ γ.b % 2 = 1 := by omega
    rcases ‹γ.a % 2 = 0 ∨ _› with h1 | h1 <;> rcases ‹γ.b % 2 = 0 ∨ _› with h2 | h2 <;>
      simp [Int.mul_emod, Int.sub_emod, h1, h2]
  have hα_a_odd : α.a % 2 = 1 := Int.odd_iff.mp hpar
  have hα_b_even : α.b % 2 = 0 := by change (2 * v) % 2 = 0; omega
  have hη_pm : (η : EisenInt) = 1 ∨ (η : EisenInt) = -1 := by
    have h1 : (2 * (η : EisenInt).a - (η : EisenInt).b) ^ 2 + 3 * (η : EisenInt).b ^ 2 = 4 := by
      unfold EisenInt.norm at hη_norm; linarith
    have hb1 : -1 ≤ (η : EisenInt).b := by nlinarith
    have hb2 : (η : EisenInt).b ≤ 1 := by nlinarith
    have ha1 : -1 ≤ (η : EisenInt).a := by nlinarith
    have ha2 : (η : EisenInt).a ≤ 1 := by nlinarith
    have ha' := congrArg EisenInt.a hη; have hb' := congrArg EisenInt.b hη
    rw [EisenInt.mul_a] at ha'; rw [EisenInt.mul_b] at hb'
    interval_cases ha0 : (η : EisenInt).a <;> interval_cases hb0 : (η : EisenInt).b
    all_goals (try nlinarith)
    all_goals (ring_nf at ha' hb'; try omega)
    · right; exact EisenInt.ext ha0 hb0
    · left; exact EisenInt.ext ha0 hb0
  obtain ⟨δ, hδ⟩ : ∃ δ : EisenInt, δ ^ 3 = α := by
    rcases hη_pm with h | h
    · exact ⟨γ, by rw [← hη, h, mul_one]⟩
    · exact ⟨-γ, by rw [← hη, h]; ring⟩
  have hω3 : (⟨0, 1⟩ : EisenInt) ^ 3 = 1 := by rw [hγ3]; decide
  obtain ⟨δ', hδ'_eq, n, hn⟩ : ∃ δ' : EisenInt, δ' ^ 3 = α ∧ ∃ n : ℤ, δ'.b = 2 * n := by
    by_cases h1 : (2 : ℤ) ∣ δ.b
    · obtain ⟨n, hn⟩ := h1; exact ⟨δ, hδ, n, hn⟩
    · by_cases h2 : (2 : ℤ) ∣ δ.a
      · obtain ⟨k, hk⟩ := h2
        refine ⟨⟨0, 1⟩ ^ 2 * δ, by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, hω3, one_pow,
          one_mul, hδ], -k, ?_⟩
        rw [show (⟨0, 1⟩ : EisenInt) ^ 2 = ⟨-1, -1⟩ by rw [sq]; decide]
        change (-1) * δ.b + (-1) * δ.a - (-1) * δ.b = 2 * -k; linarith
      · refine ⟨⟨0, 1⟩ * δ, by rw [mul_pow, hω3, one_mul, hδ], (δ.a - δ.b) / 2, ?_⟩
        change 0 * δ.b + 1 * δ.a - 1 * δ.b = 2 * ((δ.a - δ.b) / 2); omega
  set m : ℤ := δ'.a - n
  have hcube : α = ⟨(m * (m ^ 2 - 9 * n ^ 2)) + (3 * n * (m ^ 2 - n ^ 2)),
      2 * (3 * n * (m ^ 2 - n ^ 2))⟩ := by
    rw [← hδ'_eq, show δ' = ⟨m + n, 2 * n⟩ by ext <;> simp [m, hn], hγ3]; ext <;> ring
  have ha_eq := congrArg EisenInt.a hcube; have hb_eq := congrArg EisenInt.b hcube
  dsimp [α] at ha_eq hb_eq; exact ⟨m, n, by linarith, by linarith⟩

private lemma int_cube_inj {x y : ℤ} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases mul_eq_zero.mp (by linarith : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0) with h1 | h2
  · linarith
  · have : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    nlinarith

private lemma int_exists_cube_of_mul_eq_cube {a b c : ℤ} (hcop : IsCoprime a b)
    (heq : a * b = c ^ 3) : (∃ x : ℤ, a = x ^ 3) ∧ (∃ y : ℤ, b = y ^ 3) := by
  have haux : ∀ p q : ℤ, IsCoprime p q → p * q = c ^ 3 → ∃ x : ℤ, p = x ^ 3 := fun p q hcp hpq => by
    obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcp hpq
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · exact ⟨d, by rw [← hu, h, mul_one]⟩
    · exact ⟨-d, by rw [← hu, h]; ring⟩
  exact ⟨haux a b hcop heq, haux b a hcop.symm (by rw [mul_comm, heq])⟩

private lemma isCoprime_diff_sum_odd {a b : ℤ} (hcop : IsCoprime a b) (hodd : Odd (a + b)) :
    IsCoprime (a - b) (a + b) := by
  obtain ⟨p, q, hpq⟩ := hcop
  apply isCoprime_of_isUnit_euclideanGcd
  set g := EuclideanDomain.gcd (a - b) (a + b)
  have hg1 := EuclideanDomain.gcd_dvd_left (a - b) (a + b)
  have hg2 := EuclideanDomain.gcd_dvd_right (a - b) (a + b)
  have hgn2 : ¬ (2 : ℤ) ∣ g := fun h2 =>
    (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (dvd_trans h2 hg2))
  have hgc2 : IsCoprime g 2 := (Int.prime_two.coprime_iff_not_dvd.mpr hgn2).symm
  have hga : g ∣ a := hgc2.dvd_of_dvd_mul_left (by convert dvd_add hg1 hg2 using 1; ring)
  have hgb : g ∣ b := hgc2.dvd_of_dvd_mul_left (by convert dvd_sub hg2 hg1 using 1; ring)
  exact isUnit_of_dvd_one (hpq ▸ dvd_add (dvd_mul_of_dvd_right hga p) (dvd_mul_of_dvd_right hgb q))

private lemma euler_cube_triple {a b t : ℤ} (hcop : IsCoprime a b) (hodd : Odd (a + b))
    (heq : a * ((a - b) * (a + b)) = t ^ 3) :
    ∃ x y z : ℤ, a = x ^ 3 ∧ a + b = y ^ 3 ∧ a - b = z ^ 3 ∧
      y ^ 3 + z ^ 3 = 2 * x ^ 3 ∧ Odd y ∧ Odd z ∧ Int.gcd y z = 1 ∧ t = x * y * z := by
  have hca1 : IsCoprime a (a - b) := by obtain ⟨p, q, hpq⟩ := hcop; exact ⟨p + q, -q, by linarith⟩
  have hca2 : IsCoprime a (a + b) := by obtain ⟨p, q, hpq⟩ := hcop; exact ⟨p - q, q, by linarith⟩
  have hds := isCoprime_diff_sum_odd hcop hodd
  obtain ⟨⟨x, hx⟩, ⟨yz, hyz⟩⟩ := int_exists_cube_of_mul_eq_cube (hca1.mul_right hca2) heq
  obtain ⟨⟨z, hz⟩, ⟨y, hy⟩⟩ := int_exists_cube_of_mul_eq_cube hds hyz
  have hy_odd : Odd y := by
    by_contra he
    exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
      (hy ▸ dvd_pow (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)) (by decide)))
  have hz_odd : Odd z := by
    by_contra he
    have h2 : (2 : ℤ) ∣ a - b :=
      hz ▸ dvd_pow (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)) (by decide)
    exact (Int.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (by obtain ⟨k, hk⟩ := h2; exact ⟨k + b, by omega⟩))
  have hcop_yz : Int.gcd y z = 1 := Int.isCoprime_iff_gcd_eq_one.mp <| by
    obtain ⟨p, q, hpq⟩ := hds.symm; rw [hy, hz] at hpq
    exact ⟨p * y ^ 2, q * z ^ 2, by linarith⟩
  have ht : t = x * y * z := int_cube_inj <| by
    calc t ^ 3 = a * ((a - b) * (a + b)) := heq.symm
      _ = x ^ 3 * (z ^ 3 * y ^ 3) := by rw [hz, hy, hx]
      _ = (x * y * z) ^ 3 := by ring
  exact ⟨x, y, z, hx, hy, hz, by linarith, hy_odd, hz_odd, hcop_yz, ht⟩

/-- **Euler's descent theorem**: if `a, b` are coprime odd integers satisfying
`a ^ 3 + b ^ 3 = 2 * c ^ 3`, then `a = b` or `a = -b`. -/
theorem euler_sum_two_cubes_eq_two_mul_cube {a b c : ℤ} (hcop : Int.gcd a b = 1)
    (ha : Odd a) (hb : Odd b) (heq : a ^ 3 + b ^ 3 = 2 * c ^ 3) :
    a = b ∨ a = -b := by
  suffices h : ∀ N : ℕ, ∀ a b c : ℤ, c.natAbs = N → Int.gcd a b = 1 →
      Odd a → Odd b → a ^ 3 + b ^ 3 = 2 * c ^ 3 → a = b ∨ a = -b from
    h c.natAbs a b c rfl hcop ha hb heq
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c hN hcop ha hb heq
    by_cases hc0 : c = 0
    · exact Or.inr (int_cube_inj (by rw [hc0] at heq; linarith))
    by_contra hne; push Not at hne; obtain ⟨hab, hanb⟩ := hne
    obtain ⟨r, hr⟩ : (2 : ℤ) ∣ a + b := by
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩; exact ⟨k + l + 1, by ring⟩
    obtain ⟨s, hs⟩ : (2 : ℤ) ∣ a - b := by
      rcases ha with ⟨k, rfl⟩; rcases hb with ⟨l, rfl⟩; exact ⟨k - l, by ring⟩
    have ha_rs : a = r + s := by omega
    have hb_rs : b = r - s := by omega
    have hr0 : r ≠ 0 := by omega
    have hs0 : s ≠ 0 := by omega
    have hpar : Odd (r + s) := ha_rs ▸ ha
    have hcop_rs : Int.gcd r s = 1 := Int.isCoprime_iff_gcd_eq_one.mp <| by
      obtain ⟨p, q, hpq⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      exact ⟨p + q, p - q, by rw [ha_rs, hb_rs] at hpq; linarith⟩
    have hcube : c ^ 3 = r * (r ^ 2 + 3 * s ^ 2) := by
      have : 2 * c ^ 3 = 2 * (r * (r ^ 2 + 3 * s ^ 2)) := by rw [← heq, ha_rs, hb_rs]; ring
      linarith
    -- Unified descent step from `c = k * t * w` and `u_0 ^ 2 + 3 * v_0 ^ 2 = w ^ 3`
    have hfinish : ∀ (A B t w k : ℤ), IsCoprime A B → Odd (A + B) → A ≠ 0 → B ≠ 0 →
        A - B ≠ 0 → 4 ≤ w ^ 3 → 1 ≤ k.natAbs → A * ((A - B) * (A + B)) = t ^ 3 →
        c = k * t * w → False := by
      intro A B t w k hAB hAB_o hA0 hB0 hAmB hw3 hk ht3 hctw
      have hw2 : 2 ≤ w := by
        by_contra hlt; have : w ≤ 1 := by omega
        rcases le_or_gt w 0 with h0 | h0
        · nlinarith [sq_nonneg w]
        · have hw1 : w = 1 := by omega
          subst hw1; norm_num at hw3
      obtain ⟨x, y, z, hx, hy, hz, hnew, hy_o, hz_o, hcop_yz, htxyz⟩ :=
        euler_cube_triple hAB hAB_o ht3
      have hx0 : x ≠ 0 := fun h0 => hA0 (by rw [h0] at hx; simpa using hx)
      have hy0 : y ≠ 0 := fun h0 => (Int.not_even_iff_odd.mpr hAB_o) ⟨0, by rw [h0] at hy; omega⟩
      have hz0 : z ≠ 0 := fun h0 => hAmB (by rw [h0] at hz; simpa using hz)
      have hlt : x.natAbs < N := by
        rw [← hN, hctw, htxyz]; simp only [Int.natAbs_mul]
        have hx1 : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hx0
        have hyz : 1 ≤ y.natAbs * z.natAbs :=
          Nat.mul_pos (Int.natAbs_pos.mpr hy0) (Int.natAbs_pos.mpr hz0)
        have hw2' : 2 ≤ w.natAbs := by omega
        have hstep : 2 * x.natAbs ≤ (k.natAbs * (y.natAbs * z.natAbs) * w.natAbs) * x.natAbs :=
          Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_pos hk hyz])
        have hrew : k.natAbs * (x.natAbs * y.natAbs * z.natAbs) * w.natAbs =
            (k.natAbs * (y.natAbs * z.natAbs) * w.natAbs) * x.natAbs := by ring
        omega
      rcases ih x.natAbs hlt y z x rfl hcop_yz hy_o hz_o hnew with h1 | h1
      · have : y ^ 3 = z ^ 3 := by rw [h1]
        exact hB0 (by linarith)
      · have : y ^ 3 = (-z) ^ 3 := by rw [h1]
        exact hA0 (by linarith)
    have hmn_props : ∀ u v m n : ℤ, Int.gcd u v = 1 → Odd (u + v) →
        u = m * (m ^ 2 - 9 * n ^ 2) → v = 3 * n * (m ^ 2 - n ^ 2) →
        Int.gcd m n = 1 ∧ Odd (m + n) := fun u v m n hcop_uv hpar_uv hm hn => by
      have hcop_mn : Int.gcd m n = 1 := by
        have hd1 : ((Int.gcd m n : ℕ) : ℤ) ∣ u := hm ▸ dvd_mul_of_dvd_left (Int.gcd_dvd_left m n) _
        have hd2 : ((Int.gcd m n : ℕ) : ℤ) ∣ v :=
          hn ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.gcd_dvd_right m n) 3) _
        have hg := Int.dvd_gcd hd1 hd2; rw [hcop_uv] at hg; exact Nat.eq_one_of_dvd_one hg
      refine ⟨hcop_mn, ?_⟩; by_contra he
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)
      have h2u : (2 : ℤ) ∣ u := by
        rw [hm, show m ^ 2 - 9 * n ^ 2 = (m - 3 * n) * (m + 3 * n) by ring]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨k + n, by omega⟩ _) _
      have h2v : (2 : ℤ) ∣ v := by
        rw [hn, show m ^ 2 - n ^ 2 = (m - n) * (m + n) by ring]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨k - n, by omega⟩ _) _
      exact (Int.not_even_iff_odd.mpr hpar_uv) (even_iff_two_dvd.mpr (dvd_add h2u h2v))
    by_cases h3r : (3 : ℤ) ∣ r
    · obtain ⟨r₁, rfl⟩ := h3r
      have hr₁0 : r₁ ≠ 0 := by omega
      have h3ns : ¬ (3 : ℤ) ∣ s := fun h3s => by
        have hg : (3 : ℕ) ∣ (3 * r₁).gcd s := Int.dvd_gcd (dvd_mul_right (3 : ℤ) r₁) h3s
        rw [hcop_rs] at hg; norm_num at hg
      have hcop_sr₁ : Int.gcd s r₁ = 1 := Int.isCoprime_iff_gcd_eq_one.mp <| by
        obtain ⟨p, q, hpq⟩ :=
          Int.isCoprime_iff_gcd_eq_one.mpr hcop_rs; exact ⟨q, 3 * p, by linarith⟩
      have hpar_sr₁ : Odd (s + r₁) := by rcases hpar with ⟨t, ht⟩; exact ⟨t - r₁, by omega⟩
      have hcube' : c ^ 3 = (9 * r₁) * (s ^ 2 + 3 * r₁ ^ 2) := by linarith
      have hcop_fac : IsCoprime (9 * r₁) (s ^ 2 + 3 * r₁ ^ 2) := by
        have h1 : IsCoprime r₁ (s ^ 2 + 3 * r₁ ^ 2) := by
          obtain ⟨p, q, hpq⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr hcop_sr₁).symm.pow_right (n := 2)
          exact ⟨p - 3 * q * r₁, q, by linarith⟩
        have h3nd : ¬ (3 : ℤ) ∣ s ^ 2 + 3 * r₁ ^ 2 := fun hd =>
          h3ns (Int.prime_three.dvd_of_dvd_pow ((dvd_add_left (dvd_mul_right 3 _)).mp hd))
        have h9 := (Int.prime_three.coprime_iff_not_dvd.mpr h3nd).pow_left (m := 2)
        norm_num at h9; exact h9.mul_left h1
      obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_fac hcube'.symm
      obtain ⟨t, rfl⟩ : (3 : ℤ) ∣ u := Int.prime_three.dvd_of_dvd_pow (n := 3) ⟨3 * r₁, by linarith⟩
      obtain ⟨m, n, hm, hn⟩ := sq_add_three_mul_sq_eq_cube hcop_sr₁ hpar_sr₁ h3ns hw
      obtain ⟨hcop_mn, hpar_mn⟩ := hmn_props s r₁ m n hcop_sr₁ hpar_sr₁ hm hn
      exact hfinish n m (-t) w (-3) (Int.isCoprime_iff_gcd_eq_one.mpr hcop_mn).symm
        (by simpa [add_comm] using hpar_mn)
        (fun h0 => hr₁0 (by rw [h0] at hn; simpa using hn))
        (fun h0 => hs0 (by rw [h0] at hm; simpa using hm))
        (fun h0 => hr₁0 (by rw [show m = n by omega] at hn; simpa using hn))
        (by nlinarith [sq_pos_of_ne_zero hs0, sq_pos_of_ne_zero hr₁0]) (by decide)
        (by linarith) (int_cube_inj (by rw [hcube', hw, hu]; ring))
    · have hcop_fac : IsCoprime r (r ^ 2 + 3 * s ^ 2) := by
        obtain ⟨p, q, hpq⟩ := ((Int.prime_three.coprime_iff_not_dvd.mpr h3r).symm).mul_right
          ((Int.isCoprime_iff_gcd_eq_one.mpr hcop_rs).pow_right (n := 2))
        exact ⟨p - q * r, q, by linarith⟩
      obtain ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ := int_exists_cube_of_mul_eq_cube hcop_fac hcube.symm
      obtain ⟨m, n, hm, hn⟩ := sq_add_three_mul_sq_eq_cube hcop_rs hpar h3r hw
      obtain ⟨hcop_mn, hpar_mn⟩ := hmn_props r s m n hcop_rs hpar hm hn
      have h3nm : ¬ (3 : ℤ) ∣ m := fun h3m => h3r (hm ▸ dvd_mul_of_dvd_left h3m _)
      have hcop_m3n : IsCoprime m (3 * n) :=
        ((Int.prime_three.coprime_iff_not_dvd.mpr h3nm).symm).mul_right
          (Int.isCoprime_iff_gcd_eq_one.mpr hcop_mn)
      exact hfinish m (3 * n) u w 1 hcop_m3n
        (by rcases hpar_mn with ⟨k, hk⟩; exact ⟨k + n, by omega⟩)
        (fun h0 => hr0 (by rw [h0] at hm; simpa using hm))
        (fun h0 => hs0 (by rw [show n = 0 by omega] at hn; simpa using hn))
        (fun h0 => hr0 (by rw [show m = 3 * n by omega] at hm; ring_nf at hm; exact hm))
        (by nlinarith [sq_pos_of_ne_zero hr0, sq_pos_of_ne_zero hs0]) (by decide)
        (by rw [← hu, hm]; ring) (int_cube_inj (by rw [hcube, hw, hu]; ring))

/-- **Euler's theorem (1738)**: for nonzero integers `x, y`, `x ^ 2 - y ^ 3 = 1` holds if and
only if `(x = 3 ∨ x = -3) ∧ y = 2`. -/
theorem euler_catalan {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ 2 - y ^ 3 = 1 ↔ (x = 3 ∨ x = -3) ∧ y = 2 := by
  refine ⟨fun heq => ?_, by rintro ⟨rfl | rfl, rfl⟩ <;> norm_num⟩
  have hodd_case : ∀ x' : ℤ, x' ^ 2 - y ^ 3 = 1 → (4 : ℤ) ∣ x' + 1 → x' = 3 ∧ y = 2 := by
    intro x' heq' ⟨t₁, ht₁⟩
    have hs : x' - 1 = 2 * (2 * t₁ - 1) := by omega
    have hfac' : (x' - 1) * (x' + 1) = y ^ 3 := by linarith
    obtain ⟨y₁, hy₁⟩ : (2 : ℤ) ∣ y := Int.prime_two.dvd_of_dvd_pow (n := 3)
      ⟨4 * (2 * t₁ - 1) * t₁, by rw [← hfac', hs, ht₁]; ring⟩
    have hst : (2 * t₁ - 1) * t₁ = y₁ ^ 3 := by
      have : 8 * ((2 * t₁ - 1) * t₁) = 8 * y₁ ^ 3 := by
        calc 8 * ((2 * t₁ - 1) * t₁) = (x' - 1) * (x' + 1) := by rw [hs, ht₁]; ring
          _ = (2 * y₁) ^ 3 := by rw [hfac', hy₁]
          _ = 8 * y₁ ^ 3 := by ring
      linarith
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := int_exists_cube_of_mul_eq_cube ⟨-1, 2, by ring⟩ hst
    have hu_odd : Odd u := by
      by_contra he
      have : (2 : ℤ) ∣ 2 * t₁ - 1 :=
        hu ▸ dvd_pow (even_iff_two_dvd.mp (Int.not_odd_iff_even.mp he)) (by decide)
      omega
    rcases euler_sum_two_cubes_eq_two_mul_cube (by simp) hu_odd (by decide)
        (by linarith : u ^ 3 + 1 ^ 3 = 2 * v ^ 3) with h1 | h1
    · have hx3 : x' = 3 := by rw [h1] at hu; omega
      exact ⟨hx3, int_cube_inj (by rw [hx3] at heq'; linarith)⟩
    · rw [h1] at hu; have : x' = -1 := by omega
      exact (hy (int_cube_inj (by rw [this] at heq'; linarith))).elim
  by_cases hxe : Even x
  · have hcop : IsCoprime (x - 1) (x + 1) :=
      isCoprime_diff_sum_odd isCoprime_one_right (by rcases hxe with ⟨k, rfl⟩; exact ⟨k, by omega⟩)
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
      int_exists_cube_of_mul_eq_cube hcop (by linarith : (x - 1) * (x + 1) = y ^ 3)
    have hdiff : (v - u) * (v ^ 2 + v * u + u ^ 2) = 2 := by linarith
    have hpos : 1 ≤ v ^ 2 + v * u + u ^ 2 := by
      have : 0 ≤ v ^ 2 + v * u + u ^ 2 := by nlinarith [sq_nonneg (2 * v + u), sq_nonneg u]
      have : v ^ 2 + v * u + u ^ 2 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdiff; norm_num at hdiff
      omega
    have hle : v - u ≤ 2 := by nlinarith
    have hge : 1 ≤ v - u := by nlinarith
    interval_cases hvu : v - u
    · have h1 : 3 * u ^ 2 + 3 * u = 1 := by nlinarith
      omega
    · have hu1 : u = -1 := by nlinarith
      exact (hx (by rw [hu1] at hu; linarith)).elim
  · have h4 : (4 : ℤ) ∣ x + 1 ∨ (4 : ℤ) ∣ -x + 1 := by
      rcases Int.not_even_iff_odd.mp hxe with ⟨k, rfl⟩
      rcases Int.emod_two_eq_zero_or_one k with hk | hk
      · exact Or.inr ⟨-(k / 2), by omega⟩
      · exact Or.inl ⟨(k + 1) / 2, by omega⟩
    rcases h4 with h4p | h4n
    · obtain ⟨hx3, hy2⟩ := hodd_case x heq h4p; exact ⟨Or.inl hx3, hy2⟩
    · obtain ⟨hx3, hy2⟩ := hodd_case (-x) (by linarith) h4n; exact ⟨Or.inr (by omega), hy2⟩

/-! ### Section 4: Nagell's divisibility theorem (1921) for `p = 2` -/

private def pellPair (u : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => let p := pellPair u n; (u * p.1 + (u ^ 2 - 1) * p.2, p.1 + u * p.2)

private lemma pellPair_eq {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    (pellPair u n).1 ^ 2 = (u ^ 2 - 1) * (pellPair u n).2 ^ 2 + 1 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair]
    zify [show 1 ≤ u ^ 2 by nlinarith] at ih ⊢; nlinarith

private lemma pellPair_add {u : ℕ} (m n : ℕ) :
    (pellPair u (m + n)).1 =
      (pellPair u m).1 * (pellPair u n).1 + (u ^ 2 - 1) * (pellPair u m).2 * (pellPair u n).2 ∧
    (pellPair u (m + n)).2 =
      (pellPair u m).1 * (pellPair u n).2 + (pellPair u m).2 * (pellPair u n).1 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih => rw [Nat.add_succ]; simp only [pellPair, ih.1, ih.2]; constructor <;> ring

private lemma pellPair_parity {u : ℕ} (hu : Odd u) (n : ℕ) :
    Odd (pellPair u n).1 ∧ (pellPair u n).2 % 2 = n % 2 := by
  have hd : 2 ∣ u ^ 2 - 1 := by
    obtain ⟨k, rfl⟩ := hu
    have h1 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
    have h2 : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
    exact ⟨2 * k ^ 2 + 2 * k, by omega⟩
  induction n with
  | zero => exact ⟨⟨0, rfl⟩, rfl⟩
  | succ n ih =>
    simp only [pellPair]; obtain ⟨k1, hk1⟩ := hu; obtain ⟨k2, hk2⟩ := ih.1; obtain ⟨k3, hk3⟩ := hd
    refine ⟨⟨2 * k1 * k2 + k1 + k2 + k3 * (pellPair u n).2, by rw [hk2, hk3, hk1]; ring⟩, ?_⟩
    have : (u * (pellPair u n).2) % 2 = (pellPair u n).2 % 2 := by
      rw [Nat.mul_mod, show u % 2 = 1 by omega, one_mul, Nat.mod_mod]
    omega

private lemma pellPair_two_pow_dvd {u : ℕ} (hu : Odd u) :
    ∀ n r : ℕ, 0 < n → 2 ^ r ∣ (pellPair u n).2 → 2 ^ r ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hn hdvd
    cases r with
    | zero => exact one_dvd n
    | succ r =>
      have h2B : 2 ∣ (pellPair u n).2 := dvd_trans ⟨2 ^ r, by rw [pow_succ]; ring⟩ hdvd
      have hpar := (pellPair_parity hu n).2
      obtain ⟨m, rfl⟩ : 2 ∣ n := by omega
      have hdouble : (pellPair u (2 * m)).2 = 2 * (pellPair u m).1 * (pellPair u m).2 := by
        rw [two_mul, (pellPair_add m m).2]; ring
      rw [hdouble, pow_succ', mul_assoc] at hdvd
      have hr := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
      have hcop : Nat.Coprime (2 ^ r) (pellPair u m).1 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          (Nat.not_even_iff_odd.mpr (pellPair_parity hu m).1) (even_iff_two_dvd.mpr h)).pow_left r
      rw [pow_succ']
      exact mul_dvd_mul_left 2 (ih m (by omega) r (by omega) (hcop.dvd_of_dvd_mul_left hr))

private lemma pellPair_complete {u : ℕ} (hu : 2 ≤ u) :
    ∀ B A : ℕ, A ^ 2 = (u ^ 2 - 1) * B ^ 2 + 1 → ∃ n : ℕ, pellPair u n = (A, B) := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro A heq
    by_cases hB0 : B = 0
    · subst hB0; exact ⟨0, by simp [pellPair, show A = 1 by nlinarith]⟩
    have hB_pos : 1 ≤ B := by omega
    have huB : A ≤ u * B := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
      (by zify [show 1 ≤ u ^ 2 by nlinarith] at heq ⊢; nlinarith)
    have huA : (u ^ 2 - 1) * B ≤ u * A := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
      (by zify [show 1 ≤ u ^ 2 by nlinarith] at heq ⊢; nlinarith)
    set A' := u * A - (u ^ 2 - 1) * B; set B' := u * B - A
    have hB'_lt : B' < B := by
      have h2 : (u - 1) * B < A := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (by zify [show 1 ≤ u by omega, show 1 ≤ u ^ 2 by nlinarith] at heq ⊢; nlinarith)
      have : (u - 1) * B + B = u * B := by zify [show 1 ≤ u by omega]; ring
      omega
    have hA'z : (A' : ℤ) = (u : ℤ) * A - ((u : ℤ) ^ 2 - 1) * B := by
      zify [A', huA, show 1 ≤ u ^ 2 by nlinarith]
    have hB'z : (B' : ℤ) = (u : ℤ) * B - A := by zify [B', huB]
    have heq' : A' ^ 2 = (u ^ 2 - 1) * B' ^ 2 + 1 := by
      zify [show 1 ≤ u ^ 2 by nlinarith] at heq ⊢; rw [hA'z, hB'z]; nlinarith
    obtain ⟨n, hn⟩ := ih B' hB'_lt A' heq'
    refine ⟨n + 1, ?_⟩; simp only [pellPair, hn]; ext
    · change u * A' + (u ^ 2 - 1) * B' =
      A; zify [show 1 ≤ u ^ 2 by nlinarith]; rw [hA'z, hB'z]; ring
    · change A' + u * B' = B; zify; rw [hA'z, hB'z]; ring

private lemma pellPair_lower {u : ℕ} (hu : 2 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    (2 * u - 1) ^ (n - 1) ≤ (pellPair u n).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k with
  | zero => simp [pellPair]
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hA : (u - 1) * (pellPair u (k + 1)).2 ≤ (pellPair u (k + 1)).1 :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (by
        have heq := pellPair_eq (u := u) (by omega) (k + 1)
        zify [show 1 ≤ u by omega, show 1 ≤ u ^ 2 by nlinarith] at heq ⊢; nlinarith)
    have hstep : (2 * u - 1) * (pellPair u (k + 1)).2 ≤ (pellPair u (k + 2)).2 := by
      change (2 * u - 1) * (pellPair u (k + 1)).2 ≤
        (pellPair u (k + 1)).1 + u * (pellPair u (k + 1)).2
      have : (2 * u - 1) * (pellPair u (k + 1)).2 =
          (u - 1) * (pellPair u (k + 1)).2 + u * (pellPair u (k + 1)).2 := by
        zify [show 1 ≤ u by omega, show 1 ≤ 2 * u by omega]; ring
      omega
    calc (2 * u - 1) ^ (k + 1) = (2 * u - 1) * (2 * u - 1) ^ k := by rw [pow_succ']
      _ ≤ (2 * u - 1) * (pellPair u (k + 1)).2 := Nat.mul_le_mul_left _ ih
      _ ≤ (pellPair u (k + 2)).2 := hstep

private lemma int_add_one_dvd_quot_sub {y q : ℕ} (hq : Odd q) :
    ((y : ℤ) + 1) ∣ (((y ^ q + 1) / (y + 1) : ℕ) : ℤ) - (q : ℤ) := by
  have hdvd : y + 1 ∣ y ^ q + 1 := by simpa [one_pow] using hq.nat_add_dvd_pow_add_pow y 1
  have hsum : ((y : ℤ) + 1) * ∑ i ∈ Finset.range q, (-y : ℤ) ^ i = (y : ℤ) ^ q + 1 := by
    have := geom_sum_mul (-y : ℤ) q; rw [hq.neg_pow (y : ℤ)] at this; linarith
  have hQ_eq : (((y ^ q + 1) / (y + 1) : ℕ) : ℤ) = ∑ i ∈ Finset.range q, (-y : ℤ) ^ i :=
    mul_left_cancel₀ (by positivity : (y : ℤ) + 1 ≠ 0)
      (by rw [hsum]; exact_mod_cast Nat.mul_div_cancel' hdvd)
  rw [hQ_eq, show (q : ℤ) = ∑ _i ∈ Finset.range q, (1 : ℤ) by simp, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  have hsub : ((y : ℤ) + 1) ∣ (-y : ℤ) - 1 := ⟨-1, by ring⟩
  exact dvd_trans hsub (by simpa using sub_dvd_pow_sub_pow (-y : ℤ) 1 i)

private lemma nagell_two_core {q x y : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (heq : x ^ 2 = y ^ q + 1) :
    2 ∣ y ∧ Nat.gcd (y + 1) ((y ^ q + 1) / (y + 1)) = q := by
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by obtain ⟨k, hk⟩ := hq_odd; have := hq.two_le; omega
  have h2y : 2 ∣ y := by
    by_contra hy_odd
    have hxo : Even x := by
      have hyq_odd : Odd (y ^ q) := (Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])).pow
      obtain ⟨k, hk⟩ := hyq_odd
      exact even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨k + 1, by omega⟩)
    have hfac : (x - 1) * (x + 1) = y ^ q := by zify [hx] at heq ⊢; nlinarith
    have hcop : IsUnit (gcd (x - 1) (x + 1)) := by
      rw [Nat.isUnit_iff]; change Nat.gcd (x - 1) (x + 1) = 1
      have hdvd2 : Nat.gcd (x - 1) (x + 1) ∣ 2 := by
        have h3 := Nat.dvd_sub (Nat.gcd_dvd_right (x - 1) (x + 1)) (Nat.gcd_dvd_left (x - 1) (x +
          1))
        rwa [show x + 1 - (x - 1) = 2 by omega] at h3
      have hnd2 : ¬ 2 ∣ Nat.gcd (x - 1) (x + 1) := fun h => by
        have := dvd_trans h (Nat.gcd_dvd_left (x - 1) (x + 1))
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hxo; omega
      have hle := Nat.le_of_dvd (by decide) hdvd2
      have hpos := Nat.gcd_pos_of_pos_right (x - 1) (by omega : 0 < x + 1)
      interval_cases h : Nat.gcd (x - 1) (x + 1)
      · rfl
      · exact (hnd2 (dvd_refl 2)).elim
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hcop hfac
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd (x + 1) (x - 1)) by rwa [gcd_comm])
      (show (x + 1) * (x - 1) = y ^ q by rw [mul_comm]; exact hfac)
    have ha_pos : 0 < a := by
      by_contra h0; rw [show a = 0 by omega, zero_pow hq.ne_zero] at ha
      have : x ^ 2 = 1 := by rw [show x = 1 by omega]; norm_num
      have := Nat.one_le_pow q y hy; omega
    have hab : a < b := by
      by_contra hge; have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) q; omega
    have hgt := nat_pow_sub_pow_gt (p := q) ha_pos hab (by omega)
    have hge1 := Nat.one_le_pow (q - 1) a ha_pos
    omega
  refine ⟨h2y, ?_⟩
  have hdvd_y1 : y + 1 ∣ y ^ q + 1 := by simpa [one_pow] using hq_odd.nat_add_dvd_pow_add_pow y 1
  set Q := (y ^ q + 1) / (y + 1)
  have hQ_mul : (y + 1) * Q = x ^ 2 := by rw [Nat.mul_div_cancel' hdvd_y1, ← heq]
  have hgcd_dvd : Nat.gcd (y + 1) Q ∣ q := Int.natCast_dvd_natCast.mp <| by
    have h1 : ((Nat.gcd (y + 1) Q : ℕ) : ℤ) ∣ (y : ℤ) + 1 := by
      exact_mod_cast Nat.gcd_dvd_left (y + 1) Q
    have h2 : ((Nat.gcd (y + 1) Q : ℕ) : ℤ) ∣ (Q : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right (y + 1) Q
    have h3 : ((y : ℤ) + 1) ∣ (Q : ℤ) - (q : ℤ) := int_add_one_dvd_quot_sub hq_odd
    simpa using dvd_sub h2 (dvd_trans h1 h3)
  rcases hq.eq_one_or_self_of_dvd _ hgcd_dvd with hgcd1 | hgcdq
  · exfalso
    obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (by rw [Nat.isUnit_iff]; exact hgcd1) hQ_mul
    have hu_odd : Odd u := by
      by_contra he
      have h2u2 := dvd_pow (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)) (by decide : 2 ≠ 0)
      obtain ⟨t, ht⟩ := h2y; omega
    have hu3 : 3 ≤ u := by
      obtain ⟨k, hk⟩ := hu_odd; have : 1 < u := by nlinarith
      omega
    have hy_eq : y = u ^ 2 - 1 := by omega
    have h8y : 8 ∣ y := by
      obtain ⟨k, hk⟩ := hu_odd
      have hsq : u ^ 2 = 4 * k * (k + 1) + 1 := by rw [hk]; ring
      have h1 : y = 4 * k * (k + 1) := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by rw [h1]; ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by rw [h1]; ring⟩
    set k := (q - 1) / 2; have hqk : q = 2 * k + 1 := by obtain ⟨j, hj⟩ := hq_odd; omega
    have hpell_eq : x ^ 2 = (u ^ 2 - 1) * (y ^ k) ^ 2 + 1 := by
      rw [← hy_eq, ← pow_mul, ← pow_succ', show k * 2 + 1 = q by omega, heq]
    obtain ⟨n, hn⟩ := pellPair_complete (by omega : 2 ≤ u) (y ^ k) x hpell_eq
    have hBn : (pellPair u n).2 = y ^ k := by rw [hn]
    have hn_pos : 1 ≤ n := by
      by_contra h0; rw [show n = 0 by omega] at hBn; simp [pellPair] at hBn
      exact (pow_ne_zero k hy.ne') hBn.symm
    have hn_le : n ≤ 2 * k := by
      by_cases hn1 : n = 1; · omega
      have hlow := pellPair_lower (by omega : 2 ≤ u) hn_pos; rw [hBn] at hlow
      have hsq : ((2 * u - 1) ^ 2) ^ (n - 1) ≤ y ^ (2 * k) := by
        rw [← pow_mul, mul_comm 2 (n - 1), pow_mul, mul_comm 2 k, pow_mul]
        exact Nat.pow_le_pow_left hlow 2
      have hy_lt : y < (2 * u - 1) ^ 2 := by
        zify [hy_eq, show 1 ≤ u ^ 2 by nlinarith, show 1 ≤ 2 * u by omega]; nlinarith
      have hlt2 := lt_of_lt_of_le (Nat.pow_lt_pow_left hy_lt (by omega)) hsq
      have := (Nat.pow_lt_pow_iff_right (by nlinarith [hy_eq] : 1 < y)).mp hlt2; omega
    have h8k_le : 8 ^ k ≤ n := by
      have h2_3k : 2 ^ (3 * k) ∣ (pellPair u n).2 := by
        rw [hBn, pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num]; exact pow_dvd_pow_of_dvd h8y k
      have hdvd_n := pellPair_two_pow_dvd hu_odd n (3 * k) hn_pos h2_3k
      rw [pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num] at hdvd_n
      exact Nat.le_of_dvd hn_pos hdvd_n
    have h8_gt : ∀ j : ℕ, 1 ≤ j → 2 * j < 8 ^ j := fun j hj => by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      induction m with | zero => norm_num | succ m ih => rw [pow_succ]; omega
    exact absurd (le_trans h8k_le hn_le) (not_le_of_gt (h8_gt k (by omega)))
  · exact hgcdq

/-- **Nagell's divisibility theorem (1921)** for `p = 2`: if `q` is an odd prime and
`x, y` are positive natural numbers satisfying `x ^ 2 = y ^ q + 1`, then `2 ∣ y` and `q ∣ x`. -/
theorem nagell_two_catalan_dvd {q x y : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (heq : x ^ 2 = y ^ q + 1) :
    2 ∣ y ∧ q ∣ x := by
  obtain ⟨h2y, hgcd_q⟩ := nagell_two_core hq hq2 hx hy heq
  have hq_odd := hq.odd_of_ne_two hq2
  have hdvd_y1 : y + 1 ∣ y ^ q + 1 := by simpa [one_pow] using hq_odd.nat_add_dvd_pow_add_pow y 1
  have hq_y1 : q ∣ y + 1 := hgcd_q ▸ Nat.gcd_dvd_left (y + 1) ((y ^ q + 1) / (y + 1))
  exact ⟨h2y, hq.dvd_of_dvd_pow (heq ▸ dvd_trans hq_y1 hdvd_y1)⟩

/-- Canonical Nagell factorizations for `x ^ 2 = y ^ q + 1` with `q` an odd prime and
`0 < x, y`. -/
theorem nagell_two_catalan_factors {q x y : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 0 < x) (hy : 0 < y) (heq : x ^ 2 = y ^ q + 1) :
    ∃ u v a b : ℕ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      y + 1 = q * u ^ 2 ∧ (y ^ q + 1) / (y + 1) = q * v ^ 2 ∧ x = q * u * v ∧
      (x : ℤ) + ε = 2 * (a : ℤ) ^ q ∧ (x : ℤ) - ε = 2 ^ (q - 1) * (b : ℤ) ^ q ∧
      y = 2 * a * b ∧ Odd a := by
  obtain ⟨h2y, hgcd_q⟩ := nagell_two_core hq hq2 hx hy heq
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by obtain ⟨k, hk⟩ := hq_odd; have := hq.two_le; omega
  have hdvd_y1 : y + 1 ∣ y ^ q + 1 := by simpa [one_pow] using hq_odd.nat_add_dvd_pow_add_pow y 1
  set Q := (y ^ q + 1) / (y + 1)
  have hQ_mul : (y + 1) * Q = x ^ 2 := by rw [Nat.mul_div_cancel' hdvd_y1, ← heq]
  obtain ⟨y1, hy1⟩ : q ∣ y + 1 := hgcd_q ▸ Nat.gcd_dvd_left (y + 1) Q
  obtain ⟨Q1, hQ1⟩ : q ∣ Q := hgcd_q ▸ Nat.gcd_dvd_right (y + 1) Q
  obtain ⟨x1, hx1⟩ : q ∣ x := hq.dvd_of_dvd_pow (heq ▸ dvd_trans ⟨y1, hy1⟩ hdvd_y1)
  have hmul1 : y1 * Q1 = x1 ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) <| by
    calc q ^ 2 * (y1 * Q1) = (q * y1) * (q * Q1) := by ring
      _ = (q * x1) ^ 2 := by rw [← hy1, ← hQ1, hQ_mul, hx1]
      _ = q ^ 2 * x1 ^ 2 := by ring
  have hcop1 : IsUnit (gcd y1 Q1) := by
    rw [Nat.isUnit_iff]; change Nat.gcd y1 Q1 = 1
    exact mul_left_cancel₀ hq.ne_zero (by rw [mul_one, ← Nat.gcd_mul_left, ← hy1, ← hQ1, hgcd_q])
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow hcop1 hmul1
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd Q1 y1) by rwa [gcd_comm]) (show Q1 * y1 =
      x1 ^ 2 by rw [mul_comm]; exact hmul1)
  have hx_uv : x = q * u * v := Nat.pow_left_injective (by decide : 2 ≠ 0) <| by
    calc x ^ 2 = (q * u ^ 2) * (q * v ^ 2) := by rw [← hQ_mul, hy1, hQ1, hu, hv]
      _ = (q * u * v) ^ 2 := by ring
  obtain ⟨y0, hy0⟩ := h2y
  have hx_odd : Odd x := by
    by_contra he
    have := dvd_pow (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)) (by decide : 2 ≠ 0)
    have := dvd_pow ⟨y0, hy0⟩ hq.ne_zero; omega
  have hfac_pm : ∀ (M N : ℕ), M * N = y ^ q → M % 4 = 2 → (M + 2 = N ∨ N + 2 = M) →
      ∃ a b : ℕ, M = 2 * a ^ q ∧ N = 2 ^ (q - 1) * b ^ q ∧ y = 2 * a * b ∧ Odd a := by
    intro M N hMN hM4 hdiff
    obtain ⟨M', hM'⟩ : 2 ∣ M := by omega
    have hM'_odd : Odd M' := by rw [Nat.odd_iff]; omega
    have h2q1_dvd : 2 ^ (q - 1) ∣ N := by
      have h1 : 2 ^ (q - 1) ∣ M' * N := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp <| by
        rw [← pow_succ', show q - 1 + 1 = q by omega, ← mul_assoc, ← hM', hMN, hy0, mul_pow]
        exact dvd_mul_right _ _
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        (Nat.not_even_iff_odd.mpr hM'_odd)
          (even_iff_two_dvd.mpr h)).pow_left _).dvd_of_dvd_mul_left h1
    obtain ⟨N', hN'⟩ := h2q1_dvd
    have hM'N' : M' * N' = y0 ^ q := mul_left_cancel₀ (by positivity : 2 ^ q ≠ 0) <| by
      calc 2 ^ q * (M' * N') = (2 * M') * (2 ^ (q - 1) * N') := by
            rw [show 2 ^ q = 2 * 2 ^ (q - 1) by rw [← pow_succ', show q - 1 + 1 = q by omega]]; ring
        _ = 2 ^ q * y0 ^ q := by rw [← hM', ← hN', hMN, hy0, mul_pow]
    have hcopMN' : IsUnit (gcd M' N') := by
      rw [Nat.isUnit_iff]; change Nat.gcd M' N' = 1; set g := Nat.gcd M' N'
      have h1 : g ∣ M' := Nat.gcd_dvd_left M' N'
      have h2d : g ∣ N / 2 := by
        have hN2 : N / 2 = 2 ^ (q - 2) * N' := by
          rw [hN', show 2 ^ (q - 1) = 2 * 2 ^ (q - 2) by
            rw [← pow_succ', show q - 2 + 1 = q - 1 by omega],
            mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
        rw [hN2]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right M' N') _
      refine Nat.eq_one_of_dvd_one ?_
      rcases hdiff with h | h
      · rw [show N / 2 = M' + 1 by omega] at h2d; exact (Nat.dvd_add_right h1).mp h2d
      · rw [show M' = N / 2 + 1 by omega] at h1; exact (Nat.dvd_add_right h2d).mp h1
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hcopMN' hM'N'
    obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd N' M') by rwa [gcd_comm]) (show N' * M' =
        y0 ^ q by rw [mul_comm]; exact hM'N')
    have hy_ab : y = 2 * a * b := Nat.pow_left_injective hq.ne_zero <| by
      calc y ^ q = (2 * a ^ q) * (2 ^ (q - 1) * b ^ q) := by rw [← hMN, hM', hN', ha, hb]
        _ = (2 * 2 ^ (q - 1)) * (a ^ q * b ^ q) := by ring
        _ = (2 * a * b) ^ q := by rw [← pow_succ', show q - 1 + 1 = q by omega]; ring
    have ha_odd : Odd a := by
      by_contra he
      exact (Nat.not_even_iff_odd.mpr hM'_odd) (even_iff_two_dvd.mpr
        (ha ▸ dvd_pow (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)) hq.ne_zero))
    exact ⟨a, b, by rw [hM', ha], by rw [hN', hb], hy_ab, ha_odd⟩
  have hxm1 : (x - 1) * (x + 1) = y ^ q := by zify [hx] at heq ⊢; nlinarith
  rcases (show (x + 1) % 4 = 2 ∨ (x - 1) % 4 = 2 by obtain ⟨k, rfl⟩ := hx_odd; omega) with h4 | h4
  · obtain ⟨a, b, hM, hN, hy_ab, ha_odd⟩ :=
      hfac_pm (x + 1) (x - 1) (by rw [mul_comm]; exact hxm1) h4 (Or.inr (by omega))
    refine ⟨u, v, a, b, 1, Or.inl rfl, by rw [hy1, hu], by rw [hQ1, hv], hx_uv,
      by exact_mod_cast hM, ?_, hy_ab, ha_odd⟩
    rw [show (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) by omega]; exact_mod_cast hN
  · obtain ⟨a, b, hM, hN, hy_ab, ha_odd⟩ := hfac_pm (x - 1) (x + 1) hxm1 h4 (Or.inl (by omega))
    refine ⟨u, v, a, b, -1, Or.inr rfl, by rw [hy1, hu], by rw [hQ1, hv], hx_uv, ?_, ?_, hy_ab,
      ha_odd⟩
    · rw [show (x : ℤ) + (-1) = ((x - 1 : ℕ) : ℤ) by omega]; exact_mod_cast hM
    · rw [show (x : ℤ) - (-1) = ((x + 1 : ℕ) : ℤ) by omega]; exact_mod_cast hN

/-! ### Section 5: Ko Chao's quadratic reciprocity obstruction -/

open scoped NumberTheorySymbols in
/-- **Ko Chao's quadratic reciprocity obstruction**: for every prime `q ≥ 5` and positive
natural numbers `x, y` satisfying `x ^ 2 = y ^ q + 1`, we have `q % 8 = 1 ∨ q % 8 = 7`. -/
theorem koChao_mod_eight {q x y : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hx : 0 < x) (hy : 0 < y) (heq : x ^ 2 = y ^ q + 1) :
    q % 8 = 1 ∨ q % 8 = 7 := by
  have hq2 : q ≠ 2 := by omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨u, v, a, b, ε, hε, hy1, _, hx_uv, hx_add, hx_sub, hy_ab, ha_odd⟩ :=
    nagell_two_catalan_factors hq hq2 hx hy heq
  have h8_a : (8 : ℤ) ∣ (a : ℤ) - ε := by
    have h8_aq : (8 : ℤ) ∣ (a : ℤ) ^ q - ε := by
      have hpow : (2 : ℤ) ^ (q - 1) = 2 * 2 ^ (q - 2) := by
        rw [← pow_succ', show q - 2 + 1 = q - 1 by omega]
      have hsub : (a : ℤ) ^ q - ε = 2 ^ (q - 2) * (b : ℤ) ^ q := by
        have h1 : 2 * (a : ℤ) ^ q - 2 * ε = 2 ^ (q - 1) * (b : ℤ) ^ q := by linarith
        rw [hpow] at h1; linarith
      rw [hsub]
      exact dvd_mul_of_dvd_left
        (by rw [show (8 : ℤ) = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) _
    obtain ⟨k, hk⟩ := hq_odd; obtain ⟨m, hm⟩ := ha_odd
    have ha2 : (8 : ℤ) ∣ (a : ℤ) ^ 2 - 1 := by
      have h1 : (a : ℤ) ^ 2 - 1 = 4 * (m : ℤ) * ((m : ℤ) + 1) := by rw [hm]; push_cast; ring
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t : ℤ) * (2 * t + 1), by rw [h1]; push_cast; ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by rw [h1]; push_cast; ring⟩
    have hpow : (8 : ℤ) ∣ (a : ℤ) ^ q - (a : ℤ) := by
      rw [show (a : ℤ) ^ q - (a : ℤ) = (a : ℤ) * (((a : ℤ) ^ 2) ^ k - 1 ^ k) by
        rw [hk, pow_succ, pow_mul, one_pow]; ring]
      exact dvd_mul_of_dvd_right (dvd_trans ha2 (sub_dvd_pow_sub_pow ((a : ℤ) ^ 2) 1 k)) _
    simpa using dvd_sub h8_aq hpow
  have hq_2a : (q : ℤ) ∣ 2 * (a : ℤ) - ε := by
    have h1 : (q : ℤ) ∣ 2 * (a : ℤ) ^ q - ε := by
      rw [show 2 * (a : ℤ) ^ q - ε = (x : ℤ) by linarith, hx_uv]; push_cast
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hflt : (q : ℤ) ∣ (a : ℤ) ^ q - (a : ℤ) := by
      have : Fact q.Prime := ⟨hq⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [ZMod.pow_card]
    simpa [mul_sub] using dvd_sub h1 (dvd_mul_of_dvd_right hflt 2)
  have hJ_qa : J((q : ℤ) | a) = 1 := by
    have hqu : (q : ℤ) * (u : ℤ) ^ 2 = 1 + (a : ℤ) * (2 * (b : ℤ)) := by
      have : (q : ℤ) * (u : ℤ) ^ 2 = 2 * (a : ℤ) * (b : ℤ) + 1 := by
        exact_mod_cast (show q * u ^ 2 = 2 * a * b + 1 by rw [← hy1, hy_ab])
      linarith
    have hcop_ua : Int.gcd (u : ℤ) a = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨(q : ℤ) * u, -2 * (b : ℤ), by linarith⟩
    calc J((q : ℤ) | a) = J((q : ℤ) * (u : ℤ) ^ 2 | a) := by
          rw [jacobiSym.mul_left, jacobiSym.sq_one' hcop_ua, mul_one]
      _ = J((1 : ℤ) | a) := jacobiSym.mod_left' (by rw [hqu, Int.add_mul_emod_self_left])
      _ = 1 := jacobiSym.one_left a
  have hJ_aq : J((a : ℤ) | q) = J(2 | q) * J(ε | q) := by
    have hmul : J(2 | q) * J((a : ℤ) | q) = J(ε | q) := by
      rw [← jacobiSym.mul_left]
      exact jacobiSym.mod_left'
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hq_2a))
    have h2sq : J(2 | q) ^ 2 = 1 := jacobiSym.sq_one (by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        (Nat.not_even_iff_odd.mpr hq_odd) (even_iff_two_dvd.mpr h))
    calc J((a : ℤ) | q) = J(2 | q) ^ 2 * J((a : ℤ) | q) := by rw [h2sq, one_mul]
      _ = J(2 | q) * (J(2 | q) * J((a : ℤ) | q)) := by ring
      _ = J(2 | q) * J(ε | q) := by rw [hmul]
  have hJ2 : J(2 | q) = 1 := by
    rcases hε with rfl | rfl
    · have ha4 : a % 4 = 1 := by obtain ⟨t, ht⟩ := h8_a; omega
      have hqr := jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd ha4
      rw [hJ_qa, hJ_aq, jacobiSym.one_left, mul_one] at hqr; exact hqr.symm
    · have ha4 : a % 4 = 3 := by obtain ⟨t, ht⟩ := h8_a; omega
      have hqr : J((q : ℤ) | a) = ZMod.χ₄ q * J((a : ℤ) | q) := by
        rw [jacobiSym.quadratic_reciprocity hq_odd ha_odd, mul_comm (q / 2) (a / 2), pow_mul,
          ZMod.neg_one_pow_div_two_of_three_mod_four ha4,
          ← ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hq_odd)]
      rw [hJ_qa, hJ_aq, jacobiSym.at_neg_one hq_odd] at hqr
      have hχ4_sq : (ZMod.χ₄ q) ^ 2 = 1 := by
        rw [← jacobiSym.at_neg_one hq_odd]; exact jacobiSym.sq_one (by simp)
      have : (ZMod.χ₄ q) ^ 2 * J(2 | q) = 1 := by linarith
      rwa [hχ4_sq, one_mul] at this
  rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight] at hJ2
  have hq2' : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hq8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases hq8 with h | h | h | h
  · exact Or.inl h
  · simp [hq2', h] at hJ2
  · simp [hq2', h] at hJ2
  · exact Or.inr h

/-- **Ko Chao's mod-8 strengthening when `4 ∣ y`**: for every prime `q ≥ 5` and positive
natural numbers `x, y` satisfying `x ^ 2 = y ^ q + 1` and `4 ∣ y`, we have `q % 8 = 1`. -/
theorem koChao_mod_eight_of_four_dvd {q x y : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hx : 0 < x) (hy : 0 < y) (heq : x ^ 2 = y ^ q + 1) (h4y : 4 ∣ y) :
    q % 8 = 1 := by
  have hq8 := koChao_mod_eight hq hq5 hx hy heq
  obtain ⟨u, _, _, _, _, _, hy1, _, _, _, _, _, _⟩ :=
    nagell_two_catalan_factors hq (by omega) hx hy heq
  have hu_odd : Odd u := by
    by_contra he
    have h2 := dvd_pow (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp he)) (by decide : 2 ≠ 0)
    have : 2 ∣ y := dvd_trans (by decide : 2 ∣ 4) h4y
    have : 2 ∣ y + 1 := hy1 ▸ dvd_mul_of_dvd_right h2 q; omega
  have hu2_mod4 : u ^ 2 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hu_odd
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hq4 : q % 4 = 1 := by
    have h1 : (q * u ^ 2) % 4 = 1 := by rw [← hy1]; obtain ⟨t, rfl⟩ := h4y; omega
    rwa [Nat.mul_mod, hu2_mod4, mul_one, Nat.mod_mod] at h1
  omega

/-! ### Section 6: Sharpness and domain witnesses -/

/-- Domain witness for Euler's theorem: `3 ^ 2 - 2 ^ 3 = 1` and `(-3) ^ 2 - 2 ^ 3 = 1`. -/
theorem euler_catalan_witness :
    (3 : ℤ) ^ 2 - 2 ^ 3 = 1 ∧ (-3 : ℤ) ^ 2 - 2 ^ 3 = 1 ∧ (3 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ 0 := by
  norm_num

/-- Sharpness witness showing `y ≠ 0` is essential in `lebesgue_catalan`. -/
theorem lebesgue_sharpness_y_zero (p : ℕ) : (1 : ℤ) ^ p - 0 ^ 2 = 1 := by simp

/-- Sharpness witness showing `x ≠ 0` is essential in `euler_catalan`. -/
theorem euler_sharpness_x_zero : (0 : ℤ) ^ 2 - (-1 : ℤ) ^ 3 = 1 ∧ (-1 : ℤ) ≠ 0 := by norm_num

/-- Domain witness for Nagell's divisibility theorem at `(q, x, y) = (3, 3, 2)`. -/
theorem nagell_two_three_witness :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ 0 < 3 ∧ 0 < 2 ∧ 3 ^ 2 = 2 ^ 3 + 1 ∧ 2 ∣ 2 ∧ 3 ∣ 3 := by
  refine ⟨Nat.prime_three, by decide, by decide, by decide, by norm_num, dvd_refl 2, dvd_refl 3⟩

end CatalanFoundation
