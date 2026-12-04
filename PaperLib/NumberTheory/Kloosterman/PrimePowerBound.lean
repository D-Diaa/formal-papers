module

public import PaperLib.NumberTheory.Sieve.Kloosterman

import PaperLib.NumberTheory.Kloosterman.StationaryPhase
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.Data.ZMod.Units

/-!
# Sharp Prime-Power Kloosterman Bounds, Universal Divisor Estimate, and Dyadic Sharpness Witness

Sharp archimedean upper bounds for odd and dyadic prime-power Kloosterman sums, universal
divisor-count bounds $\tau(p^m)\,\gcd(a, b, p^m)^{1/2}\,p^{m/2}$, and the explicit modulo-$64$
dyadic sharpness evaluation $S(1, 9; 64) = 16\sqrt{2}\cos(\pi / 16) > 16$, building on
`PaperLib.NumberTheory.Kloosterman.StationaryPhase`.

## Main declarations

- `Int.norm_kloostermanSum_odd_prime_pow_le_of_not_dvd`,
  `Int.norm_kloostermanSum_prime_pow_le_of_prime_bound`,
  `Int.norm_kloostermanSum_odd_prime_pow_le_of_prime_bound`: sharp odd prime-power bound
  $2\sqrt{\gcd(\gcd(a, b), p^m)}\,\sqrt{p^m}$ via common-$p$ induction.
- `Int.kloostermanSum_two_pow_even_diag`, `Int.kloostermanSum_two_pow_even_of_unit_mul_sq`,
  `Int.norm_kloostermanSum_sixteen_le`, `Int.norm_kloostermanSum_two_pow_le_of_not_dvd`,
  `Int.norm_kloostermanSum_two_pow_le`, `Int.norm_kloostermanSum_two_pow_le_two_of_le_four`:
  exact evaluation of even dyadic Kloosterman sums ($m = 2k \ge 6$), unconditional dyadic bound
  $2\sqrt{2}\sqrt{\gcd(\gcd(a, b), 2^m)}\,\sqrt{2^m}$, and sharper constant $2$ for $m \le 4$.
- `Int.norm_kloostermanSum_two_pow_le_card_divisors`,
  `Int.norm_kloostermanSum_prime_pow_le_card_divisors_of_prime_bound`: universal divisor-count
  bound $\tau(p^m)\sqrt{\gcd(\gcd(a, b), p^m)}\,\sqrt{p^m}$ for all primes $p$ and $m$.
- `Int.kloostermanSum_one_nine_sixtyFour`,
  `Int.kloostermanSum_one_nine_sixtyFour_eq_sqrt_two_mul_cos`,
  `Int.sixteen_lt_norm_kloostermanSum_one_nine_sixtyFour`: exact closed forms and strict lower
  bound $\|S(1, 9; 64)\| > 16 = 2\sqrt{64}$.
-/

public section

namespace Int

open Finset

/-! ### Sharp odd prime-power Kloosterman bound -/

/-- **Sharp prime-power bound for odd primes ($m \ge 2$, $\gcd(a, b, p) = 1$).** For any odd prime
$p$, $m \ge 2$, and $a, b \in \mathbb{Z}$ not both divisible by $p$,
$\|S(a, b; p^m)\| \le 2\sqrt{p^m}$. -/
theorem norm_kloostermanSum_odd_prime_pow_le_of_not_dvd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 2 ≤ m) {a b : ℤ} (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ‖kloostermanSum a b (p ^ m)‖ ≤ 2 * Real.sqrt ((p ^ m : ℕ)) := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [kloostermanSum_prime_pow_eq_zero_of_dvd_left hp hm ha (fun hb ↦ hab ⟨ha, hb⟩), norm_zero]
    positivity
  · by_cases hb : (p : ℤ) ∣ b
    · rw [kloostermanSum_prime_pow_eq_zero_of_dvd_right hp hm ha hb, norm_zero]; positivity
    · by_cases hsol : ∃ w₀ : (ZMod (p ^ (m / 2)))ˣ,
          (a : ZMod (p ^ (m / 2))) * (w₀ : ZMod (p ^ (m / 2))) ^ 2 = b
      · obtain ⟨w₀, hw₀⟩ := hsol
        obtain ⟨w, _, hw⟩ := ZMod.exists_unit_mul_sq_eq_of_prime_pow hp hp2
          (by omega : 1 ≤ m / 2) (Nat.div_le_self m 2) ha hw₀
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · have hk : 1 ≤ k := by omega
          rw [kloostermanSum_odd_prime_pow_even hp hp2 hk ha hw, norm_mul]
          have hpk : ‖(p ^ k : ℂ)‖ = (p : ℝ) ^ k := by simp
          have htri : ‖ZMod.stdExpChar (p ^ (2 * k))
                (2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))) +
              ZMod.stdExpChar (p ^ (2 * k))
                (-(2 * (a : ZMod (p ^ (2 * k))) * (w : ZMod (p ^ (2 * k)))))‖ ≤ 2 :=
            (norm_add_le _ _).trans (by rw [ZMod.norm_stdExpChar, ZMod.norm_stdExpChar]; norm_num)
          have hsqrt : Real.sqrt ((p ^ (2 * k) : ℕ) : ℝ) = (p : ℝ) ^ k := by
            rw [pow_mul', Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow]
          rw [hpk, hsqrt]; nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) k]
        · have hk : 1 ≤ k := by omega
          have : Fact p.Prime := ⟨hp⟩
          rw [kloostermanSum_odd_prime_pow_odd hp2 hk ha hw, norm_mul, norm_mul,
            norm_gaussSum_quadraticChar_prime hp2]
          have hpk : ‖(p ^ k : ℂ)‖ = (p : ℝ) ^ k := by simp
          have hnorm_q (x : ZMod p) : ‖(quadraticChar (ZMod p) x : ℂ)‖ ≤ 1 := by
            by_cases hx0 : x = 0
            · rw [hx0, MulChar.map_zero, Int.cast_zero, norm_zero]; norm_num
            · rcases quadraticChar_dichotomy hx0 with h1 | hn1 <;> [rw [h1]; rw [hn1]] <;> simp
          let x₀ : ZMod p := (a : ZMod p) *
            (ZMod.unitsMap (dvd_pow_self p (by omega : 2 * k + 1 ≠ 0)) w : ZMod p)
          have htri : ‖(quadraticChar (ZMod p) x₀ : ℂ) *
                ZMod.stdExpChar (p ^ (2 * k + 1))
                  (2 * (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1)))) +
              (quadraticChar (ZMod p) (-x₀) : ℂ) *
                ZMod.stdExpChar (p ^ (2 * k + 1))
                  (-(2 * (a : ZMod (p ^ (2 * k + 1))) * (w : ZMod (p ^ (2 * k + 1)))))‖ ≤ 2 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, ZMod.norm_stdExpChar, ZMod.norm_stdExpChar, mul_one, mul_one]
            linarith [hnorm_q x₀, hnorm_q (-x₀)]
          have hsqrt : Real.sqrt ((p ^ (2 * k + 1) : ℕ) : ℝ) = (p : ℝ) ^ k * Real.sqrt p := by
            rw [pow_succ, pow_mul', Nat.cast_mul, Real.sqrt_mul (by positivity),
              Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow]
          rw [hpk, hsqrt]
          have hnn : (0 : ℝ) ≤ (p : ℝ) ^ k * Real.sqrt p := by positivity
          nlinarith
      · rw [kloostermanSum_prime_pow_eq_zero_of_not_exists_unit_sq hp hm hsol, norm_zero]
        positivity

/-! ### Dyadic stationary-phase formula and sharp dyadic bounds -/

private def halfShiftUnit {n : ℕ} (hn : 3 ≤ n) : (ZMod (2 ^ n))ˣ :=
  have h0 : ((2 ^ (2 * (n - 1)) : ℕ) : ZMod (2 ^ n)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 (by omega))
  have hsq : (1 + (2 ^ (n - 1) : ZMod (2 ^ n))) * (1 + (2 ^ (n - 1) : ZMod (2 ^ n))) = 1 := by
    calc _ = 1 + ((2 ^ n : ℕ) : ZMod (2 ^ n)) + ((2 ^ (2 * (n - 1)) : ℕ) : ZMod (2 ^ n)) := by
          push_cast; rw [show 2 * (n - 1) = (n - 1) * 2 by ring, pow_mul, sq]
          have h2 : (2 : ZMod (2 ^ n)) * (2 : ZMod (2 ^ n)) ^ (n - 1) = (2 : ZMod (2 ^ n)) ^ n := by
            rw [← pow_succ', show n - 1 + 1 = n by omega]
          linear_combination h2
      _ = 1 := by rw [ZMod.natCast_self, h0, add_zero, add_zero]
  ⟨1 + (2 ^ (n - 1) : ZMod (2 ^ n)), 1 + (2 ^ (n - 1) : ZMod (2 ^ n)), hsq, hsq⟩

private lemma unit_sq_eq_one_iff_two_pow {n : ℕ} (hn : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ) :
    (u : ZMod (2 ^ n)) ^ 2 = 1 ↔
      u = 1 ∨ u = halfShiftUnit hn ∨ u = -1 ∨ u = -halfShiftUnit hn := by
  refine ⟨fun hsq ↦ ?_, ?_⟩
  · have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
    let x := (u : ZMod (2 ^ n)).val
    have hxlt : x < 2 ^ n := ZMod.val_lt _
    have hxodd : Odd x := Nat.odd_iff.mpr (by
      have := (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self 2 (by omega : n ≠ 0))
      rwa [Nat.coprime_two_right, Nat.odd_iff] at this)
    have hdvd : 2 ^ n ∣ (x - 1) * (x + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_mul, Nat.cast_sub hxodd.pos, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      linear_combination hsq)
    obtain ⟨m, hm⟩ : 2 ∣ x - 1 := by obtain ⟨r, hr⟩ := hxodd; exact ⟨r, by omega⟩
    have hx_pos : 1 ≤ x := hxodd.pos
    have hm1 : x + 1 = 2 * (m + 1) := by omega
    have hdvd' : 2 ^ (n - 2) ∣ m * (m + 1) := by
      rw [show 2 ^ n = 4 * 2 ^ (n - 2) by
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega],
        show (x - 1) * (x + 1) = 4 * (m * (m + 1)) by rw [hm, hm1]; ring] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hdvd
    have hpow2 : 2 ^ n = 2 * 2 ^ (n - 2) * 2 := by
      rw [show 2 * 2 ^ (n - 2) * 2 = 2 ^ 2 * 2 ^ (n - 2) by ring, ← pow_add,
        show 2 + (n - 2) = n by omega]
    have hpow1 : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hpos : 0 < 2 * 2 ^ (n - 2) := by positivity
    have hsplit : 2 ^ (n - 2) ∣ m ∨ 2 ^ (n - 2) ∣ m + 1 := by
      rcases Nat.even_or_odd m with hm_ev | hm_odd
      · exact Or.inl (((Nat.coprime_two_left.mpr (hm_ev.add_odd odd_one)).pow_left _
          ).dvd_of_dvd_mul_right hdvd')
      · exact Or.inr (((Nat.coprime_two_left.mpr hm_odd).pow_left _).dvd_of_dvd_mul_left hdvd')
    rcases hsplit with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hlt : t < 2 := by
        have : 2 * (2 ^ (n - 2) * t) < 2 ^ n := by omega
        rw [hpow2] at this; nlinarith
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · left; apply Units.ext
        rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ n)),
          show (u : ZMod (2 ^ n)).val = 1 by omega, Nat.cast_one, Units.val_one]
      · right; left; apply Units.ext
        rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ n)),
          show (u : ZMod (2 ^ n)).val = 1 + 2 ^ (n - 1) by omega]; push_cast; rfl
    · have htpos : 1 ≤ t := by rcases eq_or_ne t 0 with rfl | _ <;> [simp at ht; omega]
      have hlt : t ≤ 2 := by
        have : 2 * (2 ^ (n - 2) * t) ≤ 2 ^ n := by omega
        rw [hpow2] at this; nlinarith
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · right; right; right; apply Units.ext
        have hcast := congrArg (Nat.cast : ℕ → ZMod (2 ^ n))
          (show x + (1 + 2 ^ (n - 1)) = 2 ^ n by omega)
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] at hcast
        rw [Units.val_neg]; change (u : ZMod (2 ^ n)) = -(1 + (2 ^ (n - 1) : ZMod (2 ^ n)))
        push_cast at hcast; linear_combination hcast
      · right; right; left; apply Units.ext
        have hcast := congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (show x + 1 = 2 ^ n by omega)
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, ZMod.natCast_self] at hcast
        rw [Units.val_neg, Units.val_one]; linear_combination hcast
  · have hsq_half : ((halfShiftUnit hn : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) ^ 2 = 1 := by
      rw [sq]; exact (halfShiftUnit hn).val_inv
    rintro (rfl | rfl | rfl | rfl) <;> [simp; exact hsq_half; simp;
      (rw [Units.val_neg, neg_sq]; exact hsq_half)]

private def liftHalfShift {k : ℕ} (hk : 3 ≤ k) : (ZMod (2 ^ (2 * k)))ˣ :=
  let c := 2 ^ (2 * k)
  have h0 : ((2 ^ (3 * (k - 1)) : ℕ) : ZMod c) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow 2 (by omega))
  have hmul : (1 + (2 ^ (k - 1) : ZMod c)) *
      (1 - (2 ^ (k - 1) : ZMod c) + (2 ^ (2 * (k - 1)) : ZMod c)) = 1 := by
    calc _ = 1 + ((2 ^ (3 * (k - 1)) : ℕ) : ZMod c) := by
          push_cast; rw [show 2 * (k - 1) = (k - 1) * 2 by ring,
            show 3 * (k - 1) = (k - 1) * 3 by ring, pow_mul, pow_mul]; ring
      _ = 1 := by rw [h0, add_zero]
  ⟨1 + (2 ^ (k - 1) : ZMod c), 1 - (2 ^ (k - 1) : ZMod c) + (2 ^ (2 * (k - 1)) : ZMod c),
    hmul, mul_comm (1 + (2 ^ (k - 1) : ZMod c)) _ ▸ hmul⟩

/-- **Exact evaluation of diagonal even dyadic Kloosterman sums ($m = 2k \ge 6$).** For $k \ge 3$
and odd $r \in \mathbb{Z}$,
$S(r, r; 2^{2k}) = 2^k\bigl(\psi_{2^{2k}}(2 r)(1 + \psi_4(r)) +
\psi_{2^{2k}}(-2 r)(1 + \psi_4(-r))\bigr)$. -/
theorem kloostermanSum_two_pow_even_diag {k : ℕ} (hk : 3 ≤ k) {r : ℤ} (hr : Odd r) :
    kloostermanSum r r (2 ^ (2 * k)) =
      (2 ^ k : ℂ) *
        (ZMod.stdExpChar (2 ^ (2 * k)) (2 * (r : ZMod (2 ^ (2 * k)))) *
            (1 + ZMod.stdExpChar 4 (r : ZMod 4)) +
          ZMod.stdExpChar (2 ^ (2 * k)) (-(2 * (r : ZMod (2 ^ (2 * k))))) *
            (1 + ZMod.stdExpChar 4 (-(r : ZMod 4)))) := by
  let c := 2 ^ (2 * k); let q := 2 ^ k
  have : NeZero q := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ (2 * k - 2)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have hdq : q * q = c := by dsimp only [q, c]; rw [← pow_add, ← two_mul]
  have hq : q ∣ c := pow_dvd_pow 2 (by omega)
  have hr_unit : IsUnit (r : ZMod q) := ZMod.isUnit_intCast_two_pow_of_odd k hr
  let hsu := halfShiftUnit hk; let lh := liftHalfShift hk
  have hlh_map : ZMod.unitsMap hq lh = hsu := Units.ext <| by
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hq)]
    change ZMod.castHom hq (ZMod q) (1 + (2 ^ (k - 1) : ZMod c)) = 1 + (2 ^ (k - 1) : ZMod q)
    simp only [map_add, map_one, map_pow, map_ofNat]
  have hmap_neg (u : (ZMod c)ˣ) : ZMod.unitsMap hq (-u) = -ZMod.unitsMap hq u := Units.ext <| by
    rw [ZMod.unitsMap_val, Units.val_neg, Units.val_neg, ← ZMod.castHom_apply (h := hq), map_neg,
      ZMod.castHom_apply, ZMod.unitsMap_val]
  let uLift : Bool × Bool → (ZMod c)ˣ := fun ij ↦
    cond ij.1 (cond ij.2 (-lh) (-1)) (cond ij.2 lh 1)
  have hpow2 : 2 * 2 ^ (k - 1) = q := by
    dsimp only [q]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hge4 : 4 ≤ 2 ^ (k - 1) :=
    (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq_ge8 : 8 ≤ q := by omega
  let v4 : Bool × Bool → ℕ := fun ij ↦
    cond ij.1 (cond ij.2 (2 ^ (k - 1) - 1) (q - 1)) (cond ij.2 (1 + 2 ^ (k - 1)) 1)
  have hval_i (ij : Bool × Bool) : (ZMod.unitsMap hq (uLift ij) : ZMod q).val = v4 ij := by
    rcases ij with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> dsimp only [uLift, v4, cond]
    · rw [map_one]; exact ZMod.val_one'' (by omega)
    · rw [hlh_map]
      have heq : (hsu : ZMod q) = ((1 + 2 ^ (k - 1) : ℕ) : ZMod q) := by push_cast; rfl
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
    · rw [hmap_neg, map_one, Units.val_neg, Units.val_one]
      have hcast : (((q - 1 : ℕ) : ZMod q)) = -1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    · rw [hmap_neg, hlh_map]
      have hcast := congrArg (Nat.cast : ℕ → ZMod q)
        (show (2 ^ (k - 1) - 1) + (1 + 2 ^ (k - 1)) = q by omega)
      rw [Nat.cast_add, ZMod.natCast_self] at hcast
      have heq : ((-hsu : (ZMod q)ˣ) : ZMod q) = ((2 ^ (k - 1) - 1 : ℕ) : ZMod q) := by
        rw [Units.val_neg]; change -(1 + (2 ^ (k - 1) : ZMod q)) = _
        push_cast at hcast; linear_combination -hcast
      rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hinj : Function.Injective (fun ij ↦ ZMod.unitsMap hq (uLift ij)) := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hij
    have hv := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q).val) hij
    dsimp only at hv; rw [hval_i, hval_i] at hv
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> dsimp only [v4, cond] at hv <;>
      first | rfl | omega
  have hiff (w : (ZMod q)ˣ) : (r : ZMod q) * (w : ZMod q) ^ 2 = (r : ZMod q) ↔
      ∃ ij : Bool × Bool, ZMod.unitsMap hq (uLift ij) = w := by
    have hrw : (r : ZMod q) * (w : ZMod q) ^ 2 = (r : ZMod q) ↔ (w : ZMod q) ^ 2 = 1 := by
      conv_rhs => rw [← hr_unit.mul_right_inj, mul_one]
    rw [hrw, unit_sq_eq_one_iff_two_pow hk]
    refine ⟨fun h ↦ ?_, fun ⟨⟨b1, b2⟩, hi⟩ ↦ ?_⟩
    · rcases h with rfl | rfl | rfl | rfl
      · exact ⟨(false, false), map_one _⟩
      · exact ⟨(false, true), hlh_map⟩
      · exact ⟨(true, false), by dsimp only [uLift, cond]; rw [hmap_neg, map_one]⟩
      · exact ⟨(true, true), by dsimp only [uLift, cond]; rw [hmap_neg, hlh_map]⟩
    · cases b1 <;> cases b2 <;> dsimp only [uLift, cond] at hi
      · exact Or.inl (hi.symm.trans (map_one _))
      · exact Or.inr (Or.inl (hi.symm.trans hlh_map))
      · exact Or.inr (Or.inr (Or.inl (hi.symm.trans (by rw [hmap_neg, map_one]))))
      · exact Or.inr (Or.inr (Or.inr (hi.symm.trans (by rw [hmap_neg, hlh_map]))))
  rw [kloostermanSum_sq_modulus_eq_sum_lifts hdq hq r r uLift hinj hiff,
    ZMod.card_ker_unitsMap_prime_pow_sub Nat.prime_two (by omega) (by omega),
    show 2 * k - k = k by omega, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]
  dsimp only [uLift, cond]
  have hlh_sum : (r : ZMod c) * (lh : ZMod c) + (r : ZMod c) * ((lh⁻¹ : (ZMod c)ˣ) : ZMod c) =
      2 * (r : ZMod c) + ((2 ^ (2 * k - 2) : ℕ) : ZMod c) * (r : ZMod c) := by
    change (r : ZMod c) * (1 + (2 ^ (k - 1) : ZMod c)) +
      (r : ZMod c) * (1 - (2 ^ (k - 1) : ZMod c) + (2 ^ (2 * (k - 1)) : ZMod c)) = _
    rw [show 2 * (k - 1) = 2 * k - 2 by omega]; push_cast; ring
  have hnlh_sum : (r : ZMod c) * (-lh : (ZMod c)ˣ) +
      (r : ZMod c) * (((-lh)⁻¹ : (ZMod c)ˣ) : ZMod c) =
      -(2 * (r : ZMod c)) + ((2 ^ (2 * k - 2) : ℕ) : ZMod c) * (-(r : ZMod c)) := by
    rw [Units.val_neg, inv_neg, Units.val_neg]; linear_combination -hlh_sum
  have h1_sum : (r : ZMod c) * ((1 : (ZMod c)ˣ) : ZMod c) +
      (r : ZMod c) * (((1 : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) : ZMod c) = 2 * (r : ZMod c) := by
    rw [Units.val_one, inv_one, Units.val_one]; ring
  have hn1_sum : (r : ZMod c) * ((-1 : (ZMod c)ˣ) : ZMod c) +
      (r : ZMod c) * (((-1 : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) : ZMod c) = -(2 * (r : ZMod c)) := by
    rw [Units.val_neg, inv_neg, inv_one, Units.val_neg, Units.val_one]; ring
  have hdq4 : 2 ^ (2 * k - 2) * 4 = c := by
    dsimp only [c]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
  rw [h1_sum, hlh_sum, hn1_sum, hnlh_sum, ZMod.stdExpChar_add, ZMod.stdExpChar_add,
    ZMod.stdExpChar_mul_of_mul_eq hdq4, ZMod.stdExpChar_mul_of_mul_eq hdq4,
    ZMod.cast_intCast ⟨2 ^ (2 * k - 2), by rw [← hdq4, mul_comm]⟩, ← Int.cast_neg,
    ZMod.cast_intCast ⟨2 ^ (2 * k - 2), by rw [← hdq4, mul_comm]⟩, Int.cast_neg]
  push_cast; ring

/-- **General even-exponent dyadic Kloosterman formula ($m = 2k \ge 6$).** For $k \ge 3$, odd
$a \in \mathbb{Z}$, and a unit root $w \in (\mathrm{ZMod}\,(2^{2k}))^\times$ of
$a w^2 \equiv b \pmod{2^{2k}}$,
\[
  S(a, b; 2^{2k}) = 2^k\Bigl(\psi_{2^{2k}}(2 a w)\bigl(1 + \psi_4(a w^{-1})\bigr)
    + \psi_{2^{2k}}(-2 a w)\bigl(1 + \psi_4(-a w^{-1})\bigr)\Bigr).
\] -/
theorem kloostermanSum_two_pow_even_of_unit_mul_sq {k : ℕ} (hk : 3 ≤ k) {a b : ℤ} (ha : Odd a)
    {w : (ZMod (2 ^ (2 * k)))ˣ}
    (hw : (a : ZMod (2 ^ (2 * k))) * (w : ZMod (2 ^ (2 * k))) ^ 2 = b) :
    kloostermanSum a b (2 ^ (2 * k)) =
      (2 ^ k : ℂ) *
        (ZMod.stdExpChar (2 ^ (2 * k)) (2 * (a : ZMod (2 ^ (2 * k))) * (w : ZMod (2 ^ (2 * k)))) *
            (1 + ZMod.stdExpChar 4
              ((a : ZMod 4) * ((ZMod.unitsMap
                ((by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ 2 * k)) w)⁻¹ :
                  (ZMod 4)ˣ))) +
          ZMod.stdExpChar (2 ^ (2 * k))
            (-(2 * (a : ZMod (2 ^ (2 * k))) * (w : ZMod (2 ^ (2 * k))))) *
            (1 + ZMod.stdExpChar 4
              (-((a : ZMod 4) * ((ZMod.unitsMap
                ((by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ 2 * k)) w)⁻¹ :
                  (ZMod 4)ˣ))))) := by
  let c := 2 ^ (2 * k)
  have : NeZero c := ⟨pow_ne_zero _ two_ne_zero⟩
  obtain ⟨w_nat, hw_cop, hw_odd, hwu⟩ := ZMod.exists_odd_unitOfCoprime_eq w
  let r : ℤ := a * (w_nat : ℤ)
  have hr_odd : Odd r := ha.mul (by rcases hw_odd with ⟨t, rfl⟩; exact ⟨t, by push_cast; ring⟩)
  have hw_val : (w : ZMod c) = (w_nat : ZMod c) := by
    rw [← hwu, ZMod.coe_unitOfCoprime]
  have hswap : kloostermanSum a b c = kloostermanSum r r c := by
    rw [kloostermanSum_eq_sum, kloostermanSum_eq_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun u ↦ ?_).symm
    have hmul_val :
        (((Equiv.mulLeft w) u : (ZMod c)ˣ) : ZMod c) = (w : ZMod c) * (u : ZMod c) := rfl
    have hmul_inv : ((↑((Equiv.mulLeft w) u)⁻¹ : (ZMod c)ˣ) : ZMod c) =
        ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * ((w⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      change (↑(w * u)⁻¹ : ZMod c) = _; rw [mul_inv_rev, Units.val_mul]
    rw [hmul_val, hmul_inv]
    simp only [r, Int.cast_mul, Int.cast_natCast, ← hw_val]
    congr 1; rw [← hw]
    linear_combination -(a : ZMod c) * (w : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * w.val_inv
  have hdvd4 : 4 ∣ c := (by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ 2 * k)
  have hr4 : (r : ZMod 4) = (a : ZMod 4) * ((ZMod.unitsMap hdvd4 w)⁻¹ : (ZMod 4)ˣ) := by
    have hinv4 : ∀ u : (ZMod 4)ˣ, u⁻¹ = u := by decide
    rw [hinv4, ZMod.unitsMap_val, hw_val, ZMod.cast_natCast hdvd4]
    simp only [r, Int.cast_mul, Int.cast_natCast]
  have h2r : 2 * (r : ZMod c) = 2 * (a : ZMod c) * (w : ZMod c) := by
    simp only [r, Int.cast_mul, Int.cast_natCast, hw_val]; ring
  rw [hswap, kloostermanSum_two_pow_even_diag hk hr_odd, h2r, hr4]

private lemma stdExpChar_four_one : ZMod.stdExpChar 4 (1 : ZMod 4) = Complex.I := by
  rw [show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl, ZMod.stdExpChar_natCast,
    CircleMethod.stdExp_def]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private lemma stdExpChar_four_three : ZMod.stdExpChar 4 (3 : ZMod 4) = -Complex.I := by
  rw [show (3 : ZMod 4) = -(1 : ZMod 4) by decide, ZMod.stdExpChar_neg, stdExpChar_four_one,
    Complex.inv_I]

private lemma norm_one_add_stdExpChar_four_of_odd {r : ℤ} (hr : Odd r) :
    ‖1 + ZMod.stdExpChar 4 (r : ZMod 4)‖ = Real.sqrt 2 := by
  obtain ⟨u_r, hu_r⟩ := ZMod.isUnit_intCast_two_pow_of_odd 2 hr
  have hu4 : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by decide
  have hr4 : (r : ZMod 4) = 1 ∨ (r : ZMod 4) = 3 := hu_r ▸ hu4 u_r
  have hnsq (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) : ‖1 + s‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
    rcases hs with rfl | rfl <;> rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;>
      norm_num
  rcases hr4 with h | h <;> [rw [h, stdExpChar_four_one]; rw [h, stdExpChar_four_three]]
  · exact hnsq _ (Or.inl rfl)
  · exact hnsq _ (Or.inr rfl)

private lemma norm_kloostermanSum_two_pow_even_le {k : ℕ} (hk : 3 ≤ k) {a : ℤ}
    (ha : Odd a) (b : ℤ) :
    ‖kloostermanSum a b (2 ^ (2 * k))‖ ≤ 2 * Real.sqrt 2 * Real.sqrt ((2 ^ (2 * k) : ℕ)) := by
  by_cases hab8 : a * b % 8 = 1
  · obtain ⟨u_a, hu_a⟩ := ZMod.isUnit_intCast_two_pow_of_odd 3 ha
    have hab_mod : a * b ≡ 1 [ZMOD (8 : ℕ)] := hab8
    have hab8' : ((a * b : ℤ) : ZMod 8) = ((1 : ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff (a * b) 1 8).mpr hab_mod
    have hba8 : (b : ZMod 8) = (a : ZMod 8) := by
      have ha_sq : (a : ZMod 8) ^ 2 = 1 := by
        rw [← hu_a]; exact (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) ^ 2 = 1) u_a
      calc (b : ZMod 8) = (a : ZMod 8) ^ 2 * (b : ZMod 8) := by rw [ha_sq, one_mul]
        _ = (a : ZMod 8) * ((a * b : ℤ) : ZMod 8) := by push_cast; ring
        _ = (a : ZMod 8) := by rw [hab8', Int.cast_one, mul_one]
    have hmod8 : b ≡ a [ZMOD 8] := (ZMod.intCast_eq_intCast_iff b a 8).mp hba8
    obtain ⟨w, hw⟩ := ZMod.exists_unit_sq_mul_intCast_eq_of_modEq_eight (2 * k - 1) ha hmod8
    have : NeZero (2 ^ (2 * k - 1 + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    obtain ⟨w_nat, hw_cop', hw_odd, rfl⟩ := ZMod.exists_odd_unitOfCoprime_eq w
    let c := 2 ^ (2 * k)
    have : NeZero c := ⟨pow_ne_zero _ two_ne_zero⟩
    have hpow_eq : 2 ^ (2 * k - 1 + 1) = c := by dsimp only [c]; congr 1; omega
    have hw_cop : Nat.Coprime w_nat c := hpow_eq ▸ hw_cop'
    have hw_c : (a : ZMod c) * (ZMod.unitOfCoprime w_nat hw_cop : ZMod c) ^ 2 = (b : ZMod c) := by
      have hw_mod : a * (w_nat : ℤ) ^ 2 ≡ b [ZMOD (c : ℤ)] := by
        rw [← hpow_eq, ← ZMod.intCast_eq_intCast_iff]
        simpa only [ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hw
      simpa only [ZMod.coe_unitOfCoprime, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
        (ZMod.intCast_eq_intCast_iff _ _ c).mpr hw_mod
    rw [kloostermanSum_two_pow_even_of_unit_mul_sq hk ha hw_c, norm_mul]
    have h2k : ‖(2 ^ k : ℂ)‖ = (2 : ℝ) ^ k := by simp
    have hsqrt : Real.sqrt ((2 ^ (2 * k) : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      rw [pow_mul', Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    let u4 : (ZMod 4)ˣ :=
      (ZMod.unitsMap ((by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ 2 * k))
        (ZMod.unitOfCoprime w_nat hw_cop))⁻¹
    obtain ⟨m4, _, hm4_odd, hm4_eq⟩ := ZMod.exists_odd_unitOfCoprime_eq u4
    have hm4_int : Odd (a * (m4 : ℤ)) :=
      ha.mul (by rcases hm4_odd with ⟨t, rfl⟩; exact ⟨t, by push_cast; ring⟩)
    have hu4_cast : (a : ZMod 4) * (u4 : ZMod 4) = ((a * (m4 : ℤ) : ℤ) : ZMod 4) := by
      rw [← hm4_eq, ZMod.coe_unitOfCoprime]; push_cast; rfl
    have htri : ‖ZMod.stdExpChar c
            (2 * (a : ZMod c) * (ZMod.unitOfCoprime w_nat hw_cop : ZMod c)) *
            (1 + ZMod.stdExpChar 4 ((a : ZMod 4) * (u4 : ZMod 4))) +
          ZMod.stdExpChar c
            (-(2 * (a : ZMod c) * (ZMod.unitOfCoprime w_nat hw_cop : ZMod c))) *
            (1 + ZMod.stdExpChar 4 (-((a : ZMod 4) * (u4 : ZMod 4))))‖ ≤ 2 * Real.sqrt 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, ZMod.norm_stdExpChar, ZMod.norm_stdExpChar, one_mul, one_mul,
        hu4_cast, ← Int.cast_neg, norm_one_add_stdExpChar_four_of_odd hm4_int,
        norm_one_add_stdExpChar_four_of_odd hm4_int.neg]
      ring_nf; exact le_rfl
    rw [h2k, hsqrt]
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
  · rw [kloostermanSum_two_pow_eq_zero_of_mul_emod_eight_ne_one (by omega) (Or.inl ha) hab8,
      norm_zero]
    positivity

private lemma eq_mul_of_stationary_of_not_shift {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    {u : (ZMod (2 ^ (2 * k + 1)))ˣ}
    (hst : (((a : ZMod (2 ^ (2 * k + 1))) * (u : ZMod (2 ^ (2 * k + 1))) -
      (b : ZMod (2 ^ (2 * k + 1))) * ↑u⁻¹).cast : ZMod (2 ^ k)) = 0)
    (hnotP : ¬ ((a : ZMod (2 ^ (k + 1))) *
      (ZMod.unitsMap (pow_dvd_pow 2 (by omega : k + 1 ≤ 2 * k + 1)) u : ZMod (2 ^ (k + 1))) ^ 2 =
        (b : ZMod (2 ^ (k + 1))) + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))))) :
    ∃ y : ℤ, (a : ZMod (2 ^ (2 * k + 1))) * (u : ZMod (2 ^ (2 * k + 1))) -
      (b : ZMod (2 ^ (2 * k + 1))) * ↑u⁻¹ = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (2 * k + 1))) * y := by
  let c := 2 ^ (2 * k + 1); let q := 2 ^ k; let d := 2 ^ (k + 1)
  have : NeZero d := ⟨pow_ne_zero _ two_ne_zero⟩
  have hq : q ∣ c := pow_dvd_pow 2 (by omega)
  have hd : d ∣ c := pow_dvd_pow 2 (by omega)
  have hqd_dvd : q ∣ d := pow_dvd_pow 2 (by omega)
  let w := ZMod.unitsMap hd u
  let rd : ZMod d := (a : ZMod d) * (w : ZMod d) - (b : ZMod d) * ((w⁻¹ : (ZMod d)ˣ) : ZMod d)
  have hrd_zero : rd = 0 := by
    by_contra hrd_ne
    have hrd_q : (rd.cast : ZMod q) = 0 := by
      have hcomp : ZMod.castHom hqd_dvd (ZMod q) rd =
          (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) := by
        rw [← ZMod.castHom_apply (h := hq), ← ZMod.castHom_comp hqd_dvd hd, RingHom.comp_apply]
        dsimp only [rd, w]; simp only [map_sub, map_mul, map_intCast]; rfl
      rw [ZMod.castHom_apply] at hcomp; exact hcomp.trans hst
    obtain ⟨t, ht⟩ : q ∣ rd.val := by
      rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hrd_q; exact hrd_q
    have ht1 : t = 1 := by
      have hlt : q * t < q * 2 := by
        rw [← ht, show q * 2 = d by dsimp only [d, q]; rw [pow_succ]]; exact rd.val_lt
      have hpos : 0 < q * t := by
        rw [← ht]; exact Nat.pos_of_ne_zero fun h0 ↦ hrd_ne ((ZMod.val_eq_zero rd).mp h0)
      have hq_pos : 0 < q := by positivity
      nlinarith
    have hrd_eq : rd = (q : ZMod d) := by rw [← ZMod.natCast_zmod_val rd, ht, ht1, mul_one]
    have hw_odd : Odd (w : ZMod d).val := Nat.odd_iff.mpr (by
      have := (ZMod.val_coe_unit_coprime w).coprime_dvd_right
        (dvd_pow_self 2 (by omega : k + 1 ≠ 0))
      rwa [Nat.coprime_two_right, Nat.odd_iff] at this)
    have hqw : (q : ZMod d) * (w : ZMod d) = (q : ZMod d) := by
      obtain ⟨s, hs⟩ := hw_odd
      rw [← ZMod.natCast_zmod_val (w : ZMod d), hs]; push_cast
      have h2q : (2 : ZMod d) * (q : ZMod d) = 0 := by
        have : ((2 * q : ℕ) : ZMod d) = 0 := by
          rw [show 2 * q = d by dsimp only [d, q]; rw [pow_succ'], ZMod.natCast_self]
        simpa using this
      linear_combination (s : ZMod d) * h2q
    apply hnotP
    have hmul_w := congrArg (· * (w : ZMod d)) hrd_eq
    dsimp only [rd] at hmul_w
    have hw_inv : ((w⁻¹ : (ZMod d)ˣ) : ZMod d) * (w : ZMod d) = 1 := w.inv_val
    rw [hqw] at hmul_w
    exact by linear_combination hmul_w + (b : ZMod d) * hw_inv
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective
    ((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
  have hz0 : (z : ZMod d) = 0 := by
    rw [← ZMod.cast_intCast hd, hz, ← ZMod.castHom_apply (h := hd)]
    have hmap : ZMod.castHom hd (ZMod d)
        ((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) = rd := by
      dsimp only [rd, w]; simp only [map_sub, map_mul, map_intCast]; rfl
    rwa [hmap]
  obtain ⟨y, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp hz0
  exact ⟨y, by rw [← hz]; dsimp only [d]; push_cast; rfl⟩

private lemma norm_kloostermanSum_two_pow_odd_le {k : ℕ} (hk : 2 ≤ k) {a b : ℤ}
    (ha : Odd a) (hb : Odd b) :
    ‖kloostermanSum a b (2 ^ (2 * k + 1))‖ ≤
      2 * Real.sqrt 2 * Real.sqrt ((2 ^ (2 * k + 1) : ℕ)) := by
  classical
  let c := 2 ^ (2 * k + 1); let q := 2 ^ k; let d := 2 ^ (k + 1)
  have : NeZero q := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero (2 ^ (2 * k)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ two_ne_zero⟩
  have hdq : d * q = c := by dsimp only [d, q, c]; rw [← pow_add]; congr 1; omega
  have hd2 : c ∣ d ^ 2 := by dsimp only [c, d]; rw [← pow_mul]; exact pow_dvd_pow 2 (by omega)
  have hq : q ∣ c := pow_dvd_pow 2 (by omega)
  have hd : d ∣ c := pow_dvd_pow 2 (by omega)
  let v : (ZMod c)ˣ := quadUnit (p := 2) (by omega : 1 ≤ k) (1 : ZMod d)
  have hv_one : (1 : ZMod d).val = 1 :=
    ZMod.val_one'' (by dsimp only [d]; exact (Nat.one_lt_two_pow (by omega)).ne')
  have hv_val : (v : ZMod c) = 1 + (q : ZMod c) := by
    rw [val_quadUnit, hv_one, Nat.cast_one, mul_one]
  have hv_inv : ((v⁻¹ : (ZMod c)ˣ) : ZMod c) =
      1 - (q : ZMod c) + ((2 ^ (2 * k) : ℕ) : ZMod c) := by
    rw [val_inv_quadUnit, hv_one, Nat.cast_one, mul_one]
    have hq2 : ((q : ZMod c) ^ 2) = ((2 ^ (2 * k) : ℕ) : ZMod c) := by
      dsimp only [q]; push_cast; rw [← pow_mul, mul_comm k 2]
    rw [hq2]
  have hv_q : ZMod.unitsMap hq v = 1 := Units.ext <| by
    rw [ZMod.unitsMap_val, hv_val, ← ZMod.castHom_apply (h := hq)]
    simp only [map_add, map_one, map_natCast, ZMod.natCast_self, add_zero]; rfl
  let g : (ZMod c)ˣ → ℂ := fun u ↦
    if (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
      ZMod.stdExpChar c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹)
    else 0
  have hsum2 : (2 : ℂ) * kloostermanSum a b c = ∑ u : (ZMod c)ˣ, (g u + g (u * v)) := by
    have hs1 : kloostermanSum a b c = ∑ u : (ZMod c)ˣ, g u :=
      kloostermanSum_eq_sum_stationary hdq hd2 a b
    have hs2 : (∑ u : (ZMod c)ˣ, g (u * v)) = ∑ u : (ZMod c)ˣ, g u :=
      Fintype.sum_equiv (Equiv.mulRight v) _ _ fun _ ↦ rfl
    rw [sum_add_distrib, hs2, ← hs1]; ring
  let P : (ZMod d)ˣ → Prop := fun w ↦
    (a : ZMod d) * (w : ZMod d) ^ 2 = (b : ZMod d) + ((2 ^ k : ℕ) : ZMod d)
  let S := Finset.univ.filter (fun u : (ZMod c)ˣ ↦ P (ZMod.unitsMap hd u))
  have hvanish (u : (ZMod c)ˣ) (hu : u ∉ S) : g u + g (u * v) = 0 := by
    have hnotP : ¬ P (ZMod.unitsMap hd u) := fun hp ↦ hu (mem_filter.mpr ⟨mem_univ _, hp⟩)
    by_cases hst_q : (((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0
    · have hst_qv :
          (((a : ZMod c) * ((u * v : (ZMod c)ˣ) : ZMod c) -
            (b : ZMod c) * ↑(u * v)⁻¹).cast : ZMod q) = 0 := by
        rw [cast_stationary_iff_unitsMap_sq hq] at hst_q ⊢
        rwa [map_mul, hv_q, mul_one]
      obtain ⟨y, hy⟩ := eq_mul_of_stationary_of_not_shift hk hst_q hnotP
      have hphase_v :
          (a : ZMod c) * ((u * v : (ZMod c)ˣ) : ZMod c) + (b : ZMod c) * ↑(u * v)⁻¹ =
            ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹) +
              ((2 ^ (2 * k) : ℕ) : ZMod c) * ((b : ZMod c) * ↑u⁻¹) := by
        have huv_val : ((u * v : (ZMod c)ˣ) : ZMod c) = (u : ZMod c) * (1 + (q : ZMod c)) := by
          rw [Units.val_mul, hv_val]
        have huv_inv : (↑(u * v)⁻¹ : ZMod c) =
            ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (1 - (q : ZMod c) + ((2 ^ (2 * k) : ℕ) : ZMod c)) := by
          rw [mul_inv_rev, Units.val_mul, hv_inv, mul_comm]
        have hdq0 : ((d : ZMod c) * (q : ZMod c)) = 0 := by
          have : ((d * q : ℕ) : ZMod c) = 0 := by rw [hdq, ZMod.natCast_self]
          simpa using this
        rw [huv_val, huv_inv]
        calc _ = ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) +
              ((a : ZMod c) * (u : ZMod c) - (b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) *
                (q : ZMod c) +
              ((2 ^ (2 * k) : ℕ) : ZMod c) * ((b : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
                ring
          _ = _ := by
            rw [hy, show ((2 ^ (k + 1) : ℕ) : ZMod c) = (d : ZMod c) from rfl,
              mul_right_comm (d : ZMod c) (y : ZMod c) (q : ZMod c), hdq0, zero_mul, add_zero]
      have hdq2 : 2 ^ (2 * k) * 2 = c := by dsimp only [c]; rw [← pow_succ]
      have hsign : ZMod.stdExpChar c (((2 ^ (2 * k) : ℕ) : ZMod c) * ((b : ZMod c) * ↑u⁻¹)) =
          -1 := by
        rw [ZMod.stdExpChar_mul_of_mul_eq hdq2]
        have hp2_c : 2 ∣ c := dvd_pow_self 2 (by omega)
        have hcast2 : (((b : ZMod c) * ↑u⁻¹).cast : ZMod 2) = 1 := by
          rw [← ZMod.castHom_apply (h := hp2_c), map_mul, map_intCast]
          obtain ⟨u_b2, hu_b2⟩ := ZMod.isUnit_intCast_two_pow_of_odd 1 hb
          have hu2_one : ∀ z : (ZMod 2)ˣ, (z : ZMod 2) = 1 := by decide
          change (b : ZMod (2 ^ 1)) * (ZMod.unitsMap hp2_c u⁻¹ : ZMod 2) = 1
          rw [← hu_b2, hu2_one, hu2_one, mul_one]
        rw [hcast2, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl, ZMod.stdExpChar_natCast,
          CircleMethod.stdExp_def]
        push_cast
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I]
      dsimp only [g]
      rw [ite_eq_left hst_q, ite_eq_left hst_qv, hphase_v,
        ZMod.stdExpChar_add c ((a : ZMod c) * (u : ZMod c) + (b : ZMod c) * ↑u⁻¹), hsign]
      ring
    · have hst_qv :
          ¬ (((a : ZMod c) * ((u * v : (ZMod c)ˣ) : ZMod c) -
            (b : ZMod c) * ↑(u * v)⁻¹).cast : ZMod q) = 0 := by
        rw [cast_stationary_iff_unitsMap_sq hq] at hst_q ⊢
        rwa [map_mul, hv_q, mul_one]
      dsimp only [g]; rw [ite_eq_right hst_q, ite_eq_right hst_qv, add_zero]
  have hsum_S : (2 : ℂ) * kloostermanSum a b c = ∑ u ∈ S, (g u + g (u * v)) := by
    rw [hsum2, ← Finset.sum_sdiff (subset_univ S),
      sum_eq_zero (fun u hu ↦ hvanish u (mem_sdiff.mp hu).2), zero_add]
  have hcard_P : #(Finset.univ.filter P) ≤ 4 := by
    by_cases hne : (Finset.univ.filter P).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      rw [mem_filter] at hw₀
      have ha_unit : IsUnit (a : ZMod d) := ZMod.isUnit_intCast_two_pow_of_odd (k + 1) ha
      have hk3 : 3 ≤ k + 1 := by omega
      let R4 : Finset (ZMod d)ˣ :=
        {w₀, halfShiftUnit hk3 * w₀, -w₀, -halfShiftUnit hk3 * w₀}
      have hsub : Finset.univ.filter P ⊆ R4 := fun w hw ↦ by
        have hsq_eq : (w : ZMod d) ^ 2 = (w₀ : ZMod d) ^ 2 :=
          ha_unit.mul_left_cancel ((mem_filter.mp hw).2.trans hw₀.2.symm)
        have hquo : (((w * w₀⁻¹ : (ZMod d)ˣ) : ZMod d)) ^ 2 = 1 := by
          rw [Units.val_mul, mul_pow, hsq_eq, ← mul_pow, Units.mul_inv, one_pow]
        rcases (unit_sq_eq_one_iff_two_pow hk3 (w * w₀⁻¹)).mp hquo with h | h | h | h <;>
          (have hw_eq := eq_mul_of_mul_inv_eq h; simp [R4, hw_eq])
      exact (Finset.card_le_card hsub).trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp))))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  have hcard_S : #S ≤ 4 * 2 ^ k := by
    have hfib : #S = ∑ w ∈ Finset.univ.filter P, #{u : (ZMod c)ˣ | ZMod.unitsMap hd u = w} := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hd u) (t := Finset.univ.filter P)]
      · refine sum_congr rfl fun w hw ↦ congrArg Finset.card (ext fun u ↦ ?_)
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (mem_filter.mp hw).2, h⟩⟩
      · intro u hu; rw [mem_coe, mem_filter] at hu ⊢; exact ⟨mem_univ _, hu.2⟩
    have hker_eq : ∀ w : (ZMod d)ˣ, #{u : (ZMod c)ˣ | ZMod.unitsMap hd u = w} = 2 ^ k := fun w ↦ by
      rw [ZMod.card_fiber_unitsMap_prime_pow_sub (by omega) (by omega) w]
      congr 1; omega
    rw [hfib]; simp_rw [hker_eq]; rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right (2 ^ k) hcard_P
  have hnorm_g (u : (ZMod c)ˣ) : ‖g u‖ ≤ 1 := by
    dsimp only [g]; split_ifs <;> [exact (ZMod.norm_stdExpChar _ _).le; simp]
  have h2norm : 2 * ‖kloostermanSum a b c‖ ≤ 2 * (4 * (2 ^ k : ℝ)) := by
    calc 2 * ‖kloostermanSum a b c‖
        = ‖∑ u ∈ S, (g u + g (u * v))‖ := by rw [← hsum_S, norm_mul, Complex.norm_ofNat]
      _ ≤ ∑ u ∈ S, ‖g u + g (u * v)‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ S, (2 : ℝ) := sum_le_sum fun u _ ↦
          (norm_add_le _ _).trans (by linarith [hnorm_g u, hnorm_g (u * v)])
      _ = (#S : ℝ) * 2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * (4 * (2 ^ k : ℝ)) := by
          have : (#S : ℝ) ≤ 4 * (2 ^ k : ℝ) := by exact_mod_cast hcard_S
          linarith
  have hsqrt : 2 * Real.sqrt 2 * Real.sqrt ((2 ^ (2 * k + 1) : ℕ)) = 4 * (2 ^ k : ℝ) := by
    rw [pow_succ, pow_mul', Nat.cast_mul, Real.sqrt_mul (by positivity),
      Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow, Nat.cast_ofNat]
    calc 2 * Real.sqrt 2 * ((2 ^ k : ℝ) * Real.sqrt 2)
        = 2 * (Real.sqrt 2 * Real.sqrt 2) * (2 ^ k : ℝ) := by ring
      _ = 4 * (2 ^ k : ℝ) := by rw [Real.mul_self_sqrt zero_le_two]; ring
  rw [hsqrt]; linarith

/-- **Modulus-$16$ Kloosterman bound**: $\|S(a, b; 16)\| \le 8 = 2\sqrt{16}$ for all
$a, b \in \mathbb{Z}$. -/
theorem norm_kloostermanSum_sixteen_le (a b : ℤ) : ‖kloostermanSum a b 16‖ ≤ 8 :=
  (norm_kloostermanSum_le_totient a b 16).trans (by exact_mod_cast (by decide : Nat.totient 16 ≤ 8))

/-- **Sharp dyadic Kloosterman bound ($m \ge 2$, $\gcd(a, b, 2) = 1$).** For $m \ge 2$ and
$a, b \in \mathbb{Z}$ not both even, $\|S(a, b; 2^m)\| \le 2\sqrt{2}\,\sqrt{2^m}$. -/
theorem norm_kloostermanSum_two_pow_le_of_not_dvd {m : ℕ} (hm : 2 ≤ m) {a b : ℤ}
    (hab : ¬ ((2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b)) :
    ‖kloostermanSum a b (2 ^ m)‖ ≤ 2 * Real.sqrt 2 * Real.sqrt ((2 ^ m : ℕ)) := by
  by_cases ha : (2 : ℤ) ∣ a
  · rw [kloostermanSum_prime_pow_eq_zero_of_dvd_left Nat.prime_two hm ha (fun hb ↦ hab ⟨ha, hb⟩),
      norm_zero]
    positivity
  · by_cases hb : (2 : ℤ) ∣ b
    · rw [kloostermanSum_prime_pow_eq_zero_of_dvd_right Nat.prime_two hm ha hb, norm_zero]
      positivity
    · have ha_odd : Odd a := Int.not_even_iff_odd.mp (fun h ↦ ha (even_iff_two_dvd.mp h))
      have hb_odd : Odd b := Int.not_even_iff_odd.mp (fun h ↦ hb (even_iff_two_dvd.mp h))
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
        · refine (norm_kloostermanSum_four_le a b).trans ?_
          rw [show ((2 ^ (2 * 1) : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        · refine (norm_kloostermanSum_sixteen_le a b).trans ?_
          rw [show ((2 ^ (2 * 2) : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        · exact norm_kloostermanSum_two_pow_even_le hk3 ha_odd b
      · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
        · refine (norm_kloostermanSum_eight_le a b).trans ?_
          have h8 : 2 * Real.sqrt 2 * Real.sqrt ((2 ^ (2 * 1 + 1) : ℕ)) = 8 := by
            rw [show ((2 ^ (2 * 1 + 1) : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 2 by norm_num,
              Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
            calc 2 * Real.sqrt 2 * (2 * Real.sqrt 2)
                = 4 * (Real.sqrt 2 * Real.sqrt 2) := by ring
              _ = 8 := by rw [Real.mul_self_sqrt zero_le_two]; ring
          rw [h8]; norm_num
        · exact norm_kloostermanSum_two_pow_odd_le hk2 ha_odd hb_odd

/-! ### Common-$p$ inductive $\gcd$ reduction and universal divisor-count bounds -/

private lemma norm_kloostermanSum_prime_pow_le_aux {p : ℕ} (hp : p.Prime) {C : ℝ} (hC : 1 ≤ C)
    (h1 : ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' p‖ ≤ C * Real.sqrt p)
    (m : ℕ)
    (hm2 : ∀ r : ℕ, 2 ≤ r → r ≤ m → ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' (p ^ r)‖ ≤ C * Real.sqrt ((p ^ r : ℕ)))
    (a b : ℤ) :
    ‖kloostermanSum a b (p ^ m)‖ ≤
      C * Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ m)) * Real.sqrt ((p ^ m : ℕ)) := by
  induction m generalizing a b with
  | zero =>
    simp only [pow_zero, Nat.gcd_one_right, Nat.cast_one, Real.sqrt_one, mul_one]
    exact (norm_kloostermanSum_le a b 1).trans (by simpa using hC)
  | succ m ih =>
    cases m with
    | zero =>
      rw [pow_one]
      by_cases hab : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
      · have hdvd_g : p ∣ Int.gcd a b := Int.dvd_gcd hab.1 hab.2
        rw [Nat.gcd_eq_right hdvd_g, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg p)]
        have : NeZero p := ⟨hp.ne_zero⟩
        exact (norm_kloostermanSum_le a b p).trans
          (le_mul_of_one_le_left (Nat.cast_nonneg p) hC)
      · have hndvd_g : ¬ p ∣ Int.gcd a b := fun hd ↦ by
          have hd' : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.natCast_dvd_natCast.mpr hd
          exact hab ⟨hd'.trans (Int.gcd_dvd_left a b), hd'.trans (Int.gcd_dvd_right a b)⟩
        rw [(hp.coprime_iff_not_dvd.mpr hndvd_g).symm, Nat.cast_one, Real.sqrt_one, mul_one]
        exact h1 a b hab
    | succ k =>
      let r := k + 2
      by_cases hab : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
      · rcases hab with ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
        rw [kloostermanSum_prime_mul_prime_pow hp (by omega : 2 ≤ r) a' b', norm_mul,
          Complex.norm_natCast, show r - 1 = k + 1 by omega]
        have hg_int : Int.gcd ((p : ℤ) * a') ((p : ℤ) * b') = p * Int.gcd a' b' := by
          rw [Int.gcd_mul_left, Int.natAbs_natCast]
        have hg_nat : Nat.gcd (p * Int.gcd a' b') (p ^ r) =
            p * Nat.gcd (Int.gcd a' b') (p ^ (k + 1)) := by
          rw [show p ^ r = p * p ^ (k + 1) by dsimp only [r]; rw [pow_succ'], Nat.gcd_mul_left]
        have hsqrt_prod :
            Real.sqrt (Nat.gcd (Int.gcd ((p : ℤ) * a') ((p : ℤ) * b')) (p ^ r)) *
              Real.sqrt ((p ^ r : ℕ)) =
            (p : ℝ) * (Real.sqrt (Nat.gcd (Int.gcd a' b') (p ^ (k + 1))) *
              Real.sqrt ((p ^ (k + 1) : ℕ))) := by
          rw [hg_int, hg_nat, show (p ^ r : ℕ) = p * p ^ (k + 1) by dsimp only [r]; rw [pow_succ'],
            Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
            Real.sqrt_mul (Nat.cast_nonneg p)]
          calc (Real.sqrt p * Real.sqrt (Nat.gcd (Int.gcd a' b') (p ^ (k + 1)))) *
                (Real.sqrt p * Real.sqrt ((p ^ (k + 1) : ℕ)))
              = (Real.sqrt p * Real.sqrt p) *
                  (Real.sqrt (Nat.gcd (Int.gcd a' b') (p ^ (k + 1))) *
                    Real.sqrt ((p ^ (k + 1) : ℕ))) := by ring
            _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
        rw [mul_assoc C, hsqrt_prod, ← mul_assoc, mul_comm C (p : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [mul_assoc] using ih (fun r' hr2 hrm' ↦ hm2 r' hr2 (by omega)) a' b')
          (Nat.cast_nonneg p)
      · have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ r)) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos r))
        refine (hm2 r (by omega) le_rfl a b hab).trans ?_
        have hnn : (0 : ℝ) ≤ C * Real.sqrt ((p ^ r : ℕ)) := by positivity
        nlinarith

/-- **General $\gcd$-inductive reduction for prime-power Kloosterman sums.** Given prime $p$,
$C \ge 1$, and bounds $\|S(a', b'; p^r)\| \le C\sqrt{p^r}$ whenever $\gcd(a', b', p) = 1$ at
$r = 1$ and $r \ge 2$, every exponent $m \in \mathbb{N}$ and all $a, b \in \mathbb{Z}$ satisfy
$\|S(a, b; p^m)\| \le C\sqrt{\gcd(\gcd(a, b), p^m)}\,\sqrt{p^m}$. -/
theorem norm_kloostermanSum_prime_pow_le_of_prime_bound {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hC : 1 ≤ C)
    (h1 : ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' p‖ ≤ C * Real.sqrt p)
    (hm2 : ∀ r : ℕ, 2 ≤ r → ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' (p ^ r)‖ ≤ C * Real.sqrt ((p ^ r : ℕ)))
    (m : ℕ) (a b : ℤ) :
    ‖kloostermanSum a b (p ^ m)‖ ≤
      C * Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ m)) * Real.sqrt ((p ^ m : ℕ)) :=
  norm_kloostermanSum_prime_pow_le_aux hp hC h1 m (fun r hr _ ↦ hm2 r hr) a b

/-- **Odd prime-power Estermann–Weil reduction.** Given the prime-modulus Weil bound
$\|S(a', b'; p)\| \le 2\sqrt{p}$ for an odd prime $p$ whenever $\gcd(a', b', p) = 1$, every
$m \in \mathbb{N}$ and all $a, b \in \mathbb{Z}$ satisfy
$\|S(a, b; p^m)\| \le 2\sqrt{\gcd(\gcd(a, b), p^m)}\,\sqrt{p^m}$. -/
theorem norm_kloostermanSum_odd_prime_pow_le_of_prime_bound {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hprime : ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' p‖ ≤ 2 * Real.sqrt p)
    (m : ℕ) (a b : ℤ) :
    ‖kloostermanSum a b (p ^ m)‖ ≤
      2 * Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ m)) * Real.sqrt ((p ^ m : ℕ)) :=
  norm_kloostermanSum_prime_pow_le_of_prime_bound hp (by norm_num) hprime
    (fun r hr _ _ hab ↦ norm_kloostermanSum_odd_prime_pow_le_of_not_dvd hp hp2 hr hab) m a b

private lemma norm_kloostermanSum_two_le (a b : ℤ) : ‖kloostermanSum a b 2‖ ≤ 1 :=
  (norm_kloostermanSum_le_totient a b 2).trans (by exact_mod_cast (by decide : Nat.totient 2 ≤ 1))

/-- **Unconditional sharp dyadic Kloosterman bound for all exponents $m \in \mathbb{N}$.** For all
$m \in \mathbb{N}$ and $a, b \in \mathbb{Z}$,
$\|S(a, b; 2^m)\| \le 2\sqrt{2}\,\sqrt{\gcd(\gcd(a, b), 2^m)}\,\sqrt{2^m}$. -/
theorem norm_kloostermanSum_two_pow_le (m : ℕ) (a b : ℤ) :
    ‖kloostermanSum a b (2 ^ m)‖ ≤
      2 * Real.sqrt 2 * Real.sqrt (Nat.gcd (Int.gcd a b) (2 ^ m)) * Real.sqrt ((2 ^ m : ℕ)) := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine norm_kloostermanSum_prime_pow_le_of_prime_bound Nat.prime_two (by linarith)
    (fun a' b' _ ↦ (norm_kloostermanSum_two_le a' b').trans ?_)
    (fun r hr _ _ hab ↦ norm_kloostermanSum_two_pow_le_of_not_dvd hr hab) m a b
  rw [Nat.cast_ofNat, mul_assoc, Real.mul_self_sqrt zero_le_two]; norm_num

/-- **Sharper small-exponent dyadic Kloosterman bound ($m \le 4$).** For $m \le 4$ and all
$a, b \in \mathbb{Z}$, $\|S(a, b; 2^m)\| \le 2\sqrt{\gcd(\gcd(a, b), 2^m)}\,\sqrt{2^m}$. -/
theorem norm_kloostermanSum_two_pow_le_two_of_le_four {m : ℕ} (hm : m ≤ 4) (a b : ℤ) :
    ‖kloostermanSum a b (2 ^ m)‖ ≤
      2 * Real.sqrt (Nat.gcd (Int.gcd a b) (2 ^ m)) * Real.sqrt ((2 ^ m : ℕ)) := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  refine norm_kloostermanSum_prime_pow_le_aux Nat.prime_two (by norm_num)
    (fun a' b' _ ↦ (norm_kloostermanSum_two_le a' b').trans (by rw [Nat.cast_ofNat]; linarith)) m
    (fun r hr2 hrm a' b' _ ↦ ?_) a b
  rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl
  · refine (norm_kloostermanSum_four_le a' b').trans ?_
    rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; norm_num
  · refine (norm_kloostermanSum_eight_le a' b').trans ?_
    rw [show ((2 ^ 3 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq zero_le_two]
    linarith
  · refine (norm_kloostermanSum_sixteen_le a' b').trans ?_
    rw [show ((2 ^ 4 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

/-- **Unconditional divisor-count dyadic Kloosterman bound for all $m \in \mathbb{N}$.** Since
$\tau(2^m) = m + 1 \ge 2\sqrt{2}$ for $m \ge 2$, every $m \in \mathbb{N}$ and $a, b \in \mathbb{Z}$
satisfy $\|S(a, b; 2^m)\| \le \tau(2^m)\sqrt{\gcd(\gcd(a, b), 2^m)}\,\sqrt{2^m}$. -/
theorem norm_kloostermanSum_two_pow_le_card_divisors (m : ℕ) (a b : ℤ) :
    ‖kloostermanSum a b (2 ^ m)‖ ≤
      ((2 ^ m).divisors.card : ℝ) *
        Real.sqrt (Nat.gcd (Int.gcd a b) (2 ^ m)) * Real.sqrt ((2 ^ m : ℕ)) := by
  rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range]
  rcases m with _ | _ | m'
  · simp only [pow_zero, Nat.gcd_one_right, zero_add, Nat.cast_one, Real.sqrt_one, mul_one]
    simpa using norm_kloostermanSum_le a b 1
  · simp only [pow_one, zero_add]
    simpa [pow_one] using norm_kloostermanSum_two_pow_le_two_of_le_four (m := 1) (by omega) a b
  · refine (norm_kloostermanSum_two_pow_le (m' + 2) a b).trans ?_
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ ((m' + 2 + 1 : ℕ) : ℝ) := by
      have h3 : 2 * Real.sqrt 2 ≤ 3 := by
        rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
          show (2 : ℝ) * Real.sqrt 2 = Real.sqrt (2 ^ 2) * Real.sqrt 2 by
            rw [Real.sqrt_sq (by norm_num)],
          ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith [show (3 : ℝ) ≤ ((m' + 2 + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 3 ≤ m' + 2 + 1)]
    rw [mul_assoc ((m' + 2 + 1 : ℕ) : ℝ), mul_assoc (2 * Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_right h2sqrt2 (by positivity)

/-- **Unified prime-power divisor-count bound.** For any prime $p$ (odd or $2$), given the odd
prime-modulus Weil bound $\|S(a', b'; p)\| \le 2\sqrt{p}$ when $p \ne 2$ and $\gcd(a', b', p) = 1$,
every $m \in \mathbb{N}$ and $a, b \in \mathbb{Z}$ satisfy
$\|S(a, b; p^m)\| \le \tau(p^m)\sqrt{\gcd(\gcd(a, b), p^m)}\,\sqrt{p^m}$. -/
theorem norm_kloostermanSum_prime_pow_le_card_divisors_of_prime_bound {p : ℕ} (hp : p.Prime)
    (hprime : p ≠ 2 → ∀ a' b' : ℤ, ¬ ((p : ℤ) ∣ a' ∧ (p : ℤ) ∣ b') →
      ‖kloostermanSum a' b' p‖ ≤ 2 * Real.sqrt p)
    (m : ℕ) (a b : ℤ) :
    ‖kloostermanSum a b (p ^ m)‖ ≤
      ((p ^ m).divisors.card : ℝ) *
        Real.sqrt (Nat.gcd (Int.gcd a b) (p ^ m)) * Real.sqrt ((p ^ m : ℕ)) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact norm_kloostermanSum_two_pow_le_card_divisors m a b
  · rw [Nat.divisors_prime_pow hp, card_map, card_range]
    rcases m with _ | m'
    · simp only [pow_zero, Nat.gcd_one_right, zero_add, Nat.cast_one, Real.sqrt_one, mul_one]
      simpa using norm_kloostermanSum_le a b 1
    · refine (norm_kloostermanSum_odd_prime_pow_le_of_prime_bound hp hp2 (hprime hp2)
          (m' + 1) a b).trans ?_
      have h2le : (2 : ℝ) ≤ ((m' + 1 + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (by omega : 2 ≤ m' + 1 + 1)
      rw [mul_assoc ((m' + 1 + 1 : ℕ) : ℝ), mul_assoc 2]
      exact mul_le_mul_of_nonneg_right h2le (by positivity)

/-! ### Explicit modulo-$64$ witness exceeding $2\sqrt{c}$ -/

/-- **Exact cosine-sum evaluation of $S(1, 9; 64)$**:
$S(1, 9; 64) = 16\bigl(\cos(3\pi / 16) + \cos(5\pi / 16)\bigr)$. -/
theorem kloostermanSum_one_nine_sixtyFour :
    kloostermanSum 1 9 64 =
      ((16 * (Real.cos (3 * Real.pi / 16) + Real.cos (5 * Real.pi / 16)) : ℝ) : ℂ) := by
  have hcop : Nat.Coprime 3 (2 ^ (2 * 3)) := by decide
  let w : (ZMod (2 ^ (2 * 3)))ˣ := ZMod.unitOfCoprime 3 hcop
  have hw : ((1 : ℤ) : ZMod (2 ^ (2 * 3))) * (w : ZMod (2 ^ (2 * 3))) ^ 2 = (9 : ℤ) := by
    simp [w, ZMod.coe_unitOfCoprime]; norm_num
  rw [show (64 : ℕ) = 2 ^ (2 * 3) by norm_num,
    kloostermanSum_two_pow_even_of_unit_mul_sq (by norm_num : 3 ≤ 3) odd_one hw]
  have hdvd4 : 4 ∣ 2 ^ (2 * 3) :=
    (by norm_num : 4 = 2 ^ 2) ▸ pow_dvd_pow 2 (by omega : 2 ≤ 2 * 3)
  have hu4 : ((1 : ℤ) : ZMod 4) * (((ZMod.unitsMap hdvd4 w)⁻¹ : (ZMod 4)ˣ) : ZMod 4) =
      (3 : ZMod 4) := by
    have hinv4 : ∀ u : (ZMod 4)ˣ, u⁻¹ = u := by decide
    rw [Int.cast_one, one_mul, hinv4, ZMod.unitsMap_val]
    simp only [w, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdvd4]; rfl
  have h2w : 2 * ((1 : ℤ) : ZMod (2 ^ (2 * 3))) * (w : ZMod (2 ^ (2 * 3))) =
      ((6 : ℤ) : ZMod (2 ^ (2 * 3))) := by simp [w, ZMod.coe_unitOfCoprime]; norm_num
  have hIn3 : ZMod.stdExpChar 4 (-(3 : ZMod 4)) = Complex.I := by
    rw [ZMod.stdExpChar_neg, stdExpChar_four_three, inv_neg, Complex.inv_I, neg_neg]
  rw [hu4, stdExpChar_four_three, hIn3, h2w, ← Int.cast_neg,
    ZMod.stdExpChar_intCast, ZMod.stdExpChar_intCast,
    CircleMethod.stdExp_def, CircleMethod.stdExp_def]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((((6 : ℤ) : ℝ) / ((2 ^ (2 * 3) : ℕ) : ℝ) : ℝ) : ℂ) =
      ((3 * Real.pi / 16 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((((-6 : ℤ) : ℝ) / ((2 ^ (2 * 3) : ℕ) : ℝ) : ℝ) : ℂ) =
      ((-(3 * Real.pi / 16) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    show Real.sin (3 * Real.pi / 16) = Real.cos (5 * Real.pi / 16) by
      rw [← Real.cos_pi_div_two_sub,
        show Real.pi / 2 - 3 * Real.pi / 16 = 5 * Real.pi / 16 by ring]]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- **Product-form evaluation of $S(1, 9; 64)$**:
$S(1, 9; 64) = 16\sqrt{2}\cos(\pi / 16)$. -/
theorem kloostermanSum_one_nine_sixtyFour_eq_sqrt_two_mul_cos :
    kloostermanSum 1 9 64 = ((16 * Real.sqrt 2 * Real.cos (Real.pi / 16) : ℝ) : ℂ) := by
  rw [kloostermanSum_one_nine_sixtyFour]
  congr 1
  rw [Real.cos_add_cos,
    show (3 * Real.pi / 16 + 5 * Real.pi / 16) / 2 = Real.pi / 4 by ring,
    show (3 * Real.pi / 16 - 5 * Real.pi / 16) / 2 = -(Real.pi / 16) by ring,
    Real.cos_pi_div_four, Real.cos_neg]
  ring

/-- **Dyadic sharpness witness ($c = 64$).** The Kloosterman sum $S(1, 9; 64)$ satisfies
$\|S(1, 9; 64)\| > 16 = 2\sqrt{64}$, showing that the factor $\sqrt{2}$ in the dyadic bound
$2\sqrt{2}\,\sqrt{2^m}$ cannot be omitted. -/
theorem sixteen_lt_norm_kloostermanSum_one_nine_sixtyFour :
    (16 : ℝ) < ‖kloostermanSum 1 9 64‖ := by
  rw [kloostermanSum_one_nine_sixtyFour_eq_sqrt_two_mul_cos, Complex.norm_real]
  have hcos_gt : Real.sqrt 2 / 2 < Real.cos (Real.pi / 16) := by
    rw [← Real.cos_pi_div_four]
    exact Real.strictAntiOn_cos
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  have hpos : 0 < 16 * Real.sqrt 2 * Real.cos (Real.pi / 16) :=
    mul_pos (by positivity) (lt_trans (by positivity) hcos_gt)
  rw [Real.norm_of_nonneg hpos.le]
  have hmul : 16 * Real.sqrt 2 * (Real.sqrt 2 / 2) = 16 := by
    calc 16 * Real.sqrt 2 * (Real.sqrt 2 / 2)
        = 8 * (Real.sqrt 2 * Real.sqrt 2) := by ring
      _ = 16 := by rw [Real.mul_self_sqrt zero_le_two]; ring
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end Int
