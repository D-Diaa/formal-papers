module

public import PaperLib.NumberTheory.Sieve.Powerfree
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Power-Free Integers in Arithmetic Progressions

This module proves the asymptotic count of $k$th-power-free positive integers in congruence classes
modulo $q \ge 1$ with error $O(X^{1/k})$ and expresses the leading density as $1 / \zeta(k)$ times
a finite product of explicit local Euler ratios at the prime divisors of $q$.

## Main declarations

- `PaperLib.Nat.localPowerfreeFactor`, `PaperLib.Nat.powerfreeCongruenceDensity`: local Euler ratio
  at prime powers and asymptotic congruence density $\delta_k(a, q)$
- `PaperLib.Nat.isBigO_card_powerfree_mod`: asymptotic count
  $\#\{1 \le n \le X : \mathrm{IsPowerFree}\ k\ n \wedge n \equiv a \pmod{q}\}
  = \delta_k(a, q) X + O(X^{1/k})$
- `PaperLib.Nat.powerfreeCongruenceDensity_mod_one`,
  `PaperLib.Nat.powerfreeCongruenceDensity_eq_prod_localFactor`:
  exact evaluation of $\delta_k(a, q)$ in terms of $1 / \zeta(k)$ and local Euler ratios
-/

public section

namespace PaperLib

open Filter Finset Asymptotics

namespace Nat

open scoped PaperLib.Nat.Powerfree

section CongruenceCount

/-- Solutions to $c \cdot m \equiv a \pmod{q}$ in $[1, M]$ vanish when $\gcd(c, q) \nmid a$. -/
private lemma card_Icc_mul_modEq_of_not_dvd (c a q M : ℕ) (hndvd : ¬Nat.gcd c q ∣ a) :
    ((Icc 1 M).filter fun m ↦ c * m ≡ a [MOD q]).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ hmod
  apply hndvd
  have h1 : Nat.gcd c q ∣ c * m := dvd_mul_of_dvd_left (Nat.gcd_dvd_left c q) m
  have h2 : Nat.gcd c q ∣ q := Nat.gcd_dvd_right c q
  rw [Nat.dvd_iff_mod_eq_zero] at h1 ⊢
  have hmod' : (c * m) % q = a % q := hmod
  calc a % Nat.gcd c q
    _ = (a % q) % Nat.gcd c q := (Nat.mod_mod_of_dvd a h2).symm
    _ = (c * m % q) % Nat.gcd c q := by rw [hmod']
    _ = (c * m) % Nat.gcd c q := Nat.mod_mod_of_dvd (c * m) h2
    _ = 0 := h1

/-- Counting solutions to $c \cdot m \equiv a \pmod{q}$ in $[1, M]$ when $\gcd(c, q) \mid a$. -/
private lemma abs_card_Icc_mul_modEq_sub_le (c a q M : ℕ) (hq : 1 ≤ q)
    (hdvd : Nat.gcd c q ∣ a) :
    |(((Icc 1 M).filter fun m ↦ c * m ≡ a [MOD q]).card : ℝ) -
      (Nat.gcd c q : ℝ) / (q : ℝ) * (M : ℝ)| ≤ 1 := by
  set g := Nat.gcd c q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c (by omega)
  set q' := q / g
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right c q)) hg_pos
  set c' := c / g
  set a' := a / g
  have hcop : c'.Coprime q' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmod_iff : ∀ m : ℕ, c * m ≡ a [MOD q] ↔ c' * m ≡ a' [MOD q'] := by
    intro m
    have hc : c = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c q)).symm
    have hq_eq : q = g * q' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c q)).symm
    have ha : a = g * a' := (Nat.mul_div_cancel' hdvd).symm
    rw [hc, ha, hq_eq, mul_assoc g c' m]
    simp only [Nat.ModEq]
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact ⟨fun h ↦ mul_left_cancel₀ hg_pos.ne' h, fun h ↦ congr_arg (g * ·) h⟩
  have hex_inv : ∃ u : ℕ, (u * c') % q' = 1 % q' := by
    refine ⟨(Nat.gcdA c' q' % (q' : ℤ)).toNat, ?_⟩
    have hbez : (Nat.gcd c' q' : ℤ) = (c' : ℤ) * Nat.gcdA c' q' + (q' : ℤ) * Nat.gcdB c' q' :=
      Nat.gcd_eq_gcd_ab c' q'
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hnonneg : (0 : ℤ) ≤ Nat.gcdA c' q' % (q' : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq'_pos.ne')
    have hcast : (((Nat.gcdA c' q' % (q' : ℤ)).toNat : ℕ) : ℤ) = Nat.gcdA c' q' % (q' : ℤ) :=
      Int.toNat_of_nonneg hnonneg
    rw [← Int.natCast_inj]
    push_cast
    rw [hcast]
    have hmod_z : (Nat.gcdA c' q' % (q' : ℤ) * (c' : ℤ)) % (q' : ℤ) = (1 : ℤ) % (q' : ℤ) := by
      calc (Nat.gcdA c' q' % (q' : ℤ) * (c' : ℤ)) % (q' : ℤ)
        _ = (Nat.gcdA c' q' * (c' : ℤ)) % (q' : ℤ) := by
          rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        _ = ((c' : ℤ) * Nat.gcdA c' q' + (q' : ℤ) * Nat.gcdB c' q') % (q' : ℤ) := by
          rw [mul_comm, Int.add_mul_emod_self_left]
        _ = (1 : ℤ) % (q' : ℤ) := by rw [← hbez]
    exact hmod_z
  obtain ⟨u, hu⟩ := hex_inv
  set r0 := (u * a') % q'
  have hr0_lt : r0 < q' := Nat.mod_lt _ hq'_pos
  have hres_iff : ∀ m : ℕ, c * m ≡ a [MOD q] ↔ m % q' = r0 := by
    intro m
    rw [hmod_iff]
    simp only [Nat.ModEq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc m % q'
        _ = (1 * m) % q' := by rw [one_mul]
        _ = ((1 % q') * (m % q')) % q' := by rw [Nat.mul_mod]
        _ = (((u * c') % q') * (m % q')) % q' := by rw [hu]
        _ = ((u * c') * m) % q' := by rw [← Nat.mul_mod]
        _ = (u * (c' * m)) % q' := by rw [mul_assoc]
        _ = ((u % q') * ((c' * m) % q')) % q' := by rw [Nat.mul_mod]
        _ = ((u % q') * (a' % q')) % q' := by rw [h]
        _ = r0 := by rw [← Nat.mul_mod]
    · calc (c' * m) % q'
        _ = ((c' % q') * (m % q')) % q' := by rw [Nat.mul_mod]
        _ = ((c' % q') * ((u * a') % q')) % q' := by dsimp only [r0] at h; rw [h]
        _ = (c' * (u * a')) % q' := by rw [← Nat.mul_mod]
        _ = ((u * c') * a') % q' := by ring_nf
        _ = (((u * c') % q') * (a' % q')) % q' := by rw [Nat.mul_mod]
        _ = ((1 % q') * (a' % q')) % q' := by rw [hu]
        _ = (1 * a') % q' := by rw [← Nat.mul_mod]
        _ = a' % q' := by rw [one_mul]
  have hfilter_eq :
      ((Icc 1 M).filter fun m ↦ c * m ≡ a [MOD q]) =
        (Icc 1 M).filter fun m ↦ m % q' = r0 :=
    Finset.filter_congr fun m _ ↦ hres_iff m
  rw [hfilter_eq]
  have hcard_range :
      ∀ N : ℕ, ((Finset.range N).filter fun m ↦ m % q' = r0).card =
        N / q' + if r0 < N % q' then 1 else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hdiv : (N + 1) / q' = N / q' + if (N + 1) % q' = 0 then 1 else 0 := by
        rw [Nat.succ_div]
        by_cases hq : q' ∣ N + 1
        · simp only [hq, Nat.dvd_iff_mod_eq_zero.mp hq, ↓reduceIte]
        · have hne : (N + 1) % q' ≠ 0 := mt Nat.dvd_iff_mod_eq_zero.mpr hq
          simp only [hq, hne, ↓reduceIte]
      by_cases hN : N % q' = r0
      · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hN,
          Finset.card_insert_of_notMem (by simp), ih, hdiv]
        have hmodN : (N + 1) % q' = (r0 + 1) % q' := by
          calc (N + 1) % q' = ((N % q') + (1 % q')) % q' := Nat.add_mod N 1 q'
            _ = ((r0 % q') + (1 % q')) % q' := by rw [hN, Nat.mod_eq_of_lt hr0_lt]
            _ = (r0 + 1) % q' := (Nat.add_mod r0 1 q').symm
        by_cases hwrap : r0 + 1 = q'
        · have h0 : (N + 1) % q' = 0 := by rw [hmodN, hwrap, Nat.mod_self]
          have hnotltN : ¬r0 < N % q' := by rw [hN]; omega
          simp only [h0, hnotltN, Nat.not_lt_zero, ↓reduceIte]
        · have hlt_q' : r0 + 1 < q' := by omega
          have hmod_eq : (N + 1) % q' = r0 + 1 := by rw [hmodN, Nat.mod_eq_of_lt hlt_q']
          have hne0 : (N + 1) % q' ≠ 0 := by omega
          have hlt1 : r0 < (N + 1) % q' := by omega
          have hnotltN : ¬r0 < N % q' := by rw [hN]; omega
          simp only [hne0, hlt1, hnotltN, ↓reduceIte]
      · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hN, ih, hdiv]
        by_cases hwrap : (N + 1) % q' = 0
        · have hmodN : N % q' = q' - 1 := by
            have := Nat.div_add_mod N q'
            have := Nat.div_add_mod (N + 1) q'
            have hmul_step : q' * (N / q' + 1) = q' * (N / q') + q' := by ring
            rw [hdiv] at this
            simp only [hwrap, ↓reduceIte] at this
            omega
          have hltN : r0 < N % q' := by omega
          simp only [hwrap, hltN, Nat.not_lt_zero, ↓reduceIte]
        · have hmod_eq : (N + 1) % q' = N % q' + 1 := by
            have := Nat.div_add_mod N q'
            have := Nat.div_add_mod (N + 1) q'
            have hmul_step : q' * (N / q' + 0) = q' * (N / q') := by ring
            rw [hdiv] at this
            simp only [hwrap, ↓reduceIte] at this
            omega
          have hiff : r0 < N % q' + 1 ↔ r0 < N % q' := by omega
          have hne_succ : N % q' + 1 ≠ 0 := by omega
          rw [hmod_eq]
          simp only [hne_succ, hiff, ↓reduceIte]
          ring
  have hIcc_eq :
      ((Icc 1 M).filter fun m ↦ m % q' = r0).card =
        ((Finset.range (M + 1)).filter fun m ↦ m % q' = r0).card -
          if 0 = r0 then 1 else 0 := by
    have hsplit : Finset.range (M + 1) = insert 0 (Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    by_cases h0 : 0 = r0
    · have h0_mod : 0 % q' = r0 := by simpa using h0
      rw [hsplit, Finset.filter_insert, ite_eq_left h0_mod, Finset.card_insert_of_notMem (by simp),
        ite_eq_left h0]
      omega
    · have h0_mod : ¬(0 % q' = r0) := by simpa using h0
      rw [hsplit, Finset.filter_insert, ite_eq_right h0_mod, ite_eq_right h0]
      omega
  rw [hIcc_eq, hcard_range (M + 1)]
  have hratio : (g : ℝ) / (q : ℝ) = 1 / (q' : ℝ) := by
    have hq_eq : (q : ℝ) = (g : ℝ) * (q' : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right c q)).symm
    rw [hq_eq]
    field_simp [show (g : ℝ) ≠ 0 by positivity, show (q' : ℝ) ≠ 0 by positivity]
  rw [hratio]
  have hq'_real : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'_pos
  have hbound_div :
      ((M / q' : ℕ) : ℝ) ≤ (M : ℝ) / (q' : ℝ) ∧
        (M : ℝ) / (q' : ℝ) < ((M / q' : ℕ) : ℝ) + 1 := by
    constructor
    · rw [le_div_iff₀ hq'_real]
      exact_mod_cast Nat.div_mul_le_self M q'
    · rw [div_lt_iff₀ hq'_real]
      have hlt : M < (M / q' + 1) * q' := by
        have := Nat.lt_div_mul_add hq'_pos (a := M)
        linarith
      exact_mod_cast hlt
  have hcard_nat :
      M / q' ≤
        (M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) - (if 0 = r0 then 1 else 0) ∧
      (M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) - (if 0 = r0 then 1 else 0) ≤
        M / q' + 1 := by
    by_cases hmod0 : (M + 1) % q' = 0
    · have hnotlt : ¬r0 < (M + 1) % q' := by omega
      rw [ite_eq_right hnotlt, add_zero]
      have hdvd_q' : q' ∣ M + 1 := Nat.dvd_of_mod_eq_zero hmod0
      have hpos1 : 1 ≤ (M + 1) / q' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd_q') hq'_pos
      have hsucc_div : (M + 1) / q' = M / q' + 1 := by
        have h1 : M + 1 = q' * ((M + 1) / q') := (Nat.mul_div_cancel' hdvd_q').symm
        have hq_split : q' * ((M + 1) / q') = q' * ((M + 1) / q' - 1) + q' := by
          cases hq : (M + 1) / q' with
          | zero => omega
          | succ k => simp; ring
        have h2 : M = q' * ((M + 1) / q' - 1) + (q' - 1) := by omega
        have hrem0 : (q' - 1) / q' = 0 := Nat.div_eq_of_lt (by omega)
        have hdiv_M : M / q' = (M + 1) / q' - 1 := by
          conv_lhs => rw [h2]
          rw [Nat.mul_add_div hq'_pos, hrem0]
          ring
        omega
      split_ifs <;> omega
    · have hmod_ne : M % q' ≠ q' - 1 := by
        intro heq
        apply hmod0
        have hm := Nat.div_add_mod M q'
        have hm1 : M + 1 = q' * (M / q' + 1) := by
          rw [mul_add, mul_one]; omega
        rw [hm1, Nat.mul_mod_right]
      have hmod_lt : M % q' + 1 < q' := by
        have := Nat.mod_lt M hq'_pos
        omega
      have hsame_div : (M + 1) / q' = M / q' := by
        have hm := Nat.div_add_mod M q'
        have hm1 : M + 1 = q' * (M / q') + (M % q' + 1) := by omega
        rw [hm1, Nat.mul_add_div hq'_pos, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hsame_mod : (M + 1) % q' = M % q' + 1 := by
        have hm := Nat.div_add_mod M q'
        have hm1 : M + 1 = q' * (M / q') + (M % q' + 1) := by omega
        rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      rw [hsame_div, hsame_mod]
      have h01 : ∀ x b1 b2 : ℕ, b1 ≤ 1 → b2 ≤ 1 → (b2 = 1 → b1 = 1) →
          x ≤ x + b1 - b2 ∧ x + b1 - b2 ≤ x + 1 := fun x b1 b2 hb1 hb2 himp ↦ by omega
      refine h01 (M / q') _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) fun h2 ↦ ?_
      split_ifs at h2 with hr0
      split_ifs with hlt
      · rfl
      · exfalso; rw [← hr0] at hlt; exact hlt (Nat.zero_lt_succ _)
  have hcard_bounds :
      (M : ℝ) / (q' : ℝ) - 1 ≤
        (((M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) -
          if 0 = r0 then 1 else 0 : ℕ) : ℝ) ∧
      (((M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) -
          if 0 = r0 then 1 else 0 : ℕ) : ℝ) ≤ (M : ℝ) / (q' : ℝ) + 1 := by
    have h1 : ((M / q' : ℕ) : ℝ) ≤
        (((M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) -
          if 0 = r0 then 1 else 0 : ℕ) : ℝ) := by exact_mod_cast hcard_nat.1
    have h2 :
        (((M + 1) / q' + (if r0 < (M + 1) % q' then 1 else 0) -
          if 0 = r0 then 1 else 0 : ℕ) : ℝ) ≤ ((M / q' : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard_nat.2
    exact ⟨by linarith [hbound_div.2], by linarith [hbound_div.1]⟩
  rw [abs_le, one_div_mul_eq_div]
  constructor <;> linarith [hcard_bounds.1, hcard_bounds.2]

end CongruenceCount

section DensityAndAsymptotics

open _root_.ArithmeticFunction

/-- Local Euler ratio at prime $p$ and exponent $e$ for $k$th-power-free integers congruent to
$a \pmod{p^e}$. -/
noncomputable def localPowerfreeFactor (k a p e : ℕ) : ℝ :=
  (1 - if Nat.gcd (p ^ k) (p ^ e) ∣ a then (Nat.gcd (p ^ k) (p ^ e) : ℝ) / (p : ℝ) ^ k else 0) /
    (1 - 1 / (p : ℝ) ^ k)

/-- Definitional unfolding of `Nat.localPowerfreeFactor`. -/
theorem localPowerfreeFactor_def (k a p e : ℕ) :
    localPowerfreeFactor k a p e =
      (1 - if Nat.gcd (p ^ k) (p ^ e) ∣ a then (Nat.gcd (p ^ k) (p ^ e) : ℝ) / (p : ℝ) ^ k else 0) /
        (1 - 1 / (p : ℝ) ^ k) := by
  rfl

/-- Asymptotic density $\delta_k(a, q)$ of $k$th-power-free positive integers congruent to
$a \pmod{q}$. -/
noncomputable def powerfreeCongruenceDensity (k a q : ℕ) : ℝ :=
  ∑' d : ℕ, if d = 0 then 0
    else if Nat.gcd (d ^ k) q ∣ a then
      (moebius d : ℝ) * (Nat.gcd (d ^ k) q : ℝ) / ((q : ℝ) * (d : ℝ) ^ k)
    else 0

/-- Definitional unfolding of `Nat.powerfreeCongruenceDensity`. -/
theorem powerfreeCongruenceDensity_def (k a q : ℕ) :
    powerfreeCongruenceDensity k a q =
      ∑' d : ℕ, if d = 0 then 0
        else if Nat.gcd (d ^ k) q ∣ a then
          (moebius d : ℝ) * (Nat.gcd (d ^ k) q : ℝ) / ((q : ℝ) * (d : ℝ) ^ k)
        else 0 := by
  rfl

private noncomputable def densityTerm (k a q d : ℕ) : ℝ :=
  if d = 0 then 0
  else if Nat.gcd (d ^ k) q ∣ a then
    (moebius d : ℝ) * (Nat.gcd (d ^ k) q : ℝ) / ((q : ℝ) * (d : ℝ) ^ k)
  else 0

private lemma norm_densityTerm_le {k : ℕ} (a : ℕ) {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    ‖densityTerm k a q d‖ ≤ 1 / (d : ℝ) ^ k := by
  rw [Real.norm_eq_abs, densityTerm]
  split_ifs with hd0 hdvd
  · simp
  · have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    have hgcd : (Nat.gcd (d ^ k) q : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.gcd_le_right (d ^ k) (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) k
    rw [abs_div, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.gcd (d ^ k) q)),
      abs_of_pos hq_pos, abs_of_pos hd_pos, div_le_div_iff₀ (mul_pos hq_pos hd_pos) hd_pos]
    calc |(moebius d : ℝ)| * (Nat.gcd (d ^ k) q : ℝ) * (d : ℝ) ^ k
      _ ≤ 1 * (q : ℝ) * (d : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul hmu hgcd (by positivity) zero_le_one) hd_pos.le
      _ = 1 * ((q : ℝ) * (d : ℝ) ^ k) := by ring
  · simp

private lemma summable_densityTerm {k : ℕ} (hk : 2 ≤ k) (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    Summable (densityTerm k a q) :=
  ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded
    (norm_densityTerm_le a hq)

private lemma tail_one_div_nat_pow_le {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    ∑' d : ℕ, (if M < d then 1 / (d : ℝ) ^ k else 0) ≤
      if M = 0 then 2 else 2 / (M : ℝ) ^ (k - 1) := by
  have hs : Summable fun d : ℕ ↦ 1 / (d : ℝ) ^ k :=
    (Real.summable_one_div_nat_pow (p := k)).mpr (by omega)
  have hshift :
      (∑' d : ℕ, if M < d then 1 / (d : ℝ) ^ k else 0) =
        ∑' n : ℕ, 1 / ((M + 1 + n : ℕ) : ℝ) ^ k := by
    have h1 :
        (∑' n : ℕ, if M < M + 1 + n then 1 / ((M + 1 + n : ℕ) : ℝ) ^ k else 0) =
          ∑' d : ℕ, if M < d then 1 / (d : ℝ) ^ k else 0 := by
      refine (tsum_eq_tsum_of_ne_zero_bij (fun n ↦ M + 1 + n.1)
        (fun a b h ↦ Subtype.ext (by dsimp only at h; omega))
        (fun d hd_mem ↦ ?_) (fun _ ↦ rfl)).symm
      have hlt : M < d := by
        by_contra hle
        simp [hle] at hd_mem
      exact ⟨⟨d - (M + 1), by
        simp only [Function.mem_support, ite_eq_left (show M < M + 1 + (d - (M + 1)) by omega)]
        positivity⟩, by dsimp only; omega⟩
    rw [← h1]
    congr 1 with n
    exact ite_eq_left (by omega)
  rw [hshift]
  have hk_ge2 : ∀ d : ℕ, 1 ≤ d → 1 / (d : ℝ) ^ k ≤ 1 / (d : ℝ) ^ 2 := fun d hd ↦
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hd) hk)
  rcases eq_or_ne M 0 with rfl | hM
  · simp only [zero_add, ite_true]
    have hterm : ∀ n : ℕ, 1 / ((1 + n : ℕ) : ℝ) ^ k ≤
        if n = 0 then 1 else 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [ite_eq_right hn]
        calc 1 / ((1 + n : ℕ) : ℝ) ^ k
          _ ≤ 1 / ((1 + n : ℕ) : ℝ) ^ 2 := hk_ge2 (1 + n) (by omega)
          _ ≤ 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            apply one_div_le_one_div_of_le (by positivity)
            push_cast
            nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn]
    have htele :
        HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) 2 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by split_ifs <;> positivity)]
      have hpart : ∀ N : ℕ, 1 ≤ N →
          (∑ n ∈ Finset.range N, if n = 0 then (1 : ℝ) else 1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) =
            2 - 1 / (N : ℝ) := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base => simp; norm_num
        | succ m hm ih =>
          rw [Finset.sum_range_succ, ih, ite_eq_right (by omega)]
          push_cast
          field_simp [show (m : ℝ) ≠ 0 by positivity, show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
      refine Filter.Tendsto.congr'
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (hpart N hN).symm⟩) ?_
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (hs.comp_injective (fun a b h ↦ by omega)).tsum_le_of_sum_le fun s ↦
      (sum_le_sum fun n _ ↦ hterm n).trans
        ((htele.summable.sum_le_tsum s fun n _ ↦ by split_ifs <;> positivity).trans
          htele.tsum_eq.le)
  · rw [ite_eq_right hM]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hterm : ∀ n : ℕ, 1 / ((M + 1 + n : ℕ) : ℝ) ^ k ≤
        (1 / (M : ℝ) ^ (k - 2)) * (1 / (((M + n : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) := by
      intro n
      have hpow : ((M + 1 + n : ℕ) : ℝ) ^ k =
          ((M + 1 + n : ℕ) : ℝ) ^ (k - 2) * ((M + 1 + n : ℕ) : ℝ) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have hgeM : (M : ℝ) ^ (k - 2) ≤ ((M + 1 + n : ℕ) : ℝ) ^ (k - 2) :=
        pow_le_pow_left₀ hM_pos.le (by exact_mod_cast (show M ≤ M + 1 + n by omega)) _
      have hsq : ((M + n : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ) ≤ ((M + 1 + n : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hM]
      rw [hpow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul hgeM hsq (by positivity) (by positivity))
    have htele :
        HasSum (fun n : ℕ ↦ 1 / (((M + n : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) (1 / (M : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
      have hpart : ∀ N : ℕ,
          (∑ n ∈ Finset.range N, 1 / (((M + n : ℕ) : ℝ) * ((M + n + 1 : ℕ) : ℝ))) =
            1 / (M : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast
          field_simp [show (M : ℝ) + (m : ℝ) ≠ 0 by positivity,
            show (M : ℝ) + (m : ℝ) + 1 ≠ 0 by positivity]
          ring
      simp_rw [hpart]
      have hlim : Filter.Tendsto (fun N : ℕ ↦ 1 / ((M + N : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.Tendsto.congr (fun n ↦ add_comm n M) (Filter.tendsto_add_atTop_nat M))
      simpa using (tendsto_const_nhds (x := 1 / (M : ℝ))).sub hlim
    have hmul := htele.mul_left (1 / (M : ℝ) ^ (k - 2))
    have hle := (hs.comp_injective (fun a b h ↦ by omega)).tsum_le_of_sum_le fun s ↦
      (sum_le_sum fun n _ ↦ hterm n).trans
        ((hmul.summable.sum_le_tsum s fun _ _ ↦ by positivity).trans hmul.tsum_eq.le)
    dsimp only [Function.comp_apply] at hle
    have heq : 1 / (M : ℝ) ^ (k - 2) * (1 / (M : ℝ)) = 1 / (M : ℝ) ^ (k - 1) := by
      rw [one_div_mul_one_div, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
    have h2le : (1 : ℝ) / (M : ℝ) ^ (k - 1) ≤ 2 / (M : ℝ) ^ (k - 1) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

private lemma card_powerfree_Icc_eq_sum_moebius (k a q N D : ℕ) (hk : 2 ≤ k) (hD_pos : 1 ≤ D)
    (hD_pow_le_N : ∀ d : ℕ, 1 ≤ d → d ≤ D → d ^ k ≤ N)
    (hN_lt_D1_pow : ∀ d : ℕ, D < d → N < d ^ k) :
    (((Icc 1 N).filter fun n ↦ IsPowerFree k n ∧ n ≡ a [MOD q]).card : ℝ) =
      ∑ d ∈ Icc 1 D, (moebius d : ℝ) *
        (((Icc 1 (N / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) := by
  have h1 :
      (((Icc 1 N).filter fun n ↦ IsPowerFree k n ∧ n ≡ a [MOD q]).card : ℤ) =
        ∑ n ∈ (Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]), powerfreeIndicator k n := by
    rw [Finset.sum_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [powerfreeIndicator_eq_ite (by omega) (mem_Icc.mp hn).1]
    by_cases hm : n ≡ a [MOD q]
    · rw [ite_eq_left hm]
      by_cases hp : IsPowerFree k n
      · rw [ite_eq_left ⟨hp, hm⟩, ite_eq_left hp]
      · have hnot : ¬(IsPowerFree k n ∧ n ≡ a [MOD q]) := fun h ↦ hp h.1
        rw [ite_eq_right hnot, ite_eq_right hp]
    · have hnot : ¬(IsPowerFree k n ∧ n ≡ a [MOD q]) := fun h ↦ hm h.2
      rw [ite_eq_right hm, ite_eq_right hnot]
  have h2 :
      (∑ n ∈ (Icc 1 N).filter (fun n ↦ n ≡ a [MOD q]), powerfreeIndicator k n) =
        ∑ d ∈ Icc 1 D, moebius d *
          (((Icc 1 (N / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℤ) := by
    simp_rw [powerfreeIndicator_def, Finset.sum_filter]
    have hexp_n :
        (∑ n ∈ Icc 1 N, if n ≡ a [MOD q] then
          ∑ d ∈ Icc 1 n, if d ^ k ∣ n then moebius d else 0 else 0) =
        ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
          if n ≡ a [MOD q] then if d ∈ Icc 1 n ∧ d ^ k ∣ n then moebius d else 0 else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      split_ifs with hmod
      · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (mem_Icc.mp hn).2)
          fun d _ hd_not ↦ ite_eq_right fun h ↦ hd_not h.1]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        congr 1
        exact propext ⟨fun hdvd ↦ ⟨hd, hdvd⟩, fun h ↦ h.2⟩
      · simp
    rw [hexp_n, Finset.sum_comm]
    have houter :
        (∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
          if n ≡ a [MOD q] then if d ∈ Icc 1 n ∧ d ^ k ∣ n then moebius d else 0 else 0) =
        ∑ d ∈ Icc 1 D, ∑ n ∈ Icc 1 N,
          if n ≡ a [MOD q] then if d ∈ Icc 1 n ∧ d ^ k ∣ n then moebius d else 0 else 0 := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by
        calc D ≤ D ^ k := Nat.le_self_pow (by omega) D
          _ ≤ N := hD_pow_le_N D hD_pos le_rfl)) fun d hd hdD ↦ ?_).symm
      have hd_gt : D < d := by simp only [mem_Icc] at hd hdD; omega
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      split_ifs with hmod hcond
      · exfalso
        have hn_le : n ≤ N := (mem_Icc.mp hn).2
        have hdk_le : d ^ k ≤ n := Nat.le_of_dvd (mem_Icc.mp hn).1 hcond.2
        have := hN_lt_D1_pow d hd_gt
        omega
      · rfl
      · rfl
    rw [houter]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdk_pos : 0 < d ^ k := pow_pos (by omega) k
    have hinner :
        (∑ n ∈ Icc 1 N,
          if n ≡ a [MOD q] then if d ∈ Icc 1 n ∧ d ^ k ∣ n then moebius d else 0 else 0) =
        ∑ m ∈ Icc 1 (N / d ^ k),
          if d ^ k * m ≡ a [MOD q] then moebius d else 0 := by
      refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n / d ^ k) ?_ ?_ ?_ ?_
      · intro n hn hne
        have hcond : d ∈ Icc 1 n ∧ d ^ k ∣ n := by
          by_contra hnot; split_ifs at hne <;> simp at hne
        rw [mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1 hcond.2) hdk_pos, Nat.div_le_div_right hn.2⟩
      · intro n1 _ hne1 n2 _ hne2 hdiv
        have hdvd1 : d ^ k ∣ n1 := by
          by_contra hnot
          have hnot' : ¬(d ∈ Icc 1 n1 ∧ d ^ k ∣ n1) := fun h ↦ hnot h.2
          rw [ite_eq_right hnot'] at hne1
          split_ifs at hne1 <;> simp at hne1
        have hdvd2 : d ^ k ∣ n2 := by
          by_contra hnot
          have hnot' : ¬(d ∈ Icc 1 n2 ∧ d ^ k ∣ n2) := fun h ↦ hnot h.2
          rw [ite_eq_right hnot'] at hne2
          split_ifs at hne2 <;> simp at hne2
        rw [← Nat.mul_div_cancel' hdvd1, ← Nat.mul_div_cancel' hdvd2, hdiv]
      · intro m hm hne
        have hm_bounds := mem_Icc.mp hm
        have hmod : d ^ k * m ≡ a [MOD q] := by
          by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
        have hmem_n : d ^ k * m ∈ Icc 1 N := by
          rw [mem_Icc]
          refine ⟨by nlinarith, ?_⟩
          have hmul_le : m * d ^ k ≤ N := (Nat.le_div_iff_mul_le hdk_pos).mp hm_bounds.2
          linarith [show d ^ k * m = m * d ^ k by ring]
        have hcond_n : d ∈ Icc 1 (d ^ k * m) ∧ d ^ k ∣ d ^ k * m :=
          ⟨mem_Icc.mpr ⟨hd1, calc d ≤ d ^ k := Nat.le_self_pow (by omega) d
            _ ≤ d ^ k * m := Nat.le_mul_of_pos_right _ hm_bounds.1⟩, dvd_mul_right _ _⟩
        have hne_n :
            (if d ^ k * m ≡ a [MOD q] then
              if d ∈ Icc 1 (d ^ k * m) ∧ d ^ k ∣ d ^ k * m then moebius d else 0 else 0) ≠ 0 := by
          rw [ite_eq_left hmod, ite_eq_left hcond_n]
          rwa [ite_eq_left hmod] at hne
        exact ⟨d ^ k * m, hmem_n, hne_n, Nat.mul_div_cancel_left m hdk_pos⟩
      · intro n _ hne
        have hcond : d ∈ Icc 1 n ∧ d ^ k ∣ n := by
          by_contra hnot; split_ifs at hne <;> simp at hne
        have hmod : n ≡ a [MOD q] := by
          by_contra hnot; rw [ite_eq_right hnot] at hne; exact hne rfl
        have hmul_eq : d ^ k * (n / d ^ k) = n := Nat.mul_div_cancel' hcond.2
        rw [ite_eq_left hmod, ite_eq_left hcond, ite_eq_left (hmul_eq.symm ▸ hmod)]
    rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h1.trans h2

private lemma abs_fin_sum_densityTerm_sub_le (k a q D : ℕ) (hq : 1 ≤ q) (X : ℝ) (hX : 1 ≤ X) :
    |∑ d ∈ Icc 1 D,
      ((moebius d : ℝ) *
        (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
        densityTerm k a q d * X)| ≤ 2 * (D : ℝ) := by
  calc |∑ d ∈ Icc 1 D, _|
    _ ≤ ∑ d ∈ Icc 1 D, |((moebius d : ℝ) *
        (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
        densityTerm k a q d * X)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Icc 1 D, (2 : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hd_ne : d ≠ 0 := by omega
      have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      rw [densityTerm, ite_eq_right hd_ne]
      split_ifs with hdvd
      · have hc_err := abs_card_Icc_mul_modEq_sub_le (d ^ k) a q (⌊X⌋₊ / d ^ k) hq hdvd
        have hgcd_nonneg : 0 ≤ (Nat.gcd (d ^ k) q : ℝ) / (q : ℝ) := by positivity
        have hgcd_le : (Nat.gcd (d ^ k) q : ℝ) / (q : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.gcd_le_right (d ^ k) (by omega))
        have hfloor_err : |((⌊X⌋₊ / d ^ k : ℕ) : ℝ) - X / (d : ℝ) ^ k| ≤ 1 := by
          have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
          have hdiv_eq : ⌊X⌋₊ / d ^ k = ⌊X / (d : ℝ) ^ k⌋₊ := by
            rw [Nat.eq_iff_le_and_ge]
            refine ⟨Nat.le_floor ?_, ?_⟩
            · rw [le_div_iff₀ hdk_pos]
              have h1 : ((⌊X⌋₊ / d ^ k * d ^ k : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ (d ^ k)
              push_cast at h1
              exact h1.trans (Nat.floor_le (by linarith))
            · have hdk_nat_pos : 0 < d ^ k := pow_pos (by omega) k
              rw [Nat.le_div_iff_mul_le hdk_nat_pos]
              have hlt : (⌊X / (d : ℝ) ^ k⌋₊ * d ^ k : ℕ) < ⌊X⌋₊ + 1 := by
                rw [← Nat.cast_lt (α := ℝ)]
                push_cast
                calc (⌊X / (d : ℝ) ^ k⌋₊ : ℝ) * (d : ℝ) ^ k
                  _ ≤ (X / (d : ℝ) ^ k) * (d : ℝ) ^ k :=
                    mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hdk_pos.le
                  _ = X := div_mul_cancel₀ X hdk_pos.ne'
                  _ < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
              omega
          rw [hdiv_eq, abs_le]
          constructor
          · linarith [Nat.lt_floor_add_one (X / (d : ℝ) ^ k)]
          · linarith [Nat.floor_le (show 0 ≤ X / (d : ℝ) ^ k by positivity)]
        have hrew :
            (moebius d : ℝ) *
              (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
              (moebius d : ℝ) * (Nat.gcd (d ^ k) q : ℝ) / ((q : ℝ) * (d : ℝ) ^ k) * X =
            (moebius d : ℝ) *
              ((((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
              (Nat.gcd (d ^ k) q : ℝ) / (q : ℝ) * ((⌊X⌋₊ / d ^ k : ℕ) : ℝ)) +
            (moebius d : ℝ) * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ)) *
              (((⌊X⌋₊ / d ^ k : ℕ) : ℝ) - X / (d : ℝ) ^ k) := by ring
        rw [hrew]
        have hterm1 :
            |(moebius d : ℝ) *
              ((((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
              (Nat.gcd (d ^ k) q : ℝ) / (q : ℝ) * ((⌊X⌋₊ / d ^ k : ℕ) : ℝ))| ≤ 1 := by
          rw [abs_mul]
          calc |(moebius d : ℝ)| * |_| ≤ 1 * 1 := mul_le_mul hmu hc_err (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hterm2 :
            |(moebius d : ℝ) * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ)) *
              (((⌊X⌋₊ / d ^ k : ℕ) : ℝ) - X / (d : ℝ) ^ k)| ≤ 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hgcd_nonneg]
          have h12 : |(moebius d : ℝ)| * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ)) ≤ 1 := by
            calc |(moebius d : ℝ)| * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ))
              _ ≤ 1 * 1 := mul_le_mul hmu hgcd_le hgcd_nonneg zero_le_one
              _ = 1 := one_mul 1
          calc |(moebius d : ℝ)| * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ)) * |_|
            _ ≤ 1 * 1 := mul_le_mul h12 hfloor_err (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have habs := abs_add_le
          ((moebius d : ℝ) *
            ((((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
            (Nat.gcd (d ^ k) q : ℝ) / (q : ℝ) * ((⌊X⌋₊ / d ^ k : ℕ) : ℝ)))
          ((moebius d : ℝ) * ((Nat.gcd (d ^ k) q : ℝ) / (q : ℝ)) *
            (((⌊X⌋₊ / d ^ k : ℕ) : ℝ) - X / (d : ℝ) ^ k))
        linarith
      · rw [card_Icc_mul_modEq_of_not_dvd (d ^ k) a q (⌊X⌋₊ / d ^ k) hdvd]
        simp
    _ = 2 * (D : ℝ) := by simp [Nat.card_Icc]; ring

private lemma abs_tail_sum_densityTerm_le {k : ℕ} (hk : 2 ≤ k) (a : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (X : ℝ) (hX : 1 ≤ X) :
    |(∑ d ∈ Icc 1 ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊, densityTerm k a q d * X) -
      powerfreeCongruenceDensity k a q * X| ≤ 3 * X ^ ((1 : ℝ) / (k : ℝ)) := by
  set D := ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊
  have hX1k_pos : 0 < X ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hX1k_lt_D1 : X ^ ((1 : ℝ) / (k : ℝ)) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
  let finTerm : ℕ → ℝ := fun d ↦ if d ∈ Icc 1 D then densityTerm k a q d else 0
  let tailTerm : ℕ → ℝ := fun d ↦ if D < d then densityTerm k a q d else 0
  have hs_tail : Summable tailTerm :=
    ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded fun d ↦ by
      rw [Real.norm_eq_abs]; dsimp [tailTerm]; split_ifs with hd
      · exact norm_densityTerm_le a hq d
      · simp
  have hsplit_tsum :
      powerfreeCongruenceDensity k a q =
        (∑ d ∈ Icc 1 D, densityTerm k a q d) + ∑' d : ℕ, tailTerm d := by
    have h0 : densityTerm k a q 0 = 0 := by simp [densityTerm]
    have hs1 : Summable finTerm :=
      summable_of_ne_finset_zero (s := Icc 1 D) fun d hd ↦ ite_eq_right hd
    have hdecomp : ∀ d : ℕ, densityTerm k a q d = finTerm d + tailTerm d := by
      intro d; dsimp [finTerm, tailTerm]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [h0]
      · by_cases hdD : d ≤ D
        · have h1 : d ∈ Icc 1 D := mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hdD⟩
          have h2 : ¬D < d := by omega
          simp [h1, h2]
        · have h1 : d ∉ Icc 1 D := by simp [mem_Icc]; omega
          have h2 : D < d := by omega
          simp [h1, h2]
    have htsum_eq : powerfreeCongruenceDensity k a q = ∑' d : ℕ, densityTerm k a q d := by
      simp [powerfreeCongruenceDensity, densityTerm]
    have hfin_sum : (∑' d : ℕ, finTerm d) = ∑ d ∈ Icc 1 D, finTerm d :=
      tsum_eq_sum fun d hd ↦ by dsimp [finTerm]; exact ite_eq_right hd
    have htsum_split : (∑' d : ℕ, densityTerm k a q d) = ∑' d : ℕ, (finTerm d + tailTerm d) :=
      tsum_congr hdecomp
    rw [htsum_eq, htsum_split, hs1.tsum_add hs_tail, hfin_sum]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp [finTerm]
    exact ite_eq_left hd
  have hsub_eq :
      (∑ d ∈ Icc 1 D, densityTerm k a q d * X) - powerfreeCongruenceDensity k a q * X =
        -(X * ∑' d : ℕ, tailTerm d) := by
    rw [← Finset.sum_mul, hsplit_tsum, add_mul]; ring
  rw [hsub_eq, abs_neg, abs_mul, abs_of_pos (by linarith)]
  let tailInv : ℕ → ℝ := fun d ↦ if D < d then 1 / (d : ℝ) ^ k else 0
  let tailInvRem : ℕ → ℝ := fun d ↦ if D + 1 < d then 1 / (d : ℝ) ^ k else 0
  have hs_abs : Summable tailInv :=
    ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded fun d ↦ by
      rw [Real.norm_eq_abs]; dsimp [tailInv]; split_ifs <;> simp
  have hs_rem : Summable tailInvRem :=
    ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded fun d ↦ by
      rw [Real.norm_eq_abs]; dsimp [tailInvRem]; split_ifs <;> simp
  have hsplit_tail :
      (∑' d : ℕ, tailInv d) = 1 / ((D + 1 : ℕ) : ℝ) ^ k + ∑' d : ℕ, tailInvRem d := by
    have hs_single : Summable fun d : ℕ ↦ if d = D + 1 then 1 / (d : ℝ) ^ k else 0 :=
      summable_of_ne_finset_zero (s := {D + 1}) fun d hd ↦ ite_eq_right (by simpa using hd)
    have hdecomp2 :
        tailInv = fun d : ℕ ↦ (if d = D + 1 then 1 / (d : ℝ) ^ k else 0) + tailInvRem d := by
      ext d; dsimp [tailInv, tailInvRem]
      by_cases h1 : d = D + 1
      · subst h1; simp
      · have hiff : D < d ↔ D + 1 < d := by omega
        simp [h1, hiff]
    rw [hdecomp2, hs_single.tsum_add hs_rem, tsum_ite_eq]
  have htail_le :
      |∑' d : ℕ, tailTerm d| ≤ 1 / ((D + 1 : ℕ) : ℝ) ^ k + 2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1) := by
    calc |∑' d : ℕ, tailTerm d|
      _ ≤ ∑' d : ℕ, ‖tailTerm d‖ := norm_tsum_le_tsum_norm hs_tail.norm
      _ ≤ ∑' d : ℕ, tailInv d := by
        refine hs_tail.norm.tsum_le_tsum (fun d ↦ ?_) hs_abs
        dsimp [tailTerm, tailInv]; split_ifs with hd
        · exact norm_densityTerm_le a hq d
        · simp
      _ = 1 / ((D + 1 : ℕ) : ℝ) ^ k + ∑' d : ℕ, tailInvRem d := hsplit_tail
      _ ≤ 1 / ((D + 1 : ℕ) : ℝ) ^ k + 2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1) := by
        have := tail_one_div_nat_pow_le hk (D + 1)
        rw [ite_eq_right (by omega)] at this
        linarith
  have hD1_ge : X ^ ((1 : ℝ) / (k : ℝ)) ≤ ((D + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1_term : X * (1 / ((D + 1 : ℕ) : ℝ) ^ k) ≤ 1 := by
    have hpow_ge : X ≤ ((D + 1 : ℕ) : ℝ) ^ k := by
      calc X = (X ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            simp [show (k : ℝ) ≠ 0 by positivity]
        _ ≤ ((D + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ hX1k_pos.le hD1_ge k
    rw [mul_one_div, div_le_one (by positivity)]; exact hpow_ge
  have h2_term : X * (2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1)) ≤ 2 * X ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpow_ge : (X ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) ≤ ((D + 1 : ℕ) : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ hX1k_pos.le hD1_ge (k - 1)
    have hX_pow_rel : X / (X ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1) = X ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : (1 : ℝ) - (1 : ℝ) / (k : ℝ) * ((k - 1 : ℕ) : ℝ) = (1 : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]; field_simp [show (k : ℝ) ≠ 0 by positivity]; ring
      calc X / X ^ ((1 : ℝ) / (k : ℝ) * ((k - 1 : ℕ) : ℝ))
        _ = X ^ ((1 : ℝ) - (1 : ℝ) / (k : ℝ) * ((k - 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_sub (by linarith), Real.rpow_one]
        _ = X ^ ((1 : ℝ) / (k : ℝ)) := by rw [hexp]
    calc X * (2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1))
      _ = 2 * (X / ((D + 1 : ℕ) : ℝ) ^ (k - 1)) := by ring
      _ ≤ 2 * (X / (X ^ ((1 : ℝ) / (k : ℝ))) ^ (k - 1)) := by gcongr
      _ = 2 * X ^ ((1 : ℝ) / (k : ℝ)) := by rw [hX_pow_rel]
  have h1_le_X1k : (1 : ℝ) ≤ X ^ ((1 : ℝ) / (k : ℝ)) := Real.one_le_rpow hX (by positivity)
  calc X * |∑' d : ℕ, tailTerm d|
    _ ≤ X * (1 / ((D + 1 : ℕ) : ℝ) ^ k + 2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1)) := by gcongr
    _ = X * (1 / ((D + 1 : ℕ) : ℝ) ^ k) + X * (2 / ((D + 1 : ℕ) : ℝ) ^ (k - 1)) := by ring
    _ ≤ 1 + 2 * X ^ ((1 : ℝ) / (k : ℝ)) := by linarith
    _ ≤ 3 * X ^ ((1 : ℝ) / (k : ℝ)) := by linarith

/-- Asymptotic count of $k$th-power-free positive integers in $a \pmod{q}$ up to $X$. -/
theorem isBigO_card_powerfree_mod {k : ℕ} (hk : 2 ≤ k) (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (fun X : ℝ ↦
      (((Icc 1 ⌊X⌋₊).filter fun n ↦ IsPowerFree k n ∧ n ≡ a [MOD q]).card : ℝ) -
        powerfreeCongruenceDensity k a q * X) =O[atTop]
      fun X : ℝ ↦ X ^ ((1 : ℝ) / (k : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨1, fun X hX ↦ ?_⟩⟩
  set D := ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊
  have hD_pos : 1 ≤ D := Nat.le_floor (by exact_mod_cast Real.one_le_rpow hX (by positivity))
  have hD_le_X1k : (D : ℝ) ≤ X ^ ((1 : ℝ) / (k : ℝ)) := Nat.floor_le (by positivity)
  have hX1k_pos : 0 < X ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hD_pow_le_N : ∀ d : ℕ, 1 ≤ d → d ≤ D → d ^ k ≤ ⌊X⌋₊ := by
    intro d _ hd
    rw [Nat.le_floor_iff (by linarith)]
    calc ((d ^ k : ℕ) : ℝ) = (d : ℝ) ^ k := by push_cast; rfl
      _ ≤ (D : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hd) k
      _ ≤ (X ^ ((1 : ℝ) / (k : ℝ))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_X1k k
      _ = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        simp [show (k : ℝ) ≠ 0 by positivity]
  have hN_lt_D1_pow : ∀ d : ℕ, D < d → ⌊X⌋₊ < d ^ k := by
    intro d hd; by_contra hle; push Not at hle
    have h1 : ((d : ℝ) ^ k) ≤ X := by simpa using (Nat.le_floor_iff (by linarith)).mp hle
    have h2 : (d : ℝ) ≤ X ^ ((1 : ℝ) / (k : ℝ)) := by
      calc (d : ℝ) = ((d : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            simp [show (k : ℝ) ≠ 0 by positivity]
        _ ≤ X ^ ((1 : ℝ) / (k : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : d ≤ D := (Nat.le_floor_iff (by positivity)).mpr h2
    omega
  rw [card_powerfree_Icc_eq_sum_moebius k a q ⌊X⌋₊ D hk hD_pos hD_pow_le_N hN_lt_D1_pow,
    Real.norm_eq_abs, Real.norm_of_nonneg hX1k_pos.le]
  have hfin := abs_fin_sum_densityTerm_sub_le k a q D hq X hX
  rw [Finset.sum_sub_distrib] at hfin
  have htail := abs_tail_sum_densityTerm_le hk a hq X hX
  have hrew :
      (∑ d ∈ Icc 1 D, (moebius d : ℝ) *
        (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ)) -
        powerfreeCongruenceDensity k a q * X =
      ((∑ d ∈ Icc 1 D, (moebius d : ℝ) *
        (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ)) -
        ∑ d ∈ Icc 1 D, densityTerm k a q d * X) +
      ((∑ d ∈ Icc 1 D, densityTerm k a q d * X) - powerfreeCongruenceDensity k a q * X) := by ring
  rw [hrew]
  calc |((∑ d ∈ Icc 1 D, (moebius d : ℝ) *
        (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ)) -
        ∑ d ∈ Icc 1 D, densityTerm k a q d * X) +
      ((∑ d ∈ Icc 1 D, densityTerm k a q d * X) - powerfreeCongruenceDensity k a q * X)|
    _ ≤ |∑ d ∈ Icc 1 D, (moebius d : ℝ) *
          (((Icc 1 (⌊X⌋₊ / d ^ k)).filter fun m ↦ d ^ k * m ≡ a [MOD q]).card : ℝ) -
          ∑ d ∈ Icc 1 D, densityTerm k a q d * X| +
        |∑ d ∈ Icc 1 D, densityTerm k a q d * X - powerfreeCongruenceDensity k a q * X| :=
      abs_add_le _ _
    _ ≤ 2 * (D : ℝ) + 3 * X ^ ((1 : ℝ) / (k : ℝ)) := by linarith [hfin, htail]
    _ ≤ 5 * X ^ ((1 : ℝ) / (k : ℝ)) := by linarith [hD_le_X1k]

/-- For $q = 1$, the congruence density $\delta_k(a, 1)$ equals $1 / \zeta(k)$. -/
theorem powerfreeCongruenceDensity_mod_one {k : ℕ} (hk : 2 ≤ k) (a : ℕ) :
    powerfreeCongruenceDensity k a 1 = 1 / (riemannZeta (k : ℂ)).re := by
  have hk_re : (1 : ℝ) < ((k : ℂ)).re := by
    simpa using (show (1 : ℝ) < (k : ℝ) by exact_mod_cast (by omega : 1 < k))
  have hL := LSeries_one_mul_Lseries_moebius hk_re
  rw [LSeries_one_eq_riemannZeta hk_re] at hL
  have hzeta_im : (riemannZeta (k : ℂ)).im = 0 := by
    rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < k)]
    have hreal :
        (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ k) = (((∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; congr 1 with n; push_cast; rfl
    rw [hreal, Complex.ofReal_im]
  have hmoebius_re :
      (LSeries (fun n ↦ (moebius n : ℂ)) (k : ℂ)).re = powerfreeCongruenceDensity k a 1 := by
    rw [LSeries, powerfreeCongruenceDensity]
    have hs : Summable fun d : ℕ ↦ LSeries.term (fun n ↦ (moebius n : ℂ)) (k : ℂ) d :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hk_re
    rw [Complex.re_tsum hs]
    congr 1 with d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [LSeries.term]
    · simp only [LSeries.term, hd0, ↓reduceIte, Nat.gcd_one_right, isUnit_one, IsUnit.dvd,
        Nat.cast_one, mul_one, one_mul]
      rw [Complex.cpow_natCast]; norm_cast
  have hre := congr_arg Complex.re hL
  rw [Complex.mul_re, hzeta_im, zero_mul, sub_zero, Complex.one_re, hmoebius_re] at hre
  exact eq_one_div_of_mul_eq_one_right hre

private noncomputable def coprimeMoebiusSum (k M : ℕ) : ℝ :=
  ∑' d : ℕ, if d = 0 then 0 else if Nat.Coprime d M then (moebius d : ℝ) / (d : ℝ) ^ k else 0

private lemma summable_coprimeMoebius {k : ℕ} (hk : 2 ≤ k) (M : ℕ) :
    Summable fun d : ℕ ↦
      if d = 0 then 0 else if Nat.Coprime d M then (moebius d : ℝ) / (d : ℝ) ^ k else 0 := by
  have hs : Summable fun d : ℕ ↦ 1 / (d : ℝ) ^ k :=
    (Real.summable_one_div_nat_pow (p := k)).mpr (by omega)
  refine hs.of_norm_bounded fun d ↦ ?_
  rw [Real.norm_eq_abs]
  split_ifs with hd0 hcop
  · simp
  · have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    have hdk_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg d) k
    rw [abs_div, abs_of_nonneg hdk_nonneg]
    exact div_le_div_of_nonneg_right hmu hdk_nonneg
  · simp

private lemma coprimeMoebiusSum_one {k : ℕ} (hk : 2 ≤ k) :
    coprimeMoebiusSum k 1 = 1 / (riemannZeta (k : ℂ)).re := by
  rw [← powerfreeCongruenceDensity_mod_one hk 0, coprimeMoebiusSum, powerfreeCongruenceDensity]
  congr 1 with d
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp [hd0]

private lemma coprimeMoebiusSum_step {k p M : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hnot : ¬p ∣ M) :
    coprimeMoebiusSum k M = (1 - 1 / (p : ℝ) ^ k) * coprimeMoebiusSum k (p * M) := by
  have hspM := summable_coprimeMoebius hk (p * M)
  have hsplit :
      coprimeMoebiusSum k M =
        coprimeMoebiusSum k (p * M) +
          ∑' d : ℕ, if d = 0 then 0 else
            if Nat.Coprime d M ∧ p ∣ d then (moebius d : ℝ) / (d : ℝ) ^ k else 0 := by
    have hs2 :
        Summable fun d : ℕ ↦ if d = 0 then 0 else
          if Nat.Coprime d M ∧ p ∣ d then (moebius d : ℝ) / (d : ℝ) ^ k else 0 := by
      refine ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded fun d ↦ ?_
      rw [Real.norm_eq_abs]
      split_ifs with hd0 hcond
      · simp
      · have hmu : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
        have hdk_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ k := pow_nonneg (Nat.cast_nonneg d) k
        rw [abs_div, abs_of_nonneg hdk_nonneg]
        exact div_le_div_of_nonneg_right hmu hdk_nonneg
      · simp
    rw [coprimeMoebiusSum, coprimeMoebiusSum, ← hspM.tsum_add hs2]
    congr 1 with d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · simp only [hd0, ↓reduceIte]
      by_cases hcopM : Nat.Coprime d M
      · by_cases hpd : p ∣ d
        · have hnot_pM : ¬Nat.Coprime d (p * M) := fun h ↦
            hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpd (dvd_mul_of_dvd_left dvd_rfl M))
          rw [ite_eq_left hcopM, ite_eq_right hnot_pM, ite_eq_left ⟨hcopM, hpd⟩]; ring
        · have hcop_pM : Nat.Coprime d (p * M) :=
            (hp.coprime_iff_not_dvd.mpr hpd).symm.mul_right hcopM
          rw [ite_eq_left hcopM, ite_eq_left hcop_pM,
            ite_eq_right fun h : d.Coprime M ∧ p ∣ d ↦ hpd h.2]
          ring
      · have hnot_pM : ¬Nat.Coprime d (p * M) :=
          fun h ↦ hcopM (h.coprime_dvd_right (dvd_mul_left M p))
        rw [ite_eq_right hcopM, ite_eq_right hnot_pM,
          ite_eq_right fun h : d.Coprime M ∧ p ∣ d ↦ hcopM h.1, add_zero]
  have hshift_p :
      (∑' d : ℕ, if d = 0 then 0 else
        if Nat.Coprime d M ∧ p ∣ d then (moebius d : ℝ) / (d : ℝ) ^ k else 0) =
      -(1 / (p : ℝ) ^ k) * coprimeMoebiusSum k (p * M) := by
    have hmul_p :
        (∑' d : ℕ, if d = 0 then 0 else
          if Nat.Coprime d M ∧ p ∣ d then (moebius d : ℝ) / (d : ℝ) ^ k else 0) =
        ∑' m : ℕ, if p * m = 0 then 0 else
          if Nat.Coprime (p * m) M ∧ p ∣ p * m then
            (moebius (p * m) : ℝ) / ((p * m : ℕ) : ℝ) ^ k else 0 := by
      refine ((mul_right_injective₀ hp.ne_zero).tsum_eq fun d hd_mem ↦ ?_).symm
      have hdvd : p ∣ d := by
        by_contra hnot_dvd
        by_cases hd0 : d = 0
        · simp [hd0] at hd_mem
        · simp [hd0, hnot_dvd] at hd_mem
      obtain ⟨m, hm⟩ := hdvd
      exact ⟨m, hm.symm⟩
    rw [hmul_p, coprimeMoebiusSum, ← tsum_mul_left]
    congr 1 with m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm0
      simp only [hpm0, hm0, ↓reduceIte, dvd_mul_right, and_true]
      by_cases hcop_pM : Nat.Coprime m (p * M)
      · have hnot_pm : ¬p ∣ m := fun h ↦
          hp.not_dvd_one (hcop_pM.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_mul_of_dvd_left dvd_rfl M))
        have hcop_p_m : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
        have hcop_pm_M : Nat.Coprime (p * m) M :=
          (hp.coprime_iff_not_dvd.mpr hnot).mul_left (hcop_pM.coprime_dvd_right (dvd_mul_left M p))
        rw [ite_eq_left hcop_pm_M, ite_eq_left hcop_pM,
          isMultiplicative_moebius.map_mul_of_coprime hcop_p_m, moebius_apply_prime hp]
        push_cast; ring
      · by_cases hpm : p ∣ m
        · obtain ⟨r, rfl⟩ := hpm
          have hnsq : ¬Squarefree (p * (p * r)) := fun hsq ↦
            hp.not_isUnit (hsq p ⟨r, by ring⟩)
          simp [moebius_eq_zero_of_not_squarefree hnsq, hcop_pM]
        · have hnot_pm_M' : ¬Nat.Coprime (p * m) M := fun h ↦
            hcop_pM ((hp.coprime_iff_not_dvd.mpr hpm).symm.mul_right
              (h.coprime_dvd_left (dvd_mul_left m p)))
          simp [hnot_pm_M', hcop_pM]
  rw [hsplit, hshift_p]; ring

private lemma prod_one_sub_mul_coprimeMoebiusSum {k : ℕ} (hk : 2 ≤ k) {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ k)) * coprimeMoebiusSum k q =
      1 / (riemannZeta (k : ℂ)).re := by
  suffices h : ∀ (S : Finset ℕ) (M : ℕ), (∀ p ∈ S, p.Prime) → (∀ p ∈ S, ¬p ∣ M) →
      (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ k)) * coprimeMoebiusSum k (M * ∏ p ∈ S, p) =
        coprimeMoebiusSum k M by
    have hspec := h q.primeFactors 1 (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
      (fun p hp h1 ↦ (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1)
    rw [one_mul] at hspec
    have hrad : coprimeMoebiusSum k (∏ p ∈ q.primeFactors, p) = coprimeMoebiusSum k q := by
      rw [coprimeMoebiusSum, coprimeMoebiusSum]
      congr 1 with d
      rcases eq_or_ne d 0 with rfl | hd0
      · simp
      · simp only [hd0, ↓reduceIte]
        have hcop_iff : Nat.Coprime d (∏ p ∈ q.primeFactors, p) ↔ Nat.Coprime d q := by
          rw [Nat.coprime_prod_right_iff]
          refine ⟨fun hall ↦ ?_, fun hq' p hp ↦
            hq'.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)⟩
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          have hp_min : (Nat.gcd d q).minFac.Prime := Nat.minFac_prime hne
          have hp_dvd : (Nat.gcd d q).minFac ∣ Nat.gcd d q := Nat.minFac_dvd _
          have hp_q : (Nat.gcd d q).minFac ∈ q.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hp_min, dvd_trans hp_dvd (Nat.gcd_dvd_right d q), by omega⟩
          exact hp_min.not_dvd_one ((hall _ hp_q).gcd_eq_one ▸
            Nat.dvd_gcd (dvd_trans hp_dvd (Nat.gcd_dvd_left d q)) dvd_rfl)
        simp [hcop_iff]
    rw [hrad, coprimeMoebiusSum_one hk] at hspec
    exact hspec
  intro S
  induction S using Finset.induction_on with
  | empty => intro M _ _; simp
  | @insert p S hpS ih =>
    intro M hprime hnotM
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    have hp : p.Prime := hprime p (mem_insert_self p S)
    have hnot_prod : ¬p ∣ M * ∏ r ∈ S, r := by
      rw [hp.dvd_mul]
      rintro (hM | hS)
      · exact hnotM p (mem_insert_self p S) hM
      · obtain ⟨r, hrS, hpr⟩ := Prime.exists_mem_finset_dvd hp.prime hS
        have hr : r.Prime := hprime r (mem_insert_of_mem hrS)
        rcases (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr with rfl
        exact hpS hrS
    have hstep := coprimeMoebiusSum_step hk hp hnot_prod
    have hih := ih M (fun r hr ↦ hprime r (mem_insert_of_mem hr))
      (fun r hr ↦ hnotM r (mem_insert_of_mem hr))
    calc (1 - 1 / (p : ℝ) ^ k) * (∏ r ∈ S, (1 - 1 / (r : ℝ) ^ k)) *
          coprimeMoebiusSum k (M * (p * ∏ r ∈ S, r))
      _ = (∏ r ∈ S, (1 - 1 / (r : ℝ) ^ k)) *
            ((1 - 1 / (p : ℝ) ^ k) * coprimeMoebiusSum k (p * (M * ∏ r ∈ S, r))) := by ring_nf
      _ = (∏ r ∈ S, (1 - 1 / (r : ℝ) ^ k)) * coprimeMoebiusSum k (M * ∏ r ∈ S, r) := by
        rw [← hstep]
      _ = coprimeMoebiusSum k M := hih

private lemma gcd_mul_right_cancel_coprime {a b c : ℕ} (hc : Nat.Coprime a c) :
    Nat.gcd a (b * c) = Nat.gcd a b := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left a b)
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) c))
  refine Nat.dvd_gcd (Nat.gcd_dvd_left a (b * c)) ?_
  have hcop' : Nat.Coprime (Nat.gcd a (b * c)) c := hc.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  exact hcop'.dvd_of_dvd_mul_right (Nat.gcd_dvd_right a (b * c))

private lemma prod_dvd_of_nat_coprime {S : Finset ℕ} {f : ℕ → ℕ} {a : ℕ}
    (hpair : Set.Pairwise (S : Set ℕ) fun p r ↦ Nat.Coprime (f p) (f r))
    (hdvd : ∀ p ∈ S, f p ∣ a) :
    (∏ p ∈ S, f p) ∣ a := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hcop : Nat.Coprime (f p) (∏ r ∈ S, f r) :=
      Nat.coprime_prod_right_iff.mpr fun r hr ↦
        hpair (mem_insert_self p S) (mem_insert_of_mem hr) (fun h ↦ hpS (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p S))
      (ih (hpair.mono (Finset.subset_insert p S)) fun r hr ↦ hdvd r (mem_insert_of_mem hr))

private lemma finset_prod_neg_eq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∏ x ∈ S, -f x) = (-1 : ℝ) ^ S.card * ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx, ih,
      pow_succ]
    ring

/-- Product evaluation of `Nat.powerfreeCongruenceDensity k a q` in terms of $1 / (q\,\zeta(k))$
and the local Euler ratios at the prime divisors of $q$. -/
theorem powerfreeCongruenceDensity_eq_prod_localFactor {k : ℕ} (hk : 2 ≤ k) (a : ℕ)
    {q : ℕ} (hq : 1 ≤ q) :
    powerfreeCongruenceDensity k a q =
      (∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) /
        ((q : ℝ) * (riemannZeta (k : ℂ)).re) := by
  let fLocal : ℕ → ℝ := fun p ↦
    if Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
      -((Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k)
    else 0
  have hq_factor : ∏ p ∈ q.primeFactors, p ^ padicValNat p q = q := by
    have hprod_ne : (∏ p ∈ q.primeFactors, p ^ padicValNat p q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    refine Nat.eq_of_factorization_eq hprod_ne (by omega) fun p ↦ ?_
    have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ),
        (∑ r ∈ s, f r) x = ∑ r ∈ s, f r x := by
      intro s f x
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    rw [Nat.factorization_prod fun r hr ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero,
      hsum_apply]
    by_cases hpq : p ∈ q.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
      have : Fact p.Prime := ⟨hp⟩
      rw [Finset.sum_eq_single p]
      · simp [Nat.factorization_pow, hp.factorization_self, Nat.factorization_def _ hp,
          Nat.padicValNat_def]
      · intro r hr hrp
        have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr
        simp [Nat.factorization_pow, hrp'.factorization, hrp]
      · intro hnot; exact absurd hpq hnot
    · have hp_zero : ∀ r ∈ q.primeFactors, (r ^ padicValNat r q).factorization p = 0 := by
        intro r hr
        have hrp' : r.Prime := Nat.prime_of_mem_primeFactors hr
        simp [Nat.factorization_pow, hrp'.factorization, (show r ≠ p from fun h ↦ hpq (h ▸ hr))]
      rw [Finset.sum_eq_zero hp_zero]
      exact (Finsupp.notMem_support_iff.mp fun h ↦ hpq (Nat.support_factorization q ▸ h)).symm
  have hgcd_split :
      ∀ S : Finset ℕ, S ⊆ q.primeFactors →
        Nat.gcd ((∏ p ∈ S, p) ^ k) q = ∏ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) := by
    intro S hSq
    have hq_split :
        q = (∏ p ∈ S, p ^ padicValNat p q) * ∏ p ∈ q.primeFactors \ S, p ^ padicValNat p q := by
      conv_lhs => rw [← hq_factor]
      rw [← Finset.prod_sdiff hSq, mul_comm]
    have hcop_rest :
        Nat.Coprime ((∏ p ∈ S, p) ^ k) (∏ p ∈ q.primeFactors \ S, p ^ padicValNat p q) := by
      apply Nat.Coprime.pow_left
      refine Nat.coprime_prod_left_iff.mpr fun p hpS ↦ ?_
      refine Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
      apply Nat.Coprime.pow_right
      have hp := Nat.prime_of_mem_primeFactors (hSq hpS)
      have hr' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      exact (Nat.coprime_primes hp hr').mpr fun hpr ↦ (Finset.mem_sdiff.mp hr).2 (hpr ▸ hpS)
    conv_lhs => rw [hq_split]
    rw [gcd_mul_right_cancel_coprime hcop_rest, ← Finset.prod_pow]
    clear hq_split hcop_rest
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Finset.prod_insert hpS]
      have hSq' : S ⊆ q.primeFactors := Finset.Subset.trans (Finset.subset_insert p S) hSq
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (hSq (mem_insert_self p S))
      have hcop1 : Nat.Coprime (p ^ k) (∏ r ∈ S, r ^ padicValNat r q) := by
        apply Nat.Coprime.pow_left
        refine Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
        apply Nat.Coprime.pow_right
        have hr' := Nat.prime_of_mem_primeFactors (hSq' hr)
        exact (Nat.coprime_primes hp hr').mpr fun hpr ↦ hpS (hpr ▸ hr)
      have hcop2 : Nat.Coprime (∏ r ∈ S, r ^ k) (p ^ padicValNat p q) := by
        apply Nat.Coprime.pow_right
        refine Nat.coprime_prod_left_iff.mpr fun r hr ↦ ?_
        apply Nat.Coprime.pow_left
        have hr' := Nat.prime_of_mem_primeFactors (hSq' hr)
        exact (Nat.coprime_primes hr' hp).mpr fun hpr ↦ hpS (hpr ▸ hr)
      have hcop_b : Nat.Coprime (p ^ padicValNat p q) (∏ r ∈ S, r ^ padicValNat r q) := by
        apply Nat.Coprime.pow_left
        refine Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
        apply Nat.Coprime.pow_right
        have hr' := Nat.prime_of_mem_primeFactors (hSq' hr)
        exact (Nat.coprime_primes hp hr').mpr fun hpr ↦ hpS (hpr ▸ hr)
      have hleft :
          Nat.gcd (p ^ k * ∏ r ∈ S, r ^ k) (p ^ padicValNat p q) =
            Nat.gcd (p ^ k) (p ^ padicValNat p q) := by
        rw [Nat.gcd_comm, gcd_mul_right_cancel_coprime hcop2.symm, Nat.gcd_comm]
      have hright :
          Nat.gcd (p ^ k * ∏ r ∈ S, r ^ k) (∏ r ∈ S, r ^ padicValNat r q) =
            Nat.gcd (∏ r ∈ S, r ^ k) (∏ r ∈ S, r ^ padicValNat r q) := by
        rw [mul_comm (p ^ k), Nat.gcd_comm, gcd_mul_right_cancel_coprime hcop1.symm, Nat.gcd_comm]
      rw [hcop_b.gcd_mul, hleft, hright, ih hSq']
  have hdvd_split :
      ∀ S : Finset ℕ, S ⊆ q.primeFactors →
        (Nat.gcd ((∏ p ∈ S, p) ^ k) q ∣ a ↔
          ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a) := by
    intro S hSq
    rw [hgcd_split S hSq]
    refine ⟨fun hall p hp ↦ dvd_trans
      (Finset.dvd_prod_of_mem (fun r ↦ Nat.gcd (r ^ k) (r ^ padicValNat r q)) hp) hall,
      fun hall ↦ prod_dvd_of_nat_coprime (fun p hp r hr hpr ↦ ?_) hall⟩
    have hp' := Nat.prime_of_mem_primeFactors (hSq hp)
    have hr' := Nat.prime_of_mem_primeFactors (hSq hr)
    exact ((Nat.coprime_primes hp' hr').mpr hpr).pow k k
      |>.coprime_dvd_left (Nat.gcd_dvd_left _ _)
      |>.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  have hsubset_prod :
      (∑ S ∈ q.primeFactors.powerset,
        if ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
          ((-1 : ℝ) ^ S.card *
            ∏ p ∈ S, (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k)
        else 0) =
      ∏ p ∈ q.primeFactors,
        (1 - if Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
          (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k else 0) := by
    have hprod_eq :
        ∏ p ∈ q.primeFactors, (1 + fLocal p) =
          ∏ p ∈ q.primeFactors,
            (1 - if Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
              (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k else 0) := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp [fLocal]; split_ifs <;> ring
    rw [← hprod_eq, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hall : ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a
    · rw [ite_eq_left hall]
      have hprod_f :
          ∏ p ∈ S, fLocal p =
            ∏ p ∈ S, -((Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k) :=
        Finset.prod_congr rfl fun p hp ↦ ite_eq_left (hall p hp)
      rw [hprod_f, finset_prod_neg_eq]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨p0, hp0S, hnot0⟩ := hall
      exact (Finset.prod_eq_zero hp0S (ite_eq_right hnot0)).symm
  have hsum_subsets :
      powerfreeCongruenceDensity k a q =
        (1 / (q : ℝ)) *
          ((∑ S ∈ q.primeFactors.powerset,
            if ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
              ((-1 : ℝ) ^ S.card *
                ∏ p ∈ S, (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k)
            else 0) * coprimeMoebiusSum k q) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    have hcard_prod : ∀ S : Finset ℕ, S ⊆ q.primeFactors → cardFactors (∏ p ∈ S, p) = S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S hpS ih =>
        intro hSq
        have hp := Nat.prime_of_mem_primeFactors (hSq (mem_insert_self p S))
        have hSq' : S ⊆ q.primeFactors := Finset.Subset.trans (Finset.subset_insert p S) hSq
        rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS,
          ArithmeticFunction.cardFactors_mul hp.ne_zero
            (Finset.prod_ne_zero_iff.mpr fun r hr ↦
              (Nat.prime_of_mem_primeFactors (hSq' hr)).ne_zero),
          ArithmeticFunction.cardFactors_apply_prime hp, ih hSq']
        ring
    have hinner_eq :
        ∀ S ∈ q.primeFactors.powerset,
          (1 / (q : ℝ)) *
            ((if ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
              ((-1 : ℝ) ^ S.card *
                ∏ p ∈ S, (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k)
            else 0) * coprimeMoebiusSum k q) =
          ∑' d : ℕ, if q.primeFactors.filter (fun p ↦ p ∣ d) = S then
            densityTerm k a q d else 0 := by
      intro S hSpow
      have hSq : S ⊆ q.primeFactors := Finset.mem_powerset.mp hSpow
      set gS := ∏ p ∈ S, p
      have hgS_pos : 0 < gS :=
        Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (hSq hp)).pos
      have hgS_sqf : Squarefree gS :=
        q.squarefree_prod_primeFactors.squarefree_of_dvd
          (Finset.prod_dvd_prod_of_subset _ _ _ hSq)
      have hmu_gS : (moebius gS : ℝ) = (-1 : ℝ) ^ S.card := by
        rw [moebius_apply_of_squarefree hgS_sqf, hcard_prod S hSq]; push_cast; rfl
      have hbij :
          (∑' d : ℕ, if q.primeFactors.filter (fun p ↦ p ∣ d) = S then
            densityTerm k a q d else 0) =
          ∑' d1 : ℕ, if q.primeFactors.filter (fun p ↦ p ∣ gS * d1) = S then
            densityTerm k a q (gS * d1) else 0 := by
        refine ((mul_right_injective₀ hgS_pos.ne').tsum_eq fun d hd_mem ↦ ?_).symm
        have hfilt : q.primeFactors.filter (fun p ↦ p ∣ d) = S := by
          by_contra hne
          simp [hne] at hd_mem
        have hgS_dvd : gS ∣ d := by
          refine prod_dvd_of_nat_coprime (fun p hp r hr hpr ↦ ?_) fun p hp ↦ ?_
          · exact (Nat.coprime_primes
              (Nat.prime_of_mem_primeFactors (hSq hp))
              (Nat.prime_of_mem_primeFactors (hSq hr))).mpr hpr
          · have : p ∈ q.primeFactors.filter (fun p ↦ p ∣ d) := hfilt.symm ▸ hp
            exact (Finset.mem_filter.mp this).2
        obtain ⟨d1, hd1⟩ := hgS_dvd
        exact ⟨d1, hd1.symm⟩
      rw [hbij, coprimeMoebiusSum, ← tsum_mul_left, ← tsum_mul_left]
      congr 1 with d1
      rcases eq_or_ne d1 0 with rfl | hd1_0
      · simp [densityTerm]
      · have hgd1_0 : gS * d1 ≠ 0 := mul_ne_zero hgS_pos.ne' hd1_0
        have hif_eq :
            (if q.primeFactors.filter (fun p ↦ p ∣ gS * d1) = S then
              densityTerm k a q (gS * d1) else 0) =
            (1 / (q : ℝ)) *
              ((if ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
                (-1 : ℝ) ^ S.card *
                  ∏ p ∈ S, (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k
              else 0) *
                (if d1 = 0 then 0 else if Nat.Coprime d1 q then
                  (moebius d1 : ℝ) / (d1 : ℝ) ^ k else 0)) := by
          rw [ite_eq_right hd1_0]
          by_cases hcop : Nat.Coprime d1 q
          · have hfilt_true : q.primeFactors.filter (fun p ↦ p ∣ gS * d1) = S := by
              ext p
              simp only [Finset.mem_filter]
              refine ⟨fun ⟨hpq, hpd⟩ ↦ ?_, fun hpS ↦ ⟨hSq hpS, dvd_mul_of_dvd_left
                (Finset.dvd_prod_of_mem _ hpS) d1⟩⟩
              have hp := Nat.prime_of_mem_primeFactors hpq
              rcases hp.dvd_mul.mp hpd with hpgS | hpd1
              · obtain ⟨r, hrS, hpr⟩ := Prime.exists_mem_finset_dvd hp.prime hpgS
                rcases (Nat.prime_dvd_prime_iff_eq hp
                  (Nat.prime_of_mem_primeFactors (hSq hrS))).mp hpr with rfl
                exact hrS
              · exfalso
                exact hp.not_dvd_one
                  (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd1 (Nat.dvd_of_mem_primeFactors hpq))
            have hcop_gS_d1 : Nat.Coprime gS d1 :=
              Nat.coprime_prod_left_iff.mpr fun p hpS ↦
                hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (hSq hpS))
            have hgcd_eq : Nat.gcd ((gS * d1) ^ k) q = Nat.gcd (gS ^ k) q := by
              rw [mul_pow]
              refine Nat.dvd_antisymm ?_
                (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
                  (Nat.gcd_dvd_right _ _))
              have hcop_dk_g : Nat.Coprime (d1 ^ k) (Nat.gcd (gS ^ k * d1 ^ k) q) :=
                (hcop.pow_left k).coprime_dvd_right (Nat.gcd_dvd_right _ _)
              exact Nat.dvd_gcd (hcop_dk_g.symm.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _))
                (Nat.gcd_dvd_right _ _)
            rw [ite_eq_left hfilt_true, ite_eq_left hcop, densityTerm, ite_eq_right hgd1_0, hgcd_eq]
            by_cases hall : ∀ p ∈ S, Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a
            · have hall' : Nat.gcd (gS ^ k) q ∣ a := (hdvd_split S hSq).mpr hall
              rw [ite_eq_left hall', ite_eq_left hall, hgcd_split S hSq,
                isMultiplicative_moebius.map_mul_of_coprime hcop_gS_d1]
              push_cast
              rw [hmu_gS]
              have hgS_pow : (gS : ℝ) ^ k = ∏ p ∈ S, (p : ℝ) ^ k := by
                dsimp [gS]; push_cast; exact (Finset.prod_pow S k (fun p ↦ (p : ℝ))).symm
              rw [mul_pow, hgS_pow]
              have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
              have hd1_pos : (0 : ℝ) < (d1 : ℝ) ^ k :=
                pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd1_0)) k
              have hgS_pow_pos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ k :=
                Finset.prod_pos fun p hp ↦
                  pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (hSq hp)).pos) k
              have hprod_div :
                  (∏ p ∈ S, ((Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k)) =
                  (∏ p ∈ S, (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ)) /
                    ∏ p ∈ S, (p : ℝ) ^ k :=
                Finset.prod_div_distrib (s := S)
                  (f := fun p ↦ (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ))
                  (g := fun p ↦ (p : ℝ) ^ k)
              rw [hprod_div]
              field_simp [hq_pos.ne', hd1_pos.ne', hgS_pow_pos.ne']
            · have nhall' : ¬Nat.gcd (gS ^ k) q ∣ a := fun h ↦ hall ((hdvd_split S hSq).mp h)
              rw [ite_eq_right nhall', ite_eq_right hall, zero_mul, mul_zero]
          · rw [ite_eq_right hcop, mul_zero, mul_zero]
            split_ifs with hfilt
            · rw [densityTerm, ite_eq_right hgd1_0]
              split_ifs with hdvd
              · have hp_min : (Nat.gcd d1 q).minFac.Prime :=
                  Nat.minFac_prime (Nat.coprime_iff_gcd_eq_one.not.mp hcop)
                have hp_dvd : (Nat.gcd d1 q).minFac ∣ Nat.gcd d1 q := Nat.minFac_dvd _
                have hp_q : (Nat.gcd d1 q).minFac ∈ q.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hp_min, dvd_trans hp_dvd (Nat.gcd_dvd_right d1 q),
                    by omega⟩
                have hp_d1 : (Nat.gcd d1 q).minFac ∣ d1 :=
                  dvd_trans hp_dvd (Nat.gcd_dvd_left d1 q)
                have hp_S : (Nat.gcd d1 q).minFac ∈ S := by
                  rw [← hfilt]
                  exact Finset.mem_filter.mpr ⟨hp_q, dvd_mul_of_dvd_right hp_d1 gS⟩
                have hp_gS : (Nat.gcd d1 q).minFac ∣ gS := Finset.dvd_prod_of_mem _ hp_S
                have hnsq : ¬Squarefree (gS * d1) := fun hsq ↦
                  hp_min.not_isUnit (hsq _ (mul_dvd_mul hp_gS hp_d1))
                simp [moebius_eq_zero_of_not_squarefree hnsq]
              · rfl
            · rfl
        exact hif_eq.symm
    rw [Finset.sum_congr rfl hinner_eq, powerfreeCongruenceDensity]
    have htsum_fin :
        (∑ S ∈ q.primeFactors.powerset, ∑' d : ℕ,
          if q.primeFactors.filter (fun p ↦ p ∣ d) = S then densityTerm k a q d else 0) =
        ∑' d : ℕ, ∑ S ∈ q.primeFactors.powerset,
          if q.primeFactors.filter (fun p ↦ p ∣ d) = S then densityTerm k a q d else 0 := by
      refine (Summable.tsum_finsetSum fun S _ ↦ ?_).symm
      refine ((Real.summable_one_div_nat_pow (p := k)).mpr (by omega)).of_norm_bounded fun d ↦ ?_
      rw [Real.norm_eq_abs]; split_ifs
      · exact norm_densityTerm_le a hq d
      · simp
    rw [htsum_fin]
    congr 1 with d
    have hmem : q.primeFactors.filter (fun p ↦ p ∣ d) ∈ q.primeFactors.powerset :=
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    rw [Finset.sum_eq_single (q.primeFactors.filter fun p ↦ p ∣ d)]
    · simp [densityTerm]
    · intro S _ hSne; exact ite_eq_right hSne.symm
    · intro hnot; exact absurd hmem hnot
  rw [hsum_subsets, hsubset_prod]
  have hprod_loc :
      (∏ p ∈ q.primeFactors,
        (1 - if Nat.gcd (p ^ k) (p ^ padicValNat p q) ∣ a then
          (Nat.gcd (p ^ k) (p ^ padicValNat p q) : ℝ) / (p : ℝ) ^ k else 0)) =
      (∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) *
        (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ k)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hne : 1 - 1 / (p : ℝ) ^ k ≠ 0 := by
      have hp1 : (1 : ℝ) < (p : ℝ) ^ k :=
        one_lt_pow₀ (by exact_mod_cast hp_prime.one_lt) (by omega)
      have : 1 / (p : ℝ) ^ k < 1 := (div_lt_one (by positivity)).mpr hp1
      linarith
    rw [localPowerfreeFactor, div_mul_cancel₀ _ hne]
  rw [hprod_loc]
  calc (1 / (q : ℝ)) *
        (((∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) *
            ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ k)) * coprimeMoebiusSum k q)
    _ = (1 / (q : ℝ)) *
          ((∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) *
            ((∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ k)) * coprimeMoebiusSum k q)) := by ring
    _ = (1 / (q : ℝ)) *
          ((∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) *
            (1 / (riemannZeta (k : ℂ)).re)) := by
        rw [prod_one_sub_mul_coprimeMoebiusSum hk hq]
    _ = (∏ p ∈ q.primeFactors, localPowerfreeFactor k a p (padicValNat p q)) /
          ((q : ℝ) * (riemannZeta (k : ℂ)).re) := by ring

end DensityAndAsymptotics

end Nat

end PaperLib
