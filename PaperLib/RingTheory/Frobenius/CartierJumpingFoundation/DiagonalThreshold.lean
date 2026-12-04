module

public import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.SmoothOriginThreshold
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Lucas

/-!
# $F$-Pure Thresholds of Diagonal and Deformed Plane Hypersurfaces

This module develops explicit $F$-pure threshold computations for diagonal plane curves
$x^a + y^b$ and the deformed hypersurface $x^5 + x^3 y^2 + y^4$ over prime fields $\mathbb{F}_p$:

1. **Binomial-power bracket-power criterion**
   (`MvPolynomial.pow_add_notMem_originMaximalIdeal_bracketPow_iff`): characterizes
   `(X 0 ^ a + X 1 ^ b) ^ m ∉ originMaximalIdeal.bracketPow (p ^ e)` in terms of the existence of
   a binomial index `j ≤ m` with `¬ (p ∣ Nat.choose m j)`, `a * j < p ^ e`, and
   `b * (m - j) < p ^ e`.
2. **Unified diagonal hypersurface thresholds**
   (`MvPolynomial.fPureThreshold_diagonal_of_mod_eq_one`,
   `MvPolynomial.fPureThreshold_diagonal_of_mod_eq_pred`): for `2 ≤ a`, `2 ≤ b`, `a + b < a * b`,
   computes `(Ideal.span {X 0 ^ a + X 1 ^ b}).fPureThreshold p` when `p % (a * b) = 1` (giving
   `(a + b) / (a * b)`) and when `p % (a * b) = a * b - 1` (giving
   `((a + b) * p - (a * b - a - b)) / (a * b * p)`), via Lucas's theorem in base `p`.
3. **Exact hypersurface formulas and separation** (`MvPolynomial.fPureThreshold_cusp`,
   `MvPolynomial.fPureThreshold_five_four`, `MvPolynomial.fPureThreshold_deformed_four_five`,
   `MvPolynomial.fPureThreshold_five_four_lt_deformed`): derives the exact $F$-pure thresholds of
   the cusp `x^2 + y^3`, the diagonal curve `x^5 + y^4`, and the deformed curve
   `x^5 + x^3 y^2 + y^4`, together with the strict separation at `p % 20 = 19`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib

namespace MvPolynomial

open _root_.MvPolynomial

/-! ### Bivariate multi-index helpers and binomial-power bracket-power criterion -/

private noncomputable def pairIdx (u v : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 u + Finsupp.single 1 v

private lemma pairIdx_zero (u v : ℕ) : pairIdx u v 0 = u := by
  simp [pairIdx]

private lemma pairIdx_one (u v : ℕ) : pairIdx u v 1 = v := by
  simp [pairIdx]

private lemma X_pow_mul_X_pow_eq_monomial {k : Type*} [CommRing k] (u v : ℕ) :
    (X 0 : MvPolynomial (Fin 2) k) ^ u * (X 1 : MvPolynomial (Fin 2) k) ^ v =
      monomial (pairIdx u v) (1 : k) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one, pairIdx]

private lemma coeff_add_pow_X_pow {k : Type*} [CommRing k] (a b m : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) k) ^ m).coeff d =
      ∑ j ∈ Finset.range (m + 1),
        if pairIdx (a * j) (b * (m - j)) = d then ((Nat.choose m j : ℕ) : k) else 0 := by
  rw [add_pow, coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, ← pow_mul, X_pow_mul_X_pow_eq_monomial, ← map_natCast C, mul_comm,
    C_mul_monomial, mul_one, coeff_monomial]

private lemma coeff_add_pow_X_pow_pairIdx {k : Type*} [CommRing k] {a b m j : ℕ} (ha : 1 ≤ a)
    (hj : j ≤ m) :
    ((X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) k) ^ m).coeff (pairIdx (a * j) (b * (m - j))) =
      ((Nat.choose m j : ℕ) : k) := by
  rw [coeff_add_pow_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim <| hne ?_
    have h0 : a * j' = a * j := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      simpa [pairIdx_zero] using this
    exact Nat.eq_of_mul_eq_mul_left ha h0
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot

/-- **Binomial-power bracket-power criterion**: over a commutative ring `k` of prime characteristic
`p`, the `m`-th power of `X 0 ^ a + X 1 ^ b` lies outside `(originMaximalIdeal (Fin 2) k)^[p^e]` if
and only if there is an index `j ≤ m` such that `p ∤ Nat.choose m j`, `a * j < p ^ e`, and
`b * (m - j) < p ^ e`. -/
theorem pow_add_notMem_originMaximalIdeal_bracketPow_iff {k : Type*} [CommRing k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {a b : ℕ} (ha : 1 ≤ a) (e m : ℕ) :
    ((X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) k) ^ m) ∉
        (originMaximalIdeal (Fin 2) k).bracketPow (p ^ e) ↔
      ∃ j ≤ m, ¬ (p ∣ Nat.choose m j) ∧ a * j < p ^ e ∧ b * (m - j) < p ^ e := by
  rw [mem_originMaximalIdeal_bracketPow_prime_pow_iff p e]
  push Not
  constructor
  · rintro ⟨d, hd_lt, hd_ne⟩
    rw [coeff_add_pow_X_pow] at hd_ne
    obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_ne
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    by_cases hpair : pairIdx (a * j) (b * (m - j)) = d
    · refine ⟨j, hj_le, ?_, ?_, ?_⟩
      · simp only [hpair, ↓reduceIte] at hj_ne
        exact fun hdvd ↦ hj_ne ((CharP.cast_eq_zero_iff k p _).mpr hdvd)
      · have h0 : a * j = d 0 := by rw [← hpair, pairIdx_zero]
        rw [h0]
        exact hd_lt 0
      · have h1 : b * (m - j) = d 1 := by rw [← hpair, pairIdx_one]
        rw [h1]
        exact hd_lt 1
    · simp only [hpair, ↓reduceIte] at hj_ne
      exact absurd rfl hj_ne
  · rintro ⟨j, hj_le, hndvd, haj, hbmj⟩
    refine ⟨pairIdx (a * j) (b * (m - j)), ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [pairIdx_zero] using haj
      · simpa [pairIdx_one] using hbmj
    · rw [coeff_add_pow_X_pow_pairIdx ha hj_le]
      intro hzero
      exact hndvd ((CharP.cast_eq_zero_iff k p _).mp hzero)

/-! ### Lucas base-`p` non-divisibility and real limit helpers -/

private lemma le_of_prime_dvd_factorial {p : ℕ} (hp : p.Prime) :
    ∀ {n : ℕ}, p ∣ n.factorial → p ≤ n
  | 0, h => absurd h hp.not_dvd_one
  | n + 1, h => by
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos n) h1
    · exact le_trans (le_of_prime_dvd_factorial hp h2) (Nat.le_succ n)

private lemma not_dvd_choose_of_lt_prime {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hn : n < p) :
    ¬ (p ∣ Nat.choose n k) := by
  intro hdvd
  have hmul : Nat.choose n k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hkn
  have hdvd_fac : p ∣ n.factorial := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ n := le_of_prime_dvd_factorial hp hdvd_fac
  omega

private lemma exists_mem_dvd_of_prime_dvd_prod {ι : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset ι} {f : ι → ℕ} (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hidvd⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

private lemma not_dvd_choose_of_digits_le {p e m k : ℕ} [hp : Fact p.Prime] (hm : m < p ^ e)
    (hk : k < p ^ e) (hdig : ∀ i < e, k / p ^ i % p ≤ m / p ^ i % p) :
    ¬ (p ∣ Nat.choose m k) := by
  have hmod : Nat.choose m k ≡
      ∏ i ∈ Finset.range e, Nat.choose (m / p ^ i % p) (k / p ^ i % p) [MOD p] :=
    Choose.choose_modEq_prod_range_choose_nat hm hk
  intro hdvd
  have hdvd_prod : p ∣ ∏ i ∈ Finset.range e, Nat.choose (m / p ^ i % p) (k / p ^ i % p) :=
    (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hdvd
  obtain ⟨i, hi, hidvd⟩ := exists_mem_dvd_of_prime_dvd_prod hp.out hdvd_prod
  exact not_dvd_choose_of_lt_prime hp.out (hdig i (Finset.mem_range.mp hi))
    (Nat.mod_lt _ hp.out.pos) hidvd

private lemma not_dvd_choose_uniform_digits {p : ℕ} [hp : Fact p.Prime] {c₁ c₂ t : ℕ}
    (hc : c₂ ≤ c₁) (hct : c₁ * t < p) (e : ℕ) :
    ¬ (p ∣ Nat.choose (c₁ * (t * ∑ i ∈ Finset.range e, p ^ i))
      (c₂ * (t * ∑ i ∈ Finset.range e, p ^ i))) := by
  induction e with
  | zero =>
    simp [hp.out.not_dvd_one]
  | succ e ih =>
    set g := ∑ i ∈ Finset.range e, p ^ i
    have hsum : ∑ i ∈ Finset.range (e + 1), p ^ i = 1 + p * g := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    have h1 : c₁ * (t * (1 + p * g)) = c₁ * t + p * (c₁ * (t * g)) := by ring
    have h2 : c₂ * (t * (1 + p * g)) = c₂ * t + p * (c₂ * (t * g)) := by ring
    have hct₂ : c₂ * t < p := lt_of_le_of_lt (Nat.mul_le_mul_right t hc) hct
    rw [hsum, h1, h2]
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := c₁ * t + p * (c₁ * (t * g))) (k := c₂ * t + p * (c₂ * (t * g)))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hct,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hct₂,
      Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hct, zero_add,
      Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hct₂, zero_add] at hmod
    intro hdvd
    have hdvd_mul : p ∣ Nat.choose (c₁ * t) (c₂ * t) *
        Nat.choose (c₁ * (t * g)) (c₂ * (t * g)) :=
      (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hdvd
    rcases hp.out.dvd_mul.mp hdvd_mul with hleft | hright
    · exact not_dvd_choose_of_lt_prime hp.out (Nat.mul_le_mul_right t hc) hct hleft
    · exact ih hright

private lemma not_dvd_choose_all_pred_lower_digits {p : ℕ} [hp : Fact p.Prime] {u v : ℕ}
    (hvu : v ≤ u) (hu : u < p) :
    ∀ (d r : ℕ), r < p ^ d →
      ¬ (p ∣ Nat.choose (u * p ^ d + (p ^ d - 1)) (v * p ^ d + r)) := by
  intro d
  induction d with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.lt_one_iff.mp (by simpa using hr)
    subst hr0
    simpa using not_dvd_choose_of_lt_prime hp.out hvu hu
  | succ d ih =>
    intro r hr
    have hp_pos : 0 < p := hp.out.pos
    have hpd_pos : 1 ≤ p ^ d := Nat.one_le_pow d p hp_pos
    have hpd1_pos : 1 ≤ p ^ (d + 1) := Nat.one_le_pow (d + 1) p hp_pos
    have hm_eq : u * p ^ (d + 1) + (p ^ (d + 1) - 1) =
        (p - 1) + p * (u * p ^ d + (p ^ d - 1)) := by
      have hp1 : 1 ≤ p := hp.out.one_le
      zify [hpd_pos, hpd1_pos, hp1]
      rw [pow_succ']
      ring
    have hr_div_lt : r / p < p ^ d := by
      rw [Nat.div_lt_iff_lt_mul hp_pos]
      simpa [pow_succ] using hr
    have hk_eq : v * p ^ (d + 1) + r = r % p + p * (v * p ^ d + r / p) := by
      have hdiv := Nat.div_add_mod r p
      rw [pow_succ']
      linarith
    have hmod_lt : r % p < p := Nat.mod_lt r hp_pos
    have hpred_lt : p - 1 < p := Nat.sub_lt hp_pos Nat.one_pos
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
      (n := (p - 1) + p * (u * p ^ d + (p ^ d - 1)))
      (k := r % p + p * (v * p ^ d + r / p))
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpred_lt,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt,
      Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hpred_lt, zero_add,
      Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hmod_lt, zero_add] at hmod
    rw [hm_eq, hk_eq]
    intro hdvd
    have hdvd_mul : p ∣ Nat.choose (p - 1) (r % p) *
        Nat.choose (u * p ^ d + (p ^ d - 1)) (v * p ^ d + r / p) :=
      (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hdvd
    rcases hp.out.dvd_mul.mp hdvd_mul with hleft | hright
    · exact not_dvd_choose_of_lt_prime hp.out (Nat.le_sub_one_of_lt hmod_lt) hpred_lt hleft
    · exact ih (r / p) hr_div_lt hright

private lemma le_of_sub_div_pow_le {p : ℕ} [hp : Fact p.Prime] {L C x : ℝ}
    (h : ∀ e : ℕ, 1 ≤ e → L - C / (p : ℝ) ^ e ≤ x) : L ≤ x := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := L - x
  have hε : 0 < ε := sub_pos.mpr hlt
  let e : ℕ := ⌈C / ε⌉₊ + 1
  have he1 : 1 ≤ e := Nat.succ_le_succ (Nat.zero_le _)
  have hpe_gt : C / ε < (p : ℝ) ^ e := by
    have h1 : C / ε ≤ (⌈C / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈C / ε⌉₊ : ℝ) < (e : ℝ) := by exact_mod_cast Nat.lt_succ_self ⌈C / ε⌉₊
    have h3 : e < 2 ^ e := Nat.lt_two_pow_self
    have h4 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.out.two_le e
    have h34 : (e : ℝ) < (p : ℝ) ^ e := by exact_mod_cast lt_of_lt_of_le h3 h4
    linarith
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hp.out.pos) e
  have hdiv : C / (p : ℝ) ^ e < ε := by
    rw [div_lt_iff₀ hpe_pos]
    have hmul : C < (p : ℝ) ^ e * ε := (div_lt_iff₀ hε).mp hpe_gt
    linarith
  have hbound := h e he1
  linarith

private lemma perfectRing_zmod (p : ℕ) [hp : Fact p.Prime] : PerfectRing (ZMod p) p := by
  have _ : ExpChar (ZMod p) p := .prime hp.out
  refine PerfectRing.ofSurjective (ZMod p) p fun x ↦ ⟨x, ?_⟩
  change x ^ p = x
  exact ZMod.pow_card x

private lemma flat_frobenius_zmod_fin2 (p : ℕ) [Fact p.Prime] :
    (frobenius (MvPolynomial (Fin 2) (ZMod p)) p).Flat := by
  have _ : PerfectRing (ZMod p) p := perfectRing_zmod p
  exact flat_frobenius_of_perfect p

private lemma finite_frobenius_zmod_fin2 (p : ℕ) [Fact p.Prime] :
    (frobenius (MvPolynomial (Fin 2) (ZMod p)) p).Finite := by
  have _ : PerfectRing (ZMod p) p := perfectRing_zmod p
  exact finite_frobenius_of_perfect p

private lemma isolated_singularity_diagonal {p a b : ℕ} [Fact p.Prime]
    (hpa : ¬ (p ∣ a)) (hpb : ¬ (p ∣ b)) :
    ∀ M : Ideal (MvPolynomial (Fin 2) (ZMod p)), M.IsMaximal →
      (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p)) ∈ M →
      (∀ i : Fin 2, pderiv i (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p)) ∈ M) →
      M = originMaximalIdeal (Fin 2) (ZMod p) := by
  intro M hM_max _ hpd
  have hM_prime : M.IsPrime := hM_max.isPrime
  have ha_ne : (a : ZMod p) ≠ 0 := fun h ↦ hpa ((CharP.cast_eq_zero_iff (ZMod p) p a).mp h)
  have hb_ne : (b : ZMod p) ≠ 0 := fun h ↦ hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp h)
  have hX0 : (X 0 : MvPolynomial (Fin 2) (ZMod p)) ∈ M := by
    have h0 := hpd 0
    have hcalc : pderiv (0 : Fin 2) (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p)) =
        C (a : ZMod p) * X 0 ^ (a - 1) := by
      simp [map_add, Derivation.leibniz_pow, pderiv_X, smul_eq_mul, nsmul_eq_mul]
    rw [hcalc] at h0
    have hpow : (X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (a - 1) ∈ M := by
      have hmul := M.mul_mem_left (C (a : ZMod p)⁻¹) h0
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul] at hmul
      exact hmul
    by_cases ha1 : a = 1
    · exfalso
      rw [ha1, Nat.sub_self, pow_zero] at hpow
      exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hpow isUnit_one)
    · exact hM_prime.mem_of_pow_mem (a - 1) hpow
  have hX1 : (X 1 : MvPolynomial (Fin 2) (ZMod p)) ∈ M := by
    have h1 := hpd 1
    have hcalc : pderiv (1 : Fin 2) (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p)) =
        C (b : ZMod p) * X 1 ^ (b - 1) := by
      simp [map_add, Derivation.leibniz_pow, pderiv_X, smul_eq_mul, nsmul_eq_mul]
    rw [hcalc] at h1
    have hpow : (X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (b - 1) ∈ M := by
      have hmul := M.mul_mem_left (C (b : ZMod p)⁻¹) h1
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb_ne, map_one, one_mul] at hmul
      exact hmul
    by_cases hb1 : b = 1
    · exfalso
      rw [hb1, Nat.sub_self, pow_zero] at hpow
      exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M hpow isUnit_one)
    · exact hM_prime.mem_of_pow_mem (b - 1) hpow
  have hle : originMaximalIdeal (Fin 2) (ZMod p) ≤ M := by
    rw [originMaximalIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hX0
    · exact hX1
  exact (isMaximal_originMaximalIdeal.eq_of_le hM_max.ne_top hle).symm

private lemma diagonal_ne_zero {k : Type*} [CommRing k] [Nontrivial k] {a b : ℕ}
    (ha : 1 ≤ a) :
    (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) k) ≠ 0 := by
  intro h0
  have hc := congrArg (fun g : MvPolynomial (Fin 2) k ↦ g.coeff (pairIdx a 0)) h0
  have hX0 : ((X 0 : MvPolynomial (Fin 2) k) ^ a).coeff (pairIdx a 0) = 1 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    refine ite_eq_left_iff.mpr fun hne ↦ False.elim <| hne ?_
    ext i
    fin_cases i <;> simp [pairIdx]
  have hX1 : ((X 1 : MvPolynomial (Fin 2) k) ^ b).coeff (pairIdx a 0) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial]
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    simp [pairIdx] at h0'
    omega
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hX0, hX1, add_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact one_ne_zero hc

private lemma diagonal_mem_origin {k : Type*} [CommRing k] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) k) ∈ originMaximalIdeal (Fin 2) k := by
  rw [mem_originMaximalIdeal_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial, coeff_monomial]
  have h0 : Finsupp.single (0 : Fin 2) a ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at this
    omega
  have h1 : Finsupp.single (1 : Fin 2) b ≠ 0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp at this
    omega
  simp [h0, h1]

/-! ### Arithmetic witness helper for `p ≡ -1 (mod a * b)` -/

private lemma exists_witness_diagonal_mod_pred {a b p t : ℕ} [hp : Fact p.Prime] (ha : 2 ≤ a)
    (hb : 2 ≤ b) (hab : a + b < a * b) (hp_eq : p + 1 = a * b * (t + 1)) (d : ℕ) :
    let u := (a + b) * t + (a + b - 2)
    let m := u * p ^ d + (p ^ d - 1)
    ∃ j ≤ m, ¬ (p ∣ Nat.choose m j) ∧ a * j < p ^ (d + 1) ∧ b * (m - j) < p ^ (d + 1) := by
  intro u m
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hpd_pos : 0 < p ^ d := pow_pos hp.out.pos d
  have hbt : 1 ≤ b * (t + 1) := by nlinarith
  have hat : 1 ≤ a * (t + 1) := by nlinarith
  have hu_lt : u < p := by
    have h1 : (a + b) * (t + 1) < a * b * (t + 1) :=
      Nat.mul_lt_mul_of_pos_right hab (Nat.succ_pos t)
    have h2 : u + 1 = (a + b) * (t + 1) - 1 := by
      dsimp [u]
      rw [mul_add, mul_one]
      omega
    omega
  set v : ℕ := b * (t + 1) - 1
  have hu_split : u = v + (a * (t + 1) - 1) := by
    dsimp [u, v]
    zify [hbt, hat, show 2 ≤ a + b by omega]
    ring
  have hvu : v ≤ u := by omega
  have huv : u - v = a * (t + 1) - 1 := by omega
  have hble : b ≤ a * b + a := by nlinarith
  have hlt_2ab : a * b + a - b < 2 * a * b := by
    zify [hble]
    nlinarith
  set r : ℕ := if d = 0 then 0 else ((a * b + a - b) * p ^ d) / (2 * a * b)
  have hr_lt : r < p ^ d := by
    dsimp [r]
    split_ifs with hd0
    · exact hpd_pos
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      have := Nat.mul_lt_mul_of_pos_right hlt_2ab hpd_pos
      linarith
  have hk_le : v * p ^ d + r ≤ m := by
    have h1 : v * p ^ d ≤ u * p ^ d := Nat.mul_le_mul_right _ hvu
    have h2 : r ≤ p ^ d - 1 := Nat.le_sub_one_of_lt hr_lt
    dsimp [m]
    omega
  have hndvd : ¬ (p ∣ Nat.choose m (v * p ^ d + r)) :=
    not_dvd_choose_all_pred_lower_digits hvu hu_lt d r hr_lt
  have hav : a * v + (a - 1) = p := by
    have h1 : a * (b * (t + 1) - 1) + a = p + 1 := by
      zify [hbt]
      have hp_z : (p : ℤ) + 1 = (a : ℤ) * (b : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast hp_eq
      linarith
    dsimp [v]
    omega
  have hbuv : b * (u - v) + (b - 1) = p := by
    rw [huv]
    have h1 : b * (a * (t + 1) - 1) + b = p + 1 := by
      zify [hat]
      have hp_z : (p : ℤ) + 1 = (a : ℤ) * (b : ℤ) * ((t : ℤ) + 1) := by exact_mod_cast hp_eq
      linarith
    omega
  have har : a * r < (a - 1) * p ^ d := by
    dsimp [r]
    split_ifs with hd0
    · rw [mul_zero]
      exact Nat.mul_pos (by omega) hpd_pos
    · have hle : 2 * a * b * (((a * b + a - b) * p ^ d) / (2 * a * b)) ≤
          (a * b + a - b) * p ^ d := Nat.mul_div_le _ _
      have hlt_coeff : a * b + a - b < 2 * b * (a - 1) := by
        zify [hble, ha1]
        have : (a : ℤ) + (b : ℤ) < (a : ℤ) * (b : ℤ) := by exact_mod_cast hab
        linarith
      have hstrict : (a * b + a - b) * p ^ d < (2 * b * (a - 1)) * p ^ d :=
        Nat.mul_lt_mul_of_pos_right hlt_coeff hpd_pos
      have hmul_lt : (2 * b) * (a * (((a * b + a - b) * p ^ d) / (2 * a * b))) <
          (2 * b) * ((a - 1) * p ^ d) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hak : a * (v * p ^ d + r) < p ^ (d + 1) := by
    rw [pow_succ', mul_add, ← mul_assoc]
    have : (a * v + (a - 1)) * p ^ d = p * p ^ d := by rw [hav]
    rw [add_mul] at this
    omega
  have hbr : b * (p ^ d - 1 - r) < (b - 1) * p ^ d := by
    dsimp [r]
    split_ifs with hd0
    · subst hd0
      simp only [pow_zero, Nat.sub_self, mul_zero, mul_one]
      omega
    · set q₀ := ((a * b + a - b) * p ^ d) / (2 * a * b)
      have hgt : (a * b + a - b) * p ^ d < 2 * a * b * (q₀ + 1) := by
        have := Nat.lt_mul_div_succ ((a * b + a - b) * p ^ d) (show 0 < 2 * a * b by positivity)
        simpa [q₀, mul_comm, mul_left_comm, mul_assoc] using this
      have hcoeff_le : 2 * a ≤ a * b + a - b := by
        zify [hble]
        have : (a : ℤ) + (b : ℤ) < (a : ℤ) * (b : ℤ) := by exact_mod_cast hab
        linarith
      have hmul_le : (2 * a) * p ^ d ≤ (a * b + a - b) * p ^ d :=
        Nat.mul_le_mul_right _ hcoeff_le
      have hmul_lt : (2 * a) * p ^ d < (2 * a) * (b * (q₀ + 1)) := by
        linarith
      have hpd_lt : p ^ d < b * (q₀ + 1) := Nat.lt_of_mul_lt_mul_left hmul_lt
      have hq₀_lt : q₀ < p ^ d := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have := Nat.mul_lt_mul_of_pos_right hlt_2ab hpd_pos
        linarith
      zify [hb1, hpd_pos, show q₀ + 1 ≤ p ^ d by omega, show q₀ ≤ p ^ d - 1 by omega] at hpd_lt ⊢
      linarith
  have hbmk : b * (m - (v * p ^ d + r)) < p ^ (d + 1) := by
    have hm_sub : m - (v * p ^ d + r) = (u - v) * p ^ d + (p ^ d - 1 - r) := by
      refine Nat.sub_eq_of_eq_add ?_
      have hr_le : r ≤ p ^ d - 1 := Nat.le_sub_one_of_lt hr_lt
      change u * p ^ d + (p ^ d - 1) = (u - v) * p ^ d + (p ^ d - 1 - r) + (v * p ^ d + r)
      zify [hvu, hpd_pos, hr_le]
      ring
    rw [pow_succ', hm_sub, mul_add, ← mul_assoc]
    have : (b * (u - v) + (b - 1)) * p ^ d = p * p ^ d := by rw [hbuv]
    rw [add_mul] at this
    omega
  exact ⟨v * p ^ d + r, hk_le, hndvd, hak, hbmk⟩

/-! ### Unified diagonal hypersurface $F$-pure thresholds -/

/-- **Diagonal hypersurface $F$-pure threshold at `p ≡ 1 (mod a * b)`**: for `2 ≤ a`, `2 ≤ b` with
`a + b < a * b` and any prime `p` satisfying `p % (a * b) = 1`, the $F$-pure threshold of
`X 0 ^ a + X 1 ^ b` in `(ZMod p)[x, y]` equals `(a + b) / (a * b)`. -/
theorem fPureThreshold_diagonal_of_mod_eq_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a + b < a * b) (p : ℕ) [hp : Fact p.Prime] (hp1 : p % (a * b) = 1) :
    (Ideal.span {(X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
  set f : MvPolynomial (Fin 2) (ZMod p) := X 0 ^ a + X 1 ^ b
  set 𝔪 : Ideal (MvPolynomial (Fin 2) (ZMod p)) := originMaximalIdeal (Fin 2) (ZMod p)
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hpa : ¬ (p ∣ a) := by
    intro hdvd
    have hdvd_ab : p ∣ a * b := dvd_mul_of_dvd_left hdvd b
    have hdiv := Nat.div_add_mod p (a * b)
    rw [hp1] at hdiv
    have h1 : p ∣ 1 := by
      have hsub : p ∣ a * b * (p / (a * b)) := dvd_mul_of_dvd_left hdvd_ab _
      exact (Nat.dvd_add_right hsub).mp (hdiv.symm ▸ dvd_refl p)
    exact hp.out.not_dvd_one h1
  have hpb : ¬ (p ∣ b) := by
    intro hdvd
    have hdvd_ab : p ∣ a * b := dvd_mul_of_dvd_right hdvd a
    have hdiv := Nat.div_add_mod p (a * b)
    rw [hp1] at hdiv
    have h1 : p ∣ 1 := by
      have hsub : p ∣ a * b * (p / (a * b)) := dvd_mul_of_dvd_left hdvd_ab _
      exact (Nat.dvd_add_right hsub).mp (hdiv.symm ▸ dvd_refl p)
    exact hp.out.not_dvd_one h1
  have hf0 : f ≠ 0 := diagonal_ne_zero ha1
  have hf_mem : f ∈ 𝔪 := diagonal_mem_origin ha1 hb1
  have h𝔪_ne : 𝔪 ≠ ⊤ := isMaximal_originMaximalIdeal.ne_top
  have hf_rad : f ∈ 𝔪.radical := Ideal.le_radical hf_mem
  rw [fPureThreshold_eq_fThreshold_origin p (flat_frobenius_zmod_fin2 p)
    (finite_frobenius_zmod_fin2 p) hf0 hf_mem (isolated_singularity_diagonal hpa hpb)]
  set t : ℕ := p / (a * b)
  have hp_eq : p = a * b * t + 1 := by
    have hdiv := Nat.div_add_mod p (a * b)
    rw [hp1] at hdiv
    exact hdiv.symm
  let g : ℕ → ℕ := fun e ↦ ∑ i ∈ Finset.range e, p ^ i
  let q : ℕ → ℕ := fun e ↦ t * g e
  have hpe_eq : ∀ e : ℕ, p ^ e = a * b * q e + 1 := by
    intro e
    have hgeom : (p - 1) * g e = p ^ e - 1 := by
      have h1 : 1 ≤ p := hp.out.one_le
      have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
      zify [h1, hpe]
      simpa [g, mul_comm] using geom_sum_mul (p : ℤ) e
    have hp_sub : p - 1 = a * b * t := by omega
    have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
    have hmul : a * b * q e = p ^ e - 1 := by
      calc a * b * q e = (a * b * t) * g e := by dsimp [q]; ring
        _ = (p - 1) * g e := by rw [hp_sub]
        _ = p ^ e - 1 := hgeom
    omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha_pos hb_pos
  refine le_antisymm ?_ ?_
  · rw [Ideal.fThreshold_def]
    refine ciSup_le fun e ↦ ?_
    have hmem : f ^ ((a + b) * q (e : ℕ) + 1) ∈ 𝔪.bracketPow (p ^ (e : ℕ)) := by
      by_contra hnot
      obtain ⟨j, hj_le, _, haj, hbmj⟩ :=
        (pow_add_notMem_originMaximalIdeal_bracketPow_iff p ha1 (e : ℕ) _).mp hnot
      have hpe := hpe_eq (e : ℕ)
      have hj_ub : j ≤ b * q (e : ℕ) := by
        have h1 : a * j ≤ a * (b * q (e : ℕ)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hmj_ub : (a + b) * q (e : ℕ) + 1 - j ≤ a * q (e : ℕ) := by
        have h1 : b * ((a + b) * q (e : ℕ) + 1 - j) ≤ b * (a * q (e : ℕ)) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hsum_q : (a + b) * q (e : ℕ) = a * q (e : ℕ) + b * q (e : ℕ) := add_mul a b _
      omega
    have hnu_le : Ideal.nuThreshold p f 𝔪 (e : ℕ) ≤ (a + b) * q (e : ℕ) :=
      Nat.lt_succ_iff.mp ((Ideal.nuThreshold_lt_iff p h𝔪_ne hf_rad (e : ℕ) _).mpr hmem)
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := pow_pos (Nat.cast_pos.mpr hp.out.pos) _
    have hpe_real : (p : ℝ) ^ (e : ℕ) = (a : ℝ) * (b : ℝ) * (q (e : ℕ) : ℝ) + 1 := by
      exact_mod_cast hpe_eq (e : ℕ)
    rw [div_le_iff₀ hpe_pos]
    have hnu_real : (Ideal.nuThreshold p f 𝔪 (e : ℕ) : ℝ) ≤
        ((a : ℝ) + (b : ℝ)) * (q (e : ℕ) : ℝ) := by
      exact_mod_cast hnu_le
    have hkey : ((a : ℝ) + (b : ℝ)) * (q (e : ℕ) : ℝ) ≤
        ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) * (p : ℝ) ^ (e : ℕ) := by
      rw [hpe_real]
      have hrew : ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) *
          ((a : ℝ) * (b : ℝ) * (q (e : ℕ) : ℝ) + 1) =
          ((a : ℝ) + (b : ℝ)) * (q (e : ℕ) : ℝ) + ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) := by
        field_simp
      rw [hrew]
      have hpos : 0 ≤ ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) := by positivity
      linarith
    linarith
  · refine le_of_sub_div_pow_le (p := p)
      (C := ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ))) fun e he ↦ ?_
    have hnot : f ^ ((a + b) * q e) ∉ 𝔪.bracketPow (p ^ e) := by
      rw [pow_add_notMem_originMaximalIdeal_bracketPow_iff p ha1 e ((a + b) * q e)]
      refine ⟨b * q e, ?_, ?_, ?_, ?_⟩
      · exact Nat.mul_le_mul_right (q e) (Nat.le_add_left b a)
      · have hct : (a + b) * t < p := by
          have : (a + b) * t ≤ a * b * t := Nat.mul_le_mul_right t (Nat.le_of_lt hab)
          omega
        exact not_dvd_choose_uniform_digits (Nat.le_add_left b a) hct e
      · have hpe := hpe_eq e
        have : a * (b * q e) = a * b * q e := by ring
        omega
      · have hpe := hpe_eq e
        have hsub : (a + b) * q e - b * q e = a * q e := by
          rw [add_mul, Nat.add_sub_cancel]
        rw [hsub]
        have : b * (a * q e) = a * b * q e := by ring
        omega
    have hle_nu : (a + b) * q e ≤ Ideal.nuThreshold p f 𝔪 e :=
      (Ideal.le_nuThreshold_iff p h𝔪_ne hf_rad e _).mpr hnot
    have hnu_div := Ideal.nuThreshold_div_le_fThreshold p h𝔪_ne hf_rad he
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hp.out.pos) e
    have hpe_real : (p : ℝ) ^ e = (a : ℝ) * (b : ℝ) * (q e : ℝ) + 1 := by
      exact_mod_cast hpe_eq e
    have hcast : ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) -
        ((a : ℝ) + (b : ℝ)) / ((a : ℝ) * (b : ℝ)) / (p : ℝ) ^ e =
        (((a + b) * q e : ℕ) : ℝ) / (p : ℝ) ^ e := by
      push_cast
      have hq_eq : (q e : ℝ) = ((p : ℝ) ^ e - 1) / ((a : ℝ) * (b : ℝ)) := by
        rw [eq_div_iff hab_pos.ne']
        linarith
      rw [hq_eq]
      field_simp
    have hmono : (((a + b) * q e : ℕ) : ℝ) / (p : ℝ) ^ e ≤
        (Ideal.nuThreshold p f 𝔪 e : ℝ) / (p : ℝ) ^ e := by
      gcongr
    linarith

/-- **Diagonal hypersurface $F$-pure threshold at `p ≡ -1 (mod a * b)`**: for `2 ≤ a`, `2 ≤ b`
with `a + b < a * b` and any prime `p` satisfying `p % (a * b) = a * b - 1`, the $F$-pure
threshold of `X 0 ^ a + X 1 ^ b` in `(ZMod p)[x, y]` equals
`((a + b) * p - (a * b - a - b)) / (a * b * p)`. -/
theorem fPureThreshold_diagonal_of_mod_eq_pred {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a + b < a * b) (p : ℕ) [hp : Fact p.Prime] (hp_pred : p % (a * b) = a * b - 1) :
    (Ideal.span {(X 0 ^ a + X 1 ^ b : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      (((a : ℝ) + (b : ℝ)) * (p : ℝ) - ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ))) /
        ((a : ℝ) * (b : ℝ) * (p : ℝ)) := by
  have hflat := flat_frobenius_zmod_fin2 p
  set f : MvPolynomial (Fin 2) (ZMod p) := X 0 ^ a + X 1 ^ b
  set 𝔪 : Ideal (MvPolynomial (Fin 2) (ZMod p)) := originMaximalIdeal (Fin 2) (ZMod p)
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab1 : 1 ≤ a * b := by nlinarith
  set t : ℕ := p / (a * b)
  have hp_eq : p + 1 = a * b * (t + 1) := by
    have hdiv : a * b * t + (a * b - 1) = p := by
      have := Nat.div_add_mod p (a * b)
      rwa [hp_pred] at this
    have h1 : a * b * t + (a * b - 1) + 1 = a * b * t + a * b := by omega
    rw [mul_add, mul_one]
    linarith
  have hpa : ¬ (p ∣ a) := by
    intro hdvd
    have hdvd_ab : p ∣ a * b := dvd_mul_of_dvd_left hdvd b
    have h1 : p ∣ p + 1 := hp_eq ▸ dvd_mul_of_dvd_left hdvd_ab (t + 1)
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h1)
  have hpb : ¬ (p ∣ b) := by
    intro hdvd
    have hdvd_ab : p ∣ a * b := dvd_mul_of_dvd_right hdvd a
    have h1 : p ∣ p + 1 := hp_eq ▸ dvd_mul_of_dvd_left hdvd_ab (t + 1)
    exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h1)
  have hf0 : f ≠ 0 := diagonal_ne_zero ha1
  have hf_mem : f ∈ 𝔪 := diagonal_mem_origin ha1 hb1
  have h𝔪_ne : 𝔪 ≠ ⊤ := isMaximal_originMaximalIdeal.ne_top
  have hf_rad : f ∈ 𝔪.radical := Ideal.le_radical hf_mem
  rw [fPureThreshold_eq_fThreshold_origin p hflat (finite_frobenius_zmod_fin2 p) hf0 hf_mem
    (isolated_singularity_diagonal hpa hpb)]
  set u : ℕ := (a + b) * t + (a + b - 2)
  have hu_add : u + 1 = (a + b) * (t + 1) - 1 := by
    dsimp [u]
    rw [mul_add, mul_one]
    omega
  have htarget_eq : ((u + 1 : ℕ) : ℝ) / (p : ℝ) =
      (((a : ℝ) + (b : ℝ)) * (p : ℝ) - ((a : ℝ) * (b : ℝ) - (a : ℝ) - (b : ℝ))) /
        ((a : ℝ) * (b : ℝ) * (p : ℝ)) := by
    have hp_real : (p : ℝ) + 1 = (a : ℝ) * (b : ℝ) * ((t : ℝ) + 1) := by
      exact_mod_cast hp_eq
    have hu_real : ((u + 1 : ℕ) : ℝ) = ((a : ℝ) + (b : ℝ)) * ((t : ℝ) + 1) - 1 := by
      have hle1 : 1 ≤ (a + b) * (t + 1) := by nlinarith
      rw [hu_add, Nat.cast_sub hle1]
      push_cast
      rfl
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    rw [hu_real]
    have ht_eq : (t : ℝ) + 1 = ((p : ℝ) + 1) / ((a : ℝ) * (b : ℝ)) := by
      rw [eq_div_iff (mul_pos ha_pos hb_pos).ne']
      linarith
    rw [ht_eq]
    field_simp
    ring
  rw [← htarget_eq]
  refine le_antisymm ?_ ?_
  · have hmem1 : f ^ (u + 1) ∈ 𝔪.bracketPow (p ^ 1) := by
      by_contra hnot
      obtain ⟨j, hj_le, _, haj, hbmj⟩ :=
        (pow_add_notMem_originMaximalIdeal_bracketPow_iff p ha1 1 (u + 1)).mp hnot
      rw [pow_one] at haj hbmj
      have hj_ub : j ≤ b * (t + 1) - 1 := by
        have hlt : a * j < a * (b * (t + 1)) := by
          have : a * (b * (t + 1)) = p + 1 := by nlinarith
          omega
        have : j < b * (t + 1) := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hmj_ub : u + 1 - j ≤ a * (t + 1) - 1 := by
        have hlt : b * (u + 1 - j) < b * (a * (t + 1)) := by
          have : b * (a * (t + 1)) = p + 1 := by nlinarith
          omega
        have : u + 1 - j < a * (t + 1) := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hbt : 1 ≤ b * (t + 1) := by nlinarith
      have hat : 1 ≤ a * (t + 1) := by nlinarith
      have : (b * (t + 1) - 1) + (a * (t + 1) - 1) = (a + b) * (t + 1) - 2 := by
        zify [hbt, hat, show 2 ≤ (a + b) * (t + 1) by nlinarith]
        ring
      omega
    have hnu1 : Ideal.nuThreshold p f 𝔪 1 ≤ u :=
      Nat.lt_succ_iff.mp ((Ideal.nuThreshold_lt_iff p h𝔪_ne hf_rad 1 (u + 1)).mpr hmem1)
    have hft_le := Ideal.fThreshold_le_nuThreshold_add_one_div_of_flat_frobenius
      p hflat h𝔪_ne hf_rad 1
    rw [pow_one] at hft_le
    have hmono : (Ideal.nuThreshold p f 𝔪 1 + 1 : ℝ) / (p : ℝ) ≤ ((u + 1 : ℕ) : ℝ) / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
      have hle_r : (Ideal.nuThreshold p f 𝔪 1 : ℝ) + 1 ≤ ((u + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hnu1
      gcongr
    linarith
  · refine le_of_sub_div_pow_le (p := p) (C := 1) fun e he ↦ ?_
    set d : ℕ := e - 1
    have hed : e = d + 1 := by omega
    set m : ℕ := u * p ^ d + (p ^ d - 1)
    have hpd_pos : 0 < p ^ d := pow_pos hp.out.pos d
    have hnot : f ^ m ∉ 𝔪.bracketPow (p ^ e) := by
      rw [hed, pow_add_notMem_originMaximalIdeal_bracketPow_iff p ha1 (d + 1) m]
      exact exists_witness_diagonal_mod_pred ha hb hab hp_eq d
    have hle_nu : m ≤ Ideal.nuThreshold p f 𝔪 e :=
      (Ideal.le_nuThreshold_iff p h𝔪_ne hf_rad e m).mpr hnot
    have hnu_div := Ideal.nuThreshold_div_le_fThreshold p h𝔪_ne hf_rad he
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp_pos e
    have hm_nat : m + 1 = (u + 1) * p ^ d := by
      change u * p ^ d + (p ^ d - 1) + 1 = (u + 1) * p ^ d
      rw [add_mul u 1 (p ^ d), one_mul]
      omega
    have hm_real : (m : ℝ) = ((u + 1 : ℕ) : ℝ) * (p : ℝ) ^ d - 1 := by
      have hcast : (m : ℝ) + 1 = ((u + 1 : ℕ) : ℝ) * (p : ℝ) ^ d := by exact_mod_cast hm_nat
      linarith
    have hpe_r : (p : ℝ) ^ e = (p : ℝ) * (p : ℝ) ^ d := by
      have : p ^ e = p * p ^ d := by rw [hed, pow_succ']
      exact_mod_cast this
    have heq_div : ((u + 1 : ℕ) : ℝ) / (p : ℝ) - 1 / (p : ℝ) ^ e = (m : ℝ) / (p : ℝ) ^ e := by
      rw [hm_real, hpe_r]
      have hpd_r : (0 : ℝ) < (p : ℝ) ^ d := pow_pos hp_pos d
      field_simp
    have hmono : (m : ℝ) / (p : ℝ) ^ e ≤ (Ideal.nuThreshold p f 𝔪 e : ℝ) / (p : ℝ) ^ e := by
      gcongr
    linarith

/-! ### Exact $F$-pure thresholds for the cusp, `x^5 + y^4`, and `x^5 + x^3 y^2 + y^4` -/

/-- **Exact $F$-pure threshold of the cusp `x^2 + y^3` in `(ZMod p)[x, y]`**: for every prime
`p ≥ 5`, `fpt(x^2 + y^3)` equals `5 / 6` when `p ≡ 1 (mod 6)` and `5 / 6 - 1 / (6 p)` when
`p ≡ 5 (mod 6)`. -/
theorem fPureThreshold_cusp (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    (Ideal.span {(X 0 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 6 = 1 then 5 / 6 else 5 / 6 - 1 / (6 * (p : ℝ)) := by
  have hmod6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ (2 ∣ p) := fun h ↦ by
      rcases hp.out.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
    have h3 : ¬ (3 ∣ p) := fun h ↦ by
      rcases hp.out.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega
    omega
  rcases hmod6 with h1 | h5
  · simp only [h1, ↓reduceIte]
    rw [fPureThreshold_diagonal_of_mod_eq_one (by norm_num) (by norm_num) (by norm_num) p h1]
    norm_num
  · have hne1 : p % 6 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    rw [fPureThreshold_diagonal_of_mod_eq_pred (by norm_num) (by norm_num) (by norm_num) p h5]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    field_simp
    ring

/-- **Exact $F$-pure threshold of `x^5 + y^4` in `(ZMod p)[x, y]`**: for any prime `p` with
`p % 20 = 1 ∨ p % 20 = 19`, `fpt(x^5 + y^4)` equals `9 / 20` when `p ≡ 1 (mod 20)` and
`(9 p - 11) / (20 p)` when `p ≡ 19 (mod 20)`. -/
theorem fPureThreshold_five_four (p : ℕ) [Fact p.Prime] (hp : p % 20 = 1 ∨ p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 20 = 1 then 9 / 20 else (9 * (p : ℝ) - 11) / (20 * (p : ℝ)) := by
  rcases hp with h1 | h19
  · simp only [h1, ↓reduceIte]
    rw [fPureThreshold_diagonal_of_mod_eq_one (by norm_num) (by norm_num) (by norm_num) p h1]
    norm_num
  · have hne1 : p % 20 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    rw [fPureThreshold_diagonal_of_mod_eq_pred (by norm_num) (by norm_num) (by norm_num) p h19]
    ring

/-! ### Weighted-degree expansion for `x^5 + x^3 y^2 + y^4` -/

private lemma coeff_mul_monomial_pairIdx {k : Type*} [CommRing k] (g : MvPolynomial (Fin 2) k)
    (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    (monomial (pairIdx a b) (1 : k) * g).coeff d =
      if a ≤ d 0 ∧ b ≤ d 1 then g.coeff (pairIdx (d 0 - a) (d 1 - b)) else 0 := by
  rw [coeff_monomial_mul']
  have hle : pairIdx a b ≤ d ↔ a ≤ d 0 ∧ b ≤ d 1 := by
    constructor
    · intro h
      exact ⟨by simpa [pairIdx_zero] using h 0, by simpa [pairIdx_one] using h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · simpa [pairIdx_zero] using h0
      · simpa [pairIdx_one] using h1
  split_ifs with h1 h2 h2
  · simp only [one_mul]
    congr 1
    ext i
    fin_cases i
    · simp [pairIdx_zero]
    · simp [pairIdx_one]
  · exact absurd (hle.mp h1) h2
  · exact absurd (hle.mpr h2) h1
  · rfl

private lemma coeff_deformed_term_weight {k : Type*} [CommRing k] (r s : ℕ) (d : Fin 2 →₀ ℕ)
    (hne : (((X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) k) ^ r *
      (X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ s).coeff d) ≠ 0) :
    4 * d 0 + 5 * d 1 = 22 * r + 20 * s := by
  have hpow : (X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) k) ^ r =
      monomial (pairIdx (3 * r) (2 * r)) (1 : k) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, X_pow_mul_X_pow_eq_monomial]
  rw [hpow, coeff_mul_monomial_pairIdx] at hne
  split_ifs at hne with hle
  · rw [coeff_add_pow_X_pow] at hne
    obtain ⟨j, hj_mem, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hj_le : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    by_cases hpair : pairIdx (5 * j) (4 * (s - j)) = pairIdx (d 0 - 3 * r) (d 1 - 2 * r)
    · have h0 : 5 * j = d 0 - 3 * r := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hpair
        simpa [pairIdx_zero] using this
      have h1 : 4 * (s - j) = d 1 - 2 * r := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hpair
        simpa [pairIdx_one] using this
      omega
    · simp only [hpair, ↓reduceIte] at hj_ne
      exact absurd rfl hj_ne
  · exact absurd rfl hne

private lemma coeff_deformed_pow_eq_sum {k : Type*} [CommRing k] (m : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ m).coeff d =
      ∑ r ∈ Finset.range (m + 1),
        (((X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) k) ^ r *
          (X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ (m - r)).coeff d) *
          ((Nat.choose m r : ℕ) : k) := by
  have hre : (X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) =
      X 0 ^ 3 * X 1 ^ 2 + (X 0 ^ 5 + X 1 ^ 4) := by ring
  rw [hre, add_pow, coeff_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← map_natCast C, mul_comm _ (C _), coeff_C_mul, mul_comm]

private lemma weight_ge_of_coeff_deformed_pow_ne_zero {k : Type*} [CommRing k] (m : ℕ)
    (d : Fin 2 →₀ ℕ)
    (hne : ((X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ m).coeff d ≠ 0) :
    20 * m ≤ 4 * d 0 + 5 * d 1 := by
  rw [coeff_deformed_pow_eq_sum] at hne
  obtain ⟨r, hr_mem, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  have hterm_ne : (((X 0 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) k) ^ r *
      (X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ (m - r)).coeff d) ≠ 0 :=
    left_ne_zero_of_mul hr_ne
  have hw := coeff_deformed_term_weight r (m - r) d hterm_ne
  omega

private lemma coeff_deformed_pow_of_weight_eq {k : Type*} [CommRing k] (m : ℕ) (d : Fin 2 →₀ ℕ)
    (hw : 4 * d 0 + 5 * d 1 = 20 * m) :
    ((X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ m).coeff d =
      ((X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ m).coeff d := by
  rw [coeff_deformed_pow_eq_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r hr_mem hr0
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    by_contra hne
    have hterm_ne := left_ne_zero_of_mul hne
    have hwr := coeff_deformed_term_weight r (m - r) d hterm_ne
    omega
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

private lemma coeff_deformed_pow_of_weight_eq_add_two {k : Type*} [CommRing k] {m : ℕ}
    (hm : 1 ≤ m) (d : Fin 2 →₀ ℕ) (hd0 : 3 ≤ d 0) (hd1 : 2 ≤ d 1)
    (hw : 4 * d 0 + 5 * d 1 = 20 * m + 2) :
    ((X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ m).coeff d =
      ((X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ^ (m - 1)).coeff
          (pairIdx (d 0 - 3) (d 1 - 2)) * (m : k) := by
  rw [coeff_deformed_pow_eq_sum]
  rw [Finset.sum_eq_single 1]
  · rw [pow_one, Nat.choose_one_right, X_pow_mul_X_pow_eq_monomial, coeff_mul_monomial_pairIdx]
    simp only [hd0, hd1, and_self, ↓reduceIte]
  · intro r hr_mem hr1
    have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
    by_contra hne
    have hterm_ne := left_ne_zero_of_mul hne
    have hwr := coeff_deformed_term_weight r (m - r) d hterm_ne
    omega
  · intro h1
    exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma isolated_singularity_deformed {k : Type*} [Field k] :
    ∀ M : Ideal (MvPolynomial (Fin 2) k), M.IsMaximal →
      (X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ∈ M →
      (∀ i : Fin 2,
        pderiv i (X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 : MvPolynomial (Fin 2) k) ∈ M) →
      M = originMaximalIdeal (Fin 2) k := by
  intro M hM_max hfM hpd
  set f : MvPolynomial (Fin 2) k := X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4
  have hM_prime : M.IsPrime := hM_max.isPrime
  have hp0 : pderiv (0 : Fin 2) f = 5 * X 0 ^ 4 + 3 * X 0 ^ 2 * X 1 ^ 2 := by
    dsimp [f]
    simp [map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hp1 : pderiv (1 : Fin 2) f = 2 * X 0 ^ 3 * X 1 + 4 * X 1 ^ 3 := by
    dsimp [f]
    simp [map_add, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, smul_eq_mul, nsmul_eq_mul]
    ring
  have hY4 : (X 1 : MvPolynomial (Fin 2) k) ^ 4 ∈ M := by
    have hid : (X 1 : MvPolynomial (Fin 2) k) ^ 4 =
        5 * f - X 0 * pderiv (0 : Fin 2) f - X 1 * pderiv (1 : Fin 2) f := by
      rw [hp0, hp1]
      dsimp [f]
      ring
    rw [hid]
    exact M.sub_mem (M.sub_mem (M.mul_mem_left 5 hfM) (M.mul_mem_left (X 0) (hpd 0)))
      (M.mul_mem_left (X 1) (hpd 1))
  have hX1 : (X 1 : MvPolynomial (Fin 2) k) ∈ M := hM_prime.mem_of_pow_mem 4 hY4
  have hX5 : (X 0 : MvPolynomial (Fin 2) k) ^ 5 ∈ M := by
    have hid : (X 0 : MvPolynomial (Fin 2) k) ^ 5 =
        f - (X 0 ^ 3 * X 1 + X 1 ^ 3) * X 1 := by
      dsimp [f]
      ring
    rw [hid]
    exact M.sub_mem hfM (M.mul_mem_left _ hX1)
  have hX0 : (X 0 : MvPolynomial (Fin 2) k) ∈ M := hM_prime.mem_of_pow_mem 5 hX5
  have hle : originMaximalIdeal (Fin 2) k ≤ M := by
    rw [originMaximalIdeal_def, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hX0
    · exact hX1
  exact (isMaximal_originMaximalIdeal.eq_of_le hM_max.ne_top hle).symm

/-- **Exact $F$-pure threshold of `x^5 + x^3 y^2 + y^4` in `(ZMod p)[x, y]`**: for any prime `p`
with `p % 20 = 1 ∨ p % 20 = 19`, `fpt(x^5 + x^3 y^2 + y^4)` equals `9 / 20` when `p ≡ 1 (mod 20)`
and `(9 p - 11) / (20 (p - 1))` when `p ≡ 19 (mod 20)`. -/
theorem fPureThreshold_deformed_four_five (p : ℕ) [hp : Fact p.Prime]
    (hp20 : p % 20 = 1 ∨ p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
      MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p =
      if p % 20 = 1 then 9 / 20 else (9 * (p : ℝ) - 11) / (20 * ((p : ℝ) - 1)) := by
  have hflat := flat_frobenius_zmod_fin2 p
  have hfin := finite_frobenius_zmod_fin2 p
  set f : MvPolynomial (Fin 2) (ZMod p) := X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4
  set 𝔪 : Ideal (MvPolynomial (Fin 2) (ZMod p)) := originMaximalIdeal (Fin 2) (ZMod p)
  have hf0 : f ≠ 0 := by
    intro h0
    have hc := congrArg (fun g : MvPolynomial (Fin 2) (ZMod p) ↦ g.coeff (pairIdx 5 0)) h0
    have h1 : f.coeff (pairIdx 5 0) = 1 := by
      have hw : 4 * (pairIdx 5 0) 0 + 5 * (pairIdx 5 0) 1 = 20 * 1 := by
        simp [pairIdx_zero, pairIdx_one]
      have h := coeff_deformed_pow_of_weight_eq (k := ZMod p) 1 (pairIdx 5 0) hw
      rw [pow_one, pow_one] at h
      rw [h]
      have := coeff_add_pow_X_pow_pairIdx (k := ZMod p) (a := 5) (b := 4) (m := 1) (j := 1)
        (by norm_num) le_rfl
      simpa using this
    rw [h1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  have hf_mem : f ∈ 𝔪 := by
    rw [mem_originMaximalIdeal_iff]
    by_contra hne
    have hne1 : (f ^ 1).coeff 0 ≠ 0 := by rwa [pow_one]
    have hw := weight_ge_of_coeff_deformed_pow_ne_zero 1 0 hne1
    simp at hw
  have h𝔪_ne : 𝔪 ≠ ⊤ := isMaximal_originMaximalIdeal.ne_top
  have hf_rad : f ∈ 𝔪.radical := Ideal.le_radical hf_mem
  rcases hp20 with h1 | h19
  · simp only [h1, ↓reduceIte]
    rw [fPureThreshold_eq_fThreshold_origin p hflat hfin hf0 hf_mem isolated_singularity_deformed]
    set t : ℕ := p / 20
    have hp_eq : p = 20 * t + 1 := by
      have hdiv := Nat.div_add_mod p 20
      rw [h1] at hdiv
      exact hdiv.symm
    let g : ℕ → ℕ := fun e ↦ ∑ i ∈ Finset.range e, p ^ i
    let q : ℕ → ℕ := fun e ↦ t * g e
    have hpe_eq : ∀ e : ℕ, p ^ e = 20 * q e + 1 := by
      intro e
      have hgeom : (p - 1) * g e = p ^ e - 1 := by
        have h1' : 1 ≤ p := hp.out.one_le
        have hpe : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
        zify [h1', hpe]
        simpa [g, mul_comm] using geom_sum_mul (p : ℤ) e
      have hp_sub : p - 1 = 20 * t := by omega
      have hpe1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.out.pos
      have hmul : 20 * q e = p ^ e - 1 := by
        calc 20 * q e = (20 * t) * g e := by dsimp [q]; ring
          _ = (p - 1) * g e := by rw [hp_sub]
          _ = p ^ e - 1 := hgeom
      omega
    refine le_antisymm ?_ ?_
    · rw [Ideal.fThreshold_def]
      refine ciSup_le fun e ↦ ?_
      have hmem : f ^ (9 * q (e : ℕ) + 1) ∈ 𝔪.bracketPow (p ^ (e : ℕ)) := by
        rw [mem_originMaximalIdeal_bracketPow_prime_pow_iff p (e : ℕ)]
        intro d hd_lt
        by_contra hne
        have hw := weight_ge_of_coeff_deformed_pow_ne_zero (9 * q (e : ℕ) + 1) d hne
        have hd0 : d 0 < p ^ (e : ℕ) := hd_lt 0
        have hd1 : d 1 < p ^ (e : ℕ) := hd_lt 1
        have hpe := hpe_eq (e : ℕ)
        omega
      have hnu_le : Ideal.nuThreshold p f 𝔪 (e : ℕ) ≤ 9 * q (e : ℕ) :=
        Nat.lt_succ_iff.mp ((Ideal.nuThreshold_lt_iff p h𝔪_ne hf_rad (e : ℕ) _).mpr hmem)
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ (e : ℕ) := pow_pos (Nat.cast_pos.mpr hp.out.pos) _
      have hpe_real : (p : ℝ) ^ (e : ℕ) = 20 * (q (e : ℕ) : ℝ) + 1 := by
        exact_mod_cast hpe_eq (e : ℕ)
      have hnu_real : (Ideal.nuThreshold p f 𝔪 (e : ℕ) : ℝ) ≤ 9 * (q (e : ℕ) : ℝ) := by
        exact_mod_cast hnu_le
      rw [div_le_iff₀ hpe_pos]
      linarith
    · refine le_of_sub_div_pow_le (p := p) (C := 9 / 20) fun e he ↦ ?_
      have hnot : f ^ (9 * q e) ∉ 𝔪.bracketPow (p ^ e) := by
        rw [mem_originMaximalIdeal_bracketPow_prime_pow_iff p e]
        push Not
        refine ⟨pairIdx (20 * q e) (20 * q e), ?_, ?_⟩
        · intro i
          have hpe := hpe_eq e
          fin_cases i
          · simp [pairIdx_zero]; omega
          · simp [pairIdx_one]; omega
        · have hw : 4 * (pairIdx (20 * q e) (20 * q e)) 0 +
              5 * (pairIdx (20 * q e) (20 * q e)) 1 = 20 * (9 * q e) := by
            simp [pairIdx_zero, pairIdx_one]
            ring
          rw [coeff_deformed_pow_of_weight_eq (9 * q e) _ hw]
          have hrew : pairIdx (20 * q e) (20 * q e) =
              pairIdx (5 * (4 * q e)) (4 * (9 * q e - 4 * q e)) := by
            congr 1 <;> omega
          rw [hrew, coeff_add_pow_X_pow_pairIdx (by norm_num) (by omega)]
          intro hzero
          have hdvd : p ∣ Nat.choose (9 * q e) (4 * q e) :=
            (CharP.cast_eq_zero_iff (ZMod p) p _).mp hzero
          have hct : 9 * t < p := by omega
          exact not_dvd_choose_uniform_digits (c₁ := 9) (c₂ := 4) (by norm_num) hct e hdvd
      have hle_nu : 9 * q e ≤ Ideal.nuThreshold p f 𝔪 e :=
        (Ideal.le_nuThreshold_iff p h𝔪_ne hf_rad e _).mpr hnot
      have hnu_div := Ideal.nuThreshold_div_le_fThreshold p h𝔪_ne hf_rad he
      have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hp.out.pos) e
      have hpe_real : (p : ℝ) ^ e = 20 * (q e : ℝ) + 1 := by exact_mod_cast hpe_eq e
      have heq : (9 : ℝ) / 20 - 9 / 20 / (p : ℝ) ^ e = ((9 * q e : ℕ) : ℝ) / (p : ℝ) ^ e := by
        push_cast
        have hq : (q e : ℝ) = ((p : ℝ) ^ e - 1) / 20 := by linarith
        rw [hq]
        field_simp
      have hmono : ((9 * q e : ℕ) : ℝ) / (p : ℝ) ^ e ≤
          (Ideal.nuThreshold p f 𝔪 e : ℝ) / (p : ℝ) ^ e := by
        gcongr
      linarith
  · have hne1 : p % 20 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    set t : ℕ := p / 20
    have hp_eq : p = 20 * t + 19 := by
      have hdiv := Nat.div_add_mod p 20
      rw [h19] at hdiv
      exact hdiv.symm
    set a₀ : ℕ := 9 * t + 8
    have hbr_pow1 : 𝔪.bracketPow p = 𝔪.bracketPow (p ^ 1) := by rw [pow_one]
    have hnot : f ^ a₀ ∉ 𝔪.bracketPow p := by
      rw [hbr_pow1, mem_originMaximalIdeal_bracketPow_prime_pow_iff p 1]
      push Not
      set d : Fin 2 →₀ ℕ := pairIdx (20 * t + 18) (20 * t + 18)
      refine ⟨d, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp [d, pairIdx_zero]; omega
        · simp [d, pairIdx_one]; omega
      · have hd0 : 3 ≤ d 0 := by simp [d, pairIdx_zero]
        have hd1 : 2 ≤ d 1 := by simp [d, pairIdx_one]
        have hw : 4 * d 0 + 5 * d 1 = 20 * a₀ + 2 := by
          simp [d, a₀, pairIdx_zero, pairIdx_one]
          omega
        rw [coeff_deformed_pow_of_weight_eq_add_two (by omega) d hd0 hd1 hw]
        have hrew : pairIdx (d 0 - 3) (d 1 - 2) =
            pairIdx (5 * (4 * t + 3)) (4 * (a₀ - 1 - (4 * t + 3))) := by
          simp only [d, a₀, pairIdx_zero, pairIdx_one]
          congr 1 <;> omega
        rw [hrew, coeff_add_pow_X_pow_pairIdx (by norm_num) (by omega)]
        refine mul_ne_zero ?_ ?_
        · intro hzero
          have hdvd := (CharP.cast_eq_zero_iff (ZMod p) p _).mp hzero
          exact not_dvd_choose_of_lt_prime hp.out (by omega) (by omega) hdvd
        · intro hzero
          have hdvd := (CharP.cast_eq_zero_iff (ZMod p) p _).mp hzero
          have hle : p ≤ a₀ := Nat.le_of_dvd (by omega) hdvd
          omega
    have hsocle : ∀ i : Fin 2, f ^ a₀ * X i ∈ 𝔪.bracketPow p := by
      intro i
      rw [hbr_pow1, mem_originMaximalIdeal_bracketPow_prime_pow_iff p 1]
      intro d hd_lt
      have hd0 : d 0 < p := by simpa using hd_lt 0
      have hd1 : d 1 < p := by simpa using hd_lt 1
      fin_cases i
      · change (f ^ a₀ * X (0 : Fin 2)).coeff d = 0
        have hX0 : (X 0 : MvPolynomial (Fin 2) (ZMod p)) = monomial (pairIdx 1 0) 1 := by
          simpa using X_pow_mul_X_pow_eq_monomial (k := ZMod p) 1 0
        rw [mul_comm, hX0, coeff_mul_monomial_pairIdx]
        split_ifs with hle
        · by_contra hne
          have hw := weight_ge_of_coeff_deformed_pow_ne_zero a₀ _ hne
          simp [pairIdx_zero, pairIdx_one] at hw
          omega
        · rfl
      · change (f ^ a₀ * X (1 : Fin 2)).coeff d = 0
        have hX1 : (X 1 : MvPolynomial (Fin 2) (ZMod p)) = monomial (pairIdx 0 1) 1 := by
          simpa using X_pow_mul_X_pow_eq_monomial (k := ZMod p) 0 1
        rw [mul_comm, hX1, coeff_mul_monomial_pairIdx]
        split_ifs with hle
        · by_contra hne
          have hw := weight_ge_of_coeff_deformed_pow_ne_zero a₀ _ hne
          simp [pairIdx_zero, pairIdx_one] at hw
          omega
        · rfl
    rw [fPureThreshold_eq_div_sub_one_of_forall_mul_X p hflat hfin hf0 hf_mem
      isolated_singularity_deformed hnot hsocle]
    have hp_real : (p : ℝ) = 20 * (t : ℝ) + 19 := by exact_mod_cast hp_eq
    have ha₀_real : (a₀ : ℝ) = 9 * (t : ℝ) + 8 := by exact_mod_cast rfl
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (19 : ℝ) ≤ (p : ℝ) := by linarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
      linarith
    rw [ha₀_real]
    field_simp
    linarith

/-- **Strict separation of $F$-pure thresholds at `p ≡ 19 (mod 20)`**: for every prime `p` with
`p % 20 = 19`, the $F$-pure threshold of `x^5 + y^4` is strictly smaller than that of its
deformation `x^5 + x^3 y^2 + y^4`. -/
theorem fPureThreshold_five_four_lt_deformed (p : ℕ) [Fact p.Prime] (hp : p % 20 = 19) :
    (Ideal.span {(X 0 ^ 5 + X 1 ^ 4 : MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p <
      (Ideal.span {(X 0 ^ 5 + X 0 ^ 3 * X 1 ^ 2 + X 1 ^ 4 :
        MvPolynomial (Fin 2) (ZMod p))}).fPureThreshold p := by
  have h19_ne : p % 20 ≠ 1 := by omega
  have hf := fPureThreshold_five_four p (Or.inr hp)
  have hg := fPureThreshold_deformed_four_five p (Or.inr hp)
  simp only [h19_ne, ↓reduceIte] at hf hg
  rw [hf, hg]
  have hp19 : 19 ≤ p := by omega
  have hp_real : (19 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp19
  have hnum_pos : (0 : ℝ) < 9 * (p : ℝ) - 11 := by linarith
  have hden_lt : 20 * ((p : ℝ) - 1) < 20 * (p : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < 20 * ((p : ℝ) - 1) := by linarith
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

end MvPolynomial

end PaperLib

end
