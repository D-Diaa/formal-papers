module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.FieldTheory.Finite.Basic

/-!
# Proth's Primality Theorem and Certified Short-Interval Prime Chains

This module develops Proth's primality theorem (1878) in both `ZMod` and Lean core's
kernel-friendly binary modular exponentiation `Nat.powMod` (`Nat.powMod_def`, `Nat.powMod_zero`)
forms, together with a certified prime-chain framework for proving explicit short-interval prime
existence $\pi(\lfloor x \rfloor_+) < \pi(\lfloor x + x^{c / d} \rfloor_+)$ over large real
intervals.

## Main declarations

- `Nat.prime_of_proth`, `Nat.prime_of_proth_powMod`, `Nat.checkProthCert`,
  `Nat.checkProthCert_def`, `Nat.checkProthCert_eq_true_iff`, `Nat.prime_of_checkProthCert`:
  Proth's primality theorem for $n = k \cdot 2^e + 1$ with $0 < k < 2^e$ and $e \ge 1$,
  together with its decidable `Nat.powMod`-based certificate checker.
- `Nat.primeCounting_floor_lt_of_prime_mem_Ioc`, `Nat.primeCounting_floor_lt_of_rpow_step`:
  short-interval prime-counting step bounds from an explicit prime gap $(q_2 - q_1)^d \le q_1^c$.
- `Nat.ProthChainTree`, `Nat.evalProthChain`, `Nat.evalProthChain_sound`:
  balanced binary tree evaluator certifying short-interval prime coverage via Proth certificates.
- `Nat.checkGapChain`, `Nat.primeCounting_floor_lt_of_prime_list`:
  list-based gap-chain checker and soundness theorem for explicit prime lists.
- Positive witnesses (`Nat.prime_three_of_proth`, `Nat.prime_thirteen_of_proth`,
  `Nat.prime_2113_of_proth`, `Nat.evalProthChain_three_five`, `Nat.checkGapChain_small_true`)
  and sharpness/negative witnesses (`Nat.proth_lt_two_pow_sharp`, `Nat.checkProthCert_15_false`,
  `Nat.evalProthChain_15_none`, `Nat.checkGapChain_small_false`).
-/

@[expose] public section

namespace Nat

/-! ### 1. Proth's Primality Theorem (1878) -/

section Proth

private lemma two_pow_factorization_succ_dvd {m M : ℕ}
    (hdvd : m ∣ M * 2) (hndvd : ¬ m ∣ M) :
    2 ^ (M.factorization 2 + 1) ∣ m := by
  have hM : M ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero m)
  have hm : m ≠ 0 := by
    rintro rfl
    have h0 := zero_dvd_iff.mp hdvd
    omega
  have hlt : M.factorization 2 < m.factorization 2 := by
    by_contra hle
    push Not at hle
    have hfac : m.factorization ≤ M.factorization := by
      intro q
      by_cases hq : q = 2
      · subst hq
        exact hle
      · have hle_mul : m.factorization q ≤ (M * 2).factorization q :=
          ((Nat.factorization_le_iff_dvd hm (by omega)).mpr hdvd) q
        have htwo_q : (2 : ℕ).factorization q = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hq]
        rw [Nat.factorization_mul hM (by decide), Finsupp.add_apply, htwo_q, add_zero] at hle_mul
        exact hle_mul
    exact hndvd ((Nat.factorization_le_iff_dvd hm hM).mp hfac)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr hlt

/-- **Proth's primality theorem (1878)**: if $n = k \cdot 2^e + 1$ with $0 < k < 2^e$ and
$e \ge 1$, and there exists $a \in \mathbb{Z}/n\mathbb{Z}$ satisfying
$a^{k \cdot 2^{e - 1}} = -1$, then $n$ is prime. -/
theorem prime_of_proth {k e : ℕ} (hk : 0 < k) (he : 1 ≤ e) (hlt : k < 2 ^ e)
    (a : ZMod (k * 2 ^ e + 1)) (ha : a ^ (k * 2 ^ (e - 1)) = -1) :
    (k * 2 ^ e + 1).Prime := by
  let n := k * 2 ^ e + 1
  have h2e_ge2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  have hn_ge3 : 3 ≤ n := by
    dsimp only [n]
    nlinarith
  have hn_odd : n % 2 = 1 := by
    have hdvd2 : 2 ∣ 2 ^ e := by
      rw [← Nat.sub_add_cancel he, pow_succ]
      exact dvd_mul_left 2 _
    obtain ⟨t, ht⟩ := hdvd2
    have hn_eq : n = 2 * (k * t) + 1 := by
      dsimp only [n]
      rw [ht]
      ring
    omega
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [sq] using this
  have hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hdvd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  let b : ZMod p := ZMod.castHom hdvd (ZMod p) a
  have hb_neg : b ^ (k * 2 ^ (e - 1)) = -1 := by
    dsimp only [b]
    rw [← map_pow, ha, map_neg, map_one]
  have hexp : k * 2 ^ e = k * 2 ^ (e - 1) * 2 := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
  have hb_one : b ^ (k * 2 ^ e) = 1 := by
    rw [hexp, pow_mul, hb_neg]
    ring
  have hneg_ne_one : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [h]
          _ = 0 := add_neg_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hp_dvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
    omega
  have hb_ne_one : b ^ (k * 2 ^ (e - 1)) ≠ 1 := by
    rw [hb_neg]
    exact hneg_ne_one
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    have hke_ne0 : k * 2 ^ e ≠ 0 := by positivity
    rw [hb0, zero_pow hke_ne0] at hb_one
    exact zero_ne_one hb_one
  have hord_dvd_mul : orderOf b ∣ k * 2 ^ (e - 1) * 2 := by
    rw [← hexp]
    exact orderOf_dvd_of_pow_eq_one hb_one
  have hord_ndvd : ¬ orderOf b ∣ k * 2 ^ (e - 1) := by
    intro hd
    exact hb_ne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
  have h2pow_dvd : 2 ^ ((k * 2 ^ (e - 1)).factorization 2 + 1) ∣ orderOf b :=
    two_pow_factorization_succ_dvd hord_dvd_mul hord_ndvd
  have hM_ne0 : k * 2 ^ (e - 1) ≠ 0 := by positivity
  have he1_le : e - 1 ≤ (k * 2 ^ (e - 1)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hM_ne0).mp (dvd_mul_left _ k)
  have h2e_dvd_ord : 2 ^ e ∣ orderOf b :=
    (Nat.pow_dvd_pow 2 (by omega : e ≤ (k * 2 ^ (e - 1)).factorization 2 + 1)).trans h2pow_dvd
  have hfermat : b ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne_zero
  have h2e_dvd_p1 : 2 ^ e ∣ p - 1 := h2e_dvd_ord.trans (orderOf_dvd_of_pow_eq_one hfermat)
  have h2e_le_p1 : 2 ^ e ≤ p - 1 := Nat.le_of_dvd (by omega) h2e_dvd_p1
  have hp_ge : 2 ^ e + 1 ≤ p := by omega
  have hn_lt : n < p * p := by
    dsimp only [n]
    nlinarith
  omega

/-- Proth's primality theorem stated directly via `Nat.powMod`: if $0 < k < 2^e$, $e \ge 1$, and
`Nat.powMod a (k * 2 ^ (e - 1)) (k * 2 ^ e + 1) = k * 2 ^ e`, then $k \cdot 2^e + 1$ is prime. -/
theorem prime_of_proth_powMod {k e a : ℕ} (hk : 0 < k) (he : 1 ≤ e) (hlt : k < 2 ^ e)
    (hpow : Nat.powMod a (k * 2 ^ (e - 1)) (k * 2 ^ e + 1) = k * 2 ^ e) :
    (k * 2 ^ e + 1).Prime := by
  rw [Nat.powMod_def] at hpow
  refine prime_of_proth hk he hlt (a : ZMod (k * 2 ^ e + 1)) ?_
  have hcast :
      ((a : ZMod (k * 2 ^ e + 1)) ^ (k * 2 ^ (e - 1))) =
        ((k * 2 ^ e : ℕ) : ZMod (k * 2 ^ e + 1)) := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow]
  rw [hcast]
  apply eq_neg_of_add_eq_zero_left
  have : (((k * 2 ^ e : ℕ) : ZMod (k * 2 ^ e + 1)) + 1) =
      (((k * 2 ^ e + 1 : ℕ) : ZMod (k * 2 ^ e + 1))) := by
    push_cast
    rfl
  rw [this, ZMod.natCast_self]

/-- Decidable certificate checker for Proth's primality test on $q = k \cdot 2^e + 1$ with
base $a$. -/
def checkProthCert (q k e a : ℕ) : Bool :=
  decide (0 < k) && decide (1 ≤ e) && decide (k < 2 ^ e) &&
    (q == k * 2 ^ e + 1) && (Nat.powMod a (k * 2 ^ (e - 1)) q == q - 1)

/-- Definitional unfolding of `Nat.checkProthCert`. -/
theorem checkProthCert_def (q k e a : ℕ) :
    checkProthCert q k e a =
      (decide (0 < k) && decide (1 ≤ e) && decide (k < 2 ^ e) &&
        (q == k * 2 ^ e + 1) && (Nat.powMod a (k * 2 ^ (e - 1)) q == q - 1)) := rfl

@[simp, grind =]
theorem checkProthCert_eq_true_iff (q k e a : ℕ) :
    checkProthCert q k e a = true ↔
      0 < k ∧ 1 ≤ e ∧ k < 2 ^ e ∧ q = k * 2 ^ e + 1 ∧
        Nat.powMod a (k * 2 ^ (e - 1)) q = q - 1 := by
  simp only [checkProthCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Soundness of `Nat.checkProthCert`: a `true` Proth certificate guarantees `q.Prime`. -/
theorem prime_of_checkProthCert {q k e a : ℕ} (h : checkProthCert q k e a = true) :
    q.Prime := by
  obtain ⟨hk, he, hlt, rfl, hpow⟩ := (checkProthCert_eq_true_iff q k e a).mp h
  rw [Nat.add_sub_cancel] at hpow
  exact prime_of_proth_powMod hk he hlt hpow

end Proth

/-! ### 2. Prime-Chain Short-Interval Framework -/

section PrimeChain

/-- If a prime $p$ satisfies $x < p \le y$ for $x \ge 0$, then
$\pi(\lfloor x \rfloor_+) < \pi(\lfloor y \rfloor_+)$. -/
theorem primeCounting_floor_lt_of_prime_mem_Ioc {x y : ℝ} {p : ℕ}
    (hx : 0 ≤ x) (hp : p.Prime) (hgt : x < (p : ℝ)) (hle : (p : ℝ) ≤ y) :
    Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊y⌋₊ := by
  have h1 : ⌊x⌋₊ < p := (Nat.floor_lt hx).mpr hgt
  have h2 : p ≤ ⌊y⌋₊ := Nat.le_floor hle
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (Nat.primesLE_mono (by omega)) |>.mpr ?_)
  refine ⟨p, Nat.mem_primesLE.mpr ⟨h2, hp⟩, fun hmem ↦ ?_⟩
  have hle_floor := (Nat.mem_primesLE.mp hmem).1
  omega

/-- Single-step short-interval coverage: if $q_1 < q_2$, $q_2$ is prime, $d > 0$, and
$(q_2 - q_1)^d \le q_1^c$, then every real $x \in [q_1, q_2)$ satisfies
$\pi(\lfloor x \rfloor_+) < \pi(\lfloor x + x^{c / d} \rfloor_+)$. -/
theorem primeCounting_floor_lt_of_rpow_step {q₁ q₂ c d : ℕ}
    (hd : 0 < d) (hq₂ : q₂.Prime) (hlt : q₁ < q₂)
    (hgap : (q₂ - q₁) ^ d ≤ q₁ ^ c) {x : ℝ} (hx₁ : (q₁ : ℝ) ≤ x) (hx₂ : x < (q₂ : ℝ)) :
    Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊x + x ^ ((c : ℝ) / d)⌋₊ := by
  have hq₁_nn : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
  have hx_nn : (0 : ℝ) ≤ x := hq₁_nn.trans hx₁
  have hgap_r : ((q₂ - q₁ : ℕ) : ℝ) ^ d ≤ (q₁ : ℝ) ^ c := by exact_mod_cast hgap
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrpow_pow : ((q₁ : ℝ) ^ ((c : ℝ) / d)) ^ d = (q₁ : ℝ) ^ c := by
    rw [← Real.rpow_natCast ((q₁ : ℝ) ^ ((c : ℝ) / d)) d,
      ← Real.rpow_mul hq₁_nn, div_mul_cancel₀ _ hd_ne, Real.rpow_natCast]
  have hdiff_le_q₁ : ((q₂ - q₁ : ℕ) : ℝ) ≤ (q₁ : ℝ) ^ ((c : ℝ) / d) := by
    apply le_of_pow_le_pow_left₀ hd.ne' (Real.rpow_nonneg hq₁_nn _)
    rwa [hrpow_pow]
  have hq₁_rpow_le : (q₁ : ℝ) ^ ((c : ℝ) / d) ≤ x ^ ((c : ℝ) / d) :=
    Real.rpow_le_rpow hq₁_nn hx₁ (by positivity)
  have hq₂_eq : (q₂ : ℝ) = (q₁ : ℝ) + ((q₂ - q₁ : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt.le]
    ring
  have hq₂_le : (q₂ : ℝ) ≤ x + x ^ ((c : ℝ) / d) := by
    linarith
  exact primeCounting_floor_lt_of_prime_mem_Ioc hx_nn hq₂ hx₂ hq₂_le

/-- Balanced binary tree of Proth primality certificates used for low-depth kernel verification of
short-interval prime chains. -/
inductive ProthChainTree : Type
  /-- A leaf carrying a Proth primality certificate `(q, k, e, a)`. -/
  | leaf (q k e a : ℕ) : ProthChainTree
  /-- An internal node joining two certified subchains `l` and `r`. -/
  | node (l r : ProthChainTree) : ProthChainTree

/-- Evaluates a `Nat.ProthChainTree` against gap exponent `(c, d)`, returning `some (q₀, q₁)`
when every leaf passes `Nat.checkProthCert` and every internal join satisfies `b < b'` and
`(b' - b) ^ d ≤ b ^ c`. -/
def evalProthChain (c d : ℕ) : ProthChainTree → Option (ℕ × ℕ)
  | .leaf q k e a => if checkProthCert q k e a then some (q, q) else none
  | .node l r =>
    match evalProthChain c d l, evalProthChain c d r with
    | some (a, b), some (b', e) =>
      if decide (b < b') && decide ((b' - b) ^ d ≤ b ^ c) then some (a, e) else none
    | _, _ => none

@[simp, grind =]
theorem evalProthChain_leaf (c d q k e a : ℕ) :
    evalProthChain c d (.leaf q k e a) =
      if checkProthCert q k e a then some (q, q) else none := rfl

@[simp, grind =]
theorem evalProthChain_node (c d : ℕ) (l r : ProthChainTree) :
    evalProthChain c d (.node l r) =
      match evalProthChain c d l, evalProthChain c d r with
      | some (a, b), some (b', e) =>
        if decide (b < b') && decide ((b' - b) ^ d ≤ b ^ c) then some (a, e) else none
      | _, _ => none := rfl

/-- Soundness of `Nat.evalProthChain`: if `d > 0` and `evalProthChain c d t = some (q₀, q₁)`,
then `q₀ ≤ q₁`, both endpoints are prime, and every real `x ∈ [q₀, q₁)` satisfies
$\pi(\lfloor x \rfloor_+) < \pi(\lfloor x + x^{c / d} \rfloor_+)$. -/
theorem evalProthChain_sound {c d : ℕ} (hd : 0 < d) :
    ∀ {t : ProthChainTree} {q₀ q₁ : ℕ}, evalProthChain c d t = some (q₀, q₁) →
      q₀ ≤ q₁ ∧ q₀.Prime ∧ q₁.Prime ∧
        ∀ x : ℝ, (q₀ : ℝ) ≤ x → x < (q₁ : ℝ) →
          Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊x + x ^ ((c : ℝ) / d)⌋₊
  | .leaf q k e a, q₀, q₁, h => by
    simp only [evalProthChain_leaf] at h
    split_ifs at h with hcert
    cases h
    have hq : q.Prime := prime_of_checkProthCert hcert
    exact ⟨le_rfl, hq, hq, fun x hx₁ hx₂ ↦ by linarith⟩
  | .node l r, q₀, q₁, h => by
    simp only [evalProthChain_node] at h
    cases hl : evalProthChain c d l with
    | none => simp [hl] at h
    | some ab =>
      rcases ab with ⟨a, b⟩
      cases hr : evalProthChain c d r with
      | none => simp [hl, hr] at h
      | some be =>
        rcases be with ⟨b', e⟩
        simp only [hl, hr] at h
        split_ifs at h with hgap
        · cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgap
          obtain ⟨hlt, hpow⟩ := hgap
          obtain ⟨hab, ha, _, hcov_l⟩ := evalProthChain_sound hd hl
          obtain ⟨hb'e, hb', he, hcov_r⟩ := evalProthChain_sound hd hr
          refine ⟨by omega, ha, he, fun x hxa hxe ↦ ?_⟩
          by_cases hxb : x < (b : ℝ)
          · exact hcov_l x hxa hxb
          · by_cases hxb' : x < (b' : ℝ)
            · exact primeCounting_floor_lt_of_rpow_step hd hb' hlt hpow
                (le_of_not_gt hxb) hxb'
            · exact hcov_r x (le_of_not_gt hxb') hxe

/-- Checks that a list of natural numbers is strictly increasing and every consecutive pair
`(q₁, q₂)` satisfies `(q₂ - q₁) ^ d ≤ q₁ ^ c`. -/
def checkGapChain (c d : ℕ) : List ℕ → Bool
  | [] => true
  | [_] => true
  | q₁ :: q₂ :: rest =>
    decide (q₁ < q₂) && decide ((q₂ - q₁) ^ d ≤ q₁ ^ c) && checkGapChain c d (q₂ :: rest)

@[simp, grind =]
theorem checkGapChain_nil (c d : ℕ) : checkGapChain c d [] = true := rfl

@[simp, grind =]
theorem checkGapChain_singleton (c d q : ℕ) : checkGapChain c d [q] = true := rfl

@[simp, grind =]
theorem checkGapChain_cons_cons (c d q₁ q₂ : ℕ) (rest : List ℕ) :
    checkGapChain c d (q₁ :: q₂ :: rest) =
      (decide (q₁ < q₂) && decide ((q₂ - q₁) ^ d ≤ q₁ ^ c) &&
        checkGapChain c d (q₂ :: rest)) := rfl

/-- Soundness of `Nat.checkGapChain` on any list of primes: if `d > 0`, every entry of `l` is
prime, `l` starts at `q₀` and ends at `q₁`, and `checkGapChain c d l = true`, then every
`x ∈ [q₀, q₁)` satisfies $\pi(\lfloor x \rfloor_+) < \pi(\lfloor x + x^{c / d} \rfloor_+)$. -/
theorem primeCounting_floor_lt_of_prime_list {c d : ℕ} (hd : 0 < d) :
    ∀ {l : List ℕ} {q₀ q₁ : ℕ},
      l.head? = some q₀ → l.getLast? = some q₁ →
      (∀ p ∈ l, p.Prime) → checkGapChain c d l = true →
      ∀ {x : ℝ}, (q₀ : ℝ) ≤ x → x < (q₁ : ℝ) →
        Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊x + x ^ ((c : ℝ) / d)⌋₊
  | [], _, _, hhead, _, _, _, _, _, _ => by cases hhead
  | [p], q₀, q₁, hhead, hlast, _, _, x, hx₀, hx₁ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    linarith
  | p₁ :: p₂ :: rest, q₀, q₁, hhead, hlast, hprimes, hchain, x, hx₀, hx₁ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.getLast?_cons_cons] at hlast
    simp only [checkGapChain_cons_cons, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨hlt, hgap⟩, hrest⟩ := hchain
    have hp₂ : p₂.Prime := hprimes p₂ (by simp)
    by_cases hxp₂ : x < (p₂ : ℝ)
    · exact primeCounting_floor_lt_of_rpow_step hd hp₂ hlt hgap hx₀ hxp₂
    · exact primeCounting_floor_lt_of_prime_list hd rfl hlast
        (fun p hp ↦ hprimes p (List.mem_cons_of_mem p₁ hp)) hrest (le_of_not_gt hxp₂) hx₁

end PrimeChain

/-! ### 3. Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive Proth primality witness: $3 = 1 \cdot 2^1 + 1$ with base $a = 2$. -/
theorem prime_three_of_proth : (3 : ℕ).Prime :=
  prime_of_checkProthCert (k := 1) (e := 1) (a := 2) rfl

/-- Positive Proth primality witness: $13 = 3 \cdot 2^2 + 1$ with base $a = 2$. -/
theorem prime_thirteen_of_proth : (13 : ℕ).Prime :=
  prime_of_checkProthCert (k := 3) (e := 2) (a := 2) rfl

/-- Positive Proth primality witness: $2113 = 33 \cdot 2^6 + 1$ with base $a = 5$. -/
theorem prime_2113_of_proth : (2113 : ℕ).Prime :=
  prime_of_checkProthCert (k := 33) (e := 6) (a := 5) rfl

/-- Sharpness of `k < 2 ^ e` in `Nat.prime_of_proth`: for $k = 7$, $e = 1$,
$n = 7 \cdot 2^1 + 1 = 15$, and $a = 14 \in \mathbb{Z}/15\mathbb{Z}$, we have $0 < k$, $1 \le e$,
and $a^{k \cdot 2^{e - 1}} = -1$, yet $15$ is composite. -/
theorem proth_lt_two_pow_sharp :
    ∃ (k e : ℕ) (a : ZMod (k * 2 ^ e + 1)),
      0 < k ∧ 1 ≤ e ∧ a ^ (k * 2 ^ (e - 1)) = -1 ∧ ¬ (k * 2 ^ e + 1).Prime := by
  refine ⟨7, 1, (14 : ZMod (7 * 2 ^ 1 + 1)), by decide, by decide, ?_, by decide⟩
  decide

/-- Negative witness for `Nat.checkProthCert`: `15 = 7 * 2 ^ 1 + 1` is rejected because `7 ≥ 2`. -/
theorem checkProthCert_15_false : checkProthCert 15 7 1 14 = false := rfl

/-- Positive witness for `Nat.evalProthChain` on the certified Proth chain `[3, 5]`. -/
theorem evalProthChain_three_five :
    evalProthChain 1 1 (.node (.leaf 3 1 1 2) (.leaf 5 1 2 2)) = some (3, 5) := rfl

/-- Negative witness for `Nat.evalProthChain`: a leaf failing `Nat.checkProthCert` evaluates to
`none`. -/
theorem evalProthChain_15_none :
    evalProthChain 1 1 (.leaf 15 7 1 14) = none := rfl

/-- Positive witness for `Nat.checkGapChain` on `[2, 3, 5, 7]` with `(c, d) = (3, 2)`. -/
theorem checkGapChain_small_true : checkGapChain 3 2 [2, 3, 5, 7] = true := rfl

/-- Negative witness for `Nat.checkGapChain` on `[3, 5]` with `(c, d) = (1, 2)` since
`(5 - 3) ^ 2 = 4 > 3 ^ 1`. -/
theorem checkGapChain_small_false : checkGapChain 1 2 [3, 5] = false := rfl

end Witnesses

end Nat
