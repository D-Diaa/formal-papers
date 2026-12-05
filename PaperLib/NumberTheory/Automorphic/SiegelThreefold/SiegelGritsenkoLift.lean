/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelHumbertBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Maass–Gritsenko Arithmetic Lifting, Hecke Equivariance, and CAP Spinor Euler Factors

Formalizes the Maass Spezialschar and Gritsenko arithmetic lifting
$\mathrm{Grit} : J_{k,1}^{\mathrm{cusp}} \to S_{k}(\Gamma_{2})$ (Maass 1979; Eichler–Zagier 1985;
Skoruppa–Zagier 1988; Gritsenko 1995; Andrianov 1974/1987; Weissauer 2009):
1. Positive-definite half-integral indices $(n, r, m)$, Humbert discriminant link, `gritsenkoLift`,
   linearity, $m = 1$ pullback & injectivity, $\mathrm{GL}_{2}(\mathbb{Z})$-invariance, and the
   Maass Spezialschar recurrence.
2. Prime Kronecker symbol `kroneckerPrime`, exact quadratic and double-root counts on
   $\mathbb{P}^{1}(\mathbb{F}_{p})$, and Eichler–Zagier $T_{J}(p)$.
3. Full equivariance of `gritsenkoLift` under Andrianov's $T(p)$ and $T_{1}(p^{2})$ for every prime
   $p$ and weight $k \ge 3$, yielding simultaneous Hecke eigenvalues.
4. Exact CAP spinor Euler factorization, failure of Ramanujan temperedness at $k \ge 4$ (contrasted
   with tempered regular-weight $(2m + 2, 3)$ forms), and the $\chi_{10}$ ($k = 10, p = 2$) witness.
-/

open Finset Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Half-Integral Indices, Humbert Link, and Maass–Gritsenko Lifting -/

/-- Positivity of a half-integral symmetric $2 \times 2$ Fourier index $(n, r, m)$. -/
@[expose] def IsPosDefHalfInt (n : ℕ) (r : ℤ) (m : ℕ) : Prop :=
  0 < n ∧ 0 < m ∧ r ^ 2 < 4 * (n : ℤ) * (m : ℤ)

/-- Discriminant $D = 4nm - r^{2} \in \mathbb{N}$ of $(n, r, m)$. -/
@[expose] def halfIntDisc (n : ℕ) (r : ℤ) (m : ℕ) : ℕ := (4 * (n : ℤ) * (m : ℤ) - r ^ 2).toNat

/-- Integer content $\gcd(n, |r|, m)$ of $(n, r, m)$. -/
@[expose] def halfIntContent (n : ℕ) (r : ℤ) (m : ℕ) : ℕ := Nat.gcd n (Nat.gcd r.natAbs m)

/-- Associated binary Humbert form $(n, r, m, 0, 0)$ with discriminant $-(4nm - r^{2})$. -/
@[expose] def halfIntToHumbert (n : ℕ) (r : ℤ) (m : ℕ) : HumbertForm := ⟨(n : ℤ), r, (m : ℤ), 0, 0⟩

private lemma sq_mod_four (z : ℤ) : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
  rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h0 | h1
  · left; obtain ⟨t, rfl⟩ := Int.dvd_of_emod_eq_zero h0
    rw [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]; omega
  · right; have ⟨t, ht⟩ : ∃ t : ℤ, z = 2 * t + 1 := ⟨z / 2, by omega⟩
    rw [ht, show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega

theorem halfIntDisc_cast {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) :
    (halfIntDisc n r m : ℤ) = 4 * (n : ℤ) * (m : ℤ) - r ^ 2 := by
  unfold halfIntDisc; have := h.2.2; omega

theorem halfIntDisc_pos {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) : 0 < halfIntDisc n r m := by
  have := halfIntDisc_cast h; have := h.2.2; omega

theorem halfIntDisc_mod_four {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) :
    halfIntDisc n r m % 4 = 0 ∨ halfIntDisc n r m % 4 = 3 := by
  have := halfIntDisc_cast h; have := sq_mod_four r
  have : (4 * (n : ℤ) * (m : ℤ)) % 4 = 0 := by rw [mul_assoc]; omega
  omega

theorem halfIntContent_pos {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) :
    0 < halfIntContent n r m :=
  Nat.pos_of_ne_zero fun h0 => by have := (Nat.gcd_eq_zero_iff.mp h0).1; have := h.1; omega

/-- Bridge to `SiegelHumbertBase`: `halfIntToHumbert` recovers `-halfIntDisc` and content. -/
theorem halfIntToHumbert_disc_and_content {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) :
    -humbertDisc (halfIntToHumbert n r m) = (halfIntDisc n r m : ℤ) ∧
    humbertContent (halfIntToHumbert n r m) = halfIntContent n r m := by
  refine ⟨?_, by
    change Nat.gcd (n : ℤ).natAbs (Nat.gcd r.natAbs
      (Nat.gcd (m : ℤ).natAbs (Nat.gcd (0 : ℤ).natAbs (0 : ℤ).natAbs))) =
      Nat.gcd n (Nat.gcd r.natAbs m); simp⟩
  rw [halfIntDisc_cast h]
  have : humbertDisc (halfIntToHumbert n r m) = r ^ 2 - 4 * (n : ℤ) * (m : ℤ) - 4 * 0 * 0 := rfl
  linarith

/-- Index-$1$ Jacobi cusp form support: $C(D) = 0$ unless $D > 0$ and $D \equiv 0, 3 \pmod{4}$. -/
@[expose] def IsJacobiIndex1Support (C : ℕ → ℤ) : Prop :=
  ∀ D : ℕ, (D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2) → C D = 0

/-- Maass–Gritsenko lifting $\mathrm{Grit}_{k} : J_{k,1}^{\mathrm{cusp}} \to S_{k}(\Gamma_{2})$. -/
@[expose] def gritsenkoLift (k : ℕ) (C : ℕ → ℤ) (n : ℕ) (r : ℤ) (m : ℕ) : ℤ :=
  if 0 < n ∧ 0 < m ∧ r ^ 2 < 4 * (n : ℤ) * (m : ℤ) then
    ∑ d ∈ (halfIntContent n r m).divisors, (d : ℤ) ^ (k - 1) * C (halfIntDisc n r m / d ^ 2)
  else 0

theorem gritsenkoLift_of_posDef {k n m : ℕ} {r : ℤ} {C : ℕ → ℤ} (h : IsPosDefHalfInt n r m) :
    gritsenkoLift k C n r m =
      ∑ d ∈ (halfIntContent n r m).divisors, (d : ℤ) ^ (k - 1) * C (halfIntDisc n r m / d ^ 2) := by
  simp [gritsenkoLift, h.1, h.2.1, h.2.2]

theorem gritsenkoLift_of_not_posDef {k n m : ℕ} {r : ℤ} {C : ℕ → ℤ} (h : ¬ IsPosDefHalfInt n r m) :
    gritsenkoLift k C n r m = 0 := by unfold IsPosDefHalfInt at h; simp [gritsenkoLift, h]

@[simp] theorem gritsenkoLift_zero (k n m : ℕ) (r : ℤ) :
    gritsenkoLift k (fun _ => 0) n r m = 0 := by unfold gritsenkoLift; split_ifs <;> simp

theorem gritsenkoLift_add (k n m : ℕ) (r : ℤ) (C₁ C₂ : ℕ → ℤ) :
    gritsenkoLift k (fun D => C₁ D + C₂ D) n r m =
      gritsenkoLift k C₁ n r m + gritsenkoLift k C₂ n r m := by
  unfold gritsenkoLift; split_ifs
  · rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  · simp

theorem gritsenkoLift_smul (k n m : ℕ) (r : ℤ) (c : ℤ) (C : ℕ → ℤ) :
    gritsenkoLift k (fun D => c * C D) n r m = c * gritsenkoLift k C n r m := by
  unfold gritsenkoLift; split_ifs
  · rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  · simp

/-- Exact $m = 1$ Fourier–Jacobi pullback: $(\mathrm{Grit}_{k} C)(n, r, 1) = C(4n - r^{2})$. -/
theorem gritsenkoLift_m_one (k n : ℕ) (r : ℤ) (C : ℕ → ℤ) (hn : 0 < n) (hr : r ^ 2 < 4 * (n : ℤ)) :
    gritsenkoLift k C n r 1 = C (halfIntDisc n r 1) := by
  rw [gritsenkoLift_of_posDef ⟨hn, Nat.zero_lt_one, by simpa using hr⟩]; simp [halfIntContent]

/-- Injectivity of $\mathrm{Grit}_{k}$ on index-$1$ Jacobi cusp form sequences. -/
theorem gritsenkoLift_injective (k : ℕ) {C₁ C₂ : ℕ → ℤ}
    (h₁ : IsJacobiIndex1Support C₁) (h₂ : IsJacobiIndex1Support C₂)
    (heq : gritsenkoLift k C₁ = gritsenkoLift k C₂) : C₁ = C₂ := by
  funext D; by_cases hbad : D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2
  · rw [h₁ D hbad, h₂ D hbad]
  · let r : ℤ := if D % 4 = 0 then 0 else 1
    let n : ℕ := if D % 4 = 0 then D / 4 else (D + 1) / 4
    have hn : 0 < n := by dsimp only [n]; split_ifs <;> omega
    have hr : r ^ 2 < 4 * (n : ℤ) := by dsimp only [n, r]; split_ifs <;> omega
    have hd : halfIntDisc n r 1 = D := by
      have hc := halfIntDisc_cast ⟨hn, Nat.zero_lt_one, by simpa using hr⟩
      dsimp only [n, r] at hc ⊢; split_ifs at hc ⊢ <;> omega
    have h1 := congrFun (congrFun (congrFun heq n) r) 1
    rwa [gritsenkoLift_m_one k n r C₁ hn hr, gritsenkoLift_m_one k n r C₂ hn hr, hd] at h1

private lemma isPosDefHalfInt_swap {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) :
    IsPosDefHalfInt m r n :=
  ⟨h.2.1, h.1, by linarith [h.2.2, show 4 * (m : ℤ) * (n : ℤ) = 4 * (n : ℤ) * (m : ℤ) by ring]⟩

private lemma halfIntDisc_swap (n m : ℕ) (r : ℤ) : halfIntDisc m r n = halfIntDisc n r m := by
  unfold halfIntDisc; congr 1; ring

private lemma halfIntContent_swap (n m : ℕ) (r : ℤ) :
    halfIntContent m r n = halfIntContent n r m := by
  unfold halfIntContent
  rw [Nat.gcd_comm r.natAbs n, ← Nat.gcd_assoc, Nat.gcd_comm m n, Nat.gcd_assoc,
    Nat.gcd_comm r.natAbs m]

/-- $\mathrm{GL}_{2}(\mathbb{Z})$-invariance: swap, sign-flip $r \mapsto -r$, and shear. -/
theorem gritsenkoLift_swap (k n m : ℕ) (r : ℤ) (C : ℕ → ℤ) :
    gritsenkoLift k C m r n = gritsenkoLift k C n r m := by
  by_cases h : IsPosDefHalfInt n r m
  · rw [gritsenkoLift_of_posDef (isPosDefHalfInt_swap h), gritsenkoLift_of_posDef h,
      halfIntDisc_swap, halfIntContent_swap]
  · rw [gritsenkoLift_of_not_posDef (fun h' => h (isPosDefHalfInt_swap h')),
      gritsenkoLift_of_not_posDef h]

@[simp] theorem gritsenkoLift_neg_r (k n m : ℕ) (r : ℤ) (C : ℕ → ℤ) :
    gritsenkoLift k C n (-r) m = gritsenkoLift k C n r m := by
  have hcond : IsPosDefHalfInt n (-r) m ↔ IsPosDefHalfInt n r m := by unfold IsPosDefHalfInt; simp
  by_cases h : IsPosDefHalfInt n r m
  · rw [gritsenkoLift_of_posDef (hcond.mpr h), gritsenkoLift_of_posDef h]
    simp [halfIntDisc, halfIntContent]
  · rw [gritsenkoLift_of_not_posDef (mt hcond.mp h), gritsenkoLift_of_not_posDef h]

private abbrev shearZ (n : ℕ) (r : ℤ) (m : ℕ) (u : ℤ) : ℤ := (n : ℤ) + u * r + u ^ 2 * (m : ℤ)

private abbrev shearR (r : ℤ) (m : ℕ) (u : ℤ) : ℤ := r + 2 * u * (m : ℤ)

private lemma shear_num_pos {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) (u : ℤ) :
    0 < shearZ n r m u := by
  have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast h.2.1
  have h1 : 4 * (m : ℤ) * shearZ n r m u =
      (2 * (m : ℤ) * u + r) ^ 2 + (4 * (n : ℤ) * (m : ℤ) - r ^ 2) := by ring
  nlinarith [hm, sq_nonneg (2 * (m : ℤ) * u + r), h.2.2, h1]

private lemma halfIntContent_shear_dvd {n m n' : ℕ} {r r' u : ℤ}
    (hn' : (n' : ℤ) = shearZ n r m u) (hr' : r' = shearR r m u) :
    halfIntContent n r m ∣ halfIntContent n' r' m := by
  set g := halfIntContent n r m
  have hz1 : (g : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hz2 : (g : ℤ) ∣ r := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hm : g ∣ m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have hz3 : (g : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hm
  refine Nat.dvd_gcd (Int.natCast_dvd_natCast.mp ?_) (Nat.dvd_gcd (Int.natCast_dvd.mp ?_) hm)
  · rw [hn']; exact dvd_add (dvd_add hz1 (dvd_mul_of_dvd_right hz2 _)) (dvd_mul_of_dvd_right hz3 _)
  · rw [hr']; exact dvd_add hz2 (dvd_mul_of_dvd_right hz3 _)

private lemma shear_invariants {n m : ℕ} {r : ℤ} (h : IsPosDefHalfInt n r m) (u : ℤ) :
    IsPosDefHalfInt (shearZ n r m u).toNat (shearR r m u) m ∧
    halfIntDisc (shearZ n r m u).toNat (shearR r m u) m = halfIntDisc n r m ∧
    halfIntContent (shearZ n r m u).toNat (shearR r m u) m = halfIntContent n r m := by
  have hn' : ((shearZ n r m u).toNat : ℤ) = shearZ n r m u :=
    Int.toNat_of_nonneg (le_of_lt (shear_num_pos h u))
  have hpos' : IsPosDefHalfInt (shearZ n r m u).toNat (shearR r m u) m :=
    ⟨by have := shear_num_pos h u; omega, h.2.1, by rw [hn']; linarith [h.2.2]⟩
  have hdisc : halfIntDisc (shearZ n r m u).toNat (shearR r m u) m = halfIntDisc n r m :=
    Int.natCast_inj.mp (by rw [halfIntDisc_cast hpos', halfIntDisc_cast h, hn']; ring)
  exact ⟨hpos', hdisc, Nat.dvd_antisymm
    (halfIntContent_shear_dvd (u := -u) (by dsimp only [shearZ, shearR]; rw [hn']; ring) (by ring))
    (halfIntContent_shear_dvd hn' rfl)⟩

theorem gritsenkoLift_shear (k n m : ℕ) (r u : ℤ) (C : ℕ → ℤ) (h : IsPosDefHalfInt n r m) :
    let n' : ℕ := ((n : ℤ) + u * r + u ^ 2 * (m : ℤ)).toNat
    gritsenkoLift k C n' (r + 2 * u * (m : ℤ)) m = gritsenkoLift k C n r m := by
  obtain ⟨hpos', hdisc, hcont⟩ := shear_invariants h u
  exact (gritsenkoLift_of_posDef hpos').trans (by rw [hdisc, hcont, ← gritsenkoLift_of_posDef h])

/-- Exact Maass Spezialschar recurrence:
$a(n, r, m) = \sum_{d \mid \gcd(n, r, m)} d^{k-1} a(nm/d^{2}, r/d, 1)$. -/
theorem gritsenkoLift_maass_recurrence (k n m : ℕ) (r : ℤ) (C : ℕ → ℤ)
    (h : IsPosDefHalfInt n r m) :
    gritsenkoLift k C n r m =
      ∑ d ∈ (halfIntContent n r m).divisors,
        (d : ℤ) ^ (k - 1) * gritsenkoLift k C (n * m / d ^ 2) (r / (d : ℤ)) 1 := by
  rw [gritsenkoLift_of_posDef h]; refine sum_congr rfl fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors hd; have hdpos := Nat.pos_of_mem_divisors hd
  obtain ⟨n0, rfl⟩ := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
  obtain ⟨m0, rfl⟩ := dvd_trans hdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  obtain ⟨r0, rfl⟩ := Int.natCast_dvd.mpr
    (dvd_trans hdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hnm : d * n0 * (d * m0) / d ^ 2 = n0 * m0 := by
    rw [show d * n0 * (d * m0) = d ^ 2 * (n0 * m0) by ring,
      Nat.mul_div_cancel_left _ (sq_pos_of_pos hdpos)]
  have hpos0 : IsPosDefHalfInt (n0 * m0) r0 1 := by
    have hd2 : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hdpos)
    have h2 := h.2.2; push_cast at h2
    exact ⟨Nat.mul_pos (by nlinarith [h.1]) (by nlinarith [h.2.1]), Nat.zero_lt_one,
      by push_cast; nlinarith [hd2, h2]⟩
  have hdisc : halfIntDisc (d * n0) ((d : ℤ) * r0) (d * m0) / d ^ 2 =
      halfIntDisc (n0 * m0) r0 1 := by
    have hmul : halfIntDisc (d * n0) ((d : ℤ) * r0) (d * m0) =
        d ^ 2 * halfIntDisc (n0 * m0) r0 1 := Int.natCast_inj.mp (by
      rw [halfIntDisc_cast h]; push_cast; rw [halfIntDisc_cast hpos0]; push_cast; ring)
    rw [hmul, Nat.mul_div_cancel_left _ (sq_pos_of_pos hdpos)]
  rw [hnm, Int.mul_ediv_cancel_left r0 (by omega),
    gritsenkoLift_m_one k _ _ C hpos0.1 (by simpa using hpos0.2.2), hdisc]

/-! ### Section 2: Kronecker Symbol, $\mathbb{P}^{1}(\mathbb{F}_{p})$ Root Counts, and
Eichler–Zagier $T_{J}(p)$ -/

/-- Kronecker character $\chi_{p}(a) = \left(\frac{a}{p}\right)$ for every prime $p$. -/
@[expose] noncomputable def kroneckerPrime (p : ℕ) (a : ℤ) : ℤ :=
  if p = 2 then if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1
  else if hp : p.Prime then @legendreSym p ⟨hp⟩ a else 0

@[simp] theorem kroneckerPrime_two (a : ℤ) :
    kroneckerPrime 2 a = if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1 := by
  simp [kroneckerPrime]

theorem kroneckerPrime_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℤ) :
    kroneckerPrime p a = @legendreSym p ⟨hp⟩ a := by simp [kroneckerPrime, hp2, hp]

theorem kroneckerPrime_eq_zero_of_dvd {p : ℕ} (hp : p.Prime) {a : ℤ} (hd : (p : ℤ) ∣ a) :
    kroneckerPrime p a = 0 := by
  by_cases hp2 : p = 2
  · subst hp2; simp [kroneckerPrime, Int.emod_eq_zero_of_dvd (by simpa using hd)]
  · rw [kroneckerPrime_odd_prime hp hp2]
    exact (@legendreSym.eq_zero_iff p ⟨hp⟩ a).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd)

private lemma odd_sq_mod8 (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have ⟨t, ht⟩ : ∃ t : ℤ, x = 2 * t + 1 := ⟨x / 2, by omega⟩
  have ⟨s, hs⟩ : (2 : ℤ) ∣ t * (t + 1) := by
    rcases Int.even_or_odd t with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨q * (q + q + 1), by ring⟩
    · exact ⟨(2 * q + 1) * (q + 1), by ring⟩
  rw [ht, show (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring, hs]; omega

private lemma kroneckerPrime_mul_sq_coprime {p q : ℕ} (hp : p.Prime) (hcop : ¬ p ∣ q)
    (a : ℤ) : kroneckerPrime p (a * (q : ℤ) ^ 2) = kroneckerPrime p a := by
  by_cases hp2 : p = 2
  · subst hp2
    have hq8 : (q : ℤ) ^ 2 % 8 = 1 := odd_sq_mod8 (q : ℤ) (by omega)
    have ⟨u, hu⟩ : ∃ u : ℤ, (q : ℤ) ^ 2 = 8 * u + 1 := ⟨(q : ℤ) ^ 2 / 8, by omega⟩
    have hdiff : a * (q : ℤ) ^ 2 - a = 8 * (a * u) := by rw [hu]; ring
    simp [kroneckerPrime_two, show (a * (q : ℤ) ^ 2) % 2 = a % 2 by omega,
      show (a * (q : ℤ) ^ 2) % 8 = a % 8 by omega]
  · rw [kroneckerPrime_odd_prime hp hp2, kroneckerPrime_odd_prime hp hp2,
      @legendreSym.mul p ⟨hp⟩, @legendreSym.sq_one' p ⟨hp⟩ (q : ℤ) fun h =>
        hcop ((ZMod.natCast_eq_zero_iff q p).mp (by simpa using h)), mul_one]

private lemma card_quad_roots_proj1_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n0 : ℕ)
    (r0 : ℤ) (m0 : ℕ) (hprim : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0)) :
    (if p ∣ m0 then (1 : ℤ) else 0) +
      ((univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val).card : ℤ) =
      1 + legendreSym p (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hfin_eq : (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val).card =
      (univ.filter fun x : ZMod p =>
        (n0 : ZMod p) + x * (r0 : ZMod p) + x ^ 2 * (m0 : ZMod p) = 0).card := by
    refine Finset.card_bij (fun u _ => (u.val : ZMod p)) (fun u hu => ?_) (fun u₁ _ u₂ _ h => ?_)
      (fun x hx => ⟨⟨x.val, ZMod.val_lt x⟩, ?_, by simp⟩)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hu; push_cast at hu; exact hu
    · have h1 := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt u₁.isLt, ZMod.val_natCast_of_lt u₂.isLt] at h1; exact Fin.ext h1
    · simp only [mem_filter, mem_univ, true_and, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hx ⊢
      push_cast; simpa using hx
  rw [hfin_eq]; by_cases hm0 : p ∣ m0
  · have hmZ : (m0 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m0 p).mpr hm0
    simp only [hm0, ↓reduceIte, hmZ, mul_zero, add_zero]
    by_cases hr0 : (p : ℤ) ∣ r0
    · have hrZ : (r0 : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r0 p).mpr hr0
      have hnZ : (n0 : ZMod p) ≠ 0 := fun h =>
        hprim ⟨(ZMod.natCast_eq_zero_iff n0 p).mp h, hr0, hm0⟩
      rw [hrZ, show (univ.filter fun x : ZMod p => (n0 : ZMod p) + x * 0 = 0) = ∅ by
          ext x; simp [hnZ],
        (legendreSym.eq_zero_iff p _).mpr (by push_cast; simp [hrZ, hmZ])]; simp
    · have hrZ : (r0 : ZMod p) ≠ 0 := fun h => hr0 ((ZMod.intCast_zmod_eq_zero_iff_dvd r0 p).mp h)
      have hsing : (univ.filter fun x : ZMod p =>
          (n0 : ZMod p) + x * (r0 : ZMod p) = 0) = {-(n0 : ZMod p) * (r0 : ZMod p)⁻¹} := by
        ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hx => by
            rw [← eq_neg_of_add_eq_zero_right hx, mul_assoc, mul_inv_cancel₀ hrZ, mul_one],
          fun hx => by rw [hx, mul_assoc, inv_mul_cancel₀ hrZ, mul_one, add_neg_cancel]⟩
      have hc : ((r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) : ℤ) : ZMod p) = (r0 : ZMod p) ^ 2 := by
        push_cast; simp [hmZ]
      have hleg1 : legendreSym p (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) = 1 :=
        (legendreSym.eq_one_iff p (by rw [hc]; exact pow_ne_zero 2 hrZ)).mpr
          (by rw [hc, sq]; exact ⟨(r0 : ZMod p), rfl⟩)
      rw [hsing, card_singleton, hleg1]; norm_num
  · have hmZ : (m0 : ZMod p) ≠ 0 := fun h => hm0 ((ZMod.natCast_eq_zero_iff m0 p).mp h)
    have h2Z : (2 : ZMod p) ≠ 0 := fun h => hp2 (le_antisymm (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))) hp.two_le)
    have h2m : (2 : ZMod p) * (m0 : ZMod p) ≠ 0 := mul_ne_zero h2Z hmZ
    have h4m : (4 : ZMod p) * (m0 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num, mul_assoc]; exact mul_ne_zero h2Z h2m
    let f : ZMod p → ZMod p := fun x => (2 : ZMod p) * (m0 : ZMod p) * x + (r0 : ZMod p)
    have hsq : ∀ x : ZMod p, f x ^ 2 - ((r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) : ℤ) : ZMod p) =
        4 * (m0 : ZMod p) * ((n0 : ZMod p) + x * (r0 : ZMod p) + x ^ 2 * (m0 : ZMod p)) :=
      fun x => by dsimp only [f]; push_cast; ring
    have hcard_sq : (univ.filter fun x : ZMod p =>
        (n0 : ZMod p) + x * (r0 : ZMod p) + x ^ 2 * (m0 : ZMod p) = 0).card =
        {t : ZMod p | t ^ 2 = ((r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) : ℤ) : ZMod p)}.toFinset.card := by
      refine Finset.card_bij (fun x _ => f x) (fun x hx => ?_) (fun x₁ _ x₂ _ h => ?_)
        (fun t ht => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hx
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
        have := hsq x; rw [hx, mul_zero, sub_eq_zero] at this; exact this
      · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : ZMod p) * (m0 : ZMod p) * (x₁ - x₂) = 0 by
          dsimp only [f] at h; linear_combination h)).resolve_left h2m)
      · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at ht
        let x := (t - (r0 : ZMod p)) * ((2 : ZMod p) * (m0 : ZMod p))⁻¹
        have hfx : f x = t := by
          dsimp only [f, x]; rw [mul_comm (t - _), ← mul_assoc, mul_inv_cancel₀ h2m, one_mul]; ring
        refine ⟨x, ?_, hfx⟩; simp only [mem_filter, mem_univ, true_and]
        have := (hsq x).symm; rw [hfx, ht, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_left h4m
    simp only [hm0, ↓reduceIte, zero_add, hcard_sq]
    linarith [legendreSym.card_sqrts p hp2 (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ))]

/-- Exact root count of $n_{0} x^{2} + r_{0} xy + m_{0} y^{2}$ over $\mathbb{P}^{1}(\mathbb{F}_{p})$
equals $1 + \chi_{p}(-(4n_{0}m_{0} - r_{0}^{2}))$. -/
theorem card_quad_roots_proj1 {p : ℕ} (hp : p.Prime) (n0 : ℕ) (r0 : ℤ) (m0 : ℕ)
    (hprim : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0)) :
    (if p ∣ m0 then (1 : ℤ) else 0) +
      ((univ.filter fun u : Fin p => (p : ℤ) ∣
        (n0 : ℤ) + (u.val : ℤ) * r0 + (u.val : ℤ) ^ 2 * (m0 : ℤ)).card : ℤ) =
      1 + kroneckerPrime p (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hcard : ((univ.filter fun u : Fin 2 => (2 : ℤ) ∣
        (n0 : ℤ) + (u.val : ℤ) * r0 + (u.val : ℤ) ^ 2 * (m0 : ℤ)).card : ℤ) =
        (if (2 : ℤ) ∣ (n0 : ℤ) then 1 else 0) +
        (if (2 : ℤ) ∣ (n0 : ℤ) + r0 + (m0 : ℤ) then 1 else 0) := by
      rw [card_filter, Nat.cast_sum, Fin.sum_univ_two]; simp
    simp only [Nat.cast_ofNat]; rw [hcard, kroneckerPrime_two]
    rcases (show r0 % 2 = 0 ∨ r0 % 2 = 1 by omega) with hr0 | hr1
    · have hdr : (2 : ℤ) ∣ r0 := Int.dvd_of_emod_eq_zero hr0
      have hev : (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) % 2 = 0 := by
        obtain ⟨t, rfl⟩ := hdr
        rw [show (2 * t) ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) = 2 * (2 * t ^ 2 - 2 * n0 * m0) by ring]
        omega
      have hnm : ¬ (n0 % 2 = 0 ∧ m0 % 2 = 0) := fun ⟨hn, hm⟩ =>
        hprim ⟨Nat.dvd_of_mod_eq_zero hn, hdr, Nat.dvd_of_mod_eq_zero hm⟩
      simp only [hev, ↓reduceIte, Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero]
      split_ifs <;> omega
    · have hr8 := odd_sq_mod8 r0 hr1
      have hodd : (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) % 2 ≠ 0 := by
        rw [show 4 * (n0 : ℤ) * (m0 : ℤ) = 4 * ((n0 : ℤ) * (m0 : ℤ)) by ring]; omega
      by_cases hnm : n0 % 2 = 0 ∨ m0 % 2 = 0
      · have ⟨t, ht⟩ : 2 ∣ n0 * m0 := hnm.elim
          (fun h => dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _)
          (fun h => dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _)
        have hmod8 : (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) % 8 = 1 := by
          have : 4 * (n0 : ℤ) * (m0 : ℤ) = 8 * (t : ℤ) := by
            rw [mul_assoc, ← Nat.cast_mul, ht]; push_cast; ring
          omega
        simp only [hodd, hmod8, true_or, ↓reduceIte, Nat.dvd_iff_mod_eq_zero,
          Int.dvd_iff_emod_eq_zero]; split_ifs <;> omega
      · have hmod8 : (r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ)) % 8 = 5 := by
          have ⟨a, ha⟩ : ∃ a : ℕ, n0 = 2 * a + 1 := ⟨n0 / 2, by omega⟩
          have ⟨b, hb⟩ : ∃ b : ℕ, m0 = 2 * b + 1 := ⟨m0 / 2, by omega⟩
          have : 4 * (n0 : ℤ) * (m0 : ℤ) = 8 * (2 * (a : ℤ) * (b : ℤ) + a + b) + 4 := by
            rw [ha, hb]; push_cast; ring
          omega
        simp only [hodd, hmod8, ↓reduceIte, Nat.dvd_iff_mod_eq_zero, Int.dvd_iff_emod_eq_zero]
        split_ifs <;> omega
  · rw [kroneckerPrime_odd_prime hp hp2]
    exact @card_quad_roots_proj1_odd p ⟨hp⟩ hp2 n0 r0 m0 hprim

private lemma dvd_D0_of_p2_dvd {p a c : ℕ} {b : ℤ} (hpos : IsPosDefHalfInt a b c)
    (ha : p ^ 2 ∣ a) (hb : (p : ℤ) ∣ b) : p ^ 2 ∣ halfIntDisc a b c := by
  obtain ⟨t, rfl⟩ := hb
  exact Int.natCast_dvd_natCast.mp (by
    push_cast; rw [halfIntDisc_cast hpos]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast ha) 4) _)
      ⟨t ^ 2, by ring⟩)

private lemma card_double_roots_proj1_mul_sq {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    {n0 m0 : ℕ} {r0 : ℤ} (hpos : IsPosDefHalfInt n0 r0 m0)
    (hprim : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0)) {C : ℕ → ℤ} (hC : IsJacobiIndex1Support C) :
    ((if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then (1 : ℤ) else 0) +
      ((univ.filter fun u : Fin p =>
        (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val).card : ℤ)) *
      C (halfIntDisc n0 r0 m0 / p ^ 2 * q ^ 2) =
      if p ^ 2 ∣ halfIntDisc n0 r0 m0 then C (halfIntDisc n0 r0 m0 / p ^ 2 * q ^ 2) else 0 := by
  set D0 := halfIntDisc n0 r0 m0; have hD0 := halfIntDisc_cast hpos
  by_cases hD0_div : p ^ 2 ∣ D0
  · simp only [hD0_div, ↓reduceIte]
    have hD0_p : (p : ℤ) ∣ (D0 : ℤ) := by
      exact_mod_cast dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hD0_div
    have hroots := card_quad_roots_proj1 hp n0 r0 m0 hprim
    rw [kroneckerPrime_eq_zero_of_dvd hp (by
      rw [show r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) = -(D0 : ℤ) by linarith [hD0]]
      exact dvd_neg.mpr hD0_p), add_zero] at hroots
    have hsub : (univ.filter fun u : Fin p =>
        (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val) ⊆
        (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val) := fun u hu => by
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hu.1
    by_cases hC0 : C (D0 / p ^ 2 * q ^ 2) = 0
    · simp [hC0]
    · have hlift : ∀ (a b : ℕ) (c : ℤ), (D0 : ℤ) = 4 * (a : ℤ) * (b : ℤ) - c ^ 2 →
          ¬ (p ∣ a ∧ (p : ℤ) ∣ c ∧ p ∣ b) → p ∣ a → p ^ 2 ∣ a ∧ (p : ℤ) ∣ c := by
        intro a b c hab hpr hpa
        have hc_p : (p : ℤ) ∣ c := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow (by
          rw [← Int.natCast_dvd_natCast]; push_cast; rw [sq_abs]
          rw [show c ^ 2 = 4 * (a : ℤ) * (b : ℤ) - (D0 : ℤ) by linarith]
          exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hpa) 4) _)
            hD0_p))
        refine ⟨?_, hc_p⟩; have hb_nd : ¬ p ∣ b := fun hpb => hpr ⟨hpa, hc_p, hpb⟩
        obtain ⟨c', rfl⟩ := hc_p; obtain ⟨D', hD'⟩ := hD0_div
        have hD'z : 4 * (a : ℤ) * (b : ℤ) = (p : ℤ) ^ 2 * ((D' : ℤ) + c' ^ 2) := by
          have : (D0 : ℤ) = (p : ℤ) ^ 2 * (D' : ℤ) := by exact_mod_cast hD'
          linarith [hab]
        by_cases hp2 : p = 2
        · subst hp2
          have hq8 : ((q ^ 2 : ℕ) : ℤ) % 8 = 1 := by push_cast; exact odd_sq_mod8 (q : ℤ) (by omega)
          have hq4 : q ^ 2 % 4 = 1 := by omega
          have hD'eq : D' = D0 / 2 ^ 2 := by rw [hD', Nat.mul_div_cancel_left _ (by decide)]
          have hD'mod : D' % 4 = 0 ∨ D' % 4 = 3 := by
            by_contra hbad
            have : (D' * q ^ 2) % 4 = D' % 4 := by rw [Nat.mul_mod, hq4, mul_one, Nat.mod_mod]
            have : D' = 0 → D' * q ^ 2 = 0 := fun h0 => by rw [h0, zero_mul]
            exact hC0 (hC _ (by rw [← hD'eq]; omega))
          have := sq_mod_four c'; have : (a : ℤ) * (b : ℤ) = (D' : ℤ) + c' ^ 2 := by
            push_cast at hD'z; linarith
          have : ((a : ℤ) * (b : ℤ)) % 2 = 0 := by
            obtain ⟨t, rfl⟩ := hpa; push_cast; rw [mul_assoc]; omega
          have : (a * b) % 4 = 0 := by
            have : ((a * b : ℕ) : ℤ) % 4 = 0 := by push_cast; omega
            omega
          have hmul4 := Nat.mul_mod a b 4
          exact Nat.dvd_of_mod_eq_zero (by
            rcases (show a % 4 = 0 ∨ a % 4 = 2 by omega) with h0 | h2
            · exact h0
            · rcases (show b % 4 = 1 ∨ b % 4 = 3 by omega) with hb1 | hb1 <;>
                (rw [h2, hb1] at hmul4; omega))
        · exact (Nat.Coprime.pow_left 2 (Nat.Coprime.mul_right
            (hp.coprime_iff_not_dvd.mpr fun h4 => hp2 (le_antisymm (Nat.le_of_dvd (by decide)
              (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h4))) hp.two_le))
            (hp.coprime_iff_not_dvd.mpr hb_nd))).dvd_of_dvd_mul_left
            (Int.natCast_dvd_natCast.mp ⟨(D' : ℤ) + c' ^ 2, by push_cast; linarith⟩)
      have huniq : (if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then (1 : ℤ) else 0) +
          ((univ.filter fun u : Fin p =>
            (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val).card : ℤ) = 1 := by
        by_cases hm_p : p ∣ m0
        · have hlm := hlift m0 n0 r0 (by rw [hD0]; ring) (fun ⟨a, b, c⟩ => hprim ⟨c, b, a⟩) hm_p
          have hf0 : (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val).card = 0 := by
            dsimp only [shearZ]; simp only [hm_p, ↓reduceIte] at hroots; omega
          simp [hlm.1, hlm.2, Nat.eq_zero_of_le_zero (hf0 ▸ card_le_card hsub)]
        · have h1 : (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val).card = 1 := by
            dsimp only [shearZ]; simp only [hm_p, ↓reduceIte, zero_add] at hroots; omega
          have heq_f : (univ.filter fun u : Fin p =>
              (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val) =
              (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val) := by
            refine Subset.antisymm hsub fun u hu => ?_
            simp only [mem_filter, mem_univ, true_and] at hu ⊢
            have hnu : ((shearZ n0 r0 m0 u.val).toNat : ℤ) = shearZ n0 r0 m0 u.val :=
              Int.toNat_of_nonneg (le_of_lt (shear_num_pos hpos (u.val : ℤ)))
            have hlu := hlift (shearZ n0 r0 m0 u.val).toNat m0 (shearR r0 m0 u.val)
              (by rw [hnu, hD0]; ring) (fun ⟨_, _, hm'⟩ => hm_p hm')
              (Int.natCast_dvd_natCast.mp (by rw [hnu]; exact hu))
            exact ⟨by rw [← hnu]; exact_mod_cast hlu.1, hlu.2⟩
          simp [show ¬ (p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0) from
            fun h => hm_p (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h.1), heq_f, h1]
      rw [huniq, one_mul]
  · simp only [hD0_div, ↓reduceIte]
    have hinf : ¬ (p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0) := fun ⟨h1, h2⟩ => hD0_div (by
      dsimp only [D0]; rw [← halfIntDisc_swap n0 m0 r0]
      exact dvd_D0_of_p2_dvd (isPosDefHalfInt_swap hpos) h1 h2)
    have hemp : (univ.filter fun u : Fin p =>
        (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val) = ∅ := by
      ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; obtain ⟨hpu, hdu, _⟩ := shear_invariants hpos (u.val : ℤ)
      have hnu : ((shearZ n0 r0 m0 u.val).toNat : ℤ) = shearZ n0 r0 m0 u.val :=
        Int.toNat_of_nonneg (le_of_lt (shear_num_pos hpos (u.val : ℤ)))
      exact hD0_div (by
        dsimp only [D0]; rw [← hdu]
        exact dvd_D0_of_p2_dvd hpu (Int.natCast_dvd_natCast.mp (by push_cast; rwa [hnu])) h2)
    simp [hinf, hemp]

/-- Double-root lifting count on $\mathbb{P}^{1}(\mathbb{F}_{p})$ weighted by $C$. -/
theorem card_double_roots_proj1 {p : ℕ} (hp : p.Prime) {n0 m0 : ℕ} {r0 : ℤ}
    (hpos : IsPosDefHalfInt n0 r0 m0) (hprim : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0))
    {C : ℕ → ℤ} (hC : IsJacobiIndex1Support C) :
    ((if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then (1 : ℤ) else 0) +
      ((univ.filter fun u : Fin p =>
        (p ^ 2 : ℤ) ∣ (n0 : ℤ) + (u.val : ℤ) * r0 + (u.val : ℤ) ^ 2 * (m0 : ℤ) ∧
        (p : ℤ) ∣ r0 + 2 * (u.val : ℤ) * (m0 : ℤ)).card : ℤ)) *
      C (halfIntDisc n0 r0 m0 / p ^ 2) =
      if p ^ 2 ∣ halfIntDisc n0 r0 m0 then C (halfIntDisc n0 r0 m0 / p ^ 2) else 0 := by
  simpa using card_double_roots_proj1_mul_sq (q := 1) hp (by simp [hp.ne_one]) hpos hprim hC

/-- Eichler–Zagier index-$1$ Jacobi Hecke operator $T_{J}(p)$ on $C(D)$. -/
@[expose] noncomputable def eichlerZagierTp (p k : ℕ) (C : ℕ → ℤ) (D : ℕ) : ℤ :=
  if D = 0 ∨ D % 4 = 1 ∨ D % 4 = 2 then 0
  else C (p ^ 2 * D) + (p : ℤ) ^ (k - 2) * kroneckerPrime p (-(D : ℤ)) * C D +
    if p ^ 2 ∣ D then (p : ℤ) ^ (2 * k - 3) * C (D / p ^ 2) else 0

theorem eichlerZagierTp_support (p k : ℕ) (C : ℕ → ℤ) :
    IsJacobiIndex1Support (eichlerZagierTp p k C) := fun D hD => by simp [eichlerZagierTp, hD]

/-! ### Section 3: Andrianov Hecke Operators $T(p)$, $T_{1}(p^{2})$ and Maass–Gritsenko
Equivariance -/

/-- Andrianov Hecke operator $T(p)$ on weight-$k$ genus-$2$ Fourier coefficients $a(n, r, m)$. -/
@[expose] def andrianovTp (p k : ℕ) (a : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (r : ℤ) (m : ℕ) : ℤ :=
  a (p * n) ((p : ℤ) * r) (p * m) +
  (p : ℤ) ^ (k - 2) *
    ((if p ∣ m then a (p * n) r (m / p) else 0) +
      ∑ u : Fin p,
        let num : ℤ := (n : ℤ) + (u.val : ℤ) * r + (u.val : ℤ) ^ 2 * (m : ℤ)
        if (p : ℤ) ∣ num then
          a (num / (p : ℤ)).toNat (r + 2 * (u.val : ℤ) * (m : ℤ)) (p * m)
        else 0) +
  if p ∣ n ∧ (p : ℤ) ∣ r ∧ p ∣ m then
    (p : ℤ) ^ (2 * k - 3) * a (n / p) (r / (p : ℤ)) (m / p)
  else 0

/-- Andrianov Hecke operator $T_{1}(p^{2})$ on weight-$k$ genus-$2$ coefficients $a(n, r, m)$. -/
@[expose] def andrianovT1p2 (p k : ℕ) (a : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (r : ℤ) (m : ℕ) : ℤ :=
  let s_c : ℤ := a m ((p : ℤ) * r) (p ^ 2 * n) +
    ∑ u : Fin p,
      let num : ℤ := (n : ℤ) + (u.val : ℤ) * r + (u.val : ℤ) ^ 2 * (m : ℤ)
      a num.toNat ((p : ℤ) * (r + 2 * (u.val : ℤ) * (m : ℤ))) (p ^ 2 * m)
  let cnt : ℤ := (if p ∣ n then (1 : ℤ) else 0) +
    ((univ.filter fun u : Fin p =>
      (p : ℤ) ∣ (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ)).card : ℤ)
  let s_b : ℤ := ((p : ℤ) * cnt - ((p : ℤ) + 1)) * a n r m
  let s_a : ℤ :=
    (if p ^ 2 ∣ m ∧ (p : ℤ) ∣ r then a (m / p ^ 2) (r / (p : ℤ)) n else 0) +
    ∑ u : Fin p,
      let num : ℤ := (n : ℤ) + (u.val : ℤ) * r + (u.val : ℤ) ^ 2 * (m : ℤ)
      let ru : ℤ := r + 2 * (u.val : ℤ) * (m : ℤ)
      if (p ^ 2 : ℤ) ∣ num ∧ (p : ℤ) ∣ ru then
        a (num / (p ^ 2 : ℤ)).toNat (ru / (p : ℤ)) m
      else 0
  (p : ℤ) ^ (k - 3) * s_c + (p : ℤ) ^ (2 * k - 6) * s_b + (p : ℤ) ^ (3 * k - 6) * s_a

private lemma isCoprime_dvd_mul_left_iff {a b c : ℤ} (h : IsCoprime a b) :
    a ∣ b * c ↔ a ∣ c := ⟨h.dvd_of_dvd_mul_left, fun hc => dvd_mul_of_dvd_right hc b⟩

private lemma not_dvd_div_of_mem {p g0 d0 : ℕ} (hcop : ¬ p ∣ g0) (hd0 : d0 ∈ g0.divisors) :
    ¬ p ∣ g0 / d0 := fun h => hcop (dvd_trans h (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd0)))

private lemma sum_lincomb3 {s : Finset ℕ} {w : ℕ → ℤ} (a b c : ℤ) (f g h : ℕ → ℤ) :
    a * (∑ d ∈ s, w d * f d) + b * (∑ d ∈ s, w d * g d) + c * (∑ d ∈ s, w d * h d) =
      ∑ d ∈ s, w d * (a * f d + b * g d + c * h d) := by
  simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

private lemma sum_divisors_mul_prime_pow {p v g0 : ℕ} (hp : p.Prime) (hcop : ¬ p ∣ g0)
    (hg0 : 0 < g0) (f : ℕ → ℤ) :
    ∑ d ∈ (p ^ v * g0).divisors, f d =
      ∑ d0 ∈ g0.divisors, ∑ j ∈ range (v + 1), f (p ^ j * d0) := by
  symm; rw [← sum_product']
  refine sum_bij (fun (x : ℕ × ℕ) _ => p ^ x.2 * x.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d0, j⟩ hx; simp only [mem_product, Nat.mem_divisors, mem_range] at hx ⊢
    exact ⟨mul_dvd_mul (pow_dvd_pow p (Nat.lt_succ_iff.mp hx.2)) hx.1.1,
      Nat.ne_of_gt (Nat.mul_pos (pow_pos hp.pos v) hg0)⟩
  · rintro ⟨d1, j1⟩ hx1 ⟨d2, j2⟩ hx2 heq
    simp only [mem_product, Nat.mem_divisors, mem_range] at hx1 hx2; dsimp only at heq
    have hc1 := ((hp.coprime_iff_not_dvd.mpr fun h => hcop (dvd_trans h hx2.1.1)).pow_left j1).symm
    have hc2 := ((hp.coprime_iff_not_dvd.mpr fun h => hcop (dvd_trans h hx1.1.1)).pow_left j2).symm
    have hd : d1 = d2 := Nat.dvd_antisymm
      (hc2.dvd_of_dvd_mul_left ⟨p ^ j1, by rw [← heq, mul_comm]⟩)
      (hc1.dvd_of_dvd_mul_left ⟨p ^ j2, by rw [heq, mul_comm]⟩)
    subst hd; exact Prod.ext rfl (Nat.pow_right_injective hp.two_le
      (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hx1.1.1 hg0) heq))
  · intro d hd; simp only [Nat.mem_divisors] at hd; set j := d.factorization p
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.mul_pos (pow_pos hp.pos v) hg0)
    obtain ⟨d0, hd0⟩ := Nat.ordProj_dvd d p
    have hnd0 : ¬ p ∣ d0 := fun ⟨t, ht⟩ => by
      have := (hp.pow_dvd_iff_le_factorization (k := j + 1) (Nat.ne_of_gt hdpos)).mp
        ⟨t, by rw [hd0, ht, pow_succ]; ring⟩; omega
    have hjv : j ≤ v := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (((hp.coprime_iff_not_dvd.mpr hcop).pow_left j).dvd_of_dvd_mul_right
        (dvd_trans ⟨d0, hd0⟩ hd.1))
    have hd0_dvd : d0 ∣ g0 :=
      ((hp.coprime_iff_not_dvd.mpr hnd0).pow_left v).symm.dvd_of_dvd_mul_left
        (dvd_trans ⟨p ^ j, by rw [hd0, mul_comm]⟩ hd.1)
    exact ⟨(d0, j), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd0_dvd, Nat.ne_of_gt hg0⟩,
      mem_range.mpr (Nat.lt_succ_of_le hjv)⟩, hd0.symm⟩

private def gritP (p k : ℕ) (C : ℕ → ℤ) (v D : ℕ) : ℤ :=
  ∑ j ∈ range (v + 1), (p : ℤ) ^ (j * (k - 1)) * C (p ^ (2 * (v - j)) * D)

private lemma gritP_zero (p k : ℕ) (C : ℕ → ℤ) (D : ℕ) : gritP p k C 0 D = C D := by simp [gritP]

private lemma gritP_succ (p k : ℕ) (C : ℕ → ℤ) (v D : ℕ) :
    gritP p k C (v + 1) D =
      gritP p k C v (p ^ 2 * D) + (p : ℤ) ^ ((v + 1) * (k - 1)) * C D := by
  unfold gritP; rw [sum_range_succ]; simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
  congr 1; refine sum_congr rfl fun j hj => ?_
  have hjv : j ≤ v := Nat.lt_succ_iff.mp (mem_range.mp hj)
  congr 2; rw [show p ^ (2 * (v + 1 - j)) * D = p ^ (2 * (v - j)) * (p ^ 2 * D) by
    rw [← mul_assoc, ← pow_add]; congr 2; omega]

private lemma gritP_linear (p k : ℕ) (a b : ℤ) (C₁ C₂ : ℕ → ℤ) (v D : ℕ) :
    gritP p k (fun x => a * C₁ x + b * C₂ x) v D =
      a * gritP p k C₁ v D + b * gritP p k C₂ v D := by
  unfold gritP; rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private lemma gritsenkoLift_eq_sum_gritP {p k v g0 D0 : ℕ} {C : ℕ → ℤ} (hp : p.Prime)
    {n m : ℕ} {r : ℤ} (hpos : IsPosDefHalfInt n r m)
    (hcont : halfIntContent n r m = p ^ v * g0) (hcop : ¬ p ∣ g0) (hg0 : 0 < g0)
    (hdisc : halfIntDisc n r m = (p ^ v * g0) ^ 2 * D0) :
    gritsenkoLift k C n r m =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) * gritP p k C v (D0 * (g0 / d0) ^ 2) := by
  rw [gritsenkoLift_of_posDef hpos, hcont, sum_divisors_mul_prime_pow hp hcop hg0]
  refine sum_congr rfl fun d0 hd0 => ?_
  have hd0_dvd := Nat.dvd_of_mem_divisors hd0; have hd0_pos := Nat.pos_of_mem_divisors hd0
  rw [gritP, mul_sum]; refine sum_congr rfl fun j hj => ?_
  have hjv : j ≤ v := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hcast : ((p ^ j * d0 : ℕ) : ℤ) ^ (k - 1) =
      (d0 : ℤ) ^ (k - 1) * (p : ℤ) ^ (j * (k - 1)) := by
    push_cast; rw [mul_pow, ← pow_mul, mul_comm]
  have hmul : (p ^ v * g0) ^ 2 * D0 =
      (p ^ j * d0) ^ 2 * (p ^ (2 * (v - j)) * (D0 * (g0 / d0) ^ 2)) := by
    have hpv : p ^ v = p ^ j * p ^ (v - j) := by rw [← pow_add, Nat.add_sub_of_le hjv]
    have hg0' : g0 = d0 * (g0 / d0) := (Nat.mul_div_cancel' hd0_dvd).symm
    calc (p ^ v * g0) ^ 2 * D0
        = (p ^ j * p ^ (v - j) * (d0 * (g0 / d0))) ^ 2 * D0 := by rw [← hpv, ← hg0']
      _ = (p ^ j * d0) ^ 2 * ((p ^ (v - j)) ^ 2 * (D0 * (g0 / d0) ^ 2)) := by ring
      _ = _ := by rw [← pow_mul, mul_comm (v - j) 2]
  rw [hcast, hdisc, hmul,
    Nat.mul_div_cancel_left _ (sq_pos_of_pos (Nat.mul_pos (pow_pos hp.pos j) hd0_pos))]; ring

private lemma halfIntContent_mul_left (c n m : ℕ) (r : ℤ) :
    halfIntContent (c * n) ((c : ℤ) * r) (c * m) = c * halfIntContent n r m := by
  unfold halfIntContent
  rw [Int.natAbs_mul, Int.natAbs_natCast, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]

private lemma isPosDefHalfInt_mul_left {c n m : ℕ} {r : ℤ} (hc : 0 < c)
    (h : IsPosDefHalfInt n r m) : IsPosDefHalfInt (c * n) ((c : ℤ) * r) (c * m) := by
  refine ⟨Nat.mul_pos hc h.1, Nat.mul_pos hc h.2.1, ?_⟩
  have := mul_lt_mul_of_pos_left h.2.2 (sq_pos_of_pos (by exact_mod_cast hc : (0 : ℤ) < c))
  push_cast; linarith

private lemma halfIntDisc_mul_left {c n m : ℕ} {r : ℤ} (hc : 0 < c) (h : IsPosDefHalfInt n r m) :
    halfIntDisc (c * n) ((c : ℤ) * r) (c * m) = c ^ 2 * halfIntDisc n r m :=
  Int.natCast_inj.mp (by
    rw [halfIntDisc_cast (isPosDefHalfInt_mul_left hc h)]; push_cast; rw [halfIntDisc_cast h]; ring)

private lemma disc_mul_sq_good {D0 s : ℕ} (hD0 : 0 < D0) (hmod : D0 % 4 = 0 ∨ D0 % 4 = 3)
    (hs : 0 < s) : ¬ (D0 * s ^ 2 = 0 ∨ D0 * s ^ 2 % 4 = 1 ∨ D0 * s ^ 2 % 4 = 2) := by
  have := Nat.mul_pos hD0 (sq_pos_of_pos hs)
  have hs2 : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    have : ((s ^ 2 : ℕ) : ℤ) % 4 = 0 ∨ ((s ^ 2 : ℕ) : ℤ) % 4 = 1 := by
      push_cast; exact sq_mod_four (s : ℤ)
    omega
  have hm := Nat.mul_mod D0 (s ^ 2) 4
  rcases hmod with h0 | h0 <;> rcases hs2 with s0 | s0 <;> (rw [h0, s0] at hm; omega)

private lemma eichlerZagierTp_mul_sq_zero {p k D0 q : ℕ} {C : ℕ → ℤ} (hp : p.Prime)
    (hD0 : 0 < D0) (hmod : D0 % 4 = 0 ∨ D0 % 4 = 3) (hq : ¬ p ∣ q) :
    eichlerZagierTp p k C (D0 * q ^ 2) = C (p ^ 2 * (D0 * q ^ 2)) +
      (p : ℤ) ^ (k - 2) * kroneckerPrime p (-(D0 : ℤ)) * C (D0 * q ^ 2) +
      (p : ℤ) ^ (2 * k - 3) * if p ^ 2 ∣ D0 then C (D0 / p ^ 2 * q ^ 2) else 0 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h => hq (h ▸ dvd_zero p)
  unfold eichlerZagierTp; simp only [disc_mul_sq_good hD0 hmod hqpos, ↓reduceIte]
  have hkr : kroneckerPrime p (-(D0 * q ^ 2 : ℕ)) = kroneckerPrime p (-(D0 : ℤ)) := by
    rw [show -((D0 * q ^ 2 : ℕ) : ℤ) = -(D0 : ℤ) * (q : ℤ) ^ 2 by push_cast; ring]
    exact kroneckerPrime_mul_sq_coprime hp hq (-(D0 : ℤ))
  have hdvd : p ^ 2 ∣ D0 * q ^ 2 ↔ p ^ 2 ∣ D0 :=
    ((hp.coprime_iff_not_dvd.mpr hq).pow 2 2).dvd_mul_right
  rw [hkr]; by_cases h : p ^ 2 ∣ D0
  · simp [hdvd.mpr h, h, Nat.div_mul_right_comm h]
  · simp [mt hdvd.mp h, h]

private lemma gritP_eichlerZagierTp_succ {p k v D0 q : ℕ} {C : ℕ → ℤ} (hp : p.Prime)
    (hD0 : 0 < D0) (hmod : D0 % 4 = 0 ∨ D0 % 4 = 3) (hq : ¬ p ∣ q) :
    gritP p k (eichlerZagierTp p k C) (v + 1) (D0 * q ^ 2) =
      gritP p k C (v + 1) (p ^ 2 * (D0 * q ^ 2)) +
      (p : ℤ) ^ ((v + 1) * (k - 1)) * (p : ℤ) ^ (k - 2) *
        kroneckerPrime p (-(D0 : ℤ)) * C (D0 * q ^ 2) +
      (p : ℤ) ^ (2 * k - 3) * gritP p k C v (D0 * q ^ 2) +
      (p : ℤ) ^ ((v + 1) * (k - 1)) * (p : ℤ) ^ (2 * k - 3) *
        if p ^ 2 ∣ D0 then C (D0 / p ^ 2 * q ^ 2) else 0 := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h => hq (h ▸ dvd_zero p)
  have hez_pos : ∀ t : ℕ, eichlerZagierTp p k C (p ^ (2 * (t + 1)) * (D0 * q ^ 2)) =
      C (p ^ (2 * (t + 1)) * (p ^ 2 * (D0 * q ^ 2))) +
      (p : ℤ) ^ (2 * k - 3) * C (p ^ (2 * t) * (D0 * q ^ 2)) := fun t => by
    have hgood : ¬ (p ^ (2 * (t + 1)) * (D0 * q ^ 2) = 0 ∨
        p ^ (2 * (t + 1)) * (D0 * q ^ 2) % 4 = 1 ∨ p ^ (2 * (t + 1)) * (D0 * q ^ 2) % 4 = 2) := by
      rw [show p ^ (2 * (t + 1)) * (D0 * q ^ 2) = D0 * (p ^ (t + 1) * q) ^ 2 by
        rw [mul_pow, ← pow_mul, mul_comm (t + 1) 2]; ring]
      exact disc_mul_sq_good hD0 hmod (Nat.mul_pos (pow_pos hp.pos _) hqpos)
    have hkr0 : kroneckerPrime p (-(p ^ (2 * (t + 1)) * (D0 * q ^ 2) : ℕ)) = 0 :=
      kroneckerPrime_eq_zero_of_dvd hp (dvd_neg.mpr
        (by exact_mod_cast dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _))
    have hpow2 : p ^ (2 * (t + 1)) * (D0 * q ^ 2) = p ^ 2 * (p ^ (2 * t) * (D0 * q ^ 2)) := by
      rw [show p ^ (2 * (t + 1)) = p ^ 2 * p ^ (2 * t) by rw [← pow_add]; congr 1; omega,
        mul_assoc]
    have hd2 : p ^ 2 ∣ p ^ (2 * (t + 1)) * (D0 * q ^ 2) := ⟨_, hpow2⟩
    unfold eichlerZagierTp; simp only [hgood, hkr0, mul_zero, zero_mul, add_zero, hd2, ↓reduceIte]
    rw [show p ^ 2 * (p ^ (2 * (t + 1)) * (D0 * q ^ 2)) =
        p ^ (2 * (t + 1)) * (p ^ 2 * (D0 * q ^ 2)) by ring,
      hpow2, Nat.mul_div_cancel_left _ (sq_pos_of_pos hp.pos)]
  have hsum : ∑ j ∈ range (v + 1), (p : ℤ) ^ (j * (k - 1)) *
        eichlerZagierTp p k C (p ^ (2 * (v + 1 - j)) * (D0 * q ^ 2)) =
      (∑ j ∈ range (v + 1), (p : ℤ) ^ (j * (k - 1)) *
        C (p ^ (2 * (v + 1 - j)) * (p ^ 2 * (D0 * q ^ 2)))) +
      (p : ℤ) ^ (2 * k - 3) * gritP p k C v (D0 * q ^ 2) := by
    rw [gritP, mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun j hj => ?_
    have hjv : j ≤ v := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show v + 1 - j = v - j + 1 by omega, hez_pos]; ring
  have hsplit : ∀ (f : ℕ → ℤ) (E : ℕ), gritP p k f (v + 1) E =
      (∑ j ∈ range (v + 1), (p : ℤ) ^ (j * (k - 1)) * f (p ^ (2 * (v + 1 - j)) * E)) +
      (p : ℤ) ^ ((v + 1) * (k - 1)) * f E := fun _ _ => by
    unfold gritP; rw [sum_range_succ]; simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
  rw [hsplit, hsplit, hsum, eichlerZagierTp_mul_sq_zero hp hD0 hmod hq]; ring

private lemma halfInt_primitive_factor {p : ℕ} (hp : p.Prime) {n m : ℕ} {r : ℤ}
    (hpos : IsPosDefHalfInt n r m) :
    ∃ (v g0 n0 m0 : ℕ) (r0 : ℤ), ¬ p ∣ g0 ∧ 0 < g0 ∧
      n = p ^ v * g0 * n0 ∧ r = ((p ^ v * g0 : ℕ) : ℤ) * r0 ∧ m = p ^ v * g0 * m0 ∧
      IsPosDefHalfInt n0 r0 m0 ∧ halfIntContent n0 r0 m0 = 1 ∧ halfIntContent n r m = p ^ v * g0 ∧
      halfIntDisc n r m = (p ^ v * g0) ^ 2 * halfIntDisc n0 r0 m0 := by
  set g := halfIntContent n r m; have hgpos : 0 < g := halfIntContent_pos hpos
  set v := g.factorization p; set g0 := g / p ^ v
  have hg_eq : g = p ^ v * g0 := (Nat.mul_div_cancel' (Nat.ordProj_dvd g p)).symm
  have hg0 : 0 < g0 := Nat.pos_of_ne_zero fun h0 =>
    Nat.ne_of_gt hgpos (by rw [hg_eq, h0, mul_zero])
  have hcop : ¬ p ∣ g0 := fun ⟨t, ht⟩ => by
    have := (hp.pow_dvd_iff_le_factorization (k := v + 1) (Nat.ne_of_gt hgpos)).mp
      ⟨t, by rw [hg_eq, ht, pow_succ]; ring⟩; omega
  obtain ⟨n0, hn⟩ : g ∣ n := Nat.gcd_dvd_left _ _
  obtain ⟨m0, hm⟩ : g ∣ m := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  obtain ⟨r0, hr⟩ : (g : ℤ) ∣ r := Int.natCast_dvd.mpr
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hpos0 : IsPosDefHalfInt n0 r0 m0 := by
    have hg2 : (0 : ℤ) < (g : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hgpos)
    have h2 := hpos.2.2; rw [hn, hr, hm] at h2; push_cast at h2
    exact ⟨by nlinarith [hpos.1], by nlinarith [hpos.2.1], by nlinarith [hg2, h2]⟩
  have hc0 : halfIntContent n0 r0 m0 = 1 := Nat.eq_of_mul_eq_mul_left hgpos
    (by rw [← halfIntContent_mul_left, ← hn, ← hr, ← hm, mul_one])
  exact ⟨v, g0, n0, m0, r0, hcop, hg0, by rw [hn, hg_eq], by rw [hr, hg_eq], by rw [hm, hg_eq],
    hpos0, hc0, hg_eq, by rw [hn, hr, hm, halfIntDisc_mul_left hgpos hpos0, hg_eq]⟩

private lemma content_scaled_quad_p {p a c : ℕ} {b : ℤ} (hp : p.Prime)
    (hprim : halfIntContent a b c = 1) :
    halfIntContent a ((p : ℤ) * b) (p ^ 2 * c) =
      if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then p ^ 2 else if p ∣ a then p else 1 := by
  set h := halfIntContent a ((p : ℤ) * b) (p ^ 2 * c)
  have hdvd : ∀ d : ℕ, d ∣ h ↔ d ∣ a ∧ (d : ℤ) ∣ (p : ℤ) * b ∧ d ∣ p ^ 2 * c := fun d => by
    simp only [h, halfIntContent, Nat.dvd_gcd_iff, Int.natCast_dvd]
  have hp2_dvd : h ∣ p ^ 2 := by
    obtain ⟨ha, hb, hc⟩ := (hdvd h).mp dvd_rfl
    have hall : h ∣ halfIntContent (p ^ 2 * a) (((p ^ 2 : ℕ) : ℤ) * b) (p ^ 2 * c) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right ha _) (Nat.dvd_gcd (Int.natCast_dvd.mp (by
        rw [show ((p ^ 2 : ℕ) : ℤ) * b = (p : ℤ) * ((p : ℤ) * b) by push_cast; ring]
        exact dvd_mul_of_dvd_right hb _)) hc)
    rwa [halfIntContent_mul_left, hprim, mul_one] at hall
  have h2_iff : p ^ 2 ∣ h ↔ p ^ 2 ∣ a ∧ (p : ℤ) ∣ b := by
    rw [hdvd]; refine ⟨fun ⟨ha, ⟨t, ht⟩, _⟩ => ⟨ha, ⟨t, mul_left_cancel₀
      (Int.natCast_ne_zero.mpr hp.ne_zero) (by push_cast at ht; linear_combination ht)⟩⟩,
      fun ⟨ha, ⟨t, ht⟩⟩ => ⟨ha, ⟨t, by push_cast; rw [ht]; ring⟩, dvd_mul_right _ _⟩⟩
  have h1_iff : p ∣ h ↔ p ∣ a := by
    rw [hdvd]; exact ⟨fun ⟨ha, _, _⟩ => ha, fun ha => ⟨ha, dvd_mul_right _ _,
      dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _⟩⟩
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow hp).mp hp2_dvd
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl | rfl | rfl
  · have hnp : ¬ p ∣ 1 := fun h1 => hp.ne_one (Nat.dvd_one.mp h1)
    rw [pow_zero] at heq; rw [heq]
    simp [mt h2_iff.mpr (heq ▸ fun h1 => hnp (dvd_trans (dvd_pow_self p (by decide)) h1)),
      mt h1_iff.mpr (heq ▸ hnp)]
  · have hnp2 : ¬ p ^ 2 ∣ p := fun h1 => by have := Nat.le_of_dvd hp.pos h1; nlinarith [hp.two_le]
    rw [pow_one] at heq; rw [heq]; simp [mt h2_iff.mpr (heq ▸ hnp2), h1_iff.mp (heq ▸ dvd_rfl)]
  · rw [heq]; simp [h2_iff.mp (heq ▸ dvd_rfl)]

private lemma content_div_p {p a c : ℕ} {b : ℤ} (hp : p.Prime)
    (hprim : halfIntContent a b c = 1) (ha : p ∣ a) :
    halfIntContent (a / p) b (p * c) = if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then p else 1 := by
  set h := halfIntContent (a / p) b (p * c)
  have hdvd : ∀ d : ℕ, d ∣ h ↔ d ∣ a / p ∧ (d : ℤ) ∣ b ∧ d ∣ p * c := fun d => by
    simp only [h, halfIntContent, Nat.dvd_gcd_iff, Int.natCast_dvd]
  have hp_dvd : h ∣ p := by
    obtain ⟨h1, h2, h3⟩ := (hdvd h).mp dvd_rfl
    have hall : h ∣ halfIntContent (p * a) ((p : ℤ) * b) (p * c) :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_trans h1 (Nat.div_dvd_of_dvd ha)) _)
        (Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_mul_of_dvd_right h2 _)) h3)
    rwa [halfIntContent_mul_left, hprim, mul_one] at hall
  have h1_iff : p ∣ h ↔ p ^ 2 ∣ a ∧ (p : ℤ) ∣ b := by
    rw [hdvd]
    have hpa : p ∣ a / p ↔ p ^ 2 ∣ a := by
      obtain ⟨t, rfl⟩ := ha; rw [Nat.mul_div_cancel_left _ hp.pos, sq]
      exact (Nat.mul_dvd_mul_iff_left hp.pos).symm
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨hpa.mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hpa.mpr h1, h2, dvd_mul_right _ _⟩⟩
  rcases hp.eq_one_or_self_of_dvd h hp_dvd with heq | heq
  · rw [heq]; simp [mt h1_iff.mpr (heq ▸ fun h1 => hp.ne_one (Nat.dvd_one.mp h1))]
  · rw [heq]; simp [h1_iff.mp (heq ▸ dvd_rfl)]

private lemma sum_proj1_forms {p k g0 n0 m0 : ℕ} {r0 : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hpos : IsPosDefHalfInt n0 r0 m0) (hprim : halfIntContent n0 r0 m0 = 1)
    (hC : IsJacobiIndex1Support C) (F : ℕ → ℤ → ℕ → ℤ) (A B : ℕ → ℕ → ℤ) (E : ℕ → ℤ)
    (hF : ∀ a b c, IsPosDefHalfInt a b c → halfIntContent a b c = 1 →
      F a b c = ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (A d0 (halfIntDisc a b c) + (if p ∣ a then B d0 (halfIntDisc a b c) else 0) +
          if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
            E d0 * C (halfIntDisc a b c / p ^ 2 * (g0 / d0) ^ 2) else 0)) :
    F m0 r0 n0 + ∑ u : Fin p, F (shearZ n0 r0 m0 u.val).toNat (shearR r0 m0 u.val) m0 =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (((p : ℤ) + 1) * A d0 (halfIntDisc n0 r0 m0) +
          (1 + kroneckerPrime p (-(halfIntDisc n0 r0 m0 : ℤ))) * B d0 (halfIntDisc n0 r0 m0) +
          E d0 * if p ^ 2 ∣ halfIntDisc n0 r0 m0 then
            C (halfIntDisc n0 r0 m0 / p ^ 2 * (g0 / d0) ^ 2) else 0) := by
  set D0 := halfIntDisc n0 r0 m0
  have hprim_p : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0) := fun ⟨h1, h2, h3⟩ =>
    hp.ne_one (Nat.dvd_one.mp (hprim ▸ Nat.dvd_gcd h1 (Nat.dvd_gcd (Int.natCast_dvd.mp h2) h3)))
  have hT0 : F m0 r0 n0 = ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
      (A d0 D0 + (if p ∣ m0 then B d0 D0 else 0) +
        if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then E d0 * C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0) := by
    simpa only [halfIntDisc_swap n0 m0 r0] using
      hF m0 r0 n0 (isPosDefHalfInt_swap hpos) (by rw [halfIntContent_swap, hprim])
  have hTu : ∀ u : Fin p, F (shearZ n0 r0 m0 u.val).toNat (shearR r0 m0 u.val) m0 =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (A d0 D0 + (if (p : ℤ) ∣ shearZ n0 r0 m0 u.val then B d0 D0 else 0) +
          if (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val then
            E d0 * C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0) := fun u => by
    obtain ⟨hpu, hdu, hcu⟩ := shear_invariants hpos (u.val : ℤ)
    have hnu : ((shearZ n0 r0 m0 u.val).toNat : ℤ) = shearZ n0 r0 m0 u.val :=
      Int.toNat_of_nonneg (le_of_lt (shear_num_pos hpos (u.val : ℤ)))
    have h1 : p ∣ (shearZ n0 r0 m0 u.val).toNat ↔ (p : ℤ) ∣ shearZ n0 r0 m0 u.val := by
      rw [← Int.natCast_dvd_natCast, hnu]
    have h2 : p ^ 2 ∣ (shearZ n0 r0 m0 u.val).toNat ↔ (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val := by
      rw [← Int.natCast_dvd_natCast, hnu]; norm_cast
    simpa only [hdu, h1, h2] using hF _ _ _ hpu (hcu.trans hprim)
  rw [hT0, sum_congr rfl fun u _ => hTu u, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun d0 hd0 => ?_; rw [← mul_sum, ← mul_add]; congr 1
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite]
  have h1 := card_quad_roots_proj1 hp n0 r0 m0 hprim_p
  rw [show r0 ^ 2 - 4 * (n0 : ℤ) * (m0 : ℤ) = -(D0 : ℤ) by linarith [halfIntDisc_cast hpos]] at h1
  have h2 := card_double_roots_proj1_mul_sq hp (not_dvd_div_of_mem hcop hd0) hpos hprim_p hC
  have hs1 : (if p ∣ m0 then B d0 D0 else 0) +
      ((univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ n0 r0 m0 u.val).card : ℤ) * B d0 D0 =
      (1 + kroneckerPrime p (-(D0 : ℤ))) * B d0 D0 := by rw [← h1, add_mul]; split_ifs <;> ring
  have hs2 : (if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then E d0 * C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0) +
      ((univ.filter fun u : Fin p =>
        (p ^ 2 : ℤ) ∣ shearZ n0 r0 m0 u.val ∧ (p : ℤ) ∣ shearR r0 m0 u.val).card : ℤ) *
        (E d0 * C (D0 / p ^ 2 * (g0 / d0) ^ 2)) =
      E d0 * if p ^ 2 ∣ D0 then C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0 := by
    rw [← h2]; split_ifs <;> ring
  linear_combination hs1 + hs2

private lemma grit_term_scaled {p k v g0 a c : ℕ} {b : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt a b c)
    (hprim : halfIntContent a b c = 1) :
    gritsenkoLift k C (p ^ v * g0 * a) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b)
        (p ^ (v + 2) * g0 * c) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (gritP p k C v (p ^ 2 * (halfIntDisc a b c * (g0 / d0) ^ 2)) +
         (if p ∣ a then (p : ℤ) ^ ((v + 1) * (k - 1)) * C (halfIntDisc a b c * (g0 / d0) ^ 2)
          else 0) + if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
           (p : ℤ) ^ ((v + 2) * (k - 1)) * C (halfIntDisc a b c / p ^ 2 * (g0 / d0) ^ 2)
         else 0) := by
  set D0 := halfIntDisc a b c
  have hpos' : IsPosDefHalfInt (p ^ v * g0 * a) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b)
      (p ^ (v + 2) * g0 * c) := by
    refine ⟨Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos v) hg0) hpos.1,
      Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hg0) hpos.2.1, ?_⟩
    have := mul_lt_mul_of_pos_left hpos.2.2 (sq_pos_of_pos
      (by exact_mod_cast Nat.mul_pos (pow_pos hp.pos _) hg0 : (0 : ℤ) < (p ^ (v + 1) * g0 : ℕ)))
    rw [show 4 * ((p ^ v * g0 * a : ℕ) : ℤ) * ((p ^ (v + 2) * g0 * c : ℕ) : ℤ) =
        ((p ^ (v + 1) * g0 : ℕ) : ℤ) ^ 2 * (4 * (a : ℤ) * (c : ℤ)) by
      push_cast; rw [pow_succ, pow_add]; ring, mul_pow]; linarith
  have hdisc_raw : halfIntDisc (p ^ v * g0 * a) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b)
      (p ^ (v + 2) * g0 * c) = (p ^ (v + 1) * g0) ^ 2 * D0 := Int.natCast_inj.mp (by
    rw [halfIntDisc_cast hpos']; push_cast; rw [halfIntDisc_cast hpos, pow_succ, pow_add]; ring)
  have hcont_raw : halfIntContent (p ^ v * g0 * a) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b)
      (p ^ (v + 2) * g0 * c) = p ^ v * g0 * halfIntContent a ((p : ℤ) * b) (p ^ 2 * c) := by
    rw [show (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b) = ((p ^ v * g0 : ℕ) : ℤ) * ((p : ℤ) * b) by
        push_cast; rw [pow_succ]; ring,
      show p ^ (v + 2) * g0 * c = p ^ v * g0 * (p ^ 2 * c) by rw [pow_add]; ring,
      halfIntContent_mul_left]
  rw [content_scaled_quad_p hp hprim] at hcont_raw
  by_cases h2 : p ^ 2 ∣ a ∧ (p : ℤ) ∣ b
  · have h1 : p ∣ a := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h2.1
    have hD0_div : p ^ 2 ∣ D0 := dvd_D0_of_p2_dvd hpos h2.1 h2.2
    rw [gritsenkoLift_eq_sum_gritP (v := v + 2) (D0 := D0 / p ^ 2) hp hpos'
      (by simp only [h2, and_self, ↓reduceIte] at hcont_raw; rw [hcont_raw, pow_add]; ring) hcop hg0
      (by rw [hdisc_raw, show (p ^ (v + 2) * g0) ^ 2 * (D0 / p ^ 2) =
          (p ^ (v + 1) * g0) ^ 2 * (p ^ 2 * (D0 / p ^ 2)) by rw [pow_succ, pow_succ]; ring,
        Nat.mul_div_cancel' hD0_div])]
    exact sum_congr rfl fun d0 _ => by
      simp only [h1, h2, and_self, ↓reduceIte, gritP_succ,
        show p ^ 2 * (D0 / p ^ 2 * (g0 / d0) ^ 2) = D0 * (g0 / d0) ^ 2 by
          rw [← mul_assoc, Nat.mul_div_cancel' hD0_div]]
  · by_cases h1 : p ∣ a
    · rw [gritsenkoLift_eq_sum_gritP (v := v + 1) (D0 := D0) hp hpos'
        (by simp only [h2, h1, ↓reduceIte] at hcont_raw; rw [hcont_raw, pow_succ]; ring)
        hcop hg0 hdisc_raw]
      exact sum_congr rfl fun _ _ => by simp only [h1, h2, ↓reduceIte, add_zero, gritP_succ]
    · rw [gritsenkoLift_eq_sum_gritP (v := v) (D0 := p ^ 2 * D0) hp hpos'
        (by simp only [h2, h1, ↓reduceIte, mul_one] at hcont_raw; exact hcont_raw) hcop hg0
        (by rw [hdisc_raw, pow_succ]; ring)]
      exact sum_congr rfl fun _ _ => by simp only [h1, h2, ↓reduceIte, add_zero, mul_assoc]

private lemma grit_term_div_p {p k g0 a c : ℕ} {b : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt a b c)
    (hprim : halfIntContent a b c = 1) :
    (if p ∣ a then gritsenkoLift k C (g0 * (a / p)) ((g0 : ℤ) * b) (p * g0 * c) else 0) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (0 + (if p ∣ a then C (halfIntDisc a b c * (g0 / d0) ^ 2) else 0) +
         if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
           (p : ℤ) ^ (k - 1) * C (halfIntDisc a b c / p ^ 2 * (g0 / d0) ^ 2) else 0) := by
  set D0 := halfIntDisc a b c; by_cases ha : p ∣ a
  · simp only [ha, ↓reduceIte, zero_add]; obtain ⟨a', rfl⟩ := ha
    rw [Nat.mul_div_cancel_left a' hp.pos]
    have hpos' : IsPosDefHalfInt (g0 * a') ((g0 : ℤ) * b) (p * g0 * c) := by
      refine ⟨Nat.mul_pos hg0 (by nlinarith [hpos.1]),
        Nat.mul_pos (Nat.mul_pos hp.pos hg0) hpos.2.1, ?_⟩
      have := mul_lt_mul_of_pos_left hpos.2.2
        (sq_pos_of_pos (by exact_mod_cast hg0 : (0 : ℤ) < g0))
      rw [show 4 * ((g0 * a' : ℕ) : ℤ) * ((p * g0 * c : ℕ) : ℤ) =
          (g0 : ℤ) ^ 2 * (4 * ((p * a' : ℕ) : ℤ) * (c : ℤ)) by push_cast; ring, mul_pow]; linarith
    have hdisc_raw : halfIntDisc (g0 * a') ((g0 : ℤ) * b) (p * g0 * c) = g0 ^ 2 * D0 :=
      Int.natCast_inj.mp (by
        rw [halfIntDisc_cast hpos']; push_cast; rw [halfIntDisc_cast hpos]; push_cast; ring)
    have hcont_raw : halfIntContent (g0 * a') ((g0 : ℤ) * b) (p * g0 * c) =
        g0 * halfIntContent (p * a' / p) b (p * c) := by
      rw [Nat.mul_div_cancel_left a' hp.pos, show p * g0 * c = g0 * (p * c) by ring,
        halfIntContent_mul_left]
    rw [content_div_p hp hprim (dvd_mul_right p a')] at hcont_raw
    by_cases h2 : p ^ 2 ∣ p * a' ∧ (p : ℤ) ∣ b
    · have hD0_div : p ^ 2 ∣ D0 := dvd_D0_of_p2_dvd hpos h2.1 h2.2
      rw [gritsenkoLift_eq_sum_gritP (v := 1) (D0 := D0 / p ^ 2) hp hpos'
        (by simp only [h2, and_self, ↓reduceIte] at hcont_raw; rw [hcont_raw]; ring) hcop hg0
        (by rw [hdisc_raw, show (p ^ 1 * g0) ^ 2 * (D0 / p ^ 2) = g0 ^ 2 * (p ^ 2 * (D0 / p ^ 2))
            by ring, Nat.mul_div_cancel' hD0_div])]
      exact sum_congr rfl fun d0 _ => by
        simp only [h2, and_self, ↓reduceIte, gritP_succ, gritP_zero, Nat.zero_add, one_mul,
          show p ^ 2 * (D0 / p ^ 2 * (g0 / d0) ^ 2) = D0 * (g0 / d0) ^ 2 by
            rw [← mul_assoc, Nat.mul_div_cancel' hD0_div]]
    · rw [gritsenkoLift_eq_sum_gritP (v := 0) (D0 := D0) hp hpos'
        (by simp only [h2, ↓reduceIte] at hcont_raw; rw [hcont_raw]; ring) hcop hg0
        (by simpa using hdisc_raw)]
      exact sum_congr rfl fun _ _ => by simp [h2, gritP_zero]
  · simp [ha, show ¬ (p ^ 2 ∣ a ∧ (p : ℤ) ∣ b) from
      fun h => ha (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h.1)]

private lemma grit_term_div_p2 {p k g0 a c : ℕ} {b : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt a b c)
    (hprim : halfIntContent a b c = 1) :
    (if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
      gritsenkoLift k C (g0 * (a / p ^ 2)) ((g0 : ℤ) * (b / (p : ℤ))) (g0 * c) else 0) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (0 + (if p ∣ a then (0 : ℤ) else 0) + if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
           1 * C (halfIntDisc a b c / p ^ 2 * (g0 / d0) ^ 2) else 0) := by
  by_cases h2 : p ^ 2 ∣ a ∧ (p : ℤ) ∣ b
  · simp only [h2, and_self, ↓reduceIte, zero_add, ite_self, one_mul]
    obtain ⟨a', rfl⟩ := h2.1; obtain ⟨b', rfl⟩ := h2.2
    rw [Nat.mul_div_cancel_left a' (sq_pos_of_pos hp.pos),
      Int.mul_ediv_cancel_left b' (Int.natCast_ne_zero.mpr hp.ne_zero)]
    have hpos_s : IsPosDefHalfInt a' b' c := by
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hp.pos)
      have hlt := hpos.2.2; push_cast at hlt
      exact ⟨by nlinarith [hpos.1], hpos.2.1, by nlinarith [hp2, hlt]⟩
    have hcont_s : halfIntContent a' b' c = 1 := Nat.dvd_one.mp (hprim ▸
      Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
        (Nat.dvd_gcd (Int.natCast_dvd.mp (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))) _))
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))))
    have hdisc_s : halfIntDisc a' b' c = halfIntDisc (p ^ 2 * a') ((p : ℤ) * b') c / p ^ 2 := by
      have hmul : halfIntDisc (p ^ 2 * a') ((p : ℤ) * b') c = p ^ 2 * halfIntDisc a' b' c :=
        Int.natCast_inj.mp (by
          rw [halfIntDisc_cast hpos]; push_cast; rw [halfIntDisc_cast hpos_s]; ring)
      rw [hmul, Nat.mul_div_cancel_left _ (sq_pos_of_pos hp.pos)]
    set Ds := halfIntDisc (p ^ 2 * a') ((p : ℤ) * b') c / p ^ 2
    rw [gritsenkoLift_eq_sum_gritP (v := 0) (D0 := Ds) hp (isPosDefHalfInt_mul_left hg0 hpos_s)
      (by rw [halfIntContent_mul_left, hcont_s]; ring) hcop hg0
      (by rw [halfIntDisc_mul_left hg0 hpos_s, hdisc_s]; simp)]
    exact sum_congr rfl fun _ _ => by rw [gritP_zero]
  · simp [h2]

private lemma sum_proj1_scaled {p k v g0 n0 m0 : ℕ} {r0 : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt n0 r0 m0)
    (hprim : halfIntContent n0 r0 m0 = 1) (hC : IsJacobiIndex1Support C) :
    gritsenkoLift k C (p ^ v * g0 * m0) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * r0)
        (p ^ (v + 2) * g0 * n0) +
      ∑ u : Fin p, gritsenkoLift k C (p ^ v * g0 * (shearZ n0 r0 m0 u.val).toNat)
        (((p ^ (v + 1) * g0 : ℕ) : ℤ) * shearR r0 m0 u.val) (p ^ (v + 2) * g0 * m0) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        (((p : ℤ) + 1) * gritP p k C v (p ^ 2 * (halfIntDisc n0 r0 m0 * (g0 / d0) ^ 2)) +
         (1 + kroneckerPrime p (-(halfIntDisc n0 r0 m0 : ℤ))) *
           ((p : ℤ) ^ ((v + 1) * (k - 1)) * C (halfIntDisc n0 r0 m0 * (g0 / d0) ^ 2)) +
         (p : ℤ) ^ ((v + 2) * (k - 1)) * if p ^ 2 ∣ halfIntDisc n0 r0 m0 then
           C (halfIntDisc n0 r0 m0 / p ^ 2 * (g0 / d0) ^ 2) else 0) :=
  sum_proj1_forms (k := k) hp hcop hpos hprim hC
    (fun a b c => gritsenkoLift k C (p ^ v * g0 * a) (((p ^ (v + 1) * g0 : ℕ) : ℤ) * b)
      (p ^ (v + 2) * g0 * c))
    (fun d0 D => gritP p k C v (p ^ 2 * (D * (g0 / d0) ^ 2)))
    (fun d0 D => (p : ℤ) ^ ((v + 1) * (k - 1)) * C (D * (g0 / d0) ^ 2))
    (fun _ => (p : ℤ) ^ ((v + 2) * (k - 1))) fun _ _ _ h1 h2 => grit_term_scaled hp hcop hg0 h1 h2

private lemma sum_proj1_div_p {p k g0 n0 m0 : ℕ} {r0 : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt n0 r0 m0)
    (hprim : halfIntContent n0 r0 m0 = 1) (hC : IsJacobiIndex1Support C) :
    (if p ∣ m0 then gritsenkoLift k C (g0 * (m0 / p)) ((g0 : ℤ) * r0) (p * g0 * n0) else 0) +
      ∑ u : Fin p, (if p ∣ (shearZ n0 r0 m0 u.val).toNat then
        gritsenkoLift k C (g0 * ((shearZ n0 r0 m0 u.val).toNat / p))
          ((g0 : ℤ) * shearR r0 m0 u.val) (p * g0 * m0) else 0) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) *
        ((1 + kroneckerPrime p (-(halfIntDisc n0 r0 m0 : ℤ))) *
           C (halfIntDisc n0 r0 m0 * (g0 / d0) ^ 2) +
         (p : ℤ) ^ (k - 1) * if p ^ 2 ∣ halfIntDisc n0 r0 m0 then
           C (halfIntDisc n0 r0 m0 / p ^ 2 * (g0 / d0) ^ 2) else 0) := by
  simpa only [mul_zero, zero_add] using sum_proj1_forms (k := k) hp hcop hpos hprim hC
    (fun a b c => if p ∣ a then gritsenkoLift k C (g0 * (a / p)) ((g0 : ℤ) * b) (p * g0 * c) else 0)
    (fun _ _ => 0) (fun d0 D => C (D * (g0 / d0) ^ 2)) (fun _ => (p : ℤ) ^ (k - 1))
    fun _ _ _ h1 h2 => grit_term_div_p hp hcop hg0 h1 h2

private lemma sum_proj1_div_p2 {p k g0 n0 m0 : ℕ} {r0 : ℤ} {C : ℕ → ℤ} (hp : p.Prime)
    (hcop : ¬ p ∣ g0) (hg0 : 0 < g0) (hpos : IsPosDefHalfInt n0 r0 m0)
    (hprim : halfIntContent n0 r0 m0 = 1) (hC : IsJacobiIndex1Support C) :
    (if p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0 then
      gritsenkoLift k C (g0 * (m0 / p ^ 2)) ((g0 : ℤ) * (r0 / (p : ℤ))) (g0 * n0) else 0) +
      ∑ u : Fin p, (if p ^ 2 ∣ (shearZ n0 r0 m0 u.val).toNat ∧ (p : ℤ) ∣ shearR r0 m0 u.val then
        gritsenkoLift k C (g0 * ((shearZ n0 r0 m0 u.val).toNat / p ^ 2))
          ((g0 : ℤ) * (shearR r0 m0 u.val / (p : ℤ))) (g0 * m0) else 0) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) * if p ^ 2 ∣ halfIntDisc n0 r0 m0 then
          C (halfIntDisc n0 r0 m0 / p ^ 2 * (g0 / d0) ^ 2) else 0 := by
  simpa only [mul_zero, zero_add, one_mul] using sum_proj1_forms (k := k) hp hcop hpos hprim hC
    (fun a b c => if p ^ 2 ∣ a ∧ (p : ℤ) ∣ b then
      gritsenkoLift k C (g0 * (a / p ^ 2)) ((g0 : ℤ) * (b / (p : ℤ))) (g0 * c) else 0)
    (fun _ _ => 0) (fun _ _ => 0) (fun _ => 1)
    fun _ _ _ h1 h2 => grit_term_div_p2 hp hcop hg0 h1 h2

private lemma shear_scaled_eq {c n0 m0 : ℕ} {r0 : ℤ} (hpos0 : IsPosDefHalfInt n0 r0 m0) (u : ℤ) :
    shearZ (c * n0) ((c : ℤ) * r0) (c * m0) u = (c : ℤ) * ((shearZ n0 r0 m0 u).toNat : ℤ) ∧
    shearR ((c : ℤ) * r0) (c * m0) u = (c : ℤ) * shearR r0 m0 u := by
  have hnu : ((shearZ n0 r0 m0 u).toNat : ℤ) = shearZ n0 r0 m0 u :=
    Int.toNat_of_nonneg (le_of_lt (shear_num_pos hpos0 u))
  exact ⟨by dsimp only [shearZ]; rw [hnu]; push_cast; ring, by dsimp only [shearR]; push_cast; ring⟩

private lemma tp_alg_succ {p k : ℕ} (hk : 3 ≤ k) (v : ℕ) (Gp2 Gv Gvp2 C0 I K : ℤ) :
    1 * (Gvp2 + (p : ℤ) ^ ((v + 2) * (k - 1)) * C0) + (p : ℤ) ^ (k - 2) * (((p : ℤ) + 1) * Gp2 +
      (1 + K) * ((p : ℤ) ^ ((v + 1) * (k - 1)) * C0) + (p : ℤ) ^ ((v + 2) * (k - 1)) * I) +
    (p : ℤ) ^ (2 * k - 3) * Gv = (Gvp2 + (p : ℤ) ^ ((v + 1) * (k - 1)) * (p : ℤ) ^ (k - 2) * K * C0
      + (p : ℤ) ^ (2 * k - 3) * Gv + (p : ℤ) ^ ((v + 1) * (k - 1)) * (p : ℤ) ^ (2 * k - 3) * I) +
    ((p : ℤ) ^ (k - 2) + (p : ℤ) ^ (k - 1)) * (Gp2 + (p : ℤ) ^ ((v + 1) * (k - 1)) * C0) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  simp only [show k' + 3 - 2 = k' + 1 by omega, show k' + 3 - 1 = k' + 2 by omega,
    show 2 * (k' + 3) - 3 = 2 * k' + 3 by omega, add_mul, one_mul, pow_add, pow_mul, pow_succ]
  ring

private lemma t1p2_alg_zero {p k : ℕ} (hk : 3 ≤ k) (Cp2 C0 I K : ℤ) :
    (p : ℤ) ^ (k - 3) * (((p : ℤ) + 1) * Cp2 + (1 + K) * ((p : ℤ) ^ (k - 1) * C0) +
      (p : ℤ) ^ (2 * (k - 1)) * I) +
    (p : ℤ) ^ (2 * k - 6) * ((p : ℤ) * (1 + K) - ((p : ℤ) + 1)) * C0 + (p : ℤ) ^ (3 * k - 6) * I =
    (p : ℤ) ^ (k - 3) * ((p : ℤ) + 1) * (Cp2 + (p : ℤ) ^ (k - 2) * K * C0 +
      (p : ℤ) ^ (2 * k - 3) * I) + ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 6) * C0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  simp only [show k' + 3 - 3 = k' by omega, show k' + 3 - 2 = k' + 1 by omega,
    show k' + 3 - 1 = k' + 2 by omega, show 2 * (k' + 3) - 6 = 2 * k' by omega,
    show 2 * (k' + 3) - 3 = 2 * k' + 3 by omega, show 3 * (k' + 3) - 6 = 3 * k' + 3 by omega,
    pow_mul, pow_succ]; ring

private lemma t1p2_alg_succ {p k : ℕ} (hk : 3 ≤ k) (w : ℕ) (Gp2 G1 Gw C0 I K : ℤ) :
    (p : ℤ) ^ (k - 3) * (((p : ℤ) + 1) * Gp2 + (1 + K) * ((p : ℤ) ^ ((w + 2) * (k - 1)) * C0) +
      (p : ℤ) ^ ((w + 3) * (k - 1)) * I) +
    (p : ℤ) ^ (2 * k - 6) * ((p : ℤ) * ((p : ℤ) + 1) - ((p : ℤ) + 1)) * G1 + (p : ℤ) ^ (3 * k - 6) *
      (((p : ℤ) + 1) * Gw + (1 + K) * ((p : ℤ) ^ (w * (k - 1)) * C0) +
        (p : ℤ) ^ ((w + 1) * (k - 1)) * I) =
    (p : ℤ) ^ (k - 3) * ((p : ℤ) + 1) *
      (Gp2 + (p : ℤ) ^ ((w + 1) * (k - 1)) * (p : ℤ) ^ (k - 2) * K * C0 +
       (p : ℤ) ^ (2 * k - 3) * (Gw + (p : ℤ) ^ (w * (k - 1)) * C0) +
       (p : ℤ) ^ ((w + 1) * (k - 1)) * (p : ℤ) ^ (2 * k - 3) * I) +
    ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 6) * G1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  simp only [show k' + 3 - 3 = k' by omega, show k' + 3 - 2 = k' + 1 by omega,
    show k' + 3 - 1 = k' + 2 by omega, show 2 * (k' + 3) - 6 = 2 * k' by omega,
    show 2 * (k' + 3) - 3 = 2 * k' + 3 by omega, show 3 * (k' + 3) - 6 = 3 * k' + 3 by omega,
    add_mul, one_mul, pow_add, pow_mul, pow_succ]; ring

/-- Exact Maass–Gritsenko equivariance under $T(p)$:
$T(p)(\mathrm{Grit}_{k} C) = \mathrm{Grit}_{k}((T_{J}(p) + p^{k-2} + p^{k-1}) C)$. -/
theorem andrianovTp_gritsenkoLift {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k)
    {C : ℕ → ℤ} (hC : IsJacobiIndex1Support C) {n m : ℕ} {r : ℤ} (hpos : IsPosDefHalfInt n r m) :
    andrianovTp p k (gritsenkoLift k C) n r m =
      gritsenkoLift k (fun D => eichlerZagierTp p k C D +
        ((p : ℤ) ^ (k - 2) + (p : ℤ) ^ (k - 1)) * C D) n r m := by
  obtain ⟨v, g0, n0, m0, r0, hcop, hg0, hn, hr, hm, hpos0, hprim0, hcont, hdisc⟩ :=
    halfInt_primitive_factor hp hpos
  set D0 := halfIntDisc n0 r0 m0; have hD0_pos := halfIntDisc_pos hpos0
  have hD0_mod := halfIntDisc_mod_four hpos0; have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [gritsenkoLift_eq_sum_gritP (k := k) hp hpos hcont hcop hg0 hdisc]
  have ht1 : gritsenkoLift k C (p * n) ((p : ℤ) * r) (p * m) =
      ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) * gritP p k C (v + 1) (D0 * (g0 / d0) ^ 2) :=
    gritsenkoLift_eq_sum_gritP hp (isPosDefHalfInt_mul_left hp.pos hpos)
      (by rw [halfIntContent_mul_left, hcont, pow_succ']; ring) hcop hg0
      (by rw [halfIntDisc_mul_left hp.pos hpos, hdisc, pow_succ']; ring)
  unfold andrianovTp; dsimp only; set mid : ℤ := (if p ∣ m then gritsenkoLift k C (p * n) r (m / p)
    else 0) + ∑ u : Fin p, if (p : ℤ) ∣ shearZ n r m u.val then
      gritsenkoLift k C (shearZ n r m u.val / p).toNat (shearR r m u.val) (p * m) else 0
  cases v with
  | zero =>
    simp only [pow_zero, one_mul] at hn hr hm hcont hdisc
    have hnot : ¬ (p ∣ n ∧ (p : ℤ) ∣ r ∧ p ∣ m) := fun ⟨h1, h2, h3⟩ =>
      hcop (hcont ▸ Nat.dvd_gcd h1 (Nat.dvd_gcd (Int.natCast_dvd.mp h2) h3))
    have hcopZ : IsCoprime (p : ℤ) (g0 : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hp.coprime_iff_not_dvd.mpr hcop)
    have hmid := Eq.trans (a := mid) (by
      dsimp only [mid]; congr 1
      · have hm_iff : p ∣ m ↔ p ∣ m0 := hm ▸ (hp.coprime_iff_not_dvd.mpr hcop).dvd_mul_left
        by_cases hm0 : p ∣ m0
        · simp only [hm_iff.mpr hm0, hm0, ↓reduceIte]; rw [gritsenkoLift_swap, hn, hr, hm,
            Nat.mul_div_assoc g0 hm0, show p * (g0 * n0) = p * g0 * n0 by ring]
        · simp [mt hm_iff.mp hm0, hm0]
      · refine sum_congr rfl fun u _ => ?_
        obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := g0) hpos0 (u.val : ℤ)
        simp only [hn, hr, hm, hnum, hru, isCoprime_dvd_mul_left_iff hcopZ, Int.natCast_dvd_natCast]
        by_cases hu : p ∣ (shearZ n0 r0 m0 u.val).toNat
        · simp only [hu, ↓reduceIte]; obtain ⟨q0, hq0⟩ := hu
          rw [hq0, show (g0 : ℤ) * ((p * q0 : ℕ) : ℤ) = (p : ℤ) * ((g0 * q0 : ℕ) : ℤ) by
              push_cast; ring, Int.mul_ediv_cancel_left _ hne, Int.toNat_natCast,
            Nat.mul_div_cancel_left _ hp.pos, show p * (g0 * m0) = p * g0 * m0 by ring]
        · simp [hu]) (sum_proj1_div_p (k := k) (C := C) hp hcop hg0 hpos0 hprim0 hC)
    rw [ht1, hmid]; simp only [hnot, ↓reduceIte, add_zero, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d0 hd0 => ?_
    rw [gritP_zero, gritP_succ p k C 0, gritP_zero, Nat.zero_add, one_mul,
      eichlerZagierTp_mul_sq_zero hp hD0_pos hD0_mod (not_dvd_div_of_mem hcop hd0)]
    have hp2k : (p : ℤ) ^ (k - 2) * (p : ℤ) ^ (k - 1) = (p : ℤ) ^ (2 * k - 3) := by
      rw [← pow_add]; congr 1; omega
    linear_combination (d0 : ℤ) ^ (k - 1) * hp2k *
      (if p ^ 2 ∣ D0 then C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0)
  | succ v =>
    have hall : p ∣ n ∧ (p : ℤ) ∣ r ∧ p ∣ m :=
      ⟨⟨p ^ v * g0 * n0, by rw [hn, pow_succ']; ring⟩,
       ⟨((p ^ v * g0 : ℕ) : ℤ) * r0, by rw [hr, pow_succ']; push_cast; ring⟩,
       ⟨p ^ v * g0 * m0, by rw [hm, pow_succ']; ring⟩⟩
    have hdiv : n / p = p ^ v * g0 * n0 ∧ r / (p : ℤ) = ((p ^ v * g0 : ℕ) : ℤ) * r0 ∧
        m / p = p ^ v * g0 * m0 :=
      ⟨by rw [hn, show p ^ (v + 1) * g0 * n0 = p * (p ^ v * g0 * n0) by rw [pow_succ']; ring,
            Nat.mul_div_cancel_left _ hp.pos],
       by rw [hr, show ((p ^ (v + 1) * g0 : ℕ) : ℤ) * r0 = (p : ℤ) * (((p ^ v * g0 : ℕ) : ℤ) * r0)
            by rw [pow_succ']; push_cast; ring, Int.mul_ediv_cancel_left _ hne],
       by rw [hm, show p ^ (v + 1) * g0 * m0 = p * (p ^ v * g0 * m0) by rw [pow_succ']; ring,
            Nat.mul_div_cancel_left _ hp.pos]⟩
    have hcp : 0 < p ^ v * g0 := Nat.mul_pos (pow_pos hp.pos v) hg0
    have ht3 : gritsenkoLift k C (n / p) (r / (p : ℤ)) (m / p) =
        ∑ d0 ∈ g0.divisors, (d0 : ℤ) ^ (k - 1) * gritP p k C v (D0 * (g0 / d0) ^ 2) := by
      rw [hdiv.1, hdiv.2.1, hdiv.2.2]
      exact gritsenkoLift_eq_sum_gritP hp (isPosDefHalfInt_mul_left hcp hpos0)
        (by rw [halfIntContent_mul_left, hprim0, mul_one]) hcop hg0 (halfIntDisc_mul_left hcp hpos0)
    have hmid := Eq.trans (a := mid) (by
      dsimp only [mid]; congr 1
      · simp only [hall.2.2, ↓reduceIte]; rw [gritsenkoLift_swap, hdiv.2.2, hr, hn,
          show p * (p ^ (v + 1) * g0 * n0) = p ^ (v + 2) * g0 * n0 by rw [pow_succ']; ring]
      · refine sum_congr rfl fun u _ => ?_
        obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := p ^ (v + 1) * g0) hpos0 (u.val : ℤ)
        rw [hn, hr, hm, hnum, hru, show ((p ^ (v + 1) * g0 : ℕ) : ℤ) *
            ((shearZ n0 r0 m0 u.val).toNat : ℤ) =
            (p : ℤ) * ((p ^ v * g0 * (shearZ n0 r0 m0 u.val).toNat : ℕ) : ℤ) by
              rw [pow_succ']; push_cast; ring]
        simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left _ hne, Int.toNat_natCast,
          show p * (p ^ (v + 1) * g0 * m0) = p ^ (v + 2) * g0 * m0 by rw [pow_succ']; ring])
      (sum_proj1_scaled (k := k) (v := v) (C := C) hp hcop hg0 hpos0 hprim0 hC)
    rw [ht1, hmid]; simp only [hall, and_self, ↓reduceIte]
    rw [ht3, ← one_mul (∑ _ ∈ g0.divisors, _), sum_lincomb3]
    refine sum_congr rfl fun d0 hd0 => ?_; congr 1
    have hlin := gritP_linear p k 1 ((p : ℤ) ^ (k - 2) + (p : ℤ) ^ (k - 1))
      (eichlerZagierTp p k C) C (v + 1) (D0 * (g0 / d0) ^ 2)
    simp only [one_mul] at hlin
    rw [hlin, gritP_eichlerZagierTp_succ hp hD0_pos hD0_mod (not_dvd_div_of_mem hcop hd0),
      gritP_succ p k C (v + 1), gritP_succ p k C v (D0 * (g0 / d0) ^ 2)]
    exact tp_alg_succ hk v _ _ _ _ _ _

/-- Exact Maass–Gritsenko equivariance under $T_{1}(p^{2})$:
$T_{1}(p^{2})(\mathrm{Grit}_{k} C) = \mathrm{Grit}_{k}(p^{k-3}(p+1)T_{J}(p)C +
(p^{2}-1)p^{2k-6}C)$. -/
theorem andrianovT1p2_gritsenkoLift {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k)
    {C : ℕ → ℤ} (hC : IsJacobiIndex1Support C) {n m : ℕ} {r : ℤ} (hpos : IsPosDefHalfInt n r m) :
    andrianovT1p2 p k (gritsenkoLift k C) n r m =
      gritsenkoLift k (fun D => (p : ℤ) ^ (k - 3) * ((p : ℤ) + 1) * eichlerZagierTp p k C D +
        ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 6) * C D) n r m := by
  obtain ⟨v, g0, n0, m0, r0, hcop, hg0, hn, hr, hm, hpos0, hprim0, hcont, hdisc⟩ :=
    halfInt_primitive_factor hp hpos
  set D0 := halfIntDisc n0 r0 m0; have hD0_pos := halfIntDisc_pos hpos0
  have hD0_mod := halfIntDisc_mod_four hpos0; have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprim_p : ¬ (p ∣ n0 ∧ (p : ℤ) ∣ r0 ∧ p ∣ m0) := fun ⟨h1, h2, h3⟩ =>
    hp.ne_one (Nat.dvd_one.mp (hprim0 ▸ Nat.dvd_gcd h1 (Nat.dvd_gcd (Int.natCast_dvd.mp h2) h3)))
  have hcopZ : IsCoprime (p : ℤ) (g0 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using hp.coprime_iff_not_dvd.mpr hcop)
  rw [gritsenkoLift_eq_sum_gritP (k := k) hp hpos hcont hcop hg0 hdisc]
  have hsc := Eq.trans (a := gritsenkoLift k C m ((p : ℤ) * r) (p ^ 2 * n) + ∑ u : Fin p,
      gritsenkoLift k C (shearZ n r m u.val).toNat ((p : ℤ) * shearR r m u.val) (p ^ 2 * m)) (by
    congr 1
    · rw [hm, hr, hn, show (p : ℤ) * (((p ^ v * g0 : ℕ) : ℤ) * r0) =
          ((p ^ (v + 1) * g0 : ℕ) : ℤ) * r0 by rw [pow_succ']; push_cast; ring,
        show p ^ 2 * (p ^ v * g0 * n0) = p ^ (v + 2) * g0 * n0 by rw [pow_add]; ring]
    · refine sum_congr rfl fun u _ => ?_
      obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := p ^ v * g0) hpos0 (u.val : ℤ)
      rw [hn, hr, hm, hnum, hru, ← Nat.cast_mul, Int.toNat_natCast,
        show (p : ℤ) * (((p ^ v * g0 : ℕ) : ℤ) * shearR r0 m0 u.val) =
          ((p ^ (v + 1) * g0 : ℕ) : ℤ) * shearR r0 m0 u.val by rw [pow_succ']; push_cast; ring,
        show p ^ 2 * (p ^ v * g0 * m0) = p ^ (v + 2) * g0 * m0 by rw [pow_add]; ring])
    (sum_proj1_scaled (k := k) (v := v) (C := C) hp hcop hg0 hpos0 hprim0 hC)
  have ha_eq := gritsenkoLift_eq_sum_gritP (k := k) (C := C) hp hpos hcont hcop hg0 hdisc
  unfold andrianovT1p2; dsimp only; rw [hsc, ha_eq]
  set s_a : ℤ := (if p ^ 2 ∣ m ∧ (p : ℤ) ∣ r then gritsenkoLift k C (m / p ^ 2) (r / (p : ℤ)) n
    else 0) + ∑ u : Fin p, if (p ^ 2 : ℤ) ∣ shearZ n r m u.val ∧ (p : ℤ) ∣ shearR r m u.val then
      gritsenkoLift k C (shearZ n r m u.val / p ^ 2).toNat (shearR r m u.val / p) m else 0
  cases v with
  | zero =>
    simp only [pow_zero, one_mul] at hn hr hm hcont hdisc ⊢
    have hcnt : (if p ∣ n then (1 : ℤ) else 0) + ((univ.filter fun u : Fin p =>
        (p : ℤ) ∣ (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ)).card : ℤ) =
        1 + kroneckerPrime p (-(D0 : ℤ)) := by
      have hn_iff : p ∣ n ↔ p ∣ n0 := hn ▸ (hp.coprime_iff_not_dvd.mpr hcop).dvd_mul_left
      have hfilt : (univ.filter fun u : Fin p =>
          (p : ℤ) ∣ (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ)) =
          (univ.filter fun u : Fin p => (p : ℤ) ∣ shearZ m0 r0 n0 u.val) := by
        ext u; simp only [mem_filter, mem_univ, true_and]
        rw [show (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ) =
            (g0 : ℤ) * shearZ m0 r0 n0 u.val by rw [hn, hr, hm]; push_cast; ring,
          isCoprime_dvd_mul_left_iff hcopZ]
      rw [hfilt, show (if p ∣ n then (1 : ℤ) else 0) = if p ∣ n0 then 1 else 0 by
        by_cases h : p ∣ n0 <;> simp [hn_iff, h]]
      have hcr := card_quad_roots_proj1 hp m0 r0 n0 (fun ⟨h1, h2, h3⟩ => hprim_p ⟨h3, h2, h1⟩)
      rwa [show r0 ^ 2 - 4 * (m0 : ℤ) * (n0 : ℤ) = -(D0 : ℤ) by linarith [halfIntDisc_cast hpos0]]
        at hcr
    have hsa := Eq.trans (a := s_a) (by
      dsimp only [s_a]; congr 1
      · have hiff : (p ^ 2 ∣ m ∧ (p : ℤ) ∣ r) ↔ (p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0) := by
          rw [hm, hr, ((hp.coprime_iff_not_dvd.mpr hcop).pow_left 2).dvd_mul_left,
            isCoprime_dvd_mul_left_iff hcopZ]
        by_cases h2 : p ^ 2 ∣ m0 ∧ (p : ℤ) ∣ r0
        · simp only [hiff.mpr h2, h2, and_self, ↓reduceIte]
          rw [hm, hr, hn, Nat.mul_div_assoc g0 h2.1, Int.mul_ediv_assoc (g0 : ℤ) h2.2]
        · simp [mt hiff.mp h2, h2]
      · refine sum_congr rfl fun u _ => ?_
        obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := g0) hpos0 (u.val : ℤ)
        have hcast2 : (p ^ 2 : ℤ) ∣ ((shearZ n0 r0 m0 u.val).toNat : ℤ) ↔
            p ^ 2 ∣ (shearZ n0 r0 m0 u.val).toNat := by rw [← Int.natCast_dvd_natCast]; norm_cast
        simp only [hn, hr, hm, hnum, hru, isCoprime_dvd_mul_left_iff hcopZ.pow_left,
          isCoprime_dvd_mul_left_iff hcopZ, hcast2]
        by_cases h2 : p ^ 2 ∣ (shearZ n0 r0 m0 u.val).toNat ∧ (p : ℤ) ∣ shearR r0 m0 u.val
        · simp only [h2, and_self, ↓reduceIte]; obtain ⟨q0, hq0⟩ := h2.1
          rw [hq0, show (g0 : ℤ) * ((p ^ 2 * q0 : ℕ) : ℤ) = (p ^ 2 : ℤ) * ((g0 * q0 : ℕ) : ℤ) by
              push_cast; ring, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hne), Int.toNat_natCast,
            Nat.mul_div_cancel_left _ (sq_pos_of_pos hp.pos), Int.mul_ediv_assoc (g0 : ℤ) h2.2]
        · simp [h2]) (sum_proj1_div_p2 (k := k) (C := C) hp hcop hg0 hpos0 hprim0 hC)
    rw [hcnt, hsa, ← mul_assoc ((p : ℤ) ^ (2 * k - 6)), sum_lincomb3]
    refine sum_congr rfl fun d0 hd0 => ?_; congr 1
    rw [gritP_zero, gritP_zero, gritP_zero, Nat.zero_add, one_mul,
      eichlerZagierTp_mul_sq_zero hp hD0_pos hD0_mod (not_dvd_div_of_mem hcop hd0)]
    exact t1p2_alg_zero hk _ _ _ _
  | succ v =>
    have hall : p ∣ n ∧ (p : ℤ) ∣ r ∧ p ∣ m :=
      ⟨⟨p ^ v * g0 * n0, by rw [hn, pow_succ']; ring⟩,
       ⟨((p ^ v * g0 : ℕ) : ℤ) * r0, by rw [hr, pow_succ']; push_cast; ring⟩,
       ⟨p ^ v * g0 * m0, by rw [hm, pow_succ']; ring⟩⟩
    have hcnt : (if p ∣ n then (1 : ℤ) else 0) + ((univ.filter fun u : Fin p =>
        (p : ℤ) ∣ (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ)).card : ℤ) =
        (p : ℤ) + 1 := by
      have hall_u : (univ.filter fun u : Fin p =>
          (p : ℤ) ∣ (n : ℤ) * (u.val : ℤ) ^ 2 + r * (u.val : ℤ) + (m : ℤ)) = univ := by
        ext u; simp only [mem_filter, mem_univ, true_and, iff_true]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hall.1) _)
          (dvd_mul_of_dvd_left hall.2.1 _)) (by exact_mod_cast hall.2.2)
      rw [hall_u, card_univ, Fintype.card_fin]; simp [hall.1]; ring
    rw [hcnt]; cases v with
    | zero =>
      simp only [Nat.zero_add, pow_one] at hn hr hm hcont hdisc ⊢
      have hsa := Eq.trans (a := s_a) (by
        dsimp only [s_a]; congr 1
        · have hm_iff : (p ^ 2 ∣ m ∧ (p : ℤ) ∣ r) ↔ p ∣ m0 := by
            rw [hm, show p * g0 * m0 = p * (g0 * m0) by ring, sq,
              Nat.mul_dvd_mul_iff_left hp.pos, (hp.coprime_iff_not_dvd.mpr hcop).dvd_mul_left]
            exact ⟨fun h => h.1, fun h => ⟨h, hall.2.1⟩⟩
          by_cases hm0 : p ∣ m0
          · simp only [hm_iff.mpr hm0, hm0, and_self, ↓reduceIte]; obtain ⟨q0, hq0⟩ := hm0
            rw [hm, hr, hn, hq0, show p * g0 * (p * q0) / p ^ 2 = g0 * (p * q0 / p) by
                rw [show p * g0 * (p * q0) = p ^ 2 * (g0 * q0) by ring,
                  Nat.mul_div_cancel_left _ (sq_pos_of_pos hp.pos),
                  Nat.mul_div_cancel_left _ hp.pos],
              show ((p * g0 : ℕ) : ℤ) * r0 / (p : ℤ) = (g0 : ℤ) * r0 by
                rw [show ((p * g0 : ℕ) : ℤ) * r0 = (p : ℤ) * ((g0 : ℤ) * r0) by push_cast; ring,
                  Int.mul_ediv_cancel_left _ hne]]
          · simp [mt hm_iff.mp hm0, hm0]
        · refine sum_congr rfl fun u _ => ?_
          obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := p * g0) hpos0 (u.val : ℤ)
          rw [hn, hr, hm, hnum, hru,
            show ((p * g0 : ℕ) : ℤ) * ((shearZ n0 r0 m0 u.val).toNat : ℤ) =
              (p : ℤ) * ((g0 : ℤ) * ((shearZ n0 r0 m0 u.val).toNat : ℤ)) by push_cast; ring,
            show ((p * g0 : ℕ) : ℤ) * shearR r0 m0 u.val =
              (p : ℤ) * ((g0 : ℤ) * shearR r0 m0 u.val) by push_cast; ring]
          simp only [sq, mul_dvd_mul_iff_left hne, isCoprime_dvd_mul_left_iff hcopZ,
            Int.natCast_dvd_natCast, dvd_mul_right, and_true]
          by_cases hu : p ∣ (shearZ n0 r0 m0 u.val).toNat
          · simp only [hu, ↓reduceIte]; obtain ⟨q0, hq0⟩ := hu
            rw [Int.mul_ediv_cancel_left _ hne, hq0,
              show (p : ℤ) * ((g0 : ℤ) * ((p * q0 : ℕ) : ℤ)) =
                (p * p : ℤ) * ((g0 * q0 : ℕ) : ℤ) by push_cast; ring,
              Int.mul_ediv_cancel_left _ (mul_ne_zero hne hne), Int.toNat_natCast,
              Nat.mul_div_cancel_left _ hp.pos]
          · simp [hu]) (sum_proj1_div_p (k := k) (C := C) hp hcop hg0 hpos0 hprim0 hC)
      rw [hsa, ← mul_assoc ((p : ℤ) ^ (2 * k - 6)), sum_lincomb3]
      refine sum_congr rfl fun d0 hd0 => ?_; congr 1
      rw [gritP_linear, gritP_eichlerZagierTp_succ hp hD0_pos hD0_mod (not_dvd_div_of_mem hcop hd0),
        gritP_zero]
      simpa only [Nat.zero_add, zero_mul, pow_zero, one_mul, mul_zero, zero_add] using
        t1p2_alg_succ hk 0 (gritP p k C 1 (p ^ 2 * (D0 * (g0 / d0) ^ 2)))
          (gritP p k C 1 (D0 * (g0 / d0) ^ 2)) 0 (C (D0 * (g0 / d0) ^ 2))
          (if p ^ 2 ∣ D0 then C (D0 / p ^ 2 * (g0 / d0) ^ 2) else 0) (kroneckerPrime p (-(D0 : ℤ)))
    | succ v =>
      have hsa := Eq.trans (a := s_a) (by
        dsimp only [s_a]; congr 1
        · have hm2 : p ^ 2 ∣ m := ⟨p ^ v * g0 * m0, by rw [hm, pow_add]; ring⟩
          simp only [hm2, hall.2.1, and_self, ↓reduceIte]
          rw [hm, hr, hn, show p ^ (v + 2) * g0 * m0 / p ^ 2 = p ^ v * g0 * m0 by
              rw [show p ^ (v + 2) * g0 * m0 = p ^ 2 * (p ^ v * g0 * m0) by rw [pow_add]; ring,
                Nat.mul_div_cancel_left _ (sq_pos_of_pos hp.pos)],
            show ((p ^ (v + 2) * g0 : ℕ) : ℤ) * r0 / (p : ℤ) =
                ((p ^ (v + 1) * g0 : ℕ) : ℤ) * r0 by
              rw [show ((p ^ (v + 2) * g0 : ℕ) : ℤ) * r0 =
                  (p : ℤ) * (((p ^ (v + 1) * g0 : ℕ) : ℤ) * r0) by
                rw [pow_succ']; push_cast; ring, Int.mul_ediv_cancel_left _ hne]]
        · refine sum_congr rfl fun u _ => ?_
          obtain ⟨hnum, hru⟩ := shear_scaled_eq (c := p ^ (v + 2) * g0) hpos0 (u.val : ℤ)
          rw [hn, hr, hm, hnum, hru,
            show ((p ^ (v + 2) * g0 : ℕ) : ℤ) * ((shearZ n0 r0 m0 u.val).toNat : ℤ) =
              (p ^ 2 : ℤ) * ((p ^ v * g0 * (shearZ n0 r0 m0 u.val).toNat : ℕ) : ℤ) by
                rw [pow_add]; push_cast; ring,
            show ((p ^ (v + 2) * g0 : ℕ) : ℤ) * shearR r0 m0 u.val =
              (p : ℤ) * (((p ^ (v + 1) * g0 : ℕ) : ℤ) * shearR r0 m0 u.val) by
                rw [pow_succ']; push_cast; ring]
          simp only [dvd_mul_right, and_self, ↓reduceIte,
            Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hne), Int.toNat_natCast,
            Int.mul_ediv_cancel_left _ hne])
        (sum_proj1_scaled (k := k) (v := v) (C := C) hp hcop hg0 hpos0 hprim0 hC)
      rw [hsa, ← mul_assoc ((p : ℤ) ^ (2 * k - 6)), sum_lincomb3]
      refine sum_congr rfl fun d0 hd0 => ?_; congr 1
      rw [gritP_linear, gritP_eichlerZagierTp_succ hp hD0_pos hD0_mod (not_dvd_div_of_mem hcop hd0),
        gritP_succ p k C v]
      exact t1p2_alg_succ hk (v + 1) _ _ _ _ _ _

/-- Simultaneous Hecke eigenform eigenvalues of $\mathrm{Grit}_{k} C$ when $T_{J}(p)C = a_{f}C$. -/
theorem gritsenkoLift_hecke_eigenvalues {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k)
    {C : ℕ → ℤ} (hC : IsJacobiIndex1Support C) {af : ℤ}
    (heig : ∀ D, eichlerZagierTp p k C D = af * C D)
    {n m : ℕ} {r : ℤ} (hpos : IsPosDefHalfInt n r m) :
    andrianovTp p k (gritsenkoLift k C) n r m =
      (af + (p : ℤ) ^ (k - 2) + (p : ℤ) ^ (k - 1)) * gritsenkoLift k C n r m ∧
    andrianovT1p2 p k (gritsenkoLift k C) n r m =
      ((p : ℤ) ^ (k - 3) * ((p : ℤ) + 1) * af + ((p : ℤ) ^ 2 - 1) * (p : ℤ) ^ (2 * k - 6)) *
        gritsenkoLift k C n r m := by
  refine ⟨?_, ?_⟩
  · rw [andrianovTp_gritsenkoLift hp hk hC hpos, ← gritsenkoLift_smul]
    congr 1; funext D; rw [heig D]; ring
  · rw [andrianovT1p2_gritsenkoLift hp hk hC hpos, ← gritsenkoLift_smul]
    congr 1; funext D; rw [heig D]; ring

/-! ### Section 4: CAP Spinor Euler Factor, Ramanujan Failure, and $\chi_{10}$ Witness -/

/-- Local degree-$4$ spinor Euler polynomial $Q_{p}(X)$ of a weight-$k$ genus-$2$ eigenform. -/
@[expose] noncomputable def siegelSpinorEulerPoly {R : Type*} [CommRing R] (p k : ℕ)
    (lam lam1 : R) : Polynomial R :=
  1 - C lam * X + C ((p : R) * lam1 + ((p : R) ^ 2 + 1) * (p : R) ^ (2 * k - 5)) * X ^ 2 -
    C (lam * (p : R) ^ (2 * k - 3)) * X ^ 3 + C ((p : R) ^ (4 * k - 6)) * X ^ 4

/-- Local elliptic Hecke polynomial $1 - a_{f}(p) X + p^{2k-3} X^{2}$ for $S_{2k-2}$. -/
@[expose] noncomputable def ellipticHeckePoly {R : Type*} [CommRing R] (p k : ℕ) (af : R) :
    Polynomial R := 1 - C af * X + C ((p : R) ^ (2 * k - 3)) * X ^ 2

/-- Exact CAP spinor Euler factorization:
$Q_{p}(X) = (1 - p^{k-2} X)(1 - p^{k-1} X)(1 - a_{f}(p) X + p^{2k-3} X^{2})$. -/
theorem cap_spinorEulerPoly_factorization {R : Type*} [CommRing R] (p k : ℕ) (hk : 3 ≤ k) (af : R) :
    siegelSpinorEulerPoly p k (af + (p : R) ^ (k - 2) + (p : R) ^ (k - 1))
        ((p : R) ^ (k - 3) * ((p : R) + 1) * af + ((p : R) ^ 2 - 1) * (p : R) ^ (2 * k - 6)) =
      (1 - C ((p : R) ^ (k - 2)) * X) * (1 - C ((p : R) ^ (k - 1)) * X) *
        ellipticHeckePoly p k af := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  unfold siegelSpinorEulerPoly ellipticHeckePoly
  simp only [show k' + 3 - 3 = k' by omega, show k' + 3 - 2 = k' + 1 by omega,
    show k' + 3 - 1 = k' + 2 by omega, show 2 * (k' + 3) - 6 = 2 * k' by omega,
    show 2 * (k' + 3) - 5 = 2 * k' + 1 by omega, show 2 * (k' + 3) - 3 = 2 * k' + 3 by omega,
    show 4 * (k' + 3) - 6 = 4 * k' + 6 by omega, map_add, map_sub, map_mul, map_pow, map_one,
    pow_mul, pow_succ]; ring

/-- At weight $k \ge 4$, the CAP Satake roots $p^{k-2}, p^{k-1}$ fail $|\alpha|^{2} = p^{2k-3}$. -/
theorem cap_non_tempered_roots {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    ((p : ℝ) ^ (k - 2)) ^ 2 < (p : ℝ) ^ (2 * k - 3) ∧
    (p : ℝ) ^ (2 * k - 3) < ((p : ℝ) ^ (k - 1)) ^ 2 := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  rw [show ((p : ℝ) ^ (k - 2)) ^ 2 = (p : ℝ) ^ (2 * k - 4) by rw [← pow_mul]; congr 1; omega,
    show ((p : ℝ) ^ (k - 1)) ^ 2 = (p : ℝ) ^ (2 * k - 2) by rw [← pow_mul]; congr 1; omega]
  exact ⟨pow_lt_pow_right₀ hpR (by omega), pow_lt_pow_right₀ hpR (by omega)⟩

/-- Under $|a_{f}(p)| \le 2 p^{(2k-3)/2}$, the CAP trace violates $|\lambda(p)| \le 4 p^{(2k-3)/2}$
for all primes $p \ge 37$ and weights $k \ge 4$. -/
theorem cap_trace_violates_ramanujan_bound {p k : ℕ} (hp : p.Prime) (hp37 : 37 ≤ p) (hk : 4 ≤ k)
    {af : ℝ} (hdeligne : af ^ 2 ≤ 4 * (p : ℝ) ^ (2 * k - 3)) :
    16 * (p : ℝ) ^ (2 * k - 3) < (af + (p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1)) ^ 2 := by
  set B : ℝ := (p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1); set M : ℝ := (p : ℝ) ^ (2 * k - 3)
  have hp37R : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp37
  have hBsq : 36 * M < B ^ 2 := by
    have hB : B = ((p : ℝ) + 1) * (p : ℝ) ^ (k - 2) := by
      dsimp only [B]; rw [show (p : ℝ) ^ (k - 1) = (p : ℝ) * (p : ℝ) ^ (k - 2) by
        rw [← pow_succ']; congr 1; omega]; ring
    have hM : M = (p : ℝ) * ((p : ℝ) ^ (k - 2)) ^ 2 := by
      dsimp only [M]; rw [← pow_mul, ← pow_succ']; congr 1; omega
    rw [hB, mul_pow, hM]
    nlinarith [hp37R, sq_pos_of_pos (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) (k - 2))]
  have hsos : 3 * (af + B) ^ 2 =
      2 * (B ^ 2 - 36 * M) + (B + 3 * af) ^ 2 + 6 * (4 * M - af ^ 2) + 48 * M := by ring
  rw [show af + (p : ℝ) ^ (k - 2) + (p : ℝ) ^ (k - 1) = af + B by dsimp only [B]; ring]
  linarith [hsos, hBsq, hdeligne, sq_nonneg (B + 3 * af)]

/-- Tempered regular-weight $(2m + 2, 3)$ trace bound (Weissauer 2009):
$\|\alpha_{i}\|^{2} = p^{2m+2} \implies \|\sum \alpha_{i}\|^{2} \le 16 p^{2m+2}$. -/
theorem regular_weight_tempered_trace_bound {p m : ℕ} (α₁ α₂ α₃ α₄ : ℂ)
    (h1 : ‖α₁‖ ^ 2 = (p : ℝ) ^ (2 * m + 2)) (h2 : ‖α₂‖ ^ 2 = (p : ℝ) ^ (2 * m + 2))
    (h3 : ‖α₃‖ ^ 2 = (p : ℝ) ^ (2 * m + 2)) (h4 : ‖α₄‖ ^ 2 = (p : ℝ) ^ (2 * m + 2)) :
    ‖α₁ + α₂ + α₃ + α₄‖ ^ 2 ≤ 16 * (p : ℝ) ^ (2 * m + 2) := by
  have htri : ‖α₁ + α₂ + α₃ + α₄‖ ≤ ‖α₁‖ + ‖α₂‖ + ‖α₃‖ + ‖α₄‖ := by
    linarith [norm_add_le (α₁ + α₂ + α₃) α₄, norm_add_le (α₁ + α₂) α₃, norm_add_le α₁ α₂]
  have hcs : (‖α₁‖ + ‖α₂‖ + ‖α₃‖ + ‖α₄‖) ^ 2 ≤
      4 * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2 + ‖α₄‖ ^ 2) := by
    have hdiff : 4 * (‖α₁‖ ^ 2 + ‖α₂‖ ^ 2 + ‖α₃‖ ^ 2 + ‖α₄‖ ^ 2) -
        (‖α₁‖ + ‖α₂‖ + ‖α₃‖ + ‖α₄‖) ^ 2 =
        (‖α₁‖ - ‖α₂‖) ^ 2 + (‖α₁‖ - ‖α₃‖) ^ 2 + (‖α₁‖ - ‖α₄‖) ^ 2 +
        (‖α₂‖ - ‖α₃‖) ^ 2 + (‖α₂‖ - ‖α₄‖) ^ 2 + (‖α₃‖ - ‖α₄‖) ^ 2 := by ring
    nlinarith [hdiff, sq_nonneg (‖α₁‖ - ‖α₂‖), sq_nonneg (‖α₁‖ - ‖α₃‖), sq_nonneg (‖α₁‖ - ‖α₄‖),
      sq_nonneg (‖α₂‖ - ‖α₃‖), sq_nonneg (‖α₂‖ - ‖α₄‖), sq_nonneg (‖α₃‖ - ‖α₄‖)]
  linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]

/-- Concrete Igusa $\chi_{10} = \mathrm{Grit}_{10}(\phi_{10,1})$ CAP witness at $p = 2$. -/
theorem chi10_cap_witness_p2 :
    let af : ℤ := -528
    let lam : ℤ := af + (2 : ℤ) ^ 8 + (2 : ℤ) ^ 9
    let lam1 : ℤ := (2 : ℤ) ^ 7 * 3 * af + 3 * (2 : ℤ) ^ 14
    lam = 240 ∧ lam1 = -153600 ∧
    siegelSpinorEulerPoly 2 10 (240 : ℤ) (-153600) =
      (1 - C 256 * X) * (1 - C 512 * X) * (1 + C 528 * X + C 131072 * X ^ 2) ∧
    (256 : ℤ) ^ 2 < 2 ^ 17 ∧ (2 : ℤ) ^ 17 < 512 ^ 2 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  have hf := cap_spinorEulerPoly_factorization (R := ℤ) 2 10 (by decide) (-528)
  simpa [ellipticHeckePoly] using hf

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
