/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Frobenius.TestIdeal

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RegularLocalRing.Defs
import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.CartierModuleDCC
import PaperLib.RingTheory.Frobenius.CartierJumpingFoundation.GaugeBounded
import PaperLib.RingTheory.Frobenius.Kunz.Regularity

/-!
# Discreteness of $F$-Jumping Numbers of Hypersurfaces on General $F$-Finite Regular Rings

This module proves Theorem 1.1 of Blickle–Mustață–Smith (2009) under standard Lean axioms:
over any Noetherian commutative ring `R` of prime characteristic `p` whose Frobenius endomorphism
`frobenius R p` is flat and finite, for every `g : R` and every `B : ℝ`, the set of $F$-jumping
numbers of the principal ideal `Ideal.span {g}` in `(-∞, B]` is finite.

The proof combines three ingredients:

1. **Exclusion of rational left-accumulation points** (via Cartier module DCC up to nilpotence,
   `PaperLib.Ideal.frobeniusRoot_mul_dcc_up_to_nilpotence`, following Blickle 2013 and
   Blickle–Böckle 2011): scaling and shifting a strictly increasing sequence of $F$-jumping numbers
   converging to a positive rational `q` produces a descending chain of test ideals `J n`
   stabilized by `I ↦ (Ideal.span {g ^ a} * I).frobeniusRoot p k`, whose stabilization up to
   nilpotence forces two consecutive test ideals to coincide.
2. **Finite Krull dimension of Noetherian $F$-finite regular rings** (Kunz 1976, Proposition 1.1):
   if `S : Finset R` generates `F_* R` over `R`, then for every prime `P` of `R`, the regular
   local ring `A = Localization.AtPrime P` has
   `(p : ℕ∞) ^ (maximalIdeal A).spanFinrank = Module.length A (A ⧸ m^[p]) ≤ S.card`, yielding
   `ringKrullDim R ≤ S.card`.
3. **Induction on Krull dimension** (Blickle–Mustață–Smith 2009, Section 3): an infinite set of
   $F$-jumping numbers in `(-∞, 1]` yields a strictly increasing sequence `c n` converging to
   `λ ∈ (0, 1]`. By Step 1, `λ` is irrational. By induction on `d` with `ringKrullDim R ≤ d`,
   for `d = 0` `R` is Artinian; for `d = d' + 1`, the colon ideals `I n = τ(g^λ) : τ(g^{c n})`
   stabilize at `I N` with `R ⧸ I N` zero-dimensional (hence Artinian), so the quotient module
   `τ(g^{c N}) ⧸ τ(g^λ)` is Artinian, contradicting the strictly descending chain `τ(g^{c n})`.

## Main results

* `PaperLib.Ideal.fJumpingNumbers_span_singleton_locallyFinite`: bounded-interval finiteness of
  `(Ideal.span {g}).fJumpingNumbers p` on an arbitrary Noetherian $F$-finite regular ring `R`.

## References

* E. Kunz, *On Noetherian rings of characteristic $p$*, Amer. J. Math. **98** (1976), no. 4,
  999–1013, Proposition 1.1, doi:10.2307/2374038.
* M. Blickle, M. Mustață, and K. E. Smith, *$F$-thresholds of hypersurfaces*,
  Trans. Amer. Math. Soc. **361** (2009), no. 12, 6549–6565, Theorem 1.1,
  doi:10.1090/S0002-9947-09-04719-9.
* M. Blickle and G. Böckle, *Cartier modules: finiteness results*, J. Reine Angew. Math. **661**
  (2011), 85–123, Theorem 4.13, doi:10.1515/CRELLE.2011.087.
* M. Blickle, *Test ideals via algebras of $p^{-e}$-linear maps*, J. Algebraic Geom. **22**
  (2013), no. 1, 49–83, Proposition 2.13, doi:10.1090/S1056-3911-2012-00576-1.
-/

universe u

namespace PaperLib

namespace Ideal

open _root_.Ideal

section PrincipalShiftAndScaling

private lemma testIdeal_span_singleton_add_nat {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (g : R) {c : ℝ} (hc : 0 ≤ c) :
    ∀ a : ℕ, (_root_.Ideal.span {g}).testIdeal p (c + a) =
      _root_.Ideal.span {g ^ a} * (_root_.Ideal.span {g}).testIdeal p c
  | 0 => by simp
  | a + 1 => by
    have h1 : 1 ≤ c + (a : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
    have hcast : c + ((a + 1 : ℕ) : ℝ) = c + (a : ℝ) + 1 := by push_cast; ring
    rw [hcast, testIdeal_span_singleton_sub_one p hflat hfin g h1, add_sub_cancel_right,
      testIdeal_span_singleton_add_nat p hflat hfin g hc a, ← mul_assoc,
      _root_.Ideal.span_singleton_mul_span_singleton, ← pow_succ']

private lemma frobeniusRoot_testIdeal_pow_char_mul {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (I : _root_.Ideal R) :
    ∀ (k : ℕ) (c : ℝ),
      (I.testIdeal p ((p : ℝ) ^ k * c)).frobeniusRoot p k = I.testIdeal p c
  | 0, c => by simp [frobeniusRoot_zero]
  | k + 1, c => by
    rw [← frobeniusRoot_frobeniusRoot p hflat hfin k 1, pow_succ, mul_assoc,
      frobeniusRoot_testIdeal_pow_char_mul p hflat hfin I k ((p : ℝ) * c),
      frobeniusRoot_testIdeal_mul_char p hflat hfin I c]

private lemma frobeniusRoot_span_pow_mul_testIdeal {R : Type*} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (g : R) {c : ℝ} (hc : 0 ≤ c) (a k : ℕ) :
    (_root_.Ideal.span {g ^ a} * (_root_.Ideal.span {g}).testIdeal p c).frobeniusRoot p k =
      (_root_.Ideal.span {g}).testIdeal p ((c + a) / (p : ℝ) ^ k) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k
  rw [← testIdeal_span_singleton_add_nat p hflat hfin g hc a]
  conv_lhs => rw [← mul_div_cancel₀ (c + (a : ℝ)) hp_pos.ne']
  exact frobeniusRoot_testIdeal_pow_char_mul p hflat hfin (_root_.Ideal.span {g}) k
    ((c + a) / (p : ℝ) ^ k)

private lemma sub_one_mem_fJumpingNumbers_span_singleton {R : Type*} [CommRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (g : R) {c : ℝ} (hc1 : 1 < c)
    (hc : c ∈ (_root_.Ideal.span {g}).fJumpingNumbers p) :
    c - 1 ∈ (_root_.Ideal.span {g}).fJumpingNumbers p := by
  refine ⟨sub_pos.mpr hc1, fun u hu0 hu_lt hEq ↦ ?_⟩
  have hu1 : 1 ≤ u + 1 := by linarith
  have hEq' : (_root_.Ideal.span {g}).testIdeal p (u + 1) =
      (_root_.Ideal.span {g}).testIdeal p c := by
    rw [testIdeal_span_singleton_sub_one p hflat hfin g hu1,
      testIdeal_span_singleton_sub_one p hflat hfin g hc1.le, add_sub_cancel_right, hEq]
  exact hc.2 (u + 1) (by linarith) (by linarith) hEq'

private lemma sub_nat_mem_fJumpingNumbers_span_singleton {R : Type*} [CommRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (g : R) :
    ∀ (m : ℕ) {c : ℝ}, (m : ℝ) < c → c ∈ (_root_.Ideal.span {g}).fJumpingNumbers p →
      c - (m : ℝ) ∈ (_root_.Ideal.span {g}).fJumpingNumbers p
  | 0, _, _, hc => by simpa using hc
  | m + 1, c, hm, hc => by
    have hm' : (m : ℝ) < c := by
      have : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact this.trans hm
    have hstep := sub_nat_mem_fJumpingNumbers_span_singleton p hflat hfin g m hm' hc
    have hgt1 : 1 < c - (m : ℝ) := by push_cast at hm; linarith
    have hsub := sub_one_mem_fJumpingNumbers_span_singleton p hflat hfin g hgt1 hstep
    have heq : c - ((m + 1 : ℕ) : ℝ) = c - (m : ℝ) - 1 := by push_cast; ring
    rwa [heq]

end PrincipalShiftAndScaling

section NoRationalLeftAccumulation

private lemma exists_pow_mul_coprime (p : ℕ) [Fact p.Prime] :
    ∀ d : ℕ, 0 < d → ∃ e w : ℕ, 0 < w ∧ Nat.Coprime p w ∧ d = p ^ e * w := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have hp : p.Prime := Fact.out
    by_cases hdvd : p ∣ d
    · obtain ⟨d', rfl⟩ := hdvd
      have hd'_pos : 0 < d' := Nat.pos_of_mul_pos_left hd
      have hd'_lt : d' < p * d' := lt_mul_of_one_lt_left hd'_pos hp.one_lt
      obtain ⟨e, w, hw, hcop, hEq⟩ := ih d' hd'_lt hd'_pos
      refine ⟨e + 1, w, hw, hcop, ?_⟩
      rw [hEq, pow_succ', mul_assoc]
    · exact ⟨0, d, hd, hp.coprime_iff_not_dvd.mpr hdvd, by simp⟩

private lemma exists_periodic_rat_rep (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : 0 < q) :
    ∃ e k a m : ℕ, 1 ≤ k ∧ 1 ≤ a ∧ a ≤ p ^ k - 1 ∧
      (p : ℝ) ^ e * (q : ℝ) = (m : ℝ) + (a : ℝ) / ((p ^ k - 1 : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have hden_pos : 0 < q.den := q.den_pos
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  let u : ℕ := q.num.natAbs
  have hu_pos : 0 < u := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hq_real : (q : ℝ) = (u : ℝ) / (q.den : ℝ) := by
    have hnum_cast : (u : ℝ) = (q.num : ℝ) := by
      dsimp only [u]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnum_pos)]
    rw [hnum_cast, Rat.cast_def]
  obtain ⟨e, w, hw_pos, hcop, hden_eq⟩ := exists_pow_mul_coprime p q.den hden_pos
  let k : ℕ := if w = 1 then 1 else Nat.totient w
  have hk_pos : 1 ≤ k := by
    dsimp only [k]
    split_ifs with hw1
    · exact le_rfl
    · exact Nat.totient_pos.mpr hw_pos
  have hp_pow_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp hk_pos)
  have hD_pos : 0 < p ^ k - 1 := Nat.sub_pos_of_lt hp_pow_gt1
  have hw_dvd : w ∣ p ^ k - 1 := by
    by_cases hw1 : w = 1
    · rw [hw1]; exact one_dvd _
    · have hk_eq : k = Nat.totient w := ite_eq_right hw1
      have hmod : p ^ k ≡ 1 [MOD w] := hk_eq ▸ Nat.ModEq.pow_totient hcop
      exact (Nat.modEq_iff_dvd' (Nat.one_le_of_lt hp_pow_gt1)).mp hmod.symm
  obtain ⟨t, ht_eq⟩ := hw_dvd
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht_eq
    omega
  let D : ℕ := p ^ k - 1
  have hut_pos : 1 ≤ u * t := Nat.mul_pos hu_pos ht_pos
  let m : ℕ := (u * t - 1) / D
  let a : ℕ := (u * t - 1) % D + 1
  have ha1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have haD : a ≤ D := Nat.succ_le_of_lt (Nat.mod_lt _ hD_pos)
  have hut_eq : u * t = m * D + a := by
    have hdiv : D * m + (u * t - 1) % D = u * t - 1 := Nat.div_add_mod (u * t - 1) D
    have hmul : m * D = D * m := Nat.mul_comm m D
    dsimp only [a]
    omega
  refine ⟨e, k, a, m, hk_pos, ha1, haD, ?_⟩
  have hD_ne : ((D : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw_pos.ne'
  have hpe_ne : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hden_real : (q.den : ℝ) = (p : ℝ) ^ e * (w : ℝ) := by
    exact_mod_cast hden_eq
  have hD_real : (D : ℝ) = (w : ℝ) * (t : ℝ) := by
    exact_mod_cast ht_eq
  have hut_real : (u : ℝ) * (t : ℝ) = (m : ℝ) * (D : ℝ) + (a : ℝ) := by
    exact_mod_cast hut_eq
  rw [hq_real, hden_real]
  field_simp [hpe_ne, hw_ne, hD_ne]
  calc (u : ℝ) * (D : ℝ) = (u : ℝ) * ((w : ℝ) * (t : ℝ)) := by rw [hD_real]
    _ = ((u : ℝ) * (t : ℝ)) * (w : ℝ) := by ring
    _ = ((m : ℝ) * (D : ℝ) + (a : ℝ)) * (w : ℝ) := by rw [hut_real]
    _ = (w : ℝ) * ((m : ℝ) * ((p ^ k - 1 : ℕ) : ℝ) + (a : ℝ)) := by dsimp only [D]; ring

/-- No positive rational number `q` can be the supremum of a strictly increasing sequence of
$F$-jumping numbers of a principal ideal `Ideal.span {g}` over a Noetherian $F$-finite regular
ring. -/
private theorem not_strictMono_fJumpingNumbers_span_singleton_tendsto_rat
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (g : R)
    (c : ℕ → ℝ) (hc_mono : StrictMono c)
    (hc_mem : ∀ n, c n ∈ (_root_.Ideal.span {g}).fJumpingNumbers p)
    (q : ℚ) (hq_pos : 0 < q) (hc_lt : ∀ n, c n < (q : ℝ))
    (hc_sup : ∀ α : ℝ, α < (q : ℝ) → ∃ n, α < c n) : False := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, k, a, m, hk1, ha1, haD, hrep⟩ := exists_periodic_rat_rep p hq_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp_pos e
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hpk_gt1 : (1 : ℝ) < (p : ℝ) ^ k := by
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp hk1)
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < ((p ^ k - 1 : ℕ) : ℝ) := by
    have : 0 < p ^ k - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp hk1))
    exact Nat.cast_pos.mpr this
  have hD_eq : ((p ^ k - 1 : ℕ) : ℝ) = (p : ℝ) ^ k - 1 := by
    have h1 : 1 ≤ p ^ k := le_of_lt (one_lt_pow₀ hp.one_lt (Nat.pos_iff_ne_zero.mp hk1))
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  let lam : ℝ := (a : ℝ) / ((p ^ k - 1 : ℕ) : ℝ)
  have hlam_pos : 0 < lam := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))) hD_pos
  -- Choose `N₀` such that `(m : ℝ) < p ^ e * c N₀`.
  have hα_lt : (m : ℝ) / (p : ℝ) ^ e < (q : ℝ) := by
    rw [div_lt_iff₀ hpe_pos, mul_comm, hrep]
    linarith
  obtain ⟨N₀, hN₀⟩ := hc_sup ((m : ℝ) / (p : ℝ) ^ e) hα_lt
  have hm_lt_N₀ : (m : ℝ) < (p : ℝ) ^ e * c N₀ := by
    have := (div_lt_iff₀ hpe_pos).mp hN₀
    linarith
  let c' : ℕ → ℝ := fun n ↦ (p : ℝ) ^ e * c (n + N₀) - (m : ℝ)
  have hc'_mono : StrictMono c' := fun i j hij ↦ by
    dsimp only [c']
    have hlt := hc_mono (Nat.add_lt_add_right hij N₀)
    have hmul := mul_lt_mul_of_pos_left hlt hpe_pos
    linarith
  have hc'_pos : ∀ n, 0 < c' n := fun n ↦ by
    dsimp only [c']
    have hle : c N₀ ≤ c (n + N₀) := hc_mono.monotone (Nat.le_add_left N₀ n)
    have hmul : (p : ℝ) ^ e * c N₀ ≤ (p : ℝ) ^ e * c (n + N₀) :=
      mul_le_mul_of_nonneg_left hle hpe_pos.le
    linarith
  have hc'_lt : ∀ n, c' n < lam := fun n ↦ by
    dsimp only [c', lam]
    have hmul : (p : ℝ) ^ e * c (n + N₀) < (p : ℝ) ^ e * (q : ℝ) :=
      mul_lt_mul_of_pos_left (hc_lt (n + N₀)) hpe_pos
    linarith [hrep]
  have hc'_mem : ∀ n, c' n ∈ (_root_.Ideal.span {g}).fJumpingNumbers p := fun n ↦ by
    have hscaled : (p : ℝ) ^ e * c (n + N₀) ∈ (_root_.Ideal.span {g}).fJumpingNumbers p :=
      pow_char_mul_mem_fJumpingNumbers p hflat hfin (hc_mem (n + N₀)) e
    have hgt : (m : ℝ) < (p : ℝ) ^ e * c (n + N₀) := by
      have := hc'_pos n
      dsimp only [c'] at this
      linarith
    exact sub_nat_mem_fJumpingNumbers_span_singleton p hflat hfin g m hgt hscaled
  have hc'_sup : ∀ α : ℝ, α < lam → ∃ n, α < c' n := fun α hα ↦ by
    have hβ : (α + (m : ℝ)) / (p : ℝ) ^ e < (q : ℝ) := by
      rw [div_lt_iff₀ hpe_pos, mul_comm, hrep]
      dsimp only [lam] at hα
      linarith
    obtain ⟨n₁, hn₁⟩ := hc_sup _ hβ
    have hmul : α + (m : ℝ) < (p : ℝ) ^ e * c n₁ := by
      have := (div_lt_iff₀ hpe_pos).mp hn₁
      linarith
    refine ⟨n₁, ?_⟩
    dsimp only [c']
    have hle : c n₁ ≤ c (n₁ + N₀) := hc_mono.monotone (Nat.le_add_right n₁ N₀)
    have hmul' : (p : ℝ) ^ e * c n₁ ≤ (p : ℝ) ^ e * c (n₁ + N₀) :=
      mul_le_mul_of_nonneg_left hle hpe_pos.le
    linarith
  -- Apply Cartier module DCC up to nilpotence to `J n = testIdeal (c' n)`.
  let J : ℕ → _root_.Ideal R := fun n ↦ (_root_.Ideal.span {g}).testIdeal p (c' n)
  have hJ_anti : Antitone J := fun i j hij ↦
    (_root_.Ideal.span {g}).testIdeal_anti p (hc'_mono.monotone hij)
  have hlam_eq : lam + (a : ℝ) = (p : ℝ) ^ k * lam := by
    dsimp only [lam]
    rw [hD_eq]
    have hne : (p : ℝ) ^ k - 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hJ_stab : ∀ n, (_root_.Ideal.span {g ^ a} * J n).frobeniusRoot p k ≤ J n := fun n ↦ by
    dsimp only [J]
    rw [frobeniusRoot_span_pow_mul_testIdeal p hflat hfin g (hc'_pos n).le a k]
    refine (_root_.Ideal.span {g}).testIdeal_anti p ?_
    rw [le_div_iff₀ hpk_pos]
    have hlt := hc'_lt n
    have : (p : ℝ) ^ k * c' n - c' n = ((p : ℝ) ^ k - 1) * c' n := by ring
    have h1 : ((p : ℝ) ^ k - 1) * c' n < ((p : ℝ) ^ k - 1) * lam :=
      mul_lt_mul_of_pos_left hlt (by linarith)
    have h2 : ((p : ℝ) ^ k - 1) * lam = (a : ℝ) := by
      dsimp only [lam]
      rw [hD_eq]
      exact mul_div_cancel₀ (a : ℝ) (by linarith)
    linarith
  obtain ⟨N, e₀, hNe₀⟩ := frobeniusRoot_mul_dcc_up_to_nilpotence p k hk1 hflat hfin (g ^ a)
    J hJ_anti hJ_stab
  let Φ : _root_.Ideal R → _root_.Ideal R :=
    fun I ↦ (_root_.Ideal.span {g ^ a} * I).frobeniusRoot p k
  have hΦ_iter : ∀ t : ℕ,
      Φ^[t] (J N) = (_root_.Ideal.span {g}).testIdeal p
        (lam - (lam - c' N) / (p : ℝ) ^ (t * k)) := by
    intro t
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, zero_mul, pow_zero, div_one, sub_sub_cancel]
      rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply', iht]
      have hα_nonneg : 0 ≤ lam - (lam - c' N) / (p : ℝ) ^ (t * k) := by
        have hpow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ (t * k) :=
          one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
        have hdiff_pos : 0 < lam - c' N := sub_pos.mpr (hc'_lt N)
        have hdiv_le : (lam - c' N) / (p : ℝ) ^ (t * k) ≤ lam - c' N :=
          div_le_self hdiff_pos.le hpow_ge1
        linarith [hc'_pos N]
      dsimp only [Φ]
      rw [frobeniusRoot_span_pow_mul_testIdeal p hflat hfin g hα_nonneg a k]
      congr 1
      have hptk_ne : (p : ℝ) ^ (t * k) ≠ 0 := (pow_pos hp_pos (t * k)).ne'
      have hpk_ne : (p : ℝ) ^ k ≠ 0 := hpk_pos.ne'
      have hexp : (t + 1) * k = t * k + k := by ring
      rw [hexp, pow_add]
      field_simp [hptk_ne, hpk_ne]
      linear_combination (p : ℝ) ^ (t * k) * hlam_eq
  let α₀ : ℝ := lam - (lam - c' N) / (p : ℝ) ^ (e₀ * k)
  have hα₀_lt : α₀ < lam := by
    dsimp only [α₀]
    have hpos : 0 < (lam - c' N) / (p : ℝ) ^ (e₀ * k) :=
      div_pos (sub_pos.mpr (hc'_lt N)) (pow_pos hp_pos (e₀ * k))
    linarith
  obtain ⟨n₁, hn₁⟩ := hc'_sup α₀ hα₀_lt
  let n : ℕ := max N n₁
  have hα₀_lt_cn : α₀ < c' n :=
    lt_of_lt_of_le hn₁ (hc'_mono.monotone (le_max_right N n₁))
  have hle1 : J n ≤ J (n + 1) := by
    have hstep1 : J n ≤ (_root_.Ideal.span {g}).testIdeal p α₀ :=
      (_root_.Ideal.span {g}).testIdeal_anti p hα₀_lt_cn.le
    have hstep2 : (_root_.Ideal.span {g}).testIdeal p α₀ = Φ^[e₀] (J N) := (hΦ_iter e₀).symm
    have hstep3 : Φ^[e₀] (J N) ≤ J (n + 1) :=
      hNe₀ (n + 1) (le_trans (le_max_left N n₁) (Nat.le_succ n))
    exact hstep1.trans (hstep2.le.trans hstep3)
  have hEq : J n = J (n + 1) := le_antisymm hle1 (hJ_anti (Nat.le_succ n))
  exact (hc'_mem (n + 1)).2 (c' n) (hc'_pos n).le (hc'_mono (Nat.lt_succ_self n)) hEq

end NoRationalLeftAccumulation

section LocalizationFrobeniusAndKrullDim

private lemma frobenius_flat_localization_atPrime {R : Type u} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) (P : _root_.Ideal R) [P.IsPrime]
    [CharP (Localization.AtPrime P) p] :
    (frobenius (Localization.AtPrime P) p).Flat := by
  have hp : p.Prime := Fact.out
  have hQ : P.comap (frobenius R p) = P :=
    _root_.Ideal.ext fun _ ↦ Ideal.IsPrime.pow_mem_iff_mem ‹P.IsPrime› p hp.pos
  have hloc_flat : (Localization.localRingHom P P (frobenius R p) hQ.symm).Flat :=
    hflat.localRingHom P P hQ.symm
  have heq : Localization.localRingHom P P (frobenius R p) hQ.symm =
      frobenius (Localization.AtPrime P) p :=
    IsLocalization.ringHom_ext P.primeCompl <| RingHom.ext fun a ↦ by
      simp [Localization.localRingHom_to_map, frobenius_def]
  rwa [heq] at hloc_flat

private lemma exists_finset_gen_of_moduleFinite {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    ∃ T : Finset S, ∀ x : S, ∃ c : T → R, x = ∑ s : T, algebraMap R S (c s) * s.1 := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := S)
  refine ⟨T, fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span R (T : Set S) := hT.symm ▸ Submodule.mem_top
  rw [Finsupp.mem_span_iff_linearCombination] at hx
  obtain ⟨l, hl⟩ := hx
  refine ⟨fun s ↦ l s, ?_⟩
  rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.smul_def]
  · intro s; simp

private lemma moduleFinite_of_finset_gen {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (T : Finset S) (hT : ∀ x : S, ∃ c : T → R, x = ∑ s : T, algebraMap R S (c s) * s.1) :
    Module.Finite R S := by
  refine ⟨⟨T, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  obtain ⟨c, rfl⟩ := hT x
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span s.2)

private lemma exists_finset_frobenius_gen {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime]
    [CharP R p] (hfin : (frobenius R p).Finite) :
    ∃ S : Finset R, ∀ x : R, ∃ c : S → R, x = ∑ s : S, (c s) ^ p * s.1 := by
  obtain ⟨S, hS⟩ := @exists_finset_gen_of_moduleFinite R R _ _ (frobenius R p).toAlgebra hfin
  refine ⟨S, fun x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hS x
  refine ⟨c, ?_⟩
  simpa only [RingHom.algebraMap_toAlgebra, frobenius_def] using hc

private lemma localization_atPrime_frobenius_decomp {R : Type u} [CommRing R] (p : ℕ)
    [Fact p.Prime] (P : _root_.Ideal R) [P.IsPrime]
    (S : Finset R) (hS : ∀ x : R, ∃ c : S → R, x = ∑ s : S, (c s) ^ p * s.1)
    (x : Localization.AtPrime P) :
    ∃ c : S → Localization.AtPrime P,
      x = ∑ s : S, (c s) ^ p * algebraMap R (Localization.AtPrime P) s.1 := by
  have hp : p.Prime := Fact.out
  let A := Localization.AtPrime P
  obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨c, hc⟩ := hS (r * u.1 ^ (p - 1))
  refine ⟨fun s ↦ IsLocalization.mk' A (c s) u, ?_⟩
  have hmul : algebraMap R A u.1 ^ p * IsLocalization.mk' A r u =
      algebraMap R A (r * u.1 ^ (p - 1)) := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    calc algebraMap R A u.1 ^ p * IsLocalization.mk' A r u
        = algebraMap R A u.1 ^ (p - 1) * (algebraMap R A u.1 * IsLocalization.mk' A r u) := by
          conv_lhs => rw [hp1, pow_succ]
          ring
      _ = algebraMap R A u.1 ^ (p - 1) * algebraMap R A r := by
          rw [IsLocalization.mk'_spec' A r u]
      _ = algebraMap R A (r * u.1 ^ (p - 1)) := by
          rw [map_mul, map_pow, mul_comm]
  have hu_unit : IsUnit (algebraMap R A u.1 ^ p) :=
    (IsLocalization.map_units A u).pow p
  refine hu_unit.mul_left_cancel ?_
  rw [hmul, hc, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only
  rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, IsLocalization.mk'_spec' A (c s) u]

private lemma frobenius_finite_localization_atPrime {R : Type u} [CommRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] (hfin : (frobenius R p).Finite) (P : _root_.Ideal R) [P.IsPrime]
    [CharP (Localization.AtPrime P) p] :
    (frobenius (Localization.AtPrime P) p).Finite := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_frobenius_gen p hfin
  let A := Localization.AtPrime P
  let T : Finset A := S.image (algebraMap R A)
  refine @moduleFinite_of_finset_gen A A _ _ (frobenius A p).toAlgebra T fun x ↦ ?_
  obtain ⟨c, hx⟩ := localization_atPrime_frobenius_decomp p P S hS x
  have hsum_eq : ∑ s : S, (c s) ^ p * algebraMap R A s.1 =
      ∑ t : T, (∑ s : S, if algebraMap R A s.1 = t.1 then c s else 0) ^ p * t.1 := by
    have hpow : ∀ t : T, (∑ s : S, if algebraMap R A s.1 = t.1 then c s else 0) ^ p =
        ∑ s : S, if algebraMap R A s.1 = t.1 then (c s) ^ p else 0 := fun t ↦ by
      change frobenius A p (∑ s : S, if algebraMap R A s.1 = t.1 then c s else 0) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp [frobenius_def, (Fact.out : p.Prime).ne_zero]
    have h0 : ∑ t : T, (∑ s : S, if algebraMap R A s.1 = t.1 then (c s) ^ p else 0) * t.1 =
        ∑ s : S, (c s) ^ p * algebraMap R A s.1 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmem : algebraMap R A s.1 ∈ T := Finset.mem_image_of_mem _ s.2
      rw [Finset.sum_eq_single ⟨algebraMap R A s.1, hmem⟩]
      · simp
      · intro t _ ht
        have hne : algebraMap R A s.1 ≠ t.1 := fun h ↦ ht (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpow]
    exact h0.symm
  refine ⟨fun t ↦ ∑ s : S, if algebraMap R A s.1 = t.1 then c s else 0, ?_⟩
  rw [hx, hsum_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  change _ = (frobenius A p) _ * t.1
  rw [frobenius_def]

private lemma length_le_card_of_span_range {A k Q : Type*} [CommRing A] [Field k]
    [AddCommGroup Q] [Module A Q] [Module k Q]
    (hcompat : ∀ (c : k) (N : Submodule A Q) (x : Q), x ∈ N → c • x ∈ N)
    {ι : Type*} [Fintype ι] (gens : ι → Q)
    (hgen : ∀ q : Q, ∃ c : ι → k, q = ∑ i : ι, c i • gens i) :
    Module.length A Q ≤ Fintype.card ι := by
  classical
  have hlen_le : Module.length A Q ≤ Module.length k Q := by
    let emb : Submodule A Q ↪o Submodule k Q :=
      { toFun := fun N ↦
          { carrier := N
            zero_mem' := N.zero_mem
            add_mem' := N.add_mem
            smul_mem' := fun c x hx ↦ hcompat c N x hx }
        inj' := fun N₁ N₂ h ↦ by
          ext x
          exact Set.ext_iff.mp (congrArg SetLike.coe h) x
        map_rel_iff' := fun {N₁ N₂} ↦ Iff.rfl }
    rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
    exact Order.krullDim_le_of_orderEmbedding emb
  have hspan : Submodule.span k (Set.range gens) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨c, rfl⟩ := hgen q
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfinK : Module.Finite k Q := by
    refine ⟨⟨Finset.univ.image gens, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hspan
  have hsurj : Function.Surjective (Fintype.linearCombination k gens) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact hspan
  have hfinrank_le : Module.finrank k Q ≤ Fintype.card ι := by
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa [Module.finrank_fintype_fun_eq_card] using hle
  calc Module.length A Q ≤ Module.length k Q := hlen_le
    _ = Module.finrank k Q := Module.length_eq_finrank k Q
    _ ≤ Fintype.card ι := Nat.cast_le.mpr hfinrank_le

/-- **Kunz (1976, Proposition 1.1)**: every Noetherian commutative ring `R` of prime
characteristic `p` with flat and finite Frobenius has finite Krull dimension, bounded by the size
of any finite generating set of `F_* R` over `R`. -/
private theorem exists_ringKrullDim_le_nat {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) :
    ∃ d : ℕ, ringKrullDim R ≤ (d : ℕ∞) := by
  have hp : p.Prime := Fact.out
  obtain ⟨S, hS⟩ := exists_finset_frobenius_gen p hfin
  refine ⟨S.card, (ringKrullDim_le_iff_height_le (S.card : ℕ∞)).mpr fun P hP ↦ ?_⟩
  let A := Localization.AtPrime P
  have : CharP A p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr <| by
      rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]
  have hreg : IsRegularRing R := IsRegularRing.of_flat_frobenius p hflat
  have hregA : IsRegularLocalRing A := isRegularRing_iff.mp hreg P
  let m : _root_.Ideal A := IsLocalRing.maximalIdeal A
  let I : _root_.Ideal A := m.map (frobenius A p)
  let Q := A ⧸ I
  let k := A ⧸ m
  have : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal A
  have hlenA : Module.length A Q = (p : ℕ∞) ^ m.spanFinrank := by
    have h1 := IsRegularLocalRing.length_quotient_map_iterateFrobenius (R := A) p 1
    rw [iterateFrobenius_one, mul_one] at h1
    exact h1
  -- Equip `Q` with a `k`-vector space structure via `a mod m ↦ a^p mod m^[p]`.
  let φ_hom : k →+* Q :=
    _root_.Ideal.Quotient.lift m ((_root_.Ideal.Quotient.mk I).comp (frobenius A p)) fun a ha ↦ by
      rw [RingHom.comp_apply, _root_.Ideal.Quotient.eq_zero_iff_mem]
      exact _root_.Ideal.mem_map_of_mem (frobenius A p) ha
  let instFieldK : Field k := _root_.Ideal.Quotient.field m
  let instModK : Module k Q := φ_hom.toModule
  have hsmulK : ∀ (a : A) (q : Q),
      instModK.smul (_root_.Ideal.Quotient.mk m a) q = (a ^ p) • q := by
    intro a q
    obtain ⟨b, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
    change φ_hom (_root_.Ideal.Quotient.mk m a) * _root_.Ideal.Quotient.mk I b =
      (a ^ p) • _root_.Ideal.Quotient.mk I b
    change _root_.Ideal.Quotient.mk I (frobenius A p a) * _root_.Ideal.Quotient.mk I b =
      _root_.Ideal.Quotient.mk I (a ^ p) * _root_.Ideal.Quotient.mk I b
    rw [frobenius_def]
  have hlen_le_card : Module.length A Q ≤ S.card := by
    have hbound := @length_le_card_of_span_range A k Q _ instFieldK _ _ instModK
      (fun c N x hx ↦ by
        obtain ⟨a, rfl⟩ := _root_.Ideal.Quotient.mk_surjective c
        change instModK.smul (_root_.Ideal.Quotient.mk m a) x ∈ N
        rw [hsmulK a x]
        exact N.smul_mem (a ^ p) hx)
      S _ (fun s ↦ _root_.Ideal.Quotient.mk I (algebraMap R A s.1))
      (fun q ↦ by
        obtain ⟨x, rfl⟩ := _root_.Ideal.Quotient.mk_surjective q
        obtain ⟨c, hx⟩ := localization_atPrime_frobenius_decomp p P S hS x
        refine ⟨fun s ↦ _root_.Ideal.Quotient.mk m (c s), ?_⟩
        rw [hx, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change _root_.Ideal.Quotient.mk I ((c s) ^ p * algebraMap R A s.1) =
          instModK.smul (_root_.Ideal.Quotient.mk m (c s))
            (_root_.Ideal.Quotient.mk I (algebraMap R A s.1))
        rw [hsmulK (c s)]
        change _root_.Ideal.Quotient.mk I ((c s) ^ p * algebraMap R A s.1) =
          _root_.Ideal.Quotient.mk I ((c s) ^ p) * _root_.Ideal.Quotient.mk I (algebraMap R A s.1)
        rw [map_mul])
    simpa [Fintype.card_coe] using hbound
  have hpow_le : p ^ m.spanFinrank ≤ S.card := by
    have hENat : ((p ^ m.spanFinrank : ℕ) : ℕ∞) ≤ (S.card : ℕ∞) := by
      calc ((p ^ m.spanFinrank : ℕ) : ℕ∞)
          = (p : ℕ∞) ^ m.spanFinrank := by push_cast; rfl
        _ = Module.length A Q := hlenA.symm
        _ ≤ (S.card : ℕ∞) := hlen_le_card
    exact Nat.cast_le.mp hENat
  have hspan_le : m.spanFinrank ≤ S.card :=
    le_trans (Nat.lt_pow_self hp.one_lt).le hpow_le
  have hdimA : ringKrullDim A = (m.spanFinrank : WithBot ℕ∞) :=
    hregA.spanFinrank_maximalIdeal.symm
  have hheight : (P.height : WithBot ℕ∞) = ringKrullDim A :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height P A).symm
  rw [hheight, hdimA]
  exact_mod_cast hspan_le

end LocalizationFrobeniusAndKrullDim

section DimensionInduction

private lemma exists_strictMono_of_infinite_no_strictAnti {S : Set ℝ} (hS_inf : S.Infinite)
    (hno_anti : ¬ ∃ a : ℕ → ℝ, StrictAnti a ∧ ∀ n, a n ∈ S) :
    ∃ c : ℕ → ℝ, StrictMono c ∧ ∀ n, c n ∈ S := by
  classical
  have hex_min : ∀ T : Set ℝ, T ⊆ S → T.Nonempty → ∃ x ∈ T, ∀ y ∈ T, x ≤ y := by
    intro T hTS hTne
    by_contra hno
    push Not at hno
    choose f hfT hflt using hno
    obtain ⟨x₀, hx₀⟩ := hTne
    let rec_seq : ℕ → {x : ℝ // x ∈ T} := fun n ↦
      Nat.rec ⟨x₀, hx₀⟩ (fun _ prev ↦ ⟨f prev.1 prev.2, hfT prev.1 prev.2⟩) n
    refine hno_anti ⟨fun n ↦ (rec_seq n).1, ?_, fun n ↦ hTS (rec_seq n).2⟩
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    exact hflt (rec_seq n).1 (rec_seq n).2
  have hstep : ∀ F : Finset ℝ, ∃ x ∈ S \ (F : Set ℝ), ∀ y ∈ S \ (F : Set ℝ), x ≤ y := fun F ↦
    hex_min (S \ (F : Set ℝ)) Set.sdiff_subset (hS_inf.sdiff (F.finite_toSet)).nonempty
  choose pick hpick_mem hpick_min using hstep
  let seq : ℕ → Finset ℝ × ℝ := fun n ↦
    Nat.rec (∅, pick ∅)
      (fun _ prev ↦ (insert prev.2 prev.1, pick (insert prev.2 prev.1))) n
  let c : ℕ → ℝ := fun n ↦ (seq n).2
  have hF_mem : ∀ n k, k < n → c k ∈ (seq n).1 := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      change c k ∈ insert (seq n).2 (seq n).1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih k hlt)
      · exact Finset.mem_insert_self _ _
  have hF_mono : ∀ {n m}, n ≤ m → (seq n).1 ⊆ (seq m).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hc_mem_diff : ∀ n, c n ∈ S \ ((seq n).1 : Set ℝ) := fun n ↦ by
    cases n with
    | zero => exact hpick_mem ∅
    | succ n => exact hpick_mem (insert (seq n).2 (seq n).1)
  have hc_min : ∀ n y, y ∈ S \ ((seq n).1 : Set ℝ) → c n ≤ y := fun n y hy ↦ by
    cases n with
    | zero => exact hpick_min ∅ y hy
    | succ n => exact hpick_min (insert (seq n).2 (seq n).1) y hy
  refine ⟨c, ?_, fun n ↦ (hc_mem_diff n).1⟩
  intro n m hnm
  have hcm_not : c m ∉ (seq m).1 := (hc_mem_diff m).2
  have hcm_not_n : c m ∉ (seq n).1 := fun h ↦ hcm_not (hF_mono hnm.le h)
  have hle : c n ≤ c m := hc_min n (c m) ⟨(hc_mem_diff m).1, hcm_not_n⟩
  have hne : c n ≠ c m := fun h ↦ hcm_not (h ▸ hF_mem m n hnm)
  exact lt_of_le_of_ne hle hne

private lemma isArtinian_quotient_of_isArtinianRing_quotient {R : Type u} [CommRing R]
    [IsNoetherianRing R] (I J₀ J₁ : _root_.Ideal R) (hcolon : I ≤ J₁.colon (J₀ : Set R))
    (hart : IsArtinianRing (R ⧸ I)) :
    IsArtinian R (J₀ ⧸ Submodule.comap J₀.subtype J₁) := by
  let K : Submodule R J₀ := Submodule.comap J₀.subtype J₁
  let Q := J₀ ⧸ K
  have hartR_quot : IsArtinian R (R ⧸ I) :=
    isArtinian_of_surjective_algebraMap (S := R) (R := R ⧸ I) (M := R ⧸ I)
      _root_.Ideal.Quotient.mk_surjective
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J₀ : J₀.FG)
  let mkQ : J₀ →ₗ[R] Q := K.mkQ
  let g_lin : s → (R ⧸ I) →ₗ[R] Q := fun i ↦
    I.liftQ
      { toFun := fun r ↦ mkQ ⟨r * i.1, J₀.mul_mem_left r (hs ▸ Submodule.subset_span i.2)⟩
        map_add' := fun r₁ r₂ ↦ by
          rw [← map_add]
          congr 1
          ext
          exact add_mul r₁ r₂ i.1
        map_smul' := fun r₁ r₂ ↦ by
          rw [RingHom.id_apply, ← map_smul]
          congr 1
          ext
          exact mul_assoc r₁ r₂ i.1 }
      (fun r hr ↦ by
        rw [LinearMap.mem_ker]
        change K.mkQ ⟨r * i.1, J₀.mul_mem_left r (hs ▸ Submodule.subset_span i.2)⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_colon.mp (hcolon hr) i.1 (hs ▸ Submodule.subset_span i.2))
  let Φ : (s → (R ⧸ I)) →ₗ[R] Q :=
    { toFun := fun v ↦ ∑ i : s, g_lin i (v i)
      map_add' := fun v w ↦ by
        simp only [Pi.add_apply, map_add]
        exact Finset.sum_add_distrib
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
        exact Finset.smul_sum.symm }
  have hΦ_surj : Function.Surjective Φ := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      have hx : x.1 ∈ Submodule.span R (s : Set R) := hs.symm ▸ x.2
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨l, hl⟩ := hx
      refine ⟨fun i ↦ _root_.Ideal.Quotient.mk I (l i), ?_⟩
      dsimp only [Φ]
      have hsum : (∑ i : s, g_lin i (_root_.Ideal.Quotient.mk I (l i))) =
          mkQ ⟨∑ i : s, l i * i.1, J₀.sum_mem fun i _ ↦
            J₀.mul_mem_left (l i) (hs ▸ Submodule.subset_span i.2)⟩ := by
        have hcoe : (⟨∑ i : s, l i * i.1, J₀.sum_mem fun i _ ↦
            J₀.mul_mem_left (l i) (hs ▸ Submodule.subset_span i.2)⟩ : J₀) =
            ∑ i : s, (⟨l i * i.1,
              J₀.mul_mem_left (l i) (hs ▸ Submodule.subset_span i.2)⟩ : J₀) := by
          ext
          simp
        rw [hcoe, map_sum]
        rfl
      change (∑ i : s, g_lin i (_root_.Ideal.Quotient.mk I (l i))) = mkQ x
      rw [hsum]
      congr 1
      ext
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
      · rfl
      · intro i; simp
  have : IsArtinian R (s → (R ⧸ I)) := isArtinian_pi
  exact isArtinian_of_surjective (s → (R ⧸ I)) Φ hΦ_surj

private lemma fJumpingNumbers_span_singleton_locallyFinite_of_Iic_one {R : Type u} [CommRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat)
    (hfin : (frobenius R p).Finite) (g : R)
    (h1 : ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Finite) (B : ℝ) :
    ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic B).Finite := by
  by_cases hB : B ≤ 1
  · exact h1.subset (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hB))
  · let N : ℕ := ⌈B⌉₊
    have hB_le_N : B ≤ (N : ℝ) := Nat.le_ceil B
    have hsub : (_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic B ⊆
        ⋃ m ∈ Finset.range N,
          ((fun x : ℝ ↦ x + (m : ℝ)) ''
            ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ))) := by
      intro c ⟨hc_mem, hc_le⟩
      have hc_pos : 0 < c := hc_mem.1
      have hc_le_N : c ≤ (N : ℝ) := hc_le.trans hB_le_N
      let m : ℕ := ⌈c⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈c⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hc_pos).ne'
      have hm_lt_c : (m : ℝ) < c := by
        by_contra h
        push Not at h
        have hle : ⌈c⌉₊ ≤ m := Nat.ceil_le.mpr h
        dsimp only [m] at hle
        omega
      have hc_le_m1 : c ≤ (m : ℝ) + 1 := by
        have hEq : ((m + 1 : ℕ) : ℝ) = (⌈c⌉₊ : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hceil_pos
        have hle := Nat.le_ceil c
        push_cast at hEq
        linarith
      have hm_lt_N : m < N := by
        have hceil_le : ⌈c⌉₊ ≤ N := Nat.ceil_le.mpr hc_le_N
        omega
      refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm_lt_N, c - (m : ℝ), ?_, by ring⟩
      refine ⟨sub_nat_mem_fJumpingNumbers_span_singleton p hflat hfin g m hm_lt_c hc_mem, ?_⟩
      change c - (m : ℝ) ≤ 1
      linarith
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun _ _ ↦ h1.image _).subset hsub

private theorem fJumpingNumbers_span_singleton_Iic_one_finite_of_dim_le :
    ∀ (d : ℕ) {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      (frobenius R p).Flat → (frobenius R p).Finite →
      ringKrullDim R ≤ (d : ℕ∞) → ∀ g : R,
        ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Finite := by
  intro d
  induction d with
  | zero =>
    intro R _ _ p _ _ hflat hfin hdim g
    have hkrull0 : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by simpa using hdim)
    have hart : IsArtinianRing R := isArtinianRing_iff_krullDimLE_zero.mpr hkrull0
    by_contra hinf
    have hS_inf : ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Infinite := hinf
    have hno_anti : ¬ ∃ a : ℕ → ℝ, StrictAnti a ∧
        ∀ n, a n ∈ (_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ) := by
      rintro ⟨a, ha_anti, ha_mem⟩
      let seq : ℕ →o _root_.Ideal R :=
        ⟨fun n ↦ (_root_.Ideal.span {g}).testIdeal p (a n),
          fun i j hij ↦ (_root_.Ideal.span {g}).testIdeal_anti p (ha_anti.antitone hij)⟩
      obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
      have hEq : (_root_.Ideal.span {g}).testIdeal p (a (n + 1)) =
          (_root_.Ideal.span {g}).testIdeal p (a n) := (hn (n + 1) (Nat.le_succ n)).symm
      exact (ha_mem n).1.2 (a (n + 1)) (ha_mem (n + 1)).1.1.le (ha_anti (Nat.lt_succ_self n)) hEq
    obtain ⟨c, hc_mono, hc_mem⟩ := exists_strictMono_of_infinite_no_strictAnti hS_inf hno_anti
    let desc : ℕ →o (_root_.Ideal R)ᵒᵈ :=
      ⟨fun n ↦ OrderDual.toDual ((_root_.Ideal.span {g}).testIdeal p (c n)),
        fun i j hij ↦ (_root_.Ideal.span {g}).testIdeal_anti p (hc_mono.monotone hij)⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes desc
    have hEq : (_root_.Ideal.span {g}).testIdeal p (c n) =
        (_root_.Ideal.span {g}).testIdeal p (c (n + 1)) := hn (n + 1) (Nat.le_succ n)
    exact (hc_mem (n + 1)).1.2 (c n) (hc_mem n).1.1.le (hc_mono (Nat.lt_succ_self n)) hEq
  | succ d ih =>
    intro R _ _ p _ _ hflat hfin hdim g
    by_contra hinf
    have hS_inf : ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Infinite := hinf
    have hno_anti : ¬ ∃ a : ℕ → ℝ, StrictAnti a ∧
        ∀ n, a n ∈ (_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ) := by
      rintro ⟨a, ha_anti, ha_mem⟩
      let seq : ℕ →o _root_.Ideal R :=
        ⟨fun n ↦ (_root_.Ideal.span {g}).testIdeal p (a n),
          fun i j hij ↦ (_root_.Ideal.span {g}).testIdeal_anti p (ha_anti.antitone hij)⟩
      obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance seq
      have hEq : (_root_.Ideal.span {g}).testIdeal p (a (n + 1)) =
          (_root_.Ideal.span {g}).testIdeal p (a n) := (hn (n + 1) (Nat.le_succ n)).symm
      exact (ha_mem n).1.2 (a (n + 1)) (ha_mem (n + 1)).1.1.le (ha_anti (Nat.lt_succ_self n)) hEq
    obtain ⟨c, hc_mono, hc_mem⟩ := exists_strictMono_of_infinite_no_strictAnti hS_inf hno_anti
    have hbdd : BddAbove (Set.range c) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hc_mem n).2⟩
    let lam : ℝ := ⨆ n, c n
    have hc_lt_lam : ∀ n, c n < lam := fun n ↦
      lt_of_lt_of_le (hc_mono (Nat.lt_succ_self n)) (le_ciSup hbdd (n + 1))
    have hlam_pos : 0 < lam := lt_trans (hc_mem 0).1.1 (hc_lt_lam 0)
    have hc_sup : ∀ α : ℝ, α < lam → ∃ n, α < c n := fun α hα ↦
      (lt_ciSup_iff hbdd).mp hα
    -- Step 1: `lam` cannot be rational.
    have hlam_irr : ¬ ∃ q : ℚ, (q : ℝ) = lam := by
      rintro ⟨q, hq_eq⟩
      have hq_pos : 0 < q := by
        exact_mod_cast hq_eq.symm ▸ hlam_pos
      exact not_strictMono_fJumpingNumbers_span_singleton_tendsto_rat p hflat hfin g c hc_mono
        (fun n ↦ (hc_mem n).1) q hq_pos (fun n ↦ hq_eq.symm ▸ hc_lt_lam n)
        (fun α hα ↦ hc_sup α (hq_eq ▸ hα))
    -- Step 2: Colon ideals `I n = J_lim.colon (J n)` stabilize at some `N`.
    let J : ℕ → _root_.Ideal R := fun n ↦ (_root_.Ideal.span {g}).testIdeal p (c n)
    let J_lim : _root_.Ideal R := (_root_.Ideal.span {g}).testIdeal p lam
    let I_seq : ℕ →o _root_.Ideal R :=
      ⟨fun n ↦ J_lim.colon (J n : Set R), fun i j hij ↦
        Submodule.colon_mono le_rfl
          ((_root_.Ideal.span {g}).testIdeal_anti p (hc_mono.monotone hij))⟩
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I_seq
    let I₀ : _root_.Ideal R := I_seq N
    -- Step 3: Every prime ideal `P ≥ I₀` is maximal.
    have hprime_max : ∀ P : _root_.Ideal R, P.IsPrime → I₀ ≤ P → P.IsMaximal := by
      intro P hP hI₀P
      by_contra hnot_max
      obtain ⟨Q, hQ_max, hPQ⟩ := P.exists_le_maximal hP.ne_top
      have hPQ_lt : P < Q := lt_of_le_of_ne hPQ fun hEq ↦ hnot_max (hEq ▸ hQ_max)
      have hQ_prime : Q.IsPrime := hQ_max.isPrime
      have hQ_le : (Q.height : WithBot ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) :=
        (_root_.Ideal.height_le_ringKrullDim_of_isPrime (I := Q)).trans hdim
      have hQ_enat : Q.height ≤ (d + 1 : ℕ) := by exact_mod_cast hQ_le
      have hQ_fin : Q.FiniteHeight :=
        Q.finiteHeight_iff.mpr (Or.inr (lt_of_le_of_lt hQ_enat (ENat.natCast_lt_top (d + 1))).ne)
      have hP_lt_Q : P.height < Q.height :=
        _root_.Ideal.height_strict_mono_of_isPrime_of_isPrime hPQ_lt
      have hP_le_d : P.height ≤ (d : ℕ∞) := by
        have hlt : P.height < ((d + 1 : ℕ) : ℕ∞) := lt_of_lt_of_le hP_lt_Q hQ_enat
        rw [Nat.cast_succ] at hlt
        exact Order.le_of_lt_add_one hlt
      let A := Localization.AtPrime P
      have hp : p.Prime := Fact.out
      have : IsNoetherianRing A := IsLocalization.isNoetherianRing P.primeCompl A inferInstance
      have : CharP A p :=
        (CharP.charP_iff_prime_eq_zero hp).mpr <| by
          rw [← map_natCast (algebraMap R A), CharP.cast_eq_zero, map_zero]
      have hflatA : (frobenius A p).Flat := frobenius_flat_localization_atPrime p hflat P
      have hfinA : (frobenius A p).Finite := frobenius_finite_localization_atPrime p hfin P
      have hdimA : ringKrullDim A ≤ (d : ℕ∞) := by
        rw [IsLocalization.AtPrime.ringKrullDim_eq_height P A]
        exact_mod_cast hP_le_d
      let gA : A := algebraMap R A g
      have h1A : ((_root_.Ideal.span {gA}).fJumpingNumbers p ∩ Set.Iic (1 : ℝ)).Finite :=
        ih p hflatA hfinA hdimA gA
      have hlocA : ∀ B : ℝ, ((_root_.Ideal.span {gA}).fJumpingNumbers p ∩ Set.Iic B).Finite :=
        fJumpingNumbers_span_singleton_locallyFinite_of_Iic_one p hflatA hfinA gA h1A
      have hnot_jump : lam ∉ (_root_.Ideal.span {gA}).fJumpingNumbers p := by
        intro hmem
        obtain ⟨q, _, hq⟩ := fJumpingNumbers_rat_of_locallyFinite p hflatA hfinA
          (_root_.Ideal.span {gA}) hlocA lam hmem
        exact hlam_irr ⟨q, hq⟩
      have hex_eq : ∃ c' : ℝ, 0 ≤ c' ∧ c' < lam ∧
          (_root_.Ideal.span {gA}).testIdeal p c' = (_root_.Ideal.span {gA}).testIdeal p lam := by
        by_contra hno
        push Not at hno
        exact hnot_jump ⟨hlam_pos, hno⟩
      obtain ⟨c', _, hc'_lt, hc'_eq⟩ := hex_eq
      obtain ⟨m, hm⟩ := hc_sup c' hc'_lt
      let n : ℕ := max N m
      have hc'_lt_cn : c' < c n := lt_of_lt_of_le hm (hc_mono.monotone (le_max_right N m))
      have hcn_lt_lam : c n < lam := hc_lt_lam n
      have hA_eq : (_root_.Ideal.span {gA}).testIdeal p (c n) =
          (_root_.Ideal.span {gA}).testIdeal p lam :=
        le_antisymm
          (((_root_.Ideal.span {gA}).testIdeal_anti p hc'_lt_cn.le).trans hc'_eq.le)
          ((_root_.Ideal.span {gA}).testIdeal_anti p hcn_lt_lam.le)
      have hspan_map : (_root_.Ideal.span {g}).map (algebraMap R A) = _root_.Ideal.span {gA} := by
        rw [_root_.Ideal.map_span, Set.image_singleton]
      have hmap_eq : (J n).map (algebraMap R A) = J_lim.map (algebraMap R A) := by
        dsimp only [J, J_lim]
        rw [map_testIdeal_localization p hflat hfin P.primeCompl A (_root_.Ideal.span {g}) (c n),
          map_testIdeal_localization p hflat hfin P.primeCompl A (_root_.Ideal.span {g}) lam,
          hspan_map, hA_eq]
      -- Find `u ∉ P` with `u • J n ≤ J_lim`.
      obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (J n) : (J n).FG)
      have hclear : ∀ x ∈ s, ∃ u ∈ P.primeCompl, u * x ∈ J_lim := by
        intro x hx
        have hx_map : algebraMap R A x ∈ J_lim.map (algebraMap R A) := by
          rw [← hmap_eq]
          exact _root_.Ideal.mem_map_of_mem _ (hs ▸ Submodule.subset_span hx)
        exact (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl A J_lim x).mp hx_map
      choose u_fn hu_mem hu_mul using hclear
      let U : R := ∏ x : s, u_fn x.1 x.2
      have hU_not_mem : U ∉ P := by
        have hU_sub : U ∈ P.primeCompl :=
          P.primeCompl.prod_mem fun x _ ↦ hu_mem x.1 x.2
        exact hU_sub
      have hU_colon : U ∈ I_seq n := by
        change U ∈ J_lim.colon (J n : Set R)
        rw [Submodule.mem_colon]
        intro z hz
        rw [← hs] at hz
        refine Submodule.span_induction (p := fun z _ ↦ U • z ∈ J_lim) ?_ ?_ ?_ ?_ hz
        · intro x hx
          have hdvd : u_fn x hx ∣ U :=
            Finset.dvd_prod_of_mem (fun y : s ↦ u_fn y.1 y.2) (Finset.mem_univ ⟨x, hx⟩)
          obtain ⟨q, hq⟩ := hdvd
          change U * x ∈ J_lim
          have hmul_eq : U * x = q * (u_fn x hx * x) := by rw [hq]; ring
          rw [hmul_eq]
          exact J_lim.mul_mem_left q (hu_mul x hx)
        · simp
        · intro x y _ _ hx hy
          rw [smul_add]
          exact J_lim.add_mem hx hy
        · intro a x _ hx
          rw [smul_comm]
          exact J_lim.smul_mem a hx
      have hU_I₀ : U ∈ I₀ := by
        dsimp only [I₀]
        rwa [hN n (le_max_left N m)]
      exact hU_not_mem (hI₀P hU_I₀)
    -- Step 4: `R ⧸ I₀` has Krull dimension `≤ 0`, hence is Artinian.
    have hkrull0_quot : Ring.KrullDimLE 0 (R ⧸ I₀) := by
      rw [Ring.krullDimLE_zero_iff]
      intro Q hQ
      let P : _root_.Ideal R := Q.comap (_root_.Ideal.Quotient.mk I₀)
      have hP_prime : P.IsPrime := _root_.Ideal.comap_isPrime (_root_.Ideal.Quotient.mk I₀) Q
      have hI₀P : I₀ ≤ P := by
        intro r hr
        change _root_.Ideal.Quotient.mk I₀ r ∈ Q
        rw [_root_.Ideal.Quotient.eq_zero_iff_mem.mpr hr]
        exact Q.zero_mem
      have hP_max : P.IsMaximal := hprime_max P hP_prime hI₀P
      refine _root_.Ideal.isMaximal_iff.mpr
        ⟨fun h1 ↦ hQ.ne_top (_root_.Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one),
          fun K x hQK hxQ hxK ↦ ?_⟩
      obtain ⟨r, rfl⟩ := _root_.Ideal.Quotient.mk_surjective x
      have hK_comap : K.comap (_root_.Ideal.Quotient.mk I₀) = ⊤ := by
        by_contra hne
        have hEq : P = K.comap (_root_.Ideal.Quotient.mk I₀) :=
          hP_max.eq_of_le hne (_root_.Ideal.comap_mono hQK)
        have hr_mem : r ∈ K.comap (_root_.Ideal.Quotient.mk I₀) := hxK
        rw [← hEq] at hr_mem
        exact hxQ hr_mem
      have h1_mem : (1 : R) ∈ K.comap (_root_.Ideal.Quotient.mk I₀) :=
        hK_comap ▸ Submodule.mem_top
      simpa using h1_mem
    have hart_quot : IsArtinianRing (R ⧸ I₀) :=
      isArtinianRing_iff_krullDimLE_zero.mpr hkrull0_quot
    -- Step 5: `J N ⧸ Submodule.comap (J N).subtype J_lim` is an Artinian `R`-module.
    let K_lim : Submodule R (J N) := Submodule.comap (J N).subtype J_lim
    have hart_mod : IsArtinian R (J N ⧸ K_lim) :=
      isArtinian_quotient_of_isArtinianRing_quotient I₀ (J N) J_lim le_rfl hart_quot
    let mkQ : J N →ₗ[R] (J N ⧸ K_lim) := K_lim.mkQ
    let K_seq : ℕ →o (Submodule R (J N ⧸ K_lim))ᵒᵈ :=
      ⟨fun k ↦ OrderDual.toDual ((Submodule.comap (J N).subtype (J (N + k))).map mkQ),
        fun i j hij ↦ Submodule.map_mono (Submodule.comap_mono
          ((_root_.Ideal.span {g}).testIdeal_anti p
            (hc_mono.monotone (Nat.add_le_add_left hij N))))⟩
    obtain ⟨k, hk⟩ := IsArtinian.monotone_stabilizes K_seq
    have hK_eq : (Submodule.comap (J N).subtype (J (N + k))).map mkQ =
        (Submodule.comap (J N).subtype (J (N + (k + 1)))).map mkQ :=
      hk (k + 1) (Nat.le_succ k)
    have hJ_le : J (N + k) ≤ J (N + (k + 1)) := by
      intro x hx
      have hxN : x ∈ J N :=
        (_root_.Ideal.span {g}).testIdeal_anti p (hc_mono.monotone (Nat.le_add_right N k)) hx
      have hmem : mkQ ⟨x, hxN⟩ ∈ (Submodule.comap (J N).subtype (J (N + (k + 1)))).map mkQ := by
        rw [← hK_eq]
        exact Submodule.mem_map_of_mem hx
      obtain ⟨y, hy, hxy⟩ := hmem
      have hdiff : x - y.1 ∈ J_lim := by
        have hzero : mkQ (⟨x, hxN⟩ - y) = 0 := by rw [map_sub, sub_eq_zero, hxy]
        exact (Submodule.Quotient.mk_eq_zero K_lim).mp hzero
      have hlim_le : J_lim ≤ J (N + (k + 1)) :=
        (_root_.Ideal.span {g}).testIdeal_anti p (hc_lt_lam (N + (k + 1))).le
      have hx_eq : x = y.1 + (x - y.1) := by ring
      rw [hx_eq]
      exact (J (N + (k + 1))).add_mem hy (hlim_le hdiff)
    have hJ_eq : J (N + k) = J (N + (k + 1)) :=
      le_antisymm hJ_le
        ((_root_.Ideal.span {g}).testIdeal_anti p (hc_mono.monotone (Nat.le_succ (N + k))))
    exact (hc_mem (N + (k + 1))).1.2 (c (N + k)) (hc_mem (N + k)).1.1.le
      (hc_mono (Nat.lt_succ_self (N + k))) hJ_eq

end DimensionInduction

public section

/-- **Bounded-interval finiteness (discreteness) of $F$-jumping numbers of hypersurfaces on general
$F$-finite regular rings** (Blickle–Mustață–Smith 2009, Theorem 1.1): over any Noetherian
commutative ring `R` of prime characteristic `p` with flat and finite Frobenius and any element
`g : R`, the set of $F$-jumping numbers of the principal ideal `Ideal.span {g}` has finite
intersection with every bounded interval `(-∞, B]`. -/
theorem fJumpingNumbers_span_singleton_locallyFinite
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hflat : (frobenius R p).Flat) (hfin : (frobenius R p).Finite) (g : R) (B : ℝ) :
    ((_root_.Ideal.span {g}).fJumpingNumbers p ∩ Set.Iic B).Finite := by
  obtain ⟨d, hd⟩ := exists_ringKrullDim_le_nat p hflat hfin
  exact fJumpingNumbers_span_singleton_locallyFinite_of_Iic_one p hflat hfin g
    (fJumpingNumbers_span_singleton_Iic_one_finite_of_dim_le d p hflat hfin hd g) B

end

end Ideal

end PaperLib
