/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Defs

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Basic

/-!
# Composite-Modulus Real Primitive Character Sums for Polynomials

Building on `PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Defs` and
`PaperLib.NumberTheory.ExponentialSum.WeilCharacterSum.Basic`, this module establishes Chinese
Remainder splitting, conductor factorization, a prime-factor divisor bound, and composite-modulus
Weil character sum bounds for real primitive Dirichlet characters:

1. **Prime-factor divisor bound**: `PaperLib.Nat.pow_card_primeFactors_le_rpow`, showing
   $D^{\omega(q)} \le C q^\varepsilon$ for any $D \ge 1$ and $\varepsilon > 0$.
2. **Chinese Remainder and exact-divisor splitting**:
   `PaperLib.DirichletCharacter.sum_eval_eq_mul_of_coprime` and
   `PaperLib.DirichletCharacter.sum_eval_eq_mul_exactDivisor`.
3. **Composite-modulus real primitive bounds**:
   `PaperLib.DirichletCharacter.exists_two_pow_mul_odd_squarefree_of_isQuadratic_of_isPrimitive`,
   `PaperLib.DirichletCharacter.norm_sum_eval_le_of_isQuadratic_of_isPrimitive`, and
   `PaperLib.DirichletCharacter.exists_norm_sum_eval_le_rpow_of_isQuadratic_of_isPrimitive`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.Nat.pow_card_primeFactors_le_rpow`: divisor-type bound
  $D^{\omega(q)} \le C q^\varepsilon$.
- `PaperLib.DirichletCharacter.sum_eval_eq_mul_of_coprime`: Chinese Remainder factorization of
  polynomial Dirichlet character sums across coprime moduli.
- `PaperLib.DirichletCharacter.sum_eval_eq_mul_exactDivisor`: exact-divisor factorization of
  polynomial Dirichlet character sums along $Q \parallel q$.
- `PaperLib.DirichletCharacter.exists_two_pow_mul_odd_squarefree_of_isQuadratic_of_isPrimitive`:
  conductor factorization $q = 2^j m$ ($j \le 3$, $m$ odd squarefree) for real primitive
  characters.
- `PaperLib.DirichletCharacter.norm_sum_eval_le_of_isQuadratic_of_isPrimitive`: explicit
  composite-modulus Weil bound for real primitive Dirichlet characters.
- `PaperLib.DirichletCharacter.exists_norm_sum_eval_le_rpow_of_isQuadratic_of_isPrimitive`:
  $\varepsilon$-form composite-modulus Weil bound $K q^{1/2 + \varepsilon}$.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications **53**, Chapters 3 and 11, DOI `10.1090/coll/053`,
  ISBN `978-0-8218-3633-0`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Section 9.3,
  DOI `10.1017/cbo9780511618314`, ISBN `978-0-521-84903-6`.
* W. M. Schmidt, *Equations over Finite Fields: An Elementary Approach* (1976), Lecture Notes in
  Mathematics **536**, Springer, Theorem 2C', DOI `10.1007/bfb0080437`.
* A. Weil, *On some exponential sums* (1948), Proc. Nat. Acad. Sci. U.S.A. **34**, 204–207.

## Tags

Dirichlet character, Weil bound, Chinese Remainder Theorem, primitive character,
fundamental discriminant, character sum
-/

public section

open Polynomial Finset TauCeti PaperLib.ExponentialSum DirichletCharacter
open scoped BigOperators TauCeti.ExactDivisor

/-! ### 1. Divisor-type bound on `D ^ q.primeFactors.card` -/

namespace PaperLib.Nat

/-- **Divisor-type prime-factor bound**: for any integer $D \ge 1$ and $\varepsilon > 0$, there
exists $C > 0$ such that $D^{\omega(q)} \le C q^\varepsilon$ for all $q \ge 1$. -/
theorem pow_card_primeFactors_le_rpow {D : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ q : ℕ, 1 ≤ q → (D : ℝ) ^ q.primeFactors.card ≤ C * (q : ℝ) ^ ε := by
  set B : ℕ := Nat.ceil ((D : ℝ) ^ (1 / ε))
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  refine ⟨(D : ℝ) ^ B, pow_pos hD_pos B, fun q hq ↦ ?_⟩
  -- Step 1: Partition the prime factors of `q` at the threshold `B := ⌈D ^ (1 / ε)⌉`.
  set S₁ := q.primeFactors.filter fun p ↦ p ≤ B
  set S₂ := q.primeFactors.filter fun p ↦ ¬ p ≤ B
  rw [← card_filter_add_card_filter_not (s := q.primeFactors) (p := fun p ↦ p ≤ B), pow_add]
  -- Step 2: Bound the small prime factors `S₁` by `D ^ B`.
  have hS₁ : (D : ℝ) ^ S₁.card ≤ (D : ℝ) ^ B := pow_le_pow_right₀ (by exact_mod_cast hD) <|
    (card_le_card fun p hp ↦ mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp).1).one_le, (mem_filter.mp hp).2⟩).trans_eq (by simp)
  -- Step 3: Bound the large prime factors `S₂` using `D ≤ p ^ ε` for `p > B`.
  have hS₂ : (D : ℝ) ^ S₂.card ≤ (q : ℝ) ^ ε := by
    have hle_q : ∏ p ∈ S₂, p ≤ q := Nat.le_of_dvd (by omega) <|
      (prod_dvd_prod_of_subset S₂ q.primeFactors id (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd q)
    have hpow_le : ∀ t : Finset ℕ, (∀ p ∈ t, B < p) →
        (D : ℝ) ^ t.card ≤ ((∏ p ∈ t, p : ℕ) : ℝ) ^ ε :=
      fun t ↦ t.induction (fun _ ↦ by simp [Real.one_rpow]) fun a s ha ih hgt ↦ by
        have ha_le : (D : ℝ) ≤ (a : ℝ) ^ ε := by
          have h1 : (D : ℝ) ^ (1 / ε) ≤ (a : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (hgt a (mem_insert_self _ _)).le)
          calc (D : ℝ) = ((D : ℝ) ^ (1 / ε)) ^ ε := by
                rw [← Real.rpow_mul hD_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one]
            _ ≤ (a : ℝ) ^ ε := Real.rpow_le_rpow (Real.rpow_nonneg hD_pos.le _) h1 hε.le
        rw [card_insert_of_notMem ha, pow_add, pow_one, mul_comm ((D : ℝ) ^ s.card), prod_insert ha,
          Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg _)]
        exact mul_le_mul ha_le (ih fun p hp ↦ hgt p (mem_insert_of_mem hp))
          (pow_nonneg hD_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg a) _)
    exact (hpow_le S₂ fun _ hp ↦ Nat.lt_of_not_le (mem_filter.mp hp).2).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle_q) hε.le)
  exact mul_le_mul hS₁ hS₂ (pow_nonneg hD_pos.le _) (pow_nonneg hD_pos.le _)

end PaperLib.Nat

/-! ### 2. CRT splitting and composite-modulus real primitive character sum bounds -/

namespace PaperLib.DirichletCharacter

section CRTSplitting

private lemma eval_map_intCast_ringHom {R S : Type*} [CommRing R] [CommRing S]
    (e : R →+* S) (f : ℤ[X]) (x : R) :
    e ((f.map (Int.castRingHom R)).eval x) = (f.map (Int.castRingHom S)).eval (e x) := by
  rw [eval_map, eval_map, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

/-- **Chinese Remainder splitting of polynomial character sums**: for coprime nonzero moduli
$q_1, q_2$, Dirichlet characters $\chi_1 \pmod{q_1}$ and $\chi_2 \pmod{q_2}$, and any
$f \in \mathbb{Z}[X]$,
$\sum_{x \pmod{q_1 q_2}} (\chi_1 \boxtimes \chi_2)(f(x)) = (\sum_{x_1} \chi_1(f(x_1))) (\sum_{x_2}
\chi_2(f(x_2)))$. -/
theorem sum_eval_eq_mul_of_coprime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (f : ℤ[X]) :
    ∑ x : ZMod (q₁ * q₂),
      (chineseRemainderProd hcop χ₁ χ₂) ((f.map (Int.castRingHom (ZMod (q₁ * q₂)))).eval x) =
      (∑ x₁ : ZMod q₁, χ₁ ((f.map (Int.castRingHom (ZMod q₁))).eval x₁)) *
      (∑ x₂ : ZMod q₂, χ₂ ((f.map (Int.castRingHom (ZMod q₂))).eval x₂)) := by
  let e := ZMod.chineseRemainder hcop
  rw [← Equiv.sum_comp e.symm.toEquiv, Fintype.sum_prod_type, sum_mul_sum]
  refine sum_congr rfl fun x₁ _ ↦ sum_congr rfl fun x₂ _ ↦ ?_
  have hev : (f.map (Int.castRingHom (ZMod (q₁ * q₂)))).eval (e.symm (x₁, x₂)) =
      e.symm ((f.map (Int.castRingHom (ZMod q₁))).eval x₁,
        (f.map (Int.castRingHom (ZMod q₂))).eval x₂) := by
    apply e.injective
    rw [e.apply_symm_apply]
    ext
    · change ((RingHom.fst (ZMod q₁) (ZMod q₂)).comp e.toRingHom)
        ((f.map (Int.castRingHom (ZMod (q₁ * q₂)))).eval (e.symm (x₁, x₂))) = _
      rw [eval_map_intCast_ringHom]
      simp [e]
    · change ((RingHom.snd (ZMod q₁) (ZMod q₂)).comp e.toRingHom)
        ((f.map (Int.castRingHom (ZMod (q₁ * q₂)))).eval (e.symm (x₁, x₂))) = _
      rw [eval_map_intCast_ringHom]
      simp [e]
  rw [show e.symm.toEquiv (x₁, x₂) = e.symm (x₁, x₂) from rfl, hev,
    chineseRemainderProd_chineseRemainder_symm]

/-- **Exact-divisor splitting of polynomial character sums**: along an exact divisor $Q \parallel q$
with $q \ne 0$, any polynomial character sum modulo $q$ factors as the product of the sums for
`exactDivisorFst h χ` modulo $Q$ and `exactDivisorSnd h χ` modulo $q / Q$. -/
theorem sum_eval_eq_mul_exactDivisor {Q q : ℕ} [NeZero q] [NeZero Q] [NeZero (q / Q)]
    (h : Q ∥ q) (χ : DirichletCharacter ℂ q) (f : ℤ[X]) :
    ∑ x : ZMod q, χ ((f.map (Int.castRingHom (ZMod q))).eval x) =
      (∑ x₁ : ZMod Q, exactDivisorFst h χ ((f.map (Int.castRingHom (ZMod Q))).eval x₁)) *
      (∑ x₂ : ZMod (q / Q),
        exactDivisorSnd h χ ((f.map (Int.castRingHom (ZMod (q / Q)))).eval x₂)) := by
  -- Step 1: Transfer via the CRT isomorphism `ZMod q ≃+* ZMod (Q * (q / Q))`.
  rw [← sum_eval_eq_mul_of_coprime h.coprime (exactDivisorFst h χ) (exactDivisorSnd h χ) f]
  let e : ZMod q ≃+* ZMod (Q * (q / Q)) :=
    h.ringEquivProd.trans (ZMod.chineseRemainder h.coprime).symm
  rw [← Equiv.sum_comp e.toEquiv]
  refine sum_congr rfl fun x _ ↦ ?_
  have hev : (f.map (Int.castRingHom (ZMod (Q * (q / Q))))).eval (e x) =
      e ((f.map (Int.castRingHom (ZMod q))).eval x) :=
    (eval_map_intCast_ringHom e.toRingHom f x).symm
  rw [show e.toEquiv x = e x from rfl, hev]
  set y : ZMod q := (f.map (Int.castRingHom (ZMod q))).eval x
  change χ y = chineseRemainderProd h.coprime (exactDivisorFst h χ) (exactDivisorSnd h χ)
    ((ZMod.chineseRemainder h.coprime).symm (h.ringEquivProd y))
  rw [chineseRemainderProd_chineseRemainder_symm]
  -- Step 2: Split by whether `y = f(x) mod q` is a unit or a non-unit.
  by_cases hy : IsUnit y
  · obtain ⟨u, hu⟩ := hy
    rw [← hu]
    have h1 : (h.ringEquivProd u).1 = (ZMod.unitsMap h.dvd u : ZMod Q) := by
      simp only [h.ringEquivProd_apply, ZMod.castHom_apply, ZMod.unitsMap_val]
    have h2 : (h.ringEquivProd u).2 =
        (ZMod.unitsMap (Nat.div_dvd_of_dvd h.dvd) u : ZMod (q / Q)) := by
      simp only [h.ringEquivProd_apply, ZMod.castHom_apply, ZMod.unitsMap_val]
    rw [h1, h2]
    conv_lhs => rw [eq_changeLevel_exactDivisorFst_mul_snd h χ]
    rw [MulChar.mul_apply, ← MulChar.coe_toUnitHom (changeLevel _ _),
      ← MulChar.coe_toUnitHom (changeLevel _ _), changeLevel_toUnitHom, changeLevel_toUnitHom,
      MonoidHom.comp_apply, MonoidHom.comp_apply, MulChar.coe_toUnitHom, MulChar.coe_toUnitHom]
  · rw [χ.map_nonunit hy]
    have hnot : ¬ (IsUnit (h.ringEquivProd y).1 ∧ IsUnit (h.ringEquivProd y).2) :=
      mt Prod.isUnit_iff.mpr fun hu ↦ hy <| by
        simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply] using
          (h.ringEquivProd.symm : ZMod Q × ZMod (q / Q) →+* ZMod q).isUnit_map hu
    by_cases h1 : IsUnit (h.ringEquivProd y).1
    · rw [(exactDivisorSnd h χ).map_nonunit (fun h2 ↦ hnot ⟨h1, h2⟩), mul_zero]
    · rw [(exactDivisorFst h χ).map_nonunit h1, zero_mul]

end CRTSplitting

section RealPrimitiveComposite

private lemma exactDivisorFst_sq_eq_one {Q q : ℕ} (h : Q ∥ q)
    {χ : DirichletCharacter ℂ q} (hquad : χ ^ 2 = 1) :
    exactDivisorFst h χ ^ 2 = 1 := by
  rw [sq, ← exactDivisorFst_mul, ← sq, hquad, exactDivisorFst_one]

private lemma exactDivisorSnd_sq_eq_one {Q q : ℕ} (h : Q ∥ q)
    {χ : DirichletCharacter ℂ q} (hquad : χ ^ 2 = 1) :
    exactDivisorSnd h χ ^ 2 = 1 := by
  rw [sq, ← exactDivisorSnd_mul, ← sq, hquad, exactDivisorSnd_one]

/-- **Conductor factorization of real primitive Dirichlet characters**: for every nonzero modulus
$q$ and real ($\chi^2 = 1$) primitive Dirichlet character $\chi \pmod q$, there exist $j \le 3$
and an odd squarefree natural number $m$ such that $q = 2^j m$. -/
theorem exists_two_pow_mul_odd_squarefree_of_isQuadratic_of_isPrimitive {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hquad : χ ^ 2 = 1) (hprim : χ.IsPrimitive) :
    ∃ j m : ℕ, j ≤ 3 ∧ _root_.Odd m ∧ Squarefree m ∧ q = 2 ^ j * m := by
  have hq : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hquad
  set D : ℤ := χ.associatedFundamentalDiscr
  have hD : D.IsFundamentalDiscr := isFundamentalDiscr_associatedFundamentalDiscr hprim hq
  have habs : D.natAbs = q := natAbs_associatedFundamentalDiscr χ
  have hodd_natAbs : ∀ z : ℤ, ¬ (2 : ℤ) ∣ z → _root_.Odd z.natAbs := fun z hz ↦ by
    rw [Nat.odd_iff]
    by_contra h
    exact hz (Int.natCast_dvd.mpr (by omega : 2 ∣ z.natAbs))
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨hmod, hsf⟩ | ⟨h4, hsf, hmod⟩
  · exact ⟨0, q, by decide, habs ▸ hodd_natAbs D (by omega),
      habs ▸ Int.squarefree_natAbs.mpr hsf, by simp⟩
  · set k : ℕ := (D / 4).natAbs
    have hqk : q = 4 * k := by
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h4
      have hdiv : D / 4 = t := by omega
      rw [← habs, ht, Int.natAbs_mul]
      simp [k, hdiv]
    have hksf : Squarefree k := Int.squarefree_natAbs.mpr hsf
    rcases hmod with h2 | h3
    · have h2k : 2 ∣ k := Int.natCast_dvd.mp (by omega : (2 : ℤ) ∣ D / 4)
      have hm_odd : _root_.Odd (k / 2) := by
        have h4ndk : ¬ 4 ∣ k := fun h4k ↦ (by omega : ¬ (4 : ℤ) ∣ D / 4) (Int.natCast_dvd.mpr h4k)
        rw [Nat.odd_iff]
        omega
      refine ⟨3, k / 2, le_rfl, hm_odd, hksf.squarefree_of_dvd (Nat.div_dvd_of_dvd h2k), ?_⟩
      calc q = 4 * k := hqk
        _ = 4 * (2 * (k / 2)) := by rw [Nat.mul_div_cancel' h2k]
        _ = 2 ^ 3 * (k / 2) := by ring
    · exact ⟨2, k, by decide, hodd_natAbs (D / 4) (by omega), hksf, by omega⟩

private lemma norm_sum_eval_le_card {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hquad : χ ^ 2 = 1) (f : ℤ[X]) :
    ‖∑ x : ZMod q, χ ((f.map (Int.castRingHom (ZMod q))).eval x)‖ ≤ (q : ℝ) := by
  have hq : χ.IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hquad
  calc _ ≤ ∑ x : ZMod q, ‖χ ((f.map (Int.castRingHom (ZMod q))).eval x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod q, (1 : ℝ) := sum_le_sum fun _ _ ↦ by
        rcases hq _ with h | h | h <;> rw [h] <;> norm_num
    _ = (q : ℝ) := by simp [ZMod.card]

private lemma norm_sum_eval_odd_squarefree_le (P₀ D : ℕ) (hD : 1 ≤ D) (f : ℤ[X]) :
    ∀ m : ℕ, [NeZero m] → _root_.Odd m → Squarefree m →
      ∀ (χ : DirichletCharacter ℂ m), χ ^ 2 = 1 → χ.IsPrimitive →
        (∀ (p : ℕ) (hp : p.Prime), _root_.Odd p → p ∣ m → P₀ < p →
          (¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f.map (Int.castRingHom (ZMod p)) = C c * g ^ 2) ∧
          @distinctRootCount (ZMod p) (@ZMod.instField p ⟨hp⟩)
            (f.map (Int.castRingHom (ZMod p))) ≤ D + 1) →
        ‖∑ x : ZMod m, χ ((f.map (Int.castRingHom (ZMod m))).eval x)‖ ≤
          (∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ)) *
            (D : ℝ) ^ m.primeFactors.card * Real.sqrt m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_nz hm_odd hm_sf χ hquad hprim hf
    rcases eq_or_ne m 1 with rfl | hm1
    · have h1 := norm_sum_eval_le_card χ hquad f
      simp at h1 ⊢
    · -- Step 1: Split off the smallest prime factor `p := m.minFac`, which satisfies `p ∥ m`.
      set p := m.minFac
      have hp := Nat.minFac_prime hm1
      have hpm := Nat.minFac_dvd m
      have hex : p ∥ m := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hpm
        fun hd ↦ hp.not_isUnit (hm_sf p (by simpa [sq] using hd))
      have instPrime : Fact p.Prime := ⟨hp⟩
      have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
      have hm'_ne : m / p ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd hm_odd.pos hpm⟩
      have instNeZeroDiv : NeZero (m / p) := ⟨hm'_ne⟩
      have hprim_b := (isPrimitive_iff_exactDivisor hex χ).mp hprim
      have hq1 := exactDivisorFst_sq_eq_one hex hquad
      have hq2 := exactDivisorSnd_sq_eq_one hex hquad
      -- Step 2: Apply the induction hypothesis to `m / p` and track prime factors / square roots.
      have hih := ih (m / p) (Nat.div_lt_self hm_odd.pos hp.one_lt)
        (hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd hpm))
        (hm_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm)) (exactDivisorSnd hex χ) hq2 hprim_b.2
        fun r hr hro hrm' hrP ↦ hf r hr hro (hrm'.trans (Nat.div_dvd_of_dvd hpm)) hrP
      have hpf : m.primeFactors = insert p (m / p).primeFactors := by
        conv_lhs => rw [← Nat.mul_div_cancel' hpm]
        rw [Nat.primeFactors_mul hp.ne_zero hm'_ne, hp.primeFactors, singleton_union]
      have hp_nm : p ∉ (m / p).primeFactors := fun hm ↦ hp.not_isUnit (hm_sf p <| by
        have hmul_dvd := Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_primeFactors hm)
        rwa [Nat.mul_div_cancel' hpm] at hmul_dvd)
      have hcard_pf : m.primeFactors.card = (m / p).primeFactors.card + 1 := by
        rw [hpf, card_insert_of_notMem hp_nm]
      have hsq : Real.sqrt m = Real.sqrt p * Real.sqrt ((m / p : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg p), ← Nat.cast_mul, Nat.mul_div_cancel' hpm]
      -- Step 3: Factor the sum along `p ∥ m` and bound the `p`-factor trivially or via Weil.
      rw [sum_eval_eq_mul_exactDivisor hex χ f, norm_mul]
      have hfac : ‖∑ x : ZMod p, exactDivisorFst hex χ
          ((f.map (Int.castRingHom (ZMod p))).eval x)‖ ≤
          (if p ≤ P₀ then (p : ℝ) else 1) * (D : ℝ) * Real.sqrt p := by
        split_ifs with hpP
        · have hDsq : (1 : ℝ) ≤ (D : ℝ) * Real.sqrt p := one_le_mul_of_one_le_of_one_le
            (by exact_mod_cast hD) (Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le))
          calc _ ≤ (p : ℝ) := norm_sum_eval_le_card (exactDivisorFst hex χ) hq1 f
            _ ≤ (p : ℝ) * ((D : ℝ) * Real.sqrt p) := le_mul_of_one_le_right (Nat.cast_nonneg p) hDsq
            _ = _ := by ring
        · rw [one_mul]
          have hχp : exactDivisorFst hex χ ≠ 1 := fun h1 ↦ hp.ne_one <| by
            have hc := (isPrimitive_def _).mp hprim_b.1
            rw [h1, conductor_one] at hc
            exact hc.symm
          have hord2 : orderOf (exactDivisorFst hex χ) = 2 := by
            have hd2 := orderOf_dvd_of_pow_eq_one hq1
            have hne1 : orderOf (exactDivisorFst hex χ) ≠ 1 :=
              fun h1 ↦ hχp (orderOf_eq_one_iff.mp h1)
            have hpos := Nat.pos_of_dvd_of_pos hd2 (by decide)
            have hle := Nat.le_of_dvd (by decide) hd2
            omega
          obtain ⟨hnsq, hrc⟩ := hf p hp (hm_odd.of_dvd_nat hpm) hpm (Nat.lt_of_not_le hpP)
          exact (PaperLib.ZMod.norm_sum_mulChar_eval_intPoly_le hχp (by rwa [hord2])).trans
            (mul_le_mul_of_nonneg_right (by
              have hrc_real :
                  (distinctRootCount (f.map (Int.castRingHom (ZMod p))) : ℝ) ≤
                    (D : ℝ) + 1 := by
                exact_mod_cast hrc
              linarith) (Real.sqrt_nonneg p))
      calc _ ≤ ((if p ≤ P₀ then (p : ℝ) else 1) * (D : ℝ) * Real.sqrt p) *
            ((∏ r ∈ (m / p).primeFactors.filter (· ≤ P₀), (r : ℝ)) *
              (D : ℝ) ^ (m / p).primeFactors.card * Real.sqrt ((m / p : ℕ) : ℝ)) :=
            mul_le_mul hfac hih (norm_nonneg _) (by positivity)
        _ = _ := by
            rw [hcard_pf, pow_succ, hsq, hpf, filter_insert]
            split_ifs with hpP
            · rw [prod_insert fun hm ↦ hp_nm (mem_filter.mp hm).1]
              ring
            · ring

/-- **Composite-modulus Weil bound for real primitive Dirichlet characters**: for $P_0, D \in
\mathbb{N}$ ($D \ge 1$), nonzero $q$, real ($\chi^2 = 1$) primitive $\chi \pmod q$, and
$f \in \mathbb{Z}[X]$ such that for every odd prime $p \mid q$ with $p > P_0$, $f \bmod p$ is not
a constant multiple of a square in $\mathbb{F}_p[X]$ and has at most $D + 1$ distinct roots in
$\overline{\mathbb{F}_p}$,
$\|\sum_{x \pmod q} \chi(f(x))\| \le 8 (\prod_{p \le P_0} p) D^{\omega(q)} \sqrt{q}$. -/
theorem norm_sum_eval_le_of_isQuadratic_of_isPrimitive (P₀ D : ℕ) (hD : 1 ≤ D)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1) (hprim : χ.IsPrimitive)
    (f : ℤ[X])
    (hf : ∀ (p : ℕ) (hp : p.Prime), _root_.Odd p → p ∣ q → P₀ < p →
      (¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f.map (Int.castRingHom (ZMod p)) = C c * g ^ 2) ∧
      @distinctRootCount (ZMod p) (@ZMod.instField p ⟨hp⟩)
        (f.map (Int.castRingHom (ZMod p))) ≤ D + 1) :
    ‖∑ x : ZMod q, χ ((f.map (Int.castRingHom (ZMod q))).eval x)‖ ≤
      8 * (∏ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)) *
        (D : ℝ) ^ q.primeFactors.card * Real.sqrt q := by
  -- Step 1: Factor the conductor as `q = 2 ^ j * m` (`j ≤ 3`, `m` odd squarefree) so `2 ^ j ∥ q`.
  obtain ⟨j, m, hj, hm_odd, hm_sf, hqm⟩ :=
    exists_two_pow_mul_odd_squarefree_of_isQuadratic_of_isPrimitive hquad hprim
  have hdiv : q / 2 ^ j = m := by rw [hqm, Nat.mul_div_cancel_left m (pow_pos (by decide) j)]
  have hex : 2 ^ j ∥ q :=
    ⟨⟨m, hqm⟩, by rw [hdiv]; exact (Nat.coprime_two_left.mpr hm_odd).pow_left j⟩
  have instNeZeroTwoPow : NeZero (2 ^ j) := ⟨by positivity⟩
  have instNeZeroM : NeZero m := ⟨hm_odd.pos.ne'⟩
  have instNeZeroDivTwoPow : NeZero (q / 2 ^ j) := ⟨by rw [hdiv]; exact hm_odd.pos.ne'⟩
  have hprim_b := (isPrimitive_iff_exactDivisor hex χ).mp hprim
  have hq1 := exactDivisorFst_sq_eq_one hex hquad
  have hq2 := exactDivisorSnd_sq_eq_one hex hquad
  -- Step 2: Split along `2 ^ j ∥ q` and bound the dyadic and odd-squarefree factors separately.
  rw [sum_eval_eq_mul_exactDivisor hex χ f, norm_mul]
  have hdyadic : ‖∑ x : ZMod (2 ^ j), exactDivisorFst hex χ
      ((f.map (Int.castRingHom (ZMod (2 ^ j)))).eval x)‖ ≤ 8 * Real.sqrt (2 ^ j : ℕ) :=
    (norm_sum_eval_le_card _ hq1 f).trans <|
      (show ((2 ^ j : ℕ) : ℝ) ≤ 8 by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hj : 2 ^ j ≤ 2 ^ 3)).trans
        (le_mul_of_one_le_right (by positivity)
          (Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_pow j 2 (by decide))))
  have hodd : ‖∑ x : ZMod (q / 2 ^ j), exactDivisorSnd hex χ
      ((f.map (Int.castRingHom (ZMod (q / 2 ^ j)))).eval x)‖ ≤
      (∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ)) *
        (D : ℝ) ^ m.primeFactors.card * Real.sqrt m := by
    have haux : ∀ (k : ℕ) [NeZero k] (hk : k = m) (ψ : DirichletCharacter ℂ k),
        ψ ^ 2 = 1 → ψ.IsPrimitive →
        ‖∑ x : ZMod k, ψ ((f.map (Int.castRingHom (ZMod k))).eval x)‖ ≤
          (∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ)) *
            (D : ℝ) ^ m.primeFactors.card * Real.sqrt m := by
      rintro k instK rfl ψ hqψ hpψ
      exact norm_sum_eval_odd_squarefree_le P₀ D hD f k hm_odd hm_sf ψ hqψ hpψ
        fun p hp hpo hpk hpP ↦ hf p hp hpo (hpk.trans ⟨2 ^ j, by rw [hqm, mul_comm]⟩) hpP
    exact haux (q / 2 ^ j) hdiv (exactDivisorSnd hex χ) hq2 hprim_b.2
  -- Step 3: Enlarge the small-prime product and `ω(m)` to `q` and recombine square roots.
  have hsub : m.primeFactors.filter (· ≤ P₀) ⊆ (Icc 1 P₀).filter Nat.Prime := fun _ hp ↦
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le,
      (mem_filter.mp hp).2⟩, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hprod_le : ∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ) ≤
      ∏ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ) := by
    rw [← union_sdiff_of_subset hsub, prod_union disjoint_sdiff_self_right]
    have h1 : 1 ≤ ∏ p ∈ (Icc 1 P₀).filter Nat.Prime \ m.primeFactors.filter (· ≤ P₀), p :=
      Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ hp ↦
        (mem_filter.mp (mem_sdiff.mp hp).1).2.ne_zero)
    exact le_mul_of_one_le_right (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (by rw [← Nat.cast_prod]; exact_mod_cast h1)
  have hpf_le : (D : ℝ) ^ m.primeFactors.card ≤ (D : ℝ) ^ q.primeFactors.card :=
    pow_le_pow_right₀ (by exact_mod_cast hD) (card_le_card <|
      Nat.primeFactors_mono ⟨2 ^ j, by rw [hqm, mul_comm]⟩ (NeZero.ne q))
  have hsq : Real.sqrt (2 ^ j : ℕ) * Real.sqrt m = Real.sqrt q := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hqm]
  have hcomb := mul_le_mul hprod_le hpf_le (by positivity) (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  calc _ ≤ (8 * Real.sqrt (2 ^ j : ℕ)) * ((∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ)) *
          (D : ℝ) ^ m.primeFactors.card * Real.sqrt m) :=
        mul_le_mul hdyadic hodd (norm_nonneg _) (by positivity)
    _ = 8 * ((∏ p ∈ m.primeFactors.filter (· ≤ P₀), (p : ℝ)) * (D : ℝ) ^ m.primeFactors.card) *
          Real.sqrt q := by rw [← hsq]; ring
    _ ≤ 8 * ((∏ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)) * (D : ℝ) ^ q.primeFactors.card) *
          Real.sqrt q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity))
          (Real.sqrt_nonneg q)
    _ = _ := by ring

/-- **Epsilon-form Weil bound for composite-modulus real primitive characters**: for any
$P_0, D \in \mathbb{N}$ ($D \ge 1$) and $\varepsilon > 0$, there exists $K > 0$ such that for
every nonzero $q$, real primitive $\chi \pmod q$, and $f \in \mathbb{Z}[X]$ satisfying the
non-square and distinct-root-count bounds at all odd primes $p \mid q$ with $p > P_0$,
$\|\sum_{x \pmod q} \chi(f(x))\| \le K q^{1/2 + \varepsilon}$. -/
theorem exists_norm_sum_eval_le_rpow_of_isQuadratic_of_isPrimitive (P₀ D : ℕ) (hD : 1 ≤ D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ^ 2 = 1 → χ.IsPrimitive → ∀ (f : ℤ[X]),
        (∀ (p : ℕ) (hp : p.Prime), _root_.Odd p → p ∣ q → P₀ < p →
          (¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f.map (Int.castRingHom (ZMod p)) = C c * g ^ 2) ∧
          @distinctRootCount (ZMod p) (@ZMod.instField p ⟨hp⟩)
            (f.map (Int.castRingHom (ZMod p))) ≤ D + 1) →
        ‖∑ x : ZMod q, χ ((f.map (Int.castRingHom (ZMod q))).eval x)‖ ≤
          K * (q : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := PaperLib.Nat.pow_card_primeFactors_le_rpow hD hε
  set Pprod : ℝ := ∏ p ∈ (Icc 1 P₀).filter Nat.Prime, (p : ℝ)
  have hPprod_pos : 0 < Pprod := prod_pos fun _ hp ↦ Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  refine ⟨8 * Pprod * C₁, by positivity, fun {q} _ χ hquad hprim f hf ↦ ?_⟩
  have hmain := norm_sum_eval_le_of_isQuadratic_of_isPrimitive P₀ D hD χ hquad hprim f hf
  have hrpow : (q : ℝ) ^ ε * Real.sqrt q = (q : ℝ) ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr (NeZero.pos q)), add_comm]
  calc _ ≤ 8 * Pprod * (D : ℝ) ^ q.primeFactors.card * Real.sqrt q := hmain
    _ ≤ 8 * Pprod * (C₁ * (q : ℝ) ^ ε) * Real.sqrt q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hC₁ q NeZero.one_le) (by positivity)) (Real.sqrt_nonneg q)
    _ = _ := by rw [← hrpow]; ring

end RealPrimitiveComposite

end PaperLib.DirichletCharacter
