/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomTransfer
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare

/-!
# Lifting the Exponent for `|GL_N(𝔽_q)|` and Universal Block-Wreath Detection

This module supplies the two foundational engines shared by all three cases of Quillen's (1972)
all-rank mod-`ℓ` cohomology theorem for `GL_N(𝔽_q)` (odd `ℓ ∤ q`; `ℓ = 2, q ≡ 1 mod 4`; and
`ℓ = 2, q ≡ 3 mod 4`):

1. **Lifting the Exponent (LTE) & `v_ℓ(|GL_N(𝔽_q)|)`**:
   - `padicValNat_pow_sub_one`: unified LTE `v_ℓ(x^k - 1) = v_ℓ(x - 1) + v_ℓ(k)` for prime
     `ℓ ∣ x - 1` whenever `ℓ ≠ 2` or `4 ∣ x - 1`.
   - `padicValNat_card_GL_odd`: `v_ℓ(|GL_N(F)|) = m * v_ℓ(q^r - 1) + v_ℓ(m!)` (`m = N / r`,
     `r = adamsMulOrder q ℓ`) for odd prime `ℓ ∤ q`.
   - `padicValNat_card_GL_dyadic_one`: `v_2(|GL_N(F)|) = N * v_2(q - 1) + v_2(N!)` for `4 ∣ q - 1`.
   - `padicValNat_card_GL_dyadic_three`: `v_2(|GL_N(F)|) = (N / 2) * (v_2(q + 1) + 2) + N % 2 +
     v_2((N / 2)!)` for `4 ∣ q + 1`.
2. **Spectator Nakaoka Detection & Universal Block-DFT Iterated-Wreath Detection**:
   - `nakaoka_wreath_detection_prod`: Nakaoka's detection theorem with an arbitrary finite spectator
     group `A` (`CohomologyRing (ZMod ℓ) (A × CyclicWreath H ℓ)` detected by `A × H^ℓ` and
     `A × (H × C_ℓ)`).
   - `iterBlockWreath`, `iterBlockWreathMatHom`, `sylowBlockWreath`, `sylowBlockWreathMatHom`:
     iterated cyclic wreath products of a `d × d` matrix subgroup `H₀ ≤ GL_d(R)` carrying a
     central `ℓ`-th root of unity scalar subgroup `z₀ : C_ℓ →* H₀`.
   - `sylowBlockWreath_detection`: universal block-DFT detection theorem proving that for ANY
     commuting embeddings `emb : GL (Fin (m * d)) R →* Γ` and `embRem : E_rem →* Γ`, any class in
     `CohomologyRing (ZMod ℓ) Γ` vanishing on `(Fin m → H₀) × E_rem` vanishes on the entire wreath
     Sylow product `sylowBlockWreath H₀ ℓ m × E_rem`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–7.
* M. Nakaoka, *Homology of the infinite symmetric group*, Ann. of Math. (2) **73** (1961),
  229–257.
-/

public noncomputable section

open CategoryTheory TauCeti.PermutationWreathProduct PaperLib.PermutationWreathProduct
  PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology
open scoped BigOperators TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Lifting the Exponent and `v_ℓ(|GL_N(𝔽_q)|)` Across All Three Regimes -/

section LiftingTheExponent

private lemma multiplicity_finset_prod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiplicity_eq_zero_of_not_dvd hℓ.out.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.multiplicity_mul ha0 hs0, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma multiplicity_geom_sum_eq_zero {ℓ x k : ℕ} [Fact ℓ.Prime] (hx : 1 ≤ x)
    (hxd : ℓ ∣ x - 1) (hk : ¬ ℓ ∣ k) :
    multiplicity ℓ (∑ i ∈ Finset.range k, x ^ i) = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hk ?_
  have hx1 : (x : ZMod ℓ) = 1 := by
    have h0 : ((x - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff (x - 1) ℓ).mpr hxd
    have hsub : ((x - 1 : ℕ) : ZMod ℓ) + 1 = (x : ZMod ℓ) := by
      rw [← Nat.cast_one (R := ZMod ℓ), ← Nat.cast_add, Nat.sub_add_cancel hx]
    rw [h0, zero_add] at hsub
    exact hsub.symm
  have hsum : ((∑ i ∈ Finset.range k, x ^ i : ℕ) : ZMod ℓ) = (k : ZMod ℓ) := by
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow, hx1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  rw [← ZMod.natCast_eq_zero_iff, ← hsum]
  exact (ZMod.natCast_eq_zero_iff _ ℓ).mpr hdvd

private lemma nat_pow_sub_one_eq_mul_geom_sum {x : ℕ} (hx : 1 ≤ x) (k : ℕ) :
    x ^ k - 1 = (x - 1) * ∑ i ∈ Finset.range k, x ^ i := by
  have hgeom : ∀ m : ℕ,
      ((x : ℤ) - 1) * ∑ i ∈ Finset.range m, (x : ℤ) ^ i = (x : ℤ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hz : ((x ^ k - 1 : ℕ) : ℤ) = (((x - 1) * ∑ i ∈ Finset.range k, x ^ i : ℕ) : ℤ) := by
    have hpow : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
    rw [Nat.cast_sub hpow, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_sum, Nat.cast_pow, Nat.cast_one]
    simp only [Nat.cast_pow]
    exact (hgeom k).symm
  exact Int.ofNat.inj hz

private lemma multiplicity_pow_sub_one_of_not_dvd {ℓ x k : ℕ} [Fact ℓ.Prime] (hx : 2 ≤ x)
    (hxd : ℓ ∣ x - 1) (hkpos : 1 ≤ k) (hk : ¬ ℓ ∣ k) :
    multiplicity ℓ (x ^ k - 1) = multiplicity ℓ (x - 1) := by
  have hfac := nat_pow_sub_one_eq_mul_geom_sum (by omega : 1 ≤ x) k
  have hm_ne : x - 1 ≠ 0 := by omega
  have hs_ne : ∑ i ∈ Finset.range k, x ^ i ≠ 0 := by
    have hge : 1 ≤ ∑ i ∈ Finset.range k, x ^ i := by
      have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      calc 1 = x ^ 0 := (pow_zero x).symm
        _ ≤ ∑ i ∈ Finset.range k, x ^ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
    omega
  rw [hfac, Nat.multiplicity_mul hm_ne hs_ne, multiplicity_geom_sum_eq_zero (by omega) hxd hk,
    add_zero]

private lemma multiplicity_pow_prime_sub_one {ℓ x : ℕ} [hℓ : Fact ℓ.Prime] (hx : 2 ≤ x)
    (hxd : ℓ ∣ x - 1) (h4 : ℓ ≠ 2 ∨ 4 ∣ x - 1) :
    multiplicity ℓ (x ^ ℓ - 1) = multiplicity ℓ (x - 1) + 1 := by
  set m := x - 1
  have _hm_pos : 1 ≤ m := by omega
  have hxm : x = m + 1 := by omega
  have hbin : x ^ ℓ = 1 + m * ∑ j ∈ Finset.range ℓ, m ^ j * ℓ.choose (j + 1) := by
    rw [hxm, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, mul_one, one_pow]
    rw [add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.cast_id, pow_succ']
    ring
  set S := ∑ j ∈ Finset.range ℓ, m ^ j * ℓ.choose (j + 1)
  have hfac : x ^ ℓ - 1 = m * S := by rw [hbin, Nat.add_sub_cancel_left]
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  have hS_split : S = ℓ + ∑ j ∈ Finset.range (ℓ - 1), m ^ (j + 1) * ℓ.choose (j + 2) := by
    dsimp only [S]
    have hlen : Finset.range ℓ = Finset.range ((ℓ - 1) + 1) := by congr 1; omega
    rw [hlen, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.choose_one_right]
    rw [add_comm]
  have htail_dvd : ℓ ^ 2 ∣ ∑ j ∈ Finset.range (ℓ - 1), m ^ (j + 1) * ℓ.choose (j + 2) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    cases j with
    | zero =>
      simp only [Nat.zero_add, pow_one]
      rcases h4 with hodd | h4m
      · have hch : ℓ ∣ ℓ.choose 2 :=
          hℓ.out.dvd_choose_self (by omega) (by omega)
        rw [sq]
        exact mul_dvd_mul hxd hch
      · rcases eq_or_ne ℓ 2 with rfl | hne2
        · exact dvd_mul_of_dvd_left h4m _
        · have hch : ℓ ∣ ℓ.choose 2 := hℓ.out.dvd_choose_self (by omega) (by omega)
          rw [sq]
          exact mul_dvd_mul hxd hch
    | succ j' =>
      have hpow : ℓ ^ 2 ∣ m ^ (j' + 2) := by
        calc ℓ ^ 2 ∣ m ^ 2 := pow_dvd_pow_of_dvd hxd 2
          _ ∣ m ^ (j' + 2) := Nat.pow_dvd_pow m (by omega)
      exact dvd_mul_of_dvd_left hpow _
  rcases htail_dvd with ⟨Q, hQ⟩
  have hS_eq : S = ℓ * (1 + ℓ * Q) := by rw [hS_split, hQ]; ring
  have hS_val : multiplicity ℓ S = 1 := by
    have hnot : ¬ ℓ ∣ 1 + ℓ * Q := fun hd ↦ by
      have h1 : ℓ ∣ (1 + ℓ * Q) - ℓ * Q := Nat.dvd_sub hd (dvd_mul_right ℓ Q)
      rw [Nat.add_sub_cancel] at h1
      exact hℓ.out.not_dvd_one h1
    rw [hS_eq, Nat.multiplicity_mul hℓ.out.ne_zero (by omega),
      Nat.multiplicity_self hℓ.out.one_lt, multiplicity_eq_zero_of_not_dvd hnot, add_zero]
  have hS_ne : S ≠ 0 := by rw [hS_eq]; exact mul_ne_zero hℓ.out.ne_zero (by omega)
  rw [hfac, Nat.multiplicity_mul (by omega) hS_ne, hS_val]

/-- **Unified Lifting the Exponent Lemma (LTE)**: for a prime `ℓ`, `x ≥ 2`, `ℓ ∣ x - 1`,
`k ≥ 1`, and either `ℓ ≠ 2` or `4 ∣ x - 1`,
`multiplicity ℓ (x ^ k - 1) = multiplicity ℓ (x - 1) + multiplicity ℓ k`. -/
theorem padicValNat_pow_sub_one {ℓ x k : ℕ} [hℓ : Fact ℓ.Prime] (hx : 2 ≤ x)
    (hxd : ℓ ∣ x - 1) (h4 : ℓ ≠ 2 ∨ 4 ∣ x - 1) (hk : 1 ≤ k) :
    multiplicity ℓ (x ^ k - 1) = multiplicity ℓ (x - 1) + multiplicity ℓ k := by
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hkd : ℓ ∣ k
    · rcases hkd with ⟨k', rfl⟩
      have hk'_pos : 1 ≤ k' := by
        cases k' with
        | zero => simp at hk
        | succ _ => omega
      have hk'_lt : k' < ℓ * k' := by
        have := hℓ.out.two_le; nlinarith
      have hxℓ : 2 ≤ x ^ ℓ := by
        calc 2 ≤ x := hx
          _ = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ.out.pos
      have hxd' : ℓ ∣ x ^ ℓ - 1 := by
        rw [nat_pow_sub_one_eq_mul_geom_sum (by omega : 1 ≤ x) ℓ]
        exact dvd_mul_of_dvd_left hxd _
      have h4' : ℓ ≠ 2 ∨ 4 ∣ x ^ ℓ - 1 := h4.imp_right fun h4m ↦ by
        rw [nat_pow_sub_one_eq_mul_geom_sum (by omega : 1 ≤ x) ℓ]
        exact dvd_mul_of_dvd_left h4m _
      rw [pow_mul, ih k' hk'_lt hxℓ hxd' h4' hk'_pos,
        multiplicity_pow_prime_sub_one hx hxd h4,
        Nat.multiplicity_mul hℓ.out.ne_zero (by omega), Nat.multiplicity_self hℓ.out.one_lt]
      ring
    · rw [multiplicity_pow_sub_one_of_not_dvd hx hxd hk hkd,
        multiplicity_eq_zero_of_not_dvd hkd, add_zero]

/-- `multiplicity ℓ |GL_N(F)| = ∑_{j=1}^N multiplicity ℓ (q^j - 1)` for every prime `ℓ ∤ q`. -/
theorem padicValNat_card_GL_eq_sum (F : Type*) [Field F] [Fintype F]
    (N ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ Fintype.card F) :
    multiplicity ℓ (Nat.card (Matrix.GeneralLinearGroup (Fin N) F)) =
      ∑ j ∈ Finset.Icc 1 N, multiplicity ℓ (Fintype.card F ^ j - 1) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hcard : Nat.card (Matrix.GeneralLinearGroup (Fin N) F) =
      (∏ i : Fin N, q ^ i.val) * (∏ i : Fin N, (q ^ (N - i.val) - 1)) := by
    rw [Matrix.card_GL_field, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : i.val ≤ N := i.isLt.le
    rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_of_le hle, mul_one]
  have hpow_ne : (∏ i : Fin N, q ^ i.val) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by omega)
  have hsub_ne : (∏ i : Fin N, (q ^ (N - i.val) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      have hge : 2 ≤ q ^ (N - i.val) :=
        le_trans hq2 (Nat.le_self_pow (by have := i.isLt; omega : N - i.val ≠ 0) q)
      omega
  have hpow_val : multiplicity ℓ (∏ i : Fin N, q ^ i.val) = 0 := by
    rw [multiplicity_finset_prod _ _ fun i _ ↦ pow_ne_zero _ (by omega)]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Nat.multiplicity_pow, multiplicity_eq_zero_of_not_dvd hndvd, mul_zero]
  rw [hcard, Nat.multiplicity_mul hpow_ne hsub_ne, hpow_val, zero_add,
    multiplicity_finset_prod _ _ fun i _ ↦ by
      have hge : 2 ≤ q ^ (N - i.val) :=
        le_trans hq2 (Nat.le_self_pow (by have := i.isLt; omega : N - i.val ≠ 0) q)
      omega]
  refine Finset.sum_nbij (fun i : Fin N ↦ N - i.val) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i _; rw [Finset.mem_Icc]; have := i.isLt; omega
  · intro i₁ _ i₂ _ h
    dsimp only at h
    apply Fin.ext; have := i₁.isLt; have := i₂.isLt; omega
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact ⟨⟨N - j, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩

private lemma sum_multiplicity_Icc_eq_factorial (ℓ m : ℕ) [hℓ : Fact ℓ.Prime] :
    ∑ k ∈ Finset.Icc 1 m, multiplicity ℓ k = multiplicity ℓ m.factorial := by
  induction m with
  | zero => simp [multiplicity_eq_zero_of_not_dvd hℓ.out.not_dvd_one]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.factorial_succ,
      Nat.multiplicity_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]

/-- **Odd-Prime `ℓ`-Adic Valuation of `|GL_N(𝔽_q)|`**:
for an odd prime `ℓ ∤ q`, `r = adamsMulOrder q ℓ`, and `m = N / r`,
`multiplicity ℓ |GL_N(F)| = m * multiplicity ℓ (q^r - 1) + multiplicity ℓ m!`. -/
theorem padicValNat_card_GL_odd (F : Type*) [Field F] [Fintype F]
    (N ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card F) :
    let q := Fintype.card F
    let r := adamsMulOrder q ℓ hndvd
    let m := N / r
    multiplicity ℓ (Nat.card (Matrix.GeneralLinearGroup (Fin N) F)) =
      m * multiplicity ℓ (q ^ r - 1) + multiplicity ℓ m.factorial := by
  intro q r m
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hr1 : 1 ≤ r := one_le_adamsMulOrder q ℓ hndvd
  have hqr2 : 2 ≤ q ^ r :=
    le_trans hq2 (Nat.le_self_pow (by omega) q)
  have hqr_dvd : ℓ ∣ q ^ r - 1 := by
    have h0 := (adamsOrder_zmod_eq_zero_iff hq2 hr1 hndvd).mpr (dvd_refl r)
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hnat : AdamsOrder.adamsOrder q r = q ^ r - 1 := by
      have h := (AdamsOrder.one_le_adamsOrder hq2 hr1).2.2; omega
    rwa [hnat] at h0
  rw [padicValNat_card_GL_eq_sum F N ℓ hndvd]
  have hzero : ∀ j ∈ Finset.Icc 1 N, ¬ r ∣ j → multiplicity ℓ (q ^ j - 1) = 0 := fun j hj hnd ↦ by
    rw [Finset.mem_Icc] at hj
    refine multiplicity_eq_zero_of_not_dvd fun hd ↦ hnd ?_
    rw [← adamsOrder_zmod_eq_zero_iff hq2 hj.1 hndvd, ZMod.natCast_eq_zero_iff]
    have hnat : AdamsOrder.adamsOrder q j = q ^ j - 1 := by
      have h := (AdamsOrder.one_le_adamsOrder hq2 hj.1).2.2; omega
    rwa [hnat]
  have hsub : (Finset.Icc 1 m).image (fun k ↦ r * k) ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨by nlinarith, ?_⟩
    calc r * k ≤ r * (N / r) := Nat.mul_le_mul_left r hk.2
      _ ≤ N := Nat.mul_div_le N r
  rw [← Finset.sum_subset hsub (fun j hj hnot ↦ hzero j hj fun ⟨k, hk⟩ ↦ hnot <|
    Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by
      rw [Finset.mem_Icc] at hj; cases k with | zero => simp at hk; omega | succ _ => omega,
      by rw [Finset.mem_Icc] at hj; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩,
      hk.symm⟩)]
  rw [Finset.sum_image fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hab]
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      multiplicity ℓ (q ^ (r * k) - 1) = multiplicity ℓ (q ^ r - 1) + multiplicity ℓ k :=
    fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [pow_mul]
    exact padicValNat_pow_sub_one hqr2 hqr_dvd (Or.inl hodd) hk.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, sum_multiplicity_Icc_eq_factorial ℓ m]

/-- **Dyadic `q ≡ 1 (mod 4)` `2`-Adic Valuation of `|GL_N(𝔽_q)|`**:
when `4 ∣ q - 1`, `multiplicity 2 |GL_N(F)| = N * multiplicity 2 (q - 1) + multiplicity 2 N!`. -/
theorem padicValNat_card_GL_dyadic_one (F : Type*) [Field F] [Fintype F]
    (N : ℕ) (h4 : 4 ∣ Fintype.card F - 1) :
    let q := Fintype.card F
    multiplicity 2 (Nat.card (Matrix.GeneralLinearGroup (Fin N) F)) =
      N * multiplicity 2 (q - 1) + multiplicity 2 N.factorial := by
  intro q
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have h2dvd : 2 ∣ q - 1 := dvd_trans (by decide : 2 ∣ 4) h4
  have hndvd : ¬ 2 ∣ q := fun h2q ↦ by
    have h1 : 2 ∣ q - (q - 1) := Nat.dvd_sub h2q h2dvd
    rw [Nat.sub_sub_self (by omega)] at h1
    exact Nat.prime_two.not_dvd_one h1
  rw [padicValNat_card_GL_eq_sum F N 2 hndvd]
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      multiplicity 2 (q ^ j - 1) = multiplicity 2 (q - 1) + multiplicity 2 j := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact padicValNat_pow_sub_one hq2 h2dvd (Or.inr h4) hj.1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, smul_eq_mul, sum_multiplicity_Icc_eq_factorial 2 N]

/-- **Dyadic `q ≡ 3 (mod 4)` `2`-Adic Valuation of `|GL_N(𝔽_q)|`**:
when `4 ∣ q + 1`, `v_2(|GL_N(F)|) = (N / 2) * (v_2(q + 1) + 2) + N % 2 + v_2((N / 2)!)`. -/
theorem padicValNat_card_GL_dyadic_three (F : Type*) [Field F] [Fintype F]
    (N : ℕ) (h4 : 4 ∣ Fintype.card F + 1) :
    let q := Fintype.card F
    let m := N / 2
    multiplicity 2 (Nat.card (Matrix.GeneralLinearGroup (Fin N) F)) =
      m * (multiplicity 2 (q + 1) + 2) + N % 2 + multiplicity 2 m.factorial := by
  intro q m
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have h2_q1 : 2 ∣ q - 1 := by rcases h4 with ⟨t, ht⟩; exact ⟨2 * t - 1, by omega⟩
  have hnot4_q1 : ¬ 4 ∣ q - 1 := by
    intro h4'; rcases h4 with ⟨t, ht⟩; rcases h4' with ⟨s, hs⟩; omega
  have hv_q1 : multiplicity 2 (q - 1) = 1 := by
    have hge : 1 ≤ multiplicity 2 (q - 1) :=
      one_le_multiplicity_of_dvd (by omega) h2_q1
    have hlt : multiplicity 2 (q - 1) < 2 := by
      by_contra hle
      push Not at hle
      have h4d : 2 ^ 2 ∣ q - 1 := (multiplicity_dvd_iff_le (by omega)).mpr hle
      exact hnot4_q1 h4d
    omega
  have hndvd : ¬ 2 ∣ q := fun h2q ↦ by
    have h1 : 2 ∣ q - (q - 1) := Nat.dvd_sub h2q h2_q1
    rw [Nat.sub_sub_self (by omega)] at h1
    exact Nat.prime_two.not_dvd_one h1
  have hqsq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h1 : 1 ≤ q := by omega
    have h2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    zify [h1, h2]; ring
  have h4_qsq : 4 ∣ q ^ 2 - 1 := by rw [hqsq]; exact dvd_mul_of_dvd_right h4 _
  have hv_qsq : multiplicity 2 (q ^ 2 - 1) = multiplicity 2 (q + 1) + 1 := by
    rw [hqsq, Nat.multiplicity_mul (by omega) (by omega), hv_q1, add_comm]
  rw [padicValNat_card_GL_eq_sum F N 2 hndvd,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun j ↦ 2 ∣ j)]
  have heven_eq : (Finset.Icc 1 N).filter (fun j ↦ 2 ∣ j) = (Finset.Icc 1 m).image (2 * ·) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hj1, hjN⟩, ⟨k, rfl⟩⟩; exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkm⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
  have hodd_eq : (Finset.Icc 1 N).filter (fun j ↦ ¬ 2 ∣ j) =
      (Finset.range (m + N % 2)).image (fun k ↦ 2 * k + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨_hj1, hjN⟩, hnd⟩
      exact ⟨j / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [heven_eq, hodd_eq,
    Finset.sum_image (fun a _ b _ hab ↦ by omega),
    Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have heven_sum : ∑ k ∈ Finset.Icc 1 m, multiplicity 2 (q ^ (2 * k) - 1) =
      m * (multiplicity 2 (q + 1) + 1) + multiplicity 2 m.factorial := by
    have ht : ∀ k ∈ Finset.Icc 1 m,
        multiplicity 2 (q ^ (2 * k) - 1) = (multiplicity 2 (q + 1) + 1) + multiplicity 2 k :=
      fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [pow_mul, ← hv_qsq]
      exact padicValNat_pow_sub_one (by nlinarith) (dvd_trans (by decide : 2 ∣ 4) h4_qsq)
        (Or.inr h4_qsq) hk.1
    rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, sum_multiplicity_Icc_eq_factorial 2 m]
  have hodd_sum : ∑ k ∈ Finset.range (m + N % 2), multiplicity 2 (q ^ (2 * k + 1) - 1) =
      m + N % 2 := by
    have ht : ∀ k ∈ Finset.range (m + N % 2), multiplicity 2 (q ^ (2 * k + 1) - 1) = 1 :=
      fun k _ ↦ by
      rw [multiplicity_pow_sub_one_of_not_dvd hq2 h2_q1 (by omega) (by omega), hv_q1]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [heven_sum, hodd_sum]; ring

end LiftingTheExponent

/-! ### 2. Spectator Nakaoka Wreath Detection -/

section SpectatorNakaoka

/-- **Nakaoka Wreath Detection with an Arbitrary Finite Spectator Group `A`**:
for finite groups `A, H` and any prime `ℓ`, any class `z ∈ CohomologyRing (ZMod ℓ) (A × (H ≀ C_ℓ))`
whose restrictions to `A × H^ℓ` and `A × (H × C_ℓ)` both vanish is identically `0`. -/
theorem nakaoka_wreath_detection_prod (A H : Type) [Group A] [Finite A] [Group H] [Finite H]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (z : groupCohomology.CohomologyRing (ZMod ℓ) (A × CyclicWreath H ℓ))
    (hB : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      ((MonoidHom.id A).prodMap (wreathBaseIncl H ℓ)) z = 0)
    (hD : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      ((MonoidHom.id A).prodMap (wreathDiagHom H ℓ)) z = 0) :
    z = 0 := by
  let RA := groupCohomology.CohomologyRing (ZMod ℓ) A
  let RW := groupCohomology.CohomologyRing (ZMod ℓ) (CyclicWreath H ℓ)
  let RB := groupCohomology.CohomologyRing (ZMod ℓ) (ZMod ℓ → H)
  let RD := groupCohomology.CohomologyRing (ZMod ℓ) (H × CyclicGrp ℓ)
  let rB : RW →ₗ[ZMod ℓ] RB :=
    (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathBaseIncl H ℓ)).toLinearMap
  let rD : RW →ₗ[ZMod ℓ] RD :=
    (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (wreathDiagHom H ℓ)).toLinearMap
  let φ : RW →ₗ[ZMod ℓ] RB × RD := rB.prod rD
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    exact nakaoka_wreath_detection_ring H ℓ w (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  have hl_inj : Function.Injective (LinearMap.lTensor RA φ) :=
    Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
  let eW := groupCohomologyKunnethEquiv (ZMod ℓ) A (CyclicWreath H ℓ)
  let eB := groupCohomologyKunnethEquiv (ZMod ℓ) A (ZMod ℓ → H)
  let eD := groupCohomologyKunnethEquiv (ZMod ℓ) A (H × CyclicGrp ℓ)
  obtain ⟨u, rfl⟩ := eW.surjective z
  have hid : (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (MonoidHom.id A)).toLinearMap =
      LinearMap.id :=
    LinearMap.ext fun x ↦ AlgHom.congr_fun
      (groupCohomology.cohomologyRingMap_id (k := ZMod ℓ) (G := A)) x
  have huB : LinearMap.lTensor RA rB u = 0 := by
    apply eB.injective
    rw [map_zero]
    have hnat := groupCohomologyKunnethMap_naturality (ZMod ℓ) (MonoidHom.id A)
      (wreathBaseIncl H ℓ) u
    rw [hid] at hnat
    have hnat' : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          ((MonoidHom.id A).prodMap (wreathBaseIncl H ℓ)) (eW u) =
        eB (LinearMap.lTensor RA rB u) := by
      rw [groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethEquiv_apply]
      exact hnat
    exact hnat'.symm.trans hB
  have huD : LinearMap.lTensor RA rD u = 0 := by
    apply eD.injective
    rw [map_zero]
    have hnat := groupCohomologyKunnethMap_naturality (ZMod ℓ) (MonoidHom.id A)
      (wreathDiagHom H ℓ) u
    rw [hid] at hnat
    have hnat' : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          ((MonoidHom.id A).prodMap (wreathDiagHom H ℓ)) (eW u) =
        eD (LinearMap.lTensor RA rD u) := by
      rw [groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethEquiv_apply]
      exact hnat
    exact hnat'.symm.trans hD
  have hu0 : LinearMap.lTensor RA φ u = 0 := by
    apply (TensorProduct.prodRight (ZMod ℓ) (ZMod ℓ) RA RB RD).injective
    rw [map_zero]
    have hcomp : ∀ t : RA ⊗[ZMod ℓ] RW,
        TensorProduct.prodRight (ZMod ℓ) (ZMod ℓ) RA RB RD (LinearMap.lTensor RA φ t) =
          (LinearMap.lTensor RA rB t, LinearMap.lTensor RA rD t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul a w => rfl
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.mk_add_mk]
    rw [hcomp u, huB, huD]; rfl
  have hu_eq : u = 0 := hl_inj (hu0.trans (map_zero _).symm)
  rw [hu_eq, map_zero]

/-- **Spectator Wreath Step via Ambient Diagonal Conjugation**:
if `Φ : A × CyclicWreath H ℓ →* Γ` conjugates `id_A × wreathDiagHom H ℓ` by an ambient element
`V ∈ Γ` into `id_A × (wreathBaseIncl H ℓ ∘ ψ)`, then vanishing on `A × H^ℓ` alone forces
vanishing on `A × CyclicWreath H ℓ`. -/
theorem wreath_step_detection_prod_of_diag_conj {A H Γ : Type}
    [Group A] [Finite A] [Group H] [Finite H] [Group Γ]
    (ℓ : ℕ) [Fact ℓ.Prime] (Φ : A × CyclicWreath H ℓ →* Γ)
    (V : Γ) (ψ : H × CyclicGrp ℓ →* (ZMod ℓ → H))
    (hconj : ∀ (a : A) (x : H × CyclicGrp ℓ),
      Φ (a, wreathDiagHom H ℓ x) = V⁻¹ * Φ (a, wreathBaseIncl H ℓ (ψ x)) * V)
    (y : groupCohomology.CohomologyRing (ZMod ℓ) Γ)
    (hB : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
      (Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl H ℓ))) y = 0) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ y = 0 := by
  apply nakaoka_wreath_detection_prod A H ℓ
  · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]; exact hB
  · rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
    have hceq := cohomologyRingMap_eq_of_conj (k := ZMod ℓ)
      (f₁ := (Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl H ℓ))).comp
        ((MonoidHom.id A).prodMap ψ))
      (f₂ := Φ.comp ((MonoidHom.id A).prodMap (wreathDiagHom H ℓ))) V
      (fun ⟨a, x⟩ ↦ hconj a x)
    rw [hceq, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hB, map_zero]

end SpectatorNakaoka

/-! ### 3. Iterated Block-Wreath Matrix Embeddings and Universal Detection -/

section BlockWreathDetection

/-- Reindexing isomorphism `GL α R ≃* GL β R` induced by a bijection `e : α ≃ β`. -/
def glCongr {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.GeneralLinearGroup α R ≃* Matrix.GeneralLinearGroup β R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv

@[simp]
theorem glCongr_val_apply {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix.GeneralLinearGroup α R) (i j : β) :
    (glCongr e M).1 i j = M.1 (e.symm i) (e.symm j) := by rfl

/-- Product homomorphism `A × B →* Γ` built from two homomorphisms `f : A →* Γ` and `g : B →* Γ`
with pointwise commuting images. -/
def prodCommHom {A B Γ : Type*} [Monoid A] [Monoid B] [Monoid Γ]
    (f : A →* Γ) (g : B →* Γ) (hcomm : ∀ a b, f a * g b = g b * f a) : A × B →* Γ where
  toFun p := f p.1 * g p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc f p.1 * f q.1 * (g p.2 * g q.2)
        = f p.1 * ((f q.1 * g p.2) * g q.2) := by simp only [mul_assoc]
      _ = f p.1 * ((g p.2 * f q.1) * g q.2) := by rw [hcomm q.1 p.2]
      _ = (f p.1 * g p.2) * (f q.1 * g q.2) := by simp only [mul_assoc]

@[simp]
theorem prodCommHom_apply {A B Γ : Type*} [Monoid A] [Monoid B] [Monoid Γ]
    (f : A →* Γ) (g : B →* Γ) (hcomm : ∀ a b, f a * g b = g b * f a) (p : A × B) :
    prodCommHom f g hcomm p = f p.1 * g p.2 := by rfl

/-- Iterated cyclic wreath product `W_s(H₀) = H₀ ≀ C_ℓ ≀ ⋯ ≀ C_ℓ` (`s` layers) with explicit
`Group` bundle for uniform universe-0 induction. -/
@[expose]
def iterBlockWreathAux (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] : ℕ → Σ G : Type, Group G
  | 0 => ⟨H₀, inferInstance⟩
  | s + 1 =>
    let IH := iterBlockWreathAux H₀ ℓ s
    let _ : Group IH.1 := IH.2
    ⟨CyclicWreath IH.1 ℓ, inferInstance⟩

/-- Iterated cyclic wreath product `H₀ ≀ C_ℓ ≀ ⋯ ≀ C_ℓ` of depth `s` over a base group `H₀`. -/
abbrev iterBlockWreath (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (s : ℕ) : Type :=
  (iterBlockWreathAux H₀ ℓ s).1

instance instGroupIterBlockWreath (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (s : ℕ) :
    Group (iterBlockWreath H₀ ℓ s) :=
  (iterBlockWreathAux H₀ ℓ s).2

instance instFiniteIterBlockWreath (H₀ : Type) [Group H₀] [Finite H₀] (ℓ : ℕ) [NeZero ℓ] :
    ∀ s : ℕ, Finite (iterBlockWreath H₀ ℓ s)
  | 0 => ‹Finite H₀›
  | s + 1 =>
    let _ : Finite (iterBlockWreath H₀ ℓ s) := instFiniteIterBlockWreath H₀ ℓ s
    Finite.of_equiv ((ZMod ℓ → iterBlockWreath H₀ ℓ s) × CyclicGrp ℓ)
      SemidirectProduct.equivProd.symm

/-- Unfolding `iterBlockWreath H₀ ℓ 0 = H₀`. -/
theorem iterBlockWreath_zero (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] :
    iterBlockWreath H₀ ℓ 0 = H₀ := rfl

/-- Unfolding `iterBlockWreath H₀ ℓ (s + 1) = CyclicWreath (iterBlockWreath H₀ ℓ s) ℓ`. -/
theorem iterBlockWreath_succ (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] (s : ℕ) :
    iterBlockWreath H₀ ℓ (s + 1) = CyclicWreath (iterBlockWreath H₀ ℓ s) ℓ := rfl

/-- Block-monomial matrix embedding `CyclicWreath H ℓ →* GL (ZMod ℓ × Fin d) R` attached to
`ι : H →* GL (Fin d) R`: `w = (b, c)` sends block `q` to `q + c` multiplied on the left by
`ι (b (q + c))`. -/
def cyclicWreathMatHom {R : Type*} [CommRing R] {H : Type} [Group H] (ℓ d : ℕ) [NeZero ℓ]
    (ι : H →* Matrix.GeneralLinearGroup (Fin d) R) :
    CyclicWreath H ℓ →* Matrix.GeneralLinearGroup (ZMod ℓ × Fin d) R where
  toFun w :=
    { val := Matrix.of fun p q ↦ if p.1 = q.1 + Multiplicative.toAdd w.right then
        (ι (w.left p.1)).1 p.2 q.2 else 0
      inv := Matrix.of fun p q ↦ if q.1 = p.1 + Multiplicative.toAdd w.right then
        (ι (w.left q.1))⁻¹.1 p.2 q.2 else 0
      val_inv := by
        ext ⟨a, i⟩ ⟨b, j⟩
        rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single (a - Multiplicative.toAdd w.right)]
        · have ha : a = a - Multiplicative.toAdd w.right + Multiplicative.toAdd w.right := by abel
          by_cases hab : a = b
          · subst hab
            simp only [ite_eq_left ha, Prod.mk.injEq, true_and]
            have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M i j)
              (congrArg Units.val (mul_inv_cancel (ι (w.left a))))
            rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at hmul
            exact hmul
          · have hne : b ≠ a - Multiplicative.toAdd w.right + Multiplicative.toAdd w.right := by
              rw [← ha]; exact Ne.symm hab
            rw [ite_eq_right (fun h ↦ hab (congrArg Prod.fst h))]
            exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hne, mul_zero]
        · intro c _ hc
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : a ≠ c + Multiplicative.toAdd w.right := fun h ↦ hc (by rw [h]; abel)
          rw [ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      inv_val := by
        ext ⟨a, i⟩ ⟨b, j⟩
        rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single (a + Multiplicative.toAdd w.right)]
        · by_cases hab : a = b
          · subst hab
            simp only [↓reduceIte, Prod.mk.injEq, true_and]
            have hmul := congrArg (fun M : Matrix (Fin d) (Fin d) R ↦ M i j)
              (congrArg Units.val (inv_mul_cancel (ι (w.left (a + Multiplicative.toAdd w.right)))))
            rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at hmul
            exact hmul
          · have hne : a + Multiplicative.toAdd w.right ≠ b + Multiplicative.toAdd w.right :=
              fun h ↦ hab (add_right_cancel h)
            rw [ite_eq_right (fun h ↦ hab (congrArg Prod.fst h))]
            exact Finset.sum_eq_zero fun k _ ↦ by simp [hne]
        · intro c _ hc
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [ite_eq_right hc, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h }
  map_one' := by
    apply Units.ext; ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Units.val_one, Matrix.of_apply, SemidirectProduct.one_right, toAdd_one, add_zero,
      SemidirectProduct.one_left, Pi.one_apply, map_one, Matrix.one_apply]
    by_cases hab : a = b <;> simp [hab]
  map_mul' w₁ w₂ := by
    apply Units.ext; ext ⟨a, i⟩ ⟨b, j⟩
    change (if a = b + Multiplicative.toAdd (w₁.right * w₂.right) then
        (ι (w₁.left a * w₂.left (w₁.right⁻¹ • a))).1 i j else 0) =
      ∑ k : ZMod ℓ × Fin d,
        (if a = k.1 + Multiplicative.toAdd w₁.right then (ι (w₁.left a)).1 i k.2 else 0) *
        (if k.1 = b + Multiplicative.toAdd w₂.right then (ι (w₂.left k.1)).1 k.2 j else 0)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (b + Multiplicative.toAdd w₂.right)]
    · rw [toAdd_mul]
      have hact : w₁.right⁻¹ • a = a - Multiplicative.toAdd w₁.right := by
        change Multiplicative.toAdd w₁.right⁻¹ + a = a - Multiplicative.toAdd w₁.right
        rw [toAdd_inv]; abel
      by_cases hab : a = b + (Multiplicative.toAdd w₁.right + Multiplicative.toAdd w₂.right)
      · have hab' : a = b + Multiplicative.toAdd w₂.right + Multiplicative.toAdd w₁.right := by
          rw [hab]; abel
        have hsub : w₁.right⁻¹ • a = b + Multiplicative.toAdd w₂.right := by
          rw [hact, hab]; abel
        rw [ite_eq_left hab, hsub, map_mul, Units.val_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_left hab', ite_eq_left rfl]
      · have hab' : a ≠ b + Multiplicative.toAdd w₂.right + Multiplicative.toAdd w₁.right :=
          fun h ↦ hab (by rw [h]; abel)
        rw [ite_eq_right hab]
        exact (Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hab', zero_mul]).symm
    · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right hc, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem cyclicWreathMatHom_val_apply {R : Type*} [CommRing R] {H : Type} [Group H]
    (ℓ d : ℕ) [NeZero ℓ] (ι : H →* Matrix.GeneralLinearGroup (Fin d) R)
    (w : CyclicWreath H ℓ) (p q : ZMod ℓ × Fin d) :
    (cyclicWreathMatHom ℓ d ι w).1 p q =
      if p.1 = q.1 + Multiplicative.toAdd w.right then (ι (w.left p.1)).1 p.2 q.2 else 0 := by
  rfl

/-- Reindexing equivalence `(ZMod ℓ × Fin (ℓ ^ s * d)) ≃ Fin (ℓ ^ (s + 1) * d)`. -/
def blockStepEquiv (ℓ d s : ℕ) [NeZero ℓ] :
    ZMod ℓ × Fin (ℓ ^ s * d) ≃ Fin (ℓ ^ (s + 1) * d) :=
  ((Equiv.refl (ZMod ℓ)).prodCongr finProdFinEquiv.symm).trans
    ((Equiv.prodAssoc (ZMod ℓ) (Fin (ℓ ^ s)) (Fin d)).symm.trans
      (((zmodProdFinPowEquiv ℓ s).prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv))

theorem blockStepEquiv_finProdFin (ℓ d s : ℕ) [NeZero ℓ]
    (q : ZMod ℓ × Fin (ℓ ^ s)) (r : Fin d) :
    blockStepEquiv ℓ d s (q.1, finProdFinEquiv (q.2, r)) =
      finProdFinEquiv (zmodProdFinPowEquiv ℓ s q, r) := by
  simp [blockStepEquiv]

/-- Block-matrix embedding `iterBlockWreath H₀ ℓ s →* GL (Fin (ℓ ^ s * d)) R`. -/
def iterBlockWreathMatHom {R : Type*} [CommRing R] {H₀ : Type} [Group H₀] (ℓ d : ℕ) [NeZero ℓ]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R) :
    ∀ s : ℕ, iterBlockWreath H₀ ℓ s →* Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R
  | 0 =>
    (glCongr (finCongr (one_mul d).symm)).toMonoidHom.comp ι₀
  | s + 1 =>
    (glCongr (blockStepEquiv ℓ d s)).toMonoidHom.comp
      (cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s))

theorem iterBlockWreathMatHom_zero {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (x : iterBlockWreath H₀ ℓ 0) :
    iterBlockWreathMatHom ℓ d ι₀ 0 x = glCongr (finCongr (one_mul d).symm) (ι₀ x) := by
  rfl

@[simp]
theorem iterBlockWreathMatHom_succ {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (s : ℕ) (w : iterBlockWreath H₀ ℓ (s + 1)) :
    iterBlockWreathMatHom ℓ d ι₀ (s + 1) w =
      glCongr (blockStepEquiv ℓ d s)
        (cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s) w) := by
  rfl

/-- Central scalar embedding `C_ℓ →* iterBlockWreath H₀ ℓ s` obtained by applying `z₀ : C_ℓ →* H₀`
simultaneously on every leaf coordinate. -/
def iterBlockWreathScalar {H₀ : Type} [Group H₀] (ℓ : ℕ) [NeZero ℓ] (z₀ : CyclicGrp ℓ →* H₀) :
    ∀ s : ℕ, CyclicGrp ℓ →* iterBlockWreath H₀ ℓ s
  | 0 => z₀
  | s + 1 =>
    (wreathBaseIncl (iterBlockWreath H₀ ℓ s) ℓ).comp
      (MonoidHom.pi fun _ : ZMod ℓ ↦ iterBlockWreathScalar ℓ z₀ s)

theorem iterBlockWreathScalar_comm {H₀ : Type} [Group H₀] (ℓ : ℕ) [NeZero ℓ]
    (z₀ : CyclicGrp ℓ →* H₀) (hz₀_comm : ∀ c h, z₀ c * h = h * z₀ c) :
    ∀ (s : ℕ) (c : CyclicGrp ℓ) (w : iterBlockWreath H₀ ℓ s),
      iterBlockWreathScalar ℓ z₀ s c * w = w * iterBlockWreathScalar ℓ z₀ s c
  | 0, c, h => hz₀_comm c h
  | s + 1, c, w => by
    let u : CyclicWreath (iterBlockWreath H₀ ℓ s) ℓ := iterBlockWreathScalar ℓ z₀ (s + 1) c
    let w' : CyclicWreath (iterBlockWreath H₀ ℓ s) ℓ := w
    change u * w' = w' * u
    apply SemidirectProduct.ext
    · funext a
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left]
      have hl : u.left = fun _ ↦ iterBlockWreathScalar ℓ z₀ s c := rfl
      have hr : u.right = 1 := rfl
      rw [hl, hr, map_one, MulAut.one_apply]
      change iterBlockWreathScalar ℓ z₀ s c * w'.left a =
        w'.left a * iterBlockWreathScalar ℓ z₀ s c
      exact iterBlockWreathScalar_comm ℓ z₀ hz₀_comm s c (w'.left a)
    · change 1 * w'.right = w'.right * 1; simp

theorem iterBlockWreathMatHom_scalar {R : Type*} [CommRing R] {H₀ : Type} [Group H₀]
    (ℓ d : ℕ) [NeZero ℓ] (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (ζ : Rˣ) (z₀ : CyclicGrp ℓ →* H₀)
    (hz₀_mat : ∀ c : CyclicGrp ℓ,
      (ι₀ (z₀ c)).1 = (ζ : R) ^ (Multiplicative.toAdd c).val • 1) :
    ∀ (s : ℕ) (c : CyclicGrp ℓ),
      (iterBlockWreathMatHom ℓ d ι₀ s (iterBlockWreathScalar ℓ z₀ s c)).1 =
        (ζ : R) ^ (Multiplicative.toAdd c).val • 1
  | 0, c => by
    ext i j
    let i' : Fin (1 * d) := i
    let j' : Fin (1 * d) := j
    have hval := glCongr_val_apply (finCongr (one_mul d).symm) (ι₀ (z₀ c)) i' j'
    change (glCongr (finCongr (one_mul d).symm) (ι₀ (z₀ c))).1 i' j' =
      ((ζ : R) ^ (Multiplicative.toAdd c).val • (1 : Matrix (Fin (1 * d)) (Fin (1 * d)) R)) i' j'
    rw [hval, hz₀_mat c, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.one_apply]
    simp only [Equiv.apply_eq_iff_eq]
  | s + 1, c => by
    ext i j
    let e := blockStepEquiv ℓ d s
    change (cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s)
        (iterBlockWreathScalar ℓ z₀ (s + 1) c)).1 (e.symm i) (e.symm j) = _
    change (if (e.symm i).1 = (e.symm j).1 + 0 then
        (iterBlockWreathMatHom ℓ d ι₀ s (iterBlockWreathScalar ℓ z₀ s c)).1
          (e.symm i).2 (e.symm j).2 else 0) = _
    rw [add_zero, iterBlockWreathMatHom_scalar ℓ d ι₀ ζ z₀ hz₀_mat s c]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e.symm i ≠ e.symm j := fun h ↦ hij (e.symm.injective h)
      by_cases h1 : (e.symm i).1 = (e.symm j).1
      · have h2 : (e.symm i).2 ≠ (e.symm j).2 := fun h2 ↦ hne (Prod.ext h1 h2)
        simp [hij, h1, h2]
      · simp [hij, h1]

/-- Base diagonal torus inclusion `(Fin (ℓ ^ s) → H₀) →* iterBlockWreath H₀ ℓ s`. -/
def iterBlockWreathBaseIncl (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ] :
    ∀ s : ℕ, (Fin (ℓ ^ s) → H₀) →* iterBlockWreath H₀ ℓ s
  | 0 => Pi.evalMonoidHom (fun _ : Fin (ℓ ^ 0) ↦ H₀) 0
  | s + 1 =>
    (wreathBaseIncl (iterBlockWreath H₀ ℓ s) ℓ).comp
      (MonoidHom.pi fun a : ZMod ℓ ↦
        (iterBlockWreathBaseIncl H₀ ℓ s).comp
          (MonoidHom.pi fun j : Fin (ℓ ^ s) ↦
            Pi.evalMonoidHom (fun _ : Fin (ℓ ^ (s + 1)) ↦ H₀)
              (zmodProdFinPowEquiv ℓ s (a, j))))

theorem iterBlockWreathBaseIncl_zero (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ]
    (t : Fin (ℓ ^ 0) → H₀) :
    iterBlockWreathBaseIncl H₀ ℓ 0 t = t 0 := by
  rfl

@[simp]
theorem iterBlockWreathBaseIncl_succ (H₀ : Type) [Group H₀] (ℓ : ℕ) [NeZero ℓ]
    (s : ℕ) (t : Fin (ℓ ^ (s + 1)) → H₀) :
    iterBlockWreathBaseIncl H₀ ℓ (s + 1) t =
      wreathBaseIncl (iterBlockWreath H₀ ℓ s) ℓ
        (fun a ↦ iterBlockWreathBaseIncl H₀ ℓ s fun j ↦ t (zmodProdFinPowEquiv ℓ s (a, j))) := by
  rfl

/-- Diagonal single-block embedding `GL (Fin m) R →* GL (ZMod ℓ × Fin m) R` placing `M` in block
`a` and identity matrices in all other `ZMod ℓ`-blocks. -/
private def singleBlockEmb {R : Type*} [CommRing R] (ℓ m : ℕ) [NeZero ℓ] (a : ZMod ℓ) :
    Matrix.GeneralLinearGroup (Fin m) R →* Matrix.GeneralLinearGroup (ZMod ℓ × Fin m) R where
  toFun M :=
    { val := Matrix.of fun p q ↦ if p.1 = q.1 then
        if p.1 = a then M.1 p.2 q.2 else (1 : Matrix (Fin m) (Fin m) R) p.2 q.2 else 0
      inv := Matrix.of fun p q ↦ if p.1 = q.1 then
        if p.1 = a then M⁻¹.1 p.2 q.2 else (1 : Matrix (Fin m) (Fin m) R) p.2 q.2 else 0
      val_inv := by
        ext ⟨u, i⟩ ⟨v, j⟩
        rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single u]
        · by_cases huv : u = v
          · subst huv
            by_cases hua : u = a
            · subst hua
              simp only [↓reduceIte, Prod.mk.injEq, true_and]
              have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                (congrArg Units.val (mul_inv_cancel M))
              rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at hm
              exact hm
            · simp only [↓reduceIte, hua, Prod.mk.injEq, true_and]
              have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) R))
              rw [Matrix.mul_apply, Matrix.one_apply] at hm
              exact hm
          · rw [ite_eq_right (fun h ↦ huv (congrArg Prod.fst h))]
            exact Finset.sum_eq_zero fun k _ ↦ by simp [huv]
        · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      inv_val := by
        ext ⟨u, i⟩ ⟨v, j⟩
        rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
        simp only [Matrix.of_apply]
        rw [Finset.sum_eq_single u]
        · by_cases huv : u = v
          · subst huv
            by_cases hua : u = a
            · subst hua
              simp only [↓reduceIte, Prod.mk.injEq, true_and]
              have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                (congrArg Units.val (inv_mul_cancel M))
              rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at hm
              exact hm
            · simp only [↓reduceIte, hua, Prod.mk.injEq, true_and]
              have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
                (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) R))
              rw [Matrix.mul_apply, Matrix.one_apply] at hm
              exact hm
          · rw [ite_eq_right (fun h ↦ huv (congrArg Prod.fst h))]
            exact Finset.sum_eq_zero fun k _ ↦ by simp [huv]
        · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h }
  map_one' := by
    apply Units.ext; ext ⟨u, i⟩ ⟨v, j⟩
    simp only [Units.val_one, Matrix.one_apply, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; by_cases hua : u = a <;> simp [hua]
    · simp [huv]
  map_mul' M₁ M₂ := by
    apply Units.ext; ext ⟨u, i⟩ ⟨v, j⟩
    conv_rhs => rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv
        by_cases hua : u = a
        · subst hua; simp [Matrix.mul_apply]
        · simp only [↓reduceIte, hua]
          have hm := congrArg (fun X : Matrix _ _ R ↦ X i j)
            (Matrix.one_mul (1 : Matrix (Fin m) (Fin m) R))
          rw [Matrix.mul_apply] at hm
          exact hm.symm
      · rw [ite_eq_right huv]
        exact (Finset.sum_eq_zero fun k _ ↦ by simp [huv]).symm
    · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Splitting a block-diagonal wreath-base matrix at coordinate `a₀`:
`cyclicWreathMatHom ι (wreathBaseIncl b) = singleBlockEmb a₀ (ι (b a₀)) *
cyclicWreathMatHom ι (wreathBaseIncl (Function.update b a₀ 1))`. -/
private lemma cyclicWreathMatHom_base_split {R : Type*} [CommRing R] {H : Type} [Group H]
    (ℓ m : ℕ) [NeZero ℓ] (ι : H →* Matrix.GeneralLinearGroup (Fin m) R)
    (a₀ : ZMod ℓ) (b : ZMod ℓ → H) :
    cyclicWreathMatHom ℓ m ι (wreathBaseIncl H ℓ b) =
      singleBlockEmb ℓ m a₀ (ι (b a₀)) *
        cyclicWreathMatHom ℓ m ι (wreathBaseIncl H ℓ (Function.update b a₀ 1)) := by
  apply Units.ext; ext ⟨u, i⟩ ⟨v, j⟩
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  change (if u = v + 0 then (ι (b u)).1 i j else 0) =
    ∑ c : ZMod ℓ, ∑ k : Fin m,
      (if u = c then if u = a₀ then (ι (b a₀)).1 i k else (1 : Matrix (Fin m) _ R) i k else 0) *
      (if c = v + 0 then (ι (Function.update b a₀ 1 c)).1 k j else 0)
  rw [add_zero, Finset.sum_eq_single u]
  · by_cases huv : u = v
    · subst huv
      by_cases hua : u = a₀
      · subst hua
        simp only [↓reduceIte, Function.update_self, map_one, Units.val_one]
        exact (congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.mul_one (ι (b u)).1)).symm
      · simp only [↓reduceIte, hua, Function.update_of_ne hua]
        exact (congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.one_mul (ι (b u)).1)).symm
    · rw [ite_eq_right huv]
      exact (Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right huv, mul_zero]).symm
  · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any `singleBlockEmb a₀ M` commutes with every wreath-base matrix supported away from `a₀`. -/
private lemma cyclicWreathMatHom_base_comm_singleBlock {R : Type*} [CommRing R] {H : Type}
    [Group H] (ℓ m : ℕ) [NeZero ℓ] (ι : H →* Matrix.GeneralLinearGroup (Fin m) R)
    (a₀ : ZMod ℓ) (b : ZMod ℓ → H) (hb : b a₀ = 1) (M : Matrix.GeneralLinearGroup (Fin m) R) :
    cyclicWreathMatHom ℓ m ι (wreathBaseIncl H ℓ b) * singleBlockEmb ℓ m a₀ M =
      singleBlockEmb ℓ m a₀ M * cyclicWreathMatHom ℓ m ι (wreathBaseIncl H ℓ b) := by
  apply Units.ext; ext ⟨u, i⟩ ⟨v, j⟩
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  change (∑ c : ZMod ℓ, ∑ k : Fin m,
      (if u = c + 0 then (ι (b u)).1 i k else 0) *
      (if c = v then if c = a₀ then M.1 k j else (1 : Matrix (Fin m) _ R) k j else 0)) =
    ∑ c : ZMod ℓ, ∑ k : Fin m,
      (if u = c then if u = a₀ then M.1 i k else (1 : Matrix (Fin m) _ R) i k else 0) *
      (if c = v + 0 then (ι (b c)).1 k j else 0)
  rw [Finset.sum_eq_single u, Finset.sum_eq_single u]
  · by_cases huv : u = v
    · subst huv
      by_cases hua : u = a₀
      · subst hua
        simp only [add_zero, ↓reduceIte, hb, map_one, Units.val_one]
        have h1 := congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.one_mul M.1)
        have h2 := congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.mul_one M.1)
        exact h1.trans h2.symm
      · simp only [add_zero, ↓reduceIte, hua]
        have h1 := congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.mul_one (ι (b u)).1)
        have h2 := congrArg (fun X : Matrix _ _ R ↦ X i j) (Matrix.one_mul (ι (b u)).1)
        exact h1.trans h2.symm
    · rw [Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right huv, mul_zero],
        Finset.sum_eq_zero fun k _ ↦ by rw [add_zero, ite_eq_right huv, mul_zero]]
  · intro c _ hc; exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    exact Finset.sum_eq_zero fun k _ ↦ by rw [add_zero, ite_eq_right (Ne.symm hc), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Inductive Spectator Detection for `iterBlockWreath H₀ ℓ s`**:
if `Φ : A × iterBlockWreath H₀ ℓ s →* Γ` factors on the second factor through
`emb : GL (Fin (ℓ ^ s * d)) R →* Γ` whose image commutes with `Φ(A × {1})`, then any class in
`CohomologyRing (ZMod ℓ) Γ` vanishing on `A × (Fin (ℓ ^ s) → H₀)` vanishes on
`A × iterBlockWreath H₀ ℓ s`! -/
theorem iterBlockWreath_prod_detection {R : Type*} [CommRing R] {H₀ Γ : Type}
    [Group H₀] [Finite H₀] [Group Γ] (ℓ d : ℕ) [Fact ℓ.Prime]
    (ι₀ : H₀ →* Matrix.GeneralLinearGroup (Fin d) R)
    (ζ : Rˣ) (hζ_pow : ζ ^ ℓ = 1) (hℓ_unit : IsUnit (ℓ : R))
    (hsum : ∀ a : ZMod ℓ, a ≠ 0 → ∑ b : ZMod ℓ, (ζ : R) ^ (a.val * b.val) = 0)
    (z₀ : CyclicGrp ℓ →* H₀) (hz₀_comm : ∀ c h, z₀ c * h = h * z₀ c)
    (hz₀_mat : ∀ c : CyclicGrp ℓ, (ι₀ (z₀ c)).1 = (ζ : R) ^ (Multiplicative.toAdd c).val • 1) :
    ∀ (s : ℕ) {A : Type} [Group A] [Finite A]
      (embA : A →* Γ) (embM : Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R →* Γ)
      (hcomm : ∀ a M, embA a * embM M = embM M * embA a)
      (y : groupCohomology.CohomologyRing (ZMod ℓ) Γ),
      let Φ : A × iterBlockWreath H₀ ℓ s →* Γ :=
        prodCommHom embA (embM.comp (iterBlockWreathMatHom ℓ d ι₀ s)) (fun a _ ↦ hcomm a _)
      groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          (Φ.comp ((MonoidHom.id A).prodMap (iterBlockWreathBaseIncl H₀ ℓ s))) y = 0 →
        groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ y = 0
  | 0, A, _, _, embA, embM, hcomm, y, hBase => by
    let e0 : (Fin (ℓ ^ 0) → H₀) ≃* H₀ :=
      { toFun := fun f ↦ f 0
        invFun := fun h _ ↦ h
        left_inv := fun f ↦ funext fun i ↦ by
          have hi : i.val < 1 := by simpa only [pow_zero] using i.isLt
          have h0 : i = 0 := Fin.ext (by change i.val = 0 % ℓ ^ 0; simp only [pow_zero]; omega)
          subst h0; rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let Φ : A × iterBlockWreath H₀ ℓ 0 →* Γ :=
      prodCommHom embA (embM.comp (iterBlockWreathMatHom ℓ d ι₀ 0)) (fun a w ↦ hcomm a _)
    have hBase' : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Φ.comp ((MonoidHom.id A).prodMap (iterBlockWreathBaseIncl H₀ ℓ 0))) y = 0 := hBase
    let e0inv : iterBlockWreath H₀ ℓ 0 →* (Fin (ℓ ^ 0) → H₀) := e0.symm.toMonoidHom
    have hfac : Φ = (Φ.comp ((MonoidHom.id A).prodMap (iterBlockWreathBaseIncl H₀ ℓ 0))).comp
        ((MonoidHom.id A).prodMap e0inv) := by
      ext ⟨a, h⟩; rfl
    change groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ y = 0
    have hcr := congrArg (fun f ↦ groupCohomology.cohomologyRingMap (k := ZMod ℓ) f y) hfac
    rw [hcr, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
    exact (congrArg _ hBase').trans (map_zero _)
  | s + 1, A, _, _, embA, embM, hcomm, y, hBase => by
    let W_s := iterBlockWreath H₀ ℓ s
    let Φ : A × CyclicWreath W_s ℓ →* Γ :=
      prodCommHom embA (embM.comp (iterBlockWreathMatHom ℓ d ι₀ (s + 1))) (fun a w ↦ hcomm a _)
    have hBase' : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
        (Φ.comp ((MonoidHom.id A).prodMap (iterBlockWreathBaseIncl H₀ ℓ (s + 1)))) y = 0 := hBase
    change groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ y = 0
    -- Step 1: Ambient DFT matrix `V ∈ Γ` conjugating `id_A × wreathDiagHom` into `base ∘ ψ`!
    let V0 : Matrix.GeneralLinearGroup (ZMod ℓ × Fin (ℓ ^ s * d)) R :=
      dftBlockMatrix ℓ (ℓ ^ s * d) ζ hζ_pow hℓ_unit hsum
    let Vmat : Matrix.GeneralLinearGroup (Fin (ℓ ^ (s + 1) * d)) R :=
      glCongr (blockStepEquiv ℓ d s) V0
    let V : Γ := embM Vmat
    let ψ : W_s × CyclicGrp ℓ →* (ZMod ℓ → W_s) :=
      { toFun := fun p a ↦
          iterBlockWreathScalar ℓ z₀ s
            (Multiplicative.ofAdd (a * Multiplicative.toAdd p.2)) * p.1
        map_one' := by funext a; simp
        map_mul' := fun p q ↦ by
          funext a
          dsimp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
          let c₁ := Multiplicative.ofAdd (a * Multiplicative.toAdd p.2)
          let c₂ := Multiplicative.ofAdd (a * Multiplicative.toAdd q.2)
          have hmul : Multiplicative.ofAdd (a * Multiplicative.toAdd (p.2 * q.2)) = c₁ * c₂ := by
            rw [toAdd_mul, mul_add, ofAdd_add]
          rw [hmul, map_mul]
          calc (iterBlockWreathScalar ℓ z₀ s c₁ * iterBlockWreathScalar ℓ z₀ s c₂) * (p.1 * q.1)
              = iterBlockWreathScalar ℓ z₀ s c₁ *
                  ((iterBlockWreathScalar ℓ z₀ s c₂ * p.1) * q.1) := by simp only [mul_assoc]
            _ = iterBlockWreathScalar ℓ z₀ s c₁ *
                  ((p.1 * iterBlockWreathScalar ℓ z₀ s c₂) * q.1) := by
                  rw [iterBlockWreathScalar_comm ℓ z₀ hz₀_comm s c₂ p.1]
            _ = (iterBlockWreathScalar ℓ z₀ s c₁ * p.1) *
                  (iterBlockWreathScalar ℓ z₀ s c₂ * q.1) := by simp only [mul_assoc] }
    have hconj : ∀ (a : A) (x : W_s × CyclicGrp ℓ),
        Φ (a, wreathDiagHom W_s ℓ x) = V⁻¹ * Φ (a, wreathBaseIncl W_s ℓ (ψ x)) * V := by
      intro a ⟨w, c⟩
      have hmat_conj :
          V0 * cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s)
              (wreathDiagHom W_s ℓ (w, c)) * V0⁻¹ =
            cyclicWreathMatHom ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s)
              (wreathBaseIncl W_s ℓ (ψ (w, c))) := by
        apply Units.ext
        have hstep := dftBlockMatrix_conj_diag_shift ℓ (ℓ ^ s * d) ζ hζ_pow hℓ_unit hsum
          (iterBlockWreathMatHom ℓ d ι₀ s w).1 (Multiplicative.toAdd c)
        refine hstep.trans ?_
        ext ⟨u, i⟩ ⟨v, j⟩
        change (if u = v then (ζ : R) ^ (u.val * (Multiplicative.toAdd c).val) *
            (iterBlockWreathMatHom ℓ d ι₀ s w).1 i j else 0) =
          if u = v + 0 then (iterBlockWreathMatHom ℓ d ι₀ s
            (iterBlockWreathScalar ℓ z₀ s
              (Multiplicative.ofAdd (u * Multiplicative.toAdd c)) * w)).1 i j else 0
        rw [add_zero]
        by_cases huv : u = v
        · subst huv
          rw [ite_eq_left rfl, ite_eq_left rfl, map_mul, Units.val_mul,
            iterBlockWreathMatHom_scalar ℓ d ι₀ ζ z₀ hz₀_mat s,
            Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
          congr 1
          have hmod : (u * Multiplicative.toAdd c).val =
              (u.val * (Multiplicative.toAdd c).val) % ℓ := ZMod.val_mul u _
          rw [toAdd_ofAdd, hmod]
          conv_lhs => rw [← Nat.div_add_mod (u.val * (Multiplicative.toAdd c).val) ℓ]
          have hζR : (ζ : R) ^ ℓ = 1 := by
            rw [← Units.val_pow_eq_pow_val, hζ_pow, Units.val_one]
          rw [pow_add, pow_mul, hζR, one_pow, one_mul]
        · rw [ite_eq_right huv, ite_eq_right huv]
      let Mb := iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathBaseIncl W_s ℓ (ψ (w, c)))
      let Md := iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathDiagHom W_s ℓ (w, c))
      have hmat_inv : Md = Vmat⁻¹ * Mb * Vmat := by
        have hc := congrArg (glCongr (blockStepEquiv ℓ d s)) hmat_conj
        simp only [map_mul, map_inv] at hc
        change Vmat * Md * Vmat⁻¹ = Mb at hc
        calc Md = Vmat⁻¹ * (Vmat * Md * Vmat⁻¹) * Vmat := by group
          _ = Vmat⁻¹ * Mb * Vmat := by rw [hc]
      change embA a * embM Md = (embM Vmat)⁻¹ * (embA a * embM Mb) * embM Vmat
      rw [hmat_inv, map_mul, map_mul, map_inv]
      calc embA a * ((embM Vmat)⁻¹ * embM Mb * embM Vmat)
          = (embA a * (embM Vmat)⁻¹) * embM Mb * embM Vmat := by simp only [mul_assoc]
        _ = ((embM Vmat)⁻¹ * embA a) * embM Mb * embM Vmat := by
            rw [← map_inv embM, hcomm a Vmat⁻¹, map_inv embM]
        _ = (embM Vmat)⁻¹ * (embA a * embM Mb) * embM Vmat := by simp only [mul_assoc]
    -- Step 2: Apply `wreath_step_detection_prod_of_diag_conj` — reducing to `A × (ZMod ℓ → W_s)`!
    refine wreath_step_detection_prod_of_diag_conj ℓ Φ V ψ hconj y ?_
    -- Step 3: Peel off the `ℓ` coordinates of `ZMod ℓ → W_s` one by one using IH at depth `s`!
    let blockEmb (a : ZMod ℓ) :
        Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R →*
          Matrix.GeneralLinearGroup (Fin (ℓ ^ (s + 1) * d)) R :=
      (glCongr (blockStepEquiv ℓ d s)).toMonoidHom.comp (singleBlockEmb ℓ (ℓ ^ s * d) a)
    have hbase_split : ∀ (a₀ : ZMod ℓ) (b : ZMod ℓ → W_s),
        iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathBaseIncl W_s ℓ b) =
          blockEmb a₀ (iterBlockWreathMatHom ℓ d ι₀ s (b a₀)) *
            iterBlockWreathMatHom ℓ d ι₀ (s + 1)
              (wreathBaseIncl W_s ℓ (Function.update b a₀ 1)) := fun a₀ b ↦ by
      change glCongr (blockStepEquiv ℓ d s) _ =
        glCongr (blockStepEquiv ℓ d s) _ * glCongr (blockStepEquiv ℓ d s) _
      rw [← map_mul]
      exact congrArg (glCongr (blockStepEquiv ℓ d s))
        (cyclicWreathMatHom_base_split ℓ (ℓ ^ s * d) (iterBlockWreathMatHom ℓ d ι₀ s) a₀ b)
    have hbase_comm : ∀ (a₀ : ZMod ℓ) (b : ZMod ℓ → W_s), b a₀ = 1 →
        ∀ M : Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R,
          iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathBaseIncl W_s ℓ b) * blockEmb a₀ M =
            blockEmb a₀ M * iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathBaseIncl W_s ℓ b) :=
      fun a₀ b hb M ↦ by
      change glCongr (blockStepEquiv ℓ d s) _ * glCongr (blockStepEquiv ℓ d s) _ =
        glCongr (blockStepEquiv ℓ d s) _ * glCongr (blockStepEquiv ℓ d s) _
      rw [← map_mul, ← map_mul]
      exact congrArg (glCongr (blockStepEquiv ℓ d s))
        (cyclicWreathMatHom_base_comm_singleBlock ℓ (ℓ ^ s * d)
          (iterBlockWreathMatHom ℓ d ι₀ s) a₀ b hb M)
    -- Non-dependent hybrid product `P_k k = (Fin k → (Fin (ℓ^s) → H₀)) × (Fin (ℓ - k) → W_s)`:
    let P_k (k : ℕ) : Type := (Fin k → (Fin (ℓ ^ s) → H₀)) × (Fin (ℓ - k) → W_s)
    let toW (k : ℕ) : P_k k →* (ZMod ℓ → W_s) :=
      { toFun := fun p a ↦
          if h : a.val < k then iterBlockWreathBaseIncl H₀ ℓ s (p.1 ⟨a.val, h⟩)
          else p.2 ⟨a.val - k, by have := ZMod.val_lt a; omega⟩
        map_one' := by
          funext a; split_ifs with h
          · exact map_one _
          · rfl
        map_mul' := fun p q ↦ by
          funext a; simp only [Pi.mul_apply]; split_ifs with h
          · exact map_mul _ _ _
          · rfl }
    have hstep_k : ∀ t : ℕ, t ≤ ℓ →
        groupCohomology.cohomologyRingMap (k := ZMod ℓ)
          ((Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
            ((MonoidHom.id A).prodMap (toW (ℓ - t)))) y = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        let splitMap : P_k (ℓ - 0) →* (Fin (ℓ ^ (s + 1)) → H₀) :=
          { toFun := fun p idx ↦
              let q := (zmodProdFinPowEquiv ℓ s).symm idx
              p.1 ⟨q.1.val, by simpa using ZMod.val_lt q.1⟩ q.2
            map_one' := by funext idx; rfl
            map_mul' := fun _ _ ↦ by funext idx; rfl }
        have hfac : ((Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
              ((MonoidHom.id A).prodMap (toW (ℓ - 0)))) =
            (Φ.comp ((MonoidHom.id A).prodMap (iterBlockWreathBaseIncl H₀ ℓ (s + 1)))).comp
              ((MonoidHom.id A).prodMap splitMap) := by
          ext ⟨a, f, g⟩
          change embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
              (wreathBaseIncl W_s ℓ (toW (ℓ - 0) (f, g)))) =
            embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
              (iterBlockWreathBaseIncl H₀ ℓ (s + 1) (splitMap (f, g))))
          congr 3
          apply SemidirectProduct.ext
          · funext u
            have hu : u.val < ℓ - 0 := by simpa using ZMod.val_lt u
            change (if h : u.val < ℓ - 0 then iterBlockWreathBaseIncl H₀ ℓ s (f ⟨u.val, h⟩)
              else g ⟨u.val - (ℓ - 0), _⟩) =
              iterBlockWreathBaseIncl H₀ ℓ s (fun j ↦ splitMap (f, g)
                (zmodProdFinPowEquiv ℓ s (u, j)))
            rw [dite_eq_left hu]
            congr 1; funext j
            dsimp only [splitMap, MonoidHom.coe_mk, OneHom.coe_mk]
            rw [(zmodProdFinPowEquiv ℓ s).symm_apply_apply (u, j)]
          · rfl
        have hcr := congrArg (fun f ↦ groupCohomology.cohomologyRingMap (k := ZMod ℓ) f y) hfac
        rw [hcr, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
        exact (congrArg _ hBase').trans (map_zero _)
      | succ t ih =>
        intro htle
        have hih := ih (by omega)
        set k₀ := ℓ - (t + 1)
        have hk₀_lt : k₀ < ℓ := by omega
        have hk₁ : k₀ + 1 = ℓ - t := by omega
        let a₀ : ZMod ℓ := (k₀ : ZMod ℓ)
        have ha₀_val : a₀.val = k₀ := ZMod.val_natCast_of_lt hk₀_lt
        let P_rest : Type := (Fin k₀ → (Fin (ℓ ^ s) → H₀)) × (Fin (ℓ - (k₀ + 1)) → W_s)
        let splitRest : P_k k₀ →* P_rest × W_s :=
          { toFun := fun p ↦
              ((p.1, fun j ↦ p.2 ⟨j.val + 1, by omega⟩), p.2 ⟨0, by omega⟩)
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        let joinRest : P_rest × W_s →* P_k k₀ :=
          { toFun := fun q ↦
              (q.1.1, fun j ↦ if hj : j.val = 0 then q.2
                else q.1.2 ⟨j.val - 1, by omega⟩)
            map_one' := by
              apply Prod.ext
              · rfl
              · funext j; dsimp only; split_ifs <;> rfl
            map_mul' := fun x y ↦ by
              apply Prod.ext
              · rfl
              · funext j
                change (if hj : j.val = 0 then x.2 * y.2 else x.1.2 _ * y.1.2 _) =
                  (if hj : j.val = 0 then x.2 else x.1.2 _) *
                  (if hj : j.val = 0 then y.2 else y.1.2 _)
                split_ifs <;> rfl }
        let liftRest : P_rest × (Fin (ℓ ^ s) → H₀) →* P_k (ℓ - t) :=
          { toFun := fun q ↦
              (fun i ↦ if hi : i.val < k₀ then q.1.1 ⟨i.val, hi⟩ else q.2,
               fun j ↦ q.1.2 ⟨j.val, by omega⟩)
            map_one' := by
              apply Prod.ext
              · funext i; dsimp only; split_ifs <;> rfl
              · rfl
            map_mul' := fun x y ↦ by
              apply Prod.ext
              · funext i
                change (if hi : i.val < k₀ then x.1.1 ⟨i.val, hi⟩ * y.1.1 ⟨i.val, hi⟩ else
                    x.2 * y.2) =
                  (if hi : i.val < k₀ then x.1.1 ⟨i.val, hi⟩ else x.2) *
                  (if hi : i.val < k₀ then y.1.1 ⟨i.val, hi⟩ else y.2)
                split_ifs <;> rfl
              · rfl }
        let embRest : A × P_rest →* Γ :=
          (Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
            ((MonoidHom.id A).prodMap ((toW k₀).comp (joinRest.comp (MonoidHom.inl P_rest W_s))))
        let embM_i₀ : Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R →* Γ :=
          embM.comp (blockEmb a₀)
        have hjoin_a₀ : ∀ r : P_rest, toW k₀ (joinRest (r, 1)) a₀ = 1 := fun r ↦ by
          change (if h : a₀.val < k₀ then _ else _) = 1
          rw [dite_eq_right (by omega : ¬ a₀.val < k₀)]
          dsimp only [joinRest, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [dite_eq_left (by omega : a₀.val - k₀ = 0)]
        have hcomm_rest : ∀ (ap : A × P_rest)
            (M : Matrix.GeneralLinearGroup (Fin (ℓ ^ s * d)) R),
            embRest ap * embM_i₀ M = embM_i₀ M * embRest ap := by
          rintro ⟨a, r⟩ M
          let Mrest := iterBlockWreathMatHom ℓ d ι₀ (s + 1)
            (wreathBaseIncl W_s ℓ (toW k₀ (joinRest (r, 1))))
          have hmat_c : Mrest * blockEmb a₀ M = blockEmb a₀ M * Mrest :=
            hbase_comm a₀ (toW k₀ (joinRest (r, 1))) (hjoin_a₀ r) M
          change (embA a * embM Mrest) * embM (blockEmb a₀ M) =
            embM (blockEmb a₀ M) * (embA a * embM Mrest)
          calc (embA a * embM Mrest) * embM (blockEmb a₀ M)
              = embA a * embM (Mrest * blockEmb a₀ M) := by rw [mul_assoc, ← map_mul]
            _ = embA a * embM (blockEmb a₀ M * Mrest) := by rw [hmat_c]
            _ = (embA a * embM (blockEmb a₀ M)) * embM Mrest := by rw [map_mul, mul_assoc]
            _ = embM (blockEmb a₀ M) * (embA a * embM Mrest) := by rw [hcomm a _, mul_assoc]
        let Φ' : (A × P_rest) × W_s →* Γ :=
          prodCommHom embRest (embM_i₀.comp (iterBlockWreathMatHom ℓ d ι₀ s))
            (fun ap w ↦ hcomm_rest ap _)
        have hΦ'_base : groupCohomology.cohomologyRingMap (k := ZMod ℓ)
            (Φ'.comp ((MonoidHom.id (A × P_rest)).prodMap
              (iterBlockWreathBaseIncl H₀ ℓ s))) y = 0 := by
          have hfac : Φ'.comp ((MonoidHom.id (A × P_rest)).prodMap
                (iterBlockWreathBaseIncl H₀ ℓ s)) =
              ((Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
                ((MonoidHom.id A).prodMap (toW (ℓ - t)))).comp
                ({ toFun := fun x : (A × P_rest) × (Fin (ℓ ^ s) → H₀) ↦
                    (x.1.1, liftRest (x.1.2, x.2))
                   map_one' := by
                     apply Prod.ext
                     · exact rfl
                     · exact liftRest.map_one
                   map_mul' := fun x y ↦ by
                     apply Prod.ext
                     · exact rfl
                     · exact liftRest.map_mul (x.1.2, x.2) (y.1.2, y.2) } :
                  (A × P_rest) × (Fin (ℓ ^ s) → H₀) →* A × P_k (ℓ - t)) := by
            ext ⟨⟨a, r⟩, f⟩
            change (embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
                (wreathBaseIncl W_s ℓ (toW k₀ (joinRest (r, 1)))))) *
                embM (blockEmb a₀ (iterBlockWreathMatHom ℓ d ι₀ s
                  (iterBlockWreathBaseIncl H₀ ℓ s f))) =
              embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
                (wreathBaseIncl W_s ℓ (toW (ℓ - t) (liftRest (r, f)))))
            rw [mul_assoc, ← map_mul]
            congr 2
            have htw_a₀ : toW (ℓ - t) (liftRest (r, f)) a₀ = iterBlockWreathBaseIncl H₀ ℓ s f := by
              change (if h : a₀.val < ℓ - t then _ else _) = _
              rw [dite_eq_left (by omega : a₀.val < ℓ - t)]
              dsimp only [liftRest, MonoidHom.coe_mk, OneHom.coe_mk]
              rw [dite_eq_right (by omega : ¬ a₀.val < k₀)]
            have htw_upd : Function.update (toW (ℓ - t) (liftRest (r, f))) a₀ 1 =
                toW k₀ (joinRest (r, 1)) := by
              funext u
              by_cases hu : u = a₀
              · subst hu; rw [Function.update_self, hjoin_a₀ r]
              · have hu_ne : u.val ≠ k₀ := fun h ↦
                  hu (ZMod.val_injective ℓ (h.trans ha₀_val.symm))
                rw [Function.update_of_ne hu]
                change (if h : u.val < ℓ - t then _ else _) =
                  if h : u.val < k₀ then _ else _
                by_cases hlt : u.val < k₀
                · rw [dite_eq_left (by omega : u.val < ℓ - t), dite_eq_left hlt]
                  dsimp only [liftRest, joinRest, MonoidHom.coe_mk, OneHom.coe_mk]
                  rw [dite_eq_left hlt]
                · rw [dite_eq_right (by omega : ¬ u.val < ℓ - t), dite_eq_right hlt]
                  dsimp only [liftRest, joinRest, MonoidHom.coe_mk, OneHom.coe_mk]
                  rw [dite_eq_right (by omega : ¬ u.val - k₀ = 0)]
                  exact congrArg r.2 (Fin.ext (by dsimp only; omega))
            rw [hbase_split a₀ (toW (ℓ - t) (liftRest (r, f))), htw_a₀, htw_upd]
            exact hbase_comm a₀ (toW k₀ (joinRest (r, 1))) (hjoin_a₀ r) _
          rw [hfac, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hih, map_zero]
        have hΦ'_zero : groupCohomology.cohomologyRingMap (k := ZMod ℓ) Φ' y = 0 :=
          iterBlockWreath_prod_detection ℓ d ι₀ ζ hζ_pow hℓ_unit hsum z₀ hz₀_comm hz₀_mat
            s embRest embM_i₀ hcomm_rest y hΦ'_base
        let iso : A × P_k k₀ →* (A × P_rest) × W_s :=
          { toFun := fun x ↦ ((x.1, (splitRest x.2).1), (splitRest x.2).2)
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl }
        have hfac2 : (Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
              ((MonoidHom.id A).prodMap (toW k₀)) = Φ'.comp iso := by
          ext ⟨a, p⟩
          change embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
              (wreathBaseIncl W_s ℓ (toW k₀ p))) =
            (embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
                (wreathBaseIncl W_s ℓ (toW k₀ (joinRest ((splitRest p).1, 1)))))) *
              embM (blockEmb a₀ (iterBlockWreathMatHom ℓ d ι₀ s (splitRest p).2))
          rw [mul_assoc, ← map_mul]
          congr 2
          have htw_a₀ : toW k₀ p a₀ = (splitRest p).2 := by
            change (if h : a₀.val < k₀ then _ else _) = _
            rw [dite_eq_right (by omega : ¬ a₀.val < k₀)]
            dsimp only [splitRest, MonoidHom.coe_mk, OneHom.coe_mk]
            exact congrArg p.2 (Fin.ext (by dsimp only; omega))
          have htw_upd : Function.update (toW k₀ p) a₀ 1 =
              toW k₀ (joinRest ((splitRest p).1, 1)) := by
            funext u
            by_cases hu : u = a₀
            · subst hu; rw [Function.update_self, hjoin_a₀ _]
            · have hu_ne : u.val ≠ k₀ := fun h ↦
                hu (ZMod.val_injective ℓ (h.trans ha₀_val.symm))
              rw [Function.update_of_ne hu]
              change (if h : u.val < k₀ then _ else _) = if h : u.val < k₀ then _ else _
              by_cases hlt : u.val < k₀
              · rw [dite_eq_left hlt, dite_eq_left hlt]; rfl
              · rw [dite_eq_right hlt, dite_eq_right hlt]
                dsimp only [joinRest, splitRest, MonoidHom.coe_mk, OneHom.coe_mk]
                rw [dite_eq_right (by omega : ¬ u.val - k₀ = 0)]
                exact congrArg p.2 (Fin.ext (by dsimp only; omega))
          rw [hbase_split a₀ (toW k₀ p), htw_a₀, htw_upd]
          exact (hbase_comm a₀ (toW k₀ (joinRest ((splitRest p).1, 1))) (hjoin_a₀ _) _).symm
        rw [hfac2, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, hΦ'_zero, map_zero]
    -- At `t = ℓ`, `ℓ - ℓ = 0` and `P_k 0 ≃* (ZMod ℓ → W_s)`!
    have h0 := hstep_k ℓ le_rfl
    let eZ : (ZMod ℓ → W_s) →* P_k (ℓ - ℓ) :=
      { toFun := fun f ↦ (fun i ↦ Fin.elim0 (by simpa using i),
          fun j ↦ f (j.val : ZMod ℓ))
        map_one' := by
          apply Prod.ext
          · funext i; exact Fin.elim0 (by simpa using i)
          · funext j; rfl
        map_mul' := fun f g ↦ by
          apply Prod.ext
          · funext i; exact Fin.elim0 (by simpa using i)
          · funext j; rfl }
    have hfac0 : Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ)) =
        ((Φ.comp ((MonoidHom.id A).prodMap (wreathBaseIncl W_s ℓ))).comp
          ((MonoidHom.id A).prodMap (toW (ℓ - ℓ)))).comp
          ((MonoidHom.id A).prodMap eZ) := by
      ext ⟨a, f⟩
      change embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1) (wreathBaseIncl W_s ℓ f)) =
        embA a * embM (iterBlockWreathMatHom ℓ d ι₀ (s + 1)
          (wreathBaseIncl W_s ℓ (toW (ℓ - ℓ) (eZ f))))
      congr 3
      apply SemidirectProduct.ext
      · funext u
        change f u = if h : u.val < ℓ - ℓ then _ else _
        rw [dite_eq_right (by omega : ¬ u.val < ℓ - ℓ)]
        change f u = f (((u.val - (ℓ - ℓ) : ℕ) : ZMod ℓ))
        rw [Nat.sub_self, Nat.sub_zero, ZMod.natCast_zmod_val]
      · rfl
    rw [hfac0, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, h0, map_zero]

end BlockWreathDetection

end PaperLib.Algebra.KTheory.QuillenFiniteField
