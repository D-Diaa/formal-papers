/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
public import PaperLib.NumberTheory.Iwasawa.SouleChern.TorusWeyl
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits
public import PaperLib.RepresentationTheory.Homological.Mackey
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monomial Wreath-Product Sylow Structure, Burnside Fusion, and Torus Detection for `GL_N(𝔽_q)`

For an odd prime `r ≠ 2` dividing `q - 1` and a finite field `Fq` of cardinality `q`, this module
establishes the group-theoretic and cohomological reduction of `GL_N(Fq)` to its monomial wreath
product and maximal diagonal torus:

1. **Odd-prime Lifting-the-Exponent Lemma (LTE)** and exact `r`-adic valuation of
   `|GL_N(Fq)|`:
   `padicValNat r (q^j - 1) = padicValNat r (q - 1) + padicValNat r j` (`j ≥ 1`) and
   `padicValNat r |GL_N(Fq)| = N * padicValNat r (q - 1) + padicValNat r (N!)`.
2. **Monomial subgroup, wreath-product isomorphism, and normalizer/centralizer control**:
   `monomialSubgroup F N ≃* TauCeti.WreathProduct Fˣ (Fin N)`, `Nat.Coprime r (monomialSubgroup
   Fq N).index` for all `N`, and exact normalizer/centralizer identities
   `normalizer (diagonalSubgroup F N H) = monomialSubgroup F N` and
   `centralizer (diagonalSubgroup F N H) = (diagonalTorusHom F N).range` for any nontrivial
   `H ≤ Fˣ`.
3. **Wreath-product Sylow `r`-subgroup for all `N` and abelian Sylow torus for `N < r`**:
   for all `N`, `glSylowWreath r Fq N P_S` is a Sylow `r`-subgroup of `GL_N(Fq)` isomorphic to
   `PermSubgroupWreathProduct (unitLPrimary r Fq) (Fin N) P_S`; when `N < r`, the diagonal
   `r`-primary torus `diagonalSubgroup Fq N (unitLPrimary r Fq)` is itself an abelian Sylow
   `r`-subgroup.
4. **Burnside fusion and Swan–Quillen Torus Detection (`N < r`)**:
   for any finite group `G` and abelian Sylow `r`-subgroup `P`, every `N_G(P)`-invariant
   cohomology class on `P` is `G`-stable; consequently, whenever `N < r` and `r`-coprime integers
   are units in `k` (in particular `k = ZMod (r^m)`), restriction along `diagonalTorusHom Fq N`
   induces a canonical `k`-linear isomorphism
   `H^d(GL_N(Fq), k) ≃ₗ[k] H^d(T_N(Fq), k)^{S_N}`.
-/

public noncomputable section

open CategoryTheory Matrix Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open PaperLib.Algebra.KTheory.QuillenPlus.CoprimeLocalizationAlgebra
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SelfInjectiveLimits

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow

/-! ### 1. Odd-Prime Lifting-the-Exponent Lemma and `r`-adic Valuation of `|GL_N(𝔽_q)|` -/

private def mulEquivRangeOfInjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) : G ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

private theorem padicValNat_eq_factorization {r : ℕ} [Fact r.Prime] (n : ℕ) :
    padicValNat r n = n.factorization r :=
  Nat.padicValNat_def.trans (Nat.factorization_def n Fact.out).symm

private theorem pow_dvd_sub_of_dvd_sub {r q : ℕ} (hq : 2 ≤ q) (hdvd : r ∣ q - 1) (j : ℕ) :
    r ∣ q ^ j - 1 := by
  have hmod : 1 ≡ q [MOD r] := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hdvd
  have hpow : 1 ^ j ≡ q ^ j [MOD r] := hmod.pow j
  rw [one_pow] at hpow
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow j q (by omega))).mp hpow

/-- Odd-prime prime-power lifting step: if `r` is an odd prime dividing `q - 1` (`q ≥ 2`), then
`v_r(q ^ r - 1) = v_r(q - 1) + 1` (`\label{lem:sct-gms-lte}`). -/
theorem padicValNat_pow_sub_one_prime_of_odd {r q : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hq : 2 ≤ q) (hdvd : r ∣ q - 1) :
    padicValNat r (q ^ r - 1) = padicValNat r (q - 1) + 1 := by
  have hr : r.Prime := Fact.out
  have hr3 : 3 ≤ r := by
    have := hr.two_le; omega
  have hqm1_ne : q - 1 ≠ 0 := by omega
  have hqr_gt : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow (by omega) q)
  have hqr_ne : q ^ r - 1 ≠ 0 := by omega
  simp only [padicValNat_eq_factorization]
  set v := (q - 1).factorization r
  have hv_pos : 1 ≤ v :=
    (hr.pow_dvd_iff_le_factorization hqm1_ne).mp (by simpa [pow_one] using hdvd)
  have hv_dvd : r ^ v ∣ q - 1 := (hr.pow_dvd_iff_le_factorization hqm1_ne).mpr le_rfl
  have hv_ndvd : ¬ r ^ (v + 1) ∣ q - 1 := by
    rw [hr.pow_dvd_iff_le_factorization hqm1_ne]; omega
  have hexpand : q ^ r - 1 =
      r * (q - 1) + ∑ k ∈ Finset.Ico 2 (r + 1), (q - 1) ^ k * r.choose k := by
    have hpow : q ^ r = ∑ k ∈ Finset.range (r + 1), (q - 1) ^ k * 1 ^ (r - k) * r.choose k := by
      have hq1 : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq1]
      exact add_pow (q - 1) 1 r
    simp only [one_pow, mul_one] at hpow
    have hsplit : ∑ k ∈ Finset.range (r + 1), (q - 1) ^ k * r.choose k =
        1 + r * (q - 1) + ∑ k ∈ Finset.Ico 2 (r + 1), (q - 1) ^ k * r.choose k := by
      have hIco := (Finset.sum_range_add_sum_Ico (fun k ↦ (q - 1) ^ k * r.choose k)
        (show 2 ≤ r + 1 by omega)).symm
      rw [hIco, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, mul_comm]
    rw [hsplit] at hpow
    omega
  have htail_dvd : r ^ (v + 2) ∣
      ∑ k ∈ Finset.Ico 2 (r + 1), (q - 1) ^ k * r.choose k := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rcases eq_or_lt_of_le hk.1 with rfl | hk3
    · obtain ⟨t, ht⟩ := hr.odd_of_ne_two hr2
      have hch : r ∣ r.choose 2 := ⟨t, by
        rw [Nat.choose_two_right, ht]
        have : (2 * t + 1) * (2 * t + 1 - 1) = (2 * t + 1) * t * 2 := by
          rw [Nat.add_sub_cancel]; ring
        rw [this, Nat.mul_div_cancel _ (by omega)]⟩
      have hpow2 : r ^ (2 * v) ∣ (q - 1) ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hv_dvd 2
      have hmul : r ^ (2 * v + 1) ∣ (q - 1) ^ 2 * r.choose 2 := by
        rw [pow_succ]; exact mul_dvd_mul hpow2 hch
      exact dvd_trans (pow_dvd_pow r (by omega : v + 2 ≤ 2 * v + 1)) hmul
    · have hpowk : r ^ (k * v) ∣ (q - 1) ^ k := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hv_dvd k
      have hle : v + 2 ≤ k * v := by nlinarith
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow r hle) hpowk) _
  have hdvd_v1 : r ^ (v + 1) ∣ q ^ r - 1 := by
    rw [hexpand]
    refine dvd_add ?_ (dvd_trans (pow_dvd_pow r (by omega)) htail_dvd)
    rw [pow_succ']
    exact mul_dvd_mul_left r hv_dvd
  have hndvd_v2 : ¬ r ^ (v + 2) ∣ q ^ r - 1 := by
    intro h2
    rw [hexpand] at h2
    have h1 : r ^ (v + 2) ∣ r * (q - 1) := (Nat.dvd_add_left htail_dvd).mp h2
    rw [show v + 2 = (v + 1) + 1 by omega, pow_succ'] at h1
    exact hv_ndvd ((mul_dvd_mul_iff_left hr.ne_zero).mp h1)
  have hle1 : v + 1 ≤ (q ^ r - 1).factorization r :=
    (hr.pow_dvd_iff_le_factorization hqr_ne).mp hdvd_v1
  have hlt2 : ¬ v + 2 ≤ (q ^ r - 1).factorization r := by
    rwa [← hr.pow_dvd_iff_le_factorization hqr_ne]
  omega

/-- Coprime-exponent case of LTE: if prime `r ∣ q - 1` (`q ≥ 2`) and `r ∤ j` (`j ≥ 1`), then
`v_r(q ^ j - 1) = v_r(q - 1)` (`\label{lem:sct-gms-lte}`). -/
theorem padicValNat_pow_sub_one_of_coprime {r q j : ℕ} [Fact r.Prime] (hq : 2 ≤ q)
    (hdvd : r ∣ q - 1) (hj : 1 ≤ j) (hndvd : ¬ r ∣ j) :
    padicValNat r (q ^ j - 1) = padicValNat r (q - 1) := by
  have hfac := adamsOrder_mul_frobeniusNormFactor hq le_rfl hj
  have hprod : q ^ j - 1 = (q - 1) * frobeniusNormFactor q 1 j := by
    have h1 := hfac.1
    rw [(adamsOrder_weight_one hq).2,
      (adamsOrder_weight_one (le_trans hq (Nat.le_self_pow (by omega) q))).2] at h1
    exact h1.symm
  have hqm1_ne : q - 1 ≠ 0 := by omega
  have hfn_ne : frobeniusNormFactor q 1 j ≠ 0 := by
    have := one_le_frobeniusNormFactor hj q 1; omega
  have hmod : frobeniusNormFactor q 1 j ≡ j [MOD r] := by
    change ∑ k ∈ Finset.range j, (q ^ 1) ^ k ≡ j [MOD r]
    have hqmod : q ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr hdvd).symm
    have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ k ≡ n [MOD r] := fun n ↦ by
      induction n with
      | zero => simp; rfl
      | succ k ih =>
        rw [Finset.sum_range_succ]
        exact ih.add (by simpa [one_pow] using hqmod.pow k)
    simpa [pow_one] using hsum j
  have hfn_ndvd : ¬ r ∣ frobeniusNormFactor q 1 j := by
    intro h
    have h0 : j % r = 0 := by
      rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h
    exact hndvd (Nat.dvd_of_mod_eq_zero h0)
  simp only [padicValNat_eq_factorization]
  rw [hprod, Nat.factorization_mul hqm1_ne hfn_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hfn_ndvd, add_zero]

/-- **Odd-prime Lifting-the-Exponent Lemma (LTE)**: for an odd prime `r ≠ 2`, `q ≥ 2` with
`r ∣ q - 1`, and any `j ≥ 1`, `v_r(q ^ j - 1) = v_r(q - 1) + v_r(j)`
(`\label{lem:sct-gms-lte}`). -/
theorem padicValNat_pow_sub_one_of_odd_prime {r q j : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (hq : 2 ≤ q) (hdvd : r ∣ q - 1) (hj : 1 ≤ j) :
    padicValNat r (q ^ j - 1) = padicValNat r (q - 1) + padicValNat r j := by
  have hr : r.Prime := Fact.out
  induction j using Nat.strong_induction_on generalizing q with
  | ind j ih =>
    by_cases hrj : r ∣ j
    · obtain ⟨j', rfl⟩ := hrj
      have hj'_pos : 1 ≤ j' := by
        rcases Nat.eq_zero_or_pos j' with rfl | hpos
        · simp at hj
        · exact hpos
      have hj'_lt : j' < r * j' := by
        have := hr.two_le; nlinarith
      have hqr_ge : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow hr.ne_zero q)
      have hqr_dvd : r ∣ q ^ r - 1 := pow_dvd_sub_of_dvd_sub hq hdvd r
      have hpow : q ^ (r * j') = (q ^ r) ^ j' := pow_mul q r j'
      rw [hpow, ih j' hj'_lt hqr_ge hqr_dvd hj'_pos,
        padicValNat_pow_sub_one_prime_of_odd hr2 hq hdvd]
      simp only [padicValNat_eq_factorization]
      rw [Nat.factorization_mul hr.ne_zero (by omega : j' ≠ 0), Finsupp.add_apply,
        hr.factorization_self]
      ring
    · rw [padicValNat_pow_sub_one_of_coprime hq hdvd hj hrj]
      simp only [padicValNat_eq_factorization, Nat.factorization_eq_zero_of_not_dvd hrj, add_zero]

/-- Exact `r`-adic valuation of `|GL_N(Fq)|` for an odd prime `r ∣ |Fq| - 1`
(`\label{prop:sct-gms-gl-val}`). -/
theorem padicValNat_card_GL_field_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (Fq : Type*) [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1) (N : ℕ) :
    padicValNat r (Nat.card (GL (Fin N) Fq)) =
      N * padicValNat r (Fintype.card Fq - 1) + padicValNat r N.factorial := by
  have hr : r.Prime := Fact.out
  set q := Fintype.card Fq
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_ndvd : ¬ r ∣ q := by
    intro h
    have h1 : r ∣ 1 := by
      have hsub : q - (q - 1) = 1 := by omega
      rw [← hsub]; exact Nat.dvd_sub h hdvd
    exact hr.not_dvd_one h1
  rw [Matrix.card_GL_field]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin N)), q ^ N - q ^ i.val ≠ 0 := fun i _ ↦ by
    have hlt : q ^ i.val < q ^ N := Nat.pow_lt_pow_right (by omega) i.2
    omega
  simp only [padicValNat_eq_factorization]
  rw [Nat.factorization_prod_apply hne]
  have hterm : ∀ i : Fin N,
      (q ^ N - q ^ i.val).factorization r =
        (q - 1).factorization r + (N - i.val).factorization r := fun i ↦ by
    have hfac : q ^ N - q ^ i.val = q ^ i.val * (q ^ (N - i.val) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt i.2)]
    have h1 : q ^ i.val ≠ 0 := pow_ne_zero _ (by omega)
    have h2 : q ^ (N - i.val) - 1 ≠ 0 := by
      have : 2 ≤ q ^ (N - i.val) := le_trans hq (Nat.le_self_pow (by omega) q)
      omega
    rw [hfac, Nat.factorization_mul h1 h2, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hq_ndvd, mul_zero,
      zero_add]
    have hlt := padicValNat_pow_sub_one_of_odd_prime hr2 hq hdvd (j := N - i.val) (by omega)
    simpa only [padicValNat_eq_factorization] using hlt
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  congr 1
  have hfact_eq : N.factorial = ∏ i : Fin N, (N - i.val) := by
    cases N with
    | zero => simp
    | succ M =>
      have hbij : ∏ i : Fin (M + 1), (M + 1 - i.val) = ∏ j ∈ Finset.range (M + 1), (j + 1) := by
        refine Finset.prod_nbij' (fun i ↦ M - i.val) (fun j ↦ ⟨M - j, by omega⟩)
          (fun i _ ↦ Finset.mem_range.2 (by omega))
          (fun j _ ↦ Finset.mem_univ _)
          (fun i _ ↦ by ext; dsimp; omega)
          (fun j hj ↦ by rw [Finset.mem_range] at hj; dsimp; omega)
          (fun i _ ↦ by omega)
      rw [hbij, Finset.prod_range_add_one_eq_factorial]
  rw [hfact_eq, Nat.factorization_prod_apply fun i _ ↦ by omega]

/-! ### 2. Monomial Subgroup, Wreath Product Isomorphism, and Normalizer/Centralizer Control -/

/-- Canonical embedding of the full permutation wreath product `Rˣ ≀ S_N` into `GL_N(R)` sending
`(u, w)` to `diag(u) * perm(w)` (`\label{def:sct-gms-monomial}`). -/
def monomialWreathToGL (R : Type*) [CommRing R] (N : ℕ) :
    TauCeti.WreathProduct Rˣ (Fin N) →* GL (Fin N) R where
  toFun x := diagonalTorusHom R N x.left * weylPermHom R N x.right
  map_one' := by simp
  map_mul' x y := by
    have hconj := weylPermHom_conj_diagonalTorusHom R N x.right y.left
    have hswap : weylPermHom R N x.right * diagonalTorusHom R N y.left =
        diagonalTorusHom R N (y.left ∘ ⇑x.right.symm) * weylPermHom R N x.right := by
      calc weylPermHom R N x.right * diagonalTorusHom R N y.left
          = (weylPermHom R N x.right * diagonalTorusHom R N y.left *
              (weylPermHom R N x.right)⁻¹) * weylPermHom R N x.right := by group
        _ = diagonalTorusHom R N (y.left ∘ ⇑x.right.symm) * weylPermHom R N x.right := by
              rw [hconj]
    have hleft : (x * y).left = x.left * (y.left ∘ ⇑x.right.symm) := by
      funext i; exact TauCeti.PermutationWreathProduct.mul_left x y i
    simp only [SemidirectProduct.mul_right, hleft, map_mul, mul_assoc]
    rw [← mul_assoc (weylPermHom R N x.right), hswap, mul_assoc]

/-- Entrywise formula for `monomialWreathToGL R N x`: nonzero only at `(i, x.right⁻¹ i)` with
value `(x.left i : R)` (`\label{prop:sct-gms-monomial}`). -/
theorem coe_monomialWreathToGL_apply (R : Type*) [CommRing R] (N : ℕ)
    (x : TauCeti.WreathProduct Rˣ (Fin N)) (i j : Fin N) :
    (monomialWreathToGL R N x : Matrix (Fin N) (Fin N) R) i j =
      if x.right⁻¹ i = j then (x.left i : R) else 0 := by
  change ((diagonalTorusHom R N x.left : Matrix (Fin N) (Fin N) R) *
      (weylPermHom R N x.right : Matrix (Fin N) (Fin N) R)) i j = _
  rw [coe_diagonalTorusHom, coe_weylPermHom, Matrix.diagonal_mul]
  simp [Equiv.Perm.permMatrix]

/-- Injectivity of `monomialWreathToGL R N` over any nontrivial commutative ring `R`
(`\label{prop:sct-gms-monomial}`). -/
theorem monomialWreathToGL_injective (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    Function.Injective (monomialWreathToGL R N) := by
  intro x y hxy
  have hentry (i j : Fin N) :
      (if x.right⁻¹ i = j then (x.left i : R) else 0) =
        (if y.right⁻¹ i = j then (y.left i : R) else 0) := by
    rw [← coe_monomialWreathToGL_apply, ← coe_monomialWreathToGL_apply, hxy]
  have hperm : x.right = y.right := by
    apply inv_injective; apply Equiv.ext; intro i
    have h := hentry i (x.right⁻¹ i)
    simp only [↓reduceIte] at h
    by_contra hne
    have hne' : y.right⁻¹ i ≠ x.right⁻¹ i := fun heq ↦ hne heq.symm
    simp only [hne', ↓reduceIte] at h
    exact (x.left i).ne_zero h
  apply SemidirectProduct.ext _ hperm
  funext i; apply Units.ext
  have h := hentry i (x.right⁻¹ i)
  simp only [hperm, ↓reduceIte] at h
  exact h

/-- The monomial subgroup `M_N(R) ≤ GL_N(R)` generated by diagonal and permutation matrices
(`\label{def:sct-gms-monomial}`). -/
def monomialSubgroup (R : Type*) [CommRing R] (N : ℕ) : Subgroup (GL (Fin N) R) :=
  (monomialWreathToGL R N).range

/-- Canonical wreath-product isomorphism `M_N(R) ≃* Rˣ ≀ S_N`
(`\label{prop:sct-gms-monomial}`). -/
def monomialSubgroupEquivWreath (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    monomialSubgroup R N ≃* TauCeti.WreathProduct Rˣ (Fin N) :=
  (mulEquivRangeOfInjective (monomialWreathToGL R N) (monomialWreathToGL_injective R N)).symm

/-- Exact cardinality `|M_N(Fq)| = (|Fq| - 1)^N * N!` (`\label{prop:sct-gms-monomial}`). -/
theorem natCard_monomialSubgroup (Fq : Type*) [Field Fq] [Fintype Fq] (N : ℕ) :
    Nat.card (monomialSubgroup Fq N) = (Fintype.card Fq - 1) ^ N * N.factorial := by
  rw [Nat.card_congr (monomialSubgroupEquivWreath Fq N).toEquiv, TauCeti.WreathProduct.card,
    Nat.card_units, Nat.card_eq_fintype_card, show Nat.card (Fin N) = N by simp]

/-- **Prime-to-`r` index of the monomial subgroup in `GL_N(Fq)` (all `N`)**: for any odd prime
`r ≠ 2` dividing `|Fq| - 1` and any `N : ℕ`, `Nat.Coprime r (monomialSubgroup Fq N).index`
(`\label{thm:sct-gms-monomial-index}`). -/
theorem coprime_index_monomialSubgroup {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (Fq : Type*) [Field Fq] [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1) (N : ℕ) :
    Nat.Coprime r (monomialSubgroup Fq N).index := by
  have hr : r.Prime := Fact.out
  have hmul : Nat.card (monomialSubgroup Fq N) * (monomialSubgroup Fq N).index =
      Nat.card (GL (Fin N) Fq) := Subgroup.card_mul_index (monomialSubgroup Fq N)
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hm_ne : Nat.card (monomialSubgroup Fq N) ≠ 0 := by
    rw [natCard_monomialSubgroup]
    exact mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero N)
  have hi_ne : (monomialSubgroup Fq N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hval := congrArg (fun n ↦ n.factorization r) hmul
  have hgl := padicValNat_card_GL_field_of_odd_prime hr2 Fq hdvd N
  simp only [padicValNat_eq_factorization] at hgl
  rw [Nat.factorization_mul hm_ne hi_ne, Finsupp.add_apply, hgl, natCard_monomialSubgroup,
    Nat.factorization_mul (pow_ne_zero _ (by omega)) (Nat.factorial_ne_zero N), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hv0 : (monomialSubgroup Fq N).index.factorization r = 0 := by omega
  have hndvd : ¬ r ∣ (monomialSubgroup Fq N).index := by
    intro h
    have h1 : 1 ≤ (monomialSubgroup Fq N).index.factorization r :=
      (hr.pow_dvd_iff_le_factorization hi_ne).mp (by simpa [pow_one] using h)
    omega
  exact hr.coprime_iff_not_dvd.mpr hndvd

/-- Diagonal subgroup `T_N(H) ≤ GL_N(R)` associated to a subgroup `H ≤ Rˣ`
(`\label{def:sct-gms-monomial}`). -/
def diagonalSubgroup (R : Type*) [CommRing R] (N : ℕ) (H : Subgroup Rˣ) :
    Subgroup (GL (Fin N) R) :=
  ((diagonalTorusHom R N).comp
    (MonoidHom.pi fun i : Fin N ↦ H.subtype.comp (Pi.evalMonoidHom (fun _ ↦ H) i))).range

/-- Membership in `diagonalSubgroup R N H`. -/
theorem mem_diagonalSubgroup_iff {R : Type*} [CommRing R] {N : ℕ} {H : Subgroup Rˣ}
    {g : GL (Fin N) R} :
    g ∈ diagonalSubgroup R N H ↔ ∃ u : Fin N → H, diagonalTorusHom R N (fun i ↦ (u i : Rˣ)) = g :=
  Iff.rfl

/-- **Exact normalizer control**: for any field `F`, any `N : ℕ`, and any nontrivial subgroup
`H ≤ Fˣ`, the normalizer of `diagonalSubgroup F N H` in `GL_N(F)` equals `monomialSubgroup F N`
(`\label{thm:sct-gms-normalizer}`). -/
theorem diagonalSubgroup_normalizer_eq_monomialSubgroup (F : Type*) [Field F] (N : ℕ)
    (H : Subgroup Fˣ) (hH : ∃ h ∈ H, h ≠ 1) :
    Subgroup.normalizer (diagonalSubgroup F N H) = monomialSubgroup F N := by
  ext g
  constructor
  · intro hg
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hH
    have hh₀_val_ne : (h₀ : F) ≠ 1 := fun heq ↦ hh₀_ne (Units.ext heq)
    have hrow_unique : ∀ i : Fin N, ∀ j₁ j₂ : Fin N,
        (g : Matrix (Fin N) (Fin N) F) i j₁ ≠ 0 →
        (g : Matrix (Fin N) (Fin N) F) i j₂ ≠ 0 → j₁ = j₂ := by
      intro i j₁ j₂ hj₁ hj₂
      by_contra hne
      let u : Fin N → H := Function.update (fun _ ↦ 1) j₁ ⟨h₀, hh₀_mem⟩
      have hd_mem : diagonalTorusHom F N (fun k ↦ (u k : Fˣ)) ∈ diagonalSubgroup F N H := ⟨u, rfl⟩
      have hconj_mem : g * diagonalTorusHom F N (fun k ↦ (u k : Fˣ)) * g⁻¹ ∈
          diagonalSubgroup F N H :=
        (Subgroup.mem_normalizer_iff.mp hg _).mp hd_mem
      obtain ⟨v, hv⟩ := hconj_mem
      have hv' : diagonalTorusHom F N (fun k ↦ (v k : Fˣ)) =
          g * diagonalTorusHom F N (fun k ↦ (u k : Fˣ)) * g⁻¹ := hv
      have hmul_eq : g * diagonalTorusHom F N (fun k ↦ (u k : Fˣ)) =
          diagonalTorusHom F N (fun k ↦ (v k : Fˣ)) * g := by
        calc g * diagonalTorusHom F N (fun k ↦ (u k : Fˣ))
            = (g * diagonalTorusHom F N (fun k ↦ (u k : Fˣ)) * g⁻¹) * g := by group
          _ = diagonalTorusHom F N (fun k ↦ (v k : Fˣ)) * g := by rw [← hv']
      have hmat := congrArg (fun M : GL (Fin N) F ↦ (M : Matrix (Fin N) (Fin N) F)) hmul_eq
      have he1 := congrFun (congrFun hmat i) j₁
      have he2 := congrFun (congrFun hmat i) j₂
      simp only [Units.val_mul, coe_diagonalTorusHom, Matrix.mul_diagonal, Matrix.diagonal_mul,
        u, Function.update_self, Function.update_of_ne (Ne.symm hne), OneMemClass.coe_one,
        Units.val_one, mul_one] at he1 he2
      have hv1 : ((v i : Fˣ) : F) = (h₀ : F) := by
        rw [mul_comm ((g : Matrix (Fin N) (Fin N) F) i j₁) (h₀ : F)] at he1
        exact mul_right_cancel₀ hj₁ he1.symm
      have hv2 : ((v i : Fˣ) : F) = 1 :=
        mul_right_cancel₀ hj₂ (by rw [one_mul]; exact he2.symm)
      exact hh₀_val_ne (hv1.symm.trans hv2)
    have hrow_exists : ∀ i : Fin N, ∃ j : Fin N, (g : Matrix (Fin N) (Fin N) F) i j ≠ 0 := by
      intro i
      by_contra hall
      push Not at hall
      have hgg : ((g : Matrix (Fin N) (Fin N) F) * (g⁻¹ : Matrix (Fin N) (Fin N) F)) i i = 1 := by
        simp
      rw [Matrix.mul_apply] at hgg
      have h0 : ∑ j : Fin N, (g : Matrix (Fin N) (Fin N) F) i j *
          (g⁻¹ : Matrix (Fin N) (Fin N) F) j i = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_mul]
      rw [h0] at hgg
      exact zero_ne_one hgg
    let f : Fin N → Fin N := fun i ↦ (hrow_exists i).choose
    have hf_ne : ∀ i, (g : Matrix (Fin N) (Fin N) F) i (f i) ≠ 0 :=
      fun i ↦ (hrow_exists i).choose_spec
    have hf_zero : ∀ i j, j ≠ f i → (g : Matrix (Fin N) (Fin N) F) i j = 0 := by
      intro i j hne; by_contra hnz; exact hne (hrow_unique i j (f i) hnz (hf_ne i))
    have hf_surj : Function.Surjective f := by
      intro c
      by_contra hnc
      have hcol : ∀ i : Fin N, (g : Matrix (Fin N) (Fin N) F) i c = 0 := fun i ↦
        hf_zero i c fun heq ↦ hnc ⟨i, heq.symm⟩
      have hgg : ((g⁻¹ : Matrix (Fin N) (Fin N) F) * (g : Matrix (Fin N) (Fin N) F)) c c = 1 := by
        simp
      rw [Matrix.mul_apply] at hgg
      have h0 : ∑ i : Fin N, (g⁻¹ : Matrix (Fin N) (Fin N) F) c i *
          (g : Matrix (Fin N) (Fin N) F) i c = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hcol i, mul_zero]
      rw [h0] at hgg
      exact zero_ne_one hgg
    have hf_bij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    let w : Equiv.Perm (Fin N) := (Equiv.ofBijective f hf_bij).symm
    let u : Fin N → Fˣ := fun i ↦ Units.mk0 ((g : Matrix (Fin N) (Fin N) F) i (f i)) (hf_ne i)
    refine ⟨SemidirectProduct.mk u w, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    rw [coe_monomialWreathToGL_apply]
    change (if f i = j then (g : Matrix (Fin N) (Fin N) F) i (f i) else 0) =
      (g : Matrix (Fin N) (Fin N) F) i j
    split_ifs with hij
    · subst hij; rfl
    · exact (hf_zero i j (Ne.symm hij)).symm
  · rintro ⟨x, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro d
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun i ↦ u (x.right⁻¹ i), ?_⟩
      change diagonalTorusHom F N (fun i ↦ (u (x.right⁻¹ i) : Fˣ)) =
        (diagonalTorusHom F N x.left * weylPermHom F N x.right) *
          diagonalTorusHom F N (fun i ↦ (u i : Fˣ)) *
          (diagonalTorusHom F N x.left * weylPermHom F N x.right)⁻¹
      have h1 : (diagonalTorusHom F N x.left * weylPermHom F N x.right) *
            diagonalTorusHom F N (fun i ↦ (u i : Fˣ)) *
            (diagonalTorusHom F N x.left * weylPermHom F N x.right)⁻¹ =
          diagonalTorusHom F N x.left *
            (weylPermHom F N x.right * diagonalTorusHom F N (fun i ↦ (u i : Fˣ)) *
              (weylPermHom F N x.right)⁻¹) * (diagonalTorusHom F N x.left)⁻¹ := by group
      rw [h1, weylPermHom_conj_diagonalTorusHom, ← map_inv, ← map_mul, ← map_mul]
      congr 1; funext i; simp [mul_comm]
    · intro hconj
      obtain ⟨v, hv⟩ := hconj
      have hv' : diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) =
          monomialWreathToGL F N x * d * (monomialWreathToGL F N x)⁻¹ := hv
      refine ⟨fun i ↦ v (x.right i), ?_⟩
      have hd : d = (monomialWreathToGL F N x)⁻¹ *
          diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) * monomialWreathToGL F N x := by
        rw [hv']; group
      rw [hd]
      change diagonalTorusHom F N (fun i ↦ (v (x.right i) : Fˣ)) =
        (diagonalTorusHom F N x.left * weylPermHom F N x.right)⁻¹ *
          diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) *
          (diagonalTorusHom F N x.left * weylPermHom F N x.right)
      have hcomm : (diagonalTorusHom F N x.left)⁻¹ * diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) *
          diagonalTorusHom F N x.left = diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1; funext i; simp [mul_comm]
      symm
      calc (diagonalTorusHom F N x.left * weylPermHom F N x.right)⁻¹ *
              diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) *
              (diagonalTorusHom F N x.left * weylPermHom F N x.right)
          = (weylPermHom F N x.right)⁻¹ *
              ((diagonalTorusHom F N x.left)⁻¹ * diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) *
                diagonalTorusHom F N x.left) * weylPermHom F N x.right := by group
        _ = weylPermHom F N x.right⁻¹ * diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) *
              (weylPermHom F N x.right⁻¹)⁻¹ := by rw [hcomm, map_inv, inv_inv]
        _ = diagonalTorusHom F N (fun i ↦ (v (x.right i) : Fˣ)) := by
              rw [weylPermHom_conj_diagonalTorusHom]; rfl

/-- **Exact centralizer control**: for any field `F`, any `N : ℕ`, and any nontrivial subgroup
`H ≤ Fˣ`, the centralizer of `diagonalSubgroup F N H` in `GL_N(F)` equals the full diagonal torus
`(diagonalTorusHom F N).range` (`\label{thm:sct-gms-normalizer}`). -/
theorem diagonalSubgroup_centralizer_eq_diagonalTorus (F : Type*) [Field F] (N : ℕ)
    (H : Subgroup Fˣ) (hH : ∃ h ∈ H, h ≠ 1) :
    Subgroup.centralizer (diagonalSubgroup F N H : Set (GL (Fin N) F)) =
      (diagonalTorusHom F N).range := by
  ext g
  constructor
  · intro hg
    obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hH
    have hh₀_val_ne : (h₀ : F) ≠ 1 := fun heq ↦ hh₀_ne (Units.ext heq)
    have hoff : ∀ i j : Fin N, i ≠ j → (g : Matrix (Fin N) (Fin N) F) i j = 0 := by
      intro i j hij
      let u : Fin N → H := Function.update (fun _ ↦ 1) j ⟨h₀, hh₀_mem⟩
      have hcomm := hg (diagonalTorusHom F N (fun k ↦ (u k : Fˣ))) ⟨u, rfl⟩
      have hmat := congrArg (fun M : GL (Fin N) F ↦ (M : Matrix (Fin N) (Fin N) F) i j) hcomm
      simp only [Units.val_mul, coe_diagonalTorusHom, Matrix.diagonal_mul, Matrix.mul_diagonal,
        u, Function.update_self, Function.update_of_ne hij, OneMemClass.coe_one, Units.val_one,
        one_mul] at hmat
      by_contra hnz
      exact hh₀_val_ne (mul_left_cancel₀ hnz (by rw [mul_one]; exact hmat.symm))
    have hdiag_ne : ∀ i : Fin N, (g : Matrix (Fin N) (Fin N) F) i i ≠ 0 := by
      intro i h0
      have hgg : ((g : Matrix (Fin N) (Fin N) F) * (g⁻¹ : Matrix (Fin N) (Fin N) F)) i i = 1 := by
        simp
      rw [Matrix.mul_apply] at hgg
      have hsum0 : ∑ j : Fin N, (g : Matrix (Fin N) (Fin N) F) i j *
          (g⁻¹ : Matrix (Fin N) (Fin N) F) j i = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hij : i = j
          · subst hij; rw [h0, zero_mul]
          · rw [hoff i j hij, zero_mul]
      rw [hsum0] at hgg; exact zero_ne_one hgg
    refine ⟨fun i ↦ Units.mk0 ((g : Matrix (Fin N) (Fin N) F) i i) (hdiag_ne i),
      Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    rw [coe_diagonalTorusHom, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; rfl
    · exact (hoff i j hij).symm
  · rintro ⟨u, rfl⟩ d ⟨v, rfl⟩
    change diagonalTorusHom F N (fun i ↦ (v i : Fˣ)) * diagonalTorusHom F N u =
      diagonalTorusHom F N u * diagonalTorusHom F N (fun i ↦ (v i : Fˣ))
    rw [← map_mul, ← map_mul]; congr 1; funext i; exact mul_comm _ _

/-! ### 3. Wreath-Product Sylow `r`-Subgroups of `GL_N(𝔽_q)` and Abelian Sylow Torus (`N < r`) -/

/-- The `r`-primary torsion subgroup of the unit group `Rˣ`
(`\label{def:sct-gms-sylow}`). -/
@[expose] def unitLPrimary (r : ℕ) (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := {u : Rˣ | ∃ k : ℕ, u ^ (r ^ k) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨j, hj⟩ ⟨k, hk⟩
    refine ⟨j + k, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hj, one_pow, one_mul, mul_comm, pow_mul, hk, one_pow]
  inv_mem' := by
    rintro a ⟨k, hk⟩; exact ⟨k, by rw [inv_pow, hk, inv_one]⟩

/-- Cardinality of `unitLPrimary r Fq`: `r ^ padicValNat r (|Fq| - 1)`
(`\label{prop:sct-gms-sylow}`). -/
theorem natCard_unitLPrimary (r : ℕ) [Fact r.Prime] (Fq : Type*) [Field Fq] [Fintype Fq] :
    Nat.card (unitLPrimary r Fq) = r ^ padicValNat r (Fintype.card Fq - 1) := by
  have hcard : Nat.card (Additive Fqˣ) = Fintype.card Fq - 1 := by
    rw [Nat.card_congr Additive.toMul, Nat.card_units, Nat.card_eq_fintype_card]
  have hpos : 0 < Nat.card (Additive Fqˣ) := by
    rw [hcard]; have := Fintype.one_lt_card (α := Fq); omega
  have heq : Nat.card (unitLPrimary r Fq) = Nat.card (lPrimarySubgroup r (Additive Fqˣ)) :=
    Nat.card_congr
      { toFun := fun u ↦ ⟨Additive.ofMul u.1, by
          rcases u.2 with ⟨k, hk⟩
          exact ⟨k, by simpa [ofMul_pow] using congrArg Additive.ofMul hk⟩⟩
        invFun := fun u ↦ ⟨Additive.toMul u.1, by
          rcases u.2 with ⟨k, hk⟩
          exact ⟨k, by simpa [toMul_nsmul] using congrArg Additive.toMul hk⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, natCard_lPrimarySubgroup r (Additive Fqˣ) hpos, hcard]

/-- Wreath-product `r`-subgroup `(Fqˣ[r^∞]) ≀ P_S ≤ M_N(Fq) ≤ GL_N(Fq)` for any Sylow
`r`-subgroup `P_S` of `Equiv.Perm (Fin N)` (`\label{def:sct-gms-sylow}`). -/
def glSylowWreathHom (r : ℕ) (Fq : Type*) [Field Fq] (N : ℕ)
    (P_S : Subgroup (Equiv.Perm (Fin N))) :
    TauCeti.PermSubgroupWreathProduct (unitLPrimary r Fq) (Fin N) P_S →* GL (Fin N) Fq :=
  (monomialWreathToGL Fq N).comp
    (SemidirectProduct.map
      (MonoidHom.pi fun i ↦ (unitLPrimary r Fq).subtype.comp (Pi.evalMonoidHom _ i))
      P_S.subtype (fun _ ↦ by ext _ _; rfl))

theorem glSylowWreathHom_injective (r : ℕ) (Fq : Type*) [Field Fq] (N : ℕ)
    (P_S : Subgroup (Equiv.Perm (Fin N))) :
    Function.Injective (glSylowWreathHom r Fq N P_S) := by
  intro x y hxy
  have h := monomialWreathToGL_injective Fq N hxy
  apply SemidirectProduct.ext
  · funext i; exact Subtype.ext (congrFun (congrArg SemidirectProduct.left h) i)
  · exact Subtype.ext (congrArg SemidirectProduct.right h)

/-- **Wreath-product Sylow `r`-subgroup of `GL_N(Fq)` for ALL `N`** (`r ≠ 2`, `r ∣ |Fq| - 1`):
`(glSylowWreathHom r Fq N P_S).range` is a Sylow `r`-subgroup of `GL_N(Fq)` isomorphic to
`PermSubgroupWreathProduct (unitLPrimary r Fq) (Fin N) P_S` (`\label{thm:sct-gms-sylow}`). -/
def glSylowOfWreath (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (Fq : Type*) [Field Fq] [Fintype Fq]
    (hdvd : r ∣ Fintype.card Fq - 1) (N : ℕ) (P_S : Sylow r (Equiv.Perm (Fin N))) :
    Sylow r (GL (Fin N) Fq) :=
  let H : Subgroup (GL (Fin N) Fq) := (glSylowWreathHom r Fq N (P_S : Subgroup _)).range
  have hcardH : Nat.card H =
      r ^ (N * padicValNat r (Fintype.card Fq - 1) + padicValNat r N.factorial) := by
    have heq := Nat.card_congr
      (mulEquivRangeOfInjective _
        (glSylowWreathHom_injective r Fq N (P_S : Subgroup _))).symm.toEquiv
    rw [heq, TauCeti.PermSubgroupWreathProduct.card, natCard_unitLPrimary, Nat.card_eq_fintype_card,
      Fintype.card_fin, Sylow.card_eq_multiplicity P_S, Nat.card_perm, Nat.card_eq_fintype_card,
      Fintype.card_fin, ← padicValNat_eq_factorization, ← pow_mul,
      mul_comm (padicValNat r (Fintype.card Fq - 1)) N, ← pow_add]
  have hP : IsPGroup r H := IsPGroup.of_card hcardH
  { toSubgroup := H
    maximal_isPGroup := ⟨hP, fun Q hQ hle ↦ by
      have hcardQ : Nat.card Q ≤ Nat.card H := by
        obtain ⟨k, hk⟩ := hQ.exists_card_eq
        have hdvdG : r ^ k ∣ Nat.card (GL (Fin N) Fq) := by
          rw [← hk]; exact Subgroup.card_subgroup_dvd_card Q
        have hkle : k ≤ padicValNat r (Nat.card (GL (Fin N) Fq)) := by
          rw [padicValNat_eq_factorization]
          exact ((Fact.out : r.Prime).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvdG
        rw [padicValNat_card_GL_field_of_odd_prime hr2 Fq hdvd N] at hkle
        rw [hk, hcardH]; exact Nat.pow_le_pow_right (Fact.out : r.Prime).pos hkle
      exact le_of_eq (Subgroup.eq_of_le_of_card_ge hle hcardQ).symm⟩ }

/-- When `N < r`, the diagonal `r`-primary torus `diagonalSubgroup Fq N (unitLPrimary r Fq)` IS
an abelian Sylow `r`-subgroup of `GL_N(Fq)` (`\label{thm:sct-gms-sylow}`). -/
@[expose] def glAbelianSylowTorus (r : ℕ) [Fact r.Prime] (hr2 : r ≠ 2) (Fq : Type*) [Field Fq]
    [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1) (N : ℕ) (hNr : N < r) :
    Sylow r (GL (Fin N) Fq) :=
  let P_S : Sylow r (Equiv.Perm (Fin N)) := Classical.arbitrary _
  let S := glSylowOfWreath r hr2 Fq hdvd N P_S
  have hfact_ndvd : ¬ r ∣ N.factorial := by
    have hr : r.Prime := Fact.out
    clear P_S S
    induction N with
    | zero => exact hr.not_dvd_one
    | succ k ih =>
      rw [Nat.factorial_succ]
      intro h
      rcases hr.dvd_mul.mp h with h1 | h2
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos k) h1) (by omega)
      · exact ih (by omega) h2
  have hPS_card : Nat.card (P_S : Subgroup (Equiv.Perm (Fin N))) = 1 := by
    rw [Sylow.card_eq_multiplicity, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.factorization_eq_zero_of_not_dvd hfact_ndvd, pow_zero]
  have hPS_bot : ∀ w : (P_S : Subgroup (Equiv.Perm (Fin N))), (w : Equiv.Perm (Fin N)) = 1 := by
    let _ : Fintype (P_S : Subgroup (Equiv.Perm (Fin N))) := Fintype.ofFinite _
    have hsub : Subsingleton (P_S : Subgroup (Equiv.Perm (Fin N))) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    intro w; exact congrArg Subtype.val (Subsingleton.elim w 1)
  have heq : (S : Subgroup (GL (Fin N) Fq)) = diagonalSubgroup Fq N (unitLPrimary r Fq) := by
    ext g; constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x.left, ?_⟩
      change diagonalTorusHom Fq N (fun i ↦ (x.left i : Fqˣ)) =
        diagonalTorusHom Fq N (fun i ↦ (x.left i : Fqˣ)) * weylPermHom Fq N x.right.1
      rw [hPS_bot x.right, map_one, mul_one]
    · rintro ⟨u, rfl⟩
      refine ⟨SemidirectProduct.mk u 1, ?_⟩
      change diagonalTorusHom Fq N (fun i ↦ (u i : Fqˣ)) * weylPermHom Fq N 1 =
        diagonalTorusHom Fq N (fun i ↦ (u i : Fqˣ))
      rw [map_one, mul_one]
  { toSubgroup := diagonalSubgroup Fq N (unitLPrimary r Fq)
    maximal_isPGroup := heq ▸ S.maximal_isPGroup }

theorem glAbelianSylowTorus_comm {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (Fq : Type*) [Field Fq]
    [Fintype Fq] (hdvd : r ∣ Fintype.card Fq - 1) (N : ℕ) (hNr : N < r) :
    ∀ x y : (glAbelianSylowTorus r hr2 Fq hdvd N hNr : Subgroup (GL (Fin N) Fq)),
      x * y = y * x := by
  rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
  apply Subtype.ext
  change diagonalTorusHom Fq N (fun i ↦ (u i : Fqˣ)) *
      diagonalTorusHom Fq N (fun i ↦ (v i : Fqˣ)) =
    diagonalTorusHom Fq N (fun i ↦ (v i : Fqˣ)) *
      diagonalTorusHom Fq N (fun i ↦ (u i : Fqˣ))
  rw [← map_mul, ← map_mul]; congr 1; funext i; exact mul_comm _ _

theorem unitLPrimary_nontrivial_of_dvd {r : ℕ} [Fact r.Prime] (Fq : Type*) [Field Fq] [Fintype Fq]
    (hdvd : r ∣ Fintype.card Fq - 1) :
    ∃ h ∈ unitLPrimary r Fq, h ≠ 1 := by
  have hcard := natCard_unitLPrimary r Fq
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hv : 1 ≤ padicValNat r (Fintype.card Fq - 1) := by
    rw [padicValNat_eq_factorization]
    exact ((Fact.out : r.Prime).pow_dvd_iff_le_factorization (by omega)).mp
      (by simpa [pow_one] using hdvd)
  have hgt : 1 < Nat.card (unitLPrimary r Fq) := by
    rw [hcard]
    exact lt_of_lt_of_le (Fact.out : r.Prime).one_lt
      (Nat.le_self_pow (by omega) r)
  let _ : Fintype (unitLPrimary r Fq) := Fintype.ofFinite _
  have hnt : Nontrivial (unitLPrimary r Fq) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨⟨h, hh⟩, hne⟩ := exists_ne (1 : unitLPrimary r Fq)
  exact ⟨h, hh, fun h1 ↦ hne (Subtype.ext h1)⟩

/-! ### 4. Burnside Fusion and Swan–Quillen Torus Detection (`N < r`) -/

universe u

/-- Conjugation automorphism `x ↦ n⁻¹ * x * n` of a subgroup `P ≤ G` by `n ∈ N_G(P)`
(`\label{thm:sct-gms-burnside}`). -/
def normalizerConjHom {G : Type*} [Group G] (P : Subgroup G) (n : Subgroup.normalizer (P : Set G)) :
    P →* P where
  toFun x := ⟨n.1⁻¹ * x.1 * n.1, by
    have hinv : n.1⁻¹ ∈ Subgroup.normalizer (P : Set G) := inv_mem n.2
    simpa [mul_assoc] using (Subgroup.mem_normalizer_iff.mp hinv x.1).mp x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_assoc])

/-- **Burnside Fusion Theorem in Group Cohomology**: for a finite group `G`, prime `r`, abelian
Sylow `r`-subgroup `P`, and trivial coefficients `M`, any class `ξ ∈ H^d(P, M)` invariant under
conjugation by `N_G(P)` is `G`-stable (`\label{thm:sct-gms-burnside}`). -/
theorem isStableElement_of_abelian_sylow_normalizer_invariant {k G M : Type u} [CommRing k]
    [Group G] [Finite G] [AddCommGroup M] [Module k M] {r : ℕ} [Fact r.Prime] (P : Sylow r G)
    (hcomm : ∀ x y : (P : Subgroup G), x * y = y * x) (d : ℕ)
    (ξ : groupCohomology (Rep.res (P : Subgroup G).subtype (Rep.trivial k G M)) d)
    (hinv : ∀ n : Subgroup.normalizer ((P : Subgroup G) : Set G),
      groupCohomology.map (normalizerConjHom (P : Subgroup G) n)
        (A := Rep.res (P : Subgroup G).subtype (Rep.trivial k G M))
        (B := Rep.res (P : Subgroup G).subtype (Rep.trivial k G M))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d ξ = ξ) :
    IsStableElement (P : Subgroup G) (Rep.trivial k G M) d ξ := by
  rw [isStableElement_iff]
  intro s
  let Psub : Subgroup G := (P : Subgroup G)
  let Q : Subgroup G := TauCeti.mackeySubgroup s Psub Psub
  let C : Subgroup G := Subgroup.centralizer (Q : Set G)
  have hP_le_C : Psub ≤ C := by
    intro p hp q hq
    have hqP : q ∈ Psub := (TauCeti.mem_mackeySubgroup_iff.mp hq).1
    exact congrArg Subtype.val (hcomm ⟨q, hqP⟩ ⟨p, hp⟩)
  let sPs : Subgroup G := Subgroup.map (MulAut.conj s).toMonoidHom Psub
  have hsPs_le_C : sPs ≤ C := by
    rintro _ ⟨p, hp, rfl⟩ q hq
    have hsq : s⁻¹ * q * s ∈ Psub := (TauCeti.mem_mackeySubgroup_iff.mp hq).2
    have hc := congrArg Subtype.val (hcomm ⟨p, hp⟩ ⟨s⁻¹ * q * s, hsq⟩)
    change p * (s⁻¹ * q * s) = (s⁻¹ * q * s) * p at hc
    calc q * (s * p * s⁻¹) = s * ((s⁻¹ * q * s) * p) * s⁻¹ := by group
      _ = s * (p * (s⁻¹ * q * s)) * s⁻¹ := by rw [← hc]
      _ = (s * p * s⁻¹) * q := by group
  let P₁ : Sylow r C :=
    { toSubgroup := Psub.subgroupOf C
      maximal_isPGroup := by
        have hcard1 : Nat.card (Psub.subgroupOf C) = Nat.card Psub :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_C).toEquiv
        have hP1 : IsPGroup r (Psub.subgroupOf C) := by
          obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
          exact IsPGroup.of_card (hcard1.trans ha)
        refine ⟨hP1, fun R hR hle ↦ ?_⟩
        have hR' : IsPGroup r (R.map C.subtype) := hR.map C.subtype
        have hle' : Psub ≤ R.map C.subtype := by
          intro x hx; exact ⟨⟨x, hP_le_C hx⟩, hle hx, rfl⟩
        have heq' := P.2.2 hR' hle'
        intro x hx
        have hxP : x.1 ∈ Psub := heq' ⟨x, hx, rfl⟩
        exact hxP }
  let P₂ : Sylow r C :=
    { toSubgroup := sPs.subgroupOf C
      maximal_isPGroup := by
        have hcard2 : Nat.card (sPs.subgroupOf C) = Nat.card Psub := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsPs_le_C).toEquiv]
          exact Nat.card_congr
            (Subgroup.equivMapOfInjective Psub (MulAut.conj s).toMonoidHom
              (MulAut.conj s).injective).symm.toEquiv
        have hP2 : IsPGroup r (sPs.subgroupOf C) := by
          obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
          exact IsPGroup.of_card (hcard2.trans ha)
        refine ⟨hP2, fun R hR hle ↦ ?_⟩
        have hR' : IsPGroup r (R.map C.subtype) := hR.map C.subtype
        have hcardR : Nat.card R ≤ Nat.card (sPs.subgroupOf C) := by
          obtain ⟨b, hb⟩ := hR.exists_card_eq
          have hdvdG : r ^ b ∣ Nat.card G := by
            rw [← hb, Nat.card_congr (Subgroup.equivMapOfInjective R C.subtype
              C.subtype_injective).toEquiv]
            exact Subgroup.card_subgroup_dvd_card _
          have hcardP := Sylow.card_eq_multiplicity P
          rw [hcard2, hcardP, hb]
          exact Nat.pow_le_pow_right (Fact.out : r.Prime).pos
            ((Nat.Prime.pow_dvd_iff_le_factorization (Fact.out : r.Prime) Nat.card_pos.ne').mp
              hdvdG)
        exact le_of_eq (Subgroup.eq_of_le_of_card_ge hle hcardR).symm }
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C P₂ P₁
  let n : G := c.1 * s
  have hn_norm : n ∈ Subgroup.normalizer Psub := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hsmul : ∀ y : C, y ∈ (P₁ : Subgroup C) ↔ c⁻¹ * y * c ∈ (P₂ : Subgroup C) := fun y ↦ by
      rw [← hc]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have h1 : c⁻¹ * MulAut.conj c z * c = z := by simp [MulAut.conj_apply]; group
        exact h1.symm ▸ (hz : z ∈ (P₂ : Subgroup C))
      · intro hy
        exact ⟨c⁻¹ * y * c, hy, by simp [MulAut.conj_apply, mul_assoc]⟩
    constructor
    · intro hx
      have h1 : ⟨s * x * s⁻¹, hsPs_le_C ⟨x, hx, rfl⟩⟩ ∈ (P₂ : Subgroup C) := ⟨x, hx, rfl⟩
      have h2 : c * ⟨s * x * s⁻¹, hsPs_le_C ⟨x, hx, rfl⟩⟩ * c⁻¹ ∈ (P₁ : Subgroup C) := by
        rw [hsmul]; simpa [mul_assoc] using h1
      have h2' : c.1 * (s * x * s⁻¹) * c.1⁻¹ ∈ Psub := h2
      have heq : n * x * n⁻¹ = c.1 * (s * x * s⁻¹) * c.1⁻¹ := by dsimp [n]; group
      exact heq ▸ h2'
    · intro hnx
      have h1 : ⟨n * x * n⁻¹, hP_le_C hnx⟩ ∈ (P₁ : Subgroup C) := hnx
      have h2 := (hsmul ⟨n * x * n⁻¹, hP_le_C hnx⟩).mp h1
      obtain ⟨p, hp, hp_eq⟩ := h2
      have hx_eq : x = p := by
        have hval : c.1⁻¹ * (c.1 * s * x * (c.1 * s)⁻¹) * c.1 = s * p * s⁻¹ := by
          simpa [n, MulAut.conj_apply, mul_assoc] using hp_eq.symm
        calc x = s⁻¹ * (c.1⁻¹ * (c.1 * s * x * (c.1 * s)⁻¹) * c.1) * s := by group
          _ = s⁻¹ * (s * p * s⁻¹) * s := by rw [hval]
          _ = p := by group
      exact hx_eq ▸ hp
  let n' : Subgroup.normalizer Psub := ⟨n, hn_norm⟩
  have hfactor : TauCeti.mackeyToH s Psub Psub =
      (normalizerConjHom Psub n').comp (Q.subgroupOf Psub).subtype := by
    refine MonoidHom.ext fun ⟨y, hy⟩ ↦ Subtype.ext ?_
    have hyQ : y.1 ∈ Q := hy
    have hc_comm : c.1 * y.1 = y.1 * c.1 := (c.2 y.1 hyQ).symm
    simp only [TauCeti.coe_mackeyToH_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      normalizerConjHom, MonoidHom.coe_mk, OneHom.coe_mk]
    calc s⁻¹ * y.1 * s = s⁻¹ * (c.1⁻¹ * (c.1 * y.1)) * s := by group
      _ = s⁻¹ * (c.1⁻¹ * (y.1 * c.1)) * s := by rw [hc_comm]
      _ = (c.1 * s)⁻¹ * y.1 * (c.1 * s) := by group
  have hmap : mackeyConjRes Psub Psub s (Rep.trivial k G M) d =
      groupCohomology.map (normalizerConjHom Psub n')
          (A := Rep.res Psub.subtype (Rep.trivial k G M))
          (B := Rep.res Psub.subtype (Rep.trivial k G M))
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d ≫
        groupCohomology.map (Q.subgroupOf Psub).subtype
          (A := Rep.res Psub.subtype (Rep.trivial k G M))
          (B := Rep.res (Q.subgroupOf Psub).subtype (Rep.res Psub.subtype (Rep.trivial k G M)))
          (𝟙 _) d := by
    rw [mackeyConjRes_def, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr hfactor (LinearMap.ext fun a ↦ by simp [Rep.trivial]) d
  have hξ := ConcreteCategory.congr_hom hmap ξ
  rw [ModuleCat.comp_apply, hinv n'] at hξ
  exact hξ.symm

private theorem bijective_res_comm_of_isUnit_index {k G : Type} [CommRing k] [Group G] [Finite G]
    (hG_comm : ∀ x y : G, x * y = y * x) (P : Subgroup G) (hP_unit : IsUnit (P.index : k))
    (A : Rep k G) [A.IsTrivial] (d : ℕ) :
    Function.Bijective (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) d) := by
  have : P.Normal := ⟨fun n hn g ↦ by
    have : g * n * g⁻¹ = n := by rw [hG_comm g n]; group
    rwa [this]⟩
  have hst_top : stableSubmodule P A d = ⊤ := by
    rw [stableSubmodule_eq_conjInvariants_of_normal, eq_top_iff]
    intro ξ _; rw [mem_conjInvariants_iff]; intro t
    have hconj_id : normalConjHom P t = MonoidHom.id P :=
      MonoidHom.ext fun x ↦ Subtype.ext (by simp [hG_comm t⁻¹ x.1])
    rw [conjActMap_def]
    have ht : A.ρ t = 1 := Representation.IsTrivial.out t
    have hcongr := groupCohomology.map_congr (A := Rep.res P.subtype A)
      (B := Rep.res P.subtype A) (φ := normalConjResHom A P t) (ψ := 𝟙 _) hconj_id
      (LinearMap.ext fun a ↦ by simp [ht]) d
    exact (ConcreteCategory.congr_hom hcongr ξ).trans
      (ConcreteCategory.congr_hom (groupCohomology.map_id d) ξ)
  let heqv := (equivStableOfIsUnitIndex P hP_unit A d).trans (LinearEquiv.ofTop _ hst_top)
  have heq : (heqv : _ → _) =
      (groupCohomology.map P.subtype (𝟙 (Rep.res P.subtype A)) d : _ → _) :=
    funext fun x ↦ coe_equivStableOfIsUnitIndex_apply P hP_unit A d x
  rw [← heq]; exact heqv.bijective

private theorem glTorusDetection_injective {k Fq : Type} [CommRing k] [Field Fq] [Fintype Fq]
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hdvd : r ∣ Fintype.card Fq - 1)
    (hunit : ∀ m : ℕ, Nat.Coprime r m → IsUnit (m : k)) (N : ℕ) (hNr : N < r) (d : ℕ) :
    Function.Injective (groupCohomology.map (diagonalTorusHom Fq N)
      (A := Rep.trivial k (GL (Fin N) Fq) k) (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 _) d) := by
  let P : Sylow r (GL (Fin N) Fq) := glAbelianSylowTorus r hr2 Fq hdvd N hNr
  let Psub : Subgroup (GL (Fin N) Fq) := (P : Subgroup (GL (Fin N) Fq))
  let Tsub : Subgroup (GL (Fin N) Fq) := (diagonalTorusHom Fq N).range
  have hPT : Psub ≤ Tsub := by rintro _ ⟨u, rfl⟩; exact ⟨fun i ↦ (u i : Fqˣ), rfl⟩
  have hP_unit : IsUnit (Psub.index : k) :=
    hunit Psub.index ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Sylow.not_dvd_index P))
  let eT : (Fin N → Fqˣ) ≃* Tsub :=
    mulEquivRangeOfInjective (diagonalTorusHom Fq N) (diagonalTorusHom_injective Fq N)
  let eP_in_T : Psub.subgroupOf Tsub ≃* Psub := Subgroup.subgroupOfEquivOfLe hPT
  let φ : Psub →* (Fin N → Fqˣ) :=
    eT.symm.toMonoidHom.comp ((Psub.subgroupOf Tsub).subtype.comp eP_in_T.symm.toMonoidHom)
  intro x y hxy'
  have hP_eq : groupCohomology.map Psub.subtype
        (𝟙 (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))) d x =
      groupCohomology.map Psub.subtype
        (𝟙 (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))) d y := by
    have hcomp_hom : (diagonalTorusHom Fq N).comp φ = Psub.subtype :=
      MonoidHom.ext fun p ↦ congrArg Subtype.val (eT.apply_symm_apply ⟨p.1, hPT p.2⟩)
    have hfac := (groupCohomology.map_comp (A := Rep.trivial k (GL (Fin N) Fq) k)
      (B := Rep.trivial k (Fin N → Fqˣ) k)
      (C := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
      (diagonalTorusHom Fq N) φ (𝟙 _) (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d).symm.trans
      (groupCohomology.map_congr hcomp_hom (LinearMap.ext fun _ ↦ rfl) d)
    have hfx := ConcreteCategory.congr_hom hfac x
    have hfy := ConcreteCategory.congr_hom hfac y
    rw [ModuleCat.comp_apply] at hfx hfy
    exact hfx.symm.trans ((congrArg _ hxy').trans hfy)
  apply (equivStableOfIsUnitIndex Psub hP_unit (Rep.trivial k (GL (Fin N) Fq) k) d).injective
  apply Subtype.ext
  rw [coe_equivStableOfIsUnitIndex_apply, coe_equivStableOfIsUnitIndex_apply]; exact hP_eq

private theorem glTorusDetection_surjective {k Fq : Type} [CommRing k] [Field Fq] [Fintype Fq]
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hdvd : r ∣ Fintype.card Fq - 1)
    (hunit : ∀ m : ℕ, Nat.Coprime r m → IsUnit (m : k)) (N : ℕ) (hNr : N < r) (d : ℕ)
    (η : groupCohomology (Rep.trivial k (Fin N → Fqˣ) k) d)
    (hη : η ∈ weylInvariantGroupCohomology k Fq k N d) :
    ∃ x : groupCohomology (Rep.trivial k (GL (Fin N) Fq) k) d,
      groupCohomology.map (diagonalTorusHom Fq N) (A := Rep.trivial k (GL (Fin N) Fq) k)
        (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 _) d x = η := by
  let P : Sylow r (GL (Fin N) Fq) := glAbelianSylowTorus r hr2 Fq hdvd N hNr
  let Psub : Subgroup (GL (Fin N) Fq) := (P : Subgroup (GL (Fin N) Fq))
  let Tsub : Subgroup (GL (Fin N) Fq) := (diagonalTorusHom Fq N).range
  have hPT : Psub ≤ Tsub := by rintro _ ⟨u, rfl⟩; exact ⟨fun i ↦ (u i : Fqˣ), rfl⟩
  let P_in_T : Subgroup Tsub := Psub.subgroupOf Tsub
  have hP_index_cop : Nat.Coprime r Psub.index :=
    (Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Sylow.not_dvd_index P)
  have hP_unit : IsUnit (Psub.index : k) := hunit Psub.index hP_index_cop
  have hPT_unit : IsUnit (P_in_T.index : k) :=
    hunit P_in_T.index (hP_index_cop.coprime_dvd_right
      ⟨Tsub.index, by rw [← Subgroup.relIndex_mul_index hPT]; rfl⟩)
  let eT : (Fin N → Fqˣ) ≃* Tsub :=
    mulEquivRangeOfInjective (diagonalTorusHom Fq N) (diagonalTorusHom_injective Fq N)
  let eP_in_T : P_in_T ≃* Psub := Subgroup.subgroupOfEquivOfLe hPT
  let φ : Psub →* (Fin N → Fqˣ) :=
    eT.symm.toMonoidHom.comp (P_in_T.subtype.comp eP_in_T.symm.toMonoidHom)
  have hT_comm : ∀ x y : Tsub, x * y = y * x := by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
    apply Subtype.ext; change diagonalTorusHom Fq N u * diagonalTorusHom Fq N v =
      diagonalTorusHom Fq N v * diagonalTorusHom Fq N u
    rw [← map_mul, ← map_mul]; congr 1; funext i; exact mul_comm _ _
  have hres_TP_bij := bijective_res_comm_of_isUnit_index hT_comm P_in_T hPT_unit
    (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)) d
  let ξP : groupCohomology (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k)) d :=
    groupCohomology.map φ (A := Rep.trivial k (Fin N → Fqˣ) k)
      (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d η
  have hnorm : Subgroup.normalizer (Psub : Set (GL (Fin N) Fq)) = monomialSubgroup Fq N :=
    diagonalSubgroup_normalizer_eq_monomialSubgroup Fq N (unitLPrimary r Fq)
      (unitLPrimary_nontrivial_of_dvd Fq hdvd)
  have hξP_stable : IsStableElement Psub (Rep.trivial k (GL (Fin N) Fq) k) d ξP := by
    refine isStableElement_of_abelian_sylow_normalizer_invariant P
      (glAbelianSylowTorus_comm hr2 Fq hdvd N hNr) d ξP fun n ↦ ?_
    obtain ⟨mw, hmw⟩ := (hnorm ▸ n.2 : n.1 ∈ monomialSubgroup Fq N)
    let w : Equiv.Perm (Fin N) := mw.right
    have hconj_eq : φ.comp (normalizerConjHom Psub n) = (torusWeylHom Fq N w⁻¹).comp φ := by
      refine MonoidHom.ext fun p ↦ diagonalTorusHom_injective Fq N ?_
      have hp_eq : diagonalTorusHom Fq N (eT.symm ⟨p.1, hPT p.2⟩) = p.1 :=
        congrArg Subtype.val (eT.apply_symm_apply ⟨p.1, hPT p.2⟩)
      have hLHS : diagonalTorusHom Fq N ((φ.comp (normalizerConjHom Psub n)) p) =
          n.1⁻¹ * p.1 * n.1 := congrArg Subtype.val (eT.apply_symm_apply _)
      have hRHS : diagonalTorusHom Fq N (((torusWeylHom Fq N w⁻¹).comp φ) p) =
          weylPermHom Fq N w⁻¹ * p.1 * (weylPermHom Fq N w⁻¹)⁻¹ := by
        rw [← hp_eq]; exact (weylPermHom_conj_diagonalTorusHom Fq N w⁻¹ _).symm
      rw [hLHS, hRHS, ← hmw]
      change (diagonalTorusHom Fq N mw.left * weylPermHom Fq N w)⁻¹ * p.1 *
          (diagonalTorusHom Fq N mw.left * weylPermHom Fq N w) = _
      have hp_comm : (diagonalTorusHom Fq N mw.left)⁻¹ * p.1 * diagonalTorusHom Fq N mw.left =
          p.1 := by
        rw [← hp_eq, ← map_inv, ← map_mul, ← map_mul]; congr 1; funext i; simp [mul_comm]
      calc (diagonalTorusHom Fq N mw.left * weylPermHom Fq N w)⁻¹ * p.1 *
            (diagonalTorusHom Fq N mw.left * weylPermHom Fq N w)
          = (weylPermHom Fq N w)⁻¹ * ((diagonalTorusHom Fq N mw.left)⁻¹ * p.1 *
              diagonalTorusHom Fq N mw.left) * weylPermHom Fq N w := by group
        _ = weylPermHom Fq N w⁻¹ * p.1 * (weylPermHom Fq N w⁻¹)⁻¹ := by
              rw [hp_comm, map_inv, inv_inv]
    have hact :
        groupCohomology.map φ (A := Rep.trivial k (Fin N → Fqˣ) k)
            (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d ≫
          groupCohomology.map (normalizerConjHom Psub n)
            (A := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d =
        groupCohomology.map (torusWeylHom Fq N w⁻¹) (A := Rep.trivial k (Fin N → Fqˣ) k)
            (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) d ≫
          groupCohomology.map φ (A := Rep.trivial k (Fin N → Fqˣ) k)
            (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d := by
      exact (groupCohomology.map_comp φ (normalizerConjHom Psub n)
          (A := Rep.trivial k (Fin N → Fqˣ) k)
          (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
          (C := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩)
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d).symm.trans
        ((groupCohomology.map_congr hconj_eq (LinearMap.ext fun _ ↦ rfl) d).trans
          (groupCohomology.map_comp (torusWeylHom Fq N w⁻¹) φ
            (A := Rep.trivial k (Fin N → Fqˣ) k) (B := Rep.trivial k (Fin N → Fqˣ) k)
            (C := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (𝟙 (Rep.trivial k (Fin N → Fqˣ) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d))
    exact (ConcreteCategory.congr_hom hact η).trans (congrArg _ (hη w⁻¹))
  let ξP_st : stableSubmodule Psub (Rep.trivial k (GL (Fin N) Fq) k) d :=
    ⟨ξP, mem_stableSubmodule_iff.mpr hξP_stable⟩
  let eqP := equivStableOfIsUnitIndex Psub hP_unit (Rep.trivial k (GL (Fin N) Fq) k) d
  let x : groupCohomology (Rep.trivial k (GL (Fin N) Fq) k) d := eqP.symm ξP_st
  refine ⟨x, ?_⟩
  have hxP : groupCohomology.map Psub.subtype
      (𝟙 (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))) d x = ξP := by
    have h := congrArg Subtype.val (eqP.apply_symm_apply ξP_st)
    rwa [coe_equivStableOfIsUnitIndex_apply] at h
  let η' := groupCohomology.map (diagonalTorusHom Fq N) (A := Rep.trivial k (GL (Fin N) Fq) k)
    (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 _) d x
  change η' = η
  let isoT := groupCohomology.mapIso (A := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
    (B := Rep.trivial k (Fin N → Fqˣ) k) eT (LinearEquiv.refl k k) (fun _ ↦ rfl) d
  have hiso_inj : Function.Injective (groupCohomology.map eT.symm.toMonoidHom
      (A := Rep.trivial k (Fin N → Fqˣ) k)
      (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d) := by
    have heqT : isoT.hom = groupCohomology.map eT.symm.toMonoidHom
        (A := Rep.trivial k (Fin N → Fqˣ) k)
        (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d :=
      groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
    rw [← heqT]; exact isoT.toLinearEquiv.injective
  apply hiso_inj; apply hres_TP_bij.1
  let isoP := groupCohomology.mapIso
    (A := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
    (B := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
    eP_in_T (LinearEquiv.refl k k) (fun _ ↦ rfl) d
  apply isoP.toLinearEquiv.injective
  have hhomP : isoP.hom = groupCohomology.map eP_in_T.symm.toMonoidHom
      (A := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
      (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
      (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d :=
    groupCohomology.map_congr rfl (LinearMap.ext fun _ ↦ rfl) d
  have hL : isoP.hom (groupCohomology.map P_in_T.subtype
      (𝟙 (Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))) d
      (groupCohomology.map eT.symm.toMonoidHom (A := Rep.trivial k (Fin N → Fqˣ) k)
        (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d η')) =
      groupCohomology.map Psub.subtype
        (𝟙 (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))) d x := by
    have hL_hom :
        groupCohomology.map (diagonalTorusHom Fq N) (A := Rep.trivial k (GL (Fin N) Fq) k)
            (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) d ≫
          groupCohomology.map eT.symm.toMonoidHom (A := Rep.trivial k (Fin N → Fqˣ) k)
            (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d ≫
          groupCohomology.map P_in_T.subtype
            (𝟙 (Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))))
            d ≫
          groupCohomology.map eP_in_T.symm.toMonoidHom
            (A := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
            (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d =
        groupCohomology.map Psub.subtype
          (𝟙 (Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))) d := by
      let ψ₁ : Rep.res ((diagonalTorusHom Fq N).comp eT.symm.toMonoidHom)
          (Rep.trivial k (GL (Fin N) Fq) k) ⟶
          Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k) :=
        (Rep.resFunctor eT.symm.toMonoidHom).map (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) ≫
          Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩
      let ψ₂ : Rep.res (((diagonalTorusHom Fq N).comp eT.symm.toMonoidHom).comp P_in_T.subtype)
          (Rep.trivial k (GL (Fin N) Fq) k) ⟶
          Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)) :=
        (Rep.resFunctor P_in_T.subtype).map ψ₁ ≫ 𝟙 _
      have hc1 := groupCohomology.map_comp (diagonalTorusHom Fq N) eT.symm.toMonoidHom
        (A := Rep.trivial k (GL (Fin N) Fq) k) (B := Rep.trivial k (Fin N → Fqˣ) k)
        (C := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d
      have hc2 := groupCohomology.map_comp ((diagonalTorusHom Fq N).comp eT.symm.toMonoidHom)
        P_in_T.subtype (A := Rep.trivial k (GL (Fin N) Fq) k)
        (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        (C := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
        ψ₁ (𝟙 _) d
      have hc3 := groupCohomology.map_comp
        (((diagonalTorusHom Fq N).comp eT.symm.toMonoidHom).comp P_in_T.subtype)
        eP_in_T.symm.toMonoidHom (A := Rep.trivial k (GL (Fin N) Fq) k)
        (B := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
        (C := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        ψ₂ (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hc1.symm).trans hc2.symm))).trans (hc3.symm.trans ?_))
      have hhom : (((diagonalTorusHom Fq N).comp eT.symm.toMonoidHom).comp P_in_T.subtype).comp
          eP_in_T.symm.toMonoidHom = Psub.subtype :=
        MonoidHom.ext fun p ↦ congrArg Subtype.val (eT.apply_symm_apply ⟨p.1, hPT p.2⟩)
      exact groupCohomology.map_congr hhom (LinearMap.ext fun _ ↦ rfl) d
    rw [hhomP]; exact ConcreteCategory.congr_hom hL_hom x
  have hR : isoP.hom (groupCohomology.map P_in_T.subtype
      (𝟙 (Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))) d
      (groupCohomology.map eT.symm.toMonoidHom (A := Rep.trivial k (Fin N → Fqˣ) k)
        (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
        (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d η)) = ξP := by
    have hR_hom :
        groupCohomology.map eT.symm.toMonoidHom (A := Rep.trivial k (Fin N → Fqˣ) k)
            (B := Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d ≫
          groupCohomology.map P_in_T.subtype
            (𝟙 (Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k))))
            d ≫
          groupCohomology.map eP_in_T.symm.toMonoidHom
            (A := Rep.res P_in_T.subtype (Rep.res Tsub.subtype (Rep.trivial k (GL (Fin N) Fq) k)))
            (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
            (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d =
        groupCohomology.map φ (A := Rep.trivial k (Fin N → Fqˣ) k)
          (B := Rep.res Psub.subtype (Rep.trivial k (GL (Fin N) Fq) k))
          (Rep.ofHom ⟨LinearMap.id, fun _ ↦ rfl⟩) d := by
      rw [← Category.assoc, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
      exact groupCohomology.map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext fun _ ↦ rfl) d
    rw [hhomP]; exact ConcreteCategory.congr_hom hR_hom η
  exact hL.trans (hxP.trans hR.symm)

/-- **Swan–Quillen Torus Detection (`N < r`)**: for an odd prime `r ∣ |Fq| - 1`, `N < r`, and any
commutative ring `k` in which integers coprime to `r` are units (e.g. `k = ZMod (r ^ m)`),
restriction along `diagonalTorusHom Fq N` induces a `k`-linear isomorphism
`H^d(GL_N(Fq), k) ≃ₗ[k] H^d(T_N(Fq), k)^{S_N}` (`\label{thm:sct-gms-torus-detection}`). -/
def glTorusDetectionEquiv {k Fq : Type} [CommRing k] [Field Fq] [Fintype Fq]
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hdvd : r ∣ Fintype.card Fq - 1)
    (hunit : ∀ m : ℕ, Nat.Coprime r m → IsUnit (m : k))
    (N : ℕ) (hNr : N < r) (d : ℕ) :
    groupCohomology (Rep.trivial k (GL (Fin N) Fq) k) d ≃ₗ[k]
      weylInvariantGroupCohomology k Fq k N d :=
  let f : groupCohomology (Rep.trivial k (GL (Fin N) Fq) k) d →ₗ[k]
      weylInvariantGroupCohomology k Fq k N d :=
    (groupCohomology.map (diagonalTorusHom Fq N) (A := Rep.trivial k (GL (Fin N) Fq) k)
      (B := Rep.trivial k (Fin N → Fqˣ) k)
      (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) d).hom.codRestrict
      (weylInvariantGroupCohomology k Fq k N d)
      (mem_weylInvariantGroupCohomology_of_res k Fq k N d)
  LinearEquiv.ofBijective f
    ⟨fun _ _ h ↦ glTorusDetection_injective hr2 hdvd hunit N hNr d (congrArg Subtype.val h),
     fun ⟨η, hη⟩ ↦ (glTorusDetection_surjective hr2 hdvd hunit N hNr d η hη).imp
       fun _ hx ↦ Subtype.ext hx⟩

/-- Forward evaluation of `glTorusDetectionEquiv` equals restriction along `diagonalTorusHom Fq N`
(`\label{thm:sct-gms-torus-detection}`). -/
@[simp] theorem coe_glTorusDetectionEquiv_apply {k Fq : Type} [CommRing k] [Field Fq] [Fintype Fq]
    {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) (hdvd : r ∣ Fintype.card Fq - 1)
    (hunit : ∀ m : ℕ, Nat.Coprime r m → IsUnit (m : k))
    (N : ℕ) (hNr : N < r) (d : ℕ) (x : groupCohomology (Rep.trivial k (GL (Fin N) Fq) k) d) :
    (glTorusDetectionEquiv hr2 hdvd hunit N hNr d x :
        groupCohomology (Rep.trivial k (Fin N → Fqˣ) k) d) =
      groupCohomology.map (diagonalTorusHom Fq N) (A := Rep.trivial k (GL (Fin N) Fq) k)
        (B := Rep.trivial k (Fin N → Fqˣ) k) (𝟙 (Rep.trivial k (Fin N → Fqˣ) k)) d x := by
  simp [glTorusDetectionEquiv]; rfl

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.GlMonomialSylow
