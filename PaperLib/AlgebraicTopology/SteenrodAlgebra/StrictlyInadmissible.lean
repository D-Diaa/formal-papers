/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.AdmissibleMonomial

/-!
# Strictly Inadmissible Binary Matrices and Kameko's Block Inadmissibility Theorem

This module develops binary `s × k` dyadic matrices and their associated monomials, strictly
inadmissible matrices and the block submatrix relation `Δ ▷ x`, Kameko's block inadmissibility
theorem (`Δ ▷ x` implies `x` inadmissible), and the two-row strict inadmissibility criteria and
`τ`-sequence persistence laws for admissible monomials. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AlgebraicTopology.IsBinaryMatrix`, `AlgebraicTopology.monomialOfMatrix`: binary `s × k`
  dyadic matrices and their associated exponent vectors `x(M)`.
* `AlgebraicTopology.IsStrictlyInadmissibleMatrix`, `AlgebraicTopology.IsBlockSubmatrix`:
  strictly inadmissible binary matrices and the block submatrix relation `Δ ▷ x`.

## Main results

* `AlgebraicTopology.monomialOfMatrix_apply`, `AlgebraicTopology.monomialBit_monomialOfMatrix`,
  `AlgebraicTopology.monomialTau_monomialOfMatrix`: entry, dyadic-bit, and row-weight formulas
  for `monomialOfMatrix`.
* `AlgebraicTopology.isStrictlyInadmissibleMatrix_of_mod_tauLt`: modulo-`ℒ_k` criterion for
  strict inadmissibility.
* `AlgebraicTopology.isInadmissibleMonomial_mul_sq`,
  `AlgebraicTopology.kameko_block_inadmissible`: upward dyadic shift and Kameko's block
  inadmissibility theorem (`Δ ▷ x` implies `x` inadmissible).
* `AlgebraicTopology.strictlyInadmissible_two_rows_zero_pos`,
  `AlgebraicTopology.strictlyInadmissible_two_rows_lt_full`: two-row strict inadmissibility
  criteria.
* `AlgebraicTopology.admissible_monomialTau_eq_zero_of_lt`,
  `AlgebraicTopology.admissible_monomialTau_lt_card_of_lt`: row-weight persistence bounds for
  admissible monomials.

## References

* G. Walker and R. M. W. Wood, *Polynomials and the mod 2 Steenrod Algebra*, Vol. 1, Cambridge
  University Press, 2017, `doi:10.1017/9781108333368`, ISBN 978-1-108-33336-8.

## Tags

Steenrod algebra, hit problem, Kameko order, strictly inadmissible matrix, admissible monomial
-/

public section

namespace AlgebraicTopology

section StrictlyInadmissibleAndKameko

private lemma finsupp_degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ j : σ, d j := by
  rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one d, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp

private lemma mem_support_monomial_eq {σ R : Type*} [CommSemiring R] {d m : σ →₀ ℕ} {c : R}
    (hm : m ∈ (MvPolynomial.monomial d c).support) : m = d :=
  Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)

private lemma mvPoly_sq_eq_sum_support {σ : Type*} (P : MvPolynomial σ (ZMod 2)) :
    P ^ 2 = ∑ q ∈ P.support, MvPolynomial.monomial (q + q) (P.coeff q ^ 2) := by
  classical
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [sum_pow_char 2]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [sq, sq, MvPolynomial.monomial_mul_monomial]

private lemma monomialTau_eq_card_of_bit {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : σ →₀ ℕ} {i : ℕ} {S : Finset σ}
    (hbit : ∀ j : σ, monomialBit d i j = if j ∈ S then 1 else 0) :
    monomialTau d i = S.card := by
  simp_rw [monomialTau_def, hbit, Finset.sum_boole, Nat.cast_id,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma monomialTau_zero_add_double {k : ℕ} {u : Fin k →₀ ℕ}
    (hu : ∀ j : Fin k, u j ≤ 1) (q : Fin k →₀ ℕ) :
    monomialTau (u + (q + q)) 0 = u.support.card := by
  refine monomialTau_eq_card_of_bit fun j ↦ ?_
  rw [monomialBit_zero_eq_mod_two, Finsupp.add_apply]
  have := hu j
  by_cases huj : u j = 0 <;> simp [huj] <;> omega

private lemma monomial_one_eq_prod_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    MvPolynomial.monomial d (1 : ZMod 2) =
      ∏ i : σ, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- Predicate that `M : Matrix (Fin s) (Fin k) ℕ` has entries in `{0, 1}`. -/
@[expose] def IsBinaryMatrix {s k : ℕ} (M : Matrix (Fin s) (Fin k) ℕ) : Prop :=
  ∀ (i : Fin s) (j : Fin k), M i j = 0 ∨ M i j = 1

/-- Monomial `x(M) : Fin k →₀ ℕ` associated with an `s × k` matrix `M`, with `j`-th exponent
`∑ i : Fin s, 2 ^ i.1 * M i j`. -/
@[expose] noncomputable def monomialOfMatrix {s k : ℕ} (M : Matrix (Fin s) (Fin k) ℕ) :
    Fin k →₀ ℕ :=
  ∑ j : Fin k, Finsupp.single j (∑ i : Fin s, 2 ^ i.1 * M i j)

/-- Evaluation of `monomialOfMatrix M` at `j : Fin k`. -/
@[simp, grind =]
theorem monomialOfMatrix_apply {s k : ℕ} (M : Matrix (Fin s) (Fin k) ℕ) (j : Fin k) :
    monomialOfMatrix M j = ∑ i : Fin s, 2 ^ i.1 * M i j := by
  simp only [monomialOfMatrix, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma sum_two_pow_binary_lt_and_testBit :
    ∀ {s : ℕ} (f : Fin s → ℕ), (∀ i : Fin s, f i = 0 ∨ f i = 1) →
      (∑ i : Fin s, 2 ^ i.1 * f i) < 2 ^ s ∧
      ∀ r : ℕ, (∑ i : Fin s, 2 ^ i.1 * f i).testBit r =
        if h : r < s then decide (f ⟨r, h⟩ = 1) else false
  | 0, _, _ => ⟨by simp, fun _ ↦ by simp⟩
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    obtain ⟨hlt', htb'⟩ := sum_two_pow_binary_lt_and_testBit (fun i : Fin s ↦ f i.succ)
      (fun i ↦ hf i.succ)
    have htail : (∑ i : Fin s, 2 ^ (i.succ).1 * f i.succ) =
        2 * ∑ i : Fin s, 2 ^ i.1 * f i.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change 2 ^ (i.1 + 1) * f i.succ = 2 * (2 ^ i.1 * f i.succ)
      ring
    rw [Fin.val_zero, pow_zero, one_mul, htail]
    have hf0 : f 0 ≤ 1 := by rcases hf 0 with h | h <;> omega
    refine ⟨by rw [pow_succ']; omega, fun r ↦ ?_⟩
    rcases r with _ | r'
    · rw [Nat.testBit_zero, dite_eq_left (Nat.zero_lt_succ s)]
      rcases hf 0 with h | h <;> simp [h, show Fin.mk 0 (Nat.zero_lt_succ s) = 0 from rfl]
    · rw [Nat.testBit_succ]
      have hdiv : (f 0 + 2 * ∑ i : Fin s, 2 ^ i.1 * f i.succ) / 2 =
          ∑ i : Fin s, 2 ^ i.1 * f i.succ := by omega
      rw [hdiv, htb' r']
      by_cases hr' : r' < s
      · rw [dite_eq_left hr', dite_eq_left (Nat.succ_lt_succ hr')]
        rfl
      · rw [dite_eq_right hr', dite_eq_right (by omega)]

/-- Dyadic bit entries of `monomialOfMatrix M` for a binary matrix `M`: equals `M ⟨r, hr⟩ j` for
`r < s` and `0` for `r ≥ s`. -/
theorem monomialBit_monomialOfMatrix {s k : ℕ} {M : Matrix (Fin s) (Fin k) ℕ}
    (hM : IsBinaryMatrix M) (r : ℕ) (j : Fin k) :
    monomialBit (monomialOfMatrix M) r j = if hr : r < s then M ⟨r, hr⟩ j else 0 := by
  rw [monomialBit_def, monomialOfMatrix_apply,
    (sum_two_pow_binary_lt_and_testBit (fun i ↦ M i j) (fun i ↦ hM i j)).2 r]
  by_cases hr : r < s
  · rw [dite_eq_left hr, dite_eq_left hr]
    rcases hM ⟨r, hr⟩ j with h | h <;> simp [h]
  · simp [hr]

/-- Row-weight sequence `monomialTau (monomialOfMatrix M)` for a binary matrix `M`. -/
theorem monomialTau_monomialOfMatrix {s k : ℕ} {M : Matrix (Fin s) (Fin k) ℕ}
    (hM : IsBinaryMatrix M) (r : ℕ) :
    monomialTau (monomialOfMatrix M) r = if hr : r < s then ∑ j : Fin k, M ⟨r, hr⟩ j else 0 := by
  rw [monomialTau_def]
  by_cases hr : r < s
  · rw [dite_eq_left hr]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [monomialBit_monomialOfMatrix hM, dite_eq_left hr]
  · rw [dite_eq_right hr]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [monomialBit_monomialOfMatrix hM, dite_eq_right hr]

/-- An `s × k` matrix `M` is *strictly inadmissible* if `M` is binary and `monomial (x(M)) 1`
equals `P + ∑_{0 < i < 2^s} Sq^i(Z_i)` with every monomial in `P` strictly smaller than `x(M)`. -/
@[expose] def IsStrictlyInadmissibleMatrix {s k : ℕ} (M : Matrix (Fin s) (Fin k) ℕ) : Prop :=
  IsBinaryMatrix M ∧
  ∃ (P : MvPolynomial (Fin k) (ZMod 2)) (Z : ℕ → MvPolynomial (Fin k) (ZMod 2)),
    (∀ y ∈ P.support, kamekoMonomialLT y (monomialOfMatrix M)) ∧
    MvPolynomial.monomial (monomialOfMatrix M) 1 =
      P + ∑ i ∈ Finset.Ioo 0 (2 ^ s), mvSteenrodSq i (Z i)

/-- Block submatrix relation `M ▷ x`: `M` appears as `s` consecutive dyadic rows of `x` starting
at row offset `r`. -/
@[expose] def IsBlockSubmatrix {s k : ℕ} (M : Matrix (Fin s) (Fin k) ℕ) (x : Fin k →₀ ℕ) :
    Prop :=
  ∃ r : ℕ, ∀ (i : Fin s) (j : Fin k), M i j = monomialBit x (r + i.1) j

/-- Modulo-`ℒ_k` criterion for strict inadmissibility: if the remainder lies in
`tauLtSubmodule k x.degree (monomialTau x)`, then `M` is strictly inadmissible. -/
theorem isStrictlyInadmissibleMatrix_of_mod_tauLt {s k : ℕ} {M : Matrix (Fin s) (Fin k) ℕ}
    (hM : IsBinaryMatrix M) {P : MvPolynomial (Fin k) (ZMod 2)}
    {Z : ℕ → MvPolynomial (Fin k) (ZMod 2)}
    (hPlt : ∀ y ∈ P.support, kamekoMonomialLT y (monomialOfMatrix M))
    (hmod : MvPolynomial.monomial (monomialOfMatrix M) 1 -
      (P + ∑ i ∈ Finset.Ioo 0 (2 ^ s), mvSteenrodSq i (Z i)) ∈
        tauLtSubmodule k (monomialOfMatrix M).degree (monomialTau (monomialOfMatrix M))) :
    IsStrictlyInadmissibleMatrix M := by
  let x := monomialOfMatrix M
  let R := MvPolynomial.monomial x 1 - (P + ∑ i ∈ Finset.Ioo 0 (2 ^ s), mvSteenrodSq i (Z i))
  refine ⟨hM, P + R, Z, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hy) with hyP | hyR
    · exact hPlt y hyP
    · exact Or.inl (tauLtSubmodule_support_lt hmod y hyR).2
  · have hcancel : ∀ a b c : MvPolynomial (Fin k) (ZMod 2), a = (b + (a + (b + c))) + c := by
      intro a b c
      rw [← add_assoc b a, add_comm b a, add_assoc a b, ← add_assoc b b,
        CharTwo.add_self_eq_zero, zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    dsimp only [R, x]
    rw [CharTwo.sub_eq_add]
    exact hcancel _ _ _

private lemma mvSteenrodSq_pow_two_pow_eq_zero {σ : Type*} :
    ∀ {s b : ℕ}, 0 < b → b < 2 ^ s → ∀ Q : MvPolynomial σ (ZMod 2),
      mvSteenrodSq b (Q ^ (2 ^ s)) = 0
  | 0, b, hb0, hb1, _ => by simp at hb1; omega
  | s + 1, b, hb0, hb1, Q => by
    have hpow : Q ^ (2 ^ (s + 1)) = (Q ^ (2 ^ s)) ^ 2 := by rw [pow_succ, pow_mul]
    rw [hpow, mvSteenrodSq_sq]
    split_ifs with heven
    · rw [mvSteenrodSq_pow_two_pow_eq_zero (s := s) (b := b / 2) (by omega)
        (by rw [pow_succ'] at hb1; omega), zero_pow (by decide)]
    · rfl

private lemma testBit_add_two_pow_mul (a b s r : ℕ) (ha : a < 2 ^ s) :
    (a + 2 ^ s * b).testBit r = if r < s then a.testBit r else b.testBit (r - s) := by
  induction s generalizing a r with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp
  | succ s ih =>
    rcases r with _ | r'
    · rw [ite_eq_left (Nat.zero_lt_succ s), Nat.testBit_zero, Nat.testBit_zero]
      have : (a + 2 ^ (s + 1) * b) % 2 = a % 2 := by
        rw [pow_succ', mul_assoc]; omega
      rw [this]
    · rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (a + 2 ^ (s + 1) * b) / 2 = a / 2 + 2 ^ s * b := by
        rw [pow_succ', mul_assoc]; omega
      rw [hdiv, ih (a / 2) r' (by rw [pow_succ'] at ha; omega)]
      by_cases hr' : r' < s
      · rw [ite_eq_left hr', ite_eq_left (Nat.succ_lt_succ hr')]
      · rw [ite_eq_right hr', ite_eq_right (by omega), Nat.succ_sub_succ]

private lemma prod_X_eq_monomial_sum_single {σ : Type*} (T : Finset σ) :
    (∏ j ∈ T, (MvPolynomial.X j : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (∑ j ∈ T, Finsupp.single j 1) 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T' hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma sum_single_le_one {k : ℕ} (T : Finset (Fin k)) (j : Fin k) :
    (∑ j' ∈ T, Finsupp.single j' 1) j ≤ 1 := by
  simp only [Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq']
  split_ifs <;> omega

/-- Upward dyadic shift of inadmissibility: if `y : Fin k →₀ ℕ` is inadmissible and `u` has
exponents in `{0, 1}`, then `u + (y + y)` is inadmissible. -/
theorem isInadmissibleMonomial_mul_sq {k : ℕ} {u y : Fin k →₀ ℕ}
    (hu : ∀ j : Fin k, u j ≤ 1) (hy : IsInadmissibleMonomial y) :
    IsInadmissibleMonomial (u + (y + y)) := by
  classical
  -- Step 1: Write `y` homogeneously modulo hit terms and compute `x^u = ∏_{j ∈ S} X_j`.
  let e := y.degree
  obtain ⟨P, hPhom, hPlt, hPhit⟩ := isInadmissibleMonomial_iff_homogeneous.mp hy
  have hdiff_hom : MvPolynomial.monomial y 1 - P ∈
      MvPolynomial.homogeneousSubmodule (Fin k) (ZMod 2) e :=
    Submodule.sub_mem _ ((MvPolynomial.mem_homogeneousSubmodule e _).mpr
      (MvPolynomial.isHomogeneous_monomial _ rfl)) hPhom
  obtain ⟨Z, _, hZeq⟩ := (mem_mvHitSubmodule_homogeneous_iff_sum_Icc hdiff_hom).mp hPhit
  let S : Finset (Fin k) := u.support
  have hu_prod : MvPolynomial.monomial u (1 : ZMod 2) = ∏ j ∈ S, MvPolynomial.X j := by
    rw [monomial_one_eq_prod_univ]
    have hsub : (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin k) (ZMod 2))) =
        ∏ j ∈ S, MvPolynomial.X j ^ u j :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne := Finsupp.mem_support_iff.mp hj
        have huj1 : u j = 1 := by have := hu j; omega
        rw [huj1, pow_one]
    rw [hsub]
    refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  have hScard_tau : monomialTau (u + (y + y)) 0 = S.card :=
    monomialTau_zero_add_double hu y
  -- Step 2: For each `t ∈ [1, e/2]`, absorb `x^u * (Sq^t Z_t)^2` into `mvHitSubmodule`
  -- modulo a remainder `R t` whose terms have strictly smaller `τ₀`-weight than `S.card`.
  have hterm : ∀ t ∈ Finset.Icc 1 (e / 2), ∃ Rt : MvPolynomial (Fin k) (ZMod 2),
      (∀ m ∈ Rt.support, kamekoMonomialLT m (u + (y + y))) ∧
      (∏ j ∈ S, MvPolynomial.X j) * (mvSteenrodSq t (Z t)) ^ 2 - Rt ∈
        mvHitSubmodule (Fin k) := by
    intro t ht
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    let Rt := ∑ r ∈ Finset.range (2 * t),
      mvSteenrodSq (r + 1) (∏ j ∈ S, MvPolynomial.X j) *
        mvSteenrodSq (2 * t - (r + 1)) ((Z t) ^ 2)
    refine ⟨Rt, fun m hm ↦ ?_, ?_⟩
    · obtain ⟨r, hr, hmr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      by_cases hpar : (r + 1) % 2 = 0
      · obtain ⟨a, ha⟩ : ∃ a, r + 1 = 2 * a := ⟨(r + 1) / 2, by omega⟩
        have ha1 : 1 ≤ a := by omega
        have hsub : 2 * t - (r + 1) = 2 * (t - a) := by omega
        rw [hsub, ha, mvSteenrodSq_two_mul_sq] at hmr
        let W := mvSteenrodSq (t - a) (Z t)
        have hspan_lt : ∀ Q ∈ Submodule.span (ZMod 2)
            {P' : MvPolynomial (Fin k) (ZMod 2) | ∃ B : Finset (Fin k), B ⊆ S ∧ B.card = 2 * a ∧
              P' = (∏ j ∈ S \ B, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) ^ 2},
            ∀ m' ∈ (Q * W ^ 2).support, monomialTau m' 0 < S.card := by
          intro Q hQ
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
          · rintro _ ⟨B, hBS, hBcard, rfl⟩ m' hm'
            have hrew : ((∏ j ∈ S \ B, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) ^ 2) *
                W ^ 2 = (∏ j ∈ S \ B, MvPolynomial.X j) * ((∏ j ∈ B, MvPolynomial.X j) * W) ^ 2 :=
              by ring
            rw [hrew] at hm'
            let V := (∏ j ∈ B, MvPolynomial.X j) * W
            rw [prod_X_eq_monomial_sum_single (S \ B), mvPoly_sq_eq_sum_support V,
              Finset.mul_sum] at hm'
            obtain ⟨q, _, hmq⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm')
            rw [MvPolynomial.monomial_mul_monomial, one_mul] at hmq
            obtain rfl := mem_support_monomial_eq hmq
            have htau_m' : monomialTau ((∑ j ∈ S \ B, Finsupp.single j 1) + (q + q)) 0 =
                (S \ B).card := by
              rw [monomialTau_zero_add_double (sum_single_le_one (S \ B)) q]
              have hsupp : (∑ j ∈ S \ B, Finsupp.single j 1).support = S \ B := by
                ext j
                simp only [Finsupp.mem_support_iff, Finset.sum_apply', Finsupp.single_apply,
                  Finset.sum_ite_eq']
                split_ifs with hj <;> simp [hj]
              rw [hsupp]
            have hBS_le : 2 * a ≤ S.card := hBcard ▸ Finset.card_le_card hBS
            rw [htau_m', Finset.card_sdiff_of_subset hBS, hBcard]
            omega
          · simp
          · intro Q1 Q2 _ _ h1 h2 m' hm'
            rw [add_mul] at hm'
            rcases Finset.mem_union.mp (MvPolynomial.support_add hm') with h | h
            · exact h1 m' h
            · exact h2 m' h
          · intro c Q1 _ h1 m' hm'
            rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl
            · simp at hm'
            · rw [one_smul] at hm'
              exact h1 m' hm'
        have hlt0 := hspan_lt _ (mvSteenrodSq_prod_X_mem_span S (2 * a)) m hmr
        exact Or.inl (natSeqLexLT_zero_succ_iff.mpr (Or.inl (hScard_tau.symm ▸ hlt0)))
      · have hr_lt : r < 2 * t := Finset.mem_range.mp hr
        rw [mvSteenrodSq_sq, ite_eq_right (by omega), mul_zero] at hmr
        simp at hmr
    · have htot : mvSteenrodSq (2 * t) ((∏ j ∈ S, MvPolynomial.X j) * (Z t) ^ 2) ∈
          mvHitSubmodule (Fin k) := mvSteenrodSq_mem_mvHitSubmodule (by omega) _
      rw [mvSteenrodSq_mul, Finset.sum_range_succ', Nat.sub_zero, mvSteenrodSq_zero_apply,
        mvSteenrodSq_two_mul_sq] at htot
      rwa [CharTwo.sub_eq_add, add_comm]
  -- Step 3: Assemble `P_up = x^u * P^2 + ∑ R_t` and verify strict order and hitness.
  choose R hRlt hRhit using fun t : {t // t ∈ Finset.Icc 1 (e / 2)} ↦ hterm t.1 t.2
  let P_up := MvPolynomial.monomial u 1 * P ^ 2 + ∑ t : {t // t ∈ Finset.Icc 1 (e / 2)}, R t
  refine ⟨P_up, fun m hm ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm1 | hm2
    · rw [mvPoly_sq_eq_sum_support P, Finset.mul_sum] at hm1
      obtain ⟨q, hqP, hmq⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm1)
      rw [MvPolynomial.monomial_mul_monomial, one_mul] at hmq
      obtain rfl := mem_support_monomial_eq hmq
      have htau0_eq : monomialTau (u + (q + q)) 0 = monomialTau (u + (y + y)) 0 := by
        rw [monomialTau_zero_add_double hu q, monomialTau_zero_add_double hu y]
      have hhalf_q : (u + (q + q)).mapRange (· / 2) (by simp) = q := by
        ext j; simp only [Finsupp.mapRange_apply, Finsupp.add_apply]; have := hu j; omega
      have hhalf_y : (u + (y + y)).mapRange (· / 2) (by simp) = y := by
        ext j; simp only [Finsupp.mapRange_apply, Finsupp.add_apply]; have := hu j; omega
      rcases hPlt q hqP with htau_lt | ⟨htau_eq, j0, hj0, hlt_j0⟩
      · refine Or.inl (natSeqLexLT_zero_succ_iff.mpr (Or.inr ⟨htau0_eq, ?_⟩))
        simpa only [monomialTau_succ, hhalf_q, hhalf_y] using htau_lt
      · refine Or.inr ⟨funext fun i ↦ ?_, j0, fun i hi ↦ ?_, ?_⟩
        · rcases i with _ | i'
          · exact htau0_eq
          · rw [monomialTau_succ, monomialTau_succ, hhalf_q, hhalf_y, htau_eq]
        · simp only [monomialSigma_def, Finsupp.add_apply]
          have := hj0 i hi; rw [monomialSigma_def, monomialSigma_def] at this; omega
        · simp only [monomialSigma_def, Finsupp.add_apply]
          rw [monomialSigma_def, monomialSigma_def] at hlt_j0; omega
    · obtain ⟨t, _, hmt⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm2)
      exact hRlt t m hmt
  · have hid : MvPolynomial.monomial (u + (y + y)) (1 : ZMod 2) - P_up =
        ∑ t : {t // t ∈ Finset.Icc 1 (e / 2)},
          ((∏ j ∈ S, MvPolynomial.X j) * (mvSteenrodSq t.1 (Z t.1)) ^ 2 - R t) := by
      have hlhs : MvPolynomial.monomial (u + (y + y)) (1 : ZMod 2) +
          MvPolynomial.monomial u 1 * P ^ 2 =
          (∏ j ∈ S, MvPolynomial.X j) * (MvPolynomial.monomial y 1 - P) ^ 2 := by
        rw [← hu_prod, CharTwo.sub_eq_add, CharTwo.add_sq, mul_add,
          sq (MvPolynomial.monomial y 1), MvPolynomial.monomial_mul_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
      have hsq_sum : (∑ t ∈ Finset.Icc 1 (e / 2), mvSteenrodSq t (Z t)) ^ 2 =
          ∑ t ∈ Finset.Icc 1 (e / 2), (mvSteenrodSq t (Z t)) ^ 2 :=
        sum_pow_char 2 (Finset.Icc 1 (e / 2)) fun t ↦ mvSteenrodSq t (Z t)
      dsimp only [P_up]
      simp only [CharTwo.sub_eq_add]
      rw [← add_assoc, hlhs, hZeq, hsq_sum, Finset.mul_sum, ← Finset.sum_attach,
        Finset.sum_add_distrib]
      change _ = _ + ∑ x ∈ (Finset.Icc 1 (e / 2)).attach, R x
      rw [Finset.univ_eq_attach]
    rw [hid]
    exact Submodule.sum_mem _ fun t _ ↦ hRhit t

/-- **Kameko's Block Inadmissibility Theorem**: if `M` is a strictly inadmissible `s × k` matrix
and `IsBlockSubmatrix M x` (`M ▷ x`), then `x` is inadmissible. -/
theorem kameko_block_inadmissible {s k : ℕ} {M : Matrix (Fin s) (Fin k) ℕ} {x : Fin k →₀ ℕ}
    (hM : IsStrictlyInadmissibleMatrix M) (hblock : IsBlockSubmatrix M x) :
    IsInadmissibleMonomial x := by
  classical
  rcases hblock with ⟨r, hr⟩
  induction r generalizing x with
  | zero =>
    -- Step 1: Decompose `x = w + 2^s • v` and take the degree-`w.degree` component.
    rcases hM with ⟨hMbin, P, Z, hPlt, hMeq⟩
    let w := monomialOfMatrix M
    have hw_lt : ∀ j : Fin k, w j < 2 ^ s := fun j ↦ by
      dsimp [w]
      rw [monomialOfMatrix_apply]
      exact (sum_two_pow_binary_lt_and_testBit (fun i ↦ M i j) (fun i ↦ hMbin i j)).1
    let v : Fin k →₀ ℕ := x.mapRange (· / 2 ^ s) (by simp)
    have hx_decomp : x = w + (2 ^ s) • v := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, v, Finsupp.mapRange_apply]
      have hw_mod : w j = x j % 2 ^ s := by
        apply Nat.eq_of_testBit_eq
        intro i
        have h1 : (w j).testBit i = decide (monomialBit w i j = 1) := by
          rw [monomialBit_def]; cases (w j).testBit i <;> rfl
        rw [h1, monomialBit_monomialOfMatrix hMbin, Nat.testBit_mod_two_pow]
        by_cases his : i < s
        · rw [dite_eq_left his, hr ⟨i, his⟩ j, zero_add, monomialBit_def]
          simp only [his, decide_true, Bool.true_and]
          cases (x j).testBit i <;> rfl
        · simp [his]
      rw [hw_mod]
      exact (Nat.mod_add_div (x j) (2 ^ s)).symm
    let P₀ := MvPolynomial.homogeneousComponent w.degree P
    let Z₀ : ℕ → MvPolynomial (Fin k) (ZMod 2) := fun i ↦
      if i ≤ w.degree then MvPolynomial.homogeneousComponent (w.degree - i) (Z i) else 0
    have hMeq₀ : MvPolynomial.monomial w 1 =
        P₀ + ∑ i ∈ Finset.Ioo 0 (2 ^ s), mvSteenrodSq i (Z₀ i) := by
      have hc := congrArg (MvPolynomial.homogeneousComponent w.degree) hMeq
      change MvPolynomial.homogeneousComponent w.degree (MvPolynomial.monomial w (1 : ZMod 2)) = _
        at hc
      have hwc : MvPolynomial.homogeneousComponent w.degree
          (MvPolynomial.monomial w (1 : ZMod 2)) = MvPolynomial.monomial w 1 := by
        simpa using MvPolynomial.homogeneousComponent_of_mem (m := w.degree)
          ((MvPolynomial.mem_homogeneousSubmodule w.degree _).mpr
            (MvPolynomial.isHomogeneous_monomial _ rfl))
      rw [hwc, map_add, map_sum] at hc
      refine hc.trans (congrArg (P₀ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
      rw [homogeneousComponent_mvSteenrodSq]
      dsimp only [Z₀]
      split_ifs <;> simp
    let V : MvPolynomial (Fin k) (ZMod 2) := (MvPolynomial.monomial v 1) ^ (2 ^ s)
    have hVmon : V = MvPolynomial.monomial ((2 ^ s) • v) 1 := by
      dsimp only [V]
      clear_value v
      induction (2 ^ s) with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ihm, MvPolynomial.monomial_mul_monomial, one_mul, succ_nsmul]
    -- Step 2: Multiply by `V = (x^v)^{2^s}`, prove `y + 2^s • v < x` for each `y ∈ P₀.support`,
    -- and pull `V` inside `Sq^i` via Cartan's formula since `Sq^q(V) = 0` for `0 < q < 2^s`.
    refine ⟨P₀ * V, fun m hm ↦ ?_, ?_⟩
    · rw [hVmon, ← MvPolynomial.support_sum_monomial_coeff P₀, Finset.sum_mul] at hm
      obtain ⟨y, hyP₀, hmy⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      rw [MvPolynomial.monomial_mul_monomial, mul_one] at hmy
      obtain rfl := mem_support_monomial_eq hmy
      rw [hx_decomp]
      have hy_deg : y.degree = w.degree := by
        have hy_coeff := MvPolynomial.mem_support_iff.mp hyP₀
        dsimp only [P₀] at hy_coeff
        rw [MvPolynomial.coeff_homogeneousComponent] at hy_coeff
        split_ifs at hy_coeff with hdeg
        · exact hdeg
        · exact (hy_coeff rfl).elim
      have hyP : y ∈ P.support := by
        have hy_coeff := MvPolynomial.mem_support_iff.mp hyP₀
        dsimp only [P₀] at hy_coeff
        rw [MvPolynomial.coeff_homogeneousComponent] at hy_coeff
        split_ifs at hy_coeff
        exact MvPolynomial.mem_support_iff.mpr hy_coeff
      have hyw_lt : kamekoMonomialLT y w := hPlt y hyP
      have htau_low : ∀ (a : Fin k →₀ ℕ), (∀ j, a j < 2 ^ s) → ∀ i < s,
          monomialTau (a + (2 ^ s) • v) i = monomialTau a i := fun a ha i his ↦ by
        rw [monomialTau_def, monomialTau_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [monomialBit_def, monomialBit_def, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          testBit_add_two_pow_mul (a j) (v j) s i (ha j), ite_eq_left his]
      by_cases hy_bound : ∀ j : Fin k, y j < 2 ^ s
      · have htau_high : ∀ (a : Fin k →₀ ℕ), (∀ j, a j < 2 ^ s) → ∀ i ≥ s,
            monomialTau (a + (2 ^ s) • v) i = monomialTau v (i - s) := fun a ha i his ↦ by
          have hnot_lt : ¬ i < s := by omega
          rw [monomialTau_def, monomialTau_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [monomialBit_def, monomialBit_def, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
            testBit_add_two_pow_mul (a j) (v j) s i (ha j), ite_eq_right hnot_lt]
        rcases hyw_lt with ⟨i₀, hi₀, hlt_i₀⟩ | ⟨htau_eq, j₀, hj₀, hlt_j₀⟩
        · have hi₀_lt_s : i₀ < s := by
            by_contra hge
            have hw0 := monomialTau_eq_zero_of_lt_two_pow (d := w) (i := i₀) fun j ↦
              Nat.lt_of_lt_of_le (hw_lt j) (Nat.pow_le_pow_right (by omega) (by omega))
            rw [hw0] at hlt_i₀
            omega
          refine Or.inl ⟨i₀, fun i hi ↦ ?_, ?_⟩
          · rw [htau_low y hy_bound i (by omega), htau_low w hw_lt i (by omega), hi₀ i hi]
          · rw [htau_low y hy_bound i₀ hi₀_lt_s, htau_low w hw_lt i₀ hi₀_lt_s]
            exact hlt_i₀
        · refine Or.inr ⟨funext fun i ↦ ?_, j₀, fun j hj ↦ ?_, ?_⟩
          · by_cases his : i < s
            · rw [htau_low y hy_bound i his, htau_low w hw_lt i his, congrFun htau_eq i]
            · rw [htau_high y hy_bound i (by omega), htau_high w hw_lt i (by omega)]
          · simp only [monomialSigma_def, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            have := hj₀ j hj; rw [monomialSigma_def, monomialSigma_def] at this; omega
          · simp only [monomialSigma_def, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
            rw [monomialSigma_def, monomialSigma_def] at hlt_j₀; omega
      · push Not at hy_bound
        obtain ⟨j₁, hj₁⟩ := hy_bound
        let yMod : Fin k →₀ ℕ := y.mapRange (· % 2 ^ s) (Nat.zero_mod _)
        have hyMod_app : ∀ j, yMod j = y j % 2 ^ s := fun _ ↦ Finsupp.mapRange_apply
        have hyMod_lt : ∀ j, yMod j < 2 ^ s := fun j ↦ by
          rw [hyMod_app]; exact Nat.mod_lt _ (Nat.two_pow_pos s)
        have hyMod_tau : ∀ i < s, monomialTau y i = monomialTau yMod i := fun i his ↦ by
          rw [monomialTau_def, monomialTau_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [monomialBit_def, monomialBit_def, hyMod_app, Nat.testBit_mod_two_pow]
          simp [his]
        have hyMod_deg_lt : yMod.degree < w.degree := by
          rw [← hy_deg, finsupp_degree_eq_sum_univ, finsupp_degree_eq_sum_univ]
          refine Finset.sum_lt_sum (fun j _ ↦ by rw [hyMod_app]; exact Nat.mod_le (y j) (2 ^ s))
            ⟨j₁, Finset.mem_univ j₁, ?_⟩
          rw [hyMod_app]
          have : y j₁ % 2 ^ s < 2 ^ s := Nat.mod_lt _ (Nat.two_pow_pos s)
          omega
        have hnot_all_eq : ¬ ∀ i < s, monomialTau y i = monomialTau w i := by
          intro hall
          have h1 := sum_two_pow_mul_monomialTau hyMod_lt
          have h2 := sum_two_pow_mul_monomialTau hw_lt
          have h3 : (∑ i ∈ Finset.range s, 2 ^ i * monomialTau yMod i) =
              ∑ i ∈ Finset.range s, 2 ^ i * monomialTau w i :=
            Finset.sum_congr rfl fun i hi ↦ by
              have his := Finset.mem_range.mp hi
              rw [← hyMod_tau i his, hall i his]
          omega
        rcases hyw_lt with ⟨i₀, hi₀, hlt_i₀⟩ | ⟨htau_eq, _⟩
        · have hi₀_lt_s : i₀ < s := by
            by_contra hge
            exact hnot_all_eq fun i his ↦ hi₀ i (by omega)
          have hsum_j : ∀ j, (y + (2 ^ s) • v) j =
              yMod j + 2 ^ s * (y j / 2 ^ s + v j) := fun j ↦ by
            rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hyMod_app, mul_add, ← add_assoc,
              Nat.mod_add_div]
          have hy_low : ∀ i < s, monomialTau (y + (2 ^ s) • v) i = monomialTau y i :=
              fun i his ↦ by
            rw [hyMod_tau i his, monomialTau_def, monomialTau_def]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [monomialBit_def, monomialBit_def, hsum_j j,
              testBit_add_two_pow_mul (yMod j) _ s i (hyMod_lt j), ite_eq_left his]
          exact Or.inl ⟨i₀, fun i hi ↦ by
            rw [hy_low i (by omega), htau_low w hw_lt i (by omega), hi₀ i hi], by
            rw [hy_low i₀ hi₀_lt_s, htau_low w hw_lt i₀ hi₀_lt_s]; exact hlt_i₀⟩
        · exact (hnot_all_eq fun i _ ↦ congrFun htau_eq i).elim
    · have hprod : MvPolynomial.monomial x (1 : ZMod 2) - P₀ * V =
          ∑ i ∈ Finset.Ioo 0 (2 ^ s), mvSteenrodSq i (Z₀ i) * V := by
        have hx_mon : MvPolynomial.monomial x (1 : ZMod 2) = MvPolynomial.monomial w 1 * V := by
          rw [hVmon, MvPolynomial.monomial_mul_monomial, mul_one, ← hx_decomp]
        rw [hx_mon, hMeq₀, add_mul, Finset.sum_mul, add_sub_cancel_left]
      rw [hprod]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      obtain ⟨hi0, his⟩ := Finset.mem_Ioo.mp hi
      have hCartan : mvSteenrodSq i (Z₀ i * V) = mvSteenrodSq i (Z₀ i) * V := by
        have hcomm : Z₀ i * V = V * Z₀ i := mul_comm _ _
        rw [hcomm, mvSteenrodSq_mul, Finset.sum_eq_single 0]
        · rw [mvSteenrodSq_zero_apply, Nat.sub_zero, mul_comm]
        · intro q hq hq0
          have hqi : q ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          dsimp only [V]
          rw [mvSteenrodSq_pow_two_pow_eq_zero (Nat.pos_of_ne_zero hq0) (by omega), zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      rw [← hCartan]
      exact mvSteenrodSq_mem_mvHitSubmodule hi0 _
  | succ r ih =>
    -- Step 3: For offset `r + 1`, reduce to `xHalf` via `isInadmissibleMonomial_mul_sq`.
    let xOdd : Fin k →₀ ℕ := x.mapRange (· % 2) (by simp)
    let xHalf : Fin k →₀ ℕ := x.mapRange (· / 2) (by simp)
    have hx_eq : x = xOdd + (xHalf + xHalf) := by
      ext j; simp only [xOdd, xHalf, Finsupp.add_apply, Finsupp.mapRange_apply]; omega
    have hHalfInadm : IsInadmissibleMonomial xHalf :=
      ih fun i j ↦ by
        rw [hr i j, Nat.succ_add, monomialBit_succ]
    rw [hx_eq]
    exact isInadmissibleMonomial_mul_sq
      (fun j ↦ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) hHalfInadm

private lemma mvSteenrodSq_one_derivation {σ : Type*} (U V : MvPolynomial σ (ZMod 2)) :
    mvSteenrodSq 1 (U * V) = mvSteenrodSq 1 U * V + U * mvSteenrodSq 1 V := by
  rw [mvSteenrodSq_mul, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    mvSteenrodSq_zero_apply, mvSteenrodSq_zero_apply, add_comm]

private lemma mvSteenrodSq_one_prod_X_cube {σ : Type*} [DecidableEq σ] (A : Finset σ) :
    mvSteenrodSq 1 (∏ j ∈ A, (MvPolynomial.X j : MvPolynomial σ (ZMod 2)) ^ 3) =
      ∑ i ∈ A, MvPolynomial.X i ^ 4 * ∏ j ∈ A.erase i, MvPolynomial.X j ^ 3 := by
  induction A using Finset.induction_on with
  | empty => simp [mvSteenrodSq_one]
  | @insert a A' ha ih =>
    have hX3 : mvSteenrodSq 1 ((MvPolynomial.X a : MvPolynomial σ (ZMod 2)) ^ 3) =
        MvPolynomial.X a ^ 4 := by
      rw [mvSteenrodSq_X_pow]
      have hch : ((3 : ℕ).choose 1 : ZMod 2) = 1 := by decide
      rw [hch, one_smul]
    rw [Finset.prod_insert ha, mvSteenrodSq_one_derivation, hX3, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

/-- Two-row strict inadmissibility (zero-positive case): for a binary `2 × k` matrix `M` with
`x = monomialOfMatrix M`, if `monomialTau x 0 = 0` and `0 < monomialTau x 1`, then `M` is strictly
inadmissible. -/
theorem strictlyInadmissible_two_rows_zero_pos {k : ℕ} {M : Matrix (Fin 2) (Fin k) ℕ}
    (hM : IsBinaryMatrix M)
    (htau0 : monomialTau (monomialOfMatrix M) 0 = 0)
    (htau1 : 0 < monomialTau (monomialOfMatrix M) 1) :
    IsStrictlyInadmissibleMatrix M := by
  let x := monomialOfMatrix M
  have hM0 : ∀ j : Fin k, M 0 j = 0 := fun j ↦ by
    rw [monomialTau_monomialOfMatrix hM, dite_eq_left (by decide)] at htau0
    exact Finset.sum_eq_zero_iff.mp htau0 j (Finset.mem_univ j)
  have hex1 : ∃ j₀ : Fin k, M 1 j₀ = 1 := by
    rw [monomialTau_monomialOfMatrix hM, dite_eq_left (by decide)] at htau1
    by_contra hall0
    push Not at hall0
    have hz : (∑ j : Fin k, M ⟨1, by decide⟩ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases hM 1 j with h0 | h1
        · exact h0
        · exact (hall0 j h1).elim
    omega
  obtain ⟨j₀, hj₀⟩ := hex1
  have hx_val : ∀ j : Fin k, x j = 2 * M 1 j := fun j ↦ by
    dsimp [x]
    rw [monomialOfMatrix_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      hM0 j]
    ring
  let y : Fin k →₀ ℕ := x - Finsupp.single j₀ 1
  let Z : ℕ → MvPolynomial (Fin k) (ZMod 2) := fun i ↦
    if i = 1 then MvPolynomial.monomial y 1 else 0
  refine ⟨hM, 0, Z, by simp, ?_⟩
  rw [zero_add, Finset.sum_eq_single 1]
  · dsimp only [Z]
    rw [ite_eq_left rfl]
    let W : MvPolynomial (Fin k) (ZMod 2) := ∏ j ∈ Finset.univ.erase j₀, MvPolynomial.X j ^ M 1 j
    have hy_prod : MvPolynomial.monomial y (1 : ZMod 2) = MvPolynomial.X j₀ * W ^ 2 := by
      rw [monomial_one_eq_prod_univ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
        ← Finset.prod_pow]
      congr 1
      · have hyj₀ : y j₀ = 1 := by simp [y, hx_val j₀, hj₀]
        rw [hyj₀, pow_one]
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjj₀ : j ≠ j₀ := Finset.ne_of_mem_erase hj
        have hyj : y j = 2 * M 1 j := by simp [y, Ne.symm hjj₀, hx_val j]
        rw [hyj, mul_comm 2, pow_mul]
    have hx_prod : MvPolynomial.monomial x (1 : ZMod 2) = MvPolynomial.X j₀ ^ 2 * W ^ 2 := by
      rw [monomial_one_eq_prod_univ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
        ← Finset.prod_pow]
      congr 1
      · rw [hx_val j₀, hj₀]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [hx_val j, mul_comm 2, pow_mul]
    rw [hy_prod, hx_prod, mvSteenrodSq_one_derivation, mvSteenrodSq_X, ite_eq_right (by decide),
      ite_eq_left rfl, mvSteenrodSq_two_mul_add_one_sq 0, mul_zero, add_zero]
  · intro i _ hi1
    dsimp only [Z]
    rw [ite_eq_right hi1, map_zero]
  · intro hnot
    exact (hnot (Finset.mem_Ioo.mpr ⟨by decide, by decide⟩)).elim

/-- Two-row strict inadmissibility (partial-full case): for a binary `2 × k` matrix `M` with
`x = monomialOfMatrix M`, if `monomialTau x 0 < k` and `monomialTau x 1 = k`, then `M` is strictly
inadmissible. -/
theorem strictlyInadmissible_two_rows_lt_full {k : ℕ} {M : Matrix (Fin 2) (Fin k) ℕ}
    (hM : IsBinaryMatrix M)
    (htau0 : monomialTau (monomialOfMatrix M) 0 < k)
    (htau1 : monomialTau (monomialOfMatrix M) 1 = k) :
    IsStrictlyInadmissibleMatrix M := by
  by_cases h0 : monomialTau (monomialOfMatrix M) 0 = 0
  · exact strictlyInadmissible_two_rows_zero_pos hM h0 (by omega)
  · -- Step 1: Identify row 1 as all `1`s and pick a column `j₁` with `M 0 j₁ = 0`.
    let x := monomialOfMatrix M
    have hM1 : ∀ j : Fin k, M 1 j = 1 := fun j ↦ by
      rw [monomialTau_monomialOfMatrix hM, dite_eq_left (by decide)] at htau1
      by_contra hne1
      have h0j : M 1 j = 0 := by rcases hM 1 j with h | h <;> omega
      have hsum_lt : (∑ i : Fin k, M ⟨1, by decide⟩ i) < k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          show M ⟨1, by decide⟩ j = 0 from h0j, zero_add]
        calc
          ∑ i ∈ Finset.univ.erase j, M ⟨1, by decide⟩ i
            ≤ ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum fun i _ ↦ by
              change M 1 i ≤ 1
              rcases hM 1 i with h | h <;> omega
          _ = (Finset.univ.erase j).card := by simp
          _ < k := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega
      omega
    let A : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ M 0 j = 1)
    have hAcard : A.card = monomialTau x 0 := by
      dsimp [x]
      rw [monomialTau_monomialOfMatrix hM, dite_eq_left (by decide)]
      have hb : ∀ j : Fin k, M ⟨0, by decide⟩ j = if j ∈ A then 1 else 0 := fun j ↦ by
        rcases hM 0 j with h | h <;> simp [A, h]
      simp_rw [hb, Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hex_notA : ∃ j₁ : Fin k, j₁ ∉ A := by
      by_contra hallA
      push Not at hallA
      have hAuniv : A = Finset.univ := Finset.eq_univ_iff_forall.mpr hallA
      rw [hAuniv, Finset.card_fin] at hAcard
      dsimp only [x] at hAcard
      omega
    obtain ⟨j₁, hj₁A⟩ := hex_notA
    have hM0_notA : ∀ j : Fin k, j ∉ A → M 0 j = 0 := fun j hjA ↦ by
      rcases hM 0 j with h | h
      · exact h
      · exact (hjA (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)).elim
    have hM0_j₁ : M 0 j₁ = 0 := hM0_notA j₁ hj₁A
    have hx_val : ∀ j : Fin k, x j = M 0 j + 2 := fun j ↦ by
      dsimp [x]
      rw [monomialOfMatrix_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
        hM1 j]
      ring
    -- Step 2: Define `z = x - e_{j₁}` and `y i = z + e_i` for `i ∈ A`, and show
    -- `y i < x` via `τ(y i) = (|A|, k - 2, ...)`.
    let B : Finset (Fin k) := (Finset.univ \ A).erase j₁
    let z : Fin k →₀ ℕ := x - Finsupp.single j₁ 1
    let y : Fin k → Fin k →₀ ℕ := fun i ↦ z + Finsupp.single i 1
    let P : MvPolynomial (Fin k) (ZMod 2) := ∑ i ∈ A, MvPolynomial.monomial (y i) 1
    let Z : ℕ → MvPolynomial (Fin k) (ZMod 2) := fun r ↦
      if r = 1 then MvPolynomial.monomial z 1 else 0
    refine ⟨hM, P, Z, fun m hm ↦ ?_, ?_⟩
    · obtain ⟨i, hiA, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
      obtain rfl := mem_support_monomial_eq hmi
      have hij₁ : i ≠ j₁ := fun h ↦ hj₁A (h ▸ hiA)
      have hy_val : ∀ j : Fin k, y i j =
          if j = i then 4 else if j = j₁ then 1 else if j ∈ A then 3 else 2 := fun j ↦ by
        simp only [y, z, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hx_val j]
        by_cases hji : j = i
        · rw [hji]
          have hM0i : M 0 i = 1 := (Finset.mem_filter.mp hiA).2
          simp [Ne.symm hij₁, hM0i]
        · by_cases hjj₁ : j = j₁
          · rw [hjj₁]
            simp [hij₁, Ne.symm hij₁, hM0_j₁]
          · by_cases hjA : j ∈ A
            · have hM0j : M 0 j = 1 := (Finset.mem_filter.mp hjA).2
              simp [Ne.symm hji, Ne.symm hjj₁, hji, hjj₁, hjA, hM0j]
            · simp [Ne.symm hji, Ne.symm hjj₁, hji, hjj₁, hjA, hM0_notA j hjA]
      have htau_y0 : monomialTau (y i) 0 = monomialTau x 0 := by
        rw [← hAcard]
        have hcard_eq : (insert j₁ (A.erase i)).card = A.card := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hj₁A (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hiA]
          have : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hiA⟩
          omega
        rw [← hcard_eq]
        refine monomialTau_eq_card_of_bit fun j ↦ ?_
        rw [monomialBit_zero_eq_mod_two, hy_val j]
        by_cases hji : j = i
        · rw [hji]; simp [hij₁]
        · by_cases hjj₁ : j = j₁
          · rw [hjj₁, ite_eq_right (Ne.symm hij₁), ite_eq_left rfl,
              ite_eq_left (Finset.mem_insert_self j₁ _)]
          · by_cases hjA : j ∈ A <;> simp [hji, hjj₁, hjA]
      have htau_y1 : monomialTau (y i) 1 < monomialTau x 1 := by
        dsimp only [x]
        rw [htau1]
        have htau_eq : monomialTau (y i) 1 = ((Finset.univ.erase i).erase j₁).card := by
          refine monomialTau_eq_card_of_bit fun j ↦ ?_
          rw [monomialBit_def, hy_val j]
          by_cases hji : j = i
          · rw [hji, ite_eq_left rfl]
            have hnot : i ∉ (Finset.univ.erase i).erase j₁ := by simp
            rw [ite_eq_right hnot, ite_eq_right (by decide)]
          · by_cases hjj₁ : j = j₁
            · rw [hjj₁, ite_eq_right (Ne.symm hij₁), ite_eq_left rfl,
                ite_eq_right (Finset.notMem_erase j₁ _), ite_eq_right (by decide)]
            · have hmem : j ∈ (Finset.univ.erase i).erase j₁ :=
                Finset.mem_erase.mpr ⟨hjj₁, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
              rw [ite_eq_right hji, ite_eq_right hjj₁, ite_eq_left hmem]
              by_cases hjA : j ∈ A
              · rw [ite_eq_left hjA, ite_eq_left (by decide)]
              · rw [ite_eq_right hjA, ite_eq_left (by decide)]
        rw [htau_eq,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij₁.symm, Finset.mem_univ j₁⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        have hk2 : 2 ≤ k := by
          have : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hiA⟩
          dsimp only [x] at hAcard
          omega
        omega
      dsimp only [x] at htau_y0 htau_y1
      refine Or.inl ⟨1, fun r hr ↦ ?_, htau_y1⟩
      obtain rfl : r = 0 := by omega
      exact htau_y0
    -- Step 3: Evaluate `Sq^1(x^z) = x^x + ∑_{i ∈ A} x^{y i}` via `mvSteenrodSq_one_prod_X_cube`.
    · rw [Finset.sum_eq_single 1 (fun r _ hr1 ↦ by dsimp [Z]; rw [ite_eq_right hr1, map_zero])
        (fun hnot ↦ (hnot (Finset.mem_Ioo.mpr ⟨by decide, by decide⟩)).elim)]
      dsimp only [Z, P]
      rw [ite_eq_left rfl]
      let WB : MvPolynomial (Fin k) (ZMod 2) := ∏ j ∈ B, MvPolynomial.X j
      have hpart : ∀ f : Fin k → MvPolynomial (Fin k) (ZMod 2),
          ∏ j : Fin k, f j = f j₁ * (∏ j ∈ A, f j) * (∏ j ∈ B, f j) := fun f ↦ by
        have hdisj1 : Disjoint A (Finset.univ \ A) := Finset.disjoint_sdiff
        have hunion1 : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset
          (Finset.subset_univ A)
        have hj₁_mem : j₁ ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁A⟩
        rw [← hunion1, Finset.prod_union hdisj1, ← Finset.mul_prod_erase _ _ hj₁_mem]
        dsimp [B]
        ring
      have hz_prod : MvPolynomial.monomial z (1 : ZMod 2) =
          MvPolynomial.X j₁ * (∏ j ∈ A, MvPolynomial.X j ^ 3) * WB ^ 2 := by
        rw [monomial_one_eq_prod_univ, hpart, ← Finset.prod_pow]
        congr 1
        · congr 1
          · have hzj₁ : z j₁ = 1 := by simp [z, hx_val j₁, hM0_j₁]
            rw [hzj₁, pow_one]
          · refine Finset.prod_congr rfl fun j hjA ↦ ?_
            have hjj₁ : j ≠ j₁ := fun h ↦ hj₁A (h ▸ hjA)
            have hzj : z j = 3 := by
              simp [z, Ne.symm hjj₁, hx_val j, (Finset.mem_filter.mp hjA).2]
            rw [hzj]
        · refine Finset.prod_congr rfl fun j hjB ↦ ?_
          have hjj₁ : j ≠ j₁ := Finset.ne_of_mem_erase hjB
          have hjnotA : j ∉ A := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hjB)).2
          have hzj : z j = 2 := by simp [z, Ne.symm hjj₁, hx_val j, hM0_notA j hjnotA]
          rw [hzj]
      have hx_prod : MvPolynomial.monomial x (1 : ZMod 2) =
          MvPolynomial.X j₁ ^ 2 * (∏ j ∈ A, MvPolynomial.X j ^ 3) * WB ^ 2 := by
        rw [monomial_one_eq_prod_univ, hpart, ← Finset.prod_pow]
        congr 1
        · congr 1
          · rw [hx_val j₁, hM0_j₁]
          · refine Finset.prod_congr rfl fun j hjA ↦ ?_
            rw [hx_val j, (Finset.mem_filter.mp hjA).2]
        · refine Finset.prod_congr rfl fun j hjB ↦ ?_
          have hjnotA : j ∉ A := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hjB)).2
          rw [hx_val j, hM0_notA j hjnotA]
      have hy_prod : ∀ i ∈ A, MvPolynomial.monomial (y i) (1 : ZMod 2) =
          MvPolynomial.X j₁ * (MvPolynomial.X i ^ 4 * ∏ j ∈ A.erase i, MvPolynomial.X j ^ 3) *
            WB ^ 2 := fun i hiA ↦ by
        have : y i = z + Finsupp.single i 1 := rfl
        rw [this, ← one_mul (1 : ZMod 2), ← MvPolynomial.monomial_mul_monomial, ← MvPolynomial.X,
          hz_prod, ← Finset.mul_prod_erase _ _ hiA]
        ring
      have hSq1_z : mvSteenrodSq 1 (MvPolynomial.monomial z (1 : ZMod 2)) =
          MvPolynomial.monomial x 1 + ∑ i ∈ A, MvPolynomial.monomial (y i) 1 := by
        rw [hz_prod, mvSteenrodSq_one_derivation, mvSteenrodSq_two_mul_add_one_sq 0, mul_zero,
          add_zero, mvSteenrodSq_one_derivation, mvSteenrodSq_X, ite_eq_right (by decide),
          ite_eq_left rfl, mvSteenrodSq_one_prod_X_cube, add_mul, Finset.mul_sum, Finset.sum_mul,
          ← hx_prod]
        congr 1
        exact Finset.sum_congr rfl fun i hiA ↦ (hy_prod i hiA).symm
      rw [hSq1_z, add_comm (MvPolynomial.monomial x 1), ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]

private def twoRowShiftMatrix {k : ℕ} (x : Fin k →₀ ℕ) (r : ℕ) : Matrix (Fin 2) (Fin k) ℕ :=
  fun a j ↦ monomialBit x (r + a.1) j

private lemma twoRowShiftMatrix_isBinary {k : ℕ} (x : Fin k →₀ ℕ) (r : ℕ) :
    IsBinaryMatrix (twoRowShiftMatrix x r) := fun a j ↦ by
  dsimp [twoRowShiftMatrix]; rw [monomialBit_def]; cases (x j).testBit (r + a.1) <;> simp

private lemma monomialTau_twoRowShiftMatrix_zero {k : ℕ} (x : Fin k →₀ ℕ) (r : ℕ) :
    monomialTau (monomialOfMatrix (twoRowShiftMatrix x r)) 0 = monomialTau x r := by
  rw [monomialTau_monomialOfMatrix (twoRowShiftMatrix_isBinary x r), dite_eq_left (by decide),
    monomialTau_def]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [twoRowShiftMatrix]

private lemma monomialTau_twoRowShiftMatrix_one {k : ℕ} (x : Fin k →₀ ℕ) (r : ℕ) :
    monomialTau (monomialOfMatrix (twoRowShiftMatrix x r)) 1 = monomialTau x (r + 1) := by
  rw [monomialTau_monomialOfMatrix (twoRowShiftMatrix_isBinary x r), dite_eq_left (by decide),
    monomialTau_def]
  rfl

private lemma prop_step_of_lt (P : ℕ → Prop) (hstep : ∀ r : ℕ, P r → P (r + 1))
    {i₀ i : ℕ} (hlt : i₀ < i) (hi₀ : P i₀) : P i := by
  obtain ⟨d, rfl⟩ : ∃ d, i = i₀ + (d + 1) := ⟨i - i₀ - 1, by omega⟩
  induction d with
  | zero => exact hstep i₀ hi₀
  | succ d ih => exact hstep (i₀ + (d + 1)) (ih (by omega))

/-- Row-weight persistence of zeros for admissible monomials: for an admissible monomial
`x : Fin k →₀ ℕ`, if `monomialTau x i₀ = 0` and `i₀ < i`, then `monomialTau x i = 0`. -/
theorem admissible_monomialTau_eq_zero_of_lt {k : ℕ} {x : Fin k →₀ ℕ}
    (hx : IsAdmissibleMonomial x) {i₀ i : ℕ} (hlt : i₀ < i) (h0 : monomialTau x i₀ = 0) :
    monomialTau x i = 0 := by
  refine prop_step_of_lt (fun r ↦ monomialTau x r = 0) (fun r hr0 ↦ ?_) hlt h0
  by_contra hne0
  have hstrict := strictlyInadmissible_two_rows_zero_pos (twoRowShiftMatrix_isBinary x r)
    ((monomialTau_twoRowShiftMatrix_zero x r).trans hr0)
    ((monomialTau_twoRowShiftMatrix_one x r) ▸ Nat.pos_of_ne_zero hne0)
  exact hx (kameko_block_inadmissible hstrict ⟨r, fun _ _ ↦ rfl⟩)

/-- Row-weight persistence of strict bounds `< k` for admissible monomials: for an admissible
monomial `x : Fin k →₀ ℕ`, if `monomialTau x i₀ < k` and `i₀ < i`, then
`monomialTau x i < k`. -/
theorem admissible_monomialTau_lt_card_of_lt {k : ℕ} {x : Fin k →₀ ℕ}
    (hx : IsAdmissibleMonomial x) {i₀ i : ℕ} (hlt : i₀ < i) (hlt_k : monomialTau x i₀ < k) :
    monomialTau x i < k := by
  have htau_le_k : ∀ r : ℕ, monomialTau x r ≤ k := fun r ↦ by
    rw [monomialTau_def]
    calc
      ∑ j : Fin k, monomialBit x r j
        ≤ ∑ _j : Fin k, 1 := Finset.sum_le_sum fun j _ ↦ by
          rw [monomialBit_def]; split_ifs <;> omega
      _ = k := by simp
  refine prop_step_of_lt (fun r ↦ monomialTau x r < k) (fun r hrlt ↦ ?_) hlt hlt_k
  by_contra hge
  have heq_k : monomialTau x (r + 1) = k := le_antisymm (htau_le_k (r + 1)) (by omega)
  have hstrict := strictlyInadmissible_two_rows_lt_full (twoRowShiftMatrix_isBinary x r)
    ((monomialTau_twoRowShiftMatrix_zero x r).trans_lt hrlt)
    ((monomialTau_twoRowShiftMatrix_one x r).trans heq_k)
  exact hx (kameko_block_inadmissible hstrict ⟨r, fun _ _ ↦ rfl⟩)

end StrictlyInadmissibleAndKameko

end AlgebraicTopology
