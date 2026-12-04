module

public import PaperLib.InformationTheory.Coding.MinimalCode
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import TauCeti.InformationTheory.Coding.Tetracode

import PaperLib.InformationTheory.Coding.ReedMuller.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Brouwer–Schrijver, Minimal Code Weight, and Spectral Linear-Programming Bounds

This module establishes the Brouwer–Schrijver polynomial lower bound for affine hyperplane blocking
sets, the Ashikhmin–Barg / Aschbacher minimum Hamming weight lower bound for $1$-minimal linear
codes, the Navon–Samorodnitsky / Barg–Nogin $q$-ary $\mathrm{MRRW}_1$ spectral linear-programming
bound via Fourier analysis and a trigonometric radial shell test function, and the resulting
exponential upper bound on the size of ternary $1$-minimal linear codes:

1. **Brouwer–Schrijver affine hyperplane blocking lower bound**: any finite set $B \subseteq F^r$
   ($r \ge 1$) over a finite field $F$ meeting every affine hyperplane $\{x : \sum_j a_j x_j = c\}$
   satisfies $(|F| - 1) r + 1 \le |B|$
   (`InformationTheory.mul_add_one_le_card_of_forall_sum_mul_eq`), with coordinate-free
   `AffineSubspace` counterpart
   `InformationTheory.mul_finrank_add_one_le_card_of_forall_affineSubspace_inter_nonempty`.
2. **Minimum weight of $1$-minimal linear codes**: every nonzero codeword $c$ of a $1$-minimal
   linear code $C \le F^\iota$ over a finite field $F$ has Hamming weight at least
   $(|F| - 1)(\dim_F C - 1) + 1$
   (`InformationTheory.mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one`), yielding
   `InformationTheory.mul_pred_finrank_add_one_le_hammingMinDist_of_isMinimalCode_one`.
3. **Navon–Samorodnitsky / Barg–Nogin $q$-ary spectral LP bound**: for any nonempty code
   $C \subseteq F^\iota$ of pairwise distance $\ge d \ge 1$ and any nonnegative function
   $f : F^\iota \to \mathbb{R}$ supported on the Hamming ball of radius $r$ with Rayleigh quotient
   at least $\mu > (q - 1)N - qd$ on its support,
   $|C| \le \frac{qd}{\mu - ((q - 1)N - qd)} |B_{\mathrm{H}}(0, r)|$
   (`InformationTheory.card_le_spectral_hammingBall_bound`), instantiated with
   `InformationTheory.radialTrigTestFun` in
   `InformationTheory.card_le_spectral_hammingBall_radialTrig`.
4. **Ternary $1$-minimal code upper bound**: there exists $c > 0$ such that every ternary
   $1$-minimal linear code $C \le \mathbb{F}_3^N$ satisfies $|C| \le c \cdot 3^{N / 4.55}$
   (`InformationTheory.exists_const_natCard_le_rpow_of_isMinimalCode_one_zmod_three` and
   `InformationTheory.exists_const_fintypeCard_le_rpow_of_isMinimalCode_one_zmod_three`).
5. **Non-vacuity and sharpness witnesses**: concrete `ZMod 3` blocking-set equality and
   incompleteness witnesses, $1$-minimality and weight-bound equality for `TauCeti.tetracode`, and
   a concrete `[5, 2, 3]₃` witness satisfying all hypotheses of the spectral LP bound.

## Main declarations

* `InformationTheory.mul_add_one_le_card_of_forall_sum_mul_eq`,
  `InformationTheory.mul_finrank_add_one_le_card_of_forall_affineSubspace_inter_nonempty`.
* `InformationTheory.mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one`,
  `InformationTheory.mul_pred_finrank_add_one_le_hammingMinDist_of_isMinimalCode_one`.
* `InformationTheory.card_le_spectral_hammingBall_bound`, `InformationTheory.radialTrigTestFun`,
  `InformationTheory.radialTrigTestFun_def`, `InformationTheory.radialTrigTestFun_apply`,
  `InformationTheory.radialTrigEigenvalue`, `InformationTheory.radialTrigEigenvalue_def`,
  `InformationTheory.radialTrigTestFun_nonneg`, `InformationTheory.exists_radialTrigTestFun_pos`,
  `InformationTheory.radialTrigTestFun_eq_zero_of_lt`,
  `InformationTheory.radialTrigEigenvalue_mul_le_sum_hammingSphere`,
  `InformationTheory.card_le_spectral_hammingBall_radialTrig`.
* `InformationTheory.exists_const_natCard_le_rpow_of_isMinimalCode_one_zmod_three`,
  `InformationTheory.exists_const_fintypeCard_le_rpow_of_isMinimalCode_one_zmod_three`.
* `InformationTheory.brouwerSchrijver_witness_zmod_three`,
  `InformationTheory.not_forall_sum_mul_eq_zmod_three_four`,
  `InformationTheory.isMinimalCode_one_tetracode`,
  `InformationTheory.hammingNorm_tetracode_eq_mul_pred_finrank_add_one`,
  `InformationTheory.exists_spectral_lp_witness_zmod_three`.
-/

@[expose] public section

noncomputable section

open Finset TauCeti
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Brouwer–Schrijver Affine Hyperplane Blocking Lower Bound -/

section BrouwerSchrijver

private lemma mul_lt_pow_of_two_le {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (q - 1) * r < q ^ r := by
  induction r, hr using Nat.le_induction with
  | base => simp; omega
  | succ k hk ih =>
    have hq1 : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    have hle : q ^ k + (q - 1) ≤ q ^ k + (q - 1) * q ^ k :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right (q - 1) hq1) _
    have hpow : q ^ (k + 1) = q ^ k + (q - 1) * q ^ k := by
      rw [pow_succ', show q * q ^ k = (1 + (q - 1)) * q ^ k by congr 1; omega]; ring
    nlinarith

private lemma totalDegree_sum_le_one {F α : Type*} [CommRing F] {r : ℕ} (s : Finset α)
    (f : α → MvPolynomial (Fin r) F) (hf : ∀ j ∈ s, (f j).totalDegree ≤ 1) :
    (∑ j ∈ s, f j).totalDegree ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [sum_insert hjs]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf j (mem_insert_self j s))
      (ih fun x hx ↦ hf x (mem_insert_of_mem hx)))

private lemma totalDegree_prod_le {F α : Type*} [CommRing F] {r : ℕ} (s : Finset α)
    (f : α → MvPolynomial (Fin r) F) (hf : ∀ b ∈ s, (f b).totalDegree ≤ 1) :
    (∏ b ∈ s, f b).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [prod_insert hbs, card_insert_of_notMem hbs]
    have hb := hf b (mem_insert_self b s)
    have hs := ih fun x hx ↦ hf x (mem_insert_of_mem hx)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

private lemma totalDegree_prod_sub_one_sub_prod_lt {F α : Type*} [CommRing F] {r : ℕ}
    (s : Finset α) (hsne : s.Nonempty) (f : α → MvPolynomial (Fin r) F)
    (hf : ∀ b ∈ s, (f b).totalDegree ≤ 1) :
    ((∏ b ∈ s, (f b - 1)) - ∏ b ∈ s, f b).totalDegree < s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsne
  | insert b s hbs ih =>
    rw [prod_insert hbs, prod_insert hbs, card_insert_of_notMem hbs]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [prod_empty, mul_one, card_empty, Nat.zero_add, sub_sub_cancel_left]
      rw [← MvPolynomial.C_1, ← MvPolynomial.C_neg, MvPolynomial.totalDegree_C]
      exact Nat.zero_lt_one
    · rw [show (f b - 1) * ∏ x ∈ s, (f x - 1) - f b * ∏ x ∈ s, f x =
          f b * ((∏ x ∈ s, (f x - 1)) - ∏ x ∈ s, f x) - ∏ x ∈ s, (f x - 1) by ring]
      have hp1 : (∏ x ∈ s, (f x - 1)).totalDegree ≤ s.card := totalDegree_prod_le s _
        fun x hx ↦ (MvPolynomial.totalDegree_sub _ _).trans (max_le
          (hf x (mem_insert_of_mem hx)) (by rw [MvPolynomial.totalDegree_one]; omega))
      have hdiff := ih hs fun x hx ↦ hf x (mem_insert_of_mem hx)
      have hmul : (f b * ((∏ x ∈ s, (f x - 1)) - ∏ x ∈ s, f x)).totalDegree ≤ s.card :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have := hf b (mem_insert_self b s); omega)
      exact (MvPolynomial.totalDegree_sub _ _).trans_lt (max_lt (by omega) (by omega))

private lemma prod_one_sub_X_pow_support_and_coeff {F : Type*} [Field F] {q r : ℕ} (hq : 2 ≤ q)
    (t : Finset (Fin r)) :
    (∀ d ∈ (∏ j ∈ t, (1 - (MvPolynomial.X j : MvPolynomial (Fin r) F) ^ (q - 1))).support,
        ∀ k, d k ≤ if k ∈ t then q - 1 else 0) ∧
      (∏ j ∈ t, (1 - (MvPolynomial.X j : MvPolynomial (Fin r) F) ^ (q - 1))).coeff
        (∑ j ∈ t, Finsupp.single j (q - 1)) = (-1 : F) ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, pow_zero, sum_empty]
    refine ⟨fun d hd k ↦ ?_, by simp⟩
    rw [MvPolynomial.support_one, mem_singleton] at hd
    subst hd; simp
  | insert a t hat ih =>
    rcases ih with ⟨ih_supp, ih_coeff⟩
    let Pt : MvPolynomial (Fin r) F :=
      ∏ j ∈ t, (1 - (MvPolynomial.X j : MvPolynomial (Fin r) F) ^ (q - 1))
    let Xa : MvPolynomial (Fin r) F :=
      MvPolynomial.monomial (Finsupp.single a (q - 1)) (1 : F)
    have hsplit : (∏ j ∈ insert a t,
        (1 - (MvPolynomial.X j : MvPolynomial (Fin r) F) ^ (q - 1))) = Pt - Xa * Pt := by
      rw [prod_insert hat, MvPolynomial.X_pow_eq_monomial]
      change (1 - Xa) * Pt = Pt - Xa * Pt; ring
    rw [hsplit]
    refine ⟨fun d hd k ↦ ?_, ?_⟩
    · by_cases hd1 : d ∈ Pt.support
      · refine (ih_supp d hd1 k).trans ?_
        split_ifs with hkt hka <;> simp_all
      · have hd2 : d ∈ (Xa * Pt).support := by
          have hd' := MvPolynomial.mem_support_iff.mp hd
          rw [MvPolynomial.coeff_sub, MvPolynomial.notMem_support_iff.mp hd1, zero_sub,
            neg_ne_zero] at hd'
          exact MvPolynomial.mem_support_iff.mpr hd'
        rcases mem_add.mp (MvPolynomial.support_mul Xa Pt hd2) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
        rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hd₁)]
        have hd2a : d₂ a = 0 := Nat.eq_zero_of_le_zero (by simpa [hat] using ih_supp d₂ hd₂ a)
        by_cases hka : k = a
        · subst hka; simp [hd2a]
        · have hk := ih_supp d₂ hd₂ k
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hka, zero_add]
          refine hk.trans_eq ?_
          by_cases hkt : k ∈ t <;> simp [hka, hkt]
    · rw [sum_insert hat, card_insert_of_notMem hat, MvPolynomial.coeff_sub]
      have h0 : Pt.coeff (Finsupp.single a (q - 1) + ∑ j ∈ t, Finsupp.single j (q - 1)) = 0 := by
        rw [← MvPolynomial.notMem_support_iff]
        intro hmem
        have ha_le := ih_supp _ hmem a
        simp only [hat, ↓reduceIte, Finsupp.add_apply, Finsupp.single_eq_same] at ha_le
        omega
      rw [h0, zero_sub, MvPolynomial.coeff_monomial_mul, one_mul, ih_coeff, pow_succ']; ring

/-- **Brouwer–Schrijver affine hyperplane blocking lower bound (coordinate form)**: if a finite
subset `B ⊆ Fin r → F` over a finite field `F` (`1 ≤ r`) intersects every affine hyperplane
`{x | ∑ j, a j * x j = c}` (`a ≠ 0`), then `(|F| - 1) * r + 1 ≤ B.card`. -/
theorem mul_add_one_le_card_of_forall_sum_mul_eq {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (hr : 1 ≤ r) {B : Finset (Fin r → F)}
    (hB : ∀ a : Fin r → F, a ≠ 0 → ∀ c : F, ∃ x ∈ B, ∑ j : Fin r, a j * x j = c) :
    (Fintype.card F - 1) * r + 1 ≤ B.card := by
  classical
  by_contra hlt
  push Not at hlt
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hlt_pow : (q - 1) * r < q ^ r := mul_lt_pow_of_two_le hq hr
  have hdiff_le : (q - 1) * r - B.card ≤ (univ \ B).card := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_pi, prod_const, card_univ,
      Fintype.card_fin]
    exact Nat.sub_le_sub_right hlt_pow.le B.card
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq hdiff_le
  let B' : Finset (Fin r → F) := B ∪ S
  have hB'_card : B'.card = (q - 1) * r := by
    have hdisj : Disjoint B S := disjoint_left.mpr fun x hxB hxS ↦ (mem_sdiff.mp (hS_sub hxS)).2 hxB
    rw [card_union_of_disjoint hdisj, hS_card]; omega
  have hB'_ne : B'.Nonempty := card_pos.mp (by rw [hB'_card]; exact Nat.mul_pos (by omega) hr)
  have hB'_hit : ∀ a : Fin r → F, a ≠ 0 → ∀ c : F, ∃ x ∈ B', ∑ j : Fin r, a j * x j = c :=
    fun a ha c ↦ let ⟨x, hx, hxc⟩ := hB a ha c; ⟨x, mem_union_left S hx, hxc⟩
  let L : (Fin r → F) → MvPolynomial (Fin r) F :=
    fun b ↦ ∑ j : Fin r, MvPolynomial.C (b j) * MvPolynomial.X j
  have hL_deg : ∀ b ∈ B', (L b).totalDegree ≤ 1 := fun b _ ↦
    totalDegree_sum_le_one univ _ fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans <| by
      rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le
  let P₁ : MvPolynomial (Fin r) F := ∏ b ∈ B', (L b - 1)
  let P₀ : MvPolynomial (Fin r) F := ∏ b ∈ B', L b
  have hP_deg : (P₁ - P₀).totalDegree ≤ (q - 1) * r - 1 := by
    have hlt' := totalDegree_prod_sub_one_sub_prod_lt B' hB'_ne L hL_deg
    rw [hB'_card] at hlt'
    exact Nat.le_sub_one_of_lt hlt'
  let Q₀ : MvPolynomial (Fin r) F :=
    ∏ j : Fin r, (1 - (MvPolynomial.X j : MvPolynomial (Fin r) F) ^ (q - 1))
  let Q : MvPolynomial (Fin r) F := MvPolynomial.C ((-1 : F) ^ B'.card) * Q₀
  have heval_eq : evalFuncLinearMap F r (P₁ - P₀) = evalFuncLinearMap F r Q := by
    ext a
    simp only [evalFuncLinearMap_apply, map_sub, map_mul, map_pow, MvPolynomial.eval_prod,
      map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X, P₁, P₀, Q, Q₀, L, map_one]
    by_cases ha0 : a = 0
    · subst ha0
      have h0_sub : (∏ _b ∈ B', ((∑ j : Fin r, _b j * (0 : F)) - 1)) = (-1 : F) ^ B'.card := by
        rw [show (fun _b : Fin r → F ↦ (∑ j : Fin r, _b j * (0 : F)) - 1) = fun _ ↦ (-1 : F) from
          funext fun _ ↦ by simp, prod_const]
      have h0_prod : (∏ _b ∈ B', ∑ j : Fin r, _b j * (0 : F)) = 0 :=
        let ⟨b₀, hb₀⟩ := hB'_ne; prod_eq_zero hb₀ (by simp)
      have h0_rhs : (∏ _j : Fin r, (1 - (0 : F) ^ (q - 1))) = 1 :=
        prod_eq_one fun _ _ ↦ by rw [zero_pow (by omega), sub_zero]
      change (∏ b ∈ B', ((∑ j : Fin r, b j * (0 : F)) - 1)) -
          (∏ b ∈ B', ∑ j : Fin r, b j * (0 : F)) =
          (-1 : F) ^ B'.card * ∏ j : Fin r, (1 - (0 : F) ^ (q - 1))
      rw [h0_sub, h0_prod, sub_zero, h0_rhs, mul_one]
    · obtain ⟨b₁, hb₁, hb₁_eq⟩ := hB'_hit a ha0 1
      obtain ⟨b₀, hb₀, hb₀_eq⟩ := hB'_hit a ha0 0
      have h1_zero : (∏ b ∈ B', ((∑ j : Fin r, b j * a j) - 1)) = 0 :=
        prod_eq_zero hb₁ <| by
          rw [show ∑ j : Fin r, b₁ j * a j = 1 by simpa [mul_comm] using hb₁_eq, sub_self]
      have h0_zero : (∏ b ∈ B', ∑ j : Fin r, b j * a j) = 0 :=
        prod_eq_zero hb₀ <| by simpa [mul_comm] using hb₀_eq
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, a j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact ha0 (funext hall)
      have hrhs_zero : (∏ j : Fin r, (1 - a j ^ (q - 1))) = 0 :=
        prod_eq_zero (mem_univ j₀) <| by
          rw [FiniteField.pow_card_sub_one_eq_one (a j₀) hj₀, sub_self]
      rw [h1_zero, h0_zero, sub_zero, hrhs_zero, mul_zero]
  obtain ⟨hQ₀_supp, hQ₀_coeff⟩ := prod_one_sub_X_pow_support_and_coeff (F := F) (r := r) hq univ
  have hQ_red : Q ∈ reducedMvPolySubmodule F r := by
    rw [mem_reducedMvPolySubmodule_iff_degreeOf_lt]
    intro k
    refine (MvPolynomial.degreeOf_C_mul_le Q₀ k _).trans_lt ?_
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff Fintype.card_pos]
    intro d hd
    have hdk := hQ₀_supp d hd k
    simp only [mem_univ, ↓reduceIte] at hdk
    exact Nat.lt_of_le_of_lt hdk (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
  have hmem_rm : evalFuncLinearMap F r Q ∈ reedMullerCode F (((q - 1) * r - 1 : ℕ) : ℤ) r := by
    rw [← heval_eq]; exact eval_mem_reedMullerCode_of_totalDegree_le F hP_deg
  let b := reedMullerCodeBasis F (((q - 1) * r - 1 : ℕ) : ℤ) r
  let g_rm : reedMullerCode F (((q - 1) * r - 1 : ℕ) : ℤ) r := ⟨evalFuncLinearMap F r Q, hmem_rm⟩
  let R : MvPolynomial (Fin r) F :=
    ∑ i, b.repr g_rm i • MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i.1) 1
  have hR_red : R ∈ reducedMvPolySubmodule F r := by
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [mem_reducedMvPolySubmodule_iff_degreeOf_lt]
    intro k
    rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff Fintype.card_pos]
    intro d hd
    rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hd)]
    exact (mem_reducedExponentsLE_iff.mp i.2).1 k
  have hQR_eval :
      reducedMvPolyEvalEquiv F r ⟨Q, hQ_red⟩ = reducedMvPolyEvalEquiv F r ⟨R, hR_red⟩ := by
    ext x
    rw [reducedMvPolyEvalEquiv_apply, reducedMvPolyEvalEquiv_apply]
    have hxg : (∑ i, b.repr g_rm i * monomialFun F i.1 x) = MvPolynomial.eval x Q := by
      have h1 := congrFun (congrArg Subtype.val (b.sum_repr g_rm)) x
      simpa [b, g_rm, Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_reedMullerCodeBasis_apply,
        evalFuncLinearMap_apply] using h1
    rw [← hxg]; dsimp only [R]
    simp [MvPolynomial.eval_monomial, monomialFun_apply]
  have hQR : Q = R := congrArg Subtype.val ((reducedMvPolyEvalEquiv F r).injective hQR_eval)
  let d₀ : Fin r →₀ ℕ := ∑ j : Fin r, Finsupp.single j (q - 1)
  have hd₀_eval : ∀ (t : Finset (Fin r)) (k : Fin r),
      (∑ j ∈ t, Finsupp.single j (q - 1)) k = if k ∈ t then q - 1 else 0 := fun t k ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      rw [sum_insert hat, Finsupp.add_apply, ih]
      by_cases hka : k = a
      · subst hka; simp [hat]
      · simp [hka]
  have hcoeff_Q : Q.coeff d₀ = (-1 : F) ^ (B'.card + r) := by
    dsimp only [Q]
    rw [MvPolynomial.coeff_C_mul, hQ₀_coeff, card_univ, Fintype.card_fin, ← pow_add]
  have hcoeff_R : R.coeff d₀ = 0 := by
    simp only [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    refine sum_eq_zero fun i _ ↦ ?_
    have hne : Finsupp.equivFunOnFinite.symm i.1 ≠ d₀ := fun heq ↦ by
      have hval : ∀ j : Fin r, i.1 j = q - 1 := fun j ↦ by
        have h := DFunLike.congr_fun heq j
        rw [Finsupp.equivFunOnFinite_symm_apply_apply] at h
        have hdj := hd₀_eval univ j
        simp only [mem_univ, ↓reduceIte] at hdj
        exact h.trans hdj
      have hle := (mem_reducedExponentsLE_iff.mp i.2).2
      have hsum : ∑ j : Fin r, i.1 j = (q - 1) * r := by simp [hval, mul_comm]
      rw [← Nat.cast_sum, hsum] at hle
      have hpos_prod : 1 ≤ (q - 1) * r := Nat.mul_pos (by omega) hr
      omega
    simp [hne]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) (by rw [← hcoeff_Q, hQR, hcoeff_R])

/-- **Brouwer–Schrijver affine hyperplane blocking lower bound (coordinate-free `AffineSubspace`
form)**: over a finite field `F` and a finite-dimensional nontrivial vector space `V`, if a finite
set `B : Finset V` intersects every nonempty affine hyperplane `A : AffineSubspace F V`, then
`(|F| - 1) * dim_F V + 1 ≤ B.card`. -/
theorem mul_finrank_add_one_le_card_of_forall_affineSubspace_inter_nonempty {F V : Type*}
    [Field F] [Fintype F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    {B : Finset V}
    (hB : ∀ A : AffineSubspace F V, (A : Set V).Nonempty →
      Module.finrank F A.direction + 1 = Module.finrank F V → (↑B ∩ (A : Set V)).Nonempty) :
    (Fintype.card F - 1) * Module.finrank F V + 1 ≤ B.card := by
  classical
  let r : ℕ := Module.finrank F V
  have hr : 1 ≤ r := Module.finrank_pos
  let e : V ≃ₗ[F] (Fin r → F) := (Module.finBasis F V).equivFun
  have hcoord : (Fintype.card F - 1) * r + 1 ≤ (B.image e).card := by
    refine mul_add_one_le_card_of_forall_sum_mul_eq hr fun a ha c ↦ ?_
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin r, a j ≠ 0 := by
      by_contra hall; push Not at hall; exact ha (funext hall)
    let φ : V →ₗ[F] F :=
      { toFun := fun v ↦ ∑ j : Fin r, a j * (e v) j
        map_add' := fun u v ↦ by simp [mul_add, sum_add_distrib]
        map_smul' := fun t v ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring }
    have hφ_surj : Function.Surjective φ := fun t ↦ by
      refine ⟨e.symm (Pi.single j₀ (t * (a j₀)⁻¹)), ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, Pi.single_apply,
        mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [mul_left_comm, mul_inv_cancel₀ hj₀, mul_one]
    obtain ⟨x₀, hx₀⟩ := hφ_surj c
    let A : AffineSubspace F V := AffineSubspace.mk' x₀ (LinearMap.ker φ)
    have hAdim : Module.finrank F A.direction + 1 = Module.finrank F V := by
      rw [AffineSubspace.direction_mk']
      have h := φ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at h
      omega
    obtain ⟨x, hxB, hxA⟩ := hB A ⟨x₀, AffineSubspace.self_mem_mk' x₀ _⟩ hAdim
    have hx_ker : x -ᵥ x₀ ∈ LinearMap.ker φ := AffineSubspace.mem_mk'.mp hxA
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero, hx₀] at hx_ker
    exact ⟨e x, mem_image_of_mem e hxB, hx_ker⟩
  exact hcoord.trans card_image_le

end BrouwerSchrijver

/-! ### 2. Minimum Hamming Weight of $1$-Minimal Linear Codes -/

section MinimalWeight

/-- **Ashikhmin–Barg / Aschbacher weight lower bound**: every nonzero codeword `c` of a
$1$-minimal linear code `C : LinearCode F ι` over a finite field `F` has Hamming weight at least
`(|F| - 1) * (dim_F C - 1) + 1`. -/
theorem mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hC : C.IsMinimalCode 1) {c : ι → F} (hc : c ∈ C) (hc0 : c ≠ 0) :
    (Fintype.card F - 1) * (Module.finrank F C - 1) + 1 ≤ hammingNorm c := by
  classical
  set k : ℕ := Module.finrank F C
  by_cases hk : k ≤ 1
  · have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
    have hsub : k - 1 = 0 := by omega
    rw [hsub, mul_zero, zero_add]; exact hpos
  · set r : ℕ := k - 1
    have hr : 1 ≤ r := by omega
    let L : Submodule F C := Submodule.span F {(⟨c, hc⟩ : C)}
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl L
    have hdimL : Module.finrank F L = 1 :=
      finrank_span_singleton fun h0 ↦ hc0 (congrArg Subtype.val h0)
    have hdimU : Module.finrank F U = r := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hU
      rw [hdimL] at hsum; change 1 + Module.finrank F U = k at hsum; omega
    let e : U ≃ₗ[F] (Fin r → F) :=
      ((Module.finBasis F U).reindex (finCongr hdimU)).equivFun
    let p : ι → (Fin r → F) :=
      fun i j ↦ (c i)⁻¹ * ((e.symm (Pi.single j 1) : U) : ι → F) i
    let W : Finset ι := univ.filter fun i ↦ c i ≠ 0
    have hp_eval : ∀ (a : Fin r → F) (i : ι),
        ∑ j : Fin r, a j * p i j = (c i)⁻¹ * ((e.symm a : U) : ι → F) i := fun a i ↦ by
      have ha : a = ∑ j : Fin r, a j • Pi.single j (1 : F) := by ext j; simp [Pi.single_apply]
      have hes : ((e.symm a : U) : ι → F) i =
          ∑ j : Fin r, a j * ((e.symm (Pi.single j 1) : U) : ι → F) i := by
        conv_lhs => rw [ha]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [hes, mul_sum]; exact sum_congr rfl fun j _ ↦ by simp [p]; ring
    have hB_hit : ∀ a : Fin r → F, a ≠ 0 → ∀ b : F,
        ∃ v ∈ W.image p, ∑ j : Fin r, a j * v j = b := by
      intro a ha b
      let u : U := e.symm a
      have hu0 : (u : C) ≠ 0 := fun h0 ↦
        ha (e.symm.injective ((Subtype.ext h0).trans (map_zero e.symm).symm))
      have hu_not_span : ((u : C) : ι → F) ∉ Submodule.span F {c} := fun hmem ↦ by
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
        have hu_bot : (u : C) ∈ L ⊓ U :=
          ⟨Submodule.mem_span_singleton.mpr ⟨t, Subtype.ext ht⟩, u.2⟩
        rw [hU.inf_eq_bot, Submodule.mem_bot] at hu_bot; exact hu0 hu_bot
      let y : ι → F := (-b) • c + ((u : C) : ι → F)
      have hyC : y ∈ C := C.add_mem (C.smul_mem (-b) hc) (u : C).2
      have hy_not_span : y ∉ Submodule.span F {c} := fun hmem ↦ hu_not_span <| by
        rw [show ((u : C) : ι → F) = y + b • c by simp [y, add_assoc]]
        exact Submodule.add_mem _ hmem (Submodule.smul_mem _ b (Submodule.subset_span rfl))
      have hy0 : y ≠ 0 := fun h0 ↦ hy_not_span (h0 ▸ Submodule.zero_mem _)
      have hne_sub : Submodule.span F {c} ≠ Submodule.span F {y} :=
        fun heq ↦ hy_not_span (heq ▸ Submodule.subset_span rfl)
      have hnot_sub :
          ¬ ((Submodule.span F {c}).coordSupport ⊆ (Submodule.span F {y}).coordSupport) :=
        fun hsub ↦ hne_sub (hC (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyC))
          (finrank_span_singleton hc0) (finrank_span_singleton hy0) hsub)
      obtain ⟨i, hi_supp_c, hi_not_supp_y⟩ := Set.not_subset.mp hnot_sub
      have hci : c i ≠ 0 := by
        rcases Submodule.mem_coordSupport_iff.mp hi_supp_c with ⟨w, hw, hwi⟩
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact right_ne_zero_of_mul hwi
      have hyi : y i = 0 := by
        by_contra hne0
        exact hi_not_supp_y
          (Submodule.mem_coordSupport_iff.mpr ⟨y, Submodule.subset_span rfl, hne0⟩)
      refine ⟨p i, mem_image_of_mem p (mem_filter.mpr ⟨mem_univ i, hci⟩), ?_⟩
      rw [hp_eval]
      have huc : ((u : C) : ι → F) i = b * c i := by
        have hyi' : (-b) * c i + ((u : C) : ι → F) i = 0 := by simpa [y] using hyi
        simpa [neg_mul] using (eq_neg_of_add_eq_zero_right hyi')
      rw [huc, mul_comm b (c i), ← mul_assoc, inv_mul_cancel₀ hci, one_mul]
    exact (mul_add_one_le_card_of_forall_sum_mul_eq hr hB_hit).trans (card_image_le.trans_eq rfl)

/-- Minimum-distance corollary of `mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one`:
every nonzero $1$-minimal linear code `C : LinearCode F ι` over a finite field `F` satisfies
`(|F| - 1) * (dim_F C - 1) + 1 ≤ (C : Set (ι → F)).hammingMinDist`. -/
theorem mul_pred_finrank_add_one_le_hammingMinDist_of_isMinimalCode_one {F ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hC : C.IsMinimalCode 1) (hC0 : C ≠ ⊥) :
    (Fintype.card F - 1) * (Module.finrank F C - 1) + 1 ≤
      Set.hammingMinDist (C : Set (ι → F)) := by
  have hC_add : C.toAddSubgroup ≠ ⊥ := fun hbot ↦ hC0 <| by
    ext x; change x ∈ C.toAddSubgroup ↔ x ∈ (⊥ : LinearCode F ι)
    rw [hbot, AddSubgroup.mem_bot, Submodule.mem_bot]
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hC_add).mpr
    fun _ hx hx0 ↦ mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one hC hx hx0

end MinimalWeight

/-! ### 3. Navon–Samorodnitsky / Barg–Nogin $q$-ary Spectral LP Bound -/

section SpectralLP

private lemma exists_isPrimitive_addChar_complex (F : Type*) [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  have : Algebra (ZMod p) F := ZMod.algebra F p
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
    Complex.isPrimitiveRoot_exp p hp.1.ne_zero
  let ψ₀ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ₀ : ψ₀.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  refine ⟨ψ₀.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom,
    AddChar.IsPrimitive.of_ne_one ?_⟩
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  exact AddChar.ne_one_iff.mpr ⟨a, fun h1 ↦
    ha ((hψ₀.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F a)).mp h1)⟩

private lemma sum_hammingSphere_one {ι F : Type*} [Fintype ι] [DecidableEq ι] [Fintype F]
    [DecidableEq F] {M : Type*} [AddCommMonoid M] (u : ι → F) (h : (ι → F) → M) :
    ∑ v ∈ hammingSphere u 1, h v =
      ∑ i : ι, ∑ a ∈ univ.erase (u i), h (Function.update u i a) := by
  have hbij : ∑ v ∈ hammingSphere u 1, h v =
      ∑ p : (Σ i : ι, {a : F // a ≠ u i}), h (Function.update u p.1 p.2.1) := by
    refine Eq.symm (sum_bij (fun p _ ↦ Function.update u p.1 p.2.1) ?_ ?_ ?_ fun _ _ ↦ rfl)
    · intro p _
      rw [mem_hammingSphere, hammingDist]
      have hfilt : (univ.filter fun j : ι ↦ u j ≠ Function.update u p.1 p.2.1 j) = {p.1} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        by_cases hj : j = p.1
        · subst hj; simpa using p.2.2.symm
        · simp [hj, Function.update_of_ne]
      rw [hfilt, card_singleton]
    · intro ⟨i₁, ⟨a₁, ha₁⟩⟩ _ ⟨i₂, ⟨a₂, ha₂⟩⟩ _ heq
      have h12 : i₁ = i₂ := by
        by_contra hne
        have hv := congrFun heq i₁
        rw [Function.update_self, Function.update_of_ne hne] at hv
        exact ha₁ hv
      subst h12
      have ha12 : a₁ = a₂ := by simpa using congrFun heq i₁
      subst ha12; rfl
    · intro v hv
      rw [mem_hammingSphere, hammingDist, card_eq_one] at hv
      rcases hv with ⟨i, hi⟩
      have hvi : v i ≠ u i := by
        have him : i ∈ univ.filter fun j : ι ↦ u j ≠ v j := by rw [hi]; simp
        exact ((mem_filter.mp him).2).symm
      refine ⟨⟨i, ⟨v i, hvi⟩⟩, mem_univ _, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hnot : j ∉ univ.filter fun k : ι ↦ u k ≠ v k := by rw [hi]; simp [hj]
        simp only [mem_filter, mem_univ, true_and, not_not] at hnot
        rw [Function.update_of_ne hj, hnot]
  rw [hbij, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ sum_bij (fun a _ ↦ a.1)
    (fun a _ ↦ mem_erase.mpr ⟨a.2, mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (mem_erase.mp ha).1⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_hammingSphere_one_comp_hammingNorm {ι F : Type*} [Fintype ι] [Fintype F]
    [DecidableEq F] [Zero F] (hq : 2 ≤ Fintype.card F) (u : ι → F) (g : ℕ → ℝ) :
    ∑ v ∈ hammingSphere u 1, g (hammingNorm v) =
      ((Fintype.card ι - hammingNorm u : ℕ) : ℝ) *
          (((Fintype.card F : ℝ) - 1) * g (hammingNorm u + 1)) +
        (hammingNorm u : ℝ) *
          (g (hammingNorm u - 1) + ((Fintype.card F : ℝ) - 2) * g (hammingNorm u)) := by
  classical
  rw [sum_hammingSphere_one]
  have hnorm_zero : ∀ {i} (_ : u i = 0) {a : F} (_ : a ≠ 0),
      hammingNorm (Function.update u i a) = hammingNorm u + 1 := fun {i} hui {a} ha ↦ by
    have hfilt : (univ.filter fun j : ι ↦ Function.update u i a j ≠ 0) =
        insert i (univ.filter fun j : ι ↦ u j ≠ 0) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hj : j = i
      · subst hj; simp [hui, ha]
      · simp [hj, Function.update_of_ne]
    rw [hammingNorm, hfilt, card_insert_of_notMem (by simp [hui]), hammingNorm]
  have hnorm_nz0 : ∀ {i} (_ : u i ≠ 0),
      hammingNorm (Function.update u i 0) = hammingNorm u - 1 := fun {i} hui ↦ by
    have hfilt : (univ.filter fun j : ι ↦ Function.update u i 0 j ≠ 0) =
        (univ.filter fun j : ι ↦ u j ≠ 0).erase i := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, Function.update_of_ne]
    rw [hammingNorm, hfilt, card_erase_of_mem (by simp [hui]), hammingNorm]
  have hnorm_nznz : ∀ {i} (_ : u i ≠ 0) {a : F} (_ : a ≠ 0),
      hammingNorm (Function.update u i a) = hammingNorm u := fun {i} hui {a} ha ↦ by
    have hfilt : (univ.filter fun j : ι ↦ Function.update u i a j ≠ 0) =
        univ.filter fun j : ι ↦ u j ≠ 0 := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      by_cases hj : j = i
      · subst hj; simp [hui, ha]
      · simp [hj, Function.update_of_ne]
    rw [hammingNorm, hfilt, hammingNorm]
  have hsplit : ∀ i : ι,
      ∑ a ∈ univ.erase (u i), g (hammingNorm (Function.update u i a)) =
        if u i = 0 then ((Fintype.card F : ℝ) - 1) * g (hammingNorm u + 1)
        else g (hammingNorm u - 1) + ((Fintype.card F : ℝ) - 2) * g (hammingNorm u) := by
    intro i; split_ifs with hui
    · rw [hui, sum_congr rfl fun a ha ↦ by rw [hnorm_zero hui (mem_erase.mp ha).1], sum_const,
        card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega),
        Nat.cast_one]
    · have h0mem : (0 : F) ∈ univ.erase (u i) := mem_erase.mpr ⟨Ne.symm hui, mem_univ _⟩
      rw [← add_sum_erase _ _ h0mem, hnorm_nz0 hui,
        sum_congr rfl fun a ha ↦ by rw [hnorm_nznz hui (mem_erase.mp ha).1], sum_const,
        card_erase_of_mem h0mem, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
  simp_rw [hsplit, ← sum_filter_add_sum_filter_not univ (fun i : ι ↦ u i = 0)]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ u i = 0)
  rw [card_univ] at hcard
  have hnorm : (univ.filter fun i : ι ↦ ¬u i = 0).card = hammingNorm u := rfl
  have h0card : (univ.filter fun i : ι ↦ u i = 0).card = Fintype.card ι - hammingNorm u := by omega
  have h1 : ∑ i ∈ univ.filter (fun i : ι ↦ u i = 0),
      (if u i = 0 then ((Fintype.card F : ℝ) - 1) * g (hammingNorm u + 1)
       else g (hammingNorm u - 1) + ((Fintype.card F : ℝ) - 2) * g (hammingNorm u)) =
      ((Fintype.card ι - hammingNorm u : ℕ) : ℝ) *
        (((Fintype.card F : ℝ) - 1) * g (hammingNorm u + 1)) := by
    rw [sum_congr rfl fun i hi ↦ ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.mp hi).2),
      sum_const, nsmul_eq_mul, h0card]
  have h2 : ∑ i ∈ univ.filter (fun i : ι ↦ ¬u i = 0),
      (if u i = 0 then ((Fintype.card F : ℝ) - 1) * g (hammingNorm u + 1)
       else g (hammingNorm u - 1) + ((Fintype.card F : ℝ) - 2) * g (hammingNorm u)) =
      (hammingNorm u : ℝ) *
        (g (hammingNorm u - 1) + ((Fintype.card F : ℝ) - 2) * g (hammingNorm u)) := by
    rw [sum_congr rfl fun i hi ↦ ite_eq_right_of_eq_false _ _ (eq_false (mem_filter.mp hi).2),
      sum_const, nsmul_eq_mul]; rfl
  rw [h1, h2]

private lemma sum_hammingSphere_zero_star_char {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (w : ι → F) :
    ∑ e ∈ hammingSphere (0 : ι → F) 1, star (ψ (w ⬝ᵥ e)) =
      ((Fintype.card F : ℂ) - 1) * (Fintype.card ι : ℂ) -
        (Fintype.card F : ℂ) * (hammingNorm w : ℂ) := by
  classical
  have hstar : ∀ z : F, star (ψ z) = ψ (-z) := fun z ↦ by
    rw [RCLike.star_def, AddChar.starComp_apply (CharP.char_is_prime F (ringChar F)).pos]; rfl
  rw [sum_hammingSphere_one]
  have hterm : ∀ i : ι,
      ∑ a ∈ univ.erase (0 : F), star (ψ (w ⬝ᵥ Function.update (0 : ι → F) i a)) =
        if w i = 0 then (Fintype.card F : ℂ) - 1 else -1 := fun i ↦ by
    have hupd : ∀ a : F, star (ψ (w ⬝ᵥ Function.update (0 : ι → F) i a)) = ψ ((-a) * w i) :=
      fun a ↦ by
        rw [hstar, ← dotProduct_neg]
        have hdot : (w ⬝ᵥ -(Function.update (0 : ι → F) i a)) = (-a) * w i := by
          simp only [dotProduct, Pi.neg_apply]
          rw [sum_eq_single i (fun j _ hj ↦ by simp [Function.update_of_ne hj]) (by simp)]
          simp [mul_comm]
        rw [hdot]
    simp_rw [hupd]
    have hneg_bij : ∑ a ∈ univ.erase (0 : F), ψ ((-a) * w i) =
        ∑ a ∈ univ.erase (0 : F), ψ (a * w i) :=
      sum_bij (fun a _ ↦ -a) (fun a ha ↦ mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ha).1,
        mem_univ _⟩) (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun a ha ↦ ⟨-a, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp ha).1, mem_univ _⟩,
          neg_neg a⟩) (fun _ _ ↦ rfl)
    rw [hneg_bij]
    have hfull := AddChar.sum_mulShift (w i) hψ
    rw [← add_sum_erase univ _ (mem_univ (0 : F))] at hfull
    simp only [zero_mul, AddChar.map_zero_eq_one] at hfull
    rw [eq_sub_of_add_eq' hfull]
    split_ifs <;> ring
  simp_rw [Pi.zero_apply, hterm, ← sum_filter_add_sum_filter_not univ (fun i : ι ↦ w i = 0)]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i ↦ w i = 0)
  rw [card_univ] at hcard
  have hnorm : (univ.filter fun i : ι ↦ ¬w i = 0).card = hammingNorm w := rfl
  have h0card : (univ.filter fun i : ι ↦ w i = 0).card = Fintype.card ι - hammingNorm w := by omega
  have h1 : ∑ i ∈ univ.filter (fun i : ι ↦ w i = 0),
      (if w i = 0 then (Fintype.card F : ℂ) - 1 else -1) =
      ((Fintype.card ι - hammingNorm w : ℕ) : ℂ) * ((Fintype.card F : ℂ) - 1) := by
    rw [sum_congr rfl fun i hi ↦ ite_eq_left_of_eq_true _ _ (eq_true (mem_filter.mp hi).2),
      sum_const, nsmul_eq_mul, h0card]
  have h2 : ∑ i ∈ univ.filter (fun i : ι ↦ ¬w i = 0),
      (if w i = 0 then (Fintype.card F : ℂ) - 1 else -1) = -(hammingNorm w : ℂ) := by
    rw [sum_congr rfl fun i hi ↦ ite_eq_right_of_eq_false _ _ (eq_false (mem_filter.mp hi).2),
      sum_const, nsmul_eq_mul]
    change (hammingNorm w : ℂ) * (-1 : ℂ) = -(hammingNorm w : ℂ); ring
  rw [h1, h2, Nat.cast_sub hammingNorm_le_card_fintype]; ring

/-- **Navon–Samorodnitsky / Barg–Nogin $q$-ary spectral linear-programming bound**: let `C` be a
nonempty finite code in `ι → F` over a finite field `F` of pairwise Hamming distance at least
`d ≥ 1`, and let `f : (ι → F) → ℝ` be a nonnegative function supported inside the Hamming ball of
radius `r`, positive at some word, satisfying `μ * f u ≤ ∑ v ∈ hammingSphere u 1, f v` whenever
`0 < f u`, with `(q - 1) * N - q * d < μ` where `q = |F|` and `N = |ι|`. Then
`|C| ≤ (q * d / (μ - ((q - 1) * N - q * d))) * |hammingBall 0 r|`. -/
theorem card_le_spectral_hammingBall_bound {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : Finset (ι → F)} (hCne : C.Nonempty) {d r : ℕ} (_hd : 1 ≤ d)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    {f : (ι → F) → ℝ} (hf_nonneg : ∀ u, 0 ≤ f u) (hf_pos : ∃ u, 0 < f u)
    (hf_supp : ∀ u, r < hammingNorm u → f u = 0) {μ : ℝ}
    (hf_eig : ∀ u, 0 < f u → μ * f u ≤ ∑ v ∈ hammingSphere u 1, f v)
    (hμ : ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) - (Fintype.card F : ℝ) * (d : ℝ) < μ) :
    (C.card : ℝ) ≤
      ((Fintype.card F : ℝ) * (d : ℝ) /
        (μ - (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) -
          (Fintype.card F : ℝ) * (d : ℝ)))) *
        ((hammingBall (0 : ι → F) r).card : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  set N : ℕ := Fintype.card ι
  let lam₀ : ℝ := ((q : ℝ) - 1) * (N : ℝ) - (q : ℝ) * (d : ℝ)
  have hμ_lam : 0 < μ - lam₀ := sub_pos.mpr hμ
  have hshift_ge : ∀ w : ι → F, (μ - lam₀) * f w ≤ (∑ v ∈ hammingSphere w 1, f v) - lam₀ * f w :=
    fun w ↦ by
      rcases eq_or_lt_of_le (hf_nonneg w) with hw0 | hwpos
      · rw [← hw0, mul_zero, mul_zero, sub_zero]; exact sum_nonneg fun v _ ↦ hf_nonneg v
      · linarith [hf_eig w hwpos]
  let H : (ι → F) → ℝ := fun z ↦
    ∑ u : ι → F, f u * ((∑ v ∈ hammingSphere (u + z) 1, f v) - lam₀ * f (u + z))
  have hH_nonneg : ∀ z : ι → F, 0 ≤ H z := fun z ↦
    sum_nonneg fun u _ ↦
      mul_nonneg (hf_nonneg u)
        ((mul_nonneg hμ_lam.le (hf_nonneg (u + z))).trans (hshift_ge (u + z)))
  have hH0 : (μ - lam₀) * ∑ u : ι → F, f u ^ 2 ≤ H 0 := by
    rw [mul_sum]; refine sum_le_sum fun u _ ↦ ?_; simp only [add_zero]
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (hshift_ge u) (hf_nonneg u))
  obtain ⟨ψ, hψ⟩ := exists_isPrimitive_addChar_complex F
  let χ : (ι → F) → (ι → F) → ℂ := fun w z ↦ ψ (w ⬝ᵥ z)
  have hχ_add_r : ∀ w z₁ z₂, χ w (z₁ + z₂) = χ w z₁ * χ w z₂ := fun _ _ _ ↦ by
    simp [χ, dotProduct_add, AddChar.map_add_eq_mul]
  have hχ_star : ∀ w z, star (χ w z) = χ (-w) z := fun w z ↦ by
    simp only [χ, neg_dotProduct]
    rw [RCLike.star_def, AddChar.starComp_apply (CharP.char_is_prime F (ringChar F)).pos]; rfl
  have hχ_sub_l : ∀ w₁ w₂ z, χ (w₁ - w₂) z = χ w₁ z * star (χ w₂ z) := fun w₁ w₂ z ↦ by
    rw [sub_eq_add_neg]; simp only [χ, add_dotProduct, AddChar.map_add_eq_mul]
    rw [hχ_star]
  have hχ_star_r : ∀ w z, star (χ w z) = χ w (-z) := fun w z ↦ by
    rw [hχ_star]; dsimp only [χ]; rw [neg_dotProduct, ← dotProduct_neg]
  let S : (ι → F) → ℝ := fun z ↦ Complex.normSq (∑ x ∈ C, χ x z)
  have hlower : H 0 * (C.card : ℝ) ^ 2 ≤ ∑ z : ι → F, H z * S z := by
    have hS0 : S 0 = (C.card : ℝ) ^ 2 := by
      simp [S, χ, AddChar.map_zero_eq_one, Complex.normSq_natCast, sq]
    rw [← hS0]
    exact single_le_sum (f := fun z ↦ H z * S z)
      (fun z _ ↦ mul_nonneg (hH_nonneg z) (Complex.normSq_nonneg _)) (mem_univ 0)
  let E₁ : Finset (ι → F) := hammingSphere (0 : ι → F) 1
  have h_sphere_shift : ∀ w : ι → F, ∑ v ∈ hammingSphere w 1, f v = ∑ e ∈ E₁, f (w + e) := fun w ↦
    sum_bij (fun v _ ↦ v - w)
      (fun v hv ↦ by
        rw [mem_hammingSphere] at hv ⊢
        rw [hammingDist_zero_left, ← hammingDist_eq_hammingNorm_sub', hv])
      (fun _ _ _ _ h ↦ sub_left_injective h)
      (fun e he ↦ ⟨w + e, by
        rw [mem_hammingSphere, hammingDist_zero_left] at he
        rw [mem_hammingSphere, hammingDist_eq_hammingNorm_sub']; simpa using he, by simp⟩)
      fun _ _ ↦ by simp
  have hΦ_eq : ∀ w : ι → F, (∑ z : ι → F, (H z : ℂ) * χ w z) =
      (((q : ℝ) * ((d : ℝ) - (hammingNorm w : ℝ)) *
        Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ w u) : ℝ) : ℂ) := by
    intro w
    have hH_rew : ∀ z : ι → F, (H z : ℂ) =
        ∑ u : ι → F, (f u : ℂ) * ((∑ e ∈ E₁, (f (u + z + e) : ℂ)) - (lam₀ : ℂ) * (f (u + z) : ℂ)) :=
      fun z ↦ by
        simp only [H, h_sphere_shift, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub]
    simp_rw [hH_rew, sum_mul]; rw [sum_comm]
    have hinner : ∀ u : ι → F,
        (∑ z : ι → F, (f u : ℂ) * ((∑ e ∈ E₁, (f (u + z + e) : ℂ)) -
            (lam₀ : ℂ) * (f (u + z) : ℂ)) * χ w z) =
          ((f u : ℂ) * star (χ w u)) *
            ((((q : ℝ) * ((d : ℝ) - (hammingNorm w : ℝ)) : ℝ) : ℂ) *
              (∑ y : ι → F, (f y : ℂ) * χ w y)) := fun u ↦ by
      have hshift :
          ∑ z : ι → F, (f u : ℂ) * ((∑ e ∈ E₁, (f (u + z + e) : ℂ)) -
              (lam₀ : ℂ) * (f (u + z) : ℂ)) * χ w z =
            ((f u : ℂ) * star (χ w u)) *
              ∑ y : ι → F, ((∑ e ∈ E₁, (f (y + e) : ℂ)) - (lam₀ : ℂ) * (f y : ℂ)) * χ w y := by
        rw [mul_sum]
        refine sum_bij (fun z _ ↦ u + z) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ add_left_cancel h) (fun y _ ↦ ⟨y - u, mem_univ _, by simp⟩) fun z _ ↦ ?_
        rw [show χ w z = star (χ w u) * χ w (u + z) by
          rw [hχ_star_r, ← hχ_add_r, neg_add_cancel_left]]
        ring
      rw [hshift]; congr 1
      simp_rw [sub_mul, sum_sub_distrib, sum_mul]; rw [sum_comm]
      have he_sum : ∑ e ∈ E₁, ∑ y : ι → F, (f (y + e) : ℂ) * χ w y =
          (∑ e ∈ E₁, star (χ w e)) * ∑ v : ι → F, (f v : ℂ) * χ w v := by
        rw [sum_mul]; refine sum_congr rfl fun e _ ↦ ?_; rw [mul_sum]
        refine sum_bij (fun y _ ↦ y + e) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun v _ ↦ ⟨v - e, mem_univ _, by simp⟩) fun y _ ↦ ?_
        rw [show χ w y = star (χ w e) * χ w (y + e) by
          rw [hχ_star_r, ← hχ_add_r, add_comm y e, neg_add_cancel_left]]
        ring
      have hlam : ∑ y : ι → F, (lam₀ : ℂ) * (f y : ℂ) * χ w y =
          (lam₀ : ℂ) * ∑ y : ι → F, (f y : ℂ) * χ w y := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [he_sum, hlam, sum_hammingSphere_zero_star_char hψ w, ← sub_mul]
      congr 1; simp only [lam₀, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
        Complex.ofReal_one]; ring
    simp_rw [hinner, ← sum_mul]
    have hconj : ∑ u : ι → F, (f u : ℂ) * star (χ w u) = star (∑ u : ι → F, (f u : ℂ) * χ w u) := by
      simp [star_sum]
    have hnormSq : star (∑ u : ι → F, (f u : ℂ) * χ w u) * (∑ u : ι → F, (f u : ℂ) * χ w u) =
        (Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ w u) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hconj, mul_left_comm, hnormSq]; push_cast; ring
  have hsum_eq : (∑ z : ι → F, H z * S z : ℝ) =
      ∑ x ∈ C, ∑ y ∈ C, (q : ℝ) * ((d : ℝ) - (hammingNorm (x - y) : ℝ)) *
        Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ (x - y) u) := by
    refine Complex.ofReal_injective ?_
    have hS_rew : ∀ z : ι → F, (S z : ℂ) = ∑ x ∈ C, ∑ y ∈ C, χ (x - y) z := fun z ↦ by
      rw [show (S z : ℂ) = (∑ x ∈ C, χ x z) * star (∑ y ∈ C, χ y z) by
        simp only [S, ← Complex.mul_conj, Complex.star_def]]
      rw [star_sum, sum_mul]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun y _ ↦ (hχ_sub_l x y z).symm
    simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, hS_rew, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_; rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ by rw [hΦ_eq (x - y)]; push_cast; rfl
  have hupper : ∑ z : ι → F, H z * S z ≤
      (C.card : ℝ) * (q : ℝ) * (d : ℝ) * (∑ u : ι → F, f u) ^ 2 := by
    rw [hsum_eq]
    have hdiag : ∀ x ∈ C, (∑ y ∈ C, (q : ℝ) * ((d : ℝ) - (hammingNorm (x - y) : ℝ)) *
        Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ (x - y) u)) ≤
        (q : ℝ) * (d : ℝ) * (∑ u : ι → F, f u) ^ 2 := fun x hx ↦ by
      rw [← add_sum_erase C _ hx]
      have hxx : (q : ℝ) * ((d : ℝ) - (hammingNorm (x - x) : ℝ)) *
          Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ (x - x) u) =
          (q : ℝ) * (d : ℝ) * (∑ u : ι → F, f u) ^ 2 := by
        simp only [sub_self, hammingNorm_zero, Nat.cast_zero, sub_zero, χ, zero_dotProduct,
          AddChar.map_zero_eq_one, mul_one, ← Complex.ofReal_sum, Complex.normSq_ofReal, sq]
      have hoff : ∑ y ∈ C.erase x, (q : ℝ) * ((d : ℝ) - (hammingNorm (x - y) : ℝ)) *
          Complex.normSq (∑ u : ι → F, (f u : ℂ) * χ (x - y) u) ≤ 0 :=
        sum_nonpos fun y hy ↦ by
          rcases mem_erase.mp hy with ⟨hyx, hyC⟩
          have hdist : (d : ℝ) ≤ (hammingNorm (x - y) : ℝ) := Nat.cast_le.mpr <| by
            rw [← hammingDist_eq_hammingNorm_sub]; exact hC x hx y hyC hyx.symm
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg q) (by linarith))
            (Complex.normSq_nonneg _)
      linarith
    exact (sum_le_sum hdiag).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring)
  let Br : Finset (ι → F) := hammingBall (0 : ι → F) r
  have hsum_supp : ∑ u : ι → F, f u = ∑ u ∈ Br, f u :=
    (sum_subset (subset_univ Br) fun u _ hu ↦
      hf_supp u (not_le.mp (by simpa [Br, mem_hammingBall, hammingDist_zero_left] using hu))).symm
  have hsq_supp : ∑ u : ι → F, f u ^ 2 = ∑ u ∈ Br, f u ^ 2 :=
    (sum_subset (subset_univ Br) fun u _ hu ↦ by
      rw [hf_supp u (not_le.mp (by simpa [Br, mem_hammingBall, hammingDist_zero_left] using hu)),
        zero_pow two_ne_zero]).symm
  have hcs : (∑ u : ι → F, f u) ^ 2 ≤ (Br.card : ℝ) * ∑ u : ι → F, f u ^ 2 := by
    rw [hsum_supp, hsq_supp]
    simpa [one_mul, one_pow, sum_const, nsmul_eq_mul] using
      sum_mul_sq_le_sq_mul_sq Br (fun _ ↦ (1 : ℝ)) f
  have hchain : (μ - lam₀) * (∑ u : ι → F, f u ^ 2) * (C.card : ℝ) ^ 2 ≤
      (C.card : ℝ) * ((q : ℝ) * (d : ℝ)) * ((Br.card : ℝ) * ∑ u : ι → F, f u ^ 2) := calc
    (μ - lam₀) * (∑ u : ι → F, f u ^ 2) * (C.card : ℝ) ^ 2
        ≤ H 0 * (C.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hH0 (sq_nonneg _)
    _ ≤ ∑ z : ι → F, H z * S z := hlower
    _ ≤ (C.card : ℝ) * (q : ℝ) * (d : ℝ) * (∑ u : ι → F, f u) ^ 2 := hupper
    _ ≤ (C.card : ℝ) * ((q : ℝ) * (d : ℝ)) * ((Br.card : ℝ) * ∑ u : ι → F, f u ^ 2) := by
      rw [mul_assoc (C.card : ℝ) (q : ℝ) (d : ℝ)]
      exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hssq_pos : 0 < ∑ u : ι → F, f u ^ 2 :=
    let ⟨u₀, hu₀⟩ := hf_pos
    lt_of_lt_of_le (sq_pos_of_pos hu₀) (single_le_sum (fun u _ ↦ sq_nonneg (f u)) (mem_univ u₀))
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ_lam]
  exact le_of_mul_le_mul_right (by nlinarith [hchain])
    (mul_pos (Nat.cast_pos.mpr hCne.card_pos) hssq_pos)

/-- Trigonometric radial shell test function supported on Hamming weights `m₀ + 1 ≤ wt(u) ≤ m₀ + L`
in `ι → F`. -/
def radialTrigTestFun (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (m₀ L : ℕ) (u : ι → F) : ℝ :=
  let γ := Real.sqrt (((m₀ : ℝ) + 1) /
    (((Fintype.card ι : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((Fintype.card F : ℝ) - 1)))
  let k := hammingNorm u
  if m₀ + 1 ≤ k ∧ k ≤ m₀ + L then
    γ ^ (k - m₀) * Real.sin (Real.pi * ((k - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1))
  else 0

/-- Definitional formula for `InformationTheory.radialTrigTestFun`. -/
theorem radialTrigTestFun_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (m₀ L : ℕ) :
    radialTrigTestFun F (ι := ι) m₀ L = fun u ↦
      let γ := Real.sqrt (((m₀ : ℝ) + 1) /
        (((Fintype.card ι : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((Fintype.card F : ℝ) - 1)))
      let k := hammingNorm u
      if m₀ + 1 ≤ k ∧ k ≤ m₀ + L then
        γ ^ (k - m₀) * Real.sin (Real.pi * ((k - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1))
      else 0 :=
  rfl

/-- Applied evaluation formula for `InformationTheory.radialTrigTestFun`. -/
@[simp, grind =]
theorem radialTrigTestFun_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (m₀ L : ℕ) (u : ι → F) :
    radialTrigTestFun F m₀ L u =
      let γ := Real.sqrt (((m₀ : ℝ) + 1) /
        (((Fintype.card ι : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((Fintype.card F : ℝ) - 1)))
      let k := hammingNorm u
      if m₀ + 1 ≤ k ∧ k ≤ m₀ + L then
        γ ^ (k - m₀) * Real.sin (Real.pi * ((k - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1))
      else 0 :=
  rfl

/-- Rayleigh lower bound `(m₀ + 1)(q - 2) + 2 √((m₀ + 1)(N - m₀ - L)(q - 1)) cos (π / (L + 1))`
for `radialTrigTestFun`. -/
def radialTrigEigenvalue (q N m₀ L : ℕ) : ℝ :=
  ((m₀ : ℝ) + 1) * ((q : ℝ) - 2) +
    2 * Real.sqrt (((m₀ : ℝ) + 1) * ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) *
      Real.cos (Real.pi / ((L : ℝ) + 1))

/-- Definitional formula for `InformationTheory.radialTrigEigenvalue`. -/
theorem radialTrigEigenvalue_def (q N m₀ L : ℕ) :
    radialTrigEigenvalue q N m₀ L =
      ((m₀ : ℝ) + 1) * ((q : ℝ) - 2) +
        2 * Real.sqrt (((m₀ : ℝ) + 1) * ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) *
          Real.cos (Real.pi / ((L : ℝ) + 1)) :=
  rfl

/-- `radialTrigTestFun F m₀ L` is everywhere nonnegative. -/
theorem radialTrigTestFun_nonneg (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (m₀ L : ℕ) (u : ι → F) :
    0 ≤ radialTrigTestFun F m₀ L u := by
  rw [radialTrigTestFun_apply]; dsimp only
  split_ifs with hk
  · refine mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    have hle : ((hammingNorm u - m₀ : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
      have : hammingNorm u - m₀ ≤ L := by omega
      exact_mod_cast (this.trans (Nat.le_succ L))
    calc
      Real.pi * ((hammingNorm u - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1)
          ≤ Real.pi * ((L : ℝ) + 1) / ((L : ℝ) + 1) := by gcongr
      _ = Real.pi := by field_simp
  · exact le_rfl

/-- Whenever `1 ≤ L` and `m₀ + L < Fintype.card ι`, `radialTrigTestFun F m₀ L` is strictly
positive at some word. -/
theorem exists_radialTrigTestFun_pos (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] {m₀ L : ℕ} (hL : 1 ≤ L) (hN : m₀ + L < Fintype.card ι) :
    ∃ u : ι → F, 0 < radialTrigTestFun F m₀ L u := by
  classical
  have hcard_le : m₀ + 1 ≤ (univ : Finset ι).card := by rw [card_univ]; omega
  obtain ⟨S, -, hScard⟩ := exists_subset_card_eq hcard_le
  let u : ι → F := fun i ↦ if i ∈ S then 1 else 0
  have hu_norm : hammingNorm u = m₀ + 1 := by
    rw [hammingNorm, show (univ.filter fun i : ι ↦ u i ≠ 0) = S by ext i; simp [u], hScard]
  refine ⟨u, ?_⟩
  rw [radialTrigTestFun_apply]; dsimp only
  split_ifs with hk
  · rw [hu_norm, Nat.add_sub_cancel_left]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hden : 0 < ((Fintype.card ι : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((Fintype.card F : ℝ) - 1) := by
      have h1 : (0 : ℝ) < (Fintype.card ι : ℝ) - (m₀ : ℝ) - (L : ℝ) := by
        have : ((m₀ + L : ℕ) : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_lt.mpr hN
        push_cast at this; linarith
      have h2 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_le.mpr hq; linarith
      exact mul_pos h1 h2
    have hsin : 0 < Real.sin (Real.pi * ((1 : ℕ) : ℝ) / ((L : ℝ) + 1)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hL1 : (1 : ℝ) < (L : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      simpa using (div_lt_self Real.pi_pos hL1)
    exact mul_pos (pow_pos (Real.sqrt_pos.mpr (div_pos (by positivity) hden)) 1) hsin
  · omega

/-- `radialTrigTestFun F m₀ L` vanishes outside the closed Hamming ball of radius `m₀ + L`. -/
theorem radialTrigTestFun_eq_zero_of_lt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ι : Type*} [Fintype ι] (m₀ L : ℕ) {u : ι → F} (hu : m₀ + L < hammingNorm u) :
    radialTrigTestFun F m₀ L u = 0 := by
  rw [radialTrigTestFun_apply]; dsimp only; split_ifs <;> [omega; rfl]

/-- On its support (`0 < radialTrigTestFun F m₀ L u`), `radialTrigTestFun` satisfies the Rayleigh
inequality with eigenvalue lower bound `radialTrigEigenvalue |F| |ι| m₀ L`. -/
theorem radialTrigEigenvalue_mul_le_sum_hammingSphere (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {ι : Type*} [Fintype ι] {m₀ L : ℕ} (hL : 1 ≤ L)
    (hN : m₀ + L < Fintype.card ι) {u : ι → F} (hu : 0 < radialTrigTestFun F m₀ L u) :
    radialTrigEigenvalue (Fintype.card F) (Fintype.card ι) m₀ L *
        radialTrigTestFun F m₀ L u ≤
      ∑ v ∈ hammingSphere u 1, radialTrigTestFun F m₀ L v := by
  classical
  set q : ℕ := Fintype.card F
  set N : ℕ := Fintype.card ι
  have hq : 2 ≤ q := Fintype.one_lt_card
  set γ : ℝ := Real.sqrt (((m₀ : ℝ) + 1) / (((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)))
  let g : ℕ → ℝ := fun k ↦
    if m₀ + 1 ≤ k ∧ k ≤ m₀ + L then
      γ ^ (k - m₀) * Real.sin (Real.pi * ((k - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1))
    else 0
  have hfg : ∀ v : ι → F, radialTrigTestFun F m₀ L v = g (hammingNorm v) := fun _ ↦ rfl
  simp_rw [hfg] at hu ⊢
  rw [sum_hammingSphere_one_comp_hammingNorm hq]
  have hk_mem : m₀ + 1 ≤ hammingNorm u ∧ hammingNorm u ≤ m₀ + L := by
    by_cases hk : m₀ + 1 ≤ hammingNorm u ∧ hammingNorm u ≤ m₀ + L
    · exact hk
    · exfalso; dsimp only [g] at hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hk)] at hu; exact lt_irrefl 0 hu
  set k : ℕ := hammingNorm u
  set j : ℕ := k - m₀
  have hj_lo : 1 ≤ j := by omega
  have hA_pos : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hB_pos : (0 : ℝ) < ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) := by
    have h1 : (0 : ℝ) < (N : ℝ) - (m₀ : ℝ) - (L : ℝ) := by
      have : ((m₀ + L : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hN; push_cast at this; linarith
    have h2 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
    exact mul_pos h1 h2
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos hA_pos hB_pos)
  have hg_nonneg : ∀ t : ℕ, 0 ≤ g t := fun t ↦ by
    dsimp [g]; split_ifs with ht
    · refine mul_nonneg (pow_nonneg hγ_pos.le _)
        (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have ht' : ((t - m₀ : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
        have : t - m₀ ≤ L := by omega
        exact_mod_cast (this.trans (Nat.le_succ L))
      calc
        Real.pi * ((t - m₀ : ℕ) : ℝ) / ((L : ℝ) + 1) ≤ Real.pi * ((L : ℝ) + 1) / ((L : ℝ) + 1) := by
          gcongr
        _ = Real.pi := by field_simp
    · exact le_rfl
  have hgk_eq : g k = γ ^ j * Real.sin (Real.pi * (j : ℝ) / ((L : ℝ) + 1)) := by
    dsimp [g]; rw [ite_eq_left_of_eq_true _ _ (eq_true hk_mem)]
  have hgk_sub :
      g (k - 1) = γ ^ (j - 1) * Real.sin (Real.pi * ((j - 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) := by
    dsimp [g]; split_ifs with h
    · rw [show k - 1 - m₀ = j - 1 by omega]
    · have hj1 : j = 1 := by omega
      simp [hj1]
  have hgk_add :
      g (k + 1) = γ ^ (j + 1) * Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) := by
    dsimp [g]; split_ifs with h
    · rw [show k + 1 - m₀ = j + 1 by omega]
    · have hjL : j = L := by omega
      rw [hjL, show Real.pi * ((L + 1 : ℕ) : ℝ) / ((L : ℝ) + 1) = Real.pi by push_cast; field_simp,
        Real.sin_pi, mul_zero]
  have hterm1 : ((m₀ : ℝ) + 1) * ((q : ℝ) - 2) * g k ≤ (k : ℝ) * (((q : ℝ) - 2) * g k) := by
    have hm_le : (m₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_mem.1
    have hq2 : 0 ≤ (q : ℝ) - 2 := by have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
    calc
      ((m₀ : ℝ) + 1) * ((q : ℝ) - 2) * g k ≤ (k : ℝ) * ((q : ℝ) - 2) * g k := by gcongr
      _ = (k : ℝ) * (((q : ℝ) - 2) * g k) := by ring
  have hterm2 : ((m₀ : ℝ) + 1) * g (k - 1) ≤ (k : ℝ) * g (k - 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk_mem.1) (hg_nonneg (k - 1))
  have hterm3 : ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) * g (k + 1) ≤
      ((N - k : ℕ) : ℝ) * (((q : ℝ) - 1) * g (k + 1)) := by
    have hN_le : (N : ℝ) - (m₀ : ℝ) - (L : ℝ) ≤ ((N - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ N)]
      have : (k : ℝ) ≤ (m₀ : ℝ) + (L : ℝ) := by exact_mod_cast hk_mem.2
      linarith
    have hq1 : 0 ≤ (q : ℝ) - 1 := by have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
    calc
      ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) * g (k + 1)
          ≤ ((N - k : ℕ) : ℝ) * ((q : ℝ) - 1) * g (k + 1) := by gcongr; exact hg_nonneg (k + 1)
      _ = ((N - k : ℕ) : ℝ) * (((q : ℝ) - 1) * g (k + 1)) := by ring
  set Rsq : ℝ := Real.sqrt (((m₀ : ℝ) + 1) * ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1))
  have hγ_div : γ = Real.sqrt ((m₀ : ℝ) + 1) /
      Real.sqrt (((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) := Real.sqrt_div hA_pos.le _
  have hRsq_mul : Rsq = Real.sqrt ((m₀ : ℝ) + 1) *
      Real.sqrt (((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) := by
    dsimp only [Rsq]; rw [mul_assoc, Real.sqrt_mul hA_pos.le]
  have hsqrtB_ne : Real.sqrt (((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) ≠ 0 :=
    (Real.sqrt_pos.mpr hB_pos).ne'
  have hA_γ : ((m₀ : ℝ) + 1) * γ ^ (j - 1) = Rsq * γ ^ j := by
    rw [show γ ^ j = γ ^ (j - 1) * γ by rw [← pow_succ, Nat.sub_add_cancel hj_lo]]
    have hsq : Rsq * γ = (m₀ : ℝ) + 1 := by
      rw [hRsq_mul, hγ_div]; field_simp [hsqrtB_ne]; rw [Real.sq_sqrt hA_pos.le]
    calc
      ((m₀ : ℝ) + 1) * γ ^ (j - 1) = (Rsq * γ) * γ ^ (j - 1) := by rw [hsq]
      _ = Rsq * (γ ^ (j - 1) * γ) := by ring
  have hB_γ : ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) * γ ^ (j + 1) = Rsq * γ ^ j := by
    rw [pow_succ]
    have hsq : (((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) * γ = Rsq := by
      rw [hRsq_mul, hγ_div]; field_simp [hsqrtB_ne]; rw [Real.sq_sqrt hB_pos.le]
    calc
      ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) * (γ ^ j * γ) =
          ((((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1)) * γ) * γ ^ j := by ring
      _ = Rsq * γ ^ j := by rw [hsq]
  have hsin_sum : Real.sin (Real.pi * ((j - 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) +
      Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) =
      2 * Real.sin (Real.pi * (j : ℝ) / ((L : ℝ) + 1)) * Real.cos (Real.pi / ((L : ℝ) + 1)) := by
    rw [show Real.pi * ((j - 1 : ℕ) : ℝ) / ((L : ℝ) + 1) =
        Real.pi * (j : ℝ) / ((L : ℝ) + 1) - Real.pi / ((L : ℝ) + 1) by
      rw [Nat.cast_sub hj_lo, Nat.cast_one]; ring,
      show Real.pi * ((j + 1 : ℕ) : ℝ) / ((L : ℝ) + 1) =
        Real.pi * (j : ℝ) / ((L : ℝ) + 1) + Real.pi / ((L : ℝ) + 1) by push_cast; ring,
      Real.sin_sub, Real.sin_add]; ring
  have hsum23 :
      ((m₀ : ℝ) + 1) * g (k - 1) + ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * ((q : ℝ) - 1) * g (k + 1) =
        2 * Rsq * Real.cos (Real.pi / ((L : ℝ) + 1)) * g k := by
    rw [hgk_sub, hgk_add, hgk_eq, ← mul_assoc, hA_γ, ← mul_assoc, hB_γ]
    calc
      Rsq * γ ^ j * Real.sin (Real.pi * ((j - 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) +
          Rsq * γ ^ j * Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / ((L : ℝ) + 1))
          = (Rsq * γ ^ j) * (Real.sin (Real.pi * ((j - 1 : ℕ) : ℝ) / ((L : ℝ) + 1)) +
              Real.sin (Real.pi * ((j + 1 : ℕ) : ℝ) / ((L : ℝ) + 1))) := by ring
      _ = 2 * Rsq * Real.cos (Real.pi / ((L : ℝ) + 1)) *
            (γ ^ j * Real.sin (Real.pi * (j : ℝ) / ((L : ℝ) + 1))) := by rw [hsin_sum]; ring
  rw [radialTrigEigenvalue_def]; linarith [hterm1, hterm2, hterm3, hsum23]

/-- **Spectral LP bound specialized to `radialTrigTestFun`**: for any nonempty code `C ⊆ ι → F`
with pairwise distance `≥ d ≥ 1` and parameters `1 ≤ L`, `m₀ + L < |ι|` satisfying
`(|F| - 1) * |ι| - |F| * d < radialTrigEigenvalue |F| |ι| m₀ L`, one has
`|C| ≤ (|F| * d / (μ - ((|F| - 1) * |ι| - |F| * d))) * |hammingBall 0 (m₀ + L)|`. -/
theorem card_le_spectral_hammingBall_radialTrig {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : Finset (ι → F)} (hCne : C.Nonempty) {d m₀ L : ℕ}
    (hd : 1 ≤ d) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hL : 1 ≤ L) (hN : m₀ + L < Fintype.card ι)
    (hμ : ((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) - (Fintype.card F : ℝ) * (d : ℝ) <
      radialTrigEigenvalue (Fintype.card F) (Fintype.card ι) m₀ L) :
    (C.card : ℝ) ≤
      ((Fintype.card F : ℝ) * (d : ℝ) /
        (radialTrigEigenvalue (Fintype.card F) (Fintype.card ι) m₀ L -
          (((Fintype.card F : ℝ) - 1) * (Fintype.card ι : ℝ) -
            (Fintype.card F : ℝ) * (d : ℝ)))) *
        ((hammingBall (0 : ι → F) (m₀ + L)).card : ℝ) :=
  card_le_spectral_hammingBall_bound hCne hd hC (radialTrigTestFun_nonneg F m₀ L)
    (exists_radialTrigTestFun_pos F hL hN) (fun _ hu ↦ radialTrigTestFun_eq_zero_of_lt F m₀ L hu)
    (fun _ hu ↦ radialTrigEigenvalue_mul_le_sum_hammingSphere F hL hN hu) hμ

end SpectralLP

/-! ### 4. Ternary $1$-Minimal Code Upper Bound -/

section TernaryMinimalUpper

private lemma card_hammingBall_zmod_three_le {N r : ℕ} (hrN : r ≤ N) :
    ((hammingBall (0 : Fin N → ZMod 3) r).card : ℝ) ≤
      (36 : ℝ) ^ (r : ℝ) * (19 / 18 : ℝ) ^ (N : ℝ) := by
  rw [card_hammingBall, ZMod.card, Fintype.card_fin, hammingBallVolume_def,
    show 3 - 1 = 2 by rfl]
  push_cast
  have hterm : ∀ w ∈ range (r + 1), (N.choose w : ℝ) * (2 : ℝ) ^ w ≤
      (36 : ℝ) ^ r * ((N.choose w : ℝ) * (1 / 18 : ℝ) ^ w * (1 : ℝ) ^ (N - w)) := fun w hw ↦ by
    have hwr : w ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hw)
    rw [one_pow, mul_one]
    have hpow : (2 : ℝ) ^ w ≤ (36 : ℝ) ^ r * (1 / 18 : ℝ) ^ w := calc
      (2 : ℝ) ^ w = (36 : ℝ) ^ w * ((2 : ℝ) / 36) ^ w := by
        rw [div_pow, ← mul_div_assoc, mul_comm ((36 : ℝ) ^ w),
          mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ (36 : ℝ) ^ r * (1 / 18 : ℝ) ^ w := by
        rw [show (2 : ℝ) / 36 = 1 / 18 by norm_num]
        gcongr; norm_num
    calc
      (N.choose w : ℝ) * (2 : ℝ) ^ w ≤ (N.choose w : ℝ) * ((36 : ℝ) ^ r * (1 / 18 : ℝ) ^ w) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (36 : ℝ) ^ r * ((N.choose w : ℝ) * (1 / 18 : ℝ) ^ w) := by ring
  have hsum_le : ∑ w ∈ range (r + 1), (N.choose w : ℝ) * (2 : ℝ) ^ w ≤
      (36 : ℝ) ^ r * ∑ w ∈ range (r + 1),
        (N.choose w : ℝ) * (1 / 18 : ℝ) ^ w * (1 : ℝ) ^ (N - w) := by
    rw [mul_sum]; exact sum_le_sum hterm
  have hsub : ∑ w ∈ range (r + 1), (N.choose w : ℝ) * (1 / 18 : ℝ) ^ w * (1 : ℝ) ^ (N - w) ≤
      (19 / 18 : ℝ) ^ N := by
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hrN))
      fun _ _ _ ↦ by positivity).trans_eq ?_
    have hadd := add_pow (1 / 18 : ℝ) (1 : ℝ) N
    rw [show (1 / 18 : ℝ) + 1 = 19 / 18 by norm_num] at hadd
    rw [hadd]; exact sum_congr rfl fun _ _ ↦ by ring
  calc
    ∑ w ∈ range (r + 1), (N.choose w : ℝ) * (2 : ℝ) ^ w
        ≤ (36 : ℝ) ^ r * (19 / 18 : ℝ) ^ N :=
      hsum_le.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = (36 : ℝ) ^ (r : ℝ) * (19 / 18 : ℝ) ^ (N : ℝ) := by rw [Real.rpow_natCast, Real.rpow_natCast]

private lemma card_hammingBall_zmod_three_floor_le {N : ℕ} :
    ((hammingBall (0 : Fin N → ZMod 3) (Nat.floor ((7 / 134 : ℝ) * N))).card : ℝ) ≤
      (3 : ℝ) ^ ((N : ℝ) / 4.55) := by
  set r : ℕ := Nat.floor ((7 / 134 : ℝ) * N)
  have hr_le_real : (r : ℝ) ≤ (7 / 134 : ℝ) * N := Nat.floor_le (by positivity)
  have hrN : r ≤ N := by
    have hr_le_N : (r : ℝ) ≤ (N : ℝ) := hr_le_real.trans (by linarith)
    exact_mod_cast hr_le_N
  have h36 : (36 : ℝ) ^ (r : ℝ) ≤ ((36 : ℝ) ^ ((7 : ℝ) / 134)) ^ (N : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 36) hr_le_real
    rwa [Real.rpow_mul (by norm_num)] at hpow
  have hbase1 : (36 : ℝ) ^ ((7 : ℝ) / 134) < 120604 / 100000 := by
    refine lt_of_pow_lt_pow_left₀ 134 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((7 : ℝ) / 134) * ((134 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hbase2 : (120604 / 100000 : ℝ) * (19 / 18) < (3 : ℝ) ^ ((20 : ℝ) / 91) := by
    refine lt_of_pow_lt_pow_left₀ 91 (Real.rpow_nonneg (by norm_num) _) ?_
    conv_rhs =>
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((20 : ℝ) / 91)) 91, ← Real.rpow_mul (by norm_num),
        show ((20 : ℝ) / 91) * ((91 : ℕ) : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc
    ((hammingBall (0 : Fin N → ZMod 3) r).card : ℝ)
        ≤ (36 : ℝ) ^ (r : ℝ) * (19 / 18 : ℝ) ^ (N : ℝ) := card_hammingBall_zmod_three_le hrN
    _ ≤ ((36 : ℝ) ^ ((7 : ℝ) / 134)) ^ (N : ℝ) * (19 / 18 : ℝ) ^ (N : ℝ) :=
      mul_le_mul_of_nonneg_right h36 (Real.rpow_nonneg (by norm_num) _)
    _ = ((36 : ℝ) ^ ((7 : ℝ) / 134) * (19 / 18 : ℝ)) ^ (N : ℝ) :=
      (Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (by norm_num)).symm
    _ ≤ ((120604 / 100000 : ℝ) * (19 / 18)) ^ (N : ℝ) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right hbase1.le (by norm_num)) hN_nonneg
    _ ≤ ((3 : ℝ) ^ ((20 : ℝ) / 91)) ^ (N : ℝ) :=
      Real.rpow_le_rpow (by positivity) hbase2.le hN_nonneg
    _ = (3 : ℝ) ^ ((N : ℝ) / 4.55) := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1; norm_num; ring

/-- **Ternary $1$-minimal linear code upper bound**: there exists an absolute constant `c > 0`
such that for every block length `N : ℕ` and every $1$-minimal ternary linear code
`C : LinearCode (ZMod 3) (Fin N)`, `Nat.card C ≤ c * 3 ^ (N / 4.55)`. -/
theorem exists_const_natCard_le_rpow_of_isMinimalCode_one_zmod_three :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (C : LinearCode (ZMod 3) (Fin N)),
      C.IsMinimalCode 1 → (Nat.card C : ℝ) ≤ c * (3 : ℝ) ^ ((N : ℝ) / 4.55) := by
  classical
  let N₀ : ℕ := 50000000
  refine ⟨(3 : ℝ) ^ N₀, by positivity, fun N C hC ↦ ?_⟩
  have hcardC : (Nat.card C : ℝ) = (3 : ℝ) ^ (Module.finrank (ZMod 3) C) := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := C)
    rw [Nat.card_zmod] at h; exact_mod_cast h
  by_cases hN_small : N < N₀
  · have hle_3N : (Nat.card C : ℝ) ≤ (3 : ℝ) ^ N := by
      rw [hcardC]
      exact pow_le_pow_right₀ (by norm_num) (by
        simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
          Submodule.finrank_le (R := ZMod 3) (M := Fin N → ZMod 3) C)
    have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ ((N : ℝ) / 4.55) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    calc
      (Nat.card C : ℝ) ≤ (3 : ℝ) ^ N₀ := hle_3N.trans (pow_le_pow_right₀ (by norm_num) hN_small.le)
      _ = (3 : ℝ) ^ N₀ * 1 := (mul_one _).symm
      _ ≤ (3 : ℝ) ^ N₀ * (3 : ℝ) ^ ((N : ℝ) / 4.55) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
  · have hN_large : N₀ ≤ N := Nat.le_of_not_lt hN_small
    set k : ℕ := Module.finrank (ZMod 3) C
    by_cases hk : (k : ℝ) ≤ (N : ℝ) / 4.55
    · have hk_pow : (Nat.card C : ℝ) ≤ (3 : ℝ) ^ ((N : ℝ) / 4.55) := by
        rw [hcardC, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
      exact hk_pow.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _)
        (one_le_pow₀ (by norm_num)))
    · have hk_gt : (20 / 91 : ℝ) * (N : ℝ) < (k : ℝ) := by
        rw [show (20 / 91 : ℝ) * (N : ℝ) = (N : ℝ) / 4.55 by norm_num; ring]
        exact lt_of_not_ge hk
      have hN_real : (50000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_large
      have hk2 : 2 ≤ k := by exact_mod_cast (by linarith only [hk_gt, hN_real] : (2 : ℝ) ≤ k)
      let Cfin : Finset (Fin N → ZMod 3) := (C : Set (Fin N → ZMod 3)).toFinset
      have hCfin_card : Cfin.card = Nat.card C := by
        rw [Set.toFinset_card, Nat.card_eq_fintype_card]; rfl
      set d : ℕ := 2 * k - 1
      have hd1 : 1 ≤ d := by omega
      have hC_dist : ∀ x ∈ Cfin, ∀ y ∈ Cfin, x ≠ y → d ≤ hammingDist x y := fun x hx y hy hxy ↦ by
        have hw := mul_pred_finrank_add_one_le_hammingNorm_of_isMinimalCode_one hC
          (C.sub_mem (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)) (sub_ne_zero.mpr hxy)
        rw [ZMod.card] at hw; rw [hammingDist_eq_hammingNorm_sub]; omega
      have hk_le_N : k ≤ N := by
        simpa [k, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
          Submodule.finrank_le (R := ZMod 3) (M := Fin N → ZMod 3) C
      have hd_le_N : d ≤ 2 * N := by omega
      let L : ℕ := 150
      let r : ℕ := Nat.floor ((7 / 134 : ℝ) * N)
      let m₀ : ℕ := r - L
      have hr_ge : 150 < r := by
        have hlt : ((151 : ℕ) : ℝ) ≤ (7 / 134 : ℝ) * (N : ℝ) := by
          norm_num; linarith only [hN_real]
        have := Nat.le_floor hlt; omega
      have hr_eq : m₀ + L = r := Nat.sub_add_cancel hr_ge.le
      have hr_lt_N : r < N := by
        have hr_le : (r : ℝ) ≤ (7 / 134 : ℝ) * N := Nat.floor_le (by positivity)
        exact_mod_cast (by linarith only [hr_le, hN_real] : (r : ℝ) < N)
      have hm₀_lt_N : m₀ + L < Fintype.card (Fin N) := by
        rw [Fintype.card_fin, hr_eq]; exact hr_lt_N
      have hm1_lb : (0.052235 : ℝ) * (N : ℝ) ≤ (m₀ : ℝ) + 1 := by
        have hr_gt : (7 / 134 : ℝ) * N - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
        have hm0_real : (m₀ : ℝ) = (r : ℝ) - 150 := by rw [Nat.cast_sub hr_ge.le]; rfl
        linarith only [hr_gt, hm0_real, hN_real]
      have hN_rem_lb : (127 / 134 : ℝ) * (N : ℝ) ≤ (N : ℝ) - (m₀ : ℝ) - (L : ℝ) := by
        have hr_le : (r : ℝ) ≤ (7 / 134 : ℝ) * N := Nat.floor_le (by positivity)
        have hm0_L : (m₀ : ℝ) + (L : ℝ) = (r : ℝ) := by exact_mod_cast hr_eq
        calc
          (127 / 134 : ℝ) * (N : ℝ) = (N : ℝ) - (7 / 134 : ℝ) * (N : ℝ) := by ring
          _ ≤ (N : ℝ) - (r : ℝ) := by linarith only [hr_le]
          _ = (N : ℝ) - (m₀ : ℝ) - (L : ℝ) := by rw [← hm0_L]; ring
      have hsqrt_lb : (0.31466 : ℝ) * (N : ℝ) ≤
          Real.sqrt (((m₀ : ℝ) + 1) * ((N : ℝ) - (m₀ : ℝ) - (L : ℝ)) * 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hprod1 := mul_le_mul hm1_lb hN_rem_lb (by positivity) (by positivity)
        have hcoef : (0.31466 : ℝ) ^ 2 ≤ 2 * (0.052235 : ℝ) * (127 / 134 : ℝ) := by norm_num
        nlinarith only [hprod1, hcoef, sq_nonneg (N : ℝ)]
      have hcos_lb : (0.99978 : ℝ) ≤ Real.cos (Real.pi / ((L : ℝ) + 1)) := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have harg : (Real.pi / ((L : ℝ) + 1)) ^ 2 ≤ ((3.15 : ℝ) / 151) ^ 2 :=
          sq_le_sq' (by linarith only [show (0 : ℝ) ≤ Real.pi / ((L : ℝ) + 1) by positivity])
            (by norm_num [L]; linarith only [hpi])
        have hcos1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / ((L : ℝ) + 1))
        linarith only [harg, hcos1, show (0.99978 : ℝ) ≤ 1 - ((3.15 : ℝ) / 151) ^ 2 / 2 by norm_num]
      let μ : ℝ := radialTrigEigenvalue 3 N m₀ L
      have hμ_lb : (0.681416 : ℝ) * (N : ℝ) ≤ μ := by
        simp only [μ, radialTrigEigenvalue_def]
        rw [show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, mul_one,
          show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
        have hmul_trig := mul_le_mul hsqrt_lb hcos_lb (by norm_num) (Real.sqrt_nonneg _)
        linarith only [hm1_lb, hmul_trig]
      let lam₀ : ℝ := ((3 : ℝ) - 1) * (N : ℝ) - (3 : ℝ) * (d : ℝ)
      have hlam₀_ub : lam₀ < (62 / 91 : ℝ) * (N : ℝ) + 3 := by
        have hd_real : (d : ℝ) = 2 * (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; rfl
        simp only [lam₀]; linarith only [hk_gt, hd_real]
      have hgap : (0.00005 : ℝ) * (N : ℝ) ≤ μ - lam₀ := by linarith only [hμ_lb, hlam₀_ub, hN_real]
      have hμ_lam : lam₀ < μ := by linarith only [hgap, hN_real]
      have hspec := card_le_spectral_hammingBall_radialTrig ⟨0, Set.mem_toFinset.mpr C.zero_mem⟩ hd1
        hC_dist (by norm_num [L]) hm₀_lt_N (by simpa [ZMod.card, Fintype.card_fin] using hμ_lam)
      rw [ZMod.card, Fintype.card_fin, hCfin_card, hr_eq] at hspec
      have hfrac_le : ((3 : ℝ) * (d : ℝ)) / (μ - lam₀) ≤ 120000 := by
        rw [div_le_iff₀ (sub_pos.mpr hμ_lam)]
        have hd_le_real : (d : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hd_le_N
        nlinarith only [hgap, hd_le_real]
      have hc_large : (120000 : ℝ) ≤ (3 : ℝ) ^ N₀ :=
        (by norm_num : (120000 : ℝ) ≤ (3 : ℝ) ^ 11).trans
          (pow_le_pow_right₀ (by norm_num) (by norm_num [N₀]))
      exact hspec.trans <|
        (mul_le_mul hfrac_le (card_hammingBall_zmod_three_floor_le (N := N)) (Nat.cast_nonneg _)
          (by norm_num)).trans
          (mul_le_mul_of_nonneg_right hc_large (Real.rpow_nonneg (by norm_num) _))

/-- `Fintype.card` formulation of
`InformationTheory.exists_const_natCard_le_rpow_of_isMinimalCode_one_zmod_three`. -/
theorem exists_const_fintypeCard_le_rpow_of_isMinimalCode_one_zmod_three :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (C : LinearCode (ZMod 3) (Fin N)) [Fintype C],
      C.IsMinimalCode 1 → (Fintype.card C : ℝ) ≤ c * (3 : ℝ) ^ ((N : ℝ) / 4.55) := by
  obtain ⟨c, hc0, hc⟩ := exists_const_natCard_le_rpow_of_isMinimalCode_one_zmod_three
  refine ⟨c, hc0, fun N C _ hC ↦ ?_⟩
  rw [← Nat.card_eq_fintype_card]; exact hc N C hC

end TernaryMinimalUpper

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive equality witness for Brouwer–Schrijver over `ZMod 3` in dimension `2`: the five-point
axis cross `{(0, 0), (1, 0), (2, 0), (0, 1), (0, 2)} ⊆ Fin 2 → ZMod 3` intersects every affine
line and attains exact equality `(|ZMod 3| - 1) * 2 + 1 = 5 = B.card`. -/
theorem brouwerSchrijver_witness_zmod_three :
    ∃ B : Finset (Fin 2 → ZMod 3),
      B.card = (Fintype.card (ZMod 3) - 1) * 2 + 1 ∧
        (∀ a : Fin 2 → ZMod 3, a ≠ 0 → ∀ c : ZMod 3, ∃ x ∈ B, ∑ j : Fin 2, a j * x j = c) := by
  let B : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2]}
  exact ⟨B, by decide, by decide⟩

/-- Negative sharpness witness for Brouwer–Schrijver over `ZMod 3` in dimension `2`: omitting the
origin leaves a `4`-point set (`(|ZMod 3| - 1) * 2 = 4`) that fails to intersect the affine line
`x₀ + x₁ = 0`. -/
theorem not_forall_sum_mul_eq_zmod_three_four :
    ∃ B : Finset (Fin 2 → ZMod 3),
      B.card = (Fintype.card (ZMod 3) - 1) * 2 ∧
        ¬ (∀ a : Fin 2 → ZMod 3, a ≠ 0 → ∀ c : ZMod 3, ∃ x ∈ B, ∑ j : Fin 2, a j * x j = c) := by
  let B : Finset (Fin 2 → ZMod 3) := {![1, 0], ![2, 0], ![0, 1], ![0, 2]}
  refine ⟨B, by decide, fun h ↦ ?_⟩
  obtain ⟨x, hxB, hx0⟩ := h ![1, 1] (by decide) 0
  exact (by decide : ∀ x ∈ ({![1, 0], ![2, 0], ![0, 1], ![0, 2]} : Finset (Fin 2 → ZMod 3)),
    ∑ j : Fin 2, ![1, 1] j * x j ≠ 0) x hxB hx0

/-- Positive `[Nontrivial]` witness: the ternary `[4, 2, 3]₃` tetracode `TauCeti.tetracode` is
$1$-minimal. -/
theorem isMinimalCode_one_tetracode : tetracode.IsMinimalCode 1 := by
  intro X Y hXC hYC hX hY hsub
  obtain ⟨x, hxne, hxspan⟩ := finrank_eq_one_iff'.mp hX
  obtain ⟨y, hyne, hyspan⟩ := finrank_eq_one_iff'.mp hY
  have hx0 : x.1 ≠ 0 := fun h ↦ hxne (Subtype.ext h)
  have hy0 : y.1 ≠ 0 := fun h ↦ hyne (Subtype.ext h)
  have hx_mem : (x.1 : Fin 4 → ZMod 3) ∈ tetracode := hXC x.2
  have hy_mem : (y.1 : Fin 4 → ZMod 3) ∈ tetracode := hYC y.2
  have hsupp : Function.support x.1 ⊆ Function.support y.1 := fun i hi ↦ by
    rcases Submodule.mem_coordSupport_iff.mp
        (hsub (Submodule.mem_coordSupport_iff.mpr ⟨x.1, x.2, hi⟩)) with ⟨w, hw, hwi⟩
    obtain ⟨t, ht⟩ := hyspan ⟨w, hw⟩
    have hweq : w = t • y.1 := (congrArg Subtype.val ht).symm
    rw [hweq, Pi.smul_apply, smul_eq_mul] at hwi
    exact right_ne_zero_of_mul hwi
  obtain ⟨hx2, hx3⟩ := (mem_tetracode_iff x.1).mp hx_mem
  obtain ⟨hy2, hy3⟩ := (mem_tetracode_iff y.1).mp hy_mem
  have hprop : ∀ a b : Fin 2 → ZMod 3, a ≠ 0 →
      (∀ i : Fin 4, ![a 0, a 1, a 0 + a 1, a 0 - a 1] i ≠ 0 →
        ![b 0, b 1, b 0 + b 1, b 0 - b 1] i ≠ 0) →
      ∃ t : ZMod 3, ![b 0, b 1, b 0 + b 1, b 0 - b 1] = t • ![a 0, a 1, a 0 + a 1, a 0 - a 1] := by
    decide
  have hx_vec : x.1 = ![x.1 0, x.1 1, x.1 0 + x.1 1, x.1 0 - x.1 1] := by
    ext j; fin_cases j <;> simp [hx2, hx3]
  have hy_vec : y.1 = ![y.1 0, y.1 1, y.1 0 + y.1 1, y.1 0 - y.1 1] := by
    ext j; fin_cases j <;> simp [hy2, hy3]
  have ha0 : ![x.1 0, x.1 1] ≠ (0 : Fin 2 → ZMod 3) := fun h ↦ hx0 <| by
    rw [hx_vec, show x.1 0 = 0 from congrFun h 0, show x.1 1 = 0 from congrFun h 1]
    ext j; fin_cases j <;> simp
  have hsupp_vec : ∀ i : Fin 4,
      ![x.1 0, x.1 1, x.1 0 + x.1 1, x.1 0 - x.1 1] i ≠ 0 →
      ![y.1 0, y.1 1, y.1 0 + y.1 1, y.1 0 - y.1 1] i ≠ 0 := fun i hi ↦ by
    rw [← hy_vec]; exact hsupp (by rw [hx_vec]; exact hi)
  obtain ⟨t, ht⟩ := hprop ![x.1 0, x.1 1] ![y.1 0, y.1 1] ha0 hsupp_vec
  dsimp at ht
  rw [← hx_vec, ← hy_vec] at ht
  have hYX : Y ≤ X := fun w hw ↦ by
    obtain ⟨s, hs⟩ := hyspan ⟨w, hw⟩
    have hw_eq : w = s • y.1 := (congrArg Subtype.val hs).symm
    rw [hw_eq, ht, smul_smul]
    exact X.smul_mem (s * t) x.2
  exact (Submodule.eq_of_le_of_finrank_eq hYX (by rw [hX, hY])).symm

/-- Equality witness for the Aschbacher / Ashikhmin–Barg weight lower bound: every nonzero codeword
of `TauCeti.tetracode` attains `(|ZMod 3| - 1) * (dim tetracode - 1) + 1 = 3 = hammingNorm c`. -/
theorem hammingNorm_tetracode_eq_mul_pred_finrank_add_one {c : Fin 4 → ZMod 3}
    (hc : c ∈ tetracode) (hc0 : c ≠ 0) :
    (Fintype.card (ZMod 3) - 1) * (Module.finrank (ZMod 3) tetracode - 1) + 1 = hammingNorm c := by
  rw [ZMod.card, finrank_tetracode, hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hc hc0]

/-- Non-vacuity witness for `card_le_spectral_hammingBall_radialTrig`: the `[5, 2, 3]₃` linear code
`C` generated by `(1, 0, 1, 1, 0)` and `(0, 1, 1, 2, 1)` over `ZMod 3` has `C.card = 9`, minimum
distance `d = 3`, and satisfies all hypotheses at `m₀ = 0, L = 2` (with `λ₀ = 1` and
`μ = 1 + √6 > 1`). -/
theorem exists_spectral_lp_witness_zmod_three :
    ∃ (C : Finset (Fin 5 → ZMod 3)),
      C.Nonempty ∧ C.card = 9 ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) ∧
        ((Fintype.card (ZMod 3) : ℝ) - 1) * (Fintype.card (Fin 5) : ℝ) -
            (Fintype.card (ZMod 3) : ℝ) * (3 : ℝ) <
          radialTrigEigenvalue (Fintype.card (ZMod 3)) (Fintype.card (Fin 5)) 0 2 ∧
        (C.card : ℝ) ≤
          ((Fintype.card (ZMod 3) : ℝ) * (3 : ℝ) /
            (radialTrigEigenvalue (Fintype.card (ZMod 3)) (Fintype.card (Fin 5)) 0 2 -
              (((Fintype.card (ZMod 3) : ℝ) - 1) * (Fintype.card (Fin 5) : ℝ) -
                (Fintype.card (ZMod 3) : ℝ) * (3 : ℝ)))) *
            ((hammingBall (0 : Fin 5 → ZMod 3) (0 + 2)).card : ℝ) := by
  let g₀ : Fin 5 → ZMod 3 := ![1, 0, 1, 1, 0]
  let g₁ : Fin 5 → ZMod 3 := ![0, 1, 1, 2, 1]
  let C : Finset (Fin 5 → ZMod 3) :=
    univ.image fun a : Fin 2 → ZMod 3 ↦ a 0 • g₀ + a 1 • g₁
  have hCne : C.Nonempty := ⟨0, mem_image.mpr ⟨0, mem_univ _, by simp⟩⟩
  have hCcard : C.card = 9 := by
    have hinj : Function.Injective (fun a : Fin 2 → ZMod 3 ↦ a 0 • g₀ + a 1 • g₁) :=
      fun a b hab ↦ by
        have h0 := congrFun hab 0
        have h1 := congrFun hab 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g₀, g₁, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
        ext i; fin_cases i <;> [exact h0; exact h1]
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_pi, prod_const, card_univ,
      Fintype.card_fin, ZMod.card]
    norm_num
  have hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
    rintro x hx y hy hxy
    rcases mem_image.mp hx with ⟨a, -, rfl⟩
    rcases mem_image.mp hy with ⟨b, -, rfl⟩
    have hdiff : (a 0 • g₀ + a 1 • g₁) - (b 0 • g₀ + b 1 • g₁) =
        (a 0 - b 0) • g₀ + (a 1 - b 1) • g₁ := by ext i; simp [sub_mul]; ring
    rw [hammingDist_eq_hammingNorm_sub, hdiff]
    exact (by decide : ∀ c : Fin 2 → ZMod 3, c ≠ 0 → 3 ≤ hammingNorm (c 0 • g₀ + c 1 • g₁))
      (a - b) (sub_ne_zero.mpr fun h ↦ hxy (h ▸ rfl))
  have hμ : ((Fintype.card (ZMod 3) : ℝ) - 1) * (Fintype.card (Fin 5) : ℝ) -
      (Fintype.card (ZMod 3) : ℝ) * (3 : ℝ) <
      radialTrigEigenvalue (Fintype.card (ZMod 3)) (Fintype.card (Fin 5)) 0 2 := by
    rw [ZMod.card, Fintype.card_fin, radialTrigEigenvalue_def,
      show Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
    have hsqrt : (2 : ℝ) < Real.sqrt (((0 : ℕ) + 1) * ((5 : ℕ) - (0 : ℕ) - (2 : ℕ)) *
        ((3 : ℕ) - 1)) := Real.lt_sqrt_of_sq_lt (by norm_num)
    norm_num at hsqrt ⊢
  exact ⟨C, hCne, hCcard, hdist, hμ,
    card_le_spectral_hammingBall_radialTrig hCne (by norm_num) hdist (by norm_num)
      (by rw [Fintype.card_fin]; norm_num) hμ⟩

end Witnesses

end InformationTheory
