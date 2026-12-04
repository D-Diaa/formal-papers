module

public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hurwitz Stability, Hurwitz Matrices, and Reciprocal Polynomial Stability

This module extends the canonical Hurwitz-stability predicate `PaperLib.Polynomial.IsHurwitzStable`
(`PaperLib.Analysis.Polynomial.PolyaFrequency.Basic`) with multiplicative, low-degree, coefficient
positivity, and polynomial reversal characterizations, and defines the Routh--Hurwitz matrix
(`Polynomial.routhHurwitzMatrix`) and leading principal Hurwitz minors
(`Polynomial.routhHurwitzMinor`) with explicit low-order formulas.

## Main declarations

* `Polynomial.IsHurwitzStable.eval_ne_zero_of_re_nonneg`, `Polynomial.isHurwitzStable_mul_iff`,
  `Polynomial.isHurwitzStable_pow_iff`, `Polynomial.isHurwitzStable_C`,
  `Polynomial.isHurwitzStable_X_add_C_iff`, `Polynomial.isHurwitzStable_monic_quadratic_iff`,
  `Polynomial.IsHurwitzStable.coeff_pos_of_leadingCoeff_pos`: factorization and coefficient
  positivity API for `PaperLib.Polynomial.IsHurwitzStable`.
* `Polynomial.routhHurwitzMatrix`, `Polynomial.routhHurwitzMatrix_def`,
  `Polynomial.routhHurwitzMatrix_apply`, `Polynomial.routhHurwitzMinor`,
  `Polynomial.routhHurwitzMinor_def`, `Polynomial.routhHurwitzMinor_zero`,
  `Polynomial.routhHurwitzMinor_one`, `Polynomial.routhHurwitzMinor_two`,
  `Polynomial.routhHurwitzMinor_two_of_natDegree_eq_two`: the `k × k` Hurwitz matrix
  `(a_{d - 2j + i})_{1 ≤ i, j ≤ k}` and its determinant `Δ_k(f)`.
* `Polynomial.isHurwitzStable_reverse_iff`: invariance of Hurwitz stability under polynomial
  reversal `f ↦ f.reverse` when `f.coeff 0 ≠ 0`.
* `Polynomial.isHurwitzStable_X_sq_add_X_add_one`: concrete quadratic witness.
-/

public section

open Complex Matrix
open scoped BigOperators

namespace Polynomial

private theorem algebraMap_real_eq (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

/-! ### Extensions of `PaperLib.Polynomial.IsHurwitzStable` -/

section BasicExtensions

/-- A Hurwitz-stable polynomial has no roots in the closed right half-plane `0 ≤ z.re`. -/
theorem IsHurwitzStable.eval_ne_zero_of_re_nonneg {f : Polynomial ℝ}
    (hf : PaperLib.Polynomial.IsHurwitzStable f) {z : ℂ} (hz : 0 ≤ z.re) : aeval z f ≠ 0 :=
  fun h0 ↦ not_lt.mpr hz (hf.re_neg_of_aeval_eq_zero h0)

/-- A product of two real polynomials is Hurwitz-stable if and only if both factors are
Hurwitz-stable. -/
theorem isHurwitzStable_mul_iff {f g : Polynomial ℝ} :
    PaperLib.Polynomial.IsHurwitzStable (f * g) ↔
      PaperLib.Polynomial.IsHurwitzStable f ∧ PaperLib.Polynomial.IsHurwitzStable g := by
  simp only [PaperLib.Polynomial.isHurwitzStable_iff, ne_eq, mul_eq_zero, not_or, map_mul]
  refine ⟨fun ⟨⟨hf, hg⟩, h⟩ ↦
      ⟨⟨hf, fun z hz ↦ h z (Or.inl hz)⟩, ⟨hg, fun z hz ↦ h z (Or.inr hz)⟩⟩,
    fun ⟨⟨hf, h1⟩, ⟨hg, h2⟩⟩ ↦ ⟨⟨hf, hg⟩, fun z hz ↦ hz.elim (h1 z) (h2 z)⟩⟩

/-- For `n ≥ 1`, `f ^ n` is Hurwitz-stable if and only if `f` is Hurwitz-stable. -/
theorem isHurwitzStable_pow_iff {f : Polynomial ℝ} {n : ℕ} (hn : 1 ≤ n) :
    PaperLib.Polynomial.IsHurwitzStable (f ^ n) ↔ PaperLib.Polynomial.IsHurwitzStable f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, isHurwitzStable_mul_iff, ih (Nat.succ_pos m)]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- A nonzero constant polynomial is Hurwitz-stable. -/
theorem isHurwitzStable_C {c : ℝ} (hc : c ≠ 0) :
    PaperLib.Polynomial.IsHurwitzStable (C c) := by
  rw [PaperLib.Polynomial.isHurwitzStable_iff]
  refine ⟨C_ne_zero.mpr hc, fun z hz ↦ ?_⟩
  rw [aeval_C, algebraMap_real_eq, Complex.ofReal_eq_zero] at hz
  exact absurd hz hc

/-- A linear polynomial `X + C a` is Hurwitz-stable if and only if `0 < a`. -/
theorem isHurwitzStable_X_add_C_iff {a : ℝ} :
    PaperLib.Polynomial.IsHurwitzStable (X + C a) ↔ 0 < a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · have hroot : aeval (-(a : ℂ)) (X + C a) = 0 := by simp
    have hre := h.re_neg_of_aeval_eq_zero hroot
    simp only [neg_re, ofReal_re, Left.neg_neg_iff] at hre
    exact hre
  · rw [PaperLib.Polynomial.isHurwitzStable_iff]
    refine ⟨X_add_C_ne_zero a, fun z hz ↦ ?_⟩
    simp only [map_add, aeval_X, aeval_C, algebraMap_real_eq] at hz
    have hzeq : z = -(a : ℂ) := eq_neg_of_add_eq_zero_left hz
    rw [hzeq, neg_re, ofReal_re]
    exact neg_lt_zero.mpr ha

/-- A monic quadratic `X ^ 2 + C p * X + C q` is Hurwitz-stable if and only if
`0 < p` and `0 < q`. -/
theorem isHurwitzStable_monic_quadratic_iff {p q : ℝ} :
    PaperLib.Polynomial.IsHurwitzStable (X ^ 2 + C p * X + C q) ↔ 0 < p ∧ 0 < q := by
  have hne : (X ^ 2 + C p * X + C q : Polynomial ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : Polynomial ℝ ↦ f.coeff 2) h0
    simp [coeff_X_pow] at h1
  refine ⟨fun h ↦ ?_, fun ⟨hp, hq⟩ ↦ ?_⟩
  · by_cases hdisc : p ^ 2 - 4 * q ≥ 0
    · have hsq : Real.sqrt (p ^ 2 - 4 * q) ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hdisc
      set s := Real.sqrt (p ^ 2 - 4 * q)
      have hr1_real : ((-p + s) / 2) ^ 2 + p * ((-p + s) / 2) + q = 0 := by
        calc ((-p + s) / 2) ^ 2 + p * ((-p + s) / 2) + q
            = (s ^ 2 - (p ^ 2 - 4 * q)) / 4 := by ring
          _ = 0 := by rw [hsq]; ring
      have hr2_real : ((-p - s) / 2) ^ 2 + p * ((-p - s) / 2) + q = 0 := by
        calc ((-p - s) / 2) ^ 2 + p * ((-p - s) / 2) + q
            = (s ^ 2 - (p ^ 2 - 4 * q)) / 4 := by ring
          _ = 0 := by rw [hsq]; ring
      have hr1 : aeval (((-p + s) / 2 : ℝ) : ℂ) (X ^ 2 + C p * X + C q) = 0 := by
        simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, algebraMap_real_eq]
        exact_mod_cast hr1_real
      have hr2 : aeval (((-p - s) / 2 : ℝ) : ℂ) (X ^ 2 + C p * X + C q) = 0 := by
        simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, algebraMap_real_eq]
        exact_mod_cast hr2_real
      have hre1 := h.re_neg_of_aeval_eq_zero hr1
      have hre2 := h.re_neg_of_aeval_eq_zero hr2
      simp only [ofReal_re] at hre1 hre2
      refine ⟨by linarith, ?_⟩
      nlinarith
    · push Not at hdisc
      have hpos : 0 < 4 * q - p ^ 2 := by linarith
      set ω := Real.sqrt (4 * q - p ^ 2) / 2
      have hω : ω ^ 2 = q - p ^ 2 / 4 := by
        dsimp [ω]
        rw [div_pow, Real.sq_sqrt hpos.le]
        ring
      let z : ℂ := ⟨-p / 2, ω⟩
      have hroot : aeval z (X ^ 2 + C p * X + C q) = 0 := by
        simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, algebraMap_real_eq]
        apply Complex.ext
        · simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re, z]
          linarith
        · simp only [add_im, sq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, z]
          ring
      have hre := h.re_neg_of_aeval_eq_zero hroot
      change -p / 2 < 0 at hre
      have hp : 0 < p := by linarith
      refine ⟨hp, by nlinarith⟩
  · rw [PaperLib.Polynomial.isHurwitzStable_iff]
    refine ⟨hne, fun z hz ↦ ?_⟩
    simp only [map_add, map_pow, aeval_X, map_mul, aeval_C, algebraMap_real_eq] at hz
    have hre_eq := congrArg Complex.re hz
    have him_eq := congrArg Complex.im hz
    simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re,
      add_im, mul_im, zero_im] at hre_eq him_eq
    by_cases hzim : z.im = 0
    · rw [hzim] at hre_eq
      nlinarith
    · have h2re : 2 * z.re + p = 0 := by
        have hfac : (2 * z.re + p) * z.im = 0 := by linarith
        exact (mul_eq_zero.mp hfac).resolve_right hzim
      linarith

end BasicExtensions

/-! ### Factorization of Hurwitz-Stable Real Polynomials and Coefficient Positivity -/

section Factorization

private lemma coeff_X_mul_eq (g : Polynomial ℝ) (k : ℕ) :
    (X * g).coeff k = if 1 ≤ k then g.coeff (k - 1) else 0 := by
  cases k with
  | zero => simp
  | succ k => simp

private lemma coeff_X_sq_mul_eq (g : Polynomial ℝ) (k : ℕ) :
    (X ^ 2 * g).coeff k = if 2 ≤ k then g.coeff (k - 2) else 0 := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · have hk_eq : k = 0 := by omega
    subst hk_eq
    simp
  · simp [sq, mul_assoc]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp

private lemma eq_C_add_C_mul_X_of_natDegree_le_one {r : Polynomial ℝ} (hr : r.natDegree ≤ 1) :
    r = C (r.coeff 0) + C (r.coeff 1) * X := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ k =>
      have hgt : r.natDegree < k + 2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      simp

private lemma prod_linear_quadratic_factors {n : ℕ} :
    ∀ {f : Polynomial ℝ}, f.natDegree = n → 0 < f.leadingCoeff →
      PaperLib.Polynomial.IsHurwitzStable f →
      ∃ (c : ℝ) (L : List ℝ) (Q : List (ℝ × ℝ)),
        0 < c ∧ (∀ u ∈ L, 0 < u) ∧ (∀ pq ∈ Q, 0 < pq.1 ∧ 0 < pq.2) ∧
        f = C c * (L.map fun u ↦ X + C u).prod *
              (Q.map fun pq ↦ X ^ 2 + C pq.1 * X + C pq.2).prod := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hdeg hlc hhurw
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [natDegree_eq_zero] at hdeg
      obtain ⟨c, rfl⟩ := hdeg
      rw [leadingCoeff_C] at hlc
      exact ⟨c, [], [], hlc, by simp, by simp, by simp⟩
    · have hdeg_pos : 0 < degree (f.map (algebraMap ℝ ℂ)) := by
        rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
          degree_eq_natDegree hhurw.ne_zero, hdeg]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      rw [IsRoot.def, eval_map] at hz
      have hz_re : z.re < 0 := hhurw.re_neg_of_aeval_eq_zero hz
      by_cases hzim : z.im = 0
      · set u : ℝ := -z.re
        have hu : 0 < u := neg_pos.mpr hz_re
        have hz_eq : z = (-u : ℝ) := by
          apply Complex.ext <;> simp [u, hzim]
        have hroot_r : f.IsRoot (-u) := by
          rw [IsRoot.def]
          apply (algebraMap ℝ ℂ).injective
          rw [map_zero, ← eval₂_at_apply, ← aeval_def, algebraMap_real_eq, ← hz_eq]
          exact hz
        obtain ⟨g, hfeq⟩ := dvd_iff_isRoot.mpr hroot_r
        have hsub_eq : X - C (-u) = X + C u := by rw [map_neg, sub_neg_eq_add]
        rw [hsub_eq] at hfeq
        subst hfeq
        have hg_ne : g ≠ 0 := right_ne_zero_of_mul hhurw.ne_zero
        have hmul_deg : (X + C u).natDegree + g.natDegree = n := by
          rw [← natDegree_mul (X_add_C_ne_zero u) hg_ne, hdeg]
        have hlin_deg : (X + C u).natDegree = 1 := natDegree_X_add_C u
        have hg_deg : g.natDegree = n - 1 := by omega
        have hg_lc : 0 < g.leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_X_add_C, one_mul] at hlc
          exact hlc
        have hg_hurw : PaperLib.Polynomial.IsHurwitzStable g :=
          (isHurwitzStable_mul_iff.mp hhurw).2
        obtain ⟨c, L, Q, hc, hL, hQ, hgeq⟩ := ih (n - 1) (by omega) hg_deg hg_lc hg_hurw
        refine ⟨c, u :: L, Q, hc, ?_, hQ, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact hu
          · exact hL v hv'
        · rw [hgeq]
          simp only [List.map_cons, List.prod_cons]
          ring
      · set p : ℝ := -2 * z.re
        set q : ℝ := z.re ^ 2 + z.im ^ 2
        have hp : 0 < p := by dsimp [p]; linarith
        have hq : 0 < q := by dsimp [q]; positivity
        let quad : Polynomial ℝ := X ^ 2 + C p * X + C q
        have hquad_ne : quad ≠ 0 := (isHurwitzStable_monic_quadratic_iff.mpr ⟨hp, hq⟩).ne_zero
        have hquad_deg : quad.natDegree = 2 := by
          dsimp [quad]
          compute_degree!
        have hquad_lc : quad.leadingCoeff = 1 := by
          rw [leadingCoeff, hquad_deg]
          dsimp [quad]
          simp only [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          norm_num
        have hquad_monic : quad.Monic := by
          rw [Monic, hquad_lc]
        have hquad_dvd : quad ∣ f := by
          rw [← modByMonic_eq_zero_iff_dvd hquad_monic]
          set r := f %ₘ quad
          have hr_deg : r.degree < quad.degree := degree_modByMonic_lt f hquad_monic
          have hdiv_mod := modByMonic_add_div f quad
          have hquad_z : aeval z quad = 0 := by
            simp only [quad, map_add, map_pow, aeval_X, map_mul, aeval_C, algebraMap_real_eq]
            apply Complex.ext
            · simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re,
                p, q]
              ring
            · simp only [add_im, sq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
                zero_im, p, q]
              ring
          have hr_z : aeval z r = 0 := by
            have h1 := congrArg (aeval z) hdiv_mod
            rw [map_add, map_mul, hquad_z, zero_mul, add_zero] at h1
            exact h1.trans hz
          by_contra hr0
          have hr_ndeg : r.natDegree ≤ 1 := by
            have hqdeg2 : quad.degree = 2 := by
              rw [degree_eq_natDegree hquad_ne, hquad_deg]; rfl
            rw [degree_eq_natDegree hr0, hqdeg2] at hr_deg
            exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr_deg)
          have hr_form := eq_C_add_C_mul_X_of_natDegree_le_one hr_ndeg
          rw [hr_form] at hr_z
          simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_real_eq] at hr_z
          have him1 := congrArg Complex.im hr_z
          simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
            zero_im] at him1
          have hr1_zero : r.coeff 1 = 0 := (mul_eq_zero.mp him1).resolve_right hzim
          rw [hr1_zero] at hr_z
          simp only [ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at hr_z
          apply hr0
          rw [hr_form, hr1_zero, hr_z]
          simp
        obtain ⟨g, rfl⟩ := hquad_dvd
        have hg_ne : g ≠ 0 := right_ne_zero_of_mul hhurw.ne_zero
        have hmul_deg : quad.natDegree + g.natDegree = n := by
          rw [← natDegree_mul hquad_ne hg_ne, hdeg]
        have hg_deg : g.natDegree = n - 2 := by omega
        have hg_lc : 0 < g.leadingCoeff := by
          rw [leadingCoeff_mul, hquad_lc, one_mul] at hlc
          exact hlc
        have hg_hurw : PaperLib.Polynomial.IsHurwitzStable g :=
          (isHurwitzStable_mul_iff.mp hhurw).2
        obtain ⟨c, L, Q, hc, hL, hQ, hgeq⟩ := ih (n - 2) (by omega) hg_deg hg_lc hg_hurw
        refine ⟨c, L, (p, q) :: Q, hc, hL, ?_, ?_⟩
        · intro pq hpq
          rcases List.mem_cons.mp hpq with rfl | hpq'
          · exact ⟨hp, hq⟩
          · exact hQ pq hpq'
        · rw [hgeq]
          simp only [List.map_cons, List.prod_cons, quad]
          ring

private lemma mul_X_add_C_coeff_pos {g : Polynomial ℝ} {u : ℝ} (hu : 0 < u)
    (hg : ∀ m ≤ g.natDegree, 0 < g.coeff m) (hg0 : g ≠ 0) :
    ∀ m ≤ ((X + C u) * g).natDegree, 0 < ((X + C u) * g).coeff m := by
  have hdeg : ((X + C u) * g).natDegree = g.natDegree + 1 := by
    rw [natDegree_mul (X_add_C_ne_zero u) hg0, natDegree_X_add_C, add_comm]
  rw [hdeg]
  intro m hm
  have hcoeff : ((X + C u) * g).coeff m =
      (if 1 ≤ m then g.coeff (m - 1) else 0) + u * g.coeff m := by
    rw [add_mul, coeff_add, coeff_X_mul_eq, coeff_C_mul]
  rw [hcoeff]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hg 0 (Nat.zero_le _), hu]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    simp only [hm1, ↓reduceIte]
    have h1 : 0 < g.coeff (m - 1) := hg (m - 1) (by omega)
    have h2 : 0 ≤ u * g.coeff m := by
      rcases le_or_gt m g.natDegree with hle | hgt
      · exact mul_nonneg hu.le (hg m hle).le
      · rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    linarith

private lemma mul_quadratic_coeff_pos {g : Polynomial ℝ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : ∀ m ≤ g.natDegree, 0 < g.coeff m) (hg0 : g ≠ 0) :
    ∀ m ≤ ((X ^ 2 + C p * X + C q) * g).natDegree,
      0 < ((X ^ 2 + C p * X + C q) * g).coeff m := by
  let quad : Polynomial ℝ := X ^ 2 + C p * X + C q
  have hquad_ne : quad ≠ 0 := (isHurwitzStable_monic_quadratic_iff.mpr ⟨hp, hq⟩).ne_zero
  have hquad_deg : quad.natDegree = 2 := by dsimp [quad]; compute_degree!
  have hdeg : (quad * g).natDegree = g.natDegree + 2 := by
    rw [natDegree_mul hquad_ne hg0, hquad_deg, add_comm]
  change ∀ m ≤ (quad * g).natDegree, 0 < (quad * g).coeff m
  rw [hdeg]
  intro m hm
  have hcoeff : (quad * g).coeff m =
      (if 2 ≤ m then g.coeff (m - 2) else 0) +
        p * (if 1 ≤ m then g.coeff (m - 1) else 0) + q * g.coeff m := by
    dsimp [quad]
    rw [add_mul, add_mul, coeff_add, coeff_add, coeff_X_sq_mul_eq, mul_assoc, coeff_C_mul,
      coeff_X_mul_eq, coeff_C_mul]
  rw [hcoeff]
  have hnonneg : ∀ k, 0 ≤ g.coeff k := fun k ↦ by
    rcases le_or_gt k g.natDegree with hle | hgt
    · exact (hg k hle).le
    · rw [coeff_eq_zero_of_natDegree_lt hgt]
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · have hm_eq : m = 0 := by omega
    subst hm_eq
    simp [hg 0 (Nat.zero_le _), hq]
  · simp only [Nat.not_succ_le_self, ↓reduceIte, le_rfl, tsub_self]
    have h1 : 0 < p * g.coeff 0 := mul_pos hp (hg 0 (Nat.zero_le _))
    have h2 : 0 ≤ q * g.coeff 1 := mul_nonneg hq.le (hnonneg 1)
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hm2' : 2 ≤ m := by omega
    simp only [hm2', ↓reduceIte, hm1]
    have h1 : 0 < g.coeff (m - 2) := hg (m - 2) (by omega)
    have h2 : 0 ≤ p * g.coeff (m - 1) := mul_nonneg hp.le (hnonneg (m - 1))
    have h3 : 0 ≤ q * g.coeff m := mul_nonneg hq.le (hnonneg m)
    linarith

/-- Every coefficient `f.coeff m` (`m ≤ f.natDegree`) of a Hurwitz-stable real polynomial with
positive leading coefficient is strictly positive. -/
theorem IsHurwitzStable.coeff_pos_of_leadingCoeff_pos {f : Polynomial ℝ}
    (hlc : 0 < f.leadingCoeff) (hf : PaperLib.Polynomial.IsHurwitzStable f) {m : ℕ}
    (hm : m ≤ f.natDegree) : 0 < f.coeff m := by
  obtain ⟨c, L, Q, hc, hL, hQ, rfl⟩ := prod_linear_quadratic_factors rfl hlc hf
  have h1 : ∀ k ≤ (C c).natDegree, 0 < (C c).coeff k := by
    intro k hk
    rw [natDegree_C, Nat.le_zero] at hk
    subst hk
    simpa using hc
  have h2 : ∀ (L' : List ℝ), (∀ u ∈ L', 0 < u) →
      ∀ k ≤ (C c * (L'.map fun u ↦ X + C u).prod).natDegree,
        0 < (C c * (L'.map fun u ↦ X + C u).prod).coeff k := by
    intro L'
    induction L' with
    | nil =>
      intro _
      simpa using h1
    | cons u L' ih =>
      intro hL'
      have hu : 0 < u := hL' u (List.mem_cons_self ..)
      have htail := ih fun v hv ↦ hL' v (List.mem_cons_of_mem _ hv)
      have hne : C c * (L'.map fun v ↦ X + C v).prod ≠ 0 := by
        intro h0
        have h0' := htail 0 (Nat.zero_le _)
        rw [h0, coeff_zero] at h0'
        exact lt_irrefl 0 h0'
      have heq : C c * ((u :: L').map fun v ↦ X + C v).prod =
          (X + C u) * (C c * (L'.map fun v ↦ X + C v).prod) := by
        simp only [List.map_cons, List.prod_cons]
        ring
      rw [heq]
      exact mul_X_add_C_coeff_pos hu htail hne
  have h3 : ∀ (Q' : List (ℝ × ℝ)), (∀ rs ∈ Q', 0 < rs.1 ∧ 0 < rs.2) →
      ∀ k ≤ (C c * (L.map fun u ↦ X + C u).prod *
        (Q'.map fun rs ↦ X ^ 2 + C rs.1 * X + C rs.2).prod).natDegree,
        0 < (C c * (L.map fun u ↦ X + C u).prod *
          (Q'.map fun rs ↦ X ^ 2 + C rs.1 * X + C rs.2).prod).coeff k := by
    intro Q'
    induction Q' with
    | nil =>
      intro _
      simpa using h2 L hL
    | cons pq Q' ih =>
      intro hQ'
      obtain ⟨hp, hq⟩ := hQ' pq (List.mem_cons_self ..)
      have htail := ih fun rs hrs ↦ hQ' rs (List.mem_cons_of_mem _ hrs)
      have hne : C c * (L.map fun u ↦ X + C u).prod *
          (Q'.map fun rs ↦ X ^ 2 + C rs.1 * X + C rs.2).prod ≠ 0 := by
        intro h0
        have h0' := htail 0 (Nat.zero_le _)
        rw [h0, coeff_zero] at h0'
        exact lt_irrefl 0 h0'
      have heq : C c * (L.map fun u ↦ X + C u).prod *
          ((pq :: Q').map fun rs ↦ X ^ 2 + C rs.1 * X + C rs.2).prod =
          (X ^ 2 + C pq.1 * X + C pq.2) *
            (C c * (L.map fun u ↦ X + C u).prod *
              (Q'.map fun rs ↦ X ^ 2 + C rs.1 * X + C rs.2).prod) := by
        simp only [List.map_cons, List.prod_cons]
        ring
      rw [heq]
      exact mul_quadratic_coeff_pos hp hq htail hne
  exact h3 Q hQ m hm

end Factorization

/-! ### Hurwitz Matrices and Leading Principal Hurwitz Minors -/

section HurwitzMatrix

private def signedCoeff (f : Polynomial ℝ) (m : ℤ) : ℝ :=
  if 0 ≤ m then f.coeff m.toNat else 0

private lemma signedCoeff_ofNat (f : Polynomial ℝ) (n : ℕ) : signedCoeff f (n : ℤ) = f.coeff n := by
  simp [signedCoeff]

private lemma signedCoeff_neg (f : Polynomial ℝ) {m : ℤ} (hm : m < 0) : signedCoeff f m = 0 := by
  simp [signedCoeff, not_le.mpr hm]

/-- The `k × k` Routh--Hurwitz matrix of a real polynomial `f` of degree `d = f.natDegree`, whose
`(i, j)`-entry (with `0`-indexed `i, j : Fin k`, corresponding to `1`-indexed `i + 1, j + 1`) is
`a_{d - 2(j + 1) + (i + 1)} = a_{d + i - 2j - 1}` (interpreted as `0` for out-of-range
indices). -/
def routhHurwitzMatrix (f : Polynomial ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j : Fin k ↦
    signedCoeff f ((f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1)

/-- Definitional unfolding of `Polynomial.routhHurwitzMatrix`. -/
theorem routhHurwitzMatrix_def (f : Polynomial ℝ) (k : ℕ) :
    f.routhHurwitzMatrix k = Matrix.of fun i j : Fin k ↦
      if 0 ≤ (f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 then
        f.coeff ((f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat
      else 0 := by
  rw [routhHurwitzMatrix]
  ext i j
  simp [signedCoeff]

@[simp]
theorem routhHurwitzMatrix_apply (f : Polynomial ℝ) (k : ℕ) (i j : Fin k) :
    f.routhHurwitzMatrix k i j =
      if 0 ≤ (f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 then
        f.coeff ((f.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1).toNat
      else 0 := by
  rw [routhHurwitzMatrix_def, Matrix.of_apply]

/-- The `k`-th leading principal Hurwitz minor `Δ_k(f) = det(routhHurwitzMatrix f k)`. -/
def routhHurwitzMinor (f : Polynomial ℝ) (k : ℕ) : ℝ :=
  (f.routhHurwitzMatrix k).det

/-- Definitional unfolding of `Polynomial.routhHurwitzMinor`. -/
theorem routhHurwitzMinor_def (f : Polynomial ℝ) (k : ℕ) :
    f.routhHurwitzMinor k = (f.routhHurwitzMatrix k).det := by
  rw [routhHurwitzMinor]

@[simp]
theorem routhHurwitzMinor_zero (f : Polynomial ℝ) : f.routhHurwitzMinor 0 = 1 := by
  simp [routhHurwitzMinor_def]

/-- Explicit formula `Δ_1(f) = a_{d - 1}` for `1 ≤ f.natDegree`. -/
theorem routhHurwitzMinor_one {f : Polynomial ℝ} (hd : 1 ≤ f.natDegree) :
    f.routhHurwitzMinor 1 = f.coeff (f.natDegree - 1) := by
  simp only [routhHurwitzMinor_def, routhHurwitzMatrix_apply, det_fin_one, Fin.val_zero,
    Nat.cast_zero, add_zero, mul_zero, sub_zero]
  have hnonneg : (0 : ℤ) ≤ (f.natDegree : ℤ) - 1 := by omega
  have htoNat : ((f.natDegree : ℤ) - 1).toNat = f.natDegree - 1 := by omega
  rw [ite_eq_left hnonneg, htoNat]

/-- Explicit formula `Δ_2(f) = a_{d - 1} a_{d - 2} - a_d a_{d - 3}` for `3 ≤ f.natDegree`. -/
theorem routhHurwitzMinor_two {f : Polynomial ℝ} (hd : 3 ≤ f.natDegree) :
    f.routhHurwitzMinor 2 =
      f.coeff (f.natDegree - 1) * f.coeff (f.natDegree - 2) -
        f.coeff f.natDegree * f.coeff (f.natDegree - 3) := by
  simp only [routhHurwitzMinor_def, routhHurwitzMatrix, det_fin_two, Matrix.of_apply, Fin.val_zero,
    Fin.val_one]
  have h00 : ((f.natDegree : ℤ) + (0 : ℕ) - 2 * (0 : ℕ) - 1) = ((f.natDegree - 1 : ℕ) : ℤ) := by
    omega
  have h11 : ((f.natDegree : ℤ) + (1 : ℕ) - 2 * (1 : ℕ) - 1) = ((f.natDegree - 2 : ℕ) : ℤ) := by
    omega
  have h01 : ((f.natDegree : ℤ) + (0 : ℕ) - 2 * (1 : ℕ) - 1) = ((f.natDegree - 3 : ℕ) : ℤ) := by
    omega
  have h10 : ((f.natDegree : ℤ) + (1 : ℕ) - 2 * (0 : ℕ) - 1) = (f.natDegree : ℤ) := by
    omega
  rw [h00, h11, h01, h10, signedCoeff_ofNat, signedCoeff_ofNat, signedCoeff_ofNat,
    signedCoeff_ofNat]
  ring

/-- Explicit formula `Δ_2(f) = a_1 a_0` when `f.natDegree = 2`. -/
theorem routhHurwitzMinor_two_of_natDegree_eq_two {f : Polynomial ℝ} (hd : f.natDegree = 2) :
    f.routhHurwitzMinor 2 = f.coeff 1 * f.coeff 0 := by
  simp only [routhHurwitzMinor_def, routhHurwitzMatrix, det_fin_two, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, hd]
  have h00 : ((2 : ℕ) : ℤ) + (0 : ℕ) - 2 * (0 : ℕ) - 1 = (1 : ℕ) := by norm_num
  have h11 : ((2 : ℕ) : ℤ) + (1 : ℕ) - 2 * (1 : ℕ) - 1 = (0 : ℕ) := by norm_num
  have h01 : ((2 : ℕ) : ℤ) + (0 : ℕ) - 2 * (1 : ℕ) - 1 = -1 := by norm_num
  have h10 : ((2 : ℕ) : ℤ) + (1 : ℕ) - 2 * (0 : ℕ) - 1 = (2 : ℕ) := by norm_num
  rw [h00, h11, h01, h10, signedCoeff_ofNat, signedCoeff_ofNat, signedCoeff_neg f (by norm_num),
    signedCoeff_ofNat]
  ring

end HurwitzMatrix

/-! ### Reciprocal Polynomial Stability -/

section Reverse

/-- When `f.coeff 0 ≠ 0`, the reversed (reciprocal) polynomial `f.reverse` is Hurwitz-stable if
and only if `f` is Hurwitz-stable. -/
theorem isHurwitzStable_reverse_iff {f : Polynomial ℝ} (hf0 : f.coeff 0 ≠ 0) :
    PaperLib.Polynomial.IsHurwitzStable f.reverse ↔ PaperLib.Polynomial.IsHurwitzStable f := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf0
  have hrev_ne : f.reverse ≠ 0 := by
    intro h0
    have hcoeff0 : f.reverse.coeff 0 = 0 := by simp [h0]
    rw [coeff_reverse, revAt_zero, ← leadingCoeff, leadingCoeff_eq_zero] at hcoeff0
    exact hf_ne hcoeff0
  have hre_inv_neg : ∀ {z : ℂ}, z ≠ 0 → z⁻¹.re < 0 → z.re < 0 := by
    intro z hz_ne hinv
    have hmul1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz_ne
    have hre1 : (z⁻¹ * z).re = 1 := by rw [hmul1]; rfl
    have him1 : (z⁻¹ * z).im = 0 := by rw [hmul1]; rfl
    rw [mul_re] at hre1
    rw [mul_im] at him1
    have hnorm : 0 < z.re ^ 2 + z.im ^ 2 := by
      rcases eq_or_ne z.re 0 with hr | hr
      · have hi : z.im ≠ 0 := fun hi ↦ hz_ne (Complex.ext hr hi)
        positivity
      · positivity
    have hid : z.re = z⁻¹.re * (z.re ^ 2 + z.im ^ 2) := by
      calc z.re = (z⁻¹.re * z.re - z⁻¹.im * z.im) * z.re +
            (z⁻¹.re * z.im + z⁻¹.im * z.re) * z.im := by rw [hre1, him1]; ring
        _ = z⁻¹.re * (z.re ^ 2 + z.im ^ 2) := by ring
    rw [hid]
    exact mul_neg_of_neg_of_pos hinv hnorm
  simp only [PaperLib.Polynomial.isHurwitzStable_iff]
  refine ⟨fun hrev ↦ ⟨hf_ne, fun z hz ↦ ?_⟩, fun hf ↦ ⟨hrev_ne, fun z hz ↦ ?_⟩⟩
  · have hz_ne : z ≠ 0 := by
      rintro rfl
      rw [aeval_def, eval₂_at_zero, algebraMap_real_eq, Complex.ofReal_eq_zero] at hz
      exact hf0 hz
    have : Invertible z := invertibleOfNonzero hz_ne
    have hinv_root : aeval z⁻¹ f.reverse = 0 := by
      have hmul : eval₂ (algebraMap ℝ ℂ) z⁻¹ f.reverse * z ^ f.natDegree = 0 := by
        rw [← invOf_eq_inv, eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z f, ← aeval_def, hz]
      rw [aeval_def]
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hz_ne)
    exact hre_inv_neg hz_ne (hrev.2 z⁻¹ hinv_root)
  · have hz_ne : z ≠ 0 := by
      rintro rfl
      rw [aeval_def, eval₂_at_zero, algebraMap_real_eq, Complex.ofReal_eq_zero] at hz
      have hrev0 : f.reverse.coeff 0 = f.leadingCoeff := by simp [coeff_reverse]
      rw [hrev0, leadingCoeff_eq_zero] at hz
      exact hf_ne hz
    have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz_ne)
    have hinv_root : aeval z⁻¹ f = 0 := by
      rw [aeval_def, ← eval₂_reverse_mul_pow (algebraMap ℝ ℂ) z⁻¹ f, invOf_eq_inv, inv_inv,
        ← aeval_def, hz, zero_mul]
    exact hre_inv_neg hz_ne (hf.2 z⁻¹ hinv_root)

end Reverse

/-! ### Concrete Witness -/

section Witnesses

/-- Positive witness: the quadratic `X ^ 2 + X + 1` is Hurwitz-stable. -/
theorem isHurwitzStable_X_sq_add_X_add_one :
    PaperLib.Polynomial.IsHurwitzStable (X ^ 2 + X + 1 : Polynomial ℝ) := by
  have heq : (X ^ 2 + X + 1 : Polynomial ℝ) = X ^ 2 + C 1 * X + C 1 := by simp
  rw [heq, isHurwitzStable_monic_quadratic_iff]
  exact ⟨zero_lt_one, zero_lt_one⟩

end Witnesses

end Polynomial
