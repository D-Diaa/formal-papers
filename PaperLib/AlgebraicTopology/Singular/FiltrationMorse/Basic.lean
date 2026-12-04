module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# Morse Polynomial Dominance and Truncated Singular Poincaré Polynomials

This module introduces integer polynomial dominance modulo `(1 + X)` (`Polynomial.MorseLe`) and
degree-`m` truncated relative and absolute singular Poincaré polynomials
(`TopPair.truncatedPoincarePoly` and `TopCat.truncatedPoincarePoly`) with coefficients in a
vector space `V` over a division ring `k`.

1. **Morse polynomial dominance and algebraic calculus**: partial-order and additive laws for
   `Polynomial.MorseLe`, monotonicity at real `r ≥ 0` and at `1`, Euler specialization at `-1`,
   equality criteria `F = G ↔ F.eval 1 = G.eval 1` and `Q = 0 ↔ F = G`, alternating partial-sum
   recovery of `Q.coeff n`, strong partial-sum bounds, weak coefficientwise bounds, and the
   sharpness witness `¬ Polynomial.MorseLe 0 (1 + X ^ 3)`.
2. **Truncated relative and absolute Poincaré polynomials**: definitions, unfolding and recursion
   APIs, nonnegativity of coefficients, guarded cardinal-rank bridges under `[Module.Finite k ...]`,
   isomorphism invariance, specializations at `-1` and `1`, truncation stability across vanishing
   degrees, empty-subspace bridges, and `TauCeti.bettiNumber` specializations.

## Main declarations

* `Polynomial.MorseLe`, `Polynomial.morseLe_def`, `Polynomial.morseLe_iff`.
* `Polynomial.MorseLe.refl`, `Polynomial.MorseLe.trans`, `Polynomial.MorseLe.antisymm`,
  `Polynomial.MorseLe.add`, `Polynomial.MorseLe.aeval_real_le`, `Polynomial.MorseLe.eval_one_le`,
  `Polynomial.MorseLe.eval_neg_one_eq`, `Polynomial.MorseLe.eq_iff_eval_one_eq`,
  `Polynomial.sum_range_neg_one_pow_mul_coeff_sub_eq`,
  `Polynomial.MorseLe.sum_range_neg_one_pow_mul_coeff_le`, `Polynomial.MorseLe.coeff_le`,
  `Polynomial.not_morseLe_zero_one_add_X_pow_three`,
  `Polynomial.hasNonnegCoeffs_and_eval_neg_one_eq_and_not_morseLe`.
* `TopPair.truncatedPoincarePoly`, `TopPair.coeff_truncatedPoincarePoly`,
  `TopPair.hasNonnegCoeffs_truncatedPoincarePoly`, `TopPair.coeff_truncatedPoincarePoly_eq_rank`,
  `TopPair.truncatedPoincarePoly_congr_of_iso`, `TopPair.eval_neg_one_truncatedPoincarePoly`,
  `TopPair.eval_one_truncatedPoincarePoly`, `TopPair.truncatedPoincarePoly_eq_of_isZero`.
* `TopCat.truncatedPoincarePoly`, `TopCat.coeff_truncatedPoincarePoly`,
  `TopCat.hasNonnegCoeffs_truncatedPoincarePoly`, `TopCat.truncatedPoincarePoly_ofTopCat`,
  `TopCat.truncatedPoincarePoly_incl`, `TopCat.truncatedPoincarePoly_ofSubset_empty`,
  `TopCat.truncatedPoincarePoly_ofInclusion_empty`, `TopCat.coeff_truncatedPoincarePoly_self`,
  `TopCat.truncatedPoincarePoly_self_eq_sum_bettiNumber`,
  `TopCat.coeff_truncatedPoincarePoly_self_eq_rank`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology Module Polynomial

universe w

/-! ### Morse Polynomial Dominance and Algebraic Calculus -/

namespace Polynomial

/-- Given `G, F : ℤ[X]`, `F` *Morse-dominates* `G` (`G.MorseLe F`), written
$G \preceq_{\mathrm{M}} F$, if there exists `Q : ℤ[X]` with `Q.HasNonnegCoeffs` such that
`F - G = (1 + X) * Q`. -/
def MorseLe (G F : ℤ[X]) : Prop := ∃ Q : ℤ[X], Q.HasNonnegCoeffs ∧ F - G = (1 + X) * Q

/-- Unapplied unfolding equation for `Polynomial.MorseLe`. -/
theorem morseLe_def :
    MorseLe = fun G F : ℤ[X] ↦ ∃ Q : ℤ[X], Q.HasNonnegCoeffs ∧ F - G = (1 + X) * Q := rfl

/-- Unfolding characterization of `Polynomial.MorseLe`. -/
@[simp, grind =]
theorem morseLe_iff {G F : ℤ[X]} :
    MorseLe G F ↔ ∃ Q : ℤ[X], Q.HasNonnegCoeffs ∧ F - G = (1 + X) * Q := Iff.rfl

private lemma isRegular_one_add_X : IsRegular (1 + X : ℤ[X]) :=
  add_comm (1 : ℤ[X]) X ▸ (monic_X_add_C 1).isRegular

/-- Reflexivity of Morse polynomial dominance `Polynomial.MorseLe`. -/
@[refl]
theorem MorseLe.refl (F : ℤ[X]) : MorseLe F F := ⟨0, hasNonnegCoeffs_zero, by simp⟩

/-- Transitivity of Morse polynomial dominance `Polynomial.MorseLe`. -/
theorem MorseLe.trans {F₁ F₂ F₃ : ℤ[X]} : MorseLe F₁ F₂ → MorseLe F₂ F₃ → MorseLe F₁ F₃ :=
  fun ⟨Q₁, hQ₁, h₁⟩ ⟨Q₂, hQ₂, h₂⟩ ↦ ⟨Q₁ + Q₂, hQ₁.add hQ₂, by linear_combination h₁ + h₂⟩

/-- Antisymmetry of `Polynomial.MorseLe` via regularity of monic `1 + X` in `ℤ[X]`. -/
theorem MorseLe.antisymm {G F : ℤ[X]} : MorseLe G F → MorseLe F G → G = F := by
  rintro ⟨Q₁, hQ₁, h₁⟩ ⟨Q₂, hQ₂, h₂⟩
  have hsum : Q₁ + Q₂ = 0 :=
    isRegular_one_add_X.left (by simpa using (by linear_combination -h₁ - h₂ :
      (1 + X : ℤ[X]) * (Q₁ + Q₂) = 0))
  have hQ₁_zero : Q₁ = 0 := by
    ext i
    have hi : Q₁.coeff i + Q₂.coeff i = 0 := by simpa using congrArg (fun P ↦ P.coeff i) hsum
    have := hQ₁ i; have := hQ₂ i; simp only [coeff_zero]; omega
  rw [hQ₁_zero, mul_zero, sub_eq_zero] at h₁; exact h₁.symm

/-- Additive compatibility of Morse polynomial dominance `Polynomial.MorseLe`. -/
theorem MorseLe.add {F₁ G₁ F₂ G₂ : ℤ[X]} :
    MorseLe F₁ G₁ → MorseLe F₂ G₂ → MorseLe (F₁ + F₂) (G₁ + G₂) :=
  fun ⟨Q₁, hQ₁, h₁⟩ ⟨Q₂, hQ₂, h₂⟩ ↦ ⟨Q₁ + Q₂, hQ₁.add hQ₂, by linear_combination h₁ + h₂⟩

/-- Over `ℝ`, `Q : ℤ[X]` with nonnegative coefficients is nonnegative at every real `r ≥ 0`. -/
theorem HasNonnegCoeffs.aeval_real_nonneg {Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ aeval r Q := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (pow_nonneg hr i)
  simpa using (by exact_mod_cast hQ i : (0 : ℝ) ≤ (Q.coeff i : ℝ))

/-- Real evaluation monotonicity for `F - G = (1 + X) * Q` with `Q.HasNonnegCoeffs` at `r ≥ 0`. -/
theorem aeval_real_le_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs)
    (heq : F - G = (1 + X) * Q) {r : ℝ} (hr : 0 ≤ r) : aeval r G ≤ aeval r F := by
  have hsub : aeval r F - aeval r G = (1 + r) * aeval r Q := by
    simpa [map_sub, map_mul, map_add] using congrArg (aeval r) heq
  have := mul_nonneg (by linarith : 0 ≤ 1 + r) (hQ.aeval_real_nonneg hr); linarith

/-- Real evaluation monotonicity under Morse dominance `G.MorseLe F` for `r ≥ 0`. -/
theorem MorseLe.aeval_real_le {G F : ℤ[X]} (h : MorseLe G F) {r : ℝ} (hr : 0 ≤ r) :
    aeval r G ≤ aeval r F :=
  let ⟨_, hQ, heq⟩ := h; aeval_real_le_of_sub_eq_one_add_X_mul hQ heq hr

/-- Integer evaluation monotonicity at `1` for `F - G = (1 + X) * Q` with `Q.HasNonnegCoeffs`. -/
theorem eval_one_le_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs)
    (heq : F - G = (1 + X) * Q) : G.eval 1 ≤ F.eval 1 := by
  have hmap := congrArg (eval 1) heq
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X] at hmap
  have := hQ.eval_nonneg zero_le_one; linarith

/-- Integer evaluation monotonicity at `1` under Morse dominance `G.MorseLe F`. -/
theorem MorseLe.eval_one_le {G F : ℤ[X]} (h : MorseLe G F) : G.eval 1 ≤ F.eval 1 :=
  let ⟨_, hQ, heq⟩ := h; eval_one_le_of_sub_eq_one_add_X_mul hQ heq

/-- Euler specialization at `-1` for `F - G = (1 + X) * Q`: `F.eval (-1) = G.eval (-1)`. -/
theorem eval_neg_one_eq_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (heq : F - G = (1 + X) * Q) :
    F.eval (-1) = G.eval (-1) := by
  simpa [eval_sub, eval_mul, eval_add, sub_eq_zero] using congrArg (eval (-1)) heq

/-- Euler specialization at `-1` under Morse dominance `G.MorseLe F`. -/
theorem MorseLe.eval_neg_one_eq {G F : ℤ[X]} (h : MorseLe G F) : F.eval (-1) = G.eval (-1) :=
  let ⟨_, _, heq⟩ := h; eval_neg_one_eq_of_sub_eq_one_add_X_mul heq

/-- A polynomial `Q : ℤ[X]` with nonnegative coefficients vanishes iff `Q.eval 1 = 0`. -/
theorem HasNonnegCoeffs.eq_zero_iff_eval_one_eq_zero {Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs) :
    Q = 0 ↔ Q.eval 1 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun heval ↦ ?_⟩
  rw [eval_eq_sum_range] at heval; simp only [one_pow, mul_one] at heval
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hQ i).mp heval
  ext i
  by_cases hi : i ≤ Q.natDegree
  · simpa using hall i (Finset.mem_range_succ_iff.mpr hi)
  · simpa using coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hi)

/-- In `F - G = (1 + X) * Q`, the remainder `Q` vanishes if and only if `F = G`. -/
theorem eq_zero_iff_eq_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (heq : F - G = (1 + X) * Q) :
    Q = 0 ↔ F = G :=
  ⟨fun h ↦ by simpa [h, sub_eq_zero] using heq,
    fun h ↦ isRegular_one_add_X.left (by simpa [h] using heq.symm)⟩

/-- Under `F - G = (1 + X) * Q` with `Q.HasNonnegCoeffs`, `F = G ↔ F.eval 1 = G.eval 1`. -/
theorem eq_iff_eval_one_eq_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs)
    (heq : F - G = (1 + X) * Q) : F = G ↔ F.eval 1 = G.eval 1 := by
  rw [← eq_zero_iff_eq_of_sub_eq_one_add_X_mul heq, hQ.eq_zero_iff_eval_one_eq_zero]
  have hmap := congrArg (eval 1) heq
  simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X] at hmap; omega

/-- Under Morse dominance `G.MorseLe F`, `F = G` holds if and only if `F.eval 1 = G.eval 1`. -/
theorem MorseLe.eq_iff_eval_one_eq {G F : ℤ[X]} (h : MorseLe G F) : F = G ↔ F.eval 1 = G.eval 1 :=
  let ⟨_, hQ, heq⟩ := h; eq_iff_eval_one_eq_of_sub_eq_one_add_X_mul hQ heq

private lemma coeff_one_add_X_mul_zero (Q : ℤ[X]) : ((1 + X) * Q).coeff 0 = Q.coeff 0 := by
  simp [add_mul]

private lemma coeff_one_add_X_mul_succ (Q : ℤ[X]) (k : ℕ) :
    ((1 + X) * Q).coeff (k + 1) = Q.coeff (k + 1) + Q.coeff k := by simp [add_mul]

/-- Alternating partial coefficient sum identity for `F - G = (1 + X) * Q`. -/
theorem sum_range_neg_one_pow_mul_coeff_sub_eq {G F Q : ℤ[X]} (heq : F - G = (1 + X) * Q)
    (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (F.coeff i - G.coeff i) = Q.coeff n := by
  have hfg (i : ℕ) : F.coeff i - G.coeff i = ((1 + X) * Q).coeff i := by rw [← coeff_sub, heq]
  simp_rw [hfg]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hneg : ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + 1 - i) * ((1 + X) * Q).coeff i =
        -(∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - i) * ((1 + X) * Q).coeff i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), pow_succ, mul_neg_one,
        neg_mul]
    rw [hneg, ih, coeff_one_add_X_mul_succ]; ring

/-- Alternating partial coefficient sum nonnegativity for `F - G = (1 + X) * Q` with
`Q.HasNonnegCoeffs`. -/
theorem sum_range_neg_one_pow_mul_coeff_sub_nonneg {G F Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs)
    (heq : F - G = (1 + X) * Q) (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * (F.coeff i - G.coeff i) :=
  (sum_range_neg_one_pow_mul_coeff_sub_eq heq n).symm ▸ hQ n

/-- Strong Morse partial-sum inequality under `G.MorseLe F`. -/
theorem MorseLe.sum_range_neg_one_pow_mul_coeff_le {G F : ℤ[X]} (h : MorseLe G F) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * G.coeff i ≤
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - i) * F.coeff i := by
  rcases h with ⟨Q, hQ, heq⟩
  have h0 := sum_range_neg_one_pow_mul_coeff_sub_nonneg hQ heq n
  simp only [mul_sub, Finset.sum_sub_distrib] at h0; linarith

/-- Weak Morse coefficientwise inequality for `F - G = (1 + X) * Q` with `Q.HasNonnegCoeffs`. -/
theorem coeff_le_of_sub_eq_one_add_X_mul {G F Q : ℤ[X]} (hQ : Q.HasNonnegCoeffs)
    (heq : F - G = (1 + X) * Q) (i : ℕ) : G.coeff i ≤ F.coeff i := by
  have hsub : F.coeff i - G.coeff i = ((1 + X) * Q).coeff i := by rw [← coeff_sub, heq]
  cases i with
  | zero => rw [coeff_one_add_X_mul_zero] at hsub; have := hQ 0; omega
  | succ k => rw [coeff_one_add_X_mul_succ] at hsub; have := hQ (k + 1); have := hQ k; omega

/-- Weak Morse coefficientwise inequality under `G.MorseLe F`: `G.coeff i ≤ F.coeff i`. -/
theorem MorseLe.coeff_le {G F : ℤ[X]} (h : MorseLe G F) (i : ℕ) : G.coeff i ≤ F.coeff i :=
  let ⟨_, hQ, heq⟩ := h; coeff_le_of_sub_eq_one_add_X_mul hQ heq i

/-- Algebraic negative witness: `1 + X ^ 3` does not Morse-dominate `0`. -/
theorem not_morseLe_zero_one_add_X_pow_three : ¬ MorseLe 0 (1 + X ^ 3) := by
  rintro ⟨Q, hQ, heq⟩
  rw [sub_zero] at heq
  have hQ0 : Q.coeff 0 = 1 := by simpa [add_mul] using (congrArg (fun P ↦ P.coeff 0) heq).symm
  have hQ1 : Q.coeff 1 + Q.coeff 0 = 0 := by
    have hc1 := (congrArg (fun P ↦ P.coeff 1) heq).symm
    rw [coeff_add, coeff_one, coeff_X_pow] at hc1; simpa [add_mul] using hc1
  have := hQ 1; omega

/-- Packaged algebraic sharpness witness: `(1 + X ^ 3 : ℤ[X])` has nonnegative coefficients and
vanishes at `-1`, yet fails `MorseLe 0 (1 + X ^ 3)`. -/
theorem hasNonnegCoeffs_and_eval_neg_one_eq_and_not_morseLe :
    (1 + X ^ 3 : ℤ[X]).HasNonnegCoeffs ∧
      (1 + X ^ 3 : ℤ[X]).eval (-1) = (0 : ℤ[X]).eval (-1) ∧ ¬ MorseLe 0 (1 + X ^ 3) :=
  ⟨hasNonnegCoeffs_one.add (hasNonnegCoeffs_X_pow 3), by simp,
    not_morseLe_zero_one_add_X_pow_three⟩

end Polynomial

/-! ### Truncated Relative and Absolute Singular Poincaré Polynomials -/

private lemma coeff_sum_range_C_mul_X_pow (f : ℕ → ℤ) (b i : ℕ) :
    (∑ j ∈ Finset.range b, Polynomial.C (f j) * Polynomial.X ^ j).coeff i =
      if i < b then f i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj ↦ ite_eq_right hj.symm
    · exact fun hi ↦ absurd (Finset.mem_range.mpr h) hi
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    rintro rfl; exact h (Finset.mem_range.mp hj)

namespace TopPair

/-- The degree-`m` truncated relative Poincaré polynomial of `P = (X, A)` with coefficients in a
`k`-vector space `V` over a division ring `k`. -/
def truncatedPoincarePoly (P : TopPair.{w}) {k : Type*} [DivisionRing k] (V : ModuleCat.{w} k)
    (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (Module.finrank k (P.singularHomology V i : ModuleCat.{w} k) : ℤ) *
      Polynomial.X ^ i

/-- Unfolding equation for `TopPair.truncatedPoincarePoly`. -/
theorem truncatedPoincarePoly_def (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    P.truncatedPoincarePoly V m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (Module.finrank k (P.singularHomology V i : ModuleCat.{w} k) : ℤ) *
          Polynomial.X ^ i := rfl

/-- Degree-`i` coefficient of `TopPair.truncatedPoincarePoly`. -/
@[simp, grind =]
theorem coeff_truncatedPoincarePoly (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m i : ℕ) :
    (P.truncatedPoincarePoly V m).coeff i =
      if i ≤ m then (Module.finrank k (P.singularHomology V i : ModuleCat.{w} k) : ℤ) else 0 := by
  simp only [truncatedPoincarePoly_def, coeff_sum_range_C_mul_X_pow, Nat.lt_succ_iff]

/-- Degree-`0` truncation of `TopPair.truncatedPoincarePoly`. -/
@[simp]
theorem truncatedPoincarePoly_zero (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) :
    P.truncatedPoincarePoly V 0 =
      Polynomial.C (Module.finrank k (P.singularHomology V 0 : ModuleCat.{w} k) : ℤ) := by
  simp [truncatedPoincarePoly_def]

/-- Degree-`(m + 1)` recursion for `TopPair.truncatedPoincarePoly`. -/
theorem truncatedPoincarePoly_succ (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    P.truncatedPoincarePoly V (m + 1) =
      P.truncatedPoincarePoly V m +
        Polynomial.C (Module.finrank k (P.singularHomology V (m + 1) : ModuleCat.{w} k) : ℤ) *
          Polynomial.X ^ (m + 1) := by
  rw [truncatedPoincarePoly_def, truncatedPoincarePoly_def, Finset.sum_range_succ]

/-- Every truncated relative Poincaré polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_truncatedPoincarePoly (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (P.truncatedPoincarePoly V m).HasNonnegCoeffs := fun i ↦ by
  rw [coeff_truncatedPoincarePoly]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

/-- Guarded cardinal-rank characterization of `(P.truncatedPoincarePoly V m).coeff i` (`i ≤ m`)
when `H_i(P; V)` is finite-dimensional over `k`. -/
theorem coeff_truncatedPoincarePoly_eq_rank (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) {m i : ℕ} (hi : i ≤ m)
    [Module.Finite k (P.singularHomology V i : ModuleCat.{w} k)] :
    (((P.truncatedPoincarePoly V m).coeff i).toNat : Cardinal) =
      Module.rank k (P.singularHomology V i : ModuleCat.{w} k) := by
  rw [coeff_truncatedPoincarePoly, ite_eq_left hi, Int.toNat_natCast]
  exact Module.finrank_eq_rank k (P.singularHomology V i : ModuleCat.{w} k)

/-- Isomorphic topological pairs have equal truncated Poincaré polynomials. -/
theorem truncatedPoincarePoly_congr_of_iso {P P' : TopPair.{w}} (e : P ≅ P') {k : Type*}
    [DivisionRing k] (V : ModuleCat.{w} k) (m : ℕ) :
    P.truncatedPoincarePoly V m = P'.truncatedPoincarePoly V m := by
  ext i; simp only [coeff_truncatedPoincarePoly]
  split_ifs with h
  · exact congrArg Nat.cast
      (eqToIso (TopPair.singularHomologyFunctor_obj P V i).symm ≪≫
        (TopPair.singularHomologyFunctor V i).mapIso e ≪≫
        eqToIso (TopPair.singularHomologyFunctor_obj P' V i)).toLinearEquiv.finrank_eq
  · rfl

/-- Evaluating `P.truncatedPoincarePoly V m` at `-1` yields the truncated Euler alternating sum. -/
theorem eval_neg_one_truncatedPoincarePoly (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (P.truncatedPoincarePoly V m).eval (-1) =
      ∑ i ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ i * (Module.finrank k (P.singularHomology V i : ModuleCat.{w} k) : ℤ) := by
  rw [truncatedPoincarePoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Evaluating `P.truncatedPoincarePoly V m` at `1` yields the total dimension up to degree `m`. -/
theorem eval_one_truncatedPoincarePoly (P : TopPair.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (P.truncatedPoincarePoly V m).eval 1 =
      ∑ i ∈ Finset.range (m + 1),
        (Module.finrank k (P.singularHomology V i : ModuleCat.{w} k) : ℤ) := by
  rw [truncatedPoincarePoly_def, eval_finsetSum]; simp

/-- Raising the truncation degree across vanishing relative homology degrees leaves
`TopPair.truncatedPoincarePoly` unchanged. -/
theorem truncatedPoincarePoly_eq_of_isZero {P : TopPair.{w}} {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) {m m' : ℕ} (hmm' : m ≤ m')
    (hz : ∀ i, m < i → i ≤ m' → IsZero (P.singularHomology V i)) :
    P.truncatedPoincarePoly V m' = P.truncatedPoincarePoly V m := by
  ext i; simp only [coeff_truncatedPoincarePoly]
  by_cases him : i ≤ m
  · rw [ite_eq_left him, ite_eq_left (him.trans hmm')]
  · rw [ite_eq_right him]
    split_ifs with him'
    · have : Subsingleton (P.singularHomology V i : ModuleCat.{w} k) :=
        ModuleCat.isZero_iff_subsingleton.mp (hz i (Nat.lt_of_not_ge him) him')
      exact Nat.cast_eq_zero.mpr Module.finrank_zero_of_subsingleton
    · rfl

end TopPair

namespace TopCat

/-- The degree-`m` truncated singular Poincaré polynomial of a topological space `X` with
coefficients in a `k`-vector space `V` over a division ring `k`. -/
def truncatedPoincarePoly (X : TopCat.{w}) {k : Type*} [DivisionRing k] (V : ModuleCat.{w} k)
    (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1),
    Polynomial.C (Module.finrank k
      (((singularHomologyFunctor (ModuleCat.{w} k) i).obj V).obj X : ModuleCat.{w} k) : ℤ) *
      Polynomial.X ^ i

/-- Unfolding equation for `TopCat.truncatedPoincarePoly`. -/
theorem truncatedPoincarePoly_def (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    X.truncatedPoincarePoly V m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (Module.finrank k
          (((singularHomologyFunctor (ModuleCat.{w} k) i).obj V).obj X : ModuleCat.{w} k) : ℤ) *
          Polynomial.X ^ i := rfl

/-- Degree-`i` coefficient of `TopCat.truncatedPoincarePoly`. -/
@[simp, grind =]
theorem coeff_truncatedPoincarePoly (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m i : ℕ) :
    (X.truncatedPoincarePoly V m).coeff i =
      if i ≤ m then
        (Module.finrank k
          (((singularHomologyFunctor (ModuleCat.{w} k) i).obj V).obj X : ModuleCat.{w} k) : ℤ)
      else 0 := by
  simp only [truncatedPoincarePoly_def, coeff_sum_range_C_mul_X_pow, Nat.lt_succ_iff]

/-- Degree-`0` truncation of `TopCat.truncatedPoincarePoly`. -/
@[simp]
theorem truncatedPoincarePoly_zero (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) :
    X.truncatedPoincarePoly V 0 =
      Polynomial.C (Module.finrank k
        (((singularHomologyFunctor (ModuleCat.{w} k) 0).obj V).obj X : ModuleCat.{w} k) : ℤ) := by
  simp [truncatedPoincarePoly_def]

/-- Degree-`(m + 1)` recursion for `TopCat.truncatedPoincarePoly`. -/
theorem truncatedPoincarePoly_succ (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    X.truncatedPoincarePoly V (m + 1) =
      X.truncatedPoincarePoly V m +
        Polynomial.C (Module.finrank k
          (((singularHomologyFunctor (ModuleCat.{w} k) (m + 1)).obj V).obj X :
            ModuleCat.{w} k) : ℤ) * Polynomial.X ^ (m + 1) := by
  rw [truncatedPoincarePoly_def, truncatedPoincarePoly_def, Finset.sum_range_succ]

/-- Every truncated absolute Poincaré polynomial has nonnegative coefficients. -/
theorem hasNonnegCoeffs_truncatedPoincarePoly (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (X.truncatedPoincarePoly V m).HasNonnegCoeffs := fun i ↦ by
  rw [coeff_truncatedPoincarePoly]; split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]

private lemma truncatedPoincarePoly_of_isEmpty_snd {P : TopPair.{w}} [IsEmpty P.snd] {k : Type*}
    [DivisionRing k] (V : ModuleCat.{w} k) (m : ℕ) :
    P.truncatedPoincarePoly V m = P.fst.truncatedPoincarePoly V m := by
  ext i; simp only [TopPair.coeff_truncatedPoincarePoly, coeff_truncatedPoincarePoly]
  split_ifs with h
  · exact congrArg Nat.cast (asIso (P.singularHomologyπ V i)).symm.toLinearEquiv.finrank_eq
  · rfl

/-- Bridge identifying `(TopPair.ofTopCat X).truncatedPoincarePoly` with
`X.truncatedPoincarePoly`. -/
@[simp]
theorem truncatedPoincarePoly_ofTopCat (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (TopPair.ofTopCat X).truncatedPoincarePoly V m = X.truncatedPoincarePoly V m :=
  have : IsEmpty (TopPair.ofTopCat X).snd := inferInstanceAs (IsEmpty PEmpty)
  truncatedPoincarePoly_of_isEmpty_snd V m

/-- Bridge identifying `(TopPair.incl.obj X).truncatedPoincarePoly` with
`X.truncatedPoincarePoly`. -/
theorem truncatedPoincarePoly_incl (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (TopPair.incl.obj X).truncatedPoincarePoly V m = X.truncatedPoincarePoly V m :=
  truncatedPoincarePoly_ofTopCat X V m

/-- Bridge identifying `(TopPair.ofSubset (∅ : Set X)).truncatedPoincarePoly` with
`X.truncatedPoincarePoly`. -/
@[simp]
theorem truncatedPoincarePoly_ofSubset_empty (X : TopCat.{w}) {k : Type*} [DivisionRing k]
    (V : ModuleCat.{w} k) (m : ℕ) :
    (TopPair.ofSubset (∅ : Set X)).truncatedPoincarePoly V m = X.truncatedPoincarePoly V m :=
  have : IsEmpty (TopPair.ofSubset (∅ : Set X)).snd := inferInstanceAs (IsEmpty (∅ : Set X))
  truncatedPoincarePoly_of_isEmpty_snd V m

/-- Bridge identifying `(TopPair.ofInclusion (Set.empty_subset s)).truncatedPoincarePoly` with
`(TopCat.of s).truncatedPoincarePoly`. -/
@[simp]
theorem truncatedPoincarePoly_ofInclusion_empty {Y : TopCat.{w}} (s : Set Y) {k : Type*}
    [DivisionRing k] (V : ModuleCat.{w} k) (m : ℕ) :
    (TopPair.ofInclusion (Set.empty_subset s)).truncatedPoincarePoly V m =
      (TopCat.of s).truncatedPoincarePoly V m :=
  have : IsEmpty (TopPair.ofInclusion (Set.empty_subset s)).snd :=
    inferInstanceAs (IsEmpty (∅ : Set Y))
  truncatedPoincarePoly_of_isEmpty_snd V m

/-- Specialization to `V = ModuleCat.of k k` recovering `TauCeti.bettiNumber k X i` at `i ≤ m`. -/
theorem coeff_truncatedPoincarePoly_self (k : Type w) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] (m i : ℕ) :
    ((TopCat.of X).truncatedPoincarePoly (ModuleCat.of k k) m).coeff i =
      if i ≤ m then (TauCeti.bettiNumber k X i : ℤ) else 0 := by
  rw [coeff_truncatedPoincarePoly, TauCeti.bettiNumber_def]

/-- Polynomial sum form of `TopCat.truncatedPoincarePoly` at `V = ModuleCat.of k k` via
`TauCeti.bettiNumber`. -/
theorem truncatedPoincarePoly_self_eq_sum_bettiNumber (k : Type w) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] (m : ℕ) :
    (TopCat.of X).truncatedPoincarePoly (ModuleCat.of k k) m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (TauCeti.bettiNumber k X i : ℤ) * Polynomial.X ^ i := by
  rw [truncatedPoincarePoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.bettiNumber_def]

/-- Guarded cardinal-rank bridge at `V = ModuleCat.of k k` when `H_i(X; k)` is
finite-dimensional. -/
theorem coeff_truncatedPoincarePoly_self_eq_rank (k : Type w) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] {m i : ℕ} (hi : i ≤ m)
    [Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) i).obj (ModuleCat.of k k)).obj
      (TopCat.of X))] :
    ((((TopCat.of X).truncatedPoincarePoly (ModuleCat.of k k) m).coeff i).toNat : Cardinal) =
      Module.rank k (((singularHomologyFunctor (ModuleCat.{w} k) i).obj (ModuleCat.of k k)).obj
        (TopCat.of X)) := by
  rw [coeff_truncatedPoincarePoly_self, ite_eq_left hi, Int.toNat_natCast,
    TauCeti.bettiNumber_eq_rank]

end TopCat

end
