module

public import PaperLib.Analysis.OrthogonalPolynomials.Hahn

/-!
# Gelfand-Pair Discrete Hahn Polynomials

This module defines the Gelfand-pair specialization `Polynomial.hahnQ K h l k` of the discrete Hahn
polynomials `Polynomial.hahnPoly` (`PaperLib.Analysis.OrthogonalPolynomials.Hahn`) attached to
the symmetric Gelfand pair `(S_{k + l}, S_k × S_l)`:
$$Q_h(X; l, k) \coloneqq H_h(X; -l - 1, -k - 1, k)
  = {}_3F_2\left(\begin{matrix}-h,\, h - l - k - 1,\, -X \\ -l,\, -k\end{matrix}; 1\right).$$

We derive the low-degree formulas (`hahnQ_zero`, `hahnQ_one`), origin normalization
(`eval_hahnQ_zero`), nonvanishing (`hahnQ_ne_zero`), functoriality under field homomorphisms
(`map_hahnQ`), degree bounds and exact degree / leading-coefficient formulas, terminating and full
`₃F₂(1)` hypergeometric representations, and prove the signed binomial transform
(`hahnQ_binomialTransform`), the explicit alternating binomial representation on `{0, ..., k}`
(`eval_hahnQ_eq_binom_sum`), and concrete rational witnesses.

## Main declarations

* `Polynomial.hahnQ`, `Polynomial.hahnQ_def`, `Polynomial.hahnQ_zero`, `Polynomial.hahnQ_one`,
  `Polynomial.eval_hahnQ_zero`, `Polynomial.hahnQ_ne_zero`, `Polynomial.map_hahnQ`:
  Gelfand-pair specialization `Q_h(X; l, k)` and basic API.
* `Polynomial.degree_hahnQ_le`, `Polynomial.natDegree_hahnQ_le`, `Polynomial.degree_hahnQ`,
  `Polynomial.natDegree_hahnQ`, `Polynomial.leadingCoeff_hahnQ`: degree bounds and exact degree /
  leading-coefficient formulas.
* `Polynomial.eval_hahnQ_eq_terminatingGeneralized`, `Polynomial.eval_hahnQ_eq_generalized`:
  terminating and full `₃F₂(1)` hypergeometric representations.
* `Polynomial.hahnQ_binomialTransform`, `Polynomial.eval_hahnQ_eq_binom_sum`,
  `Polynomial.hahnQ_witness_one`, `Polynomial.hahnQ_witness_two`: signed binomial transform,
  explicit alternating binomial sum on `{0, ..., k}`, and concrete `ℚ` witnesses.
-/

public section

open Finset
open scoped Nat

namespace Polynomial

/-! ### Private Helpers -/

private lemma ascPochhammer_eval_neg_natCast {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (k ! : R) * (n.choose k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc]

private lemma ascPochhammer_eval_neg_natCast_desc {R : Type*} [CommRing R] (n k : ℕ) :
    (ascPochhammer R k).eval (-(n : R)) = (-1 : R) ^ k * (n.descFactorial k : R) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

private lemma ascPochhammer_eval_neg_natCast_ne_zero {K : Type*} [Field K] [CharZero K]
    {j m : ℕ} (hjm : j ≤ m) :
    (ascPochhammer K j).eval (-(m : K)) ≠ 0 := by
  rw [ascPochhammer_eval_neg_natCast_desc]
  exact mul_ne_zero (pow_ne_zero j (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hjm).ne')

private lemma sum_range_neg_one_pow_mul_choose_mul_choose {K : Type*} [CommRing K]
    {u k : ℕ} (huk : u ≤ k) (v : ℕ) :
    ∑ z ∈ range (k + 1), (-1 : K) ^ z * (u.choose z : K) * (z.choose v : K) =
      if u = v then (-1 : K) ^ u else 0 := by
  by_cases hvu : v ≤ u
  · have hsub : Icc v u ⊆ range (k + 1) := fun z hz ↦
      mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hz).2.trans huk))
    have hIcc : ∑ z ∈ range (k + 1), (-1 : K) ^ z * (u.choose z : K) * (z.choose v : K) =
        ∑ z ∈ Icc v u, (-1 : K) ^ z * (u.choose z : K) * (z.choose v : K) := by
      symm
      refine sum_subset hsub fun z _ hz ↦ ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hlt | hgt
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul]
    rw [hIcc, ← Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show u + 1 - v = u - v + 1 by omega]
    have hterm : ∀ m ∈ range (u - v + 1),
        (-1 : K) ^ (v + m) * (u.choose (v + m) : K) * ((v + m).choose v : K) =
          ((-1 : K) ^ v * (u.choose v : K)) * ((-1 : K) ^ m * ((u - v).choose m : K)) := by
      intro m _
      have hm := Nat.choose_mul (n := u) (k := v + m) (s := v) (Nat.le_add_right v m)
      rw [Nat.add_sub_cancel_left] at hm
      have hch : (u.choose (v + m) : K) * ((v + m).choose v : K) =
          (u.choose v : K) * ((u - v).choose m : K) := by
        rw [← Nat.cast_mul, hm, Nat.cast_mul]
      rw [mul_assoc, hch, pow_add]
      ring
    rw [sum_congr rfl hterm, ← mul_sum]
    have halt : ∑ m ∈ range (u - v + 1), (-1 : K) ^ m * ((u - v).choose m : K) =
        if u - v = 0 then (1 : K) else 0 := by
      have hi := congrArg (Int.cast (R := K)) (Int.alternating_sum_range_choose (n := u - v))
      push_cast at hi
      simpa only [apply_ite (Int.cast (R := K)), Int.cast_one, Int.cast_zero] using hi
    rw [halt]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u - v ≠ 0 := by omega
      simp [huv, hne]
  · have hlt : u < v := Nat.lt_of_not_ge hvu
    rw [ite_eq_right hlt.ne]
    refine sum_eq_zero fun z _ ↦ ?_
    rcases lt_or_ge z v with hzv | hvz
    · rw [Nat.choose_eq_zero_of_lt hzv, Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hlt hvz), Nat.cast_zero, mul_zero, zero_mul]

private lemma eq_of_binomialTransform_eq {K : Type*} [CommRing K] {k : ℕ} (f g : ℕ → K)
    (hfg : ∀ a ≤ k,
      ∑ y ∈ range (k + 1), (-1 : K) ^ y * (a.choose y : K) * f y =
        ∑ y ∈ range (k + 1), (-1 : K) ^ y * (a.choose y : K) * g y) :
    ∀ x ≤ k, f x = g x := by
  have hinv : ∀ (h : ℕ → K) {x : ℕ}, x ≤ k →
      ∑ a ∈ range (k + 1), (-1 : K) ^ a * (x.choose a : K) *
        (∑ y ∈ range (k + 1), (-1 : K) ^ y * (a.choose y : K) * h y) = h x := by
    intro h x hx
    simp_rw [mul_sum]
    rw [sum_comm]
    have hinner : ∀ y ∈ range (k + 1),
        ∑ a ∈ range (k + 1),
          (-1 : K) ^ a * (x.choose a : K) * ((-1 : K) ^ y * (a.choose y : K) * h y) =
          ((-1 : K) ^ y * h y) * (if x = y then (-1 : K) ^ x else 0) := by
      intro y _
      calc ∑ a ∈ range (k + 1),
              (-1 : K) ^ a * (x.choose a : K) * ((-1 : K) ^ y * (a.choose y : K) * h y)
          = ∑ a ∈ range (k + 1),
              ((-1 : K) ^ y * h y) * ((-1 : K) ^ a * (x.choose a : K) * (a.choose y : K)) :=
            sum_congr rfl fun a _ ↦ by ring
        _ = ((-1 : K) ^ y * h y) *
              ∑ a ∈ range (k + 1), (-1 : K) ^ a * (x.choose a : K) * (a.choose y : K) :=
            (mul_sum _ _ _).symm
        _ = ((-1 : K) ^ y * h y) * (if x = y then (-1 : K) ^ x else 0) := by
            rw [sum_range_neg_one_pow_mul_choose_mul_choose hx y]
    rw [sum_congr rfl hinner, sum_eq_single x]
    · simp only [ite_true]
      have hsq : (-1 : K) ^ x * (-1 : K) ^ x = 1 := by rw [← mul_pow]; norm_num
      linear_combination h x * hsq
    · intro y _ hyx; rw [ite_eq_right hyx.symm, mul_zero]
    · intro hxmem; exact False.elim (hxmem (mem_range.mpr (Nat.lt_succ_of_le hx)))
  intro x hx
  rw [← hinv f hx, ← hinv g hx]
  exact sum_congr rfl fun a ha ↦ by rw [hfg a (Nat.lt_succ_iff.mp (mem_range.mp ha))]

private lemma sum_range_neg_one_pow_mul_choose_mul_choose_sub {K : Type*} [CommRing K]
    {A B : ℕ} (hAB : A ≤ B) (d : ℕ) :
    ∑ m ∈ range (A + 1), (-1 : K) ^ m * (A.choose m : K) * ((B - m).choose d : K) =
      if A ≤ d then ((B - A).choose (d - A) : K) else 0 := by
  have hX : (X : K[X]) ^ A =
      ∑ m ∈ range (A + 1), (-1 : K[X]) ^ m * (X + 1 : K[X]) ^ (A - m) * (A.choose m : K[X]) := by
    have hp := add_pow (-1 : K[X]) (X + 1 : K[X]) A
    have hadd : (-1 : K[X]) + (X + 1) = X := by ring
    rwa [hadd] at hp
  have hmul : (X + 1 : K[X]) ^ (B - A) * (X : K[X]) ^ A =
      ∑ m ∈ range (A + 1),
        C ((-1 : K) ^ m * (A.choose m : K)) * (X + 1 : K[X]) ^ (B - m) := by
    rw [hX, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmA : m ≤ A := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hexp : (B - A) + (A - m) = B - m := by omega
    calc (X + 1 : K[X]) ^ (B - A) *
          ((-1 : K[X]) ^ m * (X + 1 : K[X]) ^ (A - m) * (A.choose m : K[X]))
        = C ((-1 : K) ^ m * (A.choose m : K)) *
            ((X + 1 : K[X]) ^ (B - A) * (X + 1 : K[X]) ^ (A - m)) := by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
      _ = C ((-1 : K) ^ m * (A.choose m : K)) * (X + 1 : K[X]) ^ (B - m) := by
          rw [← pow_add, hexp]
  have hcoeff := congrArg (fun p : K[X] ↦ p.coeff d) hmul
  rw [coeff_mul_X_pow', coeff_X_add_one_pow, finsetSum_coeff] at hcoeff
  have hrhs : ∑ m ∈ range (A + 1),
      (C ((-1 : K) ^ m * (A.choose m : K)) * (X + 1 : K[X]) ^ (B - m)).coeff d =
      ∑ m ∈ range (A + 1), (-1 : K) ^ m * (A.choose m : K) * ((B - m).choose d : K) :=
    sum_congr rfl fun m _ ↦ by rw [coeff_C_mul, coeff_X_add_one_pow]
  rw [hrhs] at hcoeff
  exact hcoeff.symm

private lemma binom_sum_inner_eval {K : Type*} [CommRing K] {h k a j : ℕ}
    (ha : a ≤ k) (hj : j ≤ h) :
    ∑ y ∈ range (k + 1),
        (-1 : K) ^ y * (a.choose y : K) * ((k - y).choose (h - j) : K) * (y.choose j : K) =
      if j ≤ a ∧ a ≤ h then
        (-1 : K) ^ j * (a.choose j : K) * ((k - a).choose (h - a) : K)
      else 0 := by
  by_cases hja : j ≤ a
  · have hsub : Icc j a ⊆ range (k + 1) := fun y hy ↦
      mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hy).2.trans ha))
    have hIcc : ∑ y ∈ range (k + 1),
          (-1 : K) ^ y * (a.choose y : K) * ((k - y).choose (h - j) : K) * (y.choose j : K) =
        ∑ y ∈ Icc j a,
          (-1 : K) ^ y * (a.choose y : K) * ((k - y).choose (h - j) : K) * (y.choose j : K) := by
      symm
      refine sum_subset hsub fun y _ hy ↦ ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
    rw [hIcc, ← Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show a + 1 - j = a - j + 1 by omega]
    have hterm : ∀ m ∈ range (a - j + 1),
        (-1 : K) ^ (j + m) * (a.choose (j + m) : K) *
            ((k - (j + m)).choose (h - j) : K) * ((j + m).choose j : K) =
          ((-1 : K) ^ j * (a.choose j : K)) *
            ((-1 : K) ^ m * ((a - j).choose m : K) * (((k - j) - m).choose (h - j) : K)) := by
      intro m _
      have hm := Nat.choose_mul (n := a) (k := j + m) (s := j) (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left] at hm
      have hch : (a.choose (j + m) : K) * ((j + m).choose j : K) =
          (a.choose j : K) * ((a - j).choose m : K) := by
        rw [← Nat.cast_mul, hm, Nat.cast_mul]
      rw [show k - (j + m) = (k - j) - m by omega, pow_add]
      calc ((-1 : K) ^ j * (-1 : K) ^ m) * (a.choose (j + m) : K) *
            (((k - j) - m).choose (h - j) : K) * ((j + m).choose j : K)
          = (-1 : K) ^ j * (-1 : K) ^ m * ((a.choose (j + m) : K) * ((j + m).choose j : K)) *
              (((k - j) - m).choose (h - j) : K) := by ring
        _ = (-1 : K) ^ j * (-1 : K) ^ m * ((a.choose j : K) * ((a - j).choose m : K)) *
              (((k - j) - m).choose (h - j) : K) := by rw [hch]
        _ = ((-1 : K) ^ j * (a.choose j : K)) *
              ((-1 : K) ^ m * ((a - j).choose m : K) * (((k - j) - m).choose (h - j) : K)) := by
            ring
    rw [sum_congr rfl hterm, ← mul_sum,
      sum_range_neg_one_pow_mul_choose_mul_choose_sub (A := a - j) (B := k - j) (by omega)
        (h - j)]
    by_cases hah : a ≤ h
    · have hsub1 : (if a - j ≤ h - j then ((k - j - (a - j)).choose (h - j - (a - j)) : K)
          else 0) = ((k - a).choose (h - a) : K) := by
        rw [ite_eq_left (by omega : a - j ≤ h - j),
          show k - j - (a - j) = k - a by omega, show h - j - (a - j) = h - a by omega]
      rw [hsub1, ite_eq_left ⟨hja, hah⟩]
    · have hsub0 : (if a - j ≤ h - j then ((k - j - (a - j)).choose (h - j - (a - j)) : K)
          else 0) = 0 :=
        ite_eq_right (by omega : ¬ (a - j ≤ h - j))
      rw [hsub0, mul_zero, ite_eq_right (fun hboth ↦ hah hboth.2)]
  · rw [ite_eq_right (fun hboth ↦ hja hboth.1)]
    refine sum_eq_zero fun y _ ↦ ?_
    have haj : a < j := Nat.lt_of_not_ge hja
    rcases lt_or_ge y j with hyj | hjy
    · rw [Nat.choose_eq_zero_of_lt hyj, Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le haj hjy), Nat.cast_zero, mul_zero,
        zero_mul, zero_mul]

private lemma sum_range_choose_add_mul_choose_sub (m l a : ℕ) (hal : a ≤ l) :
    ∑ j ∈ range (a + 1), (m + j).choose j * (l - j).choose (a - j) = (m + l + 1).choose a := by
  induction l generalizing a with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hal
    simp
  | succ l ih =>
    rcases a with _ | a
    · simp
    · have hal' : a ≤ l := Nat.le_of_succ_le_succ hal
      by_cases h_eq : a + 1 = l + 1
      · rw [h_eq]
        have h1 : ∑ j ∈ range (l + 1 + 1), (m + j).choose j * (l + 1 - j).choose (l + 1 - j) =
            ∑ j ∈ range (l + 1 + 1), (m + j).choose j :=
          sum_congr rfl fun j _ ↦ by rw [Nat.choose_self, mul_one]
        have h2 : ∑ j ∈ range (l + 1 + 1), (m + j).choose j =
            ∑ j ∈ range (l + 1 + 1), (j + m).choose m :=
          sum_congr rfl fun j _ ↦ by rw [Nat.add_comm m j, Nat.choose_symm_add]
        rw [h1, h2, Nat.sum_range_add_choose (l + 1) m,
          Nat.choose_symm_of_eq_add (by omega : l + 1 + m + 1 = (m + 1) + (l + 1))]
        congr 1; omega
      · have hlt : a + 1 ≤ l := by omega
        have hsplit :
            ∑ j ∈ range (a + 2), (m + j).choose j * (l + 1 - j).choose (a + 1 - j) =
              ∑ j ∈ range (a + 1), (m + j).choose j * (l - j).choose (a - j) +
                ∑ j ∈ range (a + 2), (m + j).choose j * (l - j).choose (a + 1 - j) := by
          rw [sum_range_succ _ (a + 1), show (l + 1 - (a + 1)).choose (a + 1 - (a + 1)) =
            (l - (a + 1)).choose (a + 1 - (a + 1)) by simp]
          have hterms :
              ∑ j ∈ range (a + 1), (m + j).choose j * (l + 1 - j).choose (a + 1 - j) =
                ∑ j ∈ range (a + 1), (m + j).choose j * (l - j).choose (a - j) +
                  ∑ j ∈ range (a + 1), (m + j).choose j * (l - j).choose (a + 1 - j) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j hj ↦ ?_
            have hjle : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
            rw [show l + 1 - j = (l - j) + 1 by omega, show a + 1 - j = (a - j) + 1 by omega,
              Nat.choose_succ_succ', mul_add]
          rw [hterms, add_assoc, ← sum_range_succ
            (fun j ↦ (m + j).choose j * (l - j).choose (a + 1 - j)) (a + 1)]
        rw [hsplit, ih a hal', ih (a + 1) hlt,
          show m + (l + 1) + 1 = (m + l + 1) + 1 by omega, Nat.choose_succ_succ' (m + l + 1) a]

/-! ### Section 1: Definition, Low Degrees, Evaluations, and Base Change -/

section Field

variable (K : Type*) [Field K]

/-- The Gelfand-pair Hahn polynomial $Q_h(X; l, k) \in K[X]$ for $(S_{k + l}, S_k \times S_l)$,
defined via `Polynomial.hahnPoly` as `hahnPoly (-(l : K) - 1) (-(k : K) - 1) k h`. -/
noncomputable def hahnQ (h l k : ℕ) : K[X] :=
  hahnPoly (-(l : K) - 1) (-(k : K) - 1) k h

/-- Definitional expansion of `Polynomial.hahnQ` in terms of `Polynomial.hahnPoly`. -/
theorem hahnQ_def (h l k : ℕ) :
    hahnQ K h l k = hahnPoly (-(l : K) - 1) (-(k : K) - 1) k h := by
  rfl

/-- The degree-`0` Gelfand-pair Hahn polynomial `hahnQ K 0 l k` is `1`. -/
@[simp, grind =]
theorem hahnQ_zero (l k : ℕ) : hahnQ K 0 l k = 1 := by
  rw [hahnQ_def, hahnPoly_zero]

/-- The degree-`1` Gelfand-pair Hahn polynomial is
`1 - C (((l : K) + (k : K)) / ((l : K) * (k : K))) * X`. -/
theorem hahnQ_one (l k : ℕ) :
    hahnQ K 1 l k = 1 - C (((l : K) + (k : K)) / ((l : K) * (k : K))) * X := by
  rw [hahnQ_def, hahnPoly_one]
  have hnum : -(l : K) - 1 + (-(k : K) - 1) + 2 = -((l : K) + (k : K)) := by ring
  have hden : (k : K) * (-(l : K) - 1 + 1) = -((l : K) * (k : K)) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Origin normalization: `(hahnQ K h l k).eval 0 = 1`. -/
@[simp, grind =]
theorem eval_hahnQ_zero (h l k : ℕ) : (hahnQ K h l k).eval 0 = 1 := by
  rw [hahnQ_def, eval_zero_hahnPoly]

/-- Every Gelfand-pair Hahn polynomial `hahnQ K h l k` is nonzero. -/
theorem hahnQ_ne_zero (h l k : ℕ) : hahnQ K h l k ≠ 0 := by
  rw [hahnQ_def]
  exact hahnPoly_ne_zero _ _ k h

/-- The degree of `hahnQ K h l k` is at most `h`. -/
theorem degree_hahnQ_le (h l k : ℕ) : (hahnQ K h l k).degree ≤ h := by
  rw [hahnQ_def]
  exact hahnPoly_degree_le _ _ k h

/-- The `natDegree` of `hahnQ K h l k` is at most `h`. -/
theorem natDegree_hahnQ_le (h l k : ℕ) : (hahnQ K h l k).natDegree ≤ h := by
  rw [hahnQ_def]
  exact hahnPoly_natDegree_le _ _ k h

end Field

/-- Functoriality of `Polynomial.hahnQ` under field homomorphisms. -/
@[simp]
theorem map_hahnQ {K L : Type*} [Field K] [Field L] (f : K →+* L) (h l k : ℕ) :
    (hahnQ K h l k).map f = hahnQ L h l k := by
  rw [hahnQ_def, hahnQ_def, map_hahnPoly]
  simp only [map_sub, map_neg, map_natCast, map_one]

/-! ### Section 2: Hypergeometric `₃F₂(1)` Representations -/

section Hypergeometric

variable (K : Type*) [Field K]

/-- Terminating `₃F₂(1)` representation of `hahnQ K h l k` when `h ≤ l` and `h ≤ k`:
`Q_h(x; l, k) = ₃F₂(-h, h - l - k - 1, -x; -l, -k; 1)`. -/
theorem eval_hahnQ_eq_terminatingGeneralized {h l k : ℕ} (_hhl : h ≤ l) (_hhk : h ≤ k) (x : K) :
    (hahnQ K h l k).eval x =
      Hypergeometric.terminatingGeneralized h
        ![-(h : K), (h : K) - (l : K) - (k : K) - 1, -x] ![-(l : K), -(k : K)] 1 := by
  rw [hahnQ_def, eval_hahnPoly_eq_terminatingGeneralized]
  have hlow : -(l : K) - 1 + 1 = -(l : K) := by ring
  have hmid : (h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1 =
      (h : K) - (l : K) - (k : K) - 1 := by ring
  rw [hlow, hmid]

/-- Full `Hypergeometric.generalized` `₃F₂(1)` representation of `hahnQ K h l k` over any
topological field `K` when `h ≤ l` and `h ≤ k`. -/
theorem eval_hahnQ_eq_generalized [TopologicalSpace K] {h l k : ℕ} (hhl : h ≤ l) (hhk : h ≤ k)
    (x : K) :
    (hahnQ K h l k).eval x =
      Hypergeometric.generalized
        ![-(h : K), (h : K) - (l : K) - (k : K) - 1, -x] ![-(l : K), -(k : K)] 1 := by
  rw [eval_hahnQ_eq_terminatingGeneralized K hhl hhk x,
    Hypergeometric.terminatingGeneralized_eq_generalized (i₀ := 0) (ha := rfl)]

end Hypergeometric

/-! ### Section 3: Characteristic-Zero Degree, Binomial Transform, and Binomial Expansion -/

section CharZero

variable (K : Type*) [Field K] [CharZero K]

private lemma hahnQ_degree_hyp {h l k : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) :
    (ascPochhammer K h).eval (-(l : K) - 1 + 1) ≠ 0 ∧
      (ascPochhammer K h).eval ((h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1) ≠ 0 := by
  have hhl' : h ≤ l + k + 1 - h := by omega
  refine ⟨?_, ?_⟩
  · rw [show -(l : K) - 1 + 1 = -(l : K) by ring]
    exact ascPochhammer_eval_neg_natCast_ne_zero (K := K) hhl
  · have harg : (h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1 =
        -((l + k + 1 - h : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : h ≤ l + k + 1)]
      push_cast; ring
    rw [harg]
    exact ascPochhammer_eval_neg_natCast_ne_zero (K := K) hhl'

/-- In characteristic zero, when `h ≤ k` and `h ≤ l`, `hahnQ K h l k` has exact degree `h`. -/
theorem degree_hahnQ {h l k : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) : (hahnQ K h l k).degree = h := by
  obtain ⟨h1, h4⟩ := hahnQ_degree_hyp K hhk hhl
  rw [hahnQ_def]
  exact hahnPoly_degree (-(l : K) - 1) (-(k : K) - 1) hhk h1 h4

/-- In characteristic zero, when `h ≤ k` and `h ≤ l`, `hahnQ K h l k` has exact `natDegree`
equal to `h`. -/
theorem natDegree_hahnQ {h l k : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) :
    (hahnQ K h l k).natDegree = h :=
  natDegree_eq_of_degree_eq_some (degree_hahnQ K hhk hhl)

/-- In characteristic zero, when `h ≤ k` and `h ≤ l`, the leading coefficient of `hahnQ K h l k`
is `(-1)^h * (l + k + 1 - h).descFactorial h / (l.descFactorial h * k.descFactorial h)`. -/
theorem leadingCoeff_hahnQ {h l k : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) :
    (hahnQ K h l k).leadingCoeff =
      (-1 : K) ^ h *
        ((Nat.descFactorial (l + k + 1 - h) h : K) /
          ((Nat.descFactorial l h : K) * (Nat.descFactorial k h : K))) := by
  obtain ⟨h1, h4⟩ := hahnQ_degree_hyp K hhk hhl
  rw [hahnQ_def, hahnPoly_leadingCoeff (-(l : K) - 1) (-(k : K) - 1) hhk h1 h4]
  have harg : (h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1 = -((l + k + 1 - h : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : h ≤ l + k + 1)]; push_cast; ring
  rw [show -(l : K) - 1 + 1 = -(l : K) by ring, harg, ascPochhammer_eval_neg_natCast_desc,
    ascPochhammer_eval_neg_natCast_desc, ascPochhammer_eval_neg_natCast_desc]
  have hsq : (-1 : K) ^ h * (-1 : K) ^ h = 1 := by rw [← mul_pow]; norm_num
  have hden : ((-1 : K) ^ h * (Nat.descFactorial k h : K)) *
      ((-1 : K) ^ h * (Nat.descFactorial l h : K)) =
      (Nat.descFactorial l h : K) * (Nat.descFactorial k h : K) := by
    calc ((-1 : K) ^ h * (Nat.descFactorial k h : K)) *
          ((-1 : K) ^ h * (Nat.descFactorial l h : K))
        = ((-1 : K) ^ h * (-1 : K) ^ h) *
            ((Nat.descFactorial l h : K) * (Nat.descFactorial k h : K)) := by ring
      _ = (Nat.descFactorial l h : K) * (Nat.descFactorial k h : K) := by rw [hsq, one_mul]
  rw [hden, mul_div_assoc']

private lemma eval_hahnQ_natCast {h l k : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) (x : ℕ) :
    (hahnQ K h l k).eval (x : K) =
      ∑ j ∈ range (h + 1),
        (-1 : K) ^ j *
          (((Nat.descFactorial h j : K) * (Nat.descFactorial (l + k + 1 - h) j : K)) /
            ((Nat.descFactorial l j : K) * (Nat.descFactorial k j : K))) *
          (x.choose j : K) := by
  rw [hahnQ_def, eval_hahnPoly]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjh : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have harg : (h : K) + (-(l : K) - 1) + (-(k : K) - 1) + 1 = -((l + k + 1 - h : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : h ≤ l + k + 1)]; push_cast; ring
  rw [show -(l : K) - 1 + 1 = -(l : K) by ring, harg, ascPochhammer_eval_neg_natCast_desc,
    ascPochhammer_eval_neg_natCast_desc, ascPochhammer_eval_neg_natCast_desc,
    ascPochhammer_eval_neg_natCast_desc, ascPochhammer_eval_neg_natCast]
  have hld : (Nat.descFactorial l j : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hjh.trans hhl)).ne'
  have hkd : (Nat.descFactorial k j : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hjh.trans hhk)).ne'
  have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  field_simp [hld, hkd, hjf]

/-- **Signed binomial transform of `hahnQ`**: for `h ≤ k`, `h ≤ l`, and `a ≤ k`,
`∑ x ≤ k, (-1)^x C(a, x) Q_h(x; l, k)` equals `h^{\underline{a}} (l + k + 1 - h)^{\underline{a}}
/ (l^{\underline{a}} k^{\underline{a}})` when `a ≤ h`, and `0` when `h < a`. -/
theorem hahnQ_binomialTransform {h l k a : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) (ha : a ≤ k) :
    ∑ x ∈ range (k + 1), (-1 : K) ^ x * (a.choose x : K) * (hahnQ K h l k).eval (x : K) =
      if a ≤ h then
        ((Nat.descFactorial h a : K) * (Nat.descFactorial (l + k + 1 - h) a : K)) /
          ((Nat.descFactorial l a : K) * (Nat.descFactorial k a : K))
      else 0 := by
  let c : ℕ → K := fun j ↦
    ((Nat.descFactorial h j : K) * (Nat.descFactorial (l + k + 1 - h) j : K)) /
      ((Nat.descFactorial l j : K) * (Nat.descFactorial k j : K))
  have heval : ∑ x ∈ range (k + 1),
      (-1 : K) ^ x * (a.choose x : K) * (hahnQ K h l k).eval (x : K) =
      ∑ j ∈ range (h + 1),
        ((-1 : K) ^ j * c j) *
          ∑ x ∈ range (k + 1), (-1 : K) ^ x * (a.choose x : K) * (x.choose j : K) := by
    calc ∑ x ∈ range (k + 1),
            (-1 : K) ^ x * (a.choose x : K) * (hahnQ K h l k).eval (x : K)
        = ∑ x ∈ range (k + 1), ∑ j ∈ range (h + 1),
            ((-1 : K) ^ j * c j) * ((-1 : K) ^ x * (a.choose x : K) * (x.choose j : K)) := by
          refine sum_congr rfl fun x _ ↦ ?_
          rw [eval_hahnQ_natCast K hhk hhl x, mul_sum]
          exact sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
      _ = ∑ j ∈ range (h + 1), ∑ x ∈ range (k + 1),
            ((-1 : K) ^ j * c j) * ((-1 : K) ^ x * (a.choose x : K) * (x.choose j : K)) :=
          sum_comm
      _ = ∑ j ∈ range (h + 1),
            ((-1 : K) ^ j * c j) *
              ∑ x ∈ range (k + 1), (-1 : K) ^ x * (a.choose x : K) * (x.choose j : K) :=
          sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
  rw [heval]
  have hinner : ∑ j ∈ range (h + 1), ((-1 : K) ^ j * c j) *
        ∑ x ∈ range (k + 1), (-1 : K) ^ x * (a.choose x : K) * (x.choose j : K) =
      ∑ j ∈ range (h + 1), ((-1 : K) ^ j * c j) * (if a = j then (-1 : K) ^ a else 0) :=
    sum_congr rfl fun j _ ↦ by rw [sum_range_neg_one_pow_mul_choose_mul_choose ha j]
  rw [hinner]
  by_cases hah : a ≤ h
  · rw [ite_eq_left hah, sum_eq_single a]
    · simp only [ite_true]
      have hsq : (-1 : K) ^ a * (-1 : K) ^ a = 1 := by rw [← mul_pow]; norm_num
      dsimp only [c]
      linear_combination c a * hsq
    · intro j _ hja; rw [ite_eq_right hja.symm, mul_zero]
    · intro ha_mem; exact False.elim (ha_mem (mem_range.mpr (Nat.lt_succ_of_le hah)))
  · rw [ite_eq_right hah]
    refine sum_eq_zero fun j hj ↦ ?_
    have hjh : j ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ite_eq_right (by omega : a ≠ j), mul_zero]

/-- **Explicit alternating binomial representation of `hahnQ`**: for `h ≤ k`, `h ≤ l`, and
`x ≤ k`,
`Q_h(x; l, k) = C(k, h)⁻¹ * ∑ j ≤ h, (-1)^j * (C(k - h + j, j) / C(l, j)) * C(k - x, h - j)
* C(x, j)`. -/
theorem eval_hahnQ_eq_binom_sum {h l k x : ℕ} (hhk : h ≤ k) (hhl : h ≤ l) (hx : x ≤ k) :
    (hahnQ K h l k).eval (x : K) =
      ((k.choose h : K))⁻¹ *
        ∑ j ∈ range (h + 1),
          (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
            ((k - x).choose (h - j) : K) * (x.choose j : K) := by
  let g : ℕ → K := fun y ↦
    ((k.choose h : K))⁻¹ *
      ∑ j ∈ range (h + 1),
        (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
          ((k - y).choose (h - j) : K) * (y.choose j : K)
  refine eq_of_binomialTransform_eq (fun y ↦ (hahnQ K h l k).eval (y : K)) g (fun a ha ↦ ?_) x hx
  rw [hahnQ_binomialTransform K hhk hhl ha]
  have hrhs_swap : ∑ y ∈ range (k + 1), (-1 : K) ^ y * (a.choose y : K) * g y =
      ((k.choose h : K))⁻¹ *
        ∑ j ∈ range (h + 1),
          (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
            ∑ y ∈ range (k + 1),
              (-1 : K) ^ y * (a.choose y : K) *
                ((k - y).choose (h - j) : K) * (y.choose j : K) := by
    calc ∑ y ∈ range (k + 1), (-1 : K) ^ y * (a.choose y : K) * g y
        = ∑ y ∈ range (k + 1), ∑ j ∈ range (h + 1),
            ((k.choose h : K))⁻¹ *
              ((-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
                ((-1 : K) ^ y * (a.choose y : K) *
                  ((k - y).choose (h - j) : K) * (y.choose j : K))) := by
          refine sum_congr rfl fun y _ ↦ ?_
          dsimp only [g]
          rw [← mul_assoc, mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ range (h + 1), ∑ y ∈ range (k + 1),
            ((k.choose h : K))⁻¹ *
              ((-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
                ((-1 : K) ^ y * (a.choose y : K) *
                  ((k - y).choose (h - j) : K) * (y.choose j : K))) := sum_comm
      _ = ((k.choose h : K))⁻¹ *
            ∑ j ∈ range (h + 1),
              (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
                ∑ y ∈ range (k + 1),
                  (-1 : K) ^ y * (a.choose y : K) *
                    ((k - y).choose (h - j) : K) * (y.choose j : K) := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, mul_sum]
          exact sum_congr rfl fun y _ ↦ by ring
  have hinner_sub :
      ∑ j ∈ range (h + 1),
          (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
            ∑ y ∈ range (k + 1),
              (-1 : K) ^ y * (a.choose y : K) * ((k - y).choose (h - j) : K) * (y.choose j : K) =
        ∑ j ∈ range (h + 1),
          (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
            (if j ≤ a ∧ a ≤ h then
              (-1 : K) ^ j * (a.choose j : K) * ((k - a).choose (h - a) : K) else 0) :=
    sum_congr rfl fun j hj ↦ by
      rw [binom_sum_inner_eval ha (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [hrhs_swap, hinner_sub]
  by_cases hah : a ≤ h
  · rw [ite_eq_left hah]
    have hal : a ≤ l := hah.trans hhl
    have hrestrict :
        ∑ j ∈ range (h + 1),
            (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
              (if j ≤ a ∧ a ≤ h then
                (-1 : K) ^ j * (a.choose j : K) * ((k - a).choose (h - a) : K) else 0) =
          ∑ j ∈ range (a + 1),
            (((k - h + j).choose j : K) * ((l - j).choose (a - j) : K)) *
              (((k - a).choose (h - a) : K) / (l.choose a : K)) := by
      rw [← sum_subset (range_mono (Nat.succ_le_succ hah))]
      · refine sum_congr rfl fun j hj ↦ ?_
        have hja : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [ite_eq_left ⟨hja, hah⟩]
        have hch : (l.choose a : K) * (a.choose j : K) =
            (l.choose j : K) * ((l - j).choose (a - j) : K) := by
          rw [← Nat.cast_mul, Nat.choose_mul (n := l) (k := a) (s := j) hja, Nat.cast_mul]
        have hlj : (l.choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hja.trans hal)).ne'
        have hla : (l.choose a : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hal).ne'
        have hsq : ((-1 : K) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        field_simp [hlj, hla]
        rw [hsq, one_mul]
        linear_combination ((k - h + j).choose j : K) * ((k - a).choose (h - a) : K) * hch
      · intro j _ hnot
        have haj : a < j := by rw [mem_range, Nat.lt_succ_iff, not_le] at hnot; exact hnot
        rw [ite_eq_right (fun hboth ↦ Nat.not_le_of_lt haj hboth.1), mul_zero]
    have hcv : ∑ j ∈ range (a + 1),
          ((k - h + j).choose j : K) * ((l - j).choose (a - j) : K) =
        ((l + k + 1 - h).choose a : K) := by
      have hnat := sum_range_choose_add_mul_choose_sub (k - h) l a hal
      rw [show k - h + l + 1 = l + k + 1 - h by omega] at hnat
      exact_mod_cast hnat
    rw [hrestrict, ← sum_mul, hcv]
    have hak : a ≤ k := hah.trans hhk
    have hkh_ne : (k.choose h : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hhk).ne'
    have hka_ne : (k.choose a : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hak).ne'
    have hla_ne : (l.choose a : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hal).ne'
    have hdf_h : (Nat.descFactorial h a : K) = (a ! : K) * (h.choose a : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose h a
    have hdf_M : (Nat.descFactorial (l + k + 1 - h) a : K) =
        (a ! : K) * ((l + k + 1 - h).choose a : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (l + k + 1 - h) a
    have hdf_l : (Nat.descFactorial l a : K) = (a ! : K) * (l.choose a : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l a
    have hdf_k : (Nat.descFactorial k a : K) = (a ! : K) * (k.choose a : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k a
    have hk_ch : (k.choose h : K) * (h.choose a : K) =
        (k.choose a : K) * ((k - a).choose (h - a) : K) := by
      rw [← Nat.cast_mul, Nat.choose_mul (n := k) (k := h) (s := a) hah, Nat.cast_mul]
    have haf : (a ! : K) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    rw [hdf_h, hdf_M, hdf_l, hdf_k]
    field_simp [hkh_ne, hla_ne, hka_ne, haf]
    linear_combination ((l + k + 1 - h).choose a : K) * hk_ch
  · rw [ite_eq_right hah]
    have hzero : ∀ j ∈ range (h + 1),
        (-1 : K) ^ j * (((k - h + j).choose j : K) / (l.choose j : K)) *
          (if j ≤ a ∧ a ≤ h then
            (-1 : K) ^ j * (a.choose j : K) * ((k - a).choose (h - a) : K) else 0) = 0 :=
      fun j _ ↦ by rw [ite_eq_right (fun hboth ↦ hah hboth.2), mul_zero]
    rw [sum_eq_zero hzero, mul_zero]

end CharZero

/-! ### Section 4: Non-Vacuity Witnesses -/

/-- Concrete degree-`1` Gelfand-pair witness over `ℚ`: `hahnQ ℚ 1 2 2 = 1 - X` has `natDegree` `1`,
evaluates to `0` at `1` and `-1` at `2` (agreeing with `eval_hahnQ_eq_binom_sum`), and has signed
binomial transform `1` at `a = 1`. -/
theorem hahnQ_witness_one :
    hahnQ ℚ 1 2 2 = 1 - X ∧
      (hahnQ ℚ 1 2 2).natDegree = 1 ∧
      (hahnQ ℚ 1 2 2).eval 1 = 0 ∧
      (hahnQ ℚ 1 2 2).eval 2 = -1 ∧
      ∑ x ∈ range 3, (-1 : ℚ) ^ x * ((1 : ℕ).choose x : ℚ) * (hahnQ ℚ 1 2 2).eval (x : ℚ) =
        1 := by
  have h1 : hahnQ ℚ 1 2 2 = 1 - X := by rw [hahnQ_one]; norm_num
  refine ⟨h1, natDegree_hahnQ ℚ (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [h1]; norm_num
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
      eval_hahnQ_eq_binom_sum ℚ (h := 1) (l := 2) (k := 2) (x := 2)
        (by decide) (by decide) (by decide), sum_range_succ, sum_range_one]
    norm_num
  · have hbt := hahnQ_binomialTransform ℚ (h := 1) (l := 2) (k := 2) (a := 1)
      (by decide) (by decide) (by decide)
    rw [show range 3 = range (2 + 1) from rfl, hbt]
    simp only [le_refl, ↓reduceIte, Nat.descFactorial_one]
    norm_num

/-- Concrete degree-`2` Gelfand-pair witness over `ℚ`:
`hahnQ ℚ 2 2 2 = 1 - C 3 * X + C (3 / 2) * X ^ 2` has `natDegree` `2` and evaluates to `-1 / 2`
at `1` and `1` at `2`. -/
theorem hahnQ_witness_two :
    hahnQ ℚ 2 2 2 = 1 - C 3 * X + C (3 / 2 : ℚ) * X ^ 2 ∧
      (hahnQ ℚ 2 2 2).natDegree = 2 ∧
      (hahnQ ℚ 2 2 2).eval 1 = -1 / 2 ∧
      (hahnQ ℚ 2 2 2).eval 2 = 1 := by
  have h2 : hahnQ ℚ 2 2 2 = 1 - C 3 * X + C (3 / 2 : ℚ) * X ^ 2 := by
    rw [hahnQ_def, hahnPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
    have hpoch2 : ∀ w : ℚ, (ascPochhammer ℚ 2).eval w = w * (w + 1) := fun w ↦ by
      rw [ascPochhammer_succ_eval, ascPochhammer_one, eval_X, Nat.cast_one]
    have hcomp2 : (ascPochhammer ℚ 2).comp (-X) = (-X) * (-X + 1) := by
      rw [ascPochhammer_succ_right, ascPochhammer_one, mul_comp, add_comp, X_comp,
        Nat.cast_one, one_comp]
    simp only [hcomp2, hpoch2, ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X,
      one_comp, X_comp, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat]
    norm_num
    have hC : C (3 : ℚ) = C (3 / 2 : ℚ) + C (3 / 2 : ℚ) := by
      rw [← map_add]; norm_num
    rw [hC]
    ring
  refine ⟨h2, natDegree_hahnQ ℚ (by decide) (by decide), ?_, ?_⟩
  · rw [h2]; norm_num
  · rw [h2]; norm_num

end Polynomial
