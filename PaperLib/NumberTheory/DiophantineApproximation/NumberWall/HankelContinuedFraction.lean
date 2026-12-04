module

public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Diagonal
public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hankel Determinants, Diagonally-Aligned Half-Walls, and Continued Fractions in $K((z^{-1}))$

Connects Hankel determinants and diagonally-aligned half-walls of formal Laurent series
$\theta \in K((z^{-1}))$ over an arbitrary field $K$ to the continued-fraction expansion
algorithm (`LaurentSeries.cfPartialQuot`, `LaurentSeries.cfDenDegSum`):

1. **Coefficient sequence & shift**: `PaperLib.NumberWall.laurentCoeffSeq` extracts the
   nonnegative-index coefficients `n ↦ θ.coeff (n : ℤ)`; multiplying $\theta$ by
   `polyAtInf (X ^ j)` shifts this sequence left by $j$
   (`PaperLib.NumberWall.laurentCoeffSeq_mul_X_pow`) and preserves irrationality
   (`PaperLib.NumberWall.mul_X_pow_not_mem_range_ratFuncAtInf`).
2. **Linear-algebra characterization of Hankel singularity**:
   `hankelDet (laurentCoeffSeq θ) i 1 = 0` if and only if there is a nonzero polynomial
   $Q \in K[z]$ of degree $< i$ whose product $Q \theta$ has vanishing $z^{-1}, \dots, z^{-i}$
   coefficients (`PaperLib.NumberWall.hankelDet_eq_zero_iff_exists_poly`), equivalently fractional
   distance $\|Q \theta\|_2 < 2^{-i}$
   (`PaperLib.NumberWall.hankelDet_eq_zero_iff_exists_infFracAbs_lt`).
3. **Hankel nonvanishing and convergent denominator degrees**: for any irrational
   $\theta \notin K(z)$ and $i \ge 1$, `hankelDet (laurentCoeffSeq θ) i 1 ≠ 0` if and only if
   $i = \sum_{n=1}^k \deg a_n(\theta)$ for some $k \ge 1$
   (`PaperLib.NumberWall.hankelDet_ne_zero_iff_exists_cfDenDegSum`).
4. **Diagonal half-wall columns**: translating via `diagHalfWall_eq_hankelDet` and
   `diagHalfWall_shift` characterizes nonvanishing along column $1$
   (`PaperLib.NumberWall.diagHalfWall_even_one_ne_zero_iff`) and every shifted column $j + 1$
   (`PaperLib.NumberWall.diagHalfWall_shift_even_ne_zero_iff`).
5. **Concrete non-vacuity witness**: over `ZMod 2`, $\xi = [0; z, z, \dots]$ has all positive-order
   Hankel determinants nonzero (`PaperLib.NumberWall.hankelDet_zmodTwo_X_ne_zero`,
   `PaperLib.NumberWall.diagHalfWall_zmodTwo_X_even_one_ne_zero`).

## Main declarations

* `PaperLib.NumberWall.laurentCoeffSeq`, `PaperLib.NumberWall.laurentCoeffSeq_def`,
  `PaperLib.NumberWall.laurentCoeffSeq_apply`, `PaperLib.NumberWall.laurentCoeffSeq_mul_X_pow`,
  `PaperLib.NumberWall.mul_X_pow_not_mem_range_ratFuncAtInf`
* `PaperLib.NumberWall.hankelDet_eq_zero_iff_exists_poly`,
  `PaperLib.NumberWall.hankelDet_eq_zero_iff_exists_infFracAbs_lt`
* `PaperLib.NumberWall.hankelDet_ne_zero_iff_exists_cfDenDegSum`
* `PaperLib.NumberWall.diagHalfWall_even_one_ne_zero_iff`,
  `PaperLib.NumberWall.diagHalfWall_shift_even_ne_zero_iff`
* `PaperLib.NumberWall.hankelDet_zmodTwo_X_ne_zero`,
  `PaperLib.NumberWall.diagHalfWall_zmodTwo_X_even_one_ne_zero`

## References

* W. B. Gragg, *The Padé Table and Its Relation to Certain Algorithms of Numerical Analysis*,
  SIAM Review (1972), DOI: `10.1137/1014001`.
* C. Krattenthaler, *Advanced Determinant Calculus*, The Andrews Festschrift, 2001,
  DOI: `10.1007/978-3-642-56513-7_17`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI: `10.1017/cbo9780511546563`.
* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI: `10.1007/978-1-4612-4072-3`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  American Mathematical Society, 2003, DOI: `10.1090/surv/104`.
-/

public section

open scoped LaurentSeries Polynomial Matrix

namespace PaperLib.NumberWall

/-! ### 1. Coefficient sequence of a formal Laurent series and shift -/

section CoeffSeq

variable {R : Type*} [Zero R]

/-- The nonnegative-index coefficient sequence `n ↦ θ.coeff (n : ℤ)` of a formal Laurent series
`θ ∈ R((z⁻¹))`. -/
@[expose]
def laurentCoeffSeq (θ : LaurentSeries R) : ℕ → R := fun n ↦ θ.coeff (n : ℤ)

/-- Definitional equation for `PaperLib.NumberWall.laurentCoeffSeq`. -/
theorem laurentCoeffSeq_def (θ : LaurentSeries R) :
    laurentCoeffSeq θ = fun n : ℕ ↦ θ.coeff (n : ℤ) := rfl

/-- Termwise evaluation of `PaperLib.NumberWall.laurentCoeffSeq`. -/
@[simp, grind =]
theorem laurentCoeffSeq_apply (θ : LaurentSeries R) (n : ℕ) :
    laurentCoeffSeq θ n = θ.coeff (n : ℤ) := rfl

end CoeffSeq

section ShiftAndIrrationality

variable {K : Type*} [Field K]

/-- Multiplying a formal Laurent series $\theta \in K((z^{-1}))$ by $z^j$ shifts its coefficient
sequence left by $j$. -/
theorem laurentCoeffSeq_mul_X_pow (θ : LaurentSeries K) (j n : ℕ) :
    laurentCoeffSeq (LaurentSeries.polyAtInf (Polynomial.X ^ j) * θ) n =
      laurentCoeffSeq θ (n + j) := by
  rw [laurentCoeffSeq_apply, laurentCoeffSeq_apply, map_pow, LaurentSeries.polyAtInf_X,
    HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one, HahnSeries.coeff_single_mul,
    one_mul, sub_neg_eq_add, Nat.cast_add]

/-- Multiplication by $z^j$ preserves irrationality in $K((z^{-1}))$. -/
theorem mul_X_pow_not_mem_range_ratFuncAtInf {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (LaurentSeries.ratFuncAtInf (K := K))) (j : ℕ) :
    LaurentSeries.polyAtInf (Polynomial.X ^ j) * θ ∉
      Set.range (LaurentSeries.ratFuncAtInf (K := K)) := by
  rintro ⟨r, hr⟩
  have hXj_ne : LaurentSeries.polyAtInf (Polynomial.X ^ j : Polynomial K) ≠ 0 :=
    mt LaurentSeries.polyAtInf_eq_zero_iff.mp (pow_ne_zero j Polynomial.X_ne_zero)
  refine hθ ⟨r / algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ j), ?_⟩
  rw [map_div₀, LaurentSeries.ratFuncAtInf_algebraMap, hr, mul_div_cancel_left₀ _ hXj_ne]

end ShiftAndIrrationality

/-! ### 2. Linear-algebra characterization of Hankel singularity -/

section HankelSingularity

variable {K : Type*} [Field K]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) (m : ℤ) :
    (∑ a ∈ s, f a).coeff m = ∑ a ∈ s, (f a).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private theorem coeff_polyAtInf_mul_eq_sum (Q : Polynomial K) (θ : LaurentSeries K) {i : ℕ}
    (hi : Q.natDegree < i) (m : ℤ) :
    (LaurentSeries.polyAtInf Q * θ).coeff m =
      ∑ q : Fin i, Q.coeff (q : ℕ) * θ.coeff (m + (q : ℕ)) := by
  have hQ : Q = ∑ q ∈ Finset.range i, Polynomial.monomial q (Q.coeff q) :=
    Polynomial.as_sum_range' Q i hi
  conv_lhs => rw [hQ]
  rw [map_sum, Finset.sum_mul, coeff_finset_sum,
    Fin.sum_univ_eq_sum_range (fun q ↦ Q.coeff q * θ.coeff (m + (q : ℕ)))]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LaurentSeries.polyAtInf_monomial, HahnSeries.coeff_single_mul, sub_neg_eq_add]

private theorem infFracAbs_lt_zpow_neg_iff {q : ℝ} (hq : 1 < q) (f : LaurentSeries K) (i : ℕ) :
    LaurentSeries.infFracAbs q f < q ^ (-(i : ℤ)) ↔
      ∀ m ∈ Finset.Icc 1 i, f.coeff (m : ℤ) = 0 := by
  rw [LaurentSeries.infFracAbs_def, LaurentSeries.infAbs_lt_zpow_iff hq, neg_neg]
  constructor
  · intro h m hm
    rw [Finset.mem_Icc] at hm
    have hc := h (m : ℤ) (by omega)
    rwa [LaurentSeries.coeff_tailCutoffProj, ite_eq_left (by omega)] at hc
  · intro h k hk
    rw [LaurentSeries.coeff_tailCutoffProj]
    split_ifs with h1
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
      exact h m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · rfl

/-- Singularity of the $i \times i$ Hankel matrix of $\theta \in K((z^{-1}))$ at offset $1$ is
equivalent to the existence of a nonzero polynomial $Q \in K[z]$ of degree $< i$ for which the
coefficients of $z^{-1}, \dots, z^{-i}$ in $Q \theta$ all vanish. -/
theorem hankelDet_eq_zero_iff_exists_poly (θ : LaurentSeries K) (i : ℕ) :
    hankelDet (laurentCoeffSeq θ) i 1 = 0 ↔
      ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree < i ∧
        ∀ m ∈ Finset.Icc 1 i, (LaurentSeries.polyAtInf Q * θ).coeff (m : ℤ) = 0 := by
  rw [hankelDet_def, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_mul⟩
    have hi_pos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      subst hi0
      exact hv_ne (funext fun x ↦ Fin.elim0 x)
    let Q : Polynomial K := ∑ q : Fin i, Polynomial.monomial (q : ℕ) (v q)
    have hcoeff : ∀ n : ℕ, Q.coeff n = if h : n < i then v ⟨n, h⟩ else 0 := by
      intro n
      dsimp only [Q]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial_apply]
      split_ifs with hn
      · rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp
        · intro b _ hb
          rw [ite_eq_right]
          intro hval
          exact hb (Fin.ext hval)
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [ite_eq_right]
        intro hval
        exact hn (hval ▸ b.isLt)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      apply hv_ne
      ext q
      have hc := congrArg (fun P : Polynomial K ↦ P.coeff (q : ℕ)) hQ0
      rw [hcoeff, dite_eq_left q.isLt, Polynomial.coeff_zero] at hc
      exact hc
    have hQ_deg : Q.natDegree < i := by
      refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_)
        (by omega : i - 1 < i)
      intro n hn
      rw [hcoeff, dite_eq_right (by omega)]
    refine ⟨Q, hQ_ne, hQ_deg, fun m hm ↦ ?_⟩
    rw [Finset.mem_Icc] at hm
    let p : Fin i := ⟨m - 1, by omega⟩
    have hrow := congrFun hv_mul p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hankelMatrix_apply,
      laurentCoeffSeq_apply] at hrow
    rw [coeff_polyAtInf_mul_eq_sum Q θ hQ_deg]
    convert hrow using 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hcoeff, dite_eq_left q.isLt, mul_comm]
    congr 2
    dsimp only [p]
    omega
  · rintro ⟨Q, hQ_ne, hQ_deg, hQ_coeff⟩
    refine ⟨fun q : Fin i ↦ Q.coeff (q : ℕ), ?_, ?_⟩
    · intro hv0
      apply hQ_ne
      ext n
      rw [Polynomial.coeff_zero]
      by_cases hn : n < i
      · exact congrFun hv0 ⟨n, hn⟩
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · ext p
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, hankelMatrix_apply,
        laurentCoeffSeq_apply]
      have hm := hQ_coeff (1 + (p : ℕ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [coeff_polyAtInf_mul_eq_sum Q θ hQ_deg] at hm
      convert hm using 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_comm]
      congr 2

/-- Singularity of the $i \times i$ Hankel matrix of $\theta \in K((z^{-1}))$ at offset $1$ is
equivalent to the existence of a nonzero polynomial $Q \in K[z]$ of degree $< i$ with fractional
distance $\|Q \theta\|_2 < 2^{-i}$. -/
theorem hankelDet_eq_zero_iff_exists_infFracAbs_lt (θ : LaurentSeries K) (i : ℕ) :
    hankelDet (laurentCoeffSeq θ) i 1 = 0 ↔
      ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree < i ∧
        LaurentSeries.infFracAbs (2 : ℝ) (LaurentSeries.polyAtInf Q * θ) <
          (2 : ℝ) ^ (-(i : ℤ)) := by
  rw [hankelDet_eq_zero_iff_exists_poly]
  exact exists_congr fun Q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    (infFracAbs_lt_zpow_neg_iff (by norm_num : (1 : ℝ) < 2) _ i).symm

end HankelSingularity

/-! ### 3. Hankel nonvanishing and convergent denominator degrees -/

section HankelContinuedFraction

variable {K : Type*} [Field K]

/-- For an irrational formal Laurent series $\theta \notin K(z)$ and any $i \ge 1$, the $i \times i$
Hankel determinant at offset $1$ is nonzero if and only if $i$ equals a cumulative partial-quotient
degree sum $\sum_{n=1}^k \deg a_n(\theta)$ for some $k \ge 1$. -/
theorem hankelDet_ne_zero_iff_exists_cfDenDegSum {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (LaurentSeries.ratFuncAtInf (K := K))) {i : ℕ} (hi : 1 ≤ i) :
    hankelDet (laurentCoeffSeq θ) i 1 ≠ 0 ↔ ∃ k ≥ 1, i = LaurentSeries.cfDenDegSum θ k := by
  set a := LaurentSeries.cfPartialQuot θ
  have ha : ∀ n ≥ 1, 1 ≤ (a n).natDegree :=
    LaurentSeries.one_le_natDegree_cfPartialQuot_of_irrational hθ
  have hlim : LaurentSeries.cfLimit a = θ :=
    LaurentSeries.cfLimit_cfPartialQuot_eq_of_irrational hθ
  have hdeg : ∀ k : ℕ, (LaurentSeries.cfDen a k).natDegree = LaurentSeries.cfDenDegSum θ k :=
    LaurentSeries.natDegree_cfDen_cfPartialQuot hθ
  have hstrict : StrictMono (LaurentSeries.cfDenDegSum θ) :=
    LaurentSeries.cfDenDegSum_strictMono hθ
  have h2 : (1 : ℝ) < 2 := by norm_num
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    have hnot_all : ∀ k : ℕ, i ≠ LaurentSeries.cfDenDegSum θ k := by
      intro k
      cases k with
      | zero => rw [LaurentSeries.cfDenDegSum_zero]; omega
      | succ k => exact hnot (k + 1) (by omega)
    have hex : ∃ n : ℕ, i < LaurentSeries.cfDenDegSum θ n :=
      ⟨i + 1, lt_of_lt_of_le (Nat.lt_succ_self i) (hstrict.id_le (i + 1))⟩
    classical
    let m := Nat.find hex
    have hm_gt : i < LaurentSeries.cfDenDegSum θ m := Nat.find_spec hex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, LaurentSeries.cfDenDegSum_zero] at hm_gt
      omega
    set k := m - 1
    have hk_succ : k + 1 = m := by omega
    have hk_le : LaurentSeries.cfDenDegSum θ k ≤ i :=
      not_lt.mp (Nat.find_min hex (by omega : k < m))
    have hk_lt : LaurentSeries.cfDenDegSum θ k < i :=
      lt_of_le_of_ne hk_le (hnot_all k).symm
    apply hne
    rw [hankelDet_eq_zero_iff_exists_infFracAbs_lt]
    refine ⟨LaurentSeries.cfDen a k, LaurentSeries.cfDen_ne_zero ha k, ?_, ?_⟩
    · rw [hdeg k]; exact hk_lt
    · rw [← hlim, LaurentSeries.infFracAbs_cfDen_mul_cfLimit h2 ha k,
        LaurentSeries.infAbs_polyAtInf (LaurentSeries.cfDen_ne_zero ha (k + 1)), hdeg (k + 1),
        hk_succ, ← zpow_natCast, ← zpow_neg, zpow_lt_zpow_iff_right₀ h2]
      omega
  · rintro ⟨k, hk1, hik⟩ h0
    rw [hankelDet_eq_zero_iff_exists_infFracAbs_lt] at h0
    obtain ⟨Q, hQ, hQdeg, hQlt⟩ := h0
    set n := k - 1
    have hn_succ : n + 1 = k := by omega
    have hge := LaurentSeries.infFracAbs_mul_cfLimit_ge_of_natDegree_lt h2 ha n hQ
      (by rw [hn_succ, hdeg k, ← hik]; exact hQdeg)
    rw [hlim, hn_succ, LaurentSeries.infAbs_polyAtInf (LaurentSeries.cfDen_ne_zero ha k),
      hdeg k, ← hik, ← zpow_natCast, ← zpow_neg] at hge
    linarith

/-! ### 4. Diagonal half-wall columns -/

/-- Along column $1$ of the diagonally-aligned half-wall of an irrational series
$\theta \notin K(z)$, entry $(2i, 1)$ is nonzero if and only if $i$ is a cumulative
partial-quotient degree sum `LaurentSeries.cfDenDegSum θ k`. -/
theorem diagHalfWall_even_one_ne_zero_iff {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (LaurentSeries.ratFuncAtInf (K := K))) (i : ℕ) :
    diagHalfWall (laurentCoeffSeq θ) (2 * i) 1 ≠ 0 ↔
      ∃ k : ℕ, i = LaurentSeries.cfDenDegSum θ k := by
  cases i with
  | zero =>
    have hsup := diagHalfWall_superdiag (laurentCoeffSeq θ) (n := 1) le_rfl
    simp only [mul_zero, Nat.sub_self] at hsup ⊢
    rw [hsup]
    exact ⟨fun _ ↦ ⟨0, (LaurentSeries.cfDenDegSum_zero θ).symm⟩, fun _ ↦ one_ne_zero⟩
  | succ i =>
    have hodd : Odd (2 * (i + 1) - 1) := ⟨i, by omega⟩
    rw [diagHalfWall_eq_hankelDet (laurentCoeffSeq θ) le_rfl (by omega) hodd,
      show (2 * (i + 1) - 1 + 1) / 2 = i + 1 by omega,
      hankelDet_ne_zero_iff_exists_cfDenDegSum hθ (by omega)]
    constructor
    · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [LaurentSeries.cfDenDegSum_zero] at hk; omega
      | succ k => exact ⟨k + 1, by omega, hk⟩

/-- Along shifted column $j + 1$ of the diagonally-aligned half-wall of an irrational series
$\theta \notin K(z)$, entry $(2i + j, j + 1)$ is nonzero if and only if $i$ is a cumulative
partial-quotient degree sum of $z^j \theta$. -/
theorem diagHalfWall_shift_even_ne_zero_iff {θ : LaurentSeries K}
    (hθ : θ ∉ Set.range (LaurentSeries.ratFuncAtInf (K := K))) (j i : ℕ) :
    diagHalfWall (laurentCoeffSeq θ) (2 * i + j) (j + 1) ≠ 0 ↔
      ∃ k : ℕ, i = LaurentSeries.cfDenDegSum
        (LaurentSeries.polyAtInf (Polynomial.X ^ j) * θ) k := by
  rw [Nat.add_comm j 1, diagHalfWall_shift (laurentCoeffSeq θ) j (2 * i) 1 le_rfl,
    show (fun k ↦ laurentCoeffSeq θ (k + j)) =
      laurentCoeffSeq (LaurentSeries.polyAtInf (Polynomial.X ^ j) * θ) from
        funext fun k ↦ (laurentCoeffSeq_mul_X_pow θ j k).symm]
  exact diagHalfWall_even_one_ne_zero_iff (mul_X_pow_not_mem_range_ratFuncAtInf hθ j) i

end HankelContinuedFraction

/-! ### 5. Concrete non-vacuity witness over $\mathbb{F}_2$ -/

section NonVacuityWitness

/-- Concrete non-vacuity witness over $\mathbb{F}_2$: every positive-order Hankel determinant of
$\xi = [0; z, z, \dots]$ at offset $1$ is nonzero. -/
theorem hankelDet_zmodTwo_X_ne_zero {i : ℕ} (hi : 1 ≤ i) :
    hankelDet (laurentCoeffSeq (LaurentSeries.cfLimit LaurentSeries.cfSeqZModTwoX)) i 1 ≠ 0 :=
  (hankelDet_ne_zero_iff_exists_cfDenDegSum LaurentSeries.cfPartialQuot_zmodTwo_X.1 hi).mpr
    ⟨i, hi, (LaurentSeries.cfDenDegSum_zmodTwo_X i).symm⟩

/-- Concrete non-vacuity witness over $\mathbb{F}_2$: every even-row entry along column $1$ of the
diagonally-aligned half-wall of $\xi = [0; z, z, \dots]$ is nonzero. -/
theorem diagHalfWall_zmodTwo_X_even_one_ne_zero (i : ℕ) :
    diagHalfWall (laurentCoeffSeq (LaurentSeries.cfLimit LaurentSeries.cfSeqZModTwoX))
      (2 * i) 1 ≠ 0 :=
  (diagHalfWall_even_one_ne_zero_iff LaurentSeries.cfPartialQuot_zmodTwo_X.1 i).mpr
    ⟨i, (LaurentSeries.cfDenDegSum_zmodTwo_X i).symm⟩

end NonVacuityWitness

end PaperLib.NumberWall
