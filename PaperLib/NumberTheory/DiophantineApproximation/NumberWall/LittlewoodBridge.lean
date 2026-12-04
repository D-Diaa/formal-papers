module

public import PaperLib.NumberTheory.FunctionField.PadicLittlewood
public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Basic

/-!
# Unilateral Number Walls and the $t$-adic Littlewood Conjecture

This module establishes the equivalence between counterexamples to the function-field $t$-adic
Littlewood conjecture (`LaurentSeries.SatisfiesTAdicLittlewood`) and bounded zero-square size in
the unilateral number wall of a Laurent series (Adiceam–Nesharim–Lunnon, 2021):

1. **Unilateral extension & Laurent coefficient sequence**:
   `PaperLib.NumberWall.unilateralSeq` extends `s : ℕ → R` by zero on negative indices,
   `PaperLib.NumberWall.laurentUnilateralSeq` extracts `i ↦ Θ.coeff ((i : ℤ) + 1)` from a
   Laurent series `Θ ∈ R((T⁻¹))`, and `PaperLib.NumberWall.HasBoundedUnilateralZeroSquares s L`
   bounds zero squares of `unilateralSeq s` in the cone `0 ≤ m₀ ≤ n₀` by side length `L`.
2. **Small $t$-adic Littlewood product implies large unilateral zero square**:
   `PaperLib.NumberWall.exists_isZeroSquare_of_infFracPart_coeff_eq_zero` shows that if a nonzero
   polynomial `M` of degree `≤ d` makes the first `d + w` fractional coefficients of `X^k M Θ`
   vanish, then `unilateralSeq (laurentUnilateralSeq Θ)` has a `w × w` zero square at
   `(d, k + d)`, yielding the quantitative lower bound
   `PaperLib.NumberWall.le_tAdicLittlewoodInf_of_hasBoundedUnilateralZeroSquares`.
3. **Large unilateral zero square implies small $t$-adic Littlewood product**:
   `PaperLib.NumberWall.exists_poly_padicLittlewoodProd_le_of_isZeroSquare` descends by row
   induction and the First Frame Constraint from an `l × l` zero square at `(m₀, n₀)` (`m₀ ≤ n₀`)
   to a polynomial `N ≠ 0` with `padicLittlewoodProd q X Θ N ≤ q ^ (-(l + 1 : ℤ))`, yielding
   `PaperLib.NumberWall.hasBoundedUnilateralZeroSquares_of_lt_tAdicLittlewoodInf`.
4. **Main equivalence and separation witnesses**:
   `PaperLib.NumberWall.not_satisfiesTAdicLittlewood_iff_exists_hasBoundedUnilateralZeroSquares`
   and `PaperLib.NumberWall.tAdicLittlewoodInf_pos_iff_exists_hasBoundedUnilateralZeroSquares`,
   together with explicit non-vacuity and quantitative zero-square witnesses.

## Main declarations

* `PaperLib.NumberWall.unilateralSeq`, `PaperLib.NumberWall.laurentUnilateralSeq`,
  `PaperLib.NumberWall.HasBoundedUnilateralZeroSquares`
* `PaperLib.NumberWall.exists_isZeroSquare_of_infFracPart_coeff_eq_zero`,
  `PaperLib.NumberWall.le_tAdicLittlewoodInf_of_hasBoundedUnilateralZeroSquares`,
  `PaperLib.NumberWall.not_satisfiesTAdicLittlewood_of_hasBoundedUnilateralZeroSquares`
* `PaperLib.NumberWall.exists_poly_padicLittlewoodProd_le_of_isZeroSquare`,
  `PaperLib.NumberWall.hasBoundedUnilateralZeroSquares_of_lt_tAdicLittlewoodInf`
* `PaperLib.NumberWall.tAdicLittlewoodInf_pos_iff_exists_hasBoundedUnilateralZeroSquares`,
  `PaperLib.NumberWall.not_satisfiesTAdicLittlewood_iff_exists_hasBoundedUnilateralZeroSquares`

## References

* F. Adiceam, E. Nesharim, and F. Lunnon, *On the $t$-adic Littlewood conjecture*,
  Duke Mathematical Journal (2021).
* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI: `10.1007/978-1-4612-4072-3`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI: `10.1017/cbo9780511546563`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*,
  American Mathematical Society, 2003, DOI: `10.1090/surv/104`.
* L. E. Baum and M. M. Sweet, *Continued Fractions of Algebraic Power Series in Characteristic 2*,
  Annals of Mathematics (1976), DOI: `10.2307/1970953`.
* W. B. Gragg, *The Padé Table and Its Relation to Certain Algorithms of Numerical Analysis*,
  SIAM Review (1972), DOI: `10.1137/1014001`.
* A. D. Pollington and S. L. Velani, *On a problem in simultaneous diophantine approximation:
  Littlewood's conjecture*, Acta Mathematica (2000), DOI: `10.1007/bf02392812`.
* M. Einsiedler, A. Katok, and E. Lindenstrauss, *Invariant measures and the set of exceptions
  to Littlewood's conjecture*, Annals of Mathematics (2006),
  DOI: `10.4007/annals.2006.164.513`.
-/

public section

open scoped LaurentSeries Matrix Polynomial

namespace PaperLib.NumberWall

/-! ### 1. Unilateral Laurent-series sequence and cone zero-square bound -/

section Unilateral

/-- Zero-extension of a unilateral sequence `s : ℕ → R` to `ℤ → R`, agreeing with `s` on
`i ≥ 0` and vanishing for `i < 0`. -/
@[expose]
def unilateralSeq {R : Type*} [Zero R] (s : ℕ → R) : ℤ → R :=
  fun i ↦ if 0 ≤ i then s i.toNat else 0

/-- Definitional equation for `PaperLib.NumberWall.unilateralSeq`. -/
theorem unilateralSeq_def {R : Type*} [Zero R] (s : ℕ → R) (i : ℤ) :
    unilateralSeq s i = if 0 ≤ i then s i.toNat else 0 := rfl

/-- Evaluation of `PaperLib.NumberWall.unilateralSeq` at a nonnegative integer `(n : ℤ)`. -/
@[simp, grind =]
theorem unilateralSeq_natCast {R : Type*} [Zero R] (s : ℕ → R) (n : ℕ) :
    unilateralSeq s (n : ℤ) = s n := by
  rw [unilateralSeq_def, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

/-- Evaluation of `PaperLib.NumberWall.unilateralSeq` at a negative integer `i < 0`. -/
@[simp, grind =]
theorem unilateralSeq_of_neg {R : Type*} [Zero R] (s : ℕ → R) {i : ℤ} (hi : i < 0) :
    unilateralSeq s i = 0 := by
  rw [unilateralSeq_def, ite_eq_right (not_le.mpr hi)]

/-- Zero sequence specialization of `PaperLib.NumberWall.unilateralSeq`. -/
@[simp, grind =]
theorem unilateralSeq_zero {R : Type*} [Zero R] :
    unilateralSeq (0 : ℕ → R) = 0 := by
  ext i
  rw [unilateralSeq_def, Pi.zero_apply, Pi.zero_apply, ite_self]

/-- Unilateral fractional-coefficient sequence `i ↦ Θ.coeff ((i : ℤ) + 1)` of a Laurent series
`Θ = ∑_j Θ_j T^{-j}`, recording the coefficients of `T^{-1}, T^{-2}, …`. -/
@[expose]
def laurentUnilateralSeq {R : Type*} [Semiring R] (Θ : LaurentSeries R) : ℕ → R :=
  fun i ↦ Θ.coeff ((i : ℤ) + 1)

/-- Definitional equation for `PaperLib.NumberWall.laurentUnilateralSeq`. -/
theorem laurentUnilateralSeq_def {R : Type*} [Semiring R] (Θ : LaurentSeries R) :
    laurentUnilateralSeq Θ = fun i : ℕ ↦ Θ.coeff ((i : ℤ) + 1) := rfl

/-- Termwise evaluation of `PaperLib.NumberWall.laurentUnilateralSeq`. -/
@[simp, grind =]
theorem laurentUnilateralSeq_apply {R : Type*} [Semiring R] (Θ : LaurentSeries R) (i : ℕ) :
    laurentUnilateralSeq Θ i = Θ.coeff ((i : ℤ) + 1) := rfl

/-- `PaperLib.NumberWall.laurentUnilateralSeq` depends only on the fractional part
`infFracPart R Θ`. -/
@[simp, grind =]
theorem laurentUnilateralSeq_infFracPart {R : Type*} [Semiring R] (Θ : LaurentSeries R) :
    laurentUnilateralSeq (LaurentSeries.infFracPart R Θ) = laurentUnilateralSeq Θ := by
  ext i
  rw [laurentUnilateralSeq_apply, laurentUnilateralSeq_apply, LaurentSeries.coeff_infFracPart,
    ite_eq_left (by omega)]

/-- Zero Laurent series specialization of `PaperLib.NumberWall.laurentUnilateralSeq`. -/
@[simp, grind =]
theorem laurentUnilateralSeq_zero {R : Type*} [Semiring R] :
    laurentUnilateralSeq (0 : LaurentSeries R) = 0 := by
  ext i
  rw [laurentUnilateralSeq_apply, HahnSeries.coeff_zero, Pi.zero_apply]

/-- A unilateral sequence `s : ℕ → R` has bounded zero squares of size at most `L` in the
causal cone `0 ≤ m₀ ≤ n₀` if every zero square of `unilateralSeq s` at `(m₀, n₀)` with
`m₀ ≤ n₀` has side length `l ≤ L`. -/
@[expose]
def HasBoundedUnilateralZeroSquares {R : Type*} [CommRing R] (s : ℕ → R) (L : ℕ) : Prop :=
  ∀ (m₀ n₀ l : ℕ), m₀ ≤ n₀ →
    IsZeroSquare (unilateralSeq s) (m₀ : ℤ) (n₀ : ℤ) l → l ≤ L

/-- Definitional equation for `PaperLib.NumberWall.HasBoundedUnilateralZeroSquares`. -/
theorem hasBoundedUnilateralZeroSquares_def {R : Type*} [CommRing R] (s : ℕ → R) (L : ℕ) :
    HasBoundedUnilateralZeroSquares s L ↔
      ∀ (m₀ n₀ l : ℕ), m₀ ≤ n₀ →
        IsZeroSquare (unilateralSeq s) (m₀ : ℤ) (n₀ : ℤ) l → l ≤ L := Iff.rfl

/-- Characterization of `PaperLib.NumberWall.HasBoundedUnilateralZeroSquares`. -/
theorem hasBoundedUnilateralZeroSquares_iff {R : Type*} [CommRing R] {s : ℕ → R} {L : ℕ} :
    HasBoundedUnilateralZeroSquares s L ↔
      ∀ (m₀ n₀ l : ℕ), m₀ ≤ n₀ →
        IsZeroSquare (unilateralSeq s) (m₀ : ℤ) (n₀ : ℤ) l → l ≤ L := Iff.rfl

/-- Monotonicity of `PaperLib.NumberWall.HasBoundedUnilateralZeroSquares` in the bound `L`. -/
theorem HasBoundedUnilateralZeroSquares.mono {R : Type*} [CommRing R] {s : ℕ → R} {L L' : ℕ}
    (h : HasBoundedUnilateralZeroSquares s L) (hL : L ≤ L') :
    HasBoundedUnilateralZeroSquares s L' :=
  fun m₀ n₀ l hmn hsq ↦ (h m₀ n₀ l hmn hsq).trans hL

/-- Restriction from `PaperLib.NumberWall.HasBoundedWindowsOn` on `[0, ∞)` to
`PaperLib.NumberWall.HasBoundedUnilateralZeroSquares`. -/
theorem HasBoundedWindowsOn.hasBoundedUnilateralZeroSquares {R : Type*} [CommRing R] {s : ℕ → R}
    {L : ℕ} (h : HasBoundedWindowsOn (unilateralSeq s) 0 L) :
    HasBoundedUnilateralZeroSquares s L :=
  fun m₀ n₀ l _ hsq ↦
    h (m₀ : ℤ) (n₀ : ℤ) l (Int.natCast_nonneg m₀) (Int.natCast_nonneg n₀) hsq

end Unilateral

/-! ### 2. Small $t$-adic Littlewood product implies large unilateral zero square -/

section LittlewoodToZeroSquare

private lemma coeff_toLaurentInf_poly_mul {K : Type*} [Field K] (P : K[X]) (Θ : LaurentSeries K)
    {D : ℕ} (hD : P.natDegree ≤ D) (n : ℤ) :
    (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) P) * Θ).coeff n =
      ∑ u ∈ Finset.range (D + 1), P.coeff u * Θ.coeff (n + (u : ℤ)) := by
  have hP : RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) P) =
      ∑ u ∈ Finset.range (D + 1), HahnSeries.single (-(u : ℤ)) (P.coeff u) := by
    ext m
    rw [RatFunc.coeff_toLaurentInf_poly, HahnSeries.coeff_sum]
    simp_rw [HahnSeries.coeff_single]
    by_cases hm : m ≤ 0
    · rw [ite_eq_left hm]; symm
      by_cases hlt : (-m).toNat < D + 1
      · rw [Finset.sum_eq_single (-m).toNat, ite_eq_left (by omega)]
        · exact fun _ _ hi ↦ ite_eq_right (by omega)
        · exact fun h ↦ absurd (Finset.mem_range.mpr hlt) h
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · exact fun _ hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)
    · rw [ite_eq_right hm]
      exact (Finset.sum_eq_zero fun _ _ ↦ ite_eq_right (by omega)).symm
  rw [hP, Finset.sum_mul, HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [HahnSeries.coeff_single_mul, sub_neg_eq_add]

private lemma coeff_infFracPart_X_pow_mul {K : Type*} [Field K] (Θ : LaurentSeries K)
    (k d : ℕ) {M : K[X]} (hMd : M.natDegree ≤ d) {r : ℕ} (hr : 1 ≤ r) :
    (LaurentSeries.infFracPart K
        (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ k * M)) * Θ)).coeff
        (r : ℤ) =
      ∑ u ∈ Finset.range (d + 1),
        M.coeff u *
          unilateralSeq (laurentUnilateralSeq Θ) ((k : ℤ) + (r : ℤ) - 1 + (u : ℤ)) := by
  rw [LaurentSeries.coeff_infFracPart, ite_eq_left (by omega)]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hXk : (Polynomial.X : K[X]) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
    have hdeg : (Polynomial.X ^ k * M).natDegree ≤ k + d := by
      rw [Polynomial.natDegree_mul hXk hM, Polynomial.natDegree_X_pow]
      omega
    rw [coeff_toLaurentInf_poly_mul (Polynomial.X ^ k * M) Θ hdeg (r : ℤ)]
    have hsplit : k + d + 1 = k + (d + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range k,
        (Polynomial.X ^ k * M).coeff x * Θ.coeff ((r : ℤ) + (x : ℤ)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hx; omega),
          zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hidx_eq : ((k + (r - 1) + u : ℕ) : ℤ) = (k : ℤ) + (r : ℤ) - 1 + (u : ℤ) := by
      omega
    rw [Nat.add_comm k u, Polynomial.coeff_X_pow_mul,
      show (r : ℤ) + ((u + k : ℕ) : ℤ) = (((k + (r - 1) + u : ℕ) : ℤ) + 1) by omega,
      ← laurentUnilateralSeq_apply, ← unilateralSeq_natCast (laurentUnilateralSeq Θ), hidx_eq]

private def shiftCoeffVec {K : Type*} [Semiring K] (M : K[X]) (d a : ℕ) :
    Fin (a + 1) → Fin (d + a + 1) → K :=
  fun h c ↦ if h.1 ≤ c.1 ∧ c.1 ≤ h.1 + d then M.coeff (c.1 - h.1) else 0

private lemma sum_smul_shiftCoeffVec_eq_zero {K : Type*} [Field K] {M : K[X]} (hM : M ≠ 0)
    {d : ℕ} (hMd : M.natDegree ≤ d) (a : ℕ) {α : Fin (a + 1) → K}
    (hsum : ∑ h : Fin (a + 1), α h • shiftCoeffVec M d a h = 0) : α = 0 := by
  let r₀ := M.natTrailingDegree
  have hr₀_ne : M.coeff r₀ ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hM
  have hr₀_le : r₀ ≤ d := (Polynomial.natTrailingDegree_le_natDegree M).trans hMd
  have hall : ∀ n : ℕ, (hn : n < a + 1) → α ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let idx : Fin (d + a + 1) := ⟨r₀ + n, by omega⟩
      have heval := congrFun hsum idx
      rw [Finset.sum_apply, Pi.zero_apply] at heval
      have hsingle : ∑ h : Fin (a + 1), (α h • shiftCoeffVec M d a h) idx =
          α ⟨n, hn⟩ * M.coeff r₀ := by
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp only [Pi.smul_apply, shiftCoeffVec, smul_eq_mul, idx]
          rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel]
        · intro h _ hne
          have hval_ne : h.1 ≠ n := fun hv ↦ hne (Fin.ext hv)
          simp only [Pi.smul_apply, shiftCoeffVec, smul_eq_mul, idx]
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · rw [ih h.1 hlt h.2, zero_mul]
          · split_ifs with hcond
            · have hsub_lt : r₀ + n - h.1 < r₀ := by omega
              rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hsub_lt, mul_zero]
            · rw [mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hsingle] at heval
      exact (mul_eq_zero.mp heval).resolve_right hr₀_ne
  ext h
  exact hall h.1 h.2

private lemma mulVec_toeplitzSquare_shiftCoeffVec {K : Type*} [CommRing K] (S : ℤ → K)
    (M : K[X]) (d a : ℕ) (n : ℤ) (h : Fin (a + 1)) (i : Fin (d + a + 1)) :
    (toeplitzSquare S n (d + a)).mulVec (shiftCoeffVec M d a h) i =
      ∑ u ∈ Finset.range (d + 1), M.coeff u * S ((n - (i : ℤ) + (h : ℤ)) + (u : ℤ)) := by
  classical
  let f : ℕ → K := fun x ↦
    S (n + (x : ℤ) - (i : ℤ)) *
      (if h.1 ≤ x ∧ x ≤ h.1 + d then M.coeff (x - h.1) else 0)
  have hlhs : (toeplitzSquare S n (d + a)).mulVec (shiftCoeffVec M d a h) i =
      ∑ c : Fin (d + a + 1), f c.1 := rfl
  rw [hlhs, Fin.sum_univ_eq_sum_range f]
  have hsplit1 : d + a + 1 = h.1 + (d + a + 1 - h.1) := by omega
  conv_lhs => rw [hsplit1, Finset.sum_range_add]
  have hz1 : ∑ x ∈ Finset.range h.1, f x = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hlt := Finset.mem_range.mp hx
      dsimp only [f]
      rw [ite_eq_right (by omega), mul_zero]
  rw [hz1, zero_add]
  have hsplit2 : d + a + 1 - h.1 = (d + 1) + (a - h.1) := by omega
  rw [hsplit2, Finset.sum_range_add]
  have hz2 : ∑ x ∈ Finset.range (a - h.1), f (h.1 + (d + 1 + x)) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hlt := Finset.mem_range.mp hx
      dsimp only [f]
      rw [ite_eq_right (by omega), mul_zero]
  rw [hz2, add_zero]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hlt := Finset.mem_range.mp hu
  dsimp only [f]
  rw [ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, mul_comm]
  congr 2
  omega

/-- **Direction 1 (Small $t$-adic Littlewood product implies large unilateral zero square)**:
if `M : K[X]` is nonzero of degree `≤ d` and the first `d + w` fractional coefficients of
`X^k M Θ` vanish (`1 ≤ w`), then `unilateralSeq (laurentUnilateralSeq Θ)` has a `w × w` zero
square starting at row `d` and column `k + d`. -/
theorem exists_isZeroSquare_of_infFracPart_coeff_eq_zero {K : Type*} [Field K]
    (Θ : LaurentSeries K) {k d w : ℕ} (hw : 1 ≤ w) {M : K[X]} (hM : M ≠ 0)
    (hMd : M.natDegree ≤ d)
    (hcoeff : ∀ r : ℕ, 1 ≤ r → r ≤ d + w →
      (LaurentSeries.infFracPart K
        (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ k * M)) * Θ)).coeff
        (r : ℤ) = 0) :
    IsZeroSquare (unilateralSeq (laurentUnilateralSeq Θ)) (d : ℤ) ((k + d : ℕ) : ℤ) w := by
  classical
  set S := unilateralSeq (laurentUnilateralSeq Θ)
  have hconv : ∀ j : ℤ, (k : ℤ) ≤ j → j ≤ (k : ℤ) + (d : ℤ) + (w : ℤ) - 1 →
      ∑ u ∈ Finset.range (d + 1), M.coeff u * S (j + (u : ℤ)) = 0 := by
    intro j hjk hjw
    let r : ℕ := (j - (k : ℤ) + 1).toNat
    have hr1 : 1 ≤ r := by omega
    have hr2 : r ≤ d + w := by omega
    have h0 := hcoeff r hr1 hr2
    rw [coeff_infFracPart_X_pow_mul Θ k d hMd hr1] at h0
    convert h0 using 2 with u
    congr 2
    omega
  refine ⟨Int.natCast_nonneg d, hw, fun a b ha hb ↦ ?_⟩
  rw [show (d : ℤ) + (a : ℤ) = ((d + a : ℕ) : ℤ) by omega,
    show ((k + d : ℕ) : ℤ) + (b : ℤ) = ((k + d + b : ℕ) : ℤ) by omega, entry_ofNat]
  set A := toeplitzSquare S ((k + d + b : ℕ) : ℤ) (d + a)
  let lo : ℕ := (a + b + 1) - w
  let hi : ℕ := min (d + a) (d + b)
  let I : Finset (Fin (d + a + 1)) := Finset.univ.filter fun i ↦ lo ≤ i.1 ∧ i.1 ≤ hi
  have hvanish : ∀ (h : Fin (a + 1)) (i : Fin (d + a + 1)),
      i ∈ I → A.mulVec (shiftCoeffVec M d a h) i = 0 := by
    intro h i hi_mem
    obtain ⟨hilo, hihi⟩ := (Finset.mem_filter.mp hi_mem).2
    rw [mulVec_toeplitzSquare_shiftCoeffVec]
    exact hconv (((k + d + b : ℕ) : ℤ) - (i : ℤ) + (h : ℤ)) (by omega) (by omega)
  have hcard_I : d + 1 ≤ I.card := by
    have hbij : I.card = (Finset.Icc lo hi).card := by
      refine Finset.card_bij (fun i _ ↦ i.1)
        (fun i hi_mem ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi_mem).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq) ?_
      intro m hm
      obtain ⟨hmlo, hmhi⟩ := Finset.mem_Icc.mp hm
      have hlt : m < d + a + 1 := by omega
      exact ⟨⟨m, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlo, hmhi⟩, rfl⟩
    rw [hbij, Nat.card_Icc]
    omega
  have hcard_compl : (Iᶜ : Finset (Fin (d + a + 1))).card < a + 1 := by
    have hcompl := Finset.card_compl I
    rw [Fintype.card_fin] at hcompl
    omega
  let φ : (Fin (a + 1) → K) →ₗ[K] ({i : Fin (d + a + 1) // i ∈ Iᶜ} → K) :=
    { toFun := fun α i ↦ (A.mulVec (∑ h : Fin (a + 1), α h • shiftCoeffVec M d a h)) i.1
      map_add' := fun α β ↦ by
        ext i
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Matrix.mulVec_add]
      map_smul' := fun c α ↦ by
        ext i
        simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, Matrix.mulVec_smul,
          RingHom.id_apply] }
  have hrank : Module.finrank K ({i : Fin (d + a + 1) // i ∈ Iᶜ} → K) <
      Module.finrank K (Fin (a + 1) → K) := by
    rw [Module.finrank_pi, Module.finrank_fin_fun, Fintype.card_coe]
    exact hcard_compl
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hrank
  obtain ⟨α, hα_ker, hα_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let v := ∑ h : Fin (a + 1), α h • shiftCoeffVec M d a h
  have hv_ne : v ≠ 0 := fun hv0 ↦ hα_ne (sum_smul_shiftCoeffVec_eq_zero hM hMd a hv0)
  have hAv : A.mulVec v = 0 := by
    ext i
    rw [Pi.zero_apply]
    by_cases hi_mem : i ∈ I
    · dsimp only [v]
      rw [Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun h _ ↦ by
        rw [Matrix.mulVec_smul, Pi.smul_apply, hvanish h i hi_mem, smul_zero]
    · have hi_compl : i ∈ Iᶜ := Finset.mem_compl.mpr hi_mem
      exact congrFun (LinearMap.mem_ker.mp hα_ker) ⟨i, hi_compl⟩
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hAv⟩

/-- Quantitative lower bound on `LaurentSeries.tAdicLittlewoodInf`: if the unilateral number wall
of `Θ` has no zero square of side length `> L` in the cone `0 ≤ m₀ ≤ n₀`, then
`q ^ (-(L + 1 : ℤ)) ≤ tAdicLittlewoodInf q Θ` for every `1 < q`. -/
theorem le_tAdicLittlewoodInf_of_hasBoundedUnilateralZeroSquares {K : Type*} [Field K] {q : ℝ}
    (hq : 1 < q) {Θ : LaurentSeries K} {L : ℕ}
    (hbound : HasBoundedUnilateralZeroSquares (laurentUnilateralSeq Θ) L) :
    q ^ (-((L + 1 : ℕ) : ℤ)) ≤ LaurentSeries.tAdicLittlewoodInf q Θ := by
  refine LaurentSeries.le_tAdicLittlewoodInf_of_forall_infDeg hq Θ ((L + 1 : ℕ) : ℤ) ?_
  intro e M hM0
  have hMne : M ≠ 0 := fun h0 ↦ hM0 (by rw [h0, Polynomial.coeff_zero])
  set R := LaurentSeries.infFracPart K
    (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.X ^ e * M)) * Θ)
  have hnot_all : ¬ ∀ r : ℕ, 1 ≤ r → r ≤ M.natDegree + (L + 1) →
      R.coeff (r : ℤ) = 0 := by
    intro hall
    have hsq := exists_isZeroSquare_of_infFracPart_coeff_eq_zero Θ (by omega : 1 ≤ L + 1) hMne
      le_rfl hall
    have hle := hbound M.natDegree (e + M.natDegree) (L + 1) (Nat.le_add_left _ _) hsq
    omega
  push Not at hnot_all
  obtain ⟨r, hr1, hr2, hr_ne⟩ := hnot_all
  have hR_ne : R ≠ 0 := fun h0 ↦ hr_ne (by rw [h0, HahnSeries.coeff_zero])
  refine ⟨hR_ne, ?_⟩
  by_contra hlt
  have hdeg_le : R.infDeg ≤ -((M.natDegree : ℤ) + ((L + 1 : ℕ) : ℤ)) - 1 := by omega
  exact hr_ne ((LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hR_ne).mp hdeg_le (r : ℤ)
    (by omega))

/-- Any Laurent series whose unilateral number wall has bounded zero squares in the cone
`0 ≤ m₀ ≤ n₀` is a counterexample to the $t$-adic Littlewood conjecture. -/
theorem not_satisfiesTAdicLittlewood_of_hasBoundedUnilateralZeroSquares {K : Type*} [Field K]
    {q : ℝ} (hq : 1 < q) {Θ : LaurentSeries K} {L : ℕ}
    (hbound : HasBoundedUnilateralZeroSquares (laurentUnilateralSeq Θ) L) :
    ¬ LaurentSeries.SatisfiesTAdicLittlewood q Θ := by
  rw [LaurentSeries.satisfiesTAdicLittlewood_def, LaurentSeries.satisfiesPadicLittlewood_def,
    ← LaurentSeries.tAdicLittlewoodInf_def]
  have hpos : 0 < q ^ (-((L + 1 : ℕ) : ℤ)) := zpow_pos (zero_lt_one.trans hq) _
  exact (hpos.trans_le (le_tAdicLittlewoodInf_of_hasBoundedUnilateralZeroSquares hq hbound)).ne'

end LittlewoodToZeroSquare

/-! ### 3. Large unilateral zero square implies small $t$-adic Littlewood product -/

section ZeroSquareToLittlewood

private lemma isZeroSquare_pred_row_of_exists_entry_eq_zero {K : Type*} [Field K] (S : ℤ → K)
    {d n₀ l : ℕ} (hsq : IsZeroSquare S ((d + 1 : ℕ) : ℤ) (n₀ : ℤ) l)
    {b₀ : ℕ} (hb₀ : b₀ < l) (hzero : entry S (d : ℤ) ((n₀ : ℤ) + (b₀ : ℤ)) = 0) :
    IsZeroSquare S (d : ℤ) (n₀ : ℤ) l := by
  have hfc : ∀ b : ℕ, b < l →
      entry S (d : ℤ) ((n₀ : ℤ) + (b : ℤ)) ^ 2 =
        entry S (d : ℤ) ((n₀ : ℤ) + (b : ℤ) - 1) *
          entry S (d : ℤ) ((n₀ : ℤ) + (b : ℤ) + 1) := by
    intro b hb
    have hcon := firstFrameConstraint S (Int.natCast_nonneg (d + 1)) ((n₀ : ℤ) + (b : ℤ))
    have hent0 : entry S ((d + 1 : ℕ) : ℤ) ((n₀ : ℤ) + (b : ℤ)) = 0 := by
      simpa only [Nat.cast_zero, add_zero] using
        hsq.2.2 0 b (by have := hsq.2.1; omega) hb
    rw [hent0, zero_mul, show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega] at hcon
    exact eq_of_sub_eq_zero hcon.symm
  have hright : ∀ t : ℕ, b₀ + t < l →
      entry S (d : ℤ) ((n₀ : ℤ) + ((b₀ + t : ℕ) : ℤ)) = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa only [add_zero] using hzero
    | succ t ih =>
      intro hlt
      have hsq_eq := hfc (b₀ + t + 1) hlt
      have hprev : entry S (d : ℤ) ((n₀ : ℤ) + ((b₀ + t + 1 : ℕ) : ℤ) - 1) = 0 := by
        convert ih (by omega) using 2
        omega
      rw [hprev, zero_mul] at hsq_eq
      exact (pow_eq_zero_iff two_ne_zero).mp hsq_eq
  have hleft : ∀ t : ℕ, t ≤ b₀ →
      entry S (d : ℤ) ((n₀ : ℤ) + ((b₀ - t : ℕ) : ℤ)) = 0 := by
    intro t
    induction t with
    | zero => intro _; simpa only [Nat.sub_zero] using hzero
    | succ t ih =>
      intro hle
      have hlt : b₀ - (t + 1) < l := by omega
      have hsq_eq := hfc (b₀ - (t + 1)) hlt
      have hnext : entry S (d : ℤ) ((n₀ : ℤ) + ((b₀ - (t + 1) : ℕ) : ℤ) + 1) = 0 := by
        convert ih (by omega) using 2
        omega
      rw [hnext, mul_zero] at hsq_eq
      exact (pow_eq_zero_iff two_ne_zero).mp hsq_eq
  have hrow : ∀ j : ℕ, j < l → entry S (d : ℤ) ((n₀ : ℤ) + (j : ℤ)) = 0 := by
    intro j hj
    rcases le_or_gt b₀ j with hle | hgt
    · convert hright (j - b₀) (by omega) using 2
      omega
    · convert hleft (b₀ - j) (by omega) using 2
      omega
  refine ⟨Int.natCast_nonneg d, hsq.2.1, fun i j hi hj ↦ ?_⟩
  rcases i with _ | i
  · simpa only [Nat.cast_zero, add_zero] using hrow j hj
  · convert hsq.2.2 i j (by omega) hj using 2
    omega

private lemma recurrence_extension_of_forall_entry_ne_zero {K : Type*} [Field K] (S : ℤ → K)
    {d n₀ l : ℕ} (hsq : IsZeroSquare S ((d + 1 : ℕ) : ℤ) (n₀ : ℤ) l)
    (hno_zero : ∀ b : ℕ, b < l → entry S (d : ℤ) ((n₀ : ℤ) + (b : ℤ)) ≠ 0) :
    ∃ v : Fin (d + 2) → K, v ≠ 0 ∧
      ∀ j : ℕ, j ≤ d + l →
        ∑ r : Fin (d + 2),
          v r * S ((n₀ : ℤ) - ((d + 1 : ℕ) : ℤ) + (j : ℤ) + (r : ℤ)) = 0 := by
  classical
  have hdet0 : (toeplitzSquare S (n₀ : ℤ) (d + 1)).det = 0 := by
    rw [← entry_ofNat]
    simpa only [Nat.cast_zero, add_zero] using
      hsq.2.2 0 0 (by have := hsq.2.1; omega) (by have := hsq.2.1; omega)
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let u : ℤ → K := fun t ↦ ∑ r : Fin (d + 2), v r * S (t + (r : ℤ))
  have hind : ∀ b : ℕ, b < l → ∀ j : ℕ, j ≤ d + 1 + b →
      u ((n₀ : ℤ) - ((d + 1 : ℕ) : ℤ) + (j : ℤ)) = 0 := by
    intro b
    induction b with
    | zero =>
      intro _ j hj
      have hi_lt : d + 1 - j < d + 2 := by omega
      have h0 := congrFun hv0 ⟨d + 1 - j, hi_lt⟩
      rw [Pi.zero_apply] at h0
      change ∑ r : Fin (d + 2),
          toeplitzSquare S (n₀ : ℤ) (d + 1) ⟨d + 1 - j, hi_lt⟩ r * v r = 0 at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [toeplitzSquare_apply, mul_comm]
      congr 2
      dsimp only
      omega
    | succ b ih =>
      intro hb j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact ih (by omega) j (by omega)
      · have ht_eq : (n₀ : ℤ) - ((d + 1 : ℕ) : ℤ) + ((d + 1 + (b + 1) : ℕ) : ℤ) =
            (n₀ : ℤ) + (b : ℤ) + 1 := by omega
        rw [ht_eq]
        by_contra hu_ne
        let A := toeplitzSquare S ((n₀ : ℤ) + (b : ℤ) + 1) (d + 1)
        have hAv_zero : ∀ i' : Fin (d + 1), (A.mulVec v) i'.succ = 0 := by
          rintro ⟨k, hk_lt⟩
          change ∑ r : Fin (d + 2),
              toeplitzSquare S ((n₀ : ℤ) + (b : ℤ) + 1) (d + 1)
                (Fin.succ ⟨k, hk_lt⟩) r * v r = 0
          have hih := ih (by omega) (d + 1 - k + b) (by omega)
          dsimp only [u] at hih
          rw [← hih]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [toeplitzSquare_apply, mul_comm, Fin.val_succ]
          dsimp only
          have hsub : ((d + 1 - k : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) - (k : ℤ) :=
            Int.ofNat_sub (by omega)
          congr 2
          push_cast [hsub]
          ring
        have hAv_top : (A.mulVec v) 0 = u ((n₀ : ℤ) + (b : ℤ) + 1) := by
          change ∑ r : Fin (d + 2),
              toeplitzSquare S ((n₀ : ℤ) + (b : ℤ) + 1) (d + 1) 0 r * v r = _
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [toeplitzSquare_apply, mul_comm, Fin.val_zero, Nat.cast_zero, sub_zero]
        have hAdet0 : Aᵀ.det = 0 := by
          rw [Matrix.det_transpose, ← entry_ofNat]
          convert hsq.2.2 0 (b + 1) (by have := hsq.2.1; omega) hb using 2
          · simp
          · omega
        obtain ⟨y, hy_ne, hATy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet0
        have hdot : dotProduct (A.mulVec v) y = 0 := by
          calc dotProduct (A.mulVec v) y
              = dotProduct (Matrix.vecMul v Aᵀ) y := by rw [Matrix.vecMul_transpose]
            _ = dotProduct v (Aᵀ.mulVec y) := (Matrix.dotProduct_mulVec v Aᵀ y).symm
            _ = 0 := by rw [hATy, dotProduct_zero]
        rw [dotProduct, Fin.sum_univ_succ, hAv_top] at hdot
        have htail : ∑ x : Fin (d + 1), A.mulVec v x.succ * y x.succ = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hAv_zero x, zero_mul]
        rw [htail, add_zero] at hdot
        have hy0 : y 0 = 0 := (mul_eq_zero.mp hdot).resolve_left hu_ne
        let B := toeplitzSquare S ((n₀ : ℤ) + (b : ℤ)) d
        let y' : Fin (d + 1) → K := fun k' ↦ y k'.succ
        have hBTy' : Bᵀ.mulVec y' = 0 := by
          ext i'
          have hrow := congrFun hATy i'.castSucc
          rw [Pi.zero_apply] at hrow
          change ∑ k : Fin (d + 2), Aᵀ i'.castSucc k * y k = 0 at hrow
          rw [Fin.sum_univ_succ, hy0, mul_zero, zero_add] at hrow
          rw [Pi.zero_apply]
          change ∑ k' : Fin (d + 1), Bᵀ i' k' * y' k' = 0
          rw [← hrow]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          simp only [Matrix.transpose_apply, B, A, y', toeplitzSquare_apply, Fin.val_castSucc,
            Fin.val_succ]
          congr 2
          omega
        have hy'_ne : y' ≠ 0 := by
          intro hy'0
          apply hy_ne
          ext k
          refine Fin.cases ?_ ?_ k
          · exact hy0
          · intro k'
            exact congrFun hy'0 k'
        have hBdet0 : Bᵀ.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨y', hy'_ne, hBTy'⟩
        rw [Matrix.det_transpose, ← entry_ofNat] at hBdet0
        exact hno_zero b (by omega) hBdet0
  have hl1 : l - 1 < l := by have := hsq.2.1; omega
  exact ⟨v, hv_ne, fun j hj ↦ hind (l - 1) hl1 j (by have := hsq.2.1; omega)⟩

/-- **Direction 2 (Large unilateral zero square implies small $t$-adic Littlewood product)**:
if `unilateralSeq (laurentUnilateralSeq Θ)` has an `l × l` zero square (`1 ≤ l`) starting at
`(m₀, n₀)` (`m₀ ≤ n₀`), then for every `1 < q` there exists `N : K[X]` with `N ≠ 0` and
`padicLittlewoodProd q X Θ N ≤ q ^ (-(l + 1 : ℤ))`. -/
theorem exists_poly_padicLittlewoodProd_le_of_isZeroSquare {K : Type*} [Field K] {q : ℝ}
    (hq : 1 < q) (Θ : LaurentSeries K) {m₀ n₀ l : ℕ} (hmn : m₀ ≤ n₀)
    (hsq : IsZeroSquare (unilateralSeq (laurentUnilateralSeq Θ)) (m₀ : ℤ) (n₀ : ℤ) l) :
    ∃ N : K[X], N ≠ 0 ∧
      LaurentSeries.padicLittlewoodProd q Polynomial.X Θ N ≤ q ^ (-((l + 1 : ℕ) : ℤ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set S := unilateralSeq (laurentUnilateralSeq Θ)
  induction m₀ with
  | zero =>
    let N : K[X] := Polynomial.X ^ n₀
    have hN_ne : N ≠ 0 := pow_ne_zero n₀ Polynomial.X_ne_zero
    refine ⟨N, hN_ne, ?_⟩
    have hfac12 : LaurentSeries.infNorm q
          (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) N)) *
        LaurentSeries.polyPadicNorm q Polynomial.X N = 1 := by
      rw [LaurentSeries.infNorm_mul_polyPadicNorm_X hq0.ne' hN_ne,
        Polynomial.natDegree_X_pow, Polynomial.natTrailingDegree_X_pow, sub_self, zpow_zero]
    have hfac3 : LaurentSeries.infNorm q
        (LaurentSeries.infFracPart K
          (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) N) * Θ)) ≤
        q ^ (-((l + 1 : ℕ) : ℤ)) := by
      rw [LaurentSeries.infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
      intro n hn
      by_cases hn1 : 1 ≤ n
      · let r : ℕ := n.toNat
        have hr_eq : (r : ℤ) = n := Int.toNat_of_nonneg (by omega)
        have hr1 : 1 ≤ r := by omega
        have hrl : r - 1 < l := by omega
        have hN_one : N = Polynomial.X ^ n₀ * (1 : K[X]) := (mul_one _).symm
        rw [← hr_eq, hN_one, coeff_infFracPart_X_pow_mul Θ n₀ 0 (by simp) hr1,
          Finset.range_one, Finset.sum_singleton, Polynomial.coeff_one, ite_eq_left rfl, one_mul]
        have hent0 := hsq.2.2 0 (r - 1) (by have := hsq.2.1; omega) hrl
        simp only [Nat.cast_zero, zero_add, entry_zero] at hent0
        convert hent0 using 2
        omega
      · rw [LaurentSeries.coeff_infFracPart, ite_eq_right hn1]
    rw [LaurentSeries.padicLittlewoodProd_def, hfac12, one_mul]
    exact hfac3
  | succ d ih =>
    by_cases hex : ∃ b₀ : ℕ, b₀ < l ∧ entry S (d : ℤ) ((n₀ : ℤ) + (b₀ : ℤ)) = 0
    · obtain ⟨b₀, hb₀, hzero⟩ := hex
      exact ih (by omega) (isZeroSquare_pred_row_of_exists_entry_eq_zero S hsq hb₀ hzero)
    · push Not at hex
      obtain ⟨v, hv_ne, hv_sum⟩ := recurrence_extension_of_forall_entry_ne_zero S hsq hex
      let M : K[X] := ∑ r : Fin (d + 2), Polynomial.monomial r.1 (v r)
      have hM_coeff : ∀ u : ℕ, M.coeff u = if hu : u < d + 2 then v ⟨u, hu⟩ else 0 := by
        intro u
        dsimp only [M]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
        split_ifs with hu
        · rw [Finset.sum_eq_single ⟨u, hu⟩]
          · simp
          · intro r _ hne
            exact ite_eq_right (Fin.val_ne_of_ne hne)
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)
      have hM_ne : M ≠ 0 := by
        intro hM0
        apply hv_ne
        ext r
        have hc := congrArg (fun P : K[X] ↦ P.coeff r.1) hM0
        rw [hM_coeff r.1, dite_eq_left r.2, Polynomial.coeff_zero] at hc
        exact hc
      have hM_deg : M.natDegree ≤ d + 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦ ?_
        rw [hM_coeff u, dite_eq_right (by omega)]
      let k : ℕ := n₀ - (d + 1)
      let N : K[X] := Polynomial.X ^ k * M
      have hXk_ne : (Polynomial.X : K[X]) ^ k ≠ 0 := pow_ne_zero k Polynomial.X_ne_zero
      have hN_ne : N ≠ 0 := mul_ne_zero hXk_ne hM_ne
      refine ⟨N, hN_ne, ?_⟩
      have hfac12 : LaurentSeries.infNorm q
            (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) N)) *
          LaurentSeries.polyPadicNorm q Polynomial.X N ≤ q ^ ((d + 1 : ℕ) : ℤ) := by
        rw [LaurentSeries.infNorm_mul_polyPadicNorm_X hq0.ne' hN_ne,
          Polynomial.natDegree_mul hXk_ne hM_ne, Polynomial.natDegree_X_pow,
          Polynomial.natTrailingDegree_mul hXk_ne hM_ne, Polynomial.natTrailingDegree_X_pow,
          zpow_le_zpow_iff_right₀ hq]
        omega
      have hfac3 : LaurentSeries.infNorm q
          (LaurentSeries.infFracPart K
            (RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) N) * Θ)) ≤
          q ^ (-((d + l + 2 : ℕ) : ℤ)) := by
        rw [LaurentSeries.infNorm_le_zpow_iff_forall_coeff_eq_zero hq]
        intro n hn
        by_cases hn1 : 1 ≤ n
        · let r : ℕ := n.toNat
          have hr_eq : (r : ℤ) = n := Int.toNat_of_nonneg (by omega)
          have hr1 : 1 ≤ r := by omega
          have hr_le : r - 1 ≤ d + l := by omega
          rw [← hr_eq, coeff_infFracPart_X_pow_mul Θ k (d + 1) hM_deg hr1,
            ← Fin.sum_univ_eq_sum_range, ← hv_sum (r - 1) hr_le]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [hM_coeff idx.1, dite_eq_left idx.2]
          congr 2
          omega
        · rw [LaurentSeries.coeff_infFracPart, ite_eq_right hn1]
      calc LaurentSeries.padicLittlewoodProd q Polynomial.X Θ N
          ≤ q ^ ((d + 1 : ℕ) : ℤ) * q ^ (-((d + l + 2 : ℕ) : ℤ)) := by
            rw [LaurentSeries.padicLittlewoodProd_def]
            exact mul_le_mul hfac12 hfac3 (LaurentSeries.infNorm_nonneg hq0.le _)
              (zpow_nonneg hq0.le _)
        _ = q ^ (-((l + 1 : ℕ) : ℤ)) := by
            rw [← zpow_add₀ hq0.ne']
            congr 1
            omega

/-- Quantitative contrapositive: if `q ^ (-(L + 1 : ℤ)) < tAdicLittlewoodInf q Θ` for `1 < q`,
then `laurentUnilateralSeq Θ` has no zero square of side length `> L` in `0 ≤ m₀ ≤ n₀`. -/
theorem hasBoundedUnilateralZeroSquares_of_lt_tAdicLittlewoodInf {K : Type*} [Field K] {q : ℝ}
    (hq : 1 < q) {Θ : LaurentSeries K} {L : ℕ}
    (hlt : q ^ (-((L + 1 : ℕ) : ℤ)) < LaurentSeries.tAdicLittlewoodInf q Θ) :
    HasBoundedUnilateralZeroSquares (laurentUnilateralSeq Θ) L := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  intro m₀ n₀ l hmn hsq
  by_contra hgt
  obtain ⟨N, hN_ne, hprod⟩ := exists_poly_padicLittlewoodProd_le_of_isZeroSquare hq Θ hmn hsq
  have hinf_le : LaurentSeries.tAdicLittlewoodInf q Θ ≤
      LaurentSeries.padicLittlewoodProd q Polynomial.X Θ N := by
    rw [LaurentSeries.tAdicLittlewoodInf_def]
    exact LaurentSeries.padicLittlewoodInf_le_of_ne_zero hq0 Polynomial.X Θ hN_ne
  have hzpow_le : q ^ (-((l + 1 : ℕ) : ℤ)) ≤ q ^ (-((L + 1 : ℕ) : ℤ)) :=
    (zpow_le_zpow_iff_right₀ hq).mpr (by omega)
  exact (hlt.trans_le (hinf_le.trans (hprod.trans hzpow_le))).false

end ZeroSquareToLittlewood

/-! ### 4. Main equivalence and separation witnesses -/

section EquivalenceAndWitnesses

/-- Positivity of `LaurentSeries.tAdicLittlewoodInf q Θ` (`1 < q`) holds if and only if the
unilateral number wall of `Θ` has bounded zero squares in the cone `0 ≤ m₀ ≤ n₀`. -/
theorem tAdicLittlewoodInf_pos_iff_exists_hasBoundedUnilateralZeroSquares {K : Type*} [Field K]
    {q : ℝ} (hq : 1 < q) (Θ : LaurentSeries K) :
    0 < LaurentSeries.tAdicLittlewoodInf q Θ ↔
      ∃ L : ℕ, HasBoundedUnilateralZeroSquares (laurentUnilateralSeq Θ) L := by
  refine ⟨fun hpos ↦ ?_, ?_⟩
  · have hq0 : 0 < q := zero_lt_one.trans hq
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (LaurentSeries.tAdicLittlewoodInf q Θ)⁻¹ hq
    refine ⟨L, hasBoundedUnilateralZeroSquares_of_lt_tAdicLittlewoodInf hq ?_⟩
    have hpow_lt : (LaurentSeries.tAdicLittlewoodInf q Θ)⁻¹ < q ^ (L + 1) :=
      hL.trans_le ((pow_le_pow_iff_right₀ hq).mpr (Nat.le_succ L))
    have hinv : (q ^ (L + 1))⁻¹ < LaurentSeries.tAdicLittlewoodInf q Θ :=
      (inv_lt_comm₀ hpos (pow_pos hq0 (L + 1))).mp hpow_lt
    rwa [← zpow_natCast, ← zpow_neg] at hinv
  · rintro ⟨L, hL⟩
    exact (zpow_pos (zero_lt_one.trans hq) _).trans_le
      (le_tAdicLittlewoodInf_of_hasBoundedUnilateralZeroSquares hq hL)

/-- **Adiceam–Nesharim–Lunnon Equivalence** (`\label{thm:nw-littlewood-bridge}`): over any field
`K` and any base `1 < q`, a Laurent series `Θ : LaurentSeries K` is a counterexample to the
$t$-adic Littlewood conjecture if and only if its unilateral number wall has bounded zero-square
side length in the cone `0 ≤ m₀ ≤ n₀`. -/
theorem not_satisfiesTAdicLittlewood_iff_exists_hasBoundedUnilateralZeroSquares {K : Type*}
    [Field K] {q : ℝ} (hq : 1 < q) (Θ : LaurentSeries K) :
    ¬ LaurentSeries.SatisfiesTAdicLittlewood q Θ ↔
      ∃ L : ℕ, HasBoundedUnilateralZeroSquares (laurentUnilateralSeq Θ) L := by
  have hnonneg : 0 ≤ LaurentSeries.tAdicLittlewoodInf q Θ := by
    rw [LaurentSeries.tAdicLittlewoodInf_def]
    exact LaurentSeries.padicLittlewoodInf_nonneg (zero_lt_one.trans hq).le Polynomial.X Θ
  have hpos_iff : ¬ LaurentSeries.SatisfiesTAdicLittlewood q Θ ↔
      0 < LaurentSeries.tAdicLittlewoodInf q Θ := by
    rw [LaurentSeries.satisfiesTAdicLittlewood_def, LaurentSeries.satisfiesPadicLittlewood_def,
      ← LaurentSeries.tAdicLittlewoodInf_def]
    exact ⟨fun hne ↦ lt_of_le_of_ne hnonneg (Ne.symm hne), ne_of_gt⟩
  rw [hpos_iff]
  exact tAdicLittlewoodInf_pos_iff_exists_hasBoundedUnilateralZeroSquares hq Θ

/-- Negative/unbounded witness: over any field `K`, the Laurent series `Θ = T⁻¹`
(`HahnSeries.single 1 1`) satisfies `SatisfiesTAdicLittlewood` and therefore admits arbitrarily
large unilateral zero squares in the cone `0 ≤ m₀ ≤ n₀`. -/
theorem not_exists_hasBoundedUnilateralZeroSquares_single_one {K : Type*} [Field K] :
    ¬ ∃ L : ℕ, HasBoundedUnilateralZeroSquares
      (laurentUnilateralSeq (HahnSeries.single 1 (1 : K))) L := by
  rw [← not_satisfiesTAdicLittlewood_iff_exists_hasBoundedUnilateralZeroSquares
    (by norm_num : (1 : ℝ) < 2), not_not]
  have hrat : HahnSeries.single 1 (1 : K) =
      RatFunc.toLaurentInf K (RatFunc.X : RatFunc K)⁻¹ := by
    rw [map_inv₀, RatFunc.toLaurentInf_X, HahnSeries.inv_single, neg_neg, inv_one]
  rw [hrat, LaurentSeries.satisfiesTAdicLittlewood_def]
  exact LaurentSeries.satisfiesPadicLittlewood_toLaurentInf_ratFunc (by norm_num : (0 : ℝ) ≤ 2)
    Polynomial.X (RatFunc.X : RatFunc K)⁻¹

/-- Positive quantitative witness: for `Θ = T⁻³` (`HahnSeries.single 3 1`) over any field `K`,
the unilateral sequence vanishes on `{0, 1}` and equals `1` at `2`, giving a `2 × 2` zero square
at `(0, 0)` and forcing `tAdicLittlewoodInf q Θ ≤ q ^ (-3 : ℤ)` for every `1 < q`. -/
theorem isZeroSquare_and_tAdicLittlewoodInf_le_single_three {K : Type*} [Field K] {q : ℝ}
    (hq : 1 < q) :
    let Θ : LaurentSeries K := HahnSeries.single 3 1
    IsZeroSquare (unilateralSeq (laurentUnilateralSeq Θ)) 0 0 2 ∧
      LaurentSeries.tAdicLittlewoodInf q Θ ≤ q ^ (-3 : ℤ) := by
  intro Θ
  let S := unilateralSeq (laurentUnilateralSeq Θ)
  have hSneg : S (-1) = 0 := unilateralSeq_of_neg _ (by decide)
  have hS0 : S 0 = 0 := by
    change unilateralSeq (laurentUnilateralSeq Θ) ((0 : ℕ) : ℤ) = 0
    rw [unilateralSeq_natCast, laurentUnilateralSeq_apply, HahnSeries.coeff_single,
      ite_eq_right (by decide)]
  have hS1 : S 1 = 0 := by
    change unilateralSeq (laurentUnilateralSeq Θ) ((1 : ℕ) : ℤ) = 0
    rw [unilateralSeq_natCast, laurentUnilateralSeq_apply, HahnSeries.coeff_single,
      ite_eq_right (by decide)]
  have hsq : IsZeroSquare S 0 0 2 := by
    refine ⟨le_rfl, by decide, fun i j hi hj ↦ ?_⟩
    have hij : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) := ⟨by omega, by omega⟩
    rcases hij with ⟨rfl | rfl, rfl | rfl⟩
    · simpa using hS0
    · simpa using hS1
    · simp [entry_one, hS0, hSneg]
    · simp [entry_one, hS0, hS1]
  refine ⟨hsq, ?_⟩
  obtain ⟨N, hN_ne, hprod⟩ :=
    exists_poly_padicLittlewoodProd_le_of_isZeroSquare hq Θ (Nat.le_refl 0) hsq
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  rw [LaurentSeries.tAdicLittlewoodInf_def]
  exact (LaurentSeries.padicLittlewoodInf_le_of_ne_zero hq0 Polynomial.X Θ hN_ne).trans
    (by simpa using hprod)

/-- Non-vacuity witness for `HasBoundedUnilateralZeroSquares` over `ℚ`: the sequence
`n ↦ (2 : ℚ) ^ (n ^ 2)` has no unilateral zero squares (`L = 0`) in `0 ≤ m₀ ≤ n₀`. -/
theorem exists_hasBoundedUnilateralZeroSquares_rat :
    ∃ s : ℕ → ℚ, HasBoundedUnilateralZeroSquares s 0 := by
  let s : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ (n ^ 2)
  refine ⟨s, fun m₀ n₀ l hmn hsq ↦ ?_⟩
  exfalso
  have hent0 : entry (unilateralSeq s) (m₀ : ℤ) (n₀ : ℤ) = 0 := by
    simpa only [Nat.cast_zero, add_zero] using
      hsq.2.2 0 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hsq.2.1)
  have hmat : toeplitzSquare (unilateralSeq s) (n₀ : ℤ) m₀ =
      toeplitzSquare (fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2)) (n₀ : ℤ) m₀ := by
    ext i j
    rw [toeplitzSquare_apply, toeplitzSquare_apply]
    have hidx_nonneg : 0 ≤ (n₀ : ℤ) + (j : ℤ) - (i : ℤ) := by
      have hi : i.1 ≤ m₀ := Nat.lt_succ_iff.mp i.2
      omega
    let t : ℕ := ((n₀ : ℤ) + (j : ℤ) - (i : ℤ)).toNat
    have ht : (t : ℤ) = (n₀ : ℤ) + (j : ℤ) - (i : ℤ) := Int.toNat_of_nonneg hidx_nonneg
    rw [← ht, unilateralSeq_natCast]
    dsimp only [s]
    rw [← zpow_natCast (2 : ℚ) (t ^ 2), Nat.cast_pow]
  rw [entry_ofNat, hmat] at hent0
  let r : Fin (m₀ + 1) → ℚ :=
    fun i ↦ (2 : ℚ) ^ ((i : ℤ) ^ 2 - 2 * (n₀ : ℤ) * (i : ℤ))
  let v : Fin (m₀ + 1) → ℚ := fun i ↦ (2 : ℚ) ^ (-2 * (i : ℤ))
  let c : Fin (m₀ + 1) → ℚ :=
    fun j ↦ (2 : ℚ) ^ ((n₀ : ℤ) ^ 2 + 2 * (n₀ : ℤ) * (j : ℤ) + (j : ℤ) ^ 2)
  have hfac : toeplitzSquare (fun k : ℤ ↦ (2 : ℚ) ^ (k ^ 2)) (n₀ : ℤ) m₀ =
      Matrix.diagonal r * (Matrix.vandermonde v * Matrix.diagonal c) := by
    ext i j
    simp only [toeplitzSquare_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq']
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    rw [← zpow_natCast ((2 : ℚ) ^ (-2 * (i : ℤ))) (j : ℕ), ← zpow_mul, ← zpow_add₀ h2,
      ← zpow_add₀ h2]
    congr 1
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hent0
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (by norm_num))
    (mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (by norm_num))) hent0
  rw [Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  have hinj : Function.Injective (fun t : ℤ ↦ (2 : ℚ) ^ t) :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
  have heq : (-2 : ℤ) * (i.1 : ℤ) = (-2 : ℤ) * (j.1 : ℤ) := hinj hij
  exact Fin.ext (by omega)

end EquivalenceAndWitnesses

end PaperLib.NumberWall
