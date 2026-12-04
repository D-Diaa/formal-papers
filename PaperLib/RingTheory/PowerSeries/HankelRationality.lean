module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.BorelDwork
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Kronecker's Hankel Rationality Criterion for Formal Power Series

This module establishes **Kronecker's Hankel Rationality Criterion** relating algebraic rationality
of univariate formal power series (`PowerSeries.IsRational`) to the eventual vanishing of their
Hankel determinants (`Dwork.hankelMatrix`), together with denominator normalization over commutative
rings and fields, Laurent-series identification with `RatFunc K`, natural-boundary exclusion, and
concrete witnesses.

Given a formal power series `f : R⟦X⟧` over an integral domain `R` satisfying `(q : R⟦X⟧) * f =
(p : R⟦X⟧)` with `q ≠ 0`, the `(m + 1) × (m + 1)` Hankel matrix `Dwork.hankelMatrix (fun j ↦
f.coeff j) m` has determinant `0` for every `m ≥ max (p.natDegree + 1) q.natDegree`: the reversed
coefficient vector of `q` is a nonzero left null vector of the Hankel matrix, and right
multiplication by the adjugate forces the determinant to vanish. Combined with
`Dwork.exists_poly_of_hankel_det_eq_zero` (and clearing denominators via `FractionRing R`), this
yields Kronecker's full equivalence `f.IsRational ↔ ∃ M, ∀ m ≥ M, (Dwork.hankelMatrix ... m).det =
0` both over any field `K` and over any commutative integral domain `R`.

Over any commutative ring `R`, cancelling the maximal power of `X` dividing a denominator `q ≠ 0`
in `(q : R⟦X⟧) * f = (p : R⟦X⟧)` produces an equivalent representation with `q₀.coeff 0 ≠ 0`;
over a field `K`, normalizing by `(q₀.coeff 0)⁻¹` gives `q₁.coeff 0 = 1`.

## Main declarations

* `PowerSeries.hankelMatrix_det_eq_zero_of_poly_mul`,
  `PowerSeries.IsRational.hankelMatrix_det_eq_zero`,
  `PowerSeries.hankelMatrix_det_eq_zero_of_polynomial`,
  `PowerSeries.hankelMatrix_det_eq_zero_of_mk_pow`:
  vanishing of Hankel determinants beyond `max (p.natDegree + 1) q.natDegree`.
* `PowerSeries.isRational_iff_exists_hankelDet_eq_zero`,
  `PowerSeries.isRational_of_exists_hankelDet_eq_zero`,
  `PowerSeries.isRational_iff_exists_hankelDet_eq_zero_of_isDomain`,
  `PowerSeries.mem_range_ratFunc_iff_exists_hankelDet_eq_zero`,
  `PowerSeries.not_hasNaturalBoundary_of_exists_hankelDet_eq_zero`:
  Kronecker's rationality criterion over fields and integral domains, `RatFunc K` characterization,
  and absence of natural boundaries.
* `PowerSeries.IsRational.exists_coeff_zero_ne_zero`,
  `PowerSeries.isRational_iff_exists_coeff_zero_ne_zero`,
  `PowerSeries.IsRational.exists_coeff_zero_eq_one`,
  `PowerSeries.isRational_iff_exists_coeff_zero_eq_one`:
  canonical denominator normalization via cancelling `X^m`.
* `PowerSeries.hankelMatrix_det_geomSeries`, `PowerSeries.hankelMatrix_det_geomSeries_zero`,
  `PowerSeries.hankelMatrix_det_mahlerSeries_one`,
  `PowerSeries.not_forall_eventually_hankelDet_eq_zero_mahlerSeries`:
  concrete rational, sharpness, and lacunary non-rational witnesses.
-/

public section

namespace PowerSeries

open scoped LaurentSeries Polynomial RatFunc

/-! ### Hankel determinant vanishing for rational power series -/

section HankelVanishing

/-- Left multiplication of the Hankel matrix of `f` by the reversed coefficient vector of `q`
extracts the shifted coefficients of `(q : R⟦X⟧) * f`, which vanish once `m` exceeds the degree
bounds of `p` and `q`. -/
private theorem hankelMatrix_vecMul_eq_zero_of_poly_mul {R : Type*} [CommRing R] {f : R⟦X⟧}
    {p q : R[X]} (hq : q ≠ 0) (hmul : (q : R⟦X⟧) * f = (p : R⟦X⟧)) {m : ℕ}
    (hm : max (p.natDegree + 1) q.natDegree ≤ m) :
    let v : Fin (m + 1) → R := fun i ↦ if m - q.natDegree ≤ i.1 then q.coeff (m - i.1) else 0
    v ≠ 0 ∧ Matrix.vecMul v (Dwork.hankelMatrix (fun j ↦ f.coeff j) m) = 0 := by
  classical
  intro v
  have hqm : q.natDegree ≤ m := le_trans (le_max_right _ _) hm
  have hpm : p.natDegree + 1 ≤ m := le_trans (le_max_left _ _) hm
  refine ⟨?_, ?_⟩
  · intro hv0
    let i₀ : Fin (m + 1) := ⟨m - q.natDegree, by omega⟩
    have hi₀ := congrFun hv0 i₀
    simp only [v, i₀, le_rfl, ↓reduceIte, Pi.zero_apply] at hi₀
    have hsub : m - (m - q.natDegree) = q.natDegree := by omega
    rw [hsub] at hi₀
    exact q.leadingCoeff_ne_zero.mpr hq hi₀
  · ext j
    simp only [Matrix.vecMul, dotProduct, Dwork.hankelMatrix_apply, Pi.zero_apply]
    have hsum_filter :
        (∑ i : Fin (m + 1), v i * f.coeff (i.1 + j.1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ m - q.natDegree ≤ i.1),
            q.coeff (m - i.1) * f.coeff (i.1 + j.1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v]
      split_ifs <;> simp
    have hsum_bij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ m - q.natDegree ≤ i.1),
            q.coeff (m - i.1) * f.coeff (i.1 + j.1)) =
          ∑ r ∈ Finset.range (q.natDegree + 1), q.coeff r * f.coeff (m + j.1 - r) := by
      symm
      refine Finset.sum_bij (fun r _ ↦ ⟨m - r, by omega⟩) ?_ ?_ ?_ ?_
      · intro r hr
        have hr_le : r ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro r₁ hr₁ r₂ hr₂ h
        have hr₁_le : r₁ ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
        have hr₂_le : r₂ ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      · intro i hi
        have hi_le : m - q.natDegree ≤ i.1 := (Finset.mem_filter.mp hi).2
        refine ⟨m - i.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext
        dsimp
        omega
      · intro r hr
        have hr_le : r ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have h1 : m - (m - r) = r := by omega
        have h2 : m - r + j.1 = m + j.1 - r := by omega
        rw [h1, h2]
    have hcoeff_prod :
        PowerSeries.coeff (m + j.1) ((q : R⟦X⟧) * f) =
          ∑ r ∈ Finset.range (q.natDegree + 1), q.coeff r * f.coeff (m + j.1 - r) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : q.natDegree + 1 ≤ m + j.1 + 1))]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Polynomial.coeff_coe]
      · intro r _ hr
        have hr_gt : q.natDegree < r := by
          rw [Finset.mem_range] at hr
          omega
        rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hr_gt, zero_mul]
    rw [hsum_filter, hsum_bij, ← hcoeff_prod, hmul, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- If `(q : R⟦X⟧) * f = (p : R⟦X⟧)` over an integral domain `R` with `q ≠ 0`, then the
`(m + 1) × (m + 1)` Hankel matrix of `f` has determinant `0` for every
`m ≥ max (p.natDegree + 1) q.natDegree`. -/
theorem hankelMatrix_det_eq_zero_of_poly_mul {R : Type*} [CommRing R] [IsDomain R]
    {f : R⟦X⟧} {p q : R[X]} (hq : q ≠ 0) (hmul : (q : R⟦X⟧) * f = (p : R⟦X⟧))
    {m : ℕ} (hm : max (p.natDegree + 1) q.natDegree ≤ m) :
    (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0 := by
  let H := Dwork.hankelMatrix (fun j ↦ f.coeff j) m
  let v : Fin (m + 1) → R := fun i ↦ if m - q.natDegree ≤ i.1 then q.coeff (m - i.1) else 0
  obtain ⟨hv_ne, hv_mul⟩ := hankelMatrix_vecMul_eq_zero_of_poly_mul hq hmul hm
  have hadj : H.det • v = 0 := by
    calc
      H.det • v = Matrix.vecMul v (H.det • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) := by
        rw [Matrix.vecMul_smul, Matrix.vecMul_one]
      _ = Matrix.vecMul v (H * H.adjugate) := by rw [Matrix.mul_adjugate]
      _ = Matrix.vecMul (Matrix.vecMul v H) H.adjugate := (Matrix.vecMul_vecMul _ _ _).symm
      _ = Matrix.vecMul 0 H.adjugate := by rw [hv_mul]
      _ = 0 := Matrix.zero_vecMul _
  have hi₀ : ∃ i : Fin (m + 1), v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext hall)
  obtain ⟨i, hi⟩ := hi₀
  have hEntry : H.det * v i = 0 := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hadj i
  exact (mul_eq_zero.mp hEntry).resolve_right hi

/-- Every rational formal power series over an integral domain `R` has eventually vanishing Hankel
determinants. -/
theorem IsRational.hankelMatrix_det_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R⟦X⟧} (hf : f.IsRational) :
    ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0 := by
  obtain ⟨p, q, hq, hmul⟩ := isRational_def.mp hf
  exact ⟨max (p.natDegree + 1) q.natDegree,
    fun m hm ↦ hankelMatrix_det_eq_zero_of_poly_mul hq hmul hm⟩

/-- The Hankel determinants of a polynomial `p : R[X]` vanish for all `m ≥ p.natDegree + 1`. -/
theorem hankelMatrix_det_eq_zero_of_polynomial {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) {m : ℕ} (hm : p.natDegree + 1 ≤ m) :
    (Dwork.hankelMatrix (fun j ↦ (p : R⟦X⟧).coeff j) m).det = 0 := by
  refine hankelMatrix_det_eq_zero_of_poly_mul (p := p) (q := 1) one_ne_zero (by simp) ?_
  simpa [Polynomial.natDegree_one] using hm

/-- Over an integral domain `R`, the geometric series `mk (fun n ↦ c ^ n)` has vanishing Hankel
determinant for every `m ≥ 1`. -/
theorem hankelMatrix_det_eq_zero_of_mk_pow {R : Type*} [CommRing R] [IsDomain R] (c : R)
    {m : ℕ} (hm : 1 ≤ m) :
    (Dwork.hankelMatrix (fun j ↦ (mk fun n ↦ c ^ n).coeff j) m).det = 0 := by
  have hq : (1 - Polynomial.C c * Polynomial.X : R[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff 0) h0
    simp at hcoeff
  have hmul :
      ((1 - Polynomial.C c * Polynomial.X : R[X]) : R⟦X⟧) * (mk fun n ↦ c ^ n) =
        ((1 : R[X]) : R⟦X⟧) := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
    ext (_ | n)
    · simp
    · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
      simp [pow_succ, mul_comm]
  have hdeg :
      max ((1 : R[X]).natDegree + 1) (1 - Polynomial.C c * Polynomial.X : R[X]).natDegree ≤ m := by
    have h1 : (1 - Polynomial.C c * Polynomial.X : R[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_one, zero_max]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    rw [Polynomial.natDegree_one]
    exact max_le hm (h1.trans hm)
  exact hankelMatrix_det_eq_zero_of_poly_mul hq hmul hdeg

end HankelVanishing

/-! ### Kronecker's rationality criterion and denominator normalization -/

section KroneckerCriterion

/-- A ring homomorphism commutes with the determinant of `Dwork.hankelMatrix`. -/
private lemma map_hankelMatrix_det {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : ℕ → R) (m : ℕ) :
    (Dwork.hankelMatrix (fun n ↦ φ (a n)) m).det = φ (Dwork.hankelMatrix a m).det := by
  have h : φ.mapMatrix (Dwork.hankelMatrix a m) = Dwork.hankelMatrix (fun n ↦ φ (a n)) m := rfl
  rw [← h, ← RingHom.map_det]

/-- Clearing denominators of a polynomial over `FractionRing R` using a nonzero scalar `d : R`. -/
private lemma exists_denom_mul_poly {R : Type*} [CommRing R] [IsDomain R]
    (F : Polynomial (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧
      ∃ F₀ : R[X], F₀.map (algebraMap R (FractionRing R)) =
        Polynomial.C (algebraMap R (FractionRing R) d) * F := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  refine Polynomial.induction_on' F ?_ ?_
  · intro p q ⟨d₁, hd₁, p₀, hp₀⟩ ⟨d₂, hd₂, q₀, hq₀⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, Polynomial.C d₂ * p₀ + Polynomial.C d₁ * q₀, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀, map_mul]
    ring
  · intro n k
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective R k
    have hy_ne : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
    have hiy_ne : ι y ≠ 0 := (map_ne_zero_iff ι hι).mpr hy_ne
    have hmul : ι y * k = ι x := by
      rw [← hxy]
      exact mul_div_cancel₀ _ hiy_ne
    refine ⟨y, hy_ne, Polynomial.monomial n x, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, hmul]

/-- **Kronecker's Hankel Rationality Criterion** over a field `K`: `f : K⟦X⟧` is rational if and
only if its Hankel determinants eventually vanish. -/
theorem isRational_iff_exists_hankelDet_eq_zero {K : Type*} [Field K] {f : K⟦X⟧} :
    f.IsRational ↔ ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0 := by
  constructor
  · exact IsRational.hankelMatrix_det_eq_zero
  · intro hM
    obtain ⟨P, Q, hQ0, hmul⟩ := Dwork.exists_poly_of_hankel_det_eq_zero (fun j ↦ f.coeff j) hM
    have hQ_ne : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hQ0
      exact zero_ne_one hQ0
    have hmk : mk (fun j ↦ f.coeff j) = f := by
      ext n
      simp
    rw [hmk] at hmul
    exact isRational_def.mpr ⟨P, Q, hQ_ne, hmul⟩

/-- **Integral-domain Kronecker sufficiency**: if `f : R⟦X⟧` over an integral domain `R` has
eventually vanishing Hankel determinants, then `f` is rational over `R`. -/
theorem isRational_of_exists_hankelDet_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R⟦X⟧}
    (hM : ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0) :
    f.IsRational := by
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  have hMK : ∃ M : ℕ, ∀ m ≥ M,
      (Dwork.hankelMatrix (fun j ↦ (f.map ι).coeff j) m).det = 0 := by
    obtain ⟨M, hM⟩ := hM
    refine ⟨M, fun m hm ↦ ?_⟩
    have hcoeff : (fun j ↦ (f.map ι).coeff j) = fun j ↦ ι (f.coeff j) := by
      funext j
      rw [PowerSeries.coeff_map]
    rw [hcoeff, map_hankelMatrix_det, hM m hm, map_zero]
  obtain ⟨PK, QK, hQK0, hmulK⟩ :=
    Dwork.exists_poly_of_hankel_det_eq_zero (fun j ↦ (f.map ι).coeff j) hMK
  have hmk : mk (fun j ↦ (f.map ι).coeff j) = f.map ι := by
    ext n
    simp
  rw [hmk] at hmulK
  obtain ⟨d₁, hd₁, P₁, hP₁⟩ := exists_denom_mul_poly PK
  obtain ⟨d₂, hd₂, Q₁, hQ₁⟩ := exists_denom_mul_poly QK
  let c : R := d₁ * d₂
  have hc_ne : c ≠ 0 := mul_ne_zero hd₁ hd₂
  let P : R[X] := Polynomial.C d₂ * P₁
  let Q : R[X] := Polynomial.C d₁ * Q₁
  have hPmap : P.map ι = Polynomial.C (ι c) * PK := by
    have hP₁' : P₁.map ι = Polynomial.C (ι d₁) * PK := hP₁
    simp only [P, c, Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [hP₁']
    ring
  have hQmap : Q.map ι = Polynomial.C (ι c) * QK := by
    have hQ₁' : Q₁.map ι = Polynomial.C (ι d₂) * QK := hQ₁
    simp only [Q, c, Polynomial.map_mul, Polynomial.map_C, map_mul]
    rw [hQ₁']
    ring
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hmap0 : Q.map ι = 0 := by rw [h0, Polynomial.map_zero]
    rw [hQmap] at hmap0
    have h0' := congrArg (fun p : K[X] ↦ p.coeff 0) hmap0
    simp only [Polynomial.coeff_C_mul, hQK0, mul_one, Polynomial.coeff_zero] at h0'
    exact hc_ne (hι (by simpa using h0'))
  have hmul : (Q : R⟦X⟧) * f = (P : R⟦X⟧) := by
    apply PowerSeries.map_injective ι hι
    rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
      hQmap, hPmap, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C,
      mul_assoc, hmulK]
  exact isRational_def.mpr ⟨P, Q, hQ_ne, hmul⟩

/-- **Kronecker's Hankel Rationality Criterion** over an arbitrary commutative integral domain `R`:
`f : R⟦X⟧` is rational over `R` if and only if its Hankel determinants eventually vanish. -/
theorem isRational_iff_exists_hankelDet_eq_zero_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    {f : R⟦X⟧} :
    f.IsRational ↔ ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0 :=
  ⟨IsRational.hankelMatrix_det_eq_zero, isRational_of_exists_hankelDet_eq_zero⟩

/-- A formal power series `f : K⟦X⟧` lies in the image of `RatFunc K` inside `LaurentSeries K`
if and only if its Hankel determinants eventually vanish. -/
theorem mem_range_ratFunc_iff_exists_hankelDet_eq_zero {K : Type*} [Field K] {f : K⟦X⟧} :
    (f : LaurentSeries K) ∈ Set.range (fun r : RatFunc K ↦ (r : LaurentSeries K)) ↔
      ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0 :=
  isRational_iff_mem_range_ratFunc.symm.trans isRational_iff_exists_hankelDet_eq_zero

/-- Any complex formal power series whose Hankel determinants eventually vanish admits no natural
boundary. -/
theorem not_hasNaturalBoundary_of_exists_hankelDet_eq_zero {f : ℂ⟦X⟧}
    (hM : ∃ M : ℕ, ∀ m ≥ M, (Dwork.hankelMatrix (fun j ↦ f.coeff j) m).det = 0) :
    ¬ f.HasNaturalBoundary :=
  (isRational_iff_exists_hankelDet_eq_zero.mpr hM).not_hasNaturalBoundary

/-- Over any commutative ring `R`, any rational formal power series `f : R⟦X⟧` admits a
polynomial representation `(q : R⟦X⟧) * f = (p : R⟦X⟧)` with `q.coeff 0 ≠ 0`. -/
theorem IsRational.exists_coeff_zero_ne_zero {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : f.IsRational) :
    ∃ p q : R[X], q.coeff 0 ≠ 0 ∧ (q : R⟦X⟧) * f = (p : R⟦X⟧) := by
  obtain ⟨p, q, hq, hmul⟩ := isRational_def.mp hf
  obtain ⟨q₀, hq₀_eq, hq₀_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq 0
  have hX0 : (Polynomial.X - Polynomial.C (0 : R) : R[X]) = Polynomial.X := by simp
  rw [hX0] at hq₀_eq hq₀_ndvd
  set m : ℕ := q.rootMultiplicity 0
  have hq₀_c0 : q₀.coeff 0 ≠ 0 := fun h0 ↦ hq₀_ndvd (Polynomial.X_dvd_iff.mpr h0)
  have hq_coe : (q : R⟦X⟧) = (X : R⟦X⟧) ^ m * (q₀ : R⟦X⟧) := by
    have h := congrArg (fun u : R[X] ↦ (u : R⟦X⟧)) hq₀_eq
    simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using h
  have hX_dvd_p : (Polynomial.X : R[X]) ^ m ∣ p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have hcoeff := congrArg (PowerSeries.coeff d) hmul
    rw [hq_coe, mul_assoc, PowerSeries.coeff_X_pow_mul'] at hcoeff
    have hnot : ¬ m ≤ d := by omega
    simpa only [hnot, ↓reduceIte, Polynomial.coeff_coe] using hcoeff.symm
  obtain ⟨p₀, hp₀_eq⟩ := hX_dvd_p
  have hp_coe : (p : R⟦X⟧) = (X : R⟦X⟧) ^ m * (p₀ : R⟦X⟧) := by
    have h := congrArg (fun u : R[X] ↦ (u : R⟦X⟧)) hp₀_eq
    simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using h
  have hcancel : (q₀ : R⟦X⟧) * f = (p₀ : R⟦X⟧) := by
    ext n
    have hcoeff := congrArg (PowerSeries.coeff (m + n)) hmul
    rw [hq_coe, mul_assoc, hp_coe, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul'] at hcoeff
    simpa only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left] using hcoeff
  exact ⟨p₀, q₀, hq₀_c0, hcancel⟩

/-- Over any commutative ring `R`, `f : R⟦X⟧` is rational if and only if there exist polynomials
`p, q : R[X]` with `q.coeff 0 ≠ 0` and `(q : R⟦X⟧) * f = (p : R⟦X⟧)`. -/
theorem isRational_iff_exists_coeff_zero_ne_zero {R : Type*} [CommRing R] {f : R⟦X⟧} :
    f.IsRational ↔ ∃ p q : R[X], q.coeff 0 ≠ 0 ∧ (q : R⟦X⟧) * f = (p : R⟦X⟧) := by
  constructor
  · exact IsRational.exists_coeff_zero_ne_zero
  · rintro ⟨p, q, hq0, hmul⟩
    refine isRational_def.mpr ⟨p, q, ?_, hmul⟩
    intro h0
    rw [h0, Polynomial.coeff_zero] at hq0
    exact hq0 rfl

/-- Over any field `K`, every rational formal power series `f : K⟦X⟧` admits a normalized
polynomial representation `(q : K⟦X⟧) * f = (p : K⟦X⟧)` with `q.coeff 0 = 1`. -/
theorem IsRational.exists_coeff_zero_eq_one {K : Type*} [Field K] {f : K⟦X⟧}
    (hf : f.IsRational) :
    ∃ p q : K[X], q.coeff 0 = 1 ∧ (q : K⟦X⟧) * f = (p : K⟦X⟧) := by
  obtain ⟨p₀, q₀, hq₀, hmul⟩ := hf.exists_coeff_zero_ne_zero
  let c : K := (q₀.coeff 0)⁻¹
  refine ⟨Polynomial.C c * p₀, Polynomial.C c * q₀, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hq₀
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, hmul]

/-- Over any field `K`, `f : K⟦X⟧` is rational if and only if there exist polynomials
`p, q : K[X]` with `q.coeff 0 = 1` and `(q : K⟦X⟧) * f = (p : K⟦X⟧)`. -/
theorem isRational_iff_exists_coeff_zero_eq_one {K : Type*} [Field K] {f : K⟦X⟧} :
    f.IsRational ↔ ∃ p q : K[X], q.coeff 0 = 1 ∧ (q : K⟦X⟧) * f = (p : K⟦X⟧) := by
  constructor
  · exact IsRational.exists_coeff_zero_eq_one
  · rintro ⟨p, q, hq0, hmul⟩
    refine isRational_def.mpr ⟨p, q, ?_, hmul⟩
    intro h0
    rw [h0, Polynomial.coeff_zero] at hq0
    exact zero_ne_one hq0

end KroneckerCriterion

/-! ### Positive, sharpness, and negative witnesses -/

section Witnesses

/-- For every `m ≥ 1`, the `(m + 1) × (m + 1)` Hankel determinant of the complex geometric series
`PowerSeries.geomSeries` vanishes. -/
theorem hankelMatrix_det_geomSeries {m : ℕ} (hm : 1 ≤ m) :
    (Dwork.hankelMatrix (fun j ↦ PowerSeries.geomSeries.coeff j) m).det = 0 := by
  have hq : (1 - Polynomial.X : ℂ[X]) ≠ 0 := by
    intro h0
    have h := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0
    simp at h
  have hmul :
      ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * PowerSeries.geomSeries = ((1 : ℂ[X]) : ℂ⟦X⟧) := by
    rw [geomSeries_def, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    exact PowerSeries.mul_inv_cancel (1 - X : ℂ⟦X⟧) (by simp)
  have hdeg :
      max ((1 : ℂ[X]).natDegree + 1) (1 - Polynomial.X : ℂ[X]).natDegree ≤ m := by
    have hq_deg : (1 - Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp
    rw [Polynomial.natDegree_one]
    exact max_le hm (hq_deg.trans hm)
  exact hankelMatrix_det_eq_zero_of_poly_mul hq hmul hdeg

/-- At `m = 0`, the `1 × 1` Hankel determinant of `PowerSeries.geomSeries` equals `1 ≠ 0`,
demonstrating sharpness of the threshold `1 ≤ m`. -/
theorem hankelMatrix_det_geomSeries_zero :
    (Dwork.hankelMatrix (fun j ↦ PowerSeries.geomSeries.coeff j) 0).det = 1 := by
  rw [Matrix.det_fin_one]
  simp [Dwork.hankelMatrix_apply, geomSeries_eq_mk_one]

/-- At `m = 1`, the `2 × 2` Hankel determinant of Mahler's lacunary series equals `-1 ≠ 0`. -/
theorem hankelMatrix_det_mahlerSeries_one :
    (Dwork.hankelMatrix (fun j ↦ PowerSeries.mahlerSeries.coeff j) 1).det = -1 := by
  rw [Matrix.det_fin_two]
  simp only [Dwork.hankelMatrix_apply, Fin.val_zero, Fin.val_one, add_zero, zero_add, Nat.reduceAdd]
  have h0 : PowerSeries.mahlerSeries.coeff 0 = 0 := by
    refine coeff_mahlerSeries_eq_zero_of_ne_pow_two fun k hk ↦ ?_
    exact (Nat.one_le_two_pow.trans_eq hk.symm).not_gt zero_lt_one
  have h1 : PowerSeries.mahlerSeries.coeff 1 = 1 := by
    simpa using coeff_mahlerSeries_pow_two 0
  have h2 : PowerSeries.mahlerSeries.coeff 2 = 1 := by
    simpa using coeff_mahlerSeries_pow_two 1
  rw [h0, h1, h2]
  norm_num

/-- Mahler's lacunary series does not have eventually vanishing Hankel determinants. -/
theorem not_forall_eventually_hankelDet_eq_zero_mahlerSeries :
    ¬ ∃ M : ℕ, ∀ m ≥ M,
      (Dwork.hankelMatrix (fun j ↦ PowerSeries.mahlerSeries.coeff j) m).det = 0 := by
  intro hM
  exact not_isRational_mahlerSeries (isRational_iff_exists_hankelDet_eq_zero.mpr hM)

end Witnesses

end PowerSeries
