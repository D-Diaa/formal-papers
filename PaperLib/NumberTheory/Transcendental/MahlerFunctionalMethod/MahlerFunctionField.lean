module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Rank-One Mahler Functional Equations and Function-Field Transcendence

This module develops the algebraic and function-field foundations for rank-one Mahler functional
equations
$$f(z^d) = a(z)\, f(z) + b(z), \qquad d \ge 2,\quad a, b \in \mathbb{Q}(z),$$
for formal power series $f \in \mathbb{Z}[\![z]\!]$.

## Main declarations

* `NumberTheory.MahlerLiouvilleMethod.IsRankOneMahlerSeries`: predicate for a formal power series
  `f : ℤ⟦X⟧` satisfying a denominator-cleared rank-one Mahler equation of base `d ≥ 2` with
  rational coefficients `a, b : RatFunc ℚ`, together with `isRankOneMahlerSeries_def`,
  `isRankOneMahlerSeries_iff`, `IsRankOneMahlerSeries.base_ge_two`,
  `IsRankOneMahlerSeries.cleared_eq`, `IsRankOneMahlerSeries.of_poly_eq`, and
  `IsRankOneMahlerSeries.eval_eq`.
* `NumberTheory.MahlerLiouvilleMethod.mahlerSeries_not_rational_criterion` and
  `NumberTheory.MahlerLiouvilleMethod.mahlerSeries_transcendental_over_ratFunc`: Nishioka's
  function-field transcendence criterion showing that an irrational rank-one Mahler series is
  transcendental over `F[X]` for every field `F` of characteristic zero.
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace NumberTheory.MahlerLiouvilleMethod

public section

/-! ### Section 1: Rank-One Mahler Series Definition and Basic API -/

/-- A formal power series `f : ℤ⟦X⟧` satisfies a rank-one Mahler functional equation of base `d`
with rational coefficients `a, b : RatFunc ℚ` if `2 ≤ d` and the denominator-cleared identity
`(a.denom * b.denom) * f(X ^ d) = (a.num * b.denom) * f(X) + (a.denom * b.num)` holds in
`ℚ⟦X⟧`. -/
def IsRankOneMahlerSeries (d : ℕ) (f : ℤ⟦X⟧) (a b : RatFunc ℚ) : Prop :=
  2 ≤ d ∧ ∀ hd : d ≠ 0,
    ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.expand d hd (f.map (Int.castRingHom ℚ)) =
      ((a.num * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
        ((a.denom * b.num : ℚ[X]) : ℚ⟦X⟧)

/-- Definitional expansion of `IsRankOneMahlerSeries`. -/
theorem isRankOneMahlerSeries_def (d : ℕ) (f : ℤ⟦X⟧) (a b : RatFunc ℚ) :
    IsRankOneMahlerSeries d f a b =
      (2 ≤ d ∧ ∀ hd : d ≠ 0,
        ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
            PowerSeries.expand d hd (f.map (Int.castRingHom ℚ)) =
          ((a.num * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
            ((a.denom * b.num : ℚ[X]) : ℚ⟦X⟧)) :=
  propext Iff.rfl

/-- Characterization of `IsRankOneMahlerSeries` in terms of its base bound and cleared identity. -/
theorem isRankOneMahlerSeries_iff (d : ℕ) (f : ℤ⟦X⟧) (a b : RatFunc ℚ) :
    IsRankOneMahlerSeries d f a b ↔
      2 ≤ d ∧ ∀ hd : d ≠ 0,
        ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
            PowerSeries.expand d hd (f.map (Int.castRingHom ℚ)) =
          ((a.num * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
            ((a.denom * b.num : ℚ[X]) : ℚ⟦X⟧) :=
  Iff.rfl

/-- The base `d` of a rank-one Mahler series is at least `2`. -/
theorem IsRankOneMahlerSeries.base_ge_two {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (h : IsRankOneMahlerSeries d f a b) : 2 ≤ d :=
  h.1

/-- The cleared polynomial functional equation in `ℚ⟦X⟧` associated with a rank-one Mahler
series. -/
theorem IsRankOneMahlerSeries.cleared_eq {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (h : IsRankOneMahlerSeries d f a b) (hd : d ≠ 0 := by have := h.1; omega) :
    ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.expand d hd (f.map (Int.castRingHom ℚ)) =
      ((a.num * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
        ((a.denom * b.num : ℚ[X]) : ℚ⟦X⟧) :=
  h.2 hd

private lemma poly_coe_powerSeries_injective (R : Type*) [CommRing R] :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) := fun p q hpq ↦ by
  ext n
  have := congr_arg (PowerSeries.coeff n) hpq
  simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe] using this

private lemma ratFunc_num_mul_eq {K : Type*} [Field K] {r : RatFunc K} {N D : K[X]}
    (hD : D ≠ 0) (hr : r = algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D) :
    r.num * D = N * r.denom := by
  have hden : algebraMap K[X] (RatFunc K) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr (RatFunc.denom_ne_zero r)
  have hD' : algebraMap K[X] (RatFunc K) D ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hD
  have h1 : algebraMap K[X] (RatFunc K) r.num / algebraMap K[X] (RatFunc K) r.denom =
      algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D := by
    rw [RatFunc.num_div_denom, hr]
  have h2 : algebraMap K[X] (RatFunc K) (r.num * D) =
      algebraMap K[X] (RatFunc K) (N * r.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hden hD').mp h1
  exact IsFractionRing.injective K[X] (RatFunc K) h2

/-- Constructor for `IsRankOneMahlerSeries` from any cleared polynomial functional equation
`D * f(X ^ d) = N * f(X) + M` with `D ≠ 0`. -/
theorem IsRankOneMahlerSeries.of_poly_eq {d : ℕ} (hd : 2 ≤ d) {f : ℤ⟦X⟧} {D N M : ℚ[X]}
    (hD : D ≠ 0)
    (heq : ∀ hd0 : d ≠ 0,
      ((D : ℚ⟦X⟧) * PowerSeries.expand d hd0 (f.map (Int.castRingHom ℚ))) =
        (N : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) + (M : ℚ⟦X⟧)) :
    IsRankOneMahlerSeries d f
      (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D)
      (algebraMap ℚ[X] (RatFunc ℚ) M / algebraMap ℚ[X] (RatFunc ℚ) D) := by
  refine ⟨hd, fun hd0 ↦ ?_⟩
  set a : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D
  set b : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) M / algebraMap ℚ[X] (RatFunc ℚ) D
  have ha : a.num * D = N * a.denom := ratFunc_num_mul_eq hD rfl
  have hb : b.num * D = M * b.denom := ratFunc_num_mul_eq hD rfl
  have hD_ps : (D : ℚ⟦X⟧) ≠ 0 := fun h0 ↦ hD <| by
    have := poly_coe_powerSeries_injective ℚ (by simpa using h0 :
      Polynomial.coeToPowerSeries.ringHom D = Polynomial.coeToPowerSeries.ringHom 0)
    exact this
  apply mul_left_cancel₀ hD_ps
  calc
    (D : ℚ⟦X⟧) * (((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.expand d hd0 (f.map (Int.castRingHom ℚ)))
        = ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
            ((D : ℚ⟦X⟧) * PowerSeries.expand d hd0 (f.map (Int.castRingHom ℚ))) := by ring
    _ = ((a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) *
          ((N : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) + (M : ℚ⟦X⟧)) := by rw [heq hd0]
    _ = ((N * a.denom * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
          ((a.denom * (M * b.denom) : ℚ[X]) : ℚ⟦X⟧) := by
            simp only [Polynomial.coe_mul]; ring
    _ = ((a.num * D * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
          ((a.denom * (b.num * D) : ℚ[X]) : ℚ⟦X⟧) := by rw [← ha, ← hb]
    _ = (D : ℚ⟦X⟧) * (((a.num * b.denom : ℚ[X]) : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) +
          ((a.denom * b.num : ℚ[X]) : ℚ⟦X⟧)) := by
            simp only [Polynomial.coe_mul]; ring

private lemma summable_and_tsum_mul_real (f g : ℝ⟦X⟧) (x : ℝ)
    (hf : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m f * x ^ m‖)
    (hg : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (f * g) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (f * g) * x ^ m) =
        (∑' m : ℕ, PowerSeries.coeff m f * x ^ m) * (∑' m : ℕ, PowerSeries.coeff m g * x ^ m) := by
  have hterm : ∀ m : ℕ, PowerSeries.coeff m (f * g) * x ^ m = ∑ kl ∈ Finset.antidiagonal m,
      (PowerSeries.coeff kl.1 f * x ^ kl.1) * (PowerSeries.coeff kl.2 g * x ^ kl.2) := fun m ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  exact ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).congr
    fun m ↦ congr_arg (‖·‖) (hterm m).symm,
    (tsum_congr hterm).trans (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm⟩

private lemma summable_and_tsum_poly_real (P : ℝ[X]) (x : ℝ) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m) = P.eval x := by
  have hsupp : ∀ m ∉ Finset.range (P.natDegree + 1),
      PowerSeries.coeff m (P : ℝ⟦X⟧) * x ^ m = 0 := fun m hm ↦ by
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by simp only [Finset.mem_range, not_lt] at hm; omega), zero_mul]
  exact ⟨summable_of_ne_finset_zero (s := Finset.range (P.natDegree + 1)) fun m hm ↦ by
    rw [hsupp m hm, norm_zero], by rw [tsum_eq_sum hsupp, Polynomial.eval_eq_sum_range]; simp⟩

private lemma summable_and_tsum_expand_real {d : ℕ} (hd : 2 ≤ d) (g : ℝ⟦X⟧) {x : ℝ}
    (hx : |x| < 1) (hg : Summable fun m : ℕ ↦ ‖PowerSeries.coeff m g * x ^ m‖) :
    Summable (fun m : ℕ ↦ ‖PowerSeries.coeff m (PowerSeries.expand d (by omega) g) * x ^ m‖) ∧
      (∑' m : ℕ, PowerSeries.coeff m (PowerSeries.expand d (by omega) g) * x ^ m) =
        ∑' n : ℕ, PowerSeries.coeff n g * (x ^ d) ^ n := by
  have hd0 : d ≠ 0 := by omega
  have hxd_le : |x ^ d| ≤ |x| := by
    rw [abs_pow]
    exact pow_le_of_le_one (abs_nonneg x) hx.le hd0
  have hgd : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n g * (x ^ d) ^ n‖ :=
    hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) d) (by simpa [abs_pow] using hxd_le) n)
        (abs_nonneg _)
  have hinj : Function.Injective (fun n : ℕ ↦ d * n) := mul_right_injective₀ hd0
  have hcoeff_mul : ∀ n : ℕ, PowerSeries.coeff (d * n) (PowerSeries.expand d hd0 g) =
      PowerSeries.coeff n g := fun n ↦ by
    rw [PowerSeries.coeff_expand]
    simp [hd0]
  have hcoeff_ndvd : ∀ m : ℕ, m ∉ Set.range (fun n : ℕ ↦ d * n) →
      PowerSeries.coeff m (PowerSeries.expand d hd0 g) = 0 := fun m hm ↦ by
    rw [PowerSeries.coeff_expand]
    split_ifs with hdvd
    · exfalso; obtain ⟨k, rfl⟩ := hdvd; exact hm ⟨k, rfl⟩
    · rfl
  have hnorm_sum : Summable fun m : ℕ ↦
      ‖PowerSeries.coeff m (PowerSeries.expand d hd0 g) * x ^ m‖ := by
    have hhs : HasSum ((fun m : ℕ ↦
        ‖PowerSeries.coeff m (PowerSeries.expand d hd0 g) * x ^ m‖) ∘ (fun n ↦ d * n))
        (∑' n : ℕ, ‖PowerSeries.coeff n g * (x ^ d) ^ n‖) := by
      convert hgd.hasSum using 1
      ext n
      simp only [Function.comp_apply, hcoeff_mul, pow_mul]
    exact ((Function.Injective.hasSum_iff hinj fun m hm ↦ by
      rw [hcoeff_ndvd m hm, zero_mul, norm_zero]).mp hhs).summable
  have hval : (∑' m : ℕ, PowerSeries.coeff m (PowerSeries.expand d hd0 g) * x ^ m) =
      ∑' n : ℕ, PowerSeries.coeff n g * (x ^ d) ^ n := by
    have hhs : HasSum ((fun m : ℕ ↦
        PowerSeries.coeff m (PowerSeries.expand d hd0 g) * x ^ m) ∘ (fun n ↦ d * n))
        (∑' n : ℕ, PowerSeries.coeff n g * (x ^ d) ^ n) := by
      convert hgd.of_norm.hasSum using 1
      ext n
      simp only [Function.comp_apply, hcoeff_mul, pow_mul]
    exact ((Function.Injective.hasSum_iff hinj fun m hm ↦ by
      rw [hcoeff_ndvd m hm, zero_mul]).mp hhs).tsum_eq
  exact ⟨hnorm_sum, hval⟩

/-- Analytic functional equation of a rank-one Mahler series on `(-1, 1)` at every point where the
denominators of `a` and `b` do not vanish. -/
theorem IsRankOneMahlerSeries.eval_eq {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (h : IsRankOneMahlerSeries d f a b) {x : ℝ} (hx : |x| < 1)
    (hconv : Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n‖)
    (ha_den : (a.denom.map (algebraMap ℚ ℝ)).eval x ≠ 0)
    (hb_den : (b.denom.map (algebraMap ℚ ℝ)).eval x ≠ 0) :
    (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * (x ^ d) ^ n) =
      ((a.num.map (algebraMap ℚ ℝ)).eval x / (a.denom.map (algebraMap ℚ ℝ)).eval x) *
        (∑' n : ℕ, ((PowerSeries.coeff n f : ℤ) : ℝ) * x ^ n) +
      (b.num.map (algebraMap ℚ ℝ)).eval x / (b.denom.map (algebraMap ℚ ℝ)).eval x := by
  have hd : 2 ≤ d := h.1
  have hd0 : d ≠ 0 := by omega
  let fR : ℝ⟦X⟧ := f.map (Int.castRingHom ℝ)
  have hfR_coeff : ∀ n : ℕ, PowerSeries.coeff n fR = ((PowerSeries.coeff n f : ℤ) : ℝ) := fun n ↦ by
    simp [fR]
  have hfR_conv : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n fR * x ^ n‖ := by
    simpa [hfR_coeff] using hconv
  have hcleared := congr_arg (PowerSeries.map (algebraMap ℚ ℝ)) (h.cleared_eq hd0)
  have hmap_f : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = fR := by
    ext n; simp [fR]
  have hmap_exp : (PowerSeries.expand d hd0 (f.map (Int.castRingHom ℚ))).map (algebraMap ℚ ℝ) =
      PowerSeries.expand d hd0 fR := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs <;> simp [fR]
  have hmap_poly : ∀ P : ℚ[X],
      ((P : ℚ⟦X⟧)).map (algebraMap ℚ ℝ) = ((P.map (algebraMap ℚ ℝ) : ℝ[X]) : ℝ⟦X⟧) := fun P ↦ by
    ext n; simp
  simp only [map_add, map_mul, hmap_f, hmap_exp, hmap_poly] at hcleared
  let Pdd : ℝ[X] := (a.denom * b.denom).map (algebraMap ℚ ℝ)
  let Pnd : ℝ[X] := (a.num * b.denom).map (algebraMap ℚ ℝ)
  let Pdn : ℝ[X] := (a.denom * b.num).map (algebraMap ℚ ℝ)
  obtain ⟨hs_exp, ht_exp⟩ := summable_and_tsum_expand_real hd fR hx hfR_conv
  obtain ⟨hs_dd, ht_dd⟩ := summable_and_tsum_poly_real Pdd x
  obtain ⟨hs_nd, ht_nd⟩ := summable_and_tsum_poly_real Pnd x
  obtain ⟨hs_dn, ht_dn⟩ := summable_and_tsum_poly_real Pdn x
  obtain ⟨_, ht_lhs⟩ := summable_and_tsum_mul_real _ _ x hs_dd hs_exp
  obtain ⟨hs_rhs1, ht_rhs1⟩ := summable_and_tsum_mul_real _ _ x hs_nd hfR_conv
  have htsum_eq :
      (∑' m : ℕ, PowerSeries.coeff m ((Pdd : ℝ⟦X⟧) * PowerSeries.expand d hd0 fR) * x ^ m) =
      (∑' m : ℕ, PowerSeries.coeff m ((Pnd : ℝ⟦X⟧) * fR) * x ^ m) +
      (∑' m : ℕ, PowerSeries.coeff m (Pdn : ℝ⟦X⟧) * x ^ m) := by
    rw [hcleared]
    have hadd : ∀ m : ℕ,
        PowerSeries.coeff m (((Pnd : ℝ⟦X⟧) * fR) + (Pdn : ℝ⟦X⟧)) * x ^ m =
        PowerSeries.coeff m ((Pnd : ℝ⟦X⟧) * fR) * x ^ m +
        PowerSeries.coeff m (Pdn : ℝ⟦X⟧) * x ^ m := fun m ↦ by
      rw [map_add, add_mul]
    rw [tsum_congr hadd, hs_rhs1.of_norm.tsum_add hs_dn.of_norm]
  rw [ht_lhs, ht_dd, ht_exp, ht_rhs1, ht_nd, ht_dn] at htsum_eq
  simp only [Pdd, Pnd, Pdn, Polynomial.map_mul, Polynomial.eval_mul, hfR_coeff] at htsum_eq
  field_simp [ha_den, hb_den]
  linarith

/-! ### Section 2: Nishioka's Function-Field Transcendence Theorem -/

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) f s

private lemma expand_fixed_eq_C {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) {w : K⟦X⟧}
    (hw : PowerSeries.expand d (by omega) w = w) :
    w = PowerSeries.C (PowerSeries.constantCoeff w) := by
  have hzero : ∀ n : ℕ, 1 ≤ n → PowerSeries.coeff n w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [← hw, PowerSeries.coeff_expand]
      split_ifs with hdvd
      · obtain ⟨k, rfl⟩ := hdvd
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hn
          · exact hpos
        have hklt : k < d * k := by nlinarith
        rw [Nat.mul_div_cancel_left k (by omega)]
        exact ih k hklt hk1
      · rfl
  ext n
  rcases n with _ | n
  · simp
  · rw [hzero (n + 1) (by omega), PowerSeries.coeff_C]
    simp

private lemma expand_rat_descent {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d) {g : K⟦X⟧}
    {p q : K[X]} (hq : q ≠ 0)
    (heq : (q : K⟦X⟧) * PowerSeries.expand d (by omega) g = (p : K⟦X⟧)) :
    ∃ u v : K[X], v ≠ 0 ∧ (v : K⟦X⟧) * g = (u : K⟦X⟧) := by
  have hd0 : d ≠ 0 := by omega
  let sec : ℕ → K[X] → K[X] := fun r P ↦
    ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (P.coeff (d * k + r))
  have hsec_coeff : ∀ (r : ℕ) (P : K[X]) (k : ℕ), (sec r P).coeff k = P.coeff (d * k + r) := by
    intro r P k
    simp only [sec, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · symm
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have : P.natDegree < k := by omega
        nlinarith
      · intro j hj
        have : j ≠ k := by
          have := Finset.mem_range.mp hj
          omega
        simp [this]
  have hmul_sec : ∀ (r : ℕ), r < d → (sec r q : K⟦X⟧) * g = (sec r p : K⟦X⟧) := by
    intro r hr
    ext k
    have hdk := congr_arg (PowerSeries.coeff (d * k + r)) heq
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul] at hdk
    rw [Polynomial.coeff_coe, hsec_coeff, PowerSeries.coeff_mul, ← hdk]
    symm
    have hsum_eq :
        ∑ ab ∈ Finset.antidiagonal (d * k + r),
            q.coeff ab.1 * PowerSeries.coeff ab.2 (PowerSeries.expand d hd0 g) =
          ∑ ab ∈ Finset.antidiagonal k,
            q.coeff (d * ab.1 + r) * PowerSeries.coeff ab.2 g := by
      let emb : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun ab ↦ (d * ab.1 + r, d * ab.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          simp only [Prod.mk.injEq] at h
          have ha : a₁ = a₂ := by
            have : d * a₁ = d * a₂ := by omega
            exact Nat.eq_of_mul_eq_mul_left (by omega) this
          have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (by omega) h.2
          exact Prod.ext ha hb⟩
      have hemb : ∀ ab : ℕ × ℕ, emb ab = (d * ab.1 + r, d * ab.2) := fun _ ↦ rfl
      have hsub : (Finset.antidiagonal k).map emb ⊆ Finset.antidiagonal (d * k + r) := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
        rw [Finset.mem_antidiagonal] at hab ⊢
        rw [hemb]
        calc
          d * a + r + d * b = d * (a + b) + r := by ring
          _ = d * k + r := by rw [hab]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun ab _ ↦ ?_
        rw [hemb, PowerSeries.coeff_expand]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      · intro ab hab hnot
        rw [PowerSeries.coeff_expand]
        split_ifs with hdvd
        · exfalso
          obtain ⟨b', hb'⟩ := hdvd
          have hsum := Finset.mem_antidiagonal.mp hab
          have hb'_le : b' ≤ k := by nlinarith
          apply hnot
          refine Finset.mem_map.mpr ⟨(k - b', b'), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
          rw [hemb]
          ext
          · dsimp only
            have h1 : d * (k - b') + d * b' = d * k := by
              rw [← mul_add, Nat.sub_add_cancel hb'_le]
            have h2 : ab.1 + d * b' = d * k + r := by rw [← hb']; exact hsum
            omega
          · exact hb'.symm
        · simp
    simpa [Polynomial.coeff_coe, hsec_coeff] using hsum_eq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.coeff m ≠ 0 := by
    by_contra! hall; exact hq (by ext m; simp [hall m])
  refine ⟨sec (m % d) p, sec (m % d) q, ?_, hmul_sec (m % d) (Nat.mod_lt m (by omega))⟩
  intro h0
  have hc := congr_arg (fun P : K[X] ↦ P.coeff (m / d)) h0
  rw [Polynomial.coeff_zero, hsec_coeff, Nat.div_add_mod] at hc
  exact hm hc

private lemma coeff_expand_eq_comp_X_pow {K : Type*} [CommRing K] {d : ℕ} (hd : d ≠ 0) (p : K[X]) :
    PowerSeries.expand d hd (p : K⟦X⟧) = ((p.comp (Polynomial.X ^ d) : K[X]) : K⟦X⟧) := by
  let f₁ : K[X] →ₐ[K] K⟦X⟧ :=
    (PowerSeries.expand d hd).comp (Polynomial.coeToPowerSeries.algHom K)
  let f₂ : K[X] →ₐ[K] K⟦X⟧ :=
    (Polynomial.coeToPowerSeries.algHom K).comp (Polynomial.aeval (Polynomial.X ^ d : K[X]))
  have h12 : f₁ = f₂ := Polynomial.algHom_ext <| by
    simp [f₁, f₂, PowerSeries.expand_X]
  have hp := AlgHom.congr_fun h12 p
  simpa [f₁, f₂, Polynomial.aeval_def, Polynomial.comp] using hp

private lemma rootMultiplicity_comp_X_pow {K : Type*} [Field K] [CharZero K] {d : ℕ} (hd : 1 ≤ d)
    {F : K[X]} (hF : F ≠ 0) {α : K} (hα : α ≠ 0) :
    (F.comp (Polynomial.X ^ d)).rootMultiplicity α = F.rootMultiplicity (α ^ d) := by
  set k := F.rootMultiplicity (α ^ d)
  obtain ⟨G, hFG, hG_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF (α ^ d)
  have hG_eval : G.eval (α ^ d) ≠ 0 := fun h ↦ hG_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hcomp : F.comp (Polynomial.X ^ d) =
      (Polynomial.X ^ d - Polynomial.C (α ^ d)) ^ k * G.comp (Polynomial.X ^ d) := by
    conv_lhs => rw [hFG]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
  have hfactor : Polynomial.X ^ d - Polynomial.C (α ^ d) =
      (Polynomial.X - Polynomial.C α) *
        (∑ i ∈ Finset.range d, Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ i) := by
    have hgeom : (Polynomial.X - Polynomial.C α) *
        (∑ i ∈ Finset.range d, Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ i) =
        Polynomial.X ^ d - Polynomial.C α ^ d := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range d,
          Polynomial.X * (Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range d, Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ i ∈ Finset.range d,
          Polynomial.C α * (Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ i) =
          ∑ i ∈ Finset.range d, Polynomial.C (α ^ (d - i)) * Polynomial.X ^ i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' : i < d := Finset.mem_range.mp hi
          rw [← mul_assoc, ← map_mul, ← pow_succ', show d - 1 - i + 1 = d - i by omega]
      rw [h1, h2]
      have hshift := Finset.sum_range_succ'
        (fun i ↦ Polynomial.C (α ^ (d - i)) * Polynomial.X ^ i) (d - 1)
      have hshift2 := Finset.sum_range_succ
        (fun i ↦ Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ (i + 1)) (d - 1)
      rw [Nat.sub_add_cancel hd] at hshift hshift2
      rw [hshift, hshift2]
      have hsum_eq : ∑ i ∈ Finset.range (d - 1),
          Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ (i + 1) =
          ∑ i ∈ Finset.range (d - 1),
          Polynomial.C (α ^ (d - (i + 1))) * Polynomial.X ^ (i + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 3; omega
      rw [hsum_eq, Nat.sub_self, pow_zero, map_one, one_mul, Nat.sub_zero,
        pow_zero, mul_one, map_pow]
      ring
    rw [map_pow]
    exact hgeom.symm
  set Q : K[X] := ∑ i ∈ Finset.range d, Polynomial.C (α ^ (d - 1 - i)) * Polynomial.X ^ i
  have hQ_eval : Q.eval α ≠ 0 := by
    have hev : Q.eval α = (d : K) * α ^ (d - 1) := by
      rw [show Q.eval α = Polynomial.evalRingHom α Q from rfl, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hterm : ∀ i ∈ Finset.range d, α ^ (d - 1 - i) * α ^ i = α ^ (d - 1) := fun i hi ↦ by
        rw [← pow_add, Nat.sub_add_cancel (by have := Finset.mem_range.mp hi; omega)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hev]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hα)
  have hcomp2 : F.comp (Polynomial.X ^ d) =
      (Polynomial.X - Polynomial.C α) ^ k * (Q ^ k * G.comp (Polynomial.X ^ d)) := by
    rw [hcomp, hfactor, mul_pow, mul_assoc]
  have hR_eval : (Q ^ k * G.comp (Polynomial.X ^ d)).eval α ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact mul_ne_zero (pow_ne_zero k hQ_eval) hG_eval
  have hFcomp_ne : F.comp (Polynomial.X ^ d) ≠ 0 := by
    rw [hcomp2]
    refine mul_ne_zero (pow_ne_zero k (Polynomial.X_sub_C_ne_zero α)) ?_
    intro h0
    rw [h0, Polynomial.eval_zero] at hR_eval
    exact hR_eval rfl
  rw [hcomp2, Polynomial.rootMultiplicity_mul (by rwa [← hcomp2]),
    Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun h ↦ absurd h hR_eval), add_zero]

private lemma poly_eq_pow_of_dvd_rootMultiplicity {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (hm : 1 ≤ m) {P : K[X]}
    (hdvd : ∀ α : K, m ∣ P.rootMultiplicity α) : ∃ U : K[X], P = U ^ m := by
  classical
  have hfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hprod_finset : (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      ∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a) := by
    rw [Finset.prod_multiset_map_count]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [Polynomial.count_roots]
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff (by omega : 0 < m)
  refine ⟨Polynomial.C c * ∏ a ∈ P.roots.toFinset,
      (Polynomial.X - Polynomial.C a) ^ (P.rootMultiplicity a / m), ?_⟩
  conv_lhs => rw [hfac, hprod_finset]
  rw [mul_pow, ← map_pow, hc]
  congr 1
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← pow_mul, Nat.div_mul_cancel (hdvd a)]

private lemma order_coe_poly_eq_rootMultiplicity_zero {K : Type*} [Field K] {P : K[X]}
    (hP : P ≠ 0) :
    PowerSeries.order (P : K⟦X⟧) = (P.rootMultiplicity 0 : ℕ∞) := by
  rw [PowerSeries.order_eq_nat]
  have h0 : P.coeff (P.rootMultiplicity 0) ≠ 0 ∧ ∀ i < P.rootMultiplicity 0, P.coeff i = 0 := by
    obtain ⟨G, hPG, hG_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
    simp only [map_zero, sub_zero] at hPG hG_ndvd
    have hG0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG_ndvd (Polynomial.X_dvd_iff.mpr h0)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have h1 := congr_arg (fun Q : K[X] ↦ Q.coeff (P.rootMultiplicity 0)) hPG
      rw [Polynomial.coeff_X_pow_mul'] at h1
      simp only [le_refl, ↓reduceIte, Nat.sub_self] at h1
      rw [h1]
      exact hG0
    · have h1 := congr_arg (fun Q : K[X] ↦ Q.coeff i) hPG
      rw [Polynomial.coeff_X_pow_mul'] at h1
      simpa [not_le.mpr hi] using h1
  simpa only [Polynomial.coeff_coe] using h0

private lemma rootMultiplicity_pow {K : Type*} [Field K] {P : K[X]} (hP : P ≠ 0) (α : K) :
    ∀ n : ℕ, (P ^ n).rootMultiplicity α = n * P.rootMultiplicity α
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP),
      rootMultiplicity_pow hP α n, add_mul, one_mul]

private lemma exists_rat_of_alg_over_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {d : ℕ} (hd : 2 ≤ d) {f : K⟦X⟧} {D N M : K[X]} (hD : D ≠ 0)
    (heq : (D : K⟦X⟧) * PowerSeries.expand d (by omega) f = (N : K⟦X⟧) * f + (M : K⟦X⟧))
    (halg : IsAlgebraic K[X] f) :
    ∃ u v : K[X], v ≠ 0 ∧ (v : K⟦X⟧) * f = (u : K⟦X⟧) := by
  classical
  have hd0 : d ≠ 0 := by omega
  let L := FractionRing K⟦X⟧
  let ιPS : K⟦X⟧ →+* L := algebraMap K⟦X⟧ L
  have hιPS_inj : Function.Injective ιPS := IsFractionRing.injective K⟦X⟧ L
  let ιP : K[X] →+* L := ιPS.comp Polynomial.coeToPowerSeries.ringHom
  have hιP_inj : Function.Injective ιP := hιPS_inj.comp (poly_coe_powerSeries_injective K)
  let ιR : RatFunc K →+* L := IsFractionRing.lift hιP_inj
  have hιR_inj : Function.Injective ιR := ιR.injective
  have hιR_alg : ∀ p : K[X], ιR (algebraMap K[X] (RatFunc K) p) = ιPS (p : K⟦X⟧) := fun p ↦ by
    simp [ιR, ιP, IsFractionRing.lift_algebraMap]
  -- Lift expand to L and RatFunc K
  have hexp_inj : Function.Injective (PowerSeries.expand d hd0 : K⟦X⟧ →ₐ[K] K⟦X⟧) := by
    intro g₁ g₂ hg
    ext n
    have h := congr_arg (PowerSeries.coeff (d * n)) hg
    simpa [PowerSeries.coeff_expand, hd0] using h
  let σL : L →+* L :=
    IsFractionRing.lift (g := ιPS.comp (PowerSeries.expand d hd0).toRingHom)
      (hιPS_inj.comp hexp_inj)
  have hσL_ps : ∀ g : K⟦X⟧, σL (ιPS g) = ιPS (PowerSeries.expand d hd0 g) := fun g ↦ by
    simp [σL, ιPS, IsFractionRing.lift_algebraMap]
  let compXd : K[X] →+* K[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ d)
  have hcompXd_apply : ∀ p : K[X], compXd p = p.comp (Polynomial.X ^ d) := fun p ↦ rfl
  have hcompXd_inj : Function.Injective compXd := fun p q hpq ↦ by
    apply poly_coe_powerSeries_injective K
    apply hexp_inj
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      coeff_expand_eq_comp_X_pow hd0 p, coeff_expand_eq_comp_X_pow hd0 q]
    exact congr_arg (Polynomial.coeToPowerSeries.ringHom (R := K)) hpq
  let σR : RatFunc K →+* RatFunc K :=
    IsFractionRing.lift (g := (algebraMap K[X] (RatFunc K)).comp compXd)
      ((IsFractionRing.injective K[X] (RatFunc K)).comp hcompXd_inj)
  have hσR_poly : ∀ p : K[X],
      σR (algebraMap K[X] (RatFunc K) p) =
        algebraMap K[X] (RatFunc K) (p.comp (Polynomial.X ^ d)) :=
    fun p ↦ by simp [σR, IsFractionRing.lift_algebraMap, hcompXd_apply]
  have hσL_R : ∀ r : RatFunc K, σL (ιR r) = ιR (σR r) := by
    have hhom : σL.comp ιR = ιR.comp σR := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, hιR_alg, hσL_ps, hσR_poly,
        coeff_expand_eq_comp_X_pow hd0 p]
    exact fun r ↦ RingHom.congr_fun hhom r
  -- Fixed field of σL is K
  have hfixed : ∀ y : L, σL y = y → ∃ c : K, y = ιR (RatFunc.C c) := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    · obtain ⟨u, v, hv0, rfl⟩ := IsFractionRing.div_surjective (A := K⟦X⟧) y
      have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv0
      have hu0 : u ≠ 0 := by
        intro h0; apply hy0; simp [h0]
      have hmul_eq : PowerSeries.expand d hd0 u * v = u * PowerSeries.expand d hd0 v := by
        apply hιPS_inj
        have h1 : ιPS (PowerSeries.expand d hd0 u) / ιPS (PowerSeries.expand d hd0 v) =
            ιPS u / ιPS v := by
          simpa [ιPS, map_div₀, hσL_ps] using hy
        have hvL : ιPS v ≠ 0 := (map_ne_zero_iff ιPS hιPS_inj).mpr hv_ne
        have hveL : ιPS (PowerSeries.expand d hd0 v) ≠ 0 :=
          (map_ne_zero_iff ιPS hιPS_inj).mpr (fun h0 ↦ hv_ne (hexp_inj (by simpa using h0)))
        rw [map_mul, map_mul]
        exact (div_eq_div_iff hveL hvL).mp h1
      -- Factor out powers of X via PowerSeries.order
      have hu_ord : u.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hu0
      have hv_ord : v.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hv_ne
      set a := u.order.toNat
      set b := v.order.toNat
      have ha_eq : u.order = (a : ℕ∞) := (ENat.natCast_toNat hu_ord).symm
      have hb_eq : v.order = (b : ℕ∞) := (ENat.natCast_toNat hv_ord).symm
      set u₀ := u.divXPowOrder
      set v₀ := v.divXPowOrder
      have hu_fac : u = PowerSeries.X ^ a * u₀ :=
        (PowerSeries.X_pow_order_mul_divXPowOrder (f := u)).symm
      have hv_fac : v = PowerSeries.X ^ b * v₀ :=
        (PowerSeries.X_pow_order_mul_divXPowOrder (f := v)).symm
      have hu₀_cc : PowerSeries.constantCoeff u₀ ≠ 0 := by
        rw [PowerSeries.constantCoeff_divXPowOrder]; exact PowerSeries.coeff_order hu0
      have hv₀_cc : PowerSeries.constantCoeff v₀ ≠ 0 := by
        rw [PowerSeries.constantCoeff_divXPowOrder]; exact PowerSeries.coeff_order hv_ne
      have hord_exp : ∀ g : K⟦X⟧, g ≠ 0 →
          PowerSeries.order (PowerSeries.expand d hd0 g) = d * g.order := by
        intro g hg
        set n := g.order.toNat
        have hn : g.order = (n : ℕ∞) :=
          (ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hg)).symm
        rw [hn, show (d : ℕ∞) * (n : ℕ∞) = ((d * n : ℕ) : ℕ∞) by norm_cast,
          PowerSeries.order_eq_nat]
        have hgn := (PowerSeries.order_eq_nat).mp hn
        refine ⟨?_, fun i hi ↦ ?_⟩
        · rw [PowerSeries.coeff_expand]; simp [hd0, hgn.1]
        · rw [PowerSeries.coeff_expand]
          split_ifs with hdvd
          · obtain ⟨k, rfl⟩ := hdvd
            rw [Nat.mul_div_cancel_left k (by omega)]
            exact hgn.2 k (by nlinarith)
          · rfl
      have hord_eq : (d * a + b : ℕ) = a + d * b := by
        have h1 := congr_arg PowerSeries.order hmul_eq
        rw [PowerSeries.order_mul, PowerSeries.order_mul, hord_exp u hu0, hord_exp v hv_ne,
          ha_eq, hb_eq] at h1
        exact_mod_cast h1
      have hab : a = b := by nlinarith
      rw [← hab] at hv_fac
      have hmul0 : PowerSeries.expand d hd0 u₀ * v₀ = u₀ * PowerSeries.expand d hd0 v₀ := by
        have hXne : (PowerSeries.X : K⟦X⟧) ^ (d * a + a) ≠ 0 :=
          pow_ne_zero _ PowerSeries.X_ne_zero
        apply mul_left_cancel₀ hXne
        have hrew : PowerSeries.expand d hd0 u =
            PowerSeries.X ^ (d * a) * PowerSeries.expand d hd0 u₀ := by
          conv_lhs => rw [hu_fac]
          rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
        have hrewv : PowerSeries.expand d hd0 v =
            PowerSeries.X ^ (d * a) * PowerSeries.expand d hd0 v₀ := by
          conv_lhs => rw [hv_fac]
          rw [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
        have hcalc : (PowerSeries.X : K⟦X⟧) ^ (d * a + a) *
            (PowerSeries.expand d hd0 u₀ * v₀) = PowerSeries.expand d hd0 u * v := by
          rw [hrew, hv_fac, pow_add]; ring
        have hcalc2 : (PowerSeries.X : K⟦X⟧) ^ (d * a + a) *
            (u₀ * PowerSeries.expand d hd0 v₀) = u * PowerSeries.expand d hd0 v := by
          rw [hu_fac, hrewv, pow_add]; ring
        rw [hcalc, hcalc2, hmul_eq]
      have hv₀_unit : IsUnit v₀ :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hv₀_cc)
      obtain ⟨v₀_inv, hv₀_inv⟩ := hv₀_unit.exists_right_inv
      let w := u₀ * v₀_inv
      have hw_fix : PowerSeries.expand d hd0 w = w := by
        have hv₀e_unit : IsUnit (PowerSeries.expand d hd0 v₀) := hv₀_unit.map _
        apply hv₀e_unit.mul_right_cancel
        have h1 : PowerSeries.expand d hd0 w * PowerSeries.expand d hd0 v₀ =
            PowerSeries.expand d hd0 u₀ := by
          rw [← map_mul, show w * v₀ = u₀ by
            dsimp [w]; rw [mul_assoc, mul_comm v₀_inv v₀, hv₀_inv, mul_one]]
        rw [h1]
        apply hv₀_unit.mul_right_cancel
        rw [hmul0]
        dsimp [w]
        calc
          u₀ * PowerSeries.expand d hd0 v₀
              = u₀ * (v₀ * v₀_inv) * PowerSeries.expand d hd0 v₀ := by rw [hv₀_inv, mul_one]
          _ = u₀ * v₀_inv * PowerSeries.expand d hd0 v₀ * v₀ := by ring
      have hw_C := expand_fixed_eq_C hd hw_fix
      refine ⟨PowerSeries.constantCoeff w, ?_⟩
      have hX_ne : ιPS ((PowerSeries.X : K⟦X⟧) ^ a) ≠ 0 :=
        (map_ne_zero_iff ιPS hιPS_inj).mpr (pow_ne_zero a PowerSeries.X_ne_zero)
      have hv₀_ne : ιPS v₀ ≠ 0 :=
        (map_ne_zero_iff ιPS hιPS_inj).mpr hv₀_unit.ne_zero
      have hRC : ιR (RatFunc.C (PowerSeries.constantCoeff w)) =
          ιPS (PowerSeries.C (PowerSeries.constantCoeff w)) := by
        rw [← RatFunc.algebraMap_C, hιR_alg, Polynomial.coe_C]
      rw [hRC, ← hw_C, hu_fac, hv_fac, map_mul, map_mul, mul_div_mul_left _ _ hX_ne,
        div_eq_iff hv₀_ne, ← map_mul]
      congr 1
      dsimp [w]
      rw [mul_assoc, mul_comm v₀_inv v₀, hv₀_inv, mul_one]
  -- Helper: reducing x ∈ Set.range ιR to rationality in K⟦X⟧
  have hrational_of_mem_range : ιPS f ∈ Set.range ιR →
      ∃ u v : K[X], v ≠ 0 ∧ (v : K⟦X⟧) * f = (u : K⟦X⟧) := by
    rintro ⟨r, hr⟩
    refine ⟨r.num, r.denom, RatFunc.denom_ne_zero r, ?_⟩
    apply hιPS_inj
    rw [map_mul, ← hr, ← hιR_alg, ← map_mul, ← hιR_alg]
    congr 1
    conv_lhs => rhs; rw [← RatFunc.num_div_denom r]
    exact mul_div_cancel₀ _
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (RatFunc.denom_ne_zero r))
  -- Set up RatFunc K-algebra structure on L
  let _ : Algebra (RatFunc K) L := ιR.toAlgebra
  have halg_map_R : algebraMap (RatFunc K) L = ιR := rfl
  let x : L := ιPS f
  let a₀ : RatFunc K := algebraMap K[X] (RatFunc K) N / algebraMap K[X] (RatFunc K) D
  let b₀ : RatFunc K := algebraMap K[X] (RatFunc K) M / algebraMap K[X] (RatFunc K) D
  have hfunc : σL x = ιR a₀ * x + ιR b₀ := by
    have hD_L : ιPS (D : K⟦X⟧) ≠ 0 :=
      (map_ne_zero_iff ιPS hιPS_inj).mpr fun h0 ↦ hD <|
        poly_coe_powerSeries_injective K (by simpa using h0)
    have h1 := congr_arg ιPS heq
    simp only [map_mul, map_add, ← hσL_ps] at h1
    apply mul_left_cancel₀ hD_L
    rw [h1, mul_add, ← mul_assoc, show ιPS (D : K⟦X⟧) * ιR a₀ = ιPS (N : K⟦X⟧) by
      dsimp [a₀]; rw [map_div₀, hιR_alg, hιR_alg, mul_div_cancel₀ _ hD_L],
      show ιPS (D : K⟦X⟧) * ιR b₀ = ιPS (M : K⟦X⟧) by
      dsimp [b₀]; rw [map_div₀, hιR_alg, hιR_alg, mul_div_cancel₀ _ hD_L]]
  -- If a₀ = 0, use mod-d descent directly
  by_cases ha₀ : a₀ = 0
  · rw [ha₀, map_zero, zero_mul, zero_add] at hfunc
    have hcleared_b : (b₀.denom : K⟦X⟧) * PowerSeries.expand d hd0 f = (b₀.num : K⟦X⟧) := by
      apply hιPS_inj
      rw [map_mul, ← hσL_ps, hfunc, ← hιR_alg, ← map_mul, ← hιR_alg]
      congr 1
      conv_lhs => rhs; rw [← RatFunc.num_div_denom b₀]
      exact mul_div_cancel₀ _
        ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
          (RatFunc.denom_ne_zero b₀))
    exact expand_rat_descent hd (RatFunc.denom_ne_zero b₀) hcleared_b
  -- x is algebraic over RatFunc K
  have hx_alg : IsAlgebraic (RatFunc K) x := by
    obtain ⟨Q, hQ_ne, hQ_eval⟩ := halg
    let Q' : Polynomial (RatFunc K) := Q.map (algebraMap K[X] (RatFunc K))
    refine ⟨Q', ?_, ?_⟩
    · intro h0
      apply hQ_ne
      exact Polynomial.map_injective _ (IsFractionRing.injective K[X] (RatFunc K))
        (by simpa [Q'] using h0)
    · have hcomp : Polynomial.aeval x Q' = ιPS (Polynomial.aeval f Q) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
          Polynomial.hom_eval₂]
        congr 1
        apply RingHom.ext
        intro p
        simp only [RingHom.comp_apply, halg_map_R, hιR_alg]
        rfl
      rw [hcomp, hQ_eval, map_zero]
  have hx_int : IsIntegral (RatFunc K) x := hx_alg.isIntegral
  set P := minpoly (RatFunc K) x
  set m := P.natDegree
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_irred : Irreducible P := minpoly.irreducible hx_int
  have hm_pos : 1 ≤ m := minpoly.natDegree_pos hx_int
  -- If m = 1, x ∈ RatFunc K immediately
  by_cases hm1 : m = 1
  · apply hrational_of_mem_range
    refine ⟨-P.coeff 0, ?_⟩
    have hP_lin : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
      ext i
      rcases i with _ | _ | i
      · simp
      · rw [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero,
          show (0 + 1 : ℕ) = m by omega]
        exact hP_monic.coeff_natDegree
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : m < i + 2),
          Polynomial.coeff_add, Polynomial.coeff_X_of_ne_one (by omega),
          Polynomial.coeff_C_of_ne_zero (by omega), add_zero]
    have h0 : Polynomial.aeval x P = 0 := minpoly.aeval (RatFunc K) x
    rw [hP_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, halg_map_R] at h0
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  -- Now m ≥ 2: derive a contradiction!
  exfalso
  have hm2 : 2 ≤ m := by omega
  have hm_ne_R : (m : RatFunc K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let shift : RatFunc K := P.coeff (m - 1) / (m : RatFunc K)
  let x₁ : L := x + ιR shift
  let P₁ : Polynomial (RatFunc K) := P.comp (Polynomial.X - Polynomial.C shift)
  have hP₁_monic : P₁.Monic := hP_monic.comp (Polynomial.monic_X_sub_C shift) (by simp)
  have hP₁_deg : P₁.natDegree = m := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  have hP₁_eval : Polynomial.aeval x₁ P₁ = 0 := by
    rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, halg_map_R]
    simp only [x₁, add_sub_cancel_right]
    exact minpoly.aeval (RatFunc K) x
  have hP₁_min : P₁ = minpoly (RatFunc K) x₁ := by
    refine minpoly.unique (RatFunc K) x₁ hP₁_monic hP₁_eval fun q hq_monic hq ↦ ?_
    have hq_x : Polynomial.aeval x (q.comp (Polynomial.X + Polynomial.C shift)) = 0 := by
      rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, halg_map_R]
      exact hq
    obtain ⟨s, hs⟩ := minpoly.dvd (RatFunc K) x hq_x
    have hdvd : P₁ ∣ q := by
      refine ⟨s.comp (Polynomial.X - Polynomial.C shift), ?_⟩
      have hcomp := congr_arg (fun T ↦ T.comp (Polynomial.X - Polynomial.C shift)) hs
      simp only [Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.add_comp,
        Polynomial.X_comp, Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X] at hcomp
      exact hcomp
    exact Polynomial.degree_le_of_dvd hdvd hq_monic.ne_zero
  have hP₁_irred : Irreducible P₁ := by
    rw [hP₁_min]
    exact minpoly.irreducible (hx_int.add isIntegral_algebraMap)
  -- Helper for coefficient of X^(m-1) in R.comp (C u * X + C v)
  have hcoeff_lin_comp : ∀ (R : Polynomial (RatFunc K)) (u v : RatFunc K),
      R.Monic → R.natDegree = m →
      (R.comp (Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff (m - 1) =
        R.coeff (m - 1) * u ^ (m - 1) + (m : RatFunc K) * u ^ (m - 1) * v := by
    intro R u v hRm hRdeg
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow R]
    rw [Polynomial.sum_comp, poly_finset_sum_coeff]
    have hsplit : Finset.range (R.natDegree + 1) =
        insert m (insert (m - 1) (Finset.range (m - 1))) := by
      rw [hRdeg, Finset.range_add_one, show m = (m - 1) + 1 by omega, Finset.range_add_one]
      simp [Finset.insert_comm]
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hlow : ∑ j ∈ Finset.range (m - 1),
        ((Polynomial.C (R.coeff j) * Polynomial.X ^ j).comp
          (Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff (m - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < m - 1 := Finset.mem_range.mp hj
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
      rw [Polynomial.coeff_C_mul]
      have hdeg_le : ((Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j).natDegree ≤ j := by
        refine (Polynomial.natDegree_pow_le).trans ?_
        have hlin : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
          exact (Polynomial.natDegree_mul_le).trans (by simp)
        exact Nat.mul_le_mul_left j hlin |>.trans (by simp)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le hjlt), mul_zero]
    rw [hlow, add_zero]
    have hlin_pow : ∀ k : ℕ, (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : RatFunc K) * u ^ i * v ^ (k - i)) *
            Polynomial.X ^ i := fun k ↦ by
      rw [add_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← map_pow, ← map_pow, map_mul, map_mul, map_natCast]
      ring
    have hterm_m1 : ((Polynomial.C (R.coeff (m - 1)) * Polynomial.X ^ (m - 1)).comp
        (Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff (m - 1) =
        R.coeff (m - 1) * u ^ (m - 1) := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, hlin_pow, poly_finset_sum_coeff, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (m - 1)]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    have hterm_m : ((Polynomial.C (R.coeff m) * Polynomial.X ^ m).comp
        (Polynomial.C u * Polynomial.X + Polynomial.C v)).coeff (m - 1) =
        (m : RatFunc K) * u ^ (m - 1) * v := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, hlin_pow, poly_finset_sum_coeff, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (m - 1)]
      · have hRm_coeff : R.coeff m = 1 := by rw [← hRdeg]; exact hRm.coeff_natDegree
        have hchoose : Nat.choose m (m - 1) = m := by
          rw [← Nat.choose_symm (by omega : m - 1 ≤ m),
            show m - (m - 1) = 1 by omega, Nat.choose_one_right]
        simp only [↓reduceIte, mul_one, hRm_coeff, one_mul, hchoose,
          show m - (m - 1) = 1 by omega, pow_one]
      · intro i _ hi; simp [Ne.symm hi]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hterm_m, hterm_m1]; ring
  have hP₁_sub : P₁.coeff (m - 1) = 0 := by
    have h := hcoeff_lin_comp P 1 (-shift) hP_monic rfl
    have hrew : Polynomial.C (1 : RatFunc K) * Polynomial.X + Polynomial.C (-shift) =
        Polynomial.X - Polynomial.C shift := by simp [sub_eq_add_neg]
    rw [hrew] at h
    rw [h]
    dsimp [shift]
    field_simp [hm_ne_R]
    ring
  -- Functional equation for x₁ and comparison of Q with P₁
  let b₁ : RatFunc K := b₀ + σR shift - a₀ * shift
  have hfunc₁ : σL x₁ = ιR a₀ * x₁ + ιR b₁ := by
    dsimp [x₁, b₁]
    rw [map_add, hfunc, hσL_R]
    simp only [map_add, map_sub, map_mul]
    ring
  let Q : Polynomial (RatFunc K) :=
    Polynomial.C (a₀⁻¹ ^ m) *
      (P₁.map σR).comp (Polynomial.C a₀ * Polynomial.X + Polynomial.C b₁)
  have hP₁σ_monic : (P₁.map σR).Monic := hP₁_monic.map σR
  have hP₁σ_deg : (P₁.map σR).natDegree = m := by
    rw [hP₁_monic.natDegree_map, hP₁_deg]
  have hlin_deg : (Polynomial.C a₀ * Polynomial.X + Polynomial.C b₁).natDegree = 1 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha₀]
  have hlin_lc : (Polynomial.C a₀ * Polynomial.X + Polynomial.C b₁).leadingCoeff = a₀ := by
    rw [Polynomial.leadingCoeff, hlin_deg, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]; simp
  have hQ_monic : Q.Monic := by
    have hcomp_lc : ((P₁.map σR).comp (Polynomial.C a₀ * Polynomial.X +
      Polynomial.C b₁)).leadingCoeff
        = a₀ ^ m := by
      rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega), hP₁σ_monic.leadingCoeff,
        hP₁σ_deg, hlin_lc, one_mul]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero m ha₀)]
  have hQ_eval : Polynomial.aeval x₁ Q = 0 := by
    dsimp [Q]
    simp only [map_mul, Polynomial.aeval_comp, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
      halg_map_R, ← hfunc₁]
    have hev : Polynomial.aeval (σL x₁) (P₁.map σR) = σL (Polynomial.aeval x₁ P₁) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext r
      exact (hσL_R r).symm
    rw [hev, hP₁_eval, map_zero, mul_zero]
  have hQ_deg : Q.natDegree = m := by
    have ha_inv_ne : a₀⁻¹ ^ m ≠ 0 := pow_ne_zero m (inv_ne_zero ha₀)
    dsimp [Q]
    rw [Polynomial.natDegree_C_mul ha_inv_ne, Polynomial.natDegree_comp, hP₁σ_deg, hlin_deg,
      mul_one]
  have hQ_eq : Q = P₁ := by
    have hdvd : P₁ ∣ Q := by rw [hP₁_min]; exact minpoly.dvd (RatFunc K) x₁ hQ_eval
    obtain ⟨s, hs⟩ := hdvd
    have hs_ne : s ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hs, h0, mul_zero])
    have hs_deg : s.natDegree = 0 := by
      have h := congr_arg Polynomial.natDegree hs
      rw [hQ_deg, Polynomial.natDegree_mul hP₁_monic.ne_zero hs_ne, hP₁_deg] at h
      omega
    have hs_lc : s.leadingCoeff = 1 := by
      have h := congr_arg Polynomial.leadingCoeff hs
      rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP₁_monic.leadingCoeff, one_mul] at h
      exact h.symm
    have hs1 : s = 1 := by
      rw [Polynomial.leadingCoeff, hs_deg] at hs_lc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hs_deg, hs_lc, map_one]
    rw [hs, hs1, mul_one]
  -- Comparing coeff (m - 1) forces b₁ = 0
  have hb₁ : b₁ = 0 := by
    have hc := congr_arg (fun T : Polynomial (RatFunc K) ↦ T.coeff (m - 1)) hQ_eq
    rw [hP₁_sub] at hc
    dsimp [Q] at hc
    rw [Polynomial.coeff_C_mul, hcoeff_lin_comp (P₁.map σR) a₀ b₁ hP₁σ_monic hP₁σ_deg,
      Polynomial.coeff_map, hP₁_sub, map_zero, zero_mul, zero_add] at hc
    have hprod_ne : a₀⁻¹ ^ m * ((m : RatFunc K) * a₀ ^ (m - 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero m (inv_ne_zero ha₀)) (mul_ne_zero hm_ne_R (pow_ne_zero _ ha₀))
    rw [← mul_assoc] at hc
    exact (mul_eq_zero.mp hc).resolve_left hprod_ne
  -- Comparing coeff 0 gives σR c₀ = a₀ ^ m * c₀
  set c₀ := P₁.coeff 0
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc₀
    have hXdvd : Polynomial.X ∣ P₁ := Polynomial.X_dvd_iff.mpr hc₀
    obtain ⟨s, hs⟩ := hXdvd
    rcases hP₁_irred.isUnit_or_isUnit hs with hXu | hsu
    · exact Polynomial.not_isUnit_X hXu
    · have hsdeg : s.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hsu
      have hdeg := congr_arg Polynomial.natDegree hs
      rw [hP₁_deg, Polynomial.natDegree_mul Polynomial.X_ne_zero hsu.ne_zero,
        Polynomial.natDegree_X, hsdeg, add_zero] at hdeg
      omega
  have hσc₀ : σR c₀ = a₀ ^ m * c₀ := by
    have hc := congr_arg (fun T : Polynomial (RatFunc K) ↦ T.coeff 0) hQ_eq
    dsimp [Q] at hc
    rw [hb₁, Polynomial.C_0, add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, mul_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hc
    have h1 := congr_arg (fun z ↦ a₀ ^ m * z) hc
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha₀, one_pow, one_mul] at h1
    exact h1
  -- Fixed field gives x₁ ^ m = ιR r₀
  have hσx₁ : σL x₁ = ιR a₀ * x₁ := by rw [hfunc₁, hb₁, map_zero, add_zero]
  have hfix_ratio : σL (x₁ ^ m / ιR c₀) = x₁ ^ m / ιR c₀ := by
    rw [map_div₀, map_pow, hσx₁, mul_pow, hσL_R, hσc₀, map_mul, map_pow,
      mul_div_mul_left _ _ (pow_ne_zero m ((map_ne_zero_iff ιR hιR_inj).mpr ha₀))]
  obtain ⟨c_fix, hc_fix⟩ := hfixed (x₁ ^ m / ιR c₀) hfix_ratio
  let r₀ : RatFunc K := RatFunc.C c_fix * c₀
  have hx₁_pow : x₁ ^ m = ιR r₀ := by
    have hc₀L : ιR c₀ ≠ 0 := (map_ne_zero_iff ιR hιR_inj).mpr hc₀_ne
    rw [div_eq_iff hc₀L] at hc_fix
    simpa [r₀, map_mul] using hc_fix
  have hx₁_ne : x₁ ≠ 0 := by
    intro hx0
    have h0 := hP₁_eval
    rw [hx0, Polynomial.aeval_def, Polynomial.eval₂_at_zero, halg_map_R] at h0
    exact hc₀_ne (hιR_inj (by simpa [c₀] using h0))
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0; apply pow_ne_zero m hx₁_ne; rw [hx₁_pow, h0, map_zero]
  -- Prove m ∣ rootMultiplicity α A and m ∣ rootMultiplicity α B for r₀ = A / B
  set A := r₀.num
  set B := r₀.denom
  have hA_ne : A ≠ 0 := RatFunc.num_ne_zero hr₀_ne
  have hB_ne : B ≠ 0 := RatFunc.denom_ne_zero r₀
  let w : K → ℤ := fun α ↦ (A.rootMultiplicity α : ℤ) - (B.rootMultiplicity α : ℤ)
  have hw_dvd : ∀ α : K, (m : ℤ) ∣ w α := by
    intro α
    by_cases hα0 : α = 0
    · subst hα0
      -- Use PowerSeries.order on (B : K⟦X⟧) * u ^ m = (A : K⟦X⟧) * v ^ m
      let v : K[X] := shift.denom
      let u : K⟦X⟧ := (v : K⟦X⟧) * f + (shift.num : K⟦X⟧)
      have hv_ne : v ≠ 0 := RatFunc.denom_ne_zero shift
      have hx₁_uv : x₁ = ιPS u / ιPS (v : K⟦X⟧) := by
        have hvL : ιPS (v : K⟦X⟧) ≠ 0 :=
          (map_ne_zero_iff ιPS hιPS_inj).mpr fun h0 ↦ hv_ne <|
            poly_coe_powerSeries_injective K (by simpa using h0)
        rw [eq_div_iff hvL]
        dsimp [x₁, u, x]
        rw [add_mul, map_add, map_mul, mul_comm (ιPS (v : K⟦X⟧)) (ιPS f)]
        congr 1
        rw [← hιR_alg, ← map_mul, ← hιR_alg]
        congr 1
        dsimp [v]
        conv_lhs => lhs; rw [← RatFunc.num_div_denom shift]
        exact div_mul_cancel₀ _
          ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hv_ne)
      have hu_ne : u ≠ 0 := fun h0 ↦ hx₁_ne (by rw [hx₁_uv, h0, map_zero, zero_div])
      have hps_eq : (B : K⟦X⟧) * u ^ m = (A : K⟦X⟧) * (v : K⟦X⟧) ^ m := by
        apply hιPS_inj
        have hvL : ιPS (v : K⟦X⟧) ^ m ≠ 0 := pow_ne_zero m <|
          (map_ne_zero_iff ιPS hιPS_inj).mpr fun h0 ↦ hv_ne <|
            poly_coe_powerSeries_injective K (by simpa using h0)
        have hBL : ιPS (B : K⟦X⟧) ≠ 0 :=
          (map_ne_zero_iff ιPS hιPS_inj).mpr fun h0 ↦ hB_ne <|
            poly_coe_powerSeries_injective K (by simpa using h0)
        have h1 : ιPS u ^ m / ιPS (v : K⟦X⟧) ^ m = ιPS (A : K⟦X⟧) / ιPS (B : K⟦X⟧) := by
          rw [← div_pow, ← hx₁_uv, hx₁_pow, ← RatFunc.num_div_denom r₀, map_div₀, hιR_alg, hιR_alg]
        rw [map_mul, map_mul, map_pow, map_pow, mul_comm (ιPS (B : K⟦X⟧))]
        exact (div_eq_div_iff hvL hBL).mp h1
      have hord := congr_arg PowerSeries.order hps_eq
      rw [PowerSeries.order_mul, PowerSeries.order_mul, PowerSeries.order_pow,
        PowerSeries.order_pow,
        order_coe_poly_eq_rootMultiplicity_zero hB_ne,
        order_coe_poly_eq_rootMultiplicity_zero hA_ne,
        order_coe_poly_eq_rootMultiplicity_zero hv_ne,
        ← ENat.natCast_toNat (PowerSeries.order_eq_top.not.mpr hu_ne),
        nsmul_eq_mul, nsmul_eq_mul] at hord
      have hnat : B.rootMultiplicity 0 + m * u.order.toNat =
          A.rootMultiplicity 0 + m * v.rootMultiplicity 0 := by
        exact_mod_cast hord
      have hnatZ : (B.rootMultiplicity 0 : ℤ) + (m : ℤ) * (u.order.toNat : ℤ) =
          (A.rootMultiplicity 0 : ℤ) + (m : ℤ) * (v.rootMultiplicity 0 : ℤ) := by
        exact_mod_cast hnat
      refine ⟨(u.order.toNat : ℤ) - (v.rootMultiplicity 0 : ℤ), ?_⟩
      dsimp [w]
      linarith
    · -- α ≠ 0: use σR r₀ = a₀ ^ m * r₀
      have hσr₀ : σR r₀ = a₀ ^ m * r₀ := by
        apply hιR_inj
        rw [← hσL_R, ← hx₁_pow, map_pow, hσx₁, mul_pow, map_mul, map_pow, hx₁_pow]
      set Cp := a₀.num
      set Ep := a₀.denom
      have hCp_ne : Cp ≠ 0 := RatFunc.num_ne_zero ha₀
      have hEp_ne : Ep ≠ 0 := RatFunc.denom_ne_zero a₀
      have hpoly_eq : Ep ^ m * A.comp (Polynomial.X ^ d) * B =
          Cp ^ m * A * B.comp (Polynomial.X ^ d) := by
        apply IsFractionRing.injective K[X] (RatFunc K)
        have h1 : algebraMap K[X] (RatFunc K) (A.comp (Polynomial.X ^ d)) /
            algebraMap K[X] (RatFunc K) (B.comp (Polynomial.X ^ d)) =
            (algebraMap K[X] (RatFunc K) Cp ^ m * algebraMap K[X] (RatFunc K) A) /
            (algebraMap K[X] (RatFunc K) Ep ^ m * algebraMap K[X] (RatFunc K) B) := by
          have hσr₀' := hσr₀
          rw [← RatFunc.num_div_denom r₀, map_div₀, hσR_poly, hσR_poly,
            ← RatFunc.num_div_denom a₀, div_pow, div_mul_div_comm] at hσr₀'
          exact hσr₀'
        have hBd_ne : algebraMap K[X] (RatFunc K) (B.comp (Polynomial.X ^ d)) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr fun h0 ↦ hB_ne <|
            hcompXd_inj (by simpa [hcompXd_apply] using h0)
        have hEB_ne : algebraMap K[X] (RatFunc K) Ep ^ m * algebraMap K[X] (RatFunc K) B ≠ 0 :=
          mul_ne_zero (pow_ne_zero m ((map_ne_zero_iff _
            (IsFractionRing.injective K[X] (RatFunc K))).mpr hEp_ne))
            ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hB_ne)
        have h2 := (div_eq_div_iff hBd_ne hEB_ne).mp h1
        simp only [map_mul, map_pow]
        calc
          algebraMap K[X] (RatFunc K) Ep ^ m *
              algebraMap K[X] (RatFunc K) (A.comp (Polynomial.X ^ d)) *
              algebraMap K[X] (RatFunc K) B
              = algebraMap K[X] (RatFunc K) (A.comp (Polynomial.X ^ d)) *
                (algebraMap K[X] (RatFunc K) Ep ^ m * algebraMap K[X] (RatFunc K) B) := by ring
          _ = algebraMap K[X] (RatFunc K) Cp ^ m * algebraMap K[X] (RatFunc K) A *
                algebraMap K[X] (RatFunc K) (B.comp (Polynomial.X ^ d)) := h2
      have hstep : ∀ β : K, β ≠ 0 → (m : ℤ) ∣ w (β ^ d) - w β := by
        intro β hβ
        have hLHS_ne : Ep ^ m * A.comp (Polynomial.X ^ d) * B ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero m hEp_ne) (fun h0 ↦ hA_ne <|
            hcompXd_inj (by simpa [hcompXd_apply] using h0))) hB_ne
        have hRHS_ne : Cp ^ m * A * B.comp (Polynomial.X ^ d) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero m hCp_ne) hA_ne) (fun h0 ↦ hB_ne <|
            hcompXd_inj (by simpa [hcompXd_apply] using h0))
        have hrm := congr_arg (Polynomial.rootMultiplicity β) hpoly_eq
        rw [Polynomial.rootMultiplicity_mul hLHS_ne,
          Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hEp_ne) (fun h0 ↦ hA_ne <|
            hcompXd_inj (by simpa [hcompXd_apply] using h0))),
          rootMultiplicity_pow hEp_ne,
          rootMultiplicity_comp_X_pow (by omega) hA_ne hβ,
          Polynomial.rootMultiplicity_mul hRHS_ne,
          Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hCp_ne) hA_ne),
          rootMultiplicity_pow hCp_ne,
          rootMultiplicity_comp_X_pow (by omega) hB_ne hβ] at hrm
        have hrmZ : (m : ℤ) * (Ep.rootMultiplicity β : ℤ) + (A.rootMultiplicity (β ^ d) : ℤ) +
            (B.rootMultiplicity β : ℤ) =
            (m : ℤ) * (Cp.rootMultiplicity β : ℤ) + (A.rootMultiplicity β : ℤ) +
            (B.rootMultiplicity (β ^ d) : ℤ) := by
          exact_mod_cast hrm
        refine ⟨(Cp.rootMultiplicity β : ℤ) - (Ep.rootMultiplicity β : ℤ), ?_⟩
        dsimp [w]
        linarith
      have hiter : ∀ (β : K), β ≠ 0 → ∀ k : ℕ, (m : ℤ) ∣ w (β ^ (d ^ k)) - w β := by
        intro β hβ k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_mul]
          have h1 := hstep (β ^ (d ^ k)) (pow_ne_zero _ hβ)
          have h2 := dvd_add h1 ih
          simpa [sub_add_sub_cancel] using h2
      let S : Finset K := A.roots.toFinset ∪ B.roots.toFinset
      have hw_zero_of_notMem : ∀ β : K, β ∉ S → w β = 0 := fun β hβ ↦ by
        have hA0 : A.rootMultiplicity β = 0 := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr fun hmem ↦
            hβ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hmem))
        have hB0 : B.rootMultiplicity β = 0 := by
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr fun hmem ↦
            hβ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hmem))
        simp [w, hA0, hB0]
      by_cases hfin : IsOfFinOrder α
      · set r := orderOf α
        have hr_pos : 1 ≤ r := hfin.orderOf_pos
        set Mord := (S.image orderOf).sup id
        let k := Mord + 1
        have hdk_gt : Mord < d ^ k := by
          have h1 : k < 2 ^ k := Nat.lt_two_pow_self
          have h2 : 2 ^ k ≤ d ^ k := Nat.pow_le_pow_left hd k
          omega
        have hrdk_ne : ((r * d ^ k : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.mpr (mul_ne_zero (by omega) (pow_ne_zero k hd0))
        have : NeZero ((r * d ^ k : ℕ) : K) := ⟨hrdk_ne⟩
        obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (r * d ^ k)
        let η := ζ ^ (d ^ k)
        have hη : IsPrimitiveRoot η r := by
          have hdiv : r * d ^ k / d ^ k = r := Nat.mul_div_cancel r (Nat.pow_pos (by omega))
          simpa [η, hdiv] using hζ.pow_of_dvd (pow_ne_zero k hd0) (dvd_mul_left (d ^ k) r)
        have : NeZero r := ⟨by omega⟩
        obtain ⟨t, ht_lt, ht_eq⟩ := hη.eq_pow_of_pow_eq_one (pow_orderOf_eq_one α)
        let t' := if t = 0 then r else t
        have ht'_pos : 1 ≤ t' := by dsimp [t']; split_ifs <;> omega
        have ht'_le : t' ≤ r := by dsimp [t']; split_ifs <;> omega
        have hηt' : η ^ t' = α := by
          dsimp [t']
          split_ifs with ht0
          · rw [hη.pow_eq_one, ← ht_eq, ht0, pow_zero]
          · exact ht_eq
        let β := ζ ^ t'
        have hβ_ne : β ≠ 0 :=
          pow_ne_zero t' (hζ.ne_zero (mul_ne_zero (by omega) (pow_ne_zero k hd0)))
        have hβ_pow : β ^ (d ^ k) = α := by
          dsimp [β]
          rw [← pow_mul, mul_comm t' (d ^ k), pow_mul]
          exact hηt'
        have hβ_ord : d ^ k ≤ orderOf β := by
          have hζ_fin : IsOfFinOrder ζ :=
            isOfFinOrder_iff_pow_eq_one.mpr ⟨r * d ^ k, mul_pos (by omega) (Nat.pow_pos (by omega)),
              hζ.pow_eq_one⟩
          rw [show orderOf β = orderOf ζ / Nat.gcd (orderOf ζ) t' from
              IsOfFinOrder.orderOf_pow ζ t' hζ_fin,
            ← hζ.eq_orderOf]
          have hgcd_pos : 0 < Nat.gcd (r * d ^ k) t' := Nat.gcd_pos_of_pos_right _ (by omega)
          have hgcd_le : Nat.gcd (r * d ^ k) t' ≤ r :=
            (Nat.gcd_le_right _ (by omega)).trans ht'_le
          rw [Nat.le_div_iff_mul_le hgcd_pos]
          calc
            d ^ k * Nat.gcd (r * d ^ k) t' ≤ d ^ k * r := Nat.mul_le_mul_left _ hgcd_le
            _ = r * d ^ k := mul_comm _ _
        have hβ_notMem : β ∉ S := fun hmem ↦ by
          have hle : orderOf β ≤ Mord :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem orderOf hmem)
          omega
        have hdiv := hiter β hβ_ne k
        rw [hβ_pow, hw_zero_of_notMem β hβ_notMem, sub_zero] at hdiv
        exact hdiv
      · have hinj : Function.Injective (fun k : ℕ ↦ α ^ (d ^ k)) := by
          intro i j hij
          dsimp only at hij
          by_contra hne
          wlog hlt : i < j generalizing i j
          · exact this hij.symm (Ne.symm hne) (by omega)
          have hpow : α ^ (d ^ i * (d ^ (j - i) - 1)) = 1 := by
            have h1 : α ^ (d ^ j) = α ^ (d ^ i) * α ^ (d ^ i * (d ^ (j - i) - 1)) := by
              rw [← pow_add, ← mul_one_add, Nat.add_sub_of_le (Nat.one_le_pow _ _ (by omega)),
                ← pow_add, Nat.add_sub_of_le hlt.le]
            have hne_i : α ^ (d ^ i) ≠ 0 := pow_ne_zero _ hα0
            apply mul_left_cancel₀ hne_i
            rw [mul_one, ← h1, hij]
          have hexp_pos : 0 < d ^ i * (d ^ (j - i) - 1) := by
            have hji : 1 ≤ j - i := by omega
            have hdji : 2 ≤ d ^ (j - i) := le_trans hd (Nat.le_self_pow (by omega) d)
            exact mul_pos (Nat.pow_pos (by omega)) (by omega)
          exact hfin (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hexp_pos, hpow⟩)
        have hinf : (Set.range fun k : ℕ ↦ α ^ (d ^ k)).Infinite :=
          Set.infinite_range_of_injective hinj
        obtain ⟨_, ⟨k, rfl⟩, hk_notMem⟩ := hinf.exists_notMem_finset S
        have hdiv := hiter α hα0 k
        rw [hw_zero_of_notMem _ hk_notMem, zero_sub, dvd_neg] at hdiv
        exact hdiv
  -- Because gcd(A, B) = 1, m ∣ rootMultiplicity α A and m ∣ rootMultiplicity α B separately
  have hcop : IsCoprime A B := RatFunc.isCoprime_num_denom r₀
  have hdisj : ∀ α : K, A.rootMultiplicity α = 0 ∨ B.rootMultiplicity α = 0 := fun α ↦ by
    by_contra hboth
    push Not at hboth
    have hA_dvd : Polynomial.X - Polynomial.C α ∣ A :=
      Polynomial.dvd_iff_isRoot.mpr
        ((Polynomial.rootMultiplicity_pos hA_ne).mp (Nat.pos_of_ne_zero hboth.1))
    have hB_dvd : Polynomial.X - Polynomial.C α ∣ B :=
      Polynomial.dvd_iff_isRoot.mpr
        ((Polynomial.rootMultiplicity_pos hB_ne).mp (Nat.pos_of_ne_zero hboth.2))
    have hunit : IsUnit (Polynomial.X - Polynomial.C α) := hcop.isUnit_of_dvd' hA_dvd hB_dvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    simp at hdeg
  have hA_dvd : ∀ α : K, m ∣ A.rootMultiplicity α := fun α ↦ by
    rcases hdisj α with h0 | h0
    · rw [h0]; exact dvd_zero m
    · have hw := hw_dvd α
      dsimp [w] at hw
      rw [h0, Nat.cast_zero, sub_zero] at hw
      exact Int.ofNat_dvd.mp hw
  have hB_dvd : ∀ α : K, m ∣ B.rootMultiplicity α := fun α ↦ by
    rcases hdisj α with h0 | h0
    · have hw := hw_dvd α
      dsimp [w] at hw
      rw [h0, Nat.cast_zero, zero_sub, dvd_neg] at hw
      exact Int.ofNat_dvd.mp hw
    · rw [h0]; exact dvd_zero m
  obtain ⟨U, hU⟩ := poly_eq_pow_of_dvd_rootMultiplicity (by omega) hA_dvd
  obtain ⟨V, hV⟩ := poly_eq_pow_of_dvd_rootMultiplicity (by omega) hB_dvd
  have hU_ne : U ≠ 0 := fun h0 ↦ hA_ne (by rw [hU, h0, zero_pow (by omega)])
  have hV_ne : V ≠ 0 := fun h0 ↦ hB_ne (by rw [hV, h0, zero_pow (by omega)])
  let ratio : L := x₁ * ιR (algebraMap K[X] (RatFunc K) V) / ιR (algebraMap K[X] (RatFunc K) U)
  have hratio_pow : ratio ^ m = 1 := by
    have hAL : ιR (algebraMap K[X] (RatFunc K) A) ≠ 0 :=
      (map_ne_zero_iff ιR hιR_inj).mpr ((map_ne_zero_iff _
        (IsFractionRing.injective K[X] (RatFunc K))).mpr hA_ne)
    dsimp [ratio]
    rw [div_pow, mul_pow, hx₁_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← hU, ← hV,
      ← map_mul, div_eq_one_iff_eq hAL]
    congr 1
    conv_lhs => lhs; rw [← RatFunc.num_div_denom r₀]
    exact div_mul_cancel₀ _
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hB_ne)
  -- Since ratio ^ m = 1 and K is algebraically closed, ratio ∈ K
  let Xm1 : K[X] := Polynomial.X ^ m - 1
  have hXm1_monic : Xm1.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hXm1_fac : Xm1 = (Xm1.roots.map fun ζ ↦ Polynomial.X - Polynomial.C ζ).prod := by
    have h := (IsAlgClosed.splits Xm1).eq_prod_roots
    rwa [hXm1_monic.leadingCoeff, map_one, one_mul] at h
  let ιK : K →+* L := ιR.comp RatFunc.C
  have hprod_zero : (Xm1.roots.map fun ζ ↦ ratio - ιK ζ).prod = 0 := by
    have h1 : Polynomial.eval₂ ιK ratio Xm1 = 0 := by
      simp [Xm1, hratio_pow]
    conv_lhs at h1 => rw [hXm1_fac]
    rw [Polynomial.eval₂_multiset_prod, Multiset.map_map] at h1
    simpa [Function.comp_def] using h1
  obtain ⟨ζ, _, hζ_eq⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod_zero)
  have hratio_eq : ratio = ιR (RatFunc.C ζ) := sub_eq_zero.mp hζ_eq
  have hx₁_mem : x₁ ∈ Set.range ιR := by
    refine ⟨RatFunc.C ζ * algebraMap K[X] (RatFunc K) U / algebraMap K[X] (RatFunc K) V, ?_⟩
    have hVL : ιR (algebraMap K[X] (RatFunc K) V) ≠ 0 :=
      (map_ne_zero_iff ιR hιR_inj).mpr ((map_ne_zero_iff _
        (IsFractionRing.injective K[X] (RatFunc K))).mpr hV_ne)
    have hUL : ιR (algebraMap K[X] (RatFunc K) U) ≠ 0 :=
      (map_ne_zero_iff ιR hιR_inj).mpr ((map_ne_zero_iff _
        (IsFractionRing.injective K[X] (RatFunc K))).mpr hU_ne)
    rw [map_div₀, map_mul, ← hratio_eq]
    dsimp [ratio]
    field_simp [hUL, hVL]
  obtain ⟨r₁, hr₁⟩ := hx₁_mem
  have hlin_eval : Polynomial.aeval x₁ (Polynomial.X - Polynomial.C r₁) = 0 := by
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, halg_map_R, hr₁, sub_self]
  have hdvd1 : P₁ ∣ Polynomial.X - Polynomial.C r₁ := by
    rw [hP₁_min]; exact minpoly.dvd (RatFunc K) x₁ hlin_eval
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd1 (Polynomial.X_sub_C_ne_zero r₁)
  rw [hP₁_deg, Polynomial.natDegree_X_sub_C] at hdeg_le
  omega

private lemma rat_descent_from_field {K : Type*} [Field K] [CharZero K] {f : ℤ⟦X⟧}
    (hrat : ∃ u v : K[X], v ≠ 0 ∧ (v : K⟦X⟧) * f.map (Int.castRingHom K) = (u : K⟦X⟧)) :
    ∃ u v : ℚ[X], v ≠ 0 ∧ (v : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) = (u : ℚ⟦X⟧) := by
  classical
  obtain ⟨u, v, hv_ne, huv⟩ := hrat
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v.coeff j ≠ 0 := by
    by_contra! hall; exact hv_ne (by ext j; simp [hall j])
  let b := Module.Basis.ofVectorSpace ℚ K
  have hrepr_ne : b.repr (v.coeff j) ≠ 0 := fun h0 ↦ hj (b.repr.injective (by simpa using h0))
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr (v.coeff j) idx ≠ 0 := by
    by_contra! hall; exact hrepr_ne (Finsupp.ext fun idx ↦ by simp [hall idx])
  let φ : K →ₗ[ℚ] ℚ := (b.repr (v.coeff j) idx)⁻¹ • b.coord idx
  have hφj : φ (v.coeff j) = 1 := by
    simp [φ, Module.Basis.coord_apply, inv_mul_cancel₀ hidx]
  let mapφ : K[X] → ℚ[X] := fun P ↦
    ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (φ (P.coeff k))
  have hmapφ_coeff : ∀ (P : K[X]) (k : ℕ), (mapφ P).coeff k = φ (P.coeff k) := fun P k ↦ by
    simp only [mapφ, poly_finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < P.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · symm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · intro i hi
        have hne : i ≠ k := by have := Finset.mem_range.mp hi; omega
        simp [hne]
  refine ⟨mapφ u, mapφ v, ?_, ?_⟩
  · intro h0
    have hc := congr_arg (fun P : ℚ[X] ↦ P.coeff j) h0
    rw [Polynomial.coeff_zero, hmapφ_coeff, hφj] at hc
    exact one_ne_zero hc
  · ext n
    have hn := congr_arg (fun g : K⟦X⟧ ↦ φ (PowerSeries.coeff n g)) huv
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul, map_sum] at hn
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul, hmapφ_coeff, ← hn]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [Polynomial.coeff_coe, hmapφ_coeff, Polynomial.coeff_coe, PowerSeries.coeff_map,
      PowerSeries.coeff_map, Int.coe_castRingHom, Int.coe_castRingHom]
    have hsmul : v.coeff kl.1 * ((PowerSeries.coeff kl.2 f : ℤ) : K) =
        ((PowerSeries.coeff kl.2 f : ℤ) : ℚ) • v.coeff kl.1 := by
      rw [Algebra.smul_def, mul_comm]; simp
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]

/-- **Nishioka's function-field rationality criterion**: if a rank-one Mahler power series
`f : ℤ⟦X⟧` is algebraic over `F[X]` for some field `F` of characteristic zero, then `f` is already
a rational function over `ℚ`. -/
theorem mahlerSeries_not_rational_criterion {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (hmah : IsRankOneMahlerSeries d f a b)
    {F : Type*} [Field F] [CharZero F]
    (halg : IsAlgebraic F[X] (f.map (Int.castRingHom F))) :
    ∃ u v : ℚ[X], v ≠ 0 ∧ (v : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) = (u : ℚ⟦X⟧) := by
  let K := AlgebraicClosure F
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hd : 2 ≤ d := hmah.1
  have hd0 : d ≠ 0 := by omega
  have hcleared := congr_arg (PowerSeries.map (algebraMap ℚ K)) (hmah.cleared_eq hd0)
  have hmap_f : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = f.map (Int.castRingHom K) := by
    ext n; simp
  have hmap_exp : (PowerSeries.expand d hd0 (f.map (Int.castRingHom ℚ))).map (algebraMap ℚ K) =
      PowerSeries.expand d hd0 (f.map (Int.castRingHom K)) := by
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs <;> simp
  have hmap_poly : ∀ P : ℚ[X],
      ((P : ℚ⟦X⟧)).map (algebraMap ℚ K) = ((P.map (algebraMap ℚ K) : K[X]) : K⟦X⟧) := fun P ↦ by
    ext n; simp
  simp only [map_add, map_mul, hmap_f, hmap_exp, hmap_poly] at hcleared
  have hD_ne : (a.denom * b.denom).map (algebraMap ℚ K) ≠ 0 := by
    intro h0
    have h0' : a.denom * b.denom = 0 :=
      Polynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective (by simpa using h0)
    exact mul_ne_zero (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b) h0'
  have halg_K : IsAlgebraic K[X] (f.map (Int.castRingHom K)) := by
    obtain ⟨Q, hQ_ne, hQ_eval⟩ := halg
    let ιFK : F[X] →+* K[X] := Polynomial.mapRingHom (algebraMap F K)
    have hιFK_inj : Function.Injective ιFK := Polynomial.map_injective _ (algebraMap F K).injective
    refine ⟨Q.map ιFK, fun h0 ↦ hQ_ne (Polynomial.map_injective _ hιFK_inj (by simpa using h0)), ?_⟩
    have hmap_FK : (f.map (Int.castRingHom F)).map (algebraMap F K) =
        f.map (Int.castRingHom K) := by
      ext n; simp
    have hcomm : Polynomial.aeval (f.map (Int.castRingHom K)) (Q.map ιFK) =
        (Polynomial.aeval (f.map (Int.castRingHom F)) Q).map (algebraMap F K) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def, Polynomial.hom_eval₂,
        hmap_FK]
      congr 1
      apply RingHom.ext
      intro p
      ext n
      simp only [RingHom.comp_apply, ιFK, Polynomial.coe_mapRingHom, PowerSeries.coeff_map,
        show ∀ q : K[X], PowerSeries.coeff n (algebraMap K[X] K⟦X⟧ q) = q.coeff n
          from fun q ↦ Polynomial.coeff_coe q n,
        show ∀ q : F[X], PowerSeries.coeff n (algebraMap F[X] F⟦X⟧ q) = q.coeff n
          from fun q ↦ Polynomial.coeff_coe q n,
        Polynomial.coeff_map]
    rw [hcomm, hQ_eval, map_zero]
  exact rat_descent_from_field
    (exists_rat_of_alg_over_algClosed hd hD_ne hcleared halg_K)

/-- **Nishioka's function-field transcendence theorem**: every rank-one Mahler power series
`f : ℤ⟦X⟧` that is not rational over `ℚ` is transcendental over `F[X]` for every field `F` of
characteristic zero. -/
theorem mahlerSeries_transcendental_over_ratFunc {d : ℕ} {f : ℤ⟦X⟧} {a b : RatFunc ℚ}
    (hmah : IsRankOneMahlerSeries d f a b)
    (hirr : ∀ u v : ℚ[X], v ≠ 0 →
      (v : ℚ⟦X⟧) * f.map (Int.castRingHom ℚ) ≠ (u : ℚ⟦X⟧))
    (F : Type*) [Field F] [CharZero F] :
    Transcendental F[X] (f.map (Int.castRingHom F)) := by
  intro halg
  obtain ⟨u, v, hv, huv⟩ := mahlerSeries_not_rational_criterion hmah halg
  exact hirr u v hv huv

end

end NumberTheory.MahlerLiouvilleMethod
