module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import PaperLib.InformationTheory.Coding.SelfDualGRSCode.ShiftPolyChar
import PaperLib.NumberTheory.LegendreSymbol.Stepanov
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Weil's Sharp Quadratic Character-Sum Bound for Distinct-Shift Products

This module combines the signed shift polynomial character and Frobenius trace-lift theory
(`ShiftPolyChar.lean`) with formal power-series Euler-product logarithmic differentiation,
Stepanov's even-extension auxiliary polynomial estimate, and Vandermonde power-sum inversion to
prove Weil's sharp `(S.card - 1) * √|F|` bound under standard Lean axioms.

## Main results

* `PaperLib.FiniteField.abs_sum_quadraticChar_prod_sub_le`: Weil's sharp `(S.card - 1) * √|F|`
  bound for any nonempty `S : Finset F` over a finite field `F` with `ringChar F ≠ 2`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, Cambridge University Press, 1996.
  DOI: 10.1017/cbo9780511525926.
* S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*,
  Mathematics of the USSR-Izvestiya 3 (1969), no. 5, 1103–1114.
  DOI: 10.1070/im1969v003n05abeh000834.
* A. Weil, *On some exponential sums*, Proceedings of the National Academy of Sciences of the
  United States of America 34 (1948), no. 5, 204–207.
  DOI: 10.1073/pnas.34.5.204.
-/

public section

noncomputable section

open Polynomial
open scoped PowerSeries Matrix

namespace PaperLib.FiniteField

open _root_.FiniteField

private lemma reverse_X_sub_C_complex (a : ℂ) :
    (X - C a : ℂ[X]).reverse = 1 - C a * X := by
  have hdeg : (X - C a).natDegree = 1 := Polynomial.natDegree_X_sub_C a
  ext n
  simp only [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases n with _ | _ | n
  · rw [Polynomial.revAt_le (by omega : 0 ≤ 1)]; simp
  · rw [Polynomial.revAt_le (by omega : 1 ≤ 1)]; simp
  · rw [Polynomial.revAt_eq_self_of_lt (by omega : 1 < n + 2)]; simp

private lemma reverse_prod_X_sub_C_complex {ι : Type*} (s : Finset ι) (α : ι → ℂ) :
    (∏ i ∈ s, (X - C (α i))).reverse = ∏ i ∈ s, (1 - C (α i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.reverse_C]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.reverse_mul_of_domain,
      reverse_X_sub_C_complex, ih]

private lemma norm_le_of_even_power_sum_bound {k : ℕ} (α : Fin k → ℂ)
    {R C_bd : ℝ} (hR : 0 < R) (m₀ : ℕ)
    (hbound : ∀ m : ℕ, m₀ ≤ m → ‖∑ i : Fin k, α i ^ (2 * m)‖ ≤ C_bd * R ^ (2 * m)) :
    ∀ i : Fin k, ‖α i‖ ≤ R := by
  classical
  set β : Fin k → ℂ := fun i ↦ α i ^ 2
  set S : ℝ := R ^ 2
  have hS : 0 < S := pow_pos hR 2
  have hβ_bound : ∀ m : ℕ, m₀ ≤ m → ‖∑ i : Fin k, β i ^ m‖ ≤ C_bd * S ^ m := fun m hm ↦ by
    simpa only [β, S, ← pow_mul] using hbound m hm
  set B : Finset ℂ := Finset.univ.image β
  let mult (b : ℂ) : ℕ := (Finset.univ.filter fun i : Fin k ↦ β i = b).card
  have hmult_pos : ∀ b ∈ B, 0 < mult b := fun b hb ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hsum_group : ∀ m : ℕ, ∑ i : Fin k, β i ^ m = ∑ b ∈ B, (mult b : ℂ) * b ^ m := by
    intro m
    rw [← Finset.sum_fiberwise_of_maps_to (g := β) (t := B)
      (fun i _ ↦ Finset.mem_image_of_mem β (Finset.mem_univ i))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin k ↦ β i = b), β i ^ m = b ^ m :=
      fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  set r := B.card
  let e : Fin r ≃ B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let v : Fin r → ℂ := fun l ↦ (e l).1
  have hv_inj : Function.Injective v := fun l₁ l₂ h ↦ e.injective (Subtype.ext h)
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde v
  let VT : Matrix (Fin r) (Fin r) ℂ := V.transpose
  have hdet_ne : VT.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hVT_inv : VT⁻¹ * VT = 1 := Matrix.nonsing_inv_mul VT (isUnit_iff_ne_zero.mpr hdet_ne)
  have hβ_le : ∀ l : Fin r, ‖v l‖ ≤ S := by
    intro l
    by_contra hgt
    have hgt' : S < ‖v l‖ := not_le.mp hgt
    let K : ℝ := (C_bd * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) / (mult (v l) : ℝ)
    have hml_pos : (0 : ℝ) < (mult (v l) : ℝ) := by
      exact_mod_cast hmult_pos (v l) (e l).2
    have hpow_le : ∀ m : ℕ, m₀ ≤ m → (‖v l‖ / S) ^ m ≤ K := by
      intro m hm
      let x : Fin r → ℂ := fun t ↦ (mult (v t) : ℂ) * v t ^ m
      let y : Fin r → ℂ := fun j ↦ ∑ t : Fin r, (mult (v t) : ℂ) * v t ^ (m + j.1)
      have hVTx : VT.mulVec x = y := by
        ext j
        simp only [VT, V, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, x, y]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pow_add]; ring
      have hx_eq : x = VT⁻¹.mulVec y := by
        rw [← hVTx, Matrix.mulVec_mulVec, hVT_inv, Matrix.one_mulVec]
      have hxl : x l = ∑ j : Fin r, VT⁻¹ l j * y j := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx_eq l
      have hy_bound : ∀ j : Fin r, ‖y j‖ ≤ C_bd * S ^ (m + j.1) := fun j ↦ by
        have hy_eq : y j = ∑ i : Fin k, β i ^ (m + j.1) := by
          rw [hsum_group (m + j.1)]
          dsimp only [y]
          rw [← Finset.sum_coe_sort B (fun b ↦ (mult b : ℂ) * b ^ (m + j.1))]
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
        rw [hy_eq]
        exact hβ_bound (m + j.1) (by omega)
      have hnorm_xl : (mult (v l) : ℝ) * ‖v l‖ ^ m ≤
          (C_bd * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m := by
        have h1 : ‖x l‖ = (mult (v l) : ℝ) * ‖v l‖ ^ m := by
          simp only [x, norm_mul, norm_pow, Complex.norm_natCast]
        rw [← h1, hxl]
        calc ‖∑ j : Fin r, VT⁻¹ l j * y j‖
            ≤ ∑ j : Fin r, ‖VT⁻¹ l j * y j‖ := norm_sum_le _ _
          _ = ∑ j : Fin r, ‖VT⁻¹ l j‖ * ‖y j‖ := by simp_rw [norm_mul]
          _ ≤ ∑ j : Fin r, ‖VT⁻¹ l j‖ * (C_bd * S ^ (m + j.1)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_bound j) (norm_nonneg _)
          _ = (C_bd * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [pow_add]; ring
      rw [div_pow, div_le_iff₀ (pow_pos hS m)]
      calc ‖v l‖ ^ m ≤ ((C_bd * ∑ j : Fin r, ‖VT⁻¹ l j‖ * S ^ (j : ℕ)) * S ^ m) /
              (mult (v l) : ℝ) := (le_div_iff₀' hml_pos).mpr (by linarith)
        _ = K * S ^ m := by dsimp only [K]; ring
    have hratio : 1 < ‖v l‖ / S := (one_lt_div hS).mpr hgt'
    set δ : ℝ := ‖v l‖ / S - 1
    have hδ : 0 < δ := sub_pos.mpr hratio
    obtain ⟨m, hm⟩ := exists_nat_gt ((max K 0 + 1) / δ)
    have hpow_gt : max K 0 + 1 < (‖v l‖ / S) ^ m := by
      have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
      have hmul : max K 0 + 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
      have h1d : 1 + δ = ‖v l‖ / S := by dsimp only [δ]; ring
      rw [h1d] at hbern
      linarith
    have hge : (‖v l‖ / S) ^ (max m m₀) ≤ K := hpow_le (max m m₀) (le_max_right m m₀)
    have hmono : (‖v l‖ / S) ^ m ≤ (‖v l‖ / S) ^ (max m m₀) :=
      pow_le_pow_right₀ hratio.le (le_max_left m m₀)
    have hmax_le : K < max K 0 + 1 := lt_of_le_of_lt (le_max_left K 0) (lt_add_one _)
    linarith
  intro i
  have hi_mem : β i ∈ B := Finset.mem_image_of_mem β (Finset.mem_univ i)
  let l : Fin r := e.symm ⟨β i, hi_mem⟩
  have hvl : v l = β i := congrArg Subtype.val (e.apply_symm_apply ⟨β i, hi_mem⟩)
  have hpow : ‖α i‖ ^ 2 ≤ R ^ 2 := by
    rw [← norm_pow]
    change ‖β i‖ ≤ S
    rw [← hvl]
    exact hβ_le l
  by_contra hgt
  have hlt : R ^ 2 < ‖α i‖ ^ 2 := pow_lt_pow_left₀ (not_le.mp hgt) hR.le (by decide)
  linarith

/-! ### Formal power-series Euler product and Stepanov-Weil assembly -/

private lemma derivative_prod_inv_units_ps {R ι : Type*} [CommRing R] (s : Finset ι)
    (u : ι → R⟦X⟧ˣ) :
    d⁄dX (∏ i ∈ s, (↑(u i)⁻¹ : R⟦X⟧)) =
      (∏ i ∈ s, (↑(u i)⁻¹ : R⟦X⟧)) *
        ∑ i ∈ s, -(↑(u i)⁻¹ : R⟦X⟧) * d⁄dX (u i : R⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, (d⁄dX).leibniz, ih, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_inv]
    ring

private lemma trunc_inv_one_sub_C_mul_X_pow_ps {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) (N : ℕ) (u : R⟦X⟧ˣ)
    (hu : (u : R⟦X⟧) = 1 - PowerSeries.C r * PowerSeries.X ^ d) :
    PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧) =
      PowerSeries.trunc (N + 1)
        (∑ j ∈ Finset.range (N + 1), PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) := by
  let g : R⟦X⟧ := ∑ j ∈ Finset.range (N + 1), PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)
  have hgeom : (u : R⟦X⟧) * g =
      1 - PowerSeries.C (r ^ (N + 1)) * PowerSeries.X ^ ((N + 1) * d) := by
    rw [hu, sub_mul, one_mul, Finset.mul_sum]
    have hterm (j : ℕ) : PowerSeries.C r * PowerSeries.X ^ d *
        (PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) =
        PowerSeries.C (r ^ (j + 1)) * PowerSeries.X ^ ((j + 1) * d) := by
      rw [pow_succ' r j, show (j + 1) * d = d + j * d by ring, map_mul, pow_add]; ring
    simp_rw [hterm]
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub'
      (fun j ↦ PowerSeries.C (r ^ j) * PowerSeries.X ^ (j * d)) (N + 1)]
    simp
  have htr_tail : PowerSeries.trunc (N + 1)
      (PowerSeries.C (r ^ (N + 1)) * PowerSeries.X ^ ((N + 1) * d)) = 0 := by
    ext k; rw [PowerSeries.coeff_trunc, PowerSeries.coeff_C_mul_X_pow]
    split_ifs with hk _
    · have : N + 1 ≤ (N + 1) * d := Nat.le_mul_of_pos_right _ hd; omega
    · rfl
    · rfl
  have hL := PowerSeries.trunc_mul_eq_of_trunc_eq
    (rfl : PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧) = PowerSeries.trunc (N + 1) (↑u⁻¹ : R⟦X⟧))
    (by rw [hgeom, map_sub, htr_tail, sub_zero] :
      PowerSeries.trunc (N + 1) ((u : R⟦X⟧) * g) = PowerSeries.trunc (N + 1) 1)
  rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at hL
  exact hL.symm

private lemma one_sub_C_mul_X_pow_mul_log_series_ps {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) :
    (1 - PowerSeries.C r * PowerSeries.X ^ d) *
        PowerSeries.mk (fun m ↦ if 1 ≤ m ∧ d ∣ m then (d : R) * r ^ (m / d) else 0) =
      PowerSeries.C ((d : R) * r) * PowerSeries.X ^ d := by
  ext m
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul_X_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · have hndvd : ¬ (1 ≤ m ∧ d ∣ m) := fun ⟨hm1, hdvd⟩ ↦
      absurd (Nat.le_of_dvd hm1 hdvd) (not_le_of_gt hlt)
    rw [ite_eq_right (not_le_of_gt hlt), ite_eq_right hlt.ne, mul_zero, sub_zero,
      PowerSeries.coeff_mk, ite_eq_right hndvd]
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, ite_eq_left ⟨hd, dvd_rfl⟩, ite_eq_right (by simp), mul_zero,
      sub_zero, Nat.div_self hd, pow_one]
  · rw [ite_eq_left (by omega : d ≤ m), ite_eq_right hgt.ne', PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    by_cases hdvd : d ∣ m
    · obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      have hk_sub : m - d = d * (k - 1) := by rw [hk, Nat.mul_sub_one]
      have hk_pow : r ^ k = r * r ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      rw [ite_eq_left ⟨by omega, ⟨k, hk⟩⟩, ite_eq_left ⟨by omega, ⟨k - 1, hk_sub⟩⟩, hk_sub, hk,
        Nat.mul_div_right _ hd, Nat.mul_div_right _ hd, hk_pow]
      ring
    · have hndvd_sub : ¬ d ∣ m - d := fun h ↦ hdvd <| by
        rw [← Nat.sub_add_cancel (by omega : d ≤ m)]; exact dvd_add h dvd_rfl
      rw [ite_eq_right fun h ↦ hdvd h.2, ite_eq_right fun h ↦ hndvd_sub h.2, mul_zero, sub_zero]

private lemma neg_X_mul_inv_mul_deriv_one_sub_ps {R : Type*} [CommRing R] (r : R) {d : ℕ}
    (hd : 1 ≤ d) (u : R⟦X⟧ˣ) (hu : (u : R⟦X⟧) = 1 - PowerSeries.C r * PowerSeries.X ^ d) :
    PowerSeries.X * (-(↑u⁻¹ : R⟦X⟧) * d⁄dX (u : R⟦X⟧)) =
      PowerSeries.mk fun m ↦ if 1 ≤ m ∧ d ∣ m then (d : R) * r ^ (m / d) else 0 := by
  have hderiv : d⁄dX (u : R⟦X⟧) =
      -(PowerSeries.C ((d : R) * r) * PowerSeries.X ^ (d - 1)) := by
    rw [hu, map_sub, PowerSeries.derivative_one, zero_sub, (d⁄dX).leibniz, smul_eq_mul,
      smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, mul_one, map_mul, map_natCast]
    ring
  have hXd : (PowerSeries.X : R⟦X⟧) * PowerSeries.X ^ (d - 1) = PowerSeries.X ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hrel := one_sub_C_mul_X_pow_mul_log_series_ps r hd
  rw [← hu] at hrel
  have hmul_inv := congrArg ((↑u⁻¹ : R⟦X⟧) * ·) hrel
  rw [← mul_assoc, Units.inv_mul, one_mul] at hmul_inv
  calc PowerSeries.X * (-(↑u⁻¹ : R⟦X⟧) * d⁄dX (u : R⟦X⟧))
      = -(↑u⁻¹ : R⟦X⟧) * (PowerSeries.X * d⁄dX (u : R⟦X⟧)) := by ring
    _ = (↑u⁻¹ : R⟦X⟧) * (PowerSeries.C ((d : R) * r) * PowerSeries.X ^ d) := by
        rw [hderiv, ← hXd]; ring
    _ = _ := hmul_inv.symm

private lemma multiset_count_finset_sum_ps {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Multiset β) (b : β) :
    Multiset.count b (∑ a ∈ s, f a) = ∑ a ∈ s, Multiset.count b (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma coeff_euler_prod_eq_shiftQuadDegSum {F : Type*} [Field F] [Fintype F]
    (S : Finset F) (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k
      (∏ P : ExponentialSum.monicIrredsLe F N,
        ∑ j ∈ Finset.range (N + 1),
          PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) =
      shiftQuadDegSum S k := by
  classical
  let I := ExponentialSum.monicIrredsLe F N
  let f : I → Fin (N + 1) → PowerSeries ℂ := fun P j ↦
    PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ (j : ℕ)) *
      PowerSeries.X ^ ((j : ℕ) * (P : F[X]).natDegree)
  have hprod : (∏ P : I, ∑ j ∈ Finset.range (N + 1),
      PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ j) *
        PowerSeries.X ^ (j * (P : F[X]).natDegree)) =
      ∑ e : I → Fin (N + 1), ∏ P : I, f P (e P) := by
    have h1 : ∀ P : I, (∑ j ∈ Finset.range (N + 1),
        PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ j) *
          PowerSeries.X ^ (j * (P : F[X]).natDegree)) = ∑ j : Fin (N + 1), f P j :=
      fun P ↦ (Fin.sum_univ_eq_sum_range _ (N + 1)).symm
    simp_rw [h1]; exact Fintype.prod_sum f
  let poly (e : I → Fin (N + 1)) : F[X] := ∏ P : I, (P : F[X]) ^ (e P : ℕ)
  have hpoly_monic (e : I → Fin (N + 1)) : (poly e).Monic :=
    monic_prod_of_monic _ _ fun P _ ↦ (ExponentialSum.mem_monicIrredsLe.mp P.2).1.pow _
  have hpoly_deg (e : I → Fin (N + 1)) :
      (poly e).natDegree = ∑ P : I, (e P : ℕ) * (P : F[X]).natDegree := by
    dsimp only [poly]
    rw [natDegree_prod_of_monic _ _ fun P _ ↦ (ExponentialSum.mem_monicIrredsLe.mp P.2).1.pow _]
    exact Finset.sum_congr rfl fun P _ ↦ (ExponentialSum.mem_monicIrredsLe.mp P.2).1.natDegree_pow _
  have hpoly_char (e : I → Fin (N + 1)) :
      shiftQuadPolyChar S (poly e) =
        ∏ P : I, shiftQuadPolyChar S (P : F[X]) ^ (e P : ℕ) := by
    have hsub : ∀ s : Finset I,
        shiftQuadPolyChar S (∏ P ∈ s, (P : F[X]) ^ (e P : ℕ)) =
          ∏ P ∈ s, shiftQuadPolyChar S (P : F[X]) ^ (e P : ℕ) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [shiftQuadPolyChar_one]
      | insert P s hPs ih =>
        have hPmon := (ExponentialSum.mem_monicIrredsLe.mp P.2).1.pow (e P : ℕ)
        have hsmon : (∏ Q ∈ s, (Q : F[X]) ^ (e Q : ℕ)).Monic :=
          monic_prod_of_monic _ _ fun Q _ ↦ (ExponentialSum.mem_monicIrredsLe.mp Q.2).1.pow _
        rw [Finset.prod_insert hPs, Finset.prod_insert hPs,
          shiftQuadPolyChar_mul S hPmon hsmon,
          shiftQuadPolyChar_pow S (ExponentialSum.mem_monicIrredsLe.mp P.2).1, ih]
    exact hsub Finset.univ
  have hterm (e : I → Fin (N + 1)) : (∏ P : I, f P (e P)) =
      PowerSeries.C (shiftQuadPolyChar S (poly e)) *
        PowerSeries.X ^ (poly e).natDegree := by
    dsimp only [f]
    rw [Finset.prod_mul_distrib, ← map_prod PowerSeries.C, Finset.prod_pow_eq_pow_sum,
      hpoly_char, hpoly_deg]
  rw [hprod, map_sum, Finset.sum_congr rfl fun e _ ↦ by rw [hterm e, PowerSeries.coeff_C_mul_X_pow]]
  rw [← Finset.sum_filter (p := fun e : I → Fin (N + 1) ↦ k = (poly e).natDegree)
    (f := fun e ↦ shiftQuadPolyChar S (poly e)), shiftQuadDegSum_def]
  have hnorm (e : I → Fin (N + 1)) :
      UniqueFactorizationMonoid.normalizedFactors (poly e) =
        ∑ P : I, Multiset.replicate (e P : ℕ) (P : F[X]) := by
    have hsub (s : Finset I) :
        UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, (P : F[X]) ^ (e P : ℕ)) =
          ∑ P ∈ s, Multiset.replicate (e P : ℕ) (P : F[X]) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert P s hPs ih =>
        have hP' := ExponentialSum.mem_monicIrredsLe.mp P.2
        have hP0 : (P : F[X]) ^ (e P : ℕ) ≠ 0 := pow_ne_zero _ hP'.2.1.ne_zero
        have hs0 : (∏ Q ∈ s, (Q : F[X]) ^ (e Q : ℕ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun Q _ ↦
            pow_ne_zero _ (ExponentialSum.mem_monicIrredsLe.mp Q.2).2.1.ne_zero
        rw [Finset.prod_insert hPs, Finset.sum_insert hPs,
          UniqueFactorizationMonoid.normalizedFactors_mul hP0 hs0, ih,
          UniqueFactorizationMonoid.normalizedFactors_pow,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hP'.2.1,
          hP'.1.normalize_eq_self, Multiset.nsmul_singleton]
    exact hsub Finset.univ
  refine Finset.sum_bij (fun e _ ↦ poly e)
    (fun e he ↦ ExponentialSum.mem_monicPolys.mpr ⟨hpoly_monic e, (Finset.mem_filter.mp he).2.symm⟩)
    (fun e₁ _ e₂ _ heq ↦ funext fun P ↦ ?_) (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
  · have hc := congrArg (fun p : F[X] ↦
      Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors p)) heq
    rw [hnorm e₁, hnorm e₂, multiset_count_finset_sum_ps, multiset_count_finset_sum_ps] at hc
    have hpick (e : I → Fin (N + 1)) :
        ∑ Q : I, Multiset.count (P : F[X]) (Multiset.replicate (e Q : ℕ) (Q : F[X])) =
          (e P : ℕ) := by
      rw [Finset.sum_eq_single P (fun Q _ hQP ↦ by
        rw [Multiset.count_replicate, ite_eq_right]
        intro h; exact hQP (Subtype.ext h))
        fun h ↦ (h (Finset.mem_univ P)).elim]
      simp
    rw [hpick e₁, hpick e₂] at hc; exact Fin.ext hc
  · obtain ⟨hg_mon, hg_deg⟩ := ExponentialSum.mem_monicPolys.mp hg
    have hg_nz : g ≠ 0 := hg_mon.ne_zero
    have hbound (P : I) :
        Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g) < N + 1 := by
      have hcard_le : (UniqueFactorizationMonoid.normalizedFactors g).card ≤ g.natDegree := by
        have h1 : (UniqueFactorizationMonoid.normalizedFactors g).card • 1 ≤
            ((UniqueFactorizationMonoid.normalizedFactors g).map natDegree).sum := by
          rw [← Multiset.card_map natDegree (UniqueFactorizationMonoid.normalizedFactors g)]
          exact Multiset.card_nsmul_le_sum fun d hd ↦ by
            obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
            exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).natDegree_pos
        have hmon_nf : (UniqueFactorizationMonoid.normalizedFactors g).prod.Monic := by
          simpa using monic_multiset_prod_of_monic _ id fun _ hq ↦
            hg_mon.monic_of_mem_normalizedFactors hq
        have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors g).prod = g :=
          eq_of_monic_of_associated hmon_nf hg_mon
            (UniqueFactorizationMonoid.prod_normalizedFactors hg_nz)
        have hsum_deg :
            ((UniqueFactorizationMonoid.normalizedFactors g).map natDegree).sum = g.natDegree := by
          have hd := natDegree_multiset_prod_of_monic
            (UniqueFactorizationMonoid.normalizedFactors g)
            fun q hq ↦ hg_mon.monic_of_mem_normalizedFactors hq
          rw [hprod_eq] at hd; exact hd.symm
        simpa [smul_eq_mul] using h1.trans_eq hsum_deg
      have := Multiset.count_le_card (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g)
      omega
    let e : I → Fin (N + 1) := fun P ↦
      ⟨Multiset.count (P : F[X]) (UniqueFactorizationMonoid.normalizedFactors g), hbound P⟩
    have hnf_eq : UniqueFactorizationMonoid.normalizedFactors (poly e) =
        UniqueFactorizationMonoid.normalizedFactors g := by
      rw [hnorm]; ext q; rw [multiset_count_finset_sum_ps]
      by_cases hq_mem : q ∈ I
      · let Q : I := ⟨q, hq_mem⟩
        rw [Finset.sum_eq_single Q (fun P _ hPQ ↦ by
          rw [Multiset.count_replicate, ite_eq_right]
          intro h; exact hPQ (Subtype.ext h))
          fun h ↦ (h (Finset.mem_univ Q)).elim]
        simp [e, Q]
      · have hz1 : ∑ P : I, Multiset.count q (Multiset.replicate (e P : ℕ) (P : F[X])) = 0 :=
          Finset.sum_eq_zero fun P _ ↦ by
            rw [Multiset.count_replicate, ite_eq_right]
            intro h; exact hq_mem (h ▸ P.2)
        have hz2 : Multiset.count q (UniqueFactorizationMonoid.normalizedFactors g) = 0 := by
          rw [Multiset.count_eq_zero]; intro hq_nf; apply hq_mem
          have hq_dvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq_nf
          exact ExponentialSum.mem_monicIrredsLe.mpr
            ⟨hg_mon.monic_of_mem_normalizedFactors hq_nf,
              UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_nf,
              (natDegree_le_of_dvd hq_dvd hg_nz).trans (hg_deg.le.trans hk)⟩
        rw [hz1, hz2]
    have hpoly_eq : poly e = g := by
      have h1 := UniqueFactorizationMonoid.prod_normalizedFactors (hpoly_monic e).ne_zero
      have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hg_nz
      rw [hnf_eq] at h1
      exact eq_of_monic_of_associated (hpoly_monic e) hg_mon (h1.symm.trans h2)
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpoly_eq ▸ hg_deg).symm⟩, hpoly_eq⟩

private lemma exists_shift_frobenius_roots_poly {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {S : Finset F} (hS : S.Nonempty) :
    ∃ (s : ℕ) (α : Fin s → ℂ),
      s ≤ S.card - 1 ∧
        ∀ k : ℕ, (∏ i : Fin s, (1 - C (α i) * X : ℂ[X])).coeff k = shiftQuadDegSum S k := by
  classical
  set d := S.card
  let PL : ℂ[X] := ∑ m ∈ Finset.range d, C (shiftQuadDegSum S m) * X ^ m
  have hPL_coeff : ∀ k : ℕ, PL.coeff k = shiftQuadDegSum S k := by
    intro k
    dsimp [PL]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k < d
    · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by rw [ite_eq_right (Ne.symm hmk), mul_zero])
        (fun hk_not ↦ (hk_not (Finset.mem_range.mpr hkd)).elim), ite_eq_left rfl, mul_one]
    · rw [Finset.sum_eq_zero (fun m hm ↦ by
        rw [ite_eq_right (ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hm) (not_lt.mp hkd))),
          mul_zero]),
        shiftQuadDegSum_eq_zero_of_card_le hchar hS (not_lt.mp hkd)]
  have hPL0 : PL.coeff 0 = 1 := by rw [hPL_coeff 0, shiftQuadDegSum_zero]
  set s := PL.natDegree
  have hs_le : s ≤ d - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hPL_coeff k]
    exact shiftQuadDegSum_eq_zero_of_card_le hchar hS (by omega)
  set R : ℂ[X] := PL.reverse
  have hPL_trail : PL.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [hPL0]; exact one_ne_zero))
  have hR_deg : R.natDegree = s := by
    rw [Polynomial.reverse_natDegree, hPL_trail, Nat.sub_zero]
  have hR_monic : R.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff,
      hPL_trail, hPL0]
  have hR_rev : R.reverse = PL := by
    ext k
    rw [Polynomial.coeff_reverse, Polynomial.coeff_reverse, hR_deg, Polynomial.revAt_invol]
  have hR_splits : R.Splits := IsAlgClosed.splits R
  have hR_prod := hR_splits.eq_prod_roots_of_monic hR_monic
  have hR_card : R.roots.card = s := by
    rw [← hR_deg]; exact (Polynomial.Splits.natDegree_eq_card_roots hR_splits).symm
  let rlist : List ℂ := R.roots.toList
  have hrlist_len : rlist.length = s := by rw [Multiset.length_toList, hR_card]
  let α : Fin s → ℂ := fun i ↦ rlist.get (i.cast hrlist_len.symm)
  have hR_finprod : R = ∏ i : Fin s, (X - C (α i)) := by
    rw [hR_prod]
    have hcoe : (R.roots.map fun a ↦ X - C a).prod = (rlist.map fun a ↦ X - C a).prod := by
      have h1 : (rlist : Multiset ℂ) = R.roots := Multiset.coe_toList R.roots
      rw [← h1, Multiset.map_coe, Multiset.prod_coe]
    rw [hcoe, ← List.prod_ofFn]
    congr 1
    refine List.ext_get (by simp [hrlist_len]) fun i _ _ ↦ ?_
    simp [α]
  have hPL_prod : PL = ∏ i : Fin s, (1 - C (α i) * X) := by
    rw [← hR_rev, hR_finprod, reverse_prod_X_sub_C_complex]
  refine ⟨s, α, hs_le, fun k ↦ ?_⟩
  rw [← hPL_prod, hPL_coeff k]

private lemma sum_quadraticChar_extension_eq_neg_sum_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E] (hchar : ringChar F ≠ 2) (S : Finset F)
    {s : ℕ} {α : Fin s → ℂ}
    (hPL_coeff : ∀ k : ℕ, (∏ i : Fin s, (1 - C (α i) * X : ℂ[X])).coeff k = shiftQuadDegSum S k) :
    ∑ β : E, ((quadraticChar E (∏ a ∈ S, (β - algebraMap F E a)) : ℤ) : ℂ) =
      -∑ i : Fin s, α i ^ Module.finrank F E := by
  classical
  set n := Module.finrank F E
  have hn_pos : 1 ≤ n := Module.finrank_pos
  -- Build Euler product unit `L` and `Q = ∏ i : Fin s, (1 - C (α i) * X)` in `(PowerSeries ℂ)ˣ`.
  let I := ExponentialSum.monicIrredsLe F n
  have hP_deg_pos (P : I) : 1 ≤ (P : F[X]).natDegree :=
    (ExponentialSum.mem_monicIrredsLe.mp P.2).2.1.natDegree_pos
  have hu_unit (P : I) : IsUnit (1 - PowerSeries.C (shiftQuadPolyChar S (P : F[X])) *
      PowerSeries.X ^ (P : F[X]).natDegree) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt (hP_deg_pos P)), mul_zero, sub_zero]
    exact isUnit_one
  let u : I → (PowerSeries ℂ)ˣ := fun P ↦ (hu_unit P).unit
  let L : (PowerSeries ℂ)ˣ := ∏ P : I, (u P)⁻¹
  let W : PowerSeries ℂ := ∑ P : I, PowerSeries.mk fun m ↦
    if 1 ≤ m ∧ (P : F[X]).natDegree ∣ m then
      ((P : F[X]).natDegree : ℂ) *
        shiftQuadPolyChar S (P : F[X]) ^ (m / (P : F[X]).natDegree)
    else 0
  have hL_coe : (L : PowerSeries ℂ) = ∏ P : I, (↑(u P)⁻¹ : PowerSeries ℂ) := Units.coe_prod _ _
  have hL_deriv : PowerSeries.X * d⁄dX (L : PowerSeries ℂ) = (L : PowerSeries ℂ) * W := by
    rw [hL_coe, derivative_prod_inv_units_ps Finset.univ u, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun P _ ↦
      neg_X_mul_inv_mul_deriv_one_sub_ps _ (hP_deg_pos P) (u P) rfl
  have hL_coeff : ∀ k ≤ n, PowerSeries.coeff k (L : PowerSeries ℂ) = shiftQuadDegSum S k := by
    intro k hk
    have htr_sub : ∀ t : Finset I,
        PowerSeries.trunc (n + 1) (∏ P ∈ t, (↑(u P)⁻¹ : PowerSeries ℂ)) =
          PowerSeries.trunc (n + 1) (∏ P ∈ t, ∑ j ∈ Finset.range (n + 1),
            PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ j) *
              PowerSeries.X ^ (j * (P : F[X]).natDegree)) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | insert P t hPt ih =>
        rw [Finset.prod_insert hPt, Finset.prod_insert hPt]
        exact PowerSeries.trunc_mul_eq_of_trunc_eq
          (trunc_inv_one_sub_C_mul_X_pow_ps (shiftQuadPolyChar S (P : F[X]))
            (hP_deg_pos P) n (u P) rfl) ih
    have htr : PowerSeries.trunc (n + 1) (L : PowerSeries ℂ) =
        PowerSeries.trunc (n + 1) (∏ P : I, ∑ j ∈ Finset.range (n + 1),
          PowerSeries.C (shiftQuadPolyChar S (P : F[X]) ^ j) *
            PowerSeries.X ^ (j * (P : F[X]).natDegree)) := by
      rw [hL_coe]; exact htr_sub Finset.univ
    rw [PowerSeries.coeff_eq_of_trunc_eq htr (Nat.lt_succ_of_le hk)]
    exact coeff_euler_prod_eq_shiftQuadDegSum S n k hk
  have hv_unit (i : Fin s) : IsUnit (1 - PowerSeries.C (α i) * PowerSeries.X) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul,
      PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    exact isUnit_one
  let PL : ℂ[X] := ∏ i : Fin s, (1 - C (α i) * X)
  let v : Fin s → (PowerSeries ℂ)ˣ := fun i ↦ (hv_unit i).unit
  let Q : (PowerSeries ℂ)ˣ := ∏ i : Fin s, v i
  have hQ_coe : (Q : PowerSeries ℂ) = (PL : PowerSeries ℂ) := by
    dsimp [PL]
    rw [Units.coe_prod, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [v]
  have htrunc : PowerSeries.trunc (n + 1) (L : PowerSeries ℂ) =
      PowerSeries.trunc (n + 1) (Q : PowerSeries ℂ) := by
    rw [PowerSeries.trunc_eq_trunc_iff]
    intro k hk
    rw [hL_coeff k (Nat.lt_succ_iff.mp hk), hQ_coe, Polynomial.coeff_coe, hPL_coeff k]
  have hcoeff_log := PowerSeries.coeff_eq_of_trunc_eq
    (PowerSeries.trunc_val_zpow_mul_derivative_eq_of_trunc_eq htrunc (-1))
    (by omega : n - 1 < n)
  simp only [zpow_neg_one] at hcoeff_log
  have hX_log : PowerSeries.coeff n (PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX ↑L)) =
      PowerSeries.coeff n (PowerSeries.X * ((↑Q⁻¹ : PowerSeries ℂ) * d⁄dX ↑Q)) := by
    rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
    exact hcoeff_log
  have hLHS : PowerSeries.coeff n (PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX ↑L)) =
      ∑ β : E, ((quadraticChar E (∏ a ∈ S, (β - algebraMap F E a)) : ℤ) : ℂ) := by
    rw [show PowerSeries.X * ((↑L⁻¹ : PowerSeries ℂ) * d⁄dX (L : PowerSeries ℂ)) =
        (↑L⁻¹ : PowerSeries ℂ) * (PowerSeries.X * d⁄dX (L : PowerSeries ℂ)) by ring,
      hL_deriv, ← mul_assoc, Units.inv_mul, one_mul, sum_quadraticChar_extension_eq_irred hchar S]
    dsimp only [W]
    rw [map_sum]
    simp_rw [PowerSeries.coeff_mk, show ∀ P : I, (1 ≤ n ∧ (P : F[X]).natDegree ∣ n ↔
      (P : F[X]).natDegree ∣ n) from fun _ ↦ and_iff_right hn_pos]
    exact Finset.sum_coe_sort I (fun P ↦
      if P.natDegree ∣ n then (P.natDegree : ℂ) * shiftQuadPolyChar S P ^ (n / P.natDegree)
      else 0)
  have hRHS : PowerSeries.coeff n (PowerSeries.X * ((↑Q⁻¹ : PowerSeries ℂ) * d⁄dX ↑Q)) =
      -∑ i : Fin s, α i ^ n := by
    have hQinv_coe : (↑Q⁻¹ : PowerSeries ℂ) = ∏ i : Fin s, (↑(v i)⁻¹ : PowerSeries ℂ) := by
      have hinv : Q⁻¹ = ∏ i : Fin s, (v i)⁻¹ := by
        dsimp [Q]
        exact (Finset.prod_inv_distrib (s := Finset.univ) (f := v)).symm
      rw [hinv, Units.coe_prod]
    have hderiv_Qinv := derivative_prod_inv_units_ps Finset.univ v
    have hrel : (↑Q⁻¹ : PowerSeries ℂ) * d⁄dX (Q : PowerSeries ℂ) =
        ∑ i : Fin s, (↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ) := by
      have hprod1 : (Q : PowerSeries ℂ) * (↑Q⁻¹ : PowerSeries ℂ) = 1 := Units.mul_inv Q
      have hleib := congrArg (d⁄dX) hprod1
      rw [(d⁄dX).leibniz, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at hleib
      have h1 : (↑Q⁻¹ : PowerSeries ℂ) * d⁄dX (Q : PowerSeries ℂ) =
          -(Q : PowerSeries ℂ) * d⁄dX (↑Q⁻¹ : PowerSeries ℂ) := by
        linear_combination hleib
      rw [h1, hQinv_coe, hderiv_Qinv]
      have h2 : -(Q : PowerSeries ℂ) *
          ((∏ i : Fin s, (↑(v i)⁻¹ : PowerSeries ℂ)) *
            ∑ i : Fin s, -(↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ)) =
          ((Q : PowerSeries ℂ) * (↑Q⁻¹ : PowerSeries ℂ)) *
            ∑ i : Fin s, (↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ) := by
        rw [← hQinv_coe]
        calc -(Q : PowerSeries ℂ) * ((↑Q⁻¹ : PowerSeries ℂ) *
              ∑ i : Fin s, -(↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ))
            = ((Q : PowerSeries ℂ) * (↑Q⁻¹ : PowerSeries ℂ)) *
                (-∑ i : Fin s, -(↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ)) := by
              ring
          _ = ((Q : PowerSeries ℂ) * (↑Q⁻¹ : PowerSeries ℂ)) *
                ∑ i : Fin s, (↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ) := by
              rw [← Finset.sum_neg_distrib]
              congr 1
              exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h2, Units.mul_inv, one_mul]
    rw [hrel, Finset.mul_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlog := congrArg (-·) (neg_X_mul_inv_mul_deriv_one_sub_ps (α i) (le_refl 1) (v i)
      (by simp [v]))
    have hlhs : -(PowerSeries.X * (-(↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ))) =
        PowerSeries.X * ((↑(v i)⁻¹ : PowerSeries ℂ) * d⁄dX (v i : PowerSeries ℂ)) := by ring
    rw [hlhs] at hlog
    rw [hlog, map_neg, PowerSeries.coeff_mk, ite_eq_left ⟨hn_pos, one_dvd n⟩,
      Nat.div_one, Nat.cast_one, one_mul]
  rw [← hLHS, hX_log, hRHS]

private lemma isCoprime_X_sub_C_of_ne {E : Type*} [Field E] {x y : E} (hxy : x ≠ y) :
    IsCoprime (X - C x) (X - C y) := by
  refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
  have hsub : C (y - x)⁻¹ * (X - C x) + -C (y - x)⁻¹ * (X - C y) =
      C ((y - x)⁻¹ * (y - x)) := by
    rw [map_mul, map_sub]
    ring
  rw [hsub, inv_mul_cancel₀ (sub_ne_zero.mpr hxy.symm), map_one]

private lemma abs_sum_quadraticChar_square_card_le {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] (hchar_E : ringChar E ≠ 2) {fE : E[X]} (hfE_monic : fE.Monic)
    (hfE_not_sq : ¬ IsSquare fE) {d L_st : ℕ} (hd1 : 1 ≤ d) (hfE_deg : fE.natDegree = d)
    (hQ_eq : Fintype.card E = L_st ^ 2) (hL_large : 16 * d ^ 2 + 16 ≤ L_st) :
    |(∑ β : E, (quadraticChar E (fE.eval β) : ℝ))| ≤
      ((11 * d + 10 : ℕ) : ℝ) * (L_st : ℝ) := by
  set Q := Fintype.card E
  have hodd_E : Odd Q := Nat.odd_iff.mpr (_root_.FiniteField.odd_card_of_char_ne_two hchar_E)
  obtain ⟨eQ, heQ⟩ := hodd_E
  have hd_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_self d
  have h16d : 16 * d + 16 ≤ L_st :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 16 hd_sq) 16).trans hL_large
  have hQ_ge32 : 32 * L_st ≤ Q := by
    rw [hQ_eq, sq]
    exact Nat.mul_le_mul_right L_st (by omega)
  set M_st := 2 * L_st - 8 * d - 8
  set K_st := (Q - 1) / 2 - d
  have hM_eq : M_st + 8 * d + 8 = 2 * L_st := by omega
  have hM_ge_L : L_st ≤ M_st := by omega
  have hdivQ : (Q - 1) / 2 = eQ := by omega
  have hK_eq : K_st + d = eQ := by omega
  have hK1 : 1 ≤ K_st := by omega
  have hME : M_st ≤ (Q - 1) / 2 := by omega
  have hKdeg : 2 * (K_st - 1) + fE.natDegree < Q := by rw [hfE_deg]; omega
  have hdim : M_st * (M_st * fE.natDegree + K_st + L_st) < 2 * L_st * K_st := by
    rw [hfE_deg]
    have h1 : 2 * (M_st * (M_st * d + L_st)) ≤ (8 * d + 4) * Q := by
      calc 2 * (M_st * (M_st * d + L_st))
          ≤ 2 * ((2 * L_st) * ((2 * L_st) * d + L_st)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega)
              (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) L_st))
        _ = (8 * d + 4) * L_st ^ 2 := by ring
        _ = (8 * d + 4) * Q := by rw [← hQ_eq]
    have h2 : (8 * d + 8) * (2 * d + 1) < 4 * Q := by
      have hexp : (8 * d + 8) * (2 * d + 1) = 16 * d ^ 2 + 24 * d + 8 := by ring
      omega
    have h3 : (8 * d + 8) * Q = (8 * d + 8) * (2 * K_st) + (8 * d + 8) * (2 * d + 1) := by
      have h2K : Q = 2 * K_st + (2 * d + 1) := by omega
      conv_lhs => rw [h2K]
      ring
    have h4 : 2 * (2 * L_st * K_st) = 2 * (M_st * K_st) + (8 * d + 8) * (2 * K_st) := by
      rw [← hM_eq]; ring
    have h5 : 2 * (M_st * (M_st * d + K_st + L_st)) =
        2 * (M_st * K_st) + 2 * (M_st * (M_st * d + L_st)) := by ring
    have h6 : (8 * d + 4) * Q + 4 * Q = (8 * d + 8) * Q := by ring
    omega
  let Spos : Finset E := Finset.univ.filter fun β : E ↦ quadraticChar E (fE.eval β) = 1
  let Sneg : Finset E := Finset.univ.filter fun β : E ↦ quadraticChar E (fE.eval β) = -1
  let Szero : Finset E := Finset.univ.filter fun β : E ↦ quadraticChar E (fE.eval β) = 0
  have hbd_pos := Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq hchar_E hfE_monic
    hfE_not_sq (L := L_st) (K := K_st) (M := M_st) (by omega) hK1 hME hdim hKdeg
    (ε := 1) (by decide)
  have hbd_neg := Polynomial.stepanov_card_mul_le_of_forall_quadraticChar_eq hchar_E hfE_monic
    hfE_not_sq (L := L_st) (K := K_st) (M := M_st) (by omega) hK1 hME hdim hKdeg
    (ε := -1) (by decide)
  rw [show Fintype.card E = Q from rfl, hdivQ, hfE_deg] at hbd_pos hbd_neg
  have hub_aux : ∀ c : ℕ, M_st * c ≤ (L_st - 1) * Q + eQ * d + K_st →
      2 * c ≤ Q + (10 * d + 9) * L_st := by
    intro c hc
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < M_st)
    have h2L : 2 * (L_st - 1) = M_st + (8 * d + 6) := by omega
    calc M_st * (2 * c) = 2 * (M_st * c) := by ring
      _ ≤ 2 * ((L_st - 1) * Q + eQ * d + K_st) := Nat.mul_le_mul_left 2 hc
      _ = (2 * (L_st - 1)) * Q + (2 * eQ) * d + 2 * K_st := by ring
      _ = M_st * Q + ((8 * d + 6) * Q + (2 * eQ) * d + 2 * K_st) := by rw [h2L]; ring
      _ ≤ M_st * Q + ((8 * d + 6) * Q + Q * d + Q) := by
          gcongr <;> omega
      _ = M_st * Q + (9 * d + 7) * (L_st * L_st) := by rw [hQ_eq]; ring
      _ ≤ M_st * Q + (10 * d + 9) * (M_st * L_st) :=
          Nat.add_le_add_left
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right L_st hM_ge_L)) _
      _ = M_st * (Q + (10 * d + 9) * L_st) := by ring
  have hpos_ub : 2 * Spos.card ≤ Q + (10 * d + 9) * L_st := hub_aux Spos.card hbd_pos
  have hneg_ub : 2 * Sneg.card ≤ Q + (10 * d + 9) * L_st := hub_aux Sneg.card hbd_neg
  have hpart : Spos.card + Sneg.card + Szero.card = Q := by
    have hdisj12 : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj123 : Disjoint (Spos ∪ Sneg) Szero := Finset.disjoint_left.mpr fun _ h12 h0 ↦ by
      have hz0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hunion : (Spos ∪ Sneg) ∪ Szero = Finset.univ := by
      ext β
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Spos, Sneg, Szero]
      by_cases hz : fE.eval β = 0
      · exact Or.inr (by simp [hz])
      · rcases quadraticChar_dichotomy hz with h1 | hm1
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr hm1)
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hdisj12,
      Finset.card_univ] at hc
    exact hc
  have hzero_le : Szero.card ≤ d := by
    have hsub_r : Szero ⊆ fE.roots.toFinset := by
      intro β hβ
      have hz := quadraticChar_eq_zero_iff.mp (Finset.mem_filter.mp hβ).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfE_monic.ne_zero, Polynomial.IsRoot.def]
      exact hz
    calc Szero.card ≤ fE.roots.toFinset.card := Finset.card_le_card hsub_r
      _ ≤ fE.roots.card := Multiset.toFinset_card_le _
      _ ≤ fE.natDegree := Polynomial.card_roots' fE
      _ = d := hfE_deg
  have hsum_real : (∑ β : E, (quadraticChar E (fE.eval β) : ℝ)) =
      (Spos.card : ℝ) - (Sneg.card : ℝ) := by
    have hsplit : ∀ β : E, (quadraticChar E (fE.eval β) : ℝ) =
        (if β ∈ Spos then (1 : ℝ) else 0) + (if β ∈ Sneg then (-1 : ℝ) else 0) := by
      intro β
      by_cases hz : fE.eval β = 0
      · have h0 : quadraticChar E (fE.eval β) = 0 := by rw [hz, quadraticChar_zero]
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, h0]
        norm_num
      · rcases quadraticChar_dichotomy hz with h1 | hm1
        · simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, h1]
          norm_num
        · simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and, hm1]
          norm_num
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum_real, abs_le]
  have h10_11 : (10 * d + 9) * L_st + (d + 1) * L_st = (11 * d + 10) * L_st := by ring
  have hdL : d ≤ (d + 1) * L_st :=
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right (d + 1) (by omega))
  have h2pos_sub : 2 * Sneg.card ≤ 2 * Spos.card + 2 * ((11 * d + 10) * L_st) := by omega
  have h2neg_sub : 2 * Spos.card ≤ 2 * Sneg.card + 2 * ((11 * d + 10) * L_st) := by omega
  have hpos_sub : Sneg.card ≤ Spos.card + (11 * d + 10) * L_st := by omega
  have hneg_sub : Spos.card ≤ Sneg.card + (11 * d + 10) * L_st := by omega
  constructor
  · have hR : (Sneg.card : ℝ) ≤ (Spos.card : ℝ) + ((11 * d + 10 : ℕ) : ℝ) * (L_st : ℝ) := by
      exact_mod_cast hpos_sub
    linarith
  · have hR : (Spos.card : ℝ) ≤ (Sneg.card : ℝ) + ((11 * d + 10 : ℕ) : ℝ) * (L_st : ℝ) := by
      exact_mod_cast hneg_sub
    linarith

/-- **Weil's quadratic character-sum bound for distinct-shift products**: over any finite field `F`
with `ringChar F ≠ 2` and any nonempty `S : Finset F`,
`|∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| ≤
(S.card - 1) * Real.sqrt (Fintype.card F)`. -/
theorem abs_sum_quadraticChar_prod_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {S : Finset F} (hS : S.Nonempty) :
    |∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  obtain ⟨s, α, hs_le, hPL_coeff⟩ := exists_shift_frobenius_roots_poly hchar hS
  set q := Fintype.card F
  set d := S.card
  have hd1 : 1 ≤ d := hS.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge3 : 3 ≤ q := by
    have h1 := Fintype.one_lt_card (α := F)
    have hodd := _root_.FiniteField.odd_card_of_char_ne_two hchar
    omega
  obtain ⟨m₀, hm₀_ge⟩ := exists_nat_gt (16 * (d : ℝ) ^ 2 + 16)
  let p := ringChar F
  have hp_fact : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have heven_bound : ∀ m : ℕ, max m₀ 1 ≤ m →
      ‖∑ i : Fin s, α i ^ (2 * m)‖ ≤
        ((11 * d + 10 : ℕ) : ℝ) * (Real.sqrt (q : ℝ)) ^ (2 * m) := by
    intro m hm
    have hm1 : 1 ≤ m := (le_max_right m₀ 1).trans hm
    have : NeZero (2 * m) := ⟨by omega⟩
    let E := _root_.FiniteField.Extension F p (2 * m)
    let _ : Fintype E := Fintype.ofFinite E
    let _ : DecidableEq E := Classical.decEq E
    have hfin_E : Module.finrank F E = 2 * m := _root_.FiniteField.finrank_extension F p (2 * m)
    have hcard_E : Fintype.card E = q ^ (2 * m) := by
      have h := Module.natCard_eq_pow_finrank (K := F) (V := E)
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hfin_E] at h
    set L_st := q ^ m
    have hQ_eq : Fintype.card E = L_st ^ 2 := by rw [hcard_E, pow_mul', sq]
    have hL_ge_m : m ≤ L_st := by
      calc m ≤ 2 ^ m := Nat.lt_two_pow_self.le
        _ ≤ q ^ m := Nat.pow_le_pow_left (by omega) m
    have hL_large : 16 * d ^ 2 + 16 ≤ L_st := by
      have hm₀_le : m₀ ≤ L_st := (le_max_left m₀ 1).trans (hm.trans hL_ge_m)
      have hreal : (16 * (d : ℝ) ^ 2 + 16) < (L_st : ℝ) :=
        hm₀_ge.trans_le (Nat.cast_le.mpr hm₀_le)
      exact_mod_cast hreal.le
    have hchar_E : ringChar E ≠ 2 := by
      have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
      rw [ringChar.eq E p]
      exact hchar
    let fE : E[X] := ∏ a ∈ S, (X - C (algebraMap F E a))
    have hfE_monic : fE.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C _
    have hfE_deg : fE.natDegree = d := by
      rw [natDegree_prod_of_monic _ _ (fun a _ ↦ monic_X_sub_C _)]; simp [d]
    have hfE_sep : fE.Separable := by
      refine Polynomial.separable_prod' (fun a _ b _ hab ↦ ?_) (fun a _ ↦ separable_X_sub_C)
      exact isCoprime_X_sub_C_of_ne ((algebraMap F E).injective.ne hab)
    have hfE_not_sq : ¬ IsSquare fE :=
      hfE_sep.not_isSquare_of_one_le_natDegree (by rw [hfE_deg]; exact hd1)
    have habs_le := abs_sum_quadraticChar_square_card_le hchar_E hfE_monic hfE_not_sq hd1
      hfE_deg hQ_eq hL_large
    have htr_E := sum_quadraticChar_extension_eq_neg_sum_pow (E := E) hchar S hPL_coeff
    rw [hfin_E] at htr_E
    have hfE_eval : ∀ β : E, fE.eval β = ∏ a ∈ S, (β - algebraMap F E a) := by
      intro β; simp [fE, Polynomial.eval_prod]
    simp_rw [← hfE_eval] at htr_E
    have hsum_C : (∑ β : E, ((quadraticChar E (fE.eval β) : ℤ) : ℂ)) =
        (((∑ β : E, (quadraticChar E (fE.eval β) : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    have hnorm_eq : ‖∑ i : Fin s, α i ^ (2 * m)‖ =
        |∑ β : E, (quadraticChar E (fE.eval β) : ℝ)| := by
      have hneg_eq : ∑ i : Fin s, α i ^ (2 * m) =
          -(∑ β : E, ((quadraticChar E (fE.eval β) : ℤ) : ℂ)) := by
        linear_combination htr_E
      rw [hneg_eq, norm_neg, hsum_C, Complex.norm_real, Real.norm_eq_abs]
    have hsqrt_pow : (Real.sqrt (q : ℝ)) ^ (2 * m) = (L_st : ℝ) := by
      rw [pow_mul, Real.sq_sqrt hq_pos.le]
      simp [L_st]
    rw [hnorm_eq, hsqrt_pow]
    exact habs_le
  have hnorm_α : ∀ i : Fin s, ‖α i‖ ≤ Real.sqrt (q : ℝ) :=
    norm_le_of_even_power_sum_bound α (Real.sqrt_pos.mpr hq_pos) (max m₀ 1) heven_bound
  have htr_F := sum_quadraticChar_extension_eq_neg_sum_pow (E := F) hchar S hPL_coeff
  rw [Module.finrank_self] at htr_F
  simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_one] at htr_F
  have hreal_C :
      (((∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)) : ℝ) : ℂ) =
        -∑ i : Fin s, α i := by
    push_cast
    exact htr_F
  calc |∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)|
      = ‖(((∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)) : ℝ) : ℂ)‖ :=
          (Complex.norm_real _).symm
    _ = ‖-∑ i : Fin s, α i‖ := by rw [hreal_C]
    _ = ‖∑ i : Fin s, α i‖ := norm_neg _
    _ ≤ ∑ i : Fin s, ‖α i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin s, Real.sqrt (q : ℝ) := Finset.sum_le_sum fun i _ ↦ hnorm_α i
    _ = (s : ℝ) * Real.sqrt (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((d - 1 : ℕ) : ℝ) * Real.sqrt (q : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs_le) (Real.sqrt_nonneg _)

/-! ### Concrete `[Nontrivial]` witness over `ZMod 5` -/

section ConcreteWitness

local instance instFactPrimeFiveWeil : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Non-vacuity witness: over `ZMod 5`, the `3`-element shift set `{0, 1, 2}` satisfies Weil's
sharp bound `|∑ x : ZMod 5, quadraticChar (ZMod 5) ((x - 0)(x - 1)(x - 2))| ≤ 2 * √5`. -/
private theorem abs_sum_quadraticChar_prod_sub_zmod_five_witness :
    |∑ x : ZMod 5,
      (quadraticChar (ZMod 5) (∏ a ∈ ({0, 1, 2} : Finset (ZMod 5)), (x - a)) : ℝ)| ≤
        2 * Real.sqrt 5 := by
  have hcard : ({0, 1, 2} : Finset (ZMod 5)).card = 3 := by decide
  have h := abs_sum_quadraticChar_prod_sub_le (F := ZMod 5)
    (by rw [ZMod.ringChar_zmod_n]; decide) (S := {0, 1, 2}) ⟨0, by simp⟩
  rw [hcard, ZMod.card 5] at h
  simpa using h

end ConcreteWitness

end PaperLib.FiniteField
