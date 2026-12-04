/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.FurstenbergDiagonal

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Lagrange--Flajolet--Soria Root and Fixed-Point Series

This module derives non-iterative Lagrange--Flajolet--Soria formal series and explicit degree
truncations for implicit power series roots and fixed points (in characteristic zero, arbitrary
characteristic, and positive characteristic $p$) inside `namespace PaperLib.PowerSeries`.

## Main results

* `PaperLib.PowerSeries.exists_eq_X_one_sub_mul_of_subst_eq_zero`: Weierstrass linear division for
  implicit power series roots.
* `PaperLib.PowerSeries.hasFormalSum_implicit_root_pderiv`,
  `PaperLib.PowerSeries.hasFormalSum_implicit_root_charZero`,
  `PaperLib.PowerSeries.hasFormalSum_fixedPoint_charZero`,
  `PaperLib.PowerSeries.trunc_implicit_root_eq_sum`: series and $2 d$-truncated formulas for simple
  power series roots and Stanley's implicit fixed-point equation.
* `PaperLib.PowerSeries.hasFormalSum_implicit_root_charP`,
  `PaperLib.PowerSeries.trunc_implicit_root_charP_eq_sum`: positive-characteristic series and
  $2 e (d + p^\ell)$ truncation formula for $\varphi(t)^{p^\ell}$.

## References

* H. Furstenberg, *Algebraic functions over finite fields*, Journal of Algebra **7** (1967),
  271--277, Proposition 2. `doi:10.1016/0021-8693(67)90061-0`.
* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press (1999),
  Theorem 5.4.2 and Exercise 5.59. `ISBN 978-0-521-56069-6`.
* I. M. Gessel, *Lagrange inversion*, Journal of Combinatorial Theory, Series A **144** (2016),
  212--249. `doi:10.1016/j.jcta.2016.06.018`.
-/

public section

namespace PaperLib.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries


/-! ### Implicit root division, Flajolet--Soria series, and degree truncations -/

section ImplicitSeries

private theorem coeff_add_single_X_mul {σ R : Type*} [Semiring R] (d : σ →₀ ℕ) (s : σ)
    (φ : MvPowerSeries σ R) :
    MvPowerSeries.coeff (d + Finsupp.single s 1) (MvPowerSeries.X s * φ) =
      MvPowerSeries.coeff d φ := by
  rw [MvPowerSeries.X_def, add_comm, MvPowerSeries.coeff_add_monomial_mul, one_mul]

private theorem charP_of_ringHom_injective {A B : Type*} [NonAssocSemiring A] [NonAssocSemiring B]
    (f : A →+* B) (hf : Function.Injective f) (p : ℕ) [CharP A p] : CharP B p where
  cast_eq_zero_iff x := by
    rw [← CharP.cast_eq_zero_iff A p x, ← map_natCast f, ← map_zero f, hf.eq_iff]

/-- **Weierstrass linear division for power series roots.** Over any commutative ring `R`, if
`P(t, φ(t)) = 0` with `φ(0) = 0`, then `P(t, y) = (y - φ(t)) * Q(t, y)` for a bivariate power
series `Q` satisfying `Q(0, 0) = (∂_y P)(0, 0)`. -/
theorem exists_eq_X_one_sub_mul_of_subst_eq_zero {R : Type*} [CommRing R]
    {P : MvPowerSeries (Fin 2) R} {φ : R⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0) :
    ∃ Q : MvPowerSeries (Fin 2) R,
      P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q ∧
      MvPowerSeries.constantCoeff Q = MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) := by
  have hφ_mv0 : MvPowerSeries.constantCoeff (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← bivarIdx_zero_zero,
      coeff_toMvPowerSeries_zero, ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff, hφ0]
  let vpos : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 + φ.toMvPowerSeries (0 : Fin 2)]
  let vneg : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)]
  have hsub_pos : MvPowerSeries.HasSubst vpos :=
    MvPowerSeries.hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      ((_root_.PowerSeries.HasSubst.X 1).add
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero hφ_mv0))
  have hsub_neg : MvPowerSeries.HasSubst vneg :=
    MvPowerSeries.hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      (by
        rw [sub_eq_add_neg]
        refine (_root_.PowerSeries.HasSubst.X 1).add
          (_root_.PowerSeries.HasSubst.of_constantCoeff_zero ?_)
        simp [hφ_mv0])
  set P₁ := P.subst vpos
  have hP₁_zero (a : ℕ) : MvPowerSeries.coeff (bivarIdx a 0) P₁ = 0 := by
    let vev : Fin 2 → R⟦X⟧ := ![(PowerSeries.X : R⟦X⟧), 0]
    have hsub_ev : MvPowerSeries.HasSubst vev :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        _root_.PowerSeries.HasSubst.zero'
    have h1 := (MvPowerSeries.coeff_subst_X_zero P₁ a).symm
    have hbiv : bivarIdx a 0 = Finsupp.single 0 a :=
      Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    rw [hbiv, h1]
    change PowerSeries.coeff a ((MvPowerSeries.subst vev ∘ MvPowerSeries.subst vpos) P) = 0
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_ev]
    have hcomp : (fun i : Fin 2 ↦ (vpos i).subst vev) = ![PowerSeries.X, φ] := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simpa [vpos, vev] using MvPowerSeries.subst_X hsub_ev (0 : Fin 2)
      · dsimp only [vpos]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          ← MvPowerSeries.substAlgHom_apply hsub_ev]
        rw [map_add]
        have hx1 : (MvPowerSeries.substAlgHom hsub_ev)
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) = 0 := by
          simpa [vev] using MvPowerSeries.subst_X hsub_ev (1 : Fin 2)
        have hφx : (MvPowerSeries.substAlgHom hsub_ev) (φ.toMvPowerSeries (0 : Fin 2)) = φ := by
          rw [MvPowerSeries.substAlgHom_apply hsub_ev, PowerSeries.toMvPowerSeries_eq_subst,
            MvPowerSeries.subst_powerSeriesSubst hsub_ev
              (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ]
          have hx0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R).subst vev = PowerSeries.X := by
            simpa [vev] using MvPowerSeries.subst_X hsub_ev (0 : Fin 2)
          rw [hx0, PowerSeries.X_subst]
        rw [hx1, hφx, zero_add]
    rw [hcomp, hroot, map_zero (PowerSeries.coeff a)]
  let Q₁ : MvPowerSeries (Fin 2) R := fun d ↦ MvPowerSeries.coeff (d + Finsupp.single 1 1) P₁
  have hP₁_eq : P₁ = MvPowerSeries.X 1 * Q₁ := by
    ext d
    rw [eq_bivarIdx d]
    cases hb : d 1 with
    | zero =>
      have h0 : MvPowerSeries.coeff (bivarIdx (d 0) 0) (MvPowerSeries.X 1 * Q₁) = 0 := by
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at huv
        have h1 : uv.1 1 = 0 := by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
          simp at this
          omega
        rw [MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ by simp [h] at h1), zero_mul]
      rw [hP₁_zero, h0]
    | succ b =>
      have hsucc : bivarIdx (d 0) (b + 1) = bivarIdx (d 0) b + Finsupp.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hsucc, coeff_add_single_X_mul]
      rfl
  let Q := Q₁.subst vneg
  have hP_recover : P₁.subst vneg = P := by
    change (MvPowerSeries.subst vneg ∘ MvPowerSeries.subst vpos) P = P
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_neg]
    have hid : (fun i : Fin 2 ↦ (vpos i).subst vneg) = MvPowerSeries.X := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · simpa [vpos, vneg] using MvPowerSeries.subst_X hsub_neg (0 : Fin 2)
      · dsimp only [vpos]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
          ← MvPowerSeries.substAlgHom_apply hsub_neg]
        rw [map_add]
        have hx1 : (MvPowerSeries.substAlgHom hsub_neg)
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
            MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2) := by
          simpa [vneg] using MvPowerSeries.subst_X hsub_neg (1 : Fin 2)
        have hφx : (MvPowerSeries.substAlgHom hsub_neg) (φ.toMvPowerSeries (0 : Fin 2)) =
            φ.toMvPowerSeries (0 : Fin 2) := by
          rw [MvPowerSeries.substAlgHom_apply hsub_neg, PowerSeries.toMvPowerSeries_eq_subst,
            MvPowerSeries.subst_powerSeriesSubst hsub_neg
              (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ]
          have hx0 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R).subst vneg =
            MvPowerSeries.X 0 := by
            simpa [vneg] using MvPowerSeries.subst_X hsub_neg (0 : Fin 2)
          rw [hx0, ← PowerSeries.toMvPowerSeries_eq_subst]
        rw [hx1, hφx, sub_add_cancel]
    rw [hid, MvPowerSeries.subst_self]
    rfl
  have hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q := by
    rw [← hP_recover, hP₁_eq, ← MvPowerSeries.substAlgHom_apply hsub_neg]
    simpa [Q, vneg, MvPowerSeries.subst_X hsub_neg (1 : Fin 2)] using
      map_mul (MvPowerSeries.substAlgHom hsub_neg) (MvPowerSeries.X 1) Q₁
  refine ⟨Q, hfac, ?_⟩
  have hpderivA : MvPowerSeries.pderiv 1 (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) =
    1 := by
    have hφp : MvPowerSeries.pderiv 1 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
      ext d
      rw [MvPowerSeries.coeff_pderiv, eq_bivarIdx (d + Finsupp.single 1 1),
        coeff_toMvPowerSeries_zero]
      simp
    simp [map_sub, hφp]
  rw [hfac, Derivation.leibniz, hpderivA, smul_eq_mul, smul_eq_mul, mul_one, map_add, map_mul,
    map_sub, MvPowerSeries.constantCoeff_X, hφ_mv0, sub_zero, zero_mul, zero_add]

/-- Weighted vanishing of `α y ^ (q * e) - P(t, y)` when `P = (y ^ q - ψ_q(t)) ^ e * Q` with
`t ^ q ∣ ψ_q(t)` and `Q(0, 0) = α`: every nonzero monomial `t ^ a y ^ b` satisfies
`(e + 1) * a + b ≥ q * e + 1`. -/
private theorem weight_sub_pow_mul_ge {R : Type*} [CommRing R]
    {P Q B : MvPowerSeries (Fin 2) R} {q e : ℕ} {α : R}
    (hq : 1 ≤ q) (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q)
    (a b : ℕ) (hcoeff : MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P) ≠ 0) :
    q * e + 1 ≤ (e + 1) * a + b := by
  by_contra hlt
  apply hcoeff
  rw [hP]
  have hsplit : MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) -
      (MvPowerSeries.X 1 ^ q - B) ^ e * Q =
      MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q) +
        (MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q := by
    ring
  rw [hsplit, map_add]
  have h1 : MvPowerSeries.coeff (bivarIdx a b)
      (MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q)) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with huv1
    · have ha_u : uv.2 0 = a := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb_sum : q * e + uv.2 1 = b := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rcases eq_or_ne a 0 with rfl | ha0
      · have hv10 : uv.2 1 = 0 := by omega
        have huv2 : uv.2 = 0 := by
          ext i; fin_cases i <;> simp [ha_u, hv10]
        rw [huv2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
          MvPowerSeries.constantCoeff_C, hQ0, sub_self, mul_zero]
      · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
        nlinarith
    · exact zero_mul _
  have h2 : MvPowerSeries.coeff (bivarIdx a b)
      ((MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q) = 0 := by
    have ha_lt : a < q := by nlinarith
    have hdiff_van (a' b' : ℕ) (ha' : a' < q) :
        MvPowerSeries.coeff (bivarIdx a' b')
          (MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) = 0 := by
      obtain ⟨K, hK⟩ : B ∣ (MvPowerSeries.X 1 ^ q - B) ^ e - MvPowerSeries.X 1 ^ (q * e) := by
        have hd := sub_dvd_pow_sub_pow (MvPowerSeries.X 1 ^ q - B) (MvPowerSeries.X 1 ^ q) e
        rw [sub_sub_cancel_left, neg_dvd, ← pow_mul] at hd
        exact hd
      have hneg : MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e = -(B * K) := by
        linear_combination -hK
      rw [hneg, map_neg, MvPowerSeries.coeff_mul, Finset.sum_eq_zero, neg_zero]
      intro uv huv
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      have hu0 : uv.1 0 ≤ a' := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
        simp at this
        omega
      rw [eq_bivarIdx uv.1, hB (uv.1 0) (uv.1 1) (by omega), zero_mul]
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have hu0 : uv.1 0 ≤ a := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      simp at this
      omega
    rw [eq_bivarIdx uv.1, hdiff_van (uv.1 0) (uv.1 1) (by omega), zero_mul]
  rw [h1, h2, add_zero]

/-- Monomial weight bound for powers `(α y ^ (q * e) - P) ^ m`: every nonzero monomial `t ^ a y ^ b`
satisfies `m * (q * e + 1) ≤ (e + 1) * a + b`. -/
private theorem weight_pow_sub_ge {R : Type*} [CommRing R]
    {R₀ : MvPowerSeries (Fin 2) R} {q e : ℕ}
    (h1 : ∀ a b, MvPowerSeries.coeff (bivarIdx a b) R₀ ≠ 0 → q * e + 1 ≤ (e + 1) * a + b) :
    ∀ (m a b : ℕ), MvPowerSeries.coeff (bivarIdx a b) (R₀ ^ m) ≠ 0 →
      m * (q * e + 1) ≤ (e + 1) * a + b := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro a b hne
    rw [pow_succ, MvPowerSeries.coeff_mul] at hne
    obtain ⟨uv, huv, huv_ne⟩ := exists_ne_zero_of_sum_ne_zero hne
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have ha : uv.1 0 + uv.2 0 = a := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
    have hb : uv.1 1 + uv.2 1 = b := by
      simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
    rw [eq_bivarIdx uv.1, eq_bivarIdx uv.2] at huv_ne
    have hm1 := ih (uv.1 0) (uv.1 1) (left_ne_zero_of_mul huv_ne)
    have hm2 := h1 (uv.2 0) (uv.2 1) (right_ne_zero_of_mul huv_ne)
    nlinarith

/-- Geometric-series coefficient expansion connecting Furstenberg's diagonal quotient to the
finite/formal sum of `y`-coefficients of `D * (α y ^ (q * e) - P) ^ m`. -/
private theorem coeff_bivarDiag_quotient_eq_sum {F : Type*} [Field F]
    {P Q D B : MvPowerSeries (Fin 2) F} {q e : ℕ} {α c : F}
    (hq : 1 ≤ q) (he : 1 ≤ e) (hc : c ≠ 0) (hα : α ≠ 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q) :
    let R₀ := MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P
    let term : ℕ → F⟦X⟧ := fun m ↦
      (c⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) (D * R₀ ^ m)
    (∀ k m, 2 * e * (k + q) < m → PowerSeries.coeff k (term m) = 0) ∧
    ∀ k N, 2 * e * (k + q) ≤ N →
      ∀ U_P : MvPowerSeries (Fin 2) F,
        bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P →
        MvPowerSeries.constantCoeff U_P = α →
        ∀ V_P : MvPowerSeries (Fin 2) F, U_P * V_P = 1 →
        ∀ S : MvPowerSeries (Fin 2) F,
          MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D =
            S * (MvPowerSeries.C c * bivarBlowup P) →
          PowerSeries.coeff k (bivarDiag S) =
            ∑ m ∈ range (N + 1), PowerSeries.coeff k (term m) := by
  intro R₀ term
  have hwR : ∀ a b, MvPowerSeries.coeff (bivarIdx a b) R₀ ≠ 0 →
      q * e + 1 ≤ (e + 1) * a + b :=
    weight_sub_pow_mul_ge hq hQ0 hB hP
  have hvan : ∀ k m, 2 * e * (k + q) < m → PowerSeries.coeff k (term m) = 0 := by
    intro k m hm
    dsimp only [term]
    rw [PowerSeries.coeff_smul]
    set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
    rcases lt_or_ge idx 0 with hneg | hnonneg
    · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero (PowerSeries.coeff k), smul_zero]
    · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
      have hzero : MvPowerSeries.coeff (bivarIdx k idx.toNat) (D * R₀ ^ m) = 0 := by
        rw [MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [HasAntidiagonal.mem_antidiagonal] at huv
        by_contra hne
        have ha : uv.1 0 + uv.2 0 = k := by
          simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
        have hb : uv.1 1 + uv.2 1 = idx.toNat := by
          simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
        rw [eq_bivarIdx uv.2] at hne
        have hw := weight_pow_sub_ge hwR m (uv.2 0) (uv.2 1) (right_ne_zero_of_mul hne)
        have hidx : (idx.toNat : ℤ) = (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2) :=
          Int.toNat_of_nonneg hnonneg
        have h1 : (m * (q * e + 1) : ℤ) ≤ (e + 1 : ℤ) * k + idx.toNat := by
          have hle0 : uv.2 0 ≤ k := by omega
          have hle1 : uv.2 1 ≤ idx.toNat := by omega
          have : m * (q * e + 1) ≤ (e + 1) * k + idx.toNat := by nlinarith
          exact_mod_cast this
        rw [hidx] at h1
        have hqe : (1 : ℤ) ≤ e := by exact_mod_cast he
        have hqq : (1 : ℤ) ≤ q := by exact_mod_cast hq
        have hmk : (2 * e * (k + q) : ℤ) < m := by exact_mod_cast hm
        nlinarith
      rw [hzero, smul_zero]
  refine ⟨hvan, fun k N hN U_P hUP hUP0 V_P hUV_P S hS ↦ ?_⟩
  -- Express `U_P = α * (1 - E)` with `X 1 ^ (q * e) * α * E = bivarBlowup R₀`.
  set E : MvPowerSeries (Fin 2) F := 1 - MvPowerSeries.C α⁻¹ * U_P
  have hE0 : MvPowerSeries.constantCoeff E = 0 := by
    simp [E, hUP0, inv_mul_cancel₀ hα]
  have hC1 : MvPowerSeries.C (1 : F) = (1 : MvPowerSeries (Fin 2) F) :=
    RingHom.map_one (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F)
  have hCmul (x y : F) :
      (MvPowerSeries.C x : MvPowerSeries (Fin 2) F) * MvPowerSeries.C y =
        MvPowerSeries.C (x * y) :=
    (RingHom.map_mul (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F) x y).symm
  have hR₀_blow : bivarBlowup R₀ =
      MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) * E := by
    simp only [R₀, E, bivarBlowup_sub, bivarBlowup_mul, bivarBlowup_C, bivarBlowup_pow,
      bivarBlowup_X_one, hUP]
    have hα1 : MvPowerSeries.C α * MvPowerSeries.C α⁻¹ = (1 : MvPowerSeries (Fin 2) F) := by
      rw [hCmul, mul_inv_cancel₀ hα, hC1]
    calc MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - MvPowerSeries.X 1 ^ (q * e) * U_P
        = MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) -
            (MvPowerSeries.C α * MvPowerSeries.C α⁻¹) * MvPowerSeries.X 1 ^ (q * e) * U_P := by
          rw [hα1, one_mul]
      _ = MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) *
            (1 - MvPowerSeries.C α⁻¹ * U_P) := by ring
  -- Cancel `X 1 ^ (q * e)` from `hS` after multiplying by `V_P` and `c⁻¹`:
  -- `X 1 ^ (2 * q) * bivarBlowup D * V_P * c⁻¹ = S * X 1 ^ (q * e)`.
  have hS_cancel : MvPowerSeries.X 1 ^ (q * e) * S =
      MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P) := by
    calc MvPowerSeries.X 1 ^ (q * e) * S
        = MvPowerSeries.C c⁻¹ *
            (S * (MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (q * e) * U_P)) * V_P) := by
          have hcinv : MvPowerSeries.C c⁻¹ * MvPowerSeries.C c = (1 : MvPowerSeries (Fin 2) F) := by
            rw [hCmul, inv_mul_cancel₀ hc, hC1]
          calc MvPowerSeries.X 1 ^ (q * e) * S
              = (MvPowerSeries.C c⁻¹ * MvPowerSeries.C c) * MvPowerSeries.X 1 ^ (q * e) * S *
                  (U_P * V_P) := by rw [hcinv, hUV_P, one_mul, mul_one]
            _ = MvPowerSeries.C c⁻¹ *
                  (S * (MvPowerSeries.C c * (MvPowerSeries.X 1 ^ (q * e) * U_P)) * V_P) := by ring
      _ = MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P) := by
          rw [← hUP, ← hS]
  -- Extract `(k, k + q * e)`-coefficient of `X 1 ^ (q * e) * S`, which equals `coeff (k, k) S`!
  have hshift_X1 (M : MvPowerSeries (Fin 2) F) (r a b : ℕ) :
      MvPowerSeries.coeff (bivarIdx a (b + r)) (MvPowerSeries.X 1 ^ r * M) =
        MvPowerSeries.coeff (bivarIdx a b) M := by
    induction r generalizing b with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc, show bivarIdx a (b + r + 1) =
        bivarIdx a (b + r) + Finsupp.single 1 1 by ext i; fin_cases i <;> simp,
        coeff_add_single_X_mul, ih]
  rw [coeff_bivarDiag, ← hshift_X1 S (q * e) k k, hS_cancel]
  set N₁ := max N (2 * k + q * e + 1)
  have hNN₁ : N ≤ N₁ := le_max_left _ _
  have hsum_eq : ∑ m ∈ range (N + 1), PowerSeries.coeff k (term m) =
      ∑ m ∈ range (N₁ + 1), PowerSeries.coeff k (term m) := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNN₁)) fun m hm₁ hm ↦ ?_
    rw [mem_range] at hm
    exact hvan k m (by omega)
  rw [hsum_eq]
  have hVP_geom₁ : V_P = MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) +
      E ^ (N₁ + 1) * V_P := by
    have h1 : (1 - E) * (MvPowerSeries.C α * V_P) = 1 := by
      have : 1 - E = MvPowerSeries.C α⁻¹ * U_P := by simp [E]
      rw [this, mul_assoc, mul_left_comm U_P, hUV_P, mul_one, hCmul,
        inv_mul_cancel₀ hα, hC1]
    have hgeom : (∑ m ∈ range (N₁ + 1), E ^ m) * (1 - E) = 1 - E ^ (N₁ + 1) :=
      geom_sum_mul_neg E (N₁ + 1)
    calc V_P = MvPowerSeries.C α⁻¹ * ((1 - E ^ (N₁ + 1) + E ^ (N₁ +
      1)) * (MvPowerSeries.C α * V_P)) := by
          rw [sub_add_cancel, one_mul, ← mul_assoc, hCmul, inv_mul_cancel₀ hα,
            hC1, one_mul]
      _ = MvPowerSeries.C α⁻¹ * ((∑ m ∈ range (N₁ +
        1), E ^ m) * ((1 - E) * (MvPowerSeries.C α * V_P))) +
            E ^ (N₁ + 1) * ((MvPowerSeries.C α⁻¹ * MvPowerSeries.C α) * V_P) := by
          rw [← hgeom]
          ring
      _ = MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) + E ^ (N₁ + 1) * V_P := by
          rw [h1, mul_one, hCmul, inv_mul_cancel₀ hα, hC1, one_mul]
  rw [hVP_geom₁, mul_add, mul_add, map_add]
  have hE_pow_van : ∀ (r a b : ℕ), a + b < r → MvPowerSeries.coeff (bivarIdx a b) (E ^ r) = 0 := by
    intro r
    induction r with
    | zero => omega
    | succ r ih =>
      intro a b hab
      rw [pow_succ, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      have ha : uv.1 0 + uv.2 0 = a := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb : uv.1 1 + uv.2 1 = b := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rw [eq_bivarIdx uv.1, eq_bivarIdx uv.2]
      rcases eq_or_ne (uv.2 0 + uv.2 1) 0 with hv0 | hv0
      · have hv00 : uv.2 0 = 0 := by omega
        have hv01 : uv.2 1 = 0 := by omega
        rw [hv00, hv01, bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          hE0, mul_zero]
      · rw [ih (uv.1 0) (uv.1 1) (by omega), zero_mul]
  have htail_zero : MvPowerSeries.coeff (bivarIdx k (k + q * e))
      (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P))) = 0 := by
    have hassoc : MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P)) = E ^ (N₁ + 1) *
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P)) := by ring
    rw [hassoc, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    have ha : uv.1 0 ≤ k := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv; simp at this; omega
    have hb : uv.1 1 ≤ k + q * e := by
      have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv; simp at this; omega
    have hkN₁ : 2 * k + q * e + 1 ≤ N₁ := le_max_right _ _
    rw [eq_bivarIdx uv.1, hE_pow_van (N₁ + 1) (uv.1 0) (uv.1 1) (by omega), zero_mul]
  rw [htail_zero, add_zero]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  -- Match term `m`: multiply numerator and denominator by `(α * X 1 ^ (q * e)) ^ m`!
  have hterm_shift :
      MvPowerSeries.coeff (bivarIdx k (k + q * e))
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
          (MvPowerSeries.C α⁻¹ * E ^ m))) = PowerSeries.coeff k (term m) := by
    rw [← hshift_X1 _ (q * e * m) k (k + q * e)]
    have hpow_E : MvPowerSeries.X 1 ^ (q * e * m) *
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
          (MvPowerSeries.C α⁻¹ * E ^ m))) =
        MvPowerSeries.C (c⁻¹ * (α ^ (m + 1))⁻¹) *
          (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (D * R₀ ^ m)) := by
      have hEm : (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m =
          bivarBlowup (R₀ ^ m) := by
        rw [bivarBlowup_pow, hR₀_blow, ← mul_pow]
      have hCpow : MvPowerSeries.C (α ^ m) =
          (MvPowerSeries.C α : MvPowerSeries (Fin 2) F) ^ m :=
        RingHom.map_pow (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F) α m
      have hXpow : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) F) ^ (q * e * m) =
          (MvPowerSeries.X 1 ^ (q * e)) ^ m :=
        pow_mul (MvPowerSeries.X 1) (q * e) m
      calc MvPowerSeries.X 1 ^ (q * e * m) *
            (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
              (MvPowerSeries.C α⁻¹ * E ^ m)))
          = MvPowerSeries.C c⁻¹ * MvPowerSeries.C α⁻¹ *
              (MvPowerSeries.C (α ^ m)⁻¹ * MvPowerSeries.C (α ^ m)) *
              MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
              ((MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m) := by
            rw [hCmul (α ^ m)⁻¹, inv_mul_cancel₀ (pow_ne_zero m hα), hC1, hXpow]
            ring
        _ = MvPowerSeries.C c⁻¹ * MvPowerSeries.C α⁻¹ * MvPowerSeries.C (α ^ m)⁻¹ *
              MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
              ((MvPowerSeries.C α ^ m * (MvPowerSeries.X 1 ^ (q * e)) ^ m) * E ^ m) := by
            rw [hCpow]
            ring
        _ = MvPowerSeries.C (c⁻¹ * (α ^ (m + 1))⁻¹) *
              (MvPowerSeries.X 1 ^ (2 * q) * (bivarBlowup D * bivarBlowup (R₀ ^ m))) := by
            rw [← mul_pow (MvPowerSeries.C α), hEm, pow_succ, mul_inv_rev, ← hCmul, ← hCmul]
            ring
        _ = MvPowerSeries.C (c⁻¹ * (α ^ (m + 1))⁻¹) *
              (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (D * R₀ ^ m)) := by
            rw [bivarBlowup_mul]
    rw [hpow_E, MvPowerSeries.coeff_C_mul]
    dsimp only [term]
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    congr 1
    set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
    rcases lt_or_ge idx 0 with hneg | hnonneg
    · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero (PowerSeries.coeff k)]
      have hlt_2q : k + q * e + q * e * m < k + 2 * q := by
        have h1 : (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2) < 0 := hneg
        have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
        have he_lt : (e : ℤ) * ((m : ℤ) + 1) < 2 := by nlinarith
        have hem1 : e * (m + 1) < 2 := by exact_mod_cast he_lt
        have : e = 1 ∧ m = 0 := ⟨by nlinarith, by nlinarith⟩
        rcases this with ⟨rfl, rfl⟩
        omega
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      split_ifs with huv1
      · have hu0 : uv.2 0 = k := by
          simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
        have hb : 2 * q + uv.2 1 = k + q * e + q * e * m := by
          simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
        rw [eq_bivarIdx uv.2, hu0, coeff_bivarBlowup, ite_eq_right (by omega), mul_zero]
      · exact zero_mul _
    · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
      have hsum_eq' : k + q * e + q * e * m = idx.toNat + k + 2 * q := by
        have hidx : (idx.toNat : ℤ) = (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2) :=
          Int.toNat_of_nonneg hnonneg
        zify
        rw [hidx]
        ring
      rw [hsum_eq', hshift_X1 _ (2 * q) k (idx.toNat + k), coeff_bivarBlowup,
        ite_eq_left (Nat.le_add_left k idx.toNat), Nat.add_sub_cancel]
  exact hterm_shift

/-- **Flajolet--Soria power-series root formula (arbitrary field).**
If `P(t, y) ∈ F⟦t, y⟧` and `φ(t) ∈ F⟦t⟧` satisfy `φ(0) = 0`, `P(t, φ(t)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then `φ(t) = ∑_{m ≥ 1} α^{-(m + 1)} [y ^ (m - 1)] (∂_y P · (α y - P) ^ m)`,
and truncating at `m ≤ 2 * d` recovers `φ(t)` modulo `t ^ (d + 1)`. -/
theorem hasFormalSum_implicit_root_pderiv {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m))
      φ ∧
    ∀ d N : ℕ, 2 * d ≤ N →
      PowerSeries.trunc (d + 1) φ =
        PowerSeries.trunc (d + 1) (∑ m ∈ Icc 1 N,
          (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
            (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) := by
  obtain ⟨Q, hfac, hQ0'⟩ := exists_eq_X_one_sub_mul_of_subst_eq_zero hφ0 hroot
  have hQ0 : MvPowerSeries.constantCoeff Q = α := hQ0'.trans hα_eq
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  have hB : ∀ a b, a < 1 →
      MvPowerSeries.coeff (bivarIdx a b) (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    intro a b ha
    have ha0 : a = 0 := by omega
    subst ha0
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hb
    · simp [hφ0]
    · rfl
  have hP1 : P = (MvPowerSeries.X 1 ^ 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ 1 * Q := by
    simpa using hfac
  obtain ⟨hvan, hcoeff⟩ := coeff_bivarDiag_quotient_eq_sum (D := MvPowerSeries.pderiv 1 P)
    (q := 1) (e := 1) (c := 1) (α := α) le_rfl le_rfl one_ne_zero hα hQ0 hB hP1
  -- Instantiate `U_P`, `V_P`, `S` from the proof of `furstenberg_diagonal` at `e = 1`.
  set W : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  set U : MvPowerSeries (Fin 2) F := 1 - W
  have hU_const : MvPowerSeries.constantCoeff U = 1 := by simp [U, W]
  let V : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U 1
  have hUV : U * V = 1 := MvPowerSeries.mul_invOfUnit U 1 (by simp [hU_const])
  set U_P : MvPowerSeries (Fin 2) F := U * bivarBlowup Q
  have hUP : bivarBlowup P = MvPowerSeries.X 1 ^ (1 * 1) * U_P := by
    rw [hfac, bivarBlowup_mul, bivarBlowup_sub, bivarBlowup_X_one,
      bivarBlowup_toMvPowerSeries_zero_eq hψ]
    simp only [U_P, U, W, mul_one, pow_one]
    ring
  have hUP0 : MvPowerSeries.constantCoeff U_P = α := by
    simp [U_P, hU_const, constantCoeff_bivarBlowup, hQ0]
  let V_P : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U_P (Units.mk0 α hα)
  have hUV_P : U_P * V_P = 1 := MvPowerSeries.mul_invOfUnit U_P (Units.mk0 α hα) (by simp [hUP0])
  let Qinv : MvPowerSeries (Fin 2) F := Q.invOfUnit (Units.mk0 α hα)
  set S : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.X 1 * V +
      MvPowerSeries.X 1 ^ 2 * bivarBlowup (MvPowerSeries.pderiv 1 Q * Qinv)
  have hS_diag : bivarDiag S = φ := by
    rw [bivarDiag_add, bivarDiag_X_one_mul_inv_one_sub ψ V hUV,
      bivarDiag_X_one_pow_mul_bivarBlowup _ (by omega : 1 ≤ 2), add_zero, hψ]
  have hS_eq : MvPowerSeries.X 1 ^ (2 * 1) * bivarBlowup (MvPowerSeries.pderiv 1 P) =
      S * (MvPowerSeries.C (1 : F) * bivarBlowup P) := by
    have hpderivA : MvPowerSeries.pderiv 1
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) = 1 := by
      have hφp : MvPowerSeries.pderiv 1 (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
        ext d
        rw [MvPowerSeries.coeff_pderiv, eq_bivarIdx (d + Finsupp.single 1 1),
          coeff_toMvPowerSeries_zero]
        simp
      simp [map_sub, hφp]
    have hpderivP : MvPowerSeries.pderiv 1 P =
        Q + (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * MvPowerSeries.pderiv 1 Q := by
      rw [hfac, Derivation.leibniz, hpderivA, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
    have hblowA : bivarBlowup (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) =
      MvPowerSeries.X 1 * U := by
      rw [bivarBlowup_sub, bivarBlowup_X_one, bivarBlowup_toMvPowerSeries_zero_eq hψ]
      simp only [U, W]; ring
    have hQQinv : bivarBlowup Q * bivarBlowup Qinv = 1 := by
      rw [← bivarBlowup_mul, MvPowerSeries.mul_invOfUnit Q (Units.mk0 α hα) (by simp [hQ0]),
        bivarBlowup_one]
    rw [hpderivP, bivarBlowup_add, bivarBlowup_mul, hblowA, hfac, bivarBlowup_mul, hblowA]
    simp only [S, map_one, one_mul, mul_one, bivarBlowup_mul]
    calc MvPowerSeries.X 1 ^ 2 *
          (bivarBlowup Q + MvPowerSeries.X 1 * U * bivarBlowup (MvPowerSeries.pderiv 1 Q))
        = MvPowerSeries.X 1 ^ 2 * (V * U) * bivarBlowup Q +
            MvPowerSeries.X 1 ^ 2 * MvPowerSeries.X 1 * U *
              bivarBlowup (MvPowerSeries.pderiv 1 Q) * (bivarBlowup Qinv * bivarBlowup Q) := by
          rw [mul_comm V U, hUV, mul_comm (bivarBlowup Qinv), hQQinv]
          ring
      _ = (MvPowerSeries.X 1 * V +
            MvPowerSeries.X 1 ^ 2 * (bivarBlowup (MvPowerSeries.pderiv 1 Q) * bivarBlowup Qinv)) *
          (MvPowerSeries.X 1 * U * bivarBlowup Q) := by ring
  set gterm : ℕ → F⟦X⟧ := fun m ↦ if m = 0 then 0 else
    (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
      (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)
  -- Check that `gterm m` equals `term m` from `coeff_bivarDiag_quotient_eq_sum`, and vanishes for
  -- `m > 2 * k`!
  have hterm_eq (m : ℕ) : gterm m =
      ((1 : F)⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((1 : ℤ) * ((1 : ℤ) * ((m : ℤ) + 1) - 2))
          (MvPowerSeries.pderiv 1 P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (1 * 1) - P) ^ m) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [gterm]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hexp : (1 : ℤ) * ((1 : ℤ) * ((m : ℤ) + 1) - 2) = ((m - 1 : ℕ) : ℤ) := by omega
      dsimp only [gterm]
      rw [ite_eq_right hm0, hexp, bivarCoeffYInt_natCast, inv_one, one_mul, mul_one, pow_one]
  have hvan_2k (k m : ℕ) (hm : 2 * k < m) : PowerSeries.coeff k (gterm m) = 0 := by
    have hm1 : 1 ≤ m := by omega
    simp only [gterm, ite_eq_right (by omega : m ≠ 0), PowerSeries.coeff_smul, coeff_bivarCoeffY]
    have hzero : MvPowerSeries.coeff (bivarIdx k (m - 1))
        (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m) = 0 := by
      rw [MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      by_contra hne
      have ha : uv.1 0 + uv.2 0 = k := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb : uv.1 1 + uv.2 1 = m - 1 := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rw [eq_bivarIdx uv.2] at hne
      have hw := weight_pow_sub_ge (q := 1) (e := 1)
        (fun a b h ↦
          weight_sub_pow_mul_ge (q := 1) (e := 1) le_rfl hQ0 hB hP1 a b (by simpa using h))
        m (uv.2 0) (uv.2 1) (right_ne_zero_of_mul hne)
      omega
    rw [hzero, smul_zero]
  have hsum_k (k N : ℕ) (hN : 2 * k ≤ N) :
      PowerSeries.coeff k φ = ∑ m ∈ Icc 1 N, PowerSeries.coeff k (gterm m) := by
    let N' := max N (2 * 1 * (k + 1))
    have h1 := hcoeff k N' (le_max_right _ _) U_P hUP hUP0 V_P hUV_P S hS_eq
    rw [hS_diag] at h1
    have h1' : PowerSeries.coeff k φ = ∑ m ∈ range (N' + 1), PowerSeries.coeff k (gterm m) :=
      h1.trans (Finset.sum_congr rfl fun m _ ↦ congrArg (PowerSeries.coeff k) (hterm_eq m).symm)
    rw [h1']
    have hsub1 : Icc 1 N ⊆ range (N' + 1) := fun m hm ↦ by
      rw [mem_Icc] at hm; rw [mem_range]; omega
    symm
    refine Finset.sum_subset hsub1 fun m hm' hm ↦ ?_
    rw [mem_range] at hm'
    rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · have : m = 0 := by omega
      simp [this, gterm]
    · exact hvan_2k k m (by omega)
  refine ⟨hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ (hsum_k k (2 * k) le_rfl).symm), fun d N hN ↦ ?_⟩
  · rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · have : m = 0 := by omega
      simp [this, gterm]
    · exact hvan_2k k m (by omega)
  · ext k
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hk
    · rw [hsum_k k N (by omega), map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
      simp only [gterm, ite_eq_right hm0]
    · rfl

/-- Degree-truncated polynomial root formula (arbitrary field): when `φ(0) = 0`, `P(t, φ(t)) = 0`,
and `(∂_y P)(0, 0) = α ≠ 0`, `trunc (d + 1) φ` equals the truncation of the finite sum over
`m ∈ Icc 1 (2 * d)`. -/
theorem trunc_implicit_root_eq_sum {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) (d : ℕ) :
    PowerSeries.trunc (d + 1) φ =
      PowerSeries.trunc (d + 1) (∑ m ∈ Icc 1 (2 * d),
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) := by
  exact (hasFormalSum_implicit_root_pderiv hφ0 hroot hα_eq hα).2 d (2 * d) le_rfl

/-- **Stanley / Flajolet--Soria implicit fixed-point series (characteristic zero).**
Over a field `F` of characteristic zero, if `φ(0) = 0`, `G(x, φ(x)) = φ(x)`, and
`(∂_y G)(0, 0) = 0`, then `φ(x) = ∑_{m ≥ 1} (1 / m) [y ^ (m - 1)] (G(x, y) ^ m)`. -/
theorem hasFormalSum_fixedPoint_charZero {F : Type*} [Field F] [CharZero F]
    {G : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hfix : G.subst ![PowerSeries.X, φ] = φ)
    (hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else ((m : F)⁻¹) • bivarCoeffY (m - 1) (G ^ m)) φ := by
  set P : MvPowerSeries (Fin 2) F := MvPowerSeries.X 1 - G
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hroot : P.subst ![PowerSeries.X, φ] = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev]
    dsimp only [P]
    rw [map_sub, MvPowerSeries.substAlgHom_apply hsub_ev,
      MvPowerSeries.subst_X hsub_ev (1 : Fin 2), MvPowerSeries.substAlgHom_apply hsub_ev, hfix]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_self]
  have hpderivP : MvPowerSeries.pderiv 1 P = 1 - MvPowerSeries.pderiv 1 G := by
    simp [P, map_sub]
  have hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = 1 := by
    rw [hpderivP, map_sub, map_one, hG_pderiv, sub_zero]
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by
    have hc := congrArg PowerSeries.constantCoeff hfix
    rw [hφ0] at hc
    have h00 : PowerSeries.constantCoeff (G.subst ![PowerSeries.X, φ]) =
        MvPowerSeries.constantCoeff G := by
      refine MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hsub_ev ?_ G
      exact Fin.forall_fin_two.mpr ⟨PowerSeries.constantCoeff_X, hφ0⟩
    exact h00 ▸ hc
  have hwG (a b : ℕ) (hne : MvPowerSeries.coeff (bivarIdx a b) G ≠ 0) : 2 ≤ 2 * a + b := by
    by_contra hlt
    apply hne
    rcases eq_or_ne a 0 with rfl | ha0
    · rcases eq_or_ne b 0 with rfl | hb0
      · rw [bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hG0
      · have hb1 : b = 1 := by omega
        subst hb1
        have hp := hG_pderiv
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
          zero_add] at hp
        have hb01 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = bivarIdx 0 1 :=
          Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
        simpa [hb01] using hp
    · omega
  have hvanG (k m : ℕ) (hm : 2 * k < m) :
      MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) = 0 := by
    by_contra hne
    have hw := weight_pow_sub_ge (q := 1) (e := 1) (by simpa using hwG) m k (m - 1) hne
    omega
  obtain ⟨_, htrunc⟩ := hasFormalSum_implicit_root_pderiv hφ0 hroot hα_eq one_ne_zero
  refine hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ ?_)
  · rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · have : m = 0 := by omega
      simp [this]
    · simp only [ite_eq_right (by omega : m ≠ 0), PowerSeries.coeff_smul, coeff_bivarCoeffY,
        hvanG k m (by omega), smul_zero]
  · -- Telescope `∑_{m=1}^{2k+1} [t^k y^{m-1}]((1 - ∂_y G) * G^m)`!
    have htr := congrArg (fun p : F[X] ↦ p.coeff k) (htrunc k (2 * k + 1) (by omega))
    rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k),
      PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k), map_sum] at htr
    have hYG : MvPowerSeries.C (1 : F) * MvPowerSeries.X 1 - P = G := by
      let C₂ : F →+* MvPowerSeries (Fin 2) F := MvPowerSeries.C
      have h1 : MvPowerSeries.C (1 : F) = (1 : MvPowerSeries (Fin 2) F) := C₂.map_one
      rw [h1, one_mul]; dsimp only [P]; ring
    simp only [one_pow, inv_one, one_smul, hpderivP, hYG] at htr
    -- Key identity: `[t^k y^{m-1}](∂_y G * G^m) = (m / (m + 1)) * [t^k y^m](G^{m+1})`.
    have hderiv_pow (m : ℕ) (hm1 : 1 ≤ m) :
        MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m) =
          ((m : F) * ((m : F) + 1)⁻¹) * MvPowerSeries.coeff (bivarIdx k m) (G ^ (m + 1)) := by
      have hp := congrArg (MvPowerSeries.coeff (bivarIdx k (m - 1)))
        (MvPowerSeries.pderiv_pow (i := (1 : Fin 2)) G (m + 1))
      rw [MvPowerSeries.coeff_pderiv] at hp
      have hidx : bivarIdx k (m - 1) + Finsupp.single 1 1 = bivarIdx k m := by
        ext i; fin_cases i <;> simp; omega
      have hb1 : (bivarIdx k (m - 1) 1 : F) + 1 = (m : F) := by
        rw [bivarIdx_apply_one]
        exact_mod_cast Nat.sub_add_cancel hm1
      have hcast : ((m + 1 : ℕ) : MvPowerSeries (Fin 2) F) * G ^ (m + 1 - 1) *
          MvPowerSeries.pderiv 1 G =
          MvPowerSeries.C ((m : F) + 1) * (MvPowerSeries.pderiv 1 G * G ^ m) := by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hm_c : ((m : ℕ) : MvPowerSeries (Fin 2) F) + 1 = MvPowerSeries.C ((m : F) + 1) := by
          simp
        rw [hm_c]
        ring
      rw [hidx, hb1, hcast, MvPowerSeries.coeff_C_mul] at hp
      have hm_ne : ((m : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      calc MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m)
          = ((m : F) + 1)⁻¹ * (((m : F) + 1) *
              MvPowerSeries.coeff (bivarIdx k (m - 1)) (MvPowerSeries.pderiv 1 G * G ^ m)) := by
            rw [inv_mul_cancel_left₀ hm_ne]
        _ = ((m : F) * ((m : F) + 1)⁻¹) * MvPowerSeries.coeff (bivarIdx k m) (G ^ (m + 1)) := by
            rw [← hp]; ring
    have hterm_tel (m : ℕ) (hm1 : 1 ≤ m) :
        PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
          ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m)) +
            (((m - 1 : ℕ) : F) * (m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) -
              ((m : F) * ((m : F) + 1)⁻¹) * MvPowerSeries.coeff (bivarIdx k m) (G ^ (m + 1))) := by
      rw [coeff_bivarCoeffY, sub_mul, one_mul, map_sub, hderiv_pow m hm1]
      have hm_ne : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hm_sub : ((m - 1 : ℕ) : F) = (m : F) - 1 := by
        cases m with
        | zero => omega
        | succ m' => simp
      rw [hm_sub]
      field_simp
      ring
    let f_tel : ℕ → F := fun r ↦
      (r : F) * ((r : F) + 1)⁻¹ * MvPowerSeries.coeff (bivarIdx k r) (G ^ (r + 1))
    have hsum_eq : ∑ m ∈ Icc 1 (2 * k + 1),
        PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
        ∑ m ∈ Icc 1 (2 * k + 1), ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m)) +
          (f_tel 0 - f_tel (2 * k + 1)) := by
      have hrewrite : ∑ m ∈ Icc 1 (2 * k + 1),
          PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
          ∑ m ∈ Icc 1 (2 * k + 1),
            ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) +
              (f_tel (m - 1) - f_tel m)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        rw [hterm_tel m hm1]
        have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1
        have hm_cast : ((m - 1 : ℕ) : F) + 1 = (m : F) := by exact_mod_cast hm_sub
        simp [f_tel, hm_sub, hm_cast, mul_assoc]
      rw [hrewrite, Finset.sum_add_distrib]
      congr 1
      have hrange : Icc 1 (2 * k + 1) = (range (2 * k + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        ext x
        simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, Nat.succ_pred_eq_of_pos h1⟩,
          fun ⟨y, hy, h⟩ ↦ by subst h; exact ⟨by omega, by omega⟩⟩
      rw [hrange, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
      exact Finset.sum_range_sub' f_tel (2 * k + 1)
    have hf0 : f_tel 0 = 0 := by simp [f_tel]
    have hf_top : f_tel (2 * k + 1) = 0 := by
      have hv := hvanG k (2 * k + 2) (by omega)
      simpa [f_tel] using Or.inr hv
    rw [hsum_eq, hf0, hf_top, sub_self, add_zero] at htr
    rw [htr]
    -- Drop the `m = 2 * k + 1` term since `hvanG k (2 * k + 1) (by omega) = 0`.
    have hextra : Icc 1 (2 * k + 1) = insert (2 * k + 1) (Icc 1 (2 * k)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hextra, Finset.sum_insert (by simp), hvanG k (2 * k + 1) (by omega), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
    simp [hm0, coeff_bivarCoeffY]

/-- **Flajolet--Soria power-series root formula (characteristic zero `(1 / m)` form).**
Over a field `F` of characteristic zero, if `φ(0) = 0`, `P(t, φ(t)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then `φ(t) = ∑_{m ≥ 1} (m * α ^ m)⁻¹ [y ^ (m - 1)] ((α y - P) ^ m)`. -/
theorem hasFormalSum_implicit_root_charZero {F : Type*} [Field F] [CharZero F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        ((m : F) * α ^ m)⁻¹ • bivarCoeffY (m - 1)
          ((MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) φ := by
  let G : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.C α⁻¹ * (MvPowerSeries.C α * MvPowerSeries.X 1 - P)
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hC1 : MvPowerSeries.C (1 : F) = (1 : MvPowerSeries (Fin 2) F) :=
    RingHom.map_one (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F)
  have hCmul (x y : F) :
      (MvPowerSeries.C x : MvPowerSeries (Fin 2) F) * MvPowerSeries.C y =
        MvPowerSeries.C (x * y) :=
    (RingHom.map_mul (MvPowerSeries.C : F →+* MvPowerSeries (Fin 2) F) x y).symm
  have hG_eq : G = MvPowerSeries.X 1 - MvPowerSeries.C α⁻¹ * P := by
    simp only [G, mul_sub, ← mul_assoc, hCmul, inv_mul_cancel₀ hα, hC1, one_mul]
  have hfix : G.subst ![PowerSeries.X, φ] = φ := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev, hG_eq, map_sub, map_mul,
      MvPowerSeries.substAlgHom_apply hsub_ev, MvPowerSeries.subst_X hsub_ev (1 : Fin 2),
      MvPowerSeries.substAlgHom_apply hsub_ev P, hroot, mul_zero, sub_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0 := by
    rw [hG_eq, map_sub, MvPowerSeries.pderiv_X_self, ← MvPowerSeries.smul_eq_C_mul,
      Derivation.map_smul, map_sub, map_one, MvPowerSeries.constantCoeff_smul, hα_eq,
      smul_eq_mul, inv_mul_cancel₀ hα, sub_self]
  have hmain := hasFormalSum_fixedPoint_charZero hφ0 hfix hG_pderiv
  convert hmain using 2 with m
  split_ifs with hm0
  · rfl
  · dsimp only [G]
    rw [← MvPowerSeries.smul_eq_C_mul _ α⁻¹, _root_.smul_pow, bivarCoeffY_smul, smul_smul, inv_pow,
      mul_inv_rev, mul_comm]

/-- **Positive-characteristic Flajolet--Soria series and `2 * e * (d + p ^ ℓ)` truncation.**
Over a field `F` of characteristic `p > 0`, if `P(t, y) = (y - φ(t)) ^ (p ^ ℓ * e) * Q(t, y)`
with `Nat.Coprime p e`, `1 ≤ e`, `φ(0) = 0`, and `Q(0, 0) = α ≠ 0`, then
`φ(t) ^ (p ^ ℓ) = ∑_{m ≥ 0} [y ^ (p ^ ℓ * (e * (m + 1) - 2))]
  ((e * α ^ (m + 1))⁻¹ * D_y^{(p ^ ℓ)}(P) * (α y ^ (p ^ ℓ * e) - P) ^ m)`,
and truncating the sum at `2 * e * (d + p ^ ℓ)` recovers `φ(t) ^ (p ^ ℓ)` modulo `t ^ (d + 1)`. -/
theorem hasFormalSum_implicit_root_charP {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    let term : ℕ → F⟦X⟧ := fun m ↦
      (((e : F)⁻¹ * (α ^ (m + 1))⁻¹)) •
        bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
          (bivarHasseDerivY (p ^ ℓ) P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)
    HasFormalSum term (φ ^ (p ^ ℓ)) ∧
    ∀ d : ℕ, PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ)) =
      PowerSeries.trunc (d + 1) (∑ m ∈ range (2 * e * (d + p ^ ℓ) + 1), term m) := by
  intro term
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP (MvPowerSeries (Fin 2) F) p :=
    charP_of_ringHom_injective MvPowerSeries.C MvPowerSeries.C_injective p
  have he : (e : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro hdvd
    have hg := Nat.dvd_gcd dvd_rfl hdvd
    rw [hpe.gcd_eq_one] at hg
    exact hp_prime.ne_one (Nat.dvd_one.mp hg)
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp
  obtain ⟨ψ, hψ⟩ := exists_eq_X_mul_of_constantCoeff_zero hφ0
  -- Rewrite `(y - φ) ^ (p ^ ℓ * e) = (y ^ (p ^ ℓ) - φ ^ (p ^ ℓ)) ^ e`.
  have hP_frob : P =
      (MvPowerSeries.X 1 ^ (p ^ ℓ) - (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) ^ e * Q := by
    rw [hfac, pow_mul]
    congr 2
    rw [sub_eq_add_neg, add_pow_char_pow]
    have hneg_pow :
        (-(φ.toMvPowerSeries (0 : Fin 2))) ^ (p ^ ℓ) =
          -((φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) := by
      have hpow_mv :
          (φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ) =
            (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2) := by
        rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst]
        exact (PowerSeries.subst_pow (_root_.PowerSeries.HasSubst.X (0 : Fin 2)) φ (p ^ ℓ)).symm
      rcases eq_or_ne p 2 with rfl | hp2
      · have : CharP F⟦X⟧ 2 :=
          charP_of_ringHom_injective PowerSeries.C PowerSeries.C_injective 2
        rw [CharTwo.neg_eq, CharTwo.neg_eq, hpow_mv]
      · have hodd : Odd (p ^ ℓ) := (hp_prime.odd_of_ne_two hp2).pow
        rw [hodd.neg_pow, hpow_mv]
    rw [hneg_pow, ← sub_eq_add_neg]
  have hB : ∀ a b, a < p ^ ℓ →
      MvPowerSeries.coeff (bivarIdx a b) ((φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) = 0 := by
    intro a b ha
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hb
    · rw [hψ, mul_pow]
      exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) a ha
    · rfl
  obtain ⟨hvan, hcoeff⟩ := coeff_bivarDiag_quotient_eq_sum
    (D := bivarHasseDerivY (p ^ ℓ) P) (q := p ^ ℓ) (e := e) (c := (e : F)) (α := α)
    hpℓ_pos he1 he hα hQ0 hB hP_frob
  -- Build `U_P`, `V_P`, and `S` matching `furstenberg_diagonal_charP`.
  set A : MvPowerSeries (Fin 2) F := MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)
  obtain ⟨hA_low, hA_top⟩ := bivarHasseDerivY_X_one_sub_pow_charP p φ ℓ e
  have hDP : bivarHasseDerivY (p ^ ℓ) P =
      MvPowerSeries.C (e : F) * A ^ (p ^ ℓ * (e - 1)) * Q +
        A ^ (p ^ ℓ * e) * bivarHasseDerivY (p ^ ℓ) Q := by
    rw [hfac, bivarHasseDerivY_mul]
    have hsplit : ∑ ij ∈ antidiagonal (p ^ ℓ),
        bivarHasseDerivY ij.1 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY ij.2 Q =
        bivarHasseDerivY (p ^ ℓ) (A ^ (p ^ ℓ * e)) * bivarHasseDerivY 0 Q +
          bivarHasseDerivY 0 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY (p ^ ℓ) Q := by
      have hmem1 : (p ^ ℓ, 0) ∈ antidiagonal (p ^ ℓ) :=
        HasAntidiagonal.mem_antidiagonal.mpr (add_zero _)
      have hmem2 : (0, p ^ ℓ) ∈ antidiagonal (p ^ ℓ) :=
        HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
      have hne12 : (p ^ ℓ, 0) ≠ (0, p ^ ℓ) := fun h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega
      rw [← Finset.add_sum_erase _ _ hmem1,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne12.symm, hmem2⟩)]
      have hrest : ∑ x ∈ (antidiagonal (p ^ ℓ)).erase (p ^ ℓ, 0) |>.erase (0, p ^ ℓ),
          bivarHasseDerivY x.1 (A ^ (p ^ ℓ * e)) * bivarHasseDerivY x.2 Q = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase, HasAntidiagonal.mem_antidiagonal] at hx
        have hx1_pos : 0 < x.1 := by
          rcases eq_or_ne x.1 0 with h0 | h0
          · exfalso; exact hx.1 (Prod.ext h0 (by omega))
          · omega
        have hx1_lt : x.1 < p ^ ℓ := by
          rcases eq_or_ne x.1 (p ^ ℓ) with hp' | hp'
          · exfalso; exact hx.2.1 (Prod.ext hp' (by omega))
          · omega
        rw [hA_low x.1 hx1_pos hx1_lt, zero_mul]
      rw [hrest, add_zero]
    rw [hsplit, hA_top, bivarHasseDerivY_zero, bivarHasseDerivY_zero]
  set W : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.X 0 * ψ.subst (MvPowerSeries.X 0 * MvPowerSeries.X 1)
  set U : MvPowerSeries (Fin 2) F := 1 - W
  have hblowA : bivarBlowup A = MvPowerSeries.X 1 * U := by
    rw [bivarBlowup_sub, bivarBlowup_X_one, bivarBlowup_toMvPowerSeries_zero_eq hψ]
    simp only [U, W]; ring
  have hU_const : MvPowerSeries.constantCoeff U = 1 := by simp [U, W]
  let V : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U 1
  have hUV : U * V = 1 := MvPowerSeries.mul_invOfUnit U 1 (by simp [hU_const])
  have hVU : V * U = 1 := mul_comm V U ▸ hUV
  set U_P : MvPowerSeries (Fin 2) F := U ^ (p ^ ℓ * e) * bivarBlowup Q
  have hUP : bivarBlowup P = MvPowerSeries.X 1 ^ (p ^ ℓ * e) * U_P := by
    rw [hfac, bivarBlowup_mul, bivarBlowup_pow, hblowA, mul_pow, mul_assoc]
  have hUP0 : MvPowerSeries.constantCoeff U_P = α := by
    simp [U_P, hU_const, constantCoeff_bivarBlowup, hQ0]
  let V_P : MvPowerSeries (Fin 2) F := MvPowerSeries.invOfUnit U_P (Units.mk0 α hα)
  have hUV_P : U_P * V_P = 1 := MvPowerSeries.mul_invOfUnit U_P (Units.mk0 α hα) (by simp [hUP0])
  let Qinv : MvPowerSeries (Fin 2) F := Q.invOfUnit (Units.mk0 α hα)
  set S : MvPowerSeries (Fin 2) F :=
    (MvPowerSeries.X 1 * V) ^ (p ^ ℓ) +
      MvPowerSeries.C (e : F)⁻¹ *
        (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) * bivarBlowup (bivarHasseDerivY (p ^ ℓ) Q * Qinv))
  have hS_diag : bivarDiag S = φ ^ (p ^ ℓ) := by
    rw [bivarDiag_add, bivarDiag_pow_char_pow p (MvPowerSeries.X 1 * V) ℓ,
      bivarDiag_X_one_mul_inv_one_sub ψ V hUV, ← MvPowerSeries.smul_eq_C_mul, bivarDiag_smul,
      bivarDiag_X_one_pow_mul_bivarBlowup _ (by omega : 1 ≤ 2 * p ^ ℓ), smul_zero, add_zero, hψ]
  have hS_eq : MvPowerSeries.X 1 ^ (2 * p ^ ℓ) * bivarBlowup (bivarHasseDerivY (p ^ ℓ) P) =
      S * (MvPowerSeries.C (e : F) * bivarBlowup P) := by
    have he_add : p ^ ℓ * (e - 1) + p ^ ℓ = p ^ ℓ * e := by
      cases e with
      | zero => omega
      | succ e' => simp [Nat.mul_succ]
    have hdP_blow : bivarBlowup (bivarHasseDerivY (p ^ ℓ) P) =
        MvPowerSeries.C (e : F) *
            (MvPowerSeries.X 1 ^ (p ^ ℓ * (e - 1)) * U ^ (p ^ ℓ * (e - 1))) * bivarBlowup Q +
          MvPowerSeries.X 1 ^ (p ^ ℓ * e) * U ^ (p ^ ℓ * e) *
            bivarBlowup (bivarHasseDerivY (p ^ ℓ) Q) := by
      rw [hDP, bivarBlowup_add, bivarBlowup_mul, bivarBlowup_mul, bivarBlowup_C, bivarBlowup_pow,
        bivarBlowup_mul, bivarBlowup_pow, hblowA, mul_pow, mul_pow]
    have hQQinv : bivarBlowup Q * bivarBlowup Qinv = 1 := by
      rw [← bivarBlowup_mul, MvPowerSeries.mul_invOfUnit Q (Units.mk0 α hα) (by simp [hQ0]),
        bivarBlowup_one]
    have hU_pow : V ^ (p ^ ℓ) * U ^ (p ^ ℓ * e) = U ^ (p ^ ℓ * (e - 1)) := by
      rw [← he_add, add_comm, pow_add, ← mul_assoc, ← mul_pow, hVU, one_pow, one_mul]
    have hX_pow :
        (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) F) ^ (p ^ ℓ) * MvPowerSeries.X 1 ^ (p ^ ℓ * e) =
        MvPowerSeries.X 1 ^ (2 * p ^ ℓ) * MvPowerSeries.X 1 ^ (p ^ ℓ * (e - 1)) := by
      rw [← pow_add, ← pow_add, ← he_add]
      congr 1; omega
    have he_inv : (MvPowerSeries.C (e : F)⁻¹ : MvPowerSeries (Fin 2) F) *
        MvPowerSeries.C (e : F) = 1 := by
      let C₂ : F →+* MvPowerSeries (Fin 2) F := MvPowerSeries.C
      change C₂ (e : F)⁻¹ * C₂ (e : F) = 1
      rw [← map_mul, inv_mul_cancel₀ he, map_one]
    rw [hdP_blow, hUP]
    simp only [S, U_P, mul_pow, bivarBlowup_mul]
    calc MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
          (MvPowerSeries.C (e : F) *
              (MvPowerSeries.X 1 ^ (p ^ ℓ * (e - 1)) * U ^ (p ^ ℓ * (e - 1))) * bivarBlowup Q +
            MvPowerSeries.X 1 ^ (p ^ ℓ * e) * U ^ (p ^ ℓ * e) *
              bivarBlowup (bivarHasseDerivY (p ^ ℓ) Q))
        = MvPowerSeries.C (e : F) *
            (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) * MvPowerSeries.X 1 ^ (p ^ ℓ * (e - 1))) *
            U ^ (p ^ ℓ * (e - 1)) * bivarBlowup Q +
          (MvPowerSeries.C (e : F)⁻¹ * MvPowerSeries.C (e : F)) *
            MvPowerSeries.X 1 ^ (2 * p ^ ℓ) * MvPowerSeries.X 1 ^ (p ^ ℓ * e) *
            U ^ (p ^ ℓ * e) * bivarBlowup (bivarHasseDerivY (p ^ ℓ) Q) *
            (bivarBlowup Qinv * bivarBlowup Q) := by
          rw [he_inv, mul_comm (bivarBlowup Qinv), hQQinv]
          ring
      _ = (MvPowerSeries.X 1 ^ (p ^ ℓ) * V ^ (p ^ ℓ) + MvPowerSeries.C (e : F)⁻¹ *
            (MvPowerSeries.X 1 ^ (2 * p ^ ℓ) *
              (bivarBlowup (bivarHasseDerivY (p ^ ℓ) Q) * bivarBlowup Qinv))) *
          (MvPowerSeries.C (e : F) *
            (MvPowerSeries.X 1 ^ (p ^ ℓ * e) * (U ^ (p ^ ℓ * e) * bivarBlowup Q))) := by
          rw [← hX_pow, ← hU_pow]
          ring
  refine ⟨hasFormalSum_of_support_subset_finset
    (fun k ↦ range (2 * e * (k + p ^ ℓ) + 1))
    (fun k m hm ↦ hvan k m (by rw [mem_range] at hm; omega))
    (fun k ↦ ?_), fun d ↦ ?_⟩
  · have h1 := hcoeff k (2 * e * (k + p ^ ℓ)) le_rfl U_P hUP hUP0 V_P hUV_P S hS_eq
    rw [hS_diag] at h1
    exact h1.symm
  · ext k
    simp only [PowerSeries.coeff_trunc]
    split_ifs with hk
    · have hle : 2 * e * (k + p ^ ℓ) ≤ 2 * e * (d + p ^ ℓ) := by gcongr; omega
      have h1 := hcoeff k (2 * e * (d + p ^ ℓ)) hle U_P hUP hUP0 V_P hUV_P S hS_eq
      rw [hS_diag] at h1
      rw [h1, map_sum]
      rfl
    · rfl

/-- Standalone corollary for the `2 * e * (d + p ^ ℓ)` truncation in positive characteristic. -/
theorem trunc_implicit_root_charP_eq_sum {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (he1 : 1 ≤ e) (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) (d : ℕ) :
    PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ)) =
      PowerSeries.trunc (d + 1) (∑ m ∈ range (2 * e * (d + p ^ ℓ) + 1),
        (((e : F)⁻¹ * (α ^ (m + 1))⁻¹)) •
          bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
            (bivarHasseDerivY (p ^ ℓ) P *
              (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)) := by
  exact (hasFormalSum_implicit_root_charP hp he1 hpe hφ0 hQ0 hα hfac).2 d

end ImplicitSeries

end PaperLib.PowerSeries
