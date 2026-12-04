/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import PaperLib.RingTheory.PowerSeries.ImplicitRootSeries

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Hensel Lifting and Linear Power-Series Factorization

This module establishes Hensel lifting of simple univariate roots to formal power series roots and
the complete linear factorization $f(t, y) = \prod_{\alpha \in Z} (y - \varphi_\alpha(t))$ in
`(L⟦X⟧)[Y]` for monic bivariate polynomials with separable specialization $f(0, y)$, inside
`namespace PaperLib.PowerSeries`.

## Main definitions

* `PaperLib.PowerSeries.bivarPolyToPowerSeries`,
  `PaperLib.PowerSeries.bivarPolyToPowerSeriesPoly`: canonical embeddings of `R[X][Y]` into
  `MvPowerSeries (Fin 2) R` and `(R⟦X⟧)[Y]`.
* `PaperLib.PowerSeries.henselRoot`: the unique formal power series root $\varphi_\alpha(t)$ with
  constant term $\alpha$ lifting a simple root $\alpha$ of $f(0, y)$.

## Main results

* `PaperLib.PowerSeries.existsUnique_powerSeries_root`,
  `PaperLib.PowerSeries.henselRoot_spec`,
  `PaperLib.PowerSeries.henselRoot_unique`: existence and uniqueness of lifted power series roots.
* `PaperLib.PowerSeries.prod_X_sub_C_henselRoot`: complete linear factorization in `(L⟦X⟧)[Y]` when
  `f(0, y)` is separable.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press
  (2013), Chapter 15. `ISBN 978-1-107-03903-2`.
-/

public section

namespace PaperLib.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries


/-! ### Hensel lifting and factorization of monic bivariate polynomials into power series -/

section HenselFactorization

open scoped Polynomial.Bivariate

/-- Embed a bivariate polynomial `f : R[X][Y]` (`(R[t])[y]`) into `MvPowerSeries (Fin 2) R`. -/
noncomputable def bivarPolyToPowerSeries {R : Type*} [CommSemiring R] :
    R[X][Y] →+* MvPowerSeries (Fin 2) R :=
  Polynomial.eval₂RingHom
    ((MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := R)).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)))
    (MvPowerSeries.X 1)

/-- Evaluating `f : K[X][Y]` in `(L⟦X⟧)[Y]` via `algebraMap K L` and
`Polynomial.coeToPowerSeries.ringHom`. -/
noncomputable def bivarPolyToPowerSeriesPoly {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (f : K[X][Y]) : (L⟦X⟧)[X] :=
  f.map ((Polynomial.coeToPowerSeries.ringHom (R := L)).comp
    (Polynomial.mapRingHom (algebraMap K L)))

@[simp] theorem bivarPolyToPowerSeries_X {R : Type*} [CommSemiring R] :
    bivarPolyToPowerSeries (Polynomial.X : R[X][Y]) = MvPowerSeries.X 1 := by
  simp [bivarPolyToPowerSeries]

@[simp] theorem bivarPolyToPowerSeries_C_C {R : Type*} [CommSemiring R] (c : R) :
    bivarPolyToPowerSeries (Polynomial.C (Polynomial.C c)) = MvPowerSeries.C c := by
  simp [bivarPolyToPowerSeries]

@[simp] theorem bivarPolyToPowerSeries_C_X {R : Type*} [CommSemiring R] :
    bivarPolyToPowerSeries (Polynomial.C (Polynomial.X : R[X])) = MvPowerSeries.X 0 := by
  simp [bivarPolyToPowerSeries]

theorem coeff_bivarPolyToPowerSeries {R : Type*} [CommRing R] (f : R[X][Y]) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (bivarPolyToPowerSeries f) = (f.coeff b).coeff a := by
  classical
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial k r =>
    rw [bivarPolyToPowerSeries, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      RingHom.comp_apply]
    have hr : MvPolynomial.coeToMvPowerSeries.ringHom
        (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) r) =
        (Polynomial.coeToPowerSeries.ringHom r).toMvPowerSeries (0 : Fin 2) := by
      induction r using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | monomial j c =>
        ext e
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeff_coe,
          eq_bivarIdx e, coeff_toMvPowerSeries_zero]
        have hmon : (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ j :
            MvPolynomial (Fin 2) R) = MvPolynomial.monomial (bivarIdx j 0) c := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
          refine congrArg (fun u => MvPolynomial.monomial u c) ?_
          ext l; fin_cases l <;> simp
        rw [hmon, MvPolynomial.coeff_monomial]
        by_cases he1 : e 1 = 0
        · rw [ite_eq_left he1, Polynomial.coeToPowerSeries.ringHom_apply,
            Polynomial.coeff_coe, Polynomial.coeff_monomial]
          by_cases hj : j = e 0
          · subst hj
            rw [Finsupp.single_eq_same, ite_eq_left]
            ext l; fin_cases l <;> simp [he1]
          · rw [Finsupp.single_eq_of_ne (Ne.symm hj), ite_eq_right]
            intro h
            have h0 := DFunLike.congr_fun h 0
            exact hj (by simpa using h0)
        · rw [ite_eq_right he1, ite_eq_right]
          intro h
          have h1 := DFunLike.congr_fun h 1
          exact he1 (by simpa [eq_comm] using h1)
    have hX1_pow : (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) ^ k =
        MvPowerSeries.monomial (Finsupp.single 1 k) 1 := by
      rw [MvPowerSeries.X, MvPowerSeries.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hr, MvPowerSeries.coeff_mul, Polynomial.coeff_monomial]
    by_cases hkb : k = b
    · subst hkb
      rw [Finsupp.single_eq_same, Finset.sum_eq_single (bivarIdx a 0, Finsupp.single 1 k)]
      · rw [coeff_toMvPowerSeries_zero, ite_eq_left rfl,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
          hX1_pow, MvPowerSeries.coeff_monomial, ite_eq_left rfl, mul_one]
      · intro uv huv hne
        rw [HasAntidiagonal.mem_antidiagonal] at huv
        rw [hX1_pow, MvPowerSeries.coeff_monomial]
        split_ifs with hu2
        · exfalso; apply hne; apply Prod.ext _ hu2
          ext l; fin_cases l
          · have h0 := DFunLike.congr_fun huv 0
            simpa [hu2] using h0
          · have h1 := DFunLike.congr_fun huv 1
            have h1' : uv.1 1 + k = k := by simpa [hu2] using h1
            simp only [Fin.mk_one, Fin.isValue, bivarIdx_apply_one]
            omega
        · rw [mul_zero]
      · intro hnot; exfalso; apply hnot
        rw [HasAntidiagonal.mem_antidiagonal]
        ext l; fin_cases l <;> simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hkb), Polynomial.coeff_zero]
      refine Finset.sum_eq_zero fun uv huv => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at huv
      rw [hX1_pow, MvPowerSeries.coeff_monomial]
      split_ifs with hu2
      · rw [eq_bivarIdx uv.1, coeff_toMvPowerSeries_zero, ite_eq_right, zero_mul]
        have h1 := DFunLike.congr_fun huv 1
        simp [hu2] at h1
        omega
      · rw [mul_zero]

theorem coeff_bivarPolyToPowerSeriesPoly {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (f : K[X][Y]) (k : ℕ) :
    (bivarPolyToPowerSeriesPoly (L := L) f).coeff k =
      Polynomial.coeToPowerSeries.ringHom ((f.coeff k).map (algebraMap K L)) := by
  simp [bivarPolyToPowerSeriesPoly]

theorem bivarPolyToPowerSeriesPoly_mul {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (f g : K[X][Y]) :
    bivarPolyToPowerSeriesPoly (L := L) (f * g) =
      bivarPolyToPowerSeriesPoly (L := L) f * bivarPolyToPowerSeriesPoly (L := L) g := by
  simp [bivarPolyToPowerSeriesPoly]

theorem map_bivarPolyToPowerSeriesPoly {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] (f : K[X][Y]) :
    (bivarPolyToPowerSeriesPoly (K := K) (L := K) f).map (PowerSeries.map (algebraMap K L)) =
      bivarPolyToPowerSeriesPoly (K := K) (L := L) f := by
  simp only [bivarPolyToPowerSeriesPoly, Polynomial.map_map, Algebra.algebraMap_self,
    Polynomial.mapRingHom_id, RingHom.comp_id]
  congr 1
  apply Polynomial.ringHom_ext <;> simp

theorem bivarPolyToPowerSeriesPoly_monic {K L : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {f : K[X][Y]} (hf : f.Monic) :
    (bivarPolyToPowerSeriesPoly (L := L) f).Monic :=
  hf.map _

theorem natDegree_bivarPolyToPowerSeriesPoly_of_monic {K L : Type*} [CommSemiring K]
    [CommSemiring L] [Nontrivial L] [Algebra K L] {f : K[X][Y]} (hf : f.Monic) :
    (bivarPolyToPowerSeriesPoly (L := L) f).natDegree = f.natDegree :=
  hf.natDegree_map _

theorem bivarPolyToPowerSeriesPoly_taylor {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (a : K) (f : K[X][Y]) :
    bivarPolyToPowerSeriesPoly (L := L) (Polynomial.taylor (Polynomial.C a) f) =
      Polynomial.taylor (PowerSeries.C (algebraMap K L a))
        (bivarPolyToPowerSeriesPoly (L := L) f) := by
  simp only [bivarPolyToPowerSeriesPoly, Polynomial.map_taylor]
  congr 1
  simp

theorem constantCoeff_pderiv_bivarPolyToPowerSeries_taylor {K : Type*} [CommRing K]
    (f : K[X][Y]) (α : K) :
    MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv 1 (bivarPolyToPowerSeries (Polynomial.taylor (Polynomial.C α) f))) =
      (f.map (Polynomial.evalRingHom 0)).derivative.eval α := by
  set P : MvPowerSeries (Fin 2) K := bivarPolyToPowerSeries (Polynomial.taylor (Polynomial.C α) f)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
  have h01 : (0 : Fin 2 →₀ ℕ) 1 = 0 := rfl
  rw [zero_add, h01, Nat.cast_zero, zero_add, mul_one]
  have hsub_y : MvPowerSeries.HasSubst ![(0 : K⟦X⟧), PowerSeries.X] :=
    MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.zero'
      _root_.PowerSeries.HasSubst.X'
  rw [← MvPowerSeries.coeff_subst_zero_X P 1]
  have hPhi : P.subst ![0, PowerSeries.X] =
      Polynomial.coeToPowerSeries.ringHom
        ((Polynomial.taylor (Polynomial.C α) f).map (Polynomial.evalRingHom 0)) := by
    let Φ : K[X][Y] →+* K⟦X⟧ :=
      (MvPowerSeries.substAlgHom (R := K) hsub_y).toRingHom.comp bivarPolyToPowerSeries
    rw [show P = bivarPolyToPowerSeries (Polynomial.taylor (Polynomial.C α) f) from rfl,
      ← MvPowerSeries.substAlgHom_apply hsub_y]
    change Φ (Polynomial.taylor (Polynomial.C α) f) = _
    have hhom : Φ =
        (Polynomial.coeToPowerSeries.ringHom (R := K)).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom 0)) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · refine RingHom.ext fun c ↦ ?_
          simp [Φ, bivarPolyToPowerSeries]
          rfl
        · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub_y (0 : Fin 2)]
      · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub_y (1 : Fin 2)]
    exact RingHom.congr_fun hhom (Polynomial.taylor (Polynomial.C α) f)
  have heval_swap (q : K[X][Y]) :
      (q.eval (Polynomial.C α)).eval 0 = (q.map (Polynomial.evalRingHom 0)).eval α := by
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
      RingHom.comp_id, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_map]
  rw [hPhi, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
    Polynomial.coeff_map, Polynomial.taylor_coeff_one, Polynomial.coe_evalRingHom,
    heval_swap f.derivative, ← Polynomial.derivative_map]

/-- Evaluating `bivarPolyToPowerSeries (f.map (mapRingHom (algebraMap K L)))` at `![X, φ]` agrees
with polynomial evaluation of `bivarPolyToPowerSeriesPoly f` at `φ : L⟦X⟧`. -/
theorem subst_bivarPolyToPowerSeries_eq_eval {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] (f : K[X][Y]) {φ : L⟦X⟧} (hφ0 : PowerSeries.constantCoeff φ = 0) :
    (bivarPolyToPowerSeries (f.map (Polynomial.mapRingHom (algebraMap K L)))).subst
      ![PowerSeries.X, φ] = (bivarPolyToPowerSeriesPoly f).eval φ := by
  have hsub : MvPowerSeries.HasSubst ![(PowerSeries.X : L⟦X⟧), φ] :=
    MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  let Φ : L[X][Y] →+* L⟦X⟧ :=
    (MvPowerSeries.substAlgHom (R := L) hsub).toRingHom.comp bivarPolyToPowerSeries
  rw [← MvPowerSeries.substAlgHom_apply hsub]
  change (Φ.comp (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K L)))) f = _
  rw [bivarPolyToPowerSeriesPoly, Polynomial.eval_map]
  have hhom : Φ.comp (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap K L))) =
      Polynomial.eval₂RingHom
        ((Polynomial.coeToPowerSeries.ringHom (R := L)).comp
          (Polynomial.mapRingHom (algebraMap K L))) φ := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · refine RingHom.ext fun c ↦ ?_
        simp [Φ, bivarPolyToPowerSeries]
        rfl
      · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub (0 : Fin 2)]
    · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub (1 : Fin 2)]
  exact RingHom.congr_fun hhom f

/-- Recursive coefficient sequence of the fixed-point equation `ψ = H(t, ψ)` when `H(0, 0) = 0` and
`(∂_y H)(0, 0) = 0`. -/
private noncomputable def fixedPointCoeff {R : Type*} [CommRing R]
    (H : MvPowerSeries (Fin 2) R) : ℕ → R
  | 0 => 0
  | n + 1 =>
    let ψ_prev : R⟦X⟧ := PowerSeries.mk fun k ↦
      if k < n + 1 then fixedPointCoeff H k else 0
    PowerSeries.coeff (n + 1) (H.subst ![PowerSeries.X, ψ_prev])
decreasing_by omega

/-- Every bivariate formal power series `H` with `H(0, 0) = 0` and `(∂_y H)(0, 0) = 0` admits a
formal power series fixed point `ψ` with `ψ(0) = 0` and `H(t, ψ(t)) = ψ(t)`. -/
theorem exists_fixedPoint_of_constantCoeff_zero {R : Type*} [CommRing R]
    {H : MvPowerSeries (Fin 2) R}
    (hH0 : MvPowerSeries.constantCoeff H = 0)
    (hH1 : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 H) = 0) :
    ∃ ψ : R⟦X⟧, PowerSeries.constantCoeff ψ = 0 ∧ H.subst ![PowerSeries.X, ψ] = ψ := by
  let ψ : R⟦X⟧ := PowerSeries.mk (fixedPointCoeff H)
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
    simp [ψ, fixedPointCoeff]
  refine ⟨ψ, hψ0, PowerSeries.ext fun k ↦ ?_⟩
  cases k with
  | zero =>
    have hsub : MvPowerSeries.HasSubst ![(PowerSeries.X : R⟦X⟧), ψ] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hψ0)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hψ0]
    change MvPowerSeries.constantCoeff (H.subst ![PowerSeries.X, ψ]) = 0
    have ha0 : ∀ i : Fin 2, MvPowerSeries.constantCoeff (![PowerSeries.X, ψ] i) = 0 :=
      Fin.forall_fin_two.mpr ⟨MvPowerSeries.constantCoeff_X (), hψ0⟩
    rw [MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hsub ha0 H, hH0, map_zero]
  | succ n =>
    rw [PowerSeries.coeff_mk, fixedPointCoeff]
    set ψ_prev : R⟦X⟧ := PowerSeries.mk fun k ↦
      if k < n + 1 then fixedPointCoeff H k else 0
    have hprev0 : PowerSeries.constantCoeff ψ_prev = 0 := by
      simp [ψ_prev, fixedPointCoeff]
    have hsub1 : MvPowerSeries.HasSubst ![(PowerSeries.X : R⟦X⟧), ψ] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hψ0)
    have hsub2 : MvPowerSeries.HasSubst ![(PowerSeries.X : R⟦X⟧), ψ_prev] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hprev0)
    change MvPowerSeries.coeff (Finsupp.single () (n + 1)) (H.subst ![PowerSeries.X, ψ]) =
      MvPowerSeries.coeff (Finsupp.single () (n + 1)) (H.subst ![PowerSeries.X, ψ_prev])
    rw [MvPowerSeries.coeff_subst hsub1, MvPowerSeries.coeff_subst hsub2]
    refine finsum_congr fun d ↦ ?_
    rw [eq_bivarIdx d]
    rcases eq_or_ne (d 0) 0 with hd0 | hd0
    · rcases eq_or_ne (d 1) 0 with hd1 | hd1
      · rw [hd0, hd1, bivarIdx_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
          hH0, zero_smul, zero_smul]
      · rcases eq_or_ne (d 1) 1 with hd11 | hd11
        · have hp0 : MvPowerSeries.coeff (bivarIdx 0 1) H = 0 := by
            have hp := hH1
            rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv,
              zero_add] at hp
            have hb01 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) = bivarIdx 0 1 :=
              Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
            simpa [hb01] using hp
          rw [hd0, hd11, hp0, zero_smul, zero_smul]
        · congr 1
          have hd_prod (u : R⟦X⟧) : (bivarIdx 0 (d 1)).prod
              (fun i e ↦ (![PowerSeries.X, u] i) ^ e) = u ^ (d 1) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Fin.prod_univ_two]
            simp
          rw [hd0, hd_prod ψ, hd_prod ψ_prev]
          obtain ⟨u₁, hu₁⟩ := exists_eq_X_mul_of_constantCoeff_zero hψ0
          obtain ⟨u₂, hu₂⟩ := exists_eq_X_mul_of_constantCoeff_zero hprev0
          obtain ⟨Δ, hΔ⟩ : PowerSeries.X ^ (n + 1) ∣ ψ - ψ_prev := by
            rw [PowerSeries.X_pow_dvd_iff]
            intro m hm
            simp only [ψ, ψ_prev, map_sub, PowerSeries.coeff_mk, ite_eq_left hm, sub_self]
          have hdvd_pow : PowerSeries.X ^ (n + 2) ∣ ψ ^ (d 1) - ψ_prev ^ (d 1) := by
            have hb2 : 2 ≤ d 1 := by omega
            obtain ⟨K, hK⟩ : u₁ - u₂ ∣ u₁ ^ (d 1) - u₂ ^ (d 1) :=
              sub_dvd_pow_sub_pow u₁ u₂ (d 1)
            have hdiff_u : PowerSeries.X ^ n ∣ u₁ - u₂ := by
              rw [PowerSeries.X_pow_dvd_iff]
              intro m hm
              have hm1 : m + 1 < n + 1 := by omega
              have hc := (PowerSeries.X_pow_dvd_iff.mp ⟨Δ, hΔ⟩) (m + 1) hm1
              rw [hu₁, hu₂, ← mul_sub, PowerSeries.coeff_succ_X_mul] at hc
              exact hc
            obtain ⟨Δ', hΔ'⟩ := hdiff_u
            have heq_pow : ψ ^ (d 1) - ψ_prev ^ (d 1) =
                PowerSeries.X ^ (d 1 + n) * (Δ' * K) := by
              rw [hu₁, hu₂, mul_pow, mul_pow, ← mul_sub, hK, hΔ', pow_add]
              ring
            rw [heq_pow]
            exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega)) _
          have hzero := (PowerSeries.X_pow_dvd_iff.mp hdvd_pow) (n + 1) (Nat.lt_succ_self (n + 1))
          rwa [map_sub, sub_eq_zero] at hzero
    · -- `d 0 ≥ 1`: `(X : R⟦X⟧) ^ (d 0) * (ψ ^ (d 1) - ψ_prev ^ (d 1))` is divisible by
      -- `X ^ 1 * X ^ (n + 1) = X ^ (n + 2)`!
      congr 1
      have hd_prod (u : R⟦X⟧) : (bivarIdx (d 0) (d 1)).prod
          (fun i e ↦ (![PowerSeries.X, u] i) ^ e) = PowerSeries.X ^ (d 0) * u ^ (d 1) := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_two]
        simp
      rw [hd_prod ψ, hd_prod ψ_prev]
      obtain ⟨Δ, hΔ⟩ : PowerSeries.X ^ (n + 1) ∣ ψ - ψ_prev := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        simp only [ψ, ψ_prev, map_sub, PowerSeries.coeff_mk, ite_eq_left hm, sub_self]
      obtain ⟨K, hK⟩ : ψ - ψ_prev ∣ ψ ^ (d 1) - ψ_prev ^ (d 1) :=
        sub_dvd_pow_sub_pow ψ ψ_prev (d 1)
      have hdvd_prod : PowerSeries.X ^ (n + 2) ∣
          PowerSeries.X ^ (d 0) * ψ ^ (d 1) - PowerSeries.X ^ (d 0) * ψ_prev ^ (d 1) := by
        have hrew : PowerSeries.X ^ (d 0) * (PowerSeries.X ^ (n + 1) * Δ * K) =
            PowerSeries.X ^ (d 0 + (n + 1)) * (Δ * K) := by
          rw [pow_add]
          ring
        rw [← mul_sub, hK, hΔ, hrew]
        exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X (by omega)) (Δ * K)
      have hzero := (PowerSeries.X_pow_dvd_iff.mp hdvd_prod) (n + 1) (Nat.lt_succ_self (n + 1))
      rwa [map_sub, sub_eq_zero] at hzero

/-- **Existence and uniqueness of Hensel power-series root lifting** for a simple root `α ∈ L` of
`f(0, y)` where `f : K[X][Y]`. -/
theorem existsUnique_powerSeries_root {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X][Y]) {α : L}
    (hroot0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α ≠ 0) :
    ∃! φ : L⟦X⟧, PowerSeries.constantCoeff φ = α ∧
      (bivarPolyToPowerSeriesPoly f).eval φ = 0 := by
  set fL : L[X][Y] := f.map (Polynomial.mapRingHom (algebraMap K L))
  set fL_shift : L[X][Y] := Polynomial.taylor (Polynomial.C α) fL
  set P : MvPowerSeries (Fin 2) L := bivarPolyToPowerSeries fL_shift
  -- Compute `P(0, 0) = 0` and `(∂_y P)(0, 0) = f_0'(α) ≠ 0`.
  have hf0_eq : (f.map (Polynomial.evalRingHom 0)).map (algebraMap K L) =
      fL.map (Polynomial.evalRingHom 0) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply Polynomial.ringHom_ext <;> simp
  have heval_swap (q : L[X][Y]) :
      (q.eval (Polynomial.C α)).eval 0 = (q.map (Polynomial.evalRingHom 0)).eval α := by
    rw [← Polynomial.coe_evalRingHom, ← Polynomial.eval₂_id, Polynomial.hom_eval₂,
      RingHom.comp_id, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_map]
  have hP00 : MvPowerSeries.constantCoeff P = 0 := by
    have hsub0 : MvPowerSeries.HasSubst ![(PowerSeries.X : L⟦X⟧), 0] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        _root_.PowerSeries.HasSubst.zero'
    have h1 : MvPowerSeries.constantCoeff P =
        PowerSeries.constantCoeff (P.subst ![PowerSeries.X, 0]) := by
      symm
      refine MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hsub0 ?_ P
      exact Fin.forall_fin_two.mpr ⟨MvPowerSeries.constantCoeff_X (), by simp⟩
    have h2 : P.subst ![PowerSeries.X, 0] =
        (bivarPolyToPowerSeriesPoly (K := L) (L := L) fL_shift).eval 0 := by
      have heq := subst_bivarPolyToPowerSeries_eq_eval (K := L) (L := L) fL_shift
        (φ := (0 : L⟦X⟧)) (by simp)
      simpa [Algebra.algebraMap_self, Polynomial.mapRingHom_id, Polynomial.map_id] using heq
    rw [h1, h2, bivarPolyToPowerSeriesPoly, Polynomial.eval_map, Polynomial.eval₂_at_zero]
    dsimp only [fL_shift]
    rw [Polynomial.taylor_coeff_zero, RingHom.comp_apply,
      Algebra.algebraMap_self, Polynomial.mapRingHom_id, RingHom.id_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero, heval_swap fL, ← hf0_eq]
    exact hroot0
  have hP_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) =
      ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv]
    have h01 : (0 : Fin 2 →₀ ℕ) 1 = 0 := rfl
    rw [zero_add, h01, Nat.cast_zero, zero_add, mul_one]
    have hsub_y : MvPowerSeries.HasSubst ![(0 : L⟦X⟧), PowerSeries.X] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.zero'
        _root_.PowerSeries.HasSubst.X'
    have h1 := (MvPowerSeries.coeff_subst_zero_X P 1).symm
    rw [h1]
    have hPhi : P.subst ![0, PowerSeries.X] =
        Polynomial.coeToPowerSeries.ringHom (fL_shift.map (Polynomial.evalRingHom 0)) := by
      let Φ : L[X][Y] →+* L⟦X⟧ :=
        (MvPowerSeries.substAlgHom (R := L) hsub_y).toRingHom.comp bivarPolyToPowerSeries
      rw [show P = bivarPolyToPowerSeries fL_shift from rfl,
        ← MvPowerSeries.substAlgHom_apply hsub_y]
      change Φ fL_shift = _
      have hhom : Φ =
        (Polynomial.coeToPowerSeries.ringHom (R := L)).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom 0)) := by
        apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · refine RingHom.ext fun c ↦ ?_
            simp [Φ, bivarPolyToPowerSeries]
            rfl
          · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub_y (0 : Fin 2)]
        · simp [Φ, bivarPolyToPowerSeries, MvPowerSeries.subst_X hsub_y (1 : Fin 2)]
      exact RingHom.congr_fun hhom fL_shift
    rw [hPhi, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.coeff_map]
    dsimp only [fL_shift]
    rw [Polynomial.taylor_coeff_one, Polynomial.coe_evalRingHom, heval_swap fL.derivative,
      ← Polynomial.derivative_map, ← hf0_eq]
  set c := ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α
  have hc : c ≠ 0 := hderiv0
  have hshift_iff (φ : L⟦X⟧) (hφ : PowerSeries.constantCoeff φ = α) :
      (bivarPolyToPowerSeriesPoly f).eval φ = 0 ↔
        P.subst ![PowerSeries.X, φ - PowerSeries.C α] = 0 := by
    have hψ0 : PowerSeries.constantCoeff (φ - PowerSeries.C α) = 0 := by simp [hφ]
    have heq := subst_bivarPolyToPowerSeries_eq_eval (K := L) (L := L) fL_shift hψ0
    simp only [Algebra.algebraMap_self, Polynomial.mapRingHom_id, Polynomial.map_id] at heq
    simp only [P]
    rw [heq]
    have htay : (bivarPolyToPowerSeriesPoly (K := L) (L := L) fL_shift).eval
        (φ - PowerSeries.C α) = (bivarPolyToPowerSeriesPoly f).eval φ := by
      have hmap_tay : bivarPolyToPowerSeriesPoly (K := L) (L := L) fL_shift =
          Polynomial.taylor (PowerSeries.C α) (bivarPolyToPowerSeriesPoly f) := by
        simp only [bivarPolyToPowerSeriesPoly, fL_shift, fL, Polynomial.map_taylor,
          Polynomial.map_map, Algebra.algebraMap_self, Polynomial.mapRingHom_id, RingHom.comp_id]
        have hc_eq : (Polynomial.coeToPowerSeries.ringHom (R := L)) (Polynomial.C α) =
            PowerSeries.C α := by simp
        rw [hc_eq]
      rw [hmap_tay, Polynomial.taylor_eval, sub_add_cancel]
    rw [htay]
  let H : MvPowerSeries (Fin 2) L := MvPowerSeries.X 1 - MvPowerSeries.C c⁻¹ * P
  have hH0 : MvPowerSeries.constantCoeff H = 0 := by simp [H, hP00]
  have hH1 : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 H) = 0 := by
    rw [show H = MvPowerSeries.X 1 - c⁻¹ • P by simp [H, MvPowerSeries.smul_eq_C_mul],
      map_sub, MvPowerSeries.pderiv_X_self, Derivation.map_smul, map_sub, map_one,
      MvPowerSeries.constantCoeff_smul, hP_pderiv, smul_eq_mul, inv_mul_cancel₀ hc, sub_self]
  obtain ⟨ψ₀, hψ₀0, hψ₀_fix⟩ := exists_fixedPoint_of_constantCoeff_zero hH0 hH1
  have hψ₀_root : P.subst ![PowerSeries.X, ψ₀] = 0 := by
    have hsub : MvPowerSeries.HasSubst ![(PowerSeries.X : L⟦X⟧), ψ₀] :=
      MvPowerSeries.hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hψ₀0)
    have h1 : (MvPowerSeries.substAlgHom (R := L) hsub) H = ψ₀ := by
      rwa [MvPowerSeries.substAlgHom_apply]
    dsimp only [H] at h1
    rw [map_sub, map_mul,
      MvPowerSeries.substAlgHom_apply hsub (MvPowerSeries.X 1),
      MvPowerSeries.subst_X hsub (1 : Fin 2),
      show (MvPowerSeries.substAlgHom (R := L) hsub) (MvPowerSeries.C c⁻¹) = PowerSeries.C c⁻¹ from
        (MvPowerSeries.substAlgHom (R := L) hsub).commutes c⁻¹,
      MvPowerSeries.substAlgHom_apply hsub P] at h1
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hmul : PowerSeries.C c⁻¹ * P.subst ![PowerSeries.X, ψ₀] = 0 := by
      linear_combination -h1
    have hmul' := congrArg (fun s ↦ PowerSeries.C c * s) hmul
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, mul_zero] at hmul'
    exact hmul'
  refine ⟨ψ₀ + PowerSeries.C α, ⟨by simp [hψ₀0], ?_⟩, fun φ ⟨hφ_c, hφ_r⟩ ↦ ?_⟩
  · rw [hshift_iff _ (by simp [hψ₀0]), add_sub_cancel_right]
    exact hψ₀_root
  · have hφ_sub0 : PowerSeries.constantCoeff (φ - PowerSeries.C α) = 0 := by simp [hφ_c]
    have hφ_root : P.subst ![PowerSeries.X, φ - PowerSeries.C α] = 0 :=
      (hshift_iff φ hφ_c).mp hφ_r
    have hs1 := (hasFormalSum_implicit_root_pderiv hφ_sub0 hφ_root hP_pderiv hc).1
    have hs2 := (hasFormalSum_implicit_root_pderiv hψ₀0 hψ₀_root hP_pderiv hc).1
    have heq := hs1.unique hs2
    linear_combination heq

/-- Canonical Hensel power-series root `φ_α(t) ∈ L⟦X⟧` attached to `f : K[X][Y]` and `α ∈ L`
(equal to `PowerSeries.C α` if `α` is not a simple root of `f(0, y)`). -/
noncomputable def henselRoot {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X][Y]) (α : L) : L⟦X⟧ :=
  @dite _ _ (Classical.propDecidable
    (((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).eval α = 0 ∧
      ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α ≠ 0))
    (fun h => (existsUnique_powerSeries_root f h.1 h.2).choose)
    (fun _ => PowerSeries.C α)

/-- Specification of `henselRoot`: constant term `α` and zero of `f(t, y)`. -/
theorem henselRoot_spec {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X][Y]) {α : L}
    (hroot0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α ≠ 0) :
    PowerSeries.constantCoeff (henselRoot f α) = α ∧
      (bivarPolyToPowerSeriesPoly f).eval (henselRoot f α) = 0 := by
  unfold henselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_powerSeries_root f hroot0 hderiv0).choose_spec.1

/-- Uniqueness of `henselRoot` among all `φ ∈ L⟦X⟧` with `φ(0) = α` and `f(t, φ(t)) = 0`. -/
theorem henselRoot_unique {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X][Y]) {α : L}
    (hroot0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).eval α = 0)
    (hderiv0 : ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).derivative.eval α ≠ 0)
    {φ : L⟦X⟧} (hφ0 : PowerSeries.constantCoeff φ = α)
    (hφ_eval : (bivarPolyToPowerSeriesPoly f).eval φ = 0) :
    φ = henselRoot f α := by
  unfold henselRoot
  rw [dite_eq_left ⟨hroot0, hderiv0⟩]
  exact (existsUnique_powerSeries_root f hroot0 hderiv0).choose_spec.2 φ ⟨hφ0, hφ_eval⟩

/-- **Complete linear factorization into power series.**
If `f(t, y) ∈ K[t][y]` is monic in `y` and `f(0, y)` is separable over `K`, then over any
algebraically closed extension `L` of `K`, `f(t, y)` factors in `(L⟦X⟧)[Y]` as
`∏ α ∈ Z, (Y - C (henselRoot f α))`, where `Z` is the set of roots of `f(0, y)` in `L`. -/
theorem prod_X_sub_C_henselRoot {K L : Type*} [Field K] [Field L] [IsAlgClosed L] [Algebra K L]
    {f : K[X][Y]} (hmon : f.Monic) (hsep : (f.map (Polynomial.evalRingHom 0)).Separable) :
    let Z := @Multiset.toFinset L (Classical.decEq L)
      ((f.map (Polynomial.evalRingHom 0)).map (algebraMap K L)).roots
    bivarPolyToPowerSeriesPoly f =
      ∏ α ∈ Z, (Polynomial.X - Polynomial.C (henselRoot f α) : (L⟦X⟧)[X]) := by
  classical
  intro Z
  set f₀ : K[X] := f.map (Polynomial.evalRingHom 0)
  set f₀L : L[X] := f₀.map (algebraMap K L)
  have hf₀_mon : f₀.Monic := hmon.map (Polynomial.evalRingHom 0)
  have hf₀L_mon : f₀L.Monic := hf₀_mon.map (algebraMap K L)
  have hf₀L_sep : f₀L.Separable := hsep.map
  have hF_mon : (bivarPolyToPowerSeriesPoly f).Monic :=
    hmon.map ((Polynomial.coeToPowerSeries.ringHom (R := L)).comp
      (Polynomial.mapRingHom (algebraMap K L)))
  have hF_deg : (bivarPolyToPowerSeriesPoly f).natDegree = f.natDegree :=
    hmon.natDegree_map ((Polynomial.coeToPowerSeries.ringHom (R := L)).comp
      (Polynomial.mapRingHom (algebraMap K L)))
  have hf₀L_deg : f₀L.natDegree = f.natDegree :=
    (hf₀_mon.natDegree_map (algebraMap K L)).trans (hmon.natDegree_map (Polynomial.evalRingHom 0))
  have hsplits : f₀L.Splits := IsAlgClosed.splits f₀L
  have hnodup : f₀L.roots.Nodup := Polynomial.nodup_roots hf₀L_sep
  have hZ_card : Z.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hsplits.natDegree_eq_card_roots.symm, hf₀L_deg]
  have hZ_spec : ∀ α ∈ Z, f₀L.eval α = 0 ∧ f₀L.derivative.eval α ≠ 0 := by
    intro α hα
    have hmem : α ∈ f₀L.roots := Multiset.mem_toFinset.mp hα
    have hev : f₀L.eval α = 0 := (Polynomial.mem_roots hf₀L_mon.ne_zero).mp hmem
    refine ⟨hev, fun hder ↦ ?_⟩
    obtain ⟨u, v, huv⟩ := hf₀L_sep
    obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hev
    obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hder
    exact Polynomial.not_isUnit_X_sub_C α
      (IsUnit.of_mul_eq_one (u * q₁ + v * q₂) (by rw [hq₂, hq₁] at huv; linear_combination huv))
  have hdvd : ∀ S ⊆ Z,
      (∏ α ∈ S, (Polynomial.X - Polynomial.C (henselRoot f α) : (L⟦X⟧)[X])) ∣
        bivarPolyToPowerSeriesPoly f := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert α S hαS ih =>
      intro hSZ
      have hαZ : α ∈ Z := hSZ (mem_insert_self α S)
      have hS_sub : S ⊆ Z := fun x hx ↦ hSZ (mem_insert_of_mem hx)
      obtain ⟨Q, hQ⟩ := ih hS_sub
      have hα_root := (henselRoot_spec f (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).2
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hα_root
      have hunit : IsUnit (∏ β ∈ S, (henselRoot f α - henselRoot f β)) := by
        refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun β hβ ↦ ?_
        have hβZ : β ∈ Z := hS_sub hβ
        have hne : α ≠ β := fun heq ↦ hαS (heq ▸ hβ)
        have hc_ne : PowerSeries.constantCoeff (henselRoot f α - henselRoot f β) ≠ 0 := by
          rw [map_sub, (henselRoot_spec f (hZ_spec α hαZ).1 (hZ_spec α hαZ).2).1,
            (henselRoot_spec f (hZ_spec β hβZ).1 (hZ_spec β hβZ).2).1]
          exact sub_ne_zero.mpr hne
        exact PowerSeries.isUnit_iff_constantCoeff.mpr hc_ne.isUnit
      have hprod_eq : (∏ x ∈ S,
          (Polynomial.X - Polynomial.C (henselRoot f x)).eval (henselRoot f α)) =
          ∏ β ∈ S, (henselRoot f α - henselRoot f β) := by
        refine Finset.prod_congr rfl fun β _ ↦ ?_
        simp
      rw [hprod_eq] at hα_root
      have hQ_root : Q.eval (henselRoot f α) = 0 := hunit.mul_right_eq_zero.mp hα_root
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
      rw [Finset.prod_insert hαS, hQ, hR]
      exact ⟨R, by ring⟩
  obtain ⟨U, hU⟩ := hdvd Z Subset.rfl
  have hprod_mon : (∏ α ∈ Z, (Polynomial.X - Polynomial.C (henselRoot f α) : (L⟦X⟧)[X])).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg :
      (∏ α ∈ Z, (Polynomial.X - Polynomial.C (henselRoot f α) : (L⟦X⟧)[X])).natDegree = Z.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun α _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hU_ne : U ≠ 0 := by
    intro hU0
    rw [hU0, mul_zero] at hU
    exact hF_mon.ne_zero hU
  have hU_mon : U.Monic := by
    rw [Polynomial.Monic.def]
    calc U.leadingCoeff = 1 * U.leadingCoeff := (one_mul _).symm
      _ = (∏ α ∈ Z, (Polynomial.X - Polynomial.C (henselRoot f α) : (L⟦X⟧)[X])).leadingCoeff *
            U.leadingCoeff := by rw [hprod_mon.leadingCoeff]
      _ = (bivarPolyToPowerSeriesPoly f).leadingCoeff := by rw [← Polynomial.leadingCoeff_mul, ← hU]
      _ = 1 := hF_mon.leadingCoeff
  have hU_deg : U.natDegree = 0 := by
    have hd := hF_deg
    rw [hU, Polynomial.natDegree_mul hprod_mon.ne_zero hU_ne, hprod_deg, hZ_card] at hd
    omega
  have hU1 : U = 1 := Polynomial.eq_one_of_monic_natDegree_zero hU_mon hU_deg
  rw [hU, hU1, mul_one]

end HenselFactorization

end PaperLib.PowerSeries
