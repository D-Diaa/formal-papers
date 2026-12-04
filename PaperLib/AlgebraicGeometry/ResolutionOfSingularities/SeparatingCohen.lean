/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenNormalization
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenBasis
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenHensel
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenPerturb
import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.AdicCompletion.Newton
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.PowerSeries.AdicComplete
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Separating Cohen Noether Normalization in Dimension Two

This module proves that every two-dimensional complete Noetherian normal local domain `A` of
equicharacteristic `(0, 0)` or `(p, p)` (with arbitrary, possibly imperfect residue field `k`)
admits a finite injective local homomorphism `φ : k⟦X⟧⟦Y⟧ →+* A` surjecting onto `k` such that
the induced extension of fraction fields `Frac(k⟦X⟧⟦Y⟧) → Frac(A)` is **separable**.

## Main Result

- `AlgebraicGeometry.exists_separating_cohen_normalization_dim_two`
-/

public section

universe u

namespace AlgebraicGeometry

open IsLocalRing PaperLib.Field Polynomial
open scoped PowerSeries nonZeroDivisors

/-! ### Section 1: Positive-characteristic inductive step -/

section InductiveStep

/-- Abstract contradiction when `sepDegree φ₁ = s`: given the finite subring `M = As₁[w] ⊆ A`,
lift `φ₀` into `M`, run Hensel lifting for `α₀M ∈ M`, and extract the `w`-coordinate to deduce
`D₀ ∈ 𝔪_A^{m₀}`. -/
private theorem false_of_sepDegree_eq {R A : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] [CharP A p]
    (φ₀ : R →+* A) [Algebra R A] (hloc₁ : IsLocalHom (algebraMap R A))
    (hφ₁ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {xR yR : R} (hxR : xR ∈ maximalIdeal R) (hyR : yR ∈ maximalIdeal R)
    {u₀ : A} {N : ℕ} (huN_mem : u₀ ^ N ∈ Ideal.span {algebraMap R A xR, algebraMap R A yR})
    {e s : ℕ} (hs_pos : 0 < s)
    (hfd₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
            FiniteDimensional (FractionRing R) (FractionRing A))
    (htot₁ : totalDegree (algebraMap R A) hφ₁ = e)
    {α₀ α₁ w : A} {P₀ : R[X]}
    (hP₀_eval : P₀.eval₂ φ₀ α₀ = 0)
    (hα₁_mod2 : ((P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e)) ^ 2 ∣ α₁ - α₀)
    {K m₀ : ℕ} (hK_ge : 3 ≤ K) (hm₀_le : m₀ ≤ K - 2)
    (hα₁_sub : ((P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e)) ^ (K - 1) ∣ α₁ - α₀)
    (hα₁_root : (P₀.map (algebraMap R A)).eval α₁ = 0)
    (u_d : Aˣ)
    (hu_d : (P₀.map (algebraMap R A)).derivative.eval α₁ = P₀.derivative.eval₂ φ₀ α₀ * (u_d : A))
    (hπ₀_ne : (P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e) ≠ 0)
    (hπ₀_max : (P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e) ∈ maximalIdeal A)
    (hd₀_dvd_π₀ : P₀.derivative.eval₂ φ₀ α₀ ∣ (P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e))
    {c : Fin s → R} (hw_pow : w ^ p = ∑ j : Fin s, φ₀ (c j) * α₀ ^ (p * j.1))
    (D : R →+ R) (hm₀ : (∑ j : Fin s, φ₀ (D (c j)) * α₀ ^ (p * j.1)) ∉ maximalIdeal A ^ m₀)
    (hφ_sub : ∀ r, ((P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e)) ^ K * w ∣
      algebraMap R A r - φ₀ r)
    (hM_lift : ∀ (M : Type u) [CommRing M] [IsNoetherianRing M] [CharP M p]
      (ι : M →+* A) (_ : Function.Injective ι)
      (φ₁M : R →+* M) (_ : ι.comp φ₁M = algebraMap R A)
      (J_M : Ideal M) [IsAdicComplete J_M M]
      (_ : J_M = (maximalIdeal R).map φ₁M) (_ : J_M.map ι ≤ maximalIdeal A)
      (δM : M) (_ : ι δM = ((P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e)) ^ K * w)
      (_ : δM ∈ J_M),
      ∃ φ₀M : R →+* M, ι.comp φ₀M = φ₀ ∧
        ∀ r, δM ∣ φ₁M r - φ₀M r ∧ δM ^ 2 ∣ φ₁M r - φ₀M r - φ₀M (D r) * δM)
    (hK₁_finrank : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      Module.finrank (FractionRing R)
        (IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}) = s)
    (hK₁_le : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁} ≤
        separableClosure (FractionRing R) (FractionRing A))
    (hw_nmem_K₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      algebraMap A (FractionRing A) w ∉
        IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁})
    (hs_eq : sepDegree (algebraMap R A) hφ₁ = s) : False := by
  classical
  let φ₁ : R →+* A := algebraMap R A
  let d₀ : A := P₀.derivative.eval₂ φ₀ α₀
  let π₀ : A := (d₀ * u₀ ^ N) ^ (p ^ e)
  let γ : A := π₀ ^ K
  let δ : A := γ * w
  let D₀ : A := ∑ j : Fin s, φ₀ (D (c j)) * α₀ ^ (p * j.1)
  obtain ⟨As₁, M, _, _, _, _, _, _, _, _, ι₁, ιM, t, hι₁_inj, hιM_inj, hι₁_alg, hφ₁M, hcomp_As₁,
      hCompM, hJM_le, ht_pos, hpt_ge, α₁_1, d₁_1, π₁, y₁, wM, basM, hα₁_1, hd₁_1_def, _, hπ₁,
      hd₁_dvd_π₁, hπ₁_mem_J, hwM_eq, hwM_pow, hbasM_app⟩ :=
    exists_finite_subring_with_w_basis (p := p) φ₀ hloc₁ hφ₁ hxR hyR huN_mem hs_pos hfd₁ htot₁
      u_d hu_d hK₁_finrank hK₁_le hw_nmem_K₁ hs_eq
  have _ : ExpChar M p := ExpChar.prime hp.out
  let φ₁M : R →+* M := algebraMap R M
  let J_M : Ideal M := (maximalIdeal R).map φ₁M
  let πM : M := algebraMap As₁ M π₁
  let γM : M := πM ^ K
  let δM : M := γM * wM
  have hπM_eq : ιM πM = π₀ := by
    change (ιM.comp (algebraMap As₁ M)) π₁ = π₀; rw [hcomp_As₁, hπ₁]
  have hγM_eq : ιM γM = γ := by simp [γM, γ, hπM_eq]
  have hδM_eq : ιM δM = δ := by simp [δM, δ, hγM_eq, hwM_eq]
  have hπM_mem : πM ∈ J_M := by
    have hcomp : (algebraMap As₁ M).comp (algebraMap R As₁) = φ₁M := by
      ext r; exact (IsScalarTower.algebraMap_apply R As₁ M r).symm
    have : J_M = ((maximalIdeal R).map (algebraMap R As₁)).map (algebraMap As₁ M) := by
      rw [Ideal.map_map, hcomp]
    rw [this]; exact Ideal.mem_map_of_mem _ hπ₁_mem_J
  have hγM_mem : γM ∈ J_M := Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hπM_mem K)
  have hδM_mem : δM ∈ J_M := Ideal.mul_mem_right wM _ hγM_mem
  -- Lift `φ₀` into `M` with Taylor expansion in `M`.
  obtain ⟨φ₀M, hφ₀M, hM_taylor⟩ := hM_lift M ιM hιM_inj φ₁M hφ₁M J_M rfl hJM_le δM hδM_eq hδM_mem
  -- Hensel #2 in `M` for `α₀M`.
  have _ : IsAdicComplete (Ideal.span {πM}) M := IsAdicComplete.span_singleton_of_mem hπM_mem
  have hπM_reg : IsLeftRegular πM := fun a b h ↦ by
    have h1 := congrArg ιM h
    rw [map_mul, map_mul, hπM_eq] at h1
    exact hιM_inj (mul_left_cancel₀ hπ₀_ne h1)
  let α₁M : M := algebraMap As₁ M α₁_1
  let d₁M : M := algebraMap As₁ M d₁_1
  have hα₁M_eq : ιM α₁M = α₁ := by
    change (ιM.comp (algebraMap As₁ M)) α₁_1 = α₁; rw [hcomp_As₁, hα₁_1]
  have hP₁M_root : (P₀.map φ₁M).eval α₁M = 0 := by
    apply hιM_inj
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hφ₁M, hα₁M_eq]
    simpa [Polynomial.eval₂_eq_eval_map] using hα₁_root
  have hd₁M_eval : (P₀.map φ₁M).derivative.eval α₁M = d₁M := by
    simp only [d₁M, hd₁_1_def, Polynomial.derivative_map, Polynomial.eval_map]
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap As₁ M).comp (algebraMap R As₁) = φ₁M := by
      ext r; exact (IsScalarTower.algebraMap_apply R As₁ M r).symm
    rw [hcomp]
  have hd₁M_dvd_πM : d₁M ∣ πM := map_dvd (algebraMap As₁ M) hd₁_dvd_π₁
  have hπMK_dvd_δM : πM ^ K ∣ δM := dvd_mul_right γM wM
  have hQ_eval : πM ^ K ∣ (P₀.map φ₀M).eval α₁M := by
    rw [← sub_zero ((P₀.map φ₀M).eval α₁M), ← hP₁M_root, ← neg_sub, dvd_neg]
    exact hπMK_dvd_δM.trans
      (polynomial_eval_sub_dvd_of_coeff_dvd φ₀M φ₁M (fun r ↦ (hM_taylor r).1) P₀ α₁M)
  have hQ_deriv_dvd : (P₀.map φ₀M).derivative.eval α₁M ∣ πM ^ 1 := by
    have hsub : δM ∣ (P₀.map φ₁M).derivative.eval α₁M - (P₀.map φ₀M).derivative.eval α₁M := by
      rw [Polynomial.derivative_map, Polynomial.derivative_map]
      exact polynomial_eval_sub_dvd_of_coeff_dvd φ₀M φ₁M (fun r ↦ (hM_taylor r).1) P₀.derivative α₁M
    have hd_sub : d₁M * πM ∣ (P₀.map φ₀M).derivative.eval α₁M - d₁M := by
      conv_rhs => rw [← hd₁M_eval]
      rw [← neg_sub, dvd_neg]
      have h1 : d₁M * πM ∣ πM ^ K := by
        rw [show πM ^ K = πM * πM * πM ^ (K - 2) by rw [← pow_two, ← pow_add]; congr 1; omega]
        exact (mul_dvd_mul_right hd₁M_dvd_πM πM).trans (dvd_mul_right _ _)
      exact (h1.trans hπMK_dvd_δM).trans hsub
    obtain ⟨qM, hqM⟩ := hd_sub
    have huM : IsUnit (1 + πM * qM) :=
      Ideal.isUnit_of_sub_one_mem_jacobson (1 + πM * qM)
        (by simpa using IsAdicComplete.le_jacobson J_M (Ideal.mul_mem_right qM _ hπM_mem))
    rw [pow_one,
      show (P₀.map φ₀M).derivative.eval α₁M = d₁M * (1 + πM * qM) by linear_combination hqM]
    exact huM.mul_right_dvd.mpr hd₁M_dvd_πM
  obtain ⟨α₀M, ⟨hα₀M_mod2, hα₀M_root⟩, _⟩ :=
    TauCeti.IsAdicComplete.existsUnique_eval_eq_zero_of_dvd_pow hπM_reg hQ_deriv_dvd
      ((pow_dvd_pow πM (by omega : 2 * 1 + 1 ≤ K)).trans hQ_eval)
  have hα₀M_sub : πM ^ (K - 1) ∣ α₀M - α₁M :=
    TauCeti.pow_dvd_sub_of_eval_eq_zero_of_dvd_pow hπM_reg hQ_deriv_dvd hQ_eval hα₀M_mod2 hα₀M_root
  have hα₀M_eq : ιM α₀M = α₀ := by
    have _ : IsAdicComplete (Ideal.span {π₀}) A := IsAdicComplete.span_singleton_of_mem hπ₀_max
    have hπ₀_reg : IsLeftRegular π₀ := fun a b h ↦ mul_left_cancel₀ hπ₀_ne h
    have hP₀_deriv_dvd : (P₀.map φ₀).derivative.eval α₀ ∣ π₀ ^ 1 := by
      rw [pow_one, Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map]; exact hd₀_dvd_π₀
    have hP₀_eval0 : π₀ ^ (2 * 1 + 1) ∣ (P₀.map φ₀).eval α₀ := by
      rw [← Polynomial.eval₂_eq_eval_map, hP₀_eval]; exact dvd_zero _
    obtain ⟨u, _, huniq⟩ :=
      TauCeti.IsAdicComplete.existsUnique_eval_eq_zero_of_dvd_pow hπ₀_reg hP₀_deriv_dvd hP₀_eval0
    have h1 : α₀ = u := huniq α₀ ⟨by simp, by rw [← Polynomial.eval₂_eq_eval_map]; exact hP₀_eval⟩
    have h2 : ιM α₀M = u := by
      refine huniq (ιM α₀M) ⟨?_, ?_⟩
      · have ha : π₀ ^ 2 ∣ ιM α₀M - α₁ := by
          have := map_dvd ιM hα₀M_mod2; rwa [map_pow, hπM_eq, map_sub, hα₁M_eq] at this
        have : ιM α₀M - α₀ = (ιM α₀M - α₁) + (α₁ - α₀) := by ring
        rw [this]; exact dvd_add ha hα₁_mod2
      · have := congrArg ιM hα₀M_root
        rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂, hφ₀M] at this
        rwa [Polynomial.eval_map]
    exact h2.trans h1.symm
  -- Lift `w ^ p = ∑ φ₀(c j) α₀^{p j}` to `M` and extract `coord₁`.
  have hrelM : wM ^ p = ∑ j : Fin s, φ₀M (c j) * α₀M ^ (p * j.1) := by
    apply hιM_inj
    simp only [map_pow, map_sum, map_mul, hα₀M_eq, hwM_eq]
    simpa [← RingHom.comp_apply, hφ₀M] using hw_pow
  have hα_pow_dvd (j : Fin s) : γM * πM ^ (K - 2) ∣ α₀M ^ (p * j.1) - α₁M ^ (p * j.1) := by
    have hp_sub : πM ^ ((K - 1) * p) ∣ α₀M ^ p - α₁M ^ p := by
      rw [← sub_pow_expChar (p := p), pow_mul]; exact pow_dvd_pow_of_dvd hα₀M_sub p
    have hexp : K + (K - 2) ≤ (K - 1) * p := by
      have h2 : 2 * (K - 1) ≤ (K - 1) * p := by
        rw [mul_comm]; exact Nat.mul_le_mul_left (K - 1) hp.out.two_le
      omega
    have h1 : γM * πM ^ (K - 2) ∣ α₀M ^ p - α₁M ^ p := by
      rw [show γM * πM ^ (K - 2) = πM ^ (K + (K - 2)) by rw [pow_add]]
      exact (pow_dvd_pow πM hexp).trans hp_sub
    rw [pow_mul, pow_mul]
    exact h1.trans (sub_dvd_pow_sub_pow (α₀M ^ p) (α₁M ^ p) j.1)
  have hterm (j : Fin s) : γM * πM ^ (K - 2) ∣
      φ₀M (c j) * α₀M ^ (p * j.1) -
        (φ₁M (c j) * α₁M ^ (p * j.1) - φ₁M (D (c j)) * α₁M ^ (p * j.1) * δM) := by
    have hδ2_dvd : γM * πM ^ (K - 2) ∣ δM ^ 2 := by
      have : δM ^ 2 = (γM * πM ^ (K - 2)) * (πM ^ 2 * wM ^ 2) := by
        dsimp only [δM, γM]
        rw [show πM ^ K = πM ^ (K - 2) * πM ^ 2 by rw [← pow_add]; congr 1; omega]
        ring
      exact ⟨πM ^ 2 * wM ^ 2, this⟩
    have h1 : γM * πM ^ (K - 2) ∣ φ₀M (c j) * (α₀M ^ (p * j.1) - α₁M ^ (p * j.1)) :=
      dvd_mul_of_dvd_right (hα_pow_dvd j) _
    have h2 : γM * πM ^ (K - 2) ∣
        (φ₀M (c j) - (φ₁M (c j) - φ₀M (D (c j)) * δM)) * α₁M ^ (p * j.1) := by
      refine dvd_mul_of_dvd_left (hδ2_dvd.trans ?_) _
      rw [show φ₀M (c j) - (φ₁M (c j) - φ₀M (D (c j)) * δM) =
          -(φ₁M (c j) - φ₀M (c j) - φ₀M (D (c j)) * δM) by ring, dvd_neg]
      exact (hM_taylor (c j)).2
    have h3 : γM * πM ^ (K - 2) ∣
        (φ₁M (D (c j)) - φ₀M (D (c j))) * δM * α₁M ^ (p * j.1) := by
      have : δM ^ 2 ∣ (φ₁M (D (c j)) - φ₀M (D (c j))) * δM := by
        rw [pow_two]; exact mul_dvd_mul_right (hM_taylor (D (c j))).1 δM
      exact dvd_mul_of_dvd_left (hδ2_dvd.trans this) _
    have hsplit : φ₀M (c j) * α₀M ^ (p * j.1) -
          (φ₁M (c j) * α₁M ^ (p * j.1) - φ₁M (D (c j)) * α₁M ^ (p * j.1) * δM) =
        φ₀M (c j) * (α₀M ^ (p * j.1) - α₁M ^ (p * j.1)) +
        (φ₀M (c j) - (φ₁M (c j) - φ₀M (D (c j)) * δM)) * α₁M ^ (p * j.1) +
        (φ₁M (D (c j)) - φ₀M (D (c j))) * δM * α₁M ^ (p * j.1) := by ring
    rw [hsplit]; exact dvd_add (dvd_add h1 h2) h3
  have hsum_dvd : γM * πM ^ (K - 2) ∣ wM ^ p -
      ∑ j : Fin s, (φ₁M (c j) * α₁M ^ (p * j.1) - φ₁M (D (c j)) * α₁M ^ (p * j.1) * δM) := by
    rw [hrelM, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun j _ ↦ hterm j
  obtain ⟨gM, hgM⟩ := hsum_dvd
  let idx1 : Fin (p ^ t) := ⟨1, by omega⟩
  let coord₁ : M →ₗ[As₁] As₁ := basM.coord idx1
  have hcoord₁_alg (a : As₁) : coord₁ (algebraMap As₁ M a) = 0 := by
    have : algebraMap As₁ M a = a • basM ⟨0, by omega⟩ := by
      rw [hbasM_app, pow_zero, Algebra.smul_def, mul_one]
    have hne : (⟨0, by omega⟩ : Fin (p ^ t)) ≠ idx1 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [idx1] at hv; omega
    rw [this, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm, smul_zero]
  have hcoord₁_alg_w (a : As₁) : coord₁ (algebraMap As₁ M a * wM) = a := by
    have : algebraMap As₁ M a * wM = a • basM idx1 := by
      rw [hbasM_app, pow_one, Algebra.smul_def]
    rw [this, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hcoord₁_wp : coord₁ (wM ^ p) = 0 := by
    by_cases ht1 : t = 1
    · rw [← pow_one p, ← ht1, hwM_pow]; exact hcoord₁_alg y₁
    · have hp_lt : p < p ^ t := by
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ t := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      have hne : (⟨p, hp_lt⟩ : Fin (p ^ t)) ≠ idx1 := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [idx1] at hv
        have := hp.out.two_le; omega
      rw [show wM ^ p = basM ⟨p, hp_lt⟩ by rw [hbasM_app],
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  have hcoord_eq := congrArg coord₁ hgM
  have hsum_coord : coord₁ (∑ j : Fin s, (φ₁M (c j) * α₁M ^ (p * j.1) -
      φ₁M (D (c j)) * α₁M ^ (p * j.1) * δM)) =
      -(∑ j : Fin s, algebraMap R As₁ (D (c j)) * α₁_1 ^ (p * j.1)) * π₁ ^ K := by
    rw [map_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub]
    have hterm1 : φ₁M (c j) * α₁M ^ (p * j.1) =
        algebraMap As₁ M (algebraMap R As₁ (c j) * α₁_1 ^ (p * j.1)) := by
      simp only [φ₁M, α₁M, map_mul, map_pow]
      rw [IsScalarTower.algebraMap_apply R As₁ M]
    have hterm2 : φ₁M (D (c j)) * α₁M ^ (p * j.1) * δM =
        algebraMap As₁ M (algebraMap R As₁ (D (c j)) * α₁_1 ^ (p * j.1) * π₁ ^ K) * wM := by
      simp only [δM, γM, πM, φ₁M, α₁M, map_mul, map_pow]
      rw [IsScalarTower.algebraMap_apply R As₁ M]
      ring
    rw [hterm1, hterm2, hcoord₁_alg, hcoord₁_alg_w, zero_sub]
  have hrhs_coord : coord₁ (γM * πM ^ (K - 2) * gM) = (π₁ ^ K * π₁ ^ (K - 2)) * coord₁ gM := by
    have : γM * πM ^ (K - 2) * gM = (π₁ ^ K * π₁ ^ (K - 2)) • gM := by
      rw [Algebra.smul_def]; simp [γM, πM, map_mul, map_pow]
    rw [this, map_smul, smul_eq_mul]
  rw [map_sub, hcoord₁_wp, hsum_coord, hrhs_coord, zero_sub, neg_mul, neg_neg] at hcoord_eq
  have hD₁_eq : ∑ j : Fin s, algebraMap R As₁ (D (c j)) * α₁_1 ^ (p * j.1) =
      π₁ ^ (K - 2) * coord₁ gM := by
    apply hι₁_inj
    apply mul_right_cancel₀ (pow_ne_zero K hπ₀_ne)
    have h := congrArg ι₁ hcoord_eq
    simp only [map_mul, map_pow, hπ₁] at h ⊢
    linear_combination h
  have hD₁_mem : ∑ j : Fin s, φ₁ (D (c j)) * α₁ ^ (p * j.1) ∈ maximalIdeal A ^ (K - 2) := by
    have h := congrArg ι₁ hD₁_eq
    simp only [map_sum, map_mul, map_pow, hι₁_alg, hα₁_1, hπ₁] at h
    rw [h]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ₀_max (K - 2))
  have hD₀_mem : D₀ ∈ maximalIdeal A ^ m₀ := by
    have hδ_maxK : δ ∈ maximalIdeal A ^ K :=
      Ideal.mul_mem_right w _ (Ideal.pow_mem_pow hπ₀_max K)
    have hdiff_mem : D₀ - ∑ j : Fin s, φ₁ (D (c j)) * α₁ ^ (p * j.1) ∈
        maximalIdeal A ^ (K - 2) := by
      dsimp only [D₀]; rw [← Finset.sum_sub_distrib]
      refine sum_mem fun j _ ↦ ?_
      have heq : φ₀ (D (c j)) * α₀ ^ (p * j.1) - φ₁ (D (c j)) * α₁ ^ (p * j.1) =
          -(φ₁ (D (c j)) - φ₀ (D (c j))) * α₀ ^ (p * j.1) -
          φ₁ (D (c j)) * (α₁ ^ (p * j.1) - α₀ ^ (p * j.1)) := by ring
      rw [heq]
      refine sub_mem ?_ ?_
      · obtain ⟨q, hq⟩ := hφ_sub (D (c j))
        rw [hq, neg_mul, mul_assoc]
        exact neg_mem (Ideal.mul_mem_right _ _
          (Ideal.pow_le_pow_right (by omega : K - 2 ≤ K) hδ_maxK))
      · obtain ⟨q, hq⟩ := hα₁_sub.trans (sub_dvd_pow_sub_pow α₁ α₀ (p * j.1))
        rw [hq, mul_left_comm]
        exact Ideal.mul_mem_right _ _
          (Ideal.pow_le_pow_right (by omega : K - 2 ≤ K - 1) (Ideal.pow_mem_pow hπ₀_max _))
    have h1 : D₀ = (D₀ - ∑ j : Fin s, φ₁ (D (c j)) * α₁ ^ (p * j.1)) +
        ∑ j : Fin s, φ₁ (D (c j)) * α₁ ^ (p * j.1) := by ring
    rw [h1]
    exact Ideal.pow_le_pow_right hm₀_le (add_mem hdiff_mem hD₁_mem)
  exact hm₀ hD₀_mem

/-- Main inductive step in positive characteristic: if `sepDegree φ₀ < totalDegree φ₀`, then
perturbing `(σ₀, u₀, v₀)` in a direction detecting a non-`p`-th-power coefficient strictly increases
`sepDegree` while preserving `totalDegree` and the system of parameters. -/
private theorem exists_strictly_larger_sepDegree {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] (hdim : ringKrullDim A = 2)
    {p : ℕ} [hp : Fact p.Prime] [CharP A p] [CharP (ResidueField A) p]
    {B : Set (ResidueField A)} (hB : IsPBasis (ResidueField A) p B)
    (σ₀ : ResidueField A →+* A) (hσ₀ : (residue A).comp σ₀ = RingHom.id (ResidueField A))
    {u₀ v₀ : A} (hu₀ : u₀ ∈ maximalIdeal A) (hv₀ : v₀ ∈ maximalIdeal A)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : maximalIdeal A ^ N ≤ Ideal.span {u₀, v₀})
    (hlt : sepDegree (bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀)
        (cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN).2.1 <
      totalDegree (bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀)
        (cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN).2.1) :
    ∃ (σ₁ : ResidueField A →+* A) (u₁ v₁ : A)
      (hu₁ : u₁ ∈ maximalIdeal A) (hv₁ : v₁ ∈ maximalIdeal A)
      (hσ₁ : (residue A).comp σ₁ = RingHom.id (ResidueField A))
      (hN₁ : maximalIdeal A ^ N ≤ Ideal.span {u₁, v₁}),
      totalDegree (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁)
          (cohenLift_finite_injective_free hdim σ₁ hσ₁ hu₁ hv₁ hN₁).2.1 =
        totalDegree (bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀)
          (cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN).2.1 ∧
      sepDegree (bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀)
          (cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN).2.1 <
        sepDegree (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁)
          (cohenLift_finite_injective_free hdim σ₁ hσ₁ hu₁ hv₁ hN₁).2.1 := by
  classical
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  let φ₀ : R →+* A := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
  have hcohen₀ := cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN
  have hφ₀ : Function.Injective φ₀ := hcohen₀.2.1
  have _ : CharP (PowerSeries k) p := charP_of_injective p PowerSeries.C_injective
  have _ : CharP R p := charP_of_injective p PowerSeries.C_injective
  have _ : IsIntegrallyClosed R := isIntegrallyClosed_bivariatePowerSeries k
  let e : ℕ := totalDegree φ₀ hφ₀
  let s : ℕ := sepDegree φ₀ hφ₀
  -- Step 1: Gather `φ₀`-dependent objects inside one scoped `Algebra R A := φ₀.toAlgebra` block.
  have hsetup₀ :
      ∃ (b : Fin e → A) (α₀ w : A) (P₀ : R[X]) (c : Fin s → R)
        (matC : Matrix (Fin (s + 1)) (Fin e) R) (τ : Fin (s + 1) → Fin e),
        (let _ : Algebra R A := φ₀.toAlgebra
         ∃ B₀ : Module.Basis (Fin e) R A, ⇑B₀ = b ∧
           ∀ idx i, B₀.repr (Fin.snoc (α := fun _ ↦ A) (fun j : Fin s ↦ α₀ ^ j.1) w idx) i =
             matC idx i) ∧
        (let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
         FiniteDimensional (FractionRing R) (FractionRing A)) ∧
        P₀.Monic ∧ P₀.natDegree = s ∧ P₀.eval₂ φ₀ α₀ = 0 ∧ P₀.derivative.eval₂ φ₀ α₀ ≠ 0 ∧
        w ^ p = ∑ j : Fin s, φ₀ (c j) * α₀ ^ (p * j.1) ∧
        (∃ j₀ : Fin s, ¬ ∃ r : R, r ^ p = c j₀) ∧
        (let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
         LinearIndependent (FractionRing R)
           (fun j : Fin s ↦ algebraMap A (FractionRing A) (α₀ ^ (p * j.1)))) ∧
        (matC.submatrix id τ).det ≠ 0 := by
    let _ : Algebra R A := φ₀.toAlgebra
    have ⟨hfin₀, hfree₀⟩ := hcohen₀.2.2
    let B' := Module.Free.chooseBasis R A
    let n := Fintype.card (Module.Free.ChooseBasisIndex R A)
    let Bn : Module.Basis (Fin n) R A := B'.reindex (Fintype.equivFin _)
    have hn : totalDegree φ₀ hφ₀ = n := (fracBasis_of_basis hφ₀ Bn).2.1
    let B₀ : Module.Basis (Fin e) R A := Bn.reindex (finCongr hn.symm)
    have ⟨hfd₀, _, BK₀, _, hBK₀_repr⟩ := fracBasis_of_basis hφ₀ B₀
    obtain ⟨α₀, hα₀_mem, P₀, hP₀_mon, hP₀_deg, hP₀_eval, hd₀_ne, hα₀_gen⟩ :=
      exists_primitive_integral_element hφ₀ B₀
    obtain ⟨w, c, hw_nmem, hw_pow, hnot_ppow, hli_p⟩ :=
      exists_purelyInsep_relation (p := p) hφ₀ B₀ hlt α₀ hα₀_mem hα₀_gen
    let vec₀ : Fin (s + 1) → A := Fin.snoc (fun j : Fin s ↦ α₀ ^ j.1) w
    have hvec₀_li : let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
        LinearIndependent (FractionRing R)
          (fun idx : Fin (s + 1) ↦ algebraMap A (FractionRing A) (vec₀ idx)) := by
      let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
      let K₀ := separableClosure (FractionRing R) (FractionRing A)
      let α₀K : K₀ := ⟨algebraMap A (FractionRing A) α₀, hα₀_mem⟩
      have _ : FiniteDimensional (FractionRing R) K₀ :=
        FiniteDimensional.of_injective K₀.val.toLinearMap K₀.val.injective
      let pb := IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (R := FractionRing R) α₀K)
      have hpb_dim : pb.dim = s := by
        have h1 : Module.finrank (FractionRing R) K₀ = pb.dim := by
          rw [← pb.finrank]
          exact (IntermediateField.equivOfEq hα₀_gen |>.trans
            IntermediateField.topEquiv).toLinearEquiv.finrank_eq.symm
        exact h1.symm
      let bas₀ : Module.Basis (Fin s) (FractionRing R) K₀ :=
        (pb.basis.map (IntermediateField.equivOfEq hα₀_gen |>.trans
          IntermediateField.topEquiv)).reindex (finCongr hpb_dim)
      have hbas₀_app (j : Fin s) : (bas₀ j : FractionRing A) =
          algebraMap A (FractionRing A) (α₀ ^ j.1) := by
        simp only [bas₀, Module.Basis.reindex_apply, Module.Basis.map_apply,
          PowerBasis.basis_eq_pow, finCongr_symm, finCongr_apply]
        change (α₀K ^ j.1 : FractionRing A) = _
        simp [α₀K, map_pow]
      rw [Fintype.linearIndependent_iff]
      intro f hf
      rw [Fin.sum_univ_castSucc] at hf
      simp only [vec₀, Fin.snoc_castSucc, Fin.snoc_last] at hf
      have hflast : f (Fin.last s) = 0 := by
        by_contra hne; apply hw_nmem
        have hwK : algebraMap A (FractionRing A) w = (-(f (Fin.last s))⁻¹) •
            ∑ j : Fin s, f j.castSucc • algebraMap A (FractionRing A) (α₀ ^ j.1) := by
          have h1 : f (Fin.last s) • algebraMap A (FractionRing A) w =
              -∑ j : Fin s, f j.castSucc • algebraMap A (FractionRing A) (α₀ ^ j.1) :=
            eq_neg_of_add_eq_zero_right hf
          rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [hwK]
        refine K₀.smul_mem (sum_mem fun j _ ↦ ?_)
        rw [← hbas₀_app j]; exact K₀.smul_mem (bas₀ j).2
      rw [hflast, zero_smul, add_zero] at hf
      have hrest : ∀ j : Fin s, f j.castSucc = 0 := by
        have hsumK : ∑ j : Fin s, f j.castSucc • bas₀ j = 0 := by
          apply K₀.val.injective
          change K₀.val _ = K₀.val 0
          rw [map_sum, map_zero]
          simpa [hbas₀_app] using hf
        exact Fintype.linearIndependent_iff.mp bas₀.linearIndependent _ hsumK
      intro idx; refine Fin.lastCases hflast hrest idx
    let matC : Matrix (Fin (s + 1)) (Fin e) R := fun idx i ↦ B₀.repr (vec₀ idx) i
    have hmatC_li : LinearIndependent (FractionRing R)
        (fun idx ↦ (matC.map (algebraMap R (FractionRing R))) idx) := by
      let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
      have heq : (fun idx ↦ (matC.map (algebraMap R (FractionRing R))) idx) =
          fun idx ↦ BK₀.equivFun (algebraMap A (FractionRing A) (vec₀ idx)) := by
        ext idx i
        simp only [Matrix.map_apply, Module.Basis.equivFun_apply]
        exact (hBK₀_repr (vec₀ idx) i).symm
      rw [heq]
      exact hvec₀_li.map' BK₀.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr BK₀.equivFun.injective)
    obtain ⟨τ, hΔ_ne⟩ := exists_submatrix_det_ne_zero_domain matC hmatC_li
    exact ⟨⇑B₀, α₀, w, P₀, c, matC, τ, ⟨B₀, rfl, fun _ _ ↦ rfl⟩, hfd₀,
      hP₀_mon, hP₀_deg, hP₀_eval, hd₀_ne, hw_pow, hnot_ppow, hli_p, hΔ_ne⟩
  obtain ⟨b, α₀, w, P₀, c, matC, τ, hb₀_data, hfd₀, hP₀_mon, hP₀_deg, hP₀_eval, hd₀_ne,
    hw_pow, ⟨j₀, hj₀_not_ppow⟩, hli_p, hΔ_ne⟩ := hsetup₀
  let d₀ : A := P₀.derivative.eval₂ φ₀ α₀
  let vec₀ : Fin (s + 1) → A := Fin.snoc (fun j : Fin s ↦ α₀ ^ j.1) w
  have hb₀_ex : let _ : Algebra R A := φ₀.toAlgebra; ∃ B : Module.Basis (Fin e) R A, ⇑B = b := by
    obtain ⟨B₀, hB₀, _⟩ := hb₀_data; exact ⟨B₀, hB₀⟩
  have hmatC_sum (idx : Fin (s + 1)) : ∑ i : Fin e, φ₀ (matC idx i) * b i = vec₀ idx := by
    let _ : Algebra R A := φ₀.toAlgebra
    obtain ⟨B₀, hB₀, hrep⟩ := hb₀_data
    have h := B₀.sum_repr (vec₀ idx)
    rw [hB₀] at h
    have hrep' := hrep idx
    simp_rw [← hrep']
    exact h
  let Δ : R := (matC.submatrix id τ).det
  have hφ₀Δ_ne : φ₀ Δ ≠ 0 := fun h0 ↦ hΔ_ne (hφ₀ (h0.trans (map_zero φ₀).symm))
  have hm₂_ex : ∃ m₂ : ℕ, φ₀ Δ ∉ maximalIdeal A ^ m₂ := by
    by_contra hall; push Not at hall; apply hφ₀Δ_ne
    refine IsHausdorff.haus' (I := maximalIdeal A) (x := φ₀ Δ) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]; exact hall n
  obtain ⟨m₂, hm₂⟩ := hm₂_ex
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hX0 : (PowerSeries.C PowerSeries.X : R) = 0 :=
      hφ₀ (by rw [bivariateLift_CX, h0, map_zero])
    have := congrArg (fun r : R ↦ PowerSeries.coeff 1 (PowerSeries.coeff 0 r)) hX0
    simp at this
  -- Step 2: Choose perturbation direction `D` with `D (c j₀) ≠ 0` and compute `D₀, m₀, π₀, K, δ`.
  obtain ⟨D, hDc_ne, hperturb⟩ :=
    exists_perturbation_direction (p := p) hB σ₀ hu₀ hv₀ hN1 hj₀_not_ppow
  let D₀ : A := ∑ j : Fin s, φ₀ (D (c j)) * α₀ ^ (p * j.1)
  have hD₀_ne : D₀ ≠ 0 := by
    intro h0
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₀ hφ₀).toAlgebra
    have hsumK : ∑ j : Fin s, (algebraMap R (FractionRing R) (D (c j))) •
        algebraMap A (FractionRing A) (α₀ ^ (p * j.1)) = 0 := by
      have h := congrArg (algebraMap A (FractionRing A)) h0
      rw [map_sum, map_zero] at h
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
      change fracMap φ₀ hφ₀ (algebraMap R (FractionRing R) (D (c j))) * _ = _
      rw [fracMap_algebraMap φ₀ hφ₀, map_mul]
    have hall := Fintype.linearIndependent_iff.mp hli_p _ hsumK j₀
    exact hDc_ne (IsFractionRing.injective R (FractionRing R) (hall.trans (map_zero _).symm))
  have hm₀_ex : ∃ m₀ : ℕ, D₀ ∉ maximalIdeal A ^ m₀ := by
    by_contra hall; push Not at hall; apply hD₀_ne
    refine IsHausdorff.haus' (I := maximalIdeal A) (x := D₀) fun n ↦ ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]; exact hall n
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  let π₀ : A := (d₀ * u₀ ^ N) ^ (p ^ e)
  have hπ₀_ne : π₀ ≠ 0 := pow_ne_zero _ (mul_ne_zero hd₀_ne (pow_ne_zero N hu₀_ne))
  have hπ₀_max : π₀ ∈ maximalIdeal A := by
    have huN : u₀ ^ N ∈ maximalIdeal A := Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hu₀ N)
    exact Ideal.pow_le_self (pow_ne_zero e hp.out.ne_zero)
      (Ideal.pow_mem_pow (Ideal.mul_mem_left (maximalIdeal A) d₀ huN) (p ^ e))
  have hd₀_dvd_π₀ : d₀ ∣ π₀ :=
    (dvd_pow_self d₀ (pow_ne_zero e hp.out.ne_zero)).trans
      (pow_dvd_pow_of_dvd (dvd_mul_right d₀ _) _)
  have hdu_dvd_π₀ : d₀ * u₀ ∣ π₀ :=
    (mul_dvd_mul_left d₀ (dvd_pow_self u₀ (by omega))).trans
      (dvd_pow_self _ (pow_ne_zero e hp.out.ne_zero))
  let K : ℕ := N * (m₀ + m₂ + 5) + 5
  have hK_ge : 3 ≤ K := by dsimp only [K]; omega
  have hK_m₂ : N * (m₂ + 1) ≤ K - 1 := by
    have : N * (m₂ + 1) + 1 ≤ N * (m₀ + m₂ + 5) + 5 := by nlinarith
    dsimp only [K]; omega
  have hm₀_le : m₀ ≤ K - 2 := by
    have : m₀ + 2 ≤ N * (m₀ + m₂ + 5) + 5 := by nlinarith
    dsimp only [K]; omega
  have hN1_le_K : N + 1 ≤ K := by dsimp only [K]; nlinarith
  let γ : A := π₀ ^ K
  let δ : A := γ * w
  have hδ_maxK : δ ∈ maximalIdeal A ^ K := Ideal.mul_mem_right w _ (Ideal.pow_mem_pow hπ₀_max K)
  have hδ_mem : δ ∈ maximalIdeal A ^ (N + 1) := Ideal.pow_le_pow_right hN1_le_K hδ_maxK
  -- Step 3: Build `φ₁`, simultaneous basis `B₁`, Hensel lift `α₁`, and derive `s < sepDegree φ₁`.
  obtain ⟨σ₁, u₁, v₁, hu₁, hv₁, hu_sub, hv_sub, hφ_taylor, hM_lift⟩ := hperturb δ hδ_mem
  let φ₁ : R →+* A := bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁
  have hsim := simultaneous_basis_of_perturb hdim σ₀ σ₁ hσ₀ hu₀ hv₀ hu₁ hv₁ hN hδ_mem hu_sub hv_sub
    (fun r ↦ (hφ_taylor r).1) b hb₀_ex
  have hJ_eq : Ideal.span {u₁, v₁} = Ideal.span {u₀, v₀} := hsim.1
  have hσ₁ : (residue A).comp σ₁ = RingHom.id k := hsim.2.1
  have hloc₁ : IsLocalHom φ₁ := hsim.2.2.1
  have hφ₁ : Function.Injective φ₁ := hsim.2.2.2.1
  have hN₁ : maximalIdeal A ^ N ≤ Ideal.span {u₁, v₁} := hJ_eq.symm ▸ hN
  have hN₁_map : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ₁ := by
    rw [map_maximalIdeal_bivariateLift]; exact hN₁
  let _ : Algebra R A := φ₁.toAlgebra
  have ⟨hfin₁, B₁, hB₁_eq⟩ := hsim.2.2.2.2
  have ⟨hfd₁, htot₁, _, _, _⟩ := fracBasis_of_basis hφ₁ B₁
  refine ⟨σ₁, u₁, v₁, hu₁, hv₁, hσ₁, hN₁, htot₁, ?_⟩
  obtain ⟨α₁, u_d, hα₁_mod2, hα₁_sub, hα₁_root, hu_d, hs_le, hK₁_finrank, hK₁_le, hw_nmem_K₁⟩ :=
    exists_hensel_lift_and_sep_lower_bound φ₀ φ₁ hcohen₀.1 hφ₁ hN₁_map hu₀ b rfl B₁ hB₁_eq
      hP₀_mon hP₀_deg hP₀_eval hd₀_ne hmatC_sum hm₂ hπ₀_ne hπ₀_max hd₀_dvd_π₀ hdu_dvd_π₀
      hK_ge hK_m₂ (dvd_mul_right γ w) hδ_maxK (fun r ↦ (hφ_taylor r).1)
  by_contra hnot_lt
  have hs_eq : sepDegree φ₁ hφ₁ = s := le_antisymm (not_lt.mp hnot_lt) hs_le
  have huN_mem : u₀ ^ N ∈ Ideal.span {φ₁ (PowerSeries.C PowerSeries.X), φ₁ PowerSeries.X} := by
    rw [bivariateLift_CX, bivariateLift_X, hJ_eq]
    exact hN (Ideal.pow_mem_pow hu₀ N)
  have _ : IsAdicComplete (maximalIdeal k) k := by
    rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
  have hxR : (PowerSeries.C PowerSeries.X : R) ∈ maximalIdeal R := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := PowerSeries.irreducible_X (R := k))]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hyR : (PowerSeries.X : R) ∈ maximalIdeal R := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := PowerSeries.irreducible_X (R := k))]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  exact false_of_sepDegree_eq φ₀ hloc₁ hφ₁ hxR hyR huN_mem
    (sepDegree_le_totalDegree φ₀ hφ₀ hfd₀).2 hfd₁ htot₁ hP₀_eval hα₁_mod2 hK_ge hm₀_le hα₁_sub
    hα₁_root u_d hu_d hπ₀_ne hπ₀_max hd₀_dvd_π₀ hw_pow D hm₀ (fun r ↦ (hφ_taylor r).1) hM_lift
    hK₁_finrank hK₁_le hw_nmem_K₁ hs_eq

end InductiveStep

/-! ### Section 2: Main theorem -/

section MainTheorem

/-- **Separating Cohen Noether normalization in dimension 2**: every two-dimensional complete
Noetherian normal local domain `A` of equicharacteristic (`ringChar A = ringChar (ResidueField A)`)
admits a finite injective local homomorphism `φ : k⟦X⟧⟦Y⟧ →+* A` (where `k = ResidueField A`)
inducing a surjection onto `ResidueField A` and a separable extension of fraction fields
`Frac(k⟦X⟧⟦Y⟧) → Frac(A)`. -/
theorem exists_separating_cohen_normalization_dim_two
    (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (hdim : ringKrullDim A = 2)
    (heq : ringChar A = ringChar (ResidueField A)) :
    ∃ (φ : PowerSeries (PowerSeries (ResidueField A)) →+* A)
      (hφ : Function.Injective φ),
      IsLocalHom φ ∧
      Function.Surjective ((IsLocalRing.residue A).comp φ) ∧
      (let _ := φ.toAlgebra
       Module.Finite (PowerSeries (PowerSeries (ResidueField A))) A) ∧
      (let _ := (IsFractionRing.map
        (K := FractionRing (PowerSeries (PowerSeries (ResidueField A))))
        (L := FractionRing A) hφ).toAlgebra
       Algebra.IsSeparable
        (FractionRing (PowerSeries (PowerSeries (ResidueField A))))
        (FractionRing A)) := by
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  have hres_surj : ∀ (σ : k →+* A) {u v : A} (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A),
      (residue A).comp σ = RingHom.id k →
      Function.Surjective ((residue A).comp (bivariateLift (maximalIdeal A) σ hu hv)) :=
    fun σ _ _ hu hv hσ α ↦ ⟨PowerSeries.C (PowerSeries.C α), by
      rw [RingHom.comp_apply, bivariateLift_CC]
      exact RingHom.congr_fun hσ α⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, N, hN1, hN⟩ := exists_system_of_parameters_dim_two A hdim
  obtain h0 | ⟨p, hp, hkp⟩ := CharP.exists' k
  · -- Equicharacteristic `0`: any Cohen normalization is automatically separable.
    have _ : CharZero A := by
      have hrc : ringChar A = 0 := heq.trans (ringChar.eq k 0)
      have _ : CharP A 0 := by rw [← hrc]; exact ringChar.charP A
      exact CharP.charP_to_charZero A
    obtain ⟨σ₀, hσ₀⟩ := exists_coefficientField_of_charZero A
    let φ : R →+* A := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
    have hcohen := cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN
    have hloc : IsLocalHom φ := hcohen.1
    have hφ : Function.Injective φ := hcohen.2.1
    have hfin : let _ := φ.toAlgebra; Module.Finite R A := hcohen.2.2.1
    have _ : CharZero (PowerSeries k) := charZero_of_injective PowerSeries.C_injective
    have _ : CharZero R := charZero_of_injective PowerSeries.C_injective
    have _ : CharZero (FractionRing R) :=
      charZero_of_injective (IsFractionRing.injective R (FractionRing R))
    refine ⟨φ, hφ, hloc, hres_surj σ₀ hu₀ hv₀ hσ₀, hfin, ?_⟩
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
    have hfd : FiniteDimensional (FractionRing R) (FractionRing A) := by
      let _ : Algebra R A := φ.toAlgebra
      have _ := hcohen.2.2.2
      exact (fracBasis_of_basis hφ
        ((Module.Free.chooseBasis R A).reindex (Fintype.equivFin _))).1
    have _ : PerfectField (FractionRing R) := PerfectField.ofCharZero
    exact ⟨fun x ↦ PerfectField.separable_of_irreducible (minpoly.irreducible
      ((Algebra.IsIntegral.of_finite (FractionRing R) (FractionRing A)).isIntegral x))⟩
  · -- Equicharacteristic `p > 0`: iterate perturbations strictly increasing `sepDegree`.
    have _ : CharP A p := by
      have hrc : ringChar A = p := heq.trans (ringChar.eq k p)
      rw [← hrc]; exact ringChar.charP A
    obtain ⟨σ₀, hσ₀⟩ := exists_coefficientField_of_charP A p
    obtain ⟨B, hB⟩ := exists_isPBasis k p
    have hind : ∀ d : ℕ,
        ∀ (σ : k →+* A) (u v : A) (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A)
          (hσ : (residue A).comp σ = RingHom.id k)
          (hNuv : maximalIdeal A ^ N ≤ Ideal.span {u, v}),
          totalDegree (bivariateLift (maximalIdeal A) σ hu hv)
              (cohenLift_finite_injective_free hdim σ hσ hu hv hNuv).2.1 -
            sepDegree (bivariateLift (maximalIdeal A) σ hu hv)
              (cohenLift_finite_injective_free hdim σ hσ hu hv hNuv).2.1 ≤ d →
          ∃ (φ : R →+* A) (hφ : Function.Injective φ),
            IsLocalHom φ ∧
            Function.Surjective ((residue A).comp φ) ∧
            (let _ := φ.toAlgebra; Module.Finite R A) ∧
            (let _ := (fracMap φ hφ).toAlgebra
             Algebra.IsSeparable (FractionRing R) (FractionRing A)) := by
      intro d
      induction d with
      | zero =>
        intro σ u v hu hv hσ hNuv hle
        let φ := bivariateLift (maximalIdeal A) σ hu hv
        have hcohen := cohenLift_finite_injective_free hdim σ hσ hu hv hNuv
        have hφ := hcohen.2.1
        have hfd : let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
            FiniteDimensional (FractionRing R) (FractionRing A) := by
          let _ : Algebra R A := φ.toAlgebra
          have ⟨_, _⟩ := hcohen.2.2
          exact (fracBasis_of_basis hφ
            ((Module.Free.chooseBasis R A).reindex (Fintype.equivFin _))).1
        have hs_le := (sepDegree_le_totalDegree φ hφ hfd).1
        have hle' : totalDegree φ hφ - sepDegree φ hφ ≤ 0 := hle
        have heq_deg : sepDegree φ hφ = totalDegree φ hφ := by omega
        exact ⟨φ, hφ, hcohen.1, hres_surj σ hu hv hσ, hcohen.2.2.1,
          isSeparable_of_sepDegree_eq_totalDegree φ hφ hfd heq_deg⟩
      | succ d ih =>
        intro σ u v hu hv hσ hNuv hle
        let φ := bivariateLift (maximalIdeal A) σ hu hv
        have hcohen := cohenLift_finite_injective_free hdim σ hσ hu hv hNuv
        have hφ := hcohen.2.1
        have hfd : let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ hφ).toAlgebra
            FiniteDimensional (FractionRing R) (FractionRing A) := by
          let _ : Algebra R A := φ.toAlgebra
          have ⟨_, _⟩ := hcohen.2.2
          exact (fracBasis_of_basis hφ
            ((Module.Free.chooseBasis R A).reindex (Fintype.equivFin _))).1
        have hs_le := (sepDegree_le_totalDegree φ hφ hfd).1
        have hle' : totalDegree φ hφ - sepDegree φ hφ ≤ d + 1 := hle
        by_cases hlt : sepDegree φ hφ < totalDegree φ hφ
        · obtain ⟨σ₁, u₁, v₁, hu₁, hv₁, hσ₁, hN₁, htot_eq, hsep_lt⟩ :=
            exists_strictly_larger_sepDegree hdim hB σ hσ hu hv hN1 hNuv hlt
          have htot_eq' : totalDegree (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁)
              (cohenLift_finite_injective_free hdim σ₁ hσ₁ hu₁ hv₁ hN₁).2.1 =
              totalDegree φ hφ := htot_eq
          have hsep_lt' : sepDegree φ hφ <
              sepDegree (bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁)
                (cohenLift_finite_injective_free hdim σ₁ hσ₁ hu₁ hv₁ hN₁).2.1 := hsep_lt
          exact ih σ₁ u₁ v₁ hu₁ hv₁ hσ₁ hN₁ (by omega)
        · have heq_deg : sepDegree φ hφ = totalDegree φ hφ := le_antisymm hs_le (not_lt.mp hlt)
          exact ⟨φ, hφ, hcohen.1, hres_surj σ hu hv hσ, hcohen.2.2.1,
            isSeparable_of_sepDegree_eq_totalDegree φ hφ hfd heq_deg⟩
    let φ₀ := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
    have hφ₀ := (cohenLift_finite_injective_free hdim σ₀ hσ₀ hu₀ hv₀ hN).2.1
    exact hind (totalDegree φ₀ hφ₀ - sepDegree φ₀ hφ₀) σ₀ u₀ v₀ hu₀ hv₀ hσ₀ hN le_rfl

end MainTheorem

end AlgebraicGeometry
