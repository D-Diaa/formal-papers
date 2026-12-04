/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenBasis
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.CohenPerturb
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Newton
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Hensel Lifting and Integral Closure Subrings for Separating Cohen Normalization

This module provides the Hensel lifting step, perturbation direction packaging, and construction
of the finite intermediate subring `M = As₁[w] ⊆ A` (free of rank `p^t ≥ 2` over the integral
closure `As₁` of `R` in `K₁ = Frac(R)(α₁)`) used to prove that `sepDegree` strictly increases
under perturbation in `SeparatingCohen.lean`.
-/

public section

universe u

namespace AlgebraicGeometry

open IsLocalRing PaperLib.Field Polynomial
open scoped PowerSeries nonZeroDivisors

theorem polynomial_eval_sub_dvd_of_coeff_dvd {R S : Type*} [CommRing R] [CommRing S]
    (φ₀ φ₁ : R →+* S) {δ : S} (hsub : ∀ r : R, δ ∣ φ₁ r - φ₀ r) (P : R[X]) (a : S) :
    δ ∣ (P.map φ₁).eval a - (P.map φ₀).eval a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add]
    have : (p.map φ₁).eval a + (q.map φ₁).eval a -
        ((p.map φ₀).eval a + (q.map φ₀).eval a) =
        ((p.map φ₁).eval a - (p.map φ₀).eval a) +
        ((q.map φ₁).eval a - (q.map φ₀).eval a) := by ring
    rw [this]; exact dvd_add hp hq
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, ← sub_mul]
    exact dvd_mul_of_dvd_left (hsub r) _

private theorem isUnit_one_add_of_mem_jacobson {S : Type*} [CommRing S] {J : Ideal S}
    (hJ : J ≤ Ring.jacobson S) {x : S} (hx : x ∈ J) : IsUnit (1 + x) :=
  Ideal.isUnit_of_sub_one_mem_jacobson (1 + x) (by simpa using hJ hx)

private theorem mem_maximalIdeal_CX (k : Type u) [Field k] :
    (PowerSeries.C PowerSeries.X : PowerSeries (PowerSeries k)) ∈
      maximalIdeal (PowerSeries (PowerSeries k)) := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := PowerSeries.irreducible_X (R := k))]
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem mem_maximalIdeal_X (k : Type u) [Field k] :
    (PowerSeries.X : PowerSeries (PowerSeries k)) ∈
      maximalIdeal (PowerSeries (PowerSeries k)) := by
  rw [TauCeti.PowerSeries.maximalIdeal_eq_span_C_X (hϖ := PowerSeries.irreducible_X (R := k))]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)

private theorem linearIndependent_rows_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hdet : M.det ≠ 0) :
    LinearIndependent K (fun i : Fin n ↦ M i) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hmul : Matrix.vecMul f M = 0 := by
    ext j
    have hj := congrFun hf j
    simpa [Matrix.vecMul, dotProduct] using hj
  have hinv := congrArg (fun v ↦ Matrix.vecMul v M⁻¹) hmul
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.vecMul_one, Matrix.zero_vecMul] at hinv
  exact congrFun hinv

private theorem bivariateLift_congr {k : Type u} [Field k] {S : Type u} [CommRing S]
    (J : Ideal S) [IsAdicComplete J S]
    {σ₁ σ₂ : k →+* S} {u₁ u₂ v₁ v₂ : S}
    {hu₁ : u₁ ∈ J} {hu₂ : u₂ ∈ J} {hv₁ : v₁ ∈ J} {hv₂ : v₂ ∈ J}
    (hσ : σ₁ = σ₂) (hu : u₁ = u₂) (hv : v₁ = v₂) :
    bivariateLift J σ₁ hu₁ hv₁ = bivariateLift J σ₂ hu₂ hv₂ := by
  subst hσ; subst hu; subst hv; rfl

/-- Given a non-`p`-th-power `c₀ ∈ k⟦X⟧⟦Y⟧`, package a derivation `D : R →+ R` with `D c₀ ≠ 0`
together with the corresponding perturbation `(σ₁, u₁, v₁)` for any `δ ∈ 𝔪_A^(N + 1)` and its
lifting/Taylor expansion inside any finite subring `M ⊆ A` containing `φ₁(R)` and `δ`. -/
theorem exists_perturbation_direction {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {p : ℕ} [hp : Fact p.Prime]
    [CharP A p] [CharP (ResidueField A) p] {B : Set (ResidueField A)}
    (hB : IsPBasis (ResidueField A) p B)
    (σ₀ : ResidueField A →+* A) {u₀ v₀ : A} (hu₀ : u₀ ∈ maximalIdeal A)
    (hv₀ : v₀ ∈ maximalIdeal A) {N : ℕ} (hN1 : 1 ≤ N)
    {c₀ : PowerSeries (PowerSeries (ResidueField A))} (hc₀ : ¬ ∃ r, r ^ p = c₀) :
    let k := ResidueField A
    let R := PowerSeries (PowerSeries k)
    let φ₀ := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
    ∃ (D : R →+ R), D c₀ ≠ 0 ∧
      ∀ (δ : A) (_ : δ ∈ maximalIdeal A ^ (N + 1)),
        ∃ (σ₁ : k →+* A) (u₁ v₁ : A)
          (hu₁ : u₁ ∈ maximalIdeal A) (hv₁ : v₁ ∈ maximalIdeal A),
          (δ ∣ u₁ - u₀) ∧ (δ ∣ v₁ - v₀) ∧
          (∀ r : R, δ ∣ bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁ r - φ₀ r ∧
            δ ^ 2 ∣ bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁ r - φ₀ r - φ₀ (D r) * δ) ∧
          (∀ (M : Type u) [CommRing M] [IsNoetherianRing M] [CharP M p]
            (ι : M →+* A) (_ : Function.Injective ι)
            (φ₁M : R →+* M) (_ : ι.comp φ₁M = bivariateLift (maximalIdeal A) σ₁ hu₁ hv₁)
            (J_M : Ideal M) [IsAdicComplete J_M M]
            (_ : J_M = (maximalIdeal R).map φ₁M)
            (_ : J_M.map ι ≤ maximalIdeal A)
            (δM : M) (_ : ι δM = δ) (_ : δM ∈ J_M),
            ∃ φ₀M : R →+* M, ι.comp φ₀M = φ₀ ∧
              ∀ r : R, δM ∣ φ₁M r - φ₀M r ∧
                δM ^ 2 ∣ φ₁M r - φ₀M r - φ₀M (D r) * δM) := by
  let k := ResidueField A
  let R := PowerSeries (PowerSeries k)
  let φ₀ : R →+* A := bivariateLift (maximalIdeal A) σ₀ hu₀ hv₀
  have hLift_eq_alg {M : Type u} [CommRing M] (ι : M →+* A) (hι : Function.Injective ι)
      (σ : k →+* A) {u v : A} (hu : u ∈ maximalIdeal A) (hv : v ∈ maximalIdeal A)
      (φM : R →+* M) (hφM : ι.comp φM = bivariateLift (maximalIdeal A) σ hu hv)
      (J_M : Ideal M) [IsAdicComplete J_M M] (hJM_eq : J_M = (maximalIdeal R).map φM)
      (hJM_le : J_M.map ι ≤ maximalIdeal A) :
      let σM : k →+* M := φM.comp (PowerSeries.C.comp PowerSeries.C)
      let uM : M := φM (PowerSeries.C PowerSeries.X)
      let vM : M := φM PowerSeries.X
      have huM : uM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φM (mem_maximalIdeal_CX k)
      have hvM : vM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φM (mem_maximalIdeal_X k)
      φM = bivariateLift J_M σM huM hvM ∧ ι.comp σM = σ ∧ ι uM = u ∧ ι vM = v := by
    dsimp only
    let σM : k →+* M := φM.comp (PowerSeries.C.comp PowerSeries.C)
    let uM : M := φM (PowerSeries.C PowerSeries.X)
    let vM : M := φM PowerSeries.X
    have huM : uM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φM (mem_maximalIdeal_CX k)
    have hvM : vM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φM (mem_maximalIdeal_X k)
    have hσM : ι.comp σM = σ := by
      ext x
      exact (RingHom.congr_fun hφM (PowerSeries.C (PowerSeries.C x))).trans
        (bivariateLift_CC (maximalIdeal A) σ hu hv x)
    have huM_eq : ι uM = u :=
      (RingHom.congr_fun hφM (PowerSeries.C PowerSeries.X)).trans
        (bivariateLift_CX (maximalIdeal A) σ hu hv)
    have hvM_eq : ι vM = v :=
      (RingHom.congr_fun hφM PowerSeries.X).trans (bivariateLift_X (maximalIdeal A) σ hu hv)
    refine ⟨?_, hσM, huM_eq, hvM_eq⟩
    have heq_comp : ι.comp (bivariateLift J_M σM huM hvM) = ι.comp φM := by
      rw [comp_bivariateLift J_M (maximalIdeal A) ι hJM_le σM huM hvM, hφM]
      exact bivariateLift_congr (maximalIdeal A) hσM huM_eq hvM_eq
    ext r
    exact hι (RingHom.congr_fun heq_comp.symm r)
  rcases exists_deriv_ne_zero_of_not_isPPow (p := p) hB hc₀ with hY | hX | ⟨b₁, hB1⟩
  · refine ⟨PowerSeries.derivative.toAddMonoidHom, hY, fun δ hδ ↦ ?_⟩
    have hδ_max : δ ∈ maximalIdeal A := Ideal.pow_le_self (by omega) hδ
    refine ⟨σ₀, u₀, v₀ + δ, hu₀, add_mem hv₀ hδ_max, by simp, ⟨1, by ring⟩,
      fun r ↦ taylor_bivariateLift_Y (maximalIdeal A) σ₀ hu₀ hv₀ hδ_max r, ?_⟩
    intro M _ _ _ ι hι φ₁M hφ₁M J_M _ hJM_eq hJM_le δM hδM_eq hδM_mem
    have ⟨hφ₁_eq, hσM, huM_eq, hvM_eq⟩ :=
      hLift_eq_alg ι hι σ₀ hu₀ (add_mem hv₀ hδ_max) φ₁M hφ₁M J_M hJM_eq hJM_le
    let σM := φ₁M.comp (PowerSeries.C.comp PowerSeries.C)
    let uM := φ₁M (PowerSeries.C PowerSeries.X)
    let v₁M := φ₁M PowerSeries.X
    have huM : uM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_CX k)
    have hv₁M : v₁M ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_X k)
    let v₀M : M := v₁M - δM
    have hv₀M : v₀M ∈ J_M := sub_mem hv₁M hδM_mem
    let φ₀M : R →+* M := bivariateLift J_M σM huM hv₀M
    have hv₀M_eq : ι v₀M = v₀ := by rw [map_sub, hvM_eq, hδM_eq, add_sub_cancel_right]
    have hφ₀M : ι.comp φ₀M = φ₀ := by
      rw [comp_bivariateLift J_M (maximalIdeal A) ι hJM_le σM huM hv₀M]
      exact bivariateLift_congr (maximalIdeal A) hσM huM_eq hv₀M_eq
    refine ⟨φ₀M, hφ₀M, fun r ↦ ?_⟩
    have hv1_eq : v₁M = v₀M + δM := by simp [v₀M]
    have hφ₁M_eq : φ₁M = bivariateLift J_M σM huM (add_mem hv₀M hδM_mem) :=
      hφ₁_eq.trans (bivariateLift_congr J_M rfl rfl hv1_eq)
    rw [hφ₁M_eq]; exact taylor_bivariateLift_Y J_M σM huM hv₀M hδM_mem r
  · refine ⟨derivMap PowerSeries.derivative.toAddMonoidHom, hX, fun δ hδ ↦ ?_⟩
    have hδ_max : δ ∈ maximalIdeal A := Ideal.pow_le_self (by omega) hδ
    refine ⟨σ₀, u₀ + δ, v₀, add_mem hu₀ hδ_max, hv₀, ⟨1, by ring⟩, by simp,
      fun r ↦ taylor_bivariateLift_X (maximalIdeal A) σ₀ hu₀ hv₀ hδ_max r, ?_⟩
    intro M _ _ _ ι hι φ₁M hφ₁M J_M _ hJM_eq hJM_le δM hδM_eq hδM_mem
    have ⟨hφ₁_eq, hσM, huM_eq, hvM_eq⟩ :=
      hLift_eq_alg ι hι σ₀ (add_mem hu₀ hδ_max) hv₀ φ₁M hφ₁M J_M hJM_eq hJM_le
    let σM := φ₁M.comp (PowerSeries.C.comp PowerSeries.C)
    let u₁M := φ₁M (PowerSeries.C PowerSeries.X)
    let vM := φ₁M PowerSeries.X
    have hu₁M : u₁M ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_CX k)
    have hvM : vM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_X k)
    let u₀M : M := u₁M - δM
    have hu₀M : u₀M ∈ J_M := sub_mem hu₁M hδM_mem
    let φ₀M : R →+* M := bivariateLift J_M σM hu₀M hvM
    have hu₀M_eq : ι u₀M = u₀ := by rw [map_sub, huM_eq, hδM_eq, add_sub_cancel_right]
    have hφ₀M : ι.comp φ₀M = φ₀ := by
      rw [comp_bivariateLift J_M (maximalIdeal A) ι hJM_le σM hu₀M hvM]
      exact bivariateLift_congr (maximalIdeal A) hσM hu₀M_eq hvM_eq
    refine ⟨φ₀M, hφ₀M, fun r ↦ ?_⟩
    have hu1_eq : u₁M = u₀M + δM := by simp [u₀M]
    have hφ₁M_eq : φ₁M = bivariateLift J_M σM (add_mem hu₀M hδM_mem) hvM :=
      hφ₁_eq.trans (bivariateLift_congr J_M rfl hu1_eq rfl)
    rw [hφ₁M_eq]; exact taylor_bivariateLift_X J_M σM hu₀M hvM hδM_mem r
  · refine ⟨derivMap (derivMap (pBasisDeriv hB b₁).toAddMonoidHom), hB1, fun δ hδ ↦ ?_⟩
    have hδ_max : δ ∈ maximalIdeal A := Ideal.pow_le_self (by omega) hδ
    have _ : IsAdicComplete (Ideal.span {δ}) A := IsAdicComplete.span_singleton_of_mem hδ_max
    have _ : IsAdicComplete (Ideal.span {-δ}) A :=
      IsAdicComplete.span_singleton_of_mem (neg_mem hδ_max)
    let σ₁ := perturbCoeffField hB b₁ σ₀ δ
    refine ⟨σ₁, u₀, v₀, hu₀, hv₀, by simp, by simp,
      fun r ↦ taylor_bivariateLift_coeff hB b₁ (maximalIdeal A) σ₀ hu₀ hv₀ hδ_max r, ?_⟩
    intro M _ _ _ ι hι φ₁M hφ₁M J_M _ hJM_eq hJM_le δM hδM_eq hδM_mem
    have ⟨hφ₁_eq, hσM, huM_eq, hvM_eq⟩ :=
      hLift_eq_alg ι hι σ₁ hu₀ hv₀ φ₁M hφ₁M J_M hJM_eq hJM_le
    let σ₁M := φ₁M.comp (PowerSeries.C.comp PowerSeries.C)
    let uM := φ₁M (PowerSeries.C PowerSeries.X)
    let vM := φ₁M PowerSeries.X
    have huM : uM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_CX k)
    have hvM : vM ∈ J_M := hJM_eq ▸ Ideal.mem_map_of_mem φ₁M (mem_maximalIdeal_X k)
    have _ : IsAdicComplete (Ideal.span {δM}) M := IsAdicComplete.span_singleton_of_mem hδM_mem
    have _ : IsAdicComplete (Ideal.span {-δM}) M :=
      IsAdicComplete.span_singleton_of_mem (neg_mem hδM_mem)
    let σ₀M : k →+* M := perturbCoeffField hB b₁ σ₁M (-δM)
    have hσ₀M : ι.comp σ₀M = σ₀ := by
      have _ : IsAdicComplete (Ideal.span {ι (-δM)}) A :=
        IsAdicComplete.span_singleton_of_mem (by rw [map_neg, hδM_eq]; exact neg_mem hδ_max)
      have hcomp : ι.comp σ₀M = perturbCoeffField hB b₁ (ι.comp σ₁M) (ι (-δM)) :=
        comp_perturbCoeffField hB b₁ σ₁M (-δM) ι
      have hneg_eq : perturbCoeffField hB b₁ (ι.comp σ₁M) (ι (-δM)) =
          perturbCoeffField hB b₁ σ₁ (-δ) := by
        have hfun : ∀ (σ' : k →+* A) (x' : A)
            [IsAdicComplete (Ideal.span {x'}) A],
            σ' = σ₁ → x' = -δ →
            perturbCoeffField hB b₁ σ' x' = perturbCoeffField hB b₁ σ₁ (-δ) := by
          intro σ' x' _ h1 h2; subst h1; subst h2; rfl
        exact hfun _ _ hσM (by rw [map_neg, hδM_eq])
      rw [hcomp, hneg_eq]
      exact perturbCoeffField_inv_eq hB b₁ σ₀ δ
    have hσ₁M_eq : perturbCoeffField hB b₁ σ₀M δM = σ₁M := by
      have _ : IsAdicComplete (Ideal.span {ι δM}) A :=
        IsAdicComplete.span_singleton_of_mem (by rw [hδM_eq]; exact hδ_max)
      have hcomp : ι.comp (perturbCoeffField hB b₁ σ₀M δM) =
          perturbCoeffField hB b₁ (ι.comp σ₀M) (ι δM) :=
        comp_perturbCoeffField hB b₁ σ₀M δM ι
      have hpos_eq : perturbCoeffField hB b₁ (ι.comp σ₀M) (ι δM) = σ₁ := by
        have hfun : ∀ (σ' : k →+* A) (x' : A)
            [IsAdicComplete (Ideal.span {x'}) A],
            σ' = σ₀ → x' = δ →
            perturbCoeffField hB b₁ σ' x' = perturbCoeffField hB b₁ σ₀ δ := by
          intro σ' x' _ h1 h2; subst h1; subst h2; rfl
        exact hfun _ _ hσ₀M hδM_eq
      ext x; apply hι
      have h1 := RingHom.congr_fun hcomp x
      rw [RingHom.comp_apply, hpos_eq] at h1
      rw [h1, ← RingHom.comp_apply, hσM]
    let φ₀M : R →+* M := bivariateLift J_M σ₀M huM hvM
    have hφ₀M : ι.comp φ₀M = φ₀ := by
      rw [comp_bivariateLift J_M (maximalIdeal A) ι hJM_le σ₀M huM hvM]
      exact bivariateLift_congr (maximalIdeal A) hσ₀M huM_eq hvM_eq
    refine ⟨φ₀M, hφ₀M, fun r ↦ ?_⟩
    have hφ₁M_eq : φ₁M = bivariateLift J_M (perturbCoeffField hB b₁ σ₀M δM) huM hvM :=
      hφ₁_eq.trans (bivariateLift_congr J_M hσ₁M_eq.symm rfl rfl)
    rw [hφ₁M_eq]
    exact taylor_bivariateLift_coeff hB b₁ J_M σ₀M huM hvM hδM_mem r

/-- Abstract Hensel lift `α₁ ∈ A` of `α₀` for `P₀.map φ₁`, together with the congruence preserving
the nonzero minor `Δ` and the resulting lower bound `s ≤ sepDegree φ₁` with `w ∉ K₁`. -/
theorem exists_hensel_lift_and_sep_lower_bound {R A : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A]
    (φ₀ φ₁ : R →+* A) (hloc₀ : IsLocalHom φ₀) (hφ₁ : Function.Injective φ₁)
    {N : ℕ} (hN₁_map : maximalIdeal A ^ N ≤ (maximalIdeal R).map φ₁)
    {u₀ : A} (hu₀ : u₀ ∈ maximalIdeal A)
    {e s : ℕ} (b : Fin e → A)
    [Algebra R A] (hAlg : algebraMap R A = φ₁) [Module.Finite R A]
    (B₁ : Module.Basis (Fin e) R A) (hB₁_eq : ⇑B₁ = b)
    {α₀ w : A} {P₀ : R[X]}
    (hP₀_mon : P₀.Monic) (hP₀_deg : P₀.natDegree = s)
    (hP₀_eval : P₀.eval₂ φ₀ α₀ = 0)
    (hd₀_ne : P₀.derivative.eval₂ φ₀ α₀ ≠ 0)
    {matC : Matrix (Fin (s + 1)) (Fin e) R} {τ : Fin (s + 1) → Fin e}
    (hmatC_sum : ∀ idx : Fin (s + 1),
      ∑ i : Fin e, φ₀ (matC idx i) * b i =
        Fin.snoc (α := fun _ ↦ A) (fun j : Fin s ↦ α₀ ^ j.1) w idx)
    {m₂ : ℕ} (hm₂ : φ₀ ((matC.submatrix id τ).det) ∉ maximalIdeal A ^ m₂)
    {π₀ δ : A} (hπ₀_ne : π₀ ≠ 0) (hπ₀_max : π₀ ∈ maximalIdeal A)
    (hd₀_dvd_π₀ : P₀.derivative.eval₂ φ₀ α₀ ∣ π₀)
    (hdu_dvd_π₀ : P₀.derivative.eval₂ φ₀ α₀ * u₀ ∣ π₀)
    {K : ℕ} (hK_ge : 3 ≤ K) (hK_m₂ : N * (m₂ + 1) ≤ K - 1)
    (hπ₀K_dvd_δ : π₀ ^ K ∣ δ) (hδ_maxK : δ ∈ maximalIdeal A ^ K)
    (hφ_sub : ∀ r, δ ∣ φ₁ r - φ₀ r) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₁ hφ₁).toAlgebra
    ∃ (α₁ : A) (u_d : Aˣ),
      π₀ ^ 2 ∣ α₁ - α₀ ∧
      π₀ ^ (K - 1) ∣ α₁ - α₀ ∧
      (P₀.map φ₁).eval α₁ = 0 ∧
      (P₀.map φ₁).derivative.eval α₁ = P₀.derivative.eval₂ φ₀ α₀ * (u_d : A) ∧
      s ≤ sepDegree φ₁ hφ₁ ∧
      Module.finrank (FractionRing R)
        (IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}) = s ∧
      IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁} ≤
        separableClosure (FractionRing R) (FractionRing A) ∧
      algebraMap A (FractionRing A) w ∉
        IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁} := by
  classical
  subst hAlg
  let d₀ : A := P₀.derivative.eval₂ φ₀ α₀
  let vec₀ : Fin (s + 1) → A := Fin.snoc (fun j : Fin s ↦ α₀ ^ j.1) w
  have _ : IsAdicComplete (Ideal.span {π₀}) A := IsAdicComplete.span_singleton_of_mem hπ₀_max
  have hπ₀_reg : IsLeftRegular π₀ := fun a b h ↦ mul_left_cancel₀ hπ₀_ne h
  have hP₁_eval : π₀ ^ K ∣ (P₀.map (algebraMap R A)).eval α₀ := by
    have h0 : (P₀.map φ₀).eval α₀ = 0 := by simpa [Polynomial.eval₂_eq_eval_map] using hP₀_eval
    rw [← sub_zero ((P₀.map (algebraMap R A)).eval α₀), ← h0]
    exact hπ₀K_dvd_δ.trans (polynomial_eval_sub_dvd_of_coeff_dvd φ₀ (algebraMap R A) hφ_sub P₀ α₀)
  have hP₁_deriv_sub : d₀ * u₀ ∣ (P₀.map (algebraMap R A)).derivative.eval α₀ - d₀ := by
    rw [Polynomial.derivative_map]
    have hd₀_eval : d₀ = (P₀.derivative.map φ₀).eval α₀ := by
      simp [d₀, Polynomial.eval₂_eq_eval_map]
    conv_rhs => rw [hd₀_eval]
    exact (hdu_dvd_π₀.trans ((dvd_pow_self π₀ (by omega)).trans hπ₀K_dvd_δ)).trans
      (polynomial_eval_sub_dvd_of_coeff_dvd φ₀ (algebraMap R A) hφ_sub P₀.derivative α₀)
  obtain ⟨q_d, hq_d⟩ := hP₁_deriv_sub
  have hu_unit₀ : IsUnit (1 + u₀ * q_d) :=
    isUnit_one_add_of_mem_jacobson (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
      (Ideal.mul_mem_right q_d _ hu₀)
  have hP₁_deriv_dvd : (P₀.map (algebraMap R A)).derivative.eval α₀ ∣ π₀ ^ 1 := by
    rw [pow_one,
      show (P₀.map (algebraMap R A)).derivative.eval α₀ = d₀ * (1 + u₀ * q_d) by
        linear_combination hq_d]
    exact hu_unit₀.mul_right_dvd.mpr hd₀_dvd_π₀
  obtain ⟨α₁, ⟨hα₁_mod2, hα₁_root⟩, _⟩ :=
    TauCeti.IsAdicComplete.existsUnique_eval_eq_zero_of_dvd_pow hπ₀_reg hP₁_deriv_dvd
      ((pow_dvd_pow π₀ (by omega : 2 * 1 + 1 ≤ K)).trans hP₁_eval)
  have hα₁_sub : π₀ ^ (K - 1) ∣ α₁ - α₀ :=
    TauCeti.pow_dvd_sub_of_eval_eq_zero_of_dvd_pow hπ₀_reg hP₁_deriv_dvd hP₁_eval hα₁_mod2 hα₁_root
  let d₁ : A := (P₀.map (algebraMap R A)).derivative.eval α₁
  have hd₁_assoc : ∃ u_d : Aˣ, d₁ = d₀ * (u_d : A) := by
    have h1 : α₁ - α₀ ∣ d₁ - (P₀.map (algebraMap R A)).derivative.eval α₀ :=
      Polynomial.sub_dvd_eval_sub α₁ α₀ (P₀.map (algebraMap R A)).derivative
    have h2 : d₀ * u₀ ∣ d₁ - d₀ := by
      have : d₁ - d₀ = (d₁ - (P₀.map (algebraMap R A)).derivative.eval α₀) +
          ((P₀.map (algebraMap R A)).derivative.eval α₀ - d₀) := by ring
      rw [this]
      exact dvd_add (((hdu_dvd_π₀.trans (dvd_pow_self π₀ (by omega))).trans hα₁_sub).trans h1)
        ⟨q_d, hq_d⟩
    obtain ⟨q₁, hq₁⟩ := h2
    have hu1 : IsUnit (1 + u₀ * q₁) :=
      isUnit_one_add_of_mem_jacobson (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
        (Ideal.mul_mem_right q₁ _ hu₀)
    exact ⟨hu1.unit, by rw [IsUnit.unit_spec]; linear_combination hq₁⟩
  obtain ⟨u_d, hu_d⟩ := hd₁_assoc
  have hd₁_ne : d₁ ≠ 0 := by rw [hu_d]; exact mul_ne_zero hd₀_ne u_d.ne_zero
  -- Check `Frac(R)`-linear independence of `vec₁ = [1, α₁, ..., α₁^{s-1}, w]` via the minor `Δ`.
  let vec₁ : Fin (s + 1) → A := Fin.snoc (fun j : Fin s ↦ α₁ ^ j.1) w
  let matC₁ : Matrix (Fin (s + 1)) (Fin e) R := fun idx i ↦ B₁.repr (vec₁ idx) i
  have hmatC_cong : ∀ idx i, matC₁ idx i - matC idx i ∈ maximalIdeal R ^ (m₂ + 1) := by
    intro idx i
    have hmap_pow : maximalIdeal A ^ (N * (m₂ + 1)) ≤
        (maximalIdeal R ^ (m₂ + 1)).map (algebraMap R A) := by
      rw [pow_mul, Ideal.map_pow]
      induction (m₂ + 1) with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hN₁_map
    have hvec_diff : vec₁ idx - vec₀ idx ∈ maximalIdeal A ^ (N * (m₂ + 1)) := by
      refine Fin.lastCases ?_ (fun j ↦ ?_) idx
      · simp [vec₁, vec₀]
      · simp only [vec₁, vec₀, Fin.snoc_castSucc]
        obtain ⟨q, hq⟩ := hα₁_sub.trans (sub_dvd_pow_sub_pow α₁ α₀ j.1)
        rw [hq]
        exact Ideal.mul_mem_right q _
          (Ideal.pow_le_pow_right hK_m₂ (Ideal.pow_mem_pow hπ₀_max _))
    have hsum_mem : ∑ r_i : Fin e, algebraMap R A (matC₁ idx r_i - matC idx r_i) * b r_i ∈
        (maximalIdeal R ^ (m₂ + 1)).map (algebraMap R A) := by
      have h1 : ∑ r_i : Fin e, algebraMap R A (matC₁ idx r_i) * b r_i = vec₁ idx := by
        have h := B₁.sum_repr (vec₁ idx)
        rw [hB₁_eq] at h
        simpa only [Algebra.smul_def, matC₁] using h
      have heq : ∑ r_i : Fin e, algebraMap R A (matC₁ idx r_i - matC idx r_i) * b r_i =
          (vec₁ idx - vec₀ idx) -
            ∑ r_i : Fin e, (algebraMap R A (matC idx r_i) - φ₀ (matC idx r_i)) * b r_i := by
        dsimp only [vec₀]
        rw [← h1, ← hmatC_sum idx, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r_i _ ↦ by rw [map_sub]; ring
      rw [heq]
      refine hmap_pow (sub_mem hvec_diff (sum_mem fun r_i _ ↦ ?_))
      obtain ⟨q, hq⟩ := hφ_sub (matC idx r_i)
      rw [hq, mul_assoc]
      exact Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right (by omega : N * (m₂ + 1) ≤ K) hδ_maxK)
    have hsmul := map_ideal_subset_smul_top (maximalIdeal R ^ (m₂ + 1)) hsum_mem
    have hval : B₁.repr (∑ r_i : Fin e, (matC₁ idx r_i - matC idx r_i) • B₁ r_i) i =
        matC₁ idx i - matC idx i := by
      change Finsupp.applyAddHom i (B₁.repr _) = _
      rw [map_sum, map_sum]
      simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']; simp
    have hsum_eq : (∑ r_i : Fin e, (matC₁ idx r_i - matC idx r_i) • B₁ r_i) =
        ∑ r_i : Fin e, algebraMap R A (matC₁ idx r_i - matC idx r_i) * b r_i := by
      simp only [Algebra.smul_def, hB₁_eq]
    rw [← hval, hsum_eq]
    refine Submodule.smul_induction_on hsmul (fun r hr a' _ ↦ ?_)
      (fun _ _ h1 h2 ↦ by rw [map_add, Finsupp.add_apply]; exact add_mem h1 h2)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  have hdet₁_ne : (matC₁.submatrix id τ).det ≠ 0 := by
    intro h0
    let I := maximalIdeal R ^ (m₂ + 1)
    let qI := Ideal.Quotient.mk I
    have hmat_eq : qI.mapMatrix (matC₁.submatrix id τ) = qI.mapMatrix (matC.submatrix id τ) := by
      ext idx j; exact Ideal.Quotient.eq.mpr (hmatC_cong idx (τ j))
    have hdet_mem : (matC.submatrix id τ).det ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change qI (matC.submatrix id τ).det = 0
      rw [RingHom.map_det, ← hmat_eq, ← RingHom.map_det, h0, map_zero]
    have hmax_le : (maximalIdeal R).map φ₀ ≤ maximalIdeal A := by
      rw [Ideal.map_le_iff_le_comap]; intro r hr; exact map_mem_maximalIdeal φ₀ hr
    have hpow_le : ∀ t : ℕ, (maximalIdeal R ^ t).map φ₀ ≤ maximalIdeal A ^ t := fun t ↦ by
      rw [Ideal.map_pow]
      induction t with
      | zero => simp
      | succ t ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hmax_le
    exact hm₂ (Ideal.pow_le_pow_right (Nat.le_succ m₂)
      (hpow_le (m₂ + 1) (Ideal.mem_map_of_mem φ₀ hdet_mem)))
  -- Set up fraction-field algebra for `algebraMap R A`.
  have ⟨hfd₁, _, BK₁, _, hBK₁_repr⟩ := fracBasis_of_basis hφ₁ B₁
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ₁).toAlgebra
  have hvec₁_li : LinearIndependent (FractionRing R)
      (fun idx : Fin (s + 1) ↦ algebraMap A (FractionRing A) (vec₁ idx)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    let MK : Matrix (Fin (s + 1)) (Fin (s + 1)) (FractionRing R) :=
      (algebraMap R (FractionRing R)).mapMatrix (matC₁.submatrix id τ)
    have hrows : ∑ idx : Fin (s + 1), f idx • MK idx = 0 := by
      ext j
      have hcoord := congrArg (fun z ↦ BK₁.repr z (τ j)) hf
      change Finsupp.applyAddHom (τ j) (BK₁.repr _) =
        Finsupp.applyAddHom (τ j) (BK₁.repr 0) at hcoord
      rw [map_sum, map_sum, map_zero, map_zero] at hcoord
      simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
        hBK₁_repr] at hcoord
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact hcoord
    have hdetK : MK.det ≠ 0 := by
      dsimp only [MK]
      rw [← RingHom.map_det, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
      exact hdet₁_ne
    exact Fintype.linearIndependent_iff.mp (linearIndependent_rows_of_det_ne_zero MK hdetK) f hrows
  let α₁K : FractionRing A := algebraMap A (FractionRing A) α₁
  let wK : FractionRing A := algebraMap A (FractionRing A) w
  have hα₁_int : IsIntegral (FractionRing R) α₁K :=
    (Algebra.IsIntegral.of_finite (FractionRing R) (FractionRing A)).isIntegral α₁K
  have hcomp_frac : (algebraMap (FractionRing R) (FractionRing A)).comp
      (algebraMap R (FractionRing R)) = (algebraMap A (FractionRing A)).comp (algebraMap R A) := by
    ext r; exact fracMap_algebraMap (algebraMap R A) hφ₁ r
  have hP₀K_root : Polynomial.aeval α₁K (P₀.map (algebraMap R (FractionRing R))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_frac, ← Polynomial.hom_eval₂,
      Polynomial.eval₂_eq_eval_map, hα₁_root, map_zero]
  have hP₀K_deriv :
      Polynomial.aeval α₁K (P₀.map (algebraMap R (FractionRing R))).derivative ≠ 0 := by
    rw [Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_frac,
      ← Polynomial.hom_eval₂, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    intro h0
    exact hd₁_ne (IsFractionRing.injective A (FractionRing A) (h0.trans (map_zero _).symm))
  have hα₁_sep : IsSeparable (FractionRing R) α₁K := by
    obtain ⟨Q, hQ⟩ := minpoly.dvd (FractionRing R) α₁K hP₀K_root
    have hmu_deriv_ne : (minpoly (FractionRing R) α₁K).derivative ≠ 0 := by
      intro h0; apply hP₀K_deriv
      have := congrArg Polynomial.derivative hQ
      rw [Polynomial.derivative_mul, h0, zero_mul, zero_add] at this
      rw [this, map_mul, minpoly.aeval, zero_mul]
    exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hα₁_int)).mpr
      hmu_deriv_ne
  have hdeg_α₁ : (minpoly (FractionRing R) α₁K).natDegree = s := by
    apply le_antisymm
    · calc (minpoly (FractionRing R) α₁K).natDegree
          ≤ (P₀.map (algebraMap R (FractionRing R))).natDegree :=
            Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hP₀K_root) (hP₀_mon.map _).ne_zero
        _ = P₀.natDegree :=
            Polynomial.natDegree_map_eq_of_injective
              (IsFractionRing.injective R (FractionRing R)) P₀
        _ = s := hP₀_deg
    · by_contra hlt_deg
      have hlt_s : (minpoly (FractionRing R) α₁K).natDegree < s := not_le.mp hlt_deg
      let m := minpoly (FractionRing R) α₁K
      let f : Fin (s + 1) → FractionRing R := fun idx ↦ if _ : idx.1 < s then m.coeff idx.1 else 0
      have hsum : ∑ idx : Fin (s + 1), f idx • algebraMap A (FractionRing A) (vec₁ idx) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [f, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
          zero_smul, add_zero, vec₁, Fin.snoc_castSucc]
        have heq_aev : Polynomial.aeval α₁K m =
            ∑ j : Fin s, m.coeff j.1 • algebraMap A (FractionRing A) (α₁ ^ j.1) := by
          dsimp only [m]
          rw [Polynomial.aeval_eq_sum_range' hlt_s, ← Fin.sum_univ_eq_sum_range]
          simp [α₁K, map_pow]
        rw [← heq_aev]; exact minpoly.aeval (FractionRing R) α₁K
      have hlead := Fintype.linearIndependent_iff.mp hvec₁_li f hsum
        ⟨m.natDegree, by dsimp only [m]; omega⟩
      have hlead' : m.coeff m.natDegree = 0 := by
        simpa [f, show m.natDegree < s from hlt_s] using hlead
      exact (minpoly.monic hα₁_int).ne_zero (Polynomial.leadingCoeff_eq_zero.mp hlead')
  let K₁ : IntermediateField (FractionRing R) (FractionRing A) :=
    IntermediateField.adjoin (FractionRing R) {α₁K}
  have hK₁_le : K₁ ≤ separableClosure (FractionRing R) (FractionRing A) := by
    rw [IntermediateField.adjoin_le_iff]; rintro x rfl; exact mem_separableClosure_iff.mpr hα₁_sep
  have hK₁_finrank : Module.finrank (FractionRing R) K₁ = s := by
    rw [IntermediateField.adjoin.finrank hα₁_int, hdeg_α₁]
  have hs_le : s ≤ sepDegree (algebraMap R A) hφ₁ := by
    rw [← hK₁_finrank]
    exact Submodule.finrank_mono (show K₁.toSubmodule ≤
      (separableClosure (FractionRing R) (FractionRing A)).toSubmodule from hK₁_le)
  have hw_nmem_K₁ : wK ∉ K₁ := by
    intro hw_mem
    let pb₁ := IntermediateField.adjoin.powerBasis hα₁_int
    have hpb₁_dim : pb₁.dim = s := by
      have h := pb₁.finrank; rw [hK₁_finrank] at h; exact h.symm
    let bas₁ : Module.Basis (Fin s) (FractionRing R) K₁ := pb₁.basis.reindex (finCongr hpb₁_dim)
    have hsum : ∑ j : Fin s, bas₁.repr ⟨wK, hw_mem⟩ j • (bas₁ j : FractionRing A) = wK := by
      have h := congrArg K₁.val (bas₁.sum_repr ⟨wK, hw_mem⟩)
      rw [map_sum] at h
      exact h
    let f : Fin (s + 1) → FractionRing R :=
      Fin.snoc (fun j : Fin s ↦ bas₁.repr ⟨wK, hw_mem⟩ j) (-1)
    have hlin0 : ∑ idx : Fin (s + 1), f idx • algebraMap A (FractionRing A) (vec₁ idx) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [f, vec₁, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
      have hbas₁_eq : ∀ j : Fin s, (bas₁ j : FractionRing A) =
          algebraMap A (FractionRing A) (α₁ ^ j.1) := fun j ↦ by
        simp only [bas₁, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, finCongr_symm,
          finCongr_apply]
        have hgen : (pb₁.gen : FractionRing A) = α₁K :=
          congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hα₁_int)
        change (pb₁.gen : FractionRing A) ^ j.1 = _
        rw [hgen, map_pow]
      simp_rw [← hbas₁_eq]; rw [hsum, add_neg_cancel]
    have hneg1 := Fintype.linearIndependent_iff.mp hvec₁_li f hlin0 (Fin.last s)
    simp [f] at hneg1
  exact ⟨α₁, u_d, hα₁_mod2, hα₁_sub, hα₁_root, hu_d, hs_le, hK₁_finrank, hK₁_le, hw_nmem_K₁⟩

/-- Step 1 of building `M = As₁[w]`: construct the finite integral closure `As₁` of `R` in
`K₁ = Frac(R)(α₁)`, embed `ι₁ : As₁ →+* A`, lift `α₁, d₁, π₀`, and find the pure-inseparability
relation `w^(p^t) = ι₁ y₁` with `minpoly K₁ wK = X^(p^t) - C yK`. -/
private theorem exists_integral_closure_lifts {R A : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing A]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] [CharP A p]
    (φ₀ : R →+* A) [Algebra R A] (hφ₁ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {xR yR : R} (hxR : xR ∈ maximalIdeal R) (hyR : yR ∈ maximalIdeal R)
    {u₀ : A} {N : ℕ} (huN_mem : u₀ ^ N ∈ Ideal.span {algebraMap R A xR, algebraMap R A yR})
    {e s : ℕ} (hs_pos : 0 < s)
    (hfd₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
            FiniteDimensional (FractionRing R) (FractionRing A))
    (htot₁ : totalDegree (algebraMap R A) hφ₁ = e)
    {α₀ α₁ w : A} {P₀ : R[X]} (u_d : Aˣ)
    (hu_d : (P₀.map (algebraMap R A)).derivative.eval α₁ = P₀.derivative.eval₂ φ₀ α₀ * (u_d : A))
    (hK₁_finrank : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      Module.finrank (FractionRing R)
        (IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}) = s)
    (hK₁_le : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁} ≤
        separableClosure (FractionRing R) (FractionRing A))
    (hw_nmem_K₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      algebraMap A (FractionRing A) w ∉
        IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁})
    (hs_eq : sepDegree (algebraMap R A) hφ₁ = s) :
    let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap (algebraMap R A) hφ₁).toAlgebra
    let K₁ := IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}
    ∃ (As₁ : Type u) (_ : CommRing As₁) (_ : Algebra R As₁) (_ : Module.Finite R As₁)
      (ι₁ : As₁ →+* A) (j₁ : As₁ →+* K₁) (t : ℕ)
      (α₁_1 d₁_1 π₁ y₁ : As₁),
      Function.Injective ι₁ ∧
      (∀ r : R, ι₁ (algebraMap R As₁ r) = algebraMap R A r) ∧
      (∀ x : As₁, algebraMap A (FractionRing A) (ι₁ x) = (j₁ x : FractionRing A)) ∧
      1 ≤ t ∧ 2 ≤ p ^ t ∧
      minpoly K₁ (algebraMap A (FractionRing A) w) = Polynomial.X ^ (p ^ t) - Polynomial.C (j₁ y₁) ∧
      ι₁ α₁_1 = α₁ ∧
      d₁_1 = (P₀.map (algebraMap R As₁)).derivative.eval α₁_1 ∧
      ι₁ d₁_1 = (P₀.map (algebraMap R A)).derivative.eval α₁ ∧
      ι₁ π₁ = (P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e) ∧
      d₁_1 ∣ π₁ ∧
      π₁ ∈ (maximalIdeal R).map (algebraMap R As₁) ∧
      ι₁ y₁ = w ^ (p ^ t) := by
  classical
  let φ₁ : R →+* A := algebraMap R A
  let d₀ : A := P₀.derivative.eval₂ φ₀ α₀
  let d₁ : A := (P₀.map φ₁).derivative.eval α₁
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₁ hφ₁).toAlgebra
  let α₁K : FractionRing A := algebraMap A (FractionRing A) α₁
  let wK : FractionRing A := algebraMap A (FractionRing A) w
  let K₁ : IntermediateField (FractionRing R) (FractionRing A) :=
    IntermediateField.adjoin (FractionRing R) {α₁K}
  have hK₁_eq : K₁ = separableClosure (FractionRing R) (FractionRing A) := by
    have hsub : K₁.toSubmodule =
        (separableClosure (FractionRing R) (FractionRing A)).toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq hK₁_le (hK₁_finrank.trans hs_eq.symm)
    ext x; exact SetLike.ext_iff.mp hsub x
  have _ : Algebra.IsAlgebraic (FractionRing R) (FractionRing A) :=
    Algebra.IsAlgebraic.of_finite _ _
  have _ : IsPurelyInseparable K₁ (FractionRing A) := by
    rw [hK₁_eq]; exact separableClosure.isPurelyInseparable (FractionRing R) (FractionRing A)
  have _ : CharP (FractionRing R) p :=
    charP_of_injective p (IsFractionRing.injective R (FractionRing R))
  have _ : CharP (FractionRing A) p :=
    charP_of_injective p (IsFractionRing.injective A (FractionRing A))
  have _ : CharP K₁ p := charP_of_injective p (algebraMap (FractionRing R) K₁).injective
  have _ : ExpChar K₁ p := ExpChar.prime hp.out
  have _ : ExpChar A p := ExpChar.prime hp.out
  have _ : IsScalarTower R (FractionRing R) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A (FractionRing A)]
      exact (fracMap_algebraMap φ₁ hφ₁ r).symm
  let _ : Algebra R K₁ :=
    ((algebraMap (FractionRing R) K₁).comp (algebraMap R (FractionRing R))).toAlgebra
  have _ : IsScalarTower R (FractionRing R) K₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hK₁_comp : K₁.val.toRingHom.comp (algebraMap R K₁) = algebraMap R (FractionRing A) := by
    ext r
    change K₁.val (algebraMap (FractionRing R) K₁ (algebraMap R (FractionRing R) r)) =
      algebraMap R (FractionRing A) r
    rw [K₁.val.commutes, IsScalarTower.algebraMap_apply R A (FractionRing A)]
    exact fracMap_algebraMap φ₁ hφ₁ r
  let As₁ := integralClosure R K₁
  have _ : FiniteDimensional (FractionRing R) K₁ :=
    FiniteDimensional.of_injective K₁.val.toLinearMap K₁.val.injective
  have _ : Algebra.IsSeparable (FractionRing R) K₁ := by
    rw [hK₁_eq]; exact separableClosure.isSeparable (FractionRing R) (FractionRing A)
  have hFinAs₁ : Module.Finite R As₁ := IsIntegralClosure.finite R (FractionRing R) K₁ As₁
  have _ : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R A
  have hAs₁_in_A :
      ∀ x : As₁, ∃ a : A, algebraMap A (FractionRing A) a = (x.1 : FractionRing A) := by
    intro x
    obtain ⟨Q, hQm, hQx⟩ := x.2
    have hx_intR : IsIntegral R (x.1 : FractionRing A) := by
      refine ⟨Q, hQm, ?_⟩
      have h := congrArg K₁.val.toRingHom hQx
      rw [map_zero, Polynomial.hom_eval₂, hK₁_comp] at h
      exact h
    exact IsIntegrallyClosed.isIntegral_iff.mp hx_intR.tower_top
  choose ι₁_fun hι₁_fun using hAs₁_in_A
  let ι₁ : As₁ →+* A :=
    { toFun := ι₁_fun
      map_one' := IsFractionRing.injective A (FractionRing A) (by rw [hι₁_fun, map_one]; rfl)
      map_mul' := fun x y ↦ IsFractionRing.injective A (FractionRing A)
        (by rw [hι₁_fun, map_mul, hι₁_fun, hι₁_fun]; rfl)
      map_zero' := IsFractionRing.injective A (FractionRing A) (by rw [hι₁_fun, map_zero]; rfl)
      map_add' := fun x y ↦ IsFractionRing.injective A (FractionRing A)
        (by rw [hι₁_fun, map_add, hι₁_fun, hι₁_fun]; rfl) }
  have hι₁_app (x : As₁) : algebraMap A (FractionRing A) (ι₁ x) = (x.1 : FractionRing A) :=
    hι₁_fun x
  have hι₁_inj : Function.Injective ι₁ := fun x y h ↦ by
    apply Subtype.ext; apply Subtype.ext; rw [← hι₁_app x, ← hι₁_app y, h]
  have hι₁_alg (r : R) : ι₁ (algebraMap R As₁ r) = φ₁ r :=
    IsFractionRing.injective A (FractionRing A) (by
      rw [hι₁_app]
      have h := RingHom.congr_fun hK₁_comp r
      rw [IsScalarTower.algebraMap_apply R A (FractionRing A)] at h
      exact h)
  have hpow_in_As₁ : ∀ a : A, ∃ x : As₁, ι₁ x = a ^ (p ^ e) := by
    intro a
    obtain ⟨t', y, hy⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K₁ p
      (algebraMap A (FractionRing A) a)
    have ht'_le : t' ≤ e := by
      have hdeg_le : (minpoly K₁ (algebraMap A (FractionRing A) a)).natDegree ≤ e := by
        have h1 : Module.finrank K₁ (IntermediateField.adjoin K₁
            {algebraMap A (FractionRing A) a}) =
            (minpoly K₁ (algebraMap A (FractionRing A) a)).natDegree :=
          IntermediateField.adjoin.finrank
            (Algebra.IsIntegral.isIntegral (R := K₁) (algebraMap A (FractionRing A) a))
        have h2 : Module.finrank K₁ (IntermediateField.adjoin K₁
            {algebraMap A (FractionRing A) a}) ≤ Module.finrank K₁ (FractionRing A) :=
          Submodule.finrank_le (IntermediateField.adjoin K₁
            {algebraMap A (FractionRing A) a}).toSubmodule
        have h3 : Module.finrank K₁ (FractionRing A) ≤ e := by
          have hmul := Module.finrank_mul_finrank (FractionRing R) K₁ (FractionRing A)
          rw [hK₁_finrank, show Module.finrank (FractionRing R) (FractionRing A) = e from htot₁]
            at hmul
          nlinarith
        rw [← h1]; exact h2.trans h3
      have hdeg_eq : (minpoly K₁ (algebraMap A (FractionRing A) a)).natDegree = p ^ t' := by
        rw [hy]; exact natDegree_X_pow_sub_C_eq (Nat.one_le_pow t' p hp.out.pos) y
      have he_lt : e < p ^ e := Nat.lt_pow_self hp.out.one_lt
      by_contra hgt
      have : p ^ e ≤ p ^ t' := Nat.pow_le_pow_right hp.out.pos (le_of_not_ge hgt)
      omega
    have haev := minpoly.aeval K₁ (algebraMap A (FractionRing A) a)
    rw [hy, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    have hpow_eq : (algebraMap A (FractionRing A) a) ^ (p ^ e) =
        ((y ^ (p ^ (e - t')) : K₁) : FractionRing A) := by
      have hexp : p ^ e = p ^ t' * p ^ (e - t') := by
        rw [← pow_add, Nat.add_sub_of_le ht'_le]
      rw [hexp, pow_mul, haev]
      change (K₁.val y) ^ (p ^ (e - t')) = K₁.val (y ^ (p ^ (e - t')))
      rw [map_pow]
    have hint_y : IsIntegral R (y ^ (p ^ (e - t'))) := by
      obtain ⟨Q, hQm, hQa⟩ := (Algebra.IsIntegral.isIntegral (R := R) a).pow (p ^ e)
      refine ⟨Q, hQm, ?_⟩
      apply K₁.val.injective
      change K₁.val.toRingHom _ = K₁.val.toRingHom 0
      rw [map_zero, Polynomial.hom_eval₂, hK₁_comp]
      change Polynomial.eval₂ (algebraMap R (FractionRing A))
        ((y ^ (p ^ (e - t')) : K₁) : FractionRing A) Q = 0
      rw [← hpow_eq, ← map_pow]
      have h := congrArg (algebraMap A (FractionRing A)) hQa
      rw [map_zero, Polynomial.hom_eval₂] at h
      have hcompA : (algebraMap A (FractionRing A)).comp (algebraMap R A) =
          algebraMap R (FractionRing A) := by
        ext r; exact (IsScalarTower.algebraMap_apply R A (FractionRing A) r).symm
      rwa [hcompA] at h
    refine ⟨⟨y ^ (p ^ (e - t')), hint_y⟩, ?_⟩
    apply IsFractionRing.injective A (FractionRing A)
    rw [hι₁_app, map_pow, hpow_eq]
  have hα₁_intK : IsIntegral R (⟨α₁K, IntermediateField.subset_adjoin _ _ rfl⟩ : K₁) := by
    obtain ⟨Q, hQm, hQa⟩ := Algebra.IsIntegral.isIntegral (R := R) α₁
    refine ⟨Q, hQm, ?_⟩
    apply K₁.val.injective
    change K₁.val.toRingHom _ = K₁.val.toRingHom 0
    rw [map_zero, Polynomial.hom_eval₂, hK₁_comp]
    have h := congrArg (algebraMap A (FractionRing A)) hQa
    rw [map_zero, Polynomial.hom_eval₂] at h
    have hcompA : (algebraMap A (FractionRing A)).comp (algebraMap R A) =
        algebraMap R (FractionRing A) := by
      ext r; exact (IsScalarTower.algebraMap_apply R A (FractionRing A) r).symm
    rwa [hcompA] at h
  let α₁_1 : As₁ := ⟨⟨α₁K, IntermediateField.subset_adjoin _ _ rfl⟩, hα₁_intK⟩
  have hα₁_1 : ι₁ α₁_1 = α₁ := IsFractionRing.injective A (FractionRing A) (hι₁_app α₁_1)
  let d₁_1 : As₁ := (P₀.map (algebraMap R As₁)).derivative.eval α₁_1
  have hd₁_1 : ι₁ d₁_1 = d₁ := by
    have hcomp : ι₁.comp (algebraMap R As₁) = φ₁ := by ext r; exact hι₁_alg r
    simp only [d₁_1, d₁, Polynomial.derivative_map, Polynomial.eval_map]
    rw [Polynomial.hom_eval₂, hcomp, hα₁_1]
  obtain ⟨π₁, hπ₁⟩ := hpow_in_As₁ (d₀ * u₀ ^ N)
  have hd₁_dvd_π₁ : d₁_1 ∣ π₁ := by
    obtain ⟨z, hz⟩ := hpow_in_As₁ ((u_d⁻¹ : Aˣ) * u₀ ^ N)
    refine ⟨d₁_1 ^ (p ^ e - 1) * z, ?_⟩
    apply hι₁_inj
    rw [hπ₁, map_mul, map_mul, map_pow, hd₁_1, hz, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel (Nat.one_le_pow e p hp.out.pos), ← mul_pow]
    have hd_eq : d₀ = d₁ * (u_d⁻¹ : Aˣ) := by
      dsimp only [d₁, φ₁]; rw [hu_d, mul_assoc, Units.mul_inv, mul_one]
    rw [hd_eq, mul_assoc]
  have hπ₁_mem_J : π₁ ∈ (maximalIdeal R).map (algebraMap R As₁) := by
    rw [Ideal.mem_span_pair] at huN_mem
    obtain ⟨a₁, a₂, ha₁₂⟩ := huN_mem
    obtain ⟨z₁, hz₁⟩ := hpow_in_As₁ (d₀ * a₁)
    obtain ⟨z₂, hz₂⟩ := hpow_in_As₁ (d₀ * a₂)
    have hπ₁_eq : π₁ = z₁ * algebraMap R As₁ xR ^ (p ^ e) +
        z₂ * algebraMap R As₁ yR ^ (p ^ e) := by
      apply hι₁_inj
      rw [hπ₁, map_add, map_mul, map_mul, map_pow, map_pow, hz₁, hz₂, hι₁_alg, hι₁_alg]
      have hmul : d₀ * u₀ ^ N = (d₀ * a₁) * φ₁ xR + (d₀ * a₂) * φ₁ yR := by rw [← ha₁₂]; ring
      rw [hmul, add_pow_expChar_pow, ← mul_pow, ← mul_pow]
    rw [hπ₁_eq]
    refine add_mem (Ideal.mul_mem_left _ z₁ ?_) (Ideal.mul_mem_left _ z₂ ?_)
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_le_self (pow_ne_zero e hp.out.ne_zero)
        (Ideal.pow_mem_pow hxR _))
    · rw [← map_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.pow_le_self (pow_ne_zero e hp.out.ne_zero)
        (Ideal.pow_mem_pow hyR _))
  obtain ⟨t, yK, hyK⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K₁ p wK
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, pow_one] at hyK
    have haev := minpoly.aeval K₁ wK
    rw [hyK, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    have hw_in : wK ∈ K₁ := by
      have h := yK.2
      change algebraMap K₁ (FractionRing A) yK ∈ K₁ at h
      rwa [← haev] at h
    exact hw_nmem_K₁ hw_in
  have hpt_ge : 2 ≤ p ^ t :=
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos ht_pos
  have hwK_pow : wK ^ (p ^ t) = (yK : FractionRing A) := by
    have haev := minpoly.aeval K₁ wK
    rw [hyK, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
    exact haev
  have hyK_int : IsIntegral R yK := by
    obtain ⟨Q, hQm, hQa⟩ := (Algebra.IsIntegral.isIntegral (R := R) w).pow (p ^ t)
    refine ⟨Q, hQm, ?_⟩
    apply K₁.val.injective
    change K₁.val.toRingHom _ = K₁.val.toRingHom 0
    rw [map_zero, Polynomial.hom_eval₂, hK₁_comp]
    change Polynomial.eval₂ (algebraMap R (FractionRing A)) (yK : FractionRing A) Q = 0
    rw [← hwK_pow, ← map_pow]
    have h := congrArg (algebraMap A (FractionRing A)) hQa
    rw [map_zero, Polynomial.hom_eval₂] at h
    have hcompA : (algebraMap A (FractionRing A)).comp (algebraMap R A) =
        algebraMap R (FractionRing A) := by
      ext r; exact (IsScalarTower.algebraMap_apply R A (FractionRing A) r).symm
    rwa [hcompA] at h
  let y₁ : As₁ := ⟨yK, hyK_int⟩
  have hy₁ : ι₁ y₁ = w ^ (p ^ t) :=
    IsFractionRing.injective A (FractionRing A) (by rw [hι₁_app, map_pow]; exact hwK_pow.symm)
  exact ⟨As₁, inferInstance, inferInstance, hFinAs₁, ι₁, As₁.val.toRingHom, t,
    α₁_1, d₁_1, π₁, y₁, hι₁_inj, hι₁_alg, hι₁_app, ht_pos, hpt_ge, hyK,
    hα₁_1, rfl, hd₁_1, hπ₁, hd₁_dvd_π₁, hπ₁_mem_J, hy₁⟩

/-- Step 2 of building `M = As₁[w]`: adjoin `w` to `As₁` inside `A`, establish that
`{1, w, ..., w^(p^t - 1)}` is a free `As₁`-basis of `M`, and establish `J_M`-adic completeness. -/
theorem exists_finite_subring_with_w_basis {R A : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [IsLocalRing A]
    {p : ℕ} [hp : Fact p.Prime] [CharP R p] [CharP A p]
    (φ₀ : R →+* A) [Algebra R A] (hloc₁ : IsLocalHom (algebraMap R A))
    (hφ₁ : Function.Injective (algebraMap R A)) [Module.Finite R A]
    {xR yR : R} (hxR : xR ∈ maximalIdeal R) (hyR : yR ∈ maximalIdeal R)
    {u₀ : A} {N : ℕ} (huN_mem : u₀ ^ N ∈ Ideal.span {algebraMap R A xR, algebraMap R A yR})
    {e s : ℕ} (hs_pos : 0 < s)
    (hfd₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
            FiniteDimensional (FractionRing R) (FractionRing A))
    (htot₁ : totalDegree (algebraMap R A) hφ₁ = e)
    {α₀ α₁ w : A} {P₀ : R[X]} (u_d : Aˣ)
    (hu_d : (P₀.map (algebraMap R A)).derivative.eval α₁ = P₀.derivative.eval₂ φ₀ α₀ * (u_d : A))
    (hK₁_finrank : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      Module.finrank (FractionRing R)
        (IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}) = s)
    (hK₁_le : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁} ≤
        separableClosure (FractionRing R) (FractionRing A))
    (hw_nmem_K₁ : let _ := (fracMap (algebraMap R A) hφ₁).toAlgebra
      algebraMap A (FractionRing A) w ∉
        IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁})
    (hs_eq : sepDegree (algebraMap R A) hφ₁ = s) :
    ∃ (As₁ M : Type u) (_ : CommRing As₁) (_ : CommRing M) (_ : IsNoetherianRing M) (_ : CharP M p)
      (_ : Algebra R As₁) (_ : Algebra As₁ M) (_ : Algebra R M) (_ : IsScalarTower R As₁ M)
      (ι₁ : As₁ →+* A) (ιM : M →+* A) (t : ℕ),
      Function.Injective ι₁ ∧ Function.Injective ιM ∧
      (∀ r : R, ι₁ (algebraMap R As₁ r) = algebraMap R A r) ∧
      ιM.comp (algebraMap R M) = algebraMap R A ∧
      ιM.comp (algebraMap As₁ M) = ι₁ ∧
      IsAdicComplete ((maximalIdeal R).map (algebraMap R M)) M ∧
      ((maximalIdeal R).map (algebraMap R M)).map ιM ≤ maximalIdeal A ∧
      1 ≤ t ∧ 2 ≤ p ^ t ∧
      ∃ (α₁_1 d₁_1 π₁ y₁ : As₁) (wM : M) (basM : Module.Basis (Fin (p ^ t)) As₁ M),
        ι₁ α₁_1 = α₁ ∧
        d₁_1 = (P₀.map (algebraMap R As₁)).derivative.eval α₁_1 ∧
        ι₁ d₁_1 = (P₀.map (algebraMap R A)).derivative.eval α₁ ∧
        ι₁ π₁ = (P₀.derivative.eval₂ φ₀ α₀ * u₀ ^ N) ^ (p ^ e) ∧
        d₁_1 ∣ π₁ ∧
        π₁ ∈ (maximalIdeal R).map (algebraMap R As₁) ∧
        ιM wM = w ∧
        wM ^ (p ^ t) = algebraMap As₁ M y₁ ∧
        (∀ i : Fin (p ^ t), basM i = wM ^ i.1) := by
  classical
  let φ₁ : R →+* A := algebraMap R A
  let _ : Algebra (FractionRing R) (FractionRing A) := (fracMap φ₁ hφ₁).toAlgebra
  let K₁ := IntermediateField.adjoin (FractionRing R) {algebraMap A (FractionRing A) α₁}
  let wK : FractionRing A := algebraMap A (FractionRing A) w
  obtain ⟨As₁, _, _, _, ι₁, j₁, t, α₁_1, d₁_1, π₁, y₁, hι₁_inj, hι₁_alg, hι₁_app, ht_pos, hpt_ge,
      hyK, hα₁_1, hd₁_1_def, hd₁_1, hπ₁, hd₁_dvd_π₁, hπ₁_mem_J, hy₁⟩ :=
    exists_integral_closure_lifts (p := p) φ₀ hφ₁ hxR hyR huN_mem hs_pos hfd₁ htot₁ u_d hu_d
      hK₁_finrank hK₁_le hw_nmem_K₁ hs_eq
  let _ : Algebra As₁ A := ι₁.toAlgebra
  have _ : IsScalarTower R As₁ A := IsScalarTower.of_algebraMap_eq fun r ↦ (hι₁_alg r).symm
  let M := Algebra.adjoin As₁ ({w} : Set A)
  let ιM : M →+* A := M.val.toRingHom
  have hιM_inj : Function.Injective ιM := Subtype.val_injective
  let wM : M := ⟨w, Algebra.subset_adjoin rfl⟩
  have hwM_pow : wM ^ (p ^ t) = algebraMap As₁ M y₁ := by
    apply hιM_inj
    change w ^ (p ^ t) = ι₁ y₁
    exact hy₁.symm
  have hM_li : LinearIndependent As₁ (fun i : Fin (p ^ t) ↦ wM ^ i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hpoly0 :
        Polynomial.aeval wK (∑ i : Fin (p ^ t), Polynomial.monomial i.1 (j₁ (f i))) = 0 := by
      have h1 := congrArg (algebraMap A (FractionRing A) ∘ ιM) hf
      simp only [Function.comp_apply, map_sum, map_zero] at h1
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1
      rw [Polynomial.aeval_monomial]
      change (j₁ (f i) : FractionRing A) * wK ^ i.1 = _
      rw [← hι₁_app (f i), ← map_pow, ← map_mul]
      rfl
    have hdeg_lt : (∑ i : Fin (p ^ t), Polynomial.monomial i.1 (j₁ (f i))).natDegree < p ^ t := by
      have hle : (∑ i : Fin (p ^ t), Polynomial.monomial i.1 (j₁ (f i))).natDegree ≤ p ^ t - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ by
          have h1 := Polynomial.natDegree_monomial_le (m := i.1) (j₁ (f i))
          omega
      omega
    have hP0 : (∑ i : Fin (p ^ t), Polynomial.monomial i.1 (j₁ (f i)) : K₁[X]) = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K₁ wK hpoly0) hne
      have hmin_deg : (minpoly K₁ wK).natDegree = p ^ t := by
        rw [hyK]; exact natDegree_X_pow_sub_C_eq (Nat.one_le_pow t p hp.out.pos) (j₁ y₁)
      omega
    intro i
    have hc := congrArg (Polynomial.lcoeff K₁ i.1) hP0
    rw [map_sum, map_zero] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply] at hc
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.val_ne_of_ne hji])
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at hc
    simp only [↓reduceIte] at hc
    apply hι₁_inj
    apply IsFractionRing.injective A (FractionRing A)
    rw [hι₁_app, hc, map_zero, map_zero]; rfl
  have hM_span : Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, ha⟩ _
    have hind : ∀ x (hx : x ∈ M),
        (⟨x, hx⟩ : M) ∈ Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)) := by
      intro x hx
      induction hx using Algebra.adjoin_induction with
      | mem z hz =>
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact Submodule.subset_span ⟨⟨1, by omega⟩, by simp [wM]⟩
      | algebraMap r =>
        have : (⟨algebraMap As₁ A r, M.algebraMap_mem r⟩ : M) = r • (wM ^ 0) := by
          apply Subtype.ext; simp [Algebra.smul_def]
        rw [this]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩)
      | add x y hx hy ihx ihy => exact add_mem ihx ihy
      | mul x y hx hy ihx ihy =>
        have hmul_wM : ∀ m ∈ Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)),
            m * wM ∈ Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)) := by
          intro m hm
          refine Submodule.span_induction
            (mem := fun z hz ↦ by
              rcases hz with ⟨i, rfl⟩
              by_cases hlt_i : i.1 + 1 < p ^ t
              · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt_i⟩, by dsimp only; rw [pow_succ]⟩
              · have heq_i : i.1 + 1 = p ^ t := by omega
                rw [← pow_succ, heq_i, hwM_pow, show algebraMap As₁ M y₁ = y₁ • (wM ^ 0) by
                  simp [Algebra.smul_def]]
                exact Submodule.smul_mem _ y₁ (Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩))
            (zero := by simp)
            (add := fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
            (smul := fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hm
        have hmul_pow : ∀ n : ℕ,
            ∀ m ∈ Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)),
              m * wM ^ n ∈ Submodule.span As₁ (Set.range (fun i : Fin (p ^ t) ↦ wM ^ i.1)) := by
          intro n; induction n with
          | zero => intro m hm; simpa using hm
          | succ n ihn => intro m hm; rw [pow_succ, ← mul_assoc]; exact hmul_wM _ (ihn m hm)
        change (⟨x, hx⟩ : M) * (⟨y, hy⟩ : M) ∈ _
        refine Submodule.span_induction
          (mem := fun z hz ↦ by rcases hz with ⟨i, rfl⟩; exact hmul_pow i.1 _ ihx)
          (zero := by simp)
          (add := fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
          (smul := fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) ihy
    exact hind a ha
  let basM : Module.Basis (Fin (p ^ t)) As₁ M := Module.Basis.mk hM_li hM_span.ge
  have hbasM_app (i : Fin (p ^ t)) : basM i = wM ^ i.1 := by simp [basM]
  have _ : Module.Finite As₁ M := Module.Finite.of_basis basM
  have _ : Module.Finite R M := Module.Finite.trans As₁ M
  have hNoethM : IsNoetherianRing M := Algebra.FiniteType.isNoetherianRing R M
  have hφ₁M : ιM.comp (algebraMap R M) = φ₁ := by
    ext r; exact (IsScalarTower.algebraMap_apply R As₁ A r).trans (hι₁_alg r)
  have hφ₁M_inj : Function.Injective (algebraMap R M) := fun r₁ r₂ h ↦
    hφ₁ (by change φ₁ r₁ = φ₁ r₂; rw [← hφ₁M, RingHom.comp_apply, RingHom.comp_apply, h])
  have hCharM : CharP M p := charP_of_injective p hφ₁M_inj
  have hcomp_As₁ : ιM.comp (algebraMap As₁ M) = ι₁ := by ext x; rfl
  have hCompM : IsAdicComplete ((maximalIdeal R).map (algebraMap R M)) M :=
    (IsAdicComplete.map_algebraMap_iff (maximalIdeal R) M).mpr
      (IsAdicComplete.of_finite (maximalIdeal R) M)
  have hJM_le : ((maximalIdeal R).map (algebraMap R M)).map ιM ≤ maximalIdeal A := by
    rw [Ideal.map_map, hφ₁M, Ideal.map_le_iff_le_comap]
    intro r hr; exact map_mem_maximalIdeal φ₁ hr
  exact ⟨As₁, M, inferInstance, inferInstance, hNoethM, hCharM, inferInstance, inferInstance,
    inferInstance, inferInstance, ι₁, ιM, t, hι₁_inj, hιM_inj, hι₁_alg, hφ₁M, hcomp_As₁,
    hCompM, hJM_le, ht_pos, hpt_ge, α₁_1, d₁_1, π₁, y₁, wM, basM, hα₁_1, hd₁_1_def, hd₁_1, hπ₁,
    hd₁_dvd_π₁, hπ₁_mem_J, rfl, hwM_pow, hbasM_app⟩

end AlgebraicGeometry
