/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveGmVanishing
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveJetCalculus
public import TauCeti.AlgebraicGeometry.Curves.Cohomology
public import TauCeti.AlgebraicGeometry.Curves.Smooth
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! # Prime-to-Characteristic Divisibility of Curve Picard Groups

Proves prime-to-characteristic `n`-divisibility of `Cl⁰(F)` for every algebraic function field
`F / Ω` over an algebraically closed field `Ω` via an explicit étale incidence correspondence
whose fiber Jacobian determinant is nonvanishing by the Weil-differential residue theorem.
Derives prime-to-characteristic divisibility of `Pic⁰(C)` for smooth proper curves `C / Ω`,
and of `Pic(U)` and `H¹_ét(U, 𝔾_m)` for smooth nonproper and affine curves `U / Ω`.
-/

public section

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private theorem exists_div_of_fiber_hom {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [DecidableEq Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F)
    (M : StandardEtaleAffineRing Ω F) (n : ℕ) {g : ℕ}
    (R_pts B_pts : Fin g → Place Ω F) (j0 : Fin g) (P : Place Ω F)
    (D_ref : Divisor Ω F) (f_ref_u : Fˣ)
    (hdiv_fref : Divisor.principal hF f_ref_u + D_ref =
      (∑ j, WeilDivisor.ofPoint (B_pts j)) + n • (∑ i, WeilDivisor.ofPoint (R_pts i)))
    (hdeg_Dref : Divisor.degree D_ref = (n + 1 : ℤ) * g)
    (hD_B : ∀ j, D_ref.coeff (B_pts j) = 0) (hD_P0 : D_ref.coeff P = 0)
    (hhref_unit : IsUnit (algebraMap (Polynomial Ω) M.A
      (∏ a ∈ D_ref.support.image (fun Q ↦ ratPlaceVal hF Q M.t), (Polynomial.X - Polynomial.C a))))
    (bL : Module.Basis (Fin (g * n + 1)) Ω (riemannRochSpace D_ref))
    (a_b : Fin (g * n + 1) → M.A) (ha_b : ∀ r, algebraMap M.A F (a_b r) = bL r)
    (jet : M.A →ₐ[Ω] TruncatedJetRing M.A (n + 2))
    (hjetX : jet (algebraMap (Polynomial Ω) M.A Polynomial.X) =
      truncatedJetMk M.A (n + 2)
        (Polynomial.C (algebraMap (Polynomial Ω) M.A Polynomial.X) + Polynomial.X))
    (hjet0 : ∀ a : M.A, truncatedJetProj0 (n + 2) (by omega) (jet a) = a)
    (hP_in_A : ∀ a : M.A, algebraMap M.A F a ∈ P.integers)
    (hB_in_A : ∀ j (a : M.A), algebraMap M.A F a ∈ (B_pts j).integers)
    (r₀ : Fin (g * n + 1))
    (ψ_W : IteratedTensor Ω M.A g ⊗[Ω] IteratedTensor Ω M.A g →ₐ[Ω] Ω)
    (hsc_ne : ψ_W ((1 : IteratedTensor Ω M.A g) ⊗ₜ[Ω] cramerKernelVec
      (Matrix.of fun (row : Fin (g * n)) (r : Fin (g * n + 1)) ↦
        let im := finProdFinEquiv.symm row
        iteratedTensorIn im.1 (truncatedJetCoeff (n + 2) im.2.1 (by omega) (jet (a_b r)))) r₀) ≠ 0)
    (hsQQ_ne : ψ_W (∏ p ∈ Finset.univ.filter (fun p : Fin g × Fin g ↦ p.1 ≠ p.2),
      (1 : IteratedTensor Ω M.A g) ⊗ₜ[Ω]
        (iteratedTensorIn p.1 (algebraMap (Polynomial Ω) M.A Polynomial.X) -
          iteratedTensorIn p.2 (algebraMap (Polynomial Ω) M.A Polynomial.X))) ≠ 0)
    (hsPP_ne : ψ_W (∏ p ∈ Finset.univ.filter (fun p : Fin g × Fin g ↦ p.1 ≠ p.2),
      (iteratedTensorIn p.1 (algebraMap (Polynomial Ω) M.A Polynomial.X) -
        iteratedTensorIn p.2 (algebraMap (Polynomial Ω) M.A Polynomial.X)) ⊗ₜ[Ω]
        (1 : IteratedTensor Ω M.A g)) ≠ 0)
    (hsPQ_ne : ψ_W (∏ p : Fin g × Fin g,
      ((iteratedTensorIn p.1 (algebraMap (Polynomial Ω) M.A Polynomial.X)) ⊗ₜ[Ω]
        (1 : IteratedTensor Ω M.A g) -
        (1 : IteratedTensor Ω M.A g) ⊗ₜ[Ω]
          (iteratedTensorIn p.2 (algebraMap (Polynomial Ω) M.A Polynomial.X)))) ≠ 0)
    (hG0 : ∀ j : Fin g, ψ_W (∑ r : Fin (g * n + 1),
      (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] cramerKernelVec
        (Matrix.of fun (row : Fin (g * n)) (r : Fin (g * n + 1)) ↦
          let im := finProdFinEquiv.symm row
          iteratedTensorIn im.1 (truncatedJetCoeff (n + 2) im.2.1 (by omega) (jet (a_b r)))) r) = 0)
    (hψ_P : ∀ (j : Fin g) (a : M.A),
      ψ_W ((iteratedTensorIn j a) ⊗ₜ[Ω] (1 : IteratedTensor Ω M.A g)) =
        ratPlaceEvalHom hF (if j = j0 then P else B_pts j)
          ⟨algebraMap M.A F a, by split_ifs; exacts [hP_in_A a, hB_in_A j a]⟩) :
    ∃ y : (Divisor.degreeClass hF).ker, n • y =
      ⟨(Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)), by
        rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, map_sub,
          Divisor.degree_ofPoint, Divisor.degree_ofPoint,
          P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
          (B_pts j0).degree_eq_one_of_isAlgClosed_of_isFunctionField hF, sub_self]⟩ := by
  classical
  let A := M.A; let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
  let SP := IteratedTensor Ω A g; let SQ := IteratedTensor Ω A g
  let N : ℕ := g * n
  let D_jet (k : ℕ) (hk : k < n + 2) (a : A) : A := truncatedJetCoeff (n + 2) k hk (jet a)
  let M_jet : Matrix (Fin N) (Fin (N + 1)) SQ := Matrix.of fun row r ↦
    let im := finProdFinEquiv.symm row; iteratedTensorIn im.1 (D_jet im.2.1 (by omega) (a_b r))
  let c_vec : Fin (N + 1) → SQ := cramerKernelVec M_jet
  let h_ref : Polynomial Ω :=
    ∏ a ∈ D_ref.support.image (fun Q ↦ ratPlaceVal hF Q M.t), (Polynomial.X - Polynomial.C a)
  let B_div : Divisor Ω F := ∑ j : Fin g, WeilDivisor.ofPoint (B_pts j)
  let R_div : Divisor Ω F := ∑ i : Fin g, WeilDivisor.ofPoint (R_pts i)
  have hdeg_sum (pts : Fin g → Place Ω F) :
      Divisor.degree (∑ i : Fin g, WeilDivisor.ofPoint (pts i)) = g := by
    rw [map_sum]
    calc ∑ i : Fin g, Divisor.degree (WeilDivisor.ofPoint (pts i))
        = ∑ _i : Fin g, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Divisor.degree_ofPoint, (pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
              Nat.cast_one]
      _ = g := by simp
  have hcoeff_sum {pts : Fin g → Place Ω F} (hinj : Function.Injective pts) (i : Fin g) :
      (∑ j : Fin g, WeilDivisor.ofPoint (pts j)).coeff (pts i) = 1 := by
    change (∑ j : Fin g, WeilDivisor.ofPoint (pts j)) (pts i) = 1
    rw [Finset.sum_apply', Finset.sum_eq_single i]
    · exact WeilDivisor.coeff_ofPoint_self (pts i)
    · intro j _ hji; exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hji (hinj h.symm))
    · intro h; exact (h (Finset.mem_univ i)).elim
  let ψ_Q (i : Fin g) : A →ₐ[Ω] Ω :=
    ψ_W.comp ((Algebra.TensorProduct.includeRight (R := Ω) (A := SP) (B := SQ)).comp
      (iteratedTensorIn i))
  have hQ_ne_bot (i : Fin g) : RingHom.ker (ψ_Q i).toRingHom ≠ ⊥ := fun hbot ↦ by
    have hmem : tA - algebraMap Ω A (ψ_Q i tA) ∈ RingHom.ker (ψ_Q i).toRingHom := by
      simp [RingHom.mem_ker, map_sub, (ψ_Q i).commutes]
    rw [hbot, Ideal.mem_bot, sub_eq_zero] at hmem
    have := congrArg (algebraMap A F) hmem
    rw [M.algebraMap_X, ← IsScalarTower.algebraMap_apply Ω A F] at this
    exact M.htr ⟨Polynomial.X - Polynomial.C (ψ_Q i tA), Polynomial.X_sub_C_ne_zero _, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, this, sub_self]⟩
  let Q_pts (i : Fin g) : Place Ω F := Place.ofPrime Ω F
    ⟨RingHom.ker (ψ_Q i).toRingHom, RingHom.ker_isPrime _, hQ_ne_bot i⟩
  have hQ_in_A (i : Fin g) (a : A) : algebraMap A F a ∈ (Q_pts i).integers :=
    Place.algebraMap_mem_integers_ofPrime Ω F _ a
  have hQ_ev (i : Fin g) (a : A) :
      ratPlaceEvalHom hF (Q_pts i) ⟨algebraMap A F a, hQ_in_A i a⟩ = ψ_Q i a := by
    rw [ratPlaceEvalHom_eq_iff]
    have hmem : a - algebraMap Ω A (ψ_Q i a) ∈ RingHom.ker (ψ_Q i).toRingHom := by
      simp [RingHom.mem_ker, map_sub, (ψ_Q i).commutes]
    let pQ : IsDedekindDomain.HeightOneSpectrum A :=
      ⟨RingHom.ker (ψ_Q i).toRingHom, RingHom.ker_isPrime _, hQ_ne_bot i⟩
    have hval : pQ.valuation F (algebraMap A F (a - algebraMap Ω A (ψ_Q i a))) < 1 :=
      (pQ.valuation_lt_one_iff_mem (K := F) _).mpr hmem
    change (Place.ofPrime Ω F pQ).valuation (algebraMap A F a - algebraMap Ω F (ψ_Q i a)) < 1
    rw [Place.valuation_ofPrime]
    simpa [map_sub, ← IsScalarTower.algebraMap_apply Ω A F] using hval
  have hQ_unif (i : Fin g) :
      (Q_pts i).ord (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) = 1 := by
    have := ord_sub_eq_one_of_etale (A := A) hF (Q_pts i) (hQ_in_A i)
    rwa [M.algebraMap_X] at this
  let P_pts (j : Fin g) : Place Ω F := if j = j0 then P else B_pts j
  have hP_pts_in_A (j : Fin g) (a : A) : algebraMap A F a ∈ (P_pts j).integers := by
    dsimp only [P_pts]; split_ifs with hj; exacts [hP_in_A a, hB_in_A j a]
  have hrat_eq {P₁ P₂ : Place Ω F} {x : F} {h₁ h₂} (heq : P₁ = P₂) :
      ratPlaceEvalHom hF P₁ ⟨x, h₁⟩ = ratPlaceEvalHom hF P₂ ⟨x, h₂⟩ := by subst heq; rfl
  have hQ_inj : Function.Injective Q_pts := fun i₁ i₂ h ↦ by
    by_contra hne
    have h0 : ψ_W ((1 : SP) ⊗ₜ[Ω] (iteratedTensorIn i₁ tA - iteratedTensorIn i₂ tA)) = 0 := by
      rw [TensorProduct.tmul_sub, map_sub]
      change ψ_Q i₁ tA - ψ_Q i₂ tA = 0
      rw [← hQ_ev i₁ tA, ← hQ_ev i₂ tA, sub_eq_zero]; exact hrat_eq h
    apply hsQQ_ne; rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₁, i₂), hne⟩) h0
  have hP_inj : Function.Injective P_pts := fun j₁ j₂ h ↦ by
    by_contra hne
    have h0 : ψ_W ((iteratedTensorIn j₁ tA - iteratedTensorIn j₂ tA) ⊗ₜ[Ω] (1 : SQ)) = 0 := by
      rw [TensorProduct.sub_tmul, map_sub, hψ_P j₁ tA, hψ_P j₂ tA, sub_eq_zero]; exact hrat_eq h
    apply hsPP_ne; rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (j₁, j₂), hne⟩) h0
  have hPQ_disj (j i : Fin g) : P_pts j ≠ Q_pts i := fun h ↦ by
    have h0 : ψ_W ((iteratedTensorIn j tA) ⊗ₜ[Ω] (1 : SQ) -
        (1 : SP) ⊗ₜ[Ω] (iteratedTensorIn i tA)) = 0 := by
      rw [map_sub, hψ_P j tA]; change _ - ψ_Q i tA = 0
      rw [← hQ_ev i tA, sub_eq_zero]; exact hrat_eq h
    apply hsPQ_ne; rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (j, i)) h0
  let f_val : F := ∑ r : Fin (N + 1), ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r) • (bL r : F)
  have hf_ne : f_val ≠ 0 := fun h0 ↦ hsc_ne <| by
    have hsub : (∑ r, ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r) • bL r : riemannRochSpace D_ref) = 0 :=
      Subtype.ext (by simpa [f_val] using h0)
    have h := congrArg (fun x ↦ bL.repr x r₀) hsub
    simp only [map_sum, map_smul, bL.repr_self, Finset.sum_apply', Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.zero_apply] at h
    exact h
  have hD_Q (i : Fin g) : D_ref.coeff (Q_pts i) = 0 := not_ne_iff.mp fun hne ↦ by
    have hmem := WeilDivisor.mem_support_iff.mpr hne
    have hhref_val : (Q_pts i).valuation (Polynomial.aeval M.t h_ref) = 1 := by
      have h1 : algebraMap A F (algebraMap (Polynomial Ω) A h_ref) =
          Polynomial.aeval M.t h_ref := by
        induction h_ref using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | monomial k c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
            map_pow, M.algebraMap_X, Polynomial.aeval_C, Polynomial.aeval_X,
            ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) A,
            ← IsScalarTower.algebraMap_apply Ω A F]
      obtain ⟨u, hu⟩ := hhref_unit
      have hu1 : (Q_pts i).valuation (algebraMap A F u.1) ≤ 1 :=
        (Q_pts i).mem_integers_iff.mp (hQ_in_A i u.1)
      have hu2 : (Q_pts i).valuation (algebraMap A F u.inv) ≤ 1 :=
        (Q_pts i).mem_integers_iff.mp (hQ_in_A i u.inv)
      have hmul : (Q_pts i).valuation (algebraMap A F u.1) *
          (Q_pts i).valuation (algebraMap A F u.inv) = 1 := by
        rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
      rw [← h1, ← hu]
      exact le_antisymm hu1 (by
        by_contra hlt; push Not at hlt
        have hlt1 : (Q_pts i).valuation (algebraMap A F u.1) *
            (Q_pts i).valuation (algebraMap A F u.inv) < 1 :=
          calc (Q_pts i).valuation (algebraMap A F u.1) *
                (Q_pts i).valuation (algebraMap A F u.inv)
              ≤ (Q_pts i).valuation (algebraMap A F u.1) * 1 :=
                mul_le_mul_of_nonneg_left hu2 zero_le
            _ = (Q_pts i).valuation (algebraMap A F u.1) := mul_one _
            _ < 1 := hlt
        rw [hmul] at hlt1; exact lt_irrefl 1 hlt1)
    have hsplit : Polynomial.aeval M.t h_ref =
        (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) *
          ∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase
            (ratPlaceVal hF (Q_pts i) M.t), (M.t - algebraMap Ω F a) := by
      simp only [h_ref, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_image.mpr ⟨Q_pts i, hmem, rfl⟩)).symm
    have hv1 : (Q_pts i).valuation (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) < 1 :=
      (ratPlaceEvalHom_eq_iff hF (Q_pts i) ⟨M.t, M.algebraMap_X ▸ hQ_in_A i tA⟩ _).mp
        (ratPlaceVal_of_mem hF _ _).symm
    have hv2 : (Q_pts i).valuation (∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase
        (ratPlaceVal hF (Q_pts i) M.t), (M.t - algebraMap Ω F a)) ≤ 1 :=
      (Q_pts i).mem_integers_iff.mp (prod_mem fun a _ ↦
        sub_mem (M.algebraMap_X ▸ hQ_in_A i tA) ((Q_pts i).algebraMap_mem_integers a))
    rw [hsplit, map_mul] at hhref_val
    have hlt1 : (Q_pts i).valuation (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) *
        (Q_pts i).valuation (∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase
          (ratPlaceVal hF (Q_pts i) M.t), (M.t - algebraMap Ω F a)) < 1 :=
      calc _ ≤ (Q_pts i).valuation (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) * 1 :=
              mul_le_mul_of_nonneg_left hv2 zero_le
        _ = (Q_pts i).valuation (M.t - algebraMap Ω F (ratPlaceVal hF (Q_pts i) M.t)) := mul_one _
        _ < 1 := hv1
    rw [hhref_val] at hlt1; exact lt_irrefl 1 hlt1
  have hD_P (j : Fin g) : D_ref.coeff (P_pts j) = 0 := by
    dsimp only [P_pts]; split_ifs with hj; exacts [hD_P0, hD_B j]
  have hge : ∑ j : Fin g, WeilDivisor.ofPoint (P_pts j) +
      n • ∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i) ≤
      Divisor.principal hF (Units.mk0 f_val hf_ne) + D_ref := by
    intro Q
    change (∑ j : Fin g, WeilDivisor.ofPoint (P_pts j) +
        n • ∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)).coeff Q ≤
      (Divisor.principal hF (Units.mk0 f_val hf_ne) + D_ref).coeff Q
    by_cases hQP : ∃ j, Q = P_pts j
    · obtain ⟨j, rfl⟩ := hQP
      have hQ0 : (∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)).coeff (P_pts j) = 0 := by
        change (∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)) (P_pts j) = 0
        rw [Finset.sum_apply']
        exact Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hPQ_disj j i)
      simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hcoeff_sum hP_inj j, hQ0,
        mul_zero, add_zero, Divisor.coeff_principal, Units.val_mk0, hD_P j]
      have hf_int : f_val ∈ (P_pts j).integers := sum_mem fun r _ ↦ by
        rw [Algebra.smul_def]
        exact (P_pts j).integers.mul_mem _ _ ((P_pts j).algebraMap_mem_integers _)
          (ha_b r ▸ hP_pts_in_A j (a_b r))
      have hev0 : ratPlaceEvalHom hF (P_pts j) ⟨f_val, hf_int⟩ = 0 := by
        have hsum : (⟨f_val, hf_int⟩ : (P_pts j).integers) =
            ∑ r, algebraMap Ω (P_pts j).integers (ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r)) *
              ⟨algebraMap M.A F (a_b r), hP_pts_in_A j (a_b r)⟩ :=
          Subtype.ext (by simp [f_val, Algebra.smul_def, ← ha_b])
        rw [hsum, map_sum]
        have hG_eq : ψ_W (∑ r : Fin (N + 1), (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] c_vec r) =
            ∑ r, ψ_W ((iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] (1 : SQ)) *
              ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have hGj : ∑ r, ψ_W ((iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] (1 : SQ)) *
            ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r) = 0 := hG_eq.symm.trans (hG0 j)
        refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hGj
        rw [map_mul, AlgHom.commutes, mul_comm, hψ_P j (a_b r)]; rfl
      have := ((P_pts j).valuation_lt_one_iff_ord_pos hf_ne).mp
        (by simpa using (ratPlaceEvalHom_eq_iff hF (P_pts j) ⟨f_val, hf_int⟩ 0).mp hev0)
      omega
    · by_cases hQQ : ∃ i, Q = Q_pts i
      · obtain ⟨i, rfl⟩ := hQQ
        have hP0 : (∑ j : Fin g, WeilDivisor.ofPoint (P_pts j)).coeff (Q_pts i) = 0 := by
          change (∑ j : Fin g, WeilDivisor.ofPoint (P_pts j)) (Q_pts i) = 0
          rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun j _ ↦
            WeilDivisor.coeff_ofPoint_of_ne (hPQ_disj j i).symm
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hP0, hcoeff_sum hQ_inj i,
          zero_add, mul_one, Divisor.coeff_principal, Units.val_mk0, hD_Q i, add_zero]
        have hf_int : f_val ∈ (Q_pts i).integers := sum_mem fun r _ ↦ by
          rw [Algebra.smul_def]
          exact (Q_pts i).integers.mul_mem _ _ ((Q_pts i).algebraMap_mem_integers _)
            (ha_b r ▸ hQ_in_A i (a_b r))
        have hfilt : f_val ∈ (Q_pts i).filtration n := by
          rw [(Q_pts i).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((Q_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hQ_unif i) n
            ⟨f_val, hf_int⟩]
          intro m hm
          have hsum : (⟨f_val, hf_int⟩ : (Q_pts i).integers) =
              ∑ r, ψ_W ((1 : SP) ⊗ₜ[Ω] c_vec r) • ⟨algebraMap M.A F (a_b r), hQ_in_A i (a_b r)⟩ :=
            Subtype.ext (by simp [f_val, Algebra.smul_def, ← ha_b])
          rw [hsum, map_sum, map_sum]
          have h0 := congrArg (fun x ↦ ψ_W ((1 : SP) ⊗ₜ[Ω] x))
            (cramerKernelVec_mul_eq_zero M_jet (finProdFinEquiv (i, ⟨m, hm⟩)))
          rw [TensorProduct.tmul_zero, map_zero, TensorProduct.tmul_sum, map_sum] at h0
          rw [← h0]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, map_smul, smul_eq_mul, mul_comm,
            show (1 : SP) ⊗ₜ[Ω] (M_jet (finProdFinEquiv (i, ⟨m, hm⟩)) r * c_vec r) =
              ((1 : SP) ⊗ₜ[Ω] M_jet (finProdFinEquiv (i, ⟨m, hm⟩)) r) *
                ((1 : SP) ⊗ₜ[Ω] c_vec r) by
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul]
          congr 1
          rw [← etale_jet_powerSeries_coeff hF M (Q_pts i) (hQ_in_A i) (hQ_unif i) (n + 2)
            (by omega) jet hjetX hjet0 (a_b r) m (by omega), hQ_ev i]
          simp only [M_jet, Matrix.of_apply, Equiv.symm_apply_apply, ψ_Q, D_jet, AlgHom.comp_apply,
            Algebra.TensorProduct.includeRight_apply]
        exact ((Q_pts i).mem_filtration_iff_le_ord hf_ne).mp hfilt
      · have hP0 : (∑ j : Fin g, WeilDivisor.ofPoint (P_pts j)).coeff Q = 0 := by
          change (∑ j : Fin g, WeilDivisor.ofPoint (P_pts j)) Q = 0
          rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun j _ ↦
            WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hQP ⟨j, h⟩)
        have hQ0 : (∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)).coeff Q = 0 := by
          change (∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)) Q = 0
          rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun i _ ↦
            WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hQQ ⟨i, h⟩)
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul, hP0, hQ0, mul_zero, add_zero,
          Divisor.coeff_principal, Units.val_mk0]
        have := (Q.mem_filtration_iff_le_ord hf_ne).mp (Q.mem_filtration_iff.mpr (by
          rw [neg_neg]
          exact mem_riemannRochSpace_iff.mp (Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (bL r).2) Q))
        omega
  have heq_div : Divisor.principal hF (Units.mk0 f_val hf_ne) + D_ref =
      ∑ j : Fin g, WeilDivisor.ofPoint (P_pts j) +
        n • ∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i) := by
    have hdiff0 := divisor_eq_zero_of_nonneg_of_degree_eq_zero hF (sub_nonneg.mpr hge) (by
      rw [map_sub, map_add, map_add, map_nsmul, Divisor.degree_principal hF, zero_add, hdeg_Dref,
        hdeg_sum P_pts, hdeg_sum Q_pts, nsmul_eq_mul]; ring)
    exact eq_of_sub_eq_zero hdiff0
  have hP_sub_B : ∑ j : Fin g, WeilDivisor.ofPoint (P_pts j) - B_div =
      WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j0]
    · simp [P_pts]
    · intro j _ hne; simp [P_pts, hne]
    · intro h; exact (h (Finset.mem_univ j0)).elim
  refine ⟨⟨(Place.orderSystem hF).divisorClass
      (R_div - ∑ i : Fin g, WeilDivisor.ofPoint (Q_pts i)), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, map_sub, hdeg_sum R_pts,
        hdeg_sum Q_pts, sub_self]⟩, Subtype.ext ?_⟩
  change n • (Place.orderSystem hF).divisorClass (R_div - ∑ i, WeilDivisor.ofPoint (Q_pts i)) = _
  rw [← map_nsmul, ← sub_eq_zero, ← map_sub]
  have hprinc : n • (R_div - ∑ i, WeilDivisor.ofPoint (Q_pts i)) -
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)) =
      Divisor.principal hF (f_ref_u * (Units.mk0 f_val hf_ne)⁻¹) := by
    rw [Divisor.principal_mul, Divisor.principal_inv, ← hP_sub_B, nsmul_sub]
    have h1 : Divisor.principal hF f_ref_u - Divisor.principal hF (Units.mk0 f_val hf_ne) =
        (B_div + n • R_div) - (∑ j, WeilDivisor.ofPoint (P_pts j) +
          n • ∑ i, WeilDivisor.ofPoint (Q_pts i)) := by
      rw [← hdiv_fref, ← heq_div]; abel
    rw [← sub_eq_add_neg, h1]; abel
  have hpr : Divisor.principal hF (f_ref_u * (Units.mk0 f_val hf_ne)⁻¹) =
      (Place.orderSystem hF).principalDivisor
        (Additive.ofMul (f_ref_u * (Units.mk0 f_val hf_ne)⁻¹)) :=
    (Divisor.principalDivisor_eq hF _).symm
  rw [hprinc, hpr, WeilDivisor.OrderSystem.divisorClass_principalDivisor]

private theorem exists_etale_slice_open {Ω SP W A : Type u} [Field Ω] [IsAlgClosed Ω]
    [CommRing SP] [CommRing W] [CommRing A] [Algebra Ω SP] [Algebra Ω W] [Algebra Ω A]
    [Algebra SP W] [IsScalarTower Ω SP W] [Algebra.Smooth SP W] {g : ℕ}
    (bW : Module.Basis (Fin g) W (KaehlerDifferential SP W)) (G : Fin g → W) (s_rest : W)
    (ev_BR : W →ₐ[Ω] Ω) (ev_B : SP →ₐ[Ω] Ω) (ev_B0 : A →ₐ[Ω] Ω) (slice : SP →ₐ[Ω] A)
    (hs_ne : ev_BR (bW.det (fun j ↦ KaehlerDifferential.D SP W (G j)) * s_rest) ≠ 0)
    (hG : ∀ j, ev_BR (G j) = 0) (hcomp : ∀ x : SP, ev_BR (algebraMap SP W x) = ev_B x)
    (hslice : ev_B0.comp slice = ev_B) :
    ∃ a_good : A, ev_B0 a_good ≠ 0 ∧
      ∀ ev_P : A →ₐ[Ω] Ω, ev_P a_good ≠ 0 →
        ∃ ψ_W : W →ₐ[Ω] Ω,
          ψ_W (bW.det (fun j ↦ KaehlerDifferential.D SP W (G j)) * s_rest) ≠ 0 ∧
          (∀ j, ψ_W (G j) = 0) ∧
          (∀ x : SP, ψ_W (algebraMap SP W x) = ev_P (slice x)) := by
  let d_jac : W := bW.det fun j ↦ KaehlerDifferential.D SP W (G j)
  let s_0 : W := d_jac * s_rest
  let W_loc := Localization.Away s_0
  let G_loc (j : Fin g) : W_loc := algebraMap W W_loc (G j)
  let B_et := W_loc ⧸ Ideal.span (Set.range G_loc)
  have _ : Algebra.Smooth SP W_loc := Algebra.Smooth.comp SP W W_loc
  have _ : Algebra.Etale SP B_et := by
    let bW_loc := TauCeti.kaehlerBasisOfFormallyEtale SP W W_loc bW
    have hdet_loc : bW_loc.det (fun j ↦ KaehlerDifferential.D SP W_loc (G_loc j)) =
        algebraMap W W_loc d_jac := by
      rw [← TauCeti.kaehlerBasisOfFormallyEtale_det_map]; congr 1; ext j; simp [G_loc]
    have hd_unit : IsUnit (algebraMap W W_loc d_jac) := by
      have hs : IsUnit (algebraMap W W_loc (d_jac * s_rest)) :=
        IsLocalization.Away.algebraMap_isUnit (S := W_loc) s_0
      rw [map_mul] at hs; exact isUnit_of_mul_isUnit_left hs
    obtain ⟨hli, hspan⟩ := bW_loc.is_basis_iff_det.mpr (hdet_loc ▸ hd_unit)
    exact Module.Basis.etale_quotient_span_range (Module.Basis.mk hli hspan.ge) (fun _ ↦ by simp)
  have hopen : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap SP B_et))) := by
    simpa using PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := SP) (S := B_et) Set.univ isOpen_univ
  let ev_loc0 : W_loc →ₐ[Ω] Ω :=
    { IsLocalization.Away.lift (x := s_0) (g := ev_BR.toRingHom) (IsUnit.mk0 _ hs_ne) with
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift (x := s_0) _ (algebraMap W W_loc (algebraMap Ω W c)) = c
        rw [IsLocalization.Away.lift_eq]; exact ev_BR.commutes c }
  let ev_et0 : B_et →ₐ[Ω] Ω :=
    Ideal.Quotient.liftₐ (Ideal.span (Set.range G_loc)) ev_loc0 fun x hx ↦ by
      have hle : Ideal.span (Set.range G_loc) ≤ RingHom.ker ev_loc0.toRingHom :=
        Ideal.span_le.mpr <| by
          rintro _ ⟨j, rfl⟩
          rw [SetLike.mem_coe, RingHom.mem_ker]
          change IsLocalization.Away.lift (x := s_0) (g := ev_BR.toRingHom) (IsUnit.mk0 _ hs_ne)
            (algebraMap W W_loc (G j)) = 0
          rw [IsLocalization.Away.lift_eq]; exact hG j
      exact RingHom.mem_ker.mp (hle hx)
  let p_B0 : PrimeSpectrum A := ⟨RingHom.ker ev_B0.toRingHom, RingHom.ker_isPrime _⟩
  have hp_B0_mem : p_B0 ∈ (PrimeSpectrum.comap slice.toRingHom) ⁻¹'
      Set.range (PrimeSpectrum.comap (algebraMap SP B_et)) := by
    refine ⟨⟨RingHom.ker ev_et0.toRingHom, RingHom.ker_isPrime _⟩, PrimeSpectrum.ext ?_⟩
    ext x
    change ev_et0 (algebraMap SP B_et x) = 0 ↔ ev_B0 (slice x) = 0
    have h1 : ev_et0 (algebraMap SP B_et x) = ev_B x := by
      rw [IsScalarTower.algebraMap_apply SP W_loc B_et, IsScalarTower.algebraMap_apply SP W W_loc]
      change IsLocalization.Away.lift (x := s_0) (g := ev_BR.toRingHom) (IsUnit.mk0 _ hs_ne)
        (algebraMap W W_loc (algebraMap SP W x)) = _
      rw [IsLocalization.Away.lift_eq]; exact hcomp x
    rw [h1, ← AlgHom.comp_apply, hslice]
  obtain ⟨_, ⟨a_good, rfl⟩, ha_in, ha_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
      (hopen.preimage (PrimeSpectrum.continuous_comap _)) p_B0 hp_B0_mem
  refine ⟨a_good, ha_in, fun ev_P ha_ev_ne ↦ ?_⟩
  let p_P : PrimeSpectrum A := ⟨RingHom.ker ev_P.toRingHom, RingHom.ker_isPrime _⟩
  obtain ⟨q_B, hq_B⟩ := ha_sub (show p_P ∈ PrimeSpectrum.basicOpen a_good from ha_ev_ne)
  have hft : ((Algebra.ofId SP B_et).restrictScalars Ω).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨ψ, hψ⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker
    ((Algebra.ofId SP B_et).restrictScalars Ω) hft (ev_P.comp slice) q_B (by
      apply PrimeSpectrum.ext; exact (congrArg PrimeSpectrum.asIdeal hq_B).trans rfl)
  let ψ_W : W →ₐ[Ω] Ω :=
    { toRingHom := ψ.toRingHom.comp
        ((Ideal.Quotient.mk (Ideal.span (Set.range G_loc))).comp (algebraMap W W_loc))
      commutes' := fun c ↦ by
        change ψ (Ideal.Quotient.mk (Ideal.span (Set.range G_loc))
          (algebraMap W W_loc (algebraMap Ω W c))) = c
        rw [← IsScalarTower.algebraMap_apply Ω W W_loc]
        change ψ (algebraMap W_loc B_et (algebraMap Ω W_loc c)) = c
        rw [← IsScalarTower.algebraMap_apply Ω W_loc B_et, ψ.commutes]; rfl }
  refine ⟨ψ_W, ?_, fun j ↦ ?_, fun x ↦ ?_⟩
  · have hu : IsUnit (algebraMap W W_loc s_0) := IsLocalization.Away.algebraMap_isUnit s_0
    exact ((hu.map (Ideal.Quotient.mk (Ideal.span (Set.range G_loc)))).map ψ.toRingHom).ne_zero
  · have h0 : Ideal.Quotient.mk (Ideal.span (Set.range G_loc)) (G_loc j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    exact (congrArg ψ h0).trans (map_zero ψ)
  · have halg : algebraMap SP B_et x = Ideal.Quotient.mk (Ideal.span (Set.range G_loc))
        (algebraMap W W_loc (algebraMap SP W x)) := by
      rw [IsScalarTower.algebraMap_apply SP W_loc B_et, IsScalarTower.algebraMap_apply SP W W_loc]
      rfl
    have hψx := AlgHom.congr_fun hψ x
    dsimp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply] at hψx
    rw [halg] at hψx; exact hψx

/-- **Prime-to-characteristic divisibility of `Cl⁰(F)`** for every algebraic function field `F / Ω`
over an algebraically closed field `Ω` and every `n : ℕ` invertible in `Ω`. -/
theorem degreeZeroClassGroup_nsmul_surjective {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F) (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Surjective (fun c : (Divisor.degreeClass hF).ker ↦ n • c) := by
  classical
  have hn0 : n ≠ 0 := by intro h; rw [h, Nat.cast_zero] at hn; exact not_isUnit_zero hn
  have hex : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  by_cases hg0 : genus Ω F = 0
  · intro c
    obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
    have hdegD : Divisor.degree D = 0 := by
      rw [← Divisor.degreeClass_divisorClass hF D, hD]; exact AddMonoidHom.mem_ker.mp c.2
    have h1 : 1 ≤ Divisor.dim D := by
      have hrr := Divisor.degree_add_one_sub_genus_le_dim hF D; rw [hdegD, hg0] at hrr; omega
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp h1)
    have hDz0 : D + Divisor.principal hF (Units.mk0 z hz0) = 0 :=
      divisor_eq_zero_of_nonneg_of_degree_eq_zero hF (fun P ↦ by
        have hval := (P.mem_filtration_iff_le_ord hz0).mp
          (P.mem_filtration_iff.mpr (by rw [neg_neg]; exact mem_riemannRochSpace_iff.mp hz P))
        change 0 ≤ (D + Divisor.principal hF (Units.mk0 z hz0)).coeff P
        rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]; omega)
        (by rw [map_add, hdegD, Divisor.degree_principal hF, add_zero])
    refine ⟨0, Subtype.ext ?_⟩
    change ((n • (0 : (Divisor.degreeClass hF).ker) : (Divisor.degreeClass hF).ker) :
      (Place.orderSystem hF).ClassGroup) = c
    rw [nsmul_zero, ZeroMemClass.coe_zero, ← hD]
    have hcl : (Place.orderSystem hF).divisorClass
        (D + Divisor.principal hF (Units.mk0 z hz0)) = 0 := by rw [hDz0, map_zero]
    have hpr : Divisor.principal hF (Units.mk0 z hz0) =
        (Place.orderSystem hF).principalDivisor (Additive.ofMul (Units.mk0 z hz0)) :=
      (Divisor.principalDivisor_eq hF _).symm
    rw [map_add, hpr, WeilDivisor.OrderSystem.divisorClass_principalDivisor, add_zero] at hcl
    exact hcl.symm
  have hg_pos : 0 < genus Ω F := Nat.pos_of_ne_zero hg0
  let g := genus Ω F
  obtain ⟨M₀⟩ := exists_standardEtaleCurveModel hF
  let _ := ratFuncAlgebraOfTranscendental M₀.htr
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental M₀.htr
  let _ := isFunctionField_iff_functionField.mp hF
  have _ := hF.finiteDimensional_adjoin M₀.htr
  have _ : FiniteDimensional (RatFunc Ω) F :=
    finiteDimensional_ratFuncAlgebraOfTranscendental M₀.htr
  have _ : Algebra.IsSeparable (RatFunc Ω) F := by
    have _ := M₀.hsep; exact isSeparable_ratFuncAlgebraOfTranscendental M₀.htr
  -- Step 1: Choose disjoint nonspecial degree-g divisors R and B off M₀.hPol = 0.
  obtain ⟨R_pts, hR_mem, hR_forb, hR_inj_val, -, hR_ns⟩ :=
    exists_nonspecial_distinct_coord hF M₀.t M₀.htr M₀.hPol.roots.toFinset
  obtain ⟨B_pts, hB_mem, hB_forb, hB_inj_val, hB_dim, hB_ns⟩ :=
    exists_nonspecial_distinct_coord hF M₀.t M₀.htr
      (M₀.hPol.roots.toFinset ∪ Finset.univ.image fun i ↦ ratPlaceVal hF (R_pts i) M₀.t)
  set R_div : Divisor Ω F := ∑ i : Fin g, WeilDivisor.ofPoint (R_pts i)
  set B_div : Divisor Ω F := ∑ j : Fin g, WeilDivisor.ofPoint (B_pts j)
  have hR_inj : Function.Injective R_pts := fun _ _ h ↦ hR_inj_val (by dsimp only; rw [h])
  have hB_inj : Function.Injective B_pts := fun _ _ h ↦ hB_inj_val (by dsimp only; rw [h])
  have hRB_val (i j : Fin g) : ratPlaceVal hF (R_pts i) M₀.t ≠ ratPlaceVal hF (B_pts j) M₀.t :=
    fun heq ↦ hB_forb j (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩))
  have hRB (i j : Fin g) : R_pts i ≠ B_pts j := fun h ↦ hRB_val i j (by rw [h])
  have hcoeff_sum {α : Type} [Fintype α] {pts : α → Place Ω F} (hinj : Function.Injective pts)
      (a : α) : (∑ k : α, WeilDivisor.ofPoint (pts k)).coeff (pts a) = 1 := by
    change (∑ k : α, WeilDivisor.ofPoint (pts k)) (pts a) = 1
    rw [Finset.sum_apply', Finset.sum_eq_single a]
    · exact WeilDivisor.coeff_ofPoint_self (pts a)
    · intro k _ hne; exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hne (hinj h.symm))
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hdeg_sum {α : Type} [Fintype α] (pts : α → Place Ω F) :
      Divisor.degree (∑ k : α, WeilDivisor.ofPoint (pts k)) = Fintype.card α := by
    rw [map_sum]
    calc ∑ k : α, Divisor.degree (WeilDivisor.ofPoint (pts k))
        = ∑ _ : α, (1 : ℤ) := Finset.sum_congr rfl fun k _ ↦ by
            rw [Divisor.degree_ofPoint, (pts k).degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
            rfl
      _ = Fintype.card α := by simp
  -- Step 2: Move B + n • R off poles of t and t-fibers of {t(R_i), t(B_j)}.
  let valsRB : Finset Ω := Finset.univ.image (fun i ↦ ratPlaceVal hF (R_pts i) M₀.t) ∪
    Finset.univ.image (fun j ↦ ratPlaceVal hF (B_pts j) M₀.t)
  let E_avoid : Finset (Place Ω F) := (Place.finite_setOf_ord_ne_zero hF M₀.t).toFinset ∪
    valsRB.biUnion fun a ↦ (Place.finite_setOf_ord_ne_zero hF (M₀.t - algebraMap Ω F a)).toFinset
  obtain ⟨D_ref, hD_eqv, hD_disj⟩ :=
    Divisor.exists_linearlyEquivalent_disjoint_support hF (B_div + n • R_div) E_avoid
  obtain ⟨f_ref_u, hf_ref_eq⟩ := (Divisor.linearlyEquivalent_iff hF).mp hD_eqv
  have hdiv_fref : Divisor.principal hF f_ref_u + D_ref = B_div + n • R_div := by
    rw [hf_ref_eq]; abel
  have hD_fin (P : Place Ω F) (hP : P ∈ D_ref.support) : M₀.t ∈ P.integers := by
    by_contra hnot
    exact Finset.disjoint_left.mp hD_disj hP (Finset.mem_union_left _ (by
      simpa using (show P.ord M₀.t ≠ 0 from fun h0 ↦
        hnot (P.mem_integers_iff_ord_nonneg.mpr (by omega)))))
  have hD_val_not (P : Place Ω F) (hP : P ∈ D_ref.support) : ratPlaceVal hF P M₀.t ∉ valsRB := by
    intro hmem
    have hlt := (ratPlaceEvalHom_eq_iff hF P ⟨M₀.t, hD_fin P hP⟩ _).mp
      (ratPlaceVal_of_mem hF P _).symm
    have hnz : M₀.t - algebraMap Ω F (ratPlaceVal hF P M₀.t) ≠ 0 := sub_ne_zero.mpr fun h ↦
      M₀.htr ⟨Polynomial.X - Polynomial.C _, Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, h, sub_self]⟩
    exact Finset.disjoint_left.mp hD_disj hP (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨ratPlaceVal hF P M₀.t, hmem, by
        simpa using ((P.valuation_lt_one_iff_ord_pos hnz).mp hlt).ne'⟩))
  -- Step 3: Shrink M₀ away from h_ref so L(D_ref) ⊆ M.A.
  let h_ref : Polynomial Ω :=
    ∏ a ∈ D_ref.support.image (fun P ↦ ratPlaceVal hF P M₀.t), (Polynomial.X - Polynomial.C a)
  have hh_ref_ne : h_ref ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦ Polynomial.X_sub_C_ne_zero a
  let M : StandardEtaleAffineRing Ω F := M₀.away hF h_ref hh_ref_ne
  let A := M.A; let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
  have hM_eval_not_D (P : Place Ω F) (hPt : M.t ∈ P.integers)
      (h1 : ratPlaceVal hF P M.t ∉ M₀.hPol.roots.toFinset)
      (h2 : ratPlaceVal hF P M.t ∈ valsRB) :
      ∀ a : A, algebraMap A F a ∈ P.integers :=
    M.mem_integers_of_eval_ne_zero P hPt fun c hc ↦ by
      have hc_eq : c = ratPlaceVal hF P M.t := by
        rw [ratPlaceVal_of_mem hF P hPt]
        exact ((ratPlaceEvalHom_eq_iff hF P ⟨M.t, hPt⟩ c).mpr hc).symm
      rw [hc_eq]; change (M₀.hPol * h_ref).eval _ ≠ 0; rw [Polynomial.eval_mul]
      refine mul_ne_zero (fun h0 ↦ h1 (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots M₀.hh_pol).mpr h0))) ?_
      rw [Polynomial.eval_prod]; refine Finset.prod_ne_zero_iff.mpr fun a ha h0 ↦ ?_
      rcases Finset.mem_image.mp ha with ⟨Q, hQ, rfl⟩
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
      exact hD_val_not Q hQ (h0 ▸ h2)
  have hR_in_A (i : Fin g) : ∀ a : A, algebraMap A F a ∈ (R_pts i).integers :=
    hM_eval_not_D (R_pts i) (hR_mem i) (hR_forb i)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hB_in_A (j : Fin g) : ∀ a : A, algebraMap A F a ∈ (B_pts j).integers :=
    hM_eval_not_D (B_pts j) (hB_mem j) (fun h ↦ hB_forb j (Finset.mem_union_left _ h))
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hR_unif (i : Fin g) :
      (R_pts i).ord (M.t - algebraMap Ω F (ratPlaceVal hF (R_pts i) M.t)) = 1 := by
    have := ord_sub_eq_one_of_etale (A := A) hF (R_pts i) (hR_in_A i)
    rwa [M.algebraMap_X] at this
  have hB_unif (j : Fin g) :
      (B_pts j).ord (M.t - algebraMap Ω F (ratPlaceVal hF (B_pts j) M.t)) = 1 := by
    have := ord_sub_eq_one_of_etale (A := A) hF (B_pts j) (hB_in_A j)
    rwa [M.algebraMap_X] at this
  have hD_R (i : Fin g) : D_ref.coeff (R_pts i) = 0 := not_ne_iff.mp fun hne ↦
    hD_val_not (R_pts i) (WeilDivisor.mem_support_iff.mpr hne)
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hD_B (j : Fin g) : D_ref.coeff (B_pts j) = 0 := not_ne_iff.mp fun hne ↦
    hD_val_not (B_pts j) (WeilDivisor.mem_support_iff.mpr hne)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  -- Step 4: Basis bL of L(D_ref) (dim = N + 1 where N = g * n) lifted into A.
  have hdeg_Dref : Divisor.degree D_ref = (n + 1 : ℤ) * g := by
    have := congrArg Divisor.degree hdiv_fref
    rw [map_add, map_add, map_nsmul, Divisor.degree_principal hF, zero_add] at this
    dsimp only [B_div, R_div] at this
    rw [hdeg_sum B_pts, hdeg_sum R_pts, Fintype.card_fin, nsmul_eq_mul] at this; linarith
  have hns_Dref : Divisor.indexOfSpecialty D_ref = 0 := by
    have h1 : Divisor.indexOfSpecialty D_ref = Divisor.indexOfSpecialty (B_div + n • R_div) := by
      rw [Divisor.indexOfSpecialty_def, Divisor.indexOfSpecialty_def,
        Divisor.dim_eq_of_linearlyEquivalent hF hD_eqv.symm,
        Divisor.degree_eq_of_linearlyEquivalent hF hD_eqv.symm]
    have hB_bot : weilDifferentialFiltration B_div = ⊥ :=
      (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex B_div).mpr hB_ns
    have hsub_bot : weilDifferentialFiltration (B_div + n • R_div) = ⊥ :=
      eq_bot_iff.mpr fun ω hω ↦ hB_bot ▸
        (mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero
          (weilDifferentialFiltration_le_weilDifferentialSpace _ hω)).mpr fun P x hx ↦
            repartitionDualComponent_apply_eq_zero_of_le hω P (hx.trans <|
              WithZero.exp_le_exp.mpr <| (le_add_of_nonneg_right (nsmul_nonneg
                (Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (R_pts i)) n)) P)
    rw [h1]
    exact (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex _).mp hsub_bot
  set N : ℕ := g * n
  have hdim_Dref : Divisor.dim D_ref = N + 1 := by
    have h := Divisor.indexOfSpecialty_def D_ref; rw [hns_Dref, hdeg_Dref] at h
    exact_mod_cast (show (Divisor.dim D_ref : ℤ) = (g * n + 1 : ℤ) by linarith)
  have _ := finiteDimensional_riemannRochSpace hF D_ref
  let bL : Module.Basis (Fin (N + 1)) Ω (riemannRochSpace D_ref) :=
    (Module.finBasis Ω _).reindex (finCongr (by rw [← Divisor.dim_def, hdim_Dref]))
  have hmem_A (z : riemannRochSpace D_ref) : ∃ a : A, algebraMap A F a = z.1 := by
    let m : ℕ := D_ref.support.sup fun P ↦ (D_ref.coeff P).toNat
    refine M.mem_range_of_mul_pow z.1 m fun P htP ↦ ?_
    rcases eq_or_ne z.1 0 with hz0 | hznz; · simp [hz0]
    have hord_z := (P.mem_filtration_iff_le_ord hznz).mp
      (P.mem_filtration_iff.mpr (by rw [neg_neg]; exact mem_riemannRochSpace_iff.mp z.2 P))
    have hh0_int : Polynomial.aeval M.t M₀.hPol ∈ P.integers := by
      have : Polynomial.aeval M.t M₀.hPol =
          (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) M₀.hPol : F) :=
        Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Ω P.integers F)
          (⟨M.t, htP⟩ : P.integers) M₀.hPol
      rw [this]; exact (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) M₀.hPol).2
    have hhref_int : Polynomial.aeval M.t h_ref ∈ P.integers := by
      have : Polynomial.aeval M.t h_ref =
          (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) h_ref : F) :=
        Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Ω P.integers F)
          (⟨M.t, htP⟩ : P.integers) h_ref
      rw [this]; exact (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) h_ref).2
    have hm_int : Polynomial.aeval M.t M.hPol ∈ P.integers := by
      change Polynomial.aeval M.t (M₀.hPol * h_ref) ∈ P.integers
      rw [map_mul]; exact P.integers.mul_mem _ _ hh0_int hhref_int
    by_cases hPs : P ∈ D_ref.support
    · have hord_href : 1 ≤ P.ord (Polynomial.aeval M.t h_ref) := by
        have hsplit : Polynomial.aeval M.t h_ref = (M.t - algebraMap Ω F (ratPlaceVal hF P M.t)) *
            ∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase (ratPlaceVal hF P M.t),
              (M.t - algebraMap Ω F a) := by
          simp only [h_ref, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          exact (Finset.mul_prod_erase _ _ (Finset.mem_image.mpr ⟨P, hPs, rfl⟩)).symm
        have hnz1 : M.t - algebraMap Ω F (ratPlaceVal hF P M.t) ≠ 0 := sub_ne_zero.mpr fun h ↦
          M.htr ⟨Polynomial.X - Polynomial.C _, Polynomial.X_sub_C_ne_zero _, by
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, h, sub_self]⟩
        have hnz2 : (∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase
            (ratPlaceVal hF P M.t), (M.t - algebraMap Ω F a)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun a _ ↦ sub_ne_zero.mpr fun h ↦
            M.htr ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a,
              by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, h, sub_self]⟩
        have hord1 := (P.valuation_lt_one_iff_ord_pos hnz1).mp
          ((ratPlaceEvalHom_eq_iff hF P ⟨M.t, htP⟩ _).mp (ratPlaceVal_of_mem hF P htP).symm)
        have hord2 : 0 ≤ P.ord (∏ a ∈ (D_ref.support.image fun Q ↦ ratPlaceVal hF Q M.t).erase
            (ratPlaceVal hF P M.t), (M.t - algebraMap Ω F a)) :=
          P.mem_integers_iff_ord_nonneg.mp (prod_mem fun a _ ↦
            sub_mem htP (P.algebraMap_mem_integers a))
        rw [hsplit, P.ord_mul hnz1 hnz2]; omega
      have hnz_h : Polynomial.aeval M.t M.hPol ≠ 0 := fun h0 ↦ M.htr ⟨M.hPol, M.hh_pol, h0⟩
      have hord_Mh : 1 ≤ P.ord (Polynomial.aeval M.t M.hPol) := by
        change 1 ≤ P.ord (Polynomial.aeval M.t (M₀.hPol * h_ref))
        rw [map_mul, P.ord_mul (fun h0 ↦ M.htr ⟨M₀.hPol, M₀.hh_pol, h0⟩)
          (fun h0 ↦ M.htr ⟨h_ref, hh_ref_ne, h0⟩)]
        have := P.mem_integers_iff_ord_nonneg.mp hh0_int; omega
      rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (pow_ne_zero m hnz_h) hznz, P.ord_pow]
      have hle_m : (D_ref.coeff P).toNat ≤ m :=
        Finset.le_sup (f := fun Q ↦ (D_ref.coeff Q).toNat) hPs
      have : D_ref.coeff P ≤ (m : ℤ) := by omega
      nlinarith
    · have hD0 : D_ref.coeff P = 0 := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hPs)
      rw [hD0, neg_zero] at hord_z
      exact P.integers.mul_mem _ _ (pow_mem hm_int m)
        (P.mem_integers_iff_ord_nonneg.mpr hord_z)
  choose a_b ha_b using fun r : Fin (N + 1) ↦ hmem_A (bL r)
  -- Step 5: Étale jets, Cramer kernel vector, and evaluation at R and B.
  obtain ⟨jet, hjetX, hjet0⟩ := exists_etale_truncatedJet (Ω := Ω) (A := A) (n + 2) (by omega)
  let D_jet (k : ℕ) (hk : k < n + 2) (a : A) : A := truncatedJetCoeff (n + 2) k hk (jet a)
  let SQ := IteratedTensor Ω A g; let SP := IteratedTensor Ω A g
  let M_jet : Matrix (Fin N) (Fin (N + 1)) SQ := Matrix.of fun row r ↦
    let im := finProdFinEquiv.symm row
    iteratedTensorIn im.1 (D_jet im.2.1 (by omega) (a_b r))
  let c_vec : Fin (N + 1) → SQ := cramerKernelVec M_jet
  let mkEv (P : Place Ω F) (hPA : ∀ a : A, algebraMap A F a ∈ P.integers) : A →ₐ[Ω] Ω :=
    (ratPlaceEvalHom hF P).comp
      { toFun := fun x ↦ ⟨algebraMap A F x, hPA x⟩
        map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply Ω A F c).symm }
  let ev_R_pt (i : Fin g) : A →ₐ[Ω] Ω := mkEv (R_pts i) (hR_in_A i)
  let ev_B_pt (j : Fin g) : A →ₐ[Ω] Ω := mkEv (B_pts j) (hB_in_A j)
  let ev_R : SQ →ₐ[Ω] Ω := iteratedTensorLift ev_R_pt
  let ev_B : SP →ₐ[Ω] Ω := iteratedTensorLift ev_B_pt
  let M_R : Matrix (Fin N) (Fin (N + 1)) Ω := M_jet.map ev_R
  have hker_M_R (v : Fin (N + 1) → Ω) :
      M_R.mulVec v = 0 ↔ (∑ r : Fin (N + 1), v r • (bL r : F)) ∈
        riemannRochSpace (D_ref - n • R_div) := by
    let f_v : riemannRochSpace D_ref := ∑ r : Fin (N + 1), v r • bL r
    have hfv_val : (f_v : F) = ∑ r, v r • (bL r : F) := by simp [f_v]
    have hfv_int (i : Fin g) : (f_v : F) ∈ (R_pts i).integers := by
      rw [hfv_val]; exact sum_mem fun r _ ↦ by
        rw [Algebra.smul_def]
        exact (R_pts i).integers.mul_mem _ _ ((R_pts i).algebraMap_mem_integers _)
          (ha_b r ▸ hR_in_A i (a_b r))
    have hcoeff (i : Fin g) (m : Fin n) : M_R.mulVec v (finProdFinEquiv (i, m)) =
        PowerSeries.coeff m.1 ((R_pts i).powerSeriesExpansion
          ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i)
          ⟨f_v, hfv_int i⟩) := by
      simp only [Matrix.mulVec, dotProduct, M_R, Matrix.map_apply, M_jet, Matrix.of_apply,
        Equiv.symm_apply_apply]
      have hsum_int : (⟨f_v, hfv_int i⟩ : (R_pts i).integers) =
          ∑ r, v r • ⟨algebraMap A F (a_b r), hR_in_A i (a_b r)⟩ :=
        Subtype.ext (by simp [hfv_val, ha_b, Algebra.smul_def])
      rw [hsum_int, map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm (v r)]; congr 1
      dsimp only [ev_R]; rw [iteratedTensorLift_in]
      exact etale_jet_powerSeries_coeff hF M (R_pts i) (hR_in_A i) (hR_unif i) (n + 2) (by omega)
        jet hjetX hjet0 (a_b r) m.1 (by omega)
    constructor
    · intro hv0; refine mem_riemannRochSpace_iff.mpr fun P ↦ ?_
      by_cases hP : ∃ i, P = R_pts i
      · obtain ⟨i, rfl⟩ := hP
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hD_R i, hcoeff_sum hR_inj i,
          mul_one, zero_sub]
        have hfilt : (f_v : F) ∈ (R_pts i).filtration n := by
          rw [(R_pts i).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i) n
            ⟨f_v, hfv_int i⟩]
          intro m hm; rw [← hcoeff i ⟨m, hm⟩, hv0, Pi.zero_apply]
        simpa [hfv_val] using (R_pts i).mem_filtration_iff.mp hfilt
      · have hR0 : R_div.coeff P = 0 := by
          change (∑ i', WeilDivisor.ofPoint (R_pts i')) P = 0
          rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun i' _ ↦
            WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hP ⟨i', h⟩)
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hR0, mul_zero, sub_zero]
        simpa [hfv_val] using mem_riemannRochSpace_iff.mp f_v.2 P
    · intro hmem; ext row
      obtain ⟨⟨i, m⟩, rfl⟩ := finProdFinEquiv.surjective row
      rw [hcoeff i m, Pi.zero_apply]
      have hval := mem_riemannRochSpace_iff.mp hmem (R_pts i)
      rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hD_R i, hcoeff_sum hR_inj i,
        mul_one, zero_sub] at hval
      exact ((R_pts i).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
        ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i) n
        ⟨f_v, hfv_int i⟩).mp ((R_pts i).mem_filtration_iff.mpr (by simpa [hfv_val] using hval))
        m.1 m.2
  have hdim_sub : Divisor.dim (D_ref - n • R_div) = 1 := by
    have heqv : (Place.orderSystem hF).LinearlyEquivalent (D_ref - n • R_div) B_div :=
      (Divisor.linearlyEquivalent_iff hF).mpr ⟨f_ref_u⁻¹, by
        rw [Divisor.principal_inv, hf_ref_eq]; abel⟩
    rw [Divisor.dim_eq_of_linearlyEquivalent hF heqv, hB_dim]
  have hker_dim : Module.finrank Ω (LinearMap.ker M_R.mulVecLin) = 1 := by
    let eKer : LinearMap.ker M_R.mulVecLin ≃ₗ[Ω] riemannRochSpace (D_ref - n • R_div) :=
      { toFun := fun v ↦ ⟨∑ r, v.1 r • (bL r : F), (hker_M_R v.1).mp v.2⟩
        invFun := fun z ↦ ⟨bL.repr ⟨z.1, riemannRochSpace_mono (sub_le_self _ (nsmul_nonneg
          (Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (R_pts i)) n)) z.2⟩,
          (hker_M_R _).mpr (by
            have hsr := congrArg Subtype.val (bL.sum_repr ⟨z.1, riemannRochSpace_mono (sub_le_self _
              (nsmul_nonneg (Finset.sum_nonneg fun i _ ↦
                WeilDivisor.ofPoint_nonneg (R_pts i)) n)) z.2⟩)
            simp only [Submodule.coe_sum, SetLike.val_smul] at hsr
            exact hsr.symm ▸ z.2)⟩
        left_inv := fun v ↦ Subtype.ext <| funext fun r ↦ by
          dsimp only
          have : (⟨∑ r', v.1 r' • (bL r' : F), riemannRochSpace_mono (sub_le_self _ (nsmul_nonneg
              (Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (R_pts i)) n))
              ((hker_M_R v.1).mp v.2)⟩ : riemannRochSpace D_ref) =
              ∑ r', v.1 r' • bL r' := Subtype.ext (by simp)
          rw [this, map_sum]
          simp [Finset.sum_apply', Finsupp.single_apply]
        right_inv := fun z ↦ Subtype.ext <| by
          have hsr := congrArg Subtype.val (bL.sum_repr ⟨z.1, riemannRochSpace_mono (sub_le_self _
            (nsmul_nonneg (Finset.sum_nonneg fun i _ ↦
              WeilDivisor.ofPoint_nonneg (R_pts i)) n)) z.2⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at hsr; exact hsr
        map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
    rw [eKer.finrank_eq, ← Divisor.dim_def, hdim_sub]
  have hsurj_MR : Function.Surjective M_R.mulVecLin := by
    have h := LinearMap.finrank_range_add_finrank_ker M_R.mulVecLin
    rw [Module.finrank_fin_fun, hker_dim] at h
    exact LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  obtain ⟨r₀, hr₀_det⟩ := exists_submatrix_det_ne_zero_of_surj M_R hsurj_MR
  have hr₀_ne : ev_R (c_vec r₀) ≠ 0 := by
    have hc : ev_R (c_vec r₀) = (-1 : Ω) ^ (r₀ : ℕ) * (M_R.submatrix id r₀.succAbove).det := by
      simp only [c_vec, cramerKernelVec_apply, map_mul, map_pow, map_neg, map_one]
      congr 1; exact ev_R.toRingHom.map_det (M_jet.submatrix id r₀.succAbove)
    rw [hc]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hr₀_det
  -- Step 6: Reference Cramer function f_c, incidence ring W, and Kähler partials.
  let f_c : F := ∑ r : Fin (N + 1), ev_R (c_vec r) • (bL r : F)
  have hfc_ne : f_c ≠ 0 := fun h0 ↦ hr₀_ne <| by
    have hsub : (∑ r : Fin (N + 1), ev_R (c_vec r) • bL r : riemannRochSpace D_ref) = 0 :=
      Subtype.ext (by simpa [f_c] using h0)
    have h := congrArg (fun x ↦ bL.repr x r₀) hsub
    simp only [map_sum, map_smul, bL.repr_self, Finset.sum_apply', Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.zero_apply] at h
    exact h
  have hdiv_fc : Divisor.principal hF (Units.mk0 f_c hfc_ne) + D_ref = B_div + n • R_div := by
    have hfc_mem : f_c ∈ riemannRochSpace (D_ref - n • R_div) := (hker_M_R _).mp <| by
      ext row; simpa [Matrix.mulVec, dotProduct, M_R, c_vec] using
        congrArg ev_R (cramerKernelVec_mul_eq_zero M_jet row)
    have hfref_mem : (f_ref_u : F) ∈ riemannRochSpace (D_ref - n • R_div) :=
      mem_riemannRochSpace_iff.mpr fun P ↦ by
        have hord : (B_div.coeff P : ℤ) ≥ 0 := by
          change (∑ j, WeilDivisor.ofPoint (B_pts j)) P ≥ 0
          rw [Finset.sum_apply']
          exact Finset.sum_nonneg fun j _ ↦ WeilDivisor.ofPoint_nonneg _ P
        have heq := congrArg (fun D : Divisor Ω F ↦ D.coeff P) hdiv_fref
        simp only [WeilDivisor.coeff_add, Divisor.coeff_principal] at heq
        have h1 : -((D_ref - n • R_div).coeff P) ≤ P.ord (f_ref_u : F) := by
          rw [WeilDivisor.coeff_sub]; omega
        have h2 := P.mem_filtration_iff.mp ((P.mem_filtration_iff_le_ord f_ref_u.ne_zero).mpr h1)
        rwa [neg_neg] at h2
    have htop := (finrank_eq_one_iff_of_ne_zero
      (⟨(f_ref_u : F), hfref_mem⟩ : riemannRochSpace (D_ref - n • R_div))
      (fun h ↦ f_ref_u.ne_zero (congrArg Subtype.val h))).mp
      (by rw [← Divisor.dim_def, hdim_sub])
    obtain ⟨lam₀, hlam₀⟩ := Submodule.mem_span_singleton.mp
      (htop.symm ▸ Submodule.mem_top :
        (⟨f_c, hfc_mem⟩ : riemannRochSpace (D_ref - n • R_div)) ∈ _)
    have hfc_eq : f_c = algebraMap Ω F lam₀ * (f_ref_u : F) := by
      simpa [Algebra.smul_def] using (congrArg Subtype.val hlam₀).symm
    have hlam₀_ne : lam₀ ≠ 0 := fun h0 ↦ hfc_ne (by rw [hfc_eq, h0, map_zero, zero_mul])
    have hu_eq : Units.mk0 f_c hfc_ne = Units.map (algebraMap Ω F).toMonoidHom
        (Units.mk0 lam₀ hlam₀_ne) * f_ref_u := Units.ext (by simpa using hfc_eq)
    rw [hu_eq, Divisor.principal_mul,
      Divisor.principal_eq_zero_of_isAlgebraic hF (by
        simpa using isAlgebraic_algebraMap (R := Ω) (A := F) lam₀), zero_add, hdiv_fref]
  have hord_fc_R (i : Fin g) : (R_pts i).ord f_c = n := by
    have heq := congrArg (fun D : Divisor Ω F ↦ D.coeff (R_pts i)) hdiv_fc
    have hB0 : B_div.coeff (R_pts i) = 0 := by
      change (∑ j, WeilDivisor.ofPoint (B_pts j)) (R_pts i) = 0
      rw [Finset.sum_apply']
      exact Finset.sum_eq_zero fun j _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hRB i j)
    have hR1 : R_div.coeff (R_pts i) = 1 := hcoeff_sum (α := Fin g) hR_inj i
    simpa [hD_R i, hB0, hR1] using heq
  have hord_fc_B (j : Fin g) : (B_pts j).ord f_c = 1 := by
    have heq := congrArg (fun D : Divisor Ω F ↦ D.coeff (B_pts j)) hdiv_fc
    have hR0 : R_div.coeff (B_pts j) = 0 := by
      change (∑ i, WeilDivisor.ofPoint (R_pts i)) (B_pts j) = 0
      rw [Finset.sum_apply']
      exact Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hRB i j).symm
    have hB1 : B_div.coeff (B_pts j) = 1 := hcoeff_sum (α := Fin g) hB_inj j
    simpa [hD_B j, hR0, hB1] using heq
  let W := SP ⊗[Ω] SQ
  let G (j : Fin g) : W := ∑ r : Fin (N + 1), (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] c_vec r
  let R₀ := MvPolynomial (Fin g) Ω; let R₁ := MvPolynomial (Fin g) SP
  let _ : Algebra R₀ SQ :=
    (MvPolynomial.aeval (R := Ω) fun i ↦ iteratedTensorIn i tA).toRingHom.toAlgebra
  have _ : IsScalarTower Ω R₀ SQ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap Ω SQ c = MvPolynomial.aeval _ (MvPolynomial.C c); rw [MvPolynomial.aeval_C]
  have _ : Algebra.Etale R₀ SQ := iteratedTensor_etale_mvPolynomial (Ω := Ω) (A := A) g
  have _ : Algebra.Smooth Ω SQ := Algebra.Smooth.comp Ω R₀ SQ
  have _ : Algebra.Smooth SP W := Algebra.Smooth.baseChange Ω SQ SP
  let _ : Algebra R₁ W :=
    (MvPolynomial.aeval (R := SP) fun i ↦ (1 : SP) ⊗ₜ[Ω] iteratedTensorIn i tA).toRingHom.toAlgebra
  have _ : IsScalarTower SP R₁ W := IsScalarTower.of_algebraMap_eq fun p ↦ by
    change p ⊗ₜ[Ω] (1 : SQ) = MvPolynomial.aeval _ (MvPolynomial.C p)
    rw [MvPolynomial.aeval_C]; rfl
  have _ : Algebra.Etale R₁ W := iteratedTensor_baseChange_etale (S := SP) g
  let bQ : Module.Basis (Fin g) SQ (KaehlerDifferential Ω SQ) :=
    TauCeti.kaehlerBasisOfFormallyEtale Ω R₀ SQ (KaehlerDifferential.mvPolynomialBasis Ω (Fin g))
  let bW : Module.Basis (Fin g) W (KaehlerDifferential SP W) :=
    TauCeti.kaehlerBasisOfFormallyEtale SP R₁ W (KaehlerDifferential.mvPolynomialBasis SP (Fin g))
  let dQ (i : Fin g) (x : SQ) : SQ := bQ.repr (KaehlerDifferential.D Ω SQ x) i
  have hdQ_in (i i' : Fin g) (a : A) :
      dQ i' (iteratedTensorIn i a) =
        if i' = i then iteratedTensorIn i (D_jet 1 (by omega) a) else 0 := by
    have hmap : KaehlerDifferential.D Ω SQ (iteratedTensorIn i a) =
        iteratedTensorIn (Ω := Ω) i (D_jet 1 (by omega) a) • bQ i := by
      let _ : Algebra A SQ := (iteratedTensorIn i).toRingHom.toAlgebra
      have _ : IsScalarTower Ω A SQ := IsScalarTower.of_algebraMap_eq fun c ↦
        ((iteratedTensorIn i).commutes c).symm
      have h1 := congrArg (KaehlerDifferential.map Ω Ω A SQ)
        (kaehler_D_eq_jet1_smul (n + 2) (by omega) jet hjetX hjet0 a)
      rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D] at h1
      have hbQi : bQ i = KaehlerDifferential.D Ω SQ (iteratedTensorIn i tA) := by
        rw [TauCeti.kaehlerBasisOfFormallyEtale_apply, KaehlerDifferential.mvPolynomialBasis_apply,
          KaehlerDifferential.map_D]
        congr 1; exact MvPolynomial.aeval_X _ i
      rw [hbQi]; exact h1
    dsimp only [dQ]; rw [hmap, map_smul, bQ.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    by_cases h : i' = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hbW_tmul (p : SP) (q : SQ) (i : Fin g) :
      bW.repr (KaehlerDifferential.D SP W (p ⊗ₜ[Ω] q)) i = p ⊗ₜ[Ω] dQ i q := by
    have hsplit : p ⊗ₜ[Ω] q = algebraMap SP W p * ((1 : SP) ⊗ₜ[Ω] q) := by
      change p ⊗ₜ[Ω] q = (p ⊗ₜ[Ω] (1 : SQ)) * ((1 : SP) ⊗ₜ[Ω] q)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsplit, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, map_smul,
      Finsupp.smul_apply]
    have h1q : KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] q) =
        ∑ k : Fin g, ((1 : SP) ⊗ₜ[Ω] dQ k q) • bW k :=
      kaehler_D_right_tensor_eq_sum bQ bW (fun k ↦ iteratedTensorIn k tA)
        (fun k ↦ by
          rw [TauCeti.kaehlerBasisOfFormallyEtale_apply,
            KaehlerDifferential.mvPolynomialBasis_apply,
            KaehlerDifferential.map_D]
          congr 1; exact MvPolynomial.aeval_X _ k)
        (fun k ↦ by
          rw [TauCeti.kaehlerBasisOfFormallyEtale_apply,
            KaehlerDifferential.mvPolynomialBasis_apply,
            KaehlerDifferential.map_D]
          congr 1; exact MvPolynomial.aeval_X _ k) q
    rw [h1q, map_sum]
    simp only [map_smul, bW.repr_self, Finset.sum_apply', Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change (p ⊗ₜ[Ω] (1 : SQ)) * ((1 : SP) ⊗ₜ[Ω] dQ i q) = p ⊗ₜ[Ω] dQ i q
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let d_jac : W := bW.det fun j ↦ KaehlerDifferential.D SP W (G j)
  let ev_BR : W →ₐ[Ω] Ω := Algebra.TensorProduct.lift ev_B ev_R (fun _ _ ↦ mul_comm _ _)
  -- Step 7: Show ev_BR d_jac ≠ 0 via jacobian_det_eval_ne_zero_of_etale_jet.
  have hd_jac_ne : ev_BR d_jac ≠ 0 :=
    jacobian_det_eval_ne_zero_of_etale_jet hF M n hn hn0
      (fun c ↦ by
        change algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C c) = M₀.t - algebraMap Ω F c
        rw [map_sub, algebraMap_ratFuncAlgebraOfTranscendental_X, ← RatFunc.algebraMap_eq_C,
          ← IsScalarTower.algebraMap_apply])
      R_pts B_pts hR_inj hB_inj hRB hR_ns hR_in_A hB_in_A hR_unif hB_unif D_ref bL a_b ha_b
      jet hjetX hjet0 bQ bW hdQ_in hbW_tmul ev_R_pt ev_B_pt (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      f_c hfc_ne rfl hdiv_fc hord_fc_R hord_fc_B
  -- Step 8: Apply exists_etale_slice_open to get a nonempty basic open D(a_good) on the 1D slice.
  let s_c : W := (1 : SP) ⊗ₜ[Ω] c_vec r₀
  let s_QQ : W := ∏ p ∈ Finset.univ.filter (fun p : Fin g × Fin g ↦ p.1 ≠ p.2),
    (1 : SP) ⊗ₜ[Ω] (iteratedTensorIn p.1 tA - iteratedTensorIn p.2 tA)
  let s_PP : W := ∏ p ∈ Finset.univ.filter (fun p : Fin g × Fin g ↦ p.1 ≠ p.2),
    (iteratedTensorIn p.1 tA - iteratedTensorIn p.2 tA) ⊗ₜ[Ω] (1 : SQ)
  let s_PQ : W := ∏ p : Fin g × Fin g,
    ((iteratedTensorIn p.1 tA) ⊗ₜ[Ω] (1 : SQ) - (1 : SP) ⊗ₜ[Ω] (iteratedTensorIn p.2 tA))
  let s_rest : W := s_c * (s_QQ * (s_PP * s_PQ))
  have hs0_ne : ev_BR (d_jac * s_rest) ≠ 0 := by
    have hev_tR (i : Fin g) : ev_R (iteratedTensorIn i tA) = ratPlaceVal hF (R_pts i) M₀.t := by
      rw [show ev_R (iteratedTensorIn i tA) = ev_R_pt i tA from iteratedTensorLift_in ..,
        ratPlaceVal_of_mem hF _ (hR_mem i)]
      exact congrArg (ratPlaceEvalHom hF (R_pts i)) (Subtype.ext M.algebraMap_X)
    have hev_tB (j : Fin g) : ev_B (iteratedTensorIn j tA) = ratPlaceVal hF (B_pts j) M₀.t := by
      rw [show ev_B (iteratedTensorIn j tA) = ev_B_pt j tA from iteratedTensorLift_in ..,
        ratPlaceVal_of_mem hF _ (hB_mem j)]
      exact congrArg (ratPlaceEvalHom hF (B_pts j)) (Subtype.ext M.algebraMap_X)
    have hev_tmul (p : SP) (q : SQ) : ev_BR (p ⊗ₜ[Ω] q) = ev_B p * ev_R q :=
      Algebra.TensorProduct.lift_tmul ev_B ev_R _ p q
    simp only [s_rest, map_mul]
    refine mul_ne_zero hd_jac_ne (mul_ne_zero (by
        rw [show ev_BR s_c = ev_R (c_vec r₀) by rw [hev_tmul, map_one, one_mul]]; exact hr₀_ne)
      (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)))
    · simp only [s_QQ, map_prod, hev_tmul, map_one, one_mul, map_sub]
      exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_filter.mp hp).2 (hR_inj_val (by
          change ratPlaceVal hF (R_pts p.1) M₀.t = ratPlaceVal hF (R_pts p.2) M₀.t
          rwa [← hev_tR, ← hev_tR]))
    · simp only [s_PP, map_prod, hev_tmul, map_one, mul_one, map_sub]
      exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr fun h ↦
        (Finset.mem_filter.mp hp).2 (hB_inj_val (by
          change ratPlaceVal hF (B_pts p.1) M₀.t = ratPlaceVal hF (B_pts p.2) M₀.t
          rwa [← hev_tB, ← hev_tB]))
    · simp only [s_PQ, map_prod, map_sub, hev_tmul, map_one, mul_one, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr <| by
        rw [hev_tB, hev_tR]; exact (hRB_val p.2 p.1).symm
  have hev_G (j : Fin g) : ev_BR (G j) = 0 := by
    have hint : f_c ∈ (B_pts j).integers := sum_mem fun r _ ↦ by
      rw [Algebra.smul_def]
      exact (B_pts j).integers.mul_mem _ _ ((B_pts j).algebraMap_mem_integers _)
        (ha_b r ▸ hB_in_A j (a_b r))
    have hlt : (B_pts j).valuation f_c < 1 :=
      ((B_pts j).valuation_lt_one_iff_ord_pos hfc_ne).mpr (by rw [hord_fc_B j]; omega)
    have hev0 := (ratPlaceEvalHom_eq_iff hF (B_pts j) ⟨f_c, hint⟩ 0).mpr (by simpa using hlt)
    have hsum_eq : (⟨f_c, hint⟩ : (B_pts j).integers) =
        ∑ r, algebraMap Ω (B_pts j).integers (ev_R (c_vec r)) *
          ⟨algebraMap A F (a_b r), hB_in_A j (a_b r)⟩ :=
      Subtype.ext (by simp [f_c, Algebra.smul_def, ← ha_b])
    rw [hsum_eq, map_sum] at hev0
    rw [show ev_BR (G j) = ∑ r : Fin (N + 1), ev_B (iteratedTensorIn j (a_b r)) * ev_R (c_vec r) by
      rw [show G j = ∑ r, (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] c_vec r from rfl, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Algebra.TensorProduct.lift_tmul ev_B ev_R _ _ _]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hev0
    rw [map_mul, AlgHom.commutes, mul_comm]
    congr 1
    exact iteratedTensorLift_in ev_B_pt j (a_b r)
  let j0 : Fin g := ⟨0, hg_pos⟩
  let slice : SP →ₐ[Ω] A := iteratedTensorLift fun j ↦
    if j = j0 then AlgHom.id Ω A else (Algebra.ofId Ω A).comp (ev_B_pt j)
  have hslice_B0 : (ev_B_pt j0).comp slice = ev_B :=
    iteratedTensor_hom_ext fun j ↦ AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, slice, ev_B, iteratedTensorLift_in]
      split_ifs with hj
      · subst hj; rfl
      · exact (ev_B_pt j0).commutes (ev_B_pt j a)
  obtain ⟨a_good, ha_in, ha_lift⟩ := exists_etale_slice_open bW G s_rest ev_BR ev_B (ev_B_pt j0)
    slice hs0_ne hev_G (fun x ↦ by
      change ev_BR (x ⊗ₜ[Ω] (1 : SQ)) = ev_B x
      exact (Algebra.TensorProduct.lift_tmul ev_B ev_R _ x 1).trans (by rw [map_one, mul_one]))
    hslice_B0
  have ha_good_ne : algebraMap A F a_good ≠ 0 := fun h0 ↦ ha_in <| by
    have ha0 : a_good = 0 := IsFractionRing.injective A F (by rw [h0, map_zero])
    rw [ha0, map_zero]
  -- Step 10: Every place P outside a finite bad set satisfies [P - B_{j0}] ∈ n • Cl⁰(F).
  let S_bad : Finset (Place Ω F) :=
    (Place.finite_setOf_ord_ne_zero hF M.t).toFinset ∪
      (Place.finite_setOf_ord_ne_zero hF (Polynomial.aeval M.t M.hPol)).toFinset ∪
      (Place.finite_setOf_ord_ne_zero hF (algebraMap A F a_good)).toFinset ∪
      D_ref.support
  have hP_div (P : Place Ω F) (hP_good : P ∉ S_bad) :
      ∃ y : (Divisor.degreeClass hF).ker, n • y =
        ⟨(Place.orderSystem hF).divisorClass
          (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)), by
          rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, map_sub,
            Divisor.degree_ofPoint, Divisor.degree_ofPoint,
            P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
            (B_pts j0).degree_eq_one_of_isAlgClosed_of_isFunctionField hF, sub_self]⟩ := by
    have hord_t : P.ord M.t = 0 := not_ne_iff.mp fun h ↦ hP_good (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa using h))))
    have htP : M.t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hord_h : P.ord (Polynomial.aeval M.t M.hPol) = 0 := not_ne_iff.mp fun h ↦ hP_good
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (by simpa using h))))
    have hord_a : P.ord (algebraMap A F a_good) = 0 := not_ne_iff.mp fun h ↦ hP_good
      (Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using h)))
    have hP_in_A (a : A) : algebraMap A F a ∈ P.integers :=
      M.mem_integers_of_eval_ne_zero P htP (fun c hc h0 ↦ by
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
        have h1 : Polynomial.aeval M.t M.hPol =
            (M.t - algebraMap Ω F c) * Polynomial.aeval M.t q := by
          rw [hq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
        have hnz : Polynomial.aeval M.t M.hPol ≠ 0 := fun hz ↦ M.htr ⟨M.hPol, M.hh_pol, hz⟩
        have hnz1 : M.t - algebraMap Ω F c ≠ 0 := fun hz ↦ hnz (by rw [h1, hz, zero_mul])
        have hnz2 : Polynomial.aeval M.t q ≠ 0 := fun hz ↦ hnz (by rw [h1, hz, mul_zero])
        have hq_int : Polynomial.aeval M.t q ∈ P.integers := by
          have : Polynomial.aeval M.t q = (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) q : F) :=
            Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Ω P.integers F)
              (⟨M.t, htP⟩ : P.integers) q
          rw [this]; exact (Polynomial.aeval (⟨M.t, htP⟩ : P.integers) q).2
        have ho1 := (P.valuation_lt_one_iff_ord_pos hnz1).mp hc
        have ho2 := P.mem_integers_iff_ord_nonneg.mp hq_int
        rw [h1, P.ord_mul hnz1 hnz2] at hord_h; omega) a
    let ev_P : A →ₐ[Ω] Ω := mkEv P hP_in_A
    have ha_ev_ne : ev_P a_good ≠ 0 := fun h0 ↦ by
      have hlt := (ratPlaceEvalHom_eq_iff hF P ⟨algebraMap A F a_good, hP_in_A a_good⟩ 0).mp h0
      have := (P.valuation_lt_one_iff_ord_pos ha_good_ne).mp (by simpa using hlt); omega
    obtain ⟨ψ_W, hs0_ψ, hG0, hψ_SP⟩ := ha_lift ev_P ha_ev_ne
    simp only [s_rest, map_mul] at hs0_ψ
    have hsc_ne : ψ_W s_c ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hs0_ψ)
    have hsQQ_ne : ψ_W s_QQ ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hs0_ψ))
    have hsPP_ne : ψ_W s_PP ≠ 0 := left_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hs0_ψ)))
    have hsPQ_ne : ψ_W s_PQ ≠ 0 := right_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hs0_ψ)))
    have hrat_eq {P₁ P₂ : Place Ω F} {x : F} {h₁ h₂} (heq : P₁ = P₂) :
        ratPlaceEvalHom hF P₁ ⟨x, h₁⟩ = ratPlaceEvalHom hF P₂ ⟨x, h₂⟩ := by subst heq; rfl
    have hψ_P (j : Fin g) (a : A) :
        ψ_W ((iteratedTensorIn j a) ⊗ₜ[Ω] (1 : SQ)) =
          ratPlaceEvalHom hF (if j = j0 then P else B_pts j)
            ⟨algebraMap A F a, by split_ifs; exacts [hP_in_A a, hB_in_A j a]⟩ := by
      have h1 : ψ_W ((iteratedTensorIn j a) ⊗ₜ[Ω] (1 : SQ)) =
          ev_P (slice (iteratedTensorIn j a)) := hψ_SP (iteratedTensorIn j a)
      have h2 : slice (iteratedTensorIn j a) =
          (if j = j0 then AlgHom.id Ω A else (Algebra.ofId Ω A).comp (ev_B_pt j)) a :=
        iteratedTensorLift_in _ j a
      rw [h1, h2]; by_cases hj : j = j0
      · subst hj; simp only [↓reduceIte]; rfl
      · simp only [hj, ↓reduceIte]
        change ev_P (algebraMap Ω A (ev_B_pt j a)) = _
        rw [ev_P.commutes]
        exact (hrat_eq (ite_eq_right hj)).symm
    have hD_P0 : D_ref.coeff P = 0 := not_ne_iff.mp fun hne ↦
      hP_good (Finset.mem_union_right _ (WeilDivisor.mem_support_iff.mpr hne))
    have hhref_unit : IsUnit (algebraMap (Polynomial Ω) A h_ref) :=
      IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (algebraMap (Polynomial Ω) M₀.A h_ref))
        (algebraMap (Polynomial Ω) M₀.A h_ref)
    exact exists_div_of_fiber_hom hF M n R_pts B_pts j0 P D_ref f_ref_u hdiv_fref hdeg_Dref hD_B
      hD_P0 hhref_unit bL a_b ha_b jet hjetX hjet0 hP_in_A hB_in_A r₀ ψ_W hsc_ne hsQQ_ne hsPP_ne
      hsPQ_ne hG0 hψ_P
  -- Step 11: Move any degree-0 divisor off S_bad and express it as a sum of [P - B_{j0}].
  intro c
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.1
  obtain ⟨D', hDD', hD'_disj⟩ := Divisor.exists_linearlyEquivalent_disjoint_support hF D S_bad
  have hD'_eq : (Place.orderSystem hF).divisorClass D' = c.1 := by
    rw [← hD]; exact ((Place.orderSystem hF).divisorClass_eq_iff.mpr hDD').symm
  have hdegD' : Divisor.degree D' = 0 := by
    rw [← Divisor.degreeClass_divisorClass hF D', hD'_eq]; exact AddMonoidHom.mem_ker.mp c.2
  have hsum_coeff : ∑ P ∈ D'.support, D'.coeff P = 0 := by
    rw [← hdegD', Divisor.degree_apply]
    refine Finset.sum_congr rfl fun P _ ↦ by
      dsimp only; rw [P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]
      rfl
  have hD'_decomp : D' = ∑ P ∈ D'.support,
      D'.coeff P • (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_coeff, zero_smul, sub_zero]
    ext Q; change D'.coeff Q = (∑ P ∈ D'.support, D'.coeff P • WeilDivisor.ofPoint P) Q
    rw [Finset.sum_apply']
    by_cases hQ : Q ∈ D'.support
    · rw [Finset.sum_eq_single Q]
      · change D'.coeff Q = D'.coeff Q • (WeilDivisor.ofPoint Q).coeff Q
        rw [WeilDivisor.coeff_ofPoint_self, smul_eq_mul, mul_one]
      · intro P _ hPQ
        change D'.coeff P • (WeilDivisor.ofPoint P).coeff Q = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne hPQ.symm, smul_zero]
      · intro h; exact (h hQ).elim
    · rw [Finset.sum_eq_zero fun P hP ↦ by
        change D'.coeff P • (WeilDivisor.ofPoint P).coeff Q = 0
        rw [WeilDivisor.coeff_ofPoint_of_ne (fun h : Q = P ↦ hQ (h.symm ▸ hP)), smul_zero]]
      exact not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hQ)
  choose y hy using fun P : D'.support ↦ hP_div P.1 (Finset.disjoint_left.mp hD'_disj P.2)
  refine ⟨∑ P ∈ D'.support.attach, D'.coeff P.1 • y P, ?_⟩
  have hns : n • ∑ P ∈ D'.support.attach, D'.coeff P.1 • y P =
      ∑ P ∈ D'.support.attach, n • (D'.coeff P.1 • y P) := by
    induction D'.support.attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, nsmul_add, ih]
  dsimp only; rw [hns]
  have hstep : ∀ P ∈ D'.support.attach,
      n • (D'.coeff P.1 • y P) = D'.coeff P.1 • (n • y P) := fun P _ ↦ by
        rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul]
  rw [Finset.sum_congr rfl hstep]
  apply Subtype.ext
  change (Divisor.degreeClass hF).ker.subtype (∑ P ∈ D'.support.attach, D'.coeff P.1 • (n • y P)) =
    c.1
  rw [map_sum]
  have h1 : ∑ P ∈ D'.support.attach,
      (Divisor.degreeClass hF).ker.subtype (D'.coeff P.1 • (n • y P)) =
      ∑ P ∈ D'.support, D'.coeff P • (Place.orderSystem hF).divisorClass
        (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)) := by
    simp_rw [map_zsmul, hy]
    exact Finset.sum_attach D'.support (fun P ↦ D'.coeff P • (Place.orderSystem hF).divisorClass
      (WeilDivisor.ofPoint P - WeilDivisor.ofPoint (B_pts j0)))
  refine h1.trans (Eq.trans ?_ hD'_eq)
  conv_rhs => rw [hD'_decomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun P _ ↦ (map_zsmul _ _ _).symm

/-! ### Section 4: Divisibility of `Pic⁰(C)`, `Pic(U)`, and `H¹_ét(U, 𝔾_m)` -/

section CurvePicard

/-- **Prime-to-characteristic divisibility of `Pic⁰(C)`** for any smooth proper integral curve
`C / Ω` over an algebraically closed field `Ω`. -/
theorem picZero_nsmul_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (C : Scheme.{u})
    [IsIntegral C] [C.Over (Spec (.of Ω))] [IsProper (C ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    have _ : Smooth (C ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of Ω))
    have _ : ∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C)) :=
      isDiscreteValuationRing_stalk_of_smooth Ω
    have _ : C.IsCurveOver Ω := Scheme.IsCurveOver.of_smooth Ω C
    have _ : Fact (∀ y : C, Order.coheight y ≤ 1) :=
      ⟨Scheme.IsCurveOver.coheight_le_one (k := Ω)⟩
    have _ : FiniteDimensional Ω (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
      finiteDimensional_cohomology_one_trivial_of_isProper Ω
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension (C ↘ Spec (.of Ω)))
    Function.Surjective (fun x : LineBundleClass.picZero Ω C ↦ n • x) := by
  intro _ _ _ _ _ x
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of Ω))
  have _ : CompactSpace C := compactSpace_of_universallyClosed (C ↘ Spec (.of Ω))
  have _ : IsNoetherian C := {}
  have hF : IsFunctionField Ω C.functionField := Scheme.IsCurveOver.isFunctionField
  let e := SchemeWeilDivisor.picZeroAddEquivDegreeZeroClassGroup Ω hF
  obtain ⟨y, hy⟩ := degreeZeroClassGroup_nsmul_surjective hF n hn (e x)
  dsimp only at hy
  exact ⟨e.symm y, by change n • e.symm y = x; rw [← map_nsmul, hy, e.symm_apply_apply]⟩

/-- **Prime-to-characteristic divisibility of `Pic(U)`** for a smooth separated integral curve
`U / Ω` missing at least one place `P_inf` of its function field `Ω(U)`. -/
theorem nonproperCurve_pic_nsmul_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (U : Scheme.{u})
    [IsIntegral U] [U.Over (Spec (.of Ω))] [U.IsSeparated] [QuasiCompact (U ↘ Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))]
    (hmiss : have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _
      have _ : ∀ y : CodimensionOnePoint U, IsDiscreteValuationRing (U.presheaf.stalk (y : U)) :=
        isDiscreteValuationRing_stalk_of_smooth Ω
      ∃ P : Place Ω U.functionField,
        P ∉ Set.range (fun x : CodimensionOnePoint U ↦ U.toPlace (k := Ω) (x : U)))
    (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Surjective (fun x : Additive (LineBundleClass U) ↦ n • x) := by
  classical
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of Ω))
  have _ : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace (U ↘ Spec (.of Ω))
  have _ : IsNoetherian U := {}
  have hdim : topologicalKrullDim U = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of Ω))
  have hF : IsFunctionField Ω U.functionField := (isFunctionField_functionField_iff Ω).mpr hdim
  have _ : ∀ y : CodimensionOnePoint U, IsDiscreteValuationRing (U.presheaf.stalk (y : U)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  have _ : Fact (∀ y : U, Order.coheight y ≤ 1) :=
    ⟨fun y ↦ by have h := coheight_le_topologicalKrullDim y; rw [hdim] at h; exact_mod_cast h⟩
  let ePic := SchemeWeilDivisor.classGroupAddEquivLineBundleClass U
  let ι : CodimensionOnePoint U → Place Ω U.functionField := fun x ↦ U.toPlace (k := Ω) (x : U)
  have hι : Function.Injective ι := CodimensionOnePoint.toPlace_injective
  let res : Divisor Ω U.functionField →+ SchemeWeilDivisor U :=
    { toFun := fun D ↦ Finsupp.comapDomain ι D hι.injOn
      map_zero' := Finsupp.comapDomain_zero _ _
      map_add' := fun D₁ D₂ ↦ Finsupp.ext fun x ↦ by simp [Finsupp.comapDomain_apply] }
  have hres_princ (z : Additive U.functionFieldˣ) :
      res ((Place.orderSystem hF).principalDivisor z) =
        (WeilDivisor.OrderSystem.ofScheme U).principalDivisor z := by
    ext x
    change ((Place.orderSystem hF).principalDivisor z).coeff (ι x) = _
    rw [WeilDivisor.OrderSystem.coeff_principalDivisor,
      WeilDivisor.OrderSystem.coeff_principalDivisor,
      ← ofMul_toMul z, Place.orderSystem_ord, WeilDivisor.OrderSystem.ofScheme_ord,
      SchemeWeilDivisor.orderAt_apply, CodimensionOnePoint.toPlace_ord]
    rfl
  let resClass : (Place.orderSystem hF).ClassGroup →+
      (WeilDivisor.OrderSystem.ofScheme U).ClassGroup :=
    QuotientAddGroup.lift _ (((WeilDivisor.OrderSystem.ofScheme U).divisorClass).comp res)
      (fun D hD ↦ by
        obtain ⟨z, hz⟩ := (Place.orderSystem hF).mem_principalSubgroup.mp hD
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← hz, hres_princ,
          WeilDivisor.OrderSystem.divisorClass_principalDivisor])
  obtain ⟨P_inf, hP_inf⟩ := hmiss
  have hres_Pinf : res (WeilDivisor.ofPoint P_inf) = 0 := by
    ext x
    change (WeilDivisor.ofPoint P_inf).coeff (ι x) = 0
    exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hP_inf ⟨x, h⟩)
  intro x
  obtain ⟨D₀, hD₀⟩ := (WeilDivisor.OrderSystem.ofScheme U).divisorClass_surjective (ePic.symm x)
  let D₁ : Divisor Ω U.functionField := Finsupp.mapDomain ι D₀
  have hres_D1 : res D₁ = D₀ := Finsupp.comapDomain_mapDomain ι hι D₀
  let D : Divisor Ω U.functionField := D₁ - Divisor.degree D₁ • WeilDivisor.ofPoint P_inf
  have hdegD : Divisor.degree D = 0 := by
    simp [D, map_sub, map_zsmul, Divisor.degree_ofPoint,
      P_inf.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
  have hD_ker : (Place.orderSystem hF).divisorClass D ∈ (Divisor.degreeClass hF).ker := by
    rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hdegD]
  obtain ⟨y, hy⟩ := degreeZeroClassGroup_nsmul_surjective hF n hn ⟨_, hD_ker⟩
  dsimp only at hy
  refine ⟨ePic (resClass y.1), ?_⟩
  change n • ePic (resClass y.1) = x
  rw [← map_nsmul, ← map_nsmul, show n • y.1 = (n • y).1 from rfl, hy]
  change ePic (resClass ((Place.orderSystem hF).divisorClass D)) = x
  have hresD : resClass ((Place.orderSystem hF).divisorClass D) = ePic.symm x := by
    have h1 : resClass ((Place.orderSystem hF).divisorClass D) =
        (WeilDivisor.OrderSystem.ofScheme U).divisorClass (res D) := by
      dsimp only [resClass]
      rw [WeilDivisor.OrderSystem.divisorClass_eq_mk', QuotientAddGroup.mk'_apply]; rfl
    rw [h1, show res D = D₀ by
      rw [map_sub, map_zsmul, hres_D1, hres_Pinf, smul_zero, sub_zero], hD₀]
  rw [hresD, ePic.apply_symm_apply]

/-- **Prime-to-characteristic divisibility of `Pic(U)`** for any smooth affine integral curve
`U / Ω` over an algebraically closed field `Ω`. -/
theorem affineCurve_pic_nsmul_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (U : Scheme.{u})
    [IsIntegral U] [IsAffine U] [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Surjective (fun x : Additive (LineBundleClass U) ↦ n • x) := by
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of Ω))
  have _ : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of Ω))
  have hdim : topologicalKrullDim U = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of Ω))
  have hF : IsFunctionField Ω U.functionField := (isFunctionField_functionField_iff Ω).mpr hdim
  have _ : ∀ y : CodimensionOnePoint U, IsDiscreteValuationRing (U.presheaf.stalk (y : U)) :=
    isDiscreteValuationRing_stalk_of_smooth Ω
  refine nonproperCurve_pic_nsmul_surjective U ?_ n hn
  intro _ _
  have hnonconst : ∃ r : Γ(U, ⊤), U.germToFunctionField ⊤ r ∉
      Set.range (algebraMap Ω U.functionField) := by
    by_contra hall; push Not at hall
    have _ : IsFractionRing Γ(U, ⊤) U.functionField :=
      functionField_isFractionRing_of_isAffineOpen U ⊤ (isAffineOpen_top U)
    have hsurj : Function.Surjective (algebraMap Ω U.functionField) := fun z ↦ by
      obtain ⟨r, s, -, hz_eq⟩ := IsFractionRing.div_surjective (A := Γ(U, ⊤)) z
      obtain ⟨a, ha⟩ := hall r
      obtain ⟨b, hb⟩ := hall s
      refine ⟨a / b, ?_⟩
      rw [map_div₀, ha, hb]; exact hz_eq
    have halg : Algebra.IsAlgebraic Ω U.functionField := ⟨fun z ↦ by
      obtain ⟨c, rfl⟩ := hsurj z; exact isAlgebraic_algebraMap c⟩
    obtain ⟨t, ht⟩ := hF.exists_transcendental
    exact ht (halg.isAlgebraic t)
  obtain ⟨r, hr⟩ := hnonconst
  set z := U.germToFunctionField ⊤ r
  have hz0 : z ≠ 0 := fun h0 ↦ hr ⟨0, by rw [map_zero, h0]⟩
  have hdiv_ne : Divisor.principal hF (Units.mk0 z hz0) ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF isIntegrallyClosedIn_of_isAlgClosed _).mp h0
    exact hr ⟨c, hc⟩
  have hex_pole : ∃ P : Place Ω U.functionField, P.ord z < 0 := by
    by_contra hall; push Not at hall
    have hnonneg : (0 : Divisor Ω U.functionField) ≤ Divisor.principal hF (Units.mk0 z hz0) :=
      fun P ↦ by
        change 0 ≤ (Divisor.principal hF (Units.mk0 z hz0)).coeff P
        rw [Divisor.coeff_principal]; exact hall P
    exact hdiv_ne (divisor_eq_zero_of_nonneg_of_degree_eq_zero hF hnonneg
      (Divisor.degree_principal hF _))
  obtain ⟨P_inf, hP_inf⟩ := hex_pole
  refine ⟨P_inf, fun ⟨x, hx⟩ ↦ ?_⟩
  have hnn := Scheme.ord_germToFunctionField_nonneg r (TopologicalSpace.Opens.mem_top (x : U))
  rw [← hx, CodimensionOnePoint.toPlace_ord] at hP_inf
  dsimp only [z] at hP_inf; omega

/-- **Prime-to-characteristic divisibility of `H¹_ét(U, 𝔾_m)`** for any smooth affine integral
curve `U / Ω` over an algebraically closed field `Ω`. -/
theorem affineCurve_H1_gm_nsmul_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (U : Scheme.{u})
    [IsIntegral U] [IsAffine U] [U.Over (Spec (.of Ω))]
    [SmoothOfRelativeDimension 1 (U ↘ Spec (.of Ω))] (n : ℕ) (hn : IsUnit (n : Ω)) :
    Function.Surjective (fun x : U.smallEtaleGm.H 1 ↦ n • x) := by
  intro x
  obtain ⟨y, hy⟩ := affineCurve_pic_nsmul_surjective U n hn (schemeHilbert90 U x)
  exact ⟨(schemeHilbert90 U).symm y, by
    change n • (schemeHilbert90 U).symm y = x
    rw [← map_nsmul]; exact (schemeHilbert90 U).injective (by
      rw [AddEquiv.apply_symm_apply]; exact hy)⟩

end CurvePicard

end PaperLib.AlgebraicGeometry.Cohomology.Etale
