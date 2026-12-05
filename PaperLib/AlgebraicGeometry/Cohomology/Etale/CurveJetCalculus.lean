/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveEtaleModel
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.PowerSeries
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.RingTheory.PowerSeries.Trunc

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import TauCeti.FieldTheory.FunctionField.Differential.LocalComponent
import TauCeti.FieldTheory.FunctionField.Differential.Residue
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-! # Cramer Kernels, Power-Series Jets, Kähler Partials, and Residue Jacobians

Develops the algebraic and differential calculus used to prove prime-to-characteristic divisibility
of curve Picard groups: signed maximal-minor Cramer kernel vectors, nonspecial effective divisors
with distinct coordinates, localizations of standard étale curve models, power-series expansion of
truncated étale jets and derivative shifts, Kähler differential partial expansions on iterated
tensor products, and nonvanishing of the residue-relation Jacobian determinant via the
Weil-differential residue theorem.
-/

public section
noncomputable section
open scoped TensorProduct
open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
/-! ### Section 1: Cramer Kernel, Nonspecial Divisors, and Localizing Étale Models -/
section CramerAndModel
/-- Signed maximal-minor Cramer kernel vector of an `N × (N + 1)` matrix. -/
@[expose] def cramerKernelVec {S : Type u} [CommRing S] {N : ℕ}
    (M : Matrix (Fin N) (Fin (N + 1)) S) (r : Fin (N + 1)) : S :=
  (-1 : S) ^ (r : ℕ) * (M.submatrix id r.succAbove).det

/-- Definitional entry formula for `cramerKernelVec`. -/
@[simp] theorem cramerKernelVec_apply {S : Type u} [CommRing S] {N : ℕ}
    (M : Matrix (Fin N) (Fin (N + 1)) S) (r : Fin (N + 1)) :
    cramerKernelVec M r = (-1 : S) ^ (r : ℕ) * (M.submatrix id r.succAbove).det := rfl

/-- Every row of `M` is orthogonal to `cramerKernelVec M`. -/
theorem cramerKernelVec_mul_eq_zero {S : Type u} [CommRing S] {N : ℕ}
    (M : Matrix (Fin N) (Fin (N + 1)) S) (row : Fin N) :
    ∑ r : Fin (N + 1), M row r * cramerKernelVec M r = 0 := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) S :=
    Matrix.of fun i j ↦ Fin.cases (M row j) (fun k ↦ M k j) i
  have hdet0 : B.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero row).symm (funext fun _ ↦ rfl)
  rw [Matrix.det_succ_row_zero] at hdet0
  have hsub (r : Fin (N + 1)) :
      B.submatrix Fin.succ r.succAbove = M.submatrix id r.succAbove := rfl
  simp only [hsub] at hdet0
  simpa [B, cramerKernelVec, mul_comm, mul_left_comm, mul_assoc] using hdet0

/-- A surjective `N × (N + 1)` matrix over a field has a nonzero `N × N` maximal minor. -/
theorem exists_submatrix_det_ne_zero_of_surj {Ω : Type u} [Field Ω] {N : ℕ}
    (M : Matrix (Fin N) (Fin (N + 1)) Ω) (hsurj : Function.Surjective M.mulVecLin) :
    ∃ r₀ : Fin (N + 1), (M.submatrix id r₀.succAbove).det ≠ 0 := by
  classical
  have hspan : Submodule.span Ω (Set.range fun r : Fin (N + 1) ↦ fun i : Fin N ↦ M i r) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨v, hv⟩ := hsurj y
    have hEq : y = ∑ r : Fin (N + 1), v r • (fun i : Fin N ↦ M i r) := by
      rw [← hv]; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    exact hEq ▸ Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent Ω
    (Set.range fun r : Fin (N + 1) ↦ fun i : Fin N ↦ M i r)
  have hfin_s : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hfin_s.fintype
  have hcard : Nat.card s = N := by
    have hfr := finrank_span_eq_card hs_li
    rw [Subtype.range_coe, hs_span, hspan, finrank_top, Module.finrank_fin_fun] at hfr
    rw [Nat.card_eq_fintype_card]; exact hfr.symm
  let e_s : Fin N ≃ s := ((Finite.equivFin s).trans (finCongr hcard)).symm
  choose f hf using fun k : Fin N ↦ hs_sub (e_s k).2
  have hli_f : LinearIndependent Ω (fun k : Fin N ↦ fun i : Fin N ↦ M i (f k)) := by
    have hEq : (fun k : Fin N ↦ fun i : Fin N ↦ M i (f k)) = (fun x : s ↦ x.1) ∘ e_s :=
      funext fun k ↦ hf k
    rw [hEq]; exact hs_li.comp e_s e_s.injective
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ hli_f.injective (by simp [h])
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin (N + 1), r₀ ∉ Set.range f := by
    by_contra hfull; push Not at hfull
    have := Fintype.card_le_of_surjective f fun r ↦ hfull r; simp at this
  choose g hg using fun k : Fin N ↦ Fin.exists_succAbove_eq (x := f k) (y := r₀)
    (fun h ↦ hr₀ ⟨k, h⟩)
  have hg_bij : Function.Bijective g :=
    Finite.injective_iff_bijective.mp fun k₁ k₂ h ↦ hf_inj (by rw [← hg k₁, ← hg k₂, h])
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective g hg_bij
  have hEq : (fun j : Fin N ↦ fun i : Fin N ↦ M i (r₀.succAbove j)) =
      (fun k : Fin N ↦ fun i : Fin N ↦ M i (f k)) ∘ σ.symm := by
    ext j i
    change M i (r₀.succAbove j) = M i (f (σ.symm j))
    rw [← hg (σ.symm j)]; congr 2; exact (σ.apply_symm_apply j).symm
  refine ⟨r₀, ?_⟩
  rw [← Matrix.det_transpose]
  have hli_row : LinearIndependent Ω (M.submatrix id r₀.succAbove).transpose.row := by
    convert hli_f.comp σ.symm σ.symm.injective using 1; exact hEq
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli_row)).ne_zero

/-- Existence of a nonspecial degree-`g` divisor avoiding forbidden `t`-values. -/
theorem exists_nonspecial_distinct_coord {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) (t : F) (htr : Transcendental Ω t)
    (S_forb : Finset Ω) :
    ∃ (pts : Fin (genus Ω F) → Place Ω F),
      (∀ i, t ∈ (pts i).integers) ∧
      (∀ i, ratPlaceVal hF (pts i) t ∉ S_forb) ∧
      Function.Injective (fun i ↦ ratPlaceVal hF (pts i) t) ∧
      Divisor.dim (∑ i : Fin (genus Ω F), WeilDivisor.ofPoint (pts i)) = 1 ∧
      Divisor.indexOfSpecialty (∑ i : Fin (genus Ω F), WeilDivisor.ofPoint (pts i)) = 0 := by
  classical
  have hex : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hstep : ∀ j ≤ genus Ω F, ∃ (pts : Fin j → Place Ω F),
      (∀ i, t ∈ (pts i).integers) ∧ (∀ i, ratPlaceVal hF (pts i) t ∉ S_forb) ∧
      Function.Injective (fun i ↦ ratPlaceVal hF (pts i) t) ∧
      Divisor.dim (W - ∑ i : Fin j, WeilDivisor.ofPoint (pts i)) + j = genus Ω F := by
    intro j; induction j with
    | zero =>
      intro _; refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
      simpa using hW.dim_eq hF hex
    | succ j ih =>
      intro hj; obtain ⟨pts, hmem, hforb, hinj, hdim⟩ := ih (by omega)
      let B : Divisor Ω F := ∑ i : Fin j, WeilDivisor.ofPoint (pts i)
      have hne : riemannRochSpace (W - B) ≠ ⊥ := by
        rw [← Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF]
        change 1 ≤ Divisor.dim (W - ∑ i : Fin j, WeilDivisor.ofPoint (pts i)); omega
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let S_bad : Finset (Place Ω F) :=
        (Divisor.principal hF (Units.mk0 z hz0)).support ∪ W.support ∪ B.support
      let badVals : Finset Ω := S_forb ∪ (Finset.univ.image fun i ↦ ratPlaceVal hF (pts i) t) ∪
        (S_bad.image fun P ↦ ratPlaceVal hF P t)
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset badVals
      let Pa : Place Ω (RatFunc Ω) := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
      let _ := ratFuncAlgebraOfTranscendental htr
      let _ := isScalarTower_ratFuncAlgebraOfTranscendental htr
      let _ := isFunctionField_iff_functionField.mp hF
      obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
        (k := Ω) (F := RatFunc Ω) (F' := F) (IsFunctionField.ratFunc Ω) hF Pa
      dsimp only at hP
      have hsub : t - algebraMap Ω F a = algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C a) := by
        rw [map_sub, algebraMap_ratFuncAlgebraOfTranscendental_X, ← RatFunc.algebraMap_eq_C,
          ← IsScalarTower.algebraMap_apply]
      have hord_pos : 0 < P.ord (t - algebraMap Ω F a) := by
        rw [hsub, Place.ord_algebraMap_restrict Ω (RatFunc Ω) P, hP,
          Place.ord_adicOfIrreducible_X_sub_C_self a, mul_one]
        exact_mod_cast Place.ramificationIdx_pos (RatFunc Ω) P
      have htP : t ∈ P.integers := by
        simpa using add_mem (P.mem_integers_iff_ord_nonneg.mpr (le_of_lt hord_pos))
          (P.algebraMap_mem_integers a)
      have hevP : ratPlaceVal hF P t = a := by
        rw [ratPlaceVal_of_mem hF P htP, ratPlaceEvalHom_eq_iff]
        exact (P.valuation_lt_one_iff_ord_pos (sub_ne_zero.mpr fun heq ↦
          htr ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, by
            rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_eq_zero.mpr heq⟩)).mpr
          hord_pos
      have hPnot : P ∉ S_bad := fun hmemS ↦ ha <|
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨P, hmemS, hevP⟩)
      have hznot : z ∉ riemannRochSpace (W - (B + WeilDivisor.ofPoint P)) := by
        intro hzP
        have hW0 : W.coeff P = 0 := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr fun h ↦
          hPnot (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        have hB0 : B.coeff P = 0 := not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr fun h ↦
          hPnot (Finset.mem_union_right _ h))
        have hz_ord : P.ord z = 0 := by
          simpa [Divisor.coeff_principal] using not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr
            fun h ↦ hPnot (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        have hord : -((W - (B + WeilDivisor.ofPoint P)).coeff P) ≤ P.ord z :=
          (P.mem_filtration_iff_le_ord hz0).mp
            (P.mem_filtration_iff.mpr (by simpa using mem_riemannRochSpace_iff.mp hzP P))
        simp [hW0, hB0, hz_ord] at hord
      have hlt : Divisor.dim (W - (B + WeilDivisor.ofPoint P)) < Divisor.dim (W - B) := by
        have _ := finiteDimensional_riemannRochSpace hF (W - B)
        have hsub' : W - (B + WeilDivisor.ofPoint P) ≤ W - B := by
          rw [sub_add_eq_sub_sub]; exact sub_le_self _ (WeilDivisor.ofPoint_nonneg P)
        rw [Divisor.dim_def, Divisor.dim_def]
        exact Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne (riemannRochSpace_mono hsub')
          fun h ↦ hznot (h.symm ▸ hz)
      have hle := Divisor.dim_le_dim_add_degree_sub hF
        (sub_le_self (W - B) (WeilDivisor.ofPoint_nonneg P))
      simp only [Divisor.degree_sub, Divisor.degree_ofPoint,
        P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF] at hle
      let pts' : Fin (j + 1) → Place Ω F := Fin.snoc pts P
      refine ⟨pts', fun i ↦ Fin.lastCases (by simpa [pts'] using htP)
          (fun k ↦ by simpa [pts'] using hmem k) i,
        fun i ↦ Fin.lastCases
          (by
            simpa [pts', hevP] using fun h ↦
              ha (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
          (fun k ↦ by simpa [pts'] using hforb k) i, ?_, ?_⟩
      · intro i₁ i₂
        refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂
        · intro _; rfl
        · intro h
          exact (ha (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, by
              simpa [pts', hevP] using h.symm⟩)))).elim
        · intro h
          exact (ha (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, by
              simpa [pts', hevP] using h⟩)))).elim
        · intro h; exact congrArg Fin.castSucc (hinj (by simpa [pts'] using h))
      · have hsum : ∑ i : Fin (j + 1), WeilDivisor.ofPoint (pts' i) =
            B + WeilDivisor.ofPoint P := by
          rw [Fin.sum_univ_castSucc]; simp [pts', B]
        change Divisor.dim (W - B) + j = genus Ω F at hdim
        rw [hsum]; rw [sub_add_eq_sub_sub] at hlt ⊢; omega
  obtain ⟨pts, hmem, hforb, hinj, hdimW⟩ := hstep (genus Ω F) le_rfl
  let B : Divisor Ω F := ∑ i : Fin (genus Ω F), WeilDivisor.ofPoint (pts i)
  have hdegB : Divisor.degree B = genus Ω F := by
    rw [map_sum]
    calc ∑ i : Fin (genus Ω F), Divisor.degree (WeilDivisor.ofPoint (pts i))
        = ∑ _ : Fin (genus Ω F), (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [Divisor.degree_ofPoint,
              (pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF]; rfl
      _ = genus Ω F := by simp
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW B
  have hdimW0 : Divisor.dim (W - B) = 0 := by change Divisor.dim (W - ∑ i, _) = 0; omega
  have hdim1 : Divisor.dim B = 1 := by rw [hdegB, hdimW0] at hRR; omega
  refine ⟨pts, hmem, hforb, hinj, hdim1, ?_⟩
  rw [Divisor.indexOfSpecialty_def, hdim1, hdegB]; omega

/-- Localizing a standard étale curve model away from a nonzero polynomial `g ∈ Ω[X]`. -/
@[expose] def StandardEtaleAffineRing.away {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) (M : StandardEtaleAffineRing Ω F)
    (g : Polynomial Ω) (hg : g ≠ 0) : StandardEtaleAffineRing Ω F := by
  let gA : M.A := algebraMap (Polynomial Ω) M.A g
  have hhalg : ∀ p : Polynomial Ω, algebraMap M.A F (algebraMap (Polynomial Ω) M.A p) =
      Polynomial.aeval M.t p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow,
        map_pow, M.algebraMap_X, Polynomial.aeval_C, Polynomial.aeval_X, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply Ω (Polynomial Ω) M.A,
        ← IsScalarTower.algebraMap_apply Ω M.A F]
  have hgF : algebraMap M.A F gA ≠ 0 := by rw [hhalg]; intro h0; exact M.htr ⟨g, hg, h0⟩
  have hgA : gA ≠ 0 := fun h ↦ hgF (by rw [h, map_zero])
  let A' := Localization.Away gA
  have hle_nzd : Submonoid.powers gA ≤ nonZeroDivisors M.A := by
    rintro _ ⟨k, rfl⟩; exact pow_mem (mem_nonZeroDivisors_of_ne_zero hgA) k
  have _ : IsDomain A' := IsLocalization.isDomain_of_le_nonZeroDivisors A' hle_nzd
  have _ : IsDedekindDomain A' := IsLocalization.isDedekindDomain M.A hle_nzd A'
  have hgU : IsUnit (algebraMap M.A F gA) := IsUnit.mk0 _ hgF
  let toF : A' →ₐ[Ω] F :=
    { IsLocalization.Away.lift (x := gA) (g := algebraMap M.A F) hgU with
      commutes' := fun c ↦ by
        change IsLocalization.Away.lift (x := gA) hgU (algebraMap M.A A' (algebraMap Ω M.A c)) =
          algebraMap Ω F c
        rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply Ω M.A F] }
  let _ : Algebra A' F := toF.toRingHom.toAlgebra
  have _ : IsScalarTower Ω A' F := IsScalarTower.of_algebraMap_eq fun c ↦ (toF.commutes c).symm
  have _ : IsScalarTower M.A A' F := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq (x := gA) hgU r).symm
  have _ : IsFractionRing A' F := isFractionRing_away gA hgA
  have _ : Algebra.FiniteType Ω A' :=
    Algebra.FiniteType.trans (R := Ω) (S := M.A) (A := A') inferInstance inferInstance
  have _ : Algebra.Etale (Polynomial Ω) A' := Algebra.Etale.comp (Polynomial Ω) M.A A'
  refine ⟨M.t, M.htr, M.hsep, M.hPol * g, mul_ne_zero M.hh_pol hg, A', ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply (Polynomial Ω) M.A A',
      ← IsScalarTower.algebraMap_apply M.A A' F, M.algebraMap_X]
  · intro P htP heval a
    have hevM : ∀ c : Ω, P.valuation (M.t - algebraMap Ω F c) < 1 → M.hPol.eval c ≠ 0 :=
      fun c hc h0 ↦ heval c hc (by simp [h0])
    have hevg : ∀ c : Ω, P.valuation (M.t - algebraMap Ω F c) < 1 → g.eval c ≠ 0 :=
      fun c hc h0 ↦ heval c hc (by simp [h0])
    obtain ⟨⟨r, s, k, hk⟩, ha⟩ := IsLocalization.surj (Submonoid.powers gA) a
    have hrP : algebraMap M.A F r ∈ P.integers := M.mem_integers_of_eval_ne_zero P htP hevM r
    have hgP : algebraMap M.A F gA ∈ P.integers := M.mem_integers_of_eval_ne_zero P htP hevM gA
    have hg_val : P.valuation (algebraMap M.A F gA) = 1 := by
      rw [hhalg]; exact valuation_aeval_eq_one_of_eval_ne_zero hF P htP (hhalg g ▸ hgP) hevg
    have hha := congrArg (algebraMap A' F) ha
    rw [map_mul, ← IsScalarTower.algebraMap_apply M.A A' F,
      ← IsScalarTower.algebraMap_apply M.A A' F] at hha
    have hpow : P.valuation (algebraMap A' F a) * P.valuation (algebraMap M.A F s) =
        P.valuation (algebraMap M.A F r) := by rw [← map_mul, hha]
    rw [← hk, map_pow, map_pow, hg_val, one_pow, mul_one] at hpow
    exact P.mem_integers_iff.mpr (hpow.trans_le (P.mem_integers_iff.mp hrP))
  · intro z m hz
    obtain ⟨r, hr⟩ := M.mem_range_of_mul_pow ((Polynomial.aeval M.t g) ^ m * z) m fun P htP ↦ by
      have := hz P htP; rwa [map_mul, mul_pow, mul_assoc] at this
    let den : Submonoid.powers gA := ⟨gA ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' A' r den, ?_⟩
    have hspec := congrArg (algebraMap A' F) (IsLocalization.mk'_spec' A' r den)
    rw [map_mul, ← IsScalarTower.algebraMap_apply M.A A' F,
      ← IsScalarTower.algebraMap_apply M.A A' F, hr] at hspec
    have hne : algebraMap M.A F (gA ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero m hgF
    have hmul : algebraMap M.A F (gA ^ m) * z =
        algebraMap M.A F (gA ^ m) * algebraMap A' F (IsLocalization.mk' A' r den) := by
      rw [show algebraMap M.A F (gA ^ m) = (Polynomial.aeval M.t) g ^ m by rw [map_pow, hhalg]]
      exact hspec.symm.trans (by rw [show (den : M.A) = gA ^ m from rfl, map_pow, hhalg])
    exact (mul_left_cancel₀ hne hmul).symm

end CramerAndModel

/-! ### Section 2: Power-Series Jets, Derivative Shifts, and Kähler Partials -/

section JetsAndPartials

/-- Extensionality for `Ω`-algebra homomorphisms out of the `g`-fold iterated tensor power
`IteratedTensor Ω A g`: two homomorphisms agree whenever their restrictions along all `g`
canonical factor inclusions `iteratedTensorIn i` coincide. -/
theorem iteratedTensor_hom_ext {Ω A B : Type u} [CommRing Ω] [CommRing A] [CommRing B]
    [Algebra Ω A] [Algebra Ω B] {g : ℕ} {f₁ f₂ : IteratedTensor Ω A g →ₐ[Ω] B}
    (h : ∀ i : Fin g, f₁.comp (iteratedTensorIn i) = f₂.comp (iteratedTensorIn i)) : f₁ = f₂ := by
  induction g with
  | zero =>
    apply AlgHom.ext; intro x
    exact (f₁.commutes x).trans (f₂.commutes x).symm
  | succ g ih =>
    apply Algebra.TensorProduct.ext
    · exact ih fun i ↦ AlgHom.ext fun a ↦ by
        have hi := AlgHom.congr_fun (h i.castSucc) a
        have hstep : iteratedTensorIn (Ω := Ω) (A := A) i.castSucc a =
            (Algebra.TensorProduct.includeLeft (R := Ω) (S := Ω) (A := IteratedTensor Ω A g)
              (B := A)) (iteratedTensorIn i a) := by
          change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] IteratedTensor Ω A g ⊗[Ω] A)
            Algebra.TensorProduct.includeRight
            (fun j ↦ Algebra.TensorProduct.includeLeft.comp (iteratedTensorIn j)) i.castSucc) a = _
          rw [Fin.lastCases_castSucc]; rfl
        change f₁ ((iteratedTensorIn i a) ⊗ₜ[Ω] (1 : A)) = f₂ ((iteratedTensorIn i a) ⊗ₜ[Ω] (1 : A))
        simpa [hstep] using hi
    · apply AlgHom.ext; intro a
      have hlast := AlgHom.congr_fun (h (Fin.last g)) a
      have hstep : iteratedTensorIn (Ω := Ω) (A := A) (Fin.last g) a =
          (1 : IteratedTensor Ω A g) ⊗ₜ[Ω] a := by
        change (Fin.lastCases (motive := fun _ ↦ A →ₐ[Ω] IteratedTensor Ω A g ⊗[Ω] A)
          Algebra.TensorProduct.includeRight
          (fun j ↦ Algebra.TensorProduct.includeLeft.comp (iteratedTensorIn j)) (Fin.last g)) a = _
        rw [Fin.lastCases_last]; rfl
      change f₁ ((1 : IteratedTensor Ω A g) ⊗ₜ[Ω] a) = f₂ ((1 : IteratedTensor Ω A g) ⊗ₜ[Ω] a)
      simpa [hstep] using hlast

/-- Truncation `Ω⟦X⟧ →ₐ[Ω] Ω[ε]/(ε^m)`. -/
@[expose] def psToJet (Ω : Type u) [CommRing Ω] (m : ℕ) :
    PowerSeries Ω →ₐ[Ω] TruncatedJetRing Ω m where
  toFun f := truncatedJetMk Ω m (PowerSeries.trunc m f)
  map_one' := by
    rcases m with _ | m
    · apply Ideal.Quotient.eq.mpr
      rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
    · have h : PowerSeries.trunc (m + 1) (1 : PowerSeries Ω) = 1 := by
        ext n; rw [PowerSeries.coeff_trunc, PowerSeries.coeff_one, Polynomial.coeff_one]
        rcases n with _ | n <;> simp
      rw [h, map_one]
  map_mul' f g := by
    rw [← map_mul]; apply Ideal.Quotient.eq.mpr
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro k hk
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hk, PowerSeries.coeff_mul,
      Polynomial.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (by omega),
      ite_eq_left (by omega)]
  map_zero' := by simp
  map_add' f g := by rw [map_add, map_add]
  commutes' c := by
    rcases m with _ | m
    · apply Ideal.Quotient.eq.mpr
      rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
    · have h : PowerSeries.trunc (m + 1) (PowerSeries.C c) = Polynomial.C c := by
        ext n; rw [PowerSeries.coeff_trunc, PowerSeries.coeff_C, Polynomial.coeff_C]
        rcases n with _ | n <;> simp
      change truncatedJetMk Ω (m + 1) (PowerSeries.trunc (m + 1) (PowerSeries.C c)) =
        Ideal.Quotient.mk _ (Polynomial.C c)
      rw [h]; rfl

/-- Evaluation at a rational place sends étale jet coefficients to power-series coefficients. -/
theorem etale_jet_powerSeries_coeff {Ω F : Type u} [Field Ω] [IsAlgClosed Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) (M : StandardEtaleAffineRing Ω F)
    (P : Place Ω F) (hPA : ∀ a : M.A, algebraMap M.A F a ∈ P.integers)
    (ht : P.ord (M.t - algebraMap Ω F (ratPlaceVal hF P M.t)) = 1)
    (m : ℕ) (hm : 0 < m) (jet : M.A →ₐ[Ω] TruncatedJetRing M.A m)
    (hjetX : jet (algebraMap (Polynomial Ω) M.A Polynomial.X) =
      truncatedJetMk M.A m
        (Polynomial.C (algebraMap (Polynomial Ω) M.A Polynomial.X) + Polynomial.X))
    (hjet0 : ∀ a : M.A, truncatedJetProj0 m hm (jet a) = a)
    (a : M.A) (k : ℕ) (hk : k < m) :
    ratPlaceEvalHom hF P ⟨algebraMap M.A F (truncatedJetCoeff m k hk (jet a)), hPA _⟩ =
      PowerSeries.coeff k (P.powerSeriesExpansion
        (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ht
        ⟨algebraMap M.A F a, hPA a⟩) := by
  let hP : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let toInt : M.A →ₐ[Ω] P.integers :=
    { toFun := fun x ↦ ⟨algebraMap M.A F x, hPA x⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply Ω M.A F c).symm }
  let evP : M.A →ₐ[Ω] Ω := (ratPlaceEvalHom hF P).comp toInt
  let evMap : TruncatedJetRing M.A m →ₐ[Ω] TruncatedJetRing Ω m :=
    { truncatedJetMap evP.toRingHom m with
      commutes' := fun c ↦ by
        change truncatedJetMap evP.toRingHom m
            (truncatedJetMk M.A m (Polynomial.C (algebraMap Ω M.A c))) =
          truncatedJetMk Ω m (Polynomial.C c)
        change truncatedJetMk Ω m ((Polynomial.C (algebraMap Ω M.A c)).map evP.toRingHom) = _
        rw [Polynomial.map_C]
        exact congrArg (fun x ↦ truncatedJetMk Ω m (Polynomial.C x)) (evP.commutes c) }
  let lhs : M.A →ₐ[Ω] TruncatedJetRing Ω m := evMap.comp jet
  let rhs : M.A →ₐ[Ω] TruncatedJetRing Ω m :=
    (psToJet Ω m).comp ((P.powerSeriesExpansion hP ht).comp toInt)
  have hmod (x : M.A) : (truncatedJetProj0 (R := Ω) m hm).toRingHom (lhs x) =
      (truncatedJetProj0 (R := Ω) m hm).toRingHom (rhs x) := by
    have hL : truncatedJetProj0 m hm (lhs x) = evP x := by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (jet x)
      have h0 : p.eval 0 = x := by
        rw [← truncatedJetProj0_mk m hm p]
        change truncatedJetProj0 m hm (Ideal.Quotient.mk _ p) = x
        rw [hp]; exact hjet0 x
      change truncatedJetProj0 m hm (truncatedJetMap evP.toRingHom m (jet x)) = evP x
      rw [← hp]
      change truncatedJetProj0 m hm (truncatedJetMk Ω m (p.map evP.toRingHom)) = evP x
      rw [truncatedJetProj0_mk, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero, h0]; rfl
    have hR : truncatedJetProj0 m hm (rhs x) = evP x := by
      change truncatedJetProj0 m hm (truncatedJetMk Ω m (PowerSeries.trunc m
        (P.powerSeriesExpansion hP ht (toInt x)))) = evP x
      rw [truncatedJetProj0_mk, ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc,
        ite_eq_left hm]
      have hsub := P.sub_sum_coeff_powerSeriesExpansion_mem_filtration hP ht 1 (toInt x)
      simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one] at hsub
      have hlt1 : WithZero.exp (-(1 : ℤ)) < (1 : WithZero (Multiplicative ℤ)) := by
        rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
      exact ((ratPlaceEvalHom_eq_iff hF P (toInt x) _).mpr
        (lt_of_le_of_lt (P.mem_filtration_iff.mp hsub) hlt1)).symm
    exact hL.trans hR.symm
  have hX : lhs (algebraMap (Polynomial Ω) M.A Polynomial.X) =
      rhs (algebraMap (Polynomial Ω) M.A Polynomial.X) := by
    have hL : lhs (algebraMap (Polynomial Ω) M.A Polynomial.X) =
        truncatedJetMk Ω m (Polynomial.C (ratPlaceVal hF P M.t) + Polynomial.X) := by
      change truncatedJetMap evP.toRingHom m (jet (algebraMap (Polynomial Ω) M.A Polynomial.X)) = _
      rw [hjetX]
      change truncatedJetMk Ω m ((Polynomial.C _ + Polynomial.X).map evP.toRingHom) = _
      rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      have htP : M.t ∈ P.integers := by
        simpa [M.algebraMap_X] using hPA (algebraMap (Polynomial Ω) M.A Polynomial.X)
      congr 3; rw [ratPlaceVal_of_mem hF P htP]
      have hsub : toInt (algebraMap (Polynomial Ω) M.A Polynomial.X) = ⟨M.t, htP⟩ :=
        Subtype.ext M.algebraMap_X
      exact congrArg (ratPlaceEvalHom hF P) hsub
    have hR : rhs (algebraMap (Polynomial Ω) M.A Polynomial.X) =
        truncatedJetMk Ω m (Polynomial.C (ratPlaceVal hF P M.t) + Polynomial.X) := by
      let u : P.integers := ⟨M.t - algebraMap Ω F (ratPlaceVal hF P M.t),
        P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩
      have hteq : toInt (algebraMap (Polynomial Ω) M.A Polynomial.X) =
          algebraMap Ω P.integers (ratPlaceVal hF P M.t) + u := by
        apply Subtype.ext
        change algebraMap M.A F (algebraMap (Polynomial Ω) M.A Polynomial.X) =
          algebraMap Ω F (ratPlaceVal hF P M.t) + (M.t - algebraMap Ω F (ratPlaceVal hF P M.t))
        rw [M.algebraMap_X, add_sub_cancel]
      have hps : P.powerSeriesExpansion hP ht (toInt (algebraMap (Polynomial Ω) M.A Polynomial.X)) =
          PowerSeries.C (ratPlaceVal hF P M.t) + PowerSeries.X := by
        rw [hteq, map_add, AlgHom.commutes, P.powerSeriesExpansion_uniformizer hP ht]; rfl
      change truncatedJetMk Ω m (PowerSeries.trunc m
        (P.powerSeriesExpansion hP ht (toInt (algebraMap (Polynomial Ω) M.A Polynomial.X)))) = _
      rw [hps]; apply Ideal.Quotient.eq.mpr; rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
      intro j hj
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hj, map_add,
        PowerSeries.coeff_C, PowerSeries.coeff_X, Polynomial.coeff_add, Polynomial.coeff_C,
        Polynomial.coeff_X]
      by_cases h1 : j = 1 <;> simp [h1, eq_comm]
    exact hL.trans hR.symm
  have heq := etale_truncatedJet_unique (truncatedJetProj0 (R := Ω) m hm).toRingHom
    (isNilpotent_ker_truncatedJetProj0 m hm) hX hmod
  have hc := congrArg (truncatedJetCoeff m k hk) (AlgHom.congr_fun heq a)
  rw [show lhs a = truncatedJetMap evP.toRingHom m (jet a) from rfl,
    truncatedJetCoeff_map evP.toRingHom hk (jet a),
    show rhs a = truncatedJetMk Ω m (PowerSeries.trunc m
      (P.powerSeriesExpansion hP ht (toInt a))) from rfl,
    truncatedJetCoeff_mk m k hk, PowerSeries.coeff_trunc, ite_eq_left hk] at hc
  exact hc

/-- Jet derivative shift: `D_1 (D_j a) = (j + 1) • D_{j+1} a` for `j ≤ n`. -/
theorem etale_jet_deriv_shift {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    [Algebra (Polynomial Ω) A] [IsScalarTower Ω (Polynomial Ω) A]
    [Algebra.Etale (Polynomial Ω) A] (n : ℕ)
    (jet : A →ₐ[Ω] TruncatedJetRing A (n + 2))
    (hjetX : jet (algebraMap (Polynomial Ω) A Polynomial.X) =
      truncatedJetMk A (n + 2)
        (Polynomial.C (algebraMap (Polynomial Ω) A Polynomial.X) + Polynomial.X))
    (hjet0 : ∀ a : A, truncatedJetProj0 (n + 2) (by omega) (jet a) = a)
    (a : A) (j : ℕ) (hj : j ≤ n) :
    truncatedJetCoeff (n + 2) 1 (by omega) (jet (truncatedJetCoeff (n + 2) j (by omega) (jet a))) =
      (j + 1 : ℕ) • truncatedJetCoeff (n + 2) (j + 1) (by omega) (jet a) := by
  let red2 : TruncatedJetRing A (n + 2) →+* TruncatedJetRing A 2 :=
    Ideal.Quotient.lift _ (truncatedJetMk A 2) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      have hdiv : (Polynomial.X : Polynomial A) ^ 2 ∣ Polynomial.X ^ (n + 2) * q :=
        dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega)) q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv)
  let redN : TruncatedJetRing A (n + 2) →+* TruncatedJetRing A (n + 1) :=
    Ideal.Quotient.lift _ (truncatedJetMk A (n + 1)) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      have hdiv : (Polynomial.X : Polynomial A) ^ (n + 1) ∣ Polynomial.X ^ (n + 2) * q :=
        dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega)) q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv)
  let jet2 : A →+* TruncatedJetRing A 2 := red2.comp jet.toRingHom
  let lhs : A →ₐ[Ω] TruncatedJetRing (TruncatedJetRing A 2) (n + 1) :=
    { ((truncatedJetMap jet2 (n + 1)).comp redN).comp jet.toRingHom with
      commutes' := fun c ↦ by
        change truncatedJetMap jet2 (n + 1) (redN (jet (algebraMap Ω A c))) =
          truncatedJetMk _ (n + 1) (Polynomial.C (truncatedJetMk A 2
            (Polynomial.C (algebraMap Ω A c))))
        rw [jet.commutes]
        change truncatedJetMk _ (n + 1) ((Polynomial.C (algebraMap Ω A c)).map jet2) = _
        rw [Polynomial.map_C]
        congr 2; change red2 (jet (algebraMap Ω A c)) = _; rw [jet.commutes]; rfl }
  let rhs : A →ₐ[Ω] TruncatedJetRing (TruncatedJetRing A 2) (n + 1) :=
    { (truncatedJetShift n).comp jet.toRingHom with
      commutes' := fun c ↦ by
        change truncatedJetShift n (jet (algebraMap Ω A c)) =
          truncatedJetMk _ (n + 1) (Polynomial.C (truncatedJetMk A 2
            (Polynomial.C (algebraMap Ω A c))))
        rw [jet.commutes]
        change Polynomial.eval₂ _ _ (Polynomial.C (algebraMap Ω A c)) = _
        rw [Polynomial.eval₂_C]; rfl }
  let π1 : TruncatedJetRing (TruncatedJetRing A 2) (n + 1) →+* TruncatedJetRing A 2 :=
    (truncatedJetProj0 (R := TruncatedJetRing A 2) (n + 1) (by omega) :
      TruncatedJetRing (TruncatedJetRing A 2) (n + 1) →+* TruncatedJetRing A 2)
  let π2 : TruncatedJetRing A 2 →+* A :=
    (truncatedJetProj0 (R := A) 2 (by omega) : TruncatedJetRing A 2 →+* A)
  let π : TruncatedJetRing (TruncatedJetRing A 2) (n + 1) →+* A := π2.comp π1
  have hπ_nil : IsNilpotent (RingHom.ker π) := by
    obtain ⟨k1, hk1⟩ :=
      isNilpotent_ker_truncatedJetProj0 (R := TruncatedJetRing A 2) (n + 1) (by omega)
    obtain ⟨k2, hk2⟩ := isNilpotent_ker_truncatedJetProj0 (R := A) 2 (by omega)
    refine ⟨k1 * k2, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hpow : (RingHom.ker π) ^ k2 ≤ RingHom.ker π1 := fun y hy ↦ by
      rw [RingHom.mem_ker]
      have hsub : (RingHom.ker π).map π1 ≤ RingHom.ker π2 :=
        Ideal.map_le_iff_le_comap.mpr fun z hz ↦ hz
      have hmap : π1 y ∈ (RingHom.ker π2) ^ k2 :=
        Ideal.pow_right_mono hsub k2 (Ideal.map_pow π1 _ k2 ▸ Ideal.mem_map_of_mem π1 hy)
      rw [hk2] at hmap; exact hmap
    have hpm : RingHom.ker π ^ (k1 * k2) = (RingHom.ker π ^ k2) ^ k1 := by
      rw [mul_comm]; exact pow_mul (RingHom.ker π) k2 k1
    have hx' := Ideal.pow_right_mono hpow k1 (hpm ▸ hx)
    rw [hk1] at hx'; exact hx'
  have hmod (x : A) : π (lhs x) = π (rhs x) := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (jet x)
    have hp0 : p.eval 0 = x := by
      rw [← truncatedJetProj0_mk (n + 2) (by omega) p]
      change truncatedJetProj0 (n + 2) (by omega) (Ideal.Quotient.mk _ p) = x
      rw [hp]; exact hjet0 x
    have hL : π (lhs x) = x := by
      change truncatedJetProj0 2 (by omega) (truncatedJetProj0 (n + 1) (by omega)
        (truncatedJetMap jet2 (n + 1) (redN (jet x)))) = x
      rw [← hp]
      change truncatedJetProj0 2 (by omega) (truncatedJetProj0 (n + 1) (by omega)
        (truncatedJetMk _ (n + 1) (p.map jet2))) = x
      rw [truncatedJetProj0_mk, Polynomial.eval_map, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero, hp0]
      change truncatedJetProj0 2 (by omega) (red2 (jet x)) = x
      rw [← hp]; change truncatedJetProj0 2 (by omega) (truncatedJetMk A 2 p) = x
      rw [truncatedJetProj0_mk, hp0]
    have hR : π (rhs x) = x := by
      change truncatedJetProj0 2 (by omega) (truncatedJetProj0 (n + 1) (by omega)
        (truncatedJetShift n (jet x))) = x
      rw [← hp]
      let incl : A →+* TruncatedJetRing (TruncatedJetRing A 2) (n + 1) :=
        (truncatedJetMk (TruncatedJetRing A 2) (n + 1)).comp
          (Polynomial.C.comp ((truncatedJetMk A 2).comp Polynomial.C))
      let z0 : TruncatedJetRing (TruncatedJetRing A 2) (n + 1) :=
        truncatedJetMk (TruncatedJetRing A 2) (n + 1)
          ((Polynomial.X : Polynomial (TruncatedJetRing A 2)) +
            Polynomial.C (truncatedJetMk A 2 Polynomial.X))
      change π (Polynomial.eval₂ incl z0 p) = x
      have hev : ∀ q : Polynomial A, π (Polynomial.eval₂ incl z0 q) = q.eval 0 := by
        intro q; induction q using Polynomial.induction_on' with
        | add q₁ q₂ h₁ h₂ => rw [Polynomial.eval₂_add, map_add, Polynomial.eval_add, h₁, h₂]
        | monomial k c =>
          rw [Polynomial.eval₂_monomial, map_mul, map_pow, Polynomial.eval_monomial]
          have h1 : π (incl c) = c := by
            change truncatedJetProj0 2 (by omega) (truncatedJetProj0 (n + 1) (by omega)
              (truncatedJetMk (TruncatedJetRing A 2) (n + 1)
                (Polynomial.C (truncatedJetMk A 2 (Polynomial.C c))))) = c
            rw [truncatedJetProj0_mk, Polynomial.eval_C, truncatedJetProj0_mk, Polynomial.eval_C]
          have h2 : π z0 = 0 := by
            change truncatedJetProj0 2 (by omega) (truncatedJetProj0 (n + 1) (by omega)
              (truncatedJetMk (TruncatedJetRing A 2) (n + 1)
                ((Polynomial.X : Polynomial (TruncatedJetRing A 2)) +
                  Polynomial.C (truncatedJetMk A 2 Polynomial.X)))) = 0
            rw [truncatedJetProj0_mk, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
              zero_add, truncatedJetProj0_mk, Polynomial.eval_X]
          rw [h1, h2]
      rw [hev p, hp0]
    exact hL.trans hR.symm
  have hX : lhs (algebraMap (Polynomial Ω) A Polynomial.X) =
      rhs (algebraMap (Polynomial Ω) A Polynomial.X) := by
    let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
    have hL : lhs tA = truncatedJetMk (TruncatedJetRing A 2) (n + 1)
        (Polynomial.C (truncatedJetMk A 2 (Polynomial.C tA + Polynomial.X)) + Polynomial.X) := by
      change truncatedJetMap jet2 (n + 1) (redN (jet tA)) = _
      rw [hjetX]
      change truncatedJetMk (TruncatedJetRing A 2) (n + 1)
        ((Polynomial.C tA + Polynomial.X).map jet2) = _
      rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      congr 1; congr 1; congr 1
      change red2 (jet tA) = _; rw [hjetX]; rfl
    have hR : rhs tA = truncatedJetMk (TruncatedJetRing A 2) (n + 1)
        (Polynomial.C (truncatedJetMk A 2 (Polynomial.C tA + Polynomial.X)) + Polynomial.X) := by
      change truncatedJetShift n (jet tA) = _; rw [hjetX]
      change Polynomial.eval₂ _ _ (Polynomial.C tA + Polynomial.X) = _
      rw [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
      change truncatedJetMk (TruncatedJetRing A 2) (n + 1)
          (Polynomial.C (truncatedJetMk A 2 (Polynomial.C tA))) +
        truncatedJetMk (TruncatedJetRing A 2) (n + 1)
          ((Polynomial.X : Polynomial (TruncatedJetRing A 2)) +
            Polynomial.C (truncatedJetMk A 2 Polynomial.X)) = _
      rw [← map_add]; congr 1
      rw [← add_assoc, add_comm (Polynomial.C (truncatedJetMk A 2 (Polynomial.C tA))) Polynomial.X,
        add_assoc, ← Polynomial.C_add, ← map_add, add_comm]
    exact hL.trans hR.symm
  have heq := etale_truncatedJet_unique π hπ_nil hX hmod
  have hc := congrArg (fun z ↦ truncatedJetCoeff 2 1 (by omega)
    (truncatedJetCoeff (n + 1) j (by omega) z)) (AlgHom.congr_fun heq a)
  have hLval : truncatedJetCoeff 2 1 (by omega)
      (truncatedJetCoeff (n + 1) j (by omega) (lhs a)) =
      truncatedJetCoeff (n + 2) 1 (by omega)
        (jet (truncatedJetCoeff (n + 2) j (by omega) (jet a))) := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (jet a)
    have h1 : lhs a = truncatedJetMap jet2 (n + 1) (truncatedJetMk A (n + 1) p) := by
      change truncatedJetMap jet2 (n + 1) (redN (jet a)) = _; rw [← hp]; rfl
    rw [h1, truncatedJetCoeff_map jet2 (by omega), truncatedJetCoeff_mk (n + 1) j (by omega)]
    have h2 : truncatedJetCoeff (n + 2) j (by omega) (jet a) = p.coeff j := by
      rw [← hp]; exact truncatedJetCoeff_mk (n + 2) j (by omega) p
    rw [h2]; change truncatedJetCoeff 2 1 (by omega) (red2 (jet (p.coeff j))) = _
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (jet (p.coeff j))
    rw [← hq]; change truncatedJetCoeff 2 1 (by omega) (truncatedJetMk A 2 q) = _
    rw [truncatedJetCoeff_mk 2 1 (by omega)]
    exact (truncatedJetCoeff_mk (n + 2) 1 (by omega) q).symm
  exact hLval.symm.trans (hc.trans (truncatedJetCoeff_shift n j hj (jet a)))

/-- In an étale `Ω[X]`-algebra `A`, `d a = (D_1 a) • d tA` in `Ω[A/Ω]`. -/
theorem kaehler_D_eq_jet1_smul {Ω A : Type u} [Field Ω] [CommRing A] [Algebra Ω A]
    [Algebra (Polynomial Ω) A] [IsScalarTower Ω (Polynomial Ω) A]
    [Algebra.Etale (Polynomial Ω) A] (m : ℕ) (hm : 1 < m)
    (jet : A →ₐ[Ω] TruncatedJetRing A m)
    (hjetX : jet (algebraMap (Polynomial Ω) A Polynomial.X) =
      truncatedJetMk A m
        (Polynomial.C (algebraMap (Polynomial Ω) A Polynomial.X) + Polynomial.X))
    (hjet0 : ∀ a : A, truncatedJetProj0 m (by omega) (jet a) = a)
    (a : A) :
    KaehlerDifferential.D Ω A a =
      truncatedJetCoeff m 1 hm (jet a) •
        KaehlerDifferential.D Ω A (algebraMap (Polynomial Ω) A Polynomial.X) := by
  let bP : Module.Basis Unit (Polynomial Ω) (KaehlerDifferential Ω (Polynomial Ω)) :=
    (Module.Basis.singleton Unit (Polynomial Ω)).map (KaehlerDifferential.polynomialEquiv Ω).symm
  let bA : Module.Basis Unit A (KaehlerDifferential Ω A) :=
    TauCeti.kaehlerBasisOfFormallyEtale Ω (Polynomial Ω) A bP
  have hbA : bA () = KaehlerDifferential.D Ω A (algebraMap (Polynomial Ω) A Polynomial.X) := by
    rw [TauCeti.kaehlerBasisOfFormallyEtale_apply]
    simp [bP]
  have hrep : KaehlerDifferential.D Ω A a = (bA.repr (KaehlerDifferential.D Ω A a) ()) •
      KaehlerDifferential.D Ω A (algebraMap (Polynomial Ω) A Polynomial.X) := by
    conv_lhs => rw [← bA.sum_repr (KaehlerDifferential.D Ω A a)]
    simp [hbA]
  rw [hrep]; congr 1
  let d_jet : Derivation Ω A A :=
    { toFun := fun x ↦ truncatedJetCoeff m 1 hm (jet x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply]
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (jet x)
        have hc : jet (algebraMap Ω A c) =
            truncatedJetMk A m (Polynomial.C (algebraMap Ω A c)) := by
          rw [jet.commutes]; rfl
        rw [hc, ← hp]
        change truncatedJetCoeff m 1 hm (truncatedJetMk A m (Polynomial.C (algebraMap Ω A c) * p)) =
          c • truncatedJetCoeff m 1 hm (truncatedJetMk A m p)
        rw [truncatedJetCoeff_mk m 1 hm, truncatedJetCoeff_mk m 1 hm, Polynomial.coeff_C_mul,
          Algebra.smul_def]
      map_one_eq_zero' := by
        change truncatedJetCoeff m 1 hm (jet 1) = 0
        rw [map_one]; change truncatedJetCoeff m 1 hm (truncatedJetMk A m 1) = 0
        rw [truncatedJetCoeff_mk m 1 hm, Polynomial.coeff_one, ite_eq_right (by omega)]
      leibniz' := fun x y ↦ by
        obtain ⟨px, hpx⟩ := Ideal.Quotient.mk_surjective (jet x)
        obtain ⟨py, hpy⟩ := Ideal.Quotient.mk_surjective (jet y)
        have hx0 : px.coeff 0 = x := by
          rw [Polynomial.coeff_zero_eq_eval_zero, ← truncatedJetProj0_mk m (by omega)]
          change truncatedJetProj0 m (by omega) (Ideal.Quotient.mk _ px) = x
          rw [hpx]; exact hjet0 x
        have hy0 : py.coeff 0 = y := by
          rw [Polynomial.coeff_zero_eq_eval_zero, ← truncatedJetProj0_mk m (by omega)]
          change truncatedJetProj0 m (by omega) (Ideal.Quotient.mk _ py) = y
          rw [hpy]; exact hjet0 y
        change truncatedJetCoeff m 1 hm (jet (x * y)) =
          x • truncatedJetCoeff m 1 hm (jet y) + y • truncatedJetCoeff m 1 hm (jet x)
        rw [map_mul, ← hpx, ← hpy]
        change truncatedJetCoeff m 1 hm (truncatedJetMk A m (px * py)) =
          x • truncatedJetCoeff m 1 hm (truncatedJetMk A m py) +
            y • truncatedJetCoeff m 1 hm (truncatedJetMk A m px)
        rw [truncatedJetCoeff_mk m 1 hm, truncatedJetCoeff_mk m 1 hm, truncatedJetCoeff_mk m 1 hm,
          Polynomial.coeff_mul]
        have hant : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
        rw [hant]; simp [hx0, hy0, smul_eq_mul, mul_comm] }
  let φ : KaehlerDifferential Ω A →ₗ[A] A := d_jet.liftKaehlerDifferential
  have hφX : φ (KaehlerDifferential.D Ω A (algebraMap (Polynomial Ω) A Polynomial.X)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change truncatedJetCoeff m 1 hm (jet (algebraMap (Polynomial Ω) A Polynomial.X)) = 1
    rw [hjetX, truncatedJetCoeff_mk m 1 hm, Polynomial.coeff_add, Polynomial.coeff_C,
      Polynomial.coeff_X, ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  have hφa : φ (KaehlerDifferential.D Ω A a) = truncatedJetCoeff m 1 hm (jet a) :=
    Derivation.liftKaehlerDifferential_comp_D d_jet a
  have h1 : φ (KaehlerDifferential.D Ω A a) = bA.repr (KaehlerDifferential.D Ω A a) () := by
    conv_lhs => rw [hrep]
    rw [map_smul, hφX, smul_eq_mul, mul_one]
  exact h1.symm.trans hφa

/-- For an étale `Ω[X]`-algebra `A` and an `Ω`-algebra `S`, the base change
`S ⊗[Ω] IteratedTensor Ω A g` is étale over `MvPolynomial (Fin g) S`. -/
theorem iteratedTensor_baseChange_etale {Ω A S : Type u} [Field Ω] [CommRing A]
    [CommRing S] [Algebra Ω A] [Algebra Ω S] [Algebra (Polynomial Ω) A]
    [IsScalarTower Ω (Polynomial Ω) A] [Algebra.Etale (Polynomial Ω) A] (g : ℕ) :
    let SQ := IteratedTensor Ω A g
    let W := S ⊗[Ω] SQ
    let _ : Algebra (MvPolynomial (Fin g) S) W :=
      (MvPolynomial.aeval (R := S) fun i ↦ (1 : S) ⊗ₜ[Ω]
        iteratedTensorIn i (algebraMap (Polynomial Ω) A Polynomial.X)).toRingHom.toAlgebra
    Algebra.Etale (MvPolynomial (Fin g) S) W := by
  intro SQ W _
  let R₀ := MvPolynomial (Fin g) Ω; let R₁ := MvPolynomial (Fin g) S
  let tA : A := algebraMap (Polynomial Ω) A Polynomial.X
  let _ : Algebra R₀ SQ :=
    (MvPolynomial.aeval (R := Ω) fun i ↦ iteratedTensorIn i tA).toRingHom.toAlgebra
  have _ : IsScalarTower Ω R₀ SQ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap Ω SQ c = MvPolynomial.aeval _ (MvPolynomial.C c); rw [MvPolynomial.aeval_C]
  have _ : Algebra.Etale R₀ SQ := iteratedTensor_etale_mvPolynomial (Ω := Ω) (A := A) g
  let _ : Algebra R₀ R₁ := (MvPolynomial.map (algebraMap Ω S)).toAlgebra
  have _ : IsScalarTower Ω R₀ R₁ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change MvPolynomial.C (algebraMap Ω S c) = MvPolynomial.map (algebraMap Ω S) (MvPolynomial.C c)
    rw [MvPolynomial.map_C]
  have _ : Algebra.Etale R₁ (R₁ ⊗[R₀] SQ) := Algebra.Etale.baseChange R₀ SQ R₁
  let fwd_Q : SQ →ₐ[Ω] R₁ ⊗[R₀] SQ :=
    (Algebra.TensorProduct.includeRight (R := R₀) (A := R₁) (B := SQ)).restrictScalars Ω
  let fwd : W →ₐ[Ω] R₁ ⊗[R₀] SQ :=
    Algebra.TensorProduct.lift
      { toRingHom := (Algebra.TensorProduct.includeLeft (R := R₀) (S := Ω) (A := R₁)
          (B := SQ)).toRingHom.comp MvPolynomial.C
        commutes' := fun _ ↦ rfl }
      fwd_Q (fun _ _ ↦ mul_comm _ _)
  let _ : Algebra R₀ W := ((Algebra.TensorProduct.includeRight (R := Ω) (A := S)
    (B := SQ)).toRingHom.comp (algebraMap R₀ SQ)).toAlgebra
  have hR1_comm (p : R₀) : algebraMap R₁ W (algebraMap R₀ R₁ p) = algebraMap R₀ W p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap Ω S) (MvPolynomial.C c)) =
        (1 : S) ⊗ₜ[Ω] (MvPolynomial.aeval _ (MvPolynomial.C c))
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.algebraMap_eq_smul_one (R := Ω) (A := S),
        Algebra.algebraMap_eq_smul_one (R := Ω) (A := SQ), TensorProduct.smul_tmul]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap Ω S) (MvPolynomial.X i)) =
        (1 : S) ⊗ₜ[Ω] MvPolynomial.aeval _ (MvPolynomial.X i)
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  have _ : IsScalarTower R₀ R₁ W := IsScalarTower.of_algebraMap_eq fun p ↦ (hR1_comm p).symm
  let bwd : R₁ ⊗[R₀] SQ →ₐ[R₁] W :=
    Algebra.TensorProduct.lift (Algebra.ofId R₁ W)
      { toRingHom := (Algebra.TensorProduct.includeRight (R := Ω) (A := S) (B := SQ)).toRingHom
        commutes' := fun _ ↦ rfl } (fun _ _ ↦ mul_comm _ _)
  have hfwd_tmul (s : S) (q : SQ) : fwd (s ⊗ₜ[Ω] q) = MvPolynomial.C s ⊗ₜ[R₀] q :=
    (Algebra.TensorProduct.lift_tmul _ fwd_Q _ s q).trans <| by
      change (MvPolynomial.C s ⊗ₜ[R₀] (1 : SQ)) * ((1 : R₁) ⊗ₜ[R₀] q) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hbwd_tmul (p : R₁) (q : SQ) : bwd (p ⊗ₜ[R₀] q) = algebraMap R₁ W p * ((1 : S) ⊗ₜ[Ω] q) :=
    Algebra.TensorProduct.lift_tmul _ _ _ p q
  have hfwd_X (i : Fin g) :
      fwd ((1 : S) ⊗ₜ[Ω] iteratedTensorIn i tA) = MvPolynomial.X i ⊗ₜ[R₀] (1 : SQ) := by
    rw [hfwd_tmul, map_one]
    have hX : iteratedTensorIn i tA = algebraMap R₀ SQ (MvPolynomial.X i) := by
      change _ = MvPolynomial.aeval _ (MvPolynomial.X i); rw [MvPolynomial.aeval_X]
    rw [hX, ← mul_one (algebraMap R₀ SQ (MvPolynomial.X i)), ← Algebra.smul_def,
      ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    congr 1; exact MvPolynomial.map_X (algebraMap Ω S) i
  have hfwd_R1 (p : R₁) : fwd (algebraMap R₁ W p) = p ⊗ₜ[R₀] (1 : SQ) := by
    induction p using MvPolynomial.induction_on with
    | C s =>
      change fwd (MvPolynomial.aeval _ (MvPolynomial.C s)) = MvPolynomial.C s ⊗ₜ[R₀] (1 : SQ)
      rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, hfwd_tmul]
    | add p q hp hq => rw [map_add, map_add, hp, hq, TensorProduct.add_tmul]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      have hXi : algebraMap R₁ W (MvPolynomial.X i) = (1 : S) ⊗ₜ[Ω] iteratedTensorIn i tA := by
        change MvPolynomial.aeval _ (MvPolynomial.X i) = _; rw [MvPolynomial.aeval_X]
      rw [hXi, hfwd_X i, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  let e : R₁ ⊗[R₀] SQ ≃ₐ[R₁] W :=
    AlgEquiv.ofAlgHom bwd
      { toRingHom := fwd.toRingHom
        commutes' := fun p ↦ hfwd_R1 p }
      (AlgHom.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul s q =>
          change bwd (fwd (s ⊗ₜ[Ω] q)) = s ⊗ₜ[Ω] q
          rw [hfwd_tmul, hbwd_tmul]
          have hCs : algebraMap R₁ W (MvPolynomial.C s) = s ⊗ₜ[Ω] (1 : SQ) := by
            change MvPolynomial.aeval _ (MvPolynomial.C s) = _
            rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
              Algebra.algebraMap_self, RingHom.id_apply]
          rw [hCs, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
      (AlgHom.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul p q =>
          change fwd (bwd (p ⊗ₜ[R₀] q)) = p ⊗ₜ[R₀] q
          rw [hbwd_tmul, map_mul, hfwd_R1 p, hfwd_tmul, map_one,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
  exact Algebra.Etale.of_equiv e

end JetsAndPartials

/-! ### Section 3: Residue-Theorem Jacobian Determinant and `Cl⁰(F)` Divisibility -/

section ResidueJacobianAndCl0

private theorem holomorphic_mul_dt_mem_integers {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] [Algebra (RatFunc Ω) F] [IsScalarTower Ω (RatFunc Ω) F]
    [FiniteDimensional (RatFunc Ω) F] [Algebra.IsSeparable (RatFunc Ω) F]
    (hF : IsFunctionField Ω F) {h : F}
    (hhol : repartitionDualMul hF h
        (weilDifferentialCotrace Ω F (IsFunctionField.ratFunc Ω) hF
          ⟨ratFuncWeilDifferential Ω, ratFuncWeilDifferential_mem Ω⟩ :
            Module.Dual Ω ↥(repartitionSpace Ω F)) ∈
      weilDifferentialFiltration (0 : Divisor Ω F))
    {P : Place Ω F} {a : Ω}
    (ht : P.ord (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C a)) = 1) :
    h ∈ P.integers := by
  by_contra hnot
  have hP : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  have hh0 : h ≠ 0 := fun h0 ↦ hnot (h0 ▸ P.integers.zero_mem)
  set u := algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C a)
  have hu0 : u ≠ 0 := by intro h0; rw [h0, P.ord_zero] at ht; omega
  have hord : P.ord h < 0 := lt_of_not_ge (P.mem_integers_iff_ord_nonneg.not.mp hnot)
  have hx : (h * u)⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, P.ord_mul hh0 hu0, ht]; omega
  have h0 := repartitionDualComponent_apply_eq_zero_of_le hhol P
    (by rw [WeilDivisor.coeff_zero, WithZero.exp_zero]; exact P.mem_integers_iff.mp hx)
  rw [repartitionDualComponent_repartitionDualMul,
    repartitionDualComponent_weilDifferentialCotrace_ratFuncWeilDifferential hF hP ht,
    show h * (h * u)⁻¹ = u⁻¹ by field_simp [hh0, hu0], P.residue_inv_uniformizer hP ht] at h0
  exact one_ne_zero h0

private theorem residue_mul_inv_uniformizer_eq_eval {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F) {P : Place Ω F} {u : F}
    (ht : P.ord u = 1) (h : P.integers) :
    P.residue (P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF) ht ((h : F) * u⁻¹) =
      ratPlaceEvalHom hF P h := by
  let hP : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  let c : Ω := ratPlaceEvalHom hF P h
  have hdiv : (h : F) * u⁻¹ - algebraMap Ω F c * u⁻¹ ∈ P.integers := by
    rw [← sub_mul, P.mem_integers_iff_ord_nonneg]
    rcases eq_or_ne ((h : F) - algebraMap Ω F c) 0 with hz | hnz
    · simp [hz]
    · have hu0 : u ≠ 0 := by intro h0; rw [h0, P.ord_zero] at ht; omega
      have ho := (P.valuation_lt_one_iff_ord_pos hnz).mp ((ratPlaceEvalHom_eq_iff hF P h c).mp rfl)
      rw [P.ord_mul hnz (inv_ne_zero hu0), P.ord_inv, ht]; omega
  rw [P.residue_eq_of_sub_mem_integers hP ht hdiv, ← Algebra.smul_def, map_smul,
    P.residue_inv_uniformizer hP ht, smul_eq_mul, mul_one]

/-- **Jacobian nonvanishing from the residue theorem**: `W_B * diag(β⁻¹) * J = n • W_R` with
`IsUnit (n : Ω)` and `R` nonspecial forces `J.det ≠ 0`. -/
theorem jacobian_det_ne_zero_of_residue_relation {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] [Algebra (RatFunc Ω) F] [IsScalarTower Ω (RatFunc Ω) F]
    [FiniteDimensional (RatFunc Ω) F] [Algebra.IsSeparable (RatFunc Ω) F]
    (hF : IsFunctionField Ω F) (n : ℕ) (hn : IsUnit (n : Ω))
    (R_pts B_pts : Fin (genus Ω F) → Place Ω F) (hR_inj : Function.Injective R_pts)
    (hB_inj : Function.Injective B_pts) (hRB : ∀ i j, R_pts i ≠ B_pts j)
    (hR_ns : Divisor.indexOfSpecialty (∑ i, WeilDivisor.ofPoint (R_pts i)) = 0)
    (uR uB : Fin (genus Ω F) → Ω)
    (htR : ∀ i, (R_pts i).ord (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uR i))) = 1)
    (htB : ∀ j, (B_pts j).ord (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uB j))) = 1)
    (β : Fin (genus Ω F) → Ω) (J : Matrix (Fin (genus Ω F)) (Fin (genus Ω F)) Ω)
    (q : Fin (genus Ω F) → F)
    (hq_out : ∀ i P, (∀ i', P ≠ R_pts i') → (∀ j, P ≠ B_pts j) → q i ∈ P.integers)
    (hq_R_ne : ∀ i i', i' ≠ i → q i ∈ (R_pts i').integers)
    (hq_R_eq : ∀ i, q i + algebraMap Ω F (n : Ω) *
        (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uR i)))⁻¹ ∈ (R_pts i).integers)
    (hq_B : ∀ i j, q i - algebraMap Ω F ((β j)⁻¹ * J j i) *
        (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uB j)))⁻¹ ∈ (B_pts j).integers) :
    J.det ≠ 0 := by
  classical
  let g := genus Ω F
  have hex : IsIntegrallyClosedIn Ω F := isIntegrallyClosedIn_of_isAlgClosed
  set dt_elt : ↥(weilDifferentialSpace Ω F) :=
    weilDifferentialCotrace Ω F (IsFunctionField.ratFunc Ω) hF
      ⟨ratFuncWeilDifferential Ω, ratFuncWeilDifferential_mem Ω⟩
  set dt : Module.Dual Ω ↥(repartitionSpace Ω F) := dt_elt.1
  have hdt_ne : dt ≠ 0 := fun h0 ↦ (ratFuncWeilDifferential_ne_zero Ω) <| by
    have h1 : (⟨ratFuncWeilDifferential Ω, ratFuncWeilDifferential_mem Ω⟩ :
        ↥(weilDifferentialSpace Ω (RatFunc Ω))) = 0 :=
      weilDifferentialCotrace_injective (IsFunctionField.ratFunc Ω) hF
        ((Subtype.ext h0 : dt_elt = 0).trans (map_zero _).symm)
    exact congrArg Subtype.val h1
  have _ := finiteDimensional_weilDifferentialFiltration hF 0
  have _ : Module.Free Ω ↥(weilDifferentialFiltration (0 : Divisor Ω F)) :=
    @Module.Free.of_divisionRing Ω ↥(weilDifferentialFiltration (0 : Divisor Ω F)) _ _ _
  let bΩ : Module.Basis (Fin g) Ω ↥(weilDifferentialFiltration (0 : Divisor Ω F)) :=
    (Module.finBasis Ω ↥(weilDifferentialFiltration (0 : Divisor Ω F))).reindex
      (finCongr (finrank_weilDifferentialFiltration_zero hF hex))
  choose h_fn hh_fn using fun k : Fin g ↦ exists_repartitionDualMul_eq hF hex dt_elt.2 hdt_ne
    (weilDifferentialFiltration_le_weilDifferentialSpace 0 (bΩ k).2)
  have hhR (k i : Fin g) : h_fn k ∈ (R_pts i).integers :=
    holomorphic_mul_dt_mem_integers hF (hh_fn k ▸ (bΩ k).2) (htR i)
  have hhB (k j : Fin g) : h_fn k ∈ (B_pts j).integers :=
    holomorphic_mul_dt_mem_integers hF (hh_fn k ▸ (bΩ k).2) (htB j)
  let W_R : Matrix (Fin g) (Fin g) Ω :=
    Matrix.of fun k i ↦ ratPlaceEvalHom hF (R_pts i) ⟨h_fn k, hhR k i⟩
  let W_B : Matrix (Fin g) (Fin g) Ω :=
    Matrix.of fun k j ↦ ratPlaceEvalHom hF (B_pts j) ⟨h_fn k, hhB k j⟩
  have hmat : W_B * (Matrix.diagonal (fun j ↦ (β j)⁻¹) * J) = (n : Ω) • W_R := by
    ext k i
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, W_B, W_R, Matrix.of_apply]
    have hres := finsum_repartitionDualComponent_eq_zero hF
      (weilDifferentialFiltration_le_weilDifferentialSpace 0 (bΩ k).2) (q i)
    let S_pts : Finset (Place Ω F) := Finset.univ.image R_pts ∪ Finset.univ.image B_pts
    have hsupp : (Function.support fun P ↦ repartitionDualComponent (bΩ k).1 P (q i)) ⊆
        (S_pts : Set (Place Ω F)) := fun P hP ↦ by
      by_contra hnot; apply hP
      exact repartitionDualComponent_apply_eq_zero_of_le (bΩ k).2 P (by
        simpa [WeilDivisor.coeff_zero] using P.mem_integers_iff.mp (hq_out i P
          (fun i' h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, h.symm⟩))))
          (fun j h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩))))))
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro P h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i', -, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, -, h⟩; exact hRB i' j h.symm),
      Finset.sum_image (fun _ _ _ _ h ↦ hR_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hB_inj h)] at hres
    have hsumR : ∑ i' : Fin g, repartitionDualComponent (bΩ k).1 (R_pts i') (q i) =
        -((n : Ω) * ratPlaceEvalHom hF (R_pts i) ⟨h_fn k, hhR k i⟩) := by
      rw [Finset.sum_eq_single i]
      · rw [← hh_fn k, repartitionDualComponent_repartitionDualMul,
          repartitionDualComponent_weilDifferentialCotrace_ratFuncWeilDifferential hF
            ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (htR i)]
        have hdiff : h_fn k * q i - -(algebraMap Ω F (n : Ω) * (h_fn k *
            (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uR i)))⁻¹)) ∈ (R_pts i).integers := by
          have : h_fn k * q i - -(algebraMap Ω F (n : Ω) * (h_fn k *
              (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uR i)))⁻¹)) = h_fn k * (q i +
              algebraMap Ω F (n : Ω) *
                (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uR i)))⁻¹) :=
            by ring
          rw [this]; exact (R_pts i).integers.mul_mem _ _ (hhR k i) (hq_R_eq i)
        rw [(R_pts i).residue_eq_of_sub_mem_integers _ (htR i) hdiff, map_neg, ← Algebra.smul_def,
          map_smul, smul_eq_mul, residue_mul_inv_uniformizer_eq_eval hF (htR i) ⟨h_fn k, hhR k i⟩]
      · intro i' _ hne
        exact repartitionDualComponent_apply_eq_zero_of_le (bΩ k).2 (R_pts i') (by
          simpa [WeilDivisor.coeff_zero] using (R_pts i').mem_integers_iff.mp (hq_R_ne i i' hne))
      · intro h; exact (h (Finset.mem_univ i)).elim
    have htermB (j : Fin g) : repartitionDualComponent (bΩ k).1 (B_pts j) (q i) =
        ratPlaceEvalHom hF (B_pts j) ⟨h_fn k, hhB k j⟩ * ((β j)⁻¹ * J j i) := by
      rw [← hh_fn k, repartitionDualComponent_repartitionDualMul,
        repartitionDualComponent_weilDifferentialCotrace_ratFuncWeilDifferential hF
          ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (htB j)]
      have hdiff : h_fn k * q i - algebraMap Ω F ((β j)⁻¹ * J j i) * (h_fn k *
          (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uB j)))⁻¹) ∈ (B_pts j).integers := by
        have : h_fn k * q i - algebraMap Ω F ((β j)⁻¹ * J j i) * (h_fn k *
            (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uB j)))⁻¹) = h_fn k * (q i -
            algebraMap Ω F ((β j)⁻¹ * J j i) *
              (algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C (uB j)))⁻¹) := by ring
        rw [this]; exact (B_pts j).integers.mul_mem _ _ (hhB k j) (hq_B i j)
      rw [(B_pts j).residue_eq_of_sub_mem_integers _ (htB j) hdiff, ← Algebra.smul_def, map_smul,
        smul_eq_mul, residue_mul_inv_uniformizer_eq_eval hF (htB j) ⟨h_fn k, hhB k j⟩, mul_comm]
    have hsumB : ∑ j : Fin g, repartitionDualComponent (bΩ k).1 (B_pts j) (q i) =
        ∑ j : Fin g, ratPlaceEvalHom hF (B_pts j) ⟨h_fn k, hhB k j⟩ * ((β j)⁻¹ * J j i) :=
      Finset.sum_congr rfl fun j _ ↦ htermB j
    rw [hsumR, hsumB] at hres
    have hres' : (∑ j : Fin g, ratPlaceEvalHom hF (B_pts j) ⟨h_fn k, hhB k j⟩ *
        ((β j)⁻¹ * J j i)) = (n : Ω) * ratPlaceEvalHom hF (R_pts i) ⟨h_fn k, hhR k i⟩ := by
      linear_combination hres
    exact hres'
  have hWR_det : W_R.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv0, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := W_R.transpose)).mpr
      (by rw [Matrix.det_transpose]; exact hdet0)
    let ω : ↥(weilDifferentialFiltration (0 : Divisor Ω F)) := ∑ k : Fin g, v k • bΩ k
    have hω_ne : ω ≠ 0 := fun h0 ↦ hv0 <| funext fun k ↦ by
      have hk := congrArg (fun x ↦ bΩ.repr x k) h0
      simp only [ω, map_sum, map_smul, bΩ.repr_self, Finset.sum_apply',
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.zero_apply] at hk
      exact hk
    let h_tot : F := ∑ k : Fin g, algebraMap Ω F (v k) * h_fn k
    have hω_eq : ω.1 = repartitionDualMul hF h_tot dt := by
      rw [show ω.1 = ∑ k : Fin g, v k • (bΩ k).1 by simp [ω]]
      simp only [h_tot, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← hh_fn k, ← Algebra.smul_def, map_smul]; rfl
    have h_van (i : Fin g) : h_tot ∈ (R_pts i).filtration 1 := by
      have htot_int : h_tot ∈ (R_pts i).integers := sum_mem fun k _ ↦
        (R_pts i).integers.mul_mem _ _ ((R_pts i).algebraMap_mem_integers _) (hhR k i)
      have hev0 : ratPlaceEvalHom hF (R_pts i) ⟨h_tot, htot_int⟩ = 0 := by
        have hsum : (⟨h_tot, htot_int⟩ : (R_pts i).integers) =
            ∑ k : Fin g, algebraMap Ω (R_pts i).integers (v k) * ⟨h_fn k, hhR k i⟩ :=
          Subtype.ext (by simp [h_tot])
        rw [hsum, map_sum]
        have := congrFun hMv i
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W_R, Matrix.of_apply,
          Pi.zero_apply] at this
        simpa [map_mul, AlgHom.commutes, mul_comm] using this
      rcases eq_or_ne h_tot 0 with hz | hnz
      · simp [hz]
      · exact ((R_pts i).mem_filtration_iff_le_ord hnz).mpr (by
          have := ((R_pts i).valuation_lt_one_iff_ord_pos hnz).mp
            (by simpa using (ratPlaceEvalHom_eq_iff hF (R_pts i) ⟨h_tot, htot_int⟩ 0).mp hev0)
          omega)
    have hω_mem :
        ω.1 ∈ weilDifferentialFiltration (∑ i : Fin g, WeilDivisor.ofPoint (R_pts i)) := by
      rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero
        (weilDifferentialFiltration_le_weilDifferentialSpace 0 ω.2)]
      intro P x hx
      by_cases hP : ∃ i, P = R_pts i
      · obtain ⟨i, rfl⟩ := hP
        have hcoeff : (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')).coeff (R_pts i) = 1 := by
          change (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')) (R_pts i) = 1
          rw [Finset.sum_apply', Finset.sum_eq_single i]
          · exact WeilDivisor.coeff_ofPoint_self (R_pts i)
          · intro i' _ hne; exact WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hne (hR_inj h.symm))
          · intro h; exact (h (Finset.mem_univ i)).elim
        rw [hcoeff] at hx
        have hprod : h_tot * x ∈ (R_pts i).integers := by
          rw [(R_pts i).mem_integers_iff_ord_nonneg]
          rcases eq_or_ne h_tot 0 with hh0' | hh0; · simp [hh0']
          rcases eq_or_ne x 0 with rfl | hx0; · simp
          rw [(R_pts i).ord_mul hh0 hx0]
          have h1 := ((R_pts i).mem_filtration_iff_le_ord hh0).mp (h_van i)
          have hx_neg : x ∈ (R_pts i).filtration (-1) :=
            (R_pts i).mem_filtration_iff.mpr (by rw [neg_neg]; exact hx)
          have h2 := ((R_pts i).mem_filtration_iff_le_ord hx0).mp hx_neg
          omega
        rw [hω_eq, repartitionDualComponent_repartitionDualMul,
          repartitionDualComponent_weilDifferentialCotrace_ratFuncWeilDifferential hF
            ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (htR i),
          (R_pts i).residue_eq_zero_of_mem_integers _ (htR i) hprod]
      · have hcoeff : (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')).coeff P = 0 := by
          change (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')) P = 0
          rw [Finset.sum_apply']; exact Finset.sum_eq_zero fun i' _ ↦
            WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hP ⟨i', h⟩)
        rw [hcoeff] at hx
        exact repartitionDualComponent_apply_eq_zero_of_le ω.2 P (by simpa using hx)
    have hbot := (weilDifferentialFiltration_eq_bot_iff_indexOfSpecialty_eq_zero hF hex _).mpr hR_ns
    rw [hbot, Submodule.mem_bot] at hω_mem
    exact hω_ne (Subtype.ext hω_mem)
  have hdet_eq := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at hdet_eq
  intro hJ0; rw [hJ0, mul_zero, mul_zero] at hdet_eq
  exact mul_ne_zero (pow_ne_zero g hn.ne_zero) hWR_det hdet_eq.symm

/-- An effective divisor of degree zero on a function field is zero. -/
theorem divisor_eq_zero_of_nonneg_of_degree_eq_zero {Ω F : Type u} [Field Ω] [Field F]
    [Algebra Ω F] (hF : IsFunctionField Ω F) {D : Divisor Ω F} (h0 : 0 ≤ D)
    (hdeg : Divisor.degree D = 0) : D = 0 := by
  ext P; by_contra hne
  have hpos : 0 < D.coeff P := lt_of_le_of_ne (h0 P) (Ne.symm hne)
  have h1 : (1 : ℤ) ≤ P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hsum : 0 < Divisor.degree D := by
    rw [Divisor.degree_apply]
    exact Finset.sum_pos' (fun Q _ ↦ mul_nonneg (h0 Q) (Int.natCast_nonneg _))
      ⟨P, WeilDivisor.mem_support_iff.mpr hne, mul_pos hpos (by omega)⟩
  omega

private def RightTensorKaehler (Ω SP SQ : Type u) [CommRing Ω] [CommRing SP] [CommRing SQ]
    [Algebra Ω SP] [Algebra Ω SQ] : Type u :=
  KaehlerDifferential SP (SP ⊗[Ω] SQ)

/-- Expansion of `D_{SP}(1 ⊗ q)` in a Kähler basis of `SP ⊗_Ω SQ` over `SP`. -/
theorem kaehler_D_right_tensor_eq_sum {Ω SP SQ : Type u} [Field Ω] [CommRing SP]
    [CommRing SQ] [Algebra Ω SP] [Algebra Ω SQ] {g : ℕ}
    (bQ : Module.Basis (Fin g) SQ (KaehlerDifferential Ω SQ))
    (bW : Module.Basis (Fin g) (SP ⊗[Ω] SQ) (KaehlerDifferential SP (SP ⊗[Ω] SQ)))
    (tQ : Fin g → SQ)
    (hbQ : ∀ k, bQ k = KaehlerDifferential.D Ω SQ (tQ k))
    (hbW : ∀ k, bW k = KaehlerDifferential.D SP (SP ⊗[Ω] SQ) ((1 : SP) ⊗ₜ[Ω] tQ k))
    (q : SQ) :
    KaehlerDifferential.D SP (SP ⊗[Ω] SQ) ((1 : SP) ⊗ₜ[Ω] q) =
      ∑ k : Fin g, ((1 : SP) ⊗ₜ[Ω] bQ.repr (KaehlerDifferential.D Ω SQ q) k) • bW k := by
  let W := SP ⊗[Ω] SQ
  let incR : SQ →+* W :=
    (Algebra.TensorProduct.includeRight (R := Ω) (A := SP) (B := SQ)).toRingHom
  let _ : AddCommGroup (RightTensorKaehler Ω SP SQ) :=
    inferInstanceAs (AddCommGroup (KaehlerDifferential SP W))
  let _ : Module SQ (RightTensorKaehler Ω SP SQ) :=
    Module.compHom (KaehlerDifferential SP W) incR
  let _ : Module Ω (RightTensorKaehler Ω SP SQ) :=
    Module.compHom (KaehlerDifferential SP W) (algebraMap Ω W)
  have _ : IsScalarTower Ω SQ (RightTensorKaehler Ω SP SQ) :=
    ⟨fun c s x ↦ by
      let y : KaehlerDifferential SP W := x
      change ((1 : SP) ⊗ₜ[Ω] (c • s)) • y = (algebraMap Ω W c) • (((1 : SP) ⊗ₜ[Ω] s) • y)
      rw [smul_smul]; congr 1
      rw [TensorProduct.tmul_smul, ← Algebra.smul_def]⟩
  let d_inc : Derivation Ω SQ (RightTensorKaehler Ω SP SQ) :=
    { toFun := fun y ↦ KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] y)
      map_add' := fun x y ↦ by
        change KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] (x + y)) =
          KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] x) +
            KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] y)
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun c y ↦ by
        change KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] (c • y)) =
          (algebraMap Ω W c) • KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] y)
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          ← Algebra.algebraMap_eq_smul_one (R := Ω) (A := SP),
          show (algebraMap Ω SP c) ⊗ₜ[Ω] y =
            algebraMap SP W (algebraMap Ω SP c) * ((1 : SP) ⊗ₜ[Ω] y) by
              rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
                RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
          Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
          ← IsScalarTower.algebraMap_apply Ω SP W]
      map_one_eq_zero' := by
        change KaehlerDifferential.D SP W (1 : W) = 0; simp
      leibniz' := fun x y ↦ by
        change KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] (x * y)) =
          ((1 : SP) ⊗ₜ[Ω] x) • KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] y) +
            ((1 : SP) ⊗ₜ[Ω] y) • KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] x)
        rw [show (1 : SP) ⊗ₜ[Ω] (x * y) = ((1 : SP) ⊗ₜ[Ω] x) * ((1 : SP) ⊗ₜ[Ω] y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], Derivation.leibniz] }
  let φ : KaehlerDifferential Ω SQ →ₗ[SQ] RightTensorKaehler Ω SP SQ :=
    d_inc.liftKaehlerDifferential
  have hφ_D (y : SQ) : (φ (KaehlerDifferential.D Ω SQ y) : KaehlerDifferential SP W) =
      KaehlerDifferential.D SP W ((1 : SP) ⊗ₜ[Ω] y) :=
    Derivation.liftKaehlerDifferential_comp_D d_inc y
  have hq := congrArg φ (bQ.sum_repr (KaehlerDifferential.D Ω SQ q)).symm
  rw [hφ_D q, map_sum] at hq
  exact hq.trans (Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hbQ k, hφ_D, hbW k]; rfl)

/-- Nonvanishing of the evaluated fiber Jacobian determinant of the étale jet incidence system
at a nonspecial reference fiber. -/
theorem jacobian_det_eval_ne_zero_of_etale_jet {Ω F : Type u} [Field Ω] [IsAlgClosed Ω]
    [Field F] [Algebra Ω F] (hF : IsFunctionField Ω F)
    [Algebra (RatFunc Ω) F] [IsScalarTower Ω (RatFunc Ω) F]
    [FiniteDimensional (RatFunc Ω) F] [Algebra.IsSeparable (RatFunc Ω) F]
    (M : StandardEtaleAffineRing Ω F) (n : ℕ) (hn : IsUnit (n : Ω)) (hn0 : n ≠ 0)
    (hX_sub : ∀ c : Ω, algebraMap (RatFunc Ω) F (RatFunc.X - RatFunc.C c) = M.t - algebraMap Ω F c)
    (R_pts B_pts : Fin (genus Ω F) → Place Ω F)
    (hR_inj : Function.Injective R_pts) (hB_inj : Function.Injective B_pts)
    (hRB : ∀ i j, R_pts i ≠ B_pts j)
    (hR_ns : Divisor.indexOfSpecialty (∑ i, WeilDivisor.ofPoint (R_pts i)) = 0)
    (hR_in_A : ∀ i (a : M.A), algebraMap M.A F a ∈ (R_pts i).integers)
    (hB_in_A : ∀ j (a : M.A), algebraMap M.A F a ∈ (B_pts j).integers)
    (hR_unif : ∀ i, (R_pts i).ord (M.t - algebraMap Ω F (ratPlaceVal hF (R_pts i) M.t)) = 1)
    (hB_unif : ∀ j, (B_pts j).ord (M.t - algebraMap Ω F (ratPlaceVal hF (B_pts j) M.t)) = 1)
    (D_ref : Divisor Ω F)
    (bL : Module.Basis (Fin (genus Ω F * n + 1)) Ω (riemannRochSpace D_ref))
    (a_b : Fin (genus Ω F * n + 1) → M.A) (ha_b : ∀ r, algebraMap M.A F (a_b r) = bL r)
    (jet : M.A →ₐ[Ω] TruncatedJetRing M.A (n + 2))
    (hjetX : jet (algebraMap (Polynomial Ω) M.A Polynomial.X) =
      truncatedJetMk M.A (n + 2)
        (Polynomial.C (algebraMap (Polynomial Ω) M.A Polynomial.X) + Polynomial.X))
    (hjet0 : ∀ a : M.A, truncatedJetProj0 (n + 2) (by omega) (jet a) = a)
    (bQ : Module.Basis (Fin (genus Ω F)) (IteratedTensor Ω M.A (genus Ω F))
      (KaehlerDifferential Ω (IteratedTensor Ω M.A (genus Ω F))))
    (bW : Module.Basis (Fin (genus Ω F))
      (IteratedTensor Ω M.A (genus Ω F) ⊗[Ω] IteratedTensor Ω M.A (genus Ω F))
      (KaehlerDifferential (IteratedTensor Ω M.A (genus Ω F))
        (IteratedTensor Ω M.A (genus Ω F) ⊗[Ω] IteratedTensor Ω M.A (genus Ω F))))
    (hdQ_in : ∀ (i i' : Fin (genus Ω F)) (a : M.A),
      bQ.repr (KaehlerDifferential.D Ω _ (iteratedTensorIn i a)) i' =
        if i' = i then iteratedTensorIn i (truncatedJetCoeff (n + 2) 1 (by omega) (jet a)) else 0)
    (hbW_tmul : ∀ (p q : IteratedTensor Ω M.A (genus Ω F)) (i : Fin (genus Ω F)),
      bW.repr (KaehlerDifferential.D _ _ (p ⊗ₜ[Ω] q)) i =
        p ⊗ₜ[Ω] bQ.repr (KaehlerDifferential.D Ω _ q) i)
    (ev_R_pt ev_B_pt : Fin (genus Ω F) → M.A →ₐ[Ω] Ω)
    (hev_R_pt : ∀ i a, ev_R_pt i a = ratPlaceEvalHom hF (R_pts i) ⟨algebraMap M.A F a, hR_in_A i a⟩)
    (hev_B_pt : ∀ j a, ev_B_pt j a = ratPlaceEvalHom hF (B_pts j) ⟨algebraMap M.A F a, hB_in_A j a⟩)
    (f_c : F) (hfc_ne : f_c ≠ 0)
    (hfc_eq : f_c = ∑ r : Fin (genus Ω F * n + 1),
      iteratedTensorLift ev_R_pt (cramerKernelVec (Matrix.of fun row r ↦
        let im := finProdFinEquiv.symm row
        iteratedTensorIn im.1 (truncatedJetCoeff (n + 2) im.2.1 (by omega) (jet (a_b r)))) r) •
        (bL r : F))
    (hdiv_fc : Divisor.principal hF (Units.mk0 f_c hfc_ne) + D_ref =
      (∑ j, WeilDivisor.ofPoint (B_pts j)) + n • (∑ i, WeilDivisor.ofPoint (R_pts i)))
    (hord_fc_R : ∀ i, (R_pts i).ord f_c = n) (hord_fc_B : ∀ j, (B_pts j).ord f_c = 1) :
    let g := genus Ω F; let A := M.A; let SP := IteratedTensor Ω A g
    let SQ := IteratedTensor Ω A g; let W := SP ⊗[Ω] SQ
    let D_jet (k : ℕ) (hk : k < n + 2) (a : A) : A := truncatedJetCoeff (n + 2) k hk (jet a)
    let M_jet : Matrix (Fin (g * n)) (Fin (g * n + 1)) SQ := Matrix.of fun row r ↦
      let im := finProdFinEquiv.symm row; iteratedTensorIn im.1 (D_jet im.2.1 (by omega) (a_b r))
    let c_vec : Fin (g * n + 1) → SQ := cramerKernelVec M_jet
    let G (j : Fin g) : W := ∑ r : Fin (g * n + 1), (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] c_vec r
    let ev_R : SQ →ₐ[Ω] Ω := iteratedTensorLift ev_R_pt
    let ev_B : SP →ₐ[Ω] Ω := iteratedTensorLift ev_B_pt
    let ev_BR : W →ₐ[Ω] Ω := Algebra.TensorProduct.lift ev_B ev_R (fun _ _ ↦ mul_comm _ _)
    ev_BR (bW.det fun j ↦ KaehlerDifferential.D SP W (G j)) ≠ 0 := by
  classical
  intro g A SP SQ W D_jet M_jet c_vec G ev_R ev_B ev_BR
  let dQ (i : Fin g) (x : SQ) : SQ := bQ.repr (KaehlerDifferential.D Ω SQ x) i; let N : ℕ := g * n
  let g_fn (i : Fin g) : F := ∑ r : Fin (N + 1), ev_R (dQ i (c_vec r)) • (bL r : F)
  let uR (i : Fin g) : Ω := ratPlaceVal hF (R_pts i) M.t
  let uB (j : Fin g) : Ω := ratPlaceVal hF (B_pts j) M.t
  have htR' (i : Fin g) := hX_sub (uR i) ▸ hR_unif i
  have htB' (j : Fin g) := hX_sub (uB j) ▸ hB_unif j
  have hsum_int {P : Place Ω F} (hPA : ∀ a : A, algebraMap A F a ∈ P.integers)
      (w : Fin (N + 1) → Ω) : (∑ r, w r • (bL r : F)) ∈ P.integers :=
    sum_mem fun r _ ↦ by
      rw [Algebra.smul_def]
      exact P.integers.mul_mem _ _ (P.algebraMap_mem_integers _) (ha_b r ▸ hPA (a_b r))
  have hfc_int_R (i : Fin g) : f_c ∈ (R_pts i).integers := hfc_eq ▸ hsum_int (hR_in_A i) _
  have hfc_int_B (j : Fin g) : f_c ∈ (B_pts j).integers := hfc_eq ▸ hsum_int (hB_in_A j) _
  have hgi_int_R (i i' : Fin g) : g_fn i ∈ (R_pts i').integers := hsum_int (hR_in_A i') _
  have hgi_int_B (i j : Fin g) : g_fn i ∈ (B_pts j).integers := hsum_int (hB_in_A j) _
  have hdiff_cramer (i i' : Fin g) (m : Fin n) :
      PowerSeries.coeff m.1 ((R_pts i').powerSeriesExpansion
          ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i')
          ⟨g_fn i, hgi_int_R i i'⟩) =
        if i = i' then -((m.1 + 1 : ℕ) : Ω) * PowerSeries.coeff (m.1 + 1)
          ((R_pts i').powerSeriesExpansion
            ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i')
            ⟨f_c, hfc_int_R i'⟩) else 0 := by
    have hdQ0 : dQ i 0 = 0 := by simp [dQ]
    have h0 := congrArg (fun x ↦ ev_R (dQ i x))
      (cramerKernelVec_mul_eq_zero M_jet (finProdFinEquiv (i', m)))
    rw [hdQ0, map_zero] at h0
    have hsum_d : dQ i (∑ r, M_jet (finProdFinEquiv (i', m)) r * c_vec r) =
        ∑ r, (M_jet (finProdFinEquiv (i', m)) r * dQ i (c_vec r) +
          c_vec r * dQ i (M_jet (finProdFinEquiv (i', m)) r)) := by
      simp only [dQ, map_sum, Derivation.leibniz, map_add, map_smul, Finset.sum_apply',
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hsum_d, map_sum] at h0
    have hps_g : PowerSeries.coeff m.1 ((R_pts i').powerSeriesExpansion
          ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i')
          ⟨g_fn i, hgi_int_R i i'⟩) =
        ∑ r, ev_R (M_jet (finProdFinEquiv (i', m)) r) * ev_R (dQ i (c_vec r)) := by
      have hg_sum : (⟨g_fn i, hgi_int_R i i'⟩ : (R_pts i').integers) =
          ∑ r, ev_R (dQ i (c_vec r)) • ⟨algebraMap M.A F (a_b r), hR_in_A i' (a_b r)⟩ :=
        Subtype.ext (by simp [g_fn, Algebra.smul_def, ← ha_b]; rfl)
      rw [hg_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]; congr 1
      have hevM : ev_R (M_jet (finProdFinEquiv (i', m)) r) =
          ev_R_pt i' (D_jet m.1 (by omega) (a_b r)) := by
        simp only [M_jet, Matrix.of_apply, Equiv.symm_apply_apply]
        exact iteratedTensorLift_in ev_R_pt i' _
      rw [hevM, hev_R_pt]
      exact (etale_jet_powerSeries_coeff hF M (R_pts i') (hR_in_A i') (hR_unif i') (n + 2)
        (by omega) jet hjetX hjet0 (a_b r) m.1 (by omega)).symm
    rw [hps_g]
    have hterm2 (r : Fin (N + 1)) : ev_R (dQ i (M_jet (finProdFinEquiv (i', m)) r)) =
        if i = i' then ((m.1 + 1 : ℕ) : Ω) * PowerSeries.coeff (m.1 + 1)
          ((R_pts i').powerSeriesExpansion
            ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i')
            ⟨algebraMap A F (a_b r), hR_in_A i' (a_b r)⟩) else 0 := by
      have hd1 : dQ i (M_jet (finProdFinEquiv (i', m)) r) =
          if i = i' then iteratedTensorIn i'
            (truncatedJetCoeff (n + 2) 1 (by omega) (jet (D_jet m.1 (by omega) (a_b r))))
          else 0 := by
        simp only [M_jet, Matrix.of_apply, Equiv.symm_apply_apply, dQ]
        exact hdQ_in i' i (D_jet m.1 (by omega) (a_b r))
      rw [hd1]; split_ifs with h
      · rw [show ev_R (iteratedTensorIn i' _) = ev_R_pt i' _ from iteratedTensorLift_in ..,
          hev_R_pt, etale_jet_deriv_shift n jet hjetX hjet0 (a_b r) m.1 (by omega),
          show (⟨algebraMap M.A F ((m.1 + 1) • D_jet (m.1 + 1) (by omega) (a_b r)),
              hR_in_A i' _⟩ : (R_pts i').integers) =
            (m.1 + 1) • ⟨algebraMap M.A F (D_jet (m.1 + 1) (by omega) (a_b r)),
              hR_in_A i' _⟩ from Subtype.ext (map_nsmul _ _ _),
          map_nsmul, nsmul_eq_mul, etale_jet_powerSeries_coeff hF M (R_pts i') (hR_in_A i')
            (hR_unif i') (n + 2) (by omega) jet hjetX hjet0 (a_b r) (m.1 + 1) (by omega)]
      · rw [map_zero]
    have hsum2 : ∑ r, ev_R (c_vec r) * ev_R (dQ i (M_jet (finProdFinEquiv (i', m)) r)) =
        if i = i' then ((m.1 + 1 : ℕ) : Ω) * PowerSeries.coeff (m.1 + 1)
          ((R_pts i').powerSeriesExpansion
            ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i')
            ⟨f_c, hfc_int_R i'⟩) else 0 := by
      simp_rw [hterm2]; split_ifs with h
      · have hf_sum : (⟨f_c, hfc_int_R i'⟩ : (R_pts i').integers) =
            ∑ r, ev_R (c_vec r) • ⟨algebraMap M.A F (a_b r), hR_in_A i' (a_b r)⟩ :=
          Subtype.ext (by simp [hfc_eq, Algebra.smul_def, ← ha_b, ev_R, c_vec, M_jet, D_jet]; rfl)
        rw [hf_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, map_smul, smul_eq_mul]; ring
      · simp
    simp only [map_add, map_mul, Finset.sum_add_distrib] at h0; rw [hsum2] at h0
    split_ifs at h0 ⊢
    · linear_combination h0
    · simpa using h0
  let β (j : Fin g) : Ω := PowerSeries.coeff 1 ((B_pts j).powerSeriesExpansion
    ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hB_unif j)
    ⟨f_c, hfc_int_B j⟩)
  let J : Matrix (Fin g) (Fin g) Ω :=
    Matrix.of fun j i ↦ ev_BR (bW.repr (KaehlerDifferential.D SP W (G j)) i)
  have hJ_val (j i : Fin g) : J j i = PowerSeries.coeff 0
      ((B_pts j).powerSeriesExpansion
        ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hB_unif j)
        ⟨g_fn i, hgi_int_B i j⟩) := by
    have h1 : J j i = ∑ r, ev_B_pt j (a_b r) * ev_R (dQ i (c_vec r)) := by
      simp only [J, Matrix.of_apply, G, map_sum, Finset.sum_apply']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show bW.repr (KaehlerDifferential.D SP W ((iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] c_vec r)) i =
            (iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] dQ i (c_vec r) from hbW_tmul _ _ i,
        show ev_BR ((iteratedTensorIn j (a_b r)) ⊗ₜ[Ω] dQ i (c_vec r)) =
            ev_B (iteratedTensorIn j (a_b r)) * ev_R (dQ i (c_vec r)) from
          Algebra.TensorProduct.lift_tmul ev_B ev_R _ _ _,
        show ev_B (iteratedTensorIn j (a_b r)) = ev_B_pt j (a_b r) from iteratedTensorLift_in ..]
    rw [h1]
    have hg_sum : (⟨g_fn i, hgi_int_B i j⟩ : (B_pts j).integers) =
        ∑ r, ev_R (dQ i (c_vec r)) • ⟨algebraMap M.A F (a_b r), hB_in_A j (a_b r)⟩ :=
      Subtype.ext (by simp [g_fn, Algebra.smul_def, ← ha_b]; rfl)
    rw [hg_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, hev_B_pt]; congr 1
    have h0 := etale_jet_powerSeries_coeff hF M (B_pts j) (hB_in_A j) (hB_unif j) (n + 2)
      (by omega) jet hjetX hjet0 (a_b r) 0 (by omega)
    have hD0 : D_jet 0 (by omega) (a_b r) = a_b r := by
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (jet (a_b r))
      have hmk : jet (a_b r) = truncatedJetMk A (n + 2) p := hp.symm
      have h := hjet0 (a_b r)
      rw [hmk, truncatedJetProj0_mk, ← Polynomial.coeff_zero_eq_eval_zero] at h
      change truncatedJetCoeff (n + 2) 0 _ (jet (a_b r)) = _
      rw [hmk, truncatedJetCoeff_mk]; exact h
    simpa [D_jet, hD0] using h0
  have hβ_ne (j : Fin g) : β j ≠ 0 := fun h0 ↦ by
    have hmem : f_c ∈ (B_pts j).filtration (2 : ℕ) := by
      rw [(B_pts j).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
        ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hB_unif j) 2
        ⟨f_c, hfc_int_B j⟩]
      intro k hk; interval_cases k
      · exact ((B_pts j).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
          ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hB_unif j) 1
          ⟨f_c, hfc_int_B j⟩).mp (((B_pts j).mem_filtration_iff_le_ord hfc_ne).mpr
            (by rw [hord_fc_B j]; norm_num)) 0 (by omega)
      · exact h0
    have := ((B_pts j).mem_filtration_iff_le_ord hfc_ne).mp hmem; rw [hord_fc_B j] at this; omega
  have hJ_det : J.det ≠ 0 :=
    jacobian_det_ne_zero_of_residue_relation hF n hn R_pts B_pts hR_inj hB_inj hRB hR_ns
      uR uB htR' htB' β J (fun i ↦ g_fn i / f_c)
      (fun i P hnotR hnotB ↦ by
        rw [P.mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (g_fn i) 0 with hgi0 | hginz; · simp [hgi0]
        rw [P.ord_div hginz hfc_ne]
        have h1 := (P.mem_filtration_iff_le_ord hginz).mp (P.mem_filtration_iff.mpr (by
          rw [neg_neg]
          exact mem_riemannRochSpace_iff.mp (Submodule.sum_mem _ fun r _ ↦
            Submodule.smul_mem _ _ (bL r).2) P))
        have h2 := congrArg (fun D : Divisor Ω F ↦ D.coeff P) hdiv_fc
        have hB0 : (∑ j : Fin g, WeilDivisor.ofPoint (B_pts j)).coeff P = 0 := by
          change (∑ j : Fin g, WeilDivisor.ofPoint (B_pts j)) P = 0; rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun j _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hnotB j)
        have hR0 : (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')).coeff P = 0 := by
          change (∑ i' : Fin g, WeilDivisor.ofPoint (R_pts i')) P = 0; rw [Finset.sum_apply']
          exact Finset.sum_eq_zero fun i' _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hnotR i')
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_nsmul,
          Divisor.coeff_principal, Units.val_mk0, hB0, hR0, mul_zero, add_zero] at h2; omega)
      (fun i i' hne ↦ by
        rw [(R_pts i').mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (g_fn i) 0 with hgi0 | hginz; · simp [hgi0]
        rw [(R_pts i').ord_div hginz hfc_ne, hord_fc_R i']
        have hfilt : g_fn i ∈ (R_pts i').filtration (n : ℕ) := by
          rw [(R_pts i').mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((R_pts i').degree_eq_one_of_isAlgClosed_of_isFunctionField hF) (hR_unif i') n
            ⟨g_fn i, hgi_int_R i i'⟩]
          intro m hm; simp [hdiff_cramer i i' ⟨m, hm⟩, hne.symm]
        have := ((R_pts i').mem_filtration_iff_le_ord hginz).mp hfilt; omega)
      (fun i ↦ by
        rw [hX_sub (uR i)]; let ui : F := M.t - algebraMap Ω F (uR i)
        have htR_ui : (R_pts i).ord ui = 1 := hR_unif i
        have hui_ne : ui ≠ 0 := fun h0 ↦ by rw [h0, (R_pts i).ord_zero] at htR_ui; omega
        have hnum :
            ui * g_fn i + algebraMap Ω F (n : Ω) * f_c ∈ (R_pts i).filtration (n + 1 : ℕ) := by
          let ui_int : (R_pts i).integers :=
            ⟨ui, (R_pts i).mem_integers_iff_ord_nonneg.mpr (by rw [htR_ui]; omega)⟩
          have htot_int : ui * g_fn i + algebraMap Ω F (n : Ω) * f_c ∈ (R_pts i).integers :=
            (R_pts i).integers.add_mem _ _ ((R_pts i).integers.mul_mem _ _ ui_int.2 (hgi_int_R i i))
              ((R_pts i).integers.mul_mem _ _ ((R_pts i).algebraMap_mem_integers _) (hfc_int_R i))
          rw [(R_pts i).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) htR_ui (n + 1)
            ⟨_, htot_int⟩]
          intro k hk
          have heq_int : (⟨ui * g_fn i + algebraMap Ω F (n : Ω) * f_c, htot_int⟩ :
              (R_pts i).integers) = ui_int * ⟨g_fn i, hgi_int_R i i⟩ +
              algebraMap Ω (R_pts i).integers (n : Ω) * ⟨f_c, hfc_int_R i⟩ := Subtype.ext rfl
          rw [heq_int, map_add, map_mul, map_mul, map_add,
            (R_pts i).powerSeriesExpansion_uniformizer _ htR_ui, AlgHom.commutes,
            ← Algebra.smul_def, map_smul, smul_eq_mul]
          have hfc_low := ((R_pts i).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((R_pts i).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) htR_ui n
            ⟨f_c, hfc_int_R i⟩).mp (((R_pts i).mem_filtration_iff_le_ord hfc_ne).mpr
              (by rw [hord_fc_R i]))
          rcases k with _ | k
          · simp only [PowerSeries.coeff_zero_X_mul, zero_add]
            rw [hfc_low 0 (Nat.pos_of_ne_zero hn0), mul_zero]
          · simp only [PowerSeries.coeff_succ_X_mul]
            have hd := hdiff_cramer i i ⟨k, by omega⟩; simp only [↓reduceIte] at hd; rw [hd]
            by_cases hkn : k + 1 < n
            · rw [hfc_low (k + 1) hkn, mul_zero, mul_zero, add_zero]
            · rw [show k + 1 = n by omega]; ring
        change g_fn i / f_c + algebraMap Ω F (n : Ω) * ui⁻¹ ∈ (R_pts i).integers
        rw [show g_fn i / f_c + algebraMap Ω F (n : Ω) * ui⁻¹ =
            (ui * g_fn i + algebraMap Ω F (n : Ω) * f_c) / (ui * f_c) by
              field_simp [hfc_ne, hui_ne], (R_pts i).mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (ui * g_fn i + algebraMap Ω F (n : Ω) * f_c) 0 with hz | hnz
        · rw [hz, zero_div, (R_pts i).ord_zero]
        rw [(R_pts i).ord_div hnz (mul_ne_zero hui_ne hfc_ne), (R_pts i).ord_mul hui_ne hfc_ne,
          htR_ui, hord_fc_R i]
        have := ((R_pts i).mem_filtration_iff_le_ord hnz).mp hnum; omega)
      (fun i j ↦ by
        rw [hX_sub (uB j)]; let vj : F := M.t - algebraMap Ω F (uB j)
        have htB_vj : (B_pts j).ord vj = 1 := hB_unif j
        have hvj_ne : vj ≠ 0 := fun h0 ↦ by rw [h0, (B_pts j).ord_zero] at htB_vj; omega
        have hnum : vj * g_fn i - algebraMap Ω F ((β j)⁻¹ * J j i) * f_c ∈
            (B_pts j).filtration (2 : ℕ) := by
          let vj_int : (B_pts j).integers :=
            ⟨vj, (B_pts j).mem_integers_iff_ord_nonneg.mpr (by rw [htB_vj]; omega)⟩
          have htot_int :
              vj * g_fn i - algebraMap Ω F ((β j)⁻¹ * J j i) * f_c ∈ (B_pts j).integers :=
            sub_mem ((B_pts j).integers.mul_mem _ _ vj_int.2 (hgi_int_B i j))
              ((B_pts j).integers.mul_mem _ _ ((B_pts j).algebraMap_mem_integers _) (hfc_int_B j))
          rw [(B_pts j).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero
            ((B_pts j).degree_eq_one_of_isAlgClosed_of_isFunctionField hF) htB_vj 2 ⟨_, htot_int⟩]
          intro k hk
          have heq_int : (⟨vj * g_fn i - algebraMap Ω F ((β j)⁻¹ * J j i) * f_c, htot_int⟩ :
              (B_pts j).integers) = vj_int * ⟨g_fn i, hgi_int_B i j⟩ -
              algebraMap Ω (B_pts j).integers ((β j)⁻¹ * J j i) * ⟨f_c, hfc_int_B j⟩ :=
            Subtype.ext rfl
          rw [heq_int, map_sub, map_mul, map_mul, map_sub,
            (B_pts j).powerSeriesExpansion_uniformizer _ htB_vj, AlgHom.commutes,
            ← Algebra.smul_def, map_smul, smul_eq_mul]
          interval_cases k
          · simp only [PowerSeries.coeff_zero_X_mul]
            rw [((B_pts j).mem_filtration_iff_coeff_powerSeriesExpansion_eq_zero _ htB_vj 1
              ⟨f_c, hfc_int_B j⟩).mp (((B_pts j).mem_filtration_iff_le_ord hfc_ne).mpr
                (by rw [hord_fc_B j]; norm_num)) 0 (by omega), mul_zero, sub_zero]
          · simp only [PowerSeries.coeff_succ_X_mul]; rw [← hJ_val j i]
            change J j i - (β j)⁻¹ * J j i * β j = 0
            rw [mul_comm ((β j)⁻¹), mul_assoc, inv_mul_cancel₀ (hβ_ne j), mul_one, sub_self]
        change g_fn i / f_c - algebraMap Ω F ((β j)⁻¹ * J j i) * vj⁻¹ ∈ (B_pts j).integers
        rw [show g_fn i / f_c - algebraMap Ω F ((β j)⁻¹ * J j i) * vj⁻¹ =
            (vj * g_fn i - algebraMap Ω F ((β j)⁻¹ * J j i) * f_c) / (vj * f_c) by
              field_simp [hfc_ne, hvj_ne], (B_pts j).mem_integers_iff_ord_nonneg]
        rcases eq_or_ne (vj * g_fn i - algebraMap Ω F ((β j)⁻¹ * J j i) * f_c) 0 with hz | hnz
        · rw [hz, zero_div, (B_pts j).ord_zero]
        rw [(B_pts j).ord_div hnz (mul_ne_zero hvj_ne hfc_ne), (B_pts j).ord_mul hvj_ne hfc_ne,
          htB_vj, hord_fc_B j]
        have := ((B_pts j).mem_filtration_iff_le_ord hnz).mp hnum; omega)
  have hdet_eq : ev_BR (bW.det fun j ↦ KaehlerDifferential.D SP W (G j)) = J.transpose.det :=
    (Module.Basis.det_apply bW _ ▸ RingHom.map_det ev_BR.toRingHom _).trans rfl
  rw [hdet_eq, Matrix.det_transpose]; exact hJ_det
end ResidueJacobianAndCl0

end PaperLib.AlgebraicGeometry.Cohomology.Etale
