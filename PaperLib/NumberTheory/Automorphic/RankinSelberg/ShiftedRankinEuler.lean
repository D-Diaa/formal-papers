/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SchurPeterssonCast
public import PaperLib.NumberTheory.Automorphic.IsobaricMultiplicityOne.LandauBoundaryPole
public import PaperLib.NumberTheory.Automorphic.IsobaricMultiplicityOne.SatakeShiftAlgebra
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.CauchySchurEuler
public import PaperLib.NumberTheory.Automorphic.RankinSelbergConvolution.ResidueCriterion
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Convolution.Analytic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.LSeries.Landau

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.PrimesAbove
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Shifted Satake Polynomials, Central Hecke Determinants, and Schur–Landau Euler Products

Building on `SchurPeterssonCast`, `IsobaricMultiplicityOne`, `RankinSelbergConvolution`, and
`TauCeti`'s ideal Euler-product convolution theory, this leaf module establishes:
1. Infinitude of `HeightOneSpectrum (𝓞 F)` and rank rigidity
   `sum_ranks_eq_of_shifted_satakeInvPoly_eq_outside`.
2. Central Hecke conductor unramifiedness, Satake determinant `∏ j, (α j : ℂ)` evaluation, and
   weighted shift conservation `sum_rank_mul_shift_eq_of_isobaricSatake_eq_outside`.
3. Partial Rankin–Selberg ideal coefficients `partialRankinSelbergIdealCoeff`, Euler products, and
   shifted `LSeries` product equality `shiftedProduct_LSeries_eq_of_isobaricSatake_eq_outside`.
4. Schur–Landau `{1 < s.re}` convergence/nonvanishing (`summable_selfDual_of_analyticAt_Ioi_one`,
   `hasProd_and_ne_zero_of_selfDual_summable`) and two-block `[0, 1]` boundary nonvanishing
   `ne_zero_one_of_twoBlock_analyticOn_Icc` at `s = 1`.
-/

public noncomputable section

open AutomorphicForm

open Complex Filter IsDedekindDomain Matrix MvPolynomial NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder MatrixGroups NumberField
open scoped nonZeroDivisors Topology

namespace PaperLib

open IsobaricMultiplicityOne RankinSelbergConvolution

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg

/-! ### 1. Infinitude of Finite Places and Shifted Satake Polynomial Rigidity -/

section ShiftedSatakeRigidity

/-- Every number field `F` has infinitely many finite places `HeightOneSpectrum (𝓞 F)`. -/
theorem infinite_heightOneSpectrum (F : Type*) [Field F] [NumberField F] :
    Infinite (HeightOneSpectrum (𝓞 F)) :=
  @Infinite.of_surjective _ _
    (@Infinite.of_surjective _ _ Nat.infinite_setOfPred_prime.to_subtype
      Rat.HeightOneSpectrum.primesEquiv Rat.HeightOneSpectrum.primesEquiv.surjective)
    (HeightOneSpectrum.under ℤ) (HeightOneSpectrum.under_surjective ℤ (𝓞 F))

/-- Outside any finite set `S` of finite places of `F`, there exists a finite place `v ∉ S`. -/
theorem exists_notMem_finset_heightOneSpectrum {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ v : HeightOneSpectrum (𝓞 F), v ∉ S :=
  @Infinite.exists_notMem_finset _ (infinite_heightOneSpectrum F) S

/-- Isobaric product bridge identifying a product of norm-shifted `unramifiedSatakeInvPoly` factors
with `SatakeShift.isobaricSatakeInvPoly`. -/
theorem prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly {F : Type*}
    [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {r : ℕ}
    (n : Fin r → ℕ) (α : (i : Fin r) → Fin (n i) → ℂ) (shifts : Fin r → ℂ) :
    (∏ i : Fin r, unramifiedSatakeInvPoly
        (fun k : Fin (n i) ↦ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-shifts i)) * α i k)) =
      SatakeShift.isobaricSatakeInvPoly (Ideal.absNorm v.asIdeal : ℝ) n α shifts := by
  rw [SatakeShift.isobaricSatakeInvPoly_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [unramifiedSatakeInvPoly_def, SatakeShift.shiftedBlockInvPoly_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  congr 2
  rw [Complex.ofReal_natCast, mul_comm]

/-- **Total Rank Rigidity from Outside-`S` Isobaric Satake Agreement**: if two shifted families of
`ℂˣ`-valued Satake tuples over `F` have equal products of shifted `unramifiedSatakeInvPoly` outside
`S : Finset (HeightOneSpectrum (𝓞 F))`, then `∑ i, n₁ i = ∑ j, n₂ j`. -/
theorem sum_ranks_eq_of_shifted_satakeInvPoly_eq_outside {F : Type*} [Field F] [NumberField F]
    {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ} {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ}
    {α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ}
    (heq : ∀ v ∉ S,
      (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k : Fin (n₁ i) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-shifts₁ i)) * (α₁ i v k : ℂ))) =
      (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k : Fin (n₂ j) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-shifts₂ j)) * (α₂ j v k : ℂ)))) :
    ∑ i : Fin r₁, n₁ i = ∑ j : Fin r₂, n₂ j := by
  obtain ⟨v, hv⟩ := exists_notMem_finset_heightOneSpectrum S
  have hpoly := heq v hv
  rw [prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly,
    prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly] at hpoly
  exact SatakeShift.sum_ranks_eq_of_isobaricSatakeInvPoly_eq (Ideal.absNorm v.asIdeal : ℝ)
    (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)))
    (fun i k ↦ Units.ne_zero (α₁ i v k)) (fun j k ↦ Units.ne_zero (α₂ j v k)) hpoly

end ShiftedSatakeRigidity

/-! ### 2. Central Hecke Character Unramifiedness and Satake Determinant Extraction -/

section SatakeDeterminantAndCentralCharacter

variable {F : Type*} [Field F] [NumberField F]

/-- Unconditional rank-one identity `glOfAdicCompletion F 1 v (diagonalGL (fun _ ↦ u)) =
scalar (Fin 1) (IdeleGroup.ofAdicCompletion (𝓞 F) F v u)`. -/
theorem glOfAdicCompletion_one_diagonalGL_eq_scalar (v : HeightOneSpectrum (𝓞 F))
    (u : (v.adicCompletion F)ˣ) :
    glOfAdicCompletion F 1 v (diagonalGL (fun _ : Fin 1 ↦ u)) =
      Matrix.GeneralLinearGroup.scalar (Fin 1) (IdeleGroup.ofAdicCompletion (𝓞 F) F v u) := by
  let g₀ := glOfAdicCompletion F 1 v (diagonalGL (fun _ : Fin 1 ↦ u))
  have hgl1 : g₀ = Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g₀) :=
    Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.diagonal_apply_eq])
  rw [show glOfAdicCompletion F 1 v (diagonalGL (fun _ : Fin 1 ↦ u)) = g₀ from rfl, hgl1]
  dsimp only [g₀]
  rw [det_glOfAdicCompletion_one]
  refine congrArg (Matrix.GeneralLinearGroup.scalar (Fin 1))
    (congrArg (IdeleGroup.ofAdicCompletion (𝓞 F) F v) (Units.ext ?_))
  change Matrix.det (diagonalGL (fun _ : Fin 1 ↦ u)).val = (u : v.adicCompletion F)
  rw [Matrix.det_fin_one, coe_diagonalGL, Matrix.diagonal_apply_eq]

private lemma diagonalGL_const_mem_localHyperspecial_of_mem_unitFiltration_zero (n : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) {u : (v.adicCompletion F)ˣ}
    (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion F) 0) :
    diagonalGL (fun _ : Fin n ↦ u) ∈ localHyperspecialSubgroup F n v := by
  have hu_val : Valued.v (u : v.adicCompletion F) = 1 :=
    ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp hu).1
  have hu_inv_val : Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val, inv_one]
  have hu_int : (u : v.adicCompletion F) ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hu_val.le
  have hu_inv_int : ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ∈
      v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    exact hu_inv_val.le
  let u_int : (v.adicCompletionIntegers F)ˣ :=
    ⟨⟨u, hu_int⟩, ⟨(u⁻¹ : (v.adicCompletion F)ˣ), hu_inv_int⟩,
      Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  rw [localHyperspecialSubgroup_def]
  refine ⟨diagonalGL (fun _ : Fin n ↦ u_int), Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  by_cases hij : i = j
  · subst hij
    simp [coe_diagonalGL, u_int]
  · simp [coe_diagonalGL, Matrix.diagonal_apply_ne _ hij]

section SatakeAtPlace

variable {n : ℕ} (hn : 1 ≤ n) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ω : HeckeCharacter F} (hω : ω.shift = 0)
  {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
  (hz : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
    π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
  {v : HeightOneSpectrum (𝓞 F)}
  (hscalar : ∀ u : (v.adicCompletion F)ˣ,
    glOfAdicCompletion F n v (diagonalGL (fun _ : Fin n ↦ u)) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (IdeleGroup.ofAdicCompletion (𝓞 F) F v u))
  {α : Fin n → ℂˣ} (hα : HasUnramifiedSatakeParameter π v α)

include hz hscalar hα in
/-- Every place `v` with an unramified Satake parameter lies outside
`(finiteConductorModulus ω).support`. -/
theorem notMem_support_finiteConductorModulus_of_satake :
    v ∉ (finiteConductorModulus ω).support := by
  rw [mem_support_finiteConductorModulus_iff, HeckeCharacter.dvd_finiteConductor_iff, not_ne_iff,
    HeckeCharacter.conductorExponent_eq_zero_iff]
  obtain ⟨x₀, hinv, hx₀, -⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  intro u hu
  have hfix := hinv (diagonalGL (fun _ : Fin n ↦ u))
    (diagonalGL_const_mem_localHyperspecial_of_mem_unitFiltration_zero n v hu)
  rw [hscalar u, hz (IdeleGroup.ofAdicCompletion (𝓞 F) F v u) x₀,
    ← IdeleClassGroup.ofAdicCompletion_apply, ← HeckeCharacter.finiteComponent_apply] at hfix
  have hsub : ((ω.finiteComponent v u : ℂ) - 1) • x₀ = 0 := by
    rw [sub_smul, one_smul, hfix, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀))

include hn hz hscalar hα in
/-- **Satake Determinant = Local Central Character at Uniformizers**. -/
theorem prod_satake_eq_finiteComponent_of_satake {ϖ : (v.adicCompletion F)ˣ}
    (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ) :
    (∏ j : Fin n, (α j : ℂ)) = (ω.finiteComponent v ϖ : ℂ) := by
  obtain ⟨x₀, _, hx₀, htop⟩ := QuotientHaar.top_coweight_eigenvalue hn hα
  have hsum := htop ϖ hϖ
  change π (glOfAdicCompletion F n v (diagonalGL (fun _ : Fin n ↦ ϖ))) x₀ = _ at hsum
  rw [hscalar ϖ, hz (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ) x₀,
    ← IdeleClassGroup.ofAdicCompletion_apply, ← HeckeCharacter.finiteComponent_apply] at hsum
  have hdiff : ((ω.finiteComponent v ϖ : ℂ) - ∏ j : Fin n, (α j : ℂ)) • x₀ = 0 := by
    rw [sub_smul, hsum, sub_self]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hx₀)).symm

include hn hω hz hscalar hα in
/-- **Satake Determinant = Unitary Hecke Ideal Weight at `v`**. -/
theorem prod_satake_eq_unitaryHeckeWeight_of_satake :
    (∏ j : Fin n, (α j : ℂ)) = (unitaryHeckeWeight ω hω).1 v.asIdeal := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  have hndvd : ¬ v.asIdeal ∣ ω.finiteConductor :=
    mt (mem_support_finiteConductorModulus_iff ω v).mpr
      (notMem_support_finiteConductorModulus_of_satake hz hscalar hα)
  rw [prod_satake_eq_finiteComponent_of_satake hn hz hscalar hα hϖ, val_unitaryHeckeWeight,
    heckeMultiplicativeWeight_apply_prime ω hndvd ϖ
      (v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ)]

include hn hω hz hscalar hα in
/-- Unramified Satake tuples of `π` (`1 ≤ n`) with `ω.shift = 0` satisfy `‖∏ j, (α j : ℂ)‖ = 1`. -/
theorem norm_prod_satake_eq_one_of_satake : ‖∏ j : Fin n, (α j : ℂ)‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  rw [prod_satake_eq_finiteComponent_of_satake hn hz hscalar hα hϖ,
    HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hω,
    Real.rpow_zero]

end SatakeAtPlace

/-- Unconditional rank-one specialization of `prod_satake_eq_unitaryHeckeWeight_of_satake`. -/
theorem prod_satake_eq_unitaryHeckeWeight_of_rank_one {n : ℕ} (hn : n = 1) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hz : ∀ (z : IdeleGroup (𝓞 F) F) (x : H),
      π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x = (ω (QuotientGroup.mk z) : ℂ) • x)
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) :
    (∏ j : Fin n, (α j : ℂ)) = (unitaryHeckeWeight ω hω).1 v.asIdeal := by
  subst hn
  exact prod_satake_eq_unitaryHeckeWeight_of_satake le_rfl hω hz
    (glOfAdicCompletion_one_diagonalGL_eq_scalar v) hα

private lemma norm_multiset_prod_isobaricTwistedEigenMultiset {q : ℝ} (hq : 0 < q) {r : ℕ}
    (n : Fin r → ℕ) (α : (i : Fin r) → Fin (n i) → ℂ) (σ : Fin r → ℝ)
    (hdet : ∀ i : Fin r, ‖∏ k : Fin (n i), α i k‖ = 1) :
    ‖(SatakeShift.isobaricTwistedEigenMultiset q n α (fun i ↦ (σ i : ℂ))).prod‖ =
      q ^ (-∑ i : Fin r, (n i : ℝ) * σ i) := by
  have hfin_sum_prod : ∀ (T : Finset (Fin r)) (m : Fin r → Multiset ℂ),
      (∑ i ∈ T, m i).prod = ∏ i ∈ T, (m i).prod := fun T m ↦
    Finset.induction_on T (by simp) fun a U ha ih ↦ by
      rw [Finset.sum_insert ha, Multiset.prod_add, Finset.prod_insert ha, ih]
  rw [SatakeShift.isobaricTwistedEigenMultiset_def, hfin_sum_prod, norm_prod]
  have hblock : ∀ i : Fin r,
      ‖(SatakeShift.shiftedBlockEigenMultiset q (σ i : ℂ) (α i)).prod‖ =
        q ^ (-(n i : ℝ) * σ i) := fun i ↦ by
    rw [SatakeShift.shiftedBlockEigenMultiset_def, ← Finset.prod_eq_multiset_prod,
      Finset.prod_mul_distrib, norm_mul, hdet i, one_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re,
      Complex.ofReal_re, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
    congr 1
    ring
  simp_rw [hblock]
  have hpow_sum : ∀ (T : Finset (Fin r)),
      (∏ i ∈ T, q ^ (-(n i : ℝ) * σ i)) = q ^ (∑ i ∈ T, (-(n i : ℝ) * σ i)) := fun T ↦
    Finset.induction_on T (by simp) fun a U ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add hq, ih]
  rw [hpow_sum Finset.univ]
  congr 1
  simp [neg_mul, Finset.sum_neg_distrib]

/-- **Weighted Real-Shift Sum Conservation Law**: if two real-shifted Satake families with unit-norm
block determinants agree outside `S`, then `∑ i, (n₁ i : ℝ) * σ₁ i = ∑ j, (n₂ j : ℝ) * σ₂ j`. -/
theorem sum_rank_mul_shift_eq_of_isobaricSatake_eq_outside
    {r₁ r₂ : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ} {σ₁ : Fin r₁ → ℝ} {σ₂ : Fin r₂ → ℝ}
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ}
    {α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ}
    (hdet₁ : ∀ v ∉ S, ∀ i : Fin r₁, ‖∏ k : Fin (n₁ i), (α₁ i v k : ℂ)‖ = 1)
    (hdet₂ : ∀ v ∉ S, ∀ j : Fin r₂, ‖∏ k : Fin (n₂ j), (α₂ j v k : ℂ)‖ = 1)
    (heq : ∀ v ∉ S,
      (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k : Fin (n₁ i) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₁ i : ℂ))) * (α₁ i v k : ℂ))) =
      (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k : Fin (n₂ j) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-(σ₂ j : ℂ))) * (α₂ j v k : ℂ)))) :
    ∑ i : Fin r₁, (n₁ i : ℝ) * σ₁ i = ∑ j : Fin r₂, (n₂ j : ℝ) * σ₂ j := by
  obtain ⟨v, hv⟩ := exists_notMem_finset_heightOneSpectrum S
  have hq1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hq0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hq1
  have hpoly := heq v hv
  rw [prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly,
    prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly] at hpoly
  have hM := SatakeShift.isobaricTwistedEigenMultiset_eq_of_isobaricSatakeInvPoly_eq
    (Ideal.absNorm v.asIdeal : ℝ) hq0
    (fun i k ↦ Units.ne_zero (α₁ i v k)) (fun j k ↦ Units.ne_zero (α₂ j v k)) hpoly
  have hprod_norm := congrArg (fun M : Multiset ℂ ↦ ‖M.prod‖) hM
  rw [norm_multiset_prod_isobaricTwistedEigenMultiset hq0 n₁ _ σ₁ (hdet₁ v hv),
    norm_multiset_prod_isobaricTwistedEigenMultiset hq0 n₂ _ σ₂ (hdet₂ v hv)] at hprod_norm
  linarith [(Real.rpow_right_inj hq0 hq1.ne').mp hprod_norm]

end SatakeDeterminantAndCentralCharacter

/-! ### 3. Partial Rankin–Selberg Ideal Coefficients, Möbius Inversion, and Euler Products -/

section PartialRankinSelbergEuler

variable {F : Type*} [Field F] [NumberField F]

/-- Unramified partial Rankin–Selberg ideal arithmetic function outside `S`, pairing
`(S : Set _)ᶜ.indicator α` against `star ∘ (S : Set _)ᶜ.indicator β`. -/
@[expose]
def partialRankinSelbergIdealCoeff {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) : IdealArithmeticFunction F :=
  fun I : (Ideal (𝓞 F))⁰ ↦
    unramifiedRankinCoeff ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α)
      (fun v k ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v k)) (I : Ideal (𝓞 F))

/-- Definitional equality for `partialRankinSelbergIdealCoeff`. -/
theorem partialRankinSelbergIdealCoeff_def {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    partialRankinSelbergIdealCoeff S α β =
      fun I : (Ideal (𝓞 F))⁰ ↦
        unramifiedRankinCoeff ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α)
          (fun v k ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v k))
          (I : Ideal (𝓞 F)) :=
  rfl

@[simp, grind =]
theorem partialRankinSelbergIdealCoeff_apply {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (I : (Ideal (𝓞 F))⁰) :
    partialRankinSelbergIdealCoeff S α β I =
      unramifiedRankinCoeff ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α)
        (fun v k ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v k))
        (I : Ideal (𝓞 F)) :=
  rfl

/-- Pairing `partialRankinSelbergIdealCoeff` against `1` recovers `partialStandardLIdealCoeff`. -/
theorem partialRankinSelbergIdealCoeff_one_right_eq_partialStandardL {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ) :
    partialRankinSelbergIdealCoeff S (fun v j ↦ (α v j : ℂ)) (fun _ (_ : Fin 1) ↦ (1 : ℂ)) =
      partialStandardLIdealCoeff S α := by
  funext I
  have hI : (I : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  rw [partialRankinSelbergIdealCoeff_apply, partialStandardLIdealCoeff_apply,
    unramifiedRankinCoeff_of_ne_bot _ _ hI, unramifiedRankinCoeff_of_ne_bot _ _ hI]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  congr 2
  funext q
  by_cases hv : v ∈ S
  · simp [hv]
  · simp [hv]

private def partialRankinSelbergMoebius {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) : IdealArithmeticFunction F :=
  fun I : (Ideal (𝓞 F))⁰ ↦
    unramifiedRankinMoebius ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α)
      (fun v k ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v k)) (I : Ideal (𝓞 F))

/-- Coprime multiplicativity of `partialRankinSelbergIdealCoeff`. -/
theorem isMultiplicative_partialRankinSelbergIdealCoeff {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinSelbergIdealCoeff S α β).IsMultiplicative :=
  ⟨by rw [partialRankinSelbergIdealCoeff_apply, Submonoid.coe_one, Ideal.one_eq_top,
        unramifiedRankinCoeff_top],
    fun hIJ ↦ unramifiedRankinCoeff_mul_of_isCoprime _ _
      (QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)⟩

private lemma isMultiplicative_partialRankinSelbergMoebius {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinSelbergMoebius S α β).IsMultiplicative :=
  ⟨by change unramifiedRankinMoebius _ _ (1 : (Ideal (𝓞 F))⁰).1 = 1
      rw [Submonoid.coe_one, Ideal.one_eq_top, unramifiedRankinMoebius_top],
    fun hIJ ↦ unramifiedRankinMoebius_mul_of_isCoprime _ _
      (QuotientHaar.sup_eq_top_of_isRelPrime_ideal hIJ)⟩

private def partialRankinSelbergEuler {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) : EulerProductData F where
  toIdealArithmeticFunction := partialRankinSelbergIdealCoeff S α β
  isMultiplicative := isMultiplicative_partialRankinSelbergIdealCoeff S α β

private lemma eq_of_isMultiplicative_of_localPowerSeries_eq {f g : IdealArithmeticFunction F}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hlps : ∀ P : HeightOneSpectrum (𝓞 F), f.localPowerSeries P = g.localPowerSeries P) :
    f = g := by
  funext I
  have hfac := (prod_primeIdealSupport_pow_primeIdealOrd (nonZeroDivisors.coe_ne_zero I)).symm
  rw [hf.map_prod_pow _ _ I hfac, hg.map_prod_pow _ _ I hfac]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hcoeff := congrArg (PowerSeries.coeff (primeIdealOrd (I : Ideal (𝓞 F)) P)) (hlps P)
  rw [IdealArithmeticFunction.coeff_localPowerSeries,
    IdealArithmeticFunction.coeff_localPowerSeries] at hcoeff
  have hpow_eq : P.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) P) =
      ⟨P.asIdeal ^ primeIdealOrd (I : Ideal (𝓞 F)) P,
        mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :=
    Subtype.ext (P.coe_primeIdealPow _)
  rwa [hpow_eq] at hcoeff

/-- Canonical local power series of `partialRankinSelbergIdealCoeff S α β` at a prime `P`. -/
theorem localPowerSeries_partialRankinSelberg {n m : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) (P : HeightOneSpectrum (𝓞 F)) :
    (partialRankinSelbergIdealCoeff S α β).localPowerSeries P =
      ∏ i : Fin n, ∏ j : Fin m,
        PowerSeries.mk (fun r ↦
          ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α P i *
            star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β P j)) ^ r) := by
  rw [← CauchySchur.mk_sum_schurEval_mul
    ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α P)
    (fun j ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β P j))]
  ext k
  rw [IdealArithmeticFunction.coeff_localPowerSeries, PowerSeries.coeff_mk,
    CauchySchur.sum_schurEval_mul_eq_hsymm, partialRankinSelbergIdealCoeff_apply,
    P.coe_primeIdealPow, unramifiedRankinCoeff_prime_pow]

private lemma convolution_partialRankinSelberg_moebius_eq_delta {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    (partialRankinSelbergIdealCoeff S α β).convolution (partialRankinSelbergMoebius S α β) =
      IdealArithmeticFunction.delta := by
  refine eq_of_isMultiplicative_of_localPowerSeries_eq
    ((isMultiplicative_partialRankinSelbergIdealCoeff S α β).convolution
      (isMultiplicative_partialRankinSelbergMoebius S α β))
    IdealArithmeticFunction.isMultiplicative_delta fun P ↦ ?_
  rw [IdealArithmeticFunction.localPowerSeries_convolution,
    IdealArithmeticFunction.localPowerSeries_delta]
  let A_P := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α P
  let B_P := fun j ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β P j)
  have hmoeb : (partialRankinSelbergMoebius S α β).localPowerSeries P =
      ((CauchySchur.localRankinSelbergInvPoly A_P B_P : Polynomial ℂ) : PowerSeries ℂ) := by
    have hmk : (partialRankinSelbergMoebius S α β).localPowerSeries P =
        PowerSeries.mk (fun k ↦ unramifiedRankinMoebius
          ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α)
          (fun v j ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v j))
          (P.asIdeal ^ k)) := by
      ext k
      rw [IdealArithmeticFunction.coeff_localPowerSeries, PowerSeries.coeff_mk]
      exact congrArg (unramifiedRankinMoebius _ _) (P.coe_primeIdealPow k)
    rw [hmk, mk_unramifiedRankinMoebius_prime_pow, CauchySchur.localRankinSelbergInvPoly_def,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [Polynomial.coeToPowerSeries.ringHom_apply, A_P, B_P]
  have hcoeff : (partialRankinSelbergIdealCoeff S α β).localPowerSeries P =
      PowerSeries.mk (fun k ↦ ∑ μ : k.Partition,
        CauchySchur.schurEval A_P μ * CauchySchur.schurEval B_P μ) := by
    rw [localPowerSeries_partialRankinSelberg, CauchySchur.mk_sum_schurEval_mul]
  rw [hcoeff, hmoeb, mul_comm]
  exact CauchySchur.coe_localRankinSelbergInvPoly_mul_mk_sum_schurEval_mul A_P B_P

private def singleRayIdealFunc (c : HeightOneSpectrum (𝓞 F) → ℂ) : IdealArithmeticFunction F :=
  partialRankinSelbergIdealCoeff ∅ (fun v (_ : Fin 1) ↦ c v) (fun _ (_ : Fin 1) ↦ 1)

private lemma localPowerSeries_singleRayIdealFunc (c : HeightOneSpectrum (𝓞 F) → ℂ)
    (P : HeightOneSpectrum (𝓞 F)) :
    (singleRayIdealFunc c).localPowerSeries P = PowerSeries.mk (fun r ↦ (c P) ^ r) := by
  rw [singleRayIdealFunc, localPowerSeries_partialRankinSelberg]
  simp

private lemma summable_idealTerm_singleRayIdealFunc {c : HeightOneSpectrum (𝓞 F) → ℂ} {θ : ℝ}
    (hc : ∀ v : HeightOneSpectrum (𝓞 F), ‖c v‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ θ)
    {s : ℂ} (hs : 1 + θ < s.re) :
    Summable (idealTerm F (singleRayIdealFunc c) s) := by
  have h1 : 1 < ((s.re - θ : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    linarith
  refine Summable.of_norm_bounded (summable_idealTerm_one_iff.mpr h1).norm fun I ↦ ?_
  rw [norm_idealTerm, norm_idealTerm]
  have hN_pos : (0 : ℝ) < (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have hone : ‖(1 : IdealArithmeticFunction F) I‖ = 1 := by simp
  rw [hone, Complex.ofReal_re, Real.rpow_sub hN_pos, div_div_eq_mul_div, one_mul]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hN_pos s.re).le
  have hfac := (prod_primeIdealSupport_pow_primeIdealOrd (nonZeroDivisors.coe_ne_zero I)).symm
  have hmult_c : (singleRayIdealFunc c).IsMultiplicative :=
    isMultiplicative_partialRankinSelbergIdealCoeff ∅ _ _
  rw [hmult_c.map_prod_pow _ _ I hfac, norm_prod]
  have hnorm_fac : (Ideal.absNorm (I : Ideal (𝓞 F)) : ℝ) =
      ∏ P ∈ primeIdealSupport (I : Ideal (𝓞 F)),
        ((Ideal.absNorm P.asIdeal : ℝ) ^ primeIdealOrd (I : Ideal (𝓞 F)) P) := by
    conv_lhs => rw [hfac]
    simp [map_prod, map_pow]
  have hterm_le : ∀ P : HeightOneSpectrum (𝓞 F),
      ‖singleRayIdealFunc c ⟨P.asIdeal ^ primeIdealOrd (I : Ideal (𝓞 F)) P,
          mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩‖ ≤
        ((Ideal.absNorm P.asIdeal : ℝ) ^ primeIdealOrd (I : Ideal (𝓞 F)) P) ^ θ := fun P ↦ by
    have hpow : P.primeIdealPow (primeIdealOrd (I : Ideal (𝓞 F)) P) =
        ⟨P.asIdeal ^ primeIdealOrd (I : Ideal (𝓞 F)) P,
          mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :=
      Subtype.ext (P.coe_primeIdealPow _)
    rw [← hpow, ← IdealArithmeticFunction.coeff_localPowerSeries (singleRayIdealFunc c),
      localPowerSeries_singleRayIdealFunc, PowerSeries.coeff_mk, norm_pow,
      ← Real.rpow_pow_comm (Nat.cast_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hc P) _
  rw [hnorm_fac]
  classical
  refine Finset.induction_on (primeIdealSupport (I : Ideal (𝓞 F))) (by simp) fun Q R hQR ih ↦ ?_
  rw [Finset.prod_insert hQR, Finset.prod_insert hQR,
    Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_mul (hterm_le Q) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)

private def listIteratedConv {ι : Type*} :
    List ι → (ι → IdealArithmeticFunction F) → IdealArithmeticFunction F
  | [], _ => IdealArithmeticFunction.delta
  | a :: l, f => (f a).convolution (listIteratedConv l f)

private lemma summable_idealTerm_listIteratedConv {ι : Type*} (l : List ι)
    {f : ι → IdealArithmeticFunction F} {s : ℂ}
    (hf : ∀ i ∈ l, Summable (idealTerm F (f i) s)) :
    Summable (idealTerm F (listIteratedConv l f) s) := by
  induction l with
  | nil =>
    refine summable_of_ne_finset_zero (s := {1}) fun I hI ↦ ?_
    rw [listIteratedConv, idealTerm_def,
      IdealArithmeticFunction.delta_of_ne_one (by simpa using hI), zero_div]
  | cons a l ih =>
    exact summable_idealTerm_convolution (hf a List.mem_cons_self)
      (ih fun i hi ↦ hf i (List.mem_cons_of_mem a hi))

private lemma partialRankinSelberg_eq_listIteratedConv {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ)
    (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ) :
    partialRankinSelbergIdealCoeff S α β =
      listIteratedConv (Finset.univ : Finset (Fin n × Fin m)).toList
        (fun p ↦ singleRayIdealFunc (fun v ↦
          (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α v p.1 *
            star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β v p.2))) := by
  have hmult : ∀ (l : List (Fin n × Fin m)) (f : Fin n × Fin m → IdealArithmeticFunction F),
      (∀ i ∈ l, (f i).IsMultiplicative) → (listIteratedConv l f).IsMultiplicative := by
    intro l f hf
    induction l with
    | nil => exact IdealArithmeticFunction.isMultiplicative_delta
    | cons a l ih =>
      exact (hf a List.mem_cons_self).convolution
        (ih fun i hi ↦ hf i (List.mem_cons_of_mem a hi))
  have hlps : ∀ (l : List (Fin n × Fin m)) (f : Fin n × Fin m → IdealArithmeticFunction F) P,
      (listIteratedConv l f).localPowerSeries P =
        (l.map fun i ↦ (f i).localPowerSeries P).prod := by
    intro l f P
    induction l with
    | nil => simp [listIteratedConv]
    | cons a l ih =>
      simp [listIteratedConv, IdealArithmeticFunction.localPowerSeries_convolution, ih]
  refine eq_of_isMultiplicative_of_localPowerSeries_eq
    (isMultiplicative_partialRankinSelbergIdealCoeff S α β)
    (hmult _ _ fun _ _ ↦ isMultiplicative_partialRankinSelbergIdealCoeff ∅ _ _) fun P ↦ ?_
  rw [localPowerSeries_partialRankinSelberg, hlps, Finset.prod_map_toList, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    rw [localPowerSeries_singleRayIdealFunc]

/-- **Absolute Ideal-Dirichlet Convergence of Partial Rankin–Selberg Series**. -/
theorem summable_idealTerm_partialRankinSelbergIdealCoeff {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ}
    {c₁ c₂ : ℝ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖α v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₁)
    (hβ : ∀ v ∉ S, ∀ k : Fin m, ‖β v k‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₂)
    {s : ℂ} (hs : 1 + c₁ + c₂ < s.re) :
    Summable (idealTerm F (partialRankinSelbergIdealCoeff S α β) s) := by
  rw [partialRankinSelberg_eq_listIteratedConv]
  refine summable_idealTerm_listIteratedConv _ fun p _ ↦ ?_
  refine summable_idealTerm_singleRayIdealFunc (θ := c₁ + c₂) (fun v ↦ ?_) (by linarith)
  have hNv_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  by_cases hv : v ∈ S
  · simp [hv, (Real.rpow_pos_of_pos hNv_pos (c₁ + c₂)).le]
  · simp only [Set.mem_compl_iff, Finset.mem_coe, hv, not_false_eq_true, Set.indicator_of_mem,
      norm_mul, norm_star, Real.rpow_add hNv_pos]
    exact mul_le_mul (hα v hv p.1) (hβ v hv p.2) (norm_nonneg _) (Real.rpow_nonneg hNv_pos.le c₁)

private lemma aeval_zero_hsymm_succ {n m : ℕ} (k : ℕ) :
    MvPolynomial.aeval (0 : Fin n × Fin m → ℂ) (hsymm (Fin n × Fin m) ℂ (k + 1)) = 0 := by
  have hmk := congrArg (PowerSeries.coeff (k + 1))
    (CauchySchur.mk_sum_schurEval_mul (0 : Fin n → ℂ) (0 : Fin m → ℂ))
  rw [PowerSeries.coeff_mk, CauchySchur.sum_schurEval_mul_eq_hsymm] at hmk
  have hzero : (fun p : Fin n × Fin m ↦ (0 : Fin n → ℂ) p.1 * (0 : Fin m → ℂ) p.2) = 0 :=
    funext fun _ ↦ by simp
  have hprod_one : (∏ i : Fin n, ∏ j : Fin m,
        PowerSeries.mk (fun r ↦ ((0 : Fin n → ℂ) i * (0 : Fin m → ℂ) j) ^ r)) =
      (1 : PowerSeries ℂ) := by
    refine Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ ?_
    ext r
    cases r with
    | zero => simp
    | succ _ => simp
  rw [hzero, hprod_one] at hmk
  simpa using hmk

private lemma eulerFactor_partialRankinSelbergEuler {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ)
    (P : HeightOneSpectrum (𝓞 F)) (s : ℂ)
    (hP : P ∈ S ∨ ∀ (i : Fin n) (j : Fin m),
      ‖α P i * star (β P j) * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1) :
    (partialRankinSelbergEuler S α β).eulerFactor P s =
      (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.mulIndicator
        (fun Q ↦ ResidueCriterion.localEulerFactor
          (Ideal.absNorm Q.asIdeal : ℝ) (α Q) (β Q) s) P := by
  rw [EulerProductData.eulerFactor_eq_tsum]
  change (∑' e : ℕ, idealTerm F (partialRankinSelbergIdealCoeff S α β) s (P.primeIdealPow e)) = _
  let A_P := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator α P
  let B_P := fun j ↦ star ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator β P j)
  have hterm : ∀ e : ℕ,
      idealTerm F (partialRankinSelbergIdealCoeff S α β) s (P.primeIdealPow e) =
        (∑ μ : e.Partition, CauchySchur.schurEval A_P μ * CauchySchur.schurEval B_P μ) *
          ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) ^ e := fun e ↦ by
    rw [IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg,
      partialRankinSelbergIdealCoeff_apply, P.coe_primeIdealPow,
      unramifiedRankinCoeff_prime_pow, CauchySchur.sum_schurEval_mul_eq_hsymm]
  simp_rw [hterm]
  by_cases hmem : P ∈ S
  · rw [Set.mulIndicator_of_notMem (by simp [hmem]), tsum_eq_single 0]
    · simp
    · intro e he
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
      have hzero : (fun p : Fin n × Fin m ↦ A_P p.1 * B_P p.2) = 0 :=
        funext fun _ ↦ by simp [A_P, hmem]
      rw [CauchySchur.sum_schurEval_mul_eq_hsymm, hzero, aeval_zero_hsymm_succ k, zero_mul]
  · rw [Set.mulIndicator_of_mem (by simp [hmem]),
      show A_P = α P by simp [A_P, hmem],
      show B_P = fun j ↦ star (β P j) from funext fun _ ↦ by simp [B_P, hmem],
      CauchySchur.tsum_schurEval_mul_pow_eq_inv_prod (α P) (fun j ↦ star (β P j))
        ((Ideal.absNorm P.asIdeal : ℂ) ^ (-s)) (hP.resolve_left hmem)]
    rfl

/-- **Analytic Euler Product for Partial Rankin–Selberg $L$-Series** on `{1 + c₁ + c₂ < s.re}`. -/
theorem hasProd_partialRankinSelberg_localEulerFactor {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ}
    {c₁ c₂ : ℝ}
    (hα : ∀ v ∉ S, ∀ j : Fin n, ‖α v j‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₁)
    (hβ : ∀ v ∉ S, ∀ k : Fin m, ‖β v k‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₂)
    {s : ℂ} (hs : 1 + c₁ + c₂ < s.re) :
    HasProd
      ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.mulIndicator
        (fun v : HeightOneSpectrum (𝓞 F) ↦
          ResidueCriterion.localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (α v) (β v) s))
      (LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s) := by
  refine ((partialRankinSelbergEuler S α β).hasProd_eulerFactor
    (summable_idealTerm_partialRankinSelbergIdealCoeff S hα hβ hs)).congr_fun fun v ↦
      (eulerFactor_partialRankinSelbergEuler S α β v s ?_).symm
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · refine Or.inr fun i j ↦ ?_
    have hN1 : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
      Nat.one_lt_cast.mpr (NumberField.HeightOneSpectrum.one_lt_absNorm v)
    have hN0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := zero_lt_one.trans hN1
    rw [norm_mul, norm_mul, norm_star, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hN0, Complex.neg_re]
    calc
      ‖α v i‖ * ‖β v j‖ * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re)
          ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ c₁ * (Ideal.absNorm v.asIdeal : ℝ) ^ c₂) *
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hα v hv i) (hβ v hv j) (norm_nonneg _) (Real.rpow_nonneg hN0.le _))
          (Real.rpow_nonneg hN0.le _)
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (c₁ + c₂ + -s.re) := by
          rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)

private lemma hasProd_shifted_family {r m : ℕ} {n : Fin r → ℕ} {shifts : Fin r → ℂ}
    {S' : Finset (HeightOneSpectrum (𝓞 F))}
    {α : ∀ i : Fin r, HeightOneSpectrum (𝓞 F) → Fin (n i) → ℂˣ}
    {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ} {c cβ : ℝ}
    (hα_bnd : ∀ i : Fin r, ∀ v ∉ S', ∀ k : Fin (n i),
      ‖(α i v k : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c)
    (hβ_bnd : ∀ v ∉ S', ∀ l : Fin m, ‖β v l‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ cβ)
    {z w : ℂ} (hre_all : ∀ i : Fin r, 1 + c + cβ < (z + w + shifts i).re) :
    HasProd
      (fun v ↦ ∏ i, (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ.mulIndicator
        (fun P ↦ ResidueCriterion.localEulerFactor (Ideal.absNorm P.asIdeal : ℝ)
          (fun k ↦ (α i P k : ℂ)) (β P) (z + w + shifts i)) v)
      (∏ i, LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S' (fun v k ↦ (α i v k : ℂ)) β)) (z + w + shifts i)) := by
  suffices ∀ I : Finset (Fin r),
      HasProd
        (fun v ↦ ∏ i ∈ I, (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ.mulIndicator
          (fun P ↦ ResidueCriterion.localEulerFactor (Ideal.absNorm P.asIdeal : ℝ)
            (fun k ↦ (α i P k : ℂ)) (β P) (z + w + shifts i)) v)
        (∏ i ∈ I, LSeries (normCoeff F
          (partialRankinSelbergIdealCoeff S' (fun v k ↦ (α i v k : ℂ)) β)) (z + w + shifts i)) from
    this Finset.univ
  intro I
  refine Finset.induction_on I (by simp) fun i₀ J hi₀ ih ↦ ?_
  simp_rw [Finset.prod_insert hi₀]
  exact (hasProd_partialRankinSelberg_localEulerFactor S' (hα_bnd i₀) hβ_bnd
    (hre_all i₀)).mul ih

/-- **Right-Half-Plane Equality of Shifted Partial Rankin–Selberg `LSeries` Products**. -/
theorem shiftedProduct_LSeries_eq_of_isobaricSatake_eq_outside
    {r₁ r₂ m : ℕ} {n₁ : Fin r₁ → ℕ} {n₂ : Fin r₂ → ℕ}
    {shifts₁ : Fin r₁ → ℂ} {shifts₂ : Fin r₂ → ℂ}
    {S S' : Finset (HeightOneSpectrum (𝓞 F))} (hSS' : S ⊆ S')
    {α₁ : ∀ i : Fin r₁, HeightOneSpectrum (𝓞 F) → Fin (n₁ i) → ℂˣ}
    {α₂ : ∀ j : Fin r₂, HeightOneSpectrum (𝓞 F) → Fin (n₂ j) → ℂˣ}
    {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ} {c₁ c₂ cβ : ℝ}
    (hα₁_bnd : ∀ i : Fin r₁, ∀ v ∉ S', ∀ k : Fin (n₁ i),
      ‖(α₁ i v k : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₁)
    (hα₂_bnd : ∀ j : Fin r₂, ∀ v ∉ S', ∀ k : Fin (n₂ j),
      ‖(α₂ j v k : ℂ)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ c₂)
    (hβ_bnd : ∀ v ∉ S', ∀ l : Fin m, ‖β v l‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ cβ)
    (heq : ∀ v ∉ S,
      (∏ i : Fin r₁, unramifiedSatakeInvPoly (fun k : Fin (n₁ i) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-shifts₁ i)) * (α₁ i v k : ℂ))) =
      (∏ j : Fin r₂, unramifiedSatakeInvPoly (fun k : Fin (n₂ j) ↦
          ((Ideal.absNorm v.asIdeal : ℂ) ^ (-shifts₂ j)) * (α₂ j v k : ℂ))))
    (w : ℂ) :
    ∃ M : ℝ, ∀ z : ℂ, M < z.re →
      (∏ i : Fin r₁, LSeries (normCoeff F
          (partialRankinSelbergIdealCoeff S' (fun v k ↦ (α₁ i v k : ℂ)) β))
          (z + w + shifts₁ i)) =
      (∏ j : Fin r₂, LSeries (normCoeff F
          (partialRankinSelbergIdealCoeff S' (fun v k ↦ (α₂ j v k : ℂ)) β))
          (z + w + shifts₂ j)) := by
  let M : ℝ := 1 + max c₁ c₂ + cβ + ‖w‖ +
    (∑ i : Fin r₁, ‖shifts₁ i‖) + (∑ j : Fin r₂, ‖shifts₂ j‖)
  refine ⟨M, fun z hz ↦ ?_⟩
  have hsum_n₁ : 0 ≤ ∑ i : Fin r₁, ‖shifts₁ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_n₂ : 0 ≤ ∑ j : Fin r₂, ‖shifts₂ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hw_ge : -‖w‖ ≤ w.re := neg_le_of_abs_le (Complex.abs_re_le_norm w)
  have hprod₁ := hasProd_shifted_family hα₁_bnd hβ_bnd (z := z) (w := w) (shifts := shifts₁)
    fun i ↦ by
      have hi_le := Finset.single_le_sum (f := fun i' : Fin r₁ ↦ ‖shifts₁ i'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have hsi_ge := neg_le_of_abs_le (Complex.abs_re_le_norm (shifts₁ i))
      simp only [Complex.add_re]
      dsimp only [M] at hz
      linarith [le_max_left c₁ c₂]
  have hprod₂ := hasProd_shifted_family hα₂_bnd hβ_bnd (z := z) (w := w) (shifts := shifts₂)
    fun j ↦ by
      have hj_le := Finset.single_le_sum (f := fun j' : Fin r₂ ↦ ‖shifts₂ j'‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have hsj_ge := neg_le_of_abs_le (Complex.abs_re_le_norm (shifts₂ j))
      simp only [Complex.add_re]
      dsimp only [M] at hz
      linarith [le_max_right c₁ c₂]
  refine hprod₁.unique (hprod₂.congr_fun fun v ↦ ?_)
  by_cases hv' : v ∈ S'
  · simp [hv']
  · have hmem : v ∈ (S' : Set (HeightOneSpectrum (𝓞 F)))ᶜ := by simp [hv']
    simp only [Set.mulIndicator_of_mem hmem, ResidueCriterion.localEulerFactor_apply,
      Complex.ofReal_natCast, Finset.prod_inv_distrib]
    apply congrArg Inv.inv
    have hpoly := heq v fun hm ↦ hv' (hSS' hm)
    rw [prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly,
      prod_unramifiedSatakeInvPoly_shift_eq_isobaricSatakeInvPoly] at hpoly
    simpa only [Complex.ofReal_natCast] using
      SatakeShift.prod_rankinSelbergFactor_eq_of_isobaricSatakeInvPoly_eq
        (Ideal.absNorm v.asIdeal : ℝ)
        (Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)))
        (fun i k ↦ Units.ne_zero (α₁ i v k)) (fun j k ↦ Units.ne_zero (α₂ j v k))
        hpoly (β v) w z

/-! ### 4. Schur–Landau `{1 < Re(s)}` Upgrade and Two-Block `s = 1` Boundary Nonvanishing -/

/-- **Schur AM–GM Inequality for Unramified Rankin–Selberg Coefficients**. -/
theorem norm_unramifiedRankinCoeff_le_half_add {R : Type*} [CommRing R] [IsDedekindDomain R]
    {n n' : ℕ} (A : HeightOneSpectrum R → Fin n → ℂ)
    (B : HeightOneSpectrum R → Fin n' → ℂ) (I : Ideal R) :
    ‖unramifiedRankinCoeff A B I‖ ≤
      ((unramifiedRankinCoeff A (fun p j ↦ star (A p j)) I).re +
        (unramifiedRankinCoeff B (fun p j ↦ star (B p j)) I).re) / 2 := by
  rw [unramifiedRankinCoeff_eq_sum_schur, unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq,
    unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
  calc
    ‖∑ μ ∈ idealPartitionTuples I, satakeSchurProd I A μ * satakeSchurProd I B μ‖
        ≤ ∑ μ ∈ idealPartitionTuples I, ‖satakeSchurProd I A μ‖ * ‖satakeSchurProd I B μ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])
    _ ≤ ∑ μ ∈ idealPartitionTuples I,
          (‖satakeSchurProd I A μ‖ ^ 2 + ‖satakeSchurProd I B μ‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun μ _ ↦ by linarith [sq_nonneg (‖satakeSchurProd I A μ‖ -
          ‖satakeSchurProd I B μ‖)]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- Every ideal coefficient of `partialRankinSelbergIdealCoeff S α α` is nonnegative in `ℂ`. -/
theorem selfDual_partialRankinSelberg_nonneg {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ) (I : (Ideal (𝓞 F))⁰) :
    (0 : ℂ) ≤ partialRankinSelbergIdealCoeff S α α I := by
  rw [partialRankinSelbergIdealCoeff_apply, unramifiedRankinCoeff_self_star_eq_sum_norm_sq]
  have hnn : (0 : ℝ) ≤ ∑ μ ∈ idealPartitionTuples (I : Ideal (𝓞 F)),
      ‖satakeSchurProd (I : Ideal (𝓞 F)) ((S : Set _)ᶜ.indicator α) μ‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact_mod_cast hnn

private lemma normCoeff_nonneg_of_ideal_nonneg {f : IdealArithmeticFunction F}
    (hf : ∀ I : (Ideal (𝓞 F))⁰, (0 : ℂ) ≤ f I) : (0 : ℕ → ℂ) ≤ ⇑(normCoeff F f) := fun k ↦ by
  rw [normCoeff_eq_sum_normFiber]
  exact Finset.sum_nonneg fun I _ ↦ hf I

private lemma summable_idealTerm_of_le_selfDual_avg {f g₁ g₂ : IdealArithmeticFunction F} {s : ℂ}
    (hg₁ : Summable (idealTerm F g₁ s)) (hg₂ : Summable (idealTerm F g₂ s))
    (hle : ∀ I : (Ideal (𝓞 F))⁰, ‖f I‖ ≤ ((g₁ I).re + (g₂ I).re) / 2) :
    Summable (idealTerm F f s) := by
  refine Summable.of_norm_bounded ((hg₁.norm.add hg₂.norm).div_const 2) fun I ↦ ?_
  rw [norm_idealTerm, norm_idealTerm, norm_idealTerm, ← add_div, div_right_comm _ _ 2]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos
    (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I) s.re).le
  linarith [hle I, Complex.re_le_norm (g₁ I), Complex.re_le_norm (g₂ I)]

/-- **Schur AM–GM Transfer of Absolute Ideal Summability and Nonvanishing**. -/
theorem summable_and_ne_zero_of_selfDual_summable {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ} {s : ℂ}
    (hsumα : Summable (idealTerm F (partialRankinSelbergIdealCoeff S α α) s))
    (hsumβ : Summable (idealTerm F (partialRankinSelbergIdealCoeff S β β) s)) :
    Summable (idealTerm F (partialRankinSelbergIdealCoeff S α β) s) ∧
      LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s ≠ 0 := by
  have hβstar : ∀ I : (Ideal (𝓞 F))⁰,
      (unramifiedRankinCoeff (fun v j ↦ star ((S : Set _)ᶜ.indicator β v j))
        (fun v j ↦ star (star ((S : Set _)ᶜ.indicator β v j))) (I : Ideal (𝓞 F))).re =
        (partialRankinSelbergIdealCoeff S β β I).re := fun I ↦ by
    rw [partialRankinSelbergIdealCoeff_apply, unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq,
      unramifiedRankinCoeff_self_star_re_eq_sum_norm_sq]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [satakeSchurProd_star, norm_star]
  have hsum_coeff := summable_idealTerm_of_le_selfDual_avg hsumα hsumβ fun I ↦ by
    have h1 := norm_unramifiedRankinCoeff_le_half_add ((S : Set _)ᶜ.indicator α)
      (fun v j ↦ star ((S : Set _)ᶜ.indicator β v j)) (I : Ideal (𝓞 F))
    rwa [← partialRankinSelbergIdealCoeff_apply S α β I,
      ← partialRankinSelbergIdealCoeff_apply S α α I, hβstar I] at h1
  have hsum_moeb : Summable (idealTerm F (partialRankinSelbergMoebius S α β) s) :=
    summable_idealTerm_of_le_selfDual_avg hsumα hsumβ fun I ↦ by
      have h1 := norm_unramifiedRankinMoebius_le_half_add ((S : Set _)ᶜ.indicator α)
        (fun v j ↦ star ((S : Set _)ᶜ.indicator β v j)) (I : Ideal (𝓞 F))
      change ‖partialRankinSelbergMoebius S α β I‖ ≤ _ at h1
      rwa [← partialRankinSelbergIdealCoeff_apply S α α I, hβstar I] at h1
  have hprod : LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s *
      LSeries (normCoeff F (partialRankinSelbergMoebius S α β)) s = 1 := by
    rw [LSeries_normCoeff F hsum_coeff, LSeries_normCoeff F hsum_moeb,
      ← tsum_idealTerm_convolution hsum_coeff hsum_moeb,
      convolution_partialRankinSelberg_moebius_eq_delta, tsum_eq_single (1 : (Ideal (𝓞 F))⁰)]
    · simp [idealTerm_def]
    · intro I hI
      rw [idealTerm_def, IdealArithmeticFunction.delta_of_ne_one hI, zero_div]
  exact ⟨hsum_coeff, left_ne_zero_of_mul_eq_one hprod⟩

/-- **Local Spectral Radius Bound from Self-Dual Ideal Summability**: whenever
`idealTerm F (partialRankinSelbergIdealCoeff S α α) s` is summable, every unramified parameter at
`v ∉ S` satisfies `‖α v i‖ ^ 2 < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re`. -/
theorem norm_sq_lt_rpow_of_summable_selfDual {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {s : ℂ}
    (hsum : Summable (idealTerm F (partialRankinSelbergIdealCoeff S α α) s))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (i : Fin n) :
    ‖α v i‖ ^ 2 < (Ideal.absNorm v.asIdeal : ℝ) ^ s.re := by
  let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
  have hq0 : 0 < q :=
    Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
  rcases eq_or_ne (α v i) 0 with h0 | hne
  · rw [h0, norm_zero, sq, zero_mul]
    exact Real.rpow_pos_of_pos hq0 s.re
  · by_contra hnot_lt
    have hge : q ^ s.re ≤ ‖α v i‖ ^ 2 := le_of_not_gt hnot_lt
    have hsq_pos : 0 < ‖α v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let t₀ : ℝ := (‖α v i‖ ^ 2)⁻¹
    have ht₀_pos : 0 < t₀ := inv_pos.mpr hsq_pos
    have ht₀_le : t₀ ≤ q ^ (-s.re) :=
      (Real.rpow_neg hq0.le s.re).symm ▸ inv_anti₀ (Real.rpow_pos_of_pos hq0 s.re) hge
    let c : ℕ → ℂ := fun k ↦ partialRankinSelbergIdealCoeff S α α (v.primeIdealPow k)
    have hsum_pow : Summable (fun k : ℕ ↦ ‖c k‖ * (q ^ (-s.re)) ^ k) := by
      refine (hsum.norm.comp_injective v.primeIdealPow_injective).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, c]
      rw [IdealArithmeticFunction.idealTerm_primeIdealPow_eq_mul_cpow_neg, norm_mul, norm_pow,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    let z : ℂ := (t₀ : ℂ)
    have hz_norm : ‖z‖ ≤ q ^ (-s.re) := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
      exact ht₀_le
    let P : Polynomial ℂ := CauchySchur.localRankinSelbergInvPoly (α v) (fun j ↦ star (α v j))
    have hPS : (P : PowerSeries ℂ) * PowerSeries.mk c = 1 := by
      have hc_eq : PowerSeries.mk c = PowerSeries.mk (fun k ↦ ∑ μ : k.Partition,
          CauchySchur.schurEval (α v) μ * CauchySchur.schurEval (fun j ↦ star (α v j)) μ) := by
        ext k
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, CauchySchur.sum_schurEval_mul_eq_hsymm]
        dsimp only [c]
        rw [partialRankinSelbergIdealCoeff_apply, v.coe_primeIdealPow,
          unramifiedRankinCoeff_prime_pow]
        simp [hv]
      rw [hc_eq]
      exact CauchySchur.coe_localRankinSelbergInvPoly_mul_mk_sum_schurEval_mul
        (α v) (fun j ↦ star (α v j))
    have hroot : P.eval z = 0 := by
      dsimp only [P]
      rw [CauchySchur.localRankinSelbergInvPoly_def, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Complex.star_def, Complex.mul_conj']
      dsimp only [z, t₀]
      rw [← Complex.ofReal_pow, Complex.ofReal_inv,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsq_pos.ne'), sub_self]
    let f : ℕ → ℂ := fun m ↦ P.coeff m * z ^ m
    let g : ℕ → ℂ := fun k ↦ c k * z ^ k
    have hf_norm : Summable (fun m ↦ ‖f m‖) :=
      summable_of_ne_finset_zero (s := P.support) fun m hm ↦ by
        simp [f, Polynomial.notMem_support_iff.mp hm]
    have hg_norm : Summable (fun k ↦ ‖g k‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        simpa only [g, norm_mul, norm_pow] using
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_norm k)
            (norm_nonneg _)) hsum_pow
    have hf_tsum : ∑' m : ℕ, f m = 0 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def] at hroot
      exact (tsum_eq_sum fun m hm ↦ by simp [f, Polynomial.notMem_support_iff.mp hm]).trans hroot
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
    have hanti : ∀ m : ℕ,
        ∑ kl ∈ Finset.antidiagonal m, f kl.1 * g kl.2 = if m = 0 then (1 : ℂ) else 0 := fun m ↦ by
      have hcoeff : ∑ kl ∈ Finset.antidiagonal m, P.coeff kl.1 * c kl.2 =
          if m = 0 then (1 : ℂ) else 0 := by
        simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_one, Polynomial.coeff_coe,
          PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff m) hPS
      have hrew : ∑ kl ∈ Finset.antidiagonal m, f kl.1 * g kl.2 =
          (∑ kl ∈ Finset.antidiagonal m, P.coeff kl.1 * c kl.2) * z ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        dsimp only [f, g]
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
        ring
      rw [hrew, hcoeff]
      split_ifs with hm
      · simp [hm]
      · simp
    rw [hf_tsum, zero_mul] at hcauchy
    simp_rw [hanti] at hcauchy
    rw [tsum_ite_eq] at hcauchy
    exact zero_ne_one hcauchy

/-- **Unconditional Euler Product and Nonvanishing from Self-Dual Summability**. -/
theorem hasProd_and_ne_zero_of_selfDual_summable {n m : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {β : HeightOneSpectrum (𝓞 F) → Fin m → ℂ} {s : ℂ}
    (hsumα : Summable (idealTerm F (partialRankinSelbergIdealCoeff S α α) s))
    (hsumβ : Summable (idealTerm F (partialRankinSelbergIdealCoeff S β β) s)) :
    LSeriesSummable (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s ∧
      Summable (idealTerm F (partialRankinSelbergIdealCoeff S α β) s) ∧
      HasProd
        ((S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.mulIndicator
          (fun v : HeightOneSpectrum (𝓞 F) ↦
            ResidueCriterion.localEulerFactor (Ideal.absNorm v.asIdeal : ℝ) (α v) (β v) s))
        (LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s) ∧
      LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α β)) s ≠ 0 := by
  obtain ⟨hsum_ab, hne⟩ := summable_and_ne_zero_of_selfDual_summable S hsumα hsumβ
  have hprod := (partialRankinSelbergEuler S α β).hasProd_eulerFactor hsum_ab
  refine ⟨LSeriesSummable_normCoeff F hsum_ab, hsum_ab, hprod.congr_fun fun v ↦ ?_, hne⟩
  symm
  refine eulerFactor_partialRankinSelbergEuler S α β v s ?_
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · refine Or.inr fun i j ↦ ?_
    let q : ℝ := (Ideal.absNorm v.asIdeal : ℝ)
    have hq0 : 0 < q :=
      Nat.cast_pos.mpr (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v))
    have hmul_sq : (‖α v i‖ * ‖β v j‖) ^ 2 < (q ^ s.re) ^ 2 := by
      rw [mul_pow, sq (q ^ s.re)]
      exact mul_lt_mul'' (norm_sq_lt_rpow_of_summable_selfDual S hsumα hv i)
        (norm_sq_lt_rpow_of_summable_selfDual S hsumβ hv j) (sq_nonneg _) (sq_nonneg _)
    have hmul_lt : ‖α v i‖ * ‖β v j‖ < q ^ s.re := by
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hmul_sq
      rwa [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_sq (Real.rpow_pos_of_pos hq0 s.re).le] at hsqrt
    rw [norm_mul, norm_mul, norm_star, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
    calc
      ‖α v i‖ * ‖β v j‖ * q ^ (-s.re)
          < q ^ s.re * q ^ (-s.re) :=
            mul_lt_mul_of_pos_right hmul_lt (Real.rpow_pos_of_pos hq0 (-s.re))
      _ = 1 := by rw [← Real.rpow_add hq0, add_neg_cancel, Real.rpow_zero]

/-- **Real-Ray Schur–Landau Convergence Upgrade to `{1 < Re(s)}`**: if the self-dual partial
Rankin–Selberg `LSeries` of `α` converges at some real `M₀` and agrees on `{M < s.re}` with a
function `F_self` that is complex analytic at every real `x > 1`, then both `LSeriesSummable` and
`Summable (idealTerm ...)` hold on **all** of `{1 < s.re}`. -/
theorem summable_selfDual_of_analyticAt_Ioi_one {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {M₀ M : ℝ}
    (hconv : LSeriesSummable (normCoeff F (partialRankinSelbergIdealCoeff S α α)) (M₀ : ℂ))
    {F_self : ℂ → ℂ} (han : ∀ x : ℝ, 1 < x → AnalyticAt ℂ F_self (x : ℂ))
    (heq : Set.EqOn F_self
      (LSeries (normCoeff F (partialRankinSelbergIdealCoeff S α α))) {s : ℂ | M < s.re})
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (normCoeff F (partialRankinSelbergIdealCoeff S α α)) s ∧
      Summable (idealTerm F (partialRankinSelbergIdealCoeff S α α) s) := by
  set f := partialRankinSelbergIdealCoeff S α α
  have hf_nn : ∀ I : (Ideal (𝓞 F))⁰, (0 : ℂ) ≤ f I := selfDual_partialRankinSelberg_nonneg S α
  set a : ℕ → ℂ := ⇑(normCoeff F f)
  have ha_nn : 0 ≤ a := normCoeff_nonneg_of_ideal_nonneg hf_nn
  let M₁ : ℝ := max (max M₀ M) 2
  have hM₁_gt_one : 1 < M₁ := lt_of_lt_of_le one_lt_two (le_max_right _ 2)
  have hM₀_le : M₀ ≤ M₁ := (le_max_left M₀ M).trans (le_max_left _ 2)
  have hM_le : M ≤ M₁ := (le_max_right M₀ M).trans (le_max_left _ 2)
  let δ : ℝ := M₁ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hM₁_gt_one
  let b : ℕ → ℂ := fun k ↦ a k / (k : ℂ) ^ (δ : ℂ)
  have hterm_eq : ∀ (z : ℂ) (k : ℕ), LSeries.term b z k = LSeries.term a (z + (δ : ℂ)) k := by
    intro z k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero hk]
      dsimp only [b]
      rw [div_div, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hk), add_comm (δ : ℂ) z]
  have hb_nn : 0 ≤ b := fun k ↦ by
    rw [Pi.zero_apply]
    dsimp only [b]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Nat.cast_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hδ_pos.ne'), div_zero]
    · have hpos : (0 : ℝ) < (k : ℝ) ^ δ :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) δ
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg k), div_eq_mul_inv,
        ← Complex.ofReal_inv]
      have hinv_nn : (0 : ℂ) ≤ (((k : ℝ) ^ δ)⁻¹ : ℝ) := by exact_mod_cast (inv_pos.mpr hpos).le
      exact mul_nonneg (ha_nn k) hinv_nn
  have habsc_b : LSeries.abscissaOfAbsConv b ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦ ?_
    have : (1 : ℝ) < y := by exact_mod_cast hy
    have hre : ((M₀ : ℂ)).re ≤ ((y : ℂ) + (δ : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      dsimp only [δ]
      linarith
    exact (hconv.of_re_le_re hre).congr fun k ↦ (hterm_eq (y : ℂ) k).symm
  let G : ℂ → ℂ := fun z ↦ F_self (z + (δ : ℂ))
  have hEq_b : {z : ℂ | 1 < z.re}.EqOn G (LSeries b) := fun z hz ↦ by
    change 1 < z.re at hz
    have hzM : M < (z + (δ : ℂ)).re := by
      simp only [Complex.add_re, Complex.ofReal_re]
      dsimp only [δ]
      linarith
    dsimp only [G]
    rw [heq hzM]
    exact tsum_congr fun k ↦ (hterm_eq z k).symm
  let σ_low : ℝ := s.re - δ
  have hAn_G : ∀ x ∈ Set.Icc σ_low 1, AnalyticAt ℂ G (x : ℂ) := fun x hx ↦ by
    have hx_gt : 1 < x + δ := by
      have h1 : σ_low ≤ x := hx.1
      dsimp only [σ_low] at h1
      linarith
    have han_x : AnalyticAt ℂ F_self ((x : ℂ) + (δ : ℂ)) := by
      simpa [Complex.ofReal_add] using han (x + δ) hx_gt
    exact han_x.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)
  have hsum_b : LSeriesSummable b (σ_low : ℂ) :=
    LandauPole.lseriesSummable_of_analyticOn_Icc hb_nn habsc_b hEq_b hAn_G
  have hsum_re : LSeriesSummable a (s.re : ℂ) := by
    have h1 : LSeriesSummable a ((σ_low : ℂ) + (δ : ℂ)) :=
      hsum_b.congr fun k ↦ hterm_eq (σ_low : ℂ) k
    have heq_s : (σ_low : ℂ) + (δ : ℂ) = (s.re : ℂ) := by simp [σ_low, Complex.ofReal_sub]
    rwa [heq_s] at h1
  have hLS : LSeriesSummable a s := hsum_re.of_re_le_re (by simp)
  exact ⟨hLS, summable_idealTerm_of_nonneg F f hf_nn hLS⟩

private lemma exists_norm_ge_one_of_norm_prod_eq_one {n : ℕ} (hn : 1 ≤ n) {u : Fin n → ℂ}
    (hprod : ‖∏ j : Fin n, u j‖ = 1) : ∃ j : Fin n, 1 ≤ ‖u j‖ := by
  by_contra hall
  push Not at hall
  have hle : ∀ T : Finset (Fin n), (∏ j ∈ T, ‖u j‖) ≤ 1 := fun T ↦
    Finset.induction_on T (by simp) fun j R hj ih ↦ by
      rw [Finset.prod_insert hj]
      nlinarith [norm_nonneg (u j), hall j, Finset.prod_nonneg (s := R) fun k _ ↦ norm_nonneg (u k)]
  let j₀ : Fin n := ⟨0, by omega⟩
  have hmul := mul_le_mul_of_nonneg_left (hle (Finset.univ.erase j₀)) (norm_nonneg (u j₀))
  rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)] at hprod
  linarith [hall j₀]

private lemma twoBlock_convolution_eq {n₁ n₂ : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A₁ : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ)
    (A₂ : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ) :
    partialRankinSelbergIdealCoeff S (fun v ↦ Fin.append (A₁ v) (A₂ v))
        (fun v ↦ Fin.append (A₁ v) (A₂ v)) =
      (((partialRankinSelbergIdealCoeff S A₁ A₁).convolution
          (partialRankinSelbergIdealCoeff S A₂ A₂)).convolution
        (partialRankinSelbergIdealCoeff S A₁ A₂)).convolution
      (partialRankinSelbergIdealCoeff S A₂ A₁) := by
  refine eq_of_isMultiplicative_of_localPowerSeries_eq
    (isMultiplicative_partialRankinSelbergIdealCoeff S _ _)
    ((((isMultiplicative_partialRankinSelbergIdealCoeff S A₁ A₁).convolution
        (isMultiplicative_partialRankinSelbergIdealCoeff S A₂ A₂)).convolution
      (isMultiplicative_partialRankinSelbergIdealCoeff S A₁ A₂)).convolution
      (isMultiplicative_partialRankinSelbergIdealCoeff S A₂ A₁))
    fun P ↦ ?_
  rw [IdealArithmeticFunction.localPowerSeries_convolution,
    IdealArithmeticFunction.localPowerSeries_convolution,
    IdealArithmeticFunction.localPowerSeries_convolution,
    localPowerSeries_partialRankinSelberg, localPowerSeries_partialRankinSelberg,
    localPowerSeries_partialRankinSelberg, localPowerSeries_partialRankinSelberg,
    localPowerSeries_partialRankinSelberg]
  let C₁ := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator A₁ P
  let C₂ := (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator A₂ P
  have hcut : (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator
      (fun v ↦ Fin.append (A₁ v) (A₂ v)) P = Fin.append C₁ C₂ := by
    by_cases hP : P ∈ S
    · have h0 : (S : Set (HeightOneSpectrum (𝓞 F)))ᶜ.indicator
          (fun v ↦ Fin.append (A₁ v) (A₂ v)) P = 0 := by simp [hP]
      have hC₁ : C₁ = 0 := by simp [C₁, hP]
      have hC₂ : C₂ = 0 := by simp [C₂, hP]
      rw [h0, hC₁, hC₂]
      exact funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
    · simp [C₁, C₂, hP]
  have hsplit : ∀ {m : ℕ} (B : Fin m → ℂ),
      (∏ i : Fin m, ∏ j : Fin (n₁ + n₂),
          PowerSeries.mk (fun r ↦ (B i * star (Fin.append C₁ C₂ j)) ^ r)) =
        (∏ i : Fin m, ∏ j : Fin n₁, PowerSeries.mk (fun r ↦ (B i * star (C₁ j)) ^ r)) *
          (∏ i : Fin m, ∏ j : Fin n₂, PowerSeries.mk (fun r ↦ (B i * star (C₂ j)) ^ r)) := by
    intro m B
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  rw [hcut, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [hsplit C₁, hsplit C₂]
  ring

private lemma summable_selfDual_gt_one_of_meromorphicOrderAt_neg_one {n : ℕ}
    (S : Finset (HeightOneSpectrum (𝓞 F))) {A : HeightOneSpectrum (𝓞 F) → Fin n → ℂ} {L : ℂ → ℂ}
    (heq : Set.EqOn L (LSeries (normCoeff F (partialRankinSelbergIdealCoeff S A A)))
      {s : ℂ | 1 < s.re})
    (hord : meromorphicOrderAt L 1 = (-1 : ℤ)) {s : ℂ} (hs : 1 < s.re) :
    Summable (idealTerm F (partialRankinSelbergIdealCoeff S A A) s) := by
  have hmero : MeromorphicAt L 1 := meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hord])
  have hev_ne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmero).mp (by simp [hord])
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε, hε_pos, hε⟩ := hev_ne
  let x₀ : ℝ := 1 + min (ε / 2) ((s.re - 1) / 2)
  have hmin_pos : 0 < min (ε / 2) ((s.re - 1) / 2) := lt_min (half_pos hε_pos) (by linarith)
  have hx₀_gt_one : 1 < x₀ := by
    dsimp only [x₀]
    linarith
  have hx₀_le_s : x₀ ≤ s.re := by
    dsimp only [x₀]
    linarith [min_le_right (ε / 2) ((s.re - 1) / 2)]
  have hx₀_dist : dist (x₀ : ℂ) 1 < ε := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) from Complex.ofReal_one.symm, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    dsimp only [x₀]
    linarith [min_le_left (ε / 2) ((s.re - 1) / 2)]
  have hx₀_ne_one : (x₀ : ℂ) ≠ 1 := fun h1 ↦ by
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith
  have hx₀_mem : (x₀ : ℂ) ∈ {s : ℂ | 1 < s.re} := by simpa using hx₀_gt_one
  have hLS_ne : LSeries (normCoeff F (partialRankinSelbergIdealCoeff S A A)) (x₀ : ℂ) ≠ 0 :=
    (heq hx₀_mem) ▸ hε hx₀_dist hx₀_ne_one
  have hLS_x₀ : LSeriesSummable (normCoeff F (partialRankinSelbergIdealCoeff S A A)) (x₀ : ℂ) := by
    by_contra hnsum
    exact hLS_ne (tsum_eq_zero_of_not_summable hnsum)
  exact summable_idealTerm_of_nonneg F _ (selfDual_partialRankinSelberg_nonneg S A)
    (hLS_x₀.of_re_le_re (by simpa using hx₀_le_s))

private lemma meromorphicOrderAt_mul_nonneg_of_pole_and_zero {f g : ℂ → ℂ}
    (hf : meromorphicOrderAt f 1 = (-1 : ℤ)) (hg_an : AnalyticAt ℂ g 1) (hg0 : g 1 = 0) :
    MeromorphicAt (f * g) 1 ∧ (0 : WithTop ℤ) ≤ meromorphicOrderAt (f * g) 1 := by
  have hf_mero : MeromorphicAt f 1 := meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hf])
  have hg_pos : 0 < meromorphicOrderAt g 1 :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hg_an.meromorphicAt).mp
      (hg0 ▸ hg_an.continuousAt.continuousWithinAt.tendsto)
  have hg_ge : ((1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g 1 := by
    cases ho : meromorphicOrderAt g 1 with
    | top => exact le_top
    | coe m =>
      rw [ho] at hg_pos
      exact_mod_cast Int.add_one_le_iff.mpr (by exact_mod_cast hg_pos : (0 : ℤ) < m)
  refine ⟨hf_mero.mul hg_an.meromorphicAt, ?_⟩
  rw [meromorphicOrderAt_mul hf_mero hg_an.meromorphicAt, hf]
  calc (0 : WithTop ℤ)
      = ((-1 : ℤ) : WithTop ℤ) + ((1 : ℤ) : WithTop ℤ) := by norm_cast
    _ ≤ ((-1 : ℤ) : WithTop ℤ) + meromorphicOrderAt g 1 := add_le_add_right hg_ge _

/-- **Two-Block Real-Interval Landau Boundary Nonvanishing at `s = 1`**: let `α₁` (`1 ≤ n₁`, with
`‖∏ j, (α₁ v j : ℂ)‖ = 1` outside `S`) and `α₂` be Satake families over `F`, and suppose
`L₁₁, L₂₂, L₁₂, L₂₁ : ℂ → ℂ` agree on `{1 < s.re}` with the four partial Rankin–Selberg `LSeries`
`(α₁, α₁)`, `(α₂, α₂)`, `(α₁, α₂)`, and `(α₂, α₁)` outside `S`. If `L₁₁` and `L₂₂` have simple
poles (`meromorphicOrderAt ... 1 = (-1 : ℤ)`) at `1` and are complex analytic at every real
`x ∈ [0, 1)`, while `L₁₂` and `L₂₁` are complex analytic at every real `x ∈ [0, 1]` with
`L₁₂ 1 = 0 ↔ L₂₁ 1 = 0`, then `L₁₂ 1 ≠ 0`. -/
theorem ne_zero_one_of_twoBlock_analyticOn_Icc {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    {S : Finset (HeightOneSpectrum (𝓞 F))}
    {α₁ : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂˣ}
    {α₂ : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂˣ}
    (hdet₁ : ∀ v ∉ S, ‖∏ j : Fin n₁, (α₁ v j : ℂ)‖ = 1)
    {L₁₁ L₂₂ L₁₂ L₂₁ : ℂ → ℂ}
    (heq₁₁ : Set.EqOn L₁₁
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S (fun v j ↦ (α₁ v j : ℂ)) (fun v j ↦ (α₁ v j : ℂ)))))
      {s : ℂ | 1 < s.re})
    (heq₂₂ : Set.EqOn L₂₂
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S (fun v k ↦ (α₂ v k : ℂ)) (fun v k ↦ (α₂ v k : ℂ)))))
      {s : ℂ | 1 < s.re})
    (heq₁₂ : Set.EqOn L₁₂
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S (fun v j ↦ (α₁ v j : ℂ)) (fun v k ↦ (α₂ v k : ℂ)))))
      {s : ℂ | 1 < s.re})
    (heq₂₁ : Set.EqOn L₂₁
      (LSeries (normCoeff F
        (partialRankinSelbergIdealCoeff S (fun v k ↦ (α₂ v k : ℂ)) (fun v j ↦ (α₁ v j : ℂ)))))
      {s : ℂ | 1 < s.re})
    (hord₁₁ : meromorphicOrderAt L₁₁ 1 = (-1 : ℤ))
    (hord₂₂ : meromorphicOrderAt L₂₂ 1 = (-1 : ℤ))
    (han_diag : ∀ x ∈ Set.Ico (0 : ℝ) 1, AnalyticAt ℂ L₁₁ (x : ℂ) ∧ AnalyticAt ℂ L₂₂ (x : ℂ))
    (han_off : ∀ x ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ L₁₂ (x : ℂ) ∧ AnalyticAt ℂ L₂₁ (x : ℂ))
    (hzero_iff : L₁₂ 1 = 0 ↔ L₂₁ 1 = 0) :
    L₁₂ 1 ≠ 0 := by
  intro hL₁₂_zero
  let A₁ : HeightOneSpectrum (𝓞 F) → Fin n₁ → ℂ := fun v j ↦ (α₁ v j : ℂ)
  let A₂ : HeightOneSpectrum (𝓞 F) → Fin n₂ → ℂ := fun v k ↦ (α₂ v k : ℂ)
  let γ : HeightOneSpectrum (𝓞 F) → Fin (n₁ + n₂) → ℂ := fun v ↦ Fin.append (A₁ v) (A₂ v)
  set c_γγ := partialRankinSelbergIdealCoeff S γ γ
  have hc_nn : ∀ I : (Ideal (𝓞 F))⁰, (0 : ℂ) ≤ c_γγ I := selfDual_partialRankinSelberg_nonneg S γ
  set a : ℕ → ℂ := ⇑(normCoeff F c_γγ)
  have ha_nn : 0 ≤ a := normCoeff_nonneg_of_ideal_nonneg hc_nn
  have hc_conv : c_γγ =
      (((partialRankinSelbergIdealCoeff S A₁ A₁).convolution
          (partialRankinSelbergIdealCoeff S A₂ A₂)).convolution
        (partialRankinSelbergIdealCoeff S A₁ A₂)).convolution
      (partialRankinSelbergIdealCoeff S A₂ A₁) :=
    twoBlock_convolution_eq S A₁ A₂
  let F₂ : ℂ → ℂ := (L₁₁ * L₁₂) * (L₂₂ * L₂₁)
  have hsum_gt_one : ∀ {s : ℂ}, 1 < s.re → Summable (idealTerm F c_γγ s) ∧ LSeries a s = F₂ s := by
    intro s hs
    have hs₁₁ : Summable (idealTerm F (partialRankinSelbergIdealCoeff S A₁ A₁) s) :=
      summable_selfDual_gt_one_of_meromorphicOrderAt_neg_one S heq₁₁ hord₁₁ hs
    have hs₂₂ : Summable (idealTerm F (partialRankinSelbergIdealCoeff S A₂ A₂) s) :=
      summable_selfDual_gt_one_of_meromorphicOrderAt_neg_one S heq₂₂ hord₂₂ hs
    have hs₁₂ := (summable_and_ne_zero_of_selfDual_summable S hs₁₁ hs₂₂).1
    have hs₂₁ := (summable_and_ne_zero_of_selfDual_summable S hs₂₂ hs₁₁).1
    have hs_a := summable_idealTerm_convolution hs₁₁ hs₂₂
    have hs_b := summable_idealTerm_convolution hs_a hs₁₂
    have hs_tot : Summable (idealTerm F c_γγ s) :=
      hc_conv.symm ▸ summable_idealTerm_convolution hs_b hs₂₁
    refine ⟨hs_tot, ?_⟩
    dsimp only [a, F₂, Pi.mul_apply]
    rw [LSeries_normCoeff F hs_tot, hc_conv, tsum_idealTerm_convolution hs_b hs₂₁,
      tsum_idealTerm_convolution hs_a hs₁₂, tsum_idealTerm_convolution hs₁₁ hs₂₂,
      ← LSeries_normCoeff F hs₁₁, ← LSeries_normCoeff F hs₂₂,
      ← LSeries_normCoeff F hs₁₂, ← LSeries_normCoeff F hs₂₁,
      ← heq₁₁ hs, ← heq₂₂ hs, ← heq₁₂ hs, ← heq₂₁ hs]
    ring
  have habsc : LSeries.abscissaOfAbsConv a ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      LSeriesSummable_normCoeff F (hsum_gt_one (by exact_mod_cast hy)).1
  obtain ⟨hm₁, hnn₁⟩ := meromorphicOrderAt_mul_nonneg_of_pole_and_zero hord₁₁
    (by simpa using (han_off 1 ⟨zero_le_one, le_rfl⟩).1) hL₁₂_zero
  obtain ⟨hm₂, hnn₂⟩ := meromorphicOrderAt_mul_nonneg_of_pole_and_zero hord₂₂
    (by simpa using (han_off 1 ⟨zero_le_one, le_rfl⟩).2) (hzero_iff.mp hL₁₂_zero)
  have hord_F₂ : 0 ≤ meromorphicOrderAt F₂ 1 := by
    dsimp only [F₂]
    rw [meromorphicOrderAt_mul hm₁ hm₂]
    exact add_nonneg hnn₁ hnn₂
  obtain ⟨g, hg_an, hF₂_eq_g⟩ :=
    (MeromorphicAt.meromorphicOrderAt_nonneg_iff (hm₁.mul hm₂)).mp hord_F₂
  let F₂_ext : ℂ → ℂ := Function.update F₂ 1 (g 1)
  have hEq_ext : {s : ℂ | 1 < s.re}.EqOn F₂_ext (LSeries a) := fun s hs ↦ by
    change 1 < s.re at hs
    have hs_ne : s ≠ 1 := fun h1 ↦ lt_irrefl 1 (h1 ▸ hs)
    simp [F₂_ext, hs_ne, (hsum_gt_one hs).2]
  have hAn_ext : ∀ x ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ F₂_ext (x : ℂ) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [Complex.ofReal_one]
      refine hg_an.congr ?_
      rw [EventuallyEq, eventually_nhdsWithin_iff] at hF₂_eq_g
      filter_upwards [hF₂_eq_g] with z hz
      by_cases hz1 : z = 1
      · simp [F₂_ext, hz1]
      · exact (hz hz1).symm.trans (Function.update_of_ne hz1 (g 1) F₂).symm
    · have hx_ne : (x : ℂ) ≠ 1 := fun h1 ↦ by
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.one_re] at hre
        linarith
      refine (((han_diag x ⟨hx.1, hlt⟩).1.mul (han_off x hx).1).mul
        ((han_diag x ⟨hx.1, hlt⟩).2.mul (han_off x hx).2)).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with z hz
      simp [F₂_ext, F₂, Pi.mul_apply, Set.mem_compl_singleton_iff.mp hz]
  have hsum0 : Summable (idealTerm F c_γγ 0) :=
    summable_idealTerm_of_nonneg F c_γγ hc_nn
      (by simpa using LandauPole.lseriesSummable_of_analyticOn_Icc ha_nn habsc hEq_ext hAn_ext)
  obtain ⟨v₀, hv₀⟩ := exists_notMem_finset_heightOneSpectrum S
  obtain ⟨j₀, hj₀⟩ := exists_norm_ge_one_of_norm_prod_eq_one hn₁ (hdet₁ v₀ hv₀)
  have hlt_one := norm_sq_lt_rpow_of_summable_selfDual S hsum0 hv₀ (Fin.castAdd n₂ j₀)
  rw [Complex.zero_re, Real.rpow_zero] at hlt_one
  have hγ_eq : γ v₀ (Fin.castAdd n₂ j₀) = (α₁ v₀ j₀ : ℂ) := Fin.append_left _ _ j₀
  rw [hγ_eq] at hlt_one
  nlinarith

end PartialRankinSelbergEuler

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg

end PaperLib
