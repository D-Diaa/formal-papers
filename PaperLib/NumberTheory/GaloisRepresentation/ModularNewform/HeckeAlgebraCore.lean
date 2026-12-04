/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Fricke
public import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField
public import TauCeti.RingTheory.HahnSeries.Map

import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
import TauCeti.NumberTheory.ModularForms.LevelOne.FunctionField
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Galois Automorphism Action on the Modular Function Field of `X(M)`

This module constructs the unconditional action of `Aut(ℂ/ℚ)` on the field `MeroMod M` of
meromorphic functions on the compactified principal modular curve `X(M)` by applying `σ : ℂ ≃ₐ[ℚ] ℂ`
coefficientwise to Laurent `q`-expansions at `i∞`, establishes its Shimura-reciprocity equivariance
with respect to the `SL₂(ℤ/Mℤ)` deck action via diagonal conjugation `conjDiagSL M u`, and proves
that it preserves finiteness (pole-freeness) on the open modular curve `Y(M)` and cusp vanishing via
Laurent-order positivity.

## Main definitions

* `MeroMod`: the field of meromorphic functions on the compactified principal modular curve `X(M)`.
* `jPullback`: the pullback of the modular `j`-invariant to `X(M)`.
* `autModularFunctionField`: the ring automorphism of `MeroMod M` induced by `σ : ℂ ≃ₐ[ℚ] ℂ` on
  Laurent `q`-expansions at `i∞`.
* `conjDiagSL`: conjugation of `SL₂(ℤ/Mℤ)` by the diagonal matrix `diag(1, u)`.

## Main results

* `exists_unit_map_stdAddChar`: cyclotomic character extraction on `M`-th roots of unity.
* `laurentQExpansion_autModularFunctionField`: `autModularFunctionField M σ` acts coefficientwise
  by `σ` on `laurentQExpansion (cuspDatumInftyGamma M)`.
* `autModularFunctionField_algebraMap`, `autModularFunctionField_jPullback`: action on constants
  and invariance of `jPullback M`.
* `autModularFunctionField_modularFunctionActionZMod`: Shimura reciprocity equivariance with
  respect to `modularFunctionActionZMod M` via `conjDiagSL M u`.
* `autModularFunctionField_ofQuotient_ne_infty`: `autModularFunctionField M σ` preserves
  pole-freeness on the open modular curve `Y(M)`.
* `tendsto_zero_of_orderTop_laurentQExpansion_pos`: positivity of the Laurent `q`-expansion order at
  `i∞` implies vanishing at `i∞`.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 6.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005, Chapter 7.
-/

public section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MulOpposite
  OnePoint Polynomial TauCeti TauCeti.RiemannSurface Topology UpperHalfPlane
open Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups ModularForm Real

namespace PaperLib.GaloisRepresentation.ModularNewform.HeckeAlgebraCore

section AutModularFunctionField

/-- The field of meromorphic functions on the compactified principal modular curve `X(M)`. -/
abbrev MeroMod (M : ℕ) :=
  MeromorphicFunction ((CongruenceSubgroup.Gamma M).map sl2zToPSL2R).CompactifiedQuotient

/-- The pullback of the level-one modular `j`-invariant to `X(M)`. -/
noncomputable abbrev jPullback (M : ℕ) : MeroMod M :=
  Subgroup.compactifiedQuotientComap
    (CongruenceSubgroup.Gamma M).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    ModularGroup.jMeromorphicFunction

/-- Value of `jPullback M` on the open modular curve `Y(M)`. -/
theorem jPullback_ofQuotient_mk (M : ℕ) (τ : ℍ) :
    jPullback M (ofQuotient (Quotient.mk _ τ)) = ↑(ModularForm.j τ) := by
  simp [jPullback]

/-- Every `σ : ℂ ≃ₐ[ℚ] ℂ` acts on the standard additive character of `ZMod M` via multiplication
by a unique unit `u : (ZMod M)ˣ`. -/
theorem exists_unit_map_stdAddChar (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ u : (ZMod M)ˣ,
      ∀ x : ZMod M, σ (ZMod.stdAddChar x) = ZMod.stdAddChar ((u : ZMod M) * x) := by
  have hM : 0 < M := NeZero.pos M
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod M)) M := by
    have h1 : (1 : ZMod M) = ((1 : ℤ) : ZMod M) := by simp
    rw [h1, ZMod.stdAddChar_coe]
    simpa [Int.cast_one] using Complex.isPrimitiveRoot_exp M hM.ne'
  have hpow : (σ (ZMod.stdAddChar (1 : ZMod M))) ^ M = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  have hprim' : IsPrimitiveRoot (σ (ZMod.stdAddChar (1 : ZMod M))) M :=
    hprim.map_of_injective σ.injective
  obtain ⟨k, _, hk_eq⟩ := hprim.eq_pow_of_pow_eq_one hpow
  have hcop : Nat.Coprime k M := (hprim.pow_iff_coprime hM k).mp (hk_eq ▸ hprim')
  refine ⟨ZMod.unitOfCoprime k hcop, fun x ↦ ?_⟩
  have hx : ZMod.stdAddChar x = ZMod.stdAddChar (1 : ZMod M) ^ x.val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hx' : ZMod.stdAddChar ((ZMod.unitOfCoprime k hcop : ZMod M) * x) =
      (ZMod.stdAddChar (1 : ZMod M) ^ k) ^ x.val := by
    rw [← pow_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul,
      ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  rw [hx, map_pow, ← hk_eq, hx']

private noncomputable def weightedG2Term (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (c m : ℕ) : ℂ :=
  ((if (c : ZMod M) = a 0 then ZMod.stdAddChar (a 1 * (m : ZMod M)) else 0) +
   (if -(c : ZMod M) = a 0 then ZMod.stdAddChar (-(a 1 * (m : ZMod M))) else 0)) * (m : ℂ)

private noncomputable def weightedG2Coeff (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (n : ℕ) : ℂ :=
  if n = 0 then
    (if a 0 = 0 then
      -(1 / (2 * (M : ℂ))) *
        ∑ j : ZMod M, ZMod.stdAddChar (-(a 1 * j)) *
          (((Polynomial.bernoulli 2).eval ((j.val : ℚ) / M) : ℚ) : ℂ)
    else 0) + 1 / (12 * (M : ℂ) ^ 2)
  else
    ((M : ℂ) ^ 2)⁻¹ * (∑ x ∈ n.divisorsAntidiagonal, weightedG2Term M a x.1 x.2) -
      if M ∣ n then 2 / (M : ℂ) ^ 2 * (ArithmeticFunction.sigma 1 (n / M) : ℂ) else 0

private lemma weightedG2Coeff_zero (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) :
    weightedG2Coeff M a 0 =
      (if a 0 = 0 then
        -(1 / (2 * (M : ℂ))) *
          ∑ j : ZMod M, ZMod.stdAddChar (-(a 1 * j)) *
            (((Polynomial.bernoulli 2).eval ((j.val : ℚ) / M) : ℚ) : ℂ)
      else 0) + 1 / (12 * (M : ℂ) ^ 2) := by
  simp [weightedG2Coeff]

private lemma weightedG2Coeff_of_ne_zero (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M)
    {n : ℕ} (hn : n ≠ 0) :
    weightedG2Coeff M a n =
      ((M : ℂ) ^ 2)⁻¹ * (∑ x ∈ n.divisorsAntidiagonal, weightedG2Term M a x.1 x.2) -
        if M ∣ n then 2 / (M : ℂ) ^ 2 * (ArithmeticFunction.sigma 1 (n / M) : ℂ) else 0 := by
  simp [weightedG2Coeff, hn]

private lemma map_weightedG2Coeff (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    {u : (ZMod M)ˣ} (hu : ∀ x : ZMod M, σ (ZMod.stdAddChar x) = ZMod.stdAddChar ((u : ZMod M) * x))
    (a : Fin 2 → ZMod M) (n : ℕ) :
    σ (weightedG2Coeff M a n) =
      weightedG2Coeff M (a ᵥ* ![![1, 0], ![0, (u : ZMod M)]]) n := by
  have h0 : (a ᵥ* ![![1, 0], ![0, (u : ZMod M)]]) 0 = a 0 := by
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have h1 : (a ᵥ* ![![1, 0], ![0, (u : ZMod M)]]) 1 = (u : ZMod M) * a 1 := by
    simp [vecMul, dotProduct, Fin.sum_univ_two, mul_comm]
  by_cases hn : n = 0
  · subst hn
    simp only [weightedG2Coeff_zero, h0, h1, map_add, map_div₀, map_one, map_mul, map_pow,
      map_natCast, map_ofNat]
    congr 1
    split_ifs
    · rw [map_mul, map_neg, map_div₀, map_one, map_mul, map_ofNat, map_natCast, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, hu, map_ratCast]
      congr 2; ring
    · exact map_zero σ
  · simp only [weightedG2Coeff_of_ne_zero M _ hn, map_sub]
    rw [map_mul, map_inv₀, map_pow, map_natCast, map_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [weightedG2Term, h0, h1, map_mul, map_add, map_natCast]
      congr 2
      · split_ifs <;> simp [hu, mul_assoc]
      · split_ifs <;> simp [hu, mul_neg, mul_assoc]
    · split_ifs <;> simp [map_div₀, map_mul, map_pow, map_natCast, map_ofNat]

private lemma dft_single_apply (M : ℕ) [NeZero M] (b k : ZMod M) :
    ZMod.dft (Pi.single (M := fun _ ↦ ℂ) b 1) k = ZMod.stdAddChar (-(b * k)) := by
  rw [ZMod.dft_apply]
  refine (Finset.sum_eq_single b (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
    (fun h ↦ absurd (Finset.mem_univ b) h)).trans ?_
  simp [Pi.single_eq_same, smul_eq_mul, mul_comm]

private lemma weightedG2_single_row_zero_div (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (τ : ℍ) :
    EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ 0 / (2 * π * Complex.I) ^ 2 =
      if a 0 = 0 then
        -(1 / (2 * (M : ℂ))) *
          ∑ j : ZMod M, ZMod.stdAddChar (-(a 1 * j)) *
            (((Polynomial.bernoulli 2).eval ((j.val : ℚ) / M) : ℚ) : ℂ)
      else 0 := by
  have hpi : (2 * π * Complex.I) ^ 2 ≠ 0 := by simp [Real.pi_ne_zero]
  rw [EisensteinSeries.weightedG2Row_def]
  have hcomp (d : ℤ) : ((↑) : ℤ → ZMod M) ∘ ![0, d] = ![0, (d : ZMod M)] := by
    ext i; fin_cases i <;> simp
  by_cases ha0 : a 0 = 0
  · simp only [ha0, ↓reduceIte]
    have heq : (fun d : ℤ ↦ Pi.single (M := fun _ ↦ ℂ) a 1 (((↑) : ℤ → ZMod M) ∘ ![0, d]) *
        EisensteinSeries.eisSummand 2 ![0, d] τ) =
        fun d : ℤ ↦ Pi.single (M := fun _ ↦ ℂ) (a 1) 1 (d : ZMod M) *
          (d : ℂ) ^ (-((2 : ℕ) : ℤ)) := by
      ext d
      rw [hcomp, EisensteinSeries.eisSummand]
      simp only [Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add, Nat.cast_ofNat]
      by_cases hd : (d : ZMod M) = a 1
      · have hv : ![(0 : ZMod M), (d : ZMod M)] = a := by
          ext i; fin_cases i
          · exact ha0.symm
          · exact hd
        rw [hv, hd, Pi.single_eq_same, Pi.single_eq_same]
      · have hv : ![(0 : ZMod M), (d : ZMod M)] ≠ a := fun h ↦
          hd (by simpa using congrFun h 1)
        rw [Pi.single_eq_of_ne hv, Pi.single_eq_of_ne hd, zero_mul]
    rw [heq, (ZMod.hasSum_mul_zpow_neg_bernoulli (Pi.single (M := fun _ ↦ ℂ) (a 1) 1)
      (k := 2) le_rfl).tsum_eq]
    have hfac : (Nat.factorial 2 : ℂ) = 2 := by norm_num
    rw [hfac, show ∀ S : ℂ, (-((2 * π * Complex.I) ^ 2) / ((2 : ℂ) * (M : ℂ)) * S) /
        (2 * π * Complex.I) ^ 2 = -(1 / (2 * (M : ℂ))) * S from fun S ↦ by field_simp [hpi]]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dft_single_apply]
  · simp only [ha0, ↓reduceIte]
    have hterm : ∀ d : ℤ,
        Pi.single (M := fun _ ↦ ℂ) a 1 (((↑) : ℤ → ZMod M) ∘ ![0, d]) *
          EisensteinSeries.eisSummand 2 ![0, d] τ = 0 := fun d ↦ by
      rw [hcomp, Pi.single_eq_of_ne fun h ↦ ha0 (by simpa using (congrFun h 0).symm), zero_mul]
    rw [tsum_congr hterm, tsum_zero, zero_div]

private lemma weightedG2_single_row_pair_div (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M)
    (τ : ℍ) (c : ℕ+) :
    (EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (c : ℤ) +
        EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (-(c : ℤ))) /
        (2 * π * Complex.I) ^ 2 =
      ((M : ℂ) ^ 2)⁻¹ * ∑' m : ℕ+,
        weightedG2Term M a c m * Function.Periodic.qParam M (τ : ℂ) ^ ((c : ℕ) * (m : ℕ)) := by
  have hpi : (2 * π * Complex.I) ^ 2 ≠ 0 := by simp [Real.pi_ne_zero]
  set w : ℍ := ⟨(c : ℕ) * (τ : ℂ), by
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr c.pos) τ.2⟩
  have hw : (w : ℂ) = (c : ℕ) * (τ : ℂ) := rfl
  let f : ZMod M → ℂ := fun d ↦
    Pi.single (M := fun _ ↦ ℂ) a 1 ![((c : ℕ) : ZMod M), d] +
      Pi.single (M := fun _ ↦ ℂ) a 1 ![-((c : ℕ) : ZMod M), -d]
  have hcomp (x y : ℤ) : ((↑) : ℤ → ZMod M) ∘ ![x, y] = ![(x : ZMod M), (y : ZMod M)] := by
    ext i; fin_cases i <;> simp
  have hneg_term (d : ℤ) :
      Pi.single (M := fun _ ↦ ℂ) a 1 (((↑) : ℤ → ZMod M) ∘ ![-(c : ℤ), -d]) *
        EisensteinSeries.eisSummand 2 ![-(c : ℤ), -d] τ =
      Pi.single (M := fun _ ↦ ℂ) a 1 ![-((c : ℕ) : ZMod M), -(d : ZMod M)] *
        ((w : ℂ) + d) ^ (-((2 : ℕ) : ℤ)) := by
    simp only [hcomp, Int.cast_neg, Int.cast_natCast, EisensteinSeries.eisSummand,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hw, Nat.cast_ofNat]
    congr 1
    rw [show -((c : ℕ) : ℂ) * (τ : ℂ) + -(d : ℂ) = -(((c : ℕ) : ℂ) * (τ : ℂ) + d) by ring,
      _root_.zpow_neg, _root_.zpow_neg, zpow_ofNat, zpow_ofNat, neg_sq]
  have hpos_term (d : ℤ) :
      Pi.single (M := fun _ ↦ ℂ) a 1 (((↑) : ℤ → ZMod M) ∘ ![(c : ℤ), d]) *
        EisensteinSeries.eisSummand 2 ![(c : ℤ), d] τ =
      Pi.single (M := fun _ ↦ ℂ) a 1 ![((c : ℕ) : ZMod M), (d : ZMod M)] *
        ((w : ℂ) + d) ^ (-((2 : ℕ) : ℤ)) := by
    simp [hcomp, EisensteinSeries.eisSummand, hw]
  have hrow1 : EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (c : ℤ) =
      ∑' d : ℤ, Pi.single (M := fun _ ↦ ℂ) a 1 ![((c : ℕ) : ZMod M), (d : ZMod M)] *
        ((w : ℂ) + d) ^ (-((2 : ℕ) : ℤ)) := by
    rw [EisensteinSeries.weightedG2Row_def]; exact tsum_congr hpos_term
  have hrow2 : EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (-(c : ℤ)) =
      ∑' d : ℤ, Pi.single (M := fun _ ↦ ℂ) a 1 ![-((c : ℕ) : ZMod M), -(d : ZMod M)] *
        ((w : ℂ) + d) ^ (-((2 : ℕ) : ℤ)) := by
    rw [EisensteinSeries.weightedG2Row_def, ← (Equiv.neg ℤ).tsum_eq]
    exact tsum_congr fun d ↦ hneg_term d
  have hs1 := (EisensteinSeries.summable_weightedG2Row_terms (Pi.single a (1 : ℂ)) τ (c : ℤ)).congr
    hpos_term
  have hs2 := ((EisensteinSeries.summable_weightedG2Row_terms (Pi.single a (1 : ℂ)) τ
    (-(c : ℤ))).comp_injective neg_injective).congr fun d ↦ hneg_term d
  rw [hrow1, hrow2, ← hs1.tsum_add hs2,
    tsum_congr (fun d ↦ by simp only [f]; ring :
      ∀ d : ℤ, _ = f (d : ZMod M) * ((w : ℂ) + d) ^ (-((2 : ℕ) : ℤ))),
    EisensteinSeries.qExpansion_identity_zmod f (k := 2) le_rfl w]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hconst : (-2 * π * Complex.I) ^ 2 / (((2 - 1).factorial : ℂ) * (M : ℂ) ^ 2) /
      (2 * π * Complex.I) ^ 2 = ((M : ℂ) ^ 2)⁻¹ := by
    norm_num; field_simp [hpi, hM]
  rw [mul_div_right_comm, hconst]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hexp : Complex.exp (2 * π * Complex.I * (w : ℂ) / M) ^ (m : ℕ) =
      Function.Periodic.qParam M (τ : ℂ) ^ ((c : ℕ) * (m : ℕ)) := by
    rw [Function.Periodic.qParam, hw, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, show 2 - 1 = 1 by rfl, pow_one, weightedG2Term]
  congr 2
  rw [ZMod.dft_apply]
  have hsum_single (c₀ : ZMod M) (s : ZMod M) (hs : s * s = 1) :
      (∑ d : ZMod M, ZMod.stdAddChar (d * (m : ZMod M)) *
        Pi.single (M := fun _ ↦ ℂ) a 1 ![c₀, s * d]) =
      if c₀ = a 0 then ZMod.stdAddChar (s * (a 1 * (m : ZMod M))) else 0 := by
    by_cases hc : c₀ = a 0
    · simp only [hc, ↓reduceIte]
      refine (Finset.sum_eq_single (s * a 1) (fun d _ hd ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · have hne : ![a 0, s * d] ≠ a := fun h ↦ hd <| by
          have h1 : s * d = a 1 := by simpa using congrFun h 1
          calc d = (s * s) * d := by rw [hs, one_mul]
            _ = s * (s * d) := by ring
            _ = s * a 1 := by rw [h1]
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · have hv : ![a 0, s * (s * a 1)] = a := by
          ext i; fin_cases i
          · rfl
          · simp [← mul_assoc, hs]
        rw [hv, Pi.single_eq_same, mul_one, mul_assoc]
    · simp only [hc, ↓reduceIte]
      exact Finset.sum_eq_zero fun d _ ↦ by
        rw [Pi.single_eq_of_ne fun h ↦ hc (by simpa using congrFun h 0), mul_zero]
  have hsplit : (∑ d : ZMod M, ZMod.stdAddChar (-(d * -((m : ℕ) : ZMod M))) • f d) =
      (∑ d : ZMod M, ZMod.stdAddChar (d * (m : ZMod M)) *
        Pi.single (M := fun _ ↦ ℂ) a 1 ![((c : ℕ) : ZMod M), 1 * d]) +
      (∑ d : ZMod M, ZMod.stdAddChar (d * (m : ZMod M)) *
        Pi.single (M := fun _ ↦ ℂ) a 1 ![-((c : ℕ) : ZMod M), (-1) * d]) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [f, smul_eq_mul, mul_neg, neg_neg, one_mul, neg_one_mul, mul_add]
  rw [hsplit, hsum_single _ 1 (one_mul 1), hsum_single _ (-1 : ZMod M) (by ring)]
  simp only [one_mul, neg_one_mul]

private lemma summable_weightedG2_double (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (τ : ℍ) :
    Summable fun p : ℕ+ × ℕ+ ↦
      weightedG2Term M a p.1 p.2 *
        Function.Periodic.qParam M (τ : ℂ) ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
  set q := Function.Periodic.qParam M (τ : ℂ)
  have hr : ‖‖q‖‖ < 1 := by simpa [q] using UpperHalfPlane.norm_qParam_lt_one M τ
  have hdom : Summable fun p : ℕ+ × ℕ+ ↦
      (2 : ℝ) * ((p.2 : ℝ) * ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
    simpa [pow_one] using (summable_prod_mul_pow 1 hr).mul_left 2
  refine Summable.of_norm_bounded hdom fun p ↦ ?_
  rw [weightedG2Term, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have hc1 : ‖(if ((p.1 : ℕ) : ZMod M) = a 0 then ZMod.stdAddChar (a 1 * (p.2 : ZMod M)) else 0) +
      (if -((p.1 : ℕ) : ZMod M) = a 0 then ZMod.stdAddChar (-(a 1 * (p.2 : ZMod M))) else 0)‖ ≤
      2 :=
    (norm_add_le _ _).trans (by
      calc _ ≤ (1 : ℝ) + 1 := add_le_add (by split_ifs <;> simp) (by split_ifs <;> simp)
        _ = 2 := by norm_num)
  have hnn : 0 ≤ (p.2 : ℝ) * ‖q‖ ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by positivity
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc1 hnn

private lemma analyticAt_cuspFunction_weightedG2_single_div (M : ℕ) [NeZero M]
    (a : Fin 2 → ZMod M) :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction (M : ℝ) (fun τ : ℍ ↦
      EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (2 * π * Complex.I) ^ 2)) 0 := by
  have hMper : (M : ℝ) ∈ Subgroup.strictPeriods (Γ(M) : Subgroup (GL (Fin 2) ℝ)) := by simp
  have hf := ModularFormClass.analyticAt_cuspFunction_zero
    (((2 * π * Complex.I) ^ 2)⁻¹ • EisensteinSeries.weightedG2MF (Pi.single a (1 : ℂ)))
    (Nat.cast_pos.mpr (NeZero.pos M)) hMper
  refine hf.congr (.of_forall fun q ↦ ?_)
  congr 1
  ext τ
  simp [EisensteinSeries.coe_weightedG2MF, div_eq_inv_mul]

private lemma hasSum_G2_multiples (M : ℕ) [NeZero M] (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then 0 else if M ∣ n then
        (2 / (M : ℂ) ^ 2) * (ArithmeticFunction.sigma 1 (n / M) : ℂ) else 0) *
        Function.Periodic.qParam M (τ : ℂ) ^ n)
      ((2 / (M : ℂ) ^ 2) * ∑' k : ℕ+,
        (ArithmeticFunction.sigma 1 k : ℂ) *
          Function.Periodic.qParam M (τ : ℂ) ^ (M * (k : ℕ))) := by
  set q := Function.Periodic.qParam M (τ : ℂ)
  have hG2_summable : Summable fun k : ℕ+ ↦
      (ArithmeticFunction.sigma 1 k : ℂ) * q ^ (M * (k : ℕ)) := by
    have hr : ‖‖Function.Periodic.qParam 1 (τ : ℂ)‖‖ < 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one 1 τ
    refine Summable.of_norm_bounded
      ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).comp_injective PNat.coe_injective)
      fun k ↦ ?_
    have hq1 : q ^ M = Function.Periodic.qParam 1 (τ : ℂ) := by
      simpa [q] using TauCeti.Periodic.qParam_nat_mul_pow (NeZero.ne M) (h := 1) (z := (τ : ℂ))
    rw [pow_mul, hq1, norm_mul, norm_pow, Complex.norm_natCast]
    have hsig : (ArithmeticFunction.sigma 1 (k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (show ArithmeticFunction.sigma 1 (k : ℕ) ≤ (k : ℕ) ^ 2 by
        rw [ArithmeticFunction.sigma_apply]
        calc ∑ d ∈ (k : ℕ).divisors, d ^ 1
            ≤ ∑ _d ∈ (k : ℕ).divisors, (k : ℕ) := Finset.sum_le_sum fun d hd ↦ by
              simpa using Nat.le_of_dvd k.pos (Nat.dvd_of_mem_divisors hd)
          _ = (k : ℕ).divisors.card * (k : ℕ) := by simp
          _ ≤ (k : ℕ) * (k : ℕ) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self _)
          _ = (k : ℕ) ^ 2 := (sq _).symm)
    dsimp only [Function.comp_apply]
    gcongr
  have hinj : Function.Injective (fun k : ℕ+ ↦ M * (k : ℕ)) := fun a b hab ↦
    PNat.eq (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) hab)
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp ?_
  · by_cases hn0 : n = 0
    · simp [hn0]
    · by_cases hMn : M ∣ n
      · obtain ⟨k, rfl⟩ := hMn
        exact absurd ⟨⟨k, Nat.pos_of_ne_zero fun hk0 ↦ hn0 (by simp [hk0])⟩, rfl⟩ hn
      · simp [hn0, hMn]
  · refine (hG2_summable.hasSum.mul_left (2 / (M : ℂ) ^ 2)).congr_fun fun k ↦ ?_
    have hne : M * (k : ℕ) ≠ 0 := mul_ne_zero (NeZero.ne M) k.ne_zero
    simp [hne, dvd_mul_right, Nat.mul_div_cancel_left _ (NeZero.pos M), mul_assoc]

private lemma hasSum_weightedG2_double_grouped (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then 0 else ((M : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ n.divisorsAntidiagonal, weightedG2Term M a x.1 x.2) *
        Function.Periodic.qParam M (τ : ℂ) ^ n)
      (((M : ℂ) ^ 2)⁻¹ * ∑' p : ℕ+ × ℕ+,
          weightedG2Term M a p.1 p.2 *
            Function.Periodic.qParam M (τ : ℂ) ^ ((p.1 : ℕ) * (p.2 : ℕ))) := by
  let T : ℕ → ℕ → ℂ := fun c m ↦
    weightedG2Term M a c m * Function.Periodic.qParam M (τ : ℂ) ^ (c * m)
  have H : HasSum (fun n : ℕ+ ↦ ((M : ℂ) ^ 2)⁻¹ * ∑ x ∈ (n : ℕ).divisorsAntidiagonal, T x.1 x.2)
      (((M : ℂ) ^ 2)⁻¹ * ∑' p : ℕ+ × ℕ+, T p.1 p.2) :=
    ((summable_weightedG2_double M a τ).hasSum.sum_divisorsAntidiagonal).mul_left ((M : ℂ) ^ 2)⁻¹
  have hgroup (n : ℕ+) :
      ((M : ℂ) ^ 2)⁻¹ * ∑ x ∈ (n : ℕ).divisorsAntidiagonal, T x.1 x.2 =
      (((M : ℂ) ^ 2)⁻¹ * ∑ x ∈ (n : ℕ).divisorsAntidiagonal, weightedG2Term M a x.1 x.2) *
        Function.Periodic.qParam M (τ : ℂ) ^ (n : ℕ) := by
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x hx ↦ by simp only [T, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  refine (PNat.coe_injective.hasSum_iff fun n hn ↦ ?_).mp
    ((H.congr_fun fun n ↦ (hgroup n).symm).congr_fun fun n ↦ by
      simp only [Function.comp_apply, PNat.ne_zero, ↓reduceIte])
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact absurd ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩ hn

private lemma weightedG2_single_div_eq_sub (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (τ : ℍ) :
    EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (2 * π * Complex.I) ^ 2 =
      (EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ 0 / (2 * π * Complex.I) ^ 2 +
        1 / (12 * (M : ℂ) ^ 2)) +
      ((M : ℂ) ^ 2)⁻¹ * (∑' p : ℕ+ × ℕ+,
          weightedG2Term M a p.1 p.2 *
            Function.Periodic.qParam M (τ : ℂ) ^ ((p.1 : ℕ) * (p.2 : ℕ))) -
      (2 / (M : ℂ) ^ 2) * ∑' k : ℕ+,
        (ArithmeticFunction.sigma 1 k : ℂ) *
          Function.Periodic.qParam M (τ : ℂ) ^ (M * (k : ℕ)) := by
  have htsum := EisensteinSeries.tsum_weightedG2Row (Pi.single a (1 : ℂ)) τ
  have hsum1 : ∑ b : Fin 2 → ZMod M, Pi.single (M := fun _ ↦ ℂ) a 1 b = 1 := by simp
  rw [hsum1, mul_one] at htsum
  have hG2div : EisensteinSeries.G2 τ / (2 * π * Complex.I) ^ 2 =
      -(1 / 12 : ℂ) + 2 * ∑' k : ℕ+,
        (ArithmeticFunction.sigma 1 k : ℂ) *
          Function.Periodic.qParam M (τ : ℂ) ^ (M * (k : ℕ)) := by
    rw [EisensteinSeries.G2_eq_tsum_cexp, riemannZeta_two]
    have hqM : Function.Periodic.qParam M (τ : ℂ) ^ M =
        Complex.exp (2 * π * Complex.I * (τ : ℂ)) := by
      simpa [Function.Periodic.qParam] using
        TauCeti.Periodic.qParam_nat_mul_pow (NeZero.ne M) (h := 1) (z := (τ : ℂ))
    simp_rw [show ∀ k : ℕ+, Complex.exp (2 * π * Complex.I * (τ : ℂ)) ^ (k : ℕ) =
      Function.Periodic.qParam M (τ : ℂ) ^ (M * (k : ℕ)) from fun k ↦ by rw [pow_mul, hqM]]
    rw [show (2 * π * Complex.I) ^ 2 = -4 * π ^ 2 by rw [mul_pow, Complex.I_sq]; ring]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hπ]; ring
  have hrows := EisensteinSeries.summable_weightedG2Row (Pi.single a (1 : ℂ)) τ
  have hpos : Summable fun c : ℕ+ ↦
      EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (c : ℤ) :=
    hrows.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
  have hneg : Summable fun c : ℕ+ ↦
      EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ (-(c : ℤ)) :=
    hrows.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
  have hdiv_tsum : (∑' c : ℤ, EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ c) /
      (2 * π * Complex.I) ^ 2 =
      EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ 0 / (2 * π * Complex.I) ^ 2 +
        ((M : ℂ) ^ 2)⁻¹ * ∑' p : ℕ+ × ℕ+,
          weightedG2Term M a p.1 p.2 *
            Function.Periodic.qParam M (τ : ℂ) ^ ((p.1 : ℕ) * (p.2 : ℕ)) := by
    rw [tsum_int_eq_zero_add_tsum_pnat hrows, add_assoc, ← hpos.tsum_add hneg, add_div,
      ← tsum_div_const, (summable_weightedG2_double M a τ).tsum_prod, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun c ↦ weightedG2_single_row_pair_div M a τ c
  have hsub : EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ =
      (∑' c, EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ c) -
        ((M : ℂ) ^ 2)⁻¹ * EisensteinSeries.G2 τ := eq_sub_of_add_eq htsum.symm
  rw [hsub, sub_div, mul_div_assoc, hdiv_tsum, hG2div]
  ring

private lemma qExpansion_weightedG2_single_div (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (n : ℕ) :
    (qExpansion M (fun τ : ℍ ↦
        EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (2 * π * Complex.I) ^ 2)).coeff n =
      weightedG2Coeff M a n := by
  have hhas : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ weightedG2Coeff M a m • Function.Periodic.qParam M (τ : ℂ) ^ m)
        (EisensteinSeries.weightedG2 (Pi.single a (1 : ℂ)) τ / (2 * π * Complex.I) ^ 2) := by
    intro τ
    let c₀ : ℂ := EisensteinSeries.weightedG2Row (Pi.single a (1 : ℂ)) τ 0 /
        (2 * π * Complex.I) ^ 2 + 1 / (12 * (M : ℂ) ^ 2)
    have hcomb := ((hasSum_ite_eq 0 c₀).add
      (hasSum_weightedG2_double_grouped M a τ)).sub (hasSum_G2_multiples M τ)
    rw [weightedG2_single_div_eq_sub M a τ]
    refine hcomb.congr_fun fun m ↦ ?_
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, pow_zero, mul_one, add_zero, sub_zero, smul_eq_mul, c₀,
        weightedG2_single_row_zero_div M a τ, weightedG2Coeff_zero]
    · simp only [hm, ↓reduceIte, zero_add, smul_eq_mul, weightedG2Coeff_of_ne_zero M a hm, sub_mul]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique (Nat.cast_pos.mpr (NeZero.pos M))
    (analyticAt_cuspFunction_weightedG2_single_div M a) hhas n).symm

/-- Coefficientwise `Aut(ℂ/ℚ)`-action commutes with Laurent series ramification `expand`. -/
theorem mapRingHom_expand (σ : ℂ ≃ₐ[ℚ] ℂ) (d : ℕ+) (s : LaurentSeries ℂ) :
    HahnSeries.mapRingHom σ.toRingHom (LaurentSeries.expand ℂ d s) =
      LaurentSeries.expand ℂ d (HahnSeries.mapRingHom σ.toRingHom s) := by
  ext n
  rw [HahnSeries.coeff_mapRingHom]
  by_cases hd : ((d : ℕ) : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    simp only [LaurentSeries.coeff_expand_mul, HahnSeries.coeff_mapRingHom]
  · rw [LaurentSeries.coeff_expand_of_not_dvd d s hd,
      LaurentSeries.coeff_expand_of_not_dvd d _ hd, map_zero]

/-- The cusp function of `E₄ E₆ / Δ` at any strict period of `SL₂(ℤ)` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_E4E6_div_delta {h : ℝ} (hh : 0 < h)
    (hper : h ∈ Subgroup.strictPeriods (𝒮ℒ)) :
    _root_.MeromorphicAt (UpperHalfPlane.cuspFunction h (fun τ : ℍ ↦
      ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ)) 0 := by
  have h1 : (fun τ : ℍ ↦
      ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) =
      ((⇑ModularForm.E₄ * ⇑ModularForm.E₆) / ⇑CuspForm.discriminant) := by
    ext τ; simp [CuspForm.coe_discriminant]
  rw [h1]
  exact UpperHalfPlane.meromorphicAt_cuspFunction_div
    (UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ hh hper).meromorphicAt
      (ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ hh hper).meromorphicAt)
    (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hh hper).meromorphicAt

/-- The Laurent `q`-expansion of `E₄ E₆ / Δ` at width `M` has rational coefficients, hence is
fixed by every `σ : ℂ ≃ₐ[ℚ] ℂ`. -/
theorem mapRingHom_laurentQExpansion_E4E6_div_delta (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    HahnSeries.mapRingHom σ.toRingHom
        (UpperHalfPlane.laurentQExpansion (M : ℝ)
          (fun τ : ℍ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ)) =
      UpperHalfPlane.laurentQExpansion (M : ℝ)
        (fun τ : ℍ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) := by
  have hE4_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hE6_an := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL
  have hΔ_an := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  have hper1 : Function.Periodic ((fun τ : ℍ ↦
      ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) ∘
      UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      have h12 := SlashInvariantForm.vAdd_apply_of_mem_strictPeriods CuspForm.discriminant τ
        one_mem_strictPeriods_SL
      rw [CuspForm.coe_discriminant] at h12
      rw [SlashInvariantForm.vAdd_apply_of_mem_strictPeriods ModularForm.E₄ τ
          one_mem_strictPeriods_SL,
        SlashInvariantForm.vAdd_apply_of_mem_strictPeriods ModularForm.E₆ τ
          one_mem_strictPeriods_SL, h12]
  let dM : ℕ+ := ⟨M, NeZero.pos M⟩
  have hexp := UpperHalfPlane.laurentQExpansion_pnat_mul (h := 1) hper1
    (meromorphicAt_cuspFunction_E4E6_div_delta one_pos one_mem_strictPeriods_SL) dM
  simp only [dM, PNat.mk_coe, mul_one] at hexp
  rw [hexp, mapRingHom_expand σ dM]
  congr 1
  have h1 : (fun τ : ℍ ↦
      ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) =
      ((⇑ModularForm.E₄ * ⇑ModularForm.E₆) / ⇑CuspForm.discriminant) := by
    ext τ; simp [CuspForm.coe_discriminant]
  rw [h1, UpperHalfPlane.laurentQExpansion_div
      (UpperHalfPlane.meromorphicAt_cuspFunction_mul hE4_an.meromorphicAt hE6_an.meromorphicAt)
      hΔ_an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_mul hE4_an.meromorphicAt hE6_an.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hE4_an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hE6_an,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ_an, map_div₀, map_mul]
  have hfix : ∀ (P : PowerSeries ℂ), (∀ n, ∃ m : ℤ, P.coeff n = m) →
      HahnSeries.mapRingHom σ.toRingHom (P : LaurentSeries ℂ) = (P : LaurentSeries ℂ) := by
    intro P hP; ext k
    rw [HahnSeries.coeff_mapRingHom, PowerSeries.coeff_coe]
    cases k with
    | ofNat n =>
      obtain ⟨m, hm⟩ := hP n
      simp [Int.ofNat_eq_natCast, not_lt.mpr (Nat.cast_nonneg n), hm]
    | negSucc n => simp
  rw [hfix _ TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast,
    hfix _ (fun n ↦ by
      rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]; exact ⟨_, rfl⟩),
    hfix _ (fun n ↦ by
      rw [CuspForm.coe_discriminant]
      exact TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n)]

private lemma laurentQExpansion_frickeMeromorphicFunction_map (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    {u : (ZMod M)ˣ} (hu : ∀ x : ZMod M, σ (ZMod.stdAddChar x) = ZMod.stdAddChar ((u : ZMod M) * x))
    (a : Fin 2 → ZMod M) :
    HahnSeries.mapRingHom σ.toRingHom
        (laurentQExpansion (cuspDatumInftyGamma M) (frickeMeromorphicFunction a)) =
      laurentQExpansion (cuspDatumInftyGamma M)
        (frickeMeromorphicFunction (a ᵥ* ![![1, 0], ![0, (u : ZMod M)]])) := by
  have hMper : (M : ℝ) ∈ Subgroup.strictPeriods (𝒮ℒ) := by
    simpa [nsmul_eq_mul] using
      AddSubgroup.nsmul_mem (Subgroup.strictPeriods (𝒮ℒ)) one_mem_strictPeriods_SL M
  have hfricke (b : Fin 2 → ZMod M) :
      laurentQExpansion (cuspDatumInftyGamma M) (frickeMeromorphicFunction b) =
        UpperHalfPlane.laurentQExpansion (M : ℝ)
          (fun τ : ℍ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) *
        UpperHalfPlane.laurentQExpansion (M : ℝ)
          (fun τ : ℍ ↦ EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ /
            (2 * π * Complex.I) ^ 2) := by
    rw [laurentQExpansion_apply]
    simp only [cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling, inv_one, one_smul,
      finitePart_frickeMeromorphicFunction_ofQuotient_mk]
    rw [show frickeFunction b =
        (fun τ : ℍ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / _root_.ModularForm.discriminant τ) *
        (fun τ : ℍ ↦ EisensteinSeries.weightedG2 (Pi.single b (1 : ℂ)) τ /
          (2 * π * Complex.I) ^ 2) by ext τ; simp only [frickeFunction_def, Pi.mul_apply]; ring]
    exact UpperHalfPlane.laurentQExpansion_mul
      (meromorphicAt_cuspFunction_E4E6_div_delta (Nat.cast_pos.mpr (NeZero.pos M)) hMper)
      (analyticAt_cuspFunction_weightedG2_single_div M b).meromorphicAt
  rw [hfricke a, hfricke _, map_mul, mapRingHom_laurentQExpansion_E4E6_div_delta M σ]
  congr 1
  rw [UpperHalfPlane.laurentQExpansion_of_analyticAt
      (analyticAt_cuspFunction_weightedG2_single_div M a),
    UpperHalfPlane.laurentQExpansion_of_analyticAt
      (analyticAt_cuspFunction_weightedG2_single_div M _)]
  ext k
  rw [HahnSeries.coeff_mapRingHom, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, not_lt_of_ge, ↓reduceIte, Int.natAbs_natCast,
      qExpansion_weightedG2_single_div M a n, qExpansion_weightedG2_single_div M _ n]
    exact map_weightedG2Coeff M σ hu a n
  | negSucc n => simp

private lemma mapRingHom_laurentQExpansion_jPullback (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    HahnSeries.mapRingHom σ.toRingHom
        (laurentQExpansion (cuspDatumInftyGamma M) (jPullback M)) =
      laurentQExpansion (cuspDatumInftyGamma M) (jPullback M) := by
  have hrat : ∀ n : ℤ, (laurentQExpansion (cuspDatumInftyGamma M) (jPullback M)).coeff n ∈
      (⊥ : Subfield ℂ) :=
    (mem_coeffSubfield _).mp <| (compactifiedQuotientComap_mem_coeffSubfield_iff _ (by simp)).mpr
      (ModularGroup.jMeromorphicFunction_mem_coeffSubfield ⊥)
  have hbot : (⊥ : Subfield ℂ) = (algebraMap ℚ ℂ).fieldRange :=
    le_antisymm bot_le (by
      rintro _ ⟨q, rfl⟩
      change (q : ℂ) ∈ (⊥ : Subfield ℂ)
      rw [Rat.cast_def]
      exact div_mem (intCast_mem _ q.num) (natCast_mem _ q.den))
  ext n
  rw [HahnSeries.coeff_mapRingHom]
  have hn := hrat n
  rw [hbot, RingHom.mem_fieldRange] at hn
  obtain ⟨q, hq⟩ := hn
  rw [← hq]
  exact σ.commutes q

private theorem mapRingHom_laurentQExpansion_mem_range (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    (F : MeroMod M) :
    HahnSeries.mapRingHom σ.toRingHom (laurentQExpansion (cuspDatumInftyGamma M) F) ∈
      Set.range (laurentQExpansion (cuspDatumInftyGamma M)) := by
  obtain ⟨u, hu⟩ := exists_unit_map_stdAddChar M σ
  let E : IntermediateField ℂ (MeroMod M) :=
    { carrier := {F | HahnSeries.mapRingHom σ.toRingHom
        (laurentQExpansion (cuspDatumInftyGamma M) F) ∈
        Set.range (laurentQExpansion (cuspDatumInftyGamma M))}
      mul_mem' := by rintro F G ⟨F', hF'⟩ ⟨G', hG'⟩; exact ⟨F' * G', by simp [map_mul, hF', hG']⟩
      add_mem' := by rintro F G ⟨F', hF'⟩ ⟨G', hG'⟩; exact ⟨F' + G', by simp [map_add, hF', hG']⟩
      inv_mem' := by rintro F ⟨F', hF'⟩; exact ⟨F'⁻¹, by simp [map_inv₀, hF']⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ (MeroMod M) (σ c), by
        ext n
        simp only [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.coeff_mapRingHom,
          HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs <;> simp⟩ }
  have hle : IntermediateField.adjoin ℂ (insert (jPullback M)
      (frickeMeromorphicFunction '' {a : Fin 2 → ZMod M | a ≠ 0})) ≤ E := by
    rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨⟨jPullback M, (mapRingHom_laurentQExpansion_jPullback M σ).symm⟩, ?_⟩
    rintro _ ⟨a, _, rfl⟩
    exact ⟨frickeMeromorphicFunction (a ᵥ* ![![1, 0], ![0, (u : ZMod M)]]),
      (laurentQExpansion_frickeMeromorphicFunction_map M σ hu a).symm⟩
  rw [adjoin_insert_image_frickeMeromorphicFunction_eq_top, top_le_iff] at hle
  have hmem : F ∈ E := hle.symm ▸ IntermediateField.mem_top
  exact hmem

/-- The ring automorphism of `MeroMod M` induced by applying `σ : ℂ ≃ₐ[ℚ] ℂ` coefficientwise to
Laurent `q`-expansions at `i∞`. -/
noncomputable def autModularFunctionField (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    MeroMod M ≃+* MeroMod M where
  toFun F := (mapRingHom_laurentQExpansion_mem_range M σ F).choose
  invFun F := (mapRingHom_laurentQExpansion_mem_range M σ.symm F).choose
  left_inv F := laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [(mapRingHom_laurentQExpansion_mem_range M σ.symm _).choose_spec,
      (mapRingHom_laurentQExpansion_mem_range M σ F).choose_spec]
    ext n; simp
  right_inv F := laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [(mapRingHom_laurentQExpansion_mem_range M σ _).choose_spec,
      (mapRingHom_laurentQExpansion_mem_range M σ.symm F).choose_spec]
    ext n; simp
  map_mul' F G := laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [(mapRingHom_laurentQExpansion_mem_range M σ (F * G)).choose_spec, map_mul, map_mul, map_mul,
      (mapRingHom_laurentQExpansion_mem_range M σ F).choose_spec,
      (mapRingHom_laurentQExpansion_mem_range M σ G).choose_spec]
  map_add' F G := laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [(mapRingHom_laurentQExpansion_mem_range M σ (F + G)).choose_spec, map_add, map_add, map_add,
      (mapRingHom_laurentQExpansion_mem_range M σ F).choose_spec,
      (mapRingHom_laurentQExpansion_mem_range M σ G).choose_spec]

/-- `autModularFunctionField M σ` acts coefficientwise by `σ` on Laurent `q`-expansions at `i∞`. -/
theorem laurentQExpansion_autModularFunctionField (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    (F : MeroMod M) :
    laurentQExpansion (cuspDatumInftyGamma M) (autModularFunctionField M σ F) =
      HahnSeries.mapRingHom σ.toRingHom (laurentQExpansion (cuspDatumInftyGamma M) F) :=
  (mapRingHom_laurentQExpansion_mem_range M σ F).choose_spec

/-- On constant functions, `autModularFunctionField M σ` acts by `σ`. -/
@[simp] theorem autModularFunctionField_algebraMap (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) (c : ℂ) :
    autModularFunctionField M σ (algebraMap ℂ (MeroMod M) c) =
      algebraMap ℂ (MeroMod M) (σ c) :=
  laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [laurentQExpansion_autModularFunctionField]
    ext n
    simp only [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.coeff_mapRingHom,
      HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp

/-- `autModularFunctionField M σ` fixes the pullback `jPullback M` of the `j`-invariant. -/
theorem autModularFunctionField_jPullback (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ) :
    autModularFunctionField M σ (jPullback M) = jPullback M :=
  laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
    rw [laurentQExpansion_autModularFunctionField, mapRingHom_laurentQExpansion_jPullback]

/-- Conjugation of `SL₂(ℤ/Mℤ)` by the diagonal matrix `diag(1, u)`. -/
@[expose] def conjDiagSL (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) : SL(2, ZMod M) :=
  ⟨!![g 0 0, (u : ZMod M) * g 0 1; ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * g 1 0, g 1 1], by
    rw [Matrix.det_fin_two]
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h := g.det_coe
      rwa [Matrix.det_fin_two] at h
    have hu : (u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linear_combination hd - (g 0 1 * g 1 0) * hu⟩

/-- The `(0, 0)`-entry of `conjDiagSL M u g` equals `g 0 0`. -/
@[simp] theorem conjDiagSL_apply_00 (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) :
    (conjDiagSL M u g : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 0 = g 0 0 := rfl

/-- The `(0, 1)`-entry of `conjDiagSL M u g` equals `u * g 0 1`. -/
@[simp] theorem conjDiagSL_apply_01 (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) :
    (conjDiagSL M u g : Matrix (Fin 2) (Fin 2) (ZMod M)) 0 1 = (u : ZMod M) * g 0 1 := rfl

/-- The `(1, 0)`-entry of `conjDiagSL M u g` equals `u⁻¹ * g 1 0`. -/
@[simp] theorem conjDiagSL_apply_10 (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) :
    (conjDiagSL M u g : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 0 =
      ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * g 1 0 := rfl

/-- The `(1, 1)`-entry of `conjDiagSL M u g` equals `g 1 1`. -/
@[simp] theorem conjDiagSL_apply_11 (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) :
    (conjDiagSL M u g : Matrix (Fin 2) (Fin 2) (ZMod M)) 1 1 = g 1 1 := rfl

/-- Conjugating by `u` undoes conjugation by `u⁻¹`. -/
@[simp] theorem conjDiagSL_inv_self (M : ℕ) (u : (ZMod M)ˣ) (g : SL(2, ZMod M)) :
    conjDiagSL M u (conjDiagSL M u⁻¹ g) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjDiagSL, ← mul_assoc, ← Units.val_mul]

/-- **Shimura reciprocity equivariance**: `autModularFunctionField M σ` conjugates the
`SL₂(ℤ/Mℤ)` deck action on `MeroMod M` by `conjDiagSL M u`. -/
theorem autModularFunctionField_modularFunctionActionZMod (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    {u : (ZMod M)ˣ} (hu : ∀ x : ZMod M, σ (ZMod.stdAddChar x) = ZMod.stdAddChar ((u : ZMod M) * x))
    (g : SL(2, ZMod M)) (F : MeroMod M) :
    autModularFunctionField M σ (unop (modularFunctionActionZMod M g) F) =
      unop (modularFunctionActionZMod M (conjDiagSL M u g)) (autModularFunctionField M σ F) := by
  let E : IntermediateField ℂ (MeroMod M) :=
    { carrier := {F | autModularFunctionField M σ (unop (modularFunctionActionZMod M g) F) =
        unop (modularFunctionActionZMod M (conjDiagSL M u g)) (autModularFunctionField M σ F)}
      mul_mem' := fun {F₁ F₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [map_mul, map_mul, map_mul, map_mul, h₁, h₂]
      add_mem' := fun {F₁ F₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
      inv_mem' := fun {F₁} h₁ ↦ by
        simp only [Set.mem_ofPred_eq] at h₁ ⊢
        rw [map_inv₀, map_inv₀, map_inv₀, map_inv₀, h₁]
      algebraMap_mem' := fun c ↦ by
        simp [Set.mem_ofPred_eq, AlgEquiv.commutes, autModularFunctionField_algebraMap] }
  have hle : IntermediateField.adjoin ℂ (insert (jPullback M)
      (frickeMeromorphicFunction '' {a : Fin 2 → ZMod M | a ≠ 0})) ≤ E := by
    rw [IntermediateField.adjoin_le_iff, Set.insert_subset_iff]
    refine ⟨?_, ?_⟩
    · change autModularFunctionField M σ (unop (modularFunctionActionZMod M g) (jPullback M)) = _
      rw [unop_modularFunctionActionZMod_compactifiedQuotientComap,
        autModularFunctionField_jPullback, unop_modularFunctionActionZMod_compactifiedQuotientComap]
    · rintro _ ⟨a, _, rfl⟩
      change autModularFunctionField M σ
          (unop (modularFunctionActionZMod M g) (frickeMeromorphicFunction a)) = _
      rw [unop_modularFunctionActionZMod_frickeMeromorphicFunction]
      have hmap (b : Fin 2 → ZMod M) :
          autModularFunctionField M σ (frickeMeromorphicFunction b) =
            frickeMeromorphicFunction (b ᵥ* ![![1, 0], ![0, (u : ZMod M)]]) :=
        laurentQExpansion_injective (cuspDatumInftyGamma M) <| by
          rw [laurentQExpansion_autModularFunctionField,
            laurentQExpansion_frickeMeromorphicFunction_map M σ hu b]
      rw [hmap, hmap, unop_modularFunctionActionZMod_frickeMeromorphicFunction]
      congr 1
      have hu' : (u : ZMod M) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      ext i; fin_cases i
      · simp [vecMul, dotProduct, Fin.sum_univ_two, conjDiagSL]
        linear_combination (a 1 * g 1 0) * hu'.symm
      · simp [vecMul, dotProduct, Fin.sum_univ_two, conjDiagSL]; ring
  rw [adjoin_insert_image_frickeMeromorphicFunction_eq_top, top_le_iff] at hle
  have hmem : F ∈ E := hle.symm ▸ IntermediateField.mem_top
  exact hmem

/-- Near every point `τ ∈ ℍ`, the Eisenstein series `E₄` and `E₆` are eventually nonzero on a
punctured neighborhood of `τ`. -/
theorem eventually_E4_E6_ne_zero (τ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im ∧
      ModularForm.E₄ (UpperHalfPlane.ofComplex z) ≠ 0 ∧
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ≠ 0 := by
  have hE4_ne : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h0 ↦
    one_ne_zero <| tendsto_nhds_unique (EisensteinSeries.tendsto_E_atImInfty (k := 4))
      (by rw [h0]; exact tendsto_const_nhds)
  have hE6_ne : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h0 ↦
    one_ne_zero <| tendsto_nhds_unique (EisensteinSeries.tendsto_E_atImInfty (k := 6))
      (by rw [h0]; exact tendsto_const_nhds)
  have hna4 := UpperHalfPlane.not_accPt_zeros_comp_ofComplex (ModularForm.holo' ModularForm.E₄)
    hE4_ne τ.2
  have hna6 := UpperHalfPlane.not_accPt_zeros_comp_ofComplex (ModularForm.holo' ModularForm.E₆)
    hE6_ne τ.2
  have hdisj (f : ℍ → ℂ) (hna : ¬AccPt (τ : ℂ) (Filter.principal {z : ℂ | 0 < z.im ∧
      (f ∘ UpperHalfPlane.ofComplex) z = 0})) :
      ∀ᶠ z in 𝓝[≠] (τ : ℂ), ¬(0 < z.im ∧ (f ∘ UpperHalfPlane.ofComplex) z = 0) := by
    have hbot : 𝓝[{z : ℂ | 0 < z.im ∧ (f ∘ UpperHalfPlane.ofComplex) z = 0} \ {(τ : ℂ)}] (τ : ℂ) =
        ⊥ := by
      by_contra hne
      let _ : Filter.NeBot (𝓝[{z : ℂ | 0 < z.im ∧
          (f ∘ UpperHalfPlane.ofComplex) z = 0} \ {(τ : ℂ)}] (τ : ℂ)) := ⟨hne⟩
      exact hna (accPt_principal_iff_nhdsWithin.mpr inferInstance)
    have hinf : Disjoint (𝓝[≠] (τ : ℂ))
        (Filter.principal {z : ℂ | 0 < z.im ∧ (f ∘ UpperHalfPlane.ofComplex) z = 0}) := by
      rw [disjoint_iff, nhdsWithin, inf_assoc, Filter.inf_principal, Set.inter_comm]
      simpa [Set.sdiff_eq, nhdsWithin] using hbot
    exact Filter.disjoint_principal_right.mp hinf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.2),
    hdisj _ hna4, hdisj _ hna6] with z hz h4 h6
  exact ⟨hz, fun h ↦ h4 ⟨hz, h⟩, fun h ↦ h6 ⟨hz, h⟩⟩

/-- If a meromorphic function `A` on `X(M)` agrees with a holomorphic function `f : ℍ → ℂ` away
from the zeros of `E₄` and `E₆`, then `A (ofQuotient ⟦τ⟧) = ↑(f τ)` everywhere on `ℍ`. -/
theorem ofQuotient_eq_coe_of_dense {M : ℕ} {A : MeroMod M}
    {f : ℍ → ℂ} (hf : MDiff f)
    (heq : ∀ τ : ℍ, ModularForm.E₄ τ ≠ 0 → ModularForm.E₆ τ ≠ 0 →
      A (ofQuotient (Quotient.mk _ τ)) = ↑(f τ)) (τ : ℍ) :
    A (ofQuotient (Quotient.mk _ τ)) = ↑(f τ) := by
  have hofC : ContinuousAt UpperHalfPlane.ofComplex (τ : ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousAt_iff.mpr <|
      continuousAt_id.congr <| by
        filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.2] with z hz
        exact (congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)).symm
  have hmap_cont : ContinuousAt (fun z : ℂ ↦
      ofQuotient (Quotient.mk (MulAction.orbitRel ((CongruenceSubgroup.Gamma M).map sl2zToPSL2R) ℍ)
        (UpperHalfPlane.ofComplex z))) (τ : ℂ) :=
    (isOpenEmbedding_ofQuotient.continuous.comp continuous_quotient_mk').continuousAt.comp hofC
  have h1 : Tendsto (fun z : ℂ ↦
      A (ofQuotient (Quotient.mk _ (UpperHalfPlane.ofComplex z))))
      (𝓝[≠] (τ : ℂ)) (𝓝 (A (ofQuotient (Quotient.mk _ τ)))) := by
    have ht := ((A.continuous.continuousAt.comp hmap_cont).tendsto).mono_left
      (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using ht
  have h2 : Tendsto (fun z : ℂ ↦ ((f (UpperHalfPlane.ofComplex z) : ℂ) : OnePoint ℂ))
      (𝓝[≠] (τ : ℂ)) (𝓝 ↑(f τ)) := by
    have ht := ((OnePoint.continuous_coe.continuousAt.comp
      (UpperHalfPlane.analyticAt_comp_ofComplex hf τ.2).continuousAt).tendsto).mono_left
      (nhdsWithin_le_nhds (s := {(τ : ℂ)}ᶜ))
    simpa [Function.comp_def, UpperHalfPlane.ofComplex_apply] using ht
  exact tendsto_nhds_unique h1 (h2.congr' <|
    (eventually_E4_E6_ne_zero τ).mono fun z ⟨_, h4, h6⟩ ↦ (heq _ h4 h6).symm)

private noncomputable def jRatFuncToMero (M : ℕ) : RatFunc ℂ →ₐ[ℂ] MeroMod M :=
  (Subgroup.compactifiedQuotientComap
    (CongruenceSubgroup.Gamma M).map_sl2zToPSL2R_le_range_psl2zToPSL2R).comp
    ModularGroup.jRatFuncEquiv.toAlgHom

private lemma jRatFuncToMero_injective (M : ℕ) : Function.Injective (jRatFuncToMero M) :=
  (jRatFuncToMero M).toRingHom.injective

private lemma jRatFuncToMero_algebraMap (M : ℕ) (p : ℂ[X]) :
    jRatFuncToMero M (algebraMap ℂ[X] (RatFunc ℂ) p) = Polynomial.aeval (jPullback M) p := by
  rw [jRatFuncToMero, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    ModularGroup.jRatFuncEquiv_algebraMap, Polynomial.aeval_algHom_apply]

private noncomputable def ratFuncMap (σ : ℂ ≃ₐ[ℚ] ℂ) : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom σ.toRingHom) (fun p hp ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp
    exact fun h ↦ hp ((Polynomial.map_injective σ.toRingHom σ.injective)
      (by simpa [Polynomial.map_zero] using h)))

private lemma ratFuncMap_algebraMap (σ : ℂ ≃ₐ[ℚ] ℂ) (p : ℂ[X]) :
    ratFuncMap σ (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.map σ.toRingHom) := by
  have h : algebraMap ℂ[X] (RatFunc ℂ) p =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) 1 := by simp
  conv_lhs => rw [h]
  rw [ratFuncMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp

private lemma autModularFunctionField_jRatFuncToMero (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    (r : RatFunc ℂ) :
    autModularFunctionField M σ (jRatFuncToMero M r) = jRatFuncToMero M (ratFuncMap σ r) := by
  have hpoly (p : ℂ[X]) : autModularFunctionField M σ (Polynomial.aeval (jPullback M) p) =
      Polynomial.aeval (jPullback M) (p.map σ.toRingHom) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
        autModularFunctionField_algebraMap, autModularFunctionField_jPullback]
      rfl
  conv_lhs => rw [← RatFunc.num_div_denom r]
  conv_rhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, map_div₀, map_div₀, map_div₀, jRatFuncToMero_algebraMap, jRatFuncToMero_algebraMap,
    ratFuncMap_algebraMap, ratFuncMap_algebraMap, jRatFuncToMero_algebraMap,
    jRatFuncToMero_algebraMap, hpoly, hpoly]

private lemma galoisPoly_coeff_mem_fieldRange (M : ℕ) [NeZero M] (F : MeroMod M) (i : ℕ) :
    let _ : Fintype (modularFunctionActionZMod M).range.unop := Fintype.ofFinite _
    (∏ h : (modularFunctionActionZMod M).range.unop, (Polynomial.X - Polynomial.C (h.1 F))).coeff i
      ∈ (jRatFuncToMero M).fieldRange := by
  let G := (modularFunctionActionZMod M).range.unop
  let _ : Fintype G := Fintype.ofFinite _
  have hrange : (jRatFuncToMero M).fieldRange = IntermediateField.fixedField G := by
    rw [fixedField_unop_range_modularFunctionActionZMod]
    ext x
    simp only [jRatFuncToMero, AlgHom.mem_fieldRange, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr⟩, fun ⟨y, hy⟩ ↦ ⟨ModularGroup.jRatFuncEquiv.symm y, by simpa⟩⟩
  rw [hrange, IntermediateField.mem_fixedField_iff]
  intro g hg
  let gG : G := ⟨g, hg⟩
  have hmap : (∏ h : G, (Polynomial.X - Polynomial.C (h.1 F))).map g.toRingHom =
      ∏ h : G, (Polynomial.X - Polynomial.C (h.1 F)) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Fintype.prod_equiv (Equiv.mulLeft gG)
      (fun h : G ↦ Polynomial.X - Polynomial.C (g (h.1 F)))
      (fun h : G ↦ Polynomial.X - Polynomial.C (h.1 F)) fun _ ↦ rfl
  exact (Polynomial.coeff_map g.toRingHom i).symm.trans (congrArg (fun P ↦ P.coeff i) hmap)

private noncomputable def galoisPoly (M : ℕ) [NeZero M] (F : MeroMod M) : Polynomial (RatFunc ℂ) :=
  let _ : Fintype (modularFunctionActionZMod M).range.unop := Fintype.ofFinite _
  ∑ i ∈ Finset.range (Fintype.card (modularFunctionActionZMod M).range.unop + 1),
    Polynomial.monomial i (galoisPoly_coeff_mem_fieldRange M F i).choose

private lemma galoisPoly_map (M : ℕ) [NeZero M] (F : MeroMod M) :
    let _ : Fintype (modularFunctionActionZMod M).range.unop := Fintype.ofFinite _
    (galoisPoly M F).map (jRatFuncToMero M).toRingHom =
      ∏ h : (modularFunctionActionZMod M).range.unop, (Polynomial.X - Polynomial.C (h.1 F)) := by
  let G := (modularFunctionActionZMod M).range.unop
  let _ : Fintype G := Fintype.ofFinite _
  have hdeg : (∏ h : G, (Polynomial.X - Polynomial.C (h.1 F))).natDegree = Fintype.card G := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)
  change ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i =
    (∏ h : G, (Polynomial.X - Polynomial.C (h.1 F))).coeff i
  rw [Polynomial.coeff_map, galoisPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hi : i < Fintype.card G + 1
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Polynomial.coeff_monomial, hj])
      (fun h ↦ absurd (Finset.mem_range.mpr hi) h), Polynomial.coeff_monomial_same]
    exact (galoisPoly_coeff_mem_fieldRange M F i).choose_spec
  · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [Polynomial.coeff_monomial,
          ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hi))],
      map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)]

private lemma galoisPoly_autModularFunctionField (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    (F : MeroMod M) :
    galoisPoly M (autModularFunctionField M σ F) = (galoisPoly M F).map (ratFuncMap σ) := by
  let G := (modularFunctionActionZMod M).range.unop
  let _ : Fintype G := Fintype.ofFinite _
  obtain ⟨u, hu⟩ := exists_unit_map_stdAddChar M σ
  let liftG (h : G) : SL(2, ZMod M) := (Subgroup.mem_unop.mp h.2).choose
  have hlift (h : G) : unop (modularFunctionActionZMod M (liftG h)) = h.1 :=
    congrArg unop (Subgroup.mem_unop.mp h.2).choose_spec
  let act (h : G) : G := ⟨unop (modularFunctionActionZMod M (conjDiagSL M u (liftG h))),
    Subgroup.mem_unop.mpr ⟨_, rfl⟩⟩
  have hact_eq (h : G) (x : MeroMod M) :
      autModularFunctionField M σ (h.1 x) = (act h).1 (autModularFunctionField M σ x) := by
    rw [← hlift h]
    exact autModularFunctionField_modularFunctionActionZMod M σ hu (liftG h) x
  have hbij : Function.Bijective act :=
    (Fintype.bijective_iff_injective_and_card act).mpr ⟨fun h₁ h₂ heq ↦
      Subtype.ext <| AlgEquiv.ext fun x ↦ (autModularFunctionField M σ).injective <| by
        rw [hact_eq h₁ x, hact_eq h₂ x, heq], rfl⟩
  apply Polynomial.map_injective (jRatFuncToMero M).toRingHom (jRatFuncToMero_injective M)
  rw [galoisPoly_map, Polynomial.map_map]
  have hcomp : (jRatFuncToMero M).toRingHom.comp (ratFuncMap σ) =
      (autModularFunctionField M σ).toRingHom.comp (jRatFuncToMero M).toRingHom :=
    RingHom.ext fun r ↦ (autModularFunctionField_jRatFuncToMero M σ r).symm
  rw [hcomp, ← Polynomial.map_map, galoisPoly_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  refine (Fintype.prod_bijective act hbij
    (fun h : G ↦ Polynomial.X - Polynomial.C (autModularFunctionField M σ (h.1 F)))
    (fun h : G ↦ Polynomial.X - Polynomial.C (h.1 (autModularFunctionField M σ F)))
    fun h ↦ by rw [hact_eq h F]).symm

private lemma forall_ofQuotient_ne_infty_iff_galoisPoly_poly (M : ℕ) [NeZero M] (F : MeroMod M) :
    (∀ p, F (ofQuotient p) ≠ ∞) ↔
      ∀ i, ∃ q : ℂ[X], (galoisPoly M F).coeff i = algebraMap ℂ[X] (RatFunc ℂ) q := by
  classical
  let G := (modularFunctionActionZMod M).range.unop
  let _ : Fintype G := Fintype.ofFinite _
  constructor
  · intro hF i
    have hG_fin (h : G) (p) : (h.1 F) (ofQuotient p) ≠ ∞ := by
      obtain ⟨g, hg⟩ := Subgroup.mem_unop.mp h.2
      obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := M) g
      obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
      have hact : h.1 F = unop (modularFunctionAction M γ) F := by
        rw [← modularFunctionActionZMod_map, hg]; rfl
      rw [hact, modularFunctionAction_apply_ofQuotient]; exact hF _
    have hcoeff_fin (p) : (jRatFuncToMero M ((galoisPoly M F).coeff i)) (ofQuotient p) ≠ ∞ := by
      have hmap := congrArg (fun P ↦ P.coeff i) (galoisPoly_map M F)
      rw [Polynomial.coeff_map] at hmap
      change jRatFuncToMero M ((galoisPoly M F).coeff i) = _ at hmap
      rw [hmap]
      have hord : ∀ (s : Finset G) (k : ℕ), 0 ≤ MeromorphicFunction.order (ofQuotient p)
          ((∏ h ∈ s, (Polynomial.X - Polynomial.C (h.1 F))).coeff k) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro k; rw [Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> simp
        | insert a s ha ih =>
          intro k
          rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          refine le_trans (le_min ?_ ?_) ((MeromorphicFunction.order (ofQuotient p)).map_sub _ _)
          · cases k with
            | zero => simp
            | succ k => rw [Polynomial.coeff_X_mul]; exact ih k
          · rw [(MeromorphicFunction.order (ofQuotient p)).map_mul]
            exact add_nonneg (MeromorphicFunction.order_nonneg_iff.mpr (hG_fin a p)) (ih k)
      exact MeromorphicFunction.order_nonneg_iff.mp (hord Finset.univ i)
    set r := (galoisPoly M F).coeff i
    have hdeg0 : r.denom.natDegree = 0 := by
      by_contra hne
      obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root r.denom (fun h0 ↦ hne
        (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (by simp [h0])))
      have hz₀' : r.denom.eval z₀ = 0 := hz₀
      have hnum0 : r.num.eval z₀ ≠ 0 := fun h0 ↦ by
        obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
        have := congrArg (Polynomial.eval z₀) hab
        simp [h0, hz₀'] at this
      obtain ⟨x, hx⟩ := ModularGroup.jBiholomorph.surjective (z₀ : OnePoint ℂ)
      have hx' : ModularGroup.jSphere x = ↑z₀ := by
        simpa [ModularGroup.coe_jBiholomorph] using hx
      cases x with
      | ofCusp c =>
        exact OnePoint.coe_ne_infty z₀ (hx'.symm.trans (by simp))
      | ofQuotient q =>
        obtain ⟨τ, rfl⟩ := Quotient.exists_rep q
        have hjM : jPullback M (ofQuotient (Quotient.mk _ τ)) = ↑z₀ := by
          have hjτ : ModularForm.j τ = z₀ := by simpa using hx'
          simp [jPullback, hjτ]
        have hord_num : MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
            (Polynomial.aeval (jPullback M) r.num) = 0 :=
          MeromorphicFunction.order_eq_zero_iff.mpr
            ⟨by simp [MeromorphicFunction.aeval_apply_of_eq_coe hjM, hnum0],
             by simp [MeromorphicFunction.aeval_apply_of_eq_coe hjM]⟩
        have hord_den : 0 < MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
            (Polynomial.aeval (jPullback M) r.denom) := by
          rw [MeromorphicFunction.order_pos_iff,
            MeromorphicFunction.aeval_apply_of_eq_coe hjM r.denom, hz₀']
        have hmul := (MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))).map_mul
          (jRatFuncToMero M r) (Polynomial.aeval (jPullback M) r.denom)
        have heq : jRatFuncToMero M r * Polynomial.aeval (jPullback M) r.denom =
            Polynomial.aeval (jPullback M) r.num := by
          rw [← jRatFuncToMero_algebraMap, ← jRatFuncToMero_algebraMap, ← map_mul]
          congr 1
          conv_lhs => arg 1; rw [← RatFunc.num_div_denom r]
          exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
        rw [heq, hord_num] at hmul
        have hge := MeromorphicFunction.order_nonneg_iff.mpr (hcoeff_fin (Quotient.mk _ τ))
        have hpos : (0 : WithTop ℤ) < MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
            (jRatFuncToMero M r) + MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
            (Polynomial.aeval (jPullback M) r.denom) := by
          have h1 := add_le_add hge
            (le_refl (MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
              (Polynomial.aeval (jPullback M) r.denom)))
          rw [zero_add] at h1
          exact lt_of_lt_of_le hord_den h1
        exact hpos.ne hmul
    refine ⟨r.num, ?_⟩
    conv_lhs => rw [← RatFunc.num_div_denom r]
    rw [Polynomial.eq_one_of_monic_natDegree_zero r.monic_denom hdeg0, map_one, div_one]
  · intro hpoly p hinf
    let d := Fintype.card G
    have hroot : Polynomial.eval F ((galoisPoly M F).map (jRatFuncToMero M).toRingHom) = 0 := by
      rw [galoisPoly_map, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)
    have hdeg_map : ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).natDegree = d := by
      rw [galoisPoly_map,
        Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
      exact Fintype.card_congr (Equiv.refl _)
    have hmonic : ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).Monic := by
      rw [galoisPoly_map]
      exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    rw [Polynomial.eval_eq_sum_range, hdeg_map, Finset.sum_range_succ, ← hdeg_map,
      hmonic.coeff_natDegree, one_mul, hdeg_map] at hroot
    have hF0 : F ≠ 0 := fun h ↦ by simp [h] at hinf
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
      ((MeromorphicFunction.order (ofQuotient p)).ne_top_iff.mpr hF0)
    have hm_neg : m < 0 := by
      have := MeromorphicFunction.order_neg_iff.mpr hinf; rw [← hm] at this
      exact WithTop.coe_lt_coe.mp this
    have hpow (k : ℕ) :
        MeromorphicFunction.order (ofQuotient p) (F ^ k) = (((k : ℤ) * m : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow, ← hm]
      induction k with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, ih, Nat.cast_succ, add_mul, one_mul, WithTop.coe_add]
    have hsum_gt : (((d : ℤ) * m : ℤ) : WithTop ℤ) < MeromorphicFunction.order (ofQuotient p)
        (∑ i ∈ Finset.range d,
          ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i * F ^ i) := by
      have hterm : ∀ i ∈ Finset.range d, (((d : ℤ) * m : ℤ) : WithTop ℤ) <
          MeromorphicFunction.order (ofQuotient p)
            (((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i * F ^ i) := by
        intro i hi
        obtain ⟨q, hq⟩ := hpoly i
        obtain ⟨τ, rfl⟩ := Quotient.exists_rep p
        rw [Polynomial.coeff_map, hq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          jRatFuncToMero_algebraMap, (MeromorphicFunction.order _).map_mul, hpow]
        have hjτ : jPullback M (ofQuotient (Quotient.mk _ τ)) = ↑(ModularForm.j τ) := by
          simp [jPullback]
        have hq_nn : 0 ≤ MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
            (Polynomial.aeval (jPullback M) q) := MeromorphicFunction.order_nonneg_iff.mpr <| by
          simp [MeromorphicFunction.aeval_apply_of_eq_coe hjτ]
        have hlt : (((d : ℤ) * m : ℤ) : WithTop ℤ) < (((i : ℤ) * m : ℤ) : WithTop ℤ) :=
          WithTop.coe_lt_coe.mpr
            (mul_lt_mul_of_neg_right (Nat.cast_lt.mpr (Finset.mem_range.mp hi)) hm_neg)
        have hle := add_le_add hq_nn (le_refl (((i : ℤ) * m : ℤ) : WithTop ℤ))
        rw [zero_add] at hle
        exact hlt.trans_le hle
      have hsum : ∀ (s : Finset ℕ), (∀ i ∈ s, (((d : ℤ) * m : ℤ) : WithTop ℤ) <
          MeromorphicFunction.order (ofQuotient p)
            (((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i * F ^ i)) →
          (((d : ℤ) * m : ℤ) : WithTop ℤ) < MeromorphicFunction.order (ofQuotient p)
            (∑ i ∈ s, ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i * F ^ i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; rw [Finset.sum_empty, AddValuation.map_zero]; exact WithTop.coe_lt_top _
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha]
          refine lt_of_lt_of_le (lt_min (hs a (Finset.mem_insert_self a s))
            (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))) ?_
          exact (MeromorphicFunction.order (ofQuotient p)).map_add _ _
      exact hsum (Finset.range d) hterm
    have heq := AddValuation.map_add_of_distinct_val (MeromorphicFunction.order (ofQuotient p))
      (x := F ^ d)
      (y := ∑ i ∈ Finset.range d,
        ((galoisPoly M F).map (jRatFuncToMero M).toRingHom).coeff i * F ^ i)
      (by rw [hpow d]; exact hsum_gt.ne)
    rw [add_comm, hroot, AddValuation.map_zero,
      min_eq_left (by rw [hpow d]; exact hsum_gt.le), hpow d] at heq
    exact WithTop.top_ne_coe heq

/-- `autModularFunctionField M σ` preserves pole-freeness on the open modular curve `Y(M)`. -/
theorem autModularFunctionField_ofQuotient_ne_infty (M : ℕ) [NeZero M] (σ : ℂ ≃ₐ[ℚ] ℂ)
    {F : MeroMod M} (hF : ∀ p, F (ofQuotient p) ≠ ∞) (p) :
    autModularFunctionField M σ F (ofQuotient p) ≠ ∞ := by
  rw [forall_ofQuotient_ne_infty_iff_galoisPoly_poly] at hF
  exact (forall_ofQuotient_ne_infty_iff_galoisPoly_poly M _).mpr (fun i ↦ by
    obtain ⟨q, hq⟩ := hF i
    rw [galoisPoly_autModularFunctionField, Polynomial.coeff_map, hq, ratFuncMap_algebraMap]
    exact ⟨q.map σ.toRingHom, rfl⟩) p

/-- Applying a field automorphism `σ : ℂ ≃ₐ[ℚ] ℂ` coefficientwise to a Laurent series preserves
`orderTop`. -/
theorem orderTop_mapRingHom (σ : ℂ ≃ₐ[ℚ] ℂ) (s : LaurentSeries ℂ) :
    (HahnSeries.mapRingHom σ.toRingHom s).orderTop = s.orderTop := by
  by_cases hs : s = 0
  · subst hs; simp
  · have hs' : HahnSeries.mapRingHom σ.toRingHom s ≠ 0 := fun h ↦ hs <| by
      ext n; exact σ.injective (by simpa using congrArg (fun t : LaurentSeries ℂ ↦ t.coeff n) h)
    have hsupp : (HahnSeries.mapRingHom σ.toRingHom s).support = s.support := by
      ext n; simp [HahnSeries.mem_support]
    simp only [HahnSeries.orderTop_of_ne_zero hs, HahnSeries.orderTop_of_ne_zero hs', hsupp]

/-- If `f : ℍ → ℂ` vanishes at `i∞`, its cusp function vanishes as `q → 0` in `ℂ \ {0}`. -/
theorem tendsto_cuspFunction_nhdsNE_zero {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : Tendsto f atImInfty (𝓝 0)) :
    Tendsto (UpperHalfPlane.cuspFunction h f) (𝓝[≠] 0) (𝓝 0) := by
  have hlog : Tendsto (fun q : ℂ ↦ Real.log ‖q‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun q hq ↦ norm_pos_iff.mpr hq⟩
  have him : Tendsto (fun q : ℂ ↦ (Function.Periodic.invQParam h q).im) (𝓝[≠] 0) atTop := by
    have hneg : -h / (2 * π) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hh) (by positivity)
    have h1 := Filter.Tendsto.const_mul_atBot_of_neg hneg hlog
    refine h1.congr fun q ↦ ?_
    rw [Function.Periodic.im_invQParam]
  have hto : Tendsto (fun q : ℂ ↦ UpperHalfPlane.ofComplex (Function.Periodic.invQParam h q))
      (𝓝[≠] 0) atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    refine him.congr' ?_
    filter_upwards [him.eventually_gt_atTop 0] with q hq
    exact (congrArg UpperHalfPlane.im (UpperHalfPlane.ofComplex_apply_of_im_pos hq)).symm
  refine (hf.comp hto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (UpperHalfPlane.cuspFunction_of_ne_zero hq f).symm

/-- If the Laurent `q`-expansion of `A : MeroMod M` at `i∞` has positive order, then `A` vanishes
at `i∞`. -/
theorem tendsto_zero_of_orderTop_laurentQExpansion_pos (M : ℕ) [NeZero M] {A : MeroMod M}
    (hpos : 0 < (laurentQExpansion (cuspDatumInftyGamma M) A).orderTop) :
    Tendsto (fun τ : ℍ ↦ A.finitePart (ofQuotient (Quotient.mk _ τ))) atImInfty (𝓝 0) := by
  have hmero : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (M : ℝ)
      (fun τ : ℍ ↦ A.finitePart (ofQuotient (Quotient.mk _ τ)))) 0 := by
    simpa only [cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling, inv_one, one_smul] using
      meromorphicAt_cuspFunction_finitePart (cuspDatumInftyGamma M) A
  have hord_mero : 0 < _root_.meromorphicOrderAt (UpperHalfPlane.cuspFunction (M : ℝ)
      (fun τ : ℍ ↦ A.finitePart (ofQuotient (Quotient.mk _ τ)))) 0 := by
    rw [← UpperHalfPlane.orderTop_laurentQExpansion hmero]
    simpa only [laurentQExpansion_apply, cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling,
      inv_one, one_smul] using hpos
  have hlim0 : Tendsto (UpperHalfPlane.cuspFunction (M : ℝ)
      (fun τ : ℍ ↦ A.finitePart (ofQuotient (Quotient.mk _ τ)))) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hmero).mpr hord_mero
  have hq0 : Tendsto (fun τ : ℍ ↦ Function.Periodic.qParam (M : ℝ) (τ : ℂ))
      atImInfty (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
      .of_forall fun τ ↦ Function.Periodic.qParam_ne_zero (h := (M : ℝ)) (τ : ℂ)⟩
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hneg : -2 * π / (M : ℝ) < 0 := div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hMpos
    have h1 : Tendsto (fun τ : ℍ ↦ Real.exp ((-2 * π / (M : ℝ)) * τ.im)) atImInfty (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg hneg Filter.tendsto_comap)
    refine h1.congr fun τ ↦ ?_
    rw [Function.Periodic.norm_qParam]
    congr 1; simp only [UpperHalfPlane.coe_im]; ring
  have hper : Function.Periodic ((fun τ : ℍ ↦ A.finitePart (ofQuotient (Quotient.mk _ τ))) ∘
      UpperHalfPlane.ofComplex) M := by
    have h := TauCeti.Subgroup.CuspDatum.periodic_comp_ofComplex_inv_smul (cuspDatumInftyGamma M)
      (fun z ↦ A.finitePart (ofQuotient (Quotient.mk _ z))) fun g z ↦
        congrArg (fun p ↦ A.finitePart (ofQuotient p))
          (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit z g.1)))
    simpa only [cuspDatumInftyGamma_width, cuspDatumInftyGamma_scaling, inv_one, one_smul,
      Complex.ofReal_natCast] using h
  refine (hlim0.comp hq0).congr fun τ ↦ ?_
  exact _root_.UpperHalfPlane.eq_cuspFunction τ (Nat.cast_ne_zero.mpr (NeZero.ne M)) hper

end AutModularFunctionField

end PaperLib.GaloisRepresentation.ModularNewform.HeckeAlgebraCore
