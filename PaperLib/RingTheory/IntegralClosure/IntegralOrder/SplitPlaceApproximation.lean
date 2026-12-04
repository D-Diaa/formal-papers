module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Extension
public import TauCeti.RingTheory.IntegralOrder.Maximal

import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.SimpleRing.Congr
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.BaseChangeOrder
import PaperLib.RingTheory.IntegralOrder.RightOrder
import PaperLib.RingTheory.IntegralClosure.IntegralOrder.SplitPlaceValuation
import PaperLib.RingTheory.IntegralOrder.SplittingSubfield
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Single Split-Place Strong Approximation for `SL₁(A)` over `ℚ`

Single split-place strong approximation for `SL₁(A)` over `ℚ` under the Eichler condition,
building on `PaperLib.RingTheory.IntegralOrder.SplittingSubfield`,
`PaperLib.RingTheory.IntegralClosure.IntegralOrder.BaseChangeOrder`, and
`PaperLib.RingTheory.IntegralClosure.IntegralOrder.SplitPlaceValuation` (proved under standard
Lean axioms):

## Main results
* `PaperLib.IntegralOrder.exists_norm_one_approx_single_split_place`: given a finite-dimensional
  central simple `ℚ`-algebra `A` of degree `n ≥ 2` satisfying the Eichler condition over `ℚ`, an
  `𝓞 ℚ`-order `Λ ⊆ A`, and a finite place `v₀` splitting `A` via `e₀`, any `g₀ ∈ SL_n(ℚ_{v₀})`
  can be approximated `v₀`-adically to arbitrary precision `k` by a norm-`1` unit `x ∈ Aˣ` that
  is congruent to `1` modulo `𝔪_v^k • Λ_v` on any finite set `S` (`v₀ ∉ S`) and integral in `Λ_v`
  at all other finite places `v ≠ v₀`.

## References
* M. Eichler, *Über die Idealklassenzahl hyperkomplexer Systeme*, Math. Z. 43 (1938), 481–494.
* M. Kneser, *Starke Approximation in algebraischen Gruppen I*, J. Reine Angew. Math. 218 (1965),
  190–203.
* I. Reiner, *Maximal Orders*, LMS Monogr. 28, Oxford Univ. Press, 2003, §34.
-/

public section

open Polynomial Matrix Module IsDedekindDomain NumberField IsDiscreteValuationRing
open TauCeti TauCeti.Algebra TauCeti.IntegralOrder
open scoped TensorProduct MatrixGroups ValuativeRel IsLocalRing Pointwise

namespace PaperLib.IntegralOrder

universe u

attribute [local instance low] DivisionRing.toRatAlgebra

section SingleSplitPlaceStrongApprox

private lemma tmul_one_pow {R S B : Type*} [CommRing R] [CommRing S] [Algebra S R]
    [Ring B] [Algebra S B] (x : B) (k : ℕ) :
    (1 : R) ⊗ₜ[S] (x ^ k) = ((1 : R) ⊗ₜ[S] x) ^ k := by
  induction k with
  | zero => simp; rfl
  | succ k ih => rw [pow_succ, pow_succ, ← ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma tmul_one_mul {R S B : Type*} [CommRing R] [CommRing S] [Algebra S R]
    [Ring B] [Algebra S B] (a b : B) :
    (1 : R) ⊗ₜ[S] (a * b) = ((1 : R) ⊗ₜ[S] a) * ((1 : R) ⊗ₜ[S] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private lemma matVal_mul₃_le {n : ℕ} {v : HeightOneSpectrum (𝓞 ℚ)} {a b c d : ℤ}
    {M₁ M₂ M₃ : Matrix (Fin n) (Fin n) (v.adicCompletion ℚ)}
    (h₁ : ∀ r s, Valued.v (M₁ r s) ≤ WithZero.exp a)
    (h₂ : ∀ r s, Valued.v (M₂ r s) ≤ WithZero.exp b)
    (h₃ : ∀ r s, Valued.v (M₃ r s) ≤ WithZero.exp c) (habc : a + b + c ≤ d) :
    ∀ r s, Valued.v ((M₁ * M₂ * M₃) r s) ≤ WithZero.exp d := fun r s ↦ by
  have h12 : ∀ r s, Valued.v ((M₁ * M₂) r s) ≤ WithZero.exp (a + b) := fun r s ↦
    (matVal_mul_le h₁ h₂ r s).trans (by rw [exp_mul_exp])
  exact (matVal_mul_le h12 h₃ r s).trans (by rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr habc)

private lemma intCast_smul_tmul_rat {B : Type*} [Ring B] [Algebra ℚ B]
    (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℤ) (x : B) :
    (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (c • x) =
      (c : v.adicCompletionIntegers ℚ) • ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] x) := by
  rw [← Int.cast_smul_eq_zsmul ℚ,
    show (c : ℚ) • x = (c : 𝓞 ℚ) • x by rw [← IsScalarTower.algebraMap_smul ℚ (c : 𝓞 ℚ)]; simp,
    TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (v.adicCompletionIntegers ℚ) (c : 𝓞 ℚ)]
  simp

private lemma natCast_smul_tmul_rat {B : Type*} [Ring B] [Algebra ℚ B]
    (v : HeightOneSpectrum (𝓞 ℚ)) (c : ℕ) (x : B) :
    (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((c : ℚ) • x) =
      (c : v.adicCompletionIntegers ℚ) • ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] x) := by
  rw [← Int.cast_natCast c, Int.cast_smul_eq_zsmul ℚ, intCast_smul_tmul_rat]; simp

private noncomputable def subalgebraIntToRingOfIntegers {B : Type*} [Ring B] [Algebra ℚ B]
    (S : Subalgebra ℤ B) : Subalgebra (𝓞 ℚ) B :=
  { carrier := S, mul_mem' := S.mul_mem, add_mem' := S.add_mem
    zero_mem' := S.zero_mem, one_mem' := S.one_mem
    algebraMap_mem' r := by
      have hk : ((Rat.ringOfIntegersEquiv r : ℤ) : 𝓞 ℚ) = r := by
        simpa [Int.cast_id] using (map_intCast Rat.ringOfIntegersEquiv.symm
          (Rat.ringOfIntegersEquiv r)).symm.trans (Rat.ringOfIntegersEquiv.symm_apply_apply r)
      rw [← hk, map_intCast]; exact S.intCast_mem _ }

private noncomputable def splitApproxSubgroup
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)) :
    Subgroup (Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ)) where
  carrier := {g | ∀ (S : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ S → ∀ k : ℕ,
    ∃ x : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      (∀ i j, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) i j) ≤
        WithZero.exp (-(k : ℤ))) ∧
      (∀ v ∈ S, ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
          Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S → v ≠ v₀ →
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)}
  one_mem' S _ k := ⟨1, by simp, fun i j ↦ by
    rw [Units.val_one, ← Algebra.TensorProduct.one_def, map_one,
      Matrix.SpecialLinearGroup.coe_one, sub_self, Matrix.zero_apply, map_zero]
    exact zero_le, fun v _ ↦ by
    rw [Units.val_one, ← Algebra.TensorProduct.one_def, sub_self]; exact Submodule.zero_mem _,
    fun v _ _ ↦ by
    rw [Units.val_one, ← Algebra.TensorProduct.one_def]; exact (Subalgebra.baseChange _ Λ).one_mem⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ S hvS k := by
    obtain ⟨m₁, hm₁⟩ := matVal_exists_bound g₁.val
    obtain ⟨m₂, hm₂⟩ := matVal_exists_bound g₂.val
    let m := max m₁ m₂
    obtain ⟨x₁, hx₁_n, hx₁_v, hx₁_S, hx₁_o⟩ := hg₁ S hvS (k + m)
    obtain ⟨x₂, hx₂_n, hx₂_v, hx₂_S, hx₂_o⟩ := hg₂ S hvS (k + m)
    refine ⟨x₁ * x₂, by simp [hx₁_n, hx₂_n], fun i j ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_⟩
    · have hx₂_bd : ∀ r s, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₂ : A))) r s) ≤
          WithZero.exp (m : ℤ) := fun r s ↦ by
        rw [show e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₂ : A)) r s =
            (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₂ : A)) - g₂.val) r s + g₂.val r s by simp]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((hx₂_v r s).trans (WithZero.exp_le_exp.mpr (by omega)))
          ((hm₂ r s).trans (WithZero.exp_le_exp.mpr (by omega))))
      have hdiff : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((x₁ * x₂ : Aˣ) : A)) - (g₁ * g₂).val =
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₁ : A)) - g₁.val) *
            e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₂ : A)) +
          g₁.val * (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x₂ : A)) - g₂.val) := by
        rw [Units.val_mul, Matrix.SpecialLinearGroup.coe_mul, tmul_one_mul, map_mul]; noncomm_ring
      rw [hdiff, Matrix.add_apply]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · exact (matVal_mul_le hx₁_v hx₂_bd i j).trans
          (by rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
      · exact (matVal_mul_le hm₁ hx₂_v i j).trans
          (by rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
    · have hleI : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ (k + m) ≤
          IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k :=
        Ideal.pow_le_pow_right (by omega)
      let Λv := Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ
      let u₁ : (v.adicCompletionIntegers ℚ) ⊗[𝓞 ℚ] A :=
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x₁ : A)) - 1
      let u₂ : (v.adicCompletionIntegers ℚ) ⊗[𝓞 ℚ] A :=
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x₂ : A)) - 1
      have hu₁ := Submodule.smul_mono_left hleI (hx₁_S v hv)
      have hu₂ := Submodule.smul_mono_left hleI (hx₂_S v hv)
      have hrew : ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] ((x₁ * x₂ : Aˣ) : A)) - 1 =
          u₁ + u₂ + u₁ * u₂ := by
        dsimp only [u₁, u₂]; rw [Units.val_mul, tmul_one_mul]; noncomm_ring
      rw [hrew]; exact Submodule.add_mem _ (Submodule.add_mem _ hu₁ hu₂)
        (mul_mem_pow_smul_right Λv _ hu₁ (Submodule.smul_le_right hu₂))
    · rw [Units.val_mul, tmul_one_mul]
      exact (Subalgebra.baseChange _ Λ).mul_mem (hx₁_o v hv hv0) (hx₂_o v hv hv0)
  inv_mem' {g} hg S hvS k := by
    let n := TauCeti.Algebra.deg ℚ A
    have : NeZero n := ⟨(TauCeti.Algebra.deg_pos ℚ A).ne'⟩
    obtain ⟨m₁, hm₁⟩ := matVal_exists_bound g.val
    obtain ⟨m₂, hm₂⟩ := matVal_exists_bound (g⁻¹).val
    let m := max m₁ m₂
    obtain ⟨x, hx_n, hx_v, hx_S, hx_o⟩ := hg S hvS (k + m * n + m)
    refine ⟨x⁻¹, by
      have h1 : TauCeti.Algebra.reducedNorm ℚ A (x : A) *
          TauCeti.Algebra.reducedNorm ℚ A (↑x⁻¹ : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hx_n, one_mul] at h1; exact h1, fun i j ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_⟩
    · have hx_bd : ∀ r s, Valued.v (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) r s) ≤
          WithZero.exp (m : ℤ) := fun r s ↦ by
        rw [show e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) r s =
            (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) r s + g.val r s by simp]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((hx_v r s).trans (WithZero.exp_le_exp.mpr (by have := Nat.zero_le (m * n); omega)))
          ((hm₁ r s).trans (WithZero.exp_le_exp.mpr (by omega))))
      have hx_det1 : (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A))).det = 1 := by
        rw [← TauCeti.Algebra.reducedNorm_matrix (v₀.adicCompletion ℚ) _,
          TauCeti.Algebra.reducedNorm_algEquiv, TauCeti.Algebra.reducedNorm_includeRight, hx_n,
          map_one]
      have hinv_adj : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) =
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A))).adjugate := by
        have hmul1 : (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A))).adjugate *
            e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) = 1 := by
          rw [Matrix.adjugate_mul, hx_det1, one_smul]
        have hmul2 : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) *
            e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) = 1 := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv,
            ← Algebra.TensorProduct.one_def, map_one]
        rw [← one_mul (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A))), ← hmul1, mul_assoc, hmul2,
          mul_one]
      have hinv_bd : ∀ r s, Valued.v (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) r s) ≤
          WithZero.exp ((m * n : ℕ) : ℤ) := hinv_adj ▸ matVal_adjugate_le hx_bd
      have hdiff : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) - (g⁻¹).val =
          -(e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) *
            (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) * (g⁻¹).val) := by
        have h1 : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) *
            e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) = 1 := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul,
            ← Algebra.TensorProduct.one_def, map_one]
        have h2 : g.val * (g⁻¹).val = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [show -(e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) *
              (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) * (g⁻¹).val) =
            e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) * (g.val * (g⁻¹).val) -
              (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑x⁻¹ : A)) *
                e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A))) * (g⁻¹).val by
              simp only [mul_sub, sub_mul, neg_sub, mul_assoc],
          h1, h2, mul_one, one_mul]
      rw [hdiff, Matrix.neg_apply, Valuation.map_neg]
      have hginv_bd : ∀ r s, Valued.v ((g⁻¹).val r s) ≤ WithZero.exp (m : ℤ) := fun r s ↦
        (hm₂ r s).trans (WithZero.exp_le_exp.mpr (by exact_mod_cast le_max_right m₁ m₂))
      exact matVal_mul₃_le hinv_bd hx_v hginv_bd (by push_cast; omega) i j
    · let Λv := Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ
      have hx_sub := Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (show k ≤ k + m * n + m by omega)) (hx_S v hv)
      have hx_mem : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A) ∈ Λv := by
        simpa using Submodule.add_mem _ (Submodule.smul_le_right hx_sub) Λv.one_mem
      have hxinv_mem := tmul_inv_mem_baseChange_of_reducedNorm_one ℚ hΛ v hx_n hx_mem
      have hrew : ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑x⁻¹ : A)) - 1 =
          -((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑x⁻¹ : A)) *
            (((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) - 1) := by
        have hmul : ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑x⁻¹ : A)) *
            ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) = 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.inv_mul]; rfl
        rw [neg_mul, mul_sub, hmul, mul_one, neg_sub]
      rw [hrew, neg_mul]; exact Submodule.neg_mem _ (mul_mem_pow_smul_left Λv _ hxinv_mem hx_sub)
    · exact tmul_inv_mem_baseChange_of_reducedNorm_one ℚ hΛ v hx_n (hx_o v hv hv0)

private lemma splitApproxSubgroup_closed
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] {Λ : Subalgebra (𝓞 ℚ) A} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {v₀ : HeightOneSpectrum (𝓞 ℚ)}
    {e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)}
    (g : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (happrox : ∀ k : ℕ, ∃ h ∈ splitApproxSubgroup A Λ hΛ v₀ e₀,
      ∀ i j, Valued.v ((h.val - g.val) i j) ≤ WithZero.exp (-(k : ℤ))) :
    g ∈ splitApproxSubgroup A Λ hΛ v₀ e₀ := fun S hvS k ↦ by
  obtain ⟨h, hh, hhg⟩ := happrox k; obtain ⟨x, hx_n, hx_v, hx_S, hx_o⟩ := hh S hvS k
  refine ⟨x, hx_n, fun i j ↦ ?_, hx_S, hx_o⟩
  rw [show (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) i j =
      (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - h.val) i j + (h.val - g.val) i j by simp]
  exact (Valuation.map_add _ _ _).trans (max_le (hx_v i j) (hhg i j))

private lemma splitApproxSubgroup_conj_unit
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] {Λ : Subalgebra (𝓞 ℚ) A} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {v₀ : HeightOneSpectrum (𝓞 ℚ)}
    {e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)}
    (a : Aˣ) (g : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (hg : g ∈ splitApproxSubgroup A Λ hΛ v₀ e₀) :
    (⟨e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) * g.val *
        e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)), by
      have hdet_a : (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A))).det *
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A))).det = 1 := by
        rw [← Matrix.det_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Units.inv_mul, ← Algebra.TensorProduct.one_def, map_one, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, mul_comm]; exact hdet_a⟩ :
      Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ)) ∈
      splitApproxSubgroup A Λ hΛ v₀ e₀ := by
  classical
  intro S hvS k
  obtain ⟨N₁, hN₁, ha₁⟩ := exists_pos_nat_smul_mem_order hΛ (a : A)
  obtain ⟨N₂, hN₂, ha₂⟩ := exists_pos_nat_smul_mem_order hΛ (↑a⁻¹ : A)
  let Na := N₁ * N₂
  have hNa_pos : 0 < Na := Nat.mul_pos hN₁ hN₂
  have ha_Na : (Na : ℚ) • (a : A) ∈ Λ := by
    dsimp only [Na]; rw [Nat.cast_mul, mul_comm, mul_smul]; exact Λ.smul_mem ha₁ (N₂ : 𝓞 ℚ)
  have hainv_Na : (Na : ℚ) • (↑a⁻¹ : A) ∈ Λ := by
    dsimp only [Na]; rw [Nat.cast_mul, mul_smul]; exact Λ.smul_mem ha₂ (N₁ : 𝓞 ℚ)
  have hev₁ := eventually_one_tmul_mem_baseChange (N := Λ.toSubmodule) hΛ.span_eq_top (a : A)
  have hev₂ := eventually_one_tmul_mem_baseChange (N := Λ.toSubmodule) hΛ.span_eq_top (↑a⁻¹ : A)
  have hfin_bad : {v : HeightOneSpectrum (𝓞 ℚ) |
      ¬ ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (a : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑a⁻¹ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)}.Finite := by
    simpa only [Filter.eventually_cofinite, not_and, ← Subalgebra.toSubmodule_baseChange,
      Subalgebra.mem_toSubmodule] using hev₁.and hev₂
  let S₁ : Finset (HeightOneSpectrum (𝓞 ℚ)) := (S ∪ hfin_bad.toFinset).erase v₀
  have hv₀S₁ : v₀ ∉ S₁ := Finset.notMem_erase _ _
  have hS_sub : S ⊆ S₁ :=
    fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hv), Finset.mem_union_left _ hv⟩
  choose es hes using
    fun v : HeightOneSpectrum (𝓞 ℚ) ↦ exists_pow_maximalIdeal_le_span_nat_rat v hNa_pos
  obtain ⟨m₁, hm₁⟩ := matVal_exists_bound (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)))
  obtain ⟨m₂, hm₂⟩ := matVal_exists_bound (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)))
  let k' := max (k + m₁ + m₂) (k + 2 * S₁.sup es)
  obtain ⟨x, hx_n, hx_v, hx_S, hx_o⟩ := hg S₁ hv₀S₁ k'
  refine ⟨a * x * a⁻¹, by
    have h1 : TauCeti.Algebra.reducedNorm ℚ A (a : A) *
        TauCeti.Algebra.reducedNorm ℚ A (↑a⁻¹ : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [Units.val_mul, map_mul, hx_n, mul_one]; exact h1,
    fun i j ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_⟩
  · have hdiff : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] ((a * x * a⁻¹ : Aˣ) : A)) -
        e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) * g.val *
          e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) =
        e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) *
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g.val) *
          e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) := by
      rw [Units.val_mul, Units.val_mul, tmul_one_mul, tmul_one_mul, map_mul, map_mul]; noncomm_ring
    rw [hdiff]
    exact matVal_mul₃_le hm₁ hx_v hm₂ (by have hk' : k + m₁ + m₂ ≤ k' := le_max_left _ _; omega) i j
  · have hvS₁ : v ∈ S₁ := hS_sub hv
    have hk'_ge : k + 2 * es v ≤ k' := le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (Finset.le_sup (f := es) hvS₁)) k) (le_max_right _ _)
    exact conj_mem_pow_smul_of_nat_smul Λ v a ha_Na hainv_Na (hes v)
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right hk'_ge) (hx_S v hvS₁))
  · by_cases hvS₁ : v ∈ S₁
    · let Λv := Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ
      have hk'_ge : 0 + 2 * es v ≤ k' := le_trans (Nat.add_le_add (Nat.zero_le k)
        (Nat.mul_le_mul_left 2 (Finset.le_sup (f := es) hvS₁))) (le_max_right _ _)
      have hconj := conj_mem_pow_smul_of_nat_smul Λ v a ha_Na hainv_Na (hes v)
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right hk'_ge) (hx_S v hvS₁))
      simpa using Submodule.add_mem _ (Submodule.smul_le_right hconj) Λv.one_mem
    · have hv_good : v ∉ hfin_bad.toFinset :=
        fun h ↦ hvS₁ (Finset.mem_erase.mpr ⟨hv0, Finset.mem_union_right _ h⟩)
      rw [Set.Finite.mem_toFinset] at hv_good
      change ¬ ¬ (_ ∧ _) at hv_good; rw [not_not] at hv_good
      simp only [Units.val_mul, tmul_one_mul]
      exact (Subalgebra.baseChange _ Λ).mul_mem
        ((Subalgebra.baseChange _ Λ).mul_mem hv_good.1 (hx_o v hvS₁ hv0)) hv_good.2

private lemma splitApproxSubgroup_conj_gl
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn1 : 1 ≤ TauCeti.Algebra.deg ℚ A)
    {Λ : Subalgebra (𝓞 ℚ) A} (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    {v₀ : HeightOneSpectrum (𝓞 ℚ)}
    {e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ)}
    (U : GL (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (g : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (hg : g ∈ splitApproxSubgroup A Λ hΛ v₀ e₀) :
    (⟨U.val * g.val * U.inv, by
      rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, mul_comm, ← Matrix.det_mul, U.inv_val,
        Matrix.det_one]⟩ :
      Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ)) ∈
      splitApproxSubgroup A Λ hΛ v₀ e₀ := by
  refine splitApproxSubgroup_closed hΛ _ fun k ↦ ?_
  obtain ⟨m₁, hm₁⟩ := matVal_exists_bound U.val
  obtain ⟨m₂, hm₂⟩ := matVal_exists_bound U.inv
  obtain ⟨m₃, hm₃⟩ := matVal_exists_bound g.val
  let m := max (max m₁ m₂) m₃
  obtain ⟨a, ha, hainv⟩ := exists_unit_approx_gl A hn1 v₀ e₀ U (k + 2 * m)
  refine ⟨_, splitApproxSubgroup_conj_unit hΛ a g hg, fun i j ↦ ?_⟩
  have hdiff : e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) * g.val *
        e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - U.val * g.val * U.inv =
      (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (a : A)) - U.val) * g.val *
        e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) +
      U.val * g.val * (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - U.inv) := by noncomm_ring
  rw [hdiff, Matrix.add_apply]
  have hm_U : ∀ r s, Valued.v (U.val r s) ≤ WithZero.exp (m : ℤ) := fun r s ↦
    (hm₁ r s).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast le_trans (le_max_left m₁ m₂) (le_max_left _ m₃)))
  have hm_g : ∀ r s, Valued.v (g.val r s) ≤ WithZero.exp (m : ℤ) := fun r s ↦
    (hm₃ r s).trans (WithZero.exp_le_exp.mpr (by exact_mod_cast le_max_right (max m₁ m₂) m₃))
  have ha_inv_bd : ∀ r s,
      Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A))) r s) ≤
        WithZero.exp (m : ℤ) := fun r s ↦ by
    rw [show e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) r s =
        (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑a⁻¹ : A)) - U.inv) r s + U.inv r s by simp]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((hainv r s).trans (WithZero.exp_le_exp.mpr (by omega)))
      ((hm₂ r s).trans (WithZero.exp_le_exp.mpr (by
        exact_mod_cast le_trans (le_max_right m₁ m₂) (le_max_left _ m₃)))))
  exact (Valuation.map_add _ _ _).trans (max_le
    (matVal_mul₃_le ha hm_g ha_inv_bd (by push_cast; omega) i j)
    (matVal_mul₃_le hm_U hm_g hainv (by push_cast; omega) i j))

private lemma exists_eta_pow_order
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    {p₀ : ℕ} (hp₀ : Nat.Prime p₀) (hv₀_p : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)})
    (η : Aˣ) (hη_n : TauCeti.Algebra.reducedNorm ℚ A (η : A) = 1)
    (hη_int : IsIntegral ℤ (η : A)) (hη_inf : ∀ m : ℕ, 0 < m → η ^ m ≠ 1) :
    ∃ η₁ : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (η₁ : A) = 1 ∧
      (∀ m : ℕ, 0 < m → η₁ ^ m ≠ 1) ∧
      (η₁ : A) ∈ Λ ∧ (↑η₁⁻¹ : A) ∈ Λ ∧
      e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (η₁ : A)) ≠ 1 ∧
      ∀ i j, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (η₁ : A)) - 1) i j) ≤
        WithZero.exp (-2) := by
  classical
  let E₀ := v₀.adicCompletion ℚ
  let n := TauCeti.Algebra.deg ℚ A
  have hvp₀ : Valued.v (p₀ : E₀) = WithZero.exp (-1) := valued_p_eq_exp_neg_one_rat v₀ hp₀ hv₀_p
  let Sη : Subalgebra ℤ A := Algebra.adjoin ℤ {(η : A)}
  have hη_mem_Sη : (η : A) ∈ Sη := Algebra.subset_adjoin rfl
  have : Module.Finite ℤ Sη := by
    obtain ⟨g, hg_mon, hgy⟩ := hη_int
    let B : Finset Sη := (Finset.range (g.natDegree + 1)).image
      fun k ↦ ⟨(η : A) ^ k, Sη.pow_mem hη_mem_Sη k⟩
    refine (Module.finite_def (R := ℤ) (M := Sη)).mpr ⟨B, eq_top_iff.mpr fun ⟨y, hy⟩ _ ↦ ?_⟩
    have hy' : y ∈ Algebra.adjoin ℤ {(η : A)} := hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'; obtain ⟨q, hq⟩ := hy'
    have hq_mod : Polynomial.aeval (η : A) q = Polynomial.aeval (η : A) (q %ₘ g) := by
      have hdiv := congrArg (Polynomial.aeval (η : A)) (Polynomial.modByMonic_add_div q g)
      rw [map_add, map_mul, show Polynomial.aeval (η : A) g = 0 from hgy, zero_mul, add_zero]
        at hdiv
      exact hdiv.symm
    have hy_eq : (⟨y, hy⟩ : Sη) = ∑ k ∈ Finset.range (g.natDegree + 1),
        (q %ₘ g).coeff k • ⟨(η : A) ^ k, Sη.pow_mem hη_mem_Sη k⟩ := by
      apply Subtype.ext
      change y = Sη.val (∑ k ∈ Finset.range (g.natDegree + 1),
        (q %ₘ g).coeff k • ⟨(η : A) ^ k, Sη.pow_mem hη_mem_Sη k⟩)
      rw [map_sum, show y = Polynomial.aeval (η : A) q from hq.symm, hq_mod,
        Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      refine (Polynomial.sum_over_range' _ (by simp) (g.natDegree + 1) ?_).trans
        (Finset.sum_congr rfl fun k _ ↦ by
          change (algebraMap ℤ A) ((q %ₘ g).coeff k) * (η : A) ^ k =
            ((q %ₘ g).coeff k • (η : A) ^ k)
          rw [zsmul_eq_mul]; rfl)
      have hdeg := Polynomial.degree_modByMonic_lt q hg_mon
      rcases eq_or_ne (q %ₘ g) 0 with h0 | hne
      · simp [h0]
      · have := Polynomial.natDegree_lt_natDegree hne hdeg; omega
    rw [hy_eq]; exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨k, hk, rfl⟩))
  have hη_unit_Sη : IsUnit (⟨(η : A), hη_mem_Sη⟩ : Sη) := by
    let p := reducedCharpoly ℚ (η : A)
    have hp_mon : p.Monic := TauCeti.Algebra.monic_reducedCharpoly ℚ (η : A)
    obtain ⟨g, hg_mon, hgy⟩ := hη_int
    have hmp_dvd : minpoly ℚ (η : A) ∣ g.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ (η : A) (by rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, hgy])
    let F := p.SplittingField
    have hp_prod : p.map (algebraMap ℚ F) =
        ((p.map (algebraMap ℚ F)).roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      have h1 := (Polynomial.SplittingField.splits p).eq_prod_roots
      rw [(hp_mon.map (algebraMap ℚ F)).leadingCoeff, map_one, one_mul] at h1; exact h1
    have hroots_int : ∀ r ∈ (p.map (algebraMap ℚ F)).roots, IsIntegral ℤ r := fun r hr ↦ by
      have hr_mp := (TauCeti.Algebra.isRoot_reducedCharpoly_iff_isRoot_minpoly ℚ (η : A) r).mp
        ((Polynomial.mem_roots (hp_mon.map (algebraMap ℚ F)).ne_zero).mp hr)
      obtain ⟨q, hq⟩ := hmp_dvd
      have hr_g : ((g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ F)).IsRoot r := by
        rw [hq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hr_mp, zero_mul]
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ℚ F] at hr_g
      exact ⟨g, hg_mon, by rw [Polynomial.eval₂_eq_eval_map]; exact hr_g⟩
    have hroots_prod : ∀ m : Multiset F, (∀ r ∈ m, IsIntegral ℤ r) → ∀ k : ℕ,
        IsIntegral ℤ ((m.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff k) := fun m hm k ↦ by
      induction m using Multiset.induction_on generalizing k with
      | empty =>
        simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
        split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
      | cons a s ih =>
        have ha := hm a (Multiset.mem_cons_self a s)
        have hs' : ∀ r ∈ s, IsIntegral ℤ r := fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr)
        simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
          Polynomial.coeff_C_mul]
        have h1 : IsIntegral ℤ (if k = 0 then (0 : F) else
            (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.coeff (k - 1)) := by
          split_ifs <;> [exact isIntegral_zero; exact ih hs' (k - 1)]
        have h2 := ha.mul (ih hs' k)
        rcases k with _ | k <;> [simpa using h2.neg; simpa using h1.sub h2]
    have hcoeff_mem : ∀ k : ℕ, ∃ c : ℤ, algebraMap ℤ ℚ c = p.coeff k := fun k ↦ by
      have hk_F : IsIntegral ℤ (algebraMap ℚ F (p.coeff k)) := by
        rw [← Polynomial.coeff_map, hp_prod]; exact hroots_prod _ hroots_int k
      exact IsIntegrallyClosed.isIntegral_iff.mp
        ((isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ F) (algebraMap ℚ F).injective).mp hk_F)
    choose c hc using hcoeff_mem
    let pZ : ℤ[X] := ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (c k) * Polynomial.X ^ k
    have hpZ_map : pZ.map (algebraMap ℤ ℚ) = p := by
      ext k; rw [Polynomial.coeff_map]
      have hcp : pZ.coeff k = if k ∈ Finset.range (p.natDegree + 1) then c k else 0 := by
        dsimp only [pZ]; rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      rw [hcp]
      by_cases hk : k ∈ Finset.range (p.natDegree + 1)
      · simp only [hk, ↓reduceIte]; exact hc k
      · simp only [hk, ↓reduceIte, map_zero]; rw [Finset.mem_range] at hk
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hpZ0 : pZ.coeff 0 = (-1 : ℤ) ^ n := by
      apply Int.cast_injective (α := ℚ)
      rw [show (pZ.coeff 0 : ℚ) = (pZ.map (algebraMap ℤ ℚ)).coeff 0 by simp, hpZ_map]
      simp [p, hη_n, n]
    let yS : Sη := ⟨(η : A), hη_mem_Sη⟩
    have hpy : Polynomial.aeval yS pZ = 0 := Subtype.ext (by
      have h1 : Sη.val (Polynomial.aeval yS pZ) = Polynomial.aeval (η : A) pZ := by
        rw [← Polynomial.aeval_algHom_apply]; rfl
      have h2 : Polynomial.aeval (η : A) pZ = Polynomial.aeval (η : A) p := by
        rw [← hpZ_map, Polynomial.aeval_map_algebraMap]
      change Sη.val (Polynomial.aeval yS pZ) = 0; rw [h1, h2]
      exact TauCeti.Algebra.aeval_self_reducedCharpoly ℚ (η : A))
    have heval : algebraMap ℤ Sη (pZ.coeff 0) + yS * Polynomial.aeval yS pZ.divX = 0 := by
      have h1 := congrArg (Polynomial.aeval yS)
        ((Polynomial.X_mul_divX_add pZ).symm.trans (add_comm _ _))
      simpa only [hpy, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h1.symm
    have hy_mul : yS * Polynomial.aeval yS pZ.divX = -algebraMap ℤ Sη (pZ.coeff 0) :=
      eq_neg_of_add_eq_zero_right heval
    have hcomm : yS * Polynomial.aeval yS pZ.divX = Polynomial.aeval yS pZ.divX * yS := by
      simpa only [map_mul, Polynomial.aeval_X] using
        congrArg (Polynomial.aeval yS) (mul_comm Polynomial.X pZ.divX)
    let s : ℤ := -((-1 : ℤ) ^ n)
    have hs_mul : s * pZ.coeff 0 = -1 := by
      rw [hpZ0]; dsimp only [s]; rw [neg_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    refine isUnit_iff_exists.mpr ⟨algebraMap ℤ Sη s * Polynomial.aeval yS pZ.divX, ?_, ?_⟩
    · rw [← mul_assoc, ← Algebra.commutes s yS, mul_assoc, hy_mul, mul_neg, ← map_mul, hs_mul,
        map_neg, map_one, neg_neg]
    · rw [mul_assoc, ← hcomm, hy_mul, mul_neg, ← map_mul, hs_mul, map_neg, map_one, neg_neg]
  obtain ⟨uη, huη⟩ := hη_unit_Sη
  have hηinv_mem_Sη : (↑η⁻¹ : A) ∈ Sη := by
    have h1 : ((↑uη⁻¹ : Sη) : A) * (η : A) = 1 := by
      simpa [huη] using congrArg (fun x : Sη ↦ (x : A)) (Units.inv_mul uη)
    have h2 : (↑η⁻¹ : A) = ((↑uη⁻¹ : Sη) : A) := by
      rw [← one_mul (↑η⁻¹ : A), ← h1, mul_assoc, Units.mul_inv, mul_one]
    rw [h2]; exact (↑uη⁻¹ : Sη).prop
  obtain ⟨sη, hsη⟩ := Module.Finite.fg_top (R := ℤ) (M := Sη)
  choose ms_Λ hms_Λ_pos hms_Λ using fun g : Sη ↦ exists_pos_nat_smul_mem_order hΛ (g : A)
  let D : ℕ := ∏ g ∈ sη, ms_Λ g
  have hD_pos : 0 < D := Finset.prod_pos fun g _ ↦ hms_Λ_pos g
  have hD_Λ : ∀ y ∈ Sη, (D : ℚ) • y ∈ Λ := fun y hy ↦ by
    refine Submodule.span_induction (p := fun (z : Sη) _ ↦ (D : ℚ) • (z : A) ∈ Λ)
      (fun g hg ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [Subalgebra.coe_add, smul_add]; exact Λ.add_mem ih₁ ih₂)
      (fun c x _ ih ↦ ?_) (hsη.symm ▸ Submodule.mem_top : (⟨y, hy⟩ : Sη) ∈ _)
    · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem ms_Λ hg
      rw [show (D : ℚ) • (g : A) = (r : 𝓞 ℚ) • ((ms_Λ g : ℚ) • (g : A)) by
        dsimp only [D]; rw [hr, Nat.cast_mul, mul_comm, mul_smul]; rfl]
      exact Λ.smul_mem (hms_Λ g) (r : 𝓞 ℚ)
    · rw [show (D : ℚ) • (↑(c • x) : A) = (c : 𝓞 ℚ) • ((D : ℚ) • (x : A)) by
        rw [Subalgebra.coe_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_comm,
          ← IsScalarTower.algebraMap_smul ℚ (c : 𝓞 ℚ)]; simp]
      exact Λ.smul_mem ih (c : 𝓞 ℚ)
  choose cs_M hcs_M using fun g : Sη ↦ matVal_exists_bound (e₀ ((1 : E₀) ⊗ₜ[ℚ] (g : A)))
  let C : ℕ := sη.sup cs_M
  have hC_M : ∀ y ∈ Sη, ∀ i j,
      Valued.v ((e₀ ((1 : E₀) ⊗ₜ[ℚ] y)) i j) ≤ WithZero.exp (C : ℤ) := fun y hy i j ↦ by
    refine Submodule.span_induction (p := fun (z : Sη) _ ↦
        ∀ i j, Valued.v ((e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A))) i j) ≤ WithZero.exp (C : ℤ))
      (fun g hg i j ↦ (hcs_M g i j).trans (WithZero.exp_le_exp.mpr
        (Nat.cast_le.mpr (Finset.le_sup hg))))
      (fun i j ↦ by simp) (fun x₁ x₂ _ _ ih₁ ih₂ i j ↦ by
        change Valued.v ((e₀ ((1 : E₀) ⊗ₜ[ℚ] ((x₁ : A) + (x₂ : A)))) i j) ≤ _
        rw [TensorProduct.tmul_add, map_add, Matrix.add_apply]
        exact (Valuation.map_add _ _ _).trans (max_le (ih₁ i j) (ih₂ i j)))
      (fun c x _ ih i j ↦ by
        change Valued.v ((e₀ ((1 : E₀) ⊗ₜ[ℚ] (c • (x : A)))) i j) ≤ _
        rw [← Int.cast_smul_eq_zsmul ℚ, TensorProduct.tmul_smul, ← algebraMap_smul E₀ (c : ℚ),
          map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
        have hc_le : Valued.v (algebraMap ℚ E₀ (c : ℚ)) ≤ 1 := by
          rw [map_intCast]
          rcases Int.natAbs_eq c with h | h
          · rw [h, Int.cast_natCast]; exact valued_natCast_le_one v₀ c.natAbs
          · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]
            exact valued_natCast_le_one v₀ c.natAbs
        exact (mul_le_mul' hc_le (ih i j)).trans (by simp))
      (hsη.symm ▸ Submodule.mem_top : (⟨y, hy⟩ : Sη) ∈ _) i j
  let D' : ℕ := D * p₀ ^ (C + 2)
  have hD'_pos : 0 < D' := Nat.mul_pos hD_pos (pow_pos hp₀.pos _)
  obtain ⟨N₁, hN₁_pos, zη, hzη⟩ := exists_pow_sub_one_mem_nat_smul hD'_pos (S := Sη)
    (a := ⟨(η : A), hη_mem_Sη⟩) (b := ⟨(↑η⁻¹ : A), hηinv_mem_Sη⟩) ⟨0, by simp [Subtype.ext_iff]⟩
  let η₁ : Aˣ := η ^ N₁
  have hη₁_norm : TauCeti.Algebra.reducedNorm ℚ A (η₁ : A) = 1 := by simp [η₁, hη_n]
  have hη₁_inf : ∀ m : ℕ, 0 < m → η₁ ^ m ≠ 1 := fun m hm ↦ by
    rw [show η₁ ^ m = η ^ (N₁ * m) by simp [η₁, pow_mul]]
    exact hη_inf (N₁ * m) (Nat.mul_pos hN₁_pos hm)
  have hzη_A : ((η₁ : A) - 1) = (D' : ℤ) • (zη : A) := by
    have := congrArg Subtype.val hzη; simpa [η₁] using this
  have hη₁_mem_Λ : (η₁ : A) ∈ Λ := by
    have hsub : ((η₁ : A) - 1) ∈ Λ := by
      rw [hzη_A, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
      dsimp only [D']; rw [Nat.cast_mul, mul_comm (D : ℚ), mul_smul]
      exact Λ.smul_mem (hD_Λ zη.1 zη.2) ((p₀ ^ (C + 2) : ℕ) : 𝓞 ℚ)
    simpa using Λ.add_mem hsub Λ.one_mem
  have hη₁_inv_mem_Λ : (↑η₁⁻¹ : A) ∈ Λ := by
    obtain ⟨u, hu⟩ := isUnit_of_mem_order_of_reducedNorm_one hΛ hη₁_mem_Λ hη₁_norm
    have h1 : ((↑u⁻¹ : Λ) : A) * (η₁ : A) = 1 := by
      simpa [hu] using congrArg (fun x : Λ ↦ (x : A)) (Units.inv_mul u)
    have h2 : (↑η₁⁻¹ : A) = ((↑u⁻¹ : Λ) : A) := by
      rw [← mul_one (↑u⁻¹ : Λ).1, ← Units.mul_inv η₁, ← mul_assoc, h1, one_mul]
    rw [h2]; exact (↑u⁻¹ : Λ).prop
  refine ⟨η₁, hη₁_norm, hη₁_inf, hη₁_mem_Λ, hη₁_inv_mem_Λ, ?_, ?_⟩
  · intro h1; apply hη₁_inf 1 one_pos; apply Units.ext; rw [pow_one, Units.val_one]
    have h2 : e₀ ((1 : E₀) ⊗ₜ[ℚ] (η₁ : A)) = e₀ ((1 : E₀) ⊗ₜ[ℚ] (1 : A)) := by
      rwa [← Algebra.TensorProduct.one_def, map_one]
    exact Algebra.TensorProduct.includeRight_injective (R := ℚ) (A := E₀) (B := A)
      (algebraMap ℚ E₀).injective (e₀.injective h2)
  · intro i j
    have hdiff : e₀ ((1 : E₀) ⊗ₜ[ℚ] (η₁ : A)) - 1 = e₀ ((1 : E₀) ⊗ₜ[ℚ] ((η₁ : A) - 1)) := by
      rw [TensorProduct.tmul_sub, map_sub, ← Algebra.TensorProduct.one_def, map_one]
    rw [hdiff, hzη_A, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, TensorProduct.tmul_smul,
      ← algebraMap_smul E₀, map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
    have hD'_val : Valued.v (algebraMap ℚ E₀ (D' : ℚ)) ≤ WithZero.exp (-((C + 2 : ℕ) : ℤ)) := by
      dsimp only [D']; push_cast; rw [map_mul, map_pow, hvp₀, exp_pow]
      exact (mul_le_mul' (valued_natCast_le_one v₀ D) le_rfl).trans
        (by rw [one_mul]; exact WithZero.exp_le_exp.mpr (by omega))
    exact (mul_le_mul' hD'_val (hC_M zη.1 zη.2 i j)).trans
      (by rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))

private lemma tendsto_finset_sum_rat {v₀ : HeightOneSpectrum (𝓞 ℚ)} {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → v₀.adicCompletion ℚ) (L : ι → v₀.adicCompletion ℚ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma subalgebra_pow_sub_one_mem {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (Λ₀ : Subalgebra R B) (I : Ideal R) {a : B} (ha : a ∈ Λ₀)
    (ha1 : a - 1 ∈ I • Subalgebra.toSubmodule Λ₀) (m : ℕ) :
    a ^ m - 1 ∈ I • Subalgebra.toSubmodule Λ₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, show a ^ m * a - 1 = a ^ m * (a - 1) + (a ^ m - 1) by noncomm_ring]
    exact Submodule.add_mem _ (mul_mem_pow_smul_left Λ₀ I (Λ₀.pow_mem ha m) ha1) ih

private lemma step7_local_congruence
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ v : HeightOneSpectrum (𝓞 ℚ)) (hvv₀ : v ≠ v₀)
    {p₀ k₀ : ℕ} (hp₀ : Nat.Prime p₀) (hv₀_p : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)})
    {pv : ℕ} (hpv : Nat.Prime pv) (hv_p : v.asIdeal = Ideal.span {(pv : 𝓞 ℚ)})
    {k' k₁ k₂ eΓ ew Q : ℕ} (hk₂ : k₂ = k₁ + eΓ) (hk₁ : k₁ = k' + 2 * ew)
    (hQ_pos : 0 < Q) (hdvdQ : pv ^ k₂ ∣ Q)
    (cℤ t₀ : ℤ) (ht₀ : cℤ * (p₀ : ℤ) ^ k₀ - 1 = (Q : ℤ) * t₀)
    (Γ : Subalgebra ℤ A) (ξ : Aˣ) (hξ_n : TauCeti.Algebra.reducedNorm ℚ A (ξ : A) = 1)
    (hξ_mem : (p₀ : ℚ) ^ k₀ • (ξ : A) ∈ Γ)
    {M m : ℕ} (aξ : Γ) (haξ : (aξ : A) = (cℤ * (p₀ : ℤ) ^ k₀) • (ξ : A))
    (zξ : Γ) (hzξ : aξ ^ M - 1 = (Q : ℤ) • zξ)
    {DΓ₁ : ℕ} (heΓ : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ eΓ ≤
      Ideal.span {(DΓ₁ : v.adicCompletionIntegers ℚ)})
    (hDΓ_Λ : ∀ y ∈ Γ, (DΓ₁ : ℚ) • y ∈ Λ)
    (η₁ : Aˣ) (hη₁_mem_Λ : (η₁ : A) ∈ Λ)
    (N₂ j : ℕ) (η₁_Λ : Λ) (hη₁_Λ : (η₁_Λ : A) = (η₁ : A))
    (zη₁ : Λ) (hzη₁ : η₁_Λ ^ N₂ - 1 = (Q : ℤ) • zη₁)
    (w : Aˣ) {Nw : ℕ} (hw_Nw : (Nw : ℚ) • (w : A) ∈ Λ) (hwinv_Nw : (Nw : ℚ) • (↑w⁻¹ : A) ∈ Λ)
    (hew : IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ ew ≤
      Ideal.span {(Nw : v.adicCompletionIntegers ℚ)})
    (z : Aˣ) (hz : z = ξ ^ (m * M) * (w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹) * (ξ ^ (m * M))⁻¹) :
    ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (z : A)) - 1 ∈
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k') •
        Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) := by
  let Rv := v.adicCompletionIntegers ℚ; let Λv := Subalgebra.baseChange Rv Λ
  let Γ₀ := subalgebraIntToRingOfIntegers Γ; let Γv := Subalgebra.baseChange Rv Γ₀
  have hp₀_not_dvd : ¬ pv ∣ p₀ := fun hdvd ↦ hvv₀ (HeightOneSpectrum.ext
    (by rw [hv_p, ((Nat.dvd_prime hp₀).mp hdvd).resolve_left hpv.ne_one, hv₀_p]))
  have hp₀_unit : IsUnit (p₀ : Rv) := (valued_val_one_of_not_dvd_rat v hv_p hp₀_not_dvd).2
  have hξ_Γv : (1 : Rv) ⊗ₜ[𝓞 ℚ] (ξ : A) ∈ Γv := by
    obtain ⟨u, hu⟩ := hp₀_unit.pow k₀
    have h1 : (↑u⁻¹ : Rv) * (p₀ : Rv) ^ k₀ = 1 := by have := Units.inv_mul u; rwa [hu] at this
    have hsc : (1 : Rv) ⊗ₜ[𝓞 ℚ] (ξ : A) =
        (↑u⁻¹ : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((p₀ : ℚ) ^ k₀ • (ξ : A))) := by
      rw [show (p₀ : ℚ) ^ k₀ • (ξ : A) = ((p₀ ^ k₀ : ℕ) : ℚ) • (ξ : A) by push_cast; rfl,
        natCast_smul_tmul_rat v (p₀ ^ k₀), smul_smul,
        show (↑u⁻¹ : Rv) * ((p₀ ^ k₀ : ℕ) : Rv) = 1 by push_cast; exact h1, one_smul]
    rw [hsc, ← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange]
    exact Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 hξ_mem)
  have hQ_mem : (Q : Rv) ∈ IsLocalRing.maximalIdeal Rv ^ k₂ :=
    nat_mem_maximalIdeal_pow_of_prime_pow_dvd v hpv hv_p hdvdQ
  obtain ⟨sM, hsM⟩ : ∃ sM : ℤ, (cℤ * (p₀ : ℤ) ^ k₀) ^ M - 1 = (Q : ℤ) * sM := by
    have : NeZero Q := ⟨hQ_pos.ne'⟩; refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp ?_
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr ⟨t₀, by exact_mod_cast ht₀⟩
    push_cast at h2 ⊢; rw [sub_eq_zero.mp h2, one_pow, sub_self]
  have hξM_Γv : ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A)) - 1 ∈
      (IsLocalRing.maximalIdeal Rv ^ k₂) • Subalgebra.toSubmodule Γv := by
    have hA : ((aξ ^ M : Γ) : A) - 1 = (Q : ℤ) • (zξ : A) := by
      have hv := congrArg Subtype.val hzξ
      rw [Subalgebra.coe_sub, Subalgebra.coe_one, AddSubgroupClass.coe_zsmul] at hv; exact hv
    have h1 : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((aξ ^ M : Γ) : A) - 1 =
        (Q : Rv) • ((1 : Rv) ⊗ₜ[𝓞 ℚ] (zξ : A)) := by
      rw [show ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((aξ ^ M : Γ) : A)) - 1 =
          (1 : Rv) ⊗ₜ[𝓞 ℚ] (((aξ ^ M : Γ) : A) - 1) by rw [TensorProduct.tmul_sub]; rfl,
        hA, intCast_smul_tmul_rat v (Q : ℤ), Int.cast_natCast]
    have ha_pow : ∀ t : ℕ,
        ((aξ ^ t : Γ) : A) = ((cℤ * (p₀ : ℤ) ^ k₀) ^ t : ℤ) • ((ξ ^ t : Aˣ) : A) := fun t ↦ by
      induction t with
      | zero => simp
      | succ r ih =>
        rw [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] at ih ⊢
        rw [pow_succ, pow_succ, ih, haξ, ← Int.cast_smul_eq_zsmul ℚ,
          ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_smul_comm]
        push_cast; rw [← pow_succ, ← pow_succ]
    have h2 : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((aξ ^ M : Γ) : A) - (1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A) =
        (Q : Rv) • (sM • ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A))) := by
      rw [← TensorProduct.tmul_sub, ha_pow M, Units.val_pow_eq_pow_val,
        show ((cℤ * (p₀ : ℤ) ^ k₀) ^ M : ℤ) • ((ξ : A) ^ M) - (ξ : A) ^ M =
          (((cℤ * (p₀ : ℤ) ^ k₀) ^ M : ℤ) - 1) • ((ξ : A) ^ M) by rw [sub_smul, one_smul],
        hsM, mul_zsmul, intCast_smul_tmul_rat v (Q : ℤ), Int.cast_natCast]
      congr 1; rw [intCast_smul_tmul_rat v sM, Int.cast_smul_eq_zsmul]
    have hξM_mem : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A) ∈ Γv := by
      rw [Units.val_pow_eq_pow_val, tmul_one_pow]; exact Γv.pow_mem hξ_Γv M
    have hzξ_mem : (1 : Rv) ⊗ₜ[𝓞 ℚ] (zξ : A) ∈ Subalgebra.toSubmodule Γv := by
      rw [Subalgebra.toSubmodule_baseChange]; exact Submodule.tmul_mem_baseChange_of_mem 1 zξ.prop
    rw [show (1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A) - 1 =
        ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((aξ ^ M : Γ) : A) - 1) -
        ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((aξ ^ M : Γ) : A) - (1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A)) by abel,
      h1, h2]
    exact Submodule.sub_mem _ (Submodule.smul_mem_smul hQ_mem hzξ_mem)
      (Submodule.smul_mem_smul hQ_mem (Γv.zsmul_mem hξM_mem sM))
  have hD_map : ∀ u ∈ Subalgebra.toSubmodule Γv, (DΓ₁ : Rv) • u ∈ Λv := fun u hu ↦ by
    rw [Subalgebra.toSubmodule_baseChange, Submodule.baseChange_eq_span] at hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [smul_add]; exact Λv.add_mem ih₁ ih₂)
      (fun r _ _ ih ↦ by rw [smul_comm]; exact Λv.smul_mem ih r) hu
    rcases hx with ⟨y, hy, rfl⟩
    have hmem : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((DΓ₁ : ℚ) • y) ∈ Subalgebra.toSubmodule Λv := by
      rw [Subalgebra.toSubmodule_baseChange]
      exact Submodule.tmul_mem_baseChange_of_mem 1 (hDΓ_Λ y hy)
    rwa [natCast_smul_tmul_rat v DΓ₁] at hmem
  have hΓv_to_Λv : IsLocalRing.maximalIdeal Rv ^ k₂ • Subalgebra.toSubmodule Γv ≤
      IsLocalRing.maximalIdeal Rv ^ k₁ • Subalgebra.toSubmodule Λv := by
    rw [show IsLocalRing.maximalIdeal Rv ^ k₂ =
        IsLocalRing.maximalIdeal Rv ^ k₁ * IsLocalRing.maximalIdeal Rv ^ eΓ by rw [hk₂, pow_add],
      mul_smul]
    refine Submodule.smul_mono le_rfl (le_trans (Submodule.smul_mono heΓ le_rfl) ?_)
    rw [Submodule.smul_le]; intro r hr u hu
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp hr
    rw [mul_comm, mul_smul]; exact Λv.smul_mem (hD_map u hu) c'
  have hξM_mem_Λv : (1 : Rv) ⊗ₜ[𝓞 ℚ] ((ξ ^ M : Aˣ) : A) ∈ Λv := by
    simpa using Submodule.add_mem _ (Submodule.smul_le_right (hΓv_to_Λv hξM_Γv)) Λv.one_mem
  have hξq_mem_Λv : (1 : Rv) ⊗ₜ[𝓞 ℚ] (↑(ξ ^ (m * M)) : A) ∈ Λv := by
    rw [Units.val_pow_eq_pow_val, show m * M = M * m from mul_comm m M, pow_mul, tmul_one_pow]
    exact Λv.pow_mem (by simpa [Units.val_pow_eq_pow_val] using hξM_mem_Λv) m
  have hξqinv_mem_Λv :=
    tmul_inv_mem_baseChange_of_reducedNorm_one ℚ hΛ v (by simp [hξ_n]) hξq_mem_Λv
  have hη_mem_Λv : (1 : Rv) ⊗ₜ[𝓞 ℚ] (η₁ : A) ∈ Λv := by
    change (1 : Rv) ⊗ₜ[𝓞 ℚ] (η₁ : A) ∈ Subalgebra.toSubmodule Λv
    rw [Subalgebra.toSubmodule_baseChange]; exact Submodule.tmul_mem_baseChange_of_mem 1 hη₁_mem_Λ
  have hη_N2 : ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((η₁ ^ N₂ : Aˣ) : A)) - 1 ∈
      (IsLocalRing.maximalIdeal Rv ^ k₁) • Subalgebra.toSubmodule Λv := by
    have hA : ((η₁_Λ ^ N₂ : Λ) : A) - 1 = (Q : ℤ) • (zη₁ : A) := by
      have hv := congrArg Subtype.val hzη₁
      rw [Subalgebra.coe_sub, Subalgebra.coe_one, AddSubgroupClass.coe_zsmul] at hv; exact hv
    have hQ_k1 : (Q : Rv) ∈ IsLocalRing.maximalIdeal Rv ^ k₁ :=
      nat_mem_maximalIdeal_pow_of_prime_pow_dvd v hpv hv_p
        ((Nat.pow_dvd_pow pv (hk₂ ▸ Nat.le_add_right k₁ eΓ)).trans hdvdQ)
    have hzη_mem : (1 : Rv) ⊗ₜ[𝓞 ℚ] (zη₁ : A) ∈ Subalgebra.toSubmodule Λv := by
      rw [Subalgebra.toSubmodule_baseChange]; exact Submodule.tmul_mem_baseChange_of_mem 1 zη₁.prop
    rw [Units.val_pow_eq_pow_val, show (1 : Rv) ⊗ₜ[𝓞 ℚ] ((η₁ : A) ^ N₂) - 1 =
        (1 : Rv) ⊗ₜ[𝓞 ℚ] (((η₁_Λ ^ N₂ : Λ) : A) - 1) by
      rw [TensorProduct.tmul_sub, Subalgebra.coe_pow, hη₁_Λ]; rfl,
      hA, intCast_smul_tmul_rat v (Q : ℤ), Int.cast_natCast]
    exact Submodule.smul_mem_smul hQ_k1 hzη_mem
  have hη_N2p : ((1 : Rv) ⊗ₜ[𝓞 ℚ] ((η₁ ^ (N₂ * p₀ ^ j) : Aˣ) : A)) - 1 ∈
      (IsLocalRing.maximalIdeal Rv ^ k₁) • Subalgebra.toSubmodule Λv := by
    rw [Units.val_pow_eq_pow_val, pow_mul, tmul_one_pow]
    exact subalgebra_pow_sub_one_mem Λv _ (by rw [tmul_one_pow]; exact Λv.pow_mem hη_mem_Λv N₂)
      (by simpa [Units.val_pow_eq_pow_val] using hη_N2) (p₀ ^ j)
  have hw_conj := conj_mem_pow_smul_of_nat_smul Λ v w hw_Nw hwinv_Nw hew (hk₁ ▸ hη_N2p)
  have hz_sub : ((1 : Rv) ⊗ₜ[𝓞 ℚ] (z : A)) - 1 = ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑(ξ ^ (m * M)) : A)) *
      (((1 : Rv) ⊗ₜ[𝓞 ℚ] ((w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹ : Aˣ) : A)) - 1) *
      ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑(ξ ^ (m * M))⁻¹ : A)) := by
    have hξξ : ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑(ξ ^ (m * M)) : A)) *
        ((1 : Rv) ⊗ₜ[𝓞 ℚ] (↑(ξ ^ (m * M))⁻¹ : A)) = 1 := by
      rw [← tmul_one_mul, Units.mul_inv]; rfl
    simp only [hz, Units.val_mul, tmul_one_mul]; rw [mul_sub, mul_one, sub_mul, hξξ]
  rw [hz_sub]
  exact mul_mem_pow_smul_right Λv _ (mul_mem_pow_smul_left Λv _ hξq_mem_Λv hw_conj) hξqinv_mem_Λv

private lemma step7_outside_mem {A : Type} [Ring A] [Algebra ℚ A]
    (Λ : Subalgebra (𝓞 ℚ) A) (v : HeightOneSpectrum (𝓞 ℚ))
    (ξ w η₁ : Aˣ) (q N₂ p₀ j : ℕ) (hη₁ : (η₁ : A) ∈ Λ)
    (hw : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (w : A) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)
    (hwinv : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)
    (hξ : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (ξ : A) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)
    (hξinv : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑ξ⁻¹ : A) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) :
    (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ]
        ((ξ ^ q * (w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹) * (ξ ^ q)⁻¹ : Aˣ) : A) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ := by
  let Λv := Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ
  have hη_mem : (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (η₁ : A) ∈ Λv := by
    rw [← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hη₁
  simp only [Units.val_mul, ← inv_pow, Units.val_pow_eq_pow_val, tmul_one_mul, tmul_one_pow]
  exact Λv.mul_mem (Λv.mul_mem (Λv.pow_mem hξ q)
    (Λv.mul_mem (Λv.mul_mem hw (Λv.pow_mem hη_mem _)) hwinv)) (Λv.pow_mem hξinv q)

private lemma step7_near_transvection
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    (G : GL (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ)) (mG mGinv : ℕ)
    (hmG : ∀ r s, Valued.v (G.val r s) ≤ WithZero.exp (mG : ℤ))
    (hmGinv : ∀ r s, Valued.v (G.inv r s) ≤ WithZero.exp (mGinv : ℤ))
    (p₀ k₀ : ℕ) (hp₀ : Nat.Prime p₀) (hv₀_p : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)})
    (hvp₀ : Valued.v (p₀ : v₀.adicCompletion ℚ) = WithZero.exp (-1))
    (ξ : Aˣ) (hξ_n : TauCeti.Algebra.reducedNorm ℚ A (ξ : A) = 1)
    (Γ : Subalgebra ℤ A) (hΓ_ord : TauCeti.IntegralOrder.IsOrder ℚ Γ)
    (hξ_mem : (p₀ : ℚ) ^ k₀ • (ξ : A) ∈ Γ) (hξinv_mem : (p₀ : ℚ) ^ k₀ • (↑ξ⁻¹ : A) ∈ Γ)
    (DΓ₁ : ℕ) (hDΓ₁_pos : 0 < DΓ₁) (hDΓ_Λ : ∀ y ∈ Γ, (DΓ₁ : ℚ) • y ∈ Λ)
    (d : Fin (TauCeti.Algebra.deg ℚ A) → (v₀.adicCompletion ℚ)ˣ)
    (hd_diag : (G.val)⁻¹ * e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (ξ : A)) * G.val =
      diagonal fun i ↦ (d i : v₀.adicCompletion ℚ))
    (a₀ : ℕ) (ha₀_pos : 0 < a₀)
    (hd₀_val : Valued.v (d ⟨0, by omega⟩ : v₀.adicCompletion ℚ) = WithZero.exp (-(a₀ : ℤ)))
    (hd₁_val : Valued.v (d ⟨1, by omega⟩ : v₀.adicCompletion ℚ) = WithZero.exp (a₀ : ℤ))
    (hd_rest1 : ∀ i : Fin (TauCeti.Algebra.deg ℚ A), 2 ≤ i.val →
      Valued.v (d i : v₀.adicCompletion ℚ) = 1)
    (η₁ : Aˣ) (hη₁_norm : TauCeti.Algebra.reducedNorm ℚ A (η₁ : A) = 1)
    (hη₁_mem_Λ : (η₁ : A) ∈ Λ) (hη₁_inv_mem_Λ : (↑η₁⁻¹ : A) ∈ Λ)
    (L₀ : Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
      (v₀.adicCompletion ℚ))
    (hL₀_lim : ∀ N₂ : ℕ, 0 < N₂ → ∀ i j,
      Filter.Tendsto (fun m ↦ ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (η₁ : A)) ^
          (N₂ * p₀ ^ m) - 1) i j) / (p₀ : v₀.adicCompletion ℚ) ^ m)
        Filter.atTop (nhds ((N₂ : v₀.adicCompletion ℚ) * L₀ i j)))
    (w : Aˣ) (Nw : ℕ) (hNw_pos : 0 < Nw) (hw_Nw : (Nw : ℚ) • (w : A) ∈ Λ)
    (hwinv_Nw : (Nw : ℚ) • (↑w⁻¹ : A) ∈ Λ)
    (hL₁_ne : (G.inv * (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (w : A)) * L₀ *
      e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (↑w⁻¹ : A))) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (sΓ : Finset Γ)
    (hfin_bad : {v : HeightOneSpectrum (𝓞 ℚ) |
      ¬ ((∀ g ∈ sΓ, (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (g : A) ∈
            Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (w : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (ξ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑ξ⁻¹ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)}.Finite)
    (S' : Finset (HeightOneSpectrum (𝓞 ℚ))) (hv₀S' : v₀ ∉ S') (k' : ℕ) :
    ∃ (c : v₀.adicCompletionIntegers ℚ) (z : Aˣ), Valued.v (c : v₀.adicCompletion ℚ) = 1 ∧
      TauCeti.Algebra.reducedNorm ℚ A (z : A) = 1 ∧
      (∀ i j, Valued.v ((e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (z : A)) -
          G.val * Matrix.transvection (⟨1, by omega⟩ : Fin (TauCeti.Algebra.deg ℚ A))
            ⟨0, by omega⟩ (c : v₀.adicCompletion ℚ) * G.inv) i j) ≤
        WithZero.exp (-(k' : ℤ))) ∧
      (∀ v ∈ S', ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (z : A)) - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k') •
          Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S' → v ≠ v₀ →
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (z : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) := by
  classical
  let E₀ := v₀.adicCompletion ℚ; let n := TauCeti.Algebra.deg ℚ A
  have : NeZero n := ⟨by omega⟩; let CG : ℕ := mG + mGinv
  let Y : Matrix (Fin n) (Fin n) E₀ := e₀ ((1 : E₀) ⊗ₜ[ℚ] (η₁ : A))
  let L₁ : Matrix (Fin n) (Fin n) E₀ :=
    G.inv * (e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) * L₀ * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A))) * G.val
  let S₁ : Finset (HeightOneSpectrum (𝓞 ℚ)) := (S' ∪ hfin_bad.toFinset).erase v₀
  have hv₀S₁ : v₀ ∉ S₁ := Finset.notMem_erase _ _
  have hS'_sub : S' ⊆ S₁ :=
    fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv₀S' (h ▸ hv), Finset.mem_union_left _ hv⟩
  choose ew hew using fun v ↦ exists_pow_maximalIdeal_le_span_nat_rat v hNw_pos
  choose eΓ heΓ using fun v ↦ exists_pow_maximalIdeal_le_span_nat_rat v hDΓ₁_pos
  choose pv hpv hv_p using exists_prime_asIdeal_eq_span_rat
  let k₁ : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦ k' + 2 * ew v
  let k₂ : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦ k₁ v + eΓ v
  let Q : ℕ := ∏ v ∈ S₁, pv v ^ k₂ v
  have hQ_pos : 0 < Q := Finset.prod_pos fun v _ ↦ pow_pos (hpv v).pos _
  have hcoprime : Nat.Coprime (p₀ ^ k₀) Q := Nat.Coprime.pow_left k₀
    (Nat.Coprime.prod_right fun v hv ↦ Nat.Coprime.pow_right _ (hp₀.coprime_iff_not_dvd.mpr
      fun hdvd ↦ hv₀S₁ (HeightOneSpectrum.ext ((hv_p v).trans (by
        rw [((Nat.prime_dvd_prime_iff_eq hp₀ (hpv v)).mp hdvd).symm, ← hv₀_p])) ▸ hv)))
  let cℤ : ℤ := (((p₀ ^ k₀ : ℕ) : ZMod Q)⁻¹).val
  obtain ⟨t₀, ht₀⟩ : ∃ t : ℤ, cℤ * (p₀ : ℤ) ^ k₀ - 1 = (Q : ℤ) * t := by
    have : NeZero Q := ⟨hQ_pos.ne'⟩; refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp ?_
    push_cast; simpa [cℤ, ZMod.natCast_zmod_val] using sub_eq_zero.mpr
      (ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcoprime))
  have : Module.Finite ℤ Γ := hΓ_ord.finite
  let aξ : Γ := ⟨(cℤ * (p₀ : ℤ) ^ k₀) • (ξ : A), by
    rw [mul_zsmul]; exact Γ.zsmul_mem (by simpa [← Int.cast_smul_eq_zsmul ℚ] using hξ_mem) cℤ⟩
  let bξ : Γ := ⟨(cℤ * (p₀ : ℤ) ^ k₀) • (↑ξ⁻¹ : A), by
    rw [mul_zsmul]; exact Γ.zsmul_mem (by simpa [← Int.cast_smul_eq_zsmul ℚ] using hξinv_mem) cℤ⟩
  have habξ : ∃ y : Γ, aξ * bξ - 1 = (Q : ℤ) • y := by
    refine ⟨(t₀ * (cℤ * (p₀ : ℤ) ^ k₀ + 1)) • 1, Subtype.ext ?_⟩
    change (aξ : A) * (bξ : A) - 1 = (Q : ℤ) • ((t₀ * (cℤ * (p₀ : ℤ) ^ k₀ + 1)) • (1 : A))
    dsimp only [aξ, bξ]
    have hsq : (cℤ * (p₀ : ℤ) ^ k₀) * (cℤ * (p₀ : ℤ) ^ k₀) - 1 =
        (Q : ℤ) * (t₀ * (cℤ * (p₀ : ℤ) ^ k₀ + 1)) := by
      rw [show cℤ * (p₀ : ℤ) ^ k₀ = (Q : ℤ) * t₀ + 1 by linarith]; ring
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_smul_comm,
      Units.mul_inv, ← Int.cast_mul,
      show (((cℤ * (p₀ : ℤ) ^ k₀) * (cℤ * (p₀ : ℤ) ^ k₀) : ℤ) : ℚ) • (1 : A) - 1 =
        (((cℤ * (p₀ : ℤ) ^ k₀) * (cℤ * (p₀ : ℤ) ^ k₀) - 1 : ℤ) : ℚ) • (1 : A) by
        rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul],
      hsq, ← mul_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨M, hM_pos, zξ, hzξ⟩ := exists_pow_sub_one_mem_nat_smul hQ_pos habξ
  let η₁_Λ : Λ := ⟨(η₁ : A), hη₁_mem_Λ⟩; let η₁inv_Λ : Λ := ⟨(↑η₁⁻¹ : A), hη₁_inv_mem_Λ⟩
  have : Module.Finite (𝓞 ℚ) Λ := hΛ.finite
  have : Module.Finite ℤ (𝓞 ℚ) := Module.Finite.of_surjective
    Rat.ringOfIntegersEquiv.symm.toAddMonoidHom.toIntLinearMap
    Rat.ringOfIntegersEquiv.symm.surjective
  have : Module.Finite ℤ Λ := Module.Finite.trans (𝓞 ℚ) Λ
  obtain ⟨N₂, hN₂_pos, zη₁, hzη₁⟩ := exists_pow_sub_one_mem_nat_smul hQ_pos (S := Λ)
    (a := η₁_Λ) (b := η₁inv_Λ) ⟨0, Subtype.ext (by simp [η₁_Λ, η₁inv_Λ])⟩
  let Lconj : Matrix (Fin n) (Fin n) E₀ := G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A))
  let Rconj : Matrix (Fin n) (Fin n) E₀ := e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) * G.val
  let T : ℕ → Matrix (Fin n) (Fin n) E₀ := fun j ↦
    G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] ((w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹ : Aˣ) : A)) * G.val - 1
  have hT_eq : ∀ j, T j = Lconj * (Y ^ (N₂ * p₀ ^ j) - 1) * Rconj := fun j ↦ by
    have hLR : Lconj * Rconj = 1 := by
      have hww : e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) = 1 := by
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, Units.mul_inv,
          ← Algebra.TensorProduct.one_def, map_one]
      dsimp only [Lconj, Rconj]; rw [mul_assoc, ← mul_assoc (e₀ _), hww, one_mul, G.inv_val]
    have hmid : e₀ ((1 : E₀) ⊗ₜ[ℚ] ((w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹ : Aˣ) : A)) =
        e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) * Y ^ (N₂ * p₀ ^ j) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) := by
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Y, ← map_pow, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_pow, one_pow]
    dsimp only [T]; rw [hmid, mul_sub, sub_mul, mul_one, hLR]
    dsimp only [Lconj, Rconj]; simp only [mul_assoc]
  have hT_lim : ∀ i l : Fin n,
      Filter.Tendsto (fun j ↦ (T j i l) / (p₀ : E₀) ^ j) Filter.atTop
        (nhds ((N₂ : E₀) * L₁ i l)) := fun i l ↦ by
    have hmul_entry : ∀ X : Matrix (Fin n) (Fin n) E₀, (Lconj * X * Rconj) i l =
          ∑ r : Fin n, ∑ s : Fin n, (Lconj i r * Rconj s l) * X r s := fun X ↦ by
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_apply, Finset.sum_mul],
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hterm : ∀ j, (T j i l) / (p₀ : E₀) ^ j = ∑ r : Fin n, ∑ s : Fin n,
          (Lconj i r * Rconj s l) * ((Y ^ (N₂ * p₀ ^ j) - 1) r s / (p₀ : E₀) ^ j) := fun j ↦ by
      rw [hT_eq j, hmul_entry, Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    have hL₁_eq : (N₂ : E₀) * L₁ i l =
        ∑ r : Fin n, ∑ s : Fin n, (Lconj i r * Rconj s l) * ((N₂ : E₀) * L₀ r s) := by
      rw [show L₁ = Lconj * L₀ * Rconj by dsimp only [L₁, Lconj, Rconj]; simp only [mul_assoc],
        hmul_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    simp_rw [hterm]; rw [hL₁_eq]
    refine tendsto_finset_sum_rat Finset.univ _ _ fun r _ ↦
      tendsto_finset_sum_rat Finset.univ _ _ fun s _ ↦ (hL₀_lim N₂ hN₂_pos r s).const_mul _
  have hN₂L₁_ne : (N₂ : E₀) * L₁ ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN₂_pos.ne') hL₁_ne
  obtain ⟨u₁, hu₁⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr hN₂L₁_ne)
  let b : ℤ := Multiplicative.toAdd u₁
  have hb_eq : Valued.v ((N₂ : E₀) * L₁ ⟨1, by omega⟩ ⟨0, by omega⟩) = WithZero.exp b := hu₁.symm
  obtain ⟨J₁, hJ₁⟩ := (tendsto_iff_valued_lt_rat v₀ _ _).mp
    (hT_lim ⟨1, by omega⟩ ⟨0, by omega⟩) b
  obtain ⟨mL₁, hmL₁⟩ := matVal_exists_bound ((N₂ : E₀) • L₁)
  choose J₂ hJ₂ using fun p : Fin n × Fin n ↦
    by simpa using (tendsto_iff_valued_lt_rat v₀ _ _).mp (hT_lim p.1 p.2) 0
  let J₀ : ℕ := max J₁ (Finset.univ.sup J₂)
  let m : ℕ := J₀ + (-b).toNat + mL₁ + k' + CG + 1
  let q : ℕ := m * M
  let j_int : ℤ := 2 * (a₀ : ℤ) * (q : ℤ) + b
  have hj_ge : (J₀ : ℤ) ≤ j_int := by
    have hm_ge : (J₀ : ℤ) + (-b) + 1 ≤ (m : ℤ) := by dsimp only [m]; omega
    have hq_ge : (m : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right m hM_pos
    have ha₀q : (q : ℤ) ≤ (a₀ : ℤ) * (q : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left q ha₀_pos
    dsimp only [j_int]; linarith
  let j : ℕ := j_int.toNat
  have hj_eq : (j : ℤ) = j_int := Int.toNat_of_nonneg (by omega)
  have hj_J₀ : J₀ ≤ j := by omega
  have hp₀_ne : (p₀ : E₀) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne_zero
  have hT10_val : Valued.v (T j ⟨1, by omega⟩ ⟨0, by omega⟩) = WithZero.exp (b - (j : ℤ)) := by
    have hdiff : Valued.v (T j ⟨1, by omega⟩ ⟨0, by omega⟩ / (p₀ : E₀) ^ j -
        (N₂ : E₀) * L₁ ⟨1, by omega⟩ ⟨0, by omega⟩) <
        Valued.v ((N₂ : E₀) * L₁ ⟨1, by omega⟩ ⟨0, by omega⟩) := by
      rw [hb_eq]; exact hJ₁ j (le_trans (le_max_left _ _) hj_J₀)
    have hdiv : Valued.v (T j ⟨1, by omega⟩ ⟨0, by omega⟩ / (p₀ : E₀) ^ j) = WithZero.exp b := by
      have h1 := Valuation.map_add_eq_of_lt_right (Valued.v (R := E₀)) hdiff
      rw [sub_add_cancel] at h1; exact h1.trans hb_eq
    rw [← div_mul_cancel₀ (T j ⟨1, by omega⟩ ⟨0, by omega⟩) (pow_ne_zero j hp₀_ne), map_mul,
      hdiv, map_pow, hvp₀, exp_pow, exp_mul_exp]; congr 1; ring
  have hT_bd : ∀ i l, Valued.v (T j i l) ≤ WithZero.exp ((mL₁ : ℤ) - (j : ℤ)) := fun i l ↦ by
    have hdiff := hJ₂ (i, l) j (le_trans (Finset.le_sup (Finset.mem_univ (i, l)))
      (le_trans (le_max_right _ _) hj_J₀))
    have hdiv_le : Valued.v (T j i l / (p₀ : E₀) ^ j) ≤ WithZero.exp (mL₁ : ℤ) := by
      rw [show T j i l / (p₀ : E₀) ^ j =
          (T j i l / (p₀ : E₀) ^ j - (N₂ : E₀) * L₁ i l) + (N₂ : E₀) * L₁ i l by ring]
      exact (Valuation.map_add _ _ _).trans (max_le
        (le_of_lt hdiff |>.trans (WithZero.exp_le_exp.mpr (by omega))) (by simpa using hmL₁ i l))
    rw [← div_mul_cancel₀ (T j i l) (pow_ne_zero j hp₀_ne), map_mul, map_pow, hvp₀, exp_pow]
    exact (mul_le_mul' hdiv_le le_rfl).trans (by
      rw [exp_mul_exp]; exact WithZero.exp_le_exp.mpr (by omega))
  let z : Aˣ := ξ ^ q * (w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹) * (ξ ^ q)⁻¹
  have hz_norm : TauCeti.Algebra.reducedNorm ℚ A (z : A) = 1 := by
    have hξinv_n : TauCeti.Algebra.reducedNorm ℚ A (↑(ξ ^ q)⁻¹ : A) = 1 := by
      have h1 : TauCeti.Algebra.reducedNorm ℚ A (↑(ξ ^ q) : A) *
          TauCeti.Algebra.reducedNorm ℚ A (↑(ξ ^ q)⁻¹ : A) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [Units.val_pow_eq_pow_val, map_pow, hξ_n, one_pow, one_mul] at h1; exact h1
    simp only [z, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, hξ_n, one_pow,
      hη₁_norm, one_mul, mul_one, hξinv_n]
    rw [← map_mul, Units.mul_inv, map_one]
  let U : Matrix (Fin n) (Fin n) E₀ := G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) * G.val - 1
  have hU_eq : ∀ i l, U i l = ((d i : E₀) / (d l : E₀)) ^ q * T j i l := fun i l ↦ by
    have hdiag_q : G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q) : A)) * G.val =
        diagonal (fun i ↦ (d i : E₀) ^ q) := by
      have hpow : (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (ξ : A)) * G.val) ^ q =
          G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] ((ξ : A) ^ q)) * G.val := by
        induction q with
        | zero =>
          rw [pow_zero, pow_zero, ← Algebra.TensorProduct.one_def, map_one, mul_one]
          exact G.inv_val.symm
        | succ s ih =>
          rw [pow_succ, ih, pow_succ, show (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] ((ξ : A) ^ s)) * G.val) *
              (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (ξ : A)) * G.val) = G.inv * (e₀ ((1 : E₀) ⊗ₜ[ℚ]
                ((ξ : A) ^ s)) * (G.val * G.inv) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (ξ : A))) * G.val by
              noncomm_ring,
            G.val_inv, mul_one, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [Units.val_pow_eq_pow_val, ← hpow, ← Matrix.inv_eq_left_inv G.inv_val, hd_diag,
        Matrix.diagonal_pow]; rfl
    have hdiag_inv_q : G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A)) * G.val =
        diagonal (fun i ↦ ((d i : E₀) ^ q)⁻¹) := by
      have hmul1 : diagonal (fun i ↦ (d i : E₀) ^ q) *
          (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A)) * G.val) = 1 := by
        rw [← hdiag_q, show (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q) : A)) * G.val) *
            (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A)) * G.val) = G.inv * (e₀ ((1 : E₀) ⊗ₜ[ℚ]
              (↑(ξ ^ q) : A)) * (G.val * G.inv) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A))) * G.val
            by noncomm_ring, G.val_inv, mul_one, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, Units.mul_inv, ← Algebra.TensorProduct.one_def, map_one, mul_one, G.inv_val]
      have hmul2 :
          diagonal (fun i ↦ ((d i : E₀) ^ q)⁻¹) * diagonal (fun i ↦ (d i : E₀) ^ q) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ ((d i : E₀) ^ q)⁻¹ * (d i : E₀) ^ q) =
          fun _ ↦ 1 from funext fun r ↦ inv_mul_cancel₀ (pow_ne_zero q (d r).ne_zero),
          Matrix.diagonal_one]
      rw [← one_mul (G.inv * _ * G.val), ← hmul2, mul_assoc, hmul1, mul_one]
    have hU_conj : U = diagonal (fun r ↦ (d r : E₀) ^ q) * T j *
        diagonal (fun s ↦ ((d s : E₀) ^ q)⁻¹) := by
      have hGG : ∀ X : Matrix (Fin n) (Fin n) E₀, G.val * (G.inv * X) = X :=
        fun X ↦ by rw [← mul_assoc, G.val_inv, one_mul]
      have hz_mid : G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) * G.val =
          (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q) : A)) * G.val) * (T j + 1) *
          (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A)) * G.val) := by
        rw [show e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) = e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q) : A)) *
              e₀ ((1 : E₀) ⊗ₜ[ℚ] ((w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹ : Aˣ) : A)) *
              e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑(ξ ^ q)⁻¹ : A)) by
            simp only [z, Units.val_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul],
          show T j + 1 = G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] ((w * η₁ ^ (N₂ * p₀ ^ j) * w⁻¹ : Aˣ) : A)) *
            G.val by simp [T]]
        simp only [mul_assoc, hGG]
      dsimp only [U]
      rw [hz_mid, hdiag_q, hdiag_inv_q, mul_add, add_mul, mul_one, Matrix.diagonal_mul_diagonal,
        show (fun r ↦ (d r : E₀) ^ q * ((d r : E₀) ^ q)⁻¹) = fun _ ↦ 1 from
          funext fun r ↦ mul_inv_cancel₀ (pow_ne_zero q (d r).ne_zero),
        Matrix.diagonal_one, add_sub_cancel_right]
    rw [hU_conj, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [div_eq_mul_inv]; ring
  have hU10_val : Valued.v (U ⟨1, by omega⟩ ⟨0, by omega⟩) = 1 := by
    rw [hU_eq, map_mul, map_pow, map_div₀, hd₁_val, hd₀_val, hT10_val]
    have hdiv : WithZero.exp (a₀ : ℤ) / WithZero.exp (-(a₀ : ℤ)) =
        WithZero.exp (2 * (a₀ : ℤ)) := by
      rw [div_eq_mul_inv, exp_inv, neg_neg, exp_mul_exp]; congr 1; ring
    rw [hdiv, exp_pow, exp_mul_exp]; congr 1; rw [hj_eq]; dsimp only [j_int]; ring
  let c : v₀.adicCompletionIntegers ℚ := ⟨U ⟨1, by omega⟩ ⟨0, by omega⟩, le_of_eq hU10_val⟩
  have hU_off : ∀ i l, ¬ (i = ⟨1, by omega⟩ ∧ l = ⟨0, by omega⟩) →
      Valued.v (U i l) ≤ WithZero.exp (-((k' + CG : ℕ) : ℤ)) := fun i l hil ↦ by
    have hd_le : Valued.v ((d i : E₀) / (d l : E₀)) ≤ WithZero.exp (a₀ : ℤ) := by
      rw [map_div₀, div_eq_mul_inv]
      have hi_le : ∀ r : Fin n, Valued.v (d r : E₀) ≤ WithZero.exp (a₀ : ℤ) := fun r ↦ by
        rcases (show r.val = 0 ∨ r.val = 1 ∨ 2 ≤ r.val by omega) with hr | hr | hr
        · rw [show r = ⟨0, by omega⟩ from Fin.ext hr, hd₀_val]
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [show r = ⟨1, by omega⟩ from Fin.ext hr, hd₁_val]
        · rw [hd_rest1 r hr]; exact WithZero.exp_le_exp.mpr (by omega)
      have hl_le : ∀ r : Fin n, (Valued.v (d r : E₀))⁻¹ ≤ WithZero.exp (a₀ : ℤ) := fun r ↦ by
        rcases (show r.val = 0 ∨ r.val = 1 ∨ 2 ≤ r.val by omega) with hr | hr | hr
        · rw [show r = ⟨0, by omega⟩ from Fin.ext hr, hd₀_val, exp_inv, neg_neg]
        · rw [show r = ⟨1, by omega⟩ from Fin.ext hr, hd₁_val, exp_inv]
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [hd_rest1 r hr, inv_one]; exact WithZero.exp_le_exp.mpr (by omega)
      by_cases hi1 : i.val = 1
      · have hl0 : l.val ≠ 0 := fun h0 ↦ hil ⟨Fin.ext hi1, Fin.ext h0⟩
        have hl_ge1 : (Valued.v (d l : E₀))⁻¹ ≤ 1 := by
          rcases (show l.val = 1 ∨ 2 ≤ l.val by omega) with hl | hl
          · rw [show l = ⟨1, by omega⟩ from Fin.ext hl, hd₁_val, exp_inv]
            exact WithZero.exp_le_exp.mpr (by omega)
          · rw [hd_rest1 l hl, inv_one]
        exact (mul_le_mul' (hi_le i) hl_ge1).trans (by rw [mul_one])
      · have hi_le1 : Valued.v (d i : E₀) ≤ 1 := by
          rcases (show i.val = 0 ∨ 2 ≤ i.val by omega) with hi | hi
          · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, hd₀_val]
            exact WithZero.exp_le_exp.mpr (by omega)
          · rw [hd_rest1 i hi]
        exact (mul_le_mul' hi_le1 (hl_le l)).trans (by rw [one_mul])
    rw [hU_eq, map_mul, map_pow]
    refine (mul_le_mul' (pow_le_pow_left' hd_le q) (hT_bd i l)).trans ?_
    rw [exp_pow, exp_mul_exp]; refine WithZero.exp_le_exp.mpr ?_
    have ha₀q : (q : ℤ) ≤ (a₀ : ℤ) * (q : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left q ha₀_pos
    have hm_le : (m : ℤ) ≤ (q : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_right m hM_pos
    dsimp only [m] at hm_le; rw [hj_eq]; dsimp only [j_int]
    have hb_abs : -b ≤ ((-b).toNat : ℤ) := by omega
    push_cast at hm_le ⊢; rw [mul_comm (q : ℤ) (a₀ : ℤ)]; linarith
  have hvS₁_congr : ∀ v ∈ S₁, ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (z : A)) - 1 ∈
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k') •
        Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) :=
    fun v hvS₁ ↦ step7_local_congruence Λ hΛ v₀ v (fun h ↦ hv₀S₁ (h ▸ hvS₁)) hp₀ hv₀_p
      (hpv v) (hv_p v) rfl rfl hQ_pos (Finset.dvd_prod_of_mem (fun x ↦ pv x ^ k₂ x) hvS₁)
      cℤ t₀ ht₀ Γ ξ hξ_n hξ_mem aξ rfl zξ hzξ (heΓ v) hDΓ_Λ η₁ hη₁_mem_Λ N₂ j
      η₁_Λ rfl zη₁ hzη₁ w hw_Nw hwinv_Nw (hew v) z rfl
  refine ⟨c, z, hU10_val, hz_norm, fun i l ↦ ?_, fun v hv ↦ hvS₁_congr v (hS'_sub hv),
      fun v hv hv0 ↦ ?_⟩
  · have hconj_diff : e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) -
        G.val * Matrix.transvection ⟨1, by omega⟩ ⟨0, by omega⟩ (c : E₀) * G.inv =
        G.val * (U - Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ (c : E₀)) * G.inv := by
      have h1 : G.val * (U + 1) * G.inv = e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) := by
        rw [show U + 1 = G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) * G.val by simp [U],
          show G.val * (G.inv * e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) * G.val) * G.inv =
            (G.val * G.inv) * e₀ ((1 : E₀) ⊗ₜ[ℚ] (z : A)) * (G.val * G.inv) by noncomm_ring,
          G.val_inv, one_mul, mul_one]
      rw [← h1, Matrix.transvection]; noncomm_ring
    have hU_sub : ∀ r s : Fin n,
        Valued.v ((U - Matrix.single (⟨1, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) (c : E₀))
          r s) ≤ WithZero.exp (-((k' + CG : ℕ) : ℤ)) := fun r s ↦ by
      by_cases hrs : r = ⟨1, by omega⟩ ∧ s = ⟨0, by omega⟩
      · rcases hrs with ⟨rfl, rfl⟩
        rw [Matrix.sub_apply, Matrix.single_apply_same]; dsimp only [c]; rw [sub_self, map_zero]
        exact zero_le
      · rw [Matrix.sub_apply, Matrix.single_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ hrs, sub_zero]
        exact hU_off r s hrs
    rw [hconj_diff]; exact matVal_mul₃_le hmG hU_sub hmGinv (by omega) i l
  · by_cases hvS₁ : v ∈ S₁
    · have h1 := Submodule.add_mem _ (Submodule.smul_le_right (hvS₁_congr v hvS₁))
        (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ).one_mem
      rwa [sub_add_cancel] at h1
    · have hv_good : v ∉ hfin_bad.toFinset :=
        fun h ↦ hvS₁ (Finset.mem_erase.mpr ⟨hv0, Finset.mem_union_right _ h⟩)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv_good
      rcases hv_good with ⟨_, hw_mem, hwinv_mem, hξ_mem_v, hξinv_mem_v⟩
      exact step7_outside_mem Λ v ξ w η₁ q N₂ p₀ j hη₁_mem_Λ hw_mem hwinv_mem
        hξ_mem_v hξinv_mem_v

private theorem exists_norm_one_approx_single_split_place_zero
    (A : Type) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    (g₀ : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (hv₀S : v₀ ∉ S) (k : ℕ) :
    ∃ x : Aˣ, TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      (∀ i j, ∃ z ∈ IsLocalRing.maximalIdeal (v₀.adicCompletionIntegers ℚ) ^ k,
        (z : v₀.adicCompletion ℚ) =
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g₀.val) i j) ∧
      (∀ v ∈ S, ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) - 1 ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
          Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S → v ≠ v₀ →
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) := by
  classical
  let E₀ := v₀.adicCompletion ℚ; let n := TauCeti.Algebra.deg ℚ A
  have hn1 : 1 ≤ n := by omega
  have : NeZero n := ⟨by omega⟩; let H0 := splitApproxSubgroup A Λ hΛ v₀ e₀
  -- Step 3: Apply the Eichler splitting-subfield theorem at `v₀`.
  obtain ⟨η, ξ, Γ, p₀, k₀, G, d, hη_n, hη_int, hη_inf, hξ_n, hΓ_ord, hp₀, hp₀_mem, hξ_mem,
      hξinv_mem, hd_diag, hd₀, hd₁, hd_prod, hd_rest⟩ :=
    exists_splitting_subfield_eichler_rat A hn hE v₀ e₀
  have hv₀_p : v₀.asIdeal = Ideal.span {(p₀ : 𝓞 ℚ)} := by
    obtain ⟨q₀, hq₀, hvq₀⟩ := exists_prime_asIdeal_eq_span_rat v₀
    obtain ⟨c, hc⟩ := (hvq₀ ▸ Ideal.mem_span_singleton.mp) hp₀_mem
    have h1 := congrArg Rat.ringOfIntegersEquiv hc; simp only [map_natCast, map_mul] at h1
    have hqp : q₀ = p₀ := ((Nat.dvd_prime hp₀).mp
      (Int.natCast_dvd_natCast.mp ⟨Rat.ringOfIntegersEquiv c, h1⟩)).resolve_left hq₀.ne_one
    rw [hvq₀, hqp]
  have hvp₀ : Valued.v (p₀ : E₀) = WithZero.exp (-1) := valued_p_eq_exp_neg_one_rat v₀ hp₀ hv₀_p
  have heq_val := ValuativeRel.isEquiv (ValuativeRel.valuation E₀) (Valued.v (R := E₀))
  have hd₀_lt : Valued.v (d ⟨0, by omega⟩ : E₀) < 1 := by
    rwa [← map_one (Valued.v (R := E₀)), ← heq_val.lt_iff_lt, map_one]
  have hd_mul1 : Valued.v (d ⟨0, by omega⟩ : E₀) * Valued.v (d ⟨1, by omega⟩ : E₀) = 1 := by
    rw [← map_mul, ← map_one (Valued.v (R := E₀))]
    exact le_antisymm (by rw [← heq_val.le_iff_le, map_mul, map_one]; exact le_of_eq hd_prod)
      (by rw [← heq_val.le_iff_le, map_mul, map_one]; exact ge_of_eq hd_prod)
  have hd_rest1 : ∀ i : Fin n, 2 ≤ i.val → Valued.v (d i : E₀) = 1 := fun i hi ↦ le_antisymm
    (by rw [← map_one (Valued.v (R := E₀)), ← heq_val.le_iff_le, map_one]; exact (hd_rest i hi).le)
    (by rw [← map_one (Valued.v (R := E₀)), ← heq_val.le_iff_le, map_one]; exact (hd_rest i hi).ge)
  obtain ⟨u₀, hu₀⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr (d ⟨0, by omega⟩).ne_zero)
  let a₀ : ℕ := (-Multiplicative.toAdd u₀).toNat
  have ha₀_pos : 0 < a₀ := by
    have hlt : Multiplicative.toAdd u₀ < 0 := WithZero.coe_lt_coe.mp (hu₀ ▸ hd₀_lt); omega
  have hd₀_val : Valued.v (d ⟨0, by omega⟩ : E₀) = WithZero.exp (-(a₀ : ℤ)) := by
    rw [← hu₀]; exact congrArg WithZero.coe (Multiplicative.toAdd.injective (by
      change Multiplicative.toAdd u₀ = -(a₀ : ℤ); omega))
  have hd₁_val : Valued.v (d ⟨1, by omega⟩ : E₀) = WithZero.exp (a₀ : ℤ) := by
    have h1 := hd_mul1; rw [hd₀_val] at h1
    have h2 := congrArg ((WithZero.exp (-(a₀ : ℤ)))⁻¹ * ·) h1
    rwa [← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul, mul_one, exp_inv, neg_neg]
      at h2
  -- Step 4: Replace `η` by a power `η₁ = η ^ N₁` in `Λ` with `e₀(1 ⊗ₜ η₁) - 1 ∈ p₀^2 • M_n(R₀)`.
  obtain ⟨η₁, hη₁_norm, _, hη₁_mem_Λ, hη₁_inv_mem_Λ, hY_ne, hY2⟩ :=
    exists_eta_pow_order A Λ hΛ v₀ e₀ hp₀ hv₀_p η hη_n hη_int hη_inf
  let Y : Matrix (Fin n) (Fin n) E₀ := e₀ ((1 : E₀) ⊗ₜ[ℚ] (η₁ : A))
  have hY_det : Y.det = 1 := by
    rw [← TauCeti.Algebra.reducedNorm_matrix E₀ Y]; dsimp only [Y]
    rw [TauCeti.Algebra.reducedNorm_algEquiv, TauCeti.Algebra.reducedNorm_includeRight, hη₁_norm,
      map_one]
  -- Step 5: Obtain the `p₀`-adic logarithm limit `L₀`.
  obtain ⟨L₀, hL₀_ne, hL₀_tr, hL₀_lim⟩ := exists_padic_log_limit v₀ hp₀ hv₀_p hn Y hY_det hY_ne hY2
  -- Step 6: Find `w : Aˣ` so that `(G⁻¹ * e₀(1 ⊗ₜ w) * L₀ * e₀(1 ⊗ₜ w⁻¹) * G) 1 0 ≠ 0`.
  obtain ⟨P, hP⟩ := exists_gl_conj_one_zero_ne_zero hn hL₀_ne hL₀_tr
  let U : GL (Fin n) E₀ := G * P
  have hU_ne : (G.inv * (U.val * L₀ * U.inv) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    have hinv : U.inv = P.inv * G.inv := by
      change ((U⁻¹ : GL (Fin n) E₀) : Matrix (Fin n) (Fin n) E₀) =
        (P⁻¹ : GL (Fin n) E₀).val * (G⁻¹ : GL (Fin n) E₀).val
      dsimp only [U]; rw [_root_.mul_inv_rev, Units.val_mul]
    rw [show U.val = G.val * P.val from Units.val_mul G P, hinv,
      show G.inv * (G.val * P.val * L₀ * (P.inv * G.inv)) * G.val =
        (G.inv * G.val) * P.val * L₀ * P.inv * (G.inv * G.val) by noncomm_ring,
      G.inv_val, one_mul, mul_one]; exact hP
  obtain ⟨uL, huL⟩ := WithZero.ne_zero_iff_exists.mp
    ((Valuation.ne_zero_iff (Valued.v (R := E₀))).mpr hU_ne)
  let bL : ℤ := Multiplicative.toAdd uL
  have hU_val : Valued.v ((G.inv * (U.val * L₀ * U.inv) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩) =
      WithZero.exp bL := huL.symm
  obtain ⟨mG, hmG⟩ := matVal_exists_bound G.val; obtain ⟨mGinv, hmGinv⟩ := matVal_exists_bound G.inv
  obtain ⟨mL₀, hmL₀⟩ := matVal_exists_bound L₀; obtain ⟨mU, hmU⟩ := matVal_exists_bound U.val
  obtain ⟨mUinv, hmUinv⟩ := matVal_exists_bound U.inv
  let mW := max (max mG mGinv) (max mL₀ (max mU mUinv))
  let kW : ℕ := (-bL).toNat + 3 * mW + mL₀ + 2
  obtain ⟨w, hw_v, hwinv_v⟩ := exists_unit_approx_gl A hn1 v₀ e₀ U kW
  let L₁ : Matrix (Fin n) (Fin n) E₀ :=
    G.inv * (e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) * L₀ * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A))) * G.val
  have hL₁_ne : L₁ ⟨1, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
    have hdiff_v : Valued.v ((L₁ - G.inv * (U.val * L₀ * U.inv) * G.val)
          ⟨1, by omega⟩ ⟨0, by omega⟩) <
        Valued.v ((G.inv * (U.val * L₀ * U.inv) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩) := by
      have hdiff_M : L₁ - G.inv * (U.val * L₀ * U.inv) * G.val = G.inv *
          ((e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) - U.val) * L₀ * e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) +
            U.val * L₀ * (e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) - U.inv)) * G.val := by
        dsimp only [L₁]; noncomm_ring
      have hwinv_bd : ∀ r s, Valued.v (e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) r s) ≤
          WithZero.exp (mW : ℤ) := fun r s ↦ by
        rw [show e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) r s =
            (e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) - U.inv) r s + U.inv r s by simp]
        exact (Valuation.map_add _ _ _).trans (max_le
          ((hwinv_v r s).trans (WithZero.exp_le_exp.mpr (by omega)))
          ((hmUinv r s).trans (WithZero.exp_le_exp.mpr (by omega))))
      have hmid : ∀ r s, Valued.v (((e₀ ((1 : E₀) ⊗ₜ[ℚ] (w : A)) - U.val) * L₀ *
            e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) +
            U.val * L₀ * (e₀ ((1 : E₀) ⊗ₜ[ℚ] (↑w⁻¹ : A)) - U.inv)) r s) ≤
          WithZero.exp (-(((-bL).toNat + 2 * mW + 2 : ℕ) : ℤ)) := fun r s ↦
        (Valuation.map_add _ _ _).trans (max_le
          (matVal_mul₃_le hw_v hmL₀ hwinv_bd (by dsimp only [kW]; push_cast; omega) r s)
          (matVal_mul₃_le (a := (mW : ℤ))
            (fun r s ↦ (hmU r s).trans (WithZero.exp_le_exp.mpr (by omega)))
            hmL₀ hwinv_v (by dsimp only [kW]; push_cast; omega) r s))
      have htot : Valued.v ((L₁ - G.inv * (U.val * L₀ * U.inv) * G.val)
            ⟨1, by omega⟩ ⟨0, by omega⟩) ≤ WithZero.exp (-(((-bL).toNat + 2 : ℕ) : ℤ)) :=
        hdiff_M ▸ matVal_mul₃_le (a := (mW : ℤ)) (c := (mW : ℤ))
          (fun r s ↦ (hmGinv r s).trans (WithZero.exp_le_exp.mpr (by omega))) hmid
          (fun r s ↦ (hmG r s).trans (WithZero.exp_le_exp.mpr (by omega)))
          (by push_cast; omega) ⟨1, by omega⟩ ⟨0, by omega⟩
      rw [hU_val]; exact lt_of_le_of_lt htot (WithZero.exp_lt_exp.mpr (by omega))
    intro h0; have h1 := Valuation.map_add_eq_of_lt_right (Valued.v (R := E₀)) hdiff_v
    rw [show (L₁ - G.inv * (U.val * L₀ * U.inv) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩ +
        (G.inv * (U.val * L₀ * U.inv) * G.val) ⟨1, by omega⟩ ⟨0, by omega⟩ =
        L₁ ⟨1, by omega⟩ ⟨0, by omega⟩ by simp, h0, map_zero, hU_val] at h1
    exact WithZero.coe_ne_zero h1.symm
  -- Step 7: Construct near-transvections for arbitrary `(S', k')` with `v₀ ∉ S'`.
  let CG : ℕ := mG + mGinv; have : Module.Finite ℤ Γ := hΓ_ord.finite
  obtain ⟨sΓ, hsΓ⟩ := Module.Finite.fg_top (R := ℤ) (M := Γ)
  choose ms_Γ hms_Γ_pos hms_Γ using fun g : Γ ↦ exists_pos_nat_smul_mem_order hΛ (g : A)
  let DΓ₁ : ℕ := ∏ g ∈ sΓ, ms_Γ g; have hDΓ₁_pos : 0 < DΓ₁ := Finset.prod_pos fun g _ ↦ hms_Γ_pos g
  have hDΓ_Λ : ∀ y ∈ Γ, (DΓ₁ : ℚ) • y ∈ Λ := fun y hy ↦ by
    refine Submodule.span_induction (p := fun (z : Γ) _ ↦ (DΓ₁ : ℚ) • (z : A) ∈ Λ)
      (fun g hg ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [Subalgebra.coe_add, smul_add]; exact Λ.add_mem ih₁ ih₂)
      (fun c x _ ih ↦ ?_) (hsΓ.symm ▸ Submodule.mem_top : (⟨y, hy⟩ : Γ) ∈ _)
    · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem ms_Γ hg
      rw [show (DΓ₁ : ℚ) • (g : A) = (r : 𝓞 ℚ) • ((ms_Γ g : ℚ) • (g : A)) by
        dsimp only [DΓ₁]; rw [hr, Nat.cast_mul, mul_comm, mul_smul]; rfl]
      exact Λ.smul_mem (hms_Γ g) (r : 𝓞 ℚ)
    · rw [show (DΓ₁ : ℚ) • (↑(c • x) : A) = (c : 𝓞 ℚ) • ((DΓ₁ : ℚ) • (x : A)) by
        rw [Subalgebra.coe_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_comm,
          ← IsScalarTower.algebraMap_smul ℚ (c : 𝓞 ℚ)]; simp]
      exact Λ.smul_mem ih (c : 𝓞 ℚ)
  obtain ⟨Nw₁, hNw₁_pos, hw₁⟩ := exists_pos_nat_smul_mem_order hΛ (w : A)
  obtain ⟨Nw₂, hNw₂_pos, hw₂⟩ := exists_pos_nat_smul_mem_order hΛ (↑w⁻¹ : A)
  let Nw := Nw₁ * Nw₂; have hNw_pos : 0 < Nw := Nat.mul_pos hNw₁_pos hNw₂_pos
  have hw_Nw : (Nw : ℚ) • (w : A) ∈ Λ :=
    (show (Nw : ℚ) • (w : A) = (Nw₂ : 𝓞 ℚ) • ((Nw₁ : ℚ) • (w : A)) by
      dsimp only [Nw]; rw [Nat.cast_mul, mul_comm, mul_smul]; rfl) ▸ Λ.smul_mem hw₁ (Nw₂ : 𝓞 ℚ)
  have hwinv_Nw : (Nw : ℚ) • (↑w⁻¹ : A) ∈ Λ :=
    (show (Nw : ℚ) • (↑w⁻¹ : A) = (Nw₁ : 𝓞 ℚ) • ((Nw₂ : ℚ) • (↑w⁻¹ : A)) by
      dsimp only [Nw]; rw [Nat.cast_mul, mul_smul]; rfl) ▸ Λ.smul_mem hw₂ (Nw₁ : 𝓞 ℚ)
  let evMem (a : A) := eventually_one_tmul_mem_baseChange (N := Λ.toSubmodule) hΛ.span_eq_top a
  have hev_Γ : ∀ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) in Filter.cofinite, ∀ g ∈ sΓ,
      (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (g : A) ∈
        Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ :=
    Finset.induction_on sΓ (by simp) fun a s _ ih ↦ by
      simpa only [Finset.mem_insert, forall_eq_or_imp, ← Subalgebra.toSubmodule_baseChange,
        Subalgebra.mem_toSubmodule] using (evMem (a : A)).and ih
  have hfin_bad : {v : HeightOneSpectrum (𝓞 ℚ) |
      ¬ ((∀ g ∈ sΓ, (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (g : A) ∈
            Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (w : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑w⁻¹ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (ξ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ ∧
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (↑ξ⁻¹ : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)}.Finite := by
    simpa only [Filter.eventually_cofinite, not_and, ← Subalgebra.toSubmodule_baseChange,
      Subalgebra.mem_toSubmodule] using hev_Γ.and
      ((evMem (w : A)).and ((evMem (↑w⁻¹ : A)).and ((evMem (ξ : A)).and (evMem (↑ξ⁻¹ : A)))))
  -- Step 8: Extract a nontrivial transvection in `H0` by Cantor diagonalization over `R₀ˣ`.
  obtain ⟨S_seq, hS_v₀, hS_mono, hS_ex⟩ := exists_finset_exhaustion_rat v₀
  choose c_seq z_seq hc_val hz_norm hz_v hz_S hz_o using fun t : ℕ ↦
    step7_near_transvection A hn Λ hΛ v₀ e₀ G mG mGinv hmG hmGinv p₀ k₀ hp₀ hv₀_p hvp₀
      ξ hξ_n Γ hΓ_ord hξ_mem hξinv_mem DΓ₁ hDΓ₁_pos hDΓ_Λ d hd_diag a₀ ha₀_pos hd₀_val
      hd₁_val hd_rest1 η₁ hη₁_norm hη₁_mem_Λ hη₁_inv_mem_Λ L₀ hL₀_lim w Nw hNw_pos
      hw_Nw hwinv_Nw hL₁_ne sΓ hfin_bad (S_seq t) (hS_v₀ t) t
  obtain ⟨c_star, φ, hφ_mono, hc_star_ne, hφ_lim⟩ :=
    exists_unit_subseq_tendsto_rat v₀ hp₀ hv₀_p c_seq hc_val
  let i₁ : Fin n := ⟨1, by omega⟩; let i₀ : Fin n := ⟨0, by omega⟩
  have hij : i₁ ≠ i₀ := by intro h; simp [i₁, i₀, Fin.ext_iff] at h
  have htrans_mem : Matrix.SpecialLinearGroup.transvection hij c_star ∈ H0 := by
    let g_star : Matrix.SpecialLinearGroup (Fin n) E₀ :=
      ⟨G.val * Matrix.transvection i₁ i₀ c_star * G.inv, by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hij, mul_one,
          mul_comm, ← Matrix.det_mul, G.inv_val, Matrix.det_one]⟩
    have hg_star : g_star ∈ H0 := fun S' hvS' k' ↦ by
      obtain ⟨t₁, ht₁⟩ : ∃ t₁, S' ⊆ S_seq t₁ := by
        choose ts hts using fun v (hv : v ∈ S') ↦ hS_ex v (fun h ↦ hvS' (h ▸ hv))
        exact ⟨S'.sup (fun v ↦ if hv : v ∈ S' then ts v hv else 0),
          fun v hv ↦ hS_mono (Finset.le_sup hv |>.trans_eq' (by simp [hv])) (hts v hv)⟩
      obtain ⟨t₂, ht₂⟩ := (tendsto_iff_valued_lt_rat v₀ _ c_star).mp hφ_lim (-((k' + CG : ℕ) : ℤ))
      let t := max (max t₁ t₂) k'; have hφt : t ≤ φ t := hφ_mono.id_le t
      have ht_S : S' ⊆ S_seq (φ t) :=
        ht₁.trans (hS_mono (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hφt)))
      refine ⟨z_seq (φ t), hz_norm (φ t), fun i j ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_⟩
      · have hmid : ∀ r s : Fin n, Valued.v ((Matrix.transvection i₁ i₀ (c_seq (φ t) : E₀) -
              Matrix.transvection i₁ i₀ c_star) r s) ≤ WithZero.exp (-((k' + CG : ℕ) : ℤ)) :=
          fun r s ↦ by
            rw [Matrix.transvection, Matrix.transvection, add_sub_add_left_eq_sub, Matrix.sub_apply]
            by_cases hrs : r = i₁ ∧ s = i₀
            · rcases hrs with ⟨rfl, rfl⟩
              rw [Matrix.single_apply_same, Matrix.single_apply_same]
              exact le_of_lt (ht₂ t (le_trans (le_max_right _ _) (le_max_left _ _)))
            · have hs : ∀ c' : E₀, Matrix.single i₁ i₀ c' r s = 0 := fun _ ↦ by
                rw [Matrix.single_apply]
                exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ hrs
              rw [hs, hs, sub_self, map_zero]; exact zero_le
        have hrew : e₀ ((1 : E₀) ⊗ₜ[ℚ] (z_seq (φ t) : A)) - g_star.val =
            (e₀ ((1 : E₀) ⊗ₜ[ℚ] (z_seq (φ t) : A)) -
              G.val * Matrix.transvection i₁ i₀ (c_seq (φ t) : E₀) * G.inv) +
            G.val * (Matrix.transvection i₁ i₀ (c_seq (φ t) : E₀) -
              Matrix.transvection i₁ i₀ c_star) * G.inv := by dsimp only [g_star]; noncomm_ring
        rw [hrew, Matrix.add_apply]; exact (Valuation.map_add _ _ _).trans (max_le
          ((hz_v (φ t) i j).trans (WithZero.exp_le_exp.mpr (by omega)))
          (matVal_mul₃_le hmG hmid hmGinv (by omega) i j))
      · exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_trans (le_max_right _ _) hφt))
          (hz_S (φ t) v (ht_S hv))
      · by_cases hvS_φt : v ∈ S_seq (φ t)
        · have h1 := Submodule.add_mem _ (Submodule.smul_le_right (hz_S (φ t) v hvS_φt))
            (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ).one_mem
          rwa [sub_add_cancel] at h1
        · exact hz_o (φ t) v hvS_φt hv0
    have hconj_back := splitApproxSubgroup_conj_gl hn1 hΛ G⁻¹ g_star hg_star
    have heq_trans : (⟨(G⁻¹).val * g_star.val * (G⁻¹).inv, by
        rw [Matrix.det_mul, Matrix.det_mul, g_star.prop, mul_one, mul_comm, ← Matrix.det_mul,
          (G⁻¹).inv_val, Matrix.det_one]⟩ : Matrix.SpecialLinearGroup (Fin n) E₀) =
        Matrix.SpecialLinearGroup.transvection hij c_star := Subtype.ext (by
      change (G⁻¹).val * (G.val * Matrix.transvection i₁ i₀ c_star * G.inv) * (G⁻¹).inv =
        Matrix.transvection i₁ i₀ c_star
      rw [show (G⁻¹).val = G.inv from rfl, show (G⁻¹).inv = G.val from rfl,
        show G.inv * (G.val * Matrix.transvection i₁ i₀ c_star * G.inv) * G.val =
          (G.inv * G.val) * Matrix.transvection i₁ i₀ c_star * (G.inv * G.val) by noncomm_ring,
        G.inv_val, one_mul, mul_one])
    rwa [heq_trans] at hconj_back
  -- Step 9: Conclude `H0 = ⊤` via `GL_n`-normal generation of `SL_n(E₀)`.
  have hH0_top : H0 = ⊤ := eq_top_of_mem_transvection_of_conj_gl E₀ hn H0
    (fun U h hU ↦ splitApproxSubgroup_conj_gl hn1 hΛ U h hU) hij hc_star_ne htrans_mem
  obtain ⟨x, hx_n, hx_v, hx_S, hx_o⟩ := (hH0_top ▸ Subgroup.mem_top g₀ : g₀ ∈ H0) S hv₀S k
  exact ⟨x, hx_n, fun i j ↦ (mem_maximalIdeal_pow_iff_valued_le_rat v₀ k _).mpr (hx_v i j),
    hx_S, hx_o⟩

private structure SplitApproxLowered (m : ℕ) : Type where coords : Fin m → ℚ

/-- **Single split-place strong approximation for `SL₁(A)` over `ℚ`**: if `A` is a
finite-dimensional central simple `ℚ`-algebra of degree `n := TauCeti.Algebra.deg ℚ A ≥ 2`
satisfying the Eichler condition over `ℚ`, `Λ` is an `𝓞 ℚ`-order in `A`, and `v₀` is a finite
place splitting `A` via `e₀`, then every `g₀ ∈ SL_n(v₀.adicCompletion ℚ)` can be approximated
`v₀`-adically to arbitrary precision `k` by a norm-`1` unit `x : Aˣ` that is congruent to `1` modulo
`(IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) • (Λ.baseChange _)` at every place
`v ∈ S` (`v₀ ∉ S`) and belongs to `Λ.baseChange _` at all remaining finite places `v ≠ v₀`.

Note: `v.adicCompletion ℚ` carries `HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v`
rather than `DivisionRing.toRatAlgebra` (kept at `low` priority locally to avoid a diamond). -/
theorem exists_norm_one_approx_single_split_place
    (A : Type u) [Ring A] [Algebra ℚ A] [Algebra.IsCentral ℚ A] [IsSimpleRing A]
    [FiniteDimensional ℚ A] (hn : 2 ≤ TauCeti.Algebra.deg ℚ A)
    (hE : TauCeti.Algebra.deg ℚ A ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ A w₀.Completion)
    (Λ : Subalgebra (𝓞 ℚ) A) (hΛ : TauCeti.IntegralOrder.IsOrder ℚ Λ)
    (v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (e₀ : (v₀.adicCompletion ℚ) ⊗[ℚ] A ≃ₐ[v₀.adicCompletion ℚ]
      Matrix (Fin (TauCeti.Algebra.deg ℚ A)) (Fin (TauCeti.Algebra.deg ℚ A))
        (v₀.adicCompletion ℚ))
    (g₀ : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ A)) (v₀.adicCompletion ℚ))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) (hv₀S : v₀ ∉ S) (k : ℕ) :
    ∃ x : Aˣ,
      TauCeti.Algebra.reducedNorm ℚ A (x : A) = 1 ∧
      (∀ i j, ∃ z ∈ IsLocalRing.maximalIdeal (v₀.adicCompletionIntegers ℚ) ^ k,
        (z : v₀.adicCompletion ℚ) =
          (e₀ ((1 : v₀.adicCompletion ℚ) ⊗ₜ[ℚ] (x : A)) - g₀.val) i j) ∧
      (∀ v ∈ S,
        ((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A)) - 1 ∈
          (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
            Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ)) ∧
      (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), v ∉ S → v ≠ v₀ →
        (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (x : A) ∈
          Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) := by
  let b := Module.finBasis ℚ A; let B := SplitApproxLowered (Module.finrank ℚ A)
  let φ : B ≃ A := ⟨fun c ↦ b.equivFun.symm c.coords, fun a ↦ ⟨b.equivFun a⟩,
    fun ⟨c⟩ ↦ congrArg SplitApproxLowered.mk (b.equivFun.apply_symm_apply c), fun a ↦ by simp⟩
  let _ : Ring B := φ.ring; let _ : Algebra ℚ B := φ.algebra ℚ; let eAlg : B ≃ₐ[ℚ] A := φ.algEquiv ℚ
  have : Algebra.IsCentral ℚ B := ⟨fun d hd ↦ by
    have hdA : eAlg d ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]; intro a; obtain ⟨y, rfl⟩ := eAlg.surjective a
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hd y]
    obtain ⟨c, hc⟩ := Algebra.IsCentral.out hdA; exact ⟨c, eAlg.injective (by simpa using hc)⟩⟩
  have : IsSimpleRing B := IsSimpleRing.of_ringEquiv eAlg.symm.toRingEquiv inferInstance
  have : FiniteDimensional ℚ B := Module.Finite.equiv eAlg.symm.toLinearEquiv
  have hdeg := TauCeti.Algebra.deg_eq_of_algEquiv eAlg
  have hnB : 2 ≤ TauCeti.Algebra.deg ℚ B := hdeg ▸ hn
  have hEB : TauCeti.Algebra.deg ℚ B ≠ 2 ∨
      ∃ w₀ : NumberField.InfinitePlace ℚ, TauCeti.Algebra.IsSplittingField ℚ B w₀.Completion :=
    hE.elim (fun h ↦ Or.inl (hdeg ▸ h)) fun ⟨w₀, hw₀⟩ ↦
      Or.inr ⟨w₀, (TauCeti.Algebra.isSplittingField_congr ℚ B w₀.Completion eAlg).mpr hw₀⟩
  let ΛB : Subalgebra (𝓞 ℚ) B := Λ.map (eAlg.symm.restrictScalars (𝓞 ℚ)).toAlgHom
  have hΛB : TauCeti.IntegralOrder.IsOrder ℚ ΛB :=
    PaperLib.IntegralOrder.IsOrder.map_algEquiv hΛ eAlg.symm
  let σ : Fin (TauCeti.Algebra.deg ℚ A) ≃ Fin (TauCeti.Algebra.deg ℚ B) := finCongr hdeg.symm
  let eB₀ := ((Algebra.TensorProduct.congr AlgEquiv.refl eAlg).trans e₀).trans
    (Matrix.reindexAlgEquiv (v₀.adicCompletion ℚ) (v₀.adicCompletion ℚ) σ)
  let gB₀ : Matrix.SpecialLinearGroup (Fin (TauCeti.Algebra.deg ℚ B)) (v₀.adicCompletion ℚ) :=
    ⟨Matrix.reindex σ σ g₀.val, by rw [Matrix.det_reindex_self, g₀.prop]⟩
  obtain ⟨xB, hxB_n, hxB_v, hxB_S, hxB_o⟩ :=
    exists_norm_one_approx_single_split_place_zero B hnB hEB ΛB hΛB v₀ eB₀ gB₀ S hv₀S k
  let x : Aˣ := Units.map eAlg.toMonoidHom xB
  let Φ (v : HeightOneSpectrum (𝓞 ℚ)) := Algebra.TensorProduct.congr
    (AlgEquiv.refl : v.adicCompletionIntegers ℚ ≃ₐ[v.adicCompletionIntegers ℚ] _)
    (eAlg.restrictScalars (𝓞 ℚ))
  have hΦ : ∀ (v : HeightOneSpectrum (𝓞 ℚ)) (u : (v.adicCompletionIntegers ℚ) ⊗[𝓞 ℚ] B),
      u ∈ Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) ΛB) →
      Φ v u ∈ Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ := fun v u hu ↦ by
    rw [Subalgebra.toSubmodule_baseChange, Submodule.baseChange_eq_span] at hu
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add]; exact (Subalgebra.baseChange _ Λ).add_mem ih₁ ih₂)
      (fun r _ _ ih ↦ by rw [map_smul]; exact (Subalgebra.baseChange _ Λ).smul_mem ih r) hu
    rcases hz with ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    change (1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (eAlg (eAlg.symm w)) ∈
      Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ
    rw [AlgEquiv.apply_symm_apply, ← Subalgebra.mem_toSubmodule, Subalgebra.toSubmodule_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hw
  refine ⟨x, ?_, fun i j ↦ ?_, fun v hv ↦ ?_, fun v hv hv0 ↦ ?_⟩
  · simpa [x, TauCeti.Algebra.reducedNorm_algEquiv] using hxB_n
  · obtain ⟨z, hz, hzeq⟩ := hxB_v (σ i) (σ j)
    exact ⟨z, hz, by simpa [eB₀, gB₀, x, Matrix.reindexAlgEquiv, Matrix.reindex_apply] using hzeq⟩
  · have hmem : Φ v (((1 : v.adicCompletionIntegers ℚ) ⊗ₜ[𝓞 ℚ] (xB : B)) - 1) ∈
        (IsLocalRing.maximalIdeal (v.adicCompletionIntegers ℚ) ^ k) •
          Subalgebra.toSubmodule (Subalgebra.baseChange (v.adicCompletionIntegers ℚ) Λ) :=
      Submodule.smul_induction_on (hxB_S v hv)
        (fun r _ u hu ↦ by rw [map_smul]; exact Submodule.smul_mem_smul ‹_› (hΦ v u hu))
        (fun _ _ ih₁ ih₂ ↦ by rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂)
    simpa [Φ, x, map_sub, map_one] using hmem
  · simpa [Φ, x] using hΦ v _ (hxB_o v hv hv0)

end SingleSplitPlaceStrongApprox

end PaperLib.IntegralOrder
