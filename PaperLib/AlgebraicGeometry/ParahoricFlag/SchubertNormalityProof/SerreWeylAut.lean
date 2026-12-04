/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.CartanSign
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantTriangular.Grading
public import PaperLib.AlgebraicGeometry.ParahoricFlag.SchubertNormalityProof.KostantTriangular.TriangularSubalgebras
public import TauCeti.Algebra.Lie.Presentation.Serre.Reflection
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.HopfAlgebra
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.Serre
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Nat.Choose.Cast

/-!
# Weyl Automorphisms on the Serre Presentation and Enveloping Algebra

For an index type `B` with decidable equality and an integer matrix `A : Matrix B B ℤ`, this
module constructs the simple Weyl automorphisms `serreWeylLieEquiv A i` on
`Matrix.ToLieAlgebra ℚ A` and `serreWeylUEAEquiv A i` on
`UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)` and proves their main structural
properties:

1. Stability of `TauCeti.serreKostantForm A` under `serreWeylUEAEquiv A i` and its inverse.
2. Stability of `serreNPlusExcluding A i` and
   `envelopingSubalgebra ℚ (serreNPlusExcluding A i)`.
3. Root-degree reflection on `serreLieDeg A` and `serreUEADeg A` when `∀ i, A i i = 2`.
4. Commutation with `Coalgebra.comul`, `Coalgebra.counit`, and `HopfAlgebra.antipode`.

## Main declarations

* `AlgebraicGeometry.Parahoric.SerreUEA`: abbreviation for
  `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)`.
* `AlgebraicGeometry.Parahoric.serreWeylLieEquiv`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv`: the simple Weyl automorphisms on
  `Matrix.ToLieAlgebra ℚ A` and `SerreUEA A`.
* `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_mem_serreKostantForm`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_symm_mem_serreKostantForm`: preservation of
  `serreKostantForm A`.
* `AlgebraicGeometry.Parahoric.serreWeylLieEquiv_mem_serreNPlusExcluding`,
  `AlgebraicGeometry.Parahoric.serreWeylLieEquiv_symm_mem_serreNPlusExcluding`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_mem_envelopingSubalgebra_serreNPlusExcluding`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_symm_mem_envelopingSubalgebra_serreNPlusExcluding`:
  preservation of `serreNPlusExcluding A i` and its enveloping subalgebra.
* `AlgebraicGeometry.Parahoric.serreWeylLieEquiv_mem_serreLieDeg`,
  `AlgebraicGeometry.Parahoric.serreWeylLieEquiv_symm_mem_serreLieDeg`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_mem_serreUEADeg`,
  `AlgebraicGeometry.Parahoric.serreWeylUEAEquiv_symm_mem_serreUEADeg`: root-degree reflection.
* `AlgebraicGeometry.Parahoric.comul_serreWeylUEAEquiv`,
  `AlgebraicGeometry.Parahoric.comul_serreWeylUEAEquiv_symm`,
  `AlgebraicGeometry.Parahoric.counit_serreWeylUEAEquiv`,
  `AlgebraicGeometry.Parahoric.counit_serreWeylUEAEquiv_symm`,
  `AlgebraicGeometry.Parahoric.antipode_serreWeylUEAEquiv`,
  `AlgebraicGeometry.Parahoric.antipode_serreWeylUEAEquiv_symm`: Hopf-structure commutation.
-/

public section

open scoped DirectSum TensorProduct

namespace AlgebraicGeometry.Parahoric

open TauCeti TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat

/-! ### 1. Weyl Automorphisms on `Matrix.ToLieAlgebra ℚ A` and `U` -/

section WeylAutomorphisms

variable {B : Type} [DecidableEq B] (A : Matrix B B ℤ)

/-- Local abbreviation for the rational universal enveloping algebra of
`Matrix.ToLieAlgebra ℚ A`. -/
abbrev SerreUEA (A : Matrix B B ℤ) :=
  UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)

/-- The simple Weyl automorphism on `Matrix.ToLieAlgebra ℚ A` at index `i`. -/
noncomputable def serreWeylLieEquiv (i : B) :
    Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A :=
  (TauCeti.isSerreSystem_serre ℚ A).weylAut (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i

/-- Definitional unfolding of `serreWeylLieEquiv`. -/
theorem serreWeylLieEquiv_def (i : B) :
    serreWeylLieEquiv A i =
      (TauCeti.isSerreSystem_serre ℚ A).weylAut
        (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i := by
  rw [serreWeylLieEquiv]

/-- The simple Weyl algebra automorphism on `UniversalEnvelopingAlgebra ℚ (Matrix.ToLieAlgebra ℚ A)`
induced by `serreWeylLieEquiv A i`. -/
noncomputable def serreWeylUEAEquiv (i : B) : SerreUEA A ≃ₐ[ℚ] SerreUEA A :=
  TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (serreWeylLieEquiv A i)

/-- Definitional unfolding of `serreWeylUEAEquiv`. -/
theorem serreWeylUEAEquiv_def (i : B) :
    serreWeylUEAEquiv A i =
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (serreWeylLieEquiv A i) := by
  rw [serreWeylUEAEquiv]

/-- `serreWeylLieEquiv A i` acts on `serreH ℚ A k` by the simple coreflection. -/
@[simp]
theorem serreWeylLieEquiv_apply_H {i : B} (hii : A i i = 2) (k : B) :
    serreWeylLieEquiv A i (serreH ℚ A k) = serreH ℚ A k - A k i • serreH ℚ A i :=
  (TauCeti.isSerreSystem_serre ℚ A).weylAut_apply_H
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i hii k

/-- `(serreWeylLieEquiv A i).symm` acts on `serreH ℚ A k` by the simple coreflection. -/
@[simp]
theorem serreWeylLieEquiv_symm_apply_H {i : B} (hii : A i i = 2) (k : B) :
    (serreWeylLieEquiv A i).symm (serreH ℚ A k) = serreH ℚ A k - A k i • serreH ℚ A i :=
  (TauCeti.isSerreSystem_serre ℚ A).weylAut_symm_apply_H
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i hii k

/-- `serreWeylUEAEquiv A i` maps `ι x` to `ι (serreWeylLieEquiv A i x)`. -/
theorem serreWeylUEAEquiv_ι (i : B) (x : Matrix.ToLieAlgebra ℚ A) :
    serreWeylUEAEquiv A i (UniversalEnvelopingAlgebra.ι ℚ x) =
      UniversalEnvelopingAlgebra.ι ℚ (serreWeylLieEquiv A i x) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]

/-- `(serreWeylUEAEquiv A i).symm` maps `ι x` to `ι ((serreWeylLieEquiv A i).symm x)`. -/
theorem serreWeylUEAEquiv_symm_ι (i : B) (x : Matrix.ToLieAlgebra ℚ A) :
    (serreWeylUEAEquiv A i).symm (UniversalEnvelopingAlgebra.ι ℚ x) =
      UniversalEnvelopingAlgebra.ι ℚ ((serreWeylLieEquiv A i).symm x) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm,
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]

section TaylorInnerDerivation

private noncomputable def innerAdLM {L : Type*} [LieRing L] [LieAlgebra ℚ L] (x : L) :
    Module.End ℚ (UniversalEnvelopingAlgebra ℚ L) :=
  LieAlgebra.ad ℚ (UniversalEnvelopingAlgebra ℚ L) (UniversalEnvelopingAlgebra.ι ℚ x)

private theorem innerAdLM_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L] (x : L)
    (u : UniversalEnvelopingAlgebra ℚ L) :
    innerAdLM x u =
      UniversalEnvelopingAlgebra.ι ℚ x * u - u * UniversalEnvelopingAlgebra.ι ℚ x :=
  rfl

private theorem innerAdLM_mul {L : Type*} [LieRing L] [LieAlgebra ℚ L] (x : L)
    (a b : UniversalEnvelopingAlgebra ℚ L) :
    innerAdLM x (a * b) = innerAdLM x a * b + a * innerAdLM x b := by
  simp only [innerAdLM_apply]
  noncomm_ring

private theorem innerAdLM_pow_mul {L : Type*} [LieRing L] [LieAlgebra ℚ L] (x : L)
    (k : ℕ) (a b : UniversalEnvelopingAlgebra ℚ L) :
    (innerAdLM x ^ k) (a * b) =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℚ) • ((innerAdLM x ^ i) a * (innerAdLM x ^ (k - i)) b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp only [map_smul, innerAdLM_mul, smul_add, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) •
          (innerAdLM x ((innerAdLM x ^ i) a) * (innerAdLM x ^ (k - i)) b) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) •
          ((innerAdLM x ^ (i + 1)) a * (innerAdLM x ^ (k + 1 - (i + 1))) b) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← mul_apply_eq_comp (innerAdLM x), ← pow_succ', Nat.succ_sub_succ]
    have h2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) •
          ((innerAdLM x ^ i) a * innerAdLM x ((innerAdLM x ^ (k - i)) b)) =
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) •
          ((innerAdLM x ^ i) a * (innerAdLM x ^ (k + 1 - i)) b) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [← mul_apply_eq_comp (innerAdLM x), ← pow_succ',
          Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [h1, h2]
    let f : ℕ → UniversalEnvelopingAlgebra ℚ L := fun i ↦
      (innerAdLM x ^ i) a * (innerAdLM x ^ (k + 1 - i)) b
    have hs1 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) • f (i + 1) =
        ∑ i ∈ Finset.range (k + 2), ((if i = 0 then 0 else k.choose (i - 1)) : ℚ) • f i := by
      rw [Finset.sum_range_succ'
        (fun i ↦ ((if i = 0 then 0 else k.choose (i - 1)) : ℚ) • f i)]
      simp only [↓reduceIte, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hs2 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ) • f i =
        ∑ i ∈ Finset.range (k + 2), (k.choose i : ℚ) • f i := by
      rw [Finset.sum_range_succ (fun i ↦ (k.choose i : ℚ) • f i) (k + 1),
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, zero_smul, add_zero]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases i with
    | zero => simp [f]
    | succ i =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
      rfl

private theorem innerAdLM_inv_factorial_pow_mul {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : L) (k : ℕ) (a b : UniversalEnvelopingAlgebra ℚ L) :
    (k.factorial : ℚ)⁻¹ • (innerAdLM x ^ k) (a * b) =
      ∑ ij ∈ Finset.antidiagonal k,
        ((ij.1.factorial : ℚ)⁻¹ • (innerAdLM x ^ ij.1) a) *
          ((ij.2.factorial : ℚ)⁻¹ • (innerAdLM x ^ ij.2) b) := by
  rw [innerAdLM_pow_mul, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((i.factorial : ℚ)⁻¹ • (innerAdLM x ^ i) a) *
        ((j.factorial : ℚ)⁻¹ • (innerAdLM x ^ j) b))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [smul_mul_smul_comm, smul_smul,
    ← Nat.inv_factorial_mul_choose k i (k - i) (Nat.add_sub_cancel' hik),
    mul_comm (k.factorial : ℚ)⁻¹]

private theorem innerAdLM_locallyNilpotent {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : L) (hD : ∀ y : L, ∃ n : ℕ, (LieDerivation.ad ℚ L x)^[n] y = 0)
    (u : UniversalEnvelopingAlgebra ℚ L) :
    ∃ n : ℕ, (innerAdLM x ^ n) u = 0 := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y =>
    obtain ⟨n, hn⟩ := hD y
    refine ⟨n, ?_⟩
    rw [innerAdLM, TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι]
    have hc : ⇑(LieDerivation.ad ℚ L x) = ⇑(LieAlgebra.ad ℚ L x) := funext fun z ↦ by simp
    rw [hc, ← pow_apply_eq_iterate] at hn
    rw [hn, map_zero]
  | algebraMap r =>
    exact ⟨1, by rw [pow_one, innerAdLM_apply, Algebra.commutes, sub_self]⟩
  | add a b ha hb =>
    obtain ⟨n₁, h₁⟩ := ha
    obtain ⟨n₂, h₂⟩ := hb
    refine ⟨max n₁ n₂, ?_⟩
    rw [map_add,
      show (innerAdLM x ^ max n₁ n₂) a = 0 by
        rw [← Nat.sub_add_cancel (le_max_left n₁ n₂), pow_add, mul_apply_eq_comp, h₁, map_zero],
      show (innerAdLM x ^ max n₁ n₂) b = 0 by
        rw [← Nat.sub_add_cancel (le_max_right n₁ n₂), pow_add, mul_apply_eq_comp, h₂, map_zero],
      add_zero]
  | mul a b ha hb =>
    obtain ⟨n₁, h₁⟩ := ha
    obtain ⟨n₂, h₂⟩ := hb
    refine ⟨n₁ + n₂, ?_⟩
    rw [innerAdLM_pow_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases le_or_gt n₁ i with hi | hi
    · rw [show (innerAdLM x ^ i) a = 0 by
        rw [← Nat.sub_add_cancel hi, pow_add, mul_apply_eq_comp, h₁, map_zero], zero_mul, smul_zero]
    · rw [show (innerAdLM x ^ (n₁ + n₂ - i)) b = 0 by
        rw [← Nat.sub_add_cancel (by omega : n₂ ≤ n₁ + n₂ - i), pow_add, mul_apply_eq_comp, h₂,
          map_zero], mul_zero, smul_zero]

private theorem mapEquiv_taylorExp_eq_locallyNilpotentExp {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : L) (hD : ∀ y : L, ∃ n : ℕ, (LieDerivation.ad ℚ L x)^[n] y = 0)
    (u : UniversalEnvelopingAlgebra ℚ L) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (LieDerivation.taylorExp _ hD) u =
      Module.End.locallyNilpotentExp (innerAdLM x) (innerAdLM_locallyNilpotent x hD) u := by
  let hδ := innerAdLM_locallyNilpotent x hD
  let E := Module.End.locallyNilpotentExp (innerAdLM x) hδ
  have hAlg : ∀ a b, E (a * b) = E a * E b := by
    intro a b
    obtain ⟨n₁, h₁⟩ := hδ a; obtain ⟨n₂, h₂⟩ := hδ b
    have hpow_a : ∀ i ≥ n₁, (innerAdLM x ^ i) a = 0 := fun i hi ↦ by
      rw [← Nat.sub_add_cancel hi, pow_add, mul_apply_eq_comp, h₁, map_zero]
    have hpow_b : ∀ j ≥ n₂, (innerAdLM x ^ j) b = 0 := fun j hj ↦ by
      rw [← Nat.sub_add_cancel hj, pow_add, mul_apply_eq_comp, h₂, map_zero]
    have h12 : (innerAdLM x ^ (n₁ + n₂)) (a * b) = 0 := by
      rw [innerAdLM_pow_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases le_or_gt n₁ i with hi | hi
      · rw [hpow_a i hi, zero_mul, smul_zero]
      · rw [hpow_b (n₁ + n₂ - i) (by omega), mul_zero, smul_zero]
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ h12,
      Module.End.locallyNilpotentExp_apply_eq_sum _ _ h₁,
      Module.End.locallyNilpotentExp_apply_eq_sum _ _ h₂, Finset.sum_mul_sum]
    simp_rw [innerAdLM_inv_factorial_pow_mul]
    exact TauCeti.sum_range_add_antidiagonal_of_support n₁ n₂ _ fun i j hij ↦ by
      rcases hij with hi | hj
      · rw [hpow_a i hi, smul_zero, zero_mul]
      · rw [hpow_b j hj, smul_zero, mul_zero]
  have hOne : E 1 = 1 := by
    have h1 : (innerAdLM x ^ 1) (1 : UniversalEnvelopingAlgebra ℚ L) = 0 := by
      rw [pow_one, innerAdLM_apply, mul_one, one_mul, sub_self]
    rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ h1]; simp
  let Φ : UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] UniversalEnvelopingAlgebra ℚ L :=
    AlgHom.ofLinearMap E.toLinearMap hOne hAlg
  have hEq :
      (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (LieDerivation.taylorExp _ hD)).toAlgHom =
        Φ := by
    apply UniversalEnvelopingAlgebra.hom_ext; apply LieHom.ext; intro y
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom,
      TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom,
      TauCeti.UniversalEnvelopingAlgebra.map_ι, LieEquiv.coe_toLieHom]
    change _ = E (UniversalEnvelopingAlgebra.ι ℚ y)
    obtain ⟨n, hn⟩ := hD y
    have hn' : (innerAdLM x ^ n) (UniversalEnvelopingAlgebra.ι ℚ y) = 0 := by
      rw [innerAdLM, TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι]
      have hc : ⇑(LieDerivation.ad ℚ L x) = ⇑(LieAlgebra.ad ℚ L x) := funext fun z ↦ by simp
      rw [hc, ← pow_apply_eq_iterate] at hn; rw [hn, map_zero]
    rw [LieDerivation.taylorExp_apply_eq_sum _ _ hn,
      Module.End.locallyNilpotentExp_apply_eq_sum _ _ hn']
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; rw [innerAdLM, TauCeti.UniversalEnvelopingAlgebra.ad_ι_pow_apply_ι]
    have hc : ⇑(LieDerivation.ad ℚ L x) = ⇑(LieAlgebra.ad ℚ L x) := funext fun z ↦ by simp
    rw [hc, ← pow_apply_eq_iterate]
  exact AlgHom.congr_fun hEq u

private theorem innerAdLM_inv_factorial_pow_eq_sum {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : L) (m : ℕ) (u : UniversalEnvelopingAlgebra ℚ L) :
    (m.factorial : ℚ)⁻¹ • (innerAdLM x ^ m) u =
      ∑ ij ∈ Finset.antidiagonal m,
        ((-1 : ℤ) ^ ij.2) •
          (TauCeti.Associative.dividedPower ij.1 (UniversalEnvelopingAlgebra.ι ℚ x) * u *
            TauCeti.Associative.dividedPower ij.2 (UniversalEnvelopingAlgebra.ι ℚ x)) := by
  let Lx : Module.End ℚ (UniversalEnvelopingAlgebra ℚ L) :=
    LinearMap.mulLeft ℚ (UniversalEnvelopingAlgebra.ι ℚ x)
  let Rx : Module.End ℚ (UniversalEnvelopingAlgebra ℚ L) :=
    LinearMap.mulRight ℚ (UniversalEnvelopingAlgebra.ι ℚ x)
  have hcomm : Commute Lx (-Rx) := by
    refine Commute.neg_right ?_
    ext v
    simp [Lx, Rx, mul_assoc]
  have hpowL : ∀ (a : ℕ) (v : UniversalEnvelopingAlgebra ℚ L),
      (Lx ^ a) v = UniversalEnvelopingAlgebra.ι ℚ x ^ a * v := fun a v ↦ by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [Lx, pow_succ', mul_assoc]
  have hpowR : ∀ (b : ℕ) (v : UniversalEnvelopingAlgebra ℚ L),
      ((-Rx) ^ b) v = (-1 : ℚ) ^ b • (v * UniversalEnvelopingAlgebra.ι ℚ x ^ b) := fun b v ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp only [Rx, LinearMap.neg_apply, LinearMap.mulRight_apply, map_smul, smul_neg]
      rw [pow_succ', neg_mul, one_mul, neg_smul, mul_assoc, ← pow_succ]
  have hsub : innerAdLM x = Lx + (-Rx) := by
    ext v
    simp [innerAdLM_apply, Lx, Rx, sub_eq_add_neg]
  rw [hsub, hcomm.add_pow', LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hsum : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, hpowR, hpowL]
  rw [← Nat.cast_smul_eq_nsmul ℚ, mul_smul_comm, smul_smul, smul_smul, ← mul_assoc,
    Nat.inv_factorial_mul_choose m ij.1 ij.2 hsum,
    Associative.dividedPower_def, Associative.dividedPower_def,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    ← Int.cast_smul_eq_zsmul ℚ ((-1 : ℤ) ^ ij.2), smul_smul, smul_smul]
  congr 1
  push_cast
  ring

private theorem mapEquiv_taylorExp_mem_serreKostantForm (x : Matrix.ToLieAlgebra ℚ A)
    (hD : ∀ y : Matrix.ToLieAlgebra ℚ A, ∃ n : ℕ, (LieDerivation.ad ℚ _ x)^[n] y = 0)
    (hxK : ∀ m : ℕ,
      Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ x) ∈ TauCeti.serreKostantForm A)
    {u : SerreUEA A} (hu : u ∈ TauCeti.serreKostantForm A) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ (LieDerivation.taylorExp _ hD) u ∈
      TauCeti.serreKostantForm A := by
  rw [mapEquiv_taylorExp_eq_locallyNilpotentExp]
  obtain ⟨N, hN⟩ := innerAdLM_locallyNilpotent x hD u
  rw [Module.End.locallyNilpotentExp_apply_eq_sum _ _ hN]
  refine sum_mem fun m _ ↦ ?_
  rw [innerAdLM_inv_factorial_pow_eq_sum]
  refine sum_mem fun ij _ ↦ zsmul_mem (mul_mem (mul_mem (hxK ij.1) hu) (hxK ij.2)) _

end TaylorInnerDerivation

private theorem dividedPower_neg_mem_serreKostantForm {u : SerreUEA A}
    (hu : ∀ m : ℕ, Associative.dividedPower m u ∈ TauCeti.serreKostantForm A) (m : ℕ) :
    Associative.dividedPower m (-u) ∈ TauCeti.serreKostantForm A := by
  rw [Associative.dividedPower_neg]
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, one_smul]; exact hu m
  · rw [hm.neg_one_pow, neg_one_smul]; exact neg_mem (hu m)

private theorem serreWeylLieEquiv_eq_trans (i : B) :
    serreWeylLieEquiv A i =
      (LieDerivation.taylorExp _ ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
        (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i)).trans
        ((LieDerivation.taylorExp _
          ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_neg_F_eq_zero
            (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i)).trans
          (LieDerivation.taylorExp _
            ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
              (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i))) :=
  LieEquiv.ext fun y ↦ (TauCeti.isSerreSystem_serre ℚ A).weylAut_apply
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i y

private theorem serreWeylLieEquiv_symm_eq_trans (i : B) :
    (serreWeylLieEquiv A i).symm =
      (LieDerivation.taylorExp _ (LieDerivation.exists_iterate_neg_apply_eq_zero _
        ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
          (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i))).trans
        ((LieDerivation.taylorExp _ (LieDerivation.exists_iterate_neg_apply_eq_zero _
          ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_neg_F_eq_zero
            (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i))).trans
          (LieDerivation.taylorExp _ (LieDerivation.exists_iterate_neg_apply_eq_zero _
            ((TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
              (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i)))) := by
  rw [serreWeylLieEquiv_eq_trans]
  exact LieEquiv.ext fun y ↦ by simp [LieDerivation.taylorExp_symm]

/-- `serreWeylUEAEquiv A i` preserves `TauCeti.serreKostantForm A`. -/
theorem serreWeylUEAEquiv_mem_serreKostantForm (i : B) {u : SerreUEA A}
    (hu : u ∈ TauCeti.serreKostantForm A) :
    serreWeylUEAEquiv A i u ∈ TauCeti.serreKostantForm A := by
  have hE : ∀ m, Associative.dividedPower m (UniversalEnvelopingAlgebra.ι ℚ (serreE ℚ A i)) ∈
      TauCeti.serreKostantForm A := TauCeti.dividedPower_serreE_mem A i
  have hF : ∀ m, Associative.dividedPower m
      (UniversalEnvelopingAlgebra.ι ℚ (-serreF ℚ A i)) ∈ TauCeti.serreKostantForm A := by
    intro m
    rw [map_neg]
    exact dividedPower_neg_mem_serreKostantForm A (TauCeti.dividedPower_serreF_mem A i) m
  rw [serreWeylUEAEquiv_def, serreWeylLieEquiv_eq_trans,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans]
  exact mapEquiv_taylorExp_mem_serreKostantForm A _ _ hE
    (mapEquiv_taylorExp_mem_serreKostantForm A _ _ hF
      (mapEquiv_taylorExp_mem_serreKostantForm A _ _ hE hu))

/-- `(serreWeylUEAEquiv A i).symm` preserves `TauCeti.serreKostantForm A`. -/
theorem serreWeylUEAEquiv_symm_mem_serreKostantForm (i : B) {u : SerreUEA A}
    (hu : u ∈ TauCeti.serreKostantForm A) :
    (serreWeylUEAEquiv A i).symm u ∈ TauCeti.serreKostantForm A := by
  have hE0 := (TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_E_eq_zero
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i
  have hF0 := (TauCeti.isSerreSystem_serre ℚ A).exists_iterate_ad_neg_F_eq_zero
    (TauCeti.lieSpan_serreE_union_serreF_eq_top ℚ A) i
  have hnegE0 : ∀ y, ∃ n, (LieDerivation.ad ℚ _ (-serreE ℚ A i))^[n] y = 0 := by
    simpa only [map_neg] using LieDerivation.exists_iterate_neg_apply_eq_zero _ hE0
  have hposF0 : ∀ y, ∃ n, (LieDerivation.ad ℚ _ (- -serreF ℚ A i))^[n] y = 0 := by
    simpa only [map_neg] using LieDerivation.exists_iterate_neg_apply_eq_zero _ hF0
  have hnegE : ∀ m, Associative.dividedPower m
      (UniversalEnvelopingAlgebra.ι ℚ (-serreE ℚ A i)) ∈ TauCeti.serreKostantForm A := by
    intro m; rw [map_neg]
    exact dividedPower_neg_mem_serreKostantForm A (TauCeti.dividedPower_serreE_mem A i) m
  have hF : ∀ m, Associative.dividedPower m
      (UniversalEnvelopingAlgebra.ι ℚ (- -serreF ℚ A i)) ∈ TauCeti.serreKostantForm A := by
    intro m; rw [neg_neg]; exact TauCeti.dividedPower_serreF_mem A i m
  have hsymm_eq : ∀ (z : Matrix.ToLieAlgebra ℚ A)
      (hz : ∀ y, ∃ n, (LieDerivation.ad ℚ _ z)^[n] y = 0)
      (hneg : ∀ y, ∃ n, (LieDerivation.ad ℚ _ (-z))^[n] y = 0),
      LieDerivation.taylorExp (-(LieDerivation.ad ℚ _ z))
          (LieDerivation.exists_iterate_neg_apply_eq_zero _ hz) =
        LieDerivation.taylorExp (LieDerivation.ad ℚ _ (-z)) hneg := by
    intro z hz hneg
    apply LieEquiv.ext; intro y
    obtain ⟨n, hn⟩ := hneg y
    have hn' : (-(LieDerivation.ad ℚ (Matrix.ToLieAlgebra ℚ A) z))^[n] y = 0 := by
      simpa only [← map_neg] using hn
    rw [LieDerivation.taylorExp_apply_eq_sum _ _ hn', LieDerivation.taylorExp_apply_eq_sum _ _ hn]
    exact Finset.sum_congr rfl fun m _ ↦ by congr 1; simp only [← map_neg]
  have hsymm :
      (serreWeylLieEquiv A i).symm =
        (LieDerivation.taylorExp _ hnegE0).trans
          ((LieDerivation.taylorExp _ hposF0).trans
            (LieDerivation.taylorExp _ hnegE0)) := by
    rw [serreWeylLieEquiv_symm_eq_trans, hsymm_eq (serreE ℚ A i) hE0 hnegE0,
      hsymm_eq (-serreF ℚ A i) hF0 hposF0]
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm, hsymm,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans,
    ← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_trans]
  exact mapEquiv_taylorExp_mem_serreKostantForm A _ _ hnegE
    (mapEquiv_taylorExp_mem_serreKostantForm A _ _ hF
      (mapEquiv_taylorExp_mem_serreKostantForm A _ _ hnegE hu))

private theorem taylorExp_mem_of_stable (D : LieDerivation ℚ (Matrix.ToLieAlgebra ℚ A)
      (Matrix.ToLieAlgebra ℚ A))
    (hD : ∀ y, ∃ n, D^[n] y = 0)
    {W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (hW : ∀ y ∈ W, D y ∈ W) {y : Matrix.ToLieAlgebra ℚ A} (hy : y ∈ W) :
    LieDerivation.taylorExp D hD y ∈ W := by
  obtain ⟨n, hn⟩ := hD y
  rw [LieDerivation.taylorExp_apply_eq_sum _ _ hn]
  refine Submodule.sum_mem W.toSubmodule fun m hm ↦ Submodule.smul_mem _ _ ?_
  clear hm
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hW _ ih

/-- `serreWeylLieEquiv A i` preserves `serreNPlusExcluding A i`. -/
theorem serreWeylLieEquiv_mem_serreNPlusExcluding (i : B)
    {x : Matrix.ToLieAlgebra ℚ A} (hx : x ∈ serreNPlusExcluding A i) :
    serreWeylLieEquiv A i x ∈ serreNPlusExcluding A i := by
  rw [serreWeylLieEquiv_def, IsSerreSystem.weylAut_apply]
  refine taylorExp_mem_of_stable A _ _ (fun y hy ↦ by
    simp only [LieDerivation.ad_apply_apply]
    exact lie_serreE_mem_serreNPlusExcluding A i hy) ?_
  refine taylorExp_mem_of_stable A _ _
    (fun y hy ↦ by
      simp only [LieDerivation.ad_apply_apply]
      rw [neg_lie]
      exact neg_mem (lie_serreF_mem_serreNPlusExcluding A i hy)) ?_
  exact taylorExp_mem_of_stable A _ _ (fun y hy ↦ by
    simp only [LieDerivation.ad_apply_apply]
    exact lie_serreE_mem_serreNPlusExcluding A i hy) hx

/-- `(serreWeylLieEquiv A i).symm` preserves `serreNPlusExcluding A i`. -/
theorem serreWeylLieEquiv_symm_mem_serreNPlusExcluding (i : B)
    {x : Matrix.ToLieAlgebra ℚ A} (hx : x ∈ serreNPlusExcluding A i) :
    (serreWeylLieEquiv A i).symm x ∈ serreNPlusExcluding A i := by
  rw [serreWeylLieEquiv_symm_eq_trans]
  simp only [LieEquiv.trans_apply]
  have hnegE : ∀ y ∈ serreNPlusExcluding A i,
      -(LieDerivation.ad ℚ _ (serreE ℚ A i)) y ∈ serreNPlusExcluding A i := fun y hy ↦ by
    simp only [LieDerivation.ad_apply_apply]
    exact neg_mem (lie_serreE_mem_serreNPlusExcluding A i hy)
  have hposF : ∀ y ∈ serreNPlusExcluding A i,
      -(LieDerivation.ad ℚ _ (-serreF ℚ A i)) y ∈ serreNPlusExcluding A i := fun y hy ↦ by
    simp only [LieDerivation.ad_apply_apply, neg_lie, neg_neg]
    exact lie_serreF_mem_serreNPlusExcluding A i hy
  exact taylorExp_mem_of_stable A _ _ hnegE
    (taylorExp_mem_of_stable A _ _ hposF
      (taylorExp_mem_of_stable A _ _ hnegE hx))

private theorem mapEquiv_mem_envelopingSubalgebra {W : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A)}
    (e : Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A)
    (he : ∀ x ∈ W, e x ∈ W) {u : SerreUEA A}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e u ∈
      TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ W := by
  rw [envelopingSubalgebra_eq_adjoin] at hu ⊢
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι]
    exact Algebra.subset_adjoin ⟨e x, he x hx, rfl⟩
  | algebraMap r =>
    simp only [AlgEquiv.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

/-- `serreWeylUEAEquiv A i` preserves `envelopingSubalgebra ℚ (serreNPlusExcluding A i)`. -/
theorem serreWeylUEAEquiv_mem_envelopingSubalgebra_serreNPlusExcluding (i : B) {u : SerreUEA A}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ
      (serreNPlusExcluding A i)) :
    serreWeylUEAEquiv A i u ∈
      TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlusExcluding A i) :=
  mapEquiv_mem_envelopingSubalgebra A (serreWeylLieEquiv A i)
    (fun _ hx ↦ serreWeylLieEquiv_mem_serreNPlusExcluding A i hx) hu

/-- `(serreWeylUEAEquiv A i).symm` preserves
`envelopingSubalgebra ℚ (serreNPlusExcluding A i)`. -/
theorem serreWeylUEAEquiv_symm_mem_envelopingSubalgebra_serreNPlusExcluding (i : B) {u : SerreUEA A}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ
      (serreNPlusExcluding A i)) :
    (serreWeylUEAEquiv A i).symm u ∈
      TauCeti.UniversalEnvelopingAlgebra.envelopingSubalgebra ℚ (serreNPlusExcluding A i) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact mapEquiv_mem_envelopingSubalgebra A (serreWeylLieEquiv A i).symm
    (fun _ hx ↦ serreWeylLieEquiv_symm_mem_serreNPlusExcluding A i hx) hu

private theorem lie_serreH_of_mem_serreLieDeg (k : B) {γ : B →₀ ℤ}
    {y : Matrix.ToLieAlgebra ℚ A} (hy : y ∈ serreLieDeg A γ) :
    ⁅serreH ℚ A k, y⁆ = ((γ.sum fun r c ↦ A k r * c : ℤ) : ℚ) • y := by
  classical
  let w : (B →₀ ℤ) → ℤ := fun δ ↦ δ.sum fun r c ↦ A k r * c
  have hw_add : ∀ δ₁ δ₂ : B →₀ ℤ, w (δ₁ + δ₂) = w δ₁ + w δ₂ := fun δ₁ δ₂ ↦
    Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _)
  let P : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A) :=
    { carrier := {z | ∀ δ : B →₀ ℤ,
        ⁅serreH ℚ A k, (DirectSum.decompose (serreLieDeg A) z δ : Matrix.ToLieAlgebra ℚ A)⁆ =
          (w δ : ℚ) • (DirectSum.decompose (serreLieDeg A) z δ : Matrix.ToLieAlgebra ℚ A)}
      zero_mem' := fun δ ↦ by simp
      add_mem' := fun {a b} ha hb δ ↦ by
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, lie_add, ha δ, hb δ,
          smul_add]
      smul_mem' := fun c {a} ha δ ↦ by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, lie_smul, ha δ,
          smul_comm]
      lie_mem' := fun {a b} ha hb δ ↦ by
        have hterm : ∀ δ₁ δ₂ : B →₀ ℤ,
            ⁅serreH ℚ A k, (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                (DirectSum.decompose (serreLieDeg A) b δ₂ : Matrix.ToLieAlgebra ℚ A)⁆ δ :
              Matrix.ToLieAlgebra ℚ A)⁆ =
            (w δ : ℚ) • (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                (DirectSum.decompose (serreLieDeg A) b δ₂ : Matrix.ToLieAlgebra ℚ A)⁆ δ :
              Matrix.ToLieAlgebra ℚ A) := fun δ₁ δ₂ ↦ by
          have hbr : ⁅(DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                (DirectSum.decompose (serreLieDeg A) b δ₂ : Matrix.ToLieAlgebra ℚ A)⁆ ∈
              serreLieDeg A (δ₁ + δ₂) :=
            SetLike.GradedBracket.bracket_mem (DirectSum.decompose (serreLieDeg A) a δ₁).property
              (DirectSum.decompose (serreLieDeg A) b δ₂).property
          by_cases hEq : δ₁ + δ₂ = δ
          · subst hEq
            rw [DirectSum.decompose_of_mem_same (serreLieDeg A) hbr, leibniz_lie,
              ha δ₁, hb δ₂, smul_lie, lie_smul, hw_add, Int.cast_add, add_smul]
          · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hbr hEq]; simp
        have hright : ∀ δ₁ (t : Finset (B →₀ ℤ)),
            ⁅serreH ℚ A k, (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                ∑ δ₂ ∈ t, (DirectSum.decompose (serreLieDeg A) b δ₂ :
                  Matrix.ToLieAlgebra ℚ A)⁆ δ : Matrix.ToLieAlgebra ℚ A)⁆ =
            (w δ : ℚ) • (DirectSum.decompose (serreLieDeg A)
              ⁅(DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                ∑ δ₂ ∈ t, (DirectSum.decompose (serreLieDeg A) b δ₂ :
                  Matrix.ToLieAlgebra ℚ A)⁆ δ : Matrix.ToLieAlgebra ℚ A) := fun δ₁ t ↦ by
          induction t using Finset.induction_on with
          | empty => simp
          | @insert δ₂ t hδ₂ ih =>
            rw [Finset.sum_insert hδ₂, lie_add, DirectSum.decompose_add, DirectSum.add_apply,
              Submodule.coe_add, lie_add, smul_add, hterm δ₁ δ₂, ih]
        have hleft : ∀ s : Finset (B →₀ ℤ),
            ⁅serreH ℚ A k, (DirectSum.decompose (serreLieDeg A)
              ⁅∑ δ₁ ∈ s, (DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                b⁆ δ : Matrix.ToLieAlgebra ℚ A)⁆ =
            (w δ : ℚ) • (DirectSum.decompose (serreLieDeg A)
              ⁅∑ δ₁ ∈ s, (DirectSum.decompose (serreLieDeg A) a δ₁ : Matrix.ToLieAlgebra ℚ A),
                b⁆ δ : Matrix.ToLieAlgebra ℚ A) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert δ₁ s hδ₁ ih =>
            rw [Finset.sum_insert hδ₁, add_lie, DirectSum.decompose_add, DirectSum.add_apply,
              Submodule.coe_add, lie_add, smul_add, ih]
            congr 1
            conv_lhs => rw [← DirectSum.sum_support_decompose (serreLieDeg A) b]
            conv_rhs => rw [← DirectSum.sum_support_decompose (serreLieDeg A) b]
            exact hright δ₁ _
        conv_lhs => rw [← DirectSum.sum_support_decompose (serreLieDeg A) a]
        conv_rhs => rw [← DirectSum.sum_support_decompose (serreLieDeg A) a]
        exact hleft _ }
  have hStop : P = ⊤ := by
    rw [eq_top_iff, ← TauCeti.lieSpan_serreGenerators_eq_top ℚ A, LieSubalgebra.lieSpan_le]
    rintro z ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) δ
    · by_cases h0 : (0 : B →₀ ℤ) = δ
      · subst h0
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreH_mem_serreLieDeg A j),
          lie_serreH_serreH]
        simp [w]
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreH_mem_serreLieDeg A j) h0]; simp
    · by_cases hEq : Finsupp.single j (1 : ℤ) = δ
      · subst hEq
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreE_mem_serreLieDeg A j),
          lie_serreH_serreE, Int.cast_smul_eq_zsmul]
        simp [w]
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreE_mem_serreLieDeg A j) hEq]; simp
    · by_cases hEq : -Finsupp.single j (1 : ℤ) = δ
      · subst hEq
        rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (serreF_mem_serreLieDeg A j),
          lie_serreH_serreF]
        have hwneg : w (-Finsupp.single j (1 : ℤ)) = -A k j := by
          have h0 := (hw_add (-Finsupp.single j (1 : ℤ)) (Finsupp.single j (1 : ℤ))).symm
          rw [neg_add_cancel] at h0
          simp only [w, Finsupp.sum_zero_index] at h0
          have hpos : (Finsupp.single j (1 : ℤ)).sum (fun r c ↦ A k r * c) = A k j := by simp
          rw [hpos] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [hwneg, Int.cast_neg, neg_smul, Int.cast_smul_eq_zsmul]
      · rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (serreF_mem_serreLieDeg A j) hEq]; simp
  have hyS := (hStop ▸ LieSubalgebra.mem_top y) γ
  rwa [DirectSum.decompose_of_mem_same (serreLieDeg A) hy] at hyS

private theorem serreLie_decompose_sum_apply {α : Type*} (s : Finset α)
    (f : α → Matrix.ToLieAlgebra ℚ A) (δ : B →₀ ℤ) :
    (DirectSum.decompose (serreLieDeg A) (∑ a ∈ s, f a) δ : Matrix.ToLieAlgebra ℚ A) =
      ∑ a ∈ s, (DirectSum.decompose (serreLieDeg A) (f a) δ : Matrix.ToLieAlgebra ℚ A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, ih]

/-- `serreWeylLieEquiv A i` maps `serreLieDeg A γ` into
`serreLieDeg A (cartanRootRefl A i γ)`. -/
theorem serreWeylLieEquiv_mem_serreLieDeg (hdiag : ∀ i, A i i = 2) (i : B) {γ : B →₀ ℤ}
    {x : Matrix.ToLieAlgebra ℚ A} (hx : x ∈ serreLieDeg A γ) :
    serreWeylLieEquiv A i x ∈ serreLieDeg A (cartanRootRefl A i γ) := by
  classical
  let P : Submodule ℚ (Matrix.ToLieAlgebra ℚ A) :=
    ⨆ k : ℤ, serreLieDeg A (γ + k • Finsupp.single i 1)
  have hE_pres : ∀ y ∈ P, ⁅serreE ℚ A i, y⁆ ∈ P := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem k z hz =>
      refine Submodule.mem_iSup_of_mem (k + 1) ?_
      have hdeg : Finsupp.single i (1 : ℤ) + (γ + k • Finsupp.single i 1) =
          γ + (k + 1) • Finsupp.single i 1 := by
        rw [add_smul, one_smul]; abel
      have hbr := SetLike.GradedBracket.bracket_mem (serreE_mem_serreLieDeg A i) hz
      rwa [vadd_eq_add, hdeg] at hbr
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact P.add_mem h1 h2
  have hF_pres : ∀ y ∈ P, ⁅-serreF ℚ A i, y⁆ ∈ P := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem k z hz =>
      refine Submodule.mem_iSup_of_mem (k - 1) ?_
      have hdeg : -Finsupp.single i (1 : ℤ) + (γ + k • Finsupp.single i 1) =
          γ + (k - 1) • Finsupp.single i 1 := by
        rw [sub_smul, one_smul]; abel
      have hbr := SetLike.GradedBracket.bracket_mem
        ((serreLieDeg A (-Finsupp.single i 1)).neg_mem (serreF_mem_serreLieDeg A i)) hz
      rw [vadd_eq_add, hdeg] at hbr
      exact hbr
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact P.add_mem h1 h2
  have htaylor : ∀ (z : Matrix.ToLieAlgebra ℚ A)
      (hD : ∀ y, ∃ n, (LieDerivation.ad ℚ _ z)^[n] y = 0),
      (∀ y ∈ P, ⁅z, y⁆ ∈ P) →
      ∀ y ∈ P, LieDerivation.taylorExp _ hD y ∈ P := by
    intro z hD hP y hy
    obtain ⟨n, hn⟩ := hD y
    rw [LieDerivation.taylorExp_apply_eq_sum _ _ hn]
    refine Submodule.sum_mem P fun m hm ↦ Submodule.smul_mem P _ ?_
    clear hm
    induction m with
    | zero => simpa using hy
    | succ m ih =>
    rw [Function.iterate_succ_apply', LieDerivation.ad_apply_apply]
    exact hP _ ih
  have hxP : x ∈ P := Submodule.mem_iSup_of_mem 0 (by simpa using hx)
  have hyP : serreWeylLieEquiv A i x ∈ P := by
    rw [serreWeylLieEquiv_def, IsSerreSystem.weylAut_apply]
    exact htaylor _ _ hE_pres _ (htaylor _ _ hF_pres _ (htaylor _ _ hE_pres _ hxP))
  let c : ℤ := γ.sum fun r d ↦ A i r * d
  have heig : ⁅serreH ℚ A i, serreWeylLieEquiv A i x⁆ = (-c : ℚ) • serreWeylLieEquiv A i x := by
    have hbr := (serreWeylLieEquiv A i).map_lie ((serreWeylLieEquiv A i).symm (serreH ℚ A i)) x
    rw [LieEquiv.apply_symm_apply, serreWeylLieEquiv_symm_apply_H A (hdiag i) i, hdiag i,
      show (2 : ℤ) • serreH ℚ A i = (2 : ℤ) • serreH ℚ A i from rfl] at hbr
    have hnegH : serreH ℚ A i - (2 : ℤ) • serreH ℚ A i = -serreH ℚ A i := by module
    rw [hnegH, neg_lie, lie_serreH_of_mem_serreLieDeg A i hx, map_neg, map_smul] at hbr
    rw [← hbr, ← neg_smul]
  have hcomp_zero : ∀ δ : B →₀ ℤ, δ ≠ cartanRootRefl A i γ →
      (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x) δ :
        Matrix.ToLieAlgebra ℚ A) = 0 := by
    intro δ hδ
    by_cases hex : ∃ k : ℤ, δ = γ + k • Finsupp.single i 1
    · obtain ⟨k, rfl⟩ := hex
      have hkc : k ≠ -c := by
        intro hEq
        apply hδ
        rw [hEq, cartanRootRefl_def, neg_smul]
        change γ + -(c • Finsupp.single i 1) = γ - c • Finsupp.single i 1
        rw [sub_eq_add_neg]
      have heig_comp := congrArg
        (fun z ↦ (DirectSum.decompose (serreLieDeg A) z (γ + k • Finsupp.single i 1) :
          Matrix.ToLieAlgebra ℚ A)) heig
      have hlhs : (DirectSum.decompose (serreLieDeg A)
            ⁅serreH ℚ A i, serreWeylLieEquiv A i x⁆ (γ + k • Finsupp.single i 1) :
            Matrix.ToLieAlgebra ℚ A) =
          ⁅serreH ℚ A i, (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x)
            (γ + k • Finsupp.single i 1) : Matrix.ToLieAlgebra ℚ A)⁆ := by
        have hdecomp : serreWeylLieEquiv A i x =
            ∑ ε ∈ (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x)).support,
              (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x) ε :
                Matrix.ToLieAlgebra ℚ A) :=
          (DirectSum.sum_support_decompose (serreLieDeg A) _).symm
        have hbr_mem : ∀ ε, ⁅serreH ℚ A i, (DirectSum.decompose (serreLieDeg A)
            (serreWeylLieEquiv A i x) ε : Matrix.ToLieAlgebra ℚ A)⁆ ∈ serreLieDeg A ε :=
          fun ε ↦ by
            simpa only [vadd_eq_add, zero_add] using SetLike.GradedBracket.bracket_mem
              (serreH_mem_serreLieDeg A i)
              (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x) ε).property
        conv_lhs => rw [hdecomp, lie_sum]
        rw [serreLie_decompose_sum_apply]
        by_cases hmem : γ + k • Finsupp.single i 1 ∈
            (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x)).support
        · rw [Finset.sum_eq_single (γ + k • Finsupp.single i 1)]
          · rw [DirectSum.decompose_of_mem_same (serreLieDeg A) (hbr_mem _)]
          · intro ε _ hε; rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (hbr_mem ε) hε]
          · intro habs; exact absurd hmem habs
        · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hmem]
          · simp
          · intro ε hε
            have hne : ε ≠ γ + k • Finsupp.single i 1 := fun h ↦ hmem (h ▸ hε)
            rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) (hbr_mem ε) hne]
      rw [hlhs, lie_serreH_of_mem_serreLieDeg A i
        (DirectSum.decompose (serreLieDeg A) _ _).property,
        DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul] at heig_comp
      have hw : (γ + k • Finsupp.single i (1 : ℤ)).sum (fun r d ↦ A i r * d) = c + 2 * k := by
        rw [Finsupp.sum_add_index' (fun _ ↦ mul_zero _) (fun _ _ _ ↦ mul_add _ _ _),
          Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.sum_single_index (mul_zero _), hdiag i]
      rw [hw] at heig_comp
      have hdiff : ((c + 2 * k : ℤ) : ℚ) - (-c : ℚ) ≠ 0 := by
        intro h0
        have h0' : (c : ℤ) + 2 * k + c = 0 := by
          exact_mod_cast (by linear_combination h0 : ((c + 2 * k : ℤ) : ℚ) + (c : ℚ) = 0)
        exact hkc (by omega)
      have hzero : (((c + 2 * k : ℤ) : ℚ) - (-c : ℚ)) •
          (DirectSum.decompose (serreLieDeg A) (serreWeylLieEquiv A i x)
            (γ + k • Finsupp.single i 1) : Matrix.ToLieAlgebra ℚ A) = 0 := by
        rw [sub_smul, heig_comp, sub_self]
      exact (smul_eq_zero.mp hzero).resolve_left hdiff
    · have hzero : ∀ y ∈ P,
          (DirectSum.decompose (serreLieDeg A) y δ : Matrix.ToLieAlgebra ℚ A) = 0 := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem k z hz =>
          have hne : γ + k • Finsupp.single i 1 ≠ δ := fun h ↦ hex ⟨k, h.symm⟩
          rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hz hne]
        | zero => simp
        | add _ _ _ _ h1 h2 =>
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h1, h2, add_zero]
      exact hzero _ hyP
  rw [← DirectSum.sum_support_decompose (serreLieDeg A) (serreWeylLieEquiv A i x)]
  refine Submodule.sum_mem _ fun δ _ ↦ ?_
  by_cases hδ : δ = cartanRootRefl A i γ
  · subst hδ; exact (DirectSum.decompose (serreLieDeg A) _ _).property
  · rw [hcomp_zero δ hδ]; exact zero_mem _

/-- `(serreWeylLieEquiv A i).symm` maps `serreLieDeg A γ` into
`serreLieDeg A (cartanRootRefl A i γ)`. -/
theorem serreWeylLieEquiv_symm_mem_serreLieDeg (hdiag : ∀ i, A i i = 2) (i : B) {γ : B →₀ ℤ}
    {y : Matrix.ToLieAlgebra ℚ A} (hy : y ∈ serreLieDeg A γ) :
    (serreWeylLieEquiv A i).symm y ∈ serreLieDeg A (cartanRootRefl A i γ) := by
  classical
  let z := (serreWeylLieEquiv A i).symm y
  have hz_eq : serreWeylLieEquiv A i z = y := (serreWeylLieEquiv A i).apply_symm_apply y
  have hcomp_zero : ∀ δ : B →₀ ℤ, δ ≠ cartanRootRefl A i γ →
      (DirectSum.decompose (serreLieDeg A) z δ : Matrix.ToLieAlgebra ℚ A) = 0 := by
    intro δ hδ
    have hne : γ ≠ cartanRootRefl A i δ := fun h ↦ hδ <| by
      rw [h, cartanRootRefl_apply_self hdiag i]
    have hmem := serreWeylLieEquiv_mem_serreLieDeg A hdiag i
      (DirectSum.decompose (serreLieDeg A) z δ).property
    have hdec : (DirectSum.decompose (serreLieDeg A) y (cartanRootRefl A i δ) :
        Matrix.ToLieAlgebra ℚ A) = 0 := by
      rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hy hne]
    have hsum : y = ∑ ε ∈ (DirectSum.decompose (serreLieDeg A) z).support,
        serreWeylLieEquiv A i (DirectSum.decompose (serreLieDeg A) z ε :
          Matrix.ToLieAlgebra ℚ A) := by
      conv_lhs =>
        rw [← hz_eq, ← DirectSum.sum_support_decompose (serreLieDeg A) z, map_sum]
    have hproj := congrArg
      (fun u ↦ (DirectSum.decompose (serreLieDeg A) u (cartanRootRefl A i δ) :
        Matrix.ToLieAlgebra ℚ A)) hsum
    rw [hdec, serreLie_decompose_sum_apply] at hproj
    have hinj : Function.Injective (cartanRootRefl A i) :=
      Function.Involutive.injective (cartanRootRefl_apply_self hdiag i)
    by_cases hmem_supp : δ ∈ (DirectSum.decompose (serreLieDeg A) z).support
    · rw [Finset.sum_eq_single δ] at hproj
      · rw [DirectSum.decompose_of_mem_same (serreLieDeg A) hmem] at hproj
        exact (serreWeylLieEquiv A i).injective (hproj.symm.trans (map_zero _).symm)
      · intro ε _ hεδ
        have hmem_ε := serreWeylLieEquiv_mem_serreLieDeg A hdiag i
          (DirectSum.decompose (serreLieDeg A) z ε).property
        rw [DirectSum.decompose_of_mem_ne (serreLieDeg A) hmem_ε (hinj.ne hεδ)]
      · intro habs; exact absurd hmem_supp habs
    · have h0 : DirectSum.decompose (serreLieDeg A) z δ = 0 :=
        DFinsupp.notMem_support_iff.mp hmem_supp
      simp [h0]
  change z ∈ serreLieDeg A (cartanRootRefl A i γ)
  rw [← DirectSum.sum_support_decompose (serreLieDeg A) z]
  refine Submodule.sum_mem _ fun δ _ ↦ ?_
  by_cases hδ : δ = cartanRootRefl A i γ
  · subst hδ; exact (DirectSum.decompose (serreLieDeg A) z _).property
  · rw [hcomp_zero δ hδ]; exact zero_mem _

private theorem mapEquiv_mem_serreUEADeg_of_lie (e : Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆
    Matrix.ToLieAlgebra ℚ A) (f : (B →₀ ℤ) →+ (B →₀ ℤ))
    (he : ∀ δ, ∀ x ∈ serreLieDeg A δ, e x ∈ serreLieDeg A (f δ))
    {γ : B →₀ ℤ} {u : SerreUEA A} (hu : u ∈ serreUEADeg A γ) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e u ∈ serreUEADeg A (f γ) := by
  let p : Submodule ℚ (SerreUEA A) :=
    (serreUEADeg A (f γ)).comap (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e).toLinearMap
  change u ∈ p
  refine (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_le_iff (serreLieDeg A) γ p).mpr
    ?_ hu
  intro l hl
  simp only [p, Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_list_prod, List.map_map]
  let l' : List (Σ δ, serreLieDeg A δ) :=
    l.map fun x ↦ ⟨f x.1, e (x.2 : Matrix.ToLieAlgebra ℚ A), he x.1 x.2 x.2.property⟩
  have hl'_sum : (l'.map Sigma.fst).sum = f γ := by
    rw [show l'.map Sigma.fst = (l.map Sigma.fst).map f by simp [l'],
      ← map_list_sum f (l.map Sigma.fst), hl]
  have hl'_prod :
      (l'.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : Matrix.ToLieAlgebra ℚ A)).prod =
      (l.map ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e : SerreUEA A → SerreUEA A) ∘
        fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : Matrix.ToLieAlgebra ℚ A))).prod := by
    simp only [l', List.map_map]; congr 1; ext x; simp
  rw [← hl'_prod, ← hl'_sum]
  exact TauCeti.UniversalEnvelopingAlgebra.prod_mem_homogeneousSubmodule (serreLieDeg A) l'

/-- `serreWeylUEAEquiv A i` maps `serreUEADeg A γ` into `serreUEADeg A (cartanRootRefl A i γ)`. -/
theorem serreWeylUEAEquiv_mem_serreUEADeg (hdiag : ∀ i, A i i = 2) (i : B) {γ : B →₀ ℤ}
    {u : SerreUEA A} (hu : u ∈ serreUEADeg A γ) :
    serreWeylUEAEquiv A i u ∈ serreUEADeg A (cartanRootRefl A i γ) :=
  mapEquiv_mem_serreUEADeg_of_lie A (serreWeylLieEquiv A i) (cartanRootRefl A i)
    (fun _ _ hx ↦ serreWeylLieEquiv_mem_serreLieDeg A hdiag i hx) hu

/-- `(serreWeylUEAEquiv A i).symm` maps `serreUEADeg A γ` into
`serreUEADeg A (cartanRootRefl A i γ)`. -/
theorem serreWeylUEAEquiv_symm_mem_serreUEADeg (hdiag : ∀ i, A i i = 2) (i : B) {γ : B →₀ ℤ}
    {u : SerreUEA A} (hu : u ∈ serreUEADeg A γ) :
    (serreWeylUEAEquiv A i).symm u ∈ serreUEADeg A (cartanRootRefl A i γ) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact mapEquiv_mem_serreUEADeg_of_lie A (serreWeylLieEquiv A i).symm (cartanRootRefl A i)
    (fun _ _ hx ↦ serreWeylLieEquiv_symm_mem_serreLieDeg A hdiag i hx) hu

private theorem comul_mapEquiv (e : Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A)
    (u : SerreUEA A) :
    Coalgebra.comul (R := ℚ) (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e u) =
      TensorProduct.map (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e).toLinearMap
        (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e).toLinearMap
        (Coalgebra.comul (R := ℚ) u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x => simp
  | algebraMap r =>
    have h1 : Coalgebra.comul (R := ℚ) (1 : SerreUEA A) = 1 ⊗ₜ[ℚ] 1 := by
      rw [← Bialgebra.comulAlgHom_apply (R := ℚ), map_one]; rfl
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, h1, TensorProduct.map_tmul,
      AlgEquiv.toLinearMap_apply, map_one]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    simp only [map_mul, Bialgebra.comul_mul] at ha hb ⊢
    rw [ha, hb]
    let f : SerreUEA A ⊗[ℚ] SerreUEA A →ₐ[ℚ] SerreUEA A ⊗[ℚ] SerreUEA A :=
      Algebra.TensorProduct.map (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e).toAlgHom
        (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e).toAlgHom
    exact (map_mul f (Coalgebra.comul (R := ℚ) a) (Coalgebra.comul (R := ℚ) b)).symm

private theorem counit_mapEquiv (e : Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A)
    (u : SerreUEA A) :
    Coalgebra.counit (R := ℚ) (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e u) =
      Coalgebra.counit (R := ℚ) u := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x =>
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, TauCeti.UniversalEnvelopingAlgebra.counit_ι]
  | algebraMap r => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, Bialgebra.counit_mul, ha, hb]

/-- `serreWeylUEAEquiv A i` commutes with `Coalgebra.comul`. -/
theorem comul_serreWeylUEAEquiv (i : B) (u : SerreUEA A) :
    Coalgebra.comul (R := ℚ) (serreWeylUEAEquiv A i u) =
      TensorProduct.map (serreWeylUEAEquiv A i).toLinearMap
        (serreWeylUEAEquiv A i).toLinearMap (Coalgebra.comul (R := ℚ) u) :=
  comul_mapEquiv A (serreWeylLieEquiv A i) u

/-- `(serreWeylUEAEquiv A i).symm` commutes with `Coalgebra.comul`. -/
theorem comul_serreWeylUEAEquiv_symm (i : B) (u : SerreUEA A) :
    Coalgebra.comul (R := ℚ) ((serreWeylUEAEquiv A i).symm u) =
      TensorProduct.map (serreWeylUEAEquiv A i).symm.toLinearMap
        (serreWeylUEAEquiv A i).symm.toLinearMap (Coalgebra.comul (R := ℚ) u) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact comul_mapEquiv A (serreWeylLieEquiv A i).symm u

/-- `serreWeylUEAEquiv A i` commutes with `Coalgebra.counit`. -/
theorem counit_serreWeylUEAEquiv (i : B) (u : SerreUEA A) :
    Coalgebra.counit (R := ℚ) (serreWeylUEAEquiv A i u) = Coalgebra.counit (R := ℚ) u :=
  counit_mapEquiv A _ u

/-- `(serreWeylUEAEquiv A i).symm` commutes with `Coalgebra.counit`. -/
theorem counit_serreWeylUEAEquiv_symm (i : B) (u : SerreUEA A) :
    Coalgebra.counit (R := ℚ) ((serreWeylUEAEquiv A i).symm u) = Coalgebra.counit (R := ℚ) u := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact counit_mapEquiv A _ u

private theorem antipode_mapEquiv (e : Matrix.ToLieAlgebra ℚ A ≃ₗ⁅ℚ⁆ Matrix.ToLieAlgebra ℚ A)
    (u : SerreUEA A) :
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e (HopfAlgebra.antipode ℚ u) =
      HopfAlgebra.antipode ℚ (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℚ e u) := by
  have hS : ∀ v : SerreUEA A,
      HopfAlgebra.antipode ℚ v = UniversalEnvelopingAlgebra.antipode ℚ v := fun _ ↦ rfl
  simp_rw [hS]
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι x => simp
  | algebraMap r => simp only [UniversalEnvelopingAlgebra.antipode_algebraMap, AlgEquiv.commutes]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    simp only [UniversalEnvelopingAlgebra.antipode_mul_antidistrib, map_mul, ha, hb]

/-- `serreWeylUEAEquiv A i` commutes with `HopfAlgebra.antipode`. -/
theorem antipode_serreWeylUEAEquiv (i : B) (u : SerreUEA A) :
    serreWeylUEAEquiv A i (HopfAlgebra.antipode ℚ u) =
      HopfAlgebra.antipode ℚ (serreWeylUEAEquiv A i u) := antipode_mapEquiv A _ u

/-- `(serreWeylUEAEquiv A i).symm` commutes with `HopfAlgebra.antipode`. -/
theorem antipode_serreWeylUEAEquiv_symm (i : B) (u : SerreUEA A) :
    (serreWeylUEAEquiv A i).symm (HopfAlgebra.antipode ℚ u) =
      HopfAlgebra.antipode ℚ ((serreWeylUEAEquiv A i).symm u) := by
  rw [serreWeylUEAEquiv_def, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
  exact antipode_mapEquiv A _ u

end WeylAutomorphisms
end AlgebraicGeometry.Parahoric
