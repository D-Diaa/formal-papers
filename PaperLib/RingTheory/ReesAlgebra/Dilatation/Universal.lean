/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.ReesAlgebra.Dilatation.Basic
public import Mathlib.Algebra.Algebra.Tower

import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Universal Property, Reindexing, and Two-Stage Decomposition of Dilatations

This module develops the categorical and functorial properties of multi-centered dilatations over a
commutative ring `A`:

1. **Universal property**: `PaperLib.RingTheory.Multicenter.Dilatation.desc`, `@[simp] desc_frac`,
   `desc_fracSingle`, `@[ext] algHom_ext`, `algHom_eq_desc`, and `existsUnique_algHom`.
2. **Canonical set-indexed reindexing**: `PaperLib.RingTheory.Multicenter.reindex` (collapsing
   duplicate center pairs onto `Set.range (fun i ↦ (M.ideal i, M.elem i))`) and
   `PaperLib.RingTheory.Multicenter.Dilatation.reindexAlgEquiv :
     (M.reindex).Dilatation ≃ₐ[A] M.Dilatation`.
3. **Two-stage decomposition**: `PaperLib.RingTheory.Multicenter.restrict M K`,
   `PaperLib.RingTheory.Multicenter.complement M K`,
   `PaperLib.RingTheory.Multicenter.Dilatation.restrictToDilatation M K`,
   `PaperLib.RingTheory.Multicenter.Dilatation.twoStageAlgHom`,
   `PaperLib.RingTheory.Multicenter.Dilatation.twoStageAlgHom_unique`,
   `PaperLib.RingTheory.Multicenter.Dilatation.twoStageAlgEquiv :
     (M.complement K).Dilatation ≃ₐ[(M.restrict K).Dilatation] M.Dilatation`, and
   `PaperLib.RingTheory.Multicenter.Dilatation.existsUnique_twoStageAlgEquiv`.
-/

public section

universe u v w

namespace PaperLib.RingTheory

namespace Multicenter

section Universal

variable {A : Type u} [CommRing A]

private theorem map_largeIdeal_le_span_elem_target {B : Type v} [CommRing B] [Algebra A B]
    (M : Multicenter.{u, w} A)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)})
    (i : M.index) :
    Ideal.map (algebraMap A B) (M.largeIdeal i) ≤
      Ideal.span {algebraMap A B (M.elem i)} := by
  rw [M.largeIdeal_def, Ideal.add_eq_sup, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  exact sup_le (hM i) le_rfl

private theorem map_prodLargeIdealPower_le_span_familyPow {B : Type v} [CommRing B] [Algebra A B]
    (M : Multicenter.{u, w} A)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)})
    (ν : M.index →₀ ℕ) :
    Ideal.map (algebraMap A B) (M.prodLargeIdealPower ν) ≤
      Ideal.span {algebraMap A B (M.familyPow ν)} := by
  classical
  rw [M.prodLargeIdealPower_def, M.familyPow_def, Finsupp.prod, Finsupp.prod]
  induction ν.support using Finset.induction_on with
  | empty =>
    simp [Ideal.map_top, Ideal.span_singleton_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Ideal.map_mul, Ideal.map_pow, map_mul,
      map_pow, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
    exact Ideal.mul_mono
      (Ideal.pow_right_mono (map_largeIdeal_le_span_elem_target M hM i) (ν i)) ih

private theorem algebraMap_familyPow_mem_nonZeroDivisors {B : Type v} [CommRing B] [Algebra A B]
    (M : Multicenter.{u, w} A) (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (ν : M.index →₀ ℕ) :
    algebraMap A B (M.familyPow ν) ∈ nonZeroDivisors B := by
  rw [M.familyPow_def, Finsupp.prod, map_prod]
  refine prod_mem fun i _ ↦ ?_
  rw [map_pow]
  exact pow_mem (ha i) (ν i)

namespace Dilatation

/-- Universal property of `M.Dilatation`: any `A`-algebra `B` in which each `M.elem i` maps to a
non-zero-divisor and each `M.ideal i` maps into `Ideal.span {algebraMap A B (M.elem i)}` admits a
canonical `A`-algebra homomorphism `M.Dilatation →ₐ[A] B`. -/
noncomputable def desc {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)}) :
    M.Dilatation →ₐ[A] B :=
  have hex : ∀ (ν : M.index →₀ ℕ) (x : A), x ∈ M.prodLargeIdealPower ν →
      ∃! b : B, algebraMap A B (M.familyPow ν) * b = algebraMap A B x := by
    intro ν x hx
    have hx' : algebraMap A B x ∈ Ideal.span {algebraMap A B (M.familyPow ν)} :=
      map_prodLargeIdealPower_le_span_familyPow M hM ν (Ideal.mem_map_of_mem _ hx)
    rw [Ideal.mem_span_singleton] at hx'
    rcases hx' with ⟨b, hb⟩
    refine ⟨b, hb.symm, fun b' hb' ↦ ?_⟩
    exact (mul_cancel_left_mem_nonZeroDivisors
      (algebraMap_familyPow_mem_nonZeroDivisors M ha ν)).mp (hb'.trans hb)
  let val : ∀ (ν : M.index →₀ ℕ) (x : A), x ∈ M.prodLargeIdealPower ν → B :=
    fun ν x hx ↦ Classical.choose (hex ν x hx).exists
  have val_spec : ∀ (ν : M.index →₀ ℕ) (x : A) (hx : x ∈ M.prodLargeIdealPower ν),
      algebraMap A B (M.familyPow ν) * val ν x hx = algebraMap A B x :=
    fun ν x hx ↦ Classical.choose_spec (hex ν x hx).exists
  have eq_val : ∀ (ν : M.index →₀ ℕ) (x : A) (hx : x ∈ M.prodLargeIdealPower ν) {b : B},
      algebraMap A B (M.familyPow ν) * b = algebraMap A B x → b = val ν x hx :=
    fun ν x hx _ hb ↦ (hex ν x hx).unique hb (val_spec ν x hx)
  have val_wd : ∀ {ν₁ ν₂ : M.index →₀ ℕ} {x₁ x₂ : A}
      (hx₁ : x₁ ∈ M.prodLargeIdealPower ν₁) (hx₂ : x₂ ∈ M.prodLargeIdealPower ν₂)
      (κ : M.index →₀ ℕ),
      M.familyPow (κ + ν₂) * x₁ = M.familyPow (κ + ν₁) * x₂ →
      val ν₁ x₁ hx₁ = val ν₂ x₂ hx₂ := by
    intro ν₁ ν₂ x₁ x₂ hx₁ hx₂ κ hκ
    have hreg : algebraMap A B (M.familyPow (κ + ν₁ + ν₂)) ∈ nonZeroDivisors B :=
      algebraMap_familyPow_mem_nonZeroDivisors M ha (κ + ν₁ + ν₂)
    refine (mul_cancel_left_mem_nonZeroDivisors hreg).mp ?_
    have e₁ : κ + ν₁ + ν₂ = (κ + ν₂) + ν₁ := by
      simp only [add_assoc, add_comm ν₁ ν₂]
    have e₂ : κ + ν₁ + ν₂ = (κ + ν₁) + ν₂ := rfl
    have h₁ : algebraMap A B (M.familyPow (κ + ν₁ + ν₂)) * val ν₁ x₁ hx₁ =
        algebraMap A B (M.familyPow (κ + ν₂) * x₁) := by
      rw [e₁, M.familyPow_add, map_mul, mul_assoc, val_spec ν₁ x₁ hx₁, ← map_mul]
    have h₂ : algebraMap A B (M.familyPow (κ + ν₁ + ν₂)) * val ν₂ x₂ hx₂ =
        algebraMap A B (M.familyPow (κ + ν₁) * x₂) := by
      rw [e₂, M.familyPow_add, map_mul, mul_assoc, val_spec ν₂ x₂ hx₂, ← map_mul]
    rw [h₁, h₂, hκ]
  { toFun := fun z ↦ liftOn z val val_wd
    map_one' := by
      rw [← frac_one, liftOn_frac]
      symm
      exact eq_val 0 1 (by rw [M.prodLargeIdealPower_zero]; exact Submodule.mem_top) (by simp)
    map_mul' := fun z₁ z₂ ↦ by
      induction z₁, z₂ using Dilatation.induction_on₂ with
      | h ν₁ x₁ hx₁ ν₂ x₂ hx₂ =>
        rw [frac_mul, liftOn_frac, liftOn_frac, liftOn_frac]
        symm
        refine eq_val (ν₁ + ν₂) (x₁ * x₂) (M.mul_mem_prodLargeIdealPower_add hx₁ hx₂) ?_
        rw [M.familyPow_add, map_mul, map_mul]
        calc
          algebraMap A B (M.familyPow ν₁) * algebraMap A B (M.familyPow ν₂) *
              (val ν₁ x₁ hx₁ * val ν₂ x₂ hx₂)
              = (algebraMap A B (M.familyPow ν₁) * val ν₁ x₁ hx₁) *
                  (algebraMap A B (M.familyPow ν₂) * val ν₂ x₂ hx₂) := by ring
          _ = algebraMap A B x₁ * algebraMap A B x₂ := by
            rw [val_spec ν₁ x₁ hx₁, val_spec ν₂ x₂ hx₂]
    map_zero' := by
      rw [← frac_zero, liftOn_frac]
      symm
      exact eq_val 0 0 (M.prodLargeIdealPower 0).zero_mem (by simp)
    map_add' := fun z₁ z₂ ↦ by
      induction z₁, z₂ using Dilatation.induction_on₂ with
      | h ν₁ x₁ hx₁ ν₂ x₂ hx₂ =>
        rw [frac_add, liftOn_frac, liftOn_frac, liftOn_frac]
        symm
        refine eq_val (ν₁ + ν₂) (M.familyPow ν₂ * x₁ + M.familyPow ν₁ * x₂)
          (M.add_mem_prodLargeIdealPower_add hx₁ hx₂) ?_
        rw [M.familyPow_add, map_add, map_mul, map_mul, map_mul]
        calc
          algebraMap A B (M.familyPow ν₁) * algebraMap A B (M.familyPow ν₂) *
              (val ν₁ x₁ hx₁ + val ν₂ x₂ hx₂)
              = algebraMap A B (M.familyPow ν₂) *
                    (algebraMap A B (M.familyPow ν₁) * val ν₁ x₁ hx₁) +
                  algebraMap A B (M.familyPow ν₁) *
                    (algebraMap A B (M.familyPow ν₂) * val ν₂ x₂ hx₂) := by ring
          _ = algebraMap A B (M.familyPow ν₂) * algebraMap A B x₁ +
                algebraMap A B (M.familyPow ν₁) * algebraMap A B x₂ := by
              rw [val_spec ν₁ x₁ hx₁, val_spec ν₂ x₂ hx₂]
    commutes' := fun r ↦ by
      rw [algebraMap_eq_frac, liftOn_frac]
      symm
      exact eq_val 0 r (by rw [M.prodLargeIdealPower_zero]; exact Submodule.mem_top) (by simp) }

@[simp]
theorem desc_frac {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)})
    (ν : M.index →₀ ℕ) (x : A) (hx : x ∈ M.prodLargeIdealPower ν) :
    algebraMap A B (M.familyPow ν) * desc M ha hM (frac M ν x hx) = algebraMap A B x := by
  have hcomm := (desc M ha hM).commutes
  have hmul := map_mul (desc M ha hM) (algebraMap A M.Dilatation (M.familyPow ν)) (frac M ν x hx)
  rw [← hcomm (M.familyPow ν), ← hmul, algebraMap_familyPow_mul_frac, hcomm x]

@[simp]
theorem desc_fracSingle {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)})
    (i : M.index) (x : A) (hx : x ∈ M.largeIdeal i) :
    algebraMap A B (M.elem i) * desc M ha hM (fracSingle M i x hx) = algebraMap A B x := by
  have hx' : x ∈ M.prodLargeIdealPower (Finsupp.single i 1) := by
    simpa only [prodLargeIdealPower_single, pow_one] using hx
  rw [fracSingle_def]
  simpa only [familyPow_single, pow_one] using desc_frac M ha hM (Finsupp.single i 1) x hx'

/-- Extensionality for `A`-algebra homomorphisms out of `M.Dilatation` on fractions. -/
@[ext 1100]
theorem algHom_ext {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    {φ₁ φ₂ : M.Dilatation →ₐ[A] B}
    (h : ∀ (ν : M.index →₀ ℕ) (x : A) (hx : x ∈ M.prodLargeIdealPower ν),
      φ₁ (frac M ν x hx) = φ₂ (frac M ν x hx)) :
    φ₁ = φ₂ := by
  ext z
  induction z using Dilatation.induction_on with
  | h ν x hx => exact h ν x hx

/-- Any `A`-algebra homomorphism out of `M.Dilatation` into `B` coincides with `desc M ha hM`
whenever `ha` and `hM` hold in `B`. -/
theorem algHom_eq_desc {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)})
    (φ : M.Dilatation →ₐ[A] B) :
    φ = desc M ha hM := by
  refine algHom_ext M fun ν x hx ↦ ?_
  refine (mul_cancel_left_mem_nonZeroDivisors
    (algebraMap_familyPow_mem_nonZeroDivisors M ha ν)).mp ?_
  rw [desc_frac, ← φ.commutes, ← map_mul, algebraMap_familyPow_mul_frac, φ.commutes]

/-- Existence and uniqueness of the induced `A`-algebra homomorphism `M.Dilatation →ₐ[A] B`. -/
theorem existsUnique_algHom {B : Type v} [CommRing B] [Algebra A B] (M : Multicenter.{u, w} A)
    (ha : ∀ i, algebraMap A B (M.elem i) ∈ nonZeroDivisors B)
    (hM : ∀ i, Ideal.map (algebraMap A B) (M.ideal i) ≤
      Ideal.span {algebraMap A B (M.elem i)}) :
    ∃! _φ : M.Dilatation →ₐ[A] B, True :=
  ⟨desc M ha hM, trivial, fun _ _ ↦ algHom_eq_desc M ha hM _⟩

end Dilatation

/-! ### Canonical set-indexed reindexing -/

/-- Reindex a multicenter `M` over the set of distinct pairs `(M.ideal i, M.elem i)` in
`Ideal A × A`. -/
@[expose]
def reindex (M : Multicenter.{u, w} A) : Multicenter.{u, u} A where
  index := Set.range (fun i ↦ (M.ideal i, M.elem i))
  ideal p := p.1.1
  elem p := p.1.2

@[simp]
theorem reindex_ideal (M : Multicenter.{u, w} A) (p : M.reindex.index) :
    M.reindex.ideal p = p.1.1 :=
  rfl

@[simp]
theorem reindex_elem (M : Multicenter.{u, w} A) (p : M.reindex.index) :
    M.reindex.elem p = p.1.2 :=
  rfl

namespace Dilatation

/-- Canonical `A`-algebra isomorphism `(M.reindex).Dilatation ≃ₐ[A] M.Dilatation`. -/
noncomputable def reindexAlgEquiv (M : Multicenter.{u, w} A) :
    (M.reindex).Dilatation ≃ₐ[A] M.Dilatation :=
  let toFun : (M.reindex).Dilatation →ₐ[A] M.Dilatation :=
    desc M.reindex
      (fun p ↦ by
        obtain ⟨i, hi⟩ := p.2
        have helem : M.reindex.elem p = M.elem i := congrArg Prod.snd hi.symm
        rw [helem]
        exact nonZeroDivisor_algebraMap_elem M i)
      (fun p ↦ by
        obtain ⟨i, hi⟩ := p.2
        have hideal : M.reindex.ideal p = M.ideal i := congrArg Prod.fst hi.symm
        have helem : M.reindex.elem p = M.elem i := congrArg Prod.snd hi.symm
        rw [hideal, helem]
        exact map_ideal_le_span_elem M i)
  let invFun : M.Dilatation →ₐ[A] (M.reindex).Dilatation :=
    desc M
      (fun i ↦ nonZeroDivisor_algebraMap_elem M.reindex ⟨(M.ideal i, M.elem i), ⟨i, rfl⟩⟩)
      (fun i ↦ map_ideal_le_span_elem M.reindex ⟨(M.ideal i, M.elem i), ⟨i, rfl⟩⟩)
  AlgEquiv.ofAlgHom toFun invFun
    ((algHom_eq_desc M
      (fun i ↦ nonZeroDivisor_algebraMap_elem M i)
      (fun i ↦ map_ideal_le_span_elem M i)
      (toFun.comp invFun)).trans
      (algHom_eq_desc M
        (fun i ↦ nonZeroDivisor_algebraMap_elem M i)
        (fun i ↦ map_ideal_le_span_elem M i)
        (AlgHom.id A M.Dilatation)).symm)
    ((algHom_eq_desc M.reindex
      (fun p ↦ nonZeroDivisor_algebraMap_elem M.reindex p)
      (fun p ↦ map_ideal_le_span_elem M.reindex p)
      (invFun.comp toFun)).trans
      (algHom_eq_desc M.reindex
        (fun p ↦ nonZeroDivisor_algebraMap_elem M.reindex p)
        (fun p ↦ map_ideal_le_span_elem M.reindex p)
        (AlgHom.id A (M.reindex).Dilatation)).symm)

end Dilatation

/-! ### Restriction, complementary multicenter, and two-stage dilatations -/

/-- Restrict a multicenter `M` to a subset `K : Set M.index`. -/
@[expose]
def restrict (M : Multicenter.{u, w} A) (K : Set M.index) : Multicenter.{u, w} A where
  index := K
  ideal i := M.ideal i.1
  elem i := M.elem i.1

@[simp]
theorem restrict_ideal (M : Multicenter.{u, w} A) (K : Set M.index) (i : (M.restrict K).index) :
    (M.restrict K).ideal i = M.ideal i.1 :=
  rfl

@[simp]
theorem restrict_elem (M : Multicenter.{u, w} A) (K : Set M.index) (i : (M.restrict K).index) :
    (M.restrict K).elem i = M.elem i.1 :=
  rfl

/-- Complementary multicenter on `(M.restrict K).Dilatation` indexed by `{i : M.index // i ∉ K}`
with extended ideals `Ideal.map (algebraMap A (M.restrict K).Dilatation) (M.ideal i)` and elements
`algebraMap A (M.restrict K).Dilatation (M.elem i)`. -/
@[expose]
noncomputable def complement (M : Multicenter.{u, w} A) (K : Set M.index) :
    Multicenter.{max u w, w} (M.restrict K).Dilatation where
  index := {i : M.index // i ∉ K}
  ideal i := Ideal.map (algebraMap A (M.restrict K).Dilatation) (M.ideal i.1)
  elem i := algebraMap A (M.restrict K).Dilatation (M.elem i.1)

@[simp]
theorem complement_ideal (M : Multicenter.{u, w} A) (K : Set M.index)
    (i : (M.complement K).index) :
    (M.complement K).ideal i =
      Ideal.map (algebraMap A (M.restrict K).Dilatation) (M.ideal i.1) :=
  rfl

@[simp]
theorem complement_elem (M : Multicenter.{u, w} A) (K : Set M.index)
    (i : (M.complement K).index) :
    (M.complement K).elem i = algebraMap A (M.restrict K).Dilatation (M.elem i.1) :=
  rfl

namespace Dilatation

/-- Canonical `A`-algebra homomorphism `(M.restrict K).Dilatation →ₐ[A] M.Dilatation` induced by
inclusion of the index subset `K`. -/
noncomputable def restrictToDilatation (M : Multicenter.{u, w} A) (K : Set M.index) :
    (M.restrict K).Dilatation →ₐ[A] M.Dilatation :=
  desc (M.restrict K)
    (fun i ↦ nonZeroDivisor_algebraMap_elem M i.1)
    (fun i ↦ map_ideal_le_span_elem M i.1)

noncomputable instance instAlgebraRestrictDilatation (M : Multicenter.{u, w} A)
    (K : Set M.index) :
    Algebra (M.restrict K).Dilatation M.Dilatation :=
  (restrictToDilatation M K).toRingHom.toAlgebra

instance instIsScalarTowerRestrictDilatation (M : Multicenter.{u, w} A) (K : Set M.index) :
    IsScalarTower A (M.restrict K).Dilatation M.Dilatation :=
  IsScalarTower.of_algebraMap_eq fun r ↦ ((restrictToDilatation M K).commutes r).symm

noncomputable instance instAlgebraComplementDilatation (M : Multicenter.{u, w} A)
    (K : Set M.index) :
    Algebra A (M.complement K).Dilatation :=
  Algebra.compHom (M.complement K).Dilatation (algebraMap A (M.restrict K).Dilatation)

instance instIsScalarTowerComplementDilatation (M : Multicenter.{u, w} A) (K : Set M.index) :
    IsScalarTower A (M.restrict K).Dilatation (M.complement K).Dilatation :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem twoStage_elem_mem_nonZeroDivisors (M : Multicenter.{u, w} A) (K : Set M.index)
    (i : (M.complement K).index) :
    algebraMap (M.restrict K).Dilatation M.Dilatation ((M.complement K).elem i) ∈
      nonZeroDivisors M.Dilatation := by
  change restrictToDilatation M K (algebraMap A (M.restrict K).Dilatation (M.elem i.1)) ∈
    nonZeroDivisors M.Dilatation
  rw [(restrictToDilatation M K).commutes]
  exact nonZeroDivisor_algebraMap_elem M i.1

private theorem twoStage_map_ideal_le_span_elem (M : Multicenter.{u, w} A) (K : Set M.index)
    (i : (M.complement K).index) :
    Ideal.map (algebraMap (M.restrict K).Dilatation M.Dilatation) ((M.complement K).ideal i) ≤
      Ideal.span {algebraMap (M.restrict K).Dilatation M.Dilatation ((M.complement K).elem i)} := by
  have hcomp : (algebraMap (M.restrict K).Dilatation M.Dilatation).comp
      (algebraMap A (M.restrict K).Dilatation) = algebraMap A M.Dilatation :=
    RingHom.ext fun r ↦ (restrictToDilatation M K).commutes r
  rw [complement_ideal, complement_elem, Ideal.map_map, hcomp]
  change Ideal.map (algebraMap A M.Dilatation) (M.ideal i.1) ≤
    Ideal.span {restrictToDilatation M K (algebraMap A (M.restrict K).Dilatation (M.elem i.1))}
  rw [(restrictToDilatation M K).commutes]
  exact map_ideal_le_span_elem M i.1

/-- Canonical `(M.restrict K).Dilatation`-algebra homomorphism from the two-stage dilatation
`(M.complement K).Dilatation` to `M.Dilatation`. -/
noncomputable def twoStageAlgHom (M : Multicenter.{u, w} A) (K : Set M.index) :
    (M.complement K).Dilatation →ₐ[(M.restrict K).Dilatation] M.Dilatation :=
  desc (M.complement K)
    (twoStage_elem_mem_nonZeroDivisors M K)
    (twoStage_map_ideal_le_span_elem M K)

/-- Uniqueness of the `(M.restrict K).Dilatation`-algebra homomorphism out of
`(M.complement K).Dilatation` into `M.Dilatation`. -/
theorem twoStageAlgHom_unique (M : Multicenter.{u, w} A) (K : Set M.index)
    (φ : (M.complement K).Dilatation →ₐ[(M.restrict K).Dilatation] M.Dilatation) :
    φ = twoStageAlgHom M K :=
  algHom_eq_desc (M.complement K)
    (twoStage_elem_mem_nonZeroDivisors M K)
    (twoStage_map_ideal_le_span_elem M K)
    φ

/-- Canonical `(M.restrict K).Dilatation`-algebra isomorphism between the two-stage dilatation
`(M.complement K).Dilatation` and `M.Dilatation`. -/
noncomputable def twoStageAlgEquiv (M : Multicenter.{u, w} A) (K : Set M.index) :
    (M.complement K).Dilatation ≃ₐ[(M.restrict K).Dilatation] M.Dilatation :=
  have haBase : ∀ i : M.index,
      algebraMap A (M.complement K).Dilatation (M.elem i) ∈
        nonZeroDivisors (M.complement K).Dilatation := by
    intro i
    rw [IsScalarTower.algebraMap_apply A (M.restrict K).Dilatation (M.complement K).Dilatation]
    by_cases hi : i ∈ K
    · exact algebraMap_mem_nonZeroDivisors_of_mem_nonZeroDivisors (M.complement K)
        (nonZeroDivisor_algebraMap_elem (M.restrict K) ⟨i, hi⟩)
    · exact nonZeroDivisor_algebraMap_elem (M.complement K) ⟨i, hi⟩
  have hMBase : ∀ i : M.index,
      Ideal.map (algebraMap A (M.complement K).Dilatation) (M.ideal i) ≤
        Ideal.span {algebraMap A (M.complement K).Dilatation (M.elem i)} := by
    intro i
    have hcomp : algebraMap A (M.complement K).Dilatation =
        (algebraMap (M.restrict K).Dilatation (M.complement K).Dilatation).comp
          (algebraMap A (M.restrict K).Dilatation) :=
      IsScalarTower.algebraMap_eq A (M.restrict K).Dilatation (M.complement K).Dilatation
    rw [hcomp, ← Ideal.map_map, RingHom.comp_apply]
    by_cases hi : i ∈ K
    · have hsub : Ideal.map (algebraMap A (M.restrict K).Dilatation) (M.ideal i) ≤
          Ideal.span {algebraMap A (M.restrict K).Dilatation (M.elem i)} :=
        map_ideal_le_span_elem (M.restrict K) ⟨i, hi⟩
      have hmap := Ideal.map_mono (f := algebraMap (M.restrict K).Dilatation
        (M.complement K).Dilatation) hsub
      rw [Ideal.map_span, Set.image_singleton] at hmap
      exact hmap
    · exact map_ideal_le_span_elem (M.complement K) ⟨i, hi⟩
  let toA : M.Dilatation →ₐ[A] (M.complement K).Dilatation :=
    desc M haBase hMBase
  have hcomm : ∀ r : (M.restrict K).Dilatation,
      toA (algebraMap (M.restrict K).Dilatation M.Dilatation r) =
        algebraMap (M.restrict K).Dilatation (M.complement K).Dilatation r := by
    have hrestrict : toA.comp (restrictToDilatation M K) =
        (Algebra.ofId (M.restrict K).Dilatation (M.complement K).Dilatation).restrictScalars A :=
      (algHom_eq_desc (M.restrict K)
        (fun i ↦ haBase i.1)
        (fun i ↦ hMBase i.1)
        (toA.comp (restrictToDilatation M K))).trans
        (algHom_eq_desc (M.restrict K)
          (fun i ↦ haBase i.1)
          (fun i ↦ hMBase i.1)
          ((Algebra.ofId (M.restrict K).Dilatation
            (M.complement K).Dilatation).restrictScalars A)).symm
    intro r
    exact AlgHom.congr_fun hrestrict r
  let invAlgHom : M.Dilatation →ₐ[(M.restrict K).Dilatation] (M.complement K).Dilatation :=
    { toA with commutes' := hcomm }
  AlgEquiv.ofAlgHom (twoStageAlgHom M K) invAlgHom
    (by
      apply AlgHom.restrictScalars_injective A
      refine (algHom_eq_desc M
        (fun i ↦ nonZeroDivisor_algebraMap_elem M i)
        (fun i ↦ map_ideal_le_span_elem M i) _).trans
        (algHom_eq_desc M
          (fun i ↦ nonZeroDivisor_algebraMap_elem M i)
          (fun i ↦ map_ideal_le_span_elem M i) _).symm)
    ((algHom_eq_desc (M.complement K)
      (fun i ↦ nonZeroDivisor_algebraMap_elem (M.complement K) i)
      (fun i ↦ map_ideal_le_span_elem (M.complement K) i)
      (invAlgHom.comp (twoStageAlgHom M K))).trans
      (algHom_eq_desc (M.complement K)
        (fun i ↦ nonZeroDivisor_algebraMap_elem (M.complement K) i)
        (fun i ↦ map_ideal_le_span_elem (M.complement K) i)
        (AlgHom.id (M.restrict K).Dilatation (M.complement K).Dilatation)).symm)

/-- Existence and uniqueness of the `(M.restrict K).Dilatation`-algebra isomorphism between
`(M.complement K).Dilatation` and `M.Dilatation`. -/
theorem existsUnique_twoStageAlgEquiv (M : Multicenter.{u, w} A) (K : Set M.index) :
    ∃! _φ : (M.complement K).Dilatation ≃ₐ[(M.restrict K).Dilatation] M.Dilatation, True := by
  refine ⟨twoStageAlgEquiv M K, trivial, fun φ _ ↦ ?_⟩
  have hhom : φ.toAlgHom = twoStageAlgHom M K :=
    twoStageAlgHom_unique M K φ.toAlgHom
  have hhom' : (twoStageAlgEquiv M K).toAlgHom = twoStageAlgHom M K := rfl
  exact AlgEquiv.coe_toAlgHom_injective (hhom.trans hhom'.symm)

end Dilatation

end Universal

end Multicenter

end PaperLib.RingTheory
