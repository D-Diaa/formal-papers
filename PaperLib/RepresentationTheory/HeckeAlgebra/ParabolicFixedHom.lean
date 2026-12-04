/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.DoubleCosetSum

import Mathlib.Tactic.Abel

/-!
# Parabolic Fixed-Point Hom-Space Isomorphism for Right Permutation Modules

This module defines the `F`-submodule `rightParabolicFixedSubmodule F q lam mu` of elements in
`rightPermutationModule F q lam` fixed by `q` under right multiplication by `youngParabolicSet mu`,
establishes the canonical `F`-linear isomorphism `rightModuleHomEquivFixedPoints` from
`rightPermutationModule F q mu →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ] rightPermutationModule F q lam`
onto `rightParabolicFixedSubmodule F q lam mu`, and constructs the Dipper–James double-coset basis
`doubleCosetFixedBasis` of `rightParabolicFixedSubmodule F q lam mu`.
-/

public section

namespace HeckeAlgebra

open CoxeterSystem MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra

section ParabolicFixedHom

/-- The `F`-submodule of `rightPermutationModule F q lam` consisting of elements `z` satisfying
`op (T q j) • z = (q : F) • z` for all `j ∈ youngParabolicSet mu`. -/
def rightParabolicFixedSubmodule (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) : Submodule F (rightPermutationModule F q lam) where
  carrier := {z : rightPermutationModule F q lam |
    ∀ j ∈ youngParabolicSet mu, op (T q j) • z = (q : F) • z}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun ha hb j hj ↦ by rw [smul_add, ha j hj, hb j hj, smul_add]
  smul_mem' := fun c z hz j hj ↦ by
    rw [smul_comm (op (T q j)) c z, hz j hj, smul_comm]

@[simp]
theorem mem_rightParabolicFixedSubmodule_iff (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) (z : rightPermutationModule F q lam) :
    z ∈ rightParabolicFixedSubmodule F q lam mu ↔
      ∀ j ∈ youngParabolicSet mu, op (T q j) • z = (q : F) • z := Iff.rfl

private theorem smul_youngSymmetrizer_eq_indexCharacter {F : Type*} [CommRing F] (q : Fˣ)
    {n r : ℕ} (mu : WeakComposition n r)
    (b : parabolic (R := F) q (youngParabolicSet mu)) :
    youngSymmetrizer q mu * b.1 = indexCharacter F q r b.1 • youngSymmetrizer q mu := by
  have hb : b.1 ∈ Algebra.adjoin F (T (R := F) (n := r) q '' youngParabolicSet mu) := by
    rw [← parabolic_def (R := F) (q := q) (youngParabolicSet mu)]
    exact b.2
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [youngSymmetrizer_mul_T q mu hj, indexCharacter_T]
  · intro c
    rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  · intro x y _ _ ihx ihy
    rw [mul_add, ihx, ihy, map_add, add_smul]
  · intro x y _ _ ihx ihy
    rw [← mul_assoc, ihx, smul_mul_assoc, ihy, map_mul, mul_smul]

private noncomputable def rightModuleHomFromFixed (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} (z : rightParabolicFixedSubmodule F q lam mu) :
    rightPermutationModule F q mu →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      rightPermutationModule F q lam := by
  classical
  let cs := permCoxeterSystem r
  let J := youngParabolicSet mu
  let e := parabolicCosetEquiv (R := F) q cs J
  let χ := indexCharacter F q r
  let ψ : TypeAHeckeAlgebra F q r →ₗ[F] rightPermutationModule F q lam :=
    { toFun := fun y ↦ (e.symm y).sum fun d b ↦ op (Tw q cs d.1) • (χ b.1 • z.1)
      map_add' := fun y₁ y₂ ↦ by
        simp only [map_add]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun d b₁ b₂ ↦ by
          simp only [Subalgebra.coe_add, map_add, add_smul, smul_add])]
      map_smul' := fun c y ↦ by
        simp only [map_smul, RingHom.id_apply]
        rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp only [SetLike.val_smul, map_smul, smul_eq_mul]
        rw [smul_comm c (op (Tw q cs d.1)), smul_smul] }
  have hψ_def : ∀ y, ψ y = (e.symm y).sum fun d b ↦ op (Tw q cs d.1) • (χ b.1 • z.1) :=
    fun _ ↦ rfl
  have hψ_single : ∀ (d : {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j})
      (b : parabolic (R := F) q J),
      ψ (b.1 * Tw q cs d.1) = op (Tw q cs d.1) • (χ b.1 • z.1) := by
    intro d b
    rw [hψ_def, parabolicCosetEquiv_symm_mul_Tw]
    simp [Finsupp.sum_single_index]
  have hψ_T : ∀ (y : TypeAHeckeAlgebra F q r) (i : Fin (r - 1)),
      ψ (y * T q i) = op (T q i) • ψ y := by
    intro y i
    have hbasis : ∀ (d : {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j})
        (b : parabolic (R := F) q J),
        ψ (b.1 * Tw q cs d.1 * T q i) = op (T q i) • ψ (b.1 * Tw q cs d.1) := by
      intro d b
      rw [hψ_single d b]
      by_cases hdesc : cs.IsRightDescent d.1 i
      · have hmin : ∀ j ∈ J, ¬ cs.IsLeftDescent (d.1 * cs.simple i) j := by
          change IsMinimalRightCosetRep cs J (d.1 * cs.simple i)
          rw [isMinimalRightCosetRep_iff_isMinimalCosetRep_inv, mul_inv_rev, cs.inv_simple]
          exact ((isMinimalRightCosetRep_iff_isMinimalCosetRep_inv cs J d.1).mp
            d.2).simple_mul_of_isLeftDescent cs ((cs.isLeftDescent_inv_iff).mpr hdesc)
        have htw_eq : b.1 * Tw q cs d.1 * T q i =
            ((q : F) - ↑q⁻¹) • (b.1 * Tw q cs d.1) + b.1 * Tw q cs (d.1 * cs.simple i) := by
          rw [mul_assoc, Tw_mul_T_of_isRightDescent cs hdesc, mul_add, mul_smul_comm]
        rw [htw_eq, ψ.map_add, ψ.map_smul, hψ_single d b,
          hψ_single ⟨d.1 * cs.simple i, hmin⟩ b]
        calc ((q : F) - ↑q⁻¹) • (op (Tw q cs d.1) • (χ b.1 • z.1)) +
              op (Tw q cs (d.1 * cs.simple i)) • (χ b.1 • z.1)
            = (((q : F) - ↑q⁻¹) • op (Tw q cs d.1)) • (χ b.1 • z.1) +
                op (Tw q cs (d.1 * cs.simple i)) • (χ b.1 • z.1) := by
              rw [smul_assoc]
          _ = (op (((q : F) - ↑q⁻¹) • Tw q cs d.1 + Tw q cs (d.1 * cs.simple i))) •
                (χ b.1 • z.1) := by
              rw [op_add, op_smul, add_smul]
          _ = op (Tw q cs d.1 * T q i) • (χ b.1 • z.1) := by
              rw [Tw_mul_T_of_isRightDescent cs hdesc]
          _ = op (T q i) • (op (Tw q cs d.1) • (χ b.1 • z.1)) := by
              rw [op_mul, mul_smul]
      · by_cases hmin : ∀ j ∈ J, ¬ cs.IsLeftDescent (d.1 * cs.simple i) j
        · rw [mul_assoc, Tw_mul_T_of_not_isRightDescent cs hdesc,
            hψ_single ⟨d.1 * cs.simple i, hmin⟩ b,
            ← Tw_mul_T_of_not_isRightDescent cs hdesc, op_mul, mul_smul]
        · have hmin' : ¬ cs.IsMinimalCosetRep J (cs.simple i * d.1⁻¹) := by
            intro hc
            apply hmin
            intro j hj
            rw [← cs.isRightDescent_inv_iff, mul_inv_rev, cs.inv_simple]
            exact cs.isMinimalCosetRep_iff.mp hc j hj
          have hdinv : cs.IsMinimalCosetRep J d.1⁻¹ :=
            (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv cs J d.1).mp d.2
          obtain ⟨j, hj, heq_inv⟩ :=
            (hdinv.simple_mul_or_exists_eq_mul_simple cs i).resolve_left hmin'
          have heq : d.1 * cs.simple i = cs.simple j * d.1 := by
            have h := congrArg Inv.inv heq_inv
            simpa [mul_inv_rev, cs.inv_simple] using h
          have htw_eq : b.1 * Tw q cs d.1 * T q i = (b.1 * T q j) * Tw q cs d.1 := by
            rw [mul_assoc, Tw_mul_T_of_not_isRightDescent cs hdesc, heq,
              ← T_mul_Tw_of_not_isLeftDescent cs (d.2 j hj), mul_assoc]
          have hbt_mem : b.1 * T q j ∈ parabolic (R := F) q J :=
            mul_mem b.2 (T_mem_parabolic hj)
          have h1 : ψ ((b.1 * T q j) * Tw q cs d.1) =
              op (Tw q cs d.1) • (χ (b.1 * T q j) • z.1) :=
            hψ_single d ⟨b.1 * T q j, hbt_mem⟩
          rw [htw_eq, h1, map_mul, indexCharacter_T, mul_smul]
          have hz_eq : (q : F) • z.1 = op (T q j) • z.1 := (z.2 j hj).symm
          calc op (Tw q cs d.1) • (χ b.1 • ((q : F) • z.1))
              = op (Tw q cs d.1) • (χ b.1 • (op (T q j) • z.1)) := by rw [hz_eq]
            _ = op (Tw q cs d.1) • (op (T q j) • (χ b.1 • z.1)) := by
                rw [smul_comm (χ b.1) (op (T q j))]
            _ = op (T q j * Tw q cs d.1) • (χ b.1 • z.1) := by
                rw [← mul_smul, ← op_mul]
            _ = op (Tw q cs d.1 * T q i) • (χ b.1 • z.1) := by
                rw [T_mul_Tw_of_not_isLeftDescent cs (d.2 j hj), ← heq,
                  ← Tw_mul_T_of_not_isRightDescent cs hdesc]
            _ = op (T q i) • (op (Tw q cs d.1) • (χ b.1 • z.1)) := by
                rw [op_mul, mul_smul]
    have hy : y ∈ Submodule.span F (Set.range fun p :
        {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j} ×
          parabolic (R := F) q J ↦ p.2.1 * Tw q cs p.1.1) := by
      have hdecomp := e.apply_symm_apply y
      rw [parabolicCosetEquiv_apply] at hdecomp
      rw [← hdecomp, Finsupp.sum]
      exact Submodule.sum_mem _ fun d _ ↦ Submodule.subset_span ⟨(d, e.symm y d), rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ hx => obtain ⟨⟨d, b⟩, rfl⟩ := hx; exact hbasis d b
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simp only [add_mul, map_add, smul_add, ih₁, ih₂]
    | smul c x _ ih => simp only [smul_mul_assoc, map_smul, smul_comm c (op (T q i)), ih]
  have hψ_mul : ∀ (y a : TypeAHeckeAlgebra F q r), ψ (y * a) = op a • ψ y := by
    intro y a
    have ha : a ∈ Algebra.adjoin F (Set.range (T (R := F) (n := r) q)) := by
      rw [adjoin_range_T]; trivial
    induction ha using Algebra.adjoin_induction generalizing y with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hψ_T y i
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul, op_smul, op_one,
        smul_assoc, one_smul]
    | add a₁ a₂ _ _ ih₁ ih₂ => rw [mul_add, op_add, add_smul, map_add, ih₁, ih₂]
    | mul a₁ a₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₂, ih₁, op_mul, mul_smul]
  have hmem_mul : ∀ (y : TypeAHeckeAlgebra F q r), youngSymmetrizer q mu * y = 0 → ψ y = 0 := by
    intro y hy
    have hcoeff : ∀ d : {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j},
        youngSymmetrizer q mu * (e.symm y d).1 = 0 := by
      have hsum_zero : (e.symm y).sum (fun d b ↦
          (youngSymmetrizer q mu * b.1) * Tw q cs d.1) = 0 := by
        have hdecomp := e.apply_symm_apply y
        rw [parabolicCosetEquiv_apply] at hdecomp
        conv_rhs => rw [← hy, ← hdecomp, Finsupp.mul_sum]
        refine Finsupp.sum_congr fun d _ ↦ ?_
        rw [mul_assoc]
      have hxs_mem : youngSymmetrizer q mu ∈ parabolic (R := F) q J := by
        rw [youngSymmetrizer_def]
        exact parabolicEigenSum_mem_parabolic cs J (q : F)
      let f0 : {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j} →₀
          parabolic (R := F) q J :=
        (e.symm y).mapRange (fun b ↦ ⟨youngSymmetrizer q mu * b.1,
          mul_mem hxs_mem b.2⟩) (by ext; simp)
      have hlin : e f0 = 0 := by
        change parabolicCosetEquiv q cs J f0 = 0
        rw [parabolicCosetEquiv_apply]
        have hf0 : ∀ d, f0 d = ⟨youngSymmetrizer q mu * (e.symm y d).1,
            mul_mem hxs_mem (e.symm y d).2⟩ := fun _ ↦ rfl
        have hsupp : f0.support ⊆ (e.symm y).support := Finsupp.support_mapRange
        rw [Finsupp.sum_of_support_subset _ hsupp _ (fun d _ ↦ by
          change (0 : TypeAHeckeAlgebra F q r) * Tw q cs d.1 = 0
          simp)]
        refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans hsum_zero
        rw [hf0]
      have hmap_zero := e.injective (hlin.trans e.map_zero.symm)
      intro d
      have hd := DFunLike.congr_fun hmap_zero d
      exact congrArg Subtype.val hd
    rw [hψ_def, Finsupp.sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have h0 := hcoeff d
    rw [smul_youngSymmetrizer_eq_indexCharacter q mu (e.symm y d)] at h0
    have hcoord := congrArg (fun t ↦ (basisTw q cs).repr t 1) h0
    rw [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, youngSymmetrizer_def,
      basisTw_repr_parabolicEigenSum, ite_eq_left (one_mem _), cs.length_one, pow_zero,
      smul_eq_mul, mul_one] at hcoord
    rw [show χ (e.symm y d).1 = 0 from hcoord, zero_smul, smul_zero]
  refine
    { toFun := fun x ↦ ψ (Classical.choose ((mem_rightPermutationModule_iff F q mu x.1).mp x.2))
      map_add' := fun x₁ x₂ ↦ by
        have h1 := Classical.choose_spec ((mem_rightPermutationModule_iff F q mu x₁.1).mp x₁.2)
        have h2 := Classical.choose_spec ((mem_rightPermutationModule_iff F q mu x₂.1).mp x₂.2)
        have h12 := Classical.choose_spec
          ((mem_rightPermutationModule_iff F q mu (x₁ + x₂).1).mp (x₁ + x₂).2)
        change ψ (Classical.choose _) = ψ (Classical.choose _) + ψ (Classical.choose _)
        rw [← sub_eq_zero, ← ψ.map_add, ← ψ.map_sub]
        apply hmem_mul
        rw [mul_sub, mul_add, h12, h1, h2]
        simp
      map_smul' := fun a x ↦ by
        obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
        have h1 := Classical.choose_spec ((mem_rightPermutationModule_iff F q mu x.1).mp x.2)
        have h2 := Classical.choose_spec
          ((mem_rightPermutationModule_iff F q mu (op a • x).1).mp (op a • x).2)
        change ψ (Classical.choose _) = op a • ψ (Classical.choose _)
        rw [← hψ_mul, ← sub_eq_zero, ← ψ.map_sub]
        apply hmem_mul
        rw [mul_sub, ← mul_assoc, h1, h2]
        simp }

private theorem rightModuleHomFromFixed_apply_youngSymmetrizer (F : Type*) [CommRing F] (q : Fˣ)
    {n r : ℕ} {lam mu : WeakComposition n r} (z : rightParabolicFixedSubmodule F q lam mu) :
    rightModuleHomFromFixed F q z
        ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ = z.1 := by
  classical
  let cs := permCoxeterSystem r
  let J := youngParabolicSet mu
  let e := parabolicCosetEquiv (R := F) q cs J
  have hspec := Classical.choose_spec
    ((mem_rightPermutationModule_iff F q mu (youngSymmetrizer q mu)).mp
      (Submodule.subset_span (Set.mem_singleton _)))
  set y := Classical.choose _
  have hhom : rightModuleHomFromFixed F q z
      ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ =
      (e.symm y).sum fun d b ↦ op (Tw q cs d.1) • (indexCharacter F q r b.1 • z.1) := rfl
  rw [hhom]
  have h1 : y - 1 ∈ {t : TypeAHeckeAlgebra F q r | youngSymmetrizer q mu * t = 0} := by
    simp [mul_sub, hspec]
  have hdecomp := e.apply_symm_apply (y - 1)
  rw [parabolicCosetEquiv_apply] at hdecomp
  have hprod : (e.symm (y - 1)).sum (fun d b ↦
      (youngSymmetrizer q mu * b.1) * Tw q cs d.1) = 0 := by
    have h0 : youngSymmetrizer q mu * (y - 1) = 0 := h1
    conv_rhs => rw [← h0, ← hdecomp, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun d _ ↦ ?_
    rw [mul_assoc]
  have hxs_mem : youngSymmetrizer q mu ∈ parabolic (R := F) q J := by
    rw [youngSymmetrizer_def]
    exact parabolicEigenSum_mem_parabolic cs J (q : F)
  let f0 : {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j} →₀
      parabolic (R := F) q J :=
    (e.symm (y - 1)).mapRange (fun b ↦ ⟨youngSymmetrizer q mu * b.1,
      mul_mem hxs_mem b.2⟩) (by ext; simp)
  have hlin : e f0 = 0 := by
    change parabolicCosetEquiv q cs J f0 = 0
    rw [parabolicCosetEquiv_apply]
    have hf0 : ∀ d, f0 d = ⟨youngSymmetrizer q mu * (e.symm (y - 1) d).1,
        mul_mem hxs_mem (e.symm (y - 1) d).2⟩ := fun _ ↦ rfl
    have hsupp : f0.support ⊆ (e.symm (y - 1)).support := Finsupp.support_mapRange
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun d _ ↦ by
      change (0 : TypeAHeckeAlgebra F q r) * Tw q cs d.1 = 0
      simp)]
    refine (Finset.sum_congr rfl fun d _ ↦ ?_).trans hprod
    rw [hf0]
  have hmap_zero := e.injective (hlin.trans e.map_zero.symm)
  have hχ_zero : ∀ d, indexCharacter F q r (e.symm (y - 1) d).1 = 0 := fun d ↦ by
    have h0 : youngSymmetrizer q mu * (e.symm (y - 1) d).1 = 0 :=
      congrArg Subtype.val (DFunLike.congr_fun hmap_zero d)
    rw [smul_youngSymmetrizer_eq_indexCharacter q mu (e.symm (y - 1) d)] at h0
    have hc := congrArg (fun t ↦ (basisTw q cs).repr t 1) h0
    rw [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, youngSymmetrizer_def,
      basisTw_repr_parabolicEigenSum, ite_eq_left (one_mem _), cs.length_one, pow_zero,
      smul_eq_mul, mul_one] at hc
    exact hc
  have hsub_zero : (e.symm (y - 1)).sum (fun d b ↦
      op (Tw q cs d.1) • (indexCharacter F q r b.1 • z.1)) = 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [hχ_zero d, zero_smul, smul_zero]
  have hone : (e.symm (1 : TypeAHeckeAlgebra F q r)).sum (fun d b ↦
      op (Tw q cs d.1) • (indexCharacter F q r b.1 • z.1)) = z.1 := by
    have h1eq : (1 : TypeAHeckeAlgebra F q r) = (1 : parabolic (R := F) q J).1 *
        Tw q cs (⟨1, fun i _ ↦ cs.not_isLeftDescent_one i⟩ :
          {d : Equiv.Perm (Fin r) // ∀ j ∈ J, ¬ cs.IsLeftDescent d j}).1 := by
      simp
    rw [h1eq, parabolicCosetEquiv_symm_mul_Tw]
    simp [Finsupp.sum_single_index]
  have hdiff : (e.symm y).sum (fun d b ↦ op (Tw q cs d.1) • (indexCharacter F q r b.1 • z.1)) -
      (e.symm 1).sum (fun d b ↦ op (Tw q cs d.1) • (indexCharacter F q r b.1 • z.1)) = 0 := by
    rw [← hsub_zero, map_sub, Finsupp.sum_sub_index (fun d b₁ b₂ ↦ by
      simp only [Subalgebra.coe_sub, map_sub, sub_smul, smul_sub])]
  rw [sub_eq_zero.mp hdiff, hone]

/-- Canonical `F`-linear isomorphism between `(TypeAHeckeAlgebra F q r)ᵐᵒᵖ`-module homomorphisms
`rightPermutationModule F q mu →ₗ[...] rightPermutationModule F q lam` and the fixed-point
submodule `rightParabolicFixedSubmodule F q lam mu`, sending `φ` to `φ ⟨x_mu, ...⟩`. -/
noncomputable def rightModuleHomEquivFixedPoints (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) :
    (rightPermutationModule F q mu →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
        rightPermutationModule F q lam) ≃ₗ[F]
      rightParabolicFixedSubmodule F q lam mu where
  toFun φ := ⟨φ ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩, fun j hj ↦ by
    have hsmul : op (T q j) • (⟨youngSymmetrizer q mu,
        Submodule.subset_span (Set.mem_singleton _)⟩ : rightPermutationModule F q mu) =
        (q : F) • ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ :=
      Subtype.ext (youngSymmetrizer_mul_T q mu hj)
    have hlin : φ ((q : F) • (⟨youngSymmetrizer q mu,
        Submodule.subset_span (Set.mem_singleton _)⟩ : rightPermutationModule F q mu)) =
        (q : F) • φ ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ :=
      φ.map_smul_of_tower (q : F) _
    rw [← map_smul φ, hsmul, hlin]⟩
  invFun z := rightModuleHomFromFixed F q z
  left_inv φ := by
    ext x
    obtain ⟨y, hy⟩ := (mem_rightPermutationModule_iff F q mu x.1).mp x.2
    have hx : x = op y • ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ :=
      Subtype.ext hy.symm
    rw [hx, map_smul, map_smul, rightModuleHomFromFixed_apply_youngSymmetrizer]
  right_inv z := Subtype.ext (rightModuleHomFromFixed_apply_youngSymmetrizer F q z)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp]
theorem rightModuleHomEquivFixedPoints_apply (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r}
    (φ : rightPermutationModule F q mu →ₗ[(TypeAHeckeAlgebra F q r)ᵐᵒᵖ]
      rightPermutationModule F q lam) :
    (rightModuleHomEquivFixedPoints F q lam mu φ).1 =
      φ ⟨youngSymmetrizer q mu, Submodule.subset_span (Set.mem_singleton _)⟩ := by
  unfold rightModuleHomEquivFixedPoints
  rfl

private theorem repr_eq_mul_pow_of_fixed {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    {lam mu : WeakComposition n r} {z : rightPermutationModule F q lam}
    (hz : z ∈ rightParabolicFixedSubmodule F q lam mu) :
    ∀ (w : Equiv.Perm (Fin r)),
      (basisTw q (permCoxeterSystem r)).repr z.1 w =
        (q : F) ^ ((permCoxeterSystem r).length w -
          (permCoxeterSystem r).length ((permCoxeterSystem r).minimalDoubleCosetRep
            (youngParabolicSet lam) (youngParabolicSet mu) w)) *
        (basisTw q (permCoxeterSystem r)).repr z.1
          ((permCoxeterSystem r).minimalDoubleCosetRep
            (youngParabolicSet lam) (youngParabolicSet mu) w) := by
  classical
  let cs := permCoxeterSystem r
  let I := youngParabolicSet lam
  let J := youngParabolicSet mu
  have hleft : ∀ i ∈ I, T q i * z.1 = (q : F) • z.1 := fun i hi ↦ by
    obtain ⟨y, hy⟩ := (mem_rightPermutationModule_iff F q lam z.1).mp z.2
    rw [← hy, ← mul_assoc, T_mul_youngSymmetrizer q lam hi, smul_mul_assoc]
  have hright : ∀ j ∈ J, z.1 * T q j = (q : F) • z.1 := fun j hj ↦
    congrArg Subtype.val (hz j hj)
  have hstep_left : ∀ (i : Fin (r - 1)) (hi : i ∈ I) (w : Equiv.Perm (Fin r)),
      cs.IsLeftDescent w i →
      (basisTw q cs).repr z.1 w = (q : F) * (basisTw q cs).repr z.1 (cs.simple i * w) := by
    intro i hi w hdesc
    have h1 : (basisTw q cs).repr (T q i * z.1) (cs.simple i * w) =
        (basisTw q cs).repr ((q : F) • z.1) (cs.simple i * w) :=
      congrArg (fun t ↦ (basisTw q cs).repr t (cs.simple i * w)) (hleft i hi)
    rw [basisTw_repr_T_mul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ite_eq_right (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hdesc),
      zero_add, cs.simple_mul_simple_cancel_left] at h1
    exact h1
  have hstep_right : ∀ (j : Fin (r - 1)) (hj : j ∈ J) (w : Equiv.Perm (Fin r)),
      cs.IsRightDescent w j →
      (basisTw q cs).repr z.1 w = (q : F) * (basisTw q cs).repr z.1 (w * cs.simple j) := by
    intro j hj w hdesc
    have h1 : (basisTw q cs).repr (z.1 * T q j) (w * cs.simple j) =
        (basisTw q cs).repr ((q : F) • z.1) (w * cs.simple j) :=
      congrArg (fun t ↦ (basisTw q cs).repr t (w * cs.simple j)) (hright j hj)
    rw [basisTw_repr_mul_T, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ite_eq_right (cs.isRightDescent_iff_not_isRightDescent_mul.mp hdesc),
      zero_add, cs.simple_mul_simple_cancel_right] at h1
    exact h1
  intro w
  obtain ⟨m, hm⟩ : ∃ m, cs.length w = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases hmin : cs.IsMinimalDoubleCosetRep I J w
    · have hself := hmin.minimalDoubleCosetRep_eq
      change (basisTw q cs).repr z.1 w =
        (q : F) ^ (cs.length w - cs.length (cs.minimalDoubleCosetRep I J w)) *
          (basisTw q cs).repr z.1 (cs.minimalDoubleCosetRep I J w)
      rw [hself, Nat.sub_self, pow_zero, one_mul]
    · have hnot : (∃ i ∈ I, cs.IsLeftDescent w i) ∨ (∃ j ∈ J, cs.IsRightDescent w j) := by
        rw [cs.isMinimalDoubleCosetRep_iff] at hmin
        by_contra hnone
        push Not at hnone
        exact hmin hnone
      rcases hnot with ⟨i, hi, hdesc⟩ | ⟨j, hj, hdesc⟩
      · have hlen : cs.length (cs.simple i * w) < m := by
          have := cs.isLeftDescent_iff.mp hdesc; omega
        have hrep_eq : cs.minimalDoubleCosetRep I J (cs.simple i * w) =
            cs.minimalDoubleCosetRep I J w := by
          rw [cs.minimalDoubleCosetRep_eq_iff]
          exact DoubleCoset.mem_doubleCoset.mpr
            ⟨cs.simple i, cs.simple_mem_parabolic hi, 1, one_mem _, by simp⟩
        have hlen_le : cs.length (cs.minimalDoubleCosetRep I J w) ≤
            cs.length (cs.simple i * w) := by
          rw [← hrep_eq]
          exact cs.length_minimalDoubleCosetRep_le I J (cs.simple i * w)
        have hlen_w : cs.length w = cs.length (cs.simple i * w) + 1 := by
          have := cs.isLeftDescent_iff.mp hdesc; omega
        change (basisTw q cs).repr z.1 w =
          (q : F) ^ (cs.length w - cs.length (cs.minimalDoubleCosetRep I J w)) *
            (basisTw q cs).repr z.1 (cs.minimalDoubleCosetRep I J w)
        rw [hstep_left i hi w hdesc]
        have hih : (basisTw q cs).repr z.1 (cs.simple i * w) =
            (q : F) ^ (cs.length (cs.simple i * w) -
                cs.length (cs.minimalDoubleCosetRep I J (cs.simple i * w))) *
              (basisTw q cs).repr z.1 (cs.minimalDoubleCosetRep I J (cs.simple i * w)) :=
          ih _ hlen _ rfl
        rw [hih, hrep_eq, ← mul_assoc, ← pow_succ', hlen_w,
          show cs.length (cs.simple i * w) + 1 - cs.length (cs.minimalDoubleCosetRep I J w) =
            (cs.length (cs.simple i * w) - cs.length (cs.minimalDoubleCosetRep I J w)) + 1 from
            by omega]
      · have hlen : cs.length (w * cs.simple j) < m := by
          have := cs.isRightDescent_iff.mp hdesc; omega
        have hrep_eq : cs.minimalDoubleCosetRep I J (w * cs.simple j) =
            cs.minimalDoubleCosetRep I J w := by
          rw [cs.minimalDoubleCosetRep_eq_iff]
          exact DoubleCoset.mem_doubleCoset.mpr
            ⟨1, one_mem _, cs.simple j, cs.simple_mem_parabolic hj, by simp⟩
        have hlen_le : cs.length (cs.minimalDoubleCosetRep I J w) ≤
            cs.length (w * cs.simple j) := by
          rw [← hrep_eq]
          exact cs.length_minimalDoubleCosetRep_le I J (w * cs.simple j)
        have hlen_w : cs.length w = cs.length (w * cs.simple j) + 1 := by
          have := cs.isRightDescent_iff.mp hdesc; omega
        change (basisTw q cs).repr z.1 w =
          (q : F) ^ (cs.length w - cs.length (cs.minimalDoubleCosetRep I J w)) *
            (basisTw q cs).repr z.1 (cs.minimalDoubleCosetRep I J w)
        rw [hstep_right j hj w hdesc]
        have hih : (basisTw q cs).repr z.1 (w * cs.simple j) =
            (q : F) ^ (cs.length (w * cs.simple j) -
                cs.length (cs.minimalDoubleCosetRep I J (w * cs.simple j))) *
              (basisTw q cs).repr z.1 (cs.minimalDoubleCosetRep I J (w * cs.simple j)) :=
          ih _ hlen _ rfl
        rw [hih, hrep_eq, ← mul_assoc, ← pow_succ', hlen_w,
          show cs.length (w * cs.simple j) + 1 - cs.length (cs.minimalDoubleCosetRep I J w) =
            (cs.length (w * cs.simple j) - cs.length (cs.minimalDoubleCosetRep I J w)) + 1 from
            by omega]

/-- The Dipper–James double-coset basis of `rightParabolicFixedSubmodule F q lam mu`. -/
noncomputable def doubleCosetFixedBasis (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) :
    Module.Basis (DoubleCosetRep lam mu) F (rightParabolicFixedSubmodule F q lam mu) := by
  classical
  let cs := permCoxeterSystem r
  let I := youngParabolicSet lam
  let J := youngParabolicSet mu
  let v : DoubleCosetRep lam mu → rightParabolicFixedSubmodule F q lam mu := fun d ↦
    ⟨⟨doubleCosetEigenSum q d, doubleCosetEigenSum_mem_rightPermutationModule q d⟩,
      fun j hj ↦ Subtype.ext (doubleCosetEigenSum_mul_T q d hj)⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have h1 := congrArg (fun x ↦ (basisTw q cs).repr x.1.1 d.1) hc
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Submodule.coe_sum, SetLike.val_smul, v] at h1
    rw [Finset.sum_eq_single d] at h1
    · have hsm : ((basisTw q cs).repr (c d • doubleCosetEigenSum q d)) d.1 = 0 := by
        simpa using h1
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basisTw_repr_doubleCosetEigenSum,
        ite_eq_left (DoubleCoset.mem_doubleCoset_self _ _ _), Nat.sub_self, pow_zero,
        mul_one] at hsm
      exact hsm
    · intro d' _ hd'
      have hnot : d.1 ∉ DoubleCoset.doubleCoset d'.1 (cs.parabolic I) (cs.parabolic J) := by
        intro hmem
        exact hd' (Subtype.ext (d'.2.eq_of_mem_doubleCoset d.2 hmem).symm)
      have hsm : ((basisTw q cs).repr (c d' • doubleCosetEigenSum q d')) d.1 = 0 := by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basisTw_repr_doubleCosetEigenSum,
          ite_eq_right hnot, mul_zero]
      exact hsm
    · intro hd
      exact absurd (Finset.mem_univ d) hd
  have hsp : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro z _
    have hz_eq : z = ∑ d : DoubleCosetRep lam mu,
        ((basisTw q cs).repr z.1.1 d.1) • v d := by
      apply Subtype.ext
      apply Subtype.ext
      apply (basisTw q cs).repr.injective
      ext w
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum,
        Finsupp.coe_finsetSum, Finset.sum_apply, v]
      let d₀ : DoubleCosetRep lam mu :=
        ⟨cs.minimalDoubleCosetRep I J w, cs.isMinimalDoubleCosetRep_minimalDoubleCosetRep I J w⟩
      rw [Finset.sum_eq_single d₀]
      · have hmem : w ∈ DoubleCoset.doubleCoset d₀.1 (cs.parabolic I) (cs.parabolic J) := by
          rw [DoubleCoset.doubleCoset_eq_of_mem (cs.minimalDoubleCosetRep_mem_doubleCoset I J w)]
          exact DoubleCoset.mem_doubleCoset_self _ _ _
        have hsm : ((basisTw q cs).repr ((basisTw q cs).repr z.1.1 d₀.1 •
            doubleCosetEigenSum q d₀)) w = (basisTw q cs).repr z.1.1 w := by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basisTw_repr_doubleCosetEigenSum,
            ite_eq_left hmem, mul_comm]
          exact (repr_eq_mul_pow_of_fixed q z.2 w).symm
        exact hsm.symm
      · intro d' _ hd'
        have hnot : w ∉ DoubleCoset.doubleCoset d'.1 (cs.parabolic I) (cs.parabolic J) := by
          intro hmem
          apply hd'
          apply Subtype.ext
          rw [← cs.minimalDoubleCosetRep_eq_iff] at hmem
          exact (hmem.trans d'.2.minimalDoubleCosetRep_eq).symm
        have hsm : ((basisTw q cs).repr ((basisTw q cs).repr z.1.1 d'.1 •
            doubleCosetEigenSum q d')) w = 0 := by
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, basisTw_repr_doubleCosetEigenSum,
            ite_eq_right hnot, mul_zero]
        exact hsm
      · intro hd₀
        exact absurd (Finset.mem_univ d₀) hd₀
    rw [hz_eq]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  exact Module.Basis.mk hli hsp

@[simp]
theorem coe_doubleCosetFixedBasis (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam mu : WeakComposition n r) (d : DoubleCosetRep lam mu) :
    ((doubleCosetFixedBasis F q lam mu d).1 : TypeAHeckeAlgebra F q r) =
      doubleCosetEigenSum q d := by
  rw [doubleCosetFixedBasis, Module.Basis.mk_apply]

end ParabolicFixedHom

end HeckeAlgebra
