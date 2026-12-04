/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
public import PaperLib.RepresentationTheory.HeckeAlgebra.YoungCompositionSubgroup
public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Right Permutation Modules of Type-A Hecke Algebras

This module defines minimal right coset representatives `IsMinimalRightCosetRep`, the weighted
Dipper–James parabolic symmetrizer `youngSymmetrizer`, the right permutation module
`rightPermutationModule F q lam = x_lam * H`, its free `F`-basis `rightPermutationModuleBasis`,
exact right-action formulas for `T q i`, and the `0`-axiom sharpness counterexample
`unweighted_youngSum_mul_T_ne` showing that the unweighted sum `1 + T_0` fails
`(1 + T_0) * T_0 = q • (1 + T_0)` whenever `q ≠ q⁻¹`.
-/

public section

namespace HeckeAlgebra

open CoxeterSystem MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra

section RightPermutationModule

/-- Minimal right coset representative predicate: `d` has no left descent in `J`. -/
@[expose] def IsMinimalRightCosetRep {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (d : W) : Prop :=
  ∀ i ∈ J, ¬ cs.IsLeftDescent d i

@[simp]
theorem isMinimalRightCosetRep_iff_isMinimalCosetRep_inv {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B) (d : W) :
    IsMinimalRightCosetRep cs J d ↔ cs.IsMinimalCosetRep J d⁻¹ := by
  unfold IsMinimalRightCosetRep
  rw [cs.isMinimalCosetRep_iff]
  simp only [cs.isRightDescent_inv_iff]

/-- Canonical inversion bijection between minimal right and minimal left coset representatives. -/
def minimalRightCosetRepEquiv {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) :
    {d : W // IsMinimalRightCosetRep cs J d} ≃ {d : W // cs.IsMinimalCosetRep J d} where
  toFun d := ⟨d.1⁻¹, (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv cs J d.1).mp d.2⟩
  invFun d := ⟨d.1⁻¹, (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv cs J d.1⁻¹).mpr
    (by simpa using d.2)⟩
  left_inv d := Subtype.ext (inv_inv d.1)
  right_inv d := Subtype.ext (inv_inv d.1)

@[simp]
theorem minimalRightCosetRepEquiv_apply_coe {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (d : {d : W // IsMinimalRightCosetRep cs J d}) :
    (minimalRightCosetRepEquiv cs J d : W) = d.1⁻¹ := by
  unfold minimalRightCosetRepEquiv
  rfl

@[simp]
theorem minimalRightCosetRepEquiv_symm_apply_coe {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) (d : {d : W // cs.IsMinimalCosetRep J d}) :
    ((minimalRightCosetRepEquiv cs J).symm d : W) = d.1⁻¹ := by
  unfold minimalRightCosetRepEquiv
  rfl

/-- The Dipper–James weighted parabolic symmetrizer
`x_lam = ∑_{w ∈ S_lam} q ^ ℓ(w) • T_w` in `TypeAHeckeAlgebra F q r`. -/
noncomputable def youngSymmetrizer {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) : TypeAHeckeAlgebra F q r :=
  parabolicEigenSum (permCoxeterSystem r) (youngParabolicSet lam) (q : F)

theorem youngSymmetrizer_def {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    youngSymmetrizer q lam =
      parabolicEigenSum (permCoxeterSystem r) (youngParabolicSet lam) (q : F) := by
  unfold youngSymmetrizer
  rfl

/-- Explicit sum expansion of `youngSymmetrizer q lam` over `youngSubgroup lam`. -/
theorem youngSymmetrizer_eq_sum {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) [Fintype (youngSubgroup lam)] :
    youngSymmetrizer q lam =
      ∑ w : youngSubgroup lam,
        (q : F) ^ (permCoxeterSystem r).length (w : Equiv.Perm (Fin r)) •
          Tw q (permCoxeterSystem r) w := by
  let cs := permCoxeterSystem r
  let J := youngParabolicSet lam
  let _ := Fintype.ofFinite (cs.parabolic J)
  rw [youngSymmetrizer_def, parabolicEigenSum_eq_sum]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun w ↦ by rw [parabolic_youngParabolicSet_eq lam]) _ _ fun _ ↦ rfl

/-- The weighted parabolic symmetrizer `x_lam` is invariant under word reversal `reverse`. -/
@[simp]
theorem reverse_youngSymmetrizer {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    reverse q r (youngSymmetrizer q lam) = youngSymmetrizer q lam := by
  let cs := permCoxeterSystem r
  let J := youngParabolicSet lam
  let _ := Fintype.ofFinite (cs.parabolic J)
  rw [youngSymmetrizer_def, parabolicEigenSum_eq_sum, map_sum]
  simp_rw [map_smul, reverse_Tw]
  refine Fintype.sum_equiv (Equiv.inv (cs.parabolic J)) _ _ fun w ↦ ?_
  simp

/-- Left multiplication by a parabolic generator `T q k` (`k ∈ youngParabolicSet lam`) scales
`youngSymmetrizer q lam` by `q`. -/
theorem T_mul_youngSymmetrizer {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) {k : Fin (r - 1)} (hk : k ∈ youngParabolicSet lam) :
    T q k * youngSymmetrizer q lam = (q : F) • youngSymmetrizer q lam :=
  T_mul_parabolicEigenSum (permCoxeterSystem r) (youngParabolicSet lam) (by simp [sub_mul]) hk

/-- Right multiplication by a parabolic generator `T q k` (`k ∈ youngParabolicSet lam`) scales
`youngSymmetrizer q lam` by `q`. -/
theorem youngSymmetrizer_mul_T {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) {k : Fin (r - 1)} (hk : k ∈ youngParabolicSet lam) :
    youngSymmetrizer q lam * T q k = (q : F) • youngSymmetrizer q lam :=
  parabolicEigenSum_mul_T (permCoxeterSystem r) (youngParabolicSet lam) (by simp [sub_mul]) hk

/-- Right multiplication by `Tw q (permCoxeterSystem r) w` for `w ∈ youngSubgroup lam` scales
`youngSymmetrizer q lam` by `q ^ ℓ(w)`. -/
theorem youngSymmetrizer_mul_Tw {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) {w : Equiv.Perm (Fin r)} (hw : w ∈ youngSubgroup lam) :
    youngSymmetrizer q lam * Tw q (permCoxeterSystem r) w =
      (q : F) ^ (permCoxeterSystem r).length w • youngSymmetrizer q lam :=
  parabolicEigenSum_mul_Tw (permCoxeterSystem r) (youngParabolicSet lam) (by simp [sub_mul])
    ((parabolic_youngParabolicSet_eq lam).symm ▸ hw)

/-- Left multiplication by `Tw q (permCoxeterSystem r) w` for `w ∈ youngSubgroup lam` scales
`youngSymmetrizer q lam` by `q ^ ℓ(w)`. -/
theorem Tw_mul_youngSymmetrizer {F : Type*} [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) {w : Equiv.Perm (Fin r)} (hw : w ∈ youngSubgroup lam) :
    Tw q (permCoxeterSystem r) w * youngSymmetrizer q lam =
      (q : F) ^ (permCoxeterSystem r).length w • youngSymmetrizer q lam :=
  Tw_mul_parabolicEigenSum (permCoxeterSystem r) (youngParabolicSet lam) (by simp [sub_mul])
    ((parabolic_youngParabolicSet_eq lam).symm ▸ hw)

/-- The Dipper–James right permutation module `M^lam = x_lam * H` realized as a right ideal
`Submodule (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TypeAHeckeAlgebra F q r)`. -/
@[expose] noncomputable def rightPermutationModule (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    Submodule (TypeAHeckeAlgebra F q r)ᵐᵒᵖ (TypeAHeckeAlgebra F q r) :=
  Submodule.span (TypeAHeckeAlgebra F q r)ᵐᵒᵖ {youngSymmetrizer q lam}

theorem rightPermutationModule_def (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    rightPermutationModule F q lam =
      Submodule.span (TypeAHeckeAlgebra F q r)ᵐᵒᵖ {youngSymmetrizer q lam} := rfl

theorem mem_rightPermutationModule_iff (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) (x : TypeAHeckeAlgebra F q r) :
    x ∈ rightPermutationModule F q lam ↔ ∃ y, youngSymmetrizer q lam * y = x := by
  rw [rightPermutationModule_def, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨unop a, ha⟩, fun ⟨y, hy⟩ ↦ ⟨op y, hy⟩⟩

theorem reverse_mem_rightPermutationModule_iff (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) (x : TypeAHeckeAlgebra F q r) :
    reverse q r x ∈ rightPermutationModule F q lam ↔
      x ∈ permutationModule (q := q) (permCoxeterSystem r) (youngParabolicSet lam) := by
  rw [mem_rightPermutationModule_iff, mem_permutationModule_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨reverse q r y, ?_⟩
    have h := congrArg (reverse q r) hy
    rw [reverse_mul, reverse_youngSymmetrizer, reverse_reverse] at h
    rwa [← youngSymmetrizer_def]
  · rintro ⟨y, rfl⟩
    refine ⟨reverse q r y, ?_⟩
    rw [reverse_mul, ← youngSymmetrizer_def, reverse_youngSymmetrizer]

/-- Canonical `F`-linear isomorphism transporting the left ideal `permutationModule` via
`reverse` to `rightPermutationModule`. -/
noncomputable def permutationModuleRightEquiv (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    permutationModule (q := q) (permCoxeterSystem r) (youngParabolicSet lam) ≃ₗ[F]
      rightPermutationModule F q lam where
  toFun x := ⟨reverse q r x.1, (reverse_mem_rightPermutationModule_iff F q lam x.1).mpr x.2⟩
  invFun y := ⟨reverse q r y.1,
    (reverse_mem_rightPermutationModule_iff F q lam (reverse q r y.1)).mp
    (by simp [y.2])⟩
  left_inv x := Subtype.ext (reverse_reverse q r x.1)
  right_inv y := Subtype.ext (reverse_reverse q r y.1)
  map_add' x y := Subtype.ext (map_add (reverse q r) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (reverse q r) c x.1)

@[simp]
theorem coe_permutationModuleRightEquiv_apply (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r)
    (x : permutationModule (q := q) (permCoxeterSystem r) (youngParabolicSet lam)) :
    (permutationModuleRightEquiv F q lam x : TypeAHeckeAlgebra F q r) = reverse q r x.1 := by
  unfold permutationModuleRightEquiv
  rfl

theorem permutationModuleRightEquiv_op_smul_T (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) (i : Fin (r - 1))
    (x : permutationModule (q := q) (permCoxeterSystem r) (youngParabolicSet lam)) :
    op (T q i) • permutationModuleRightEquiv F q lam x =
      permutationModuleRightEquiv F q lam (T q i • x) := by
  apply Subtype.ext
  change reverse q r x.1 * T q i = reverse q r (T q i * x.1)
  rw [reverse_mul, reverse_T]

/-- The standard `F`-basis `{x_lam * T_d}` of `rightPermutationModule F q lam`, indexed by
minimal right coset representatives `d` of `S_lam \ S_r`. -/
noncomputable def rightPermutationModuleBasis (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r) :
    Module.Basis
      {d : Equiv.Perm (Fin r) //
        IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}
      F (rightPermutationModule F q lam) :=
  ((permutationModuleBasis (q := q) (permCoxeterSystem r) (youngParabolicSet lam)).reindex
    (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam)).symm).map
    (permutationModuleRightEquiv F q lam)

@[simp]
theorem coe_rightPermutationModuleBasis (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    (rightPermutationModuleBasis F q lam d : TypeAHeckeAlgebra F q r) =
      youngSymmetrizer q lam * Tw q (permCoxeterSystem r) d.1 := by
  simp only [rightPermutationModuleBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    coe_permutationModuleRightEquiv_apply, coe_permutationModuleBasis, Equiv.symm_symm,
    minimalRightCosetRepEquiv_apply_coe, reverse_mul, reverse_Tw, inv_inv]
  rw [← youngSymmetrizer_def, reverse_youngSymmetrizer]

private theorem rightPermutationModuleBasis_eq (F : Type*) [CommRing F] (q : Fˣ) {n r : ℕ}
    (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d}) :
    rightPermutationModuleBasis F q lam d =
      permutationModuleRightEquiv F q lam
        (permutationModuleBasis (q := q) (permCoxeterSystem r) (youngParabolicSet lam)
          (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d)) := by
  simp [rightPermutationModuleBasis]

private theorem inv_mul_simple_eq {r : ℕ} (d : Equiv.Perm (Fin r)) (i : Fin (r - 1)) :
    (permCoxeterSystem r).simple i * d⁻¹ = (d * (permCoxeterSystem r).simple i)⁻¹ := by
  rw [mul_inv_rev, (permCoxeterSystem r).inv_simple]

private theorem minimalRightCosetRepEquiv_mul_simple {n r : ℕ} (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d})
    (i : Fin (r - 1))
    (h : IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam)
      (d.1 * (permCoxeterSystem r).simple i))
    (h' : (permCoxeterSystem r).IsMinimalCosetRep (youngParabolicSet lam)
      ((permCoxeterSystem r).simple i *
        (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1)) :
    minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam)
      ⟨d.1 * (permCoxeterSystem r).simple i, h⟩ =
      ⟨(permCoxeterSystem r).simple i *
        (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1, h'⟩ := by
  rw [Subtype.ext_iff]
  simp only [minimalRightCosetRepEquiv_apply_coe, inv_mul_simple_eq]

/-- Right multiplication by `T q i` on a minimal right coset basis vector in the ascent case
(when `d * s_i` remains a minimal right coset representative). -/
theorem rightPermutationModuleBasis_op_smul_T_of_ascent (F : Type*) [CommRing F] (q : Fˣ)
    {n r : ℕ} (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d})
    (i : Fin (r - 1)) (hi : ¬ (permCoxeterSystem r).IsRightDescent d.1 i)
    (hmin : IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam)
      (d.1 * (permCoxeterSystem r).simple i)) :
    op (T q i) • rightPermutationModuleBasis F q lam d =
      rightPermutationModuleBasis F q lam ⟨d.1 * (permCoxeterSystem r).simple i, hmin⟩ := by
  have hi' : ¬ (permCoxeterSystem r).IsLeftDescent
      (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1 i := by
    rwa [minimalRightCosetRepEquiv_apply_coe, (permCoxeterSystem r).isLeftDescent_inv_iff]
  have hmin' : (permCoxeterSystem r).IsMinimalCosetRep (youngParabolicSet lam)
      ((permCoxeterSystem r).simple i *
        (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1) := by
    rw [minimalRightCosetRepEquiv_apply_coe, inv_mul_simple_eq]
    exact (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv _ _ _).mp hmin
  rw [rightPermutationModuleBasis_eq, permutationModuleRightEquiv_op_smul_T,
    T_smul_permutationModuleBasis_of_ascent (q := q) (permCoxeterSystem r)
      (youngParabolicSet lam) _ i hi' hmin',
    ← minimalRightCosetRepEquiv_mul_simple lam d i hmin hmin', ← rightPermutationModuleBasis_eq]

/-- Right multiplication by `T q i` on a minimal right coset basis vector in the descent case. -/
theorem rightPermutationModuleBasis_op_smul_T_of_descent (F : Type*) [CommRing F] (q : Fˣ)
    {n r : ℕ} (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d})
    (i : Fin (r - 1)) (hi : (permCoxeterSystem r).IsRightDescent d.1 i) :
    op (T q i) • rightPermutationModuleBasis F q lam d =
      ((q : F) - ↑q⁻¹) • rightPermutationModuleBasis F q lam d +
        rightPermutationModuleBasis F q lam
          ⟨d.1 * (permCoxeterSystem r).simple i,
            (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv (permCoxeterSystem r)
              (youngParabolicSet lam) _).mpr (by
                rw [← inv_mul_simple_eq]
                exact ((isMinimalRightCosetRep_iff_isMinimalCosetRep_inv _ _ _).mp
                  d.2).simple_mul_of_isLeftDescent _
                  ((permCoxeterSystem r).isLeftDescent_inv_iff.mpr hi))⟩ := by
  have hi' : (permCoxeterSystem r).IsLeftDescent
      (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1 i := by
    rwa [minimalRightCosetRepEquiv_apply_coe, (permCoxeterSystem r).isLeftDescent_inv_iff]
  rw [rightPermutationModuleBasis_eq, permutationModuleRightEquiv_op_smul_T,
    T_smul_permutationModuleBasis_of_descent (q := q) (permCoxeterSystem r)
      (youngParabolicSet lam) _ i hi',
    map_add, map_smul, ← rightPermutationModuleBasis_eq,
    ← minimalRightCosetRepEquiv_mul_simple lam d i _ _, ← rightPermutationModuleBasis_eq]

/-- Right multiplication by `T q i` on a minimal right coset basis vector when `d * s_i` is not
a minimal right coset representative (it stays in the same right coset and scales by `q`). -/
theorem rightPermutationModuleBasis_op_smul_T_of_not_minimal (F : Type*) [CommRing F] (q : Fˣ)
    {n r : ℕ} (lam : WeakComposition n r)
    (d : {d : Equiv.Perm (Fin r) //
      IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam) d})
    (i : Fin (r - 1))
    (hmin : ¬ IsMinimalRightCosetRep (permCoxeterSystem r) (youngParabolicSet lam)
      (d.1 * (permCoxeterSystem r).simple i)) :
    op (T q i) • rightPermutationModuleBasis F q lam d =
      (q : F) • rightPermutationModuleBasis F q lam d := by
  have hmin' : ¬ (permCoxeterSystem r).IsMinimalCosetRep (youngParabolicSet lam)
      ((permCoxeterSystem r).simple i *
        (minimalRightCosetRepEquiv (permCoxeterSystem r) (youngParabolicSet lam) d).1) := by
    rw [minimalRightCosetRepEquiv_apply_coe, inv_mul_simple_eq]
    exact mt (isMinimalRightCosetRep_iff_isMinimalCosetRep_inv _ _ _).mpr hmin
  rw [rightPermutationModuleBasis_eq, permutationModuleRightEquiv_op_smul_T,
    T_smul_permutationModuleBasis_of_not_minimal (q := q) (permCoxeterSystem r)
      (youngParabolicSet lam) _ i hmin',
    map_smul, ← rightPermutationModuleBasis_eq]

/-- For `n = 1, r = 2` (the partition `(2)`), the unweighted sum `∑_{w ∈ S_2} T_w` equals
`1 + T q 0`. -/
theorem sum_Tw_youngSubgroup_two_eq {F : Type*} [CommRing F] (q : Fˣ) :
    let lam : WeakComposition 1 2 := ⟨fun _ ↦ 2, rfl⟩
    let _ : Fintype (youngSubgroup lam) := Fintype.ofFinite _
    (∑ w : youngSubgroup lam, Tw q (permCoxeterSystem 2) w) = 1 + T q (0 : Fin (2 - 1)) := by
  classical
  intro lam _
  have htop : youngSubgroup lam = ⊤ := by
    ext σ
    simp only [Subgroup.mem_top, iff_true, mem_youngSubgroup_iff_forall]
    exact fun _ ↦ Subsingleton.elim _ _
  have heq : (∑ w : youngSubgroup lam, Tw q (permCoxeterSystem 2) w) =
      ∑ w : Equiv.Perm (Fin 2), Tw q (permCoxeterSystem 2) w :=
    Fintype.sum_equiv (Equiv.mk (fun w : youngSubgroup lam ↦ w.1)
      (fun w ↦ ⟨w, htop ▸ Subgroup.mem_top w⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)) _ _ fun _ ↦ rfl
  rw [heq]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, (permCoxeterSystem 2).simple 0} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap]
    have h01 : (BraidGroup.strand (0 : Fin 1) : Fin 2) = 0 := Fin.ext (by simp)
    have h11 : (BraidGroup.strandSucc (0 : Fin 1) : Fin 2) = 1 := Fin.ext (by simp)
    rw [h01, h11]
    have hcases : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun ⟨x, hx⟩ ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx0 | rfl
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp hx0))
      · exact Or.inr (Fin.ext rfl)
    rcases hcases (σ 0) with h0 | h0 <;> rcases hcases (σ 1) with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · left; ext x; fin_cases x <;> simp [h0, h1]
    · right; ext x; fin_cases x <;> simp [h0, h1]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  rw [huniv, Finset.sum_pair ((permCoxeterSystem 2).simple_ne_one 0).symm, Tw_one, Tw_simple]

/-- **Sharpness counterexample**: over any commutative ring `F` and unit `q : Fˣ` with
`q ≠ q⁻¹`, the unweighted Young sum `1 + T_0` in `TypeAHeckeAlgebra F q 2` fails
`(1 + T_0) * T_0 = q • (1 + T_0)`. -/
theorem unweighted_youngSum_mul_T_ne {F : Type*} [CommRing F] {q : Fˣ}
    (hq : (q : F) ≠ ↑q⁻¹) :
    (1 + T q (0 : Fin (2 - 1))) * T q (0 : Fin (2 - 1)) ≠
      (q : F) • (1 + T q (0 : Fin (2 - 1))) := by
  classical
  intro heq
  have h1 : (1 + T q (0 : Fin (2 - 1))) * T q 0 =
      ((q : F) - ↑q⁻¹ + 1) • T q 0 + 1 := by
    rw [add_mul, one_mul, T_mul_self, add_smul, one_smul]
    abel
  have h2 : (q : F) • (1 + T q (0 : Fin (2 - 1))) =
      (q : F) • T q 0 + (q : F) • (1 : TypeAHeckeAlgebra F q 2) := by
    rw [smul_add, add_comm]
  rw [h1, h2] at heq
  have hcoord := congrArg (fun x ↦ (basisTw q (permCoxeterSystem 2)).repr x 1) heq
  have hT0 : T q (0 : Fin (2 - 1)) = Tw q (permCoxeterSystem 2) ((permCoxeterSystem 2).simple 0) :=
    (Tw_simple (permCoxeterSystem 2) 0).symm
  have h1w : (1 : TypeAHeckeAlgebra F q 2) = Tw q (permCoxeterSystem 2) 1 :=
    (Tw_one (permCoxeterSystem 2)).symm
  rw [hT0, h1w, ← coe_basisTw] at hcoord
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_one, mul_zero,
    ((permCoxeterSystem 2).simple_ne_one 0), ↓reduceIte, zero_add] at hcoord
  have hq1 : q = 1 := Units.ext hcoord.symm
  subst hq1
  simp at hq

/-- Explicit `0`-axiom rational sharpness witness at `q = 2` for `unweighted_youngSum_mul_T_ne`. -/
theorem unweighted_youngSum_mul_T_ne_rat :
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    (1 + T q (0 : Fin (2 - 1))) * T q (0 : Fin (2 - 1)) ≠
      (q : ℚ) • (1 + T q (0 : Fin (2 - 1))) :=
  unweighted_youngSum_mul_T_ne (by norm_num)

end RightPermutationModule

end HeckeAlgebra
