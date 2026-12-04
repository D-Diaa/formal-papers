/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlMonomialLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlPolyExt
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology
public import PaperLib.RepresentationTheory.Homological.CupProduct.Ring

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stable Inverse-Limit Cohomology Ring of `GL_N(𝔽_q)`

This module defines the canonical upper-left rank stabilization maps
`glStabHom F hNM : GL (Fin N) F →* GL (Fin M) F`, the bounded-degree graded inverse-limit
cohomology ring `StableGLCohomologyRing F ℓ := varprojlim_N H^*(GL_N(F); ZMod ℓ)`, and the
polynomial-exterior truncation/embedding maps connecting `PolyExtAlg` to `LangFrobE2Alg.survSubalg`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §§4–8.
-/

public noncomputable section

open Matrix
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga.LangFrobE2Alg
open PaperLib.Algebra.KTheory.QuillenFiniteField.KoszulHomotopy
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### 1. Rank Stabilization and Bounded-Degree Inverse-Limit Ring -/

section StableRing

/-- Canonical upper-left rank stabilization `GL (Fin N) F →* GL (Fin M) F` sending
`A ↦ diag(A, I_{M - N})` for `N ≤ M`. -/
def glStabHom (F : Type) [Field F] {N M : ℕ} (hNM : N ≤ M) :
    Matrix.GeneralLinearGroup (Fin N) F →* Matrix.GeneralLinearGroup (Fin M) F :=
  (glBlockPad N M hNM).comp (MonoidHom.inl (Matrix.GeneralLinearGroup (Fin N) F)
    (Matrix.GeneralLinearGroup (Fin (M - N)) F))

theorem glStabHom_apply_val (F : Type) [Field F] {N M : ℕ} (hNM : N ≤ M)
    (A : Matrix.GeneralLinearGroup (Fin N) F) (i j : Fin M) :
    (glStabHom F hNM A).1 i j =
      if hi : i.val < N then
        if hj : j.val < N then A.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if i = j then 1 else 0 := by
  let e : Fin N ⊕ Fin (M - N) ≃ Fin M :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM))
  have hval : (glStabHom F hNM A).1 i j =
      Matrix.fromBlocks A.1 0 0 (1 : Matrix (Fin (M - N)) (Fin (M - N)) F) (e.symm i) (e.symm j) :=
    glBlockPad_val_apply N M hNM (A, 1) i j
  rw [hval]
  have he_inl : ∀ x : Fin N, e (Sum.inl x) = ⟨x.val, lt_of_lt_of_le x.isLt hNM⟩ := fun x ↦ by
    apply Fin.ext; simp [e, finSumFinEquiv]
  have he_inr : ∀ y : Fin (M - N), e (Sum.inr y) = ⟨N + y.val, by omega⟩ := fun y ↦ by
    apply Fin.ext; simp [e, finSumFinEquiv]
  have he_symm_lt : ∀ k : Fin M, (hk : k.val < N) → e.symm k = Sum.inl ⟨k.val, hk⟩ := fun k hk ↦ by
    apply e.injective; rw [e.apply_symm_apply, he_inl]
  have he_symm_ge : ∀ k : Fin M, (hk : ¬ k.val < N) →
      e.symm k = Sum.inr ⟨k.val - N, by have := k.isLt; omega⟩ := fun k hk ↦ by
    apply e.injective; rw [e.apply_symm_apply, he_inr]; apply Fin.ext; dsimp only; omega
  by_cases hi : i.val < N
  · rw [dite_eq_left hi, he_symm_lt i hi]
    by_cases hj : j.val < N
    · rw [dite_eq_left hj, he_symm_lt j hj]; rfl
    · rw [dite_eq_right hj, he_symm_ge j hj]; rfl
  · rw [dite_eq_right hi, he_symm_ge i hi]
    by_cases hj : j.val < N
    · rw [he_symm_lt j hj]
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [ite_eq_right hne]; rfl
    · rw [he_symm_ge j hj]
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - N, by have := i.isLt; omega⟩ : Fin (M - N)) ≠
            ⟨j.val - N, by have := j.isLt; omega⟩ := fun h ↦
          hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
        rw [ite_eq_right hne, ite_eq_right hij]

theorem glStabHom_refl (F : Type) [Field F] (N : ℕ) :
    glStabHom F (le_refl N) = MonoidHom.id _ := by
  ext A : 1; apply Units.ext; ext i j
  rw [glStabHom_apply_val, dite_eq_left i.isLt, dite_eq_left j.isLt]
  rfl

theorem glStabHom_comp (F : Type) [Field F] {N M P : ℕ} (hNM : N ≤ M) (hMP : M ≤ P) :
    (glStabHom F hMP).comp (glStabHom F hNM) = glStabHom F (hNM.trans hMP) := by
  ext A : 1; apply Units.ext; ext i j
  simp only [MonoidHom.comp_apply, glStabHom_apply_val]
  by_cases hiN : i.val < N
  · have hiM : i.val < M := lt_of_lt_of_le hiN hNM
    rw [dite_eq_left hiM, dite_eq_left hiN]
    by_cases hjN : j.val < N
    · have hjM : j.val < M := lt_of_lt_of_le hjN hNM
      rw [dite_eq_left hjM, dite_eq_left hjN, dite_eq_left hiN, dite_eq_left hjN]
    · rw [dite_eq_right hjN]
      by_cases hjM : j.val < M
      · rw [dite_eq_left hjM, dite_eq_left hiN, dite_eq_right hjN]
      · rw [dite_eq_right hjM]
  · rw [dite_eq_right hiN]
    by_cases hiM : i.val < M
    · rw [dite_eq_left hiM]
      by_cases hjM : j.val < M
      · rw [dite_eq_left hjM, dite_eq_right hiN]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, hiM⟩ : Fin M) ≠ ⟨j.val, hjM⟩ := fun h ↦
            hij (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
          rw [ite_eq_right hne, ite_eq_right hij]
      · rw [dite_eq_right hjM]
        have hne : i ≠ j := fun h ↦ hjM (h ▸ hiM)
        rw [ite_eq_right hne]
    · rw [dite_eq_right hiM]

theorem glStabHom_injective (F : Type) [Field F] {N M : ℕ} (hNM : N ≤ M) :
    Function.Injective (glStabHom F hNM) :=
  fun _ _ h ↦ (Prod.ext_iff.mp (glBlockPad_injective N M hNM h)).1

theorem cohomologyRing_mul_degree_bound {ℓ : ℕ} [Fact ℓ.Prime] {G : Type} [Group G]
    {D₁ D₂ : ℕ} {x y : groupCohomology.CohomologyRing (ZMod ℓ) G}
    (hx : ∀ d, D₁ < d → x d = 0) (hy : ∀ d, D₂ < d → y d = 0) :
    ∀ d, D₁ + D₂ < d → (x * y) d = 0 := by
  classical
  let H := fun n ↦ (groupCohomology (Rep.trivial (ZMod ℓ) G (ZMod ℓ)) n : Type)
  have hx_sum : x = ∑ i ∈ x.support, DirectSum.of H i (x i) :=
    (DirectSum.sum_support_of x).symm
  have hy_sum : y = ∑ j ∈ y.support, DirectSum.of H j (y j) :=
    (DirectSum.sum_support_of y).symm
  intro d hd
  rw [hx_sum, hy_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, DirectSum.of_mul_of]
  change (DirectSum.component (ZMod ℓ) ℕ H d) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hi_le : i ≤ D₁ := not_lt.mp fun hlt ↦ (DFinsupp.mem_support_toFun x i).mp hi (hx i hlt)
  have hj_le : j ≤ D₂ := not_lt.mp fun hlt ↦ (DFinsupp.mem_support_toFun y j).mp hj (hy j hlt)
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

/-- **Stable Inverse-Limit Mod-`ℓ` Cohomology Ring**
`varprojlim_N H^*(B GL_N(F); ZMod ℓ)` (bounded-degree graded inverse limit): compatible families
`(f_N)_{N ≥ 0}` with `glStabHom^* (f_M) = f_N` and uniformly bounded cohomological degree. -/
def StableGLCohomologyRing (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] :
    Subalgebra (ZMod ℓ)
      (∀ N : ℕ, groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F))
    where
  carrier := { f |
    (∀ (N M : ℕ) (h : N ≤ M),
      groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (f M) = f N) ∧
    (∃ D : ℕ, ∀ (N d : ℕ), D < d → f N d = 0) }
  mul_mem' {f g} hf hg := by
    refine ⟨fun N M h ↦ ?_, ?_⟩
    · change groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (f M * g M) =
        f N * g N
      rw [map_mul, hf.1 N M h, hg.1 N M h]
    · rcases hf.2 with ⟨D₁, hD₁⟩
      rcases hg.2 with ⟨D₂, hD₂⟩
      exact ⟨D₁ + D₂, fun N d hd ↦ cohomologyRing_mul_degree_bound (hD₁ N) (hD₂ N) d hd⟩
  add_mem' {f g} hf hg := by
    refine ⟨fun N M h ↦ ?_, ?_⟩
    · change groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (f M + g M) =
        f N + g N
      rw [map_add, hf.1 N M h, hg.1 N M h]
    · rcases hf.2 with ⟨D₁, hD₁⟩
      rcases hg.2 with ⟨D₂, hD₂⟩
      refine ⟨max D₁ D₂, fun N d hd ↦ ?_⟩
      change f N d + g N d = 0
      rw [hD₁ N d (lt_of_le_of_lt (le_max_left _ _) hd),
        hD₂ N d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]
  algebraMap_mem' r := by
    refine ⟨fun N M h ↦ ?_, ⟨0, fun N d hd ↦ ?_⟩⟩
    · exact AlgHom.commutes (groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h)) r
    · rw [Pi.algebraMap_apply, Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply]
      have h1 : ((1 : groupCohomology.CohomologyRing (ZMod ℓ)
          (Matrix.GeneralLinearGroup (Fin N) F)) d) = 0 :=
        DirectSum.of_eq_of_ne _ _ _ (by omega)
      rw [h1, smul_zero]

@[simp]
theorem mem_stableGLCohomologyRing {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime]
    {f : ∀ N : ℕ, groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F)} :
    f ∈ StableGLCohomologyRing F ℓ ↔
      (∀ (N M : ℕ) (h : N ≤ M),
        groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (f M) = f N) ∧
      (∃ D : ℕ, ∀ (N d : ℕ), D < d → f N d = 0) := by rfl

/-- Canonical rank-`N` projection `StableGLCohomologyRing F ℓ →ₐ[ZMod ℓ] H^*(GL_N(F); ZMod ℓ)`. -/
@[expose] def stableGLProj (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) :
    StableGLCohomologyRing F ℓ →ₐ[ZMod ℓ]
      groupCohomology.CohomologyRing (ZMod ℓ) (Matrix.GeneralLinearGroup (Fin N) F) :=
  (Pi.evalAlgHom (ZMod ℓ) (fun n : ℕ ↦ groupCohomology.CohomologyRing (ZMod ℓ)
    (Matrix.GeneralLinearGroup (Fin n) F)) N).comp (Subalgebra.val (StableGLCohomologyRing F ℓ))

@[simp]
theorem stableGLProj_apply (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ)
    (x : StableGLCohomologyRing F ℓ) :
    stableGLProj F ℓ N x = x.1 N := rfl

theorem stableGLProj_compat (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] {N M : ℕ} (h : N ≤ M)
    (x : StableGLCohomologyRing F ℓ) :
    groupCohomology.cohomologyRingMap (k := ZMod ℓ) (glStabHom F h) (stableGLProj F ℓ M x) =
      stableGLProj F ℓ N x :=
  x.2.1 N M h

/-- Degree-`d` homogeneous piece of `StableGLCohomologyRing F ℓ`. -/
@[expose] def stableGLGrading (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) :
    Submodule (ZMod ℓ) (StableGLCohomologyRing F ℓ) where
  carrier := { x | ∀ (N n : ℕ), n ≠ d → stableGLProj F ℓ N x n = 0 }
  add_mem' {x y} hx hy N n hn := by
    change stableGLProj F ℓ N x n + stableGLProj F ℓ N y n = 0
    rw [hx N n hn, hy N n hn, add_zero]
  zero_mem' N n _ := by simp [stableGLProj]
  smul_mem' c {x} hx N n hn := by
    change c • stableGLProj F ℓ N x n = 0
    rw [hx N n hn, smul_zero]

@[simp]
theorem mem_stableGLGrading {F : Type} [Field F] {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}
    {x : StableGLCohomologyRing F ℓ} :
    x ∈ stableGLGrading F ℓ d ↔ ∀ (N n : ℕ), n ≠ d → stableGLProj F ℓ N x n = 0 := Iff.rfl

end StableRing

/-! ### 2. Polynomial-Exterior Truncation and `LangFrobE2Alg` Inverse Limit -/

section PolyExtInverseLimit

/-- Truncation `PolyExtAlg R m' →ₐ[R] PolyExtAlg R m` for `m ≤ m'` sending generators with index
`≥ m` to `0`. -/
def polyExtTrunc (R : Type*) [CommRing R] {m m' : ℕ} (_h : m ≤ m') :
    PolyExtAlg R m' →ₐ[R] PolyExtAlg R m :=
  PolyExtAlg.lift
    (PolyExtAlg.polyIncl.comp (MvPolynomial.aeval fun j : Fin m' ↦
      if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) else 0))
    (fun j ↦ if hj : j.val < m then PolyExtAlg.yGen ⟨j.val, hj⟩ else 0)
    (fun p j ↦ by
      split_ifs with hj
      · exact (PolyExtAlg.mul_polyIncl (PolyExtAlg.yGen ⟨j.val, hj⟩) _).symm
      · simp)
    (fun j ↦ by
      split_ifs with hj
      · exact PolyExtAlg.yGen_mul_self ⟨j.val, hj⟩
      · exact mul_zero 0)
    (fun i j ↦ by
      split_ifs with hi hj
      · exact PolyExtAlg.yGen_mul_comm ⟨i.val, hi⟩ ⟨j.val, hj⟩
      · simp
      · simp
      · simp)

@[simp]
theorem polyExtTrunc_xGen (R : Type*) [CommRing R] {m m' : ℕ} (h : m ≤ m') (j : Fin m') :
    polyExtTrunc R h (PolyExtAlg.xGen j) =
      if hj : j.val < m then PolyExtAlg.xGen ⟨j.val, hj⟩ else 0 := by
  unfold polyExtTrunc
  rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl, AlgHom.comp_apply,
    MvPolynomial.aeval_X]
  split_ifs with hj
  · exact (PolyExtAlg.xGen_eq_polyIncl _).symm
  · exact map_zero PolyExtAlg.polyIncl

@[simp]
theorem polyExtTrunc_yGen (R : Type*) [CommRing R] {m m' : ℕ} (h : m ≤ m') (j : Fin m') :
    polyExtTrunc R h (PolyExtAlg.yGen j) =
      if hj : j.val < m then PolyExtAlg.yGen ⟨j.val, hj⟩ else 0 :=
  PolyExtAlg.lift_yGen _ _ _ _ _ j

theorem polyExtTrunc_polyIncl (R : Type*) [CommRing R] {m m' : ℕ} (h : m ≤ m')
    (p : MvPolynomial (Fin m') R) :
    polyExtTrunc R h (PolyExtAlg.polyIncl p) =
      PolyExtAlg.polyIncl (MvPolynomial.aeval (fun j : Fin m' ↦
        if hj : j.val < m then (MvPolynomial.X ⟨j.val, hj⟩ : MvPolynomial (Fin m) R) else 0) p) :=
  PolyExtAlg.lift_polyIncl _ _ _ _ _ p

theorem polyExtTrunc_comp (R : Type*) [CommRing R] {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂)
    (h23 : m₂ ≤ m₃) :
    (polyExtTrunc R h12).comp (polyExtTrunc R h23) = polyExtTrunc R (h12.trans h23) := by
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [AlgHom.comp_apply, polyExtTrunc_xGen, polyExtTrunc_xGen]
    by_cases h2 : j.val < m₂
    · rw [dite_eq_left h2, polyExtTrunc_xGen]
    · rw [dite_eq_right h2, map_zero, dite_eq_right (by omega)]
  · rw [AlgHom.comp_apply, polyExtTrunc_yGen, polyExtTrunc_yGen]
    by_cases h2 : j.val < m₂
    · rw [dite_eq_left h2, polyExtTrunc_yGen]
    · rw [dite_eq_right h2, map_zero, dite_eq_right (by omega)]

/-- Natural inclusion `PolyExtAlg R m →ₐ[R] survSubalg R (fun k ↦ ¬ r ∣ k)` sending `xGen j` to
`cGen ⟨(j+1)*r, _⟩` and `yGen j` to `eGen ⟨(j+1)*r, _⟩`. -/
def polyExtToSurv (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r) :
    PolyExtAlg R m →ₐ[R] KoszulHomotopy.survSubalg R (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ)) :=
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let mkK : Fin m → ℕ+ := fun j ↦
    Nat.toPNat ((j.val + 1) * r) (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have hmkK_surv : ∀ j : Fin m, ¬ P (mkK j) := fun j h ↦ h (dvd_mul_left r (j.val + 1))
  let cEl : Fin m → Subalgebra.center R (KoszulHomotopy.survSubalg R P) := fun j ↦
    ⟨⟨LangFrobE2Alg.cGen R (mkK j), KoszulHomotopy.mem_survSubalg_iff.mpr fun mon hm ↦ by
      rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_cGen_subset (mkK j) hm)]
      exact ⟨fun k hk ↦ (Finset.mem_singleton.mp (Finsupp.support_single_subset hk)) ▸ hmkK_surv j,
        by simp⟩⟩,
     Subalgebra.mem_center_iff.mpr fun z ↦
       Subtype.ext (LangFrobE2Alg.cGen_mul_comm (mkK j) z.1).symm⟩
  let eEl : Fin m → KoszulHomotopy.survSubalg R P := fun j ↦
    ⟨LangFrobE2Alg.eGen R (mkK j), KoszulHomotopy.mem_survSubalg_iff.mpr fun mon hm ↦ by
      rw [Finset.mem_singleton.mp (LangFrobE2Alg.support_eGen_subset (mkK j) hm)]
      exact ⟨by simp, fun k hk ↦ (Finset.mem_singleton.mp hk) ▸ hmkK_surv j⟩⟩
  let fPoly : MvPolynomial (Fin m) R →ₐ[R] KoszulHomotopy.survSubalg R P :=
    (Subalgebra.val _).comp (MvPolynomial.aeval cEl)
  PolyExtAlg.lift fPoly eEl
    (fun p j ↦ by
      rw [AlgHom.comp_apply]
      exact (Subalgebra.mem_center_iff.mp (MvPolynomial.aeval cEl p).2 (eEl j)).symm)
    (fun j ↦ Subtype.ext (LangFrobE2Alg.eGen_mul_self (R := R) (mkK j)))
    (fun i j ↦ Subtype.ext (LangFrobE2Alg.eGen_mul_comm (R := R) (mkK i) (mkK j)))

theorem polyExtToSurv_xGen (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r) (j : Fin m) :
    (polyExtToSurv R r m hr (PolyExtAlg.xGen j)).1 =
      LangFrobE2Alg.cGen R (Nat.toPNat ((j.val + 1) * r)
        (Nat.mul_pos (Nat.succ_pos _) (by omega))) := by
  dsimp only [polyExtToSurv]
  rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl, AlgHom.comp_apply,
    MvPolynomial.aeval_X]
  rfl

theorem polyExtToSurv_yGen (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r) (j : Fin m) :
    (polyExtToSurv R r m hr (PolyExtAlg.yGen j)).1 =
      LangFrobE2Alg.eGen R (Nat.toPNat ((j.val + 1) * r)
        (Nat.mul_pos (Nat.succ_pos _) (by omega))) := by
  dsimp only [polyExtToSurv]
  rw [PolyExtAlg.lift_yGen]

/-- Truncation `survSubalg R (fun k ↦ ¬ r ∣ k) →ₐ[R] PolyExtAlg R m` sending
`cGen ((j+1)*r) ↦ xGen j` and `eGen ((j+1)*r) ↦ yGen j` for `j < m`, and `0` otherwise. -/
def survToPolyExt (R : Type*) [CommRing R] (r m : ℕ) (_hr : 1 ≤ r) :
    KoszulHomotopy.survSubalg R (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ)) →ₐ[R] PolyExtAlg R m :=
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let eTensor := (KoszulHomotopy.survSubalgEquivTensor R P).symm
  let fPoly : MvPolynomial {k : ℕ+ // ¬ P k} R →ₐ[R] PolyExtAlg R m :=
    PolyExtAlg.polyIncl.comp (MvPolynomial.aeval fun k : {k : ℕ+ // ¬ P k} ↦
      if h : (k.1 : ℕ) / r - 1 < m then
        (MvPolynomial.X ⟨(k.1 : ℕ) / r - 1, h⟩ : MvPolynomial (Fin m) R)
      else 0)
  let fExtLin : ({k : ℕ+ // ¬ P k} →₀ R) →ₗ[R] PolyExtAlg R m :=
    Finsupp.linearCombination R fun k : {k : ℕ+ // ¬ P k} ↦
      if h : (k.1 : ℕ) / r - 1 < m then PolyExtAlg.yGen ⟨(k.1 : ℕ) / r - 1, h⟩ else 0
  let fExt : ExteriorAlgebra R ({k : ℕ+ // ¬ P k} →₀ R) →ₐ[R] PolyExtAlg R m :=
    ExteriorAlgebra.lift R ⟨fExtLin, fun v ↦ by
      classical
      have hsq : ∀ s : Finset {k : ℕ+ // ¬ P k},
          (∑ k ∈ s, v k • (if h : (k.1 : ℕ) / r - 1 < m then
            PolyExtAlg.yGen (R := R) ⟨(k.1 : ℕ) / r - 1, h⟩ else 0)) *
          (∑ k ∈ s, v k • (if h : (k.1 : ℕ) / r - 1 < m then
            PolyExtAlg.yGen (R := R) ⟨(k.1 : ℕ) / r - 1, h⟩ else 0)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, mul_add, add_mul, add_mul, ih, add_zero]
          have h1 : (v a • (if h : (a.1 : ℕ) / r - 1 < m then
              PolyExtAlg.yGen (R := R) ⟨(a.1 : ℕ) / r - 1, h⟩ else 0)) *
              (v a • (if h : (a.1 : ℕ) / r - 1 < m then
              PolyExtAlg.yGen (R := R) ⟨(a.1 : ℕ) / r - 1, h⟩ else 0)) = 0 := by
            rw [smul_mul_smul_comm]
            split_ifs with h
            · rw [PolyExtAlg.yGen_mul_self, smul_zero]
            · simp
          rw [h1, zero_add, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (v b) (v a), ← smul_add]
          split_ifs with h1' h2'
          · rw [PolyExtAlg.yGen_mul_comm, neg_add_cancel, smul_zero]
          · simp
          · simp
          · simp
      simpa [fExtLin, Finsupp.linearCombination_apply, Finsupp.sum] using hsq v.support⟩
  (Algebra.TensorProduct.lift fPoly fExt fun p q ↦ by
    change PolyExtAlg.polyIncl _ * fExt q = fExt q * PolyExtAlg.polyIncl _
    exact (PolyExtAlg.mul_polyIncl (fExt q) _).symm).comp eTensor.toAlgHom

theorem survToPolyExt_X_tmul_one (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r)
    (k : {k : ℕ+ // ¬ (¬ r ∣ (k : ℕ))}) :
    survToPolyExt R r m hr
      (KoszulHomotopy.survSubalgEquivTensor R (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ))
        (MvPolynomial.X k ⊗ₜ[R] 1)) =
      if h : (k.1 : ℕ) / r - 1 < m then PolyExtAlg.xGen ⟨(k.1 : ℕ) / r - 1, h⟩ else 0 := by
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  dsimp only [survToPolyExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change Algebra.TensorProduct.lift _ _ _
      ((KoszulHomotopy.survSubalgEquivTensor R P).symm
        (KoszulHomotopy.survSubalgEquivTensor R P (MvPolynomial.X k ⊗ₜ[R] 1))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    AlgHom.comp_apply, MvPolynomial.aeval_X]
  split_ifs with h
  · exact (PolyExtAlg.xGen_eq_polyIncl ⟨(k.1 : ℕ) / r - 1, h⟩).symm
  · exact map_zero _

theorem survToPolyExt_one_tmul_ι (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r)
    (k : {k : ℕ+ // ¬ (¬ r ∣ (k : ℕ))}) :
    survToPolyExt R r m hr
      (KoszulHomotopy.survSubalgEquivTensor R (fun k : ℕ+ ↦ ¬ r ∣ (k : ℕ))
        (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single k (1 : R)))) =
      if h : (k.1 : ℕ) / r - 1 < m then PolyExtAlg.yGen ⟨(k.1 : ℕ) / r - 1, h⟩ else 0 := by
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  dsimp only [survToPolyExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change Algebra.TensorProduct.lift _ _ _
      ((KoszulHomotopy.survSubalgEquivTensor R P).symm
        (KoszulHomotopy.survSubalgEquivTensor R P
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R (Finsupp.single k (1 : R))))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    ExteriorAlgebra.lift_ι_apply, Finsupp.linearCombination_single, one_smul]

theorem polyExtTrunc_comp_survToPolyExt (R : Type*) [CommRing R] (r : ℕ) (hr : 1 ≤ r)
    {m m' : ℕ} (h : m ≤ m') :
    (polyExtTrunc R h).comp (survToPolyExt R r m' hr) = survToPolyExt R r m hr := by
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  apply AlgHom.ext; intro z
  obtain ⟨u, rfl⟩ := (KoszulHomotopy.survSubalgEquivTensor R P).surjective z
  have hu : (KoszulHomotopy.survSubalgEquivTensor R P).symm
      (KoszulHomotopy.survSubalgEquivTensor R P u) = u :=
    (KoszulHomotopy.survSubalgEquivTensor R P).symm_apply_apply u
  change polyExtTrunc R h
      (survToPolyExt R r m' hr (KoszulHomotopy.survSubalgEquivTensor R P u)) =
    survToPolyExt R r m hr (KoszulHomotopy.survSubalgEquivTensor R P u)
  dsimp only [survToPolyExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  change polyExtTrunc R h (Algebra.TensorProduct.lift _ _ _
      ((KoszulHomotopy.survSubalgEquivTensor R P).symm
        (KoszulHomotopy.survSubalgEquivTensor R P u))) =
    Algebra.TensorProduct.lift _ _ _
      ((KoszulHomotopy.survSubalgEquivTensor R P).symm
        (KoszulHomotopy.survSubalgEquivTensor R P u))
  rw [hu]
  refine TensorProduct.inductionOn u (fun p q ↦ ?_) (fun _ _ h₁ h₂ ↦ by
    simp only [map_add, h₁, h₂])
  rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]
  congr 1
  · induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_C, AlgHom.commutes]
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p₁ k hp =>
      simp only [AlgHom.comp_apply, map_mul, MvPolynomial.aeval_X] at hp ⊢
      rw [hp]
      congr 1
      by_cases hk' : (k.1 : ℕ) / r - 1 < m'
      · rw [dite_eq_left hk', ← PolyExtAlg.xGen_eq_polyIncl, polyExtTrunc_xGen]
        by_cases hk : (k.1 : ℕ) / r - 1 < m
        · rw [dite_eq_left hk, dite_eq_left hk, PolyExtAlg.xGen_eq_polyIncl]
        · rw [dite_eq_right hk, dite_eq_right hk, map_zero]
      · rw [dite_eq_right hk', map_zero, map_zero, dite_eq_right (by omega), map_zero]
  · refine ExteriorAlgebra.induction (C := fun q ↦
      polyExtTrunc R h (ExteriorAlgebra.lift R _ q) = ExteriorAlgebra.lift R _ q)
      (fun a ↦ by simp only [AlgHom.commutes])
      (fun v ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_mul, h₁, h₂])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) q
    rw [ExteriorAlgebra.lift_ι_apply, ExteriorAlgebra.lift_ι_apply]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single k a =>
      simp only [Finsupp.linearCombination_single, map_smul]
      congr 1
      by_cases hk' : (k.1 : ℕ) / r - 1 < m'
      · rw [dite_eq_left hk', polyExtTrunc_yGen]
      · rw [dite_eq_right hk', map_zero, dite_eq_right (by omega)]

theorem survToPolyExt_comp_polyExtToSurv (R : Type*) [CommRing R] (r m : ℕ) (hr : 1 ≤ r) :
    (survToPolyExt R r m hr).comp (polyExtToSurv R r m hr) = AlgHom.id R (PolyExtAlg R m) := by
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  let mkK : Fin m → ℕ+ := fun j ↦
    Nat.toPNat ((j.val + 1) * r) (Nat.mul_pos (Nat.succ_pos _) (by omega))
  have hmkK_surv : ∀ j : Fin m, ¬ P (mkK j) := fun j h ↦ h (dvd_mul_left r (j.val + 1))
  have hdiv : ∀ j : Fin m, (mkK j : ℕ) / r - 1 = j.val := fun j ↦ by
    change ((j.val + 1) * r) / r - 1 = j.val
    rw [Nat.mul_div_cancel _ (by omega)]; omega
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.id_apply]
    have h1 : polyExtToSurv R r m hr (PolyExtAlg.xGen j) =
        KoszulHomotopy.survSubalgEquivTensor R P
          (MvPolynomial.X (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) ⊗ₜ[R] 1) := by
      apply Subtype.ext
      have hL : (polyExtToSurv R r m hr (PolyExtAlg.xGen j)).1 = LangFrobE2Alg.cGen R (mkK j) := by
        dsimp only [polyExtToSurv]
        rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl, AlgHom.comp_apply,
          MvPolynomial.aeval_X]
        rfl
      have hR : (KoszulHomotopy.survSubalgEquivTensor R P
          (MvPolynomial.X (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) ⊗ₜ[R] 1)).1 =
          LangFrobE2Alg.cGen R (mkK j) :=
        KoszulHomotopy.survSubalgEquivTensor_X_tmul_one P ⟨mkK j, hmkK_surv j⟩
      exact hL.trans hR.symm
    rw [h1]
    dsimp only [survToPolyExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change Algebra.TensorProduct.lift _ _ _
        ((KoszulHomotopy.survSubalgEquivTensor R P).symm
          (KoszulHomotopy.survSubalgEquivTensor R P
            (MvPolynomial.X (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) ⊗ₜ[R] 1))) = _
    rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
      AlgHom.comp_apply, MvPolynomial.aeval_X]
    simp only [hdiv j, j.isLt, ↓reduceDIte, Fin.eta]
    exact (PolyExtAlg.xGen_eq_polyIncl j).symm
  · rw [AlgHom.comp_apply, AlgHom.id_apply]
    have h1 : polyExtToSurv R r m hr (PolyExtAlg.yGen j) =
        KoszulHomotopy.survSubalgEquivTensor R P
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R
            (Finsupp.single (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) (1 : R))) := by
      apply Subtype.ext
      have hL : (polyExtToSurv R r m hr (PolyExtAlg.yGen j)).1 = LangFrobE2Alg.eGen R (mkK j) := by
        dsimp only [polyExtToSurv]; rw [PolyExtAlg.lift_yGen]
      have hR : (KoszulHomotopy.survSubalgEquivTensor R P
          (1 ⊗ₜ[R] ExteriorAlgebra.ι R
            (Finsupp.single (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) (1 : R)))).1 =
          LangFrobE2Alg.eGen R (mkK j) :=
        KoszulHomotopy.survSubalgEquivTensor_one_tmul_ι P ⟨mkK j, hmkK_surv j⟩
      exact hL.trans hR.symm
    rw [h1]
    dsimp only [survToPolyExt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change Algebra.TensorProduct.lift _ _ _
        ((KoszulHomotopy.survSubalgEquivTensor R P).symm
          (KoszulHomotopy.survSubalgEquivTensor R P
            (1 ⊗ₜ[R] ExteriorAlgebra.ι R
              (Finsupp.single (⟨mkK j, hmkK_surv j⟩ : {k : ℕ+ // ¬ P k}) (1 : R))))) = _
    rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      ExteriorAlgebra.lift_ι_apply, Finsupp.linearCombination_single, one_smul]
    simp only [hdiv j, j.isLt, ↓reduceDIte, Fin.eta]


end PolyExtInverseLimit

end PaperLib.Algebra.KTheory.QuillenFiniteField
