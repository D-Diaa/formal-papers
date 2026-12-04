/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicBase
public import PaperLib.Algebra.KTheory.QuillenFiniteField.GlStableOdd
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlCohomCompare
import PaperLib.Algebra.KTheory.QuillenFiniteField.GlDyadicDiag

/-!
# Quillen's All-Rank and Stable Mod-`2` Cohomology of `GL_N(𝔽_q)` (`q ≡ 1 (mod 4)`)

Proves Quillen (1972) §6 (Theorem 4) for every finite field `F` with `4 ∣ |F| - 1` and ALL ranks
`N : ℕ`:
1. **All-Rank Diagonal Vanishing (`diagVanishing_res_dyadicOneTorus`)**:
   Reduces to rank `2` (`GlDyadicDiag.diagVanishing_res_dyadicOneTorus_two`) via `S_N`-symmetry
   and the Künneth theorem (`GlCohomCompare.groupCohomologyKunnethEquiv`).
2. **All-Rank & Stable Mod-`2` Isomorphisms (`glCohomologyRingEquivDyadicOne`,
   `glCohomologyRingEquivDyadicOne_compat`, `stableGLCohomologyEquivDyadicOne`,
   `stableGLCohomologyEquivDyadicOneTensor`)**:
   Applies the characteristic-free Solomon theorem (`GlCohomSolomon`) to establish
   `H^*(GL_N(F); ZMod 2) ≃ₐ[ZMod 2] (ZMod 2)[c_1, …, c_N] ⊗ Λ(e_1, …, e_N)` for every `N : ℕ`,
   rank-stabilization compatibility with `glStabHom`, and the stable inverse-limit isomorphisms
   interoperable with `LangFrobeniusCohomology.langFrobCohomologyEquivTensorModTwo`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §6, Theorem 4.
-/

public noncomputable section

open CategoryTheory Matrix
open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

open PolyExteriorDga

section DyadicOneDiagVanishing

variable (F : Type) [Field F] [Fintype F]

private def dyadicOneBlockEmb
    (hq4 : 4 ∣ Fintype.card F - 1) {N : ℕ} (h2N : 2 ≤ N) :
    Matrix.GeneralLinearGroup (Fin 2) F × CyclicTorus (dyadicOneOrder F) (N - 2) →*
      Matrix.GeneralLinearGroup (Fin N) F :=
  (glCongr (splitFinEquiv h2N)).toMonoidHom.comp
    { toFun := fun p ↦
        { val := Matrix.fromBlocks p.1.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) p.2).1
          inv := Matrix.fromBlocks p.1⁻¹.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) p.2⁻¹).1
          val_inv := by
            rw [Matrix.fromBlocks_multiply]
            simp
          inv_val := by
            rw [Matrix.fromBlocks_multiply]
            simp }
      map_one' := Units.ext (by simp)
      map_mul' := fun a b ↦ Units.ext (by
        change Matrix.fromBlocks (a * b).1.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) (a * b).2).1 =
          Matrix.fromBlocks a.1.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) a.2).1 *
            Matrix.fromBlocks b.1.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) b.2).1
        rw [Matrix.fromBlocks_multiply]
        simp [map_mul]) }

private lemma dyadicOneBlockEmb_val_apply
    (hq4 : 4 ∣ Fintype.card F - 1) {N : ℕ} (h2N : 2 ≤ N)
    (p : Matrix.GeneralLinearGroup (Fin 2) F × CyclicTorus (dyadicOneOrder F) (N - 2))
    (a b : Fin N) :
    (dyadicOneBlockEmb F hq4 h2N p).1 a b =
      Matrix.fromBlocks p.1.1 0 0 (dyadicOneTorusHom F hq4 (N - 2) p.2).1
        ((splitFinEquiv h2N).symm a) ((splitFinEquiv h2N).symm b) := by
  dsimp only [dyadicOneBlockEmb]
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, glCongr_val_apply]
  rfl

/-- **All-Rank Diagonal Vanishing (`4 ∣ q - 1`)**: for EVERY rank `N : ℕ` and every class
`u ∈ H^*(GL_N(F); ZMod 2)`, its torus restriction satisfies `DiagVanishing`, proved by reduction to
rank `2` via `S_N`-symmetry and the Künneth theorem
(`GlCohomCompare.groupCohomologyKunnethEquiv`). -/
theorem diagVanishing_res_dyadicOneTorus (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (u : groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)) :
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
    DiagVanishing (torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 N) u)) := by
  classical
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  intro I i hi j hj hij
  have h2N : 2 ≤ N := by
    by_contra hlt; push Not at hlt
    have hi1 : i.val = 0 := by have := i.isLt; omega
    have hj1 : j.val = 0 := by have := j.isLt; omega
    exact hij (Fin.ext (hi1.trans hj1.symm))
  let n := dyadicOneOrder F
  let f := torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
    (dyadicOneTorusHom F hq4 N) u)
  -- First reduce to `i = ⟨0, _⟩`, `j = ⟨1, _⟩` by `S_N`-invariance!
  suffices h01 : ∀ (J : Finset (Fin N)),
      (⟨0, by omega⟩ : Fin N) ∈ J → (⟨1, by omega⟩ : Fin N) ∈ J →
      evalPairEq (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩ (f.coeff J) = 0 by
    let p0 : Fin N := ⟨0, by omega⟩
    let p1 : Fin N := ⟨1, by omega⟩
    let σ₁ : Equiv.Perm (Fin N) := Equiv.swap p0 i
    let σ₂ : Equiv.Perm (Fin N) := Equiv.swap (σ₁ p1) j
    let σ : Equiv.Perm (Fin N) := σ₂ * σ₁
    have hσ0 : σ p0 = i := by
      dsimp only [σ, σ₂, σ₁, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne]
      · intro hEq
        have h1 := congrArg σ₁ hEq
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
        have h2 := congrArg Fin.val h1
        dsimp only [p0, p1] at h2; omega
      · exact hij
    have hσ1 : σ p1 = j := by
      dsimp only [σ, σ₂, σ₁, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_left]
    let J := I.map σ⁻¹.toEmbedding
    have h0J : p0 ∈ J := Finset.mem_map.mpr ⟨i, hi, by simp [← hσ0]⟩
    have h1J : p1 ∈ J := Finset.mem_map.mpr ⟨j, hj, by simp [← hσ1]⟩
    have hinv := (isPermInvariant_iff.mp (isPermInvariant_res_dyadicOneTorus F hq4 N u)) σ
    have hcoeff := congrArg (fun x : PolyExtAlg (ZMod 2) N ↦ x.coeff I) hinv
    rw [permAct_coeff] at hcoeff
    have hsign : ((permSetSign σ J : ℤ) : MvPolynomial (Fin N) (ZMod 2)) = 1 := by
      rcases Int.units_eq_one_or (permSetSign σ J) with h | h
      · rw [h]; simp
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
          ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
    have hI_eq : f.coeff I = MvPolynomial.rename σ (f.coeff J) := by
      change (torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (dyadicOneTorusHom F hq4 N) u)).coeff I = _
      rw [← hcoeff]
      change ((permSetSign σ J : ℤ) : MvPolynomial (Fin N) (ZMod 2)) *
        MvPolynomial.rename σ (f.coeff J) = MvPolynomial.rename σ (f.coeff J)
      rw [hsign, one_mul]
    have hev_comm : (evalPairEq (R := ZMod 2) i j).comp (MvPolynomial.rename σ) =
        (MvPolynomial.rename σ).comp (evalPairEq p0 p1) := by
      refine MvPolynomial.algHom_ext fun a ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evalPairEq_X]
      by_cases ha : a = p1
      · subst ha; rw [ite_eq_left rfl, ite_eq_left hσ1, MvPolynomial.rename_X, hσ0]
      · rw [ite_eq_right ha, ite_eq_right (fun h ↦ ha (σ.injective (h.trans hσ1.symm))),
          MvPolynomial.rename_X]
    rw [hI_eq, ← AlgHom.comp_apply, hev_comm, AlgHom.comp_apply, h01 J h0J h1J, map_zero]
  -- Now prove `h01` via block-diagonal `GL_2(F) × T_{N-2} →* GL_N(F)` + Künneth!
  intro J h0J h1J
  let eSplitFin : Fin 2 ⊕ Fin (N - 2) ≃ Fin N := splitFinEquiv h2N
  let embBlock := dyadicOneBlockEmb F hq4 h2N
  let eSplitTor : CyclicTorus n 2 × CyclicTorus n (N - 2) ≃* CyclicTorus n N :=
    { toFun := fun p k ↦ (eSplitFin.symm k).elim p.1 p.2
      invFun := fun t ↦ (fun a ↦ t (eSplitFin (Sum.inl a)), fun b ↦ t (eSplitFin (Sum.inr b)))
      left_inv := fun ⟨t₁, t₂⟩ ↦ Prod.ext (funext fun a ↦ by simp) (funext fun b ↦ by simp)
      right_inv := fun t ↦ funext fun k ↦ by
        cases hk : eSplitFin.symm k with
        | inl a =>
          have : k = eSplitFin (Sum.inl a) := by rw [← hk, eSplitFin.apply_symm_apply]
          simp [this]
        | inr b =>
          have : k = eSplitFin (Sum.inr b) := by rw [← hk, eSplitFin.apply_symm_apply]
          simp [this]
      map_mul' := fun a b ↦ funext fun k ↦ by
        change (eSplitFin.symm k).elim (a.1 * b.1) (a.2 * b.2) =
          (eSplitFin.symm k).elim a.1 a.2 * (eSplitFin.symm k).elim b.1 b.2
        cases eSplitFin.symm k <;> rfl }
  have hcomm_blk : embBlock.comp ((dyadicOneTorusHom F hq4 2).prodMap (MonoidHom.id _)) =
      (dyadicOneTorusHom F hq4 N).comp eSplitTor.toMonoidHom := by
    ext ⟨t₁, t₂⟩ a b
    dsimp only [embBlock, MonoidHom.comp_apply, MonoidHom.prodMap, MonoidHom.prod_apply,
      MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom]
    rw [dyadicOneBlockEmb_val_apply, dyadicOneTorusHom_eq_glDiagUnits,
      dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits,
      glDiagUnits_val, glDiagUnits_val, glDiagUnits_val]
    cases ha : (splitFinEquiv h2N).symm a with
    | inl a' =>
      cases hb : (splitFinEquiv h2N).symm b with
      | inl b' =>
        have hiff : a' = b' ↔ a = b := by
          constructor
          · rintro rfl; exact (splitFinEquiv h2N).symm.injective (ha.trans hb.symm)
          · rintro rfl; exact Sum.inl.inj (ha.symm.trans hb)
        by_cases h : a = b
        · subst h
          have hab' : a' = b' := hiff.mpr rfl
          subst hab'
          rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_eq,
            Matrix.diagonal_apply_eq]; simp [eSplitTor, eSplitFin, ha]
        · rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ (mt hiff.mp h),
            Matrix.diagonal_apply_ne _ h]
      | inr b' =>
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.diagonal_apply_ne _ hne]
    | inr a' =>
      cases hb : (splitFinEquiv h2N).symm b with
      | inl b' =>
        have hne : a ≠ b := fun h ↦ by subst h; rw [ha] at hb; cases hb
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.diagonal_apply_ne _ hne]
      | inr b' =>
        have hiff : a' = b' ↔ a = b := by
          constructor
          · rintro rfl; exact (splitFinEquiv h2N).symm.injective (ha.trans hb.symm)
          · rintro rfl; exact Sum.inr.inj (ha.symm.trans hb)
        by_cases h : a = b
        · subst h
          have hab' : a' = b' := hiff.mpr rfl
          subst hab'
          rw [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_eq,
            Matrix.diagonal_apply_eq]; simp [eSplitTor, eSplitFin, ha]
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply_ne _ (mt hiff.mp h),
            Matrix.diagonal_apply_ne _ h]
  -- Pull `u` back along `embBlock`, expand by Künneth, and apply Rank 2 on the first tensor factor!
  let eKun := groupCohomologyKunnethEquiv (ZMod 2)
    (Matrix.GeneralLinearGroup (Fin 2) F) (CyclicTorus n (N - 2))
  obtain ⟨z, hz⟩ := eKun.surjective (groupCohomology.cohomologyRingMap (k := ZMod 2) embBlock u)
  have hres_z : groupCohomology.cohomologyRingMap (k := ZMod 2) eSplitTor.toMonoidHom
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N) u) =
      groupCohomologyKunnethMap (ZMod 2) (CyclicTorus n 2) (CyclicTorus n (N - 2))
        (TensorProduct.map
          (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2)).toLinearMap
          (LinearMap.id : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n (N - 2)) →ₗ[ZMod 2]
            _) z) := by
    rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, ← hcomm_blk,
      groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply, ← hz,
      groupCohomologyKunnethEquiv_apply, groupCohomologyKunnethMap_naturality]
    congr 2
    rw [groupCohomology.cohomologyRingMap_id]; rfl
  -- Map `CohomologyRing (T_2 × T_{N-2})` back to `PolyExtAlg (ZMod 2) N`
  -- via `torE.symm ∘ (eSplitTor.symm)^*`:
  let toPoly : groupCohomology.CohomologyRing (ZMod 2) (CyclicTorus n 2 × CyclicTorus n (N - 2))
      →ₐ[ZMod 2] PolyExtAlg (ZMod 2) N :=
    torE.symm.toAlgHom.comp
      (groupCohomology.cohomologyRingMap (k := ZMod 2) eSplitTor.symm.toMonoidHom)
  have hf_eq_toPoly : f = toPoly (groupCohomologyKunnethMap (ZMod 2) (CyclicTorus n 2)
      (CyclicTorus n (N - 2))
      (TensorProduct.map
        (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 2)).toLinearMap
        LinearMap.id z)) := by
    rw [← hres_z]; dsimp only [toPoly, f]
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
      eSplitTor.symm.toMonoidHom), ← groupCohomology.cohomologyRingMap_comp]
    have hid : eSplitTor.toMonoidHom.comp eSplitTor.symm.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun t ↦ eSplitTor.apply_symm_apply t
    rw [hid, groupCohomology.cohomologyRingMap_id, AlgHom.id_apply]
  rw [hf_eq_toPoly]
  clear hz hres_z hf_eq_toPoly
  -- Define left/right inclusions of `PolyExtAlg` into `PolyExtAlg (ZMod 2) N`!
  let embL : Fin 2 ↪ Fin N :=
    ⟨fun a ↦ eSplitFin (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (eSplitFin.injective h)⟩
  let embR : Fin (N - 2) ↪ Fin N :=
    ⟨fun b ↦ eSplitFin (Sum.inr b), fun _ _ h ↦ Sum.inr.inj (eSplitFin.injective h)⟩
  let inclL : PolyExtAlg (ZMod 2) 2 →ₐ[ZMod 2] PolyExtAlg (ZMod 2) N :=
    PolyExtAlg.lift (PolyExtAlg.polyIncl.comp (MvPolynomial.rename embL))
      (fun a ↦ PolyExtAlg.yGen (embL a))
      (fun p a ↦ by
        rw [AlgHom.comp_apply]; exact (PolyExtAlg.mul_polyIncl (PolyExtAlg.yGen (embL a)) _).symm)
      (fun a ↦ PolyExtAlg.yGen_mul_self (embL a))
      (fun a b ↦ PolyExtAlg.yGen_mul_comm (embL a) (embL b))
  let inclR : PolyExtAlg (ZMod 2) (N - 2) →ₐ[ZMod 2] PolyExtAlg (ZMod 2) N :=
    PolyExtAlg.lift (PolyExtAlg.polyIncl.comp (MvPolynomial.rename embR))
      (fun b ↦ PolyExtAlg.yGen (embR b))
      (fun p b ↦ by
        rw [AlgHom.comp_apply]; exact (PolyExtAlg.mul_polyIncl (PolyExtAlg.yGen (embR b)) _).symm)
      (fun b ↦ PolyExtAlg.yGen_mul_self (embR b))
      (fun a b ↦ PolyExtAlg.yGen_mul_comm (embR a) (embR b))
  have hL_poly : ∀ p, inclL (PolyExtAlg.polyIncl p) =
      PolyExtAlg.polyIncl (MvPolynomial.rename embL p) := fun p ↦
    PolyExtAlg.lift_polyIncl _ _ _ _ _ p
  have hL_y : ∀ a, inclL (PolyExtAlg.yGen a) = PolyExtAlg.yGen (embL a) := fun a ↦
    PolyExtAlg.lift_yGen _ _ _ _ _ a
  have hR_poly : ∀ p, inclR (PolyExtAlg.polyIncl p) =
      PolyExtAlg.polyIncl (MvPolynomial.rename embR p) := fun p ↦
    PolyExtAlg.lift_polyIncl _ _ _ _ _ p
  have hR_y : ∀ b, inclR (PolyExtAlg.yGen b) = PolyExtAlg.yGen (embR b) := fun b ↦
    PolyExtAlg.lift_yGen _ _ _ _ _ b
  let tor2 := torusCohomologyRingEquiv 2 n 2 (two_dvd_dyadicOneOrder F hq4)
    (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let torR := torusCohomologyRingEquiv 2 n (N - 2) (two_dvd_dyadicOneOrder F hq4)
    (Or.inr (four_dvd_dyadicOneOrder F hq4))
  have hfst_L : ∀ x : PolyExtAlg (ZMod 2) 2,
      toPoly (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.fst (CyclicTorus n 2) (CyclicTorus n (N - 2))) (tor2 x)) = inclL x := by
    have hhom : (toPoly.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.fst (CyclicTorus n 2) (CyclicTorus n (N - 2))))).comp tor2.toAlgHom = inclL := by
      refine PolyExtAlg.algHom_ext (fun a ↦ ?_) (fun a ↦ ?_)
      · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tor2]
        rw [torusCohomologyRingEquiv_xGen, PolyExtAlg.xGen_eq_polyIncl, hL_poly,
          MvPolynomial.rename_X]
        dsimp only [toPoly]
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
            eSplitTor.symm.toMonoidHom), ← groupCohomology.cohomologyRingMap_comp,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ CyclicGrp n) a).comp
            ((MonoidHom.fst (CyclicTorus n 2) (CyclicTorus n (N - 2))).comp
              eSplitTor.symm.toMonoidHom) =
              Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embL a) := by
          ext t; rfl
        rw [hcomp, ← torusCohomologyRingEquiv_xGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) (embL a), torE.symm_apply_apply,
          PolyExtAlg.xGen_eq_polyIncl]
      · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, tor2]
        rw [torusCohomologyRingEquiv_yGen, hL_y]
        dsimp only [toPoly]
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
            eSplitTor.symm.toMonoidHom), ← groupCohomology.cohomologyRingMap_comp,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin 2 ↦ CyclicGrp n) a).comp
            ((MonoidHom.fst (CyclicTorus n 2) (CyclicTorus n (N - 2))).comp
              eSplitTor.symm.toMonoidHom) =
              Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embL a) := by
          ext t; rfl
        rw [hcomp, ← torusCohomologyRingEquiv_yGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) (embL a), torE.symm_apply_apply]
    exact fun x ↦ AlgHom.congr_fun hhom x
  have hsnd_R : ∀ y : PolyExtAlg (ZMod 2) (N - 2),
      toPoly (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.snd (CyclicTorus n 2) (CyclicTorus n (N - 2))) (torR y)) = inclR y := by
    have hhom : (toPoly.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (MonoidHom.snd (CyclicTorus n 2) (CyclicTorus n (N - 2))))).comp torR.toAlgHom = inclR := by
      refine PolyExtAlg.algHom_ext (fun b ↦ ?_) (fun b ↦ ?_)
      · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torR]
        rw [torusCohomologyRingEquiv_xGen, PolyExtAlg.xGen_eq_polyIncl, hR_poly,
          MvPolynomial.rename_X]
        dsimp only [toPoly]
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
            eSplitTor.symm.toMonoidHom), ← groupCohomology.cohomologyRingMap_comp,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (N - 2) ↦ CyclicGrp n) b).comp
            ((MonoidHom.snd (CyclicTorus n 2) (CyclicTorus n (N - 2))).comp
              eSplitTor.symm.toMonoidHom) =
              Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embR b) := by
          ext t; rfl
        rw [hcomp, ← torusCohomologyRingEquiv_xGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) (embR b), torE.symm_apply_apply,
          PolyExtAlg.xGen_eq_polyIncl]
      · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torR]
        rw [torusCohomologyRingEquiv_yGen, hR_y]
        dsimp only [toPoly]
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
          ← AlgHom.comp_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
            eSplitTor.symm.toMonoidHom), ← groupCohomology.cohomologyRingMap_comp,
          ← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin (N - 2) ↦ CyclicGrp n) b).comp
            ((MonoidHom.snd (CyclicTorus n 2) (CyclicTorus n (N - 2))).comp
              eSplitTor.symm.toMonoidHom) =
              Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) (embR b) := by
          ext t; rfl
        rw [hcomp, ← torusCohomologyRingEquiv_yGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) (embR b), torE.symm_apply_apply]
    exact fun y ↦ AlgHom.congr_fun hhom y
  -- Induct on the tensor `z`!
  induction z using TensorProduct.inductionOn with
  | tmul α β =>
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      groupCohomologyKunnethMap_tmul, map_mul]
    let f₁ := tor2.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) α)
    let f₂ := torR.symm β
    rw [← tor2.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 2) α), ← torR.apply_symm_apply β, hfst_L f₁, hsnd_R f₂]
    -- Expand `inclL f₁ * inclR f₂` in `PolyExtAlg.single`:
    have hincl_yMon : ∀ {k : ℕ} (emb : Fin k ↪ Fin N)
        (incl : PolyExtAlg (ZMod 2) k →ₐ[ZMod 2] PolyExtAlg (ZMod 2) N)
        (_hy : ∀ a, incl (PolyExtAlg.yGen a) = PolyExtAlg.yGen (emb a))
        (_hmono : StrictMono emb) (S : Finset (Fin k)),
        incl (PolyExtAlg.yMonom S) = PolyExtAlg.yMonom (S.map emb) := fun emb incl hy hmono S ↦ by
      rw [PolyExtAlg.yMonom_eq_list_prod, PolyExtAlg.yMonom_eq_list_prod, map_list_prod,
        List.map_map]
      have hperm : ((S.map emb).sort (· ≤ ·)).Perm ((S.sort (· ≤ ·)).map emb) :=
        (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
          ((Finset.sort_nodup S _).map emb.injective)).mpr fun x ↦ by
          simp [Finset.mem_sort, Finset.mem_map]
      have hsort : (S.map emb).sort (· ≤ ·) = (S.sort (· ≤ ·)).map emb :=
        hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (Finset.pairwise_sort _ _)
          ((Finset.pairwise_sort S (· ≤ ·)).map emb fun _ _ h ↦ hmono.monotone h)
      rw [hsort, List.map_map]; congr 1; refine List.map_congr_left fun a _ ↦ hy a
    have hL_val : ∀ a : Fin 2, (embL a).val = a.val := fun a ↦ by
      change (splitFinEquiv h2N (Sum.inl a)).val = a.val
      rw [splitFinEquiv_inl]
    have hR_val : ∀ b : Fin (N - 2), (embR b).val = 2 + b.val := fun b ↦ by
      change (splitFinEquiv h2N (Sum.inr b)).val = 2 + b.val
      rw [splitFinEquiv_inr]
    have hL_mono : StrictMono embL := fun a b hab ↦ by
      change (embL a).val < (embL b).val; rw [hL_val, hL_val]; exact hab
    have hR_mono : StrictMono embR := fun a b hab ↦ by
      change (embR a).val < (embR b).val; rw [hR_val, hR_val]; omega
    have hdisj : ∀ (S₁ : Finset (Fin 2)) (S₂ : Finset (Fin (N - 2))),
        Disjoint (S₁.map embL) (S₂.map embR) := fun S₁ S₂ ↦
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨b, _, hEq⟩
        have hv := congrArg Fin.val hEq
        rw [hR_val, hL_val] at hv
        have := a.isLt; omega
    rw [PolyExtAlg.eq_sum_single f₁, PolyExtAlg.eq_sum_single f₂, map_sum, map_sum,
      Finset.sum_mul, PolyExtAlg.sum_coeff, map_sum]
    refine Finset.sum_eq_zero fun S₁ _ ↦ ?_
    rw [Finset.mul_sum, PolyExtAlg.sum_coeff, map_sum]
    refine Finset.sum_eq_zero fun S₂ _ ↦ ?_
    rw [PolyExtAlg.single_eq_polyIncl_mul S₁, PolyExtAlg.single_eq_polyIncl_mul S₂,
      ← PolyExtAlg.yMonom_eq_single, ← PolyExtAlg.yMonom_eq_single, map_mul, map_mul]
    rw [hL_poly, hR_poly, hincl_yMon embL inclL hL_y hL_mono S₁,
      hincl_yMon embR inclR hR_y hR_mono S₂]
    have hmul_eq : (PolyExtAlg.polyIncl (MvPolynomial.rename embL (f₁.coeff S₁)) *
          PolyExtAlg.yMonom (S₁.map embL)) *
        (PolyExtAlg.polyIncl (MvPolynomial.rename embR (f₂.coeff S₂)) *
          PolyExtAlg.yMonom (S₂.map embR)) =
        PolyExtAlg.single (S₁.map embL ∪ S₂.map embR)
          (MvPolynomial.rename embL (f₁.coeff S₁) * MvPolynomial.rename embR (f₂.coeff S₂)) := by
      have hmid : PolyExtAlg.yMonom (S₁.map embL) *
          PolyExtAlg.polyIncl (MvPolynomial.rename embR (f₂.coeff S₂)) =
          PolyExtAlg.polyIncl (MvPolynomial.rename embR (f₂.coeff S₂)) *
          PolyExtAlg.yMonom (S₁.map embL) := PolyExtAlg.mul_polyIncl _ _
      have hy_union : (PolyExtAlg.yMonom (S₁.map embL) : PolyExtAlg (ZMod 2) N) *
          PolyExtAlg.yMonom (S₂.map embR) = PolyExtAlg.yMonom (S₁.map embL ∪ S₂.map embR) := by
        rw [PolyExtAlg.yMonom_eq_single, PolyExtAlg.yMonom_eq_single,
          PolyExtAlg.single_mul_single, ite_eq_left (hdisj S₁ S₂), mul_one,
          PolyExtAlg.yMonom_eq_single]
        have hsign : ((finExtSign (S₁.map embL) (S₂.map embR) : ℤ) :
            MvPolynomial (Fin N) (ZMod 2)) = 1 := by
          rcases Int.units_eq_one_or (finExtSign (S₁.map embL) (S₂.map embR)) with
            h | h
          · rw [h]; simp
          · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
              ← map_one MvPolynomial.C, ← map_neg MvPolynomial.C, show (-1 : ZMod 2) = 1 from rfl]
        rw [hsign, one_mul]
      calc (PolyExtAlg.polyIncl (MvPolynomial.rename embL (f₁.coeff S₁)) *
              PolyExtAlg.yMonom (S₁.map embL)) *
            (PolyExtAlg.polyIncl (MvPolynomial.rename embR (f₂.coeff S₂)) *
              PolyExtAlg.yMonom (S₂.map embR))
          = (PolyExtAlg.polyIncl (MvPolynomial.rename embL (f₁.coeff S₁)) *
              PolyExtAlg.polyIncl (MvPolynomial.rename embR (f₂.coeff S₂))) *
            (PolyExtAlg.yMonom (S₁.map embL) * PolyExtAlg.yMonom (S₂.map embR)) := by
              rw [mul_assoc, ← mul_assoc (PolyExtAlg.yMonom (S₁.map embL)), hmid]
              simp only [mul_assoc]
        _ = PolyExtAlg.single (S₁.map embL ∪ S₂.map embR)
              (MvPolynomial.rename embL (f₁.coeff S₁) *
                MvPolynomial.rename embR (f₂.coeff S₂)) := by
              rw [← map_mul, hy_union, PolyExtAlg.yMonom_eq_single,
                ← PolyExtAlg.single_eq_polyIncl_mul]
    rw [hmul_eq, PolyExtAlg.single_coeff]
    by_cases hJeq : J = S₁.map embL ∪ S₂.map embR
    · rw [ite_eq_left hJeq, map_mul]
      have hS1_0 : (0 : Fin 2) ∈ S₁ := by
        rw [hJeq] at h0J
        rcases Finset.mem_union.mp h0J with hL | hR
        · rcases Finset.mem_map.mp hL with ⟨a, ha, ha0⟩
          have hv := congrArg Fin.val ha0; rw [hL_val] at hv
          have : a = 0 := Fin.ext hv
          rwa [← this]
        · rcases Finset.mem_map.mp hR with ⟨b, _, hb0⟩
          have hv := congrArg Fin.val hb0; rw [hR_val] at hv; dsimp only at hv; omega
      have hS1_1 : (1 : Fin 2) ∈ S₁ := by
        rw [hJeq] at h1J
        rcases Finset.mem_union.mp h1J with hL | hR
        · rcases Finset.mem_map.mp hL with ⟨a, ha, ha1⟩
          have hv := congrArg Fin.val ha1; rw [hL_val] at hv
          have : a = 1 := Fin.ext hv
          rwa [← this]
        · rcases Finset.mem_map.mp hR with ⟨b, _, hb1⟩
          have hv := congrArg Fin.val hb1; rw [hR_val] at hv; dsimp only at hv; omega
      have hev_L : evalPairEq (⟨0, by omega⟩ : Fin N) ⟨1, by omega⟩
          (MvPolynomial.rename embL (f₁.coeff S₁)) =
          MvPolynomial.rename embL (evalPairEq (0 : Fin 2) 1 (f₁.coeff S₁)) := by
        rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
        refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun a ↦ ?_) _
        fin_cases a
        · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evalPairEq_X]
          have h01 : embL ⟨0, by decide⟩ ≠ ⟨1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; rw [hL_val] at this; dsimp only at this; omega
          rw [ite_eq_right h01, ite_eq_right (by decide : (⟨0, by decide⟩ : Fin 2) ≠ 1),
            MvPolynomial.rename_X]
        · simp only [AlgHom.comp_apply, MvPolynomial.rename_X, evalPairEq_X]
          have h0 : embL (0 : Fin 2) = ⟨0, by omega⟩ := Fin.ext (hL_val 0)
          have h1 : embL (1 : Fin 2) = ⟨1, by omega⟩ := Fin.ext (hL_val 1)
          simp [h1, h0]
      rw [hev_L,
        (show DiagVanishing f₁ from diagVanishing_res_dyadicOneTorus_two F hq4 α) S₁ 0 hS1_0 1
          hS1_1 (by decide),
        map_zero, zero_mul]
    · rw [ite_eq_right hJeq, map_zero]
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, PolyExtAlg.add_coeff, h₁, h₂, add_zero]

end DyadicOneDiagVanishing

/-! ### 3. All-Rank and Stable Mod-`2` Cohomology Isomorphisms (`4 ∣ q - 1`) -/

section DyadicOneMain

variable (F : Type) [Field F] [Fintype F]

/-- All-rank `ZMod 2`-algebra homomorphism
`PolyExtAlg (ZMod 2) N →ₐ[ZMod 2] CohomologyRing (ZMod 2) (GL (Fin N) F)` when `4 ∣ |F| - 1`,
sending `xGen j ↦ dyadicOneCGen F hq4 N j` and `yGen j ↦ dyadicOneEGen F hq4 N j`. -/
def dyadicOneCohomRingHom (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    PolyExtAlg (ZMod 2) N →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let hdet : Function.Injective
      (torE.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (dyadicOneTorusHom F hq4 N))) :=
    torE.symm.injective.comp (dyadicOneTorus_detection F hq4 N)
  let cCenter : Fin N → Subalgebra.center (ZMod 2)
      (groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F)) :=
    fun j ↦ ⟨dyadicOneCGen F hq4 N j, Subalgebra.mem_center_iff.mpr fun z ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 N) (dyadicOneCGen F hq4 N j)) =
          solomonHom (ZMod 2) N (PolyExtAlg.xGen j) from dyadicOneCGen_res_torus F hq4 N j]
      have hsol_x : solomonHom (ZMod 2) N (PolyExtAlg.xGen j) =
          PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)) := by
        rw [solomonHom_apply, PolyExtAlg.xGen_eq_polyIncl]
        have h1 : PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) N)
            (PolyExtAlg.polyIncl (MvPolynomial.X j)) =
            PolyExtAlg.polyIncl (MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1)) := by
          apply PolyExtAlg.ext; intro I
          rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
          split_ifs
          · exact esymmPolyHom_X (ZMod 2) N j
          · exact map_zero _
        rw [h1, PolyExtAlg.extMap_polyIncl]
      rw [hsol_x, PolyExtAlg.mul_polyIncl]⟩
  let polyHom : MvPolynomial (Fin N) (ZMod 2) →ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
    (Subalgebra.val _).comp (MvPolynomial.aeval cCenter)
  PolyExtAlg.lift polyHom (dyadicOneEGen F hq4 N)
    (fun p j ↦ hdet <| by
      have hcomm_p : ∀ q : MvPolynomial (Fin N) (ZMod 2),
          torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
            (polyHom q)) = solomonHom (ZMod 2) N (PolyExtAlg.polyIncl q) := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C c =>
          change torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
            (dyadicOneTorusHom F hq4 N) (polyHom (algebraMap (ZMod 2) _ c))) = _
          rw [AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes, MvPolynomial.C_eq_algebraMap,
            AlgHom.commutes, AlgHom.commutes]
        | add q₁ q₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X q₁ a hq =>
          rw [map_mul, map_mul, map_mul, hq]
          have hXa : polyHom (MvPolynomial.X a) = dyadicOneCGen F hq4 N a := by
            dsimp only [polyHom, AlgHom.comp_apply]
            rw [MvPolynomial.aeval_X]
            rfl
          rw [hXa, show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
              (dyadicOneTorusHom F hq4 N) (dyadicOneCGen F hq4 N a)) =
              solomonHom (ZMod 2) N (PolyExtAlg.xGen a) from dyadicOneCGen_res_torus F hq4 N a,
            ← map_mul, PolyExtAlg.xGen_eq_polyIncl, ← map_mul]
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul]
      rw [hcomm_p p, show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 N) (dyadicOneEGen F hq4 N j)) =
          solomonHom (ZMod 2) N (PolyExtAlg.yGen j) from dyadicOneEGen_res_torus F hq4 N j,
        ← map_mul, ← map_mul, PolyExtAlg.mul_polyIncl])
    (fun j ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, map_zero]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 N) (dyadicOneEGen F hq4 N j)) =
          solomonHom (ZMod 2) N (PolyExtAlg.yGen j) from dyadicOneEGen_res_torus F hq4 N j,
        ← map_mul, PolyExtAlg.yGen_mul_self, map_zero])
    (fun i j ↦ hdet <| by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, map_neg]
      rw [show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 N) (dyadicOneEGen F hq4 N i)) =
          solomonHom (ZMod 2) N (PolyExtAlg.yGen i) from dyadicOneEGen_res_torus F hq4 N i,
        show torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
          (dyadicOneTorusHom F hq4 N) (dyadicOneEGen F hq4 N j)) =
          solomonHom (ZMod 2) N (PolyExtAlg.yGen j) from dyadicOneEGen_res_torus F hq4 N j,
        ← map_mul, ← map_mul, PolyExtAlg.yGen_mul_comm, map_neg])

theorem dyadicOneCohomRingHom_xGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    dyadicOneCohomRingHom F hq4 N (PolyExtAlg.xGen j) = dyadicOneCGen F hq4 N j := by
  unfold dyadicOneCohomRingHom
  rw [PolyExtAlg.xGen_eq_polyIncl, PolyExtAlg.lift_polyIncl, AlgHom.comp_apply,
    MvPolynomial.aeval_X]
  rfl

theorem dyadicOneCohomRingHom_yGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    dyadicOneCohomRingHom F hq4 N (PolyExtAlg.yGen j) = dyadicOneEGen F hq4 N j :=
  PolyExtAlg.lift_yGen _ _ _ _ _ j

theorem dyadicOneCohomRingHom_res_torus (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
      (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
    (torE.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 N))).comp (dyadicOneCohomRingHom F hq4 N) =
      solomonHom (ZMod 2) N := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, dyadicOneCohomRingHom_xGen]
    exact dyadicOneCGen_res_torus F hq4 N j
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, dyadicOneCohomRingHom_yGen]
    exact dyadicOneEGen_res_torus F hq4 N j

/-- **Quillen (1972) Theorem 4 — All-Rank Mod-`2` Cohomology of `GL_N(𝔽_q)` (`q ≡ 1 mod 4`)**:
for EVERY finite field `F` with `4 ∣ |F| - 1` and EVERY rank `N : ℕ`,
`H^*(B GL_N(F); ZMod 2) ≃ₐ[ZMod 2] (ZMod 2)[c_1, …, c_N] ⊗ Λ(e_1, …, e_N)`. -/
def glCohomologyRingEquivDyadicOne (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    PolyExtAlg (ZMod 2) N ≃ₐ[ZMod 2]
      groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let torE := torusCohomologyRingEquiv 2 (dyadicOneOrder F) N
    (two_dvd_dyadicOneOrder F hq4) (Or.inr (four_dvd_dyadicOneOrder F hq4))
  refine AlgEquiv.ofBijective (dyadicOneCohomRingHom F hq4 N) ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have h1 := congrArg (fun z ↦ torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 N) z)) hEq
    have hcomp := dyadicOneCohomRingHom_res_torus F hq4 N
    have hx₁ := congrArg (fun φ ↦ φ x₁) hcomp
    have hx₂ := congrArg (fun φ ↦ φ x₂) hcomp
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hx₁ hx₂
    rw [hx₁, hx₂] at h1
    exact solomonHom_injective (ZMod 2) N h1
  · intro y
    have hmem : torE.symm (groupCohomology.cohomologyRingMap (k := ZMod 2)
        (dyadicOneTorusHom F hq4 N) y) ∈ Set.range (solomonHom (ZMod 2) N) :=
      (mem_range_solomonHom_iff _).mpr
        ⟨isPermInvariant_res_dyadicOneTorus F hq4 N y,
         diagVanishing_res_dyadicOneTorus F hq4 N y⟩
    rcases hmem with ⟨x, hx⟩
    refine ⟨x, dyadicOneTorus_detection F hq4 N (torE.symm.injective ?_)⟩
    have hcomp := congrArg (fun φ ↦ φ x) (dyadicOneCohomRingHom_res_torus F hq4 N)
    dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hcomp
    rw [hcomp, hx]

@[simp]
theorem glCohomologyRingEquivDyadicOne_xGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    glCohomologyRingEquivDyadicOne F hq4 N (PolyExtAlg.xGen j) = dyadicOneCGen F hq4 N j :=
  dyadicOneCohomRingHom_xGen F hq4 N j

@[simp]
theorem glCohomologyRingEquivDyadicOne_yGen (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) (j : Fin N) :
    glCohomologyRingEquivDyadicOne F hq4 N (PolyExtAlg.yGen j) = dyadicOneEGen F hq4 N j :=
  dyadicOneCohomRingHom_yGen F hq4 N j

private lemma polyExtTrunc_comp_solomonHom {N M : ℕ} (hNM : N ≤ M) :
    (polyExtTrunc (ZMod 2) hNM).comp (solomonHom (ZMod 2) M) =
      (solomonHom (ZMod 2) N).comp (polyExtTrunc (ZMod 2) hNM) := by
  have hev : ∀ (a : ℕ),
      MvPolynomial.aeval (fun i : Fin M ↦
        if hi : i.val < N then (MvPolynomial.X ⟨i.val, hi⟩ : MvPolynomial (Fin N) (ZMod 2)) else 0)
        (MvPolynomial.esymm (Fin M) (ZMod 2) a) =
        MvPolynomial.esymm (Fin N) (ZMod 2) a := fun a ↦ by
    unfold MvPolynomial.esymm; rw [map_sum]
    let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
    have hsub : ((Finset.univ : Finset (Fin N)).powersetCard a).map
        (Finset.mapEmbedding emb).toEmbedding ⊆ (Finset.univ : Finset (Fin M)).powersetCard a := by
      intro s hs; rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
      rw [Finset.mem_powersetCard] at ht ⊢
      exact ⟨Finset.subset_univ _, by
        rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
    rw [← Finset.sum_subset hsub, Finset.sum_map]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ by
        simp [emb, i.isLt]
    · intro s hs hnot
      rw [map_prod]
      have hex : ∃ i ∈ s, ¬ i.val < N := by
        by_contra hall; push Not at hall
        apply hnot; rw [Finset.mem_map]
        let t : Finset (Fin N) := s.attach.image fun i ↦ ⟨i.1.val, hall i.1 i.2⟩
        have ht_map : t.map emb = s := by
          ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, t, emb]
          constructor
          · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨⟨x, hx⟩, rfl⟩, Fin.ext rfl⟩
        exact ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [← Finset.card_map emb, ht_map, (Finset.mem_powersetCard.mp hs).2]⟩,
          by rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]; exact ht_map⟩
      rcases hex with ⟨i, hi, hge⟩
      exact Finset.prod_eq_zero hi (by rw [MvPolynomial.aeval_X, dite_eq_right hge])
  have hpderiv : ∀ (i : Fin M) (hi : i.val < N) (a : ℕ),
      MvPolynomial.aeval (fun k : Fin M ↦
        if hk : k.val < N then (MvPolynomial.X ⟨k.val, hk⟩ : MvPolynomial (Fin N) (ZMod 2)) else 0)
        (MvPolynomial.pderiv i (MvPolynomial.esymm (Fin M) (ZMod 2) (a + 1))) =
        MvPolynomial.pderiv ⟨i.val, hi⟩ (MvPolynomial.esymm (Fin N) (ZMod 2) (a + 1)) := by
    intro i hi a
    have hpd : ∀ (m : ℕ) (b : Fin m),
        MvPolynomial.pderiv b (MvPolynomial.esymm (Fin m) (ZMod 2) (a + 1)) =
          ∑ s ∈ (Finset.univ.erase b).powersetCard a, ∏ x ∈ s, MvPolynomial.X x := fun m b ↦ by
      unfold MvPolynomial.esymm; rw [map_sum]
      have hp : ∀ s : Finset (Fin m),
          MvPolynomial.pderiv b (∏ x ∈ s, (MvPolynomial.X x : MvPolynomial (Fin m) (ZMod 2))) =
            if b ∈ s then ∏ x ∈ s.erase b, MvPolynomial.X x else 0 := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x t hxt ih =>
          rw [Finset.prod_insert hxt, MvPolynomial.pderiv_mul, ih]
          by_cases hxb : x = b
          · subst hxb; simp [hxt, Finset.erase_insert hxt]
          · rw [MvPolynomial.pderiv_X_of_ne hxb, zero_mul, zero_add]
            by_cases hbt : b ∈ t
            · have hins : b ∈ insert x t := Finset.mem_insert_of_mem hbt
              have hxt' : x ∉ t.erase b := fun h ↦ hxt (Finset.mem_of_mem_erase h)
              simp only [hbt, hins, ↓reduceIte, Finset.erase_insert_of_ne hxb,
                Finset.prod_insert hxt']
            · have hins : b ∉ insert x t := by simp [Ne.symm hxb, hbt]
              simp [hbt, hins]
      rw [Finset.sum_congr rfl fun s _ ↦ hp s, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ s.erase b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_powersetCard] at hs
        rw [Finset.mem_powersetCard]
        exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ x⟩,
          by rw [Finset.card_erase_of_mem hs.2, hs.1.2]; omega⟩
      · intro s₁ hs₁ s₂ hs₂ hEq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, hEq]
      · intro t ht; rw [Finset.mem_powersetCard] at ht
        have hbt : b ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
        exact ⟨insert b t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hbt, ht.2]⟩,
          Finset.mem_insert_self b t⟩, Finset.erase_insert hbt⟩
    rw [hpd M i, hpd N ⟨i.val, hi⟩, map_sum]
    let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
    have hsub : ((Finset.univ.erase ⟨i.val, hi⟩).powersetCard a).map
        (Finset.mapEmbedding emb).toEmbedding ⊆ (Finset.univ.erase i).powersetCard a := by
      intro s hs; rcases Finset.mem_map.mp hs with ⟨t, ht, rfl⟩
      rw [Finset.mem_powersetCard] at ht ⊢
      refine ⟨fun x hx ↦ ?_, by
        rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.card_map, ht.2]⟩
      rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] at hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hne := (Finset.mem_erase.mp (ht.1 hy)).1
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)), Finset.mem_univ _⟩
    rw [← Finset.sum_subset hsub, Finset.sum_map]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun k _ ↦ by simp [emb, k.isLt]
    · intro s hs hnot; rw [map_prod]
      have hex : ∃ k ∈ s, ¬ k.val < N := by
        by_contra hall; push Not at hall
        apply hnot; rw [Finset.mem_map]
        let t : Finset (Fin N) := s.attach.image fun k ↦ ⟨k.1.val, hall k.1 k.2⟩
        have ht_map : t.map emb = s := by
          ext x; simp only [Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and, t, emb]
          constructor
          · rintro ⟨_, ⟨⟨y, hy⟩, rfl⟩, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x.val, hall x hx⟩, ⟨⟨x, hx⟩, rfl⟩, Fin.ext rfl⟩
        refine ⟨t, Finset.mem_powersetCard.mpr ⟨fun y hy ↦ ?_, by
          rw [← Finset.card_map emb, ht_map, (Finset.mem_powersetCard.mp hs).2]⟩,
          by rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]; exact ht_map⟩
        rcases Finset.mem_image.mp hy with ⟨⟨k, hk⟩, _, rfl⟩
        have hki := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs).1 hk)).1
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ hki (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)), Finset.mem_univ _⟩
      rcases hex with ⟨k, hk, hge⟩
      exact Finset.prod_eq_zero hk (by rw [MvPolynomial.aeval_X, dite_eq_right hge])
  have hpb_incl : ∀ (m : ℕ) (p : MvPolynomial (Fin m) (ZMod 2)),
      PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) m) (PolyExtAlg.polyIncl p) =
        PolyExtAlg.polyIncl (esymmPolyHom (ZMod 2) m p) := fun m p ↦ by
    apply PolyExtAlg.ext; intro I
    rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.polyIncl_coeff, PolyExtAlg.polyIncl_coeff]
    split_ifs <;> simp
  refine PolyExtAlg.algHom_ext (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, polyExtTrunc_xGen, solomonHom_apply,
      PolyExtAlg.xGen_eq_polyIncl, hpb_incl, esymmPolyHom_X, PolyExtAlg.extMap_polyIncl,
      polyExtTrunc_polyIncl, hev]
    by_cases hj : j.val < N
    · rw [dite_eq_left hj, solomonHom_apply, PolyExtAlg.xGen_eq_polyIncl,
        hpb_incl, esymmPolyHom_X, PolyExtAlg.extMap_polyIncl]
    · rw [dite_eq_right hj, map_zero]
      have h0 : MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1) = 0 := by
        unfold MvPolynomial.esymm
        rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega),
          Finset.sum_empty]
      rw [h0, map_zero]
  · simp only [AlgHom.comp_apply, solomonHom_apply]
    have hpb : ∀ (m : ℕ) (k : Fin m),
        PolyExtAlg.polyBaseMap (esymmPolyHom (ZMod 2) m) (PolyExtAlg.yGen k) =
          PolyExtAlg.yGen k := fun m k ↦ by
      apply PolyExtAlg.ext; intro I; rw [PolyExtAlg.polyBaseMap_coeff, PolyExtAlg.yGen_coeff]
      split_ifs <;> simp
    rw [hpb M j, PolyExtAlg.extMap_yGen, map_sum, polyExtTrunc_yGen]
    let emb : Fin N ↪ Fin M := Fin.castLEEmb hNM
    have hsub : (Finset.univ : Finset (Fin N)).map emb ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      by_cases hj : j.val < N
      · rw [dite_eq_left hj, hpb N ⟨j.val, hj⟩, PolyExtAlg.extMap_yGen]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, polyExtTrunc_polyIncl, polyExtTrunc_yGen,
          dite_eq_left (show (emb i).val < N from i.isLt),
          esymmJacobian_apply, esymmJacobian_apply]
        congr 1; exact congrArg PolyExtAlg.polyIncl (hpderiv (emb i) i.isLt j.val)
      · rw [dite_eq_right hj, map_zero, map_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_mul, polyExtTrunc_polyIncl]
        have h0 : MvPolynomial.esymm (Fin N) (ZMod 2) (j.val + 1) = 0 := by
          unfold MvPolynomial.esymm
          rw [Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; omega),
            Finset.sum_empty]
        rw [esymmJacobian_apply, hpderiv (emb i) i.isLt j.val, h0, map_zero, map_zero, zero_mul]
    · intro i _ hnot
      have hge : ¬ i.val < N := fun hlt ↦ hnot (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩,
        Finset.mem_univ _, Fin.ext rfl⟩)
      rw [map_mul, polyExtTrunc_yGen, dite_eq_right hge, mul_zero]

/-- **Rank Stabilization Compatibility (`4 ∣ q - 1`)**: `glStabHom^*` matches `polyExtTrunc` under
`glCohomologyRingEquivDyadicOne`. -/
theorem glCohomologyRingEquivDyadicOne_compat (hq4 : 4 ∣ Fintype.card F - 1)
    {N M : ℕ} (hNM : N ≤ M) (z : PolyExtAlg (ZMod 2) M) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F hNM)
        (glCohomologyRingEquivDyadicOne F hq4 M z) =
      glCohomologyRingEquivDyadicOne F hq4 N (polyExtTrunc (ZMod 2) hNM z) := by
  have : NeZero (dyadicOneOrder F) := dyadicOneOrder_neZero F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let n := dyadicOneOrder F
  let torEN := torusCohomologyRingEquiv 2 n N (two_dvd_dyadicOneOrder F hq4)
    (Or.inr (four_dvd_dyadicOneOrder F hq4))
  let torEM := torusCohomologyRingEquiv 2 n M (two_dvd_dyadicOneOrder F hq4)
    (Or.inr (four_dvd_dyadicOneOrder F hq4))
  apply dyadicOneTorus_detection F hq4 N
  apply torEN.symm.injective
  let padT : CyclicTorus n N →* CyclicTorus n M :=
    MonoidHom.pi fun i : Fin M ↦
      if hi : i.val < N then Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) ⟨i.val, hi⟩ else 1
  have hcomm_tor : (glStabHom F hNM).comp (dyadicOneTorusHom F hq4 N) =
      (dyadicOneTorusHom F hq4 M).comp padT := by
    ext t a b
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, glStabHom_apply_val,
      dyadicOneTorusHom_eq_glDiagUnits, dyadicOneTorusHom_eq_glDiagUnits,
      glDiagUnits_val, glDiagUnits_val]
    by_cases ha : a.val < N
    · rw [dite_eq_left ha]
      by_cases hb : b.val < N
      · rw [dite_eq_left hb]
        by_cases hab : a = b
        · subst hab; simp [padT, ha]
        · have hne : (⟨a.val, ha⟩ : Fin N) ≠ ⟨b.val, hb⟩ := fun h ↦
            hab (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          simp [hab, hne]
      · rw [dite_eq_right hb]
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        simp [hab]
    · rw [dite_eq_right ha]
      by_cases hab : a = b
      · subst hab; simp [padT, ha]
      · simp [hab]
  have hpad_trunc : (torEN.symm.toAlgHom.comp (groupCohomology.cohomologyRingMap (k := ZMod 2)
      padT)).comp torEM.toAlgHom = polyExtTrunc (ZMod 2) hNM := by
    refine PolyExtAlg.algHom_ext (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torEM]
      rw [torusCohomologyRingEquiv_xGen, polyExtTrunc_xGen, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      by_cases hi : i.val < N
      · rw [dite_eq_left hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp n) i).comp padT =
            Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) ⟨i.val, hi⟩ := by
          ext t; simp [padT, hi]
        rw [hcomp, ← torusCohomologyRingEquiv_xGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) ⟨i.val, hi⟩, torEN.symm_apply_apply]
      · rw [dite_eq_right hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp n) i).comp padT =
            (cyclicPowerHom n n 0 ⟨0, by simp⟩).comp 1 := by ext t; simp [padT, hi]
        rw [hcomp, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          cohomologyRingMap_cyclicPowerHom_X (s := 0) (by simp)]
        simp
    · dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, torEM]
      rw [torusCohomologyRingEquiv_yGen, polyExtTrunc_yGen, ← AlgHom.comp_apply,
        ← groupCohomology.cohomologyRingMap_comp]
      by_cases hi : i.val < N
      · rw [dite_eq_left hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp n) i).comp padT =
            Pi.evalMonoidHom (fun _ : Fin N ↦ CyclicGrp n) ⟨i.val, hi⟩ := by
          ext t; simp [padT, hi]
        rw [hcomp, ← torusCohomologyRingEquiv_yGen 2 n N (two_dvd_dyadicOneOrder F hq4)
          (Or.inr (four_dvd_dyadicOneOrder F hq4)) ⟨i.val, hi⟩, torEN.symm_apply_apply]
      · rw [dite_eq_right hi]
        have hcomp : (Pi.evalMonoidHom (fun _ : Fin M ↦ CyclicGrp n) i).comp padT =
            (cyclicPowerHom n n 0 ⟨0, by simp⟩).comp 1 := by ext t; simp [padT, hi]
        rw [hcomp, groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply,
          cohomologyRingMap_cyclicPowerHom_Y (h := ⟨0, by simp⟩)
            (two_dvd_dyadicOneOrder F hq4) (two_dvd_dyadicOneOrder F hq4)]
        simp
  rw [← AlgHom.comp_apply, ← groupCohomology.cohomologyRingMap_comp, hcomm_tor,
    groupCohomology.cohomologyRingMap_comp, AlgHom.comp_apply]
  have hM := congrArg (fun φ ↦ φ z) (dyadicOneCohomRingHom_res_torus F hq4 M)
  have hN := congrArg (fun φ ↦ φ (polyExtTrunc (ZMod 2) hNM z))
    (dyadicOneCohomRingHom_res_torus F hq4 N)
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hM hN
  change torEN.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) padT
      (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 M)
        (dyadicOneCohomRingHom F hq4 M z))) =
    torEN.symm (groupCohomology.cohomologyRingMap (k := ZMod 2) (dyadicOneTorusHom F hq4 N)
      (dyadicOneCohomRingHom F hq4 N (polyExtTrunc (ZMod 2) hNM z)))
  rw [hN, ← torEM.apply_symm_apply (groupCohomology.cohomologyRingMap (k := ZMod 2)
      (dyadicOneTorusHom F hq4 M) (dyadicOneCohomRingHom F hq4 M z)), hM]
  have hp := congrArg (fun φ ↦ φ (solomonHom (ZMod 2) M z)) hpad_trunc
  dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hp
  rw [hp, ← AlgHom.comp_apply, polyExtTrunc_comp_solomonHom hNM, AlgHom.comp_apply]

private lemma dyadicOne_not_dvd (hq4 : 4 ∣ Fintype.card F - 1) : ¬ 2 ∣ Fintype.card F :=
  fun h2q ↦ by
    have h2sub : 2 ∣ Fintype.card F - 1 := dvd_trans (by decide : 2 ∣ 4) hq4
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    rcases h2q with ⟨a, _⟩; rcases h2sub with ⟨b, _⟩; omega

private lemma dyadicOne_adamsMulOrder_eq_one (hq4 : 4 ∣ Fintype.card F - 1) :
    LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 (dyadicOne_not_dvd F hq4) = 1 :=
  LangFrobeniusCohomology.adamsMulOrder_eq_one_of_dvd_sub_one Fintype.one_lt_card
    (dvd_trans (by decide : 2 ∣ 4) hq4) (dyadicOne_not_dvd F hq4)

private def polyExtAlgCastEquiv {a b : ℕ} (h : a = b) :
    PolyExtAlg (ZMod 2) a ≃ₐ[ZMod 2] PolyExtAlg (ZMod 2) b := by
  subst h; exact AlgEquiv.refl

private def dyadicOneCastEquiv (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ) :
    PolyExtAlg (ZMod 2)
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 (dyadicOne_not_dvd F hq4))
      ≃ₐ[ZMod 2] groupCohomology.CohomologyRing (ZMod 2) (Matrix.GeneralLinearGroup (Fin N) F) :=
  (polyExtAlgCastEquiv (by rw [dyadicOne_adamsMulOrder_eq_one F hq4, Nat.div_one])).trans
    (glCohomologyRingEquivDyadicOne F hq4 N)

private lemma dyadicOneCastEquiv_compat (hq4 : 4 ∣ Fintype.card F - 1) {N M : ℕ} (hNM : N ≤ M)
    (z : PolyExtAlg (ZMod 2)
      (M / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 (dyadicOne_not_dvd F hq4))) :
    groupCohomology.cohomologyRingMap (k := ZMod 2) (glStabHom F hNM)
        (dyadicOneCastEquiv F hq4 M z) =
      dyadicOneCastEquiv F hq4 N (polyExtTrunc (ZMod 2) (Nat.div_le_div_right hNM) z) := by
  dsimp only [dyadicOneCastEquiv, AlgEquiv.trans_apply]
  rw [glCohomologyRingEquivDyadicOne_compat F hq4 hNM]
  congr 1
  have hcomm : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = b₁) (hb : a₂ = b₂) (h1 : a₁ ≤ a₂) (h2 : b₁ ≤ b₂)
      (w : PolyExtAlg (ZMod 2) a₂),
      polyExtTrunc (ZMod 2) h2 (polyExtAlgCastEquiv hb w) =
        polyExtAlgCastEquiv ha (polyExtTrunc (ZMod 2) h1 w) := by
    rintro _ _ _ _ rfl rfl _ _ w; rfl
  exact hcomm _ _ _ _ z

private lemma dyadicOneCastEquiv_xGen_deg (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4)))
    (d : ℕ) (hd : d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4) * (j.val + 1)) :
    (dyadicOneCastEquiv F hq4 N (PolyExtAlg.xGen j)) d = 0 := by
  dsimp only [dyadicOneCastEquiv, AlgEquiv.trans_apply]
  have hx : ∀ {a b : ℕ} (h : a = b) (i : Fin a),
      polyExtAlgCastEquiv h (PolyExtAlg.xGen i) = PolyExtAlg.xGen ⟨i.val, h ▸ i.isLt⟩ := by
    rintro _ _ rfl _; rfl
  have hr1 := dyadicOne_adamsMulOrder_eq_one F hq4
  have hjN : j.val < N := lt_of_lt_of_eq j.isLt (by rw [hr1, Nat.div_one])
  rw [hx, glCohomologyRingEquivDyadicOne_xGen]
  refine dyadicOneCGen_deg F hq4 N ⟨j.val, hjN⟩ d fun h ↦ hd ?_
  have h2 : 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4) = 2 := by
    rw [hr1]
  rw [h2]; exact h

private lemma dyadicOneCastEquiv_yGen_deg (hq4 : 4 ∣ Fintype.card F - 1) (N : ℕ)
    (j : Fin (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4)))
    (d : ℕ) (hd : d ≠ 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4) * (j.val + 1) - 1) :
    (dyadicOneCastEquiv F hq4 N (PolyExtAlg.yGen j)) d = 0 := by
  dsimp only [dyadicOneCastEquiv, AlgEquiv.trans_apply]
  have hy : ∀ {a b : ℕ} (h : a = b) (i : Fin a),
      polyExtAlgCastEquiv h (PolyExtAlg.yGen i) = PolyExtAlg.yGen ⟨i.val, h ▸ i.isLt⟩ := by
    rintro _ _ rfl _; rfl
  have hr1 := dyadicOne_adamsMulOrder_eq_one F hq4
  have hjN : j.val < N := lt_of_lt_of_eq j.isLt (by rw [hr1, Nat.div_one])
  rw [hy, glCohomologyRingEquivDyadicOne_yGen]
  refine dyadicOneEGen_deg F hq4 N ⟨j.val, hjN⟩ d fun h ↦ hd ?_
  have h2 : 2 * LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2
      (dyadicOne_not_dvd F hq4) = 2 := by
    rw [hr1]
  rw [h2]; dsimp only at h; omega

/-- **Quillen (1972) Theorem 4 — Stable Mod-`2` Cohomology of `GL(𝔽_q)` (`q ≡ 1 mod 4`)**:
degree-preserving `ZMod 2`-algebra isomorphism
`StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] (isDGAlgebra_langFrobDiff (ZMod 2) q).Cohomology`. -/
def stableGLCohomologyEquivDyadicOne (hq4 : 4 ∣ Fintype.card F - 1) :
    StableGLCohomologyRing F 2 ≃ₐ[ZMod 2]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).Cohomology :=
  stableGLCohomologyEquivLangFrob F 2 (dyadicOne_not_dvd F hq4)
    (dyadicOneCastEquiv F hq4)
    (fun h z ↦ dyadicOneCastEquiv_compat F hq4 h z)
    (fun N j d hd ↦ dyadicOneCastEquiv_xGen_deg F hq4 N j d hd)
    (fun N j d hd ↦ dyadicOneCastEquiv_yGen_deg F hq4 N j d hd)

/-- **Tensor Presentation of Stable Mod-`2` Cohomology of `GL(𝔽_q)` (`q ≡ 1 mod 4`)**:
directly interoperable with `LangFrobeniusCohomology.langFrobCohomologyEquivTensorModTwo`:
`StableGLCohomologyRing F 2 ≃ₐ[ZMod 2] (ZMod 2)[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)`. -/
@[expose] def stableGLCohomologyEquivDyadicOneTensor (hq4 : 4 ∣ Fintype.card F - 1) :
    StableGLCohomologyRing F 2 ≃ₐ[ZMod 2]
      MvPolynomial ℕ+ (ZMod 2) ⊗[ZMod 2] ExteriorAlgebra (ZMod 2) (ℕ+ →₀ ZMod 2) :=
  have h3 : 3 ≤ Fintype.card F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    rcases hq4 with ⟨k, hk⟩; omega
  have hodd : Odd (Fintype.card F) := by
    have _h1 : 1 < Fintype.card F := Fintype.one_lt_card
    rcases hq4 with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
  (stableGLCohomologyEquivDyadicOne F hq4).trans
    (LangFrobeniusCohomology.langFrobCohomologyEquivTensorModTwo h3 hodd)

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivDyadicOne`**:
evaluating the inverse isomorphism at `c` and projecting to rank `N` applies
`glCohomologyRingEquivDyadicOne N` to `survToPolyExt (langFrobCohomologyEquivSurv c)`. -/
theorem stableGLProj_stableGLCohomologyEquivDyadicOne_symm (hq4 : 4 ∣ Fintype.card F - 1)
    (hndvd : ¬ 2 ∣ Fintype.card F) (N : ℕ)
    (c : (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).Cohomology) :
    stableGLProj F 2 N ((stableGLCohomologyEquivDyadicOne F hq4).symm c) =
      glCohomologyRingEquivDyadicOne F hq4 N
        (cast (congrArg (fun m ↦ PolyExtAlg (ZMod 2) m)
          (show N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 hndvd = N by
            rw [LangFrobeniusCohomology.adamsMulOrder_eq_one_of_dvd_sub_one Fintype.one_lt_card
              (dvd_trans (by decide : 2 ∣ 4) hq4) hndvd, Nat.div_one]))
          (survToPolyExt (ZMod 2)
            (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 hndvd)
            (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) 2 hndvd)
            (LangFrobeniusCohomology.one_le_adamsMulOrder (Fintype.card F) 2 hndvd)
            (LangFrobeniusCohomology.langFrobCohomologyEquivSurv Fintype.one_lt_card
              hndvd c))) := by
  have hcast_eq : ∀ {a b : ℕ} (h : a = b) (u : PolyExtAlg (ZMod 2) a),
      polyExtAlgCastEquiv h u = cast (congrArg (fun m ↦ PolyExtAlg (ZMod 2) m) h) u := by
    rintro _ _ rfl _; rfl
  rw [stableGLCohomologyEquivDyadicOne, stableGLProj_stableGLCohomologyEquivLangFrob_symm]
  dsimp only [dyadicOneCastEquiv, AlgEquiv.trans_apply]
  congr 1
  exact hcast_eq _ _

/-- **Exact Grading Preservation of `stableGLCohomologyEquivDyadicOne`**:
for every degree `d : ℕ`, `x ∈ stableGLGrading F 2 d` if and only if its image lies in
`(isDGAlgebra_langFrobDiff (ZMod 2) |F|).cohomologyGrading d`. -/
theorem stableGLCohomologyEquivDyadicOne_mem_grading (hq4 : 4 ∣ Fintype.card F - 1)
    (d : ℕ) (x : StableGLCohomologyRing F 2) :
    x ∈ stableGLGrading F 2 d ↔
      stableGLCohomologyEquivDyadicOne F hq4 x ∈
        (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).cohomologyGrading
          (d : ℤ) :=
  stableGLCohomologyEquivLangFrob_mem_grading F 2 _ _ _ _ _ d x

/-- **Degree-`d` Linear Equivalence for Stable Dyadic `q ≡ 1 (mod 4)` Cohomology**:
restricts `stableGLCohomologyEquivDyadicOne` to
`stableGLGrading F 2 d ≃ₗ[ZMod 2] cohomologyGrading d`. -/
def stableGLCohomologyGradingEquivDyadicOne (hq4 : 4 ∣ Fintype.card F - 1) (d : ℕ) :
    stableGLGrading F 2 d ≃ₗ[ZMod 2]
      (LangFrobE2Alg.isDGAlgebra_langFrobDiff (ZMod 2) (Fintype.card F)).cohomologyGrading
        (d : ℤ) :=
  let e := stableGLCohomologyEquivDyadicOne F hq4
  let hmem := stableGLCohomologyEquivDyadicOne_mem_grading F hq4 d
  { toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, (hmem (e.symm y.1)).mpr (by
      rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
    map_add' := fun a b ↦ Subtype.ext (e.map_add' a.1 b.1)
    map_smul' := fun c a ↦ Subtype.ext (e.toLinearEquiv.map_smul' c a.1)
    left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }

@[simp]
theorem stableGLCohomologyGradingEquivDyadicOne_apply (hq4 : 4 ∣ Fintype.card F - 1)
    (d : ℕ) (x : stableGLGrading F 2 d) :
    (stableGLCohomologyGradingEquivDyadicOne F hq4 d x).1 =
      stableGLCohomologyEquivDyadicOne F hq4 x.1 := by
  rfl

/-- **Rank-`N` Projection Compatibility of `stableGLCohomologyEquivDyadicOneTensor`**:
factors the inverse tensor isomorphism through `stableGLCohomologyEquivDyadicOne.symm` and
`langFrobCohomologyEquivTensorModTwo.symm`. -/
theorem stableGLProj_stableGLCohomologyEquivDyadicOneTensor_symm (hq4 : 4 ∣ Fintype.card F - 1)
    (h3 : 3 ≤ Fintype.card F) (hodd : Odd (Fintype.card F)) (N : ℕ)
    (t : MvPolynomial ℕ+ (ZMod 2) ⊗[ZMod 2] ExteriorAlgebra (ZMod 2) (ℕ+ →₀ ZMod 2)) :
    stableGLProj F 2 N ((stableGLCohomologyEquivDyadicOneTensor F hq4).symm t) =
      stableGLProj F 2 N ((stableGLCohomologyEquivDyadicOne F hq4).symm
        ((LangFrobeniusCohomology.langFrobCohomologyEquivTensorModTwo h3 hodd).symm t)) := by
  rfl

end DyadicOneMain

end PaperLib.Algebra.KTheory.QuillenFiniteField
