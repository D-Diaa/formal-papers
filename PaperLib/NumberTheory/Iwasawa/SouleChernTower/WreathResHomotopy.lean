/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Contracting Homotopy, Projective Resolution `wreathResolution`, and Base/Functorial Maps

Constructs the unsheared `k`-linear contracting homotopy `s_V + s_H` proving
`wreathAugToSingle₀_quasiIso`, packages the projective resolution `wreathResolution k H p` of
`Rep.trivial k (WreathCyc H p) k`, and constructs the base inclusion chain map `baseToWreath` and
base-group functoriality chain map `wreathResMap`.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory Rep groupCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathCubeDiagonal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorBar
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathTensorHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResComplex
namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
section WreathHomotopy
variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ) [NeZero p]
private def unshearedHomotopyV (d : ℕ) :
    (UnshearedIdx H p d →₀ k) →ₗ[k] (UnshearedIdx H p (d + 1) →₀ k) :=
  Finsupp.lsum k fun ⟨r, c, g, y⟩ ↦
    LinearMap.toSpanSingleton k _ <|
      (-1 : k) ^ r.val •
        (Finsupp.lsum k fun z : TensorBarIdx H p (d - r.val + 1) ↦
          (Finsupp.lsum k fun h : Fin p → H ↦
            LinearMap.toSpanSingleton k _
              (Finsupp.single ⟨r.castSucc, c, h,
                ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ r.2)).symm,
                  z.tuple⟩⟩ 1)) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (tensorBarHomotopy k H p (d - r.val) (Finsupp.single y (MonoidAlgebra.single g 1)))

/-- Unsheared horizontal contracting homotopy `s_H` along `W_•` at `m = 0` (`r = Fin.last d`)
(`\label{def:sct-wrc-homotopy}`). -/
private def unshearedHomotopyH (d : ℕ) :
    (UnshearedIdx H p d →₀ k) →ₗ[k] (UnshearedIdx H p (d + 1) →₀ k) :=
  Finsupp.lsum k fun ⟨r, c, _, _⟩ ↦
    if r = Fin.last d then
      LinearMap.toSpanSingleton k _ <|
        if Even d then
          ∑ l ∈ Finset.range (Multiplicative.toAdd c).val,
            Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ l, 1,
              ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
                (emptyTensorBar H p).tuple⟩⟩ 1
        else if (Multiplicative.toAdd c).val + 1 = p then
          Finsupp.single ⟨Fin.last (d + 1), 1, 1,
            ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg], (emptyTensorBar H p).tuple⟩⟩ 1
        else 0
    else 0

private lemma unshearedHomotopy_zero (u : UnshearedIdx H p 0 →₀ k) :
    (unshearedDiffH k H p 0 + unshearedDiffV k H p 0)
      ((unshearedHomotopyV k H p 0 + unshearedHomotopyH k H p 0) u) =
      u - ((Finsupp.lsum k fun _ : UnshearedIdx H p 0 ↦ (LinearMap.id : k →ₗ[k] k)) u) •
        Finsupp.single ⟨0, 1, 1, emptyTensorBar H p⟩ 1 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]; abel
  | single idx a =>
    rcases idx with ⟨r, c, g, y⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    obtain rfl : y = emptyTensorBar H p := eq_emptyTensorBar y
    have hsmul : Finsupp.single (⟨0, c, g, emptyTensorBar H p⟩ : UnshearedIdx H p 0) a =
        a • Finsupp.single ⟨0, c, g, emptyTensorBar H p⟩ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul, smul_assoc, ← smul_sub]
    congr 1
    simp only [LinearMap.add_apply, map_add, unshearedHomotopyV, unshearedHomotopyH,
      Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, Fin.val_zero, pow_zero,
      Nat.sub_zero, Even.zero, ↓reduceIte]
    have hH_sV : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (0 + 1))).V,
        unshearedDiffH k H p 0
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(0 : Fin 1).castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) = 0 := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f =>
          rw [MonoidAlgebra.of_apply]
          simp only [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
            LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
            one_smul]
          change unshearedDiffH k H p 0 (Finsupp.single ⟨0, c, f, _⟩ 1) = 0
          rw [unshearedDiffH_single, Fin.cases_zero, smul_zero]
        | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
        | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
    have hV_sV : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (0 + 1))).V,
        unshearedDiffV k H p 0
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(0 : Fin 1).castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
        (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
          LinearMap.toSpanSingleton k _ (Finsupp.single ⟨0, c, h, z⟩ 1)) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          ((tensorBarDiff k H p 0).hom v) := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f =>
          rw [MonoidAlgebra.of_apply]
          simp only [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
            LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
            one_smul]
          simp only [unshearedDiffV_single,
            one_smul, Fin.lastCases_castSucc, Fin.val_zero, pow_zero]
        | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
        | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hb]
    have hV_sH : unshearedDiffV k H p 0
        (∑ l ∈ Finset.range (Multiplicative.toAdd c).val,
          Finsupp.single ⟨Fin.last 1, cycGen p ^ l, 1,
            ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
              (emptyTensorBar H p).tuple⟩⟩ 1) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ ↦ by
        rw [unshearedDiffV_single, Fin.lastCases_last, smul_zero]
    have hH_sH : unshearedDiffH k H p 0
        (∑ l ∈ Finset.range (Multiplicative.toAdd c).val,
          Finsupp.single ⟨Fin.last 1, cycGen p ^ l, 1,
            ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
              (emptyTensorBar H p).tuple⟩⟩ 1) =
        Finsupp.single ⟨0, c, 1, emptyTensorBar H p⟩ 1 -
          Finsupp.single ⟨0, 1, 1, emptyTensorBar H p⟩ 1 := by
      rw [map_sum]
      have hterm (l : ℕ) : unshearedDiffH k H p 0
          (Finsupp.single ⟨Fin.last 1, cycGen p ^ l, 1,
            ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
              (emptyTensorBar H p).tuple⟩⟩ 1) =
          Finsupp.single ⟨0, cycGen p ^ (l + 1), 1, emptyTensorBar H p⟩ 1 -
            Finsupp.single ⟨0, cycGen p ^ l, 1, emptyTensorBar H p⟩ 1 := by
        change unshearedDiffH k H p 0 (Finsupp.single ⟨(0 : Fin 1).succ, _, _, _⟩ 1) = _
        simp only [unshearedDiffH_single, one_smul,
          Fin.cases_succ, Fin.val_zero, zero_add, odd_one, ↓reduceIte, pow_succ]
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun l ↦
        Finsupp.single (⟨0, cycGen p ^ l, 1, emptyTensorBar H p⟩ : UnshearedIdx H p 0) (1 : k)),
        pow_zero]
      have hc : cycGen p ^ (Multiplicative.toAdd c).val = c := by
        apply Multiplicative.toAdd.injective
        rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
      rw [hc]
    have hzero_fin : (0 : Fin 1) = Fin.last 0 := rfl
    simp only [hzero_fin, ↓reduceIte, LinearMap.toSpanSingleton_apply, one_smul]
    rw [hH_sV, hV_sV, hV_sH, hH_sH, tensorBarHomotopy_zero, map_sub, map_smul]
    have haug : (tensorBarAug k H p).hom
        (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g 1)) = 1 := by
      have hs : Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g (1 : k)) =
          (free k (Fin p → H) (TensorBarIdx H p 0)).ρ g
            (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1)) := by
        simp [Rep.free, Representation.ofMulAction_single]
      rw [hs, Rep.hom_comm_apply]
      change (tensorBarAug k H p).hom _ = 1
      exact tensorBarAug_single_one k H p (emptyTensorBar H p)
    rw [haug, one_smul]
    simp only [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
      one_smul, LinearMap.id_apply]
    abel

private lemma unshearedHomotopy_succ_last (d : ℕ) (c : Cyc p) (g : Fin p → H)
    (y : TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val)) :
    (unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
  ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
    (Finsupp.single ⟨Fin.last (d + 1), c, g, y⟩ 1)) +
      (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
  ((unshearedDiffH k H p d + unshearedDiffV k H p d)
    (Finsupp.single ⟨Fin.last (d + 1), c, g, y⟩ 1)) =
      Finsupp.single ⟨Fin.last (d + 1), c, g, y⟩ 1 := by
  let y0 : TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val) :=
    ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg], (emptyTensorBar H p).tuple⟩
  have hsub : d + 1 - (Fin.last (d + 1)).val = 0 := by simp
  have hy_aux : ∀ (n : ℕ) (hn : n = 0) (z : TensorBarIdx H p n),
      z = ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg, hn],
        (emptyTensorBar H p).tuple⟩ := by
    rintro _ rfl z; exact eq_emptyTensorBar z
  have hy0 : y = y0 := hy_aux _ hsub y
  subst hy0
  have hV_y : unshearedDiffV k H p d (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1) = 0 := by
    rw [unshearedDiffV_single, Fin.lastCases_last, smul_zero]
  have hV_sH : unshearedDiffV k H p (d + 1) (unshearedHomotopyH k H p (d + 1)
      (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) = 0 := by
    simp only [unshearedHomotopyH, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      one_smul, ↓reduceIte]
    have hVl : ∀ (c' : Cyc p)
        (z' : TensorBarIdx H p (d + 2 - (Fin.last (d + 2)).val)),
        unshearedDiffV k H p (d + 1)
          (Finsupp.single ⟨Fin.last (d + 2), c', 1, z'⟩ 1) = 0 := fun c' z' ↦ by
      rw [unshearedDiffV_single, Fin.lastCases_last,
        smul_zero]
    split_ifs
    · rw [map_sum]; refine Finset.sum_eq_zero fun _ _ ↦ hVl _ _
    · exact hVl _ _
    · exact map_zero _
  -- `d_V s_V = id - (g ↦ 1)`
  have hV_sV : unshearedDiffV k H p (d + 1) (unshearedHomotopyV k H p (d + 1)
        (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) =
      Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1 -
        Finsupp.single ⟨Fin.last (d + 1), c, 1, y0⟩ 1 := by
    simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      one_smul, map_smul]
    have hpush : ∀ v :
        (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val + 1))).V,
        unshearedDiffV k H p (d + 1)
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(Fin.last (d + 1)).castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans
                (Nat.succ_sub (Nat.le_of_lt_succ (Fin.last (d + 1)).2)).symm,
                z.tuple⟩⟩ 1)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
        (-1 : k) ^ (Fin.last (d + 1)).val •
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _
              (Finsupp.single ⟨Fin.last (d + 1), c, h, z⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            ((tensorBarDiff k H p (d + 1 - (Fin.last (d + 1)).val)).hom v) := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f =>
          rw [MonoidAlgebra.of_apply]
          simp only [Finsupp.lsum_single, LinearMap.comp_apply,
            LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
          simp only [unshearedDiffV_single,
            one_smul, Fin.lastCases_castSucc]
        | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, smul_add]
        | smul _ _ hb =>
          rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hb, smul_comm]
    rw [hpush, smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]
    have hzero_gen : ∀ (n : ℕ) (hn : n = 0) (z : TensorBarIdx H p n),
        (tensorBarDiff k H p n).hom (tensorBarHomotopy k H p n
          (Finsupp.single z (MonoidAlgebra.single g 1))) =
        Finsupp.single z (MonoidAlgebra.single g 1) -
          Finsupp.single z (MonoidAlgebra.single 1 1) := by
      rintro _ rfl z
      obtain rfl : z = emptyTensorBar H p := eq_emptyTensorBar z
      rw [tensorBarHomotopy_zero]
      have haug : (tensorBarAug k H p).hom
          (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g 1)) = 1 := by
        have hs : Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single g (1 : k)) =
            (free k (Fin p → H) (TensorBarIdx H p 0)).ρ g
              (Finsupp.single (emptyTensorBar H p) (MonoidAlgebra.single 1 1)) := by
          simp [Rep.free, Representation.ofMulAction_single]
        rw [hs, Rep.hom_comm_apply]
        change (tensorBarAug k H p).hom _ = 1
        exact tensorBarAug_single_one k H p (emptyTensorBar H p)
      rw [haug, one_smul]
    rw [hzero_gen _ (by simp), map_sub]
    simp
  -- `d_H s_V + s_V d_H = 0`
  let y0_2 : TensorBarIdx H p (d + 2 - (Fin.last (d + 2)).val) :=
    ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg], (emptyTensorBar H p).tuple⟩
  have hH_sV : unshearedDiffH k H p (d + 1) (unshearedHomotopyV k H p (d + 1)
        (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) +
      unshearedHomotopyV k H p d (unshearedDiffH k H p d
        (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) = 0 := by
    have hfl : Fin.last (d + 1) = (Fin.last d).succ := rfl
    have hflc : (Fin.last (d + 1)).castSucc = (Fin.last d).castSucc.succ := rfl
    simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      one_smul, map_smul]
    have hpushH : ∀ v :
        (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val + 1))).V,
        unshearedDiffH k H p (d + 1)
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(Fin.last (d + 1)).castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans
                (Nat.succ_sub (Nat.le_of_lt_succ (Fin.last (d + 1)).2)).symm,
                z.tuple⟩⟩ 1)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
        if Odd ((Fin.last d).val + 1) then
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single
              ⟨(Fin.last d).castSucc, c * cycGen p, h,
              ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v -
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(Fin.last d).castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v
        else
          ∑ t : Cyc p, (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(Fin.last d).castSucc, c * t, h,
              ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => split_ifs <;> simp
      | add _ _ h₁ h₂ =>
        simp only [map_add, h₁, h₂]
        split_ifs
        · abel
        · rw [Finset.sum_add_distrib]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f =>
          rw [MonoidAlgebra.of_apply]
          simp only [Finsupp.lsum_single, LinearMap.comp_apply,
            LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
          change unshearedDiffH k H p (d + 1)
            (Finsupp.single ⟨(Fin.last d).castSucc.succ, c, f, _⟩ 1) = _
          simp only [unshearedDiffH_single,
            one_smul, Fin.cases_succ, Fin.val_castSucc]
        | add _ _ h₁ h₂ =>
          simp only [Finsupp.single_add, map_add, h₁, h₂]
          split_ifs
          · abel
          · rw [Finset.sum_add_distrib]
        | smul _ _ hb =>
          rw [← Finsupp.smul_single, map_smul, map_smul, hb]
          split_ifs
          · rw [map_smul, map_smul, smul_sub]
          · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
    rw [hpushH]
    change _ + unshearedHomotopyV k H p d (unshearedDiffH k H p d
      (Finsupp.single ⟨(Fin.last d).succ, c, g, y0⟩ 1)) = 0
    simp only [unshearedDiffH_single,
      one_smul, Fin.cases_succ]
    have hsign : (-1 : k) ^ (Fin.last (d + 1)).val = -((-1 : k) ^ (Fin.last d).val) := by
      rw [Fin.val_last, Fin.val_last, pow_succ, mul_neg_one]
    have hcast_l : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (h1 : n₁ + 1 = d + 1 - (Fin.last d).val)
        (z : TensorBarIdx H p n₁) (c' : Cyc p),
        (Finsupp.lsum k fun w : TensorBarIdx H p (n₁ + 1) ↦
          (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
            (Finsupp.single (⟨(Fin.last d).castSucc, c', h,
              ⟨w.deg, w.sum_deg.trans (by simp [h1]), w.tuple⟩⟩ :
              UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (tensorBarHomotopy k H p n₁ (Finsupp.single z (MonoidAlgebra.single g 1))) =
        (Finsupp.lsum k fun w : TensorBarIdx H p (n₂ + 1) ↦
          (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
            (Finsupp.single (⟨(Fin.last d).castSucc, c', h,
              ⟨w.deg, w.sum_deg.trans (by simp [← hn, h1]), w.tuple⟩⟩ :
              UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (tensorBarHomotopy k H p n₂
            (Finsupp.single ⟨z.deg, z.sum_deg.trans hn, z.tuple⟩
              (MonoidAlgebra.single g 1))) := by rintro n _ rfl _ z c'; rfl
    split_ifs
    · rw [map_sub]
      simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul]
      rw [hsign, neg_smul, ← smul_sub,
        hcast_l (d + 1 - (Fin.last (d + 1)).val) (d - (Fin.last d).val) (by simp) (by simp),
        hcast_l (d + 1 - (Fin.last (d + 1)).val) (d - (Fin.last d).val) (by simp) (by simp),
        neg_add_cancel]
    · rw [map_sum]
      simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul]
      rw [hsign, neg_smul, ← Finset.smul_sum]
      have hceq : ∀ t : Cyc p,
          (Finsupp.lsum k fun w : TensorBarIdx H p (d + 1 - (Fin.last (d + 1)).val + 1) ↦
            (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
              (Finsupp.single (⟨(Fin.last d).castSucc, c * t, h,
                ⟨w.deg, w.sum_deg.trans (by simp), w.tuple⟩⟩ :
                UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (tensorBarHomotopy k H p (d + 1 - (Fin.last (d + 1)).val)
              (Finsupp.single y0 (MonoidAlgebra.single g 1))) =
          (Finsupp.lsum k fun w : TensorBarIdx H p (d - (Fin.last d).val + 1) ↦
            (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
              (Finsupp.single (⟨(Fin.last d).castSucc, c * t, h,
                ⟨w.deg, w.sum_deg.trans (by simp), w.tuple⟩⟩ :
                UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (tensorBarHomotopy k H p (d - (Fin.last d).val)
              (Finsupp.single ⟨y0.deg, y0.sum_deg.trans (by simp), y0.tuple⟩
                (MonoidAlgebra.single g 1))) := fun t ↦
        hcast_l (d + 1 - (Fin.last (d + 1)).val) (d - (Fin.last d).val)
          (by simp) (by simp) y0 (c * t)
      simp_rw [hceq]; rw [neg_add_cancel]
  -- `d_H s_H + s_H d_H = (g ↦ 1)`
  have hH_sH : unshearedDiffH k H p (d + 1) (unshearedHomotopyH k H p (d + 1)
        (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) +
      unshearedHomotopyH k H p d (unshearedDiffH k H p d
        (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) =
      Finsupp.single ⟨Fin.last (d + 1), c, 1, y0⟩ 1 := by
    conv_lhs =>
      arg 1
      simp only [unshearedHomotopyH, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul, ↓reduceIte]
    rcases Nat.even_or_odd d with hd | hd
    · have hd1 : ¬ Even (d + 1) := Nat.not_even_iff_odd.mpr hd.add_one
      have hodd : Odd ((Fin.last d).val + 1) := by simpa [Fin.val_last] using hd.add_one
      have hneven : ¬ Odd ((Fin.last (d + 1)).val + 1) := by
        simpa [Fin.val_last] using Nat.not_odd_iff_even.mpr hd.add_one.add_one
      simp only [hd1, ↓reduceIte]
      have h2 : unshearedHomotopyH k H p d (unshearedDiffH k H p d
          (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) =
          (∑ l ∈ Finset.range (Multiplicative.toAdd (c * cycGen p)).val,
            Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ l, 1, y0⟩ 1) -
          (∑ l ∈ Finset.range (Multiplicative.toAdd c).val,
            Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ l, 1, y0⟩ 1) := by
        change unshearedHomotopyH k H p d (unshearedDiffH k H p d
          (Finsupp.single ⟨(Fin.last d).succ, c, g, y0⟩ 1)) = _
        simp only [unshearedDiffH_single, one_smul, Fin.cases_succ, hodd, ↓reduceIte, map_sub,
          unshearedHomotopyH, hd, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
        rfl
      rw [h2]
      have hcval : (Multiplicative.toAdd (c * cycGen p)).val =
          ((Multiplicative.toAdd c).val + 1) % p := by
        have h1 : (1 : ZMod p).val = 1 % p := by
          simpa using ZMod.val_natCast (n := p) 1
        rw [toAdd_mul, cycGen_eq, toAdd_ofAdd, ZMod.val_add, h1, Nat.add_mod_mod]
      have hclt : (Multiplicative.toAdd c).val < p := ZMod.val_lt _
      have hcg : cycGen p ^ (Multiplicative.toAdd c).val = c := by
        apply Multiplicative.toAdd.injective; rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
      by_cases htop : (Multiplicative.toAdd c).val + 1 = p
      · simp only [htop, ↓reduceIte, hcval, Nat.mod_self, Finset.range_zero, Finset.sum_empty,
          zero_sub]
        change unshearedDiffH k H p (d + 1)
            (Finsupp.single ⟨(Fin.last (d + 1)).succ, 1, 1, y0_2⟩ 1) + _ = _
        simp only [unshearedDiffH_single,
          one_smul, Fin.cases_succ, hneven, ↓reduceIte, one_mul]
        have hN : ∑ t : Cyc p, Finsupp.single (⟨Fin.last (d + 1), t, 1, y0⟩ :
              UnshearedIdx H p (d + 1)) (1 : k) =
            ∑ l ∈ Finset.range p,
              Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ l, 1, y0⟩ 1 := by
          refine Finset.sum_nbij' (fun t ↦ (Multiplicative.toAdd t).val)
            (fun l ↦ cycGen p ^ l)
            (fun t _ ↦ Finset.mem_range.2 (ZMod.val_lt _))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun t _ ↦ by
              apply Multiplicative.toAdd.injective
              rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val])
            (fun l hl ↦ by
              rw [cycGen_pow_toAdd, ZMod.val_natCast,
                Nat.mod_eq_of_lt (Finset.mem_range.1 hl)])
            (fun t _ ↦ by
              have ht : cycGen p ^ (Multiplicative.toAdd t).val = t := by
                apply Multiplicative.toAdd.injective
                rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
              rw [ht])
        rw [hN]
        conv_lhs => arg 1; arg 1; rw [← htop]
        rw [Finset.sum_range_succ, hcg]; abel
      · simp only [htop, ↓reduceIte, map_zero, zero_add, hcval,
          Nat.mod_eq_of_lt (by omega : (Multiplicative.toAdd c).val + 1 < p),
          Finset.sum_range_succ, hcg]
        abel
    · have hd1 : Even (d + 1) := hd.add_one
      have hneven : ¬ Even d := Nat.not_even_iff_odd.mpr hd
      have hnodd : ¬ Odd ((Fin.last d).val + 1) := by
        simpa [Fin.val_last] using Nat.not_odd_iff_even.mpr hd1
      have hodd2 : Odd ((Fin.last (d + 1)).val + 1) := by
        simpa [Fin.val_last] using hd1.add_one
      simp only [hd1, ↓reduceIte]
      have h1 : unshearedDiffH k H p (d + 1)
          (∑ l ∈ Finset.range (Multiplicative.toAdd c).val,
            Finsupp.single ⟨Fin.last (d + 2), cycGen p ^ l, 1, y0_2⟩ 1) =
          Finsupp.single ⟨Fin.last (d + 1), c, 1, y0⟩ 1 -
            Finsupp.single ⟨Fin.last (d + 1), 1, 1, y0⟩ 1 := by
        rw [map_sum]
        have hterm (l : ℕ) : unshearedDiffH k H p (d + 1)
            (Finsupp.single ⟨Fin.last (d + 2), cycGen p ^ l, 1, y0_2⟩ 1) =
            Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ (l + 1), 1, y0⟩ 1 -
              Finsupp.single ⟨Fin.last (d + 1), cycGen p ^ l, 1, y0⟩ 1 := by
          change unshearedDiffH k H p (d + 1)
            (Finsupp.single ⟨(Fin.last (d + 1)).succ, cycGen p ^ l, 1, y0_2⟩ 1) = _
          simp only [unshearedDiffH_single,
            one_smul, Fin.cases_succ, hodd2, ↓reduceIte, pow_succ]
          rfl
        simp_rw [hterm]
        rw [Finset.sum_range_sub (fun l ↦
          Finsupp.single (⟨Fin.last (d + 1), cycGen p ^ l, 1, y0⟩ :
            UnshearedIdx H p (d + 1)) (1 : k)), pow_zero]
        have hc : cycGen p ^ (Multiplicative.toAdd c).val = c := by
          apply Multiplicative.toAdd.injective; rw [cycGen_pow_toAdd, ZMod.natCast_zmod_val]
        rw [hc]
      have h2 : unshearedHomotopyH k H p d (unshearedDiffH k H p d
          (Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1)) =
          Finsupp.single ⟨Fin.last (d + 1), 1, 1, y0⟩ 1 := by
        change unshearedHomotopyH k H p d (unshearedDiffH k H p d
          (Finsupp.single ⟨(Fin.last d).succ, c, g, y0⟩ 1)) = _
        simp only [unshearedDiffH_single, one_smul, Fin.cases_succ, hnodd, ↓reduceIte, map_sum,
          unshearedHomotopyH, hneven, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
        let t0 : Cyc p := c⁻¹ * cycGen p ^ (p - 1)
        refine (Finset.sum_eq_single t0 (fun t _ ht ↦ ?_)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans ?_
        · split_ifs with heq
          · exfalso; apply ht
            have hct : c * t = cycGen p ^ (p - 1) := by
              apply Multiplicative.toAdd.injective
              rw [cycGen_pow_toAdd, ← ZMod.natCast_zmod_val (Multiplicative.toAdd (c * t)),
                show (Multiplicative.toAdd (c * t)).val = p - 1 by omega]
            calc t = c⁻¹ * (c * t) := by group
              _ = t0 := by rw [hct]
          · rfl
        · have hcond : (Multiplicative.toAdd (c * t0)).val + 1 = p := by
            have h1' : c * t0 = cycGen p ^ (p - 1) := by dsimp [t0]; group
            rw [h1', cycGen_pow_toAdd, ZMod.val_natCast,
              Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos p) Nat.one_pos)]
            exact Nat.sub_add_cancel (NeZero.pos p)
          simp only [hcond, ↓reduceIte]; rfl
      rw [h1, h2]; abel
  simp only [LinearMap.add_apply, map_add, hV_y, add_zero, hV_sH]
  have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hH_sV hV_sV) hH_sH
  rw [zero_add, sub_add_cancel] at hsum
  let u₀ : UnshearedIdx H p (d + 1) →₀ k := Finsupp.single ⟨Fin.last (d + 1), c, g, y0⟩ 1
  let dH := unshearedDiffH k H p (d + 1); let dV := unshearedDiffV k H p (d + 1)
  let sV := unshearedHomotopyV k H p (d + 1); let sH := unshearedHomotopyH k H p (d + 1)
  let sV' := unshearedHomotopyV k H p d; let sH' := unshearedHomotopyH k H p d
  let dH' := unshearedDiffH k H p d
  have hre : dH (sV u₀) + dV (sV u₀) + dH (sH u₀) + (sV' (dH' u₀) + sH' (dH' u₀)) =
      (dH (sV u₀) + sV' (dH' u₀)) + dV (sV u₀) + (dH (sH u₀) + sH' (dH' u₀)) := by abel
  exact hre.trans hsum

private lemma unshearedHomotopy_succ_castSucc (d : ℕ) (c : Cyc p) (g : Fin p → H)
    (s : Fin (d + 1)) (y : TensorBarIdx H p (d + 1 - s.castSucc.val)) :
    (unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
  ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
    (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) +
      (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
  ((unshearedDiffH k H p d + unshearedDiffV k H p d)
    (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) =
      Finsupp.single ⟨s.castSucc, c, g, y⟩ 1 := by
  have hsH0 : unshearedHomotopyH k H p (d + 1)
      (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1) = 0 := by
    simp [unshearedHomotopyH, Fin.castSucc_ne_last]
  have hsH_dH : unshearedHomotopyH k H p d (unshearedDiffH k H p d
      (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0 := by
    refine Fin.cases (motive := fun s : Fin (d + 1) ↦
        ∀ y : TensorBarIdx H p (d + 1 - s.castSucc.val),
          unshearedHomotopyH k H p d (unshearedDiffH k H p d
            (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0)
      (fun y ↦ by
        let y' : TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val) := y
        have h0 : unshearedDiffH k H p d (Finsupp.single ⟨(0 : Fin (d + 2)), c, g, y'⟩ 1) = 0 := by
          rw [unshearedDiffH_single, Fin.cases_zero, smul_zero]
        change unshearedHomotopyH k H p d
          (unshearedDiffH k H p d (Finsupp.single ⟨(0 : Fin (d + 2)), c, g, y'⟩ 1)) = 0
        rw [h0, map_zero])
      (fun t y ↦ by
        change unshearedHomotopyH k H p d
          (unshearedDiffH k H p d (Finsupp.single ⟨t.castSucc.succ, c, g, y⟩ 1)) = 0
        simp only [unshearedDiffH_single,
          one_smul, Fin.cases_succ]
        split_ifs
        · rw [map_sub]; simp [unshearedHomotopyH, Fin.castSucc_ne_last]
        · rw [map_sum]
          refine Finset.sum_eq_zero fun _ _ ↦ by
            simp [unshearedHomotopyH, Fin.castSucc_ne_last]) s y
  have hsH_dV : unshearedHomotopyH k H p d (unshearedDiffV k H p d
      (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0 := by
    simp only [unshearedDiffV_single, one_smul,
      Fin.lastCases_castSucc, map_smul]
    by_cases hs : s = Fin.last d
    · subst hs
      have h0 : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - (Fin.last d).val))).V,
          unshearedHomotopyH k H p d
            ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
              LinearMap.toSpanSingleton k _ (Finsupp.single ⟨Fin.last d, c, h, z⟩ 1)) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
          ((tensorBarAug k H p).hom
            (Finsupp.mapDomain (fun z ↦ ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩) v)) •
            unshearedHomotopyH k H p d (Finsupp.single ⟨Fin.last d, c, 1,
              ⟨(emptyTensorBar H p).deg, by simp [emptyTensorBar_deg],
                (emptyTensorBar H p).tuple⟩⟩ 1) := by
        intro v; induction v using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, Finsupp.mapDomain_add, h₁, h₂, add_smul]
        | single z b =>
          induction b using MonoidAlgebra.induction_on with
          | of f =>
            rw [MonoidAlgebra.of_apply, Finsupp.mapDomain_single]
            let z0 : TensorBarIdx H p 0 := ⟨z.deg, z.sum_deg.trans (by simp), z.tuple⟩
            have haug : (tensorBarAug k H p).hom
                (Finsupp.single z0 (MonoidAlgebra.single f 1)) = 1 := by
              have hs1 : Finsupp.single z0 (MonoidAlgebra.single f (1 : k)) =
                  (free k (Fin p → H) (TensorBarIdx H p 0)).ρ f
                    (Finsupp.single z0 (MonoidAlgebra.single 1 1)) := by
                simp [Rep.free, Representation.ofMulAction_single]
              rw [hs1, Rep.hom_comm_apply]
              change (tensorBarAug k H p).hom _ = 1
              exact tensorBarAug_single_one k H p z0
            rw [haug, one_smul]
            simp only [unshearedHomotopyH, Finsupp.lsum_single, LinearMap.comp_apply,
              LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
              MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
          | add _ _ h₁ h₂ =>
            simp only [Finsupp.single_add, map_add, Finsupp.mapDomain_add, h₁, h₂, add_smul]
          | smul _ _ hb =>
            rw [← Finsupp.smul_single, map_smul, map_smul, Finsupp.mapDomain_smul, map_smul,
              hb, smul_smul, smul_eq_mul]
      rw [h0]
      have hcomp0 : ∀ (n : ℕ) (hn : n = 0) (z : TensorBarIdx H p (n + 1)),
          (tensorBarAug k H p).hom
            (Finsupp.mapDomain (fun w ↦ ⟨w.deg, w.sum_deg.trans hn, w.tuple⟩)
              ((tensorBarDiff k H p n).hom
                (Finsupp.single z (MonoidAlgebra.single g 1)))) = 0 := by
        rintro _ rfl z
        have hc := congrArg (fun φ ↦ φ.hom (Finsupp.single z (MonoidAlgebra.single g 1)))
          (tensorBarDiff_zero_comp_aug k H p)
        simpa [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Rep.zero_hom] using hc
      rw [hcomp0 _ (by simp), zero_smul, smul_zero]
    · have h0 : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V,
          unshearedHomotopyH k H p d
            ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
              LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, c, h, z⟩ 1)) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) = 0 := by
        intro v; induction v using Finsupp.induction_linear with
        | zero => simp
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | single z b =>
          induction b using MonoidAlgebra.induction_on with
          | of f => rw [MonoidAlgebra.of_apply]; simp [unshearedHomotopyH, hs]
          | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
          | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
      rw [h0, smul_zero]
  -- `d_H s_V + s_V d_H = 0`
  have hH_sV : unshearedDiffH k H p (d + 1) (unshearedHomotopyV k H p (d + 1)
        (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) +
      unshearedHomotopyV k H p d (unshearedDiffH k H p d
        (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0 := by
    refine Fin.cases (motive := fun s : Fin (d + 1) ↦
        ∀ y : TensorBarIdx H p (d + 1 - s.castSucc.val),
          unshearedDiffH k H p (d + 1) (unshearedHomotopyV k H p (d + 1)
              (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) +
            unshearedHomotopyV k H p d (unshearedDiffH k H p d
              (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) = 0)
      (fun y ↦ by
        let y' : TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val) := y
        have h0 : unshearedDiffH k H p d (Finsupp.single ⟨0, c, g, y'⟩ 1) = 0 := by
          rw [unshearedDiffH_single, Fin.cases_zero,
            smul_zero]
        change unshearedDiffH k H p (d + 1)
            (unshearedHomotopyV k H p (d + 1) (Finsupp.single ⟨0, c, g, y'⟩ 1)) +
          unshearedHomotopyV k H p d
            (unshearedDiffH k H p d (Finsupp.single ⟨0, c, g, y'⟩ 1)) = 0
        rw [h0, map_zero, add_zero]
        simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
          one_smul, map_smul]
        have hH0 : ∀ v :
            (free k (Fin p → H) (TensorBarIdx H p (d + 1 - (0 : Fin (d + 2)).val + 1))).V,
            unshearedDiffH k H p (d + 1)
              ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨(0 : Fin (d + 2)).castSucc,
                  c, h,
                  ⟨z.deg, z.sum_deg.trans
                    (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin (d + 2)).2)).symm,
                    z.tuple⟩⟩ 1)) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) = 0 := by
          intro v; induction v using Finsupp.induction_linear with
          | zero => rw [map_zero, map_zero]
          | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | single z b =>
            induction b using MonoidAlgebra.induction_on with
            | of f =>
              rw [MonoidAlgebra.of_apply]
              simp only [Finsupp.lsum_single, LinearMap.comp_apply,
                LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
                MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
              let z' : TensorBarIdx H p (d + 1 + 1 - (0 : Fin (d + 3)).val) :=
                ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ (0 : Fin (d + 2)).2)).symm,
                  z.tuple⟩
              change unshearedDiffH k H p (d + 1)
                (Finsupp.single ⟨(0 : Fin (d + 3)), c, f, z'⟩ 1) = 0
              rw [unshearedDiffH_single, Fin.cases_zero, smul_zero]
            | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, add_zero]
            | smul _ _ hb => rw [← Finsupp.smul_single, map_smul, map_smul, hb, smul_zero]
        rw [hH0, smul_zero])
      (fun t y ↦ by
        simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
          one_smul, map_smul]
        have hpushH : ∀ v :
            (free k (Fin p → H) (TensorBarIdx H p (d + 1 - t.succ.castSucc.val + 1))).V,
            unshearedDiffH k H p (d + 1)
              ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t.succ.castSucc.castSucc, c, h,
                  ⟨z.deg, z.sum_deg.trans
                    (Nat.succ_sub (Nat.le_of_lt_succ t.succ.castSucc.2)).symm,
                    z.tuple⟩⟩ 1)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
            if Odd (t.val + 1) then
              (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single
                  ⟨t.castSucc.castSucc, c * cycGen p, h,
                  ⟨z.deg, z.sum_deg.trans (by simp; omega), z.tuple⟩⟩ 1)) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v -
              (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t.castSucc.castSucc, c, h,
                  ⟨z.deg, z.sum_deg.trans (by simp; omega), z.tuple⟩⟩ 1)) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v
            else
              ∑ q : Cyc p, (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
                LinearMap.toSpanSingleton k _ (Finsupp.single ⟨t.castSucc.castSucc, c * q, h,
                  ⟨z.deg, z.sum_deg.trans (by simp; omega), z.tuple⟩⟩ 1)) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v := by
          intro v; induction v using Finsupp.induction_linear with
          | zero => split_ifs <;> simp
          | add _ _ h₁ h₂ =>
            simp only [map_add, h₁, h₂]; split_ifs
            · abel
            · rw [Finset.sum_add_distrib]
          | single z b =>
            induction b using MonoidAlgebra.induction_on with
            | of f =>
              rw [MonoidAlgebra.of_apply]
              simp only [Finsupp.lsum_single, LinearMap.comp_apply,
                LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
                MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
              change unshearedDiffH k H p (d + 1)
                (Finsupp.single ⟨t.castSucc.castSucc.succ, c, f, _⟩ 1) = _
              simp only [unshearedDiffH_single,
                one_smul, Fin.cases_succ, Fin.val_castSucc]
            | add _ _ h₁ h₂ =>
              simp only [Finsupp.single_add, map_add, h₁, h₂]; split_ifs
              · abel
              · rw [Finset.sum_add_distrib]
            | smul _ _ hb =>
              rw [← Finsupp.smul_single, map_smul, map_smul, hb]; split_ifs
              · rw [map_smul, map_smul, smul_sub]
              · rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ (map_smul _ _ _).symm
        rw [hpushH]
        change _ + (Finsupp.lsum k fun _ ↦ _)
          (unshearedDiffH k H p d (Finsupp.single ⟨t.castSucc.succ, c, g, y⟩ 1)) = 0
        simp only [unshearedDiffH_single,
          one_smul, Fin.cases_succ, Fin.val_castSucc]
        have hsign : (-1 : k) ^ t.succ.val = -((-1 : k) ^ t.val) := by
          rw [Fin.val_succ, pow_succ, mul_neg_one]
        have hcast_h : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂)
            (h1 : n₁ + 1 = d + 1 - t.castSucc.castSucc.val)
            (z : TensorBarIdx H p n₁) (c' : Cyc p),
            (Finsupp.lsum k fun w : TensorBarIdx H p (n₁ + 1) ↦
              (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
                (Finsupp.single (⟨t.castSucc.castSucc, c', h,
                  ⟨w.deg, w.sum_deg.trans h1, w.tuple⟩⟩ :
                  UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
              (tensorBarHomotopy k H p n₁ (Finsupp.single z (MonoidAlgebra.single g 1))) =
            (Finsupp.lsum k fun w : TensorBarIdx H p (n₂ + 1) ↦
              (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
                (Finsupp.single (⟨t.castSucc.castSucc, c', h,
                  ⟨w.deg, w.sum_deg.trans (hn ▸ h1), w.tuple⟩⟩ :
                  UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
              (tensorBarHomotopy k H p n₂
                (Finsupp.single ⟨z.deg, z.sum_deg.trans hn, z.tuple⟩
                  (MonoidAlgebra.single g 1))) := by rintro n _ rfl _ z c'; rfl
        have h1eq : d + 1 - t.succ.val + 1 = d + 1 - t.castSucc.castSucc.val := by
          simp only [Fin.val_succ, Fin.val_castSucc]; have := t.isLt; omega
        split_ifs
        · rw [map_sub]
          simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
            one_smul, Fin.val_castSucc]
          rw [hsign, neg_smul, ← smul_sub]
          rw [hcast_h (d + 1 - t.succ.val) (d - t.val) (Nat.succ_sub_succ_eq_sub d t.val)
              h1eq,
            hcast_h (d + 1 - t.succ.val) (d - t.val) (Nat.succ_sub_succ_eq_sub d t.val)
              h1eq,
            neg_add_cancel]
        · rw [map_sum]
          simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
            one_smul, Fin.val_castSucc]
          rw [hsign, neg_smul, ← Finset.smul_sum]
          have hceq : ∀ q : Cyc p,
              (Finsupp.lsum k fun w : TensorBarIdx H p (d + 1 - t.succ.val + 1) ↦
                (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
                  (Finsupp.single (⟨t.castSucc.castSucc, c * q, h,
                    ⟨w.deg, w.sum_deg.trans (by simp; omega), w.tuple⟩⟩ :
                    UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                (tensorBarHomotopy k H p (d + 1 - t.succ.val)
                  (Finsupp.single y (MonoidAlgebra.single g 1))) =
              (Finsupp.lsum k fun w : TensorBarIdx H p (d - t.val + 1) ↦
                (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
                  (Finsupp.single (⟨t.castSucc.castSucc, c * q, h,
                    ⟨w.deg, w.sum_deg.trans (by simp; omega), w.tuple⟩⟩ :
                    UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
                  (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
                (tensorBarHomotopy k H p (d - t.val)
                  (Finsupp.single ⟨y.deg, y.sum_deg.trans (Nat.succ_sub_succ_eq_sub d t.val),
                    y.tuple⟩ (MonoidAlgebra.single g 1))) := fun q ↦
            hcast_h (d + 1 - t.succ.val) (d - t.val)
              (Nat.succ_sub_succ_eq_sub d t.val) h1eq y (c * q)
          simp_rw [hceq]; rw [neg_add_cancel]) s y
  -- `d_V s_V + s_V d_V = id`
  have hV_sV : unshearedDiffV k H p (d + 1) (unshearedHomotopyV k H p (d + 1)
        (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) +
      unshearedHomotopyV k H p d (unshearedDiffV k H p d
        (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1)) =
      Finsupp.single ⟨s.castSucc, c, g, y⟩ 1 := by
    have hsV1 : unshearedHomotopyV k H p (d + 1)
        (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1) =
        (-1 : k) ^ s.castSucc.val •
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s.castSucc.castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.castSucc.2)).symm,
                z.tuple⟩⟩ 1)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (tensorBarHomotopy k H p (d + 1 - s.castSucc.val)
              (Finsupp.single y (MonoidAlgebra.single g 1))) := by
      simp only [unshearedHomotopyV, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
        one_smul]
    have hdV1 : unshearedDiffV k H p d (Finsupp.single ⟨s.castSucc, c, g, y⟩ 1) =
        (-1 : k) ^ s.val •
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, c, h, z⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            ((tensorBarDiff k H p (d - s.val)).hom
              (Finsupp.single
                ⟨y.deg, y.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)), y.tuple⟩
                (MonoidAlgebra.single g 1))) := by
      simp only [unshearedDiffV_single,
        one_smul, Fin.lastCases_castSucc]
    rw [hsV1, hdV1, map_smul, map_smul]
    have hpush1 : ∀ v :
        (free k (Fin p → H) (TensorBarIdx H p (d + 1 - s.castSucc.val + 1))).V,
        unshearedDiffV k H p (d + 1)
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s.castSucc.castSucc, c, h,
              ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.castSucc.2)).symm,
                z.tuple⟩⟩ 1)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
        (-1 : k) ^ s.val •
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _
              (Finsupp.single ⟨s.castSucc, c, h, z⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            ((tensorBarDiff k H p (d + 1 - s.castSucc.val)).hom v) := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, smul_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f =>
          rw [MonoidAlgebra.of_apply]
          simp only [Finsupp.lsum_single, LinearMap.comp_apply,
            LinearMap.toSpanSingleton_apply, LinearEquiv.coe_coe,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, one_smul]
          simp only [unshearedDiffV_single,
            one_smul, Fin.lastCases_castSucc, Fin.val_castSucc]
          rfl
        | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, smul_add]
        | smul _ _ hb =>
          rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hb, smul_comm]
    have hpush2 : ∀ v : (free k (Fin p → H) (TensorBarIdx H p (d - s.val))).V,
        unshearedHomotopyV k H p d
          ((Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _ (Finsupp.single ⟨s, c, h, z⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) v) =
        (-1 : k) ^ s.val •
          (Finsupp.lsum k fun z ↦ (Finsupp.lsum k fun h ↦
            LinearMap.toSpanSingleton k _
              (Finsupp.single ⟨s.castSucc, c, h,
                ⟨z.deg, z.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)).symm,
                  z.tuple⟩⟩ 1)) ∘ₗ
              (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
            (tensorBarHomotopy k H p (d - s.val) v) := by
      intro v; induction v using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero, map_zero, smul_zero]
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | single z b =>
        induction b using MonoidAlgebra.induction_on with
        | of f => rw [MonoidAlgebra.of_apply]; simp [unshearedHomotopyV, LinearEquiv.coe_coe]
        | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂, smul_add]
        | smul _ _ hb =>
          rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul, hb, smul_comm]
    have hpow1 : (-1 : k) ^ s.castSucc.val * (-1 : k) ^ s.val = 1 := by
      rw [Fin.val_castSucc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    have hpow2 : (-1 : k) ^ s.val * (-1 : k) ^ s.val = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    rw [hpush1, hpush2, smul_smul, smul_smul, hpow1, hpow2, one_smul, one_smul]
    have hcomb : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂ + 1) (h1 : n₁ = d + 1 - s.castSucc.val)
        (z : TensorBarIdx H p n₁),
        (Finsupp.lsum k fun w : TensorBarIdx H p n₁ ↦
          (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
            (Finsupp.single (⟨s.castSucc, c, h,
              ⟨w.deg, w.sum_deg.trans h1, w.tuple⟩⟩ : UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          ((tensorBarDiff k H p n₁).hom (tensorBarHomotopy k H p n₁
            (Finsupp.single z (MonoidAlgebra.single g 1)))) +
        (Finsupp.lsum k fun w : TensorBarIdx H p (n₂ + 1) ↦
          (Finsupp.lsum k fun h ↦ LinearMap.toSpanSingleton k _
            (Finsupp.single (⟨s.castSucc, c, h,
              ⟨w.deg, w.sum_deg.trans (hn ▸ h1), w.tuple⟩⟩ :
              UnshearedIdx H p (d + 1)) (1 : k))) ∘ₗ
            (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
          (tensorBarHomotopy k H p n₂ ((tensorBarDiff k H p n₂).hom
            (Finsupp.single ⟨z.deg, z.sum_deg.trans hn, z.tuple⟩
              (MonoidAlgebra.single g 1)))) =
        Finsupp.single (⟨s.castSucc, c, g,
          ⟨z.deg, z.sum_deg.trans h1, z.tuple⟩⟩ : UnshearedIdx H p (d + 1)) (1 : k) := by
      rintro _ n rfl h1 z
      rw [← map_add, tensorBarHomotopy_succ]
      simp only [Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
        one_smul]
    exact hcomb (d + 1 - s.castSucc.val) (d - s.val)
      (Nat.succ_sub (Nat.le_of_lt_succ s.2)) rfl y
  simp only [LinearMap.add_apply, map_add, hsH0, add_zero, hsH_dH, hsH_dV]
  have hsum := congrArg₂ (· + ·) hH_sV hV_sV
  rw [zero_add] at hsum
  let u₀ : UnshearedIdx H p (d + 1) →₀ k := Finsupp.single ⟨s.castSucc, c, g, y⟩ 1
  let dH := unshearedDiffH k H p (d + 1); let dV := unshearedDiffV k H p (d + 1)
  let sV := unshearedHomotopyV k H p (d + 1); let sV' := unshearedHomotopyV k H p d
  let dH' := unshearedDiffH k H p d; let dV' := unshearedDiffV k H p d
  have hre : dH (sV u₀) + dV (sV u₀) + (sV' (dH' u₀) + sV' (dV' u₀)) =
      (dH (sV u₀) + sV' (dH' u₀)) + (dV (sV u₀) + sV' (dV' u₀)) := by abel
  exact hre.trans hsum

private lemma unshearedHomotopy_succ (d : ℕ) (u : UnshearedIdx H p (d + 1) →₀ k) :
    (unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
        ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1)) u) +
      (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
        ((unshearedDiffH k H p d + unshearedDiffV k H p d) u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    have := congrArg₂ (· + ·) h₁ h₂; rw [← this]; abel
  | single idx a =>
    rcases idx with ⟨r, c, g, y⟩
    have hsmul : Finsupp.single (⟨r, c, g, y⟩ : UnshearedIdx H p (d + 1)) a =
        a • Finsupp.single ⟨r, c, g, y⟩ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    exact Fin.lastCases (motive := fun r : Fin (d + 2) ↦ ∀ y : TensorBarIdx H p (d + 1 - r.val),
        (unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
            ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
              (Finsupp.single ⟨r, c, g, y⟩ 1)) +
          (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
            ((unshearedDiffH k H p d + unshearedDiffV k H p d)
              (Finsupp.single ⟨r, c, g, y⟩ 1)) = Finsupp.single ⟨r, c, g, y⟩ 1)
      (unshearedHomotopy_succ_last k H p d c g)
      (unshearedHomotopy_succ_castSucc k H p d c g) r y

theorem wreathAugToSingle₀_quasiIso : QuasiIso (wreathAugToSingle₀ k H p) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (forget₂ _ (ModuleCat k))]
  let F := (forget₂ (Rep k (WreathCyc H p)) (ModuleCat k)).mapHomologicalComplex
    (ComplexShape.down ℕ)
  let C₀ := F.obj (wreathComplex k H p)
  let M₀ := (forget₂ (Rep k (WreathCyc H p)) (ModuleCat k)).obj (Rep.trivial k (WreathCyc H p) k)
  let hhom : C₀ ⟶ (ChainComplex.single₀ (ModuleCat k)).obj M₀ :=
    F.map (wreathAugToSingle₀ k H p) ≫
      (HomologicalComplex.singleMapHomologicalComplex (forget₂ _ (ModuleCat k))
        (ComplexShape.down ℕ) 0).hom.app (Rep.trivial k (WreathCyc H p) k)
  have hhom0 : hhom.f 0 = (forget₂ _ (ModuleCat k)).map (wreathAug k H p) := by
    change (forget₂ _ (ModuleCat k)).map ((wreathAugToSingle₀ k H p).f 0) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact congrArg _ (ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _)
  let hsec : M₀ ⟶ C₀.X 0 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton k (free k (WreathCyc H p) (WreathIdx H p 0)).V
      (Finsupp.single ⟨0, emptyTensorBar H p⟩ (MonoidAlgebra.single 1 1)))
  let hinv : (ChainComplex.single₀ (ModuleCat k)).obj M₀ ⟶ C₀ :=
    (ChainComplex.fromSingle₀Equiv C₀ M₀).symm hsec
  let sPull (d : ℕ) :
      (free k (WreathCyc H p) (WreathIdx H p d)).V →ₗ[k]
        (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V :=
    (unshearEquiv k H p (d + 1)).symm.toLinearMap ∘ₗ
      (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d) ∘ₗ
      (unshearEquiv k H p d).toLinearMap
  let ht : ∀ i j, C₀.X i ⟶ C₀.X j := fun i j ↦
    if hij : i + 1 = j then
      ModuleCat.ofHom (-(sPull i)) ≫ eqToHom (by subst hij; rfl)
    else 0
  have hht (n : ℕ) : ht n (n + 1) = ModuleCat.ofHom (-(sPull n)) := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun u ↦ ?_
    dsimp only [ht]; rw [dite_eq_left rfl]; rfl
  have hd (n : ℕ) : C₀.d (n + 1) n = (forget₂ _ (ModuleCat k)).map (wreathDiff k H p n) :=
    congrArg (forget₂ (Rep k (WreathCyc H p)) (ModuleCat k)).map
      (ChainComplex.of_d (fun d ↦ free k (WreathCyc H p) (WreathIdx H p d)) (wreathDiff k H p) n)
  have haug_u : ∀ u : (free k (WreathCyc H p) (WreathIdx H p 0)).V,
      (Finsupp.lsum k fun _ : UnshearedIdx H p 0 ↦ (LinearMap.id : k →ₗ[k] k))
          (unshearEquiv k H p 0 u) =
        (wreathAug k H p).hom u := by
    intro u; induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single idx m =>
      rcases idx with ⟨r, x⟩
      obtain rfl : r = 0 := Fin.eq_zero r
      obtain rfl : x = emptyTensorBar H p := eq_emptyTensorBar x
      induction m using MonoidAlgebra.induction_on with
      | of w =>
        rw [MonoidAlgebra.of_apply, unshearEquiv_single, one_mul]
        have hsign1 : cycActSign w.right (emptyTensorBar H p).deg = 1 := by
          have hall : ∀ t : ℕ, shiftDegSignPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = 1 := by
            intro t; induction t with
            | zero => rfl
            | succ t ih =>
              rw [shiftDegSignPow_succ, ih, mul_one]
              have h0 : shiftDegPow (NeZero.pos p) t (fun _ : Fin p ↦ 0) = fun _ ↦ 0 := by
                funext i; rw [shiftDegPow_apply]
              rw [h0]; exact shiftDegSign_const_zero (NeZero.pos p)
          exact hall _
        rw [hsign1, Int.cast_one]
        have hs : Finsupp.single (⟨0, emptyTensorBar H p⟩ : WreathIdx H p 0)
            (MonoidAlgebra.single w (1 : k)) =
            (free k (WreathCyc H p) (WreathIdx H p 0)).ρ w
              (Finsupp.single ⟨0, emptyTensorBar H p⟩ (MonoidAlgebra.single 1 1)) := by
          simp [Rep.free, Representation.ofMulAction_single]
        rw [hs, Rep.hom_comm_apply]
        simp only [Finsupp.lsum_single, LinearMap.id_apply]
        change 1 = (wreathAug k H p).hom _
        exact (wreathAug_single_one k H p (emptyTensorBar H p)).symm
      | add _ _ h₁ h₂ => simp only [Finsupp.single_add, map_add, h₁, h₂]
      | smul _ _ hm => rw [← Finsupp.smul_single, map_smul, map_smul, map_smul, hm]
  let he : HomotopyEquiv C₀ ((ChainComplex.single₀ (ModuleCat k)).obj M₀) :=
    { hom := hhom
      inv := hinv
      homotopyHomInvId :=
        { hom := ht
          zero := fun i j h ↦ dite_eq_right_iff.mpr fun hij ↦ absurd hij h
          comm := fun i ↦ by
            cases i with
            | zero =>
              rw [dNext_eq_zero _ _ (by simp),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl), HomologicalComplex.comp_f,
                HomologicalComplex.id_f, zero_add]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (WreathCyc H p) (WreathIdx H p 0)).V) ↦ ?_
              have hL : (ModuleCat.Hom.hom (hhom.f 0 ≫ hinv.f 0)) u =
                  ((wreathAug k H p).hom u : k) •
                    Finsupp.single (⟨0, emptyTensorBar H p⟩ : WreathIdx H p 0)
                      (MonoidAlgebra.single (1 : WreathCyc H p) (1 : k)) := by
                rw [hhom0, show hinv.f 0 = hsec from
                  ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _]
                rfl
              have hR : (ModuleCat.Hom.hom (ht 0 1 ≫ C₀.d 1 0 + 𝟙 (C₀.X 0))) u =
                  (wreathDiff k H p 0).hom ((-(sPull 0)) u) + u := by
                rw [hht 0, hd 0]; rfl
              have hmid : ((wreathAug k H p).hom u : k) •
                    Finsupp.single (⟨0, emptyTensorBar H p⟩ : WreathIdx H p 0)
                      (MonoidAlgebra.single (1 : WreathCyc H p) (1 : k)) =
                  (wreathDiff k H p 0).hom ((-(sPull 0)) u) + u := by
                apply (unshearEquiv k H p 0).injective
                rw [LinearMap.neg_apply, map_neg, map_add, map_neg, map_smul,
                  unshearEquiv_single, one_mul,
                  show (1 : WreathCyc H p).right = 1 from rfl,
                  show (1 : WreathCyc H p).left = 1 from rfl,
                  cycActBar_one, cycActSign_one, Int.cast_one,
                  wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add,
                  Pi.add_apply, map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV]
                have hs0 : unshearEquiv k H p 1 (sPull 0 u) =
                    (unshearedHomotopyV k H p 0 + unshearedHomotopyH k H p 0)
                      (unshearEquiv k H p 0 u) :=
                  (unshearEquiv k H p 1).apply_symm_apply _
                rw [hs0]
                have hstep0 := unshearedHomotopy_zero k H p (unshearEquiv k H p 0 u)
                simp only [LinearMap.add_apply] at hstep0 ⊢
                rw [haug_u] at hstep0
                rw [hstep0]; abel
              exact hL.trans (hmid.trans hR.symm)
            | succ d =>
              rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (d + 1) d from rfl),
                prevD_eq _ (show (ComplexShape.down ℕ).Rel (d + 2) (d + 1) from rfl),
                HomologicalComplex.comp_f, HomologicalComplex.id_f,
                show hinv.f (d + 1) = 0 from ChainComplex.fromSingle₀Equiv_symm_apply_f_succ _ d,
                comp_zero]
              apply ModuleCat.hom_ext
              refine LinearMap.ext fun (u : (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V) ↦ ?_
              have hL0 : (ModuleCat.Hom.hom (0 : C₀.X (d + 1) ⟶ C₀.X (d + 1))) u =
                  (0 : (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V) := rfl
              have hR_succ :
                  (ModuleCat.Hom.hom (C₀.d (d + 1) d ≫ ht d (d + 1) +
                    ht (d + 1) (d + 2) ≫ C₀.d (d + 2) (d + 1) + 𝟙 (C₀.X (d + 1)))) u =
                  (-(sPull d)) ((wreathDiff k H p d).hom u) +
                    (wreathDiff k H p (d + 1)).hom ((-(sPull (d + 1))) u) + u := by
                rw [hht d, hht (d + 1), hd d, hd (d + 1)]; rfl
              have hmid : (0 : (free k (WreathCyc H p) (WreathIdx H p (d + 1))).V) =
                  (-(sPull d)) ((wreathDiff k H p d).hom u) +
                    (wreathDiff k H p (d + 1)).hom ((-(sPull (d + 1))) u) + u := by
                apply (unshearEquiv k H p (d + 1)).injective
                rw [map_zero]
                simp only [LinearMap.neg_apply, map_neg, map_add]
                have hs1 : unshearEquiv k H p (d + 1) (sPull d ((wreathDiff k H p d).hom u)) =
                    (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
                      ((unshearedDiffH k H p d + unshearedDiffV k H p d)
                        (unshearEquiv k H p (d + 1) u)) := by
                  rw [show unshearEquiv k H p (d + 1) (sPull d _) =
                    (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
                      (unshearEquiv k H p d ((wreathDiff k H p d).hom u)) from
                    (unshearEquiv k H p (d + 1)).apply_symm_apply _]
                  congr 1
                  rw [wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add,
                    Pi.add_apply, map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV]; rfl
                have hs2 : unshearEquiv k H p (d + 1)
                      ((wreathDiff k H p (d + 1)).hom (sPull (d + 1) u)) =
                    (unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
                      ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
                        (unshearEquiv k H p (d + 1) u)) := by
                  rw [wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add,
                    Pi.add_apply, map_add, unshearEquiv_wreathDiffH, unshearEquiv_wreathDiffV,
                    show unshearEquiv k H p (d + 1 + 1) (sPull (d + 1) u) =
                      (unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
                        (unshearEquiv k H p (d + 1) u) from
                      (unshearEquiv k H p (d + 2)).apply_symm_apply _]; rfl
                rw [hs1, hs2]
                have hsu := unshearedHomotopy_succ k H p d (unshearEquiv k H p (d + 1) u)
                have hre :
                    -((unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
                      ((unshearedDiffH k H p d + unshearedDiffV k H p d)
                        (unshearEquiv k H p (d + 1) u))) +
                    -((unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
                      ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
                        (unshearEquiv k H p (d + 1) u))) +
                    unshearEquiv k H p (d + 1) u =
                    unshearEquiv k H p (d + 1) u -
                      ((unshearedDiffH k H p (d + 1) + unshearedDiffV k H p (d + 1))
                        ((unshearedHomotopyV k H p (d + 1) + unshearedHomotopyH k H p (d + 1))
                          (unshearEquiv k H p (d + 1) u)) +
                      (unshearedHomotopyV k H p d + unshearedHomotopyH k H p d)
                        ((unshearedDiffH k H p d + unshearedDiffV k H p d)
                          (unshearEquiv k H p (d + 1) u))) := by abel
                rw [hre, hsu, sub_self]
              exact hL0.trans (hmid.trans hR_succ.symm) }
      homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun i ↦ by
        cases i with
        | zero =>
          refine (HomologicalComplex.comp_f _ _ 0).trans ((congrArg₂ (· ≫ ·)
            (ChainComplex.fromSingle₀Equiv_symm_apply_f_zero _) hhom0).trans ?_)
          refine ConcreteCategory.hom_ext _ _ fun (x : k) ↦ ?_
          change (wreathAug k H p).hom (LinearMap.toSpanSingleton k _ _ x) = x
          rw [LinearMap.toSpanSingleton_apply, map_smul,
            wreathAug_single_one k H p (emptyTensorBar H p), smul_eq_mul, mul_one]
        | succ d =>
          exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_src _ _) }
  exact quasiIso_of_comp_right (hφφ' := he.quasiIso_hom)

/-- **Projective resolution `W_• ⊗ B_•(H)^{⊗ p}` of `Rep.trivial k (WreathCyc H p) k`**
(`\label{thm:sct-wrh-resolution}`). -/
@[expose] def wreathResolution : ProjectiveResolution (Rep.trivial k (WreathCyc H p) k) where
  complex := wreathComplex k H p
  projective d := (inferInstance : Projective (free k (WreathCyc H p) (WreathIdx H p d)))
  π := wreathAugToSingle₀ k H p
  quasiIso := wreathAugToSingle₀_quasiIso k H p

@[simp] theorem wreathResolution_π_f_zero :
    (wreathResolution k H p).π.f 0 = wreathAug k H p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

theorem wreathResolution_complex_d (d : ℕ) :
    (wreathResolution k H p).complex.d (d + 1) d = wreathDiff k H p d :=
  ChainComplex.of_d (fun n ↦ free k (WreathCyc H p) (WreathIdx H p n)) (wreathDiff k H p) d

end WreathHomotopy

/-! ### Section 5: Base Inclusion `baseToWreath`, Alexander–Whitney Map, and Functoriality -/

section ChainMaps

variable (k : Type) [CommRing k] (H : Type) [Group H] (p : ℕ) [NeZero p]

/-- Degree-`d` base-inclusion morphism `B_d(H)^{⊗ p} ⟶ Res_{H^p}(W_• ⊗ B_•(H)^{⊗ p})_d`
inserting at `r = 0` (`\label{def:sct-wrc-base-map}`). -/
@[expose] def baseToWreathF (d : ℕ) :
    free k (Fin p → H) (TensorBarIdx H p d) ⟶
      (Rep.resFunctor (wreathBaseIncl H p)).obj (free k (WreathCyc H p) (WreathIdx H p d)) :=
  freeLift k (Fin p → H) _ fun x ↦
    Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)

@[simp] theorem baseToWreathF_single (d : ℕ) (x : TensorBarIdx H p d) :
    (baseToWreathF k H p d).hom (Finsupp.single x (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1) := by
  simp [baseToWreathF]

theorem baseToWreathF_apply_eq (d : ℕ) (v : (free k (Fin p → H) (TensorBarIdx H p d)).V) :
    (baseToWreathF k H p d).hom v =
      Finsupp.mapDomain (fun y ↦ (⟨0, y⟩ : WreathIdx H p d))
        (v.mapRange (baseToWreathMA k H p) (map_zero _)) := by
  let f0 : TensorBarIdx H p d → WreathIdx H p d := fun y ↦ ⟨0, y⟩
  change (baseToWreathF k H p d).hom v =
    Finsupp.mapDomain f0 (v.mapRange (baseToWreathMA k H p) (map_zero _))
  have hmr_add : ∀ u₁ u₂ : TensorBarIdx H p d →₀ MonoidAlgebra k (Fin p → H),
      (u₁ + u₂).mapRange (baseToWreathMA k H p) (map_zero _) =
        u₁.mapRange (baseToWreathMA k H p) (map_zero _) +
        u₂.mapRange (baseToWreathMA k H p) (map_zero _) := fun u₁ u₂ ↦ by ext idx; simp
  have hmr_smul : ∀ (c : k) (u : TensorBarIdx H p d →₀ MonoidAlgebra k (Fin p → H)),
      (c • u).mapRange (baseToWreathMA k H p) (map_zero _) =
        c • u.mapRange (baseToWreathMA k H p) (map_zero _) := fun c u ↦ by ext idx; simp
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapRange_zero, Finsupp.mapDomain_zero]
  | add u₁ u₂ h₁ h₂ => rw [map_add, hmr_add, Finsupp.mapDomain_add, h₁, h₂]
  | single x a =>
    induction a using MonoidAlgebra.induction_on with
    | of f =>
      simp only [MonoidAlgebra.of_apply]
      have h1 : (Finsupp.single x (MonoidAlgebra.single f (1 : k))).mapRange
          (baseToWreathMA k H p) (map_zero _) =
          Finsupp.single x (MonoidAlgebra.single (wreathBaseIncl H p f) 1) := by
        ext idx; by_cases h : idx = x <;> simp [h, baseToWreathMA_single, wreathBaseIncl_apply]
      rw [h1, Finsupp.mapDomain_single]
      have hs : Finsupp.single x (MonoidAlgebra.single f (1 : k)) =
          (free k (Fin p → H) (TensorBarIdx H p d)).ρ f
            (Finsupp.single x (MonoidAlgebra.single 1 1)) := by
        simp [Rep.free, Representation.ofMulAction_single]
      rw [hs, Rep.hom_comm_apply, baseToWreathF_single]
      simp [Representation.ofMulAction_single, wreathBaseIncl_apply, f0]
    | add _ _ h₁ h₂ => rw [Finsupp.single_add, map_add, hmr_add, Finsupp.mapDomain_add, h₁, h₂]
    | smul c a ha =>
      rw [← Finsupp.smul_single, map_smul, hmr_smul, Finsupp.mapDomain_smul, ha]

/-- Chain map `tensorBarComplex ⟶ Res(wreathBaseIncl)(wreathComplex)` covering `𝟙 k`
(`\label{thm:sct-wrc-base-map}`). -/
@[expose] def baseToWreath :
    (tensorBarResolution k H p).complex ⟶
      ((Rep.resFunctor (wreathBaseIncl H p)).mapHomologicalComplex _).obj
        (wreathResolution k H p).complex where
  f := baseToWreathF k H p
  comm' := by
    rintro i j rfl
    rw [tensorBarResolution_complex_d, Functor.mapHomologicalComplex_obj_d,
      wreathResolution_complex_d]
    change baseToWreathF k H p (j + 1) ≫
        (Rep.resFunctor (wreathBaseIncl H p)).map (wreathDiff k H p j) =
      tensorBarDiff k H p j ≫ baseToWreathF k H p j
    refine free_ext _ _ _ _ _ fun x ↦ ?_
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply, baseToWreathF_single]
    change (wreathDiff k H p j).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)) =
      (baseToWreathF k H p j).hom ((tensorBarDiff k H p j).hom
        (Finsupp.single x (MonoidAlgebra.single 1 1)))
    rw [wreathDiff_eq_add, Rep.add_hom, Representation.IntertwiningMap.coe_add, Pi.add_apply]
    have hH0 : (wreathDiffH k H p j).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1)) = 0 :=
      wreathDiffH_single_zero k H p j x
    rw [hH0, zero_add]
    let x' : TensorBarIdx H p (j + 1 - (0 : Fin (j + 1)).castSucc.val) := x
    change (wreathDiffV k H p j).hom
        (Finsupp.single ⟨(0 : Fin (j + 1)).castSucc, x'⟩ (MonoidAlgebra.single 1 1)) = _
    rw [wreathDiffV_single_castSucc k H p j 0 x',
      show (-1 : k) ^ (0 : Fin (j + 1)).val = 1 from pow_zero _, one_smul,
      baseToWreathF_apply_eq]; rfl

theorem baseToWreath_f_zero_comp_π :
    (baseToWreath k H p).f 0 ≫
        (Rep.resFunctor (wreathBaseIncl H p)).map ((wreathResolution k H p).π.f 0) =
      (tensorBarResolution k H p).π.f 0 := by
  rw [wreathResolution_π_f_zero, tensorBarResolution_π_f_zero]
  change baseToWreathF k H p 0 ≫ (Rep.resFunctor (wreathBaseIncl H p)).map (wreathAug k H p) =
    tensorBarAug k H p
  refine free_ext _ _ _ _ _ fun x ↦ ?_
  change (wreathAug k H p).hom ((baseToWreathF k H p 0).hom
      (Finsupp.single x (MonoidAlgebra.single 1 1))) =
    (tensorBarAug k H p).hom (Finsupp.single x (MonoidAlgebra.single 1 1))
  rw [baseToWreathF_single, wreathAug_single_one, tensorBarAug_single_one]

/-- Base-group functoriality map on `TensorBarIdx` induced by `φ : H₁ →* H₂`
(`\label{def:sct-wrc-functor}`). -/
@[expose] def mapBarIdx {H₁ H₂ : Type} {p m : ℕ} (φ : H₁ → H₂) (x : TensorBarIdx H₁ p m) :
    TensorBarIdx H₂ p m where
  deg := x.deg
  sum_deg := x.sum_deg
  tuple i j := φ (x.tuple i j)

private lemma mapBarIdx_tuple {H₁ H₂ : Type} {p m : ℕ} (φ : H₁ → H₂) (x : TensorBarIdx H₁ p m)
    (i : Fin p) : (mapBarIdx φ x).tuple i = fun j ↦ φ (x.tuple i j) := rfl

/-- Functorial chain map `wreathComplex k H₁ p ⟶ Res(wreathMap p φ)(wreathComplex k H₂ p)`
(`\label{thm:sct-wrc-functor}`). -/
@[expose] def wreathResMapF {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ →* H₂) (d : ℕ) :
    free k (WreathCyc H₁ p) (WreathIdx H₁ p d) ⟶
      (Rep.resFunctor (wreathMap p φ)).obj (free k (WreathCyc H₂ p) (WreathIdx H₂ p d)) :=
  freeLift k (WreathCyc H₁ p) _ fun ⟨r, x⟩ ↦
    Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1)

@[simp] theorem wreathResMapF_single {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ →* H₂) (d : ℕ)
    (r : Fin (d + 1)) (x : TensorBarIdx H₁ p (d - r.val)) :
    (wreathResMapF k p φ d).hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1)) =
      Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1) := by
  simp [wreathResMapF]

private lemma mapBarIdx_cycActBar {H₁ H₂ : Type} {q m : ℕ} [NeZero q] (φ : H₁ → H₂)
    (c : Cyc q) (x : TensorBarIdx H₁ q m) :
    mapBarIdx φ (cycActBar c x) = cycActBar c (mapBarIdx φ x) := by
  have hpow : ∀ (t : ℕ) (z : TensorBarIdx H₁ q m),
      mapBarIdx φ (shiftBarIdxPow (NeZero.pos q) t z) =
        shiftBarIdxPow (NeZero.pos q) t (mapBarIdx φ z) := fun t ↦ by
    induction t with
    | zero => intro z; rfl
    | succ t ih => intro z; simp only [shiftBarIdxPow_succ, ← ih]; rfl
  exact hpow _ x

private lemma wreathResMapF_single_mul {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ →* H₂)
    (d : ℕ) (idx : WreathIdx H₁ p d) (w : WreathCyc H₁ p) (c : k) :
    (wreathResMapF k p φ d).hom (Finsupp.single idx (MonoidAlgebra.single w c)) =
      Finsupp.single ⟨idx.1, mapBarIdx φ idx.2⟩ (MonoidAlgebra.single (wreathMap p φ w) c) := by
  have hs : Finsupp.single idx (MonoidAlgebra.single w c) =
      c • (free k (WreathCyc H₁ p) (WreathIdx H₁ p d)).ρ w
        (Finsupp.single idx (MonoidAlgebra.single 1 1)) := by
    simp [Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
      MonoidAlgebra.smul_single]
  rw [hs, map_smul, Rep.hom_comm_apply, wreathResMapF_single]
  simp [Rep.resFunctor, Rep.free, Representation.ofMulAction_single, Finsupp.smul_single,
    MonoidAlgebra.smul_single]

/-- Functorial chain map between wreath resolutions induced by `φ : H₁ →* H₂`. -/
@[expose] def wreathResMap {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ →* H₂) :
    (wreathResolution k H₁ p).complex ⟶
      ((Rep.resFunctor (wreathMap p φ)).mapHomologicalComplex _).obj
        (wreathResolution k H₂ p).complex where
  f := wreathResMapF k p φ
  comm' := by
    rintro i j rfl
    rw [wreathResolution_complex_d, Functor.mapHomologicalComplex_obj_d,
      wreathResolution_complex_d]
    change wreathResMapF k p φ (j + 1) ≫
        (Rep.resFunctor (wreathMap p φ)).map (wreathDiff k H₂ p j) =
      wreathDiff k H₁ p j ≫ wreathResMapF k p φ j
    refine free_ext _ _ _ _ _ fun ⟨r, x⟩ ↦ ?_
    rw [Rep.hom_comp, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
      Representation.IntertwiningMap.comp_apply, wreathResMapF_single]
    change (wreathDiffH k H₂ p j).hom
        (Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1)) +
        (wreathDiffV k H₂ p j).hom (Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1)) =
      (wreathResMapF k p φ j).hom ((wreathDiffH k H₁ p j).hom
          (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1)) +
        (wreathDiffV k H₁ p j).hom (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1)))
    rw [map_add]
    congr 1
    · refine Fin.cases (motive := fun r : Fin (j + 2) ↦ ∀ x : TensorBarIdx H₁ p (j + 1 - r.val),
          (wreathDiffH k H₂ p j).hom
              (Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1)) =
            (wreathResMapF k p φ j).hom ((wreathDiffH k H₁ p j).hom
              (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))))
        (fun x ↦ by rw [wreathDiffH_single_zero, wreathDiffH_single_zero, map_zero])
        (fun s x ↦ by
          rw [wreathDiffH_single_succ, wreathDiffH_single_succ]
          have hinr : ∀ c : Cyc p, wreathMap p φ (SemidirectProduct.inr c) =
              SemidirectProduct.inr c := fun c ↦
            SemidirectProduct.ext (by funext i; simp [wreathMap_left]) rfl
          split_ifs
          · rw [map_sub, map_smul, wreathResMapF_single_mul, wreathResMapF_single_mul,
              map_one, hinr, mapBarIdx_cycActBar]; rfl
          · rw [map_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [map_smul, wreathResMapF_single_mul, hinr, mapBarIdx_cycActBar]; rfl) r x
    · refine Fin.lastCases (motive := fun r : Fin (j + 2) ↦ ∀ x : TensorBarIdx H₁ p (j + 1 - r.val),
          (wreathDiffV k H₂ p j).hom
              (Finsupp.single ⟨r, mapBarIdx φ x⟩ (MonoidAlgebra.single 1 1)) =
            (wreathResMapF k p φ j).hom ((wreathDiffV k H₁ p j).hom
              (Finsupp.single ⟨r, x⟩ (MonoidAlgebra.single 1 1))))
        (fun x ↦ by rw [wreathDiffV_single_last, wreathDiffV_single_last, map_zero])
        (fun s x ↦ by
          have hmr_sum : ∀ {H' : Type} [Group H'] {ι : Type} {m : ℕ} (t : Finset ι)
              (g : ι → TensorBarIdx H' p m →₀ MonoidAlgebra k (Fin p → H')),
              (∑ i ∈ t, g i).mapRange (baseToWreathMA k H' p) (map_zero _) =
                ∑ i ∈ t, (g i).mapRange (baseToWreathMA k H' p) (map_zero _) := by
            intro H' _ ι m t g
            ext idx; simp
          have hmr_smul : ∀ {H' : Type} [Group H'] {m : ℕ} (c : k)
              (u : TensorBarIdx H' p m →₀ MonoidAlgebra k (Fin p → H')),
              (c • u).mapRange (baseToWreathMA k H' p) (map_zero _) =
                c • u.mapRange (baseToWreathMA k H' p) (map_zero _) := by
            intro H' _ m c u; ext idx; simp
          have hmr_add : ∀ {H' : Type} [Group H'] {m : ℕ}
              (u₁ u₂ : TensorBarIdx H' p m →₀ MonoidAlgebra k (Fin p → H')),
              (u₁ + u₂).mapRange (baseToWreathMA k H' p) (map_zero _) =
                u₁.mapRange (baseToWreathMA k H' p) (map_zero _) +
                u₂.mapRange (baseToWreathMA k H' p) (map_zero _) := by
            intro H' _ m u₁ u₂; ext idx; simp
          have hmd_sum : ∀ {α β M ι : Type} [AddCommMonoid M] (f : α → β) (t : Finset ι)
              (g : ι → α →₀ M), Finsupp.mapDomain f (∑ i ∈ t, g i) =
                ∑ i ∈ t, Finsupp.mapDomain f (g i) := by
            intro α β M _ ι f t g
            classical
            induction t using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]
          rw [wreathDiffV_single_castSucc, wreathDiffV_single_castSucc, map_smul]
          congr 1
          rw [tensorBarDiff_single, tensorBarDiff_single, hmr_sum, hmr_sum,
            hmd_sum, hmd_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          change _ = (wreathResMapF k p φ j).hom _
          by_cases hl : 0 < x.deg l
          · have hl2 : 0 < (⟨(mapBarIdx (⇑φ) x).deg,
                (mapBarIdx (⇑φ) x).sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)),
                (mapBarIdx (⇑φ) x).tuple⟩ : TensorBarIdx H₂ p (j - s.val + 1)).deg l := hl
            have hl1 : 0 < (⟨x.deg,
                x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)),
                x.tuple⟩ : TensorBarIdx H₁ p (j - s.val + 1)).deg l := hl
            simp only [hl2, hl1, ↓reduceDIte]
            rw [hmr_smul, hmr_smul, hmr_add, hmr_add,
              Finsupp.mapRange_single, Finsupp.mapRange_single,
              baseToWreathMA_single, baseToWreathMA_single, hmr_sum, hmr_sum,
              Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
              Finsupp.mapDomain_add, Finsupp.mapDomain_add,
              Finsupp.mapDomain_single, Finsupp.mapDomain_single,
              hmd_sum, hmd_sum,
              map_smul, map_add, map_sum, wreathResMapF_single_mul]
            congr 1; congr 1
            · congr 1
              · congr 1
                refine (TensorBarIdx.ext_iff' _ _).2 ⟨rfl, ?_⟩
                refine Function.hfunext rfl fun a b hab ↦ ?_
                obtain rfl : a = b := eq_of_heq hab
                by_cases hal : a = l
                · subst hal
                  conv_lhs => rw [updateBarIdx_tuple_self]
                  conv_rhs => dsimp only; rw [mapBarIdx_tuple, updateBarIdx_tuple_self]
                  rfl
                · conv_lhs => rw [updateBarIdx_tuple_of_ne _ _ _ _ hal]
                  conv_rhs => dsimp only; rw [mapBarIdx_tuple, updateBarIdx_tuple_of_ne _ _ _ _ hal]
                  rfl
              · congr 1; apply SemidirectProduct.ext
                · funext a; rw [wreathMap_left]
                  by_cases hal : a = l
                  · subst hal
                    change Pi.mulSingle (M := fun _ : Fin p ↦ H₂) a _ a =
                      φ (Pi.mulSingle (M := fun _ : Fin p ↦ H₁) a _ a)
                    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]; rfl
                  · simp [Pi.mulSingle_eq_of_ne hal]
                · rfl
            · have hcn : ∀ {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 1) → H₁) (i : Fin n),
                  k.contractNth (· * ·) (φ ∘ v) i = φ (k.contractNth (· * ·) v i) := fun k v i ↦ by
                rcases lt_trichotomy i.val k.val with h1 | h2 | h3
                · rw [Fin.contractNth_apply_of_lt _ _ _ _ h1,
                    Fin.contractNth_apply_of_lt _ _ _ _ h1]; rfl
                · rw [Fin.contractNth_apply_of_eq _ _ _ _ h2,
                    Fin.contractNth_apply_of_eq _ _ _ _ h2, map_mul]; rfl
                · rw [Fin.contractNth_apply_of_gt _ _ _ _ h3,
                    Fin.contractNth_apply_of_gt _ _ _ _ h3]; rfl
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finsupp.mapRange_single, baseToWreathMA_single, Finsupp.mapDomain_single,
                Finsupp.mapRange_single, baseToWreathMA_single, Finsupp.mapDomain_single,
                wreathResMapF_single_mul]
              congr 1
              · congr 1
                refine (TensorBarIdx.ext_iff' _ _).2 ⟨rfl, ?_⟩
                refine Function.hfunext rfl fun a b hab ↦ ?_
                obtain rfl : a = b := eq_of_heq hab
                by_cases hal : a = l
                · subst hal
                  conv_lhs => rw [updateBarIdx_tuple_self]
                  conv_rhs => dsimp only; rw [mapBarIdx_tuple, updateBarIdx_tuple_self]
                  refine Function.hfunext rfl fun u v huv ↦ ?_
                  obtain rfl : u = v := eq_of_heq huv
                  refine heq_of_eq ?_
                  exact hcn m (x.tuple a ∘ Fin.cast _) (Fin.cast _ u)
                · conv_lhs => rw [updateBarIdx_tuple_of_ne _ _ _ _ hal]
                  conv_rhs => dsimp only; rw [mapBarIdx_tuple, updateBarIdx_tuple_of_ne _ _ _ _ hal]
                  rfl
              · congr 1; apply SemidirectProduct.ext
                · funext a; simp
                · rfl
          · have hl2 : ¬ 0 < (⟨(mapBarIdx (⇑φ) x).deg,
                (mapBarIdx (⇑φ) x).sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)),
                (mapBarIdx (⇑φ) x).tuple⟩ : TensorBarIdx H₂ p (j - s.val + 1)).deg l := hl
            have hl1 : ¬ 0 < (⟨x.deg,
                x.sum_deg.trans (Nat.succ_sub (Nat.le_of_lt_succ s.2)),
                x.tuple⟩ : TensorBarIdx H₁ p (j - s.val + 1)).deg l := hl
            simp only [hl2, hl1, ↓reduceDIte, Finsupp.mapRange_zero, Finsupp.mapDomain_zero,
              map_zero]) r x

theorem wreathResMap_f_zero_comp_π {H₁ H₂ : Type} [Group H₁] [Group H₂] (φ : H₁ →* H₂) :
    (wreathResMap k p φ).f 0 ≫
        (Rep.resFunctor (wreathMap p φ)).map ((wreathResolution k H₂ p).π.f 0) =
      (wreathResolution k H₁ p).π.f 0 := by
  rw [wreathResolution_π_f_zero, wreathResolution_π_f_zero]
  change wreathResMapF k p φ 0 ≫ (Rep.resFunctor (wreathMap p φ)).map (wreathAug k H₂ p) =
    wreathAug k H₁ p
  refine free_ext _ _ _ _ _ fun ⟨r, x⟩ ↦ ?_
  obtain rfl : r = 0 := Fin.eq_zero r
  change (wreathAug k H₂ p).hom ((wreathResMapF k p φ 0).hom
      (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1))) =
    (wreathAug k H₁ p).hom (Finsupp.single ⟨0, x⟩ (MonoidAlgebra.single 1 1))
  rw [wreathResMapF_single, wreathAug_single_one, wreathAug_single_one]

end ChainMaps

section GroundAndSharpness

/-- Ground witness for `WreathResHomotopy`: `baseToWreath` preserves the degree-`0` augmentation
for `H = Cyc 2`, `p = 2`, `k = ZMod 2`. -/
theorem ground_and_sharpness_wreathResHomotopy :
    (baseToWreath (ZMod 2) (Cyc 2) 2).f 0 ≫
        (Rep.resFunctor (wreathBaseIncl (Cyc 2) 2)).map
          ((wreathResolution (ZMod 2) (Cyc 2) 2).π.f 0) =
      (tensorBarResolution (ZMod 2) (Cyc 2) 2).π.f 0 :=
  baseToWreath_f_zero_comp_π (ZMod 2) (Cyc 2) 2

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.WreathResHomotopy
