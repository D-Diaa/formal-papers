/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BruhatMonomial
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.EquivariantHaarDistributions
public import PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker.UnipotentUnimodularity
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.LinearHaarMeasure
public import PaperLib.RepresentationTheory.PadicGL.Defs

import PaperLib.Algebra.KTheory.BruhatBimodule

/-!
# Bruhat Cell Stratification and Relevant Monomials on `GL_n(F)`

This module develops the topological and combinatorial properties of the Bruhat decomposition
`GL (Fin n) F = ⨆ w, B_n w B_n` over a non-Archimedean local field `F`:

* Borel bi-multiplication formulas `bruhatCoords_mul_leftBorel` and `bruhatCoords_mul_rightBorel`
  for `bruhatPerm` and `bruhatDiag`.
* Local closedness (`isLocallyClosed_bruhatCellSet`), the frontier inclusion
  (`bruhatCellSet_frontier`), and continuity of `bruhatDiag` on each Bruhat cell
  (`continuous_bruhatDiag_bruhatCellSet`) via the Baire open map theorem.
* The dual Weyl involution `gkWeylInv w := revPerm * w⁻¹ * revPerm`, the relevant monomial
  predicate `IsRelevantMonomial w`, block constancy `ConstOnRelevantBlocks w d`, and the
  block-anti-diagonal characterization `gkWeylInv_eq_self_of_isRelevantMonomial`.

## Main definitions

* `bruhatCellSet`: the Bruhat cell `{g : GL (Fin n) F | bruhatPerm g = w}`.
* `gkWeylInv`: the dual Weyl involution `Fin.revPerm * w⁻¹ * Fin.revPerm`.
* `IsRelevantMonomial`: simple-root preservation condition for a permutation `w`.
* `ConstOnRelevantBlocks`: constancy of a torus element on increasing runs of `w`.

## Main results

* `isLocallyClosed_bruhatCellSet`, `bruhatCellSet_frontier`,
  `continuous_bruhatDiag_bruhatCellSet`: topological Bruhat stratification and continuous torus
  projection on each cell.
* `gkWeylInv_eq_self_of_isRelevantMonomial`: every relevant monomial is fixed by `gkWeylInv` and
  decomposes into block-anti-diagonal increasing runs.

## References

* I. M. Gelfand and D. A. Kazhdan, *Representations of the group `GL(n, K)` where `K` is a local
  field*, in *Lie Groups and their Representations*, Halsted Press, New York, 1975, 95–118.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)`, where `F` is a
  local non-Archimedean field*, Russian Math. Surveys **31** (1976), no. 3, 1–68, §6.
-/

public section

open Function Matrix Filter
open scoped Pointwise Topology

namespace PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker

universe u

section BruhatStratification

theorem isClosed_upperTriangularGroup (F : Type*) [Field F] [TopologicalSpace F]
    [T2Space F] (n : ℕ) :
    IsClosed (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  have heq : (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : j < i), {g : GL (Fin n) F | g.val i j = 0} := by
    ext g; simp only [SetLike.mem_coe, TauCeti.UpperTriangularGroup.mem_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun h i j hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

theorem bruhatCoords_mul_rightBorel {F : Type*} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (g : GL (Fin n) F) (b : TauCeti.upperTriangularGroup (Fin n) F) :
    Algebra.KTheory.bruhatPerm (g * (b : GL (Fin n) F)) = Algebra.KTheory.bruhatPerm g ∧
      ∃ t : Fin n → Fˣ,
        (b : GL (Fin n) F) = TauCeti.diagGL t *
          ((GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose.2 :
            GL (Fin n) F) ∧
        Algebra.KTheory.bruhatDiag (g * (b : GL (Fin n) F)) =
          Algebra.KTheory.bruhatDiag g * t := by
  classical
  have hspec := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose_spec.1
  let p := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose
  let t : Fin n → Fˣ := p.1
  let u₂ : TauCeti.upperUnitriangularGroup (Fin n) F := p.2
  have hb : (b : GL (Fin n) F) = TauCeti.diagGL t * (u₂ : GL (Fin n) F) := hspec
  let u₁ : TauCeti.upperUnitriangularGroup (Fin n) F := Algebra.KTheory.bruhatRightUnip g
  have hconj : (TauCeti.diagGL t)⁻¹ * (u₁ : GL (Fin n) F) * TauCeti.diagGL t ∈
      TauCeti.upperUnitriangularGroup (Fin n) F := by
    rw [TauCeti.UpperUnitriangularGroup.mem_iff, Matrix.isUpperUnitriangular_def]
    have hu₁ := TauCeti.UpperUnitriangularGroup.mem_iff.mp u₁.2
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · change (((TauCeti.diagGL t)⁻¹ * (u₁ : GL (Fin n) F) * TauCeti.diagGL t).val) i j = 0
      rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hu₁.isUpperTriangular hij, mul_zero, zero_mul]
    · change (((TauCeti.diagGL t)⁻¹ * (u₁ : GL (Fin n) F) * TauCeti.diagGL t).val) i i = 1
      rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hu₁.apply_diag i]
      simp
  let u' : TauCeti.upperUnitriangularGroup (Fin n) F :=
    ⟨(TauCeti.diagGL t)⁻¹ * (u₁ : GL (Fin n) F) * TauCeti.diagGL t, hconj⟩ * u₂
  have hfac : g * (b : GL (Fin n) F) =
      (Algebra.KTheory.bruhatLeftUnip g : GL (Fin n) F) *
        Algebra.KTheory.titsWeyl F n (Algebra.KTheory.bruhatPerm g) *
        TauCeti.diagGL (Algebra.KTheory.bruhatDiag g * t) * (u' : GL (Fin n) F) := by
    nth_rw 1 [Algebra.KTheory.bruhat_spec g]
    rw [hb, map_mul]
    have hu' : (u' : GL (Fin n) F) =
        ((TauCeti.diagGL t)⁻¹ * (Algebra.KTheory.bruhatRightUnip g : GL (Fin n) F) *
          TauCeti.diagGL t) * (u₂ : GL (Fin n) F) := rfl
    rw [hu']
    group
  obtain ⟨hw, hd, -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
  exact ⟨hw, t, hb, hd⟩

theorem bruhatCoords_mul_leftBorel {F : Type*} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (b : TauCeti.upperTriangularGroup (Fin n) F) (g : GL (Fin n) F) :
    Algebra.KTheory.bruhatPerm ((b : GL (Fin n) F) * g) = Algebra.KTheory.bruhatPerm g ∧
      ∃ t : Fin n → Fˣ,
        (b : GL (Fin n) F) = TauCeti.diagGL t *
          ((GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose.2 :
            GL (Fin n) F) ∧
        Algebra.KTheory.bruhatDiag ((b : GL (Fin n) F) * g) =
          (t ∘ ⇑(Algebra.KTheory.bruhatPerm g)) * Algebra.KTheory.bruhatDiag g := by
  classical
  let p := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose
  have hb : (b : GL (Fin n) F) = TauCeti.diagGL p.1 * (p.2 : GL (Fin n) F) :=
    (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose_spec.1
  obtain ⟨-, -, -, -, -, hw₁, hd₁, -, -⟩ := Algebra.KTheory.exists_bruhat_leftUpper p.2 g
  let M₁ : GL (Fin n) F := (p.2 : GL (Fin n) F) * g
  let w := Algebra.KTheory.bruhatPerm g
  have hM₁_w : Algebra.KTheory.bruhatPerm M₁ = w := hw₁
  have hM₁_d : Algebra.KTheory.bruhatDiag M₁ = Algebra.KTheory.bruhatDiag g := hd₁
  let j₁ := Algebra.KTheory.bruhatLeftUnip M₁
  have hj_conj : TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹ ∈
      TauCeti.unitriangularInversionGroup F w := by
    rw [TauCeti.mem_unitriangularInversionGroup_iff]
    have hj₁_mem := TauCeti.mem_unitriangularInversionGroup_iff.mp j₁.2
    refine ⟨?_, fun i j hij hinv ↦ ?_⟩
    · rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · change (TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹).val i j = 0
        rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
          Matrix.mul_diagonal, Matrix.diagonal_mul, hj₁_mem.1.isUpperTriangular hij, mul_zero,
          zero_mul]
      · change (TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹).val i i = 1
        rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
          Matrix.mul_diagonal, Matrix.diagonal_mul, hj₁_mem.1.apply_diag i]
        simp
    · change (TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹).val i j = 0
      rw [Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe, TauCeti.diagGL_coe,
        Matrix.mul_diagonal, Matrix.diagonal_mul,
        hj₁_mem.2 i j hij (by simpa only [hM₁_w] using hinv), mul_zero, zero_mul]
  have hfac : (b : GL (Fin n) F) * g =
      ((⟨TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹, hj_conj⟩ :
          TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
        Algebra.KTheory.titsWeyl F n w *
        TauCeti.diagGL ((p.1 ∘ ⇑w) * Algebra.KTheory.bruhatDiag g) *
        (Algebra.KTheory.bruhatRightUnip M₁ : GL (Fin n) F) := by
    calc (b : GL (Fin n) F) * g
        = TauCeti.diagGL p.1 * M₁ := by rw [hb, mul_assoc]
      _ = TauCeti.diagGL p.1 * ((j₁ : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w *
            TauCeti.diagGL (Algebra.KTheory.bruhatDiag g) *
            (Algebra.KTheory.bruhatRightUnip M₁ : GL (Fin n) F)) := by
          nth_rw 1 [Algebra.KTheory.bruhat_spec M₁]
          dsimp only [j₁]
          simp only [hM₁_w, hM₁_d]
      _ = (TauCeti.diagGL p.1 * (j₁ : GL (Fin n) F) * (TauCeti.diagGL p.1)⁻¹) *
            Algebra.KTheory.titsWeyl F n w *
            ((Algebra.KTheory.titsWeyl F n w)⁻¹ * TauCeti.diagGL p.1 *
              Algebra.KTheory.titsWeyl F n w) *
            TauCeti.diagGL (Algebra.KTheory.bruhatDiag g) *
            (Algebra.KTheory.bruhatRightUnip M₁ : GL (Fin n) F) := by group
      _ = _ := by
          rw [Algebra.KTheory.titsWeyl_inv_conj_diagGL, TauCeti.diagGL.map_mul]
          simp only [mul_assoc]
  obtain ⟨hw, hd, -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
  exact ⟨hw, p.1, hb, hd⟩

theorem bruhatCoords_biUnip_smul {F : Type*} [Field F] [Nontrivial Fˣ] {n : ℕ}
    (u₁ u₂ : AutomorphicForm.maxUnipotentSubgroup F n) (g : GL (Fin n) F) :
    Algebra.KTheory.bruhatPerm ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)⁻¹) =
        Algebra.KTheory.bruhatPerm g ∧
      Algebra.KTheory.bruhatDiag ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)⁻¹) =
        Algebra.KTheory.bruhatDiag g := by
  have hu₁_ut : (u₁ : GL (Fin n) F) ∈ TauCeti.upperUnitriangularGroup (Fin n) F :=
    (upperUnitriangularGroup_eq_maxUnipotentSubgroup F n).symm ▸ u₁.2
  have hu₂_ut : (u₂ : GL (Fin n) F)⁻¹ ∈ TauCeti.upperUnitriangularGroup (Fin n) F :=
    inv_mem ((upperUnitriangularGroup_eq_maxUnipotentSubgroup F n).symm ▸ u₂.2)
  have hb₁ : (u₁ : GL (Fin n) F) ∈ TauCeti.upperTriangularGroup (Fin n) F :=
    TauCeti.UpperTriangularGroup.mem_iff.mpr
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₁_ut).isUpperTriangular
  have hb₂ : (u₂ : GL (Fin n) F)⁻¹ ∈ TauCeti.upperTriangularGroup (Fin n) F :=
    TauCeti.UpperTriangularGroup.mem_iff.mpr
      (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu₂_ut).isUpperTriangular
  let b₁ : TauCeti.upperTriangularGroup (Fin n) F := ⟨u₁.1, hb₁⟩
  let b₂ : TauCeti.upperTriangularGroup (Fin n) F := ⟨u₂.1⁻¹, hb₂⟩
  change Algebra.KTheory.bruhatPerm ((b₁ : GL (Fin n) F) * g * (b₂ : GL (Fin n) F)) = _ ∧ _
  have hu₁ : (b₁ : GL (Fin n) F) = TauCeti.diagGL (1 : Fin n → Fˣ) *
      ((⟨u₁.1, hu₁_ut⟩ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    simp [b₁]
  have hu₂ : (b₂ : GL (Fin n) F) = TauCeti.diagGL (1 : Fin n → Fˣ) *
      ((⟨u₂.1⁻¹, hu₂_ut⟩ : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by
    simp [b₂]
  have hp₁ := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₁).choose_spec.2
    (1, ⟨u₁.1, hu₁_ut⟩) hu₁
  have hp₂ := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₂).choose_spec.2
    (1, ⟨u₂.1⁻¹, hu₂_ut⟩) hu₂
  obtain ⟨hwR, t₂, ht₂_eq, hdR⟩ := bruhatCoords_mul_rightBorel g b₂
  obtain ⟨hwL, t₁, ht₁_eq, hdL⟩ := bruhatCoords_mul_leftBorel b₁ (g * (b₂ : GL (Fin n) F))
  have ht₁ : t₁ = 1 := congrArg Prod.fst
    (((GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₁).choose_spec.2
      (t₁, _) ht₁_eq).trans hp₁.symm)
  have ht₂ : t₂ = 1 := congrArg Prod.fst
    (((GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₂).choose_spec.2
      (t₂, _) ht₂_eq).trans hp₂.symm)
  rw [mul_assoc]
  refine ⟨hwL.trans hwR, ?_⟩
  rw [hdL, ht₁, hdR, ht₂]
  ext i; simp

/-- The Bruhat cell `B_n w B_n` in `GL (Fin n) F`. -/
@[expose] def bruhatCellSet (F : Type*) [Field F] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Set (GL (Fin n) F) :=
  {g : GL (Fin n) F | Algebra.KTheory.bruhatPerm g = w}

lemma mem_bruhatCellSet_iff {F : Type*} [Field F] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {g : GL (Fin n) F} :
    g ∈ bruhatCellSet F n w ↔ Algebra.KTheory.bruhatPerm g = w := Iff.rfl

@[instance_reducible] private def biBorelAction (F : Type*) [Field F] (n : ℕ) :
    MulAction (TauCeti.upperTriangularGroup (Fin n) F ×
      TauCeti.upperTriangularGroup (Fin n) F) (GL (Fin n) F) where
  smul b g := (b.1 : GL (Fin n) F) * g * (b.2 : GL (Fin n) F)⁻¹
  one_smul g := by
    change ((1 : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) * g *
      ((1 : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)⁻¹ = g
    simp
  mul_smul b₁ b₂ g := by
    change (((b₁.1 * b₂.1 : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) * g *
        ((b₁.2 * b₂.2 : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)⁻¹) =
      (b₁.1 : GL (Fin n) F) * ((b₂.1 : GL (Fin n) F) * g * (b₂.2 : GL (Fin n) F)⁻¹) *
        (b₁.2 : GL (Fin n) F)⁻¹
    simp only [Subgroup.coe_mul, _root_.mul_inv_rev, mul_assoc]

private lemma nontrivial_units_of_localField (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Nontrivial Fˣ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let lam : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd fun _ ↦ 1
  have hval := GeneralLinearSatakeHecke.normalizedValuation_det_cartanDiag hπ lam
  refine ⟨⟨Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.cartanDiag π lam), 1, ?_⟩⟩
  intro heq
  have h1 := congrArg (TauCeti.normalizedValuation F) heq
  rw [hval, map_one] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simp [lam] at h2

theorem bruhatCellSet_eq_range_biBorel {F : Type*} [Field F] [Nontrivial Fˣ] (n : ℕ)
    (w : Equiv.Perm (Fin n)) :
    bruhatCellSet F n w = Set.range (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
        TauCeti.upperTriangularGroup (Fin n) F ↦
      (b.1 : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w * (b.2 : GL (Fin n) F)⁻¹) := by
  ext g; constructor
  · intro hg
    obtain ⟨w', d, j, u, hfac⟩ := Algebra.KTheory.exists_titsBruhat g
    obtain ⟨hw, -, -, -⟩ := Algebra.KTheory.bruhatCoords_eq_of_eq hfac
    have hww : w' = w := hw.symm.trans hg
    subst hww
    have hjB : (j : GL (Fin n) F) ∈ TauCeti.upperTriangularGroup (Fin n) F :=
      TauCeti.UpperTriangularGroup.mem_iff.mpr
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp
          (TauCeti.unitriangularInversionGroup_le_upperUnitriangularGroup _ j.2)).isUpperTriangular
    have hduB : (TauCeti.diagGL d * (u : GL (Fin n) F))⁻¹ ∈
        TauCeti.upperTriangularGroup (Fin n) F := by
      refine inv_mem (mul_mem (TauCeti.UpperTriangularGroup.mem_iff.mpr fun i j hij ↦ ?_)
        (TauCeti.UpperTriangularGroup.mem_iff.mpr
          (TauCeti.UpperUnitriangularGroup.mem_iff.mp u.2).isUpperTriangular))
      rw [TauCeti.diagGL_apply, ite_eq_right_iff]
      exact fun h ↦ absurd h hij.ne'
    refine ⟨(⟨j.1, hjB⟩, ⟨(TauCeti.diagGL d * (u : GL (Fin n) F))⁻¹, hduB⟩), ?_⟩
    change (j : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w' *
        ((TauCeti.diagGL d * (u : GL (Fin n) F))⁻¹)⁻¹ = g
    rw [inv_inv, ← mul_assoc, hfac]
  · rintro ⟨⟨b₁, b₂⟩, rfl⟩
    change Algebra.KTheory.bruhatPerm ((b₁ : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w *
      ((b₂⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)) = w
    rw [(bruhatCoords_mul_rightBorel ((b₁ : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w)
        b₂⁻¹).1,
      (bruhatCoords_mul_leftBorel b₁ (Algebra.KTheory.titsWeyl F n w)).1]
    have h1 : Algebra.KTheory.titsWeyl F n w =
        ((1 : TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
          Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL (1 : Fin n → Fˣ) *
          ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
    exact (Algebra.KTheory.bruhatCoords_eq_of_eq h1).1

theorem isLocallyClosed_bruhatCellSet {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    IsLocallyClosed (bruhatCellSet F n w) := by
  have := nontrivial_units_of_localField F
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := sigmaCompactSpace_gl (F := F) n
  have hBc : IsClosed (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) :=
    isClosed_upperTriangularGroup F n
  have : LocallyCompactSpace (TauCeti.upperTriangularGroup (Fin n) F) := hBc.locallyCompactSpace
  have : SecondCountableTopology (GL (Fin n) F) :=
    PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
  have : SecondCountableTopology (TauCeti.upperTriangularGroup (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology
      {x : GL (Fin n) F // x ∈ (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F))})
  have : SigmaCompactSpace (TauCeti.upperTriangularGroup (Fin n) F) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have haux : ∀ [MulAction (TauCeti.upperTriangularGroup (Fin n) F ×
      TauCeti.upperTriangularGroup (Fin n) F) (GL (Fin n) F)],
      (∀ (b : TauCeti.upperTriangularGroup (Fin n) F × TauCeti.upperTriangularGroup (Fin n) F)
        (g : GL (Fin n) F),
        b • g = (b.1 : GL (Fin n) F) * g * (b.2 : GL (Fin n) F)⁻¹) →
      IsLocallyClosed (bruhatCellSet F n w) := by
    intro _ hsmul
    exact isLocallyClosed_orbit_of_finite_orbits
      (G := TauCeti.upperTriangularGroup (Fin n) F × TauCeti.upperTriangularGroup (Fin n) F)
      (fun b ↦ by
        have heq : (fun z : GL (Fin n) F ↦ b • z) =
            fun z ↦ (b.1 : GL (Fin n) F) * z * (b.2 : GL (Fin n) F)⁻¹ := funext (hsmul b)
        rw [heq]
        exact (continuous_const.mul continuous_id).mul continuous_const)
      (fun g ↦ by
        have heq : (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
              TauCeti.upperTriangularGroup (Fin n) F ↦ b • g) =
            fun b ↦ (b.1 : GL (Fin n) F) * g * (b.2 : GL (Fin n) F)⁻¹ :=
          funext fun b ↦ hsmul b g
        rw [heq]
        exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
          ((continuous_subtype_val.comp continuous_snd).inv))
      (bruhatCellSet F n)
      (fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂))
      (by ext g; simp [bruhatCellSet])
      (fun w' ↦ ⟨Algebra.KTheory.titsWeyl F n w', by
        rw [bruhatCellSet_eq_range_biBorel]
        ext z; simp [hsmul, eq_comm]⟩)
      w
  exact @haux (biBorelAction F n) (fun _ _ ↦ rfl)

theorem bruhatCellSet_frontier {F : Type*} [Field F] [Nontrivial Fˣ] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n))
    (hne : (bruhatCellSet F n w₁ ∩ closure (bruhatCellSet F n w₂)).Nonempty) :
    bruhatCellSet F n w₁ ⊆ closure (bruhatCellSet F n w₂) := by
  obtain ⟨x, hx₁, hx₂⟩ := hne
  intro y hy₁
  rw [bruhatCellSet_eq_range_biBorel] at hx₁ hy₁
  obtain ⟨a, ha⟩ := hx₁
  obtain ⟨b, hb⟩ := hy₁
  let e : GL (Fin n) F ≃ₜ GL (Fin n) F :=
    { toFun := fun g ↦ ((b * a⁻¹).1 : GL (Fin n) F) * g * ((b * a⁻¹).2 : GL (Fin n) F)⁻¹
      invFun := fun g ↦ ((a * b⁻¹).1 : GL (Fin n) F) * g * ((a * b⁻¹).2 : GL (Fin n) F)⁻¹
      left_inv := fun g ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Subgroup.coe_mul,
          Subgroup.coe_inv, _root_.mul_inv_rev]
        group
      right_inv := fun g ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Subgroup.coe_mul,
          Subgroup.coe_inv, _root_.mul_inv_rev]
        group
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  have he_img : e '' bruhatCellSet F n w₂ = bruhatCellSet F n w₂ := by
    ext z; simp only [Set.mem_image, bruhatCellSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, heu⟩ ↦ ?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rw [← heu]
      change Algebra.KTheory.bruhatPerm (((b * a⁻¹).1 : GL (Fin n) F) * u *
        (((b * a⁻¹).2⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)) = w₂
      rw [(bruhatCoords_mul_rightBorel _ _).1, (bruhatCoords_mul_leftBorel _ _).1, hu]
    · change Algebra.KTheory.bruhatPerm (((a * b⁻¹).1 : GL (Fin n) F) * z *
        (((a * b⁻¹).2⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)) = w₂
      rw [(bruhatCoords_mul_rightBorel _ _).1, (bruhatCoords_mul_leftBorel _ _).1, hz]
  have hy_eq : e x = y := by
    change ((b * a⁻¹).1 : GL (Fin n) F) * x * ((b * a⁻¹).2 : GL (Fin n) F)⁻¹ = y
    rw [← ha, ← hb]
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, Subgroup.coe_mul,
      Subgroup.coe_inv, _root_.mul_inv_rev]
    group
  rw [← hy_eq, ← he_img, ← e.image_closure]
  exact ⟨x, hx₂, rfl⟩

theorem continuous_bruhatDiag_bruhatCellSet {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Continuous (fun g : bruhatCellSet F n w ↦ Algebra.KTheory.bruhatDiag g.1) := by
  have := nontrivial_units_of_localField F
  have := PaperLib.ZelevinskyLanglands.instT2SpaceGL (F := F) n
  have := PaperLib.ZelevinskyLanglands.instLocallyCompactSpaceGL (F := F) n
  have := sigmaCompactSpace_gl (F := F) n
  have hBc : IsClosed (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) :=
    isClosed_upperTriangularGroup F n
  have : LocallyCompactSpace (TauCeti.upperTriangularGroup (Fin n) F) := hBc.locallyCompactSpace
  have : SecondCountableTopology (GL (Fin n) F) :=
    PaperLib.ZelevinskyLanglands.instSecondCountableTopologyGL (F := F) n
  have : SecondCountableTopology (TauCeti.upperTriangularGroup (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology
      {x : GL (Fin n) F // x ∈ (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F))})
  have : SigmaCompactSpace (TauCeti.upperTriangularGroup (Fin n) F) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : LocallyCompactSpace (bruhatCellSet F n w) :=
    (isLocallyClosed_bruhatCellSet n w).locallyCompactSpace
  have hBH : ∀ (b : TauCeti.upperTriangularGroup (Fin n) F ×
      TauCeti.upperTriangularGroup (Fin n) F) {g : GL (Fin n) F},
      g ∈ bruhatCellSet F n w → (biBorelAction F n).smul b g ∈ bruhatCellSet F n w := by
    intro b g hg
    change Algebra.KTheory.bruhatPerm
      ((b.1 : GL (Fin n) F) * g * ((b.2⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) :
        GL (Fin n) F)) = w
    rw [(bruhatCoords_mul_rightBorel ((b.1 : GL (Fin n) F) * g) b.2⁻¹).1,
      (bruhatCoords_mul_leftBorel b.1 g).1, hg]
  have haux : ∀ [MulAction (TauCeti.upperTriangularGroup (Fin n) F ×
      TauCeti.upperTriangularGroup (Fin n) F) (GL (Fin n) F)]
      [MulAction (TauCeti.upperTriangularGroup (Fin n) F ×
        TauCeti.upperTriangularGroup (Fin n) F) (bruhatCellSet F n w)],
      (∀ (b : TauCeti.upperTriangularGroup (Fin n) F × TauCeti.upperTriangularGroup (Fin n) F)
        (y : bruhatCellSet F n w), (b • y : bruhatCellSet F n w).1 =
        (b.1 : GL (Fin n) F) * y.1 * (b.2 : GL (Fin n) F)⁻¹) →
      Continuous (fun g : bruhatCellSet F n w ↦ Algebra.KTheory.bruhatDiag g.1) := by
    intro _ _ hsmul_eq
    let w0 : bruhatCellSet F n w := ⟨Algebra.KTheory.titsWeyl F n w, by
      change Algebra.KTheory.bruhatPerm (Algebra.KTheory.titsWeyl F n w) = w
      have h1 : Algebra.KTheory.titsWeyl F n w =
          ((1 : TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
            Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL (1 : Fin n → Fˣ) *
            ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
      exact (Algebra.KTheory.bruhatCoords_eq_of_eq h1).1⟩
    have htrans : ∀ y : bruhatCellSet F n w,
        ∃ b : TauCeti.upperTriangularGroup (Fin n) F × TauCeti.upperTriangularGroup (Fin n) F,
          b • w0 = y := fun y ↦ by
      obtain ⟨b, hb⟩ := (bruhatCellSet_eq_range_biBorel n w).subset y.2
      exact ⟨b, Subtype.ext (by rw [hsmul_eq]; exact hb)⟩
    have hopen := isOpenMap_orbit_of_sigmaCompact
      (G := TauCeti.upperTriangularGroup (Fin n) F × TauCeti.upperTriangularGroup (Fin n) F)
      (fun b ↦ by
        have heq : (fun y : bruhatCellSet F n w ↦ b • y) =
            fun y ↦ ⟨(b.1 : GL (Fin n) F) * y.1 * (b.2 : GL (Fin n) F)⁻¹,
              hBH b y.2⟩ := funext fun y ↦ Subtype.ext (hsmul_eq b y)
        rw [heq]
        exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
      (fun y ↦ by
        have heq : (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
              TauCeti.upperTriangularGroup (Fin n) F ↦ b • y) =
            fun b ↦ ⟨(b.1 : GL (Fin n) F) * y.1 * (b.2 : GL (Fin n) F)⁻¹,
              hBH b y.2⟩ := funext fun b ↦ Subtype.ext (hsmul_eq b y)
        rw [heq]
        exact (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
          ((continuous_subtype_val.comp continuous_snd).inv)).subtype_mk _)
      w0 htrans
    have hcont_orb : Continuous (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
        TauCeti.upperTriangularGroup (Fin n) F ↦ b • w0) := by
      have heq : (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
            TauCeti.upperTriangularGroup (Fin n) F ↦ b • w0) =
          fun b ↦ ⟨(b.1 : GL (Fin n) F) * w0.1 * (b.2 : GL (Fin n) F)⁻¹,
            hBH b w0.2⟩ := funext fun b ↦ Subtype.ext (hsmul_eq b w0)
      rw [heq]
      exact (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        ((continuous_subtype_val.comp continuous_snd).inv)).subtype_mk _
    have hsurj : Function.Surjective (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
        TauCeti.upperTriangularGroup (Fin n) F ↦ b • w0) := fun y ↦ htrans y
    have hq : Topology.IsQuotientMap (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
        TauCeti.upperTriangularGroup (Fin n) F ↦ b • w0) :=
      hopen.isQuotientMap hcont_orb hsurj
    rw [hq.continuous_iff]
    let bDiag : TauCeti.upperTriangularGroup (Fin n) F → (Fin n → Fˣ) := fun b i ↦
      ⟨b.1.val i i, b.1.inv i i,
        by
          have h := congrFun (congrFun b.1.val_inv i) i
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
          have h_ut := TauCeti.UpperTriangularGroup.mem_iff.mp b.2
          have hi_ut : ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) :
              GL (Fin n) F).val.IsUpperTriangular :=
            TauCeti.UpperTriangularGroup.mem_iff.mp (inv_mem b.2)
          have hinv_eq : ∀ a b' : Fin n, b.1.inv a b' =
              ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F).val a b' :=
            fun _ _ ↦ rfl
          have hsum : ∑ k : Fin n, b.1.val i k * b.1.inv k i = b.1.val i i * b.1.inv i i := by
            refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [h_ut hlt, zero_mul]
            · rw [hinv_eq, hi_ut hgt, mul_zero]
          exact hsum ▸ h,
        by
          have h := congrFun (congrFun b.1.inv_val i) i
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
          have h_ut := TauCeti.UpperTriangularGroup.mem_iff.mp b.2
          have hi_ut : ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) :
              GL (Fin n) F).val.IsUpperTriangular :=
            TauCeti.UpperTriangularGroup.mem_iff.mp (inv_mem b.2)
          have hinv_eq : ∀ a b' : Fin n, b.1.inv a b' =
              ((b⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F).val a b' :=
            fun _ _ ↦ rfl
          have hsum : ∑ k : Fin n, b.1.inv i k * b.1.val k i = b.1.inv i i * b.1.val i i := by
            refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [hinv_eq, hi_ut hlt, zero_mul]
            · rw [h_ut hgt, mul_zero]
          exact hsum ▸ h⟩
    have hbDiag_cont : Continuous bDiag := continuous_pi fun i ↦
      Units.continuous_iff.mpr
        ⟨(Units.continuous_val.matrix_elem i i).comp continuous_subtype_val,
         (Units.continuous_coe_inv.matrix_elem i i).comp continuous_subtype_val⟩
    have hbDiag_eq : ∀ b : TauCeti.upperTriangularGroup (Fin n) F,
        (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose.1 =
          bDiag b := by
      intro b
      have hb := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose_spec.1
      let p := (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b).choose
      ext i
      have h := congrArg (fun g : GL (Fin n) F ↦ g.val i i) hb
      have hu := TauCeti.UpperUnitriangularGroup.mem_iff.mp p.2.2
      change b.1.val i i = (TauCeti.diagGL p.1 * (p.2 : GL (Fin n) F)).val i i at h
      rw [Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, hu.apply_diag i, mul_one] at h
      exact h.symm
    have hcomp_eq : ((fun g : bruhatCellSet F n w ↦ Algebra.KTheory.bruhatDiag g.1) ∘
          (fun b : TauCeti.upperTriangularGroup (Fin n) F ×
            TauCeti.upperTriangularGroup (Fin n) F ↦ b • w0)) =
        fun b ↦ (bDiag b.1 ∘ ⇑w) * (bDiag b.2)⁻¹ := by
      funext ⟨b₁, b₂⟩
      simp only [Function.comp_apply]
      rw [hsmul_eq (b₁, b₂) w0]
      change Algebra.KTheory.bruhatDiag
        ((b₁ : GL (Fin n) F) * Algebra.KTheory.titsWeyl F n w *
          ((b₂⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F)) = _
      obtain ⟨hwR, t₂, ht₂_eq, hdR⟩ :=
        bruhatCoords_mul_rightBorel (Algebra.KTheory.titsWeyl F n w) b₂⁻¹
      obtain ⟨_hwL, t₁, ht₁_eq, hdL⟩ := bruhatCoords_mul_leftBorel b₁
        (Algebra.KTheory.titsWeyl F n w *
          ((b₂⁻¹ : TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F))
      have ht₁ : t₁ = bDiag b₁ := by
        have hp :=
          (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₁).choose_spec.2
            (t₁, _) ht₁_eq
        rw [← hbDiag_eq b₁]; exact congrArg Prod.fst hp
      have ht₂ : t₂ = bDiag b₂⁻¹ := by
        have hp :=
          (GeneralLinearSatakeHecke.existsUnique_diag_mul_upperUnitriangular b₂⁻¹).choose_spec.2
            (t₂, _) ht₂_eq
        rw [← hbDiag_eq b₂⁻¹]; exact congrArg Prod.fst hp
      have hw0 : Algebra.KTheory.bruhatDiag (Algebra.KTheory.titsWeyl F n w) = 1 := by
        have h1' : Algebra.KTheory.titsWeyl F n w =
            ((1 : TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
              Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL (1 : Fin n → Fˣ) *
              ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
        exact (Algebra.KTheory.bruhatCoords_eq_of_eq h1').2.1
      have hw0p : Algebra.KTheory.bruhatPerm (Algebra.KTheory.titsWeyl F n w) = w := by
        have h1' : Algebra.KTheory.titsWeyl F n w =
            ((1 : TauCeti.unitriangularInversionGroup F w) : GL (Fin n) F) *
              Algebra.KTheory.titsWeyl F n w * TauCeti.diagGL (1 : Fin n → Fˣ) *
              ((1 : TauCeti.upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) := by simp
        exact (Algebra.KTheory.bruhatCoords_eq_of_eq h1').1
      rw [mul_assoc, hdL, hwR, hw0p, hdR, hw0, one_mul, ht₁, ht₂]
      ext i
      simp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply]
      congr 1
    rw [hcomp_eq]
    exact (continuous_pi fun i ↦
      (continuous_apply (w i)).comp (hbDiag_cont.comp continuous_fst)).mul
      (hbDiag_cont.comp continuous_snd).inv
  exact @haux (biBorelAction F n) (@Distribution.subtypeMulAction _ _ _ (biBorelAction F n) _ hBH)
    (fun _ _ ↦ rfl)

/-- Dual Weyl permutation `gkWeylInv w := revPerm * w⁻¹ * revPerm`. -/
@[expose] def gkWeylInv {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm * w⁻¹ * Fin.revPerm

@[simp] lemma gkWeylInv_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    gkWeylInv w i = (w.symm i.rev).rev := rfl

@[simp] lemma gkWeylInv_involutive {n : ℕ} (w : Equiv.Perm (Fin n)) :
    gkWeylInv (gkWeylInv w) = w := by
  ext i; simp [gkWeylInv]

/-- A permutation `w : Equiv.Perm (Fin n)` is relevant for the generic unipotent bi-character if
every simple positive root sent to a positive root by `w` (resp. `w.symm`) remains simple. -/
@[expose] def IsRelevantMonomial {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  (∀ k k' : Fin n, k.1 + 1 = k'.1 → w k < w k' → (w k').1 = (w k).1 + 1) ∧
  (∀ l l' : Fin n, l.1 + 1 = l'.1 → w.symm l < w.symm l' → (w.symm l').1 = (w.symm l).1 + 1)

/-- `d : Fin n → α` is constant on the contiguous increasing runs of `w`. -/
@[expose] def ConstOnRelevantBlocks {n : ℕ} {α : Type*} (w : Equiv.Perm (Fin n))
    (d : Fin n → α) : Prop :=
  ∀ k k' : Fin n, k.1 + 1 = k'.1 → w k < w k' → d k = d k'

private lemma block_antiDiag_step {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : IsRelevantMonomial w)
    {a : ℕ} (ha : a < n) (hpref : ∀ i : Fin n, i.1 < a ↔ n - a ≤ (w i).1) :
    ∃ b : ℕ, a ≤ b ∧ b < n ∧
      (∀ t : ℕ, a ≤ t → t ≤ b → ∀ ht : t < n,
        (w ⟨t, ht⟩).1 = (n - 1 - b) + (t - a)) ∧
      (∀ i : Fin n, i.1 < b + 1 ↔ n - (b + 1) ≤ (w i).1) := by
  let S : Finset ℕ := (Finset.range n).filter fun b ↦
    a ≤ b ∧ ∀ t : ℕ, a ≤ t → t < b → ∀ ht : t + 1 < n,
      w ⟨t, by omega⟩ < w ⟨t + 1, ht⟩ ∧ (w ⟨t + 1, ht⟩).1 = (w ⟨t, by omega⟩).1 + 1
  have ha_mem : a ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨ha, le_rfl, fun t h1 h2 _ ↦ by omega⟩
  let b : ℕ := S.max' ⟨a, ha_mem⟩
  have hb_mem : b ∈ S := Finset.max'_mem S ⟨a, ha_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hb_mem
  obtain ⟨hb_lt, hab, hrun⟩ := hb_mem
  have hval : ∀ t : ℕ, a ≤ t → t ≤ b → ∀ ht : t < n,
      (w ⟨t, ht⟩).1 = (w ⟨a, ha⟩).1 + (t - a) := by
    intro t hat htb ht
    induction t with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ t ih =>
      by_cases hta : t + 1 = a
      · subst hta; simp
      · have h1 := ih (by omega) (by omega) (by omega)
        have hstep := (hrun t (by omega) (by omega) ht).2
        omega
  have hwb_top : (w ⟨b, hb_lt⟩).1 + 1 = n - a := by
    have hlt_na : (w ⟨b, hb_lt⟩).1 < n - a := by
      by_contra hge
      have h1 := (hpref ⟨b, hb_lt⟩).mpr (by omega)
      change b < a at h1
      omega
    by_contra hne
    have hlt1 : (w ⟨b, hb_lt⟩).1 + 1 < n - a := by omega
    let l : Fin n := w ⟨b, hb_lt⟩
    let l' : Fin n := ⟨(w ⟨b, hb_lt⟩).1 + 1, by omega⟩
    have hge_a : a ≤ (w.symm l').1 := by
      by_contra hlt_a
      have h1 := (hpref (w.symm l')).mp (by omega)
      rw [Equiv.apply_symm_apply] at h1
      dsimp [l'] at h1; omega
    have hnot_run : ¬ (a ≤ (w.symm l').1 ∧ (w.symm l').1 ≤ b) := by
      rintro ⟨h1, h2⟩
      have hv := hval (w.symm l').1 h1 h2 (w.symm l').2
      have hvb := hval b hab le_rfl hb_lt
      have heq : (⟨(w.symm l').1, (w.symm l').2⟩ : Fin n) = w.symm l' := Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply] at hv
      have hl'v : l'.1 = (w ⟨b, hb_lt⟩).1 + 1 := rfl
      omega
    have hgt_b : b < (w.symm l').1 := by omega
    have hsymm_lt : w.symm l < w.symm l' := by
      change (w.symm (w ⟨b, hb_lt⟩)).1 < (w.symm l').1
      rw [Equiv.symm_apply_apply]; exact hgt_b
    have h2 := hw.2 l l' rfl hsymm_lt
    change (w.symm l').1 = (w.symm (w ⟨b, hb_lt⟩)).1 + 1 at h2
    rw [Equiv.symm_apply_apply] at h2
    have hb1_lt : b + 1 < n := by omega
    have hwb1 : w ⟨b + 1, hb1_lt⟩ = l' := by
      have : (⟨b + 1, hb1_lt⟩ : Fin n) = w.symm l' := Fin.ext h2.symm
      rw [this, Equiv.apply_symm_apply]
    have hb1_mem : b + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨hb1_lt, by omega, fun t hat htb1 ht ↦ ?_⟩
      by_cases htb : t = b
      · subst htb; rw [hwb1]
        exact ⟨show (w ⟨b, hb_lt⟩).1 < (w ⟨b, hb_lt⟩).1 + 1 by omega, rfl⟩
      · exact hrun t hat (by omega) ht
    have hle := Finset.le_max' S (b + 1) hb1_mem
    omega
  have hwa : (w ⟨a, ha⟩).1 = n - 1 - b := by
    have h1 := hval b hab le_rfl hb_lt; omega
  have hval' : ∀ t : ℕ, a ≤ t → t ≤ b → ∀ ht : t < n,
      (w ⟨t, ht⟩).1 = (n - 1 - b) + (t - a) := fun t hat htb ht ↦ by
    rw [hval t hat htb ht, hwa]
  refine ⟨b, hab, hb_lt, hval', fun i ↦ ⟨fun hi ↦ ?_, fun hwi ↦ ?_⟩⟩
  · by_cases hia : i.1 < a
    · have := (hpref i).mp hia; omega
    · have h1 := hval' i.1 (by omega) (by omega) i.2
      change (w i).1 = (n - 1 - b) + (i.1 - a) at h1
      omega
  · by_contra hge
    by_cases hwi_na : n - a ≤ (w i).1
    · have := (hpref i).mpr hwi_na; omega
    · let t := (w i).1 - (n - 1 - b) + a
      have ht_bd : a ≤ t ∧ t ≤ b := by omega
      have ht_lt : t < n := by omega
      have hwt := hval' t ht_bd.1 ht_bd.2 ht_lt
      have heqw : w ⟨t, ht_lt⟩ = w i := Fin.ext (by omega)
      have heqi := w.injective heqw
      have : t = i.1 := congrArg Fin.val heqi
      omega

/-- Every relevant monomial satisfies `gkWeylInv w = w` and places `j` and `(w j).rev` in the
same increasing run of `w`. -/
theorem gkWeylInv_eq_self_of_isRelevantMonomial {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : IsRelevantMonomial w) :
    gkWeylInv w = w ∧
      ∀ j : Fin n, ∃ a b : ℕ, a ≤ j.1 ∧ j.1 ≤ b ∧ a ≤ (w j).rev.1 ∧ (w j).rev.1 ≤ b ∧
        b < n ∧ ∀ t : ℕ, a ≤ t → t < b → ∀ ht : t + 1 < n,
          w ⟨t, by omega⟩ < w ⟨t + 1, ht⟩ := by
  have hblocks : ∀ m : ℕ, ∀ a : ℕ, a ≤ n → n - a = m →
      (∀ i : Fin n, i.1 < a ↔ n - a ≤ (w i).1) →
      (∀ j : Fin n, a ≤ j.1 → gkWeylInv w j = w j ∧
        ∃ a₀ b₀ : ℕ, a₀ ≤ j.1 ∧ j.1 ≤ b₀ ∧ a₀ ≤ (w j).rev.1 ∧ (w j).rev.1 ≤ b₀ ∧
          b₀ < n ∧ ∀ t : ℕ, a₀ ≤ t → t < b₀ → ∀ ht : t + 1 < n,
            w ⟨t, by omega⟩ < w ⟨t + 1, ht⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a han hm hpref j hj
      by_cases ha : a < n
      · obtain ⟨b, hab, hb_lt, hval, hpref'⟩ := block_antiDiag_step hw ha hpref
        by_cases hjb : j.1 ≤ b
        · have hwj : (w j).1 = (n - 1 - b) + (j.1 - a) := by
            have := hval j.1 hj hjb j.2
            convert this using 2
          have hrev_j : (w j).rev.1 = a + b - j.1 := by
            rw [Fin.val_rev]; omega
          have hjrev_bd : a ≤ (w j).rev.1 ∧ (w j).rev.1 ≤ b := by omega
          have hlt_rev : (w j).rev.1 < n := by omega
          have hw_rev : (w (w j).rev).1 = n - 1 - j.1 := by
            have := hval (w j).rev.1 hjrev_bd.1 hjrev_bd.2 hlt_rev
            convert this using 2; omega
          have hw_eq : w (w j).rev = j.rev := Fin.ext (by rw [Fin.val_rev, hw_rev]; omega)
          have hgk : gkWeylInv w j = w j := by
            rw [gkWeylInv_apply, Fin.rev_eq_iff]
            exact (w.symm_apply_eq.mpr hw_eq.symm)
          refine ⟨hgk, a, b, hj, hjb, hjrev_bd.1, hjrev_bd.2, hb_lt, fun t hat htb ht ↦ ?_⟩
          have h1 := hval t hat (by omega) (by omega)
          have h2 := hval (t + 1) (by omega) (by omega) ht
          change (w ⟨t, by omega⟩).1 < (w ⟨t + 1, ht⟩).1
          omega
        · exact ih (n - (b + 1)) (by omega) (b + 1) (by omega) rfl hpref' j (by omega)
      · omega
  have hfull := hblocks n 0 (Nat.zero_le n) rfl (fun i ↦ by simp)
  refine ⟨Equiv.Perm.ext fun j ↦ (hfull j (Nat.zero_le _)).1,
    fun j ↦ (hfull j (Nat.zero_le _)).2⟩

theorem const_on_run {n : ℕ} {w : Equiv.Perm (Fin n)} {α : Type*} (f : Fin n → α)
    (hf : ∀ k k' : Fin n, k.1 + 1 = k'.1 → w k < w k' → f k = f k')
    {a b : ℕ} (_hb : b < n)
    (hinc : ∀ t : ℕ, a ≤ t → t < b → ∀ ht : t + 1 < n, w ⟨t, by omega⟩ < w ⟨t + 1, ht⟩)
    {x y : Fin n} (hx : a ≤ x.1 ∧ x.1 ≤ b) (hy : a ≤ y.1 ∧ y.1 ≤ b) :
    f x = f y := by
  have hconst : ∀ t : ℕ, a ≤ t → t ≤ b → ∀ ht : t < n,
      f ⟨t, ht⟩ = f ⟨a, by omega⟩ := by
    intro t hat htb ht
    induction t with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ t ih =>
      by_cases hta : t + 1 = a
      · subst hta; simp
      · have h1 := ih (by omega) (by omega) (by omega)
        have hstep := hf ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl (hinc t (by omega) (by omega) ht)
        exact hstep.symm.trans h1
  exact (hconst x.1 hx.1 hx.2 x.2).trans (hconst y.1 hy.1 hy.2 y.2).symm

end BruhatStratification

end PaperLib.RepresentationTheory.Padic.GelfandKazhdanWhittaker
