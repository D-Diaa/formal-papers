/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannTensorEmbed
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Milnor Classifying Maps for Unitary Representations into True `BU`

Constructs the global pointed, functorial classifying map
`classifyingMapOfUnitary ρ : C(classifyingSpace G, complexBU)` for any unitary matrix
representation `ρ : G →* Matrix.unitaryGroup (Fin r) ℂ` into true `BU = SeqColimit buStep`,
together with finite compact classifying stages `ClassifyingStage G M`:

1. **Strict Ambient-Inclusion & Basepoint Equalities**: `grassmannToComplexBU` commutes strictly
   with `ambientStabilization` and `ambientInclusion` and collapses `Gr_r(ℂ^r)` and `Gr_0(ℂ^N)` to
   `complexBUBase`.
2. **Global Unitary Classifying Map & Pointed Conjugacy Homotopy**: using Milnor's orthonormal
   frame on `universalGSpace G`, defines `classifyingMapOfUnitary ρ`, proves strict basepoint
   preservation and strict functoriality along `MonoidHom.classifyingSpaceMap`, and constructs a
   global basepoint-preserving homotopy `homotopicRel_classifyingMapOfUnitary_of_conj` for
   unitarily conjugate representations.
3. **Finite Milnor Stages & Stage Grassmannian Maps**: introduces compact Hausdorff stages
   `MilnorStage G M` and `ClassifyingStage G M` (`[Finite G]`), closed embeddings
   `classifyingStageIncl`, transition maps `classifyingStageStep`, functorial maps
   `classifyingStageMap`, and finite-stage classifying maps `unitaryStageGrassmann ρ hM` factoring
   `classifyingMapOfUnitary ρ` strictly.
-/

public noncomputable section

open AbstractSimplicialComplex CategoryTheory Matrix Module Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.BrauerCharLift
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannIsoHomotopy
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open scoped BigOperators InnerProductSpace Matrix Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap

/-! ### 1. Strict Ambient-Inclusion and Basepoint Equalities in `complexBU` -/

section StrictBUInvariance

/-- `grassmannToComplexBU` commutes strictly with one-step `ambientStabilization`
(`\label{lem:sct-mrm-ambient}`). -/
theorem grassmannToComplexBU_ambientStabilization {r N : ℕ} (h : r ≤ N)
    (V : finiteGrassmannian ℂ r N) :
    grassmannToComplexBU (Nat.le_succ_of_le h) (ambientStabilization V) =
      grassmannToComplexBU h V := by
  have hStrict : grassmannToBuStage (Nat.le_succ_of_le h) (ambientStabilization V) =
      buStep N (grassmannToBuStage h V) := by
    apply Subtype.ext; apply Submodule.ext; intro v
    have hLHS : v ∈ (grassmannToBuStage (Nat.le_succ_of_le h) (ambientStabilization V)).1 ↔
        (fun i : Fin N ↦ v ⟨i.1 + (N + 1 - r), by omega⟩) ∈ V.1 ∧
        v ⟨N + (N + 1 - r), by omega⟩ = 0 ∧
        ∀ j : Fin (2 * (N + 1)), (N + 1) + (N + 1 - r) ≤ j.1 → v j = 0 := by
      simp only [mem_grassmannToBuStage, mem_ambientStabilization]
      constructor
      · rintro ⟨⟨hv1, hv2⟩, hv3⟩
        exact ⟨hv1, by simpa [Fin.last] using hv2, hv3⟩
      · rintro ⟨hv1, hv2, hv3⟩
        exact ⟨⟨hv1, by simpa [Fin.last] using hv2⟩, hv3⟩
    have hRHS : v ∈ (buStep N (grassmannToBuStage h V)).1 ↔
        (fun i : Fin N ↦ v ⟨i.1 + (N + 1 - r), by omega⟩) ∈ V.1 ∧
        (∀ j : Fin (2 * N), N + (N - r) ≤ j.1 → v ⟨j.1 + 1, by omega⟩ = 0) ∧
        v (Fin.last (2 * N + 1)) = 0 := by
      have hbu : buStep N (grassmannToBuStage h V) =
          ambientStabilization (rankStabilization (grassmannToBuStage h V)) := rfl
      simp only [hbu, mem_ambientStabilization, mem_rankStabilization, mem_grassmannToBuStage]
      constructor
      · rintro ⟨⟨hv1, hv2⟩, hv3⟩
        refine ⟨?_, fun j hj ↦ ?_, hv3⟩
        · convert hv1 using 1
          ext i; simp only [Fin.tail, Fin.init]
          exact congrArg v (Fin.ext (by simp; omega))
        · convert hv2 j hj using 1
          exact congrArg v (Fin.ext (by simp))
      · rintro ⟨hv1, hv2, hv3⟩
        refine ⟨⟨?_, fun j hj ↦ ?_⟩, hv3⟩
        · convert hv1 using 1
          ext i; simp only [Fin.tail, Fin.init]
          exact congrArg v (Fin.ext (by simp; omega))
        · convert hv2 j hj using 1
          exact congrArg v (Fin.ext (by simp))
    rw [hLHS, hRHS]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun j hj ↦ ?_, ?_⟩
      · by_cases hj0 : j.1 = N + (N - r)
        · convert h2 using 2; apply Fin.ext; dsimp; omega
        · exact h3 ⟨j.1 + 1, by omega⟩ (by dsimp; omega)
      · by_cases hr0 : r = 0
        · convert h2 using 2; apply Fin.ext; simp only [Fin.val_last]; omega
        · exact h3 (Fin.last (2 * N + 1)) (by simp only [Fin.val_last]; omega)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, fun j hj ↦ ?_⟩
      · by_cases hr0 : r = 0
        · convert h3 using 2; apply Fin.ext; simp only [Fin.val_last]; omega
        · convert h2 ⟨N + (N - r), by omega⟩ le_rfl using 2
          apply Fin.ext; dsimp; omega
      · by_cases hjl : j.1 = 2 * N + 1
        · convert h3 using 2; apply Fin.ext; simpa [Fin.last] using hjl
        · convert h2 ⟨j.1 - 1, by omega⟩ (by dsimp; omega) using 2
          apply Fin.ext; dsimp; omega
  change seqIncl buStep (N + 1)
      (grassmannToBuStage (Nat.le_succ_of_le h) (ambientStabilization V)) =
    seqIncl buStep N (grassmannToBuStage h V)
  rw [hStrict, seqIncl_step]

/-- `grassmannToComplexBU` commutes strictly with arbitrary `ambientInclusion`
(`\label{lem:sct-mrm-ambient}`). -/
theorem grassmannToComplexBU_ambientInclusion {r N M : ℕ} (h : r ≤ N) (hNM : N ≤ M)
    (V : finiteGrassmannian ℂ r N) :
    grassmannToComplexBU (h.trans hNM) (ambientInclusion hNM V) = grassmannToComplexBU h V := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero =>
    have hEq : ambientInclusion (Nat.le_add_right N 0) V = V := by simp
    rw [hEq]
  | succ d ih =>
    have h1 : ambientInclusion (Nat.le_add_right N (d + 1)) V =
        ambientStabilization (ambientInclusion (Nat.le_add_right N d) V) := by
      rw [← ambientInclusion_succ, ambientInclusion_ambientInclusion]
    rw [h1]
    exact (grassmannToComplexBU_ambientStabilization (h.trans (Nat.le_add_right N d)) _).trans
      (ih (Nat.le_add_right N d))

/-- Every zero-rank plane maps strictly to `complexBUBase` (`\label{lem:sct-mrm-ambient}`). -/
theorem grassmannToComplexBU_zero (N : ℕ) (V : finiteGrassmannian ℂ 0 N) :
    grassmannToComplexBU (Nat.zero_le N) V = complexBUBase := by
  have hV : V = ambientInclusion (Nat.zero_le N) (default : finiteGrassmannian ℂ 0 0) :=
    Subsingleton.elim _ _
  rw [hV, grassmannToComplexBU_ambientInclusion (le_refl 0) (Nat.zero_le N)]
  change seqIncl buStep 0 (grassmannToBuStage (le_refl 0) default) =
    seqIncl buStep 0 (buStageBase 0)
  rw [Subsingleton.elim (grassmannToBuStage (le_refl 0) default) (buStageBase 0)]

/-- Every full-rank plane `V ∈ Gr_r(ℂ^r)` maps strictly to `complexBUBase`
(`\label{lem:sct-mrm-ambient}`). -/
theorem grassmannToComplexBU_top (r : ℕ) (V : finiteGrassmannian ℂ r r) :
    grassmannToComplexBU (le_refl r) V = complexBUBase := by
  induction r with
  | zero => exact grassmannToComplexBU_zero 0 V
  | succ r ih =>
    have hV : V = rankStabilization (⟨⊤, by simp⟩ : finiteGrassmannian ℂ r r) :=
      Subsingleton.elim _ _
    rw [hV, grassmannToComplexBU_rankStabilization (le_refl r)]
    exact ih _

end StrictBUInvariance

/-! ### 2. Global Unitary Classifying Map and Pointed Conjugacy Homotopy -/

section GlobalUnitaryClassifyingMap

private lemma sum_eq_one_universalGSpace {G : Type*} (x : universalGSpace G) :
    ∑ v ∈ x.1.support, x.1 v = 1 :=
  (mem_indexedJoin_realization_iff.mp x.2).2.1

private lemma nonneg_universalGSpace {G : Type*} (x : universalGSpace G) (v : Σ _ : ℕ, G) :
    0 ≤ x.1 v :=
  (mem_indexedJoin_realization_iff.mp x.2).1 v

private lemma eq_of_mem_support_fst_eq {G : Type*} (x : universalGSpace G)
    {v w : Σ _ : ℕ, G} (hv : v ∈ x.1.support) (hw : w ∈ x.1.support) (h : v.1 = w.1) :
    v = w :=
  realization_support_injOn_fst x hv hw h

private def stageBound {G : Type*} (x : universalGSpace G) : ℕ :=
  (x.1.support.image Sigma.fst).sup id + 1

private lemma stageBound_pos {G : Type*} (x : universalGSpace G) : 1 ≤ stageBound x :=
  Nat.succ_le_succ (Nat.zero_le _)

private lemma lt_stageBound {G : Type*} (x : universalGSpace G) {v : Σ _ : ℕ, G}
    (hv : v ∈ x.1.support) : v.1 < stageBound x := by
  have hle : v.1 ≤ (x.1.support.image Sigma.fst).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst hv)
  unfold stageBound; omega

variable {G : Type*} [Group G]

/-- Coordinate matrix of Milnor's orthonormal frame for `ρ : G →* U(r)` twisted on the right by
`U⁻¹` (`\label{def:sct-mrm-frame}`). -/
def milnorRowMatrix {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (M : ℕ) (x : universalGSpace G) :
    Fin r → Fin (M * r) → ℂ :=
  fun a p ↦
    let i := (finProdFinEquiv.symm p).1
    let b := (finProdFinEquiv.symm p).2
    ∑ v ∈ x.1.support,
      if v.1 = i.1 then ((Real.sqrt (x.1 v) : ℝ) : ℂ) * ((ρ v.2 * U⁻¹).1 a b) else 0

@[simp] theorem milnorRowMatrix_apply {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (M : ℕ) (x : universalGSpace G)
    (a : Fin r) (p : Fin (M * r)) :
    milnorRowMatrix ρ U M x a p =
      ∑ v ∈ x.1.support,
        if v.1 = (finProdFinEquiv.symm p).1.1 then
          ((Real.sqrt (x.1 v) : ℝ) : ℂ) * ((ρ v.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2)
        else 0 := by
  unfold milnorRowMatrix; rfl

private lemma milnorRowMatrix_orthonormal {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (M : ℕ) (x : universalGSpace G)
    (hxM : ∀ v ∈ x.1.support, v.1 < M) :
    Orthonormal ℂ fun a : Fin r ↦
      (WithLp.toLp 2 (milnorRowMatrix ρ U M x a) : EuclideanSpace ℂ (Fin (M * r))) := by
  classical
  rw [orthonormal_iff_ite]
  intro a₁ a₂
  rw [PiLp.inner_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hTerm (i : Fin M) :
      ∑ b : Fin r, inner ℂ (milnorRowMatrix ρ U M x a₁ (finProdFinEquiv (i, b)))
          (milnorRowMatrix ρ U M x a₂ (finProdFinEquiv (i, b))) =
        ∑ v ∈ x.1.support, if v.1 = i.1 then ((x.1 v : ℝ) : ℂ) * (if a₁ = a₂ then 1 else 0)
          else 0 := by
    by_cases hex : ∃ v ∈ x.1.support, v.1 = i.1
    · obtain ⟨v₀, hv₀, hv₀i⟩ := hex
      have huniq : ∀ w ∈ x.1.support, w.1 = i.1 → w = v₀ := fun w hw hwi ↦
        eq_of_mem_support_fst_eq x hw hv₀ (hwi.trans hv₀i.symm)
      have hval (a : Fin r) (b : Fin r) :
          milnorRowMatrix ρ U M x a (finProdFinEquiv (i, b)) =
            ((Real.sqrt (x.1 v₀) : ℝ) : ℂ) * ((ρ v₀.2 * U⁻¹).1 a b) := by
        simp only [milnorRowMatrix, Equiv.symm_apply_apply]
        rw [Finset.sum_eq_single v₀]
        · simp [hv₀i]
        · intro w hw hne
          have hne1 : w.1 ≠ i.1 := fun h ↦ hne (huniq w hw h)
          simp [hne1]
        · intro h; exact absurd hv₀ h
      simp_rw [hval, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (x.1 v₀) : ℝ) : ℂ) * ((Real.sqrt (x.1 v₀) : ℝ) : ℂ) =
          ((x.1 v₀ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (nonneg_universalGSpace x v₀)]
      have hsum : ∑ b : Fin r, ((ρ v₀.2 * U⁻¹).1 a₂ b) *
            starRingEnd ℂ ((ρ v₀.2 * U⁻¹).1 a₁ b) = if a₁ = a₂ then 1 else 0 := by
        have hu : (ρ v₀.2 * U⁻¹).1 * (ρ v₀.2 * U⁻¹).1ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp (ρ v₀.2 * U⁻¹).2
        have hent := congrFun (congrFun hu a₂) a₁
        rw [Matrix.mul_apply, Matrix.one_apply] at hent
        simpa only [Matrix.conjTranspose_apply, RCLike.star_def, eq_comm] using hent
      have hL : ∑ b : Fin r, (((Real.sqrt (x.1 v₀) : ℝ) : ℂ) * (ρ v₀.2 * U⁻¹).1 a₂ b) *
            (((Real.sqrt (x.1 v₀) : ℝ) : ℂ) * starRingEnd ℂ ((ρ v₀.2 * U⁻¹).1 a₁ b)) =
          ((x.1 v₀ : ℝ) : ℂ) * (if a₁ = a₂ then 1 else 0) := by
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hsq]; ring
      rw [hL, Finset.sum_eq_single v₀]
      · simp [hv₀i]
      · intro w hw hne
        have hne1 : w.1 ≠ i.1 := fun h ↦ hne (huniq w hw h)
        simp [hne1]
      · intro h; exact absurd hv₀ h
    · push Not at hex
      have hzero (a : Fin r) (b : Fin r) :
          milnorRowMatrix ρ U M x a (finProdFinEquiv (i, b)) = 0 := by
        simp only [milnorRowMatrix, Equiv.symm_apply_apply]
        exact Finset.sum_eq_zero fun v hv ↦ by simp [hex v hv]
      simp_rw [hzero, inner_zero_left, Finset.sum_const_zero]
      exact (Finset.sum_eq_zero fun v hv ↦ by simp [hex v hv]).symm
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  have hEach (v : Σ _ : ℕ, G) (hv : v ∈ x.1.support) :
      ∑ i : Fin M, (if v.1 = i.1 then ((x.1 v : ℝ) : ℂ) * (if a₁ = a₂ then 1 else 0) else 0) =
        ((x.1 v : ℝ) : ℂ) * (if a₁ = a₂ then 1 else 0) := by
    rw [Finset.sum_eq_single (⟨v.1, hxM v hv⟩ : Fin M)]
    · simp
    · intro i _ hne
      have hne1 : v.1 ≠ i.1 := fun h ↦ hne (Fin.ext h.symm)
      simp [hne1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl hEach, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_eq_one_universalGSpace x, Complex.ofReal_one, one_mul]

/-- Milnor orthonormal `r`-frame in `ℂ^{M * r}` at `x ∈ EG` with support bounded by `M`
(`\label{def:sct-mrm-frame}`). -/
def milnorFrameAt {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (M : ℕ) (x : universalGSpace G)
    (hxM : ∀ v ∈ x.1.support, v.1 < M) : finiteOrthonormalFrame ℂ r (M * r) :=
  ⟨milnorRowMatrix ρ U M x, milnorRowMatrix_orthonormal ρ U M x hxM⟩

theorem milnorFrameAt_smul {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) (M : ℕ) (g : G) (x : universalGSpace G)
    (hxM : ∀ v ∈ x.1.support, v.1 < M)
    (hgxM : ∀ v ∈ (g • x).1.support, v.1 < M) :
    milnorFrameAt ρ U M (g • x) hgxM = ρ g • milnorFrameAt ρ U M x hxM := by
  classical
  apply Subtype.ext; funext a p
  change ∑ w ∈ (g • x).1.support,
      (if w.1 = (finProdFinEquiv.symm p).1.1 then
        ((Real.sqrt ((g • x).1 w) : ℝ) : ℂ) *
          ((ρ w.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2) else 0) =
    (∑ c : Fin r, (ρ g).1 a c • milnorRowMatrix ρ U M x c) p
  let f : (Σ _ : ℕ, G) → Σ _ : ℕ, G := fun v ↦ ⟨v.1, g * v.2⟩
  have hf_inj : Function.Injective f := fun v w h ↦ by
    cases v; cases w; simp only [f, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, h2⟩; congr 1; exact mul_left_cancel (eq_of_heq h2)
  have hsupp : (g • x).1.support = x.1.support.image f := by
    ext w
    rw [Finsupp.mem_support_iff, Finset.mem_image, universalGSpace_smul_apply]
    constructor
    · intro hw
      refine ⟨⟨w.1, g⁻¹ * w.2⟩, Finsupp.mem_support_iff.mpr hw, ?_⟩
      cases w; simp [f]
    · rintro ⟨v, hv, rfl⟩
      simpa [f] using Finsupp.mem_support_iff.mp hv
  rw [hsupp, Finset.sum_image (fun v _ w _ h ↦ hf_inj h)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, milnorRowMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hval : (g • x).1 (f v) = x.1 v := by simp [f]
  rw [hval]
  by_cases hvi : v.1 = (finProdFinEquiv.symm p).1.1
  · have hmul : (ρ (g * v.2) * U⁻¹).1 a (finProdFinEquiv.symm p).2 =
        ∑ c : Fin r, (ρ g).1 a c * (ρ v.2 * U⁻¹).1 c (finProdFinEquiv.symm p).2 := by
      have hgrp : ρ (g * v.2) * U⁻¹ = ρ g * (ρ v.2 * U⁻¹) := by rw [map_mul, mul_assoc]
      rw [hgrp, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [f, hvi, ↓reduceIte, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  · simp only [f, hvi, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private lemma frameSpan_milnorFrameAt_le {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) {M M' : ℕ} (hMM' : M ≤ M') (x : universalGSpace G)
    (hxM : ∀ v ∈ x.1.support, v.1 < M) :
    frameSpan (milnorFrameAt ρ U M' x (fun v hv ↦ lt_of_lt_of_le (hxM v hv) hMM')).toFullRankFrame =
      ambientInclusion (Nat.mul_le_mul_right r hMM')
        (frameSpan (milnorFrameAt ρ U M x hxM).toFullRankFrame) := by
  classical
  apply Subtype.ext
  refine Submodule.eq_of_le_of_finrank_eq ?_
    ((frameSpan _).2.trans (ambientInclusion _ _).2.symm)
  rw [coe_frameSpan, coe_toFullRankFrame, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, mem_ambientInclusion]
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hEq : milnorRowMatrix ρ U M' x a ∘ Fin.castLE (Nat.mul_le_mul_right r hMM') =
        milnorRowMatrix ρ U M x a := by
      funext p
      simp only [Function.comp_apply, milnorRowMatrix]
      have hsymm : finProdFinEquiv.symm (Fin.castLE (Nat.mul_le_mul_right r hMM') p) =
          (Fin.castLE hMM' (finProdFinEquiv.symm p).1, (finProdFinEquiv.symm p).2) := by
        apply finProdFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        have hp_eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply p)
        simpa [finProdFinEquiv] using hp_eq.symm
      rw [hsymm]
      rfl
    change milnorRowMatrix ρ U M' x a ∘ Fin.castLE (Nat.mul_le_mul_right r hMM') ∈ _
    rw [hEq, coe_frameSpan, coe_toFullRankFrame]
    exact Submodule.subset_span ⟨a, rfl⟩
  · change milnorRowMatrix ρ U M' x a p = 0
    unfold milnorRowMatrix
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hlt : v.1 < M := hxM v hv
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact Fin.elim0 a
    · have hi_val : (finProdFinEquiv.symm p).1.1 = p.1 / r := rfl
      have hi_ge : M ≤ (finProdFinEquiv.symm p).1.1 := by
        rw [hi_val]
        exact (Nat.le_div_iff_mul_le hrpos).mpr hp
      have hne : v.1 ≠ (finProdFinEquiv.symm p).1.1 := by omega
      simp only [hne, ↓reduceIte]

private lemma grassmannToComplexBU_milnorFrameAt_eq {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (x : universalGSpace G)
    (hx₁ : ∀ v ∈ x.1.support, v.1 < M₁) (hx₂ : ∀ v ∈ x.1.support, v.1 < M₂) :
    grassmannToComplexBU (Nat.le_mul_of_pos_left r hM₁)
        (frameSpan (milnorFrameAt ρ U M₁ x hx₁).toFullRankFrame) =
      grassmannToComplexBU (Nat.le_mul_of_pos_left r hM₂)
        (frameSpan (milnorFrameAt ρ U M₂ x hx₂).toFullRankFrame) := by
  let K := max M₁ M₂
  have h1K : M₁ ≤ K := le_max_left _ _
  have h2K : M₂ ≤ K := le_max_right _ _
  have hK : 1 ≤ K := hM₁.trans h1K
  have hxK : ∀ v ∈ x.1.support, v.1 < K := fun v hv ↦ lt_of_lt_of_le (hx₁ v hv) h1K
  have e1 := frameSpan_milnorFrameAt_le ρ U h1K x hx₁
  have e2 := frameSpan_milnorFrameAt_le ρ U h2K x hx₂
  calc grassmannToComplexBU (Nat.le_mul_of_pos_left r hM₁)
          (frameSpan (milnorFrameAt ρ U M₁ x hx₁).toFullRankFrame)
      = grassmannToComplexBU (Nat.le_mul_of_pos_left r hK)
          (ambientInclusion (Nat.mul_le_mul_right r h1K)
            (frameSpan (milnorFrameAt ρ U M₁ x hx₁).toFullRankFrame)) :=
        (grassmannToComplexBU_ambientInclusion (Nat.le_mul_of_pos_left r hM₁)
          (Nat.mul_le_mul_right r h1K) _).symm
    _ = grassmannToComplexBU (Nat.le_mul_of_pos_left r hK)
          (frameSpan (milnorFrameAt ρ U K x hxK).toFullRankFrame) := by rw [← e1]
    _ = grassmannToComplexBU (Nat.le_mul_of_pos_left r hK)
          (ambientInclusion (Nat.mul_le_mul_right r h2K)
            (frameSpan (milnorFrameAt ρ U M₂ x hx₂).toFullRankFrame)) := by rw [← e2]
    _ = grassmannToComplexBU (Nat.le_mul_of_pos_left r hM₂)
          (frameSpan (milnorFrameAt ρ U M₂ x hx₂).toFullRankFrame) :=
        grassmannToComplexBU_ambientInclusion (Nat.le_mul_of_pos_left r hM₂)
          (Nat.mul_le_mul_right r h2K) _

private lemma milnorFrameAt_basepoint_bu {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : Matrix.unitaryGroup (Fin r) ℂ) :
    grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos (universalGSpaceBasepoint G)))
      (frameSpan (milnorFrameAt ρ U (stageBound (universalGSpaceBasepoint G))
        (universalGSpaceBasepoint G)
        (fun _ hv ↦ lt_stageBound _ hv)).toFullRankFrame) = complexBUBase := by
  have hx1 : ∀ v ∈ (universalGSpaceBasepoint G).1.support, v.1 < 1 := by
    intro v hv
    rw [universalGSpaceBasepoint_val] at hv
    have hv' := Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
    subst hv'; simp
  rw [grassmannToComplexBU_milnorFrameAt_eq ρ U (stageBound_pos _) le_rfl _ _ hx1]
  have h1 : 1 * r = r := one_mul r
  let V : finiteGrassmannian ℂ r (1 * r) :=
    frameSpan (milnorFrameAt ρ U 1 (universalGSpaceBasepoint G) hx1).toFullRankFrame
  change grassmannToComplexBU (Nat.le_mul_of_pos_left r Nat.one_pos) V = complexBUBase
  have hcast : ∀ (m : ℕ) (hm : m = r) (W : finiteGrassmannian ℂ r m),
      grassmannToComplexBU (hm ▸ le_refl r) W = complexBUBase := by
    intro m hm W; subst hm; exact grassmannToComplexBU_top m W
  exact hcast (1 * r) h1 V

private lemma continuous_milnorGlobal_family {P : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (U : P → Matrix.unitaryGroup (Fin r) ℂ) (hU : Continuous U) :
    Continuous fun p : P × universalGSpace G ↦
      grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos p.2))
        (frameSpan (milnorFrameAt ρ (U p.1) (stageBound p.2) p.2
          (fun _ hv ↦ lt_stageBound p.2 hv)).toFullRankFrame) := by
  classical
  rw [AbstractSimplicialComplex.continuous_prod_iff_faceInclusion]
  intro τ
  let Mτ : ℕ := (τ.1.image Sigma.fst).sup id + 1
  have hMτ : 1 ≤ Mτ := Nat.succ_le_succ (Nat.zero_le _)
  have hsupp_sub (y : StandardSimplex τ.1) :
      (faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ y).1.support ⊆ τ.1 := by
    intro v hv
    by_contra hvnot
    have hset : y.1 ∈ {z : (Σ _ : ℕ, G) →₀ ℝ | z v = 0} :=
      convexHull_min (by
        rintro z hz
        simp only [Finset.coe_image, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Finsupp.single_eq_of_ne (fun h : v = w ↦ hvnot (h ▸ hw)))
        (by
          intro a ha b hb s t _ _ _
          simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply] at ha hb ⊢
          rw [ha, hb]; ring) y.2
    have h0 : (faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ y).1 v = 0 := by
      rw [faceInclusion_val]; exact hset
    exact Finsupp.mem_support_iff.mp hv h0
  have hxMτ (y : StandardSimplex τ.1) :
      ∀ v ∈ (faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ y).1.support, v.1 < Mτ := fun v hv ↦ by
    have hle : v.1 ≤ (τ.1.image Sigma.fst).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem Sigma.fst (hsupp_sub y hv))
    dsimp only [Mτ]; omega
  let Fτ : P × StandardSimplex τ.1 → finiteOrthonormalFrame ℂ r (Mτ * r) := fun p ↦
    milnorFrameAt ρ (U p.1) Mτ (faceInclusion _ τ p.2) (hxMτ p.2)
  have hFτ_cont : Continuous Fτ := by
    refine Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun q ↦ ?_) _
    set i := (finProdFinEquiv.symm q).1
    set b := (finProdFinEquiv.symm q).2
    have hEq : (fun p : P × StandardSimplex τ.1 ↦ (Fτ p).1 a q) =
        fun p ↦ ∑ v ∈ τ.1, if v.1 = i.1 then
          ((Real.sqrt ((faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ p.2).1 v) : ℝ) : ℂ) *
            ((ρ v.2 * (U p.1)⁻¹).1 a b) else 0 := funext fun p ↦ by
      change ∑ v ∈ (faceInclusion _ τ p.2).1.support, _ = ∑ v ∈ τ.1, _
      exact Finset.sum_subset (hsupp_sub p.2) fun v _ hvnot ↦ by
        have h0 : (faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ p.2).1 v = 0 :=
          Finsupp.notMem_support_iff.mp hvnot
        rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, ite_self]
    change Continuous fun p : P × StandardSimplex τ.1 ↦ (Fτ p).1 a q
    rw [hEq]
    have hSumCont : ∀ (s : Finset (Σ _ : ℕ, G)) (f : (Σ _ : ℕ, G) → P × StandardSimplex τ.1 → ℂ),
        (∀ v ∈ s, Continuous (f v)) → Continuous fun p ↦ ∑ v ∈ s, f v p := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | insert a s ha ih =>
        exact ((hf a (Finset.mem_insert_self _ _)).add
          (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))).congr fun p ↦ by
            change f a p + ∑ v ∈ s, f v p = ∑ v ∈ insert a s, f v p
            exact (Finset.sum_insert (f := fun v ↦ f v p) ha).symm
    refine hSumCont τ.1 _ fun v _ ↦ ?_
    by_cases hvi : v.1 = i.1
    · simp only [hvi, ↓reduceIte]
      have hcoord : Continuous fun p : P × StandardSimplex τ.1 ↦
          (faceInclusion (indexedJoin fun _ : ℕ ↦ G) τ p.2).1 v :=
        (continuous_apply v).comp
          ((continuous_realization_coe _).comp
            ((continuous_faceInclusion _ τ).comp continuous_snd))
      have hmat : Continuous fun p : P × StandardSimplex τ.1 ↦ (ρ v.2 * (U p.1)⁻¹).1 a b := by
        have hEqMat : (fun p : P × StandardSimplex τ.1 ↦ (ρ v.2 * (U p.1)⁻¹).1 a b) =
            fun p ↦ ∑ c : Fin r, (ρ v.2).1 a c * star ((U p.1).1 b c) := funext fun p ↦ by
          change ((ρ v.2).1 * (U p.1).1ᴴ) a b = _
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hEqMat]
        have hFinCont : ∀ (s : Finset (Fin r)) (f : Fin r → P × StandardSimplex τ.1 → ℂ),
            (∀ c ∈ s, Continuous (f c)) → Continuous fun p ↦ ∑ c ∈ s, f c p := by
          intro s f hf
          induction s using Finset.induction_on with
          | empty => simpa only [Finset.sum_empty] using continuous_const
          | insert c s hc ih =>
            exact ((hf c (Finset.mem_insert_self _ _)).add
              (ih fun d hd ↦ hf d (Finset.mem_insert_of_mem hd))).congr fun p ↦ by
                change f c p + ∑ d ∈ s, f d p = ∑ d ∈ insert c s, f d p
                exact (Finset.sum_insert (f := fun d ↦ f d p) hc).symm
        have hMcont : Continuous fun p : P × StandardSimplex τ.1 ↦ (U p.1).1 :=
          continuous_subtype_val.comp (hU.comp continuous_fst)
        refine hFinCont Finset.univ _ fun c _ ↦ continuous_const.mul (continuous_star.comp ?_)
        exact (continuous_apply c).comp ((continuous_apply b).comp hMcont)
      exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcoord)).mul hmat
    · simp only [hvi, ↓reduceIte]; exact continuous_const
  have hContτ : Continuous fun p : P × StandardSimplex τ.1 ↦
      grassmannToComplexBU (Nat.le_mul_of_pos_left r hMτ)
        (frameSpan (Fτ p).toFullRankFrame) :=
    (grassmannToComplexBU (Nat.le_mul_of_pos_left r hMτ)).continuous.comp
      ((continuous_frameSpan.comp continuous_toFullRankFrame).comp hFτ_cont)
  exact hContτ.congr fun p ↦
    (grassmannToComplexBU_milnorFrameAt_eq ρ (U p.1) (stageBound_pos _) hMτ _ _ (hxMτ p.2)).symm

private lemma mapDomain_apply_of_injOn {α β : Type*} {f : α → β} (x : α →₀ ℝ)
    (hf : Set.InjOn f (x.support : Set α)) (a : α) (ha : a ∈ x.support) :
    Finsupp.mapDomain f x (f a) = x a := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum, Finset.sum_apply']
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    exact Finsupp.single_eq_of_ne (fun h ↦ hba (hf ha hb h).symm)
  · intro hnot; exact absurd ha hnot

private lemma support_mapDomain_of_injOn {α β : Type*} [DecidableEq β] {f : α → β} (x : α →₀ ℝ)
    (hf : Set.InjOn f (x.support : Set α)) :
    (Finsupp.mapDomain f x).support = x.support.image f := by
  ext w
  rw [Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hne
    have hmem : w ∈ (Finsupp.mapDomain f x).support := Finsupp.mem_support_iff.mpr hne
    exact Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
  · rintro ⟨a, ha, rfl⟩
    rw [mapDomain_apply_of_injOn x hf a ha]
    exact Finsupp.mem_support_iff.mp ha

private def universalMapOfUnitary {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
    C(universalGSpace G, complexBU) :=
  let F : C(PUnit.{1} × universalGSpace G, complexBU) :=
    ⟨fun p ↦ grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos p.2))
      (frameSpan (milnorFrameAt ρ 1 (stageBound p.2) p.2
        (fun _ hv ↦ lt_stageBound p.2 hv)).toFullRankFrame),
      continuous_milnorGlobal_family ρ (fun _ : PUnit.{1} ↦ 1) continuous_const⟩
  F.comp ⟨fun x ↦ (PUnit.unit, x), continuous_const.prodMk continuous_id⟩

private lemma universalMapOfUnitary_apply {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (x : universalGSpace G) :
    universalMapOfUnitary ρ x =
      grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos x))
        (frameSpan (milnorFrameAt ρ 1 (stageBound x) x
          (fun _ hv ↦ lt_stageBound x hv)).toFullRankFrame) :=
  rfl

private lemma universalMapOfUnitary_smul {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ)
    (g : G) (x : universalGSpace G) :
    universalMapOfUnitary ρ (g • x) = universalMapOfUnitary ρ x := by
  let M := max (stageBound x) (stageBound (g • x))
  have hM1 : 1 ≤ M := (stageBound_pos x).trans (le_max_left _ _)
  have hxM : ∀ v ∈ x.1.support, v.1 < M := fun v hv ↦
    lt_of_lt_of_le (lt_stageBound x hv) (le_max_left _ _)
  have hgxM : ∀ v ∈ (g • x).1.support, v.1 < M := fun v hv ↦
    lt_of_lt_of_le (lt_stageBound (g • x) hv) (le_max_right _ _)
  rw [universalMapOfUnitary_apply, universalMapOfUnitary_apply,
    grassmannToComplexBU_milnorFrameAt_eq ρ 1 (stageBound_pos (g • x)) hM1 _ _ hgxM,
    grassmannToComplexBU_milnorFrameAt_eq ρ 1 (stageBound_pos x) hM1 _ _ hxM,
    milnorFrameAt_smul ρ 1 M g x hxM hgxM, frameSpan_toFullRankFrame_smul]

/-- Global classifying map `B G → complexBU` associated to any unitary matrix representation
`ρ : G →* Matrix.unitaryGroup (Fin r) ℂ` (`\label{def:sct-mrm-bmap}`). -/
def classifyingMapOfUnitary {r : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
    C(classifyingSpace G, complexBU) :=
  classifyingSpaceLift (universalMapOfUnitary ρ) (universalMapOfUnitary_smul ρ)

private lemma classifyingMapOfUnitary_proj_of_bound {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (hM : 1 ≤ M)
    (x : universalGSpace G) (hxM : ∀ v ∈ x.1.support, v.1 < M) :
    classifyingMapOfUnitary ρ (classifyingSpaceProj G x) =
      grassmannToComplexBU (Nat.le_mul_of_pos_left r hM)
        (frameSpan (milnorFrameAt ρ 1 M x hxM).toFullRankFrame) := by
  rw [classifyingMapOfUnitary, classifyingSpaceLift_apply]
  exact grassmannToComplexBU_milnorFrameAt_eq ρ 1 (stageBound_pos x) hM x _ hxM

/-- `classifyingMapOfUnitary ρ` strictly preserves basepoints
(`\label{thm:sct-mrm-bmap-props}`). -/
@[simp] theorem classifyingMapOfUnitary_basepoint {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) :
    classifyingMapOfUnitary ρ (classifyingSpaceBasepoint G) = complexBUBase := by
  rw [← classifyingSpaceProj_universalGSpaceBasepoint, classifyingMapOfUnitary,
    classifyingSpaceLift_apply]
  exact milnorFrameAt_basepoint_bu ρ 1

/-- Strict functoriality of `classifyingMapOfUnitary` along group homomorphisms
(`\label{thm:sct-mrm-bmap-props}`). -/
@[simp] theorem classifyingMapOfUnitary_comp {H : Type*} [Group H] {r : ℕ}
    (ρ : H →* Matrix.unitaryGroup (Fin r) ℂ) (φ : G →* H) :
    (classifyingMapOfUnitary ρ).comp φ.classifyingSpaceMap =
      classifyingMapOfUnitary (ρ.comp φ) := by
  classical
  apply classifyingSpace_continuousMap_ext; intro x
  rw [ContinuousMap.comp_apply, MonoidHom.classifyingSpaceMap_proj]
  let M := max (stageBound x) (stageBound (φ.universalGSpaceMap x))
  have hM : 1 ≤ M := (stageBound_pos x).trans (le_max_left _ _)
  have hxM : ∀ v ∈ x.1.support, v.1 < M := fun v hv ↦
    lt_of_lt_of_le (lt_stageBound x hv) (le_max_left _ _)
  have hφxM : ∀ v ∈ (φ.universalGSpaceMap x).1.support, v.1 < M := fun v hv ↦
    lt_of_lt_of_le (lt_stageBound _ hv) (le_max_right _ _)
  rw [classifyingMapOfUnitary_proj_of_bound ρ hM _ hφxM,
    classifyingMapOfUnitary_proj_of_bound (ρ.comp φ) hM x hxM]
  congr 3
  apply Subtype.ext; funext a p
  change milnorRowMatrix ρ 1 M (φ.universalGSpaceMap x) a p =
    milnorRowMatrix (ρ.comp φ) 1 M x a p
  let g : (Σ _ : ℕ, G) → Σ _ : ℕ, H := fun v ↦ ⟨v.1, φ v.2⟩
  have hval : (φ.universalGSpaceMap x).1 = Finsupp.mapDomain g x.1 :=
    MonoidHom.universalGSpaceMap_val φ x
  have hInjOn : Set.InjOn g (x.1.support : Set (Σ _ : ℕ, G)) := fun v hv w hw hvw ↦
    eq_of_mem_support_fst_eq x hv hw (congrArg (Sigma.fst : (Σ _ : ℕ, H) → ℕ) hvw)
  have hsupp : (φ.universalGSpaceMap x).1.support = x.1.support.image g := by
    rw [hval]; exact support_mapDomain_of_injOn x.1 hInjOn
  simp only [milnorRowMatrix]
  rw [hsupp, Finset.sum_image (fun v hv w hw hvw ↦ hInjOn hv hw hvw)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hgv : (φ.universalGSpaceMap x).1 (g v) = x.1 v := by
    rw [hval]; exact mapDomain_apply_of_injOn x.1 hInjOn v hv
  rw [hgv]; rfl

/-- Zero-dimensional unitary representation maps strictly to `complexBUBase`
(`\label{thm:sct-mrm-bmap-props}`). -/
@[simp] theorem classifyingMapOfUnitary_trivZero :
    classifyingMapOfUnitary (unitaryTrivZero G) =
      ContinuousMap.const (classifyingSpace G) complexBUBase := by
  apply classifyingSpace_continuousMap_ext; intro x
  rw [classifyingMapOfUnitary_proj_of_bound (unitaryTrivZero G) (stageBound_pos x) x
    (fun _ hv ↦ lt_stageBound x hv), ContinuousMap.const_apply]
  exact grassmannToComplexBU_zero _ _

/-- Reindexing along `r₁ = r₂` preserves `classifyingMapOfUnitary` strictly
(`\label{thm:sct-mrm-bmap-props}`). -/
@[simp] theorem classifyingMapOfUnitary_unitaryCast {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (ρ : G →* Matrix.unitaryGroup (Fin r₁) ℂ) :
    classifyingMapOfUnitary (unitaryCast h ρ) = classifyingMapOfUnitary ρ := by
  subst h
  rw [unitaryCast_rfl]

/-- **Global Pointed Conjugacy Homotopy**: unitarily conjugate representations induce homotopic
maps `classifyingSpace G → complexBU` relative to `{classifyingSpaceBasepoint G}`
(`\label{thm:sct-mrm-conj}`). -/
theorem homotopicRel_classifyingMapOfUnitary_of_conj {r : ℕ}
    (ρ₁ ρ₂ : G →* Matrix.unitaryGroup (Fin r) ℂ) (U : Matrix.unitaryGroup (Fin r) ℂ)
    (hconj : ∀ g : G, ρ₂ g = U * ρ₁ g * U⁻¹) :
    (classifyingMapOfUnitary ρ₁).HomotopicRel (classifyingMapOfUnitary ρ₂)
      {classifyingSpaceBasepoint G} := by
  obtain ⟨γ⟩ := (inferInstance : PathConnectedSpace (Matrix.unitaryGroup (Fin r) ℂ)).joined 1 U
  let H_tot : I × universalGSpace G → complexBU := fun p ↦
    grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos p.2))
      (frameSpan (milnorFrameAt ρ₁ (γ p.1) (stageBound p.2) p.2
        (fun _ hv ↦ lt_stageBound p.2 hv)).toFullRankFrame)
  have hH_cont : Continuous H_tot :=
    continuous_milnorGlobal_family ρ₁ γ γ.continuous
  have hH_inv : ∀ (t : I) (g : G) (x : universalGSpace G), H_tot (t, g • x) = H_tot (t, x) := by
    intro t g x
    let M := max (stageBound x) (stageBound (g • x))
    have hM : 1 ≤ M := (stageBound_pos x).trans (le_max_left _ _)
    have hxM : ∀ v ∈ x.1.support, v.1 < M := fun v hv ↦
      lt_of_lt_of_le (lt_stageBound x hv) (le_max_left _ _)
    have hgxM : ∀ v ∈ (g • x).1.support, v.1 < M := fun v hv ↦
      lt_of_lt_of_le (lt_stageBound (g • x) hv) (le_max_right _ _)
    change grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos (g • x))) _ =
      grassmannToComplexBU (Nat.le_mul_of_pos_left r (stageBound_pos x)) _
    rw [grassmannToComplexBU_milnorFrameAt_eq ρ₁ (γ t) (stageBound_pos (g • x)) hM _ _ hgxM,
      grassmannToComplexBU_milnorFrameAt_eq ρ₁ (γ t) (stageBound_pos x) hM _ _ hxM,
      milnorFrameAt_smul ρ₁ (γ t) M g x hxM hgxM, frameSpan_toFullRankFrame_smul]
  let Hfun : I × classifyingSpace G → complexBU := fun p ↦
    classifyingSpaceLift
      ⟨fun x ↦ H_tot (p.1, x), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
      (hH_inv p.1) p.2
  have hHfun_proj (t : I) (x : universalGSpace G) :
      Hfun (t, classifyingSpaceProj G x) = H_tot (t, x) :=
    classifyingSpaceLift_apply _ _ x
  have hHfun_cont : Continuous Hfun :=
    (isQuotientMap_classifyingSpaceProj G).continuous_lift_prod_right
      (hH_cont.congr fun p ↦ (hHfun_proj p.1 p.2).symm)
  refine ⟨{
    toFun := Hfun
    continuous_toFun := hHfun_cont
    map_zero_left := fun b ↦ by
      obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective G b
      rw [hHfun_proj]
      simp only [H_tot, γ.source]
      exact (classifyingMapOfUnitary_proj_of_bound ρ₁ (stageBound_pos x) x
        (fun _ hv ↦ lt_stageBound x hv)).symm
    map_one_left := fun b ↦ by
      obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective G b
      rw [hHfun_proj]
      simp only [H_tot, γ.target]
      rw [classifyingMapOfUnitary_proj_of_bound ρ₂ (stageBound_pos x) x
        (fun _ hv ↦ lt_stageBound x hv)]
      congr 1
      have hF : milnorFrameAt ρ₁ U (stageBound x) x (fun _ hv ↦ lt_stageBound x hv) =
          U⁻¹ • milnorFrameAt ρ₂ 1 (stageBound x) x (fun _ hv ↦ lt_stageBound x hv) := by
        apply Subtype.ext; funext a p
        change ∑ v ∈ x.1.support, (if v.1 = (finProdFinEquiv.symm p).1.1 then
            ((Real.sqrt (x.1 v) : ℝ) : ℂ) *
              ((ρ₁ v.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2) else 0) =
          (∑ c : Fin r, (U⁻¹).1 a c • milnorRowMatrix ρ₂ 1 (stageBound x) x c) p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, milnorRowMatrix, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hvi : v.1 = (finProdFinEquiv.symm p).1.1
        · have hmul : U⁻¹ * ρ₂ v.2 = ρ₁ v.2 * U⁻¹ := by rw [hconj v.2]; group
          have hent : (ρ₁ v.2 * U⁻¹).1 a (finProdFinEquiv.symm p).2 =
              ∑ c : Fin r, (U⁻¹).1 a c * (ρ₂ v.2).1 c (finProdFinEquiv.symm p).2 := by
            rw [← hmul, Submonoid.coe_mul, Matrix.mul_apply]
          simp only [hvi, ↓reduceIte, mul_one, inv_one, hent, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        · simp only [hvi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [hF, frameSpan_toFullRankFrame_smul]
    prop' := fun t b hb ↦ by
      rw [Set.mem_singleton_iff] at hb; subst hb
      dsimp only [ContinuousMap.coe_mk]
      rw [classifyingMapOfUnitary_basepoint, ← classifyingSpaceProj_universalGSpaceBasepoint,
        hHfun_proj]
      exact milnorFrameAt_basepoint_bu ρ₁ (γ t) }⟩

end GlobalUnitaryClassifyingMap

/-! ### 3. Finite Milnor Stages and Stage Grassmannian Classifying Maps -/

section FiniteStages

/-- Finite Milnor join stage `E_M G := |(Fin M) * G|` wrapped as a dedicated structure
(`\label{def:sct-mrm-stage}`). -/
@[ext] structure MilnorStage (G : Type*) (M : ℕ) where
  /-- Underlying point in the realization of the `M`-fold join of `G`. -/
  toRealization : (indexedJoin fun _ : Fin M ↦ G).Realization

instance instTopologicalSpaceMilnorStage (G : Type*) (M : ℕ) :
    TopologicalSpace (MilnorStage G M) :=
  TopologicalSpace.induced MilnorStage.toRealization inferInstance

/-- Canonical homeomorphism `MilnorStage G M ≃ₜ |(Fin M) * G|` (`\label{def:sct-mrm-stage}`). -/
def milnorStageHomeomorph (G : Type*) (M : ℕ) :
    MilnorStage G M ≃ₜ (indexedJoin fun _ : Fin M ↦ G).Realization where
  toFun := MilnorStage.toRealization
  invFun := MilnorStage.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instT2SpaceMilnorStage (G : Type*) (M : ℕ) : T2Space (MilnorStage G M) :=
  (milnorStageHomeomorph G M).isEmbedding.t2Space

instance instCompactSpaceMilnorStage (G : Type*) [Finite G] (M : ℕ) :
    CompactSpace (MilnorStage G M) :=
  (milnorStageHomeomorph G M).symm.compactSpace

/-- Underlying vertex-relabelling translation on `MilnorStage G M`
(`\label{def:sct-mrm-stage}`). -/
def milnorStageSmulFun {G : Type*} [Group G] (M : ℕ) (g : G) (x : MilnorStage G M) :
    MilnorStage G M :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq G := Classical.decEq G
  ⟨(indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ G)
    id Function.injective_id (fun _ h ↦ g * h)).realizationMap x.toRealization⟩

private lemma milnorStageSmulFun_val {G : Type*} [Group G] (M : ℕ) (g : G) (x : MilnorStage G M) :
    (milnorStageSmulFun M g x).toRealization.1 =
      Finsupp.mapDomain (fun v : Σ _ : Fin M, G ↦ ⟨v.1, g * v.2⟩) x.toRealization.1 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ G)
      id Function.injective_id (fun _ h ↦ g * h)) x.toRealization).trans
    (congrArg (Finsupp.mapDomain · x.toRealization.1)
      (funext (indexedJoinMap_apply (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ G)
        id Function.injective_id (fun _ h ↦ g * h))))

/-- Free left action of `G` on `MilnorStage G M` relabelling vertices
(`\label{def:sct-mrm-stage}`). -/
instance instMulActionMilnorStage {G : Type*} [Group G] (M : ℕ) :
    MulAction G (MilnorStage G M) where
  smul := milnorStageSmulFun M
  one_smul x := MilnorStage.ext <| Subtype.ext <| by
    change (milnorStageSmulFun M (1 : G) x).toRealization.1 = x.toRealization.1
    rw [milnorStageSmulFun_val]
    have hf : (fun v : Σ _ : Fin M, G ↦ (⟨v.1, (1 : G) * v.2⟩ : Σ _ : Fin M, G)) = id :=
      funext fun v ↦ by cases v; simp
    rw [hf, Finsupp.mapDomain_id]
  mul_smul g h x := MilnorStage.ext <| Subtype.ext <| by
    change (milnorStageSmulFun M (g * h) x).toRealization.1 =
      (milnorStageSmulFun M g (milnorStageSmulFun M h x)).toRealization.1
    rw [milnorStageSmulFun_val, milnorStageSmulFun_val, milnorStageSmulFun_val,
      ← Finsupp.mapDomain_comp]
    congr 1; funext v; cases v; simp [mul_assoc]

theorem milnorStage_smul_val {G : Type*} [Group G] (M : ℕ) (g : G) (x : MilnorStage G M) :
    (g • x).toRealization.1 =
      Finsupp.mapDomain (fun v : Σ _ : Fin M, G ↦ ⟨v.1, g * v.2⟩) x.toRealization.1 :=
  milnorStageSmulFun_val M g x

instance instContinuousConstSMulMilnorStage {G : Type*} [Group G] (M : ℕ) :
    ContinuousConstSMul G (MilnorStage G M) where
  continuous_const_smul g := by
    let : DecidableEq (Fin M) := Classical.decEq (Fin M)
    let : DecidableEq G := Classical.decEq G
    exact (milnorStageHomeomorph G M).symm.continuous.comp
      ((indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ G)
        id Function.injective_id (fun _ h ↦ g * h)).realizationMap.continuous.comp
        (milnorStageHomeomorph G M).continuous)

/-- Finite classifying stage `B_M G := E_M G / G` (`\label{def:sct-mrm-stage}`). -/
def ClassifyingStage (G : Type*) [Group G] (M : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient G (MilnorStage G M)

instance instTopologicalSpaceClassifyingStage (G : Type*) [Group G] (M : ℕ) :
    TopologicalSpace (ClassifyingStage G M) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient G (MilnorStage G M)))

/-- Orbit projection `E_M G → B_M G` (`\label{def:sct-mrm-stage}`). -/
def classifyingStageProj (G : Type*) [Group G] (M : ℕ) :
    MilnorStage G M → ClassifyingStage G M :=
  Quotient.mk (MulAction.orbitRel G (MilnorStage G M))

theorem isQuotientMap_classifyingStageProj (G : Type*) [Group G] (M : ℕ) :
    IsQuotientMap (classifyingStageProj G M) :=
  isQuotientMap_quotient_mk'

@[fun_prop] theorem continuous_classifyingStageProj (G : Type*) [Group G] (M : ℕ) :
    Continuous (classifyingStageProj G M) :=
  (isQuotientMap_classifyingStageProj G M).continuous

theorem classifyingStageProj_surjective (G : Type*) [Group G] (M : ℕ) :
    Function.Surjective (classifyingStageProj G M) :=
  (isQuotientMap_classifyingStageProj G M).surjective

@[simp] theorem classifyingStageProj_smul {G : Type*} [Group G] (M : ℕ) (g : G)
    (x : MilnorStage G M) :
    classifyingStageProj G M (g • x) = classifyingStageProj G M x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

instance instCompactSpaceClassifyingStage (G : Type*) [Group G] [Finite G] (M : ℕ) :
    CompactSpace (ClassifyingStage G M) :=
  ⟨by
    rw [← Set.range_eq_univ.mpr (classifyingStageProj_surjective G M)]
    exact isCompact_range (continuous_classifyingStageProj G M)⟩

/-- Descent of a `G`-invariant continuous map `E_M G → X` to `B_M G → X`
(`\label{def:sct-mrm-stage}`). -/
def classifyingStageLift {G X : Type*} [Group G] [TopologicalSpace X] {M : ℕ}
    (f : C(MilnorStage G M, X)) (hf : ∀ (g : G) (x : MilnorStage G M), f (g • x) = f x) :
    C(ClassifyingStage G M, X) where
  toFun := Quotient.lift f fun _ _ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf g _
  continuous_toFun := continuous_quot_lift _ f.continuous

@[simp] theorem classifyingStageLift_apply {G X : Type*} [Group G] [TopologicalSpace X] {M : ℕ}
    (f : C(MilnorStage G M, X)) (hf : ∀ (g : G) (x : MilnorStage G M), f (g • x) = f x)
    (x : MilnorStage G M) :
    classifyingStageLift f hf (classifyingStageProj G M x) = f x := by
  unfold classifyingStageLift classifyingStageProj; rfl

/-- Inclusion `E_M G ↪ universalGSpace G` (`\label{def:sct-mrm-stage}`). -/
def milnorStageIncl (G : Type*) (M : ℕ) : C(MilnorStage G M, universalGSpace G) :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq ℕ := Classical.decEq ℕ
  let _ : DecidableEq G := Classical.decEq G
  ((indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : ℕ ↦ G)
    Fin.val Fin.val_injective (fun _ ↦ id)).realizationMap).comp
    ⟨(milnorStageHomeomorph G M), (milnorStageHomeomorph G M).continuous⟩

theorem milnorStageIncl_val (G : Type*) (M : ℕ) (x : MilnorStage G M) :
    (milnorStageIncl G M x).1 =
      Finsupp.mapDomain (fun v : Σ _ : Fin M, G ↦ ⟨v.1.1, v.2⟩) x.toRealization.1 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq ℕ := Classical.decEq ℕ
  let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : ℕ ↦ G)
      Fin.val Fin.val_injective (fun _ ↦ id)) x.toRealization).trans
    (congrArg (Finsupp.mapDomain · x.toRealization.1)
      (funext (indexedJoinMap_apply (A := fun _ : Fin M ↦ G) (B := fun _ : ℕ ↦ G)
        Fin.val Fin.val_injective (fun _ ↦ id))))

theorem milnorStageIncl_injective (G : Type*) (M : ℕ) :
    Function.Injective (milnorStageIncl G M) := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq ℕ := Classical.decEq ℕ
  let : DecidableEq G := Classical.decEq G
  have hinj : Function.Injective (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : ℕ ↦ G)
      Fin.val Fin.val_injective (fun _ ↦ id)) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [indexedJoinMap_apply, id_eq, Sigma.mk.injEq] at h
    rcases h with ⟨h1, h2⟩
    have h1' : i = j := Fin.ext h1
    subst h1'; cases eq_of_heq h2; rfl
  have h1 := (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_injective_iff
    (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : ℕ ↦ G)
      Fin.val Fin.val_injective (fun _ ↦ id))).mpr hinj
  exact fun x y hxy ↦ (milnorStageHomeomorph G M).injective (h1 hxy)

@[simp] theorem milnorStageIncl_smul {G : Type*} [Group G] (M : ℕ) (g : G)
    (x : MilnorStage G M) :
    milnorStageIncl G M (g • x) = g • milnorStageIncl G M x := by
  apply Subtype.ext
  simp only [milnorStageIncl_val, universalGSpace_smul_val, milnorStage_smul_val,
    ← Finsupp.mapDomain_comp]
  rfl

theorem milnorStageIncl_support_lt {G : Type*} (M : ℕ) (x : MilnorStage G M) :
    ∀ v ∈ (milnorStageIncl G M x).1.support, v.1 < M := by
  classical
  intro v hv
  rw [milnorStageIncl_val] at hv
  have hmem := Finsupp.mapDomain_support hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hmem
  exact w.1.isLt

/-- Canonical inclusion `B_M G ↪ B G` (`\label{def:sct-mrm-stage}`). -/
def classifyingStageIncl (G : Type*) [Group G] (M : ℕ) :
    C(ClassifyingStage G M, classifyingSpace G) :=
  classifyingStageLift
    ((⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :
      C(universalGSpace G, classifyingSpace G)).comp (milnorStageIncl G M))
    (fun g x ↦ by simp)

@[simp] theorem classifyingStageIncl_proj {G : Type*} [Group G] (M : ℕ) (x : MilnorStage G M) :
    classifyingStageIncl G M (classifyingStageProj G M x) =
      classifyingSpaceProj G (milnorStageIncl G M x) := by
  unfold classifyingStageIncl; rw [classifyingStageLift_apply]; rfl

theorem classifyingStageIncl_injective (G : Type*) [Group G] (M : ℕ) :
    Function.Injective (classifyingStageIncl G M) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M a
  obtain ⟨y, rfl⟩ := classifyingStageProj_surjective G M b
  rw [classifyingStageIncl_proj, classifyingStageIncl_proj, classifyingSpaceProj_eq_iff,
    MulAction.mem_orbit_iff] at hab
  obtain ⟨g, hg⟩ := hab
  rw [← milnorStageIncl_smul] at hg
  have hxy : g • y = x := milnorStageIncl_injective G M hg
  rw [← hxy, classifyingStageProj_smul]

/-- For finite `G`, `classifyingStageIncl G M` is a closed embedding into `classifyingSpace G`
(`\label{thm:sct-mrm-stage-closed}`). -/
theorem isClosedEmbedding_classifyingStageIncl (G : Type*) [Group G] [Finite G] (M : ℕ) :
    IsClosedEmbedding (classifyingStageIncl G M) :=
  (classifyingStageIncl G M).continuous.isClosedEmbedding (classifyingStageIncl_injective G M)

instance instT2SpaceClassifyingStage (G : Type*) [Group G] [Finite G] (M : ℕ) :
    T2Space (ClassifyingStage G M) :=
  (isClosedEmbedding_classifyingStageIncl G M).t2Space

/-- Transition map `E_M G ↪ E_N G` for `M ≤ N` (`\label{def:sct-mrm-stage}`). -/
def milnorStageStep (G : Type*) {M N : ℕ} (h : M ≤ N) :
    C(MilnorStage G M, MilnorStage G N) :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq (Fin N) := Classical.decEq (Fin N)
  let _ : DecidableEq G := Classical.decEq G
  (⟨(milnorStageHomeomorph G N).symm, (milnorStageHomeomorph G N).symm.continuous⟩ :
    C(_, _)).comp
    (((indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin N ↦ G)
      (Fin.castLE h) (Fin.castLE_injective h) (fun _ ↦ id)).realizationMap).comp
      ⟨(milnorStageHomeomorph G M), (milnorStageHomeomorph G M).continuous⟩)

theorem milnorStageStep_val (G : Type*) {M N : ℕ} (h : M ≤ N) (x : MilnorStage G M) :
    (milnorStageStep G h x).toRealization.1 =
      Finsupp.mapDomain (fun v : Σ _ : Fin M, G ↦ ⟨Fin.castLE h v.1, v.2⟩) x.toRealization.1 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq (Fin N) := Classical.decEq (Fin N)
  let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin N ↦ G)
      (Fin.castLE h) (Fin.castLE_injective h) (fun _ ↦ id)) x.toRealization).trans
    (congrArg (Finsupp.mapDomain · x.toRealization.1)
      (funext (indexedJoinMap_apply (A := fun _ : Fin M ↦ G) (B := fun _ : Fin N ↦ G)
        (Fin.castLE h) (Fin.castLE_injective h) (fun _ ↦ id))))

@[simp] theorem milnorStageStep_smul {G : Type*} [Group G] {M N : ℕ} (h : M ≤ N)
    (g : G) (x : MilnorStage G M) :
    milnorStageStep G h (g • x) = g • milnorStageStep G h x := by
  apply MilnorStage.ext; apply Subtype.ext
  simp only [milnorStageStep_val, milnorStage_smul_val, ← Finsupp.mapDomain_comp]
  rfl

/-- Transition map `B_M G ↪ B_N G` for `M ≤ N` (`\label{def:sct-mrm-stage}`). -/
def classifyingStageStep (G : Type*) [Group G] {M N : ℕ} (h : M ≤ N) :
    C(ClassifyingStage G M, ClassifyingStage G N) :=
  classifyingStageLift
    ((⟨classifyingStageProj G N, continuous_classifyingStageProj G N⟩ :
      C(MilnorStage G N, ClassifyingStage G N)).comp (milnorStageStep G h))
    (fun g x ↦ by simp)

@[simp] theorem classifyingStageStep_proj (G : Type*) [Group G] {M N : ℕ} (h : M ≤ N)
    (x : MilnorStage G M) :
    classifyingStageStep G h (classifyingStageProj G M x) =
      classifyingStageProj G N (milnorStageStep G h x) := by
  unfold classifyingStageStep; rw [classifyingStageLift_apply]; rfl

@[simp] theorem classifyingStageIncl_comp_step (G : Type*) [Group G] {M N : ℕ} (h : M ≤ N) :
    (classifyingStageIncl G N).comp (classifyingStageStep G h) = classifyingStageIncl G M := by
  apply ContinuousMap.ext; intro b
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
  rw [ContinuousMap.comp_apply, classifyingStageStep_proj, classifyingStageIncl_proj,
    classifyingStageIncl_proj]
  congr 1; apply Subtype.ext
  simp only [milnorStageIncl_val, milnorStageStep_val, ← Finsupp.mapDomain_comp]
  rfl

/-- Total-space stage map `E_M G → E_M H` induced by `φ : G →* H`
(`\label{def:sct-mrm-stage}`). -/
def milnorStageMap {G H : Type*} [Group G] [Group H] (φ : G →* H) (M : ℕ) :
    C(MilnorStage G M, MilnorStage H M) :=
  let _ : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let _ : DecidableEq G := Classical.decEq G
  let _ : DecidableEq H := Classical.decEq H
  (⟨(milnorStageHomeomorph H M).symm, (milnorStageHomeomorph H M).symm.continuous⟩ :
    C(_, _)).comp
    (((indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ H)
      id Function.injective_id (fun _ ↦ φ)).realizationMap).comp
      ⟨(milnorStageHomeomorph G M), (milnorStageHomeomorph G M).continuous⟩)

theorem milnorStageMap_val {G H : Type*} [Group G] [Group H] (φ : G →* H) (M : ℕ)
    (x : MilnorStage G M) :
    (milnorStageMap φ M x).toRealization.1 =
      Finsupp.mapDomain (fun v : Σ _ : Fin M, G ↦ ⟨v.1, φ v.2⟩) x.toRealization.1 := by
  let : DecidableEq (Fin M) := Classical.decEq (Fin M)
  let : DecidableEq G := Classical.decEq G
  let : DecidableEq H := Classical.decEq H
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ H)
      id Function.injective_id (fun _ ↦ φ)) x.toRealization).trans
    (congrArg (Finsupp.mapDomain · x.toRealization.1)
      (funext (indexedJoinMap_apply (A := fun _ : Fin M ↦ G) (B := fun _ : Fin M ↦ H)
        id Function.injective_id (fun _ ↦ φ))))

@[simp] theorem milnorStageMap_smul {G H : Type*} [Group G] [Group H] (φ : G →* H) (M : ℕ)
    (g : G) (x : MilnorStage G M) :
    milnorStageMap φ M (g • x) = φ g • milnorStageMap φ M x := by
  apply MilnorStage.ext; apply Subtype.ext
  simp only [milnorStageMap_val, milnorStage_smul_val, ← Finsupp.mapDomain_comp]
  congr 1; funext v; simp

/-- Functorial stage map `B_M G → B_M H` induced by `φ : G →* H`
(`\label{def:sct-mrm-stage}`). -/
def classifyingStageMap {G H : Type*} [Group G] [Group H] (φ : G →* H) (M : ℕ) :
    C(ClassifyingStage G M, ClassifyingStage H M) :=
  classifyingStageLift
    ((⟨classifyingStageProj H M, continuous_classifyingStageProj H M⟩ :
      C(MilnorStage H M, ClassifyingStage H M)).comp (milnorStageMap φ M))
    (fun g x ↦ by simp)

@[simp] theorem classifyingStageMap_proj {G H : Type*} [Group G] [Group H] (φ : G →* H) (M : ℕ)
    (x : MilnorStage G M) :
    classifyingStageMap φ M (classifyingStageProj G M x) =
      classifyingStageProj H M (milnorStageMap φ M x) := by
  unfold classifyingStageMap; rw [classifyingStageLift_apply]; rfl

@[simp] theorem classifyingStageIncl_comp_map {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (M : ℕ) :
    (classifyingStageIncl H M).comp (classifyingStageMap φ M) =
      φ.classifyingSpaceMap.comp (classifyingStageIncl G M) := by
  apply ContinuousMap.ext; intro b
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, classifyingStageMap_proj,
    classifyingStageIncl_proj, classifyingStageIncl_proj, MonoidHom.classifyingSpaceMap_proj]
  congr 1; apply Subtype.ext
  rw [milnorStageIncl_val, milnorStageMap_val, MonoidHom.universalGSpaceMap_val,
    milnorStageIncl_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Basepoint of `ClassifyingStage G M` for `1 ≤ M` (`\label{def:sct-mrm-stage}`). -/
def classifyingStageBasepoint (G : Type*) [Group G] {M : ℕ} (hM : 1 ≤ M) :
    ClassifyingStage G M :=
  classifyingStageProj G M ⟨(indexedJoin fun _ : Fin M ↦ G).vertex ⟨⟨0, hM⟩, 1⟩⟩

@[simp] theorem classifyingStageIncl_basepoint (G : Type*) [Group G] {M : ℕ} (hM : 1 ≤ M) :
    classifyingStageIncl G M (classifyingStageBasepoint G hM) = classifyingSpaceBasepoint G := by
  rw [classifyingStageBasepoint, classifyingStageIncl_proj,
    ← classifyingSpaceProj_universalGSpaceBasepoint]
  congr 1; apply Subtype.ext
  rw [milnorStageIncl_val, AbstractSimplicialComplex.vertex_val, universalGSpaceBasepoint_val,
    Finsupp.mapDomain_single]

/-- Orthonormal Milnor frame on the finite stage `MilnorStage G M` (`1 ≤ M`)
(`\label{def:sct-mrm-stage-frame}`). -/
def unitaryStageFrame {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (_hM : 1 ≤ M) :
    C(MilnorStage G M, finiteOrthonormalFrame ℂ r (M * r)) where
  toFun x := milnorFrameAt ρ 1 M (milnorStageIncl G M x) (milnorStageIncl_support_lt M x)
  continuous_toFun := by
    have hcomp : Continuous fun y : (indexedJoin fun _ : Fin M ↦ G).Realization ↦
        milnorFrameAt ρ 1 M (milnorStageIncl G M ⟨y⟩) (milnorStageIncl_support_lt M ⟨y⟩) := by
      rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
      intro τ
      refine Continuous.subtype_mk (continuous_pi fun a ↦ continuous_pi fun q ↦ ?_) _
      set i := (finProdFinEquiv.symm q).1
      set b := (finProdFinEquiv.symm q).2
      have hsupp_sub (y : StandardSimplex τ.1) :
          (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1.support ⊆ τ.1 := by
        intro v hv
        by_contra hvnot
        have hset : y.1 ∈ {z : (Σ _ : Fin M, G) →₀ ℝ | z v = 0} :=
          convexHull_min (by
            rintro z hz
            simp only [Finset.coe_image, Set.mem_image] at hz
            obtain ⟨w, hw, rfl⟩ := hz
            exact Finsupp.single_eq_of_ne (fun h : v = w ↦ hvnot (h ▸ hw)))
            (by
              intro u₁ hu₁ u₂ hu₂ s t _ _ _
              simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply] at hu₁ hu₂ ⊢
              rw [hu₁, hu₂]; ring) y.2
        have h0 : (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1 v = 0 := by
          rw [faceInclusion_val]; exact hset
        exact Finsupp.mem_support_iff.mp hv h0
      have hEq : (fun y : StandardSimplex τ.1 ↦
          (milnorFrameAt ρ 1 M (milnorStageIncl G M ⟨faceInclusion _ τ y⟩)
            (milnorStageIncl_support_lt M ⟨faceInclusion _ τ y⟩)).1 a q) =
          fun y ↦ ∑ v ∈ τ.1, if v.1 = i then
            ((Real.sqrt ((faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1 v) : ℝ) : ℂ) *
              ((ρ v.2).1 a b) else 0 := funext fun y ↦ by
        classical
        set x := faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y
        let f : (Σ _ : Fin M, G) → Σ _ : ℕ, G := fun v ↦ ⟨v.1.1, v.2⟩
        have hf_inj : Function.Injective f := fun v w h ↦ by
          cases v; cases w; simp only [f, Sigma.mk.injEq] at h
          rcases h with ⟨h1, h2⟩
          have h1' : _ = _ := Fin.ext h1; subst h1'
          exact Sigma.ext rfl h2
        have hsupp : (milnorStageIncl G M ⟨x⟩).1.support = x.1.support.image f := by
          rw [milnorStageIncl_val]
          exact support_mapDomain_of_injOn x.1 hf_inj.injOn
        change ∑ w ∈ (milnorStageIncl G M ⟨x⟩).1.support,
          (if w.1 = i.1 then ((Real.sqrt ((milnorStageIncl G M ⟨x⟩).1 w) : ℝ) : ℂ) *
            ((ρ w.2 * 1⁻¹).1 a b) else 0) = _
        rw [hsupp, Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
        have hterm : ∀ v ∈ x.1.support,
            (if (f v).1 = i.1 then ((Real.sqrt ((milnorStageIncl G M ⟨x⟩).1 (f v)) : ℝ) : ℂ) *
              ((ρ (f v).2 * 1⁻¹).1 a b) else 0) =
            if v.1 = i then ((Real.sqrt (x.1 v) : ℝ) : ℂ) * ((ρ v.2).1 a b) else 0 :=
          fun v hv ↦ by
            have hvval : (milnorStageIncl G M ⟨x⟩).1 (f v) = x.1 v := by
              rw [milnorStageIncl_val]; exact mapDomain_apply_of_injOn x.1 hf_inj.injOn v hv
            rw [hvval]
            have hiff : (f v).1 = i.1 ↔ v.1 = i := by simp [f, Fin.ext_iff]
            simp only [f, hiff, inv_one, mul_one]
        rw [Finset.sum_congr rfl hterm]
        exact Finset.sum_subset (hsupp_sub y) fun v _ hvnot ↦ by
          have h0 : x.1 v = 0 := Finsupp.notMem_support_iff.mp hvnot
          rw [h0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, ite_self]
      change Continuous fun y : StandardSimplex τ.1 ↦
        (milnorFrameAt ρ 1 M (milnorStageIncl G M ⟨faceInclusion _ τ y⟩)
          (milnorStageIncl_support_lt M ⟨faceInclusion _ τ y⟩)).1 a q
      rw [hEq]
      have hSumCont : ∀ (s : Finset (Σ _ : Fin M, G))
          (f : (Σ _ : Fin M, G) → StandardSimplex τ.1 → ℂ),
          (∀ v ∈ s, Continuous (f v)) → Continuous fun y ↦ ∑ v ∈ s, f v y := by
        classical
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using continuous_const
        | insert a s ha ih =>
          exact ((hf a (Finset.mem_insert_self _ _)).add
            (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))).congr fun y ↦ by
              change f a y + ∑ v ∈ s, f v y = ∑ v ∈ insert a s, f v y
              exact (Finset.sum_insert (f := fun v ↦ f v y) ha).symm
      refine hSumCont τ.1 _ fun v _ ↦ ?_
      by_cases hvi : v.1 = i
      · simp only [hvi, ↓reduceIte]
        have hcoord : Continuous fun y : StandardSimplex τ.1 ↦
            (faceInclusion (indexedJoin fun _ : Fin M ↦ G) τ y).1 v :=
          (continuous_apply v).comp
            ((continuous_realization_coe _).comp (continuous_faceInclusion _ τ))
        exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hcoord)).mul
          continuous_const
      · simp only [hvi, ↓reduceIte]; exact continuous_const
    exact hcomp.comp (milnorStageHomeomorph G M).continuous

@[simp] theorem unitaryStageFrame_smul {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (hM : 1 ≤ M)
    (g : G) (x : MilnorStage G M) :
    unitaryStageFrame ρ hM (g • x) = ρ g • unitaryStageFrame ρ hM x := by
  unfold unitaryStageFrame
  dsimp only [ContinuousMap.coe_mk]
  have h1 : milnorStageIncl G M (g • x) = g • milnorStageIncl G M x :=
    milnorStageIncl_smul M g x
  have h2 := milnorFrameAt_smul ρ 1 M g (milnorStageIncl G M x)
    (milnorStageIncl_support_lt M x) (by rw [← h1]; exact milnorStageIncl_support_lt M (g • x))
  have h3 : milnorFrameAt ρ 1 M (milnorStageIncl G M (g • x))
      (milnorStageIncl_support_lt M (g • x)) =
      milnorFrameAt ρ 1 M (g • milnorStageIncl G M x)
        (by rw [← h1]; exact milnorStageIncl_support_lt M (g • x)) := by
    apply Subtype.ext; funext a p
    change milnorRowMatrix ρ 1 M (milnorStageIncl G M (g • x)) a p =
      milnorRowMatrix ρ 1 M (g • milnorStageIncl G M x) a p
    rw [h1]
  exact h3.trans h2

/-- Finite-stage Grassmannian classifying map `B_M G → Gr_r(ℂ^{M * r})` for `ρ : G →* U(r)`
(`\label{def:sct-mrm-stage-frame}`). -/
def unitaryStageGrassmann {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (hM : 1 ≤ M) :
    C(ClassifyingStage G M, finiteGrassmannian ℂ r (M * r)) :=
  classifyingStageLift
    ((⟨fun f : finiteOrthonormalFrame ℂ r (M * r) ↦ frameSpan f.toFullRankFrame,
      continuous_frameSpan.comp continuous_toFullRankFrame⟩ :
      C(finiteOrthonormalFrame ℂ r (M * r), finiteGrassmannian ℂ r (M * r))).comp
      (unitaryStageFrame ρ hM))
    (fun g x ↦ by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, unitaryStageFrame_smul,
        frameSpan_toFullRankFrame_smul])

@[simp] theorem unitaryStageGrassmann_proj {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (hM : 1 ≤ M) (x : MilnorStage G M) :
    unitaryStageGrassmann ρ hM (classifyingStageProj G M x) =
      frameSpan (unitaryStageFrame ρ hM x).toFullRankFrame := by
  unfold unitaryStageGrassmann; rw [classifyingStageLift_apply]; rfl

/-- `unitaryStageGrassmann` strictly factors `classifyingMapOfUnitary` through `ClassifyingStage`
(`\label{thm:sct-mrm-stage-factor}`). -/
theorem grassmannToComplexBU_comp_unitaryStageGrassmann {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M : ℕ} (hM : 1 ≤ M) :
    (grassmannToComplexBU (Nat.le_mul_of_pos_left r hM)).comp (unitaryStageGrassmann ρ hM) =
      (classifyingMapOfUnitary ρ).comp (classifyingStageIncl G M) := by
  apply ContinuousMap.ext; intro b
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, unitaryStageGrassmann_proj,
    classifyingStageIncl_proj,
    classifyingMapOfUnitary_proj_of_bound ρ hM _ (milnorStageIncl_support_lt M x)]
  rfl

/-- Strict ambient-inclusion compatibility of `unitaryStageGrassmann` along `classifyingStageStep`
(`\label{thm:sct-mrm-stage-factor}`). -/
theorem unitaryStageGrassmann_comp_step {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (unitaryStageGrassmann ρ (hM.trans hMN)).comp (classifyingStageStep G hMN) =
      (⟨ambientInclusion (Nat.mul_le_mul_right r hMN), continuous_ambientInclusion _⟩ :
        C(finiteGrassmannian ℂ r (M * r), finiteGrassmannian ℂ r (N * r))).comp
        (unitaryStageGrassmann ρ hM) := by
  apply ContinuousMap.ext; intro b
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, classifyingStageStep_proj,
    unitaryStageGrassmann_proj, unitaryStageGrassmann_proj, ContinuousMap.coe_mk]
  have hincl : milnorStageIncl G N (milnorStageStep G hMN x) = milnorStageIncl G M x := by
    apply Subtype.ext
    simp only [milnorStageIncl_val, milnorStageStep_val, ← Finsupp.mapDomain_comp]
    rfl
  have hF : unitaryStageFrame ρ (hM.trans hMN) (milnorStageStep G hMN x) =
      milnorFrameAt ρ 1 N (milnorStageIncl G M x)
        (fun v hv ↦ lt_of_lt_of_le (milnorStageIncl_support_lt M x v hv) hMN) := by
    apply Subtype.ext; funext a p
    change milnorRowMatrix ρ 1 N (milnorStageIncl G N (milnorStageStep G hMN x)) a p =
      milnorRowMatrix ρ 1 N (milnorStageIncl G M x) a p
    rw [hincl]
  change frameSpan (unitaryStageFrame ρ (hM.trans hMN) (milnorStageStep G hMN x)).toFullRankFrame =
    ambientInclusion (Nat.mul_le_mul_right r hMN)
      (frameSpan (unitaryStageFrame ρ hM x).toFullRankFrame)
  rw [hF]
  exact frameSpan_milnorFrameAt_le ρ 1 hMN (milnorStageIncl G M x)
    (milnorStageIncl_support_lt M x)

/-- Strict functoriality of `unitaryStageGrassmann` along `classifyingStageMap`
(`\label{thm:sct-mrm-stage-factor}`). -/
theorem unitaryStageGrassmann_comp_map {G H : Type*} [Group G] [Group H] {r : ℕ}
    (ρ : H →* Matrix.unitaryGroup (Fin r) ℂ) (φ : G →* H) {M : ℕ} (hM : 1 ≤ M) :
    (unitaryStageGrassmann ρ hM).comp (classifyingStageMap φ M) =
      unitaryStageGrassmann (ρ.comp φ) hM := by
  classical
  apply ContinuousMap.ext; intro b
  obtain ⟨x, rfl⟩ := classifyingStageProj_surjective G M b
  rw [ContinuousMap.comp_apply, classifyingStageMap_proj, unitaryStageGrassmann_proj,
    unitaryStageGrassmann_proj]
  have hincl : milnorStageIncl H M (milnorStageMap φ M x) =
      φ.universalGSpaceMap (milnorStageIncl G M x) := by
    apply Subtype.ext
    rw [milnorStageIncl_val, milnorStageMap_val, MonoidHom.universalGSpaceMap_val,
      milnorStageIncl_val, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl
  congr 2; apply Subtype.ext; funext a p
  change milnorRowMatrix ρ 1 M (milnorStageIncl H M (milnorStageMap φ M x)) a p =
    milnorRowMatrix (ρ.comp φ) 1 M (milnorStageIncl G M x) a p
  rw [hincl]
  set y := milnorStageIncl G M x
  let g : (Σ _ : ℕ, G) → Σ _ : ℕ, H := fun v ↦ ⟨v.1, φ v.2⟩
  have hval : (φ.universalGSpaceMap y).1 = Finsupp.mapDomain g y.1 :=
    MonoidHom.universalGSpaceMap_val φ y
  have hInjOn : Set.InjOn g (y.1.support : Set (Σ _ : ℕ, G)) := fun v hv w hw hvw ↦
    eq_of_mem_support_fst_eq y hv hw (congrArg (Sigma.fst : (Σ _ : ℕ, H) → ℕ) hvw)
  have hsupp : (φ.universalGSpaceMap y).1.support = y.1.support.image g := by
    rw [hval]; exact support_mapDomain_of_injOn y.1 hInjOn
  simp only [milnorRowMatrix]
  rw [hsupp, Finset.sum_image (fun v hv w hw hvw ↦ hInjOn hv hw hvw)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hgv : (φ.universalGSpaceMap y).1 (g v) = y.1 v := by
    rw [hval]; exact mapDomain_apply_of_injOn y.1 hInjOn v hv
  rw [hgv]; rfl

end FiniteStages

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `MilnorRepMap` (`\label{prop:sct-mrm-ground}`). -/
theorem ground_and_sharpness_milnorRepMap :
    classifyingMapOfUnitary (unitaryTrivOne PUnit) (classifyingSpaceBasepoint PUnit) =
      complexBUBase ∧
    classifyingMapOfUnitary (unitaryTrivZero PUnit) (classifyingSpaceBasepoint PUnit) =
      complexBUBase ∧
    Function.Injective (classifyingStageIncl ℤˣ 1) :=
  ⟨classifyingMapOfUnitary_basepoint _,
    classifyingMapOfUnitary_basepoint _,
    classifyingStageIncl_injective ℤˣ 1⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
