/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.OpNorm
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Corollaries
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.SinTheta.Pairwise
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Ascending Eigenspaces, Spectral Saturation, and Davis–Kahan Projector Continuity

Spectral subspace definitions (`Matrix.eigenspaceInc`, `Matrix.mergedEigenspace`,
`Matrix.normEigenspaceInc`, `Matrix.normMergedEigenspace`, `Matrix.spectralSaturation`) built atop
`Matrix.IsHermitian.eigenvaluesInc`, Weyl eigenvalue perturbation stability for saturated clusters,
Davis–Kahan projector perturbation bounds (both Bhatia–Davis–McIntosh `π / 2` and order-convex
constant-`1` forms), and projector continuity within `{B | B.IsHermitian}`.

## Main declarations

- `Matrix.eigenspaceInc`, `Matrix.mergedEigenspace`, `Matrix.normEigenspaceInc`,
  `Matrix.normMergedEigenspace`, `Matrix.spectralSaturation`.
- `Matrix.mergedEigenspace_eq_pointSpectralSubspace`, `Matrix.finrank_mergedEigenspace`,
  `Matrix.isCompact_normMergedEigenspace`, `Matrix.nonempty_normMergedEigenspace`,
  `Matrix.spectralSaturation_eq_of_norm_sub_lt`.
- `Matrix.norm_starProjection_mergedEigenspace_sub_le`,
  `Matrix.norm_starProjection_mergedEigenspace_sub_le_pi_mul_div`,
  `Matrix.norm_starProjection_mergedEigenspace_sub_le_of_saturated`,
  `Matrix.norm_starProjection_mergedEigenspace_sub_le_of_orderConvex`.
- `Matrix.projMergedEigenspace`, `Matrix.continuousWithinAt_starProjection_mergedEigenspace`,
  `Matrix.continuousWithinAt_starProjection_mergedEigenspace_of_saturated`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix Real

namespace Matrix

/-! ### 1. Ascending Eigenspaces, Merged Eigenspaces, and Spectral Saturation -/

section AscendingEigenspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The eigenspace of a real symmetric/Hermitian matrix `A` associated with its `p`-th ascending
eigenvalue `hA.eigenvaluesInc p`. -/
noncomputable def eigenspaceInc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  Module.End.eigenspace A.toEuclideanLin (hA.eigenvaluesInc p)

/-- Definitional unfolding of `Matrix.eigenspaceInc`. -/
theorem eigenspaceInc_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (p : Fin (Fintype.card ι)) :
    eigenspaceInc hA p = Module.End.eigenspace A.toEuclideanLin (hA.eigenvaluesInc p) := rfl

@[simp, grind =]
theorem mem_eigenspaceInc_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) {v : EuclideanSpace ℝ ι} :
    v ∈ eigenspaceInc hA p ↔ A.toEuclideanLin v = hA.eigenvaluesInc p • v :=
  Module.End.mem_eigenspace_iff

/-- The merged eigenspace of `A` corresponding to an ascending eigenvalue index set `I`. -/
noncomputable def mergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  ⨆ p ∈ I, eigenspaceInc hA p

/-- Definitional unfolding of `Matrix.mergedEigenspace`. -/
theorem mergedEigenspace_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    mergedEigenspace hA I = ⨆ p ∈ I, eigenspaceInc hA p := rfl

/-- Unit vectors lying in the `p`-th ascending eigenspace `eigenspaceInc hA p`. -/
noncomputable def normEigenspaceInc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) : Set (EuclideanSpace ℝ ι) :=
  {v ∈ eigenspaceInc hA p | ‖v‖ = 1}

/-- Definitional unfolding of `Matrix.normEigenspaceInc`. -/
theorem normEigenspaceInc_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) :
    normEigenspaceInc hA p = {v ∈ eigenspaceInc hA p | ‖v‖ = 1} := rfl

@[simp, grind =]
theorem mem_normEigenspaceInc_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) {v : EuclideanSpace ℝ ι} :
    v ∈ normEigenspaceInc hA p ↔ v ∈ eigenspaceInc hA p ∧ ‖v‖ = 1 := Iff.rfl

/-- Unit vectors lying in the merged eigenspace `mergedEigenspace hA I`. -/
noncomputable def normMergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) : Set (EuclideanSpace ℝ ι) :=
  {v ∈ mergedEigenspace hA I | ‖v‖ = 1}

/-- Definitional unfolding of `Matrix.normMergedEigenspace`. -/
theorem normMergedEigenspace_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    normMergedEigenspace hA I = {v ∈ mergedEigenspace hA I | ‖v‖ = 1} := rfl

@[simp, grind =]
theorem mem_normMergedEigenspace_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {v : EuclideanSpace ℝ ι} :
    v ∈ normMergedEigenspace hA I ↔ v ∈ mergedEigenspace hA I ∧ ‖v‖ = 1 := Iff.rfl

/-- Spectral saturation of an index set `I` under `A`: all ascending eigenvalue indices `k` whose
eigenvalue `hA.eigenvaluesInc k` agrees with `hA.eigenvaluesInc p` for some `p ∈ I`. -/
noncomputable def spectralSaturation {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) : Set (Fin (Fintype.card ι)) :=
  {k : Fin (Fintype.card ι) | ∃ p ∈ I, hA.eigenvaluesInc k = hA.eigenvaluesInc p}

/-- Definitional unfolding of `Matrix.spectralSaturation`. -/
theorem spectralSaturation_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    spectralSaturation hA I =
      {k : Fin (Fintype.card ι) | ∃ p ∈ I, hA.eigenvaluesInc k = hA.eigenvaluesInc p} := rfl

@[simp, grind =]
theorem mem_spectralSaturation_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {k : Fin (Fintype.card ι)} :
    k ∈ spectralSaturation hA I ↔ ∃ p ∈ I, hA.eigenvaluesInc k = hA.eigenvaluesInc p := Iff.rfl

@[simp]
theorem mergedEigenspace_singleton {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) :
    mergedEigenspace hA {p} = eigenspaceInc hA p := by
  simp [mergedEigenspace]

@[simp]
theorem normMergedEigenspace_singleton {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) :
    normMergedEigenspace hA {p} = normEigenspaceInc hA p := by
  simp [normMergedEigenspace, normEigenspaceInc]

@[simp]
theorem mergedEigenspace_empty {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    mergedEigenspace hA ∅ = ⊥ := by
  simp [mergedEigenspace]

@[simp]
theorem normMergedEigenspace_empty {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    normMergedEigenspace hA ∅ = ∅ := by
  ext v
  simp only [mem_normMergedEigenspace_iff, mergedEigenspace_empty, Submodule.mem_bot,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  simp

@[simp]
theorem spectralSaturation_empty {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    spectralSaturation hA ∅ = ∅ := by
  ext k
  simp [mem_spectralSaturation_iff]

theorem mergedEigenspace_mono {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {I J : Set (Fin (Fintype.card ι))} (hIJ : I ⊆ J) :
    mergedEigenspace hA I ≤ mergedEigenspace hA J :=
  biSup_mono hIJ

theorem normMergedEigenspace_mono {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {I J : Set (Fin (Fintype.card ι))} (hIJ : I ⊆ J) :
    normMergedEigenspace hA I ⊆ normMergedEigenspace hA J :=
  fun _ hv ↦ ⟨mergedEigenspace_mono hA hIJ hv.1, hv.2⟩

theorem subset_spectralSaturation {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) : I ⊆ spectralSaturation hA I :=
  fun p hp ↦ (mem_spectralSaturation_iff hA I).mpr ⟨p, hp, rfl⟩

theorem spectralSaturation_mono {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {I J : Set (Fin (Fintype.card ι))} (hIJ : I ⊆ J) :
    spectralSaturation hA I ⊆ spectralSaturation hA J := by
  intro k hk
  obtain ⟨p, hp, h⟩ := (mem_spectralSaturation_iff hA I).mp hk
  exact (mem_spectralSaturation_iff hA J).mpr ⟨p, hIJ hp, h⟩

@[simp]
theorem spectralSaturation_spectralSaturation {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    spectralSaturation hA (spectralSaturation hA I) = spectralSaturation hA I := by
  refine subset_antisymm ?_ (subset_spectralSaturation hA _)
  intro k hk
  obtain ⟨q, hq, hkq⟩ := (mem_spectralSaturation_iff hA (spectralSaturation hA I)).mp hk
  obtain ⟨p, hp, hqp⟩ := (mem_spectralSaturation_iff hA I).mp hq
  exact (mem_spectralSaturation_iff hA I).mpr ⟨p, hp, hkq.trans hqp⟩

@[simp]
theorem mergedEigenspace_spectralSaturation {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    mergedEigenspace hA (spectralSaturation hA I) = mergedEigenspace hA I := by
  refine le_antisymm ?_ (mergedEigenspace_mono hA (subset_spectralSaturation hA I))
  refine iSup₂_le fun k hk ↦ ?_
  obtain ⟨p, hp, hkp⟩ := (mem_spectralSaturation_iff hA I).mp hk
  rw [eigenspaceInc_def, hkp]
  exact le_biSup (fun q ↦ eigenspaceInc hA q) hp

@[simp]
theorem normMergedEigenspace_spectralSaturation {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    normMergedEigenspace hA (spectralSaturation hA I) = normMergedEigenspace hA I := by
  ext v
  simp [normMergedEigenspace]

/-- Identification of `mergedEigenspace hA I` with `Module.End.pointSpectralSubspace` of
`A.toEuclideanLin` on the eigenvalue image `hA.eigenvaluesInc '' I`. -/
theorem mergedEigenspace_eq_pointSpectralSubspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    mergedEigenspace hA I =
      Module.End.pointSpectralSubspace A.toEuclideanLin (hA.eigenvaluesInc '' I) := by
  rw [Module.End.pointSpectralSubspace_eq_iSup]
  simp only [mergedEigenspace_def, eigenspaceInc_def]
  exact iSup_image.symm

/-- The dimension of `mergedEigenspace hA I` equals the cardinality of `spectralSaturation hA I`. -/
theorem finrank_mergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    Module.finrank ℝ (mergedEigenspace hA I) = (spectralSaturation hA I).ncard := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  rw [mergedEigenspace_eq_pointSpectralSubspace,
    hT.finrank_pointSpectralSubspace finrank_euclideanSpace]
  let e : Fin (Fintype.card ι) ≃ Fin (Fintype.card ι) := Fin.revPerm
  have himg : e '' {k : Fin (Fintype.card ι) | k ∈ spectralSaturation hA I} =
      {j : Fin (Fintype.card ι) | hT.eigenvalues finrank_euclideanSpace j ∈
        hA.eigenvaluesInc '' I} := by
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_spectralSaturation_iff, e,
      Fin.revPerm_apply]
    constructor
    · rintro ⟨k, ⟨p, hp, hkp⟩, rfl⟩
      exact ⟨p, hp, by rw [← hkp]; rfl⟩
    · rintro ⟨p, hp, hpj⟩
      refine ⟨j.rev, ⟨p, hp, ?_⟩, Fin.rev_rev j⟩
      change hT.eigenvalues finrank_euclideanSpace (j.rev.rev) = hA.eigenvaluesInc p
      rw [Fin.rev_rev, hpj]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rfl

/-- `normMergedEigenspace hA I` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_normMergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) :
    IsCompact (normMergedEigenspace hA I) := by
  have heq : normMergedEigenspace hA I =
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ∩ (mergedEigenspace hA I : Set _) := by
    ext v
    simp [normMergedEigenspace, and_comm]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).inter_right
    (Submodule.isClosed_of_finiteDimensional (mergedEigenspace hA I))

/-- `normEigenspaceInc hA p` is compact in `EuclideanSpace ℝ ι`. -/
theorem isCompact_normEigenspaceInc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) :
    IsCompact (normEigenspaceInc hA p) := by
  rw [← normMergedEigenspace_singleton]
  exact isCompact_normMergedEigenspace hA {p}

/-- Whenever `I` is nonempty, `normMergedEigenspace hA I` is nonempty (containing the `p`-th
ordered eigenbasis vector for any `p ∈ I`). -/
theorem nonempty_normMergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {I : Set (Fin (Fintype.card ι))} (hI : I.Nonempty) :
    (normMergedEigenspace hA I).Nonempty := by
  obtain ⟨p, hp⟩ := hI
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let v := hT.eigenvectorBasis finrank_euclideanSpace p.rev
  have hv_mem : v ∈ eigenspaceInc hA p := by
    rw [mem_eigenspaceInc_iff]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace p.rev
  refine ⟨v, le_biSup (fun q ↦ eigenspaceInc hA q) hp hv_mem,
    (hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one p.rev⟩

/-- `normEigenspaceInc hA p` is always nonempty. -/
theorem nonempty_normEigenspaceInc {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (p : Fin (Fintype.card ι)) :
    (normEigenspaceInc hA p).Nonempty := by
  rw [← normMergedEigenspace_singleton]
  exact nonempty_normMergedEigenspace hA ⟨p, rfl⟩

section PerturbationSaturation
open scoped Matrix.Norms.L2Operator

/-- When `I` is spectrally isolated at `A` with gap `δ` and `‖A - B‖ < δ / 2`, the spectral
saturation of `S = spectralSaturation hA I` under `B` equals `S`. -/
theorem spectralSaturation_eq_of_norm_sub_lt {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    spectralSaturation hB (spectralSaturation hA I) = spectralSaturation hA I := by
  refine subset_antisymm ?_ (subset_spectralSaturation hB _)
  intro q hq
  obtain ⟨p, hpS, hqp⟩ := (mem_spectralSaturation_iff hB (spectralSaturation hA I)).mp hq
  by_contra hqS
  obtain ⟨p₀, hp₀I, hpp₀⟩ := (mem_spectralSaturation_iff hA I).mp hpS
  have h1 : δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q| := by
    rw [hpp₀]
    exact hgap p₀ hp₀I q hqS
  have h2 : |hA.eigenvaluesInc p - hB.eigenvaluesInc p| ≤ ‖A - B‖ :=
    hA.abs_eigenvalues₀_sub_le_norm hB p.rev
  have h3 : |hA.eigenvaluesInc q - hB.eigenvaluesInc q| ≤ ‖A - B‖ :=
    hA.abs_eigenvalues₀_sub_le_norm hB q.rev
  have htri : |hA.eigenvaluesInc p - hA.eigenvaluesInc q| ≤
      |hA.eigenvaluesInc p - hB.eigenvaluesInc p| +
      |hA.eigenvaluesInc q - hB.eigenvaluesInc q| := by
    have heq : hA.eigenvaluesInc p - hA.eigenvaluesInc q =
        (hA.eigenvaluesInc p - hB.eigenvaluesInc p) -
        (hA.eigenvaluesInc q - hB.eigenvaluesInc q) := by
      rw [hqp]; ring
    rw [heq]
    exact abs_sub _ _
  linarith

/-- Under spectral isolation and `‖A - B‖ < δ / 2`, `mergedEigenspace hA I` and
`mergedEigenspace hB (spectralSaturation hA I)` have equal dimension. -/
theorem finrank_mergedEigenspace_eq_of_norm_sub_lt {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    Module.finrank ℝ (mergedEigenspace hA I) =
      Module.finrank ℝ (mergedEigenspace hB (spectralSaturation hA I)) := by
  rw [finrank_mergedEigenspace hA I, finrank_mergedEigenspace hB (spectralSaturation hA I),
    spectralSaturation_eq_of_norm_sub_lt hA hB I hgap hpert]

end PerturbationSaturation

end AscendingEigenspaces

/-! ### 2. Davis–Kahan Projector Perturbation and Continuity -/

section DavisKahanProjector

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_range_eigenvaluesInc_of_mem_restrictedPointSpectrum
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) {U : Submodule ℝ (EuclideanSpace ℝ ι)} {ν : ℝ}
    (hν : ν ∈ Module.End.restrictedPointSpectrum
      (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) U) :
    ∃ q : Fin (Fintype.card ι), hB.eigenvaluesInc q = ν := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  obtain ⟨x, -, hx0, hx⟩ := Module.End.mem_restrictedPointSpectrum_iff.mp hν
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hsum : ∑ j : Fin (Fintype.card ι), ⟪x, b j⟫_ℝ * ⟪b j, x⟫_ℝ ≠ 0 := by
    rw [b.sum_inner_mul_inner x x]
    exact inner_self_ne_zero.mpr hx0
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hj0 : ⟪b j, x⟫_ℝ ≠ 0 := right_ne_zero_of_mul hj
  have hbx : B.toEuclideanLin x = ν • x := by simpa using hx
  have hbbj : B.toEuclideanLin (b j) = hB.eigenvalues₀ j • b j :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace j
  have hrel : ν * ⟪b j, x⟫_ℝ = hB.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by
    calc ν * ⟪b j, x⟫_ℝ
        = ⟪b j, ν • x⟫_ℝ := by rw [inner_smul_right, mul_comm]
      _ = ⟪b j, B.toEuclideanLin x⟫_ℝ := by rw [← hbx]
      _ = ⟪B.toEuclideanLin (b j), x⟫_ℝ := (hT (b j) x).symm
      _ = ⟪hB.eigenvalues₀ j • b j, x⟫_ℝ := by rw [hbbj]
      _ = hB.eigenvalues₀ j * ⟪b j, x⟫_ℝ := by rw [inner_smul_left, conj_trivial]
  exact ⟨j.rev, by
    change hB.eigenvalues₀ j.rev.rev = ν
    rw [Fin.rev_rev]
    exact (mul_right_cancel₀ hj0 hrel).symm⟩

private lemma pointSpectraSeparated_mergedEigenspace
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    Module.End.PointSpectraSeparated
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (mergedEigenspace hA I)
      (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι))
      (mergedEigenspace hB (spectralSaturation hA I))ᗮ (δ - ‖A - B‖) := by
  rw [Module.End.pointSpectraSeparated_iff]
  have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
  set S := spectralSaturation hA I
  intro μ hμ ν hν
  rw [mergedEigenspace_eq_pointSpectralSubspace hA I] at hμ
  have hμ_mem := (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
    (Module.End.pointSpectrumIn_pointSpectralSubspace
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (hA.eigenvaluesInc '' I))) hμ
  obtain ⟨p, hpI, rfl⟩ := hμ_mem
  rw [mergedEigenspace_eq_pointSpectralSubspace hB S,
    hTB.orthogonal_pointSpectralSubspace (hB.eigenvaluesInc '' S)] at hν
  have hν_notMem := (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
    (Module.End.pointSpectrumIn_pointSpectralSubspace
      (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (hB.eigenvaluesInc '' S)ᶜ)) hν
  obtain ⟨q, hq_eq⟩ := mem_range_eigenvaluesInc_of_mem_restrictedPointSpectrum hB
    (Module.End.restrictedPointSpectrum_mono le_top hν)
  have hqS : q ∉ S := fun hq ↦ hν_notMem ⟨q, hq, hq_eq⟩
  have h1 : δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q| := hgap p hpI q hqS
  have h2 : |hA.eigenvaluesInc q - ν| ≤ ‖A - B‖ := by
    rw [← hq_eq]
    exact hA.abs_eigenvalues₀_sub_le_norm hB q.rev
  have htri : |hA.eigenvaluesInc p - hA.eigenvaluesInc q| ≤
      |hA.eigenvaluesInc p - ν| + |hA.eigenvaluesInc q - ν| := by
    have heq : hA.eigenvaluesInc p - hA.eigenvaluesInc q =
        (hA.eigenvaluesInc p - ν) - (hA.eigenvaluesInc q - ν) := by ring
    rw [heq]
    exact abs_sub _ _
  linarith

private lemma toEuclideanCLM_mem_mergedEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ mergedEigenspace hA I) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A x ∈ mergedEigenspace hA I := by
  rw [mergedEigenspace_eq_pointSpectralSubspace hA I] at hx ⊢
  rw [Matrix.toEuclideanCLM_apply]
  exact Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)

private lemma norm_toEuclideanCLM_sub (A B : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B - Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = ‖A - B‖ := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) B - Matrix.toEuclideanCLM (𝕜 := ℝ) A =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B - A) :=
    (map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)) B A).symm
  rw [h1, Matrix.l2_opNorm_toEuclideanCLM, norm_sub_rev]

open TauCeti.UnitarilyInvariantSeminorm in
/-- **Davis–Kahan projector perturbation bound** (general Bhatia–Davis–McIntosh `π / 2` form):
when `I` is spectrally isolated at `A` with gap `δ` and `‖A - B‖ < δ / 2`, the orthogonal
projections onto `mergedEigenspace hA I` and `mergedEigenspace hB (spectralSaturation hA I)`
satisfy `‖P_A - P_B‖ ≤ (π / 2) * ‖A - B‖ / (δ - ‖A - B‖)`. -/
theorem norm_starProjection_mergedEigenspace_sub_le {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    ‖(mergedEigenspace hA I).starProjection -
        (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖ ≤
      (π / 2) * ‖A - B‖ / (δ - ‖A - B‖) := by
  have hTA := isSymmetric_toEuclideanLin_iff.mpr hA
  have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
  set S := spectralSaturation hA I
  set U := mergedEigenspace hA I
  set V := mergedEigenspace hB S
  have hsep : Module.End.PointSpectraSeparated
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) U
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
        EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) Vᗮ (δ - ‖A - B‖) := by
    simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      pointSpectraSeparated_mergedEigenspace hA hB I hgap
  have hdk := mul_map_starProjection_comp_starProjection_le_pi_div_two_mul_map_sub
      (opNorm ℝ (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
      (by simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hTA)
      (by simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hTB)
      (fun _ hx ↦ toEuclideanCLM_mem_mergedEigenspace hA I hx)
      (fun _ hx ↦ toEuclideanCLM_mem_mergedEigenspace hB S hx) hsep
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V :=
    finrank_mergedEigenspace_eq_of_norm_sub_lt hA hB I hgap hpert
  have hgap_eq : ‖U.starProjection - V.starProjection‖ =
      ‖Vᗮ.starProjection ∘L U.starProjection‖ := by
    rw [← Submodule.projectionGap_def, ← Submodule.directedProjectionGap_def]
    exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hdim
  have hpos : 0 < δ - ‖A - B‖ := by linarith [norm_nonneg (A - B)]
  rw [TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply] at hdk
  have hsub_coe : (((Matrix.toEuclideanCLM (𝕜 := ℝ) B :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) B - Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    ext x; rfl
  have hcont : ((Vᗮ.starProjection ∘L U.starProjection :
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
      EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap =
      Vᗮ.starProjection ∘L U.starProjection := by
    ext x; rfl
  rw [hcont, hsub_coe, ← hgap_eq, norm_toEuclideanCLM_sub] at hdk
  exact (le_div_iff₀' hpos).mpr hdk

/-- Linear-in-`‖A - B‖ / δ` Davis–Kahan projector perturbation bound under `‖A - B‖ < δ / 2`. -/
theorem norm_starProjection_mergedEigenspace_sub_le_pi_mul_div
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    ‖(mergedEigenspace hA I).starProjection -
        (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖ ≤
      π * ‖A - B‖ / δ := by
  have h1 := norm_starProjection_mergedEigenspace_sub_le hA hB I hgap hpert
  have hnorm : 0 ≤ ‖A - B‖ := norm_nonneg (A - B)
  have hδ2 : 0 < δ / 2 := hnorm.trans_lt hpert
  have hδ : 0 < δ := by linarith
  have hsub : δ / 2 ≤ δ - ‖A - B‖ := by linarith
  have hnum : 0 ≤ (π / 2) * ‖A - B‖ := mul_nonneg (by positivity) hnorm
  calc ‖(mergedEigenspace hA I).starProjection -
          (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖
      ≤ (π / 2) * ‖A - B‖ / (δ - ‖A - B‖) := h1
    _ ≤ (π / 2) * ‖A - B‖ / (δ / 2) := div_le_div_of_nonneg_left hnum hδ2 hsub
    _ = π * ‖A - B‖ / δ := by field_simp

/-- Saturated specialization of `Matrix.norm_starProjection_mergedEigenspace_sub_le`. -/
theorem norm_starProjection_mergedEigenspace_sub_le_of_saturated
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    ‖(mergedEigenspace hA I).starProjection - (mergedEigenspace hB I).starProjection‖ ≤
      (π / 2) * ‖A - B‖ / (δ - ‖A - B‖) := by
  have h := norm_starProjection_mergedEigenspace_sub_le hA hB I
    (fun p hp q hq ↦ hgap p hp q (hsat ▸ hq)) hpert
  simpa [hsat] using h

/-- **Constant-1 Davis–Kahan projector perturbation bound** when `I` is order-convex (in
particular, any eigenvalue interval or singleton `{p}`):
`‖P_A - P_B‖ ≤ ‖A - B‖ / (δ - ‖A - B‖)`. -/
theorem norm_starProjection_mergedEigenspace_sub_le_of_orderConvex
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (I : Set (Fin (Fintype.card ι))) {δ : ℝ}
    (hconv : ∀ p ∈ I, ∀ q ∈ I, ∀ r : Fin (Fintype.card ι), p ≤ r → r ≤ q → r ∈ I)
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    (hpert : ‖A - B‖ < δ / 2) :
    ‖(mergedEigenspace hA I).starProjection -
        (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖ ≤
      ‖A - B‖ / (δ - ‖A - B‖) := by
  set S := spectralSaturation hA I
  set U := mergedEigenspace hA I
  set V := mergedEigenspace hB S
  rcases I.eq_empty_or_nonempty with rfl | hI
  · have hS0 : S = ∅ := spectralSaturation_empty hA
    simp [U, V, hS0,
      div_nonneg (norm_nonneg _) (by linarith [norm_nonneg (A - B)] : 0 ≤ δ - ‖A - B‖)]
  · have hTA := isSymmetric_toEuclideanLin_iff.mpr hA
    have hTB := isSymmetric_toEuclideanLin_iff.mpr hB
    let a : ℝ := sInf (hA.eigenvaluesInc '' I)
    let b : ℝ := sSup (hA.eigenvaluesInc '' I)
    have hI_fin : (hA.eigenvaluesInc '' I).Finite := (Set.toFinite I).image _
    have hI_ne : (hA.eigenvaluesInc '' I).Nonempty := hI.image _
    obtain ⟨pa, hpaI, hpa_eq⟩ := hI_fin.isCompact.sInf_mem hI_ne
    obtain ⟨pb, hpbI, hpb_eq⟩ := hI_fin.isCompact.sSup_mem hI_ne
    have hU_spec : Module.End.PointSpectrumIn
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) U (Set.Icc a b) := by
      rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
      intro μ hμ
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hμ
      change μ ∈ Module.End.restrictedPointSpectrum
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (mergedEigenspace hA I) at hμ
      rw [mergedEigenspace_eq_pointSpectralSubspace hA I] at hμ
      have hmem := (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
        (Module.End.pointSpectrumIn_pointSpectralSubspace
          (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (hA.eigenvaluesInc '' I))) hμ
      exact ⟨csInf_le hI_fin.bddBelow hmem, le_csSup hI_fin.bddAbove hmem⟩
    have hV_spec : Module.End.PointSpectrumIn
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) Vᗮ
        (Set.Ioo (a - (δ - ‖A - B‖)) (b + (δ - ‖A - B‖)))ᶜ := by
      rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
      intro ν hν
      rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hν
      change ν ∈ Module.End.restrictedPointSpectrum
        (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (mergedEigenspace hB S)ᗮ at hν
      rw [mergedEigenspace_eq_pointSpectralSubspace hB S,
        hTB.orthogonal_pointSpectralSubspace (hB.eigenvaluesInc '' S)] at hν
      have hν_notMem := (Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset.mp
        (Module.End.pointSpectrumIn_pointSpectralSubspace
          (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ ι)) (hB.eigenvaluesInc '' S)ᶜ)) hν
      obtain ⟨q, hq_eq⟩ := mem_range_eigenvaluesInc_of_mem_restrictedPointSpectrum hB
        (Module.End.restrictedPointSpectrum_mono le_top hν)
      have hqS : q ∉ S := fun hq ↦ hν_notMem ⟨q, hq, hq_eq⟩
      have hq_not_Icc : ¬ (pa ≤ q ∧ q ≤ pb) := by
        rintro ⟨hpq, hqb⟩
        exact hqS (subset_spectralSaturation hA I (hconv pa hpaI pb hpbI q hpq hqb))
      have hq_weyl : |hA.eigenvaluesInc q - ν| ≤ ‖A - B‖ := by
        rw [← hq_eq]; exact hA.abs_eigenvalues₀_sub_le_norm hB q.rev
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
      rcases lt_or_ge q pa with hlt | hge
      · have hgap_q := hgap pa hpaI q hqS
        have hdiff : δ ≤ a - hA.eigenvaluesInc q := by
          dsimp [a]
          rw [← hpa_eq]
          rwa [abs_of_nonneg (sub_nonneg.mpr (hA.eigenvaluesInc_mono hlt.le))] at hgap_q
        intro _; linarith [abs_sub_le_iff.mp hq_weyl]
      · have hgt : pb < q := lt_of_not_ge fun hle ↦ hq_not_Icc ⟨hge, hle⟩
        have hgap_q := hgap pb hpbI q hqS
        have hdiff : δ ≤ hA.eigenvaluesInc q - b := by
          dsimp [b]
          rw [← hpb_eq]
          rw [abs_sub_comm] at hgap_q
          rwa [abs_of_nonneg (sub_nonneg.mpr (hA.eigenvaluesInc_mono hgt.le))] at hgap_q
        intro _; linarith [abs_sub_le_iff.mp hq_weyl]
    have hgap_ext : Module.End.PointIntervalExteriorGap
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) U
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
          EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) Vᗮ
        a b (δ - ‖A - B‖) := ⟨hU_spec, hV_spec⟩
    have hdk := Submodule.mul_norm_sinThetaMap_le_norm_sub_of_pointIntervalExteriorGap U V
      (by simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hTA)
      (by simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using hTB)
      (fun _ hx ↦ toEuclideanCLM_mem_mergedEigenspace hA I hx)
      (fun _ hx ↦ toEuclideanCLM_mem_mergedEigenspace hB S hx) hgap_ext
    have hdim : Module.finrank ℝ U = Module.finrank ℝ V :=
      finrank_mergedEigenspace_eq_of_norm_sub_lt hA hB I hgap hpert
    have hgap_eq : ‖U.starProjection - V.starProjection‖ = ‖U.sinThetaMap V‖ := by
      rw [← Submodule.projectionGap_def, Submodule.norm_sinThetaMap]
      exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq U V hdim
    have hpos : 0 < δ - ‖A - B‖ := by linarith [norm_nonneg (A - B)]
    rw [← hgap_eq, norm_toEuclideanCLM_sub] at hdk
    exact (le_div_iff₀' hpos).mpr hdk

end DavisKahanProjector

section ProjectorContinuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Totalized orthogonal projector onto `mergedEigenspace hB I` on `{B | B.IsHermitian}`. -/
noncomputable def projMergedEigenspace (I : Set (Fin (Fintype.card ι))) (B : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := by
  classical
  exact if hB : B.IsHermitian then (mergedEigenspace hB I).starProjection else 0

theorem projMergedEigenspace_of_isHermitian (I : Set (Fin (Fintype.card ι)))
    {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    projMergedEigenspace I B = (mergedEigenspace hB I).starProjection := by
  classical
  exact dite_eq_left hB

open scoped Matrix.Norms.L2Operator in
/-- Eventual operator-norm bound `‖P_A - P_B‖ < r` within `{B | B.IsHermitian}` around an
isolated spectral cluster `I`. -/
theorem eventually_norm_starProjection_mergedEigenspace_sub_lt
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι)))
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ B : Matrix ι ι ℝ in 𝓝[{B : Matrix ι ι ℝ | B.IsHermitian}] A,
      ∃ hB : B.IsHermitian,
        ‖(mergedEigenspace hA (spectralSaturation hA I)).starProjection -
          (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖ < r := by
  let η : ℝ := min (δ / 2) (r * δ / (2 * π))
  have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨η, hη, fun {B} hBA hB_mem ↦ ⟨hB_mem, ?_⟩⟩
  have hB : B.IsHermitian := hB_mem
  have hnorm_lt : ‖A - B‖ < δ / 2 := by
    rw [dist_comm, dist_eq_norm] at hBA
    exact hBA.trans_le (min_le_left _ _)
  have hdk := norm_starProjection_mergedEigenspace_sub_le_pi_mul_div hA hB I hgap hnorm_lt
  rw [← mergedEigenspace_spectralSaturation hA I] at hdk
  have hnorm_lt2 : ‖A - B‖ < r * δ / (2 * π) := by
    rw [dist_comm, dist_eq_norm] at hBA
    exact hBA.trans_le (min_le_right _ _)
  calc ‖(mergedEigenspace hA (spectralSaturation hA I)).starProjection -
          (mergedEigenspace hB (spectralSaturation hA I)).starProjection‖
      ≤ π * ‖A - B‖ / δ := hdk
    _ < π * (r * δ / (2 * π)) / δ := by gcongr
    _ = r / 2 := by
        have hpi : π ≠ 0 := Real.pi_ne_zero
        have hδ0 : δ ≠ 0 := hδ.ne'
        field_simp
    _ < r := half_lt_self hr

/-- **Projector continuity**: when `I` is spectrally isolated at `A` with gap `δ > 0`, the
spectral projector onto `mergedEigenspace hB (spectralSaturation hA I)` is continuous at `A`
within `{B | B.IsHermitian}`. -/
theorem continuousWithinAt_starProjection_mergedEigenspace {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ p ∈ I, ∀ q ∉ spectralSaturation hA I,
      δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    ContinuousWithinAt (projMergedEigenspace (spectralSaturation hA I))
      {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_norm_starProjection_mergedEigenspace_sub_lt hA I hδ hgap hε] with
    B ⟨hB, hlt⟩
  rw [dist_comm, dist_eq_norm, projMergedEigenspace_of_isHermitian _ hA,
    projMergedEigenspace_of_isHermitian _ hB]
  exact hlt

/-- Saturated specialization of `Matrix.continuousWithinAt_starProjection_mergedEigenspace`. -/
theorem continuousWithinAt_starProjection_mergedEigenspace_of_saturated
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (I : Set (Fin (Fintype.card ι))) {δ : ℝ} (hδ : 0 < δ)
    (hsat : spectralSaturation hA I = I)
    (hgap : ∀ p ∈ I, ∀ q ∉ I, δ ≤ |hA.eigenvaluesInc p - hA.eigenvaluesInc q|) :
    ContinuousWithinAt (projMergedEigenspace I) {B : Matrix ι ι ℝ | B.IsHermitian} A := by
  have h := continuousWithinAt_starProjection_mergedEigenspace hA I hδ
    (fun p hp q hq ↦ hgap p hp q (hsat ▸ hq))
  simpa [hsat] using h

end ProjectorContinuity

end Matrix
