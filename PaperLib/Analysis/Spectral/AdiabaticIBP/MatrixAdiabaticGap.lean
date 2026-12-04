/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.AdiabaticIBP.QuantitativeGap

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Finite-Dimensional Hermitian Ground-State Adiabatic Theorem and Avoided-Crossing Witnesses

Specializes the quantitative Hilbert-space ground-state adiabatic theorem (`QuantitativeGap`) and
contour Riesz-projector smoothness (`RieszSmoothness`) to finite-dimensional complex Hermitian and
real symmetric matrix families `Matrix n n ℂ` and `Matrix n n ℝ` with a uniform ground-state
spectral gap `Δ_min ≤ λ₁↑(s) - λ₀↑(s)` on `[0, 1]`.

## Main declarations

* `Matrix.IsHermitian.rieszProjection_minEigenvalue_eq_rankOne`,
  `Matrix.IsHermitian.rankOne_groundEigenvector_eq`,
  `Matrix.IsHermitian.isReducedResolvent_groundState`: contour Riesz-projector identification,
  ground-state rank-one projection uniqueness, and explicit reduced-resolvent construction for
  gapped finite-dimensional Hermitian matrices.
* `Matrix.matrix_adiabatic_fidelity`: quantitative ground-state adiabatic fidelity bound
  `1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2` for `C²` complex Hermitian matrix families on `[0, 1]`.
* `Matrix.matrix_adiabatic_fidelity_real_linearInterp`,
  `Matrix.matrix_adiabatic_fidelity_real_linearInterp_mulVec`: linear-interpolation adiabatic
  fidelity corollaries for real symmetric matrices `H₀, H₁ : Matrix n n ℝ`, with complex or
  lifted real `mulVec` ground-state eigenvectors.
* `Matrix.avoidedCrossing_adiabatic_fidelity_witness_fin_two`,
  `Matrix.avoidedCrossing_delta_one_adiabatic_fidelity_witness_fin_two`: concrete `Fin 2`
  avoided-crossing adiabatic fidelity witnesses under standard Lean axioms.
-/

public section

open Complex Filter MeasureTheory Metric Set TauCeti TauCeti.Contour
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Topology

namespace Matrix

/-! ### Ground-State Riesz Projection, Uniqueness, and Reduced Resolvent -/

section SpectralData

private noncomputable def groundBasisIdx (n : Type*) [Fintype n] (hn : 2 ≤ Fintype.card n) : n :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) (Fin.rev ⟨0, by omega⟩)

private lemma eigenvalues_groundBasisIdx {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hA.eigenvalues (groundBasisIdx n hn) = hA.eigenvaluesInc ⟨0, by omega⟩ := by
  dsimp only [groundBasisIdx]
  rw [hA.eigenvalues_apply_equivOfCardEq, hA.eigenvaluesInc_def]

private lemma eigenvaluesInc_one_le_eigenvalues_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian) {j : n}
    (hj : j ≠ groundBasisIdx n hn) :
    hA.eigenvaluesInc ⟨1, by omega⟩ ≤ hA.eigenvalues j := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i : Fin (Fintype.card n) := e.symm j
  have hi_ne : i ≠ Fin.rev ⟨0, by omega⟩ := fun h ↦ hj <| by
    dsimp only [groundBasisIdx]
    rw [← e.apply_symm_apply j]
    exact congrArg e h
  have hirev_ne : i.rev ≠ ⟨0, by omega⟩ := fun h ↦ hi_ne <| by
    simpa [Fin.rev_rev] using congrArg Fin.rev h
  have hle : (⟨1, by omega⟩ : Fin (Fintype.card n)) ≤ i.rev := by
    rw [Fin.le_def]
    exact Nat.pos_of_ne_zero fun h0 ↦ hirev_ne (Fin.ext h0)
  calc hA.eigenvaluesInc ⟨1, by omega⟩
      ≤ hA.eigenvaluesInc i.rev := hA.eigenvaluesInc_mono hle
    _ = hA.eigenvalues₀ i := hA.eigenvaluesInc_rev_eq_eigenvalues₀ i
    _ = hA.eigenvalues (e i) := (hA.eigenvalues_apply_equivOfCardEq i).symm
    _ = hA.eigenvalues j := by rw [e.apply_symm_apply j]

private lemma isSelfAdjoint_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) A) := by
  rw [IsSelfAdjoint, ← map_star, Matrix.star_eq_conjTranspose, hA.eq]

private lemma toEuclideanCLM_eigenvectorBasis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : n) :
    toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  rw [toEuclideanCLM_apply, hA.toEuclideanLin_eigenvectorBasis]
  rfl

private lemma spectrum_toEuclideanCLM_eq_range {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) A) = Set.range (fun j : n ↦ (hA.eigenvalues j : ℂ)) := by
  change spectrum ℂ ((toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A) = _
  rw [AlgEquiv.spectrum_eq (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv A,
    hA.spectrum_eq_image_range]
  ext z
  simp [eq_comm]

private lemma sum_rankOne_eigenvectorBasis_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ∑ j : n, InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) = 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, InnerProductSpace.rankOne_apply, one_apply_eq_self]
  exact hA.eigenvectorBasis.sum_repr' v

private lemma resolvent_toEuclideanCLM_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z ∈ resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) A)) :
    resolvent (toEuclideanCLM (𝕜 := ℂ) A) z =
      ∑ j : n, (z - (hA.eigenvalues j : ℂ))⁻¹ •
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) := by
  set T := toEuclideanCLM (𝕜 := ℂ) A
  have hmulR : resolvent T z * (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) z - T) =
      1 := spectrum.resolvent_eq hz ▸ hz.val_inv_mul
  have hbasis : ∀ j : n,
      resolvent T z (hA.eigenvectorBasis j) =
        (z - (hA.eigenvalues j : ℂ))⁻¹ • hA.eigenvectorBasis j := fun j ↦ by
    have hz_ne : z - (hA.eigenvalues j : ℂ) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hmem : z ∈ spectrum ℂ T := by
        rw [spectrum_toEuclideanCLM_eq_range hA]
        exact ⟨j, h.symm⟩
      exact hmem hz
    have hact : (algebraMap ℂ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) z - T)
        (hA.eigenvectorBasis j) = (z - (hA.eigenvalues j : ℂ)) • hA.eigenvectorBasis j := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        toEuclideanCLM_eigenvectorBasis hA j, sub_smul]
    have happ := DFunLike.congr_fun hmulR (hA.eigenvectorBasis j)
    rw [mul_apply_eq_comp, hact, map_smul, one_apply_eq_self] at happ
    calc resolvent T z (hA.eigenvectorBasis j)
        = (z - (hA.eigenvalues j : ℂ))⁻¹ •
            ((z - (hA.eigenvalues j : ℂ)) • resolvent T z (hA.eigenvectorBasis j)) := by
            rw [smul_smul, inv_mul_cancel₀ hz_ne, one_smul]
      _ = (z - (hA.eigenvalues j : ℂ))⁻¹ • hA.eigenvectorBasis j := by rw [happ]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [sum_apply]
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hbasis j, smul_apply, InnerProductSpace.rankOne_apply, smul_smul, smul_smul,
    mul_comm]

private lemma cycleIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → ℂ → E) (C : Cycle) :
    (∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) →
      ContinuousOn (fun z ↦ ∑ i ∈ s, f i z) (Cycle.trace C) ∧
        Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    refine ⟨continuousOn_const, ?_⟩
    rw [Cycle.integral_congr (g := fun _ ↦ (0 : ℂ) • (0 : E)) (fun _ _ ↦ by simp),
      Cycle.integral_smul, zero_smul]
  | @insert a s ha ih =>
    intro hf
    have ha_cont : ContinuousOn (f a) (Cycle.trace C) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_cont, hs_int⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact ha_cont.add hs_cont
    · simp only [Finset.sum_insert ha]
      rw [Cycle.integral_add ha_cont hs_cont, hs_int]

private lemma cycleIntegral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → ℂ → E) (C : Cycle)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Cycle.trace C)) :
    Cycle.integral (fun z ↦ ∑ i ∈ s, f i z) C = ∑ i ∈ s, Cycle.integral (f i) C :=
  (cycleIntegral_finset_sum_aux s f C hf).2

private lemma rieszProjection_isHermitian_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {C : Cycle}
    (hC : C.IsIn (resolventSet ℂ (toEuclideanCLM (𝕜 := ℂ) A))) :
    ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).rieszProjection C =
      ∑ j : n, Cycle.windingNumber (hA.eigenvalues j : ℂ) C •
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) := by
  set T := toEuclideanCLM (𝕜 := ℂ) A
  have hcongr : Cycle.integral (fun z ↦ (1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent z) C =
      Cycle.integral (fun z ↦ ∑ j : n, (z - (hA.eigenvalues j : ℂ))⁻¹ •
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)) C := by
    refine Cycle.integral_congr fun z hz ↦ ?_
    have hzR : z ∈ resolventSet ℂ T := Cycle.isIn_iff.mp hC hz
    rw [one_smul, ContinuousLinearMap.resolvent_toPMap_top T hzR,
      resolvent_toEuclideanCLM_eq_sum hA hzR]
  have hnot : ∀ j : n, (hA.eigenvalues j : ℂ) ∉ Cycle.trace C := fun j htr ↦ by
    have hmem : (hA.eigenvalues j : ℂ) ∈ spectrum ℂ T := by
      rw [spectrum_toEuclideanCLM_eq_range hA]
      exact ⟨j, rfl⟩
    exact hmem (Cycle.isIn_iff.mp hC htr)
  have hcont : ∀ j ∈ (Finset.univ : Finset n), ContinuousOn
      (fun z : ℂ ↦ (z - (hA.eigenvalues j : ℂ))⁻¹ •
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j))
      (Cycle.trace C) := fun j _ ↦
    ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_ne_zero.mpr fun h ↦ by dsimp only [id] at h; rw [h] at hz; exact hnot j hz).smul
      continuousOn_const
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, hcongr,
    cycleIntegral_finset_sum Finset.univ _ C hcont, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Cycle.integral_smul_const, smul_smul,
    ← Cycle.windingNumber_eq_integral_of_not_mem_trace C (hnot j)]

/-- For a Hermitian matrix `A` on `n` (`2 ≤ Fintype.card n`) with strictly gapped ground
eigenvalue `hA.eigenvaluesInc ⟨0, _⟩ < hA.eigenvaluesInc ⟨1, _⟩`, the Riesz projection of
`toEuclideanCLM (𝕜 := ℂ) A` along any spectral cycle `C` isolating `{λ₀}` coincides with the
rank-one orthogonal projection onto the ground-state eigenvector `hA.eigenvectorBasis`. -/
theorem IsHermitian.rieszProjection_minEigenvalue_eq_rankOne {n : Type*} [Fintype n]
    [DecidableEq n] (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hgap : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvaluesInc ⟨1, by omega⟩)
    {C : Cycle}
    (hC : ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsSpectralCycle
      ({(hA.eigenvaluesInc ⟨0, by omega⟩ : ℂ)} : Set ℂ) C) :
    ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).rieszProjection C =
      InnerProductSpace.rankOne ℂ
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
          (Fin.rev ⟨0, by omega⟩)))
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
          (Fin.rev ⟨0, by omega⟩))) := by
  set T := toEuclideanCLM (𝕜 := ℂ) A
  set j₀ := groundBasisIdx n hn
  have hC_res : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T z).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  rw [rieszProjection_isHermitian_eq hA hC_res]
  refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j₀)).elim)).trans
    ?_
  · have hlt : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvalues j :=
      hgap.trans_le (eigenvaluesInc_one_le_eigenvalues_of_ne hn hA hj)
    have hmem : (hA.eigenvalues j : ℂ) ∈
        (T.toLinearMap.toPMap ⊤).spectrum \
          ({(hA.eigenvaluesInc ⟨0, by omega⟩ : ℂ)} : Set ℂ) := by
      refine ⟨?_, fun heq ↦ hlt.ne' (Complex.ofReal_inj.mp (mem_singleton_iff.mp heq))⟩
      rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum_toEuclideanCLM_eq_range hA]
      exact ⟨j, rfl⟩
    rw [hC.windingNumber_eq_zero _ hmem, zero_smul]
  · have hmem : (hA.eigenvalues j₀ : ℂ) ∈
        ({(hA.eigenvaluesInc ⟨0, by omega⟩ : ℂ)} : Set ℂ) := by
      rw [eigenvalues_groundBasisIdx hn hA, mem_singleton_iff]
    rw [hC.windingNumber_eq_one _ hmem, one_smul]
    rfl

private lemma rieszProjection_excited_eq_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hgap : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvaluesInc ⟨1, by omega⟩)
    {C : Cycle}
    (hC : ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).IsSpectralCycle
      {z : ℂ | ∃ i : Fin (Fintype.card n), 1 ≤ i.1 ∧ z = (hA.eigenvaluesInc i : ℂ)} C) :
    ((toEuclideanCLM (𝕜 := ℂ) A).toLinearMap.toPMap ⊤).rieszProjection C =
      1 - InnerProductSpace.rankOne ℂ
        (hA.eigenvectorBasis (groundBasisIdx n hn))
        (hA.eigenvectorBasis (groundBasisIdx n hn)) := by
  set T := toEuclideanCLM (𝕜 := ℂ) A
  set j₀ := groundBasisIdx n hn
  set σ₁ : Set ℂ :=
    {z : ℂ | ∃ i : Fin (Fintype.card n), 1 ≤ i.1 ∧ z = (hA.eigenvaluesInc i : ℂ)}
  have hC_res : C.IsIn (resolventSet ℂ T) := Cycle.isIn_iff.mpr fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T z).mp
      (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  rw [rieszProjection_isHermitian_eq hA hC_res]
  have hterm : ∀ j : n,
      Cycle.windingNumber (hA.eigenvalues j : ℂ) C •
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) =
      if j = j₀ then 0 else
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) := fun j ↦ by
    by_cases hj : j = j₀
    · have hnot : (hA.eigenvalues j : ℂ) ∉ σ₁ := by
        rintro ⟨i, hi1, heq⟩
        have hlt : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvaluesInc i :=
          hgap.trans_le (hA.eigenvaluesInc_mono (by rw [Fin.le_def]; exact hi1))
        rw [hj, eigenvalues_groundBasisIdx hn hA] at heq
        exact hlt.ne (Complex.ofReal_inj.mp heq)
      have hmem : (hA.eigenvalues j : ℂ) ∈ (T.toLinearMap.toPMap ⊤).spectrum \ σ₁ := by
        refine ⟨?_, hnot⟩
        rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum_toEuclideanCLM_eq_range hA]
        exact ⟨j, rfl⟩
      rw [ite_eq_left hj, hC.windingNumber_eq_zero _ hmem, zero_smul]
    · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      let i := e.symm j
      have hirev : 1 ≤ i.rev.1 := by
        refine Nat.pos_of_ne_zero fun h0 ↦ hj ?_
        have hi0 : i.rev = ⟨0, by omega⟩ := Fin.ext h0
        have hi_eq : i = Fin.rev ⟨0, by omega⟩ := by rw [← Fin.rev_rev i, hi0]
        dsimp only [j₀, groundBasisIdx]
        rw [← e.apply_symm_apply j]
        exact congrArg e hi_eq
      have hmem : (hA.eigenvalues j : ℂ) ∈ σ₁ := by
        refine ⟨i.rev, hirev, ?_⟩
        rw [hA.eigenvaluesInc_rev_eq_eigenvalues₀ i, ← hA.eigenvalues_apply_equivOfCardEq i]
        exact congrArg (fun x ↦ (hA.eigenvalues x : ℂ)) (e.apply_symm_apply j).symm
      rw [ite_eq_right hj, hC.windingNumber_eq_one _ hmem, one_smul]
  simp_rw [hterm]
  rw [← sum_rankOne_eigenvectorBasis_eq_one hA]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset n)
    (fun j ↦ InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j))
    (Finset.mem_univ j₀)
  have hsum : (∑ x : n, if x = j₀ then (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) else
      InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis x) (hA.eigenvectorBasis x)) =
      ∑ x ∈ Finset.univ.erase j₀,
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis x) (hA.eigenvectorBasis x) := by
    have h1 := Finset.add_sum_erase (Finset.univ : Finset n)
      (fun x ↦ if x = j₀ then (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) else
        InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis x) (hA.eigenvectorBasis x))
      (Finset.mem_univ j₀)
    rw [ite_eq_left rfl, zero_add] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj' ↦ ite_eq_right (Finset.mem_erase.mp hj').1
  rw [hsum]
  exact eq_sub_of_add_eq' hsplit

/-- Any unit eigenvector `ψ` of a gapped Hermitian matrix `A` with eigenvalue
`hA.eigenvaluesInc ⟨0, _⟩` spans the same one-dimensional eigenspace as `hA.eigenvectorBasis j₀`,
so `rankOne ℂ ψ ψ = rankOne ℂ (hA.eigenvectorBasis j₀) (hA.eigenvectorBasis j₀)`. -/
theorem IsHermitian.rankOne_groundEigenvector_eq {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hgap : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvaluesInc ⟨1, by omega⟩)
    {ψ : EuclideanSpace ℂ n} (hψ_norm : ‖ψ‖ = 1)
    (hψ_eig : toEuclideanCLM (𝕜 := ℂ) A ψ = (hA.eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ) :
    InnerProductSpace.rankOne ℂ ψ ψ =
      InnerProductSpace.rankOne ℂ
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
          (Fin.rev ⟨0, by omega⟩)))
        (hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
          (Fin.rev ⟨0, by omega⟩))) := by
  set j₀ := groundBasisIdx n hn
  set u₀ := hA.eigenvectorBasis j₀
  have hsym :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_toEuclideanCLM hA)
  have hcoeff : ∀ j : n, j ≠ j₀ → ⟪hA.eigenvectorBasis j, ψ⟫_ℂ = 0 := fun j hj ↦ by
    have hlt : hA.eigenvaluesInc ⟨0, by omega⟩ < hA.eigenvalues j :=
      hgap.trans_le (eigenvaluesInc_one_le_eigenvalues_of_ne hn hA hj)
    have h1 : ⟪hA.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ =
        (hA.eigenvalues j : ℂ) * ⟪hA.eigenvectorBasis j, ψ⟫_ℂ := by
      change ⟪hA.eigenvectorBasis j, (toEuclideanCLM (𝕜 := ℂ) A).toLinearMap ψ⟫_ℂ = _
      rw [← hsym (hA.eigenvectorBasis j) ψ]
      change ⟪toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j), ψ⟫_ℂ = _
      rw [toEuclideanCLM_eigenvectorBasis hA j, inner_smul_left, Complex.conj_ofReal]
    have h2 : ⟪hA.eigenvectorBasis j, toEuclideanCLM (𝕜 := ℂ) A ψ⟫_ℂ =
        (hA.eigenvaluesInc ⟨0, by omega⟩ : ℂ) * ⟪hA.eigenvectorBasis j, ψ⟫_ℂ := by
      rw [hψ_eig, inner_smul_right]
    have hdiff : ((hA.eigenvalues j - hA.eigenvaluesInc ⟨0, by omega⟩ : ℝ) : ℂ) *
        ⟪hA.eigenvectorBasis j, ψ⟫_ℂ = 0 := by
      push_cast; linear_combination h1.symm.trans h2
    exact (mul_eq_zero.mp hdiff).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlt.ne'))
  have hψ_eq : ψ = ⟪u₀, ψ⟫_ℂ • u₀ := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' ψ]
    exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [hcoeff j hj, zero_smul])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)
  have hu₀_norm : ‖u₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j₀
  have hc_norm : ‖⟪u₀, ψ⟫_ℂ‖ = 1 := by
    have h := congrArg norm hψ_eq
    rw [hψ_norm, norm_smul, hu₀_norm, mul_one] at h
    exact h.symm
  have hc_mul : (starRingEnd ℂ) ⟪u₀, ψ⟫_ℂ * ⟪u₀, ψ⟫_ℂ = 1 := by
    rw [Complex.conj_mul', hc_norm]
    norm_num
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [InnerProductSpace.rankOne_apply]
  conv_lhs => rw [hψ_eq]
  rw [inner_smul_left, smul_smul, mul_right_comm, hc_mul, one_mul]
  rfl

/-- Explicit reduced resolvent construction for a gapped Hermitian matrix: for `0 < Δ` bounding
`hA.eigenvaluesInc ⟨1, _⟩ - hA.eigenvaluesInc ⟨0, _⟩`, the shifted operator
`T = (toEuclideanCLM (𝕜 := ℂ) A - lam₀ • 1) + Δ • P₀` is invertible with `‖Ring.inverse T‖ ≤ Δ⁻¹`,
and `(1 - P₀) * Ring.inverse T` is a reduced resolvent of `toEuclideanCLM (𝕜 := ℂ) A` at `lam₀`
with norm at most `Δ⁻¹`. -/
theorem IsHermitian.isReducedResolvent_groundState {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : Matrix n n ℂ} (hA : A.IsHermitian) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : Δ ≤ hA.eigenvaluesInc ⟨1, by omega⟩ - hA.eigenvaluesInc ⟨0, by omega⟩) :
    let u₀ := hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
      (Fin.rev ⟨0, by omega⟩))
    let P₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
      InnerProductSpace.rankOne ℂ u₀ u₀
    let lam₀ : ℝ := hA.eigenvaluesInc ⟨0, by omega⟩
    let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
      (toEuclideanCLM (𝕜 := ℂ) A - (lam₀ : ℂ) • 1) + (Δ : ℂ) • P₀
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ Δ⁻¹ ∧
      ContinuousLinearMap.IsReducedResolvent (toEuclideanCLM (𝕜 := ℂ) A) P₀
        ((1 - P₀) * Ring.inverse T) lam₀ ∧
      ‖(1 - P₀) * Ring.inverse T‖ ≤ Δ⁻¹ := by
  classical
  intro u₀ P₀ lam₀ T
  set j₀ := groundBasisIdx n hn
  set Aop := toEuclideanCLM (𝕜 := ℂ) A
  let d : n → ℝ := fun j ↦ if j = j₀ then Δ else hA.eigenvalues j - lam₀
  have hd_ge : ∀ j : n, Δ ≤ d j := fun j ↦ by
    by_cases hj : j = j₀
    · simp [d, hj]
    · simp only [d, hj, ↓reduceIte]
      linarith [eigenvaluesInc_one_le_eigenvalues_of_ne hn hA hj]
  have hd_pos : ∀ j : n, 0 < d j := fun j ↦ hΔ.trans_le (hd_ge j)
  have hT_basis : ∀ j : n, T (hA.eigenvectorBasis j) = (d j : ℂ) • hA.eigenvectorBasis j :=
    fun j ↦ by
      dsimp only [T]
      rw [add_apply, sub_apply, smul_apply, smul_apply, one_apply_eq_self,
        toEuclideanCLM_eigenvectorBasis hA j]
      by_cases hj : j = j₀
      · have hP : P₀ (hA.eigenvectorBasis j) = hA.eigenvectorBasis j := by
          dsimp only [P₀]
          change ⟪u₀, hA.eigenvectorBasis j⟫_ℂ • u₀ = hA.eigenvectorBasis j
          have hu : u₀ = hA.eigenvectorBasis j := by rw [hj]; rfl
          rw [hu, hA.eigenvectorBasis.inner_eq_one j, one_smul]
        rw [hP, hj, eigenvalues_groundBasisIdx hn hA, sub_self, zero_add]
        dsimp only [d]; rw [ite_eq_left rfl]
      · have hP : P₀ (hA.eigenvectorBasis j) = 0 := by
          dsimp only [P₀]
          change ⟪u₀, hA.eigenvectorBasis j⟫_ℂ • u₀ = 0
          have hu : u₀ = hA.eigenvectorBasis j₀ := rfl
          rw [hu, hA.eigenvectorBasis.orthonormal.2 (Ne.symm hj), zero_smul]
        rw [hP, smul_zero, add_zero, ← sub_smul]
        dsimp only [d]; rw [ite_eq_right hj, Complex.ofReal_sub]
  let Tinv : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    ∑ j : n, ((d j)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ (hA.eigenvectorBasis j)
      (hA.eigenvectorBasis j)
  have hTinv_basis : ∀ j : n,
      Tinv (hA.eigenvectorBasis j) = ((d j)⁻¹ : ℂ) • hA.eigenvectorBasis j := fun j ↦ by
    dsimp only [Tinv]
    rw [sum_apply]
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h (Finset.mem_univ j)).elim)).trans
      ?_
    · rw [smul_apply, InnerProductSpace.rankOne_apply, hA.eigenvectorBasis.orthonormal.2 hkj,
        zero_smul, smul_zero]
    · rw [smul_apply, InnerProductSpace.rankOne_apply, hA.eigenvectorBasis.inner_eq_one j,
        one_smul]
  have hmulL : Tinv * T = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' v, mul_apply_eq_comp, map_sum, map_sum]
    conv_rhs => rw [one_apply_eq_self, ← hA.eigenvectorBasis.sum_repr' v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hT_basis j, map_smul, hTinv_basis j, smul_smul, smul_smul,
      mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hd_pos j).ne',
      Complex.ofReal_one, mul_one]
  have hmulR : T * Tinv = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' v, mul_apply_eq_comp, map_sum, map_sum]
    conv_rhs => rw [one_apply_eq_self, ← hA.eigenvectorBasis.sum_repr' v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hTinv_basis j, map_smul, hT_basis j, smul_smul, smul_smul,
      mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (hd_pos j).ne',
      Complex.ofReal_one, mul_one]
  let u : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)ˣ := ⟨T, Tinv, hmulR, hmulL⟩
  have hT_unit : IsUnit T := ⟨u, rfl⟩
  have hRingInv : Ring.inverse T = Tinv := by
    rw [show T = (u : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) from rfl,
      Ring.inverse_unit u]
    rfl
  have hTinv_norm : ‖Tinv‖ ≤ Δ⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hΔ.le) fun v ↦ ?_
    have hTinv_v : Tinv v =
        ∑ j : n, ((d j)⁻¹ * ⟪hA.eigenvectorBasis j, v⟫_ℂ) • hA.eigenvectorBasis j := by
      conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' v, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hTinv_basis j, smul_smul, mul_comm, Complex.ofReal_inv]
    have hnorm_sq : ‖Tinv v‖ ^ 2 ≤ (Δ⁻¹ * ‖v‖) ^ 2 := by
      have hparseval : ‖∑ j : n, (((d j)⁻¹ : ℂ) * ⟪hA.eigenvectorBasis j, v⟫_ℂ) •
          hA.eigenvectorBasis j‖ ^ 2 =
          ∑ j : n, ‖((d j)⁻¹ : ℂ) * ⟪hA.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 := by
        rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right
          (∑ j : n, (((d j)⁻¹ : ℂ) * ⟪hA.eigenvectorBasis j, v⟫_ℂ) • hA.eigenvectorBasis j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i (fun k _ hki ↦ by
          rw [inner_smul_right, hA.eigenvectorBasis.orthonormal.2 (Ne.symm hki), mul_zero])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        rw [inner_smul_right, hA.eigenvectorBasis.inner_eq_one i, mul_one]
      rw [hTinv_v]
      have hparseval' : ‖∑ j : n, ((d j)⁻¹ * ⟪hA.eigenvectorBasis j, v⟫_ℂ) •
          hA.eigenvectorBasis j‖ ^ 2 =
          ∑ j : n, ‖((d j)⁻¹ : ℂ) * ⟪hA.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 := by
        simpa only [Complex.ofReal_inv] using hparseval
      rw [hparseval', mul_pow, ← hA.eigenvectorBasis.sum_sq_norm_inner_right v, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos j).le),
        mul_pow, ← hA.eigenvectorBasis.repr_apply_apply v j]
      have hinv_le : (d j)⁻¹ ≤ Δ⁻¹ := inv_anti₀ hΔ (hd_ge j)
      have hsq : ((d j)⁻¹) ^ 2 ≤ (Δ⁻¹) ^ 2 :=
        sq_le_sq' (by linarith [inv_nonneg.mpr (hd_pos j).le, inv_nonneg.mpr hΔ.le]) hinv_le
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hΔ.le) (norm_nonneg _))).mp
      hnorm_sq
  have hP_idem : P₀ * P₀ = P₀ := InnerProductSpace.isIdempotentElem_rankOne_self
    (hA.eigenvectorBasis.orthonormal.1 (groundBasisIdx n hn))
  have hP_sa : IsSelfAdjoint P₀ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P₀ x, y⟫_ℂ = ⟪x, P₀ y⟫_ℂ
    simp only [P₀, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm, mul_comm]
  have hA_sa : IsSelfAdjoint Aop := isSelfAdjoint_toEuclideanCLM hA
  have h1_sa : IsSelfAdjoint (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
    rw [IsSelfAdjoint, star_one]
  have hD_sa : IsSelfAdjoint (Aop - (lam₀ : ℂ) •
      (1 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hAsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA_sa
    change ⟪Aop x - (lam₀ : ℂ) • x, y⟫_ℂ = ⟪x, Aop y - (lam₀ : ℂ) • y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    change ⟪Aop.toLinearMap x, y⟫_ℂ - (lam₀ : ℂ) * ⟪x, y⟫_ℂ =
      ⟪x, Aop.toLinearMap y⟫_ℂ - (lam₀ : ℂ) * ⟪x, y⟫_ℂ
    rw [hAsym x y]
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hDsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa
    have hPsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa
    change ⟪(Aop - (lam₀ : ℂ) • 1) x + (Δ : ℂ) • P₀ x, y⟫_ℂ =
      ⟪x, (Aop - (lam₀ : ℂ) • 1) y + (Δ : ℂ) • P₀ y⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    change ⟪(Aop - (lam₀ : ℂ) • 1).toLinearMap x, y⟫_ℂ + (Δ : ℂ) * ⟪P₀.toLinearMap x, y⟫_ℂ =
      ⟪x, (Aop - (lam₀ : ℂ) • 1).toLinearMap y⟫_ℂ + (Δ : ℂ) * ⟪x, P₀.toLinearMap y⟫_ℂ
    rw [hDsym x y, hPsym x y]
  have hTinv_sa : IsSelfAdjoint Tinv := by
    rw [IsSelfAdjoint]
    have hst := congrArg star hmulR
    rw [star_mul, hT_sa.star_eq, star_one] at hst
    calc star Tinv = star Tinv * (T * Tinv) := by rw [hmulR, mul_one]
      _ = (star Tinv * T) * Tinv := by rw [mul_assoc]
      _ = Tinv := by rw [hst, one_mul]
  have hAP : Aop * P₀ = (lam₀ : ℂ) • P₀ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [mul_apply_eq_comp, smul_apply]
    simp only [P₀, InnerProductSpace.rankOne_apply]
    have hu₀_eig : Aop u₀ = (lam₀ : ℂ) • u₀ := by
      dsimp only [Aop, u₀, lam₀]
      rw [toEuclideanCLM_eigenvectorBasis hA _]
      exact congrArg (fun r : ℝ ↦ (r : ℂ) • hA.eigenvectorBasis _)
        (eigenvalues_groundBasisIdx hn hA)
    rw [map_smul, hu₀_eig, smul_smul, smul_smul, mul_comm]
  have hDP : (Aop - (lam₀ : ℂ) • 1) * P₀ = 0 := by
    rw [sub_mul, smul_mul_assoc, one_mul, hAP, sub_self]
  have hPD : P₀ * (Aop - (lam₀ : ℂ) • 1) = 0 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [mul_apply_eq_comp, zero_apply]
    have hPsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa
    have hDsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hD_sa
    have hv : ∀ w : EuclideanSpace ℂ n,
        ⟪w, P₀ ((Aop - (lam₀ : ℂ) • 1) v)⟫_ℂ = 0 := fun w ↦ by
      change ⟪w, P₀.toLinearMap ((Aop - (lam₀ : ℂ) • 1) v)⟫_ℂ = 0
      rw [← hPsym w ((Aop - (lam₀ : ℂ) • 1) v)]
      change ⟪P₀ w, (Aop - (lam₀ : ℂ) • 1).toLinearMap v⟫_ℂ = 0
      rw [← hDsym (P₀ w) v]
      have h0 : ((Aop - (lam₀ : ℂ) • 1) * P₀) w = 0 := DFunLike.congr_fun hDP w
      rw [mul_apply_eq_comp] at h0
      change ⟪(Aop - (lam₀ : ℂ) • 1) (P₀ w), v⟫_ℂ = 0
      rw [h0, inner_zero_left]
    exact inner_self_eq_zero.mp (hv (P₀ ((Aop - (lam₀ : ℂ) • 1) v)))
  have hTP : T * P₀ = (Δ : ℂ) • P₀ := by
    dsimp only [T]
    rw [add_mul, hDP, zero_add, smul_mul_assoc, hP_idem]
  have hPT : P₀ * T = (Δ : ℂ) • P₀ := by
    dsimp only [T]
    rw [mul_add, hPD, zero_add, mul_smul_comm, hP_idem]
  have hPTinv : P₀ * Tinv = ((Δ : ℂ)⁻¹) • P₀ := by
    have h1 := congrArg (· * Tinv) hPT
    rw [mul_assoc, hmulR, mul_one, smul_mul_assoc] at h1
    have hne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    calc P₀ * Tinv = (Δ : ℂ)⁻¹ • ((Δ : ℂ) • (P₀ * Tinv)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (Δ : ℂ)⁻¹ • P₀ := by rw [← h1]
  have hTinvP : Tinv * P₀ = ((Δ : ℂ)⁻¹) • P₀ := by
    have h1 := congrArg (Tinv * ·) hTP
    rw [← mul_assoc, hmulL, one_mul, mul_smul_comm] at h1
    have hne : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    calc Tinv * P₀ = (Δ : ℂ)⁻¹ • ((Δ : ℂ) • (Tinv * P₀)) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (Δ : ℂ)⁻¹ • P₀ := by rw [← h1]
  have hcommPTinv : P₀ * Tinv = Tinv * P₀ := hPTinv.trans hTinvP.symm
  have hQ_idem_P : P₀ * (1 - P₀) = 0 := by rw [mul_sub, mul_one, hP_idem, sub_self]
  have hP_Q_idem : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hP_idem, sub_self]
  have hQ_sa : IsSelfAdjoint (1 - P₀) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have hPsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP_sa
    change ⟪x - P₀ x, y⟫_ℂ = ⟪x, y - P₀ y⟫_ℂ
    rw [inner_sub_left, inner_sub_right]
    change ⟪x, y⟫_ℂ - ⟪P₀.toLinearMap x, y⟫_ℂ = ⟪x, y⟫_ℂ - ⟪x, P₀.toLinearMap y⟫_ℂ
    rw [hPsym x y]
  have hQ_idem : (1 - P₀) * (1 - P₀) = 1 - P₀ := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, hP_idem]; abel
  have hS_rr : ContinuousLinearMap.IsReducedResolvent Aop P₀ ((1 - P₀) * Tinv) lam₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc (Aop - (lam₀ : ℂ) • 1) * ((1 - P₀) * Tinv)
          = ((T - (Δ : ℂ) • P₀) * (1 - P₀)) * Tinv := by
              dsimp only [T]; rw [add_sub_cancel_right, mul_assoc]
        _ = (T * (1 - P₀)) * Tinv := by
              have h0s : (Δ : ℂ) • (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 0 :=
                ContinuousLinearMap.ext fun _ ↦ by simp
              rw [sub_mul, smul_mul_assoc, hQ_idem_P, h0s, sub_zero]
        _ = (T - (Δ : ℂ) • P₀) * Tinv := by rw [mul_sub, mul_one, hTP]
        _ = ((1 - P₀) * T) * Tinv := by conv_rhs => rw [sub_mul, one_mul, hPT]
        _ = (1 - P₀) * (T * Tinv) := by rw [mul_assoc]
        _ = 1 - P₀ := by rw [hmulR, mul_one]
    · calc ((1 - P₀) * Tinv) * (Aop - (lam₀ : ℂ) • 1)
          = (1 - P₀) * (Tinv * (T - (Δ : ℂ) • P₀)) := by
              dsimp only [T]; rw [add_sub_cancel_right, mul_assoc]
        _ = (1 - P₀) * (1 - (Δ : ℂ) • (Tinv * P₀)) := by
              rw [mul_sub, hmulL, mul_smul_comm]
        _ = (1 - P₀) * (1 - P₀) := by
              rw [hTinvP, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hΔ.ne'), one_smul]
        _ = 1 - P₀ := hQ_idem
    · rw [← mul_assoc, hQ_idem_P, zero_mul]
    · rw [mul_assoc, ← hcommPTinv, ← mul_assoc, hP_Q_idem, zero_mul]
    · rw [IsSelfAdjoint, star_mul, hTinv_sa.star_eq, hQ_sa.star_eq, sub_mul, mul_sub, one_mul,
        mul_one, hcommPTinv]
  have hS_norm : ‖(1 - P₀) * Tinv‖ ≤ Δ⁻¹ := by
    have hQ_norm : ‖1 - P₀‖ ≤ 1 :=
      ContinuousLinearMap.norm_le_one_of_idem_isSelfAdjoint hQ_idem hQ_sa
    calc ‖(1 - P₀) * Tinv‖ ≤ ‖1 - P₀‖ * ‖Tinv‖ := norm_mul_le _ _
      _ ≤ 1 * Δ⁻¹ := by gcongr
      _ = Δ⁻¹ := one_mul _
  rw [hRingInv]
  exact ⟨hT_unit, hTinv_norm, hS_rr, hS_norm⟩

end SpectralData

/-! ### Quantitative Hermitian Matrix Adiabatic Fidelity Theorems -/

section AdiabaticFidelity

private lemma toEuclideanCLM_isHermitian_eigenvaluesInc {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {s t : ℝ} (hAs : (A s).IsHermitian) (hAt : (A t).IsHermitian)
    (i : Fin (Fintype.card n)) :
    |hAs.eigenvaluesInc i - hAt.eigenvaluesInc i| ≤
      ‖toEuclideanCLM (𝕜 := ℂ) (A s) - toEuclideanCLM (𝕜 := ℂ) (A t)‖ := by
  rw [← map_sub, l2_opNorm_toEuclideanCLM]
  exact hAs.abs_eigenvaluesInc_sub_le_l2_opNorm hAt i

private noncomputable def groundProjOnIcc {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : ℝ → Matrix n n ℂ}
    (hA_herm : ∀ s ∈ Icc (0 : ℝ) 1, (A s).IsHermitian) (s : ℝ) :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  if hs : s ∈ Icc (0 : ℝ) 1 then
    InnerProductSpace.rankOne ℂ
      ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
      ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
  else 0

private lemma contDiffOn_groundProjOnIcc {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : ℝ → Matrix n n ℂ} {Δ_min : ℝ} (hΔ : 0 < Δ_min)
    (hA_reg : ContDiffOn ℝ 2 (fun s ↦ toEuclideanCLM (𝕜 := ℂ) (A s)) (Icc 0 1))
    (hA_herm : ∀ s ∈ Icc (0 : ℝ) 1, (A s).IsHermitian)
    (hgap : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      Δ_min ≤ (hA_herm s hs).eigenvaluesInc ⟨1, by omega⟩ -
        (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩) :
    ContDiffOn ℝ 2 (groundProjOnIcc hn hA_herm) (Icc 0 1) := by
  let Aop : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun s ↦
    toEuclideanCLM (𝕜 := ℂ) (A s)
  let P₀ := groundProjOnIcc hn hA_herm
  let Ppart : Fin 2 → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun j s ↦
    ContinuousLinearMap.binaryPartition (P₀ s) j
  let σ : Fin 2 → ℝ → Set ℂ := fun j s ↦
    if hs : s ∈ Icc (0 : ℝ) 1 then
      if j = 0 then {((hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ : ℂ)}
      else {z : ℂ | ∃ i : Fin (Fintype.card n),
        1 ≤ i.1 ∧ z = ((hA_herm s hs).eigenvaluesInc i : ℂ)}
    else ∅
  have hiso : ContinuousLinearMap.IsLocallyContourIsolated Aop Ppart (Icc 0 1) := by
    refine ContinuousLinearMap.isLocallyContourIsolated_of_uniformGap (σ := σ) hΔ
      hA_reg.continuousOn ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [spectrum_toEuclideanCLM_eq_range (hA_herm s hs)]
      ext z
      simp only [mem_range, mem_iUnion, Fin.exists_fin_two, σ, dite_eq_left hs]
      constructor
      · rintro ⟨j, rfl⟩
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
        let i := (e.symm j).rev
        rw [← e.apply_symm_apply j, (hA_herm s hs).eigenvalues_apply_equivOfCardEq,
          ← (hA_herm s hs).eigenvaluesInc_rev_eq_eigenvalues₀]
        by_cases hi : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
          left
          exact congrArg (fun k ↦ ((hA_herm s hs).eigenvaluesInc k : ℂ)) hi0
        · right; refine ⟨i, Nat.pos_of_ne_zero hi, rfl⟩
      · rintro (hz | ⟨i, _, rfl⟩)
        · rw [hz, ← eigenvalues_groundBasisIdx hn (hA_herm s hs)]
          exact ⟨groundBasisIdx n hn, rfl⟩
        · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
          refine ⟨e i.rev, ?_⟩
          rw [(hA_herm s hs).eigenvalues_apply_equivOfCardEq,
            ← (hA_herm s hs).eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev]
    · intro s hs j
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · dsimp only [σ]; rw [dite_eq_left hs]; simp only [ite_true]; exact isCompact_singleton
      · dsimp only [σ]; rw [dite_eq_left hs]; simp only [one_ne_zero, ite_false]
        have hset : {z : ℂ | ∃ i : Fin (Fintype.card n),
            1 ≤ i.1 ∧ z = ((hA_herm s hs).eigenvaluesInc i : ℂ)} =
            Set.range (fun i : {i : Fin (Fintype.card n) // 1 ≤ i.1} ↦
              ((hA_herm s hs).eigenvaluesInc i.1 : ℂ)) := by
          ext z; simp [eq_comm]
        rw [hset]
        exact (Set.finite_range _).isCompact
    · intro s hs j k hjk z hz w hw
      have hsub : ∀ {a b : ℂ}, a ∈ σ 0 s → b ∈ σ 1 s → Δ_min ≤ dist a b := fun ha hb ↦ by
        dsimp only [σ] at ha hb
        rw [dite_eq_left hs] at ha hb
        simp only [ite_true, one_ne_zero, ite_false, mem_singleton_iff,
          Set.mem_ofPred_eq] at ha hb
        obtain ⟨i, hi1, rfl⟩ := hb
        rw [ha, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hle : (hA_herm s hs).eigenvaluesInc ⟨1, by omega⟩ ≤
            (hA_herm s hs).eigenvaluesInc i :=
          (hA_herm s hs).eigenvaluesInc_mono (by rw [Fin.le_def]; exact hi1)
        have hdiff := (hgap s hs).trans (sub_le_sub_right hle _)
        rw [abs_sub_comm, abs_of_nonneg (hΔ.le.trans hdiff)]
        exact hdiff
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
        rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
      · exact (hjk rfl).elim
      · exact hsub hz hw
      · rw [dist_comm]; exact hsub hw hz
      · exact (hjk rfl).elim
    · intro t₀ ht₀
      have hcont : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t₀, ‖Aop t - Aop t₀‖ < Δ_min / 3 := by
        simpa only [Metric.mem_ball, dist_eq_norm] using
          (hA_reg.continuousOn t₀ ht₀).eventually (Metric.ball_mem_nhds (Aop t₀) (by positivity))
      filter_upwards [self_mem_nhdsWithin, hcont] with t ht hnorm j z hz
      dsimp only [σ] at hz
      rw [dite_eq_left ht] at hz
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · simp only [ite_true, mem_singleton_iff] at hz
        refine ⟨((hA_herm t₀ ht₀).eigenvaluesInc ⟨0, by omega⟩ : ℂ), ?_, ?_⟩
        · dsimp only [σ]; rw [dite_eq_left ht₀]; simp
        · rw [hz, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact (toEuclideanCLM_isHermitian_eigenvaluesInc (hA_herm t ht) (hA_herm t₀ ht₀)
            ⟨0, by omega⟩).trans_lt hnorm
      · simp only [one_ne_zero, ite_false, Set.mem_ofPred_eq] at hz
        obtain ⟨i, hi1, rfl⟩ := hz
        refine ⟨((hA_herm t₀ ht₀).eigenvaluesInc i : ℂ), ?_, ?_⟩
        · dsimp only [σ]; rw [dite_eq_left ht₀]
          simp only [one_ne_zero, ite_false, Set.mem_ofPred_eq]
          exact ⟨i, hi1, rfl⟩
        · rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact (toEuclideanCLM_isHermitian_eigenvaluesInc (hA_herm t ht) (hA_herm t₀ ht₀)
            i).trans_lt hnorm
    · intro s hs j C hC
      have hlt : (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ <
          (hA_herm s hs).eigenvaluesInc ⟨1, by omega⟩ := by
        linarith [hgap s hs]
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · dsimp only [σ] at hC
        rw [dite_eq_left hs] at hC
        simp only [ite_true] at hC
        change (P₀ s).binaryPartition 0 = ((Aop s).toLinearMap.toPMap ⊤).rieszProjection C
        rw [ContinuousLinearMap.binaryPartition_zero]
        dsimp only [P₀, groundProjOnIcc, Aop]
        rw [dite_eq_left hs]
        exact ((hA_herm s hs).rieszProjection_minEigenvalue_eq_rankOne hn hlt hC).symm
      · dsimp only [σ] at hC
        rw [dite_eq_left hs] at hC
        simp only [one_ne_zero, ite_false] at hC
        change (P₀ s).binaryPartition 1 = ((Aop s).toLinearMap.toPMap ⊤).rieszProjection C
        rw [ContinuousLinearMap.binaryPartition_one]
        dsimp only [P₀, groundProjOnIcc, Aop]
        rw [dite_eq_left hs]
        exact (rieszProjection_excited_eq_one_sub hn (hA_herm s hs) hlt hC).symm
  have h0_reg := ContinuousLinearMap.contDiffOn_of_isLocallyContourIsolated hiso hA_reg 0
  exact h0_reg.congr fun s _ ↦ (ContinuousLinearMap.binaryPartition_zero (P₀ s)).symm

/-- **Finite-dimensional Hermitian ground-state adiabatic fidelity theorem.** For a `C²` family
`A : ℝ → Matrix n n ℂ` of Hermitian matrices (`2 ≤ Fintype.card n`) on `[0, 1]` with uniform
ground-state spectral gap `0 < Δ_min ≤ λ₁↑(s) - λ₀↑(s)`, derivative bounds
`‖A(s)‖, ‖A'(s)‖, ‖A''(s)‖ ≤ h_max` in the Euclidean operator norm, and `0 < ε, τ` with
`576 * h_max ^ 2 / (ε * Δ_min ^ 3) ≤ τ`, the Schrödinger propagator `X 1 0` generated by
`-i τ A(s)` satisfies `1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2` for any unit ground-state
eigenvectors `ψ₀` of `A 0` and `ψ₁` of `A 1`. -/
theorem matrix_adiabatic_fidelity {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {A : ℝ → Matrix n n ℂ} {Δ_min h_max τ ε : ℝ}
    (hΔ : 0 < Δ_min) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 576 * h_max ^ 2 / (ε * Δ_min ^ 3) ≤ τ)
    (hA_reg : ContDiffOn ℝ 2 (fun s ↦ toEuclideanCLM (𝕜 := ℂ) (A s)) (Icc 0 1))
    (hA_herm : ∀ s ∈ Icc (0 : ℝ) 1, (A s).IsHermitian)
    (hgap : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      Δ_min ≤ (hA_herm s hs).eigenvaluesInc ⟨1, by omega⟩ -
        (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩)
    (hA0 : ∀ s ∈ Icc (0 : ℝ) 1, ‖toEuclideanCLM (𝕜 := ℂ) (A s)‖ ≤ h_max)
    (hA1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (A r)) (Icc 0 1) s‖ ≤ h_max)
    (hA2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (derivWithin (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (A r)) (Icc 0 1))
        (Icc 0 1) s‖ ≤ h_max)
    {ψ₀ ψ₁ : EuclideanSpace ℂ n} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : toEuclideanCLM (𝕜 := ℂ) (A 0) ψ₀ =
      ((hA_herm 0 (left_mem_Icc.mpr zero_le_one)).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₀)
    (hψ₁_norm : ‖ψ₁‖ = 1)
    (hψ₁_eig : toEuclideanCLM (𝕜 := ℂ) (A 1) ψ₁ =
      ((hA_herm 1 (right_mem_Icc.mpr zero_le_one)).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₁) :
    let X := linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (τ : ℂ)) • toEuclideanCLM (𝕜 := ℂ) (A s)))
    1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  classical
  intro X
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  let Aop : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun s ↦
    toEuclideanCLM (𝕜 := ℂ) (A s)
  let P₀ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := groundProjOnIcc hn hA_herm
  have hP_reg : ContDiffOn ℝ 2 P₀ (Icc 0 1) :=
    contDiffOn_groundProjOnIcc hn hΔ hA_reg hA_herm hgap
  let lam₀ : ℝ → ℝ := fun s ↦ Complex.re
    (LinearMap.trace ℂ (EuclideanSpace ℂ n) (Aop s * P₀ s).toLinearMap)
  have hlam_eq : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      lam₀ s = (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ := fun s hs ↦ by
    dsimp only [lam₀]
    have htr : LinearMap.trace ℂ (EuclideanSpace ℂ n) (Aop s * P₀ s).toLinearMap =
        ((hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ : ℂ) := by
      rw [LinearMap.trace_eq_sum_inner _ (hA_herm s hs).eigenvectorBasis]
      refine (Finset.sum_eq_single (groundBasisIdx n hn) (fun j _ hj ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · dsimp only [P₀, groundProjOnIcc]
        rw [dite_eq_left hs]
        change ⟪(hA_herm s hs).eigenvectorBasis j,
          (Aop s) ((InnerProductSpace.rankOne ℂ
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn)))
            ((hA_herm s hs).eigenvectorBasis j))⟫_ℂ = 0
        rw [InnerProductSpace.rankOne_apply,
          (hA_herm s hs).eigenvectorBasis.orthonormal.2 (Ne.symm hj),
          zero_smul, map_zero, inner_zero_right]
      · dsimp only [P₀, groundProjOnIcc]
        rw [dite_eq_left hs]
        change ⟪(hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn),
          (Aop s) ((InnerProductSpace.rankOne ℂ
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn)))
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn)))⟫_ℂ = _
        rw [InnerProductSpace.rankOne_apply,
          (hA_herm s hs).eigenvectorBasis.inner_eq_one, one_smul]
        dsimp only [Aop]
        rw [toEuclideanCLM_eigenvectorBasis (hA_herm s hs) (groundBasisIdx n hn),
          inner_smul_right, (hA_herm s hs).eigenvectorBasis.inner_eq_one, mul_one,
          eigenvalues_groundBasisIdx hn (hA_herm s hs)]
    rw [htr, Complex.ofReal_re]
  have hlam_reg : ContDiffOn ℝ 1 lam₀ (Icc 0 1) := by
    have hlam_sum : lam₀ = fun s ↦ ∑ i : n, Complex.re
        ⟪EuclideanSpace.basisFun n ℂ i, (Aop s * P₀ s) (EuclideanSpace.basisFun n ℂ i)⟫_ℂ := by
      funext s
      dsimp only [lam₀]
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun n ℂ), Complex.re_sum]
      rfl
    rw [hlam_sum]
    refine ContDiffOn.sum fun i _ ↦ ?_
    have hprod : ContDiffOn ℝ 1 (fun s ↦ Aop s * P₀ s) (Icc 0 1) :=
      (hA_reg.of_le (by norm_num)).mul (hP_reg.of_le (by norm_num))
    let eval_i : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] EuclideanSpace ℂ n :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n)
        (EuclideanSpace.basisFun n ℂ i)).restrictScalars ℝ
    have happ : ContDiffOn ℝ 1 (fun s ↦ (Aop s * P₀ s) (EuclideanSpace.basisFun n ℂ i))
        (Icc 0 1) := eval_i.contDiff.comp_contDiffOn hprod
    let inn_i : EuclideanSpace ℂ n →L[ℝ] ℂ :=
      (innerSL ℂ (EuclideanSpace.basisFun n ℂ i)).restrictScalars ℝ
    have hinn : ContDiffOn ℝ 1
        (fun s ↦ ⟪EuclideanSpace.basisFun n ℂ i,
          (Aop s * P₀ s) (EuclideanSpace.basisFun n ℂ i)⟫_ℂ) (Icc 0 1) := by
      simpa only [Function.comp_def, inn_i, ContinuousLinearMap.coe_restrictScalars',
        innerSL_apply_apply] using inn_i.contDiff.comp_contDiffOn happ
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.contDiff.comp_contDiffOn hinn
  let T : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun s ↦
    (Aop s - (lam₀ s : ℂ) • 1) + (Δ_min : ℂ) • P₀ s
  let S : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun s ↦
    (1 - P₀ s) * Ring.inverse (T s)
  have hT_reg : ContDiffOn ℝ 1 T (Icc 0 1) := by
    have hlamc : ContDiffOn ℝ 1 (fun s ↦ (lam₀ s : ℂ)) (Icc 0 1) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hlam_reg
    exact ((hA_reg.of_le (by norm_num)).sub (hlamc.smul contDiffOn_const)).add
      ((hP_reg.of_le (by norm_num)).const_smul (Δ_min : ℂ))
  have hspec_data : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (T s) ∧
        ContinuousLinearMap.IsReducedResolvent (Aop s) (P₀ s) (S s) (lam₀ s) ∧
        ‖S s‖ ≤ Δ_min⁻¹ := fun s hs ↦ by
    have hdata := (hA_herm s hs).isReducedResolvent_groundState hn hΔ (hgap s hs)
    have hlam_s : lam₀ s = (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ := hlam_eq s hs
    have hPs : P₀ s = InnerProductSpace.rankOne ℂ
        ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
        ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn)) := by
      dsimp only [P₀, groundProjOnIcc]; rw [dite_eq_left hs]
    have hTs : T s = (Aop s - ((hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • 1) +
        (Δ_min : ℂ) • InnerProductSpace.rankOne ℂ
          ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
          ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn)) := by
      dsimp only [T]; rw [hlam_s, hPs]
    have hSs : S s = (1 - InnerProductSpace.rankOne ℂ
          ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
          ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))) *
        Ring.inverse ((Aop s - ((hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • 1) +
          (Δ_min : ℂ) • InnerProductSpace.rankOne ℂ
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))
            ((hA_herm s hs).eigenvectorBasis (groundBasisIdx n hn))) := by
      dsimp only [S]; rw [hPs, hTs]
    have hT_unit : IsUnit (T s) := hTs.symm ▸ hdata.1
    rw [hlam_s, hPs, hSs]
    exact ⟨hT_unit, hdata.2.2.1, hdata.2.2.2⟩
  have hS_reg : ContDiffOn ℝ 1 S (Icc 0 1) := by
    have hTinv_reg : ContDiffOn ℝ 1 (fun s ↦ Ring.inverse (T s)) (Icc 0 1) := fun s hs ↦ by
      have hu : IsUnit (T s) := (hspec_data s hs).1
      have hinv : ContDiffAt ℝ 1 Ring.inverse (T s) := by
        simpa only [IsUnit.unit_spec] using contDiffAt_ringInverse (n := 1) ℝ hu.unit
      exact hinv.comp_contDiffWithinAt s (hT_reg s hs)
    exact (contDiffOn_const.sub (hP_reg.of_le (by norm_num))).mul hTinv_reg
  have hA_sa : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (Aop s) := fun s hs ↦
    isSelfAdjoint_toEuclideanCLM (hA_herm s hs)
  have hP_idem : ∀ s ∈ Icc (0 : ℝ) 1, P₀ s * P₀ s = P₀ s := fun s hs ↦ by
    dsimp only [P₀, groundProjOnIcc]; rw [dite_eq_left hs]
    exact InnerProductSpace.isIdempotentElem_rankOne_self
      ((hA_herm s hs).eigenvectorBasis.orthonormal.1 (groundBasisIdx n hn))
  have hP_sa : ∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P₀ s) := fun s hs ↦ by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪P₀ s x, y⟫_ℂ = ⟪x, P₀ s y⟫_ℂ
    dsimp only [P₀, groundProjOnIcc]
    rw [dite_eq_left hs, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have hP_ne : ∀ s ∈ Icc (0 : ℝ) 1, P₀ s ≠ 0 := fun s hs ↦ by
    dsimp only [P₀, groundProjOnIcc]; rw [dite_eq_left hs]
    exact InnerProductSpace.rankOne_ne_zero
      ((hA_herm s hs).eigenvectorBasis.orthonormal.ne_zero _)
      ((hA_herm s hs).eigenvectorBasis.orthonormal.ne_zero _)
  have hQ0_ne : 1 - P₀ 0 ≠ 0 := fun h0_eq ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    let j₁ := e ⟨0, by omega⟩
    have hj₁_ne : j₁ ≠ groundBasisIdx n hn := fun heq ↦ by
      dsimp only [j₁, groundBasisIdx] at heq
      have hfin := congrArg Fin.val (e.injective heq)
      simp only [Fin.val_rev] at hfin
      omega
    let v := (hA_herm 0 h0).eigenvectorBasis j₁
    have hv0 := DFunLike.congr_fun h0_eq v
    have hPv : P₀ 0 v = 0 := by
      dsimp only [P₀, groundProjOnIcc, v]
      rw [dite_eq_left h0, InnerProductSpace.rankOne_apply,
        (hA_herm 0 h0).eigenvectorBasis.orthonormal.2 hj₁_ne.symm, zero_smul]
    rw [sub_apply, one_apply_eq_self, hPv, sub_zero, zero_apply] at hv0
    exact (hA_herm 0 h0).eigenvectorBasis.orthonormal.ne_zero j₁ hv0
  have hAP : ∀ s ∈ Icc (0 : ℝ) 1, Aop s * P₀ s = (lam₀ s : ℂ) • P₀ s := fun s hs ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [mul_apply_eq_comp, smul_apply]
    dsimp only [P₀, groundProjOnIcc]
    rw [dite_eq_left hs, InnerProductSpace.rankOne_apply, map_smul, hlam_eq s hs]
    dsimp only [Aop]
    rw [toEuclideanCLM_eigenvectorBasis (hA_herm s hs),
      eigenvalues_groundBasisIdx hn (hA_herm s hs), smul_smul, smul_smul, mul_comm]
  have hlt0 : (hA_herm 0 h0).eigenvaluesInc ⟨0, by omega⟩ <
      (hA_herm 0 h0).eigenvaluesInc ⟨1, by omega⟩ := by linarith [hgap 0 h0]
  have hlt1 : (hA_herm 1 h1).eigenvaluesInc ⟨0, by omega⟩ <
      (hA_herm 1 h1).eigenvaluesInc ⟨1, by omega⟩ := by linarith [hgap 1 h1]
  have hψ₀_proj : P₀ 0 ψ₀ = ψ₀ := by
    have hr := (hA_herm 0 h0).rankOne_groundEigenvector_eq hn hlt0 hψ₀_norm hψ₀_eig
    have hr0 := DFunLike.congr_fun hr.symm ψ₀
    dsimp only [P₀, groundProjOnIcc, groundBasisIdx]
    rw [dite_eq_left h0, hr0]
    simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ₀_norm]
  have hP1_rank1 : ∀ v : EuclideanSpace ℂ n, P₀ 1 v = ⟪ψ₁, v⟫_ℂ • ψ₁ := fun v ↦ by
    have hr := (hA_herm 1 h1).rankOne_groundEigenvector_eq hn hlt1 hψ₁_norm hψ₁_eig
    have hr1 := DFunLike.congr_fun hr.symm v
    dsimp only [P₀, groundProjOnIcc, groundBasisIdx]
    rw [dite_eq_left h1]
    exact hr1
  exact ContinuousLinearMap.one_sub_sq_le_adiabatic_fidelity hΔ hε hτ_pos hτ hA_reg hP_reg
    hS_reg hlam_reg hA_sa hP_idem hP_sa hP_ne hQ0_ne hAP (fun s hs ↦ (hspec_data s hs).2.1)
    (fun s hs ↦ (hspec_data s hs).2.2) hA0 hA1 hA2 hψ₀_proj hψ₀_norm hψ₁_norm hP1_rank1

end AdiabaticFidelity

/-! ### Real Symmetric Linear Interpolation Corollaries -/

section RealLinearInterp

private lemma isHermitian_linearInterp_real {n : Type*}
    {H₀ H₁ : Matrix n n ℝ} (hH₀ : H₀.IsHermitian) (hH₁ : H₁.IsHermitian) (s : ℝ) :
    ((1 - s) • H₀ + s • H₁).IsHermitian := by
  rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
    star_trivial, hH₀.eq, hH₁.eq]

private lemma eigenvaluesInc_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : Fin (Fintype.card n)) :
    hH.map_ofReal.eigenvaluesInc i = hH.eigenvaluesInc i := by
  have hsplits : H.charpoly.Splits := by
    rw [Polynomial.splits_iff_card_roots, hH.roots_charpoly_eq_eigenvalues₀, Multiset.card_map,
      Finset.card_val, Finset.card_univ, Fintype.card_fin, Matrix.charpoly_natDegree_eq_dim]
  have hroots : (H.map Complex.ofReal).charpoly.roots =
      H.charpoly.roots.map Complex.ofRealHom := by
    have hmap : H.map Complex.ofReal = H.map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map]
    exact hsplits.roots_map Complex.ofRealHom
  have hsort : List.ofFn hH.map_ofReal.eigenvalues₀ = List.ofFn hH.eigenvalues₀ := by
    rw [← hH.map_ofReal.sort_roots_charpoly_eq_eigenvalues₀,
      ← hH.sort_roots_charpoly_eq_eigenvalues₀, hroots, hH.roots_charpoly_eq_eigenvalues₀]
    simp [Function.comp_def]
  rw [hH.map_ofReal.eigenvaluesInc_def, hH.eigenvaluesInc_def]
  exact congrFun (List.ofFn_injective hsort) i.rev

private lemma toEuclideanCLM_linearInterp_real {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ H₁ : Matrix n n ℝ) (s : ℝ) :
    toEuclideanCLM (𝕜 := ℂ) (((1 - s) • H₀ + s • H₁).map Complex.ofReal) =
      (1 - s) • toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal) +
        s • toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext i
  rw [add_apply, smul_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    toEuclideanCLM_apply_apply, toEuclideanCLM_apply_apply, toEuclideanCLM_apply_apply]
  simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.real_smul, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]

private lemma norm_toLp_ofReal_eq_one {n : Type*} [Fintype n] {φ : n → ℝ}
    (hφ : φ ⬝ᵥ φ = 1) : ‖WithLp.toLp 2 (fun j ↦ (φ j : ℂ))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : n, ‖(φ i : ℂ)‖ ^ 2 = 1 := by
    simpa [dotProduct, pow_two, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hφ
  rw [hsum, Real.sqrt_one]

private lemma toEuclideanCLM_map_ofReal_toLp_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {φ : n → ℝ} {lam : ℝ} (h : H *ᵥ φ = lam • φ) :
    toEuclideanCLM (𝕜 := ℂ) (H.map Complex.ofReal) (WithLp.toLp 2 (fun j ↦ (φ j : ℂ))) =
      (lam : ℂ) • WithLp.toLp 2 (fun j ↦ (φ j : ℂ)) := by
  ext i
  rw [toEuclideanCLM_apply_apply, PiLp.smul_apply]
  simp only [map_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hi := congrFun h i
  rw [Matrix.mulVec, Pi.smul_apply, smul_eq_mul] at hi
  exact congrArg Complex.ofReal hi

/-- **Real symmetric linear-interpolation adiabatic fidelity corollary.** For real symmetric
matrices `H₀, H₁ : Matrix n n ℝ` (`2 ≤ Fintype.card n`) whose linear interpolation
`H(s) = (1 - s) • H₀ + s • H₁` maintains a uniform spectral gap `0 < Δ_min` on `[0, 1]`,
setting `h_max = ‖toEuclideanCLM (H₀.map Complex.ofReal)‖ +`
`‖toEuclideanCLM (H₁.map Complex.ofReal)‖`, any duration `τ ≥ 576 * h_max ^ 2 / (ε * Δ_min ^ 3)`
yields `1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2` for any unit ground-state eigenvectors `ψ₀, ψ₁` of
`H₀.map Complex.ofReal` and `H₁.map Complex.ofReal`. -/
theorem matrix_adiabatic_fidelity_real_linearInterp {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {H₀ H₁ : Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH₁ : H₁.IsHermitian) {Δ_min τ ε : ℝ} (hΔ : 0 < Δ_min) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 576 * (‖toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal)‖ +
        ‖toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal)‖) ^ 2 / (ε * Δ_min ^ 3) ≤ τ)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ hAs : ((1 - s) • H₀ + s • H₁).IsHermitian,
      Δ_min ≤ hAs.eigenvaluesInc ⟨1, by omega⟩ - hAs.eigenvaluesInc ⟨0, by omega⟩)
    {ψ₀ ψ₁ : EuclideanSpace ℂ n} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_eig : toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal) ψ₀ =
      (hH₀.eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₀)
    (hψ₁_norm : ‖ψ₁‖ = 1)
    (hψ₁_eig : toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal) ψ₁ =
      (hH₁.eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₁) :
    let A : ℝ → Matrix n n ℂ := fun s ↦ ((1 - s) • H₀ + s • H₁).map Complex.ofReal
    let X := linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (τ : ℂ)) • toEuclideanCLM (𝕜 := ℂ) (A s)))
    1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  intro A X
  let A₀op := toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal)
  let A₁op := toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal)
  have hAop_eq : (fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (A s)) =
      fun s : ℝ ↦ (1 - s) • A₀op + s • A₁op :=
    funext fun s ↦ toEuclideanCLM_linearInterp_real H₀ H₁ s
  have hA_reg : ContDiffOn ℝ 2 (fun s ↦ toEuclideanCLM (𝕜 := ℂ) (A s)) (Icc 0 1) := by
    rw [hAop_eq]
    exact (((contDiffOn_const (c := (1 : ℝ))).sub contDiffOn_id).smul
      (contDiffOn_const (c := A₀op))).add (contDiffOn_id.smul (contDiffOn_const (c := A₁op)))
  have hA_herm : ∀ s ∈ Icc (0 : ℝ) 1, (A s).IsHermitian := fun s _ ↦
    (isHermitian_linearInterp_real hH₀ hH₁ s).map_ofReal
  have hgap' : ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
      Δ_min ≤ (hA_herm s hs).eigenvaluesInc ⟨1, by omega⟩ -
        (hA_herm s hs).eigenvaluesInc ⟨0, by omega⟩ := fun s hs ↦ by
    let hRs := isHermitian_linearInterp_real hH₀ hH₁ s
    rw [eigenvaluesInc_map_ofReal hRs ⟨1, by omega⟩, eigenvaluesInc_map_ofReal hRs ⟨0, by omega⟩]
    exact hgap s hs hRs
  have hA_deriv : ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (A r)) (Icc 0 1) s = A₁op - A₀op :=
    fun s hs ↦ by
      rw [hAop_eq]
      have hd : HasDerivWithinAt (fun r : ℝ ↦ (1 - r) • A₀op + r • A₁op)
          ((-1 : ℝ) • A₀op + (1 : ℝ) • A₁op) (Icc 0 1) s :=
        (((hasDerivWithinAt_id s (Icc 0 1)).const_sub 1).smul_const A₀op).add
          ((hasDerivWithinAt_id s (Icc 0 1)).smul_const A₁op)
      rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      ext v
      simp [sub_eq_add_neg, add_comm]
  have hA0 : ∀ s ∈ Icc (0 : ℝ) 1, ‖toEuclideanCLM (𝕜 := ℂ) (A s)‖ ≤ ‖A₀op‖ + ‖A₁op‖ :=
    fun s hs ↦ by
      rw [toEuclideanCLM_linearInterp_real H₀ H₁ s]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
        Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg A₀op, norm_nonneg A₁op]
  have hA1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (A r)) (Icc 0 1) s‖ ≤
        ‖A₀op‖ + ‖A₁op‖ := fun s hs ↦ by
    rw [hA_deriv s hs]
    exact (norm_sub_le _ _).trans (by linarith)
  have hA2 : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (derivWithin (fun r ↦ toEuclideanCLM (𝕜 := ℂ) (A r)) (Icc 0 1))
        (Icc 0 1) s‖ ≤ ‖A₀op‖ + ‖A₁op‖ := fun s hs ↦ by
    rw [derivWithin_congr hA_deriv (hA_deriv s hs),
      (hasDerivWithinAt_const s (Icc 0 1) (A₁op - A₀op)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs), norm_zero]
    positivity
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hA0_eq : A 0 = H₀.map Complex.ofReal := by simp [A]
  have hA1_eq : A 1 = H₁.map Complex.ofReal := by simp [A]
  have hψ₀_eig' : toEuclideanCLM (𝕜 := ℂ) (A 0) ψ₀ =
      ((hA_herm 0 h0).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₀ := by
    have heig : (hA_herm 0 h0).eigenvaluesInc ⟨0, by omega⟩ =
        hH₀.eigenvaluesInc ⟨0, by omega⟩ := by
      rw [IsHermitian.eigenvaluesInc_congr hA0_eq (hA_herm 0 h0) hH₀.map_ofReal,
        eigenvaluesInc_map_ofReal hH₀ ⟨0, by omega⟩]
    rw [heig, hA0_eq]
    exact hψ₀_eig
  have hψ₁_eig' : toEuclideanCLM (𝕜 := ℂ) (A 1) ψ₁ =
      ((hA_herm 1 h1).eigenvaluesInc ⟨0, by omega⟩ : ℂ) • ψ₁ := by
    have heig : (hA_herm 1 h1).eigenvaluesInc ⟨0, by omega⟩ =
        hH₁.eigenvaluesInc ⟨0, by omega⟩ := by
      rw [IsHermitian.eigenvaluesInc_congr hA1_eq (hA_herm 1 h1) hH₁.map_ofReal,
        eigenvaluesInc_map_ofReal hH₁ ⟨0, by omega⟩]
    rw [heig, hA1_eq]
    exact hψ₁_eig
  exact matrix_adiabatic_fidelity hn hΔ hε hτ_pos hτ hA_reg hA_herm hgap' hA0 hA1 hA2
    hψ₀_norm hψ₀_eig' hψ₁_norm hψ₁_eig'

/-- **Real-eigenvector `mulVec` form of the linear-interpolation adiabatic fidelity bound.**
Takes real unit ground-state eigenvectors `φ₀, φ₁ : n → ℝ` (`φ₀ ⬝ᵥ φ₀ = 1`, `φ₁ ⬝ᵥ φ₁ = 1`,
`H₀ *ᵥ φ₀ = λ₀(H₀) • φ₀`, `H₁ *ᵥ φ₁ = λ₀(H₁) • φ₁`) lifted to `EuclideanSpace ℂ n`. -/
theorem matrix_adiabatic_fidelity_real_linearInterp_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {H₀ H₁ : Matrix n n ℝ} (hH₀ : H₀.IsHermitian)
    (hH₁ : H₁.IsHermitian) {Δ_min τ ε : ℝ} (hΔ : 0 < Δ_min) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 576 * (‖toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal)‖ +
        ‖toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal)‖) ^ 2 / (ε * Δ_min ^ 3) ≤ τ)
    (hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ hAs : ((1 - s) • H₀ + s • H₁).IsHermitian,
      Δ_min ≤ hAs.eigenvaluesInc ⟨1, by omega⟩ - hAs.eigenvaluesInc ⟨0, by omega⟩)
    {φ₀ φ₁ : n → ℝ} (hφ₀_norm : φ₀ ⬝ᵥ φ₀ = 1)
    (hφ₀_eig : H₀ *ᵥ φ₀ = hH₀.eigenvaluesInc ⟨0, by omega⟩ • φ₀)
    (hφ₁_norm : φ₁ ⬝ᵥ φ₁ = 1)
    (hφ₁_eig : H₁ *ᵥ φ₁ = hH₁.eigenvaluesInc ⟨0, by omega⟩ • φ₁) :
    let A : ℝ → Matrix n n ℂ := fun s ↦ ((1 - s) • H₀ + s • H₁).map Complex.ofReal
    let X := linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (τ : ℂ)) • toEuclideanCLM (𝕜 := ℂ) (A s)))
    let ψ₀ : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (φ₀ j : ℂ))
    let ψ₁ : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (φ₁ j : ℂ))
    1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 :=
  matrix_adiabatic_fidelity_real_linearInterp hn hH₀ hH₁ hΔ hε hτ_pos hτ hgap
    (norm_toLp_ofReal_eq_one hφ₀_norm) (toEuclideanCLM_map_ofReal_toLp_eq hφ₀_eig)
    (norm_toLp_ofReal_eq_one hφ₁_norm) (toEuclideanCLM_map_ofReal_toLp_eq hφ₁_eig)

end RealLinearInterp

/-! ### Concrete `Fin 2` Avoided-Crossing Witnesses -/

section AvoidedCrossingWitnesses

private lemma isSymm_avoidedCrossing (δ s : ℝ) :
    (Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma avoidedCrossing_linearInterp_eq (δ s : ℝ) :
    (1 - s) • Matrix.of ![![1, δ], ![δ, -1]] + s • Matrix.of ![![-1, δ], ![δ, 1]] =
      Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma eigenvaluesInc_avoidedCrossing (δ s : ℝ)
    (hM : (Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]).IsHermitian) :
    hM.eigenvaluesInc ⟨0, by simp⟩ = -Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2) ∧
      hM.eigenvaluesInc ⟨1, by simp⟩ = Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]
  have hsymm : M.IsSymm := isSymm_avoidedCrossing δ s
  have htr : M.trace = 0 := by simp [M, trace_fin_two]
  have hdet : M.det = -((1 - 2 * s) ^ 2 + δ ^ 2) := by simp [M, det_fin_two]; ring
  have hdisc : M.trace ^ 2 - 4 * M.det = (2 * Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2)) ^ 2 := by
    rw [htr, hdet, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hmin : (isHermitian_iff_isSymm.mpr hsymm).minEigenvalue =
      -Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2) := by
    rw [minEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq (by positivity), htr]
    ring
  have hmax : (isHermitian_iff_isSymm.mpr hsymm).maxEigenvalue =
      Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2) := by
    rw [maxEigenvalue_fin_two_of_isSymm hsymm, hdisc, Real.sqrt_sq (by positivity), htr]
    ring
  have h0 : hM.eigenvaluesInc ⟨0, by simp⟩ =
      (isHermitian_iff_isSymm.mpr hsymm).minEigenvalue := by
    rw [IsHermitian.minEigenvalue_def]
  have h1 : hM.eigenvaluesInc ⟨1, by simp⟩ =
      (isHermitian_iff_isSymm.mpr hsymm).maxEigenvalue := by
    have hcongr := IsHermitian.eigenvaluesInc_congr rfl hM (isHermitian_iff_isSymm.mpr hsymm)
    rw [hcongr, IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last]
    rfl
  exact ⟨h0.trans hmin, h1.trans hmax⟩

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_avoidedCrossing_endpoint (δ s : ℝ) (hs : s = 0 ∨ s = 1) :
    ‖toEuclideanCLM (𝕜 := ℂ)
      ((Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]).map Complex.ofReal)‖ =
      Real.sqrt (1 + δ ^ 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]
  have hM : M.IsHermitian := isHermitian_iff_isSymm.mpr (isSymm_avoidedCrossing δ s)
  obtain ⟨h0, h1⟩ := eigenvaluesInc_avoidedCrossing δ s hM
  have hmin : hM.map_ofReal.minEigenvalue = -Real.sqrt (1 + δ ^ 2) := by
    rw [IsHermitian.minEigenvalue_def, eigenvaluesInc_map_ofReal hM ⟨0, by simp⟩, h0]
    rcases hs with rfl | rfl <;> norm_num
  have hmax : hM.map_ofReal.maxEigenvalue = Real.sqrt (1 + δ ^ 2) := by
    have he := eigenvaluesInc_map_ofReal hM ⟨1, by simp⟩
    have hmax_eq : hM.map_ofReal.maxEigenvalue = hM.map_ofReal.eigenvaluesInc ⟨1, by simp⟩ := by
      simpa using hM.map_ofReal.maxEigenvalue_eq_eigenvaluesInc_last
    rw [hmax_eq, he, h1]
    rcases hs with rfl | rfl <;> norm_num
  rw [l2_opNorm_toEuclideanCLM, hM.map_ofReal.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
    hmin, hmax, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), max_self]

private lemma avoidedCrossing_ground_mulVec_zero {δ : ℝ} (hδ : 0 < δ) :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, δ], ![δ, -1]]
    let w₀ : Fin 2 → ℝ := ![-δ, 1 + Real.sqrt (1 + δ ^ 2)]
    0 < w₀ ⬝ᵥ w₀ ∧
      H₀ *ᵥ w₀ = (-Real.sqrt (1 + δ ^ 2)) • w₀ := by
  dsimp only
  set r := Real.sqrt (1 + δ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + δ ^ 2 := Real.sq_sqrt (by positivity)
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, δ], ![δ, -1]]
  set w₀ : Fin 2 → ℝ := ![-δ, 1 + r]
  refine ⟨?_, ?_⟩
  · have hdot : w₀ ⬝ᵥ w₀ = δ ^ 2 + (1 + r) ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, w₀]; ring
    rw [hdot]; positivity
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H₀, w₀]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H₀, w₀]
      nlinarith [hr_sq]

private lemma avoidedCrossing_ground_mulVec_one {δ : ℝ} (hδ : 0 < δ) :
    let H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, δ], ![δ, 1]]
    let w₁ : Fin 2 → ℝ := ![1 + Real.sqrt (1 + δ ^ 2), -δ]
    0 < w₁ ⬝ᵥ w₁ ∧
      H₁ *ᵥ w₁ = (-Real.sqrt (1 + δ ^ 2)) • w₁ := by
  dsimp only
  set r := Real.sqrt (1 + δ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + δ ^ 2 := Real.sq_sqrt (by positivity)
  set H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, δ], ![δ, 1]]
  set w₁ : Fin 2 → ℝ := ![1 + r, -δ]
  refine ⟨?_, ?_⟩
  · have hdot : w₁ ⬝ᵥ w₁ = (1 + r) ^ 2 + δ ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, w₁]; ring
    rw [hdot]; positivity
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H₁, w₁]
      nlinarith [hr_sq]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H₁, w₁]; ring

/-- **Non-vacuity avoided-crossing `Fin 2` witness.** For any `δ > 0`, `ε > 0`, and
`τ ≥ 288 * (1 + δ ^ 2) / (ε * δ ^ 3)`, the `2 × 2` avoided-crossing Hamiltonian
`H(s) = !![1 - 2 * s, δ; δ, 2 * s - 1]` has uniform spectral gap `2 * δ > 0` on `[0, 1]`
and satisfies the ground-state adiabatic fidelity bound `1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2`. -/
theorem avoidedCrossing_adiabatic_fidelity_witness_fin_two {δ ε τ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hτ_pos : 0 < τ)
    (hτ : 288 * (1 + δ ^ 2) / (ε * δ ^ 3) ≤ τ) :
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
      Matrix.of ![![1 - 2 * s, δ], ![δ, 2 * s - 1]]
    let X := linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (τ : ℂ)) • toEuclideanCLM (𝕜 := ℂ) ((H s).map Complex.ofReal)))
    ∃ (hH₀ : (H 0).IsHermitian) (hH₁ : (H 1).IsHermitian)
      (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin 2)),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ hAs : (H s).IsHermitian,
        2 * δ ≤ hAs.eigenvaluesInc ⟨1, by simp⟩ - hAs.eigenvaluesInc ⟨0, by simp⟩) ∧
      ‖ψ₀‖ = 1 ∧
      toEuclideanCLM (𝕜 := ℂ) ((H 0).map Complex.ofReal) ψ₀ =
        (hH₀.eigenvaluesInc ⟨0, by simp⟩ : ℂ) • ψ₀ ∧
      ‖ψ₁‖ = 1 ∧
      toEuclideanCLM (𝕜 := ℂ) ((H 1).map Complex.ofReal) ψ₁ =
        (hH₁.eigenvaluesInc ⟨0, by simp⟩ : ℂ) • ψ₁ ∧
      1 - ε ^ 2 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  intro H X
  set H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, δ], ![δ, -1]]
  set H₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, δ], ![δ, 1]]
  have hH0_eq : H 0 = H₀ := by ext i j; fin_cases i <;> fin_cases j <;> simp [H, H₀]
  have hH1_eq : H 1 = H₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, H₁] <;> norm_num
  have hH₀ : H₀.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
  have hH₁ : H₁.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H₁]
  have hH₀' : (H 0).IsHermitian := hH0_eq ▸ hH₀
  have hH₁' : (H 1).IsHermitian := hH1_eq ▸ hH₁
  have hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ hAs : (H s).IsHermitian,
      2 * δ ≤ hAs.eigenvaluesInc ⟨1, by simp⟩ - hAs.eigenvaluesInc ⟨0, by simp⟩ := by
    intro s _ hAs
    obtain ⟨he0, he1⟩ := eigenvaluesInc_avoidedCrossing δ s hAs
    rw [he0, he1]
    have hle : δ ^ 2 ≤ (1 - 2 * s) ^ 2 + δ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
    have hsqrt : δ ≤ Real.sqrt ((1 - 2 * s) ^ 2 + δ ^ 2) := by
      simpa only [Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt hle
    linarith
  have hgap_lin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ hAs : ((1 - s) • H₀ + s • H₁).IsHermitian,
      2 * δ ≤ hAs.eigenvaluesInc ⟨1, by simp⟩ - hAs.eigenvaluesInc ⟨0, by simp⟩ := by
    intro s hs hAs
    have hlin := avoidedCrossing_linearInterp_eq δ s
    have hAs' : (H s).IsHermitian := by dsimp only [H]; rw [← hlin]; exact hAs
    have hcongr := IsHermitian.eigenvaluesInc_congr hlin hAs hAs'
    rw [congrFun hcongr ⟨1, by simp⟩, congrFun hcongr ⟨0, by simp⟩]
    exact hgap s hs hAs'
  have hnorm0 : ‖toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal)‖ = Real.sqrt (1 + δ ^ 2) := by
    have h0' : H₀ = Matrix.of ![![1 - 2 * (0 : ℝ), δ], ![δ, 2 * (0 : ℝ) - 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₀]
    rw [h0']
    exact opNorm_avoidedCrossing_endpoint δ 0 (Or.inl rfl)
  have hnorm1 : ‖toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal)‖ = Real.sqrt (1 + δ ^ 2) := by
    have h1' : H₁ = Matrix.of ![![1 - 2 * (1 : ℝ), δ], ![δ, 2 * (1 : ℝ) - 1]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H₁] <;> norm_num
    rw [h1']
    exact opNorm_avoidedCrossing_endpoint δ 1 (Or.inr rfl)
  have hτ' : 576 * (‖toEuclideanCLM (𝕜 := ℂ) (H₀.map Complex.ofReal)‖ +
      ‖toEuclideanCLM (𝕜 := ℂ) (H₁.map Complex.ofReal)‖) ^ 2 / (ε * (2 * δ) ^ 3) ≤ τ := by
    rw [hnorm0, hnorm1]
    have hsq : (Real.sqrt (1 + δ ^ 2) + Real.sqrt (1 + δ ^ 2)) ^ 2 = 4 * (1 + δ ^ 2) := by
      have h : Real.sqrt (1 + δ ^ 2) + Real.sqrt (1 + δ ^ 2) = 2 * Real.sqrt (1 + δ ^ 2) := by
        ring
      rw [h, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    have hnum : 576 * (4 * (1 + δ ^ 2)) / (ε * (2 * δ) ^ 3) =
        288 * (1 + δ ^ 2) / (ε * δ ^ 3) := by ring
    linarith
  obtain ⟨hw0_pos, hw0_eig⟩ := avoidedCrossing_ground_mulVec_zero hδ
  obtain ⟨hw1_pos, hw1_eig⟩ := avoidedCrossing_ground_mulVec_one hδ
  let w₀ : Fin 2 → ℝ := ![-δ, 1 + Real.sqrt (1 + δ ^ 2)]
  let w₁ : Fin 2 → ℝ := ![1 + Real.sqrt (1 + δ ^ 2), -δ]
  let φ₀ : Fin 2 → ℝ := (Real.sqrt (w₀ ⬝ᵥ w₀))⁻¹ • w₀
  let φ₁ : Fin 2 → ℝ := (Real.sqrt (w₁ ⬝ᵥ w₁))⁻¹ • w₁
  have hφ₀_norm : φ₀ ⬝ᵥ φ₀ = 1 := by
    dsimp only [φ₀]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two, inv_pow, Real.sq_sqrt hw0_pos.le, inv_mul_cancel₀ hw0_pos.ne']
  have hφ₁_norm : φ₁ ⬝ᵥ φ₁ = 1 := by
    dsimp only [φ₁]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two, inv_pow, Real.sq_sqrt hw1_pos.le, inv_mul_cancel₀ hw1_pos.ne']
  have hlam₀ : hH₀.eigenvaluesInc ⟨0, by simp⟩ = -Real.sqrt (1 + δ ^ 2) := by
    have he := (eigenvaluesInc_avoidedCrossing δ 0 hH₀').1
    rw [congrFun (IsHermitian.eigenvaluesInc_congr hH0_eq hH₀' hH₀) ⟨0, by simp⟩] at he
    simpa using he
  have hlam₁ : hH₁.eigenvaluesInc ⟨0, by simp⟩ = -Real.sqrt (1 + δ ^ 2) := by
    have he := (eigenvaluesInc_avoidedCrossing δ 1 hH₁').1
    rw [congrFun (IsHermitian.eigenvaluesInc_congr hH1_eq hH₁' hH₁) ⟨0, by simp⟩] at he
    rw [he]
    norm_num
  have hφ₀_eig : H₀ *ᵥ φ₀ = hH₀.eigenvaluesInc ⟨0, by simp⟩ • φ₀ := by
    dsimp only [φ₀]
    rw [mulVec_smul, hw0_eig, hlam₀, smul_comm]
  have hφ₁_eig : H₁ *ᵥ φ₁ = hH₁.eigenvaluesInc ⟨0, by simp⟩ • φ₁ := by
    dsimp only [φ₁]
    rw [mulVec_smul, hw1_eig, hlam₁, smul_comm]
  let ψ₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun j ↦ (φ₀ j : ℂ))
  let ψ₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun j ↦ (φ₁ j : ℂ))
  have hfid := matrix_adiabatic_fidelity_real_linearInterp_mulVec (n := Fin 2)
    (by simp) hH₀ hH₁ (by positivity) hε hτ_pos hτ' hgap_lin hφ₀_norm hφ₀_eig
    hφ₁_norm hφ₁_eig
  dsimp only at hfid
  have hX_eq : linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (τ : ℂ)) • toEuclideanCLM (𝕜 := ℂ)
        (((1 - s) • H₀ + s • H₁).map Complex.ofReal))) = X := by
    congr 2; funext s; rw [avoidedCrossing_linearInterp_eq δ s]
  rw [hX_eq] at hfid
  refine ⟨hH₀', hH₁', ψ₀, ψ₁, hgap, norm_toLp_ofReal_eq_one hφ₀_norm, ?_,
    norm_toLp_ofReal_eq_one hφ₁_norm, ?_, hfid⟩
  · have h1 := toEuclideanCLM_map_ofReal_toLp_eq hφ₀_eig
    have heig0 : hH₀.eigenvaluesInc ⟨0, by simp⟩ = hH₀'.eigenvaluesInc ⟨0, by simp⟩ :=
      congrFun (IsHermitian.eigenvaluesInc_congr hH0_eq.symm hH₀ hH₀') ⟨0, by simp⟩
    rw [heig0] at h1
    conv_lhs => rw [hH0_eq]
    exact h1
  · have h1 := toEuclideanCLM_map_ofReal_toLp_eq hφ₁_eig
    have heig1 : hH₁.eigenvaluesInc ⟨0, by simp⟩ = hH₁'.eigenvaluesInc ⟨0, by simp⟩ :=
      congrFun (IsHermitian.eigenvaluesInc_congr hH1_eq.symm hH₁ hH₁') ⟨0, by simp⟩
    rw [heig1] at h1
    conv_lhs => rw [hH1_eq]
    exact h1

/-- **Concrete numerical `Fin 2` avoided-crossing fidelity witness** at `δ = 1`, `ε = 1 / 2`,
and `τ = 1152`, proving `3 / 4 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2`. -/
theorem avoidedCrossing_delta_one_adiabatic_fidelity_witness_fin_two :
    let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
      Matrix.of ![![1 - 2 * s, 1], ![1, 2 * s - 1]]
    let X := linearPropagator (extendIcc 0 1 zero_le_one
      (fun s ↦ (-Complex.I * (1152 : ℂ)) • toEuclideanCLM (𝕜 := ℂ) ((H s).map Complex.ofReal)))
    ∃ (hH₀ : (H 0).IsHermitian) (hH₁ : (H 1).IsHermitian)
      (ψ₀ ψ₁ : EuclideanSpace ℂ (Fin 2)),
      ‖ψ₀‖ = 1 ∧
      toEuclideanCLM (𝕜 := ℂ) ((H 0).map Complex.ofReal) ψ₀ =
        (hH₀.eigenvaluesInc ⟨0, by simp⟩ : ℂ) • ψ₀ ∧
      ‖ψ₁‖ = 1 ∧
      toEuclideanCLM (𝕜 := ℂ) ((H 1).map Complex.ofReal) ψ₁ =
        (hH₁.eigenvaluesInc ⟨0, by simp⟩ : ℂ) • ψ₁ ∧
      (3 : ℝ) / 4 ≤ ‖⟪ψ₁, X 1 0 ψ₀⟫_ℂ‖ ^ 2 := by
  obtain ⟨hH₀, hH₁, ψ₀, ψ₁, _, h0_norm, h0_eig, h1_norm, h1_eig, hfid⟩ :=
    avoidedCrossing_adiabatic_fidelity_witness_fin_two (δ := 1) (ε := 1 / 2) (τ := 1152)
      one_pos (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hfid ⊢
  simp only [Complex.ofReal_ofNat] at hfid
  refine ⟨hH₀, hH₁, ψ₀, ψ₁, h0_norm, h0_eig, h1_norm, h1_eig, ?_⟩
  linarith

end AvoidedCrossingWitnesses

end Matrix
