/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.RealJordanBlocks
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Real Jordan Canonical Form for Purely Imaginary Spectrum

This module establishes the existence of an invertible real change of basis putting any real
matrix with purely imaginary complex spectrum into real Jordan canonical form, together with
the invariant-subspace eigenvector dichotomy for purely imaginary real Jordan matrices.

## Main declarations

* `Matrix.exists_realJordanForm_of_hasImaginarySpectrum`: existence of an invertible real change
  of basis putting a real matrix with purely imaginary complex spectrum into real Jordan form.
* `Matrix.exists_invSubmodule_eigenvector_of_realJordan`: dichotomy for nonzero invariant
  subspaces of a matrix in purely imaginary real Jordan form.

## Source correspondence

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  Theorem 3.4.5 (Real Jordan Canonical Form, purely imaginary spectrum case).
-/

public section

open scoped Matrix

namespace Matrix

open PaperLib.Matrix (realComplexJordanBlock)

section RealJordanExistence

private def embedRealVec {N : ℕ} : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' _ _ := funext fun _ ↦ Complex.ofReal_add _ _
  map_smul' _ _ := funext fun _ ↦ Complex.ofReal_mul _ _

private lemma embedRealVec_injective {N : ℕ} : Function.Injective (@embedRealVec N) :=
  fun _ _ huv ↦ funext fun i ↦ Complex.ofReal_inj.mp (congr_fun huv i)

private def realPartVec {N : ℕ} : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun z i := (z i).re
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ ↦ Complex.re_ofReal_mul _ _

private def imagPartVec {N : ℕ} : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun z i := (z i).im
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ ↦ Complex.im_ofReal_mul _ _

private def conjVec {N : ℕ} : (Fin N → ℂ) →ₗ[ℝ] (Fin N → ℂ) where
  toFun z i := star (z i)
  map_add' _ _ := funext fun _ ↦ star_add _ _
  map_smul' _ _ := funext fun _ ↦ by simp [Complex.conj_ofReal]

private lemma conjVec_conjVec {N : ℕ} (z : Fin N → ℂ) : conjVec (conjVec z) = z :=
  funext fun i ↦ star_star (z i)

private lemma embedRealVec_re_add_I_smul_im {N : ℕ} (z : Fin N → ℂ) :
    embedRealVec (realPartVec z) + Complex.I • embedRealVec (imagPartVec z) = z := by
  ext i; simp [embedRealVec, realPartVec, imagPartVec, mul_comm Complex.I, Complex.re_add_im]

private lemma embedRealVec_realPartVec_eq {N : ℕ} (z : Fin N → ℂ) :
    embedRealVec (realPartVec z) = (2⁻¹ : ℂ) • (z + conjVec z) := by
  ext i; apply Complex.ext <;> simp [embedRealVec, realPartVec, conjVec]; ring

private lemma embedRealVec_imagPartVec_eq {N : ℕ} (z : Fin N → ℂ) :
    embedRealVec (imagPartVec z) = ((2⁻¹ : ℂ) * (-Complex.I)) • (z - conjVec z) := by
  ext i; apply Complex.ext <;> simp [embedRealVec, imagPartVec, conjVec]; ring

private lemma embedRealVec_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    (M.map (algebraMap ℝ ℂ)) *ᵥ embedRealVec v = embedRealVec (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, embedRealVec]

private lemma conjVec_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℂ) :
    (M.map (algebraMap ℝ ℂ)) *ᵥ conjVec z = conjVec ((M.map (algebraMap ℝ ℂ)) *ᵥ z) := by
  ext i; simp [Matrix.mulVec, dotProduct, conjVec, Complex.conj_ofReal]

private noncomputable def complexEnd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Module.End ℂ (Fin N → ℂ) := (M.map (algebraMap ℝ ℂ)).toLin'

private noncomputable def genImagSpace {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y : ℝ) :
    Submodule ℂ (Fin N → ℂ) := (complexEnd M).maxGenEigenspace ((y : ℂ) * Complex.I)

private lemma conjVec_mem_genImagSpace {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {y : ℝ}
    {z : Fin N → ℂ} (hz : z ∈ genImagSpace M y) : conjVec z ∈ genImagSpace M (-y) := by
  rw [genImagSpace, Module.End.mem_maxGenEigenspace] at hz ⊢
  obtain ⟨k, hk⟩ := hz; refine ⟨k, ?_⟩
  have hcomm : ∀ (m : ℕ) (w : Fin N → ℂ),
      (((complexEnd M - (((-y : ℝ) : ℂ) * Complex.I) • 1) ^ m) (conjVec w)) =
        conjVec (((complexEnd M - ((y : ℂ) * Complex.I) • 1) ^ m) w) := by
    intro m; induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      set u := ((complexEnd M - ((y : ℂ) * Complex.I) • 1) ^ m) w; ext i
      have hmv := congr_fun (conjVec_mulVec M u) i
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, complexEnd,
        Matrix.toLin'_apply, conjVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_neg, map_sub] at hmv ⊢
      rw [hmv]; simp [Complex.conj_ofReal]
  rw [hcomm, hk, map_zero]

private lemma iSupIndep_genImagSpace {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    iSupIndep (genImagSpace M) :=
  (Module.End.independent_maxGenEigenspace (complexEnd M)).comp
    fun _ _ h ↦ by simpa using congr_arg Complex.im h

private lemma iSupIndep_sum_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {S : Finset ℝ}
    {f : ℝ → (Fin N → ℂ)} (hf : ∀ y ∈ S, f y ∈ genImagSpace M y)
    (hsum : ∑ y ∈ S, f y = 0) : ∀ y ∈ S, f y = 0 := by
  classical
  intro y hy
  have herase : f y = - ∑ x ∈ S.erase y, f x := by
    have := Finset.add_sum_erase S f hy; rw [hsum] at this; exact eq_neg_of_add_eq_zero_left this
  have hmem_sup : f y ∈ ⨆ (x : ℝ) (_ : x ≠ y), genImagSpace M x := by
    rw [herase]; refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx ↦ ?_)
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hne (hf x hxS))
  exact Submodule.disjoint_def.mp (iSupIndep_genImagSpace M y) _ (hf y hy) hmem_sup

private lemma hasEigenvalue_of_maxGenEigenspace_ne_bot {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : Module.End K V} {μ : K} (hne : f.maxGenEigenspace μ ≠ ⊥) :
    f.HasEigenvalue μ := by
  classical
  rw [Submodule.ne_bot_iff] at hne; obtain ⟨v, hv_mem, hv_ne⟩ := hne
  rw [Module.End.mem_maxGenEigenspace] at hv_mem; generalize hk_def : Nat.find hv_mem = k₀
  have hk₀ : ((f - μ • 1) ^ k₀) v = 0 := hk_def ▸ Nat.find_spec hv_mem
  cases k₀ with
  | zero => exact False.elim (hv_ne (by simpa using hk₀))
  | succ m =>
    refine Module.End.hasEigenvalue_of_hasEigenvector
      ⟨?_, Nat.find_min hv_mem (show m < Nat.find hv_mem by rw [hk_def]; omega)⟩
    rw [Module.End.mem_eigenspace_iff]
    have hstep : (f - μ • 1) (((f - μ • 1) ^ m) v) = 0 := by
      rw [← mul_apply_eq_comp, ← pow_succ']; exact hk₀
    simpa [sub_eq_zero] using hstep

private lemma iSup_genImagSpace_eq_top {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re = 0) :
    (⨆ y : ℝ, genImagSpace M y) = ⊤ := by
  rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top (complexEnd M)]
  refine iSup_le fun μ ↦ ?_
  by_cases hbot : (complexEnd M).maxGenEigenspace μ = ⊥
  · rw [hbot]; exact bot_le
  · have hmem_spec : μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
      rw [← Matrix.spectrum_toLin']
      exact (hasEigenvalue_of_maxGenEigenspace_ne_bot hbot).mem_spectrum
    have hμ_eq : μ = (μ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hspec μ hmem_spec]
    exact (show (complexEnd M).maxGenEigenspace μ ≤ genImagSpace M μ.im by
      rw [genImagSpace, ← hμ_eq]).trans (le_iSup (genImagSpace M) μ.im)

private noncomputable def zeroRealSpace {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Submodule ℝ (Fin N → ℝ) := ((genImagSpace M 0).restrictScalars ℝ).comap embedRealVec

private lemma mapsTo_zeroRealSpace {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Set.MapsTo M.toLin' (zeroRealSpace M) (zeroRealSpace M) := by
  intro v hv; simp only [SetLike.mem_coe, zeroRealSpace, Submodule.mem_comap,
    Submodule.restrictScalars_mem, Matrix.toLin'_apply] at hv ⊢
  rw [← embedRealVec_mulVec]
  have hmaps := Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (complexEnd M)) 0
  simpa [genImagSpace, complexEnd] using hmaps (by simpa [genImagSpace] using hv)

private noncomputable def zeroRealEnd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    Module.End ℝ (zeroRealSpace M) := M.toLin'.restrict (mapsTo_zeroRealSpace M)

private lemma isNilpotent_zeroRealEnd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    IsNilpotent (zeroRealEnd M) := by
  have hmaps : Set.MapsTo (complexEnd M - algebraMap ℂ (Module.End ℂ (Fin N → ℂ)) 0)
      ((complexEnd M).maxGenEigenspace 0) ((complexEnd M).maxGenEigenspace 0) := by
    simpa using Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl (complexEnd M)) 0
  obtain ⟨k, hk⟩ := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap
    (complexEnd M) 0 hmaps
  refine ⟨k, LinearMap.ext fun ⟨v, hv⟩ ↦ Subtype.ext (embedRealVec_injective ?_)⟩
  have hcomm : ∀ (d : ℕ) (w : zeroRealSpace M),
      embedRealVec ((zeroRealEnd M ^ d) w : Fin N → ℝ) =
        (((complexEnd M - algebraMap ℂ (Module.End ℂ (Fin N → ℂ)) 0).restrict hmaps ^ d)
          ⟨embedRealVec w.1, by simpa [zeroRealSpace, genImagSpace] using w.2⟩ : Fin N → ℂ) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change embedRealVec (M *ᵥ ((zeroRealEnd M ^ d) w : Fin N → ℝ)) =
        (complexEnd M - algebraMap ℂ (Module.End ℂ (Fin N → ℂ)) 0)
          ((((complexEnd M - algebraMap ℂ (Module.End ℂ (Fin N → ℂ)) 0).restrict hmaps ^ d)
            ⟨embedRealVec w.1, _⟩ : Fin N → ℂ))
      rw [← ih w, ← embedRealVec_mulVec]; ext i; simp [complexEnd, Matrix.toLin'_apply]
  rw [LinearMap.zero_apply, ZeroMemClass.coe_zero, map_zero, hcomm k ⟨v, hv⟩, hk]; rfl

private lemma realPart_imagPart_mem_zeroRealSpace {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {z : Fin N → ℂ} (hz : z ∈ genImagSpace M 0) :
    realPartVec z ∈ zeroRealSpace M ∧ imagPartVec z ∈ zeroRealSpace M := by
  have hconj : conjVec z ∈ genImagSpace M 0 := by simpa using conjVec_mem_genImagSpace hz
  simp only [zeroRealSpace, Submodule.mem_comap, Submodule.restrictScalars_mem,
    embedRealVec_realPartVec_eq, embedRealVec_imagPartVec_eq]
  exact ⟨(genImagSpace M 0).smul_mem _ ((genImagSpace M 0).add_mem hz hconj),
    (genImagSpace M 0).smul_mem _ ((genImagSpace M 0).sub_mem hz hconj)⟩

private lemma genImagSpace_ne_bot_mem_roots {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} {y : ℝ}
    (hy : genImagSpace M y ≠ ⊥) :
    y ∈ ((M.map (algebraMap ℝ ℂ)).charpoly.roots.toFinset.image Complex.im) := by
  rw [Finset.mem_image]; refine ⟨(y : ℂ) * Complex.I, ?_, by simp⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.spectrum_toLin']
  exact (hasEigenvalue_of_maxGenEigenspace_ne_bot hy).mem_spectrum

private lemma mapsTo_imagShift {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y : ℝ) :
    Set.MapsTo (complexEnd M - ((y : ℂ) * Complex.I) • (1 : Module.End ℂ (Fin N → ℂ)))
      (genImagSpace M y) (genImagSpace M y) := by
  intro z hz; rw [SetLike.mem_coe, genImagSpace, Module.End.mem_maxGenEigenspace] at hz ⊢
  obtain ⟨k, hk⟩ := hz
  exact ⟨k, by rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hk, map_zero]⟩

private noncomputable def imagShiftEnd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y : ℝ) :
    Module.End ℂ (genImagSpace M y) :=
  (complexEnd M - ((y : ℂ) * Complex.I) • (1 : Module.End ℂ (Fin N → ℂ))).restrict
    (mapsTo_imagShift M y)

private lemma isNilpotent_imagShiftEnd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (y : ℝ) :
    IsNilpotent (imagShiftEnd M y) := by
  have hmaps' : Set.MapsTo (complexEnd M - algebraMap ℂ (Module.End ℂ (Fin N → ℂ))
      ((y : ℂ) * Complex.I)) (genImagSpace M y) (genImagSpace M y) := by
    simpa [Algebra.algebraMap_eq_smul_one] using mapsTo_imagShift M y
  exact Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap (complexEnd M)
    ((y : ℂ) * Complex.I) hmaps'

private lemma exists_reversed_jordanChainBasis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {f : Module.End K V} (hf : IsNilpotent f) :
    ∃ (q : ℕ) (len : Fin q → ℕ) (b : Module.Basis (Σ k : Fin q, Fin (len k)) K V),
      (∀ k, 0 < len k) ∧ ∀ (k : Fin q) (r : Fin (len k)),
        f (b ⟨k, r⟩) = if hr : 0 < r.1 then b ⟨k, ⟨r.1 - 1, by omega⟩⟩ else 0 := by
  classical
  obtain ⟨ι, hfin, ⟨c⟩⟩ := Module.End.exists_jordanChainBasis hf
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let len : Fin (Fintype.card ι) → ℕ := fun k ↦ c.len (e₀ k)
  let σ : (Σ k : Fin (Fintype.card ι), Fin (len k)) ≃ (Σ i : ι, Fin (c.len i)) :=
    Equiv.sigmaCongr e₀ fun k ↦ Fin.revPerm
  refine ⟨Fintype.card ι, len, c.basis.reindex σ.symm, fun k ↦ c.len_pos (e₀ k), ?_⟩
  intro k r; rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  change f (c.basis ⟨e₀ k, r.rev⟩) = _; rw [c.apply_basis]
  by_cases hr : 0 < r.1
  · have hlt : (r.rev : ℕ) + 1 < c.len (e₀ k) := by
      have := r.2; simp only [Fin.val_rev, len] at *; omega
    simp only [hlt, hr, ↓reduceDIte, Module.Basis.reindex_apply, Equiv.symm_symm]
    congr 2; ext; have hrev := Fin.val_rev r
    have hrev' := Fin.val_rev (⟨r.1 - 1, by omega⟩ : Fin (len k))
    change (r.rev : ℕ) + 1 = len k - (↑(⟨r.1 - 1, by omega⟩ : Fin (len k)) + 1)
    dsimp at hrev' ⊢; omega
  · have hnot : ¬ ((r.rev : ℕ) + 1 < c.len (e₀ k)) := by
      have := r.2; simp only [Fin.val_rev, len] at *; omega
    simp only [hnot, hr, ↓reduceDIte]

private def realChainVec {N m : ℕ} (z : Fin m → (Fin N → ℂ)) (r : Fin (2 * m)) : Fin N → ℝ :=
  if r.1 % 2 = 0 then imagPartVec (z ⟨r.1 / 2, by omega⟩) else realPartVec (z ⟨r.1 / 2, by omega⟩)

private lemma mulVec_realChainVec {N m : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (b : ℝ)
    {z : Fin m → (Fin N → ℂ)}
    (hz : ∀ s : Fin m, (M.map (algebraMap ℝ ℂ)) *ᵥ z s =
      ((b : ℂ) * Complex.I) • z s + if hs : 0 < s.1 then z ⟨s.1 - 1, by omega⟩ else 0)
    (r : Fin (2 * m)) :
    M *ᵥ realChainVec z r =
      ∑ r' : Fin (2 * m), realComplexJordanBlock m 0 b r' r • realChainVec z r' := by
  let s : Fin m := ⟨r.1 / 2, by omega⟩
  have hre_z : M *ᵥ realPartVec (z s) = (-b) • imagPartVec (z s) +
      if hs : 0 < s.1 then realPartVec (z ⟨s.1 - 1, by omega⟩) else 0 := by
    ext i; have hi := congr_arg Complex.re (congr_fun (hz s) i)
    have hmv : (((M.map (algebraMap ℝ ℂ)) *ᵥ z s) i).re = (M *ᵥ realPartVec (z s)) i := by
      simp [Matrix.mulVec, dotProduct, realPartVec]
    rw [hmv] at hi; by_cases hs : 0 < s.1 <;>
      (simp only [hs, ↓reduceDIte, add_zero] at hi ⊢; simp [realPartVec, imagPartVec] at hi ⊢
       linarith)
  have him_z : M *ᵥ imagPartVec (z s) = b • realPartVec (z s) +
      if hs : 0 < s.1 then imagPartVec (z ⟨s.1 - 1, by omega⟩) else 0 := by
    ext i; have hi := congr_arg Complex.im (congr_fun (hz s) i)
    have hmv : (((M.map (algebraMap ℝ ℂ)) *ᵥ z s) i).im = (M *ᵥ imagPartVec (z s)) i := by
      simp [Matrix.mulVec, dotProduct, imagPartVec]
    rw [hmv] at hi; by_cases hs : 0 < s.1 <;>
      (simp only [hs, ↓reduceDIte, add_zero] at hi ⊢; simp [realPartVec, imagPartVec] at hi ⊢
       linarith)
  let rOpp : Fin (2 * m) := ⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩
  have hrOpp : rOpp.1 / 2 = r.1 / 2 ∧ rOpp.1 % 2 = 1 - r.1 % 2 :=
    ⟨by dsimp [rOpp]; omega, by dsimp [rOpp]; omega⟩
  by_cases hs0 : r.1 / 2 = 0
  · have hnot : ¬ (0 < s.1) := by dsimp [s]; omega
    rw [Finset.sum_eq_single rOpp]
    · simp only [realComplexJordanBlock_apply_block, realChainVec, hrOpp.1, hrOpp.2, ↓reduceIte]
      by_cases hpar : r.1 % 2 = 0
      · simp only [hpar, Nat.sub_zero, one_ne_zero, ↓reduceIte]; rw [him_z]
        simp only [hnot, ↓reduceDIte, add_zero]; rfl
      · have hmod1 : r.1 % 2 = 1 := by omega
        simp only [hmod1, Nat.sub_self, one_ne_zero, ↓reduceIte]; rw [hre_z]
        simp only [hnot, ↓reduceDIte, add_zero]; rfl
    · intro r' _ hr'; simp only [realComplexJordanBlock_apply_block]
      split_ifs <;> first | (simp; done) | (exfalso; apply hr'; ext; dsimp [rOpp]; omega)
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hs_pos : 0 < r.1 / 2 := Nat.pos_of_ne_zero hs0
    let rPrev : Fin (2 * m) := ⟨2 * (r.1 / 2 - 1) + r.1 % 2, by omega⟩
    have hrPrev_ne : rPrev ≠ rOpp := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [rPrev, rOpp] at this; omega
    have hrP_half : rPrev.1 / 2 = r.1 / 2 - 1 := by dsimp [rPrev]; omega
    have hrP_mod : rPrev.1 % 2 = r.1 % 2 := by dsimp [rPrev]; omega
    have hrP_s : (⟨rPrev.1 / 2, by omega⟩ : Fin m) = ⟨r.1 / 2 - 1, by omega⟩ := Fin.ext hrP_half
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rOpp), Finset.sum_eq_single rPrev]
    · simp only [realComplexJordanBlock_apply_block, realChainVec, hrOpp.1, hrOpp.2,
        show rPrev.1 / 2 + 1 = r.1 / 2 by omega, show ¬ (rPrev.1 / 2 = r.1 / 2) by omega,
        hrP_mod, hrP_s, and_self, ↓reduceIte, one_smul]
      by_cases hpar : r.1 % 2 = 0
      · simp only [hpar, Nat.sub_zero, one_ne_zero, ↓reduceIte]; rw [him_z]
        simp only [show 0 < s.1 from hs_pos, ↓reduceDIte]; rfl
      · have hmod1 : r.1 % 2 = 1 := by omega
        simp only [hmod1, Nat.sub_self, one_ne_zero, ↓reduceIte]; rw [hre_z]
        simp only [show 0 < s.1 from hs_pos, ↓reduceDIte]; rfl
    · intro r' hr'_mem hr'_ne; rw [Finset.mem_erase] at hr'_mem
      simp only [realComplexJordanBlock_apply_block]
      split_ifs <;> first | (simp; done) | (exfalso; apply hr'_ne; ext; dsimp [rPrev]; omega)
    · intro hmem; exact False.elim (hmem (Finset.mem_erase.mpr ⟨hrPrev_ne, Finset.mem_univ _⟩))

private noncomputable def realJordanVec {N q rFreq : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin q → ℕ} (b₀ : Module.Basis (Σ k : Fin q, Fin (n k)) ℝ (zeroRealSpace M))
    {yOf : Fin rFreq → ℝ} {d : Fin rFreq → ℕ} {lenℂ : ∀ t : Fin rFreq, Fin (d t) → ℕ}
    (bℂ : ∀ t : Fin rFreq, Module.Basis (Σ j : Fin (d t), Fin (lenℂ t j)) ℂ
      (genImagSpace M (yOf t))) :
    (Σ k : Fin q, Fin (n k)) ⊕ (Σ t : Fin rFreq, Σ j : Fin (d t), Fin (2 * lenℂ t j)) →
      (Fin N → ℝ)
  | Sum.inl x => (b₀ x : Fin N → ℝ)
  | Sum.inr ⟨t, j, r⟩ => realChainVec (fun s ↦ (bℂ t ⟨j, s⟩ : Fin N → ℂ)) r

private def pairEquivFinTwoMul (m : ℕ) : Fin 2 × Fin m ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.2.1 + p.1.1, by omega⟩
  invFun i := (⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩, ⟨i.1 / 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

private lemma linearIndependent_realJordanVec {N q rFreq : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {n : Fin q → ℕ} (b₀ : Module.Basis (Σ k : Fin q, Fin (n k)) ℝ (zeroRealSpace M))
    {yOf : Fin rFreq → ℝ} (hyOf_pos : ∀ t, 0 < yOf t) (hyOf_mono : StrictMono yOf)
    {d : Fin rFreq → ℕ} {lenℂ : ∀ t : Fin rFreq, Fin (d t) → ℕ}
    (bℂ : ∀ t : Fin rFreq, Module.Basis (Σ j : Fin (d t), Fin (lenℂ t j)) ℂ
      (genImagSpace M (yOf t))) :
    LinearIndependent ℝ (realJordanVec b₀ bℂ) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro α hsum
  have hsumℂ : ∑ idx, (α idx : ℂ) • embedRealVec (realJordanVec b₀ bℂ idx) = 0 := by
    have h1 := congr_arg embedRealVec hsum; rw [map_sum, map_zero] at h1
    convert h1 using 2 with idx; ext; simp [embedRealVec, Complex.real_smul]
  rw [Fintype.sum_sum_type] at hsumℂ
  let zeroComp : Fin N → ℂ :=
    ∑ x : Σ k : Fin q, Fin (n k), (α (Sum.inl x) : ℂ) • embedRealVec (b₀ x : Fin N → ℝ)
  let posComp : Fin rFreq → (Fin N → ℂ) := fun t ↦ ∑ j : Fin (d t), ∑ s : Fin (lenℂ t j),
    (((α (Sum.inr ⟨t, j, ⟨2 * s.1 + 1, by omega⟩⟩) : ℂ) -
      (α (Sum.inr ⟨t, j, ⟨2 * s.1, by omega⟩⟩) : ℂ) * Complex.I) * (2⁻¹ : ℂ)) •
      (bℂ t ⟨j, s⟩ : Fin N → ℂ)
  let negComp : Fin rFreq → (Fin N → ℂ) := fun t ↦ conjVec (posComp t)
  have hzero_mem : zeroComp ∈ genImagSpace M 0 :=
    Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (b₀ x).2
  have hpos_mem : ∀ t, posComp t ∈ genImagSpace M (yOf t) := fun t ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (bℂ t ⟨j, s⟩).2
  have hneg_mem : ∀ t, negComp t ∈ genImagSpace M (-yOf t) :=
    fun t ↦ conjVec_mem_genImagSpace (hpos_mem t)
  have hdecomp : zeroComp + ∑ t : Fin rFreq, posComp t + ∑ t : Fin rFreq, negComp t = 0 := by
    have hrhs : (∑ x : Σ t : Fin rFreq, Σ j : Fin (d t), Fin (2 * lenℂ t j),
        (α (Sum.inr x) : ℂ) • embedRealVec (realJordanVec b₀ bℂ (Sum.inr x))) =
        ∑ t : Fin rFreq, posComp t + ∑ t : Fin rFreq, negComp t := by
      rw [← Finset.sum_add_distrib, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_sigma (f := fun p : Σ j : Fin (d t), Fin (2 * lenℂ t j) ↦
        (α (Sum.inr ⟨t, p⟩) : ℂ) • embedRealVec (realJordanVec b₀ bℂ (Sum.inr ⟨t, p⟩)))]
      dsimp [posComp, negComp]; rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpair : (∑ r : Fin (2 * lenℂ t j),
          α (Sum.inr ⟨t, j, r⟩) • embedRealVec (realJordanVec b₀ bℂ (Sum.inr ⟨t, j, r⟩))) =
          ∑ s : Fin (lenℂ t j),
            (α (Sum.inr ⟨t, j, ⟨2 * s.1, by omega⟩⟩) •
              embedRealVec (realJordanVec b₀ bℂ (Sum.inr ⟨t, j, ⟨2 * s.1, by omega⟩⟩)) +
             α (Sum.inr ⟨t, j, ⟨2 * s.1 + 1, by omega⟩⟩) •
              embedRealVec (realJordanVec b₀ bℂ (Sum.inr ⟨t, j, ⟨2 * s.1 + 1, by omega⟩⟩))) := by
        rw [← Equiv.sum_comp (pairEquivFinTwoMul (lenℂ t j)), Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [Fin.sum_univ_two]; rfl
      rw [hpair, map_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      have heven : realJordanVec b₀ bℂ (Sum.inr ⟨t, j, ⟨2 * s.1, by omega⟩⟩) =
          imagPartVec (bℂ t ⟨j, s⟩ : Fin N → ℂ) := by
        simp [realJordanVec, realChainVec, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hodd : realJordanVec b₀ bℂ (Sum.inr ⟨t, j, ⟨2 * s.1 + 1, by omega⟩⟩) =
          realPartVec (bℂ t ⟨j, s⟩ : Fin N → ℂ) := by
        have h2 : (2 * s.1 + 1) / 2 = s.1 := by have := s.2; omega
        simp [realJordanVec, realChainVec, h2]
      rw [heven, hodd, embedRealVec_imagPartVec_eq, embedRealVec_realPartVec_eq]; ext
      simp [conjVec, Complex.real_smul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat]; ring
    rw [← hsumℂ, hrhs]; simp only [zeroComp, realJordanVec]; abel
  let fFam : ℝ → (Fin N → ℂ) := fun y ↦
    if y = 0 then zeroComp
    else if hpos : ∃ t : Fin rFreq, yOf t = y then posComp hpos.choose
    else if hneg : ∃ t : Fin rFreq, -yOf t = y then negComp hneg.choose
    else 0
  have hfFam_mem : ∀ y, fFam y ∈ genImagSpace M y := fun y ↦ by
    dsimp [fFam]; split_ifs with h0 hpos hneg
    · subst h0; exact hzero_mem
    · convert hpos_mem hpos.choose using 2; exact hpos.choose_spec.symm
    · convert hneg_mem hneg.choose using 2; exact hneg.choose_spec.symm
    · exact Submodule.zero_mem _
  let S : Finset ℝ := insert 0 (Finset.univ.image yOf ∪ Finset.univ.image fun t ↦ -yOf t)
  have hy0_ne : ∀ t : Fin rFreq, yOf t ≠ 0 := fun t ↦ (hyOf_pos t).ne'
  have hny0_ne : ∀ t : Fin rFreq, -yOf t ≠ 0 := fun t ↦ neg_ne_zero.mpr (hyOf_pos t).ne'
  have hy_ny_ne : ∀ t₁ t₂ : Fin rFreq, yOf t₁ ≠ -yOf t₂ := fun t₁ t₂ ↦ by
    have := hyOf_pos t₁; have := hyOf_pos t₂; linarith
  have hsum_fFam : ∑ y ∈ S, fFam y = 0 := by
    have hdisj : Disjoint (Finset.univ.image yOf) (Finset.univ.image fun t ↦ -yOf t) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, h2'⟩; exact hy_ny_ne t₁ t₂ h2'.symm
    rw [Finset.sum_insert (by simp [hy0_ne, hny0_ne]), Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ hyOf_mono.injective h),
      Finset.sum_image (fun a _ b _ h ↦ hyOf_mono.injective (neg_injective h))]
    have h0_eq : fFam 0 = zeroComp := ite_eq_left_iff.mpr (by simp)
    have hp_eq : ∀ t : Fin rFreq, fFam (yOf t) = posComp t := fun t ↦ by
      have hex : ∃ s : Fin rFreq, yOf s = yOf t := ⟨t, rfl⟩
      dsimp [fFam]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy0_ne t h)]
      simp only [hex, ↓reduceDIte]; congr 1; exact hyOf_mono.injective hex.choose_spec
    have hn_eq : ∀ t : Fin rFreq, fFam (-yOf t) = negComp t := fun t ↦ by
      have hex : ∃ s : Fin rFreq, -yOf s = -yOf t := ⟨t, rfl⟩
      dsimp [fFam]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hny0_ne t h),
        dite_eq_right_iff.mpr fun ⟨s, hs⟩ ↦ False.elim (hy_ny_ne s t hs)]
      simp only [hex, ↓reduceDIte]; congr 1
      exact hyOf_mono.injective (neg_injective hex.choose_spec)
    simp only [h0_eq, hp_eq, hn_eq]; ext a; have ha := congr_fun hdecomp a
    simp only [Pi.add_apply, Pi.zero_apply] at ha ⊢; linear_combination ha
  have hall_zero := iSupIndep_sum_eq_zero (fun y _ ↦ hfFam_mem y) hsum_fFam
  intro idx; cases idx with
  | inl x =>
    have hz0 : zeroComp = 0 := by simpa [fFam] using hall_zero 0 (Finset.mem_insert_self 0 _)
    have hz0ℝ : ∑ x' : Σ k : Fin q, Fin (n k), α (Sum.inl x') • (b₀ x' : Fin N → ℝ) = 0 := by
      apply embedRealVec_injective
      have h1 : embedRealVec (∑ x' : Σ k : Fin q, Fin (n k),
          α (Sum.inl x') • (b₀ x' : Fin N → ℝ)) = zeroComp := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun x' _ ↦ by ext; simp [embedRealVec, Complex.real_smul]
      rw [h1, hz0, map_zero]
    exact Fintype.linearIndependent_iff.mp b₀.linearIndependent _ (by ext1; simpa using hz0ℝ) x
  | inr x =>
    rcases x with ⟨t, j, r⟩
    have hpt : posComp t = 0 := by
      have h := hall_zero (yOf t) (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
      have hex : ∃ s : Fin rFreq, yOf s = yOf t := ⟨t, rfl⟩
      dsimp [fFam] at h; rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hy0_ne t h0)] at h
      simp only [hex, ↓reduceDIte] at h; rwa [hyOf_mono.injective hex.choose_spec] at h
    have hpt_sub : ∑ p' : Σ j', Fin (lenℂ t j'),
        (((α (Sum.inr ⟨t, p'.1, ⟨2 * p'.2.1 + 1, by omega⟩⟩) : ℂ) -
          (α (Sum.inr ⟨t, p'.1, ⟨2 * p'.2.1, by omega⟩⟩) : ℂ) * Complex.I) * (2⁻¹ : ℂ)) •
          bℂ t p' = 0 := by
      ext1; rw [ZeroMemClass.coe_zero, Submodule.coe_sum, Fintype.sum_sigma]; exact hpt
    let s : Fin (lenℂ t j) := ⟨r.1 / 2, by omega⟩
    have hmul0 : ((α (Sum.inr ⟨t, j, ⟨2 * s.1 + 1, by omega⟩⟩) : ℂ) -
        (α (Sum.inr ⟨t, j, ⟨2 * s.1, by omega⟩⟩) : ℂ) * Complex.I) = 0 :=
      (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp (bℂ t).linearIndependent _
        hpt_sub ⟨j, s⟩)).resolve_right (by norm_num)
    by_cases hpar : r.1 % 2 = 0
    · have hr_eq : (⟨2 * s.1, by omega⟩ : Fin (2 * lenℂ t j)) = r := by ext; dsimp [s]; omega
      have him := congr_arg Complex.im hmul0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_eq_zero,
        Complex.zero_im, add_zero] at him; rwa [hr_eq] at him
    · have hr_eq : (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * lenℂ t j)) = r := by ext; dsimp [s]; omega
      have hre := congr_arg Complex.re hmul0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, Complex.zero_re] at hre
      rwa [hr_eq] at hre

private lemma span_realJordanVec {N q rFreq : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hspec : ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re = 0)
    {n : Fin q → ℕ} (b₀ : Module.Basis (Σ k : Fin q, Fin (n k)) ℝ (zeroRealSpace M))
    {yOf : Fin rFreq → ℝ} (hyOf_mem : ∀ y, 0 < y → genImagSpace M y ≠ ⊥ → ∃ t, yOf t = y)
    {d : Fin rFreq → ℕ} {lenℂ : ∀ t : Fin rFreq, Fin (d t) → ℕ}
    (bℂ : ∀ t : Fin rFreq, Module.Basis (Σ j : Fin (d t), Fin (lenℂ t j)) ℂ
      (genImagSpace M (yOf t))) :
    Submodule.span ℝ (Set.range (realJordanVec b₀ bℂ)) = ⊤ := by
  let Wℝ : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (Set.range (realJordanVec b₀ bℂ))
  let Wℂ : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (embedRealVec '' (Wℝ : Set (Fin N → ℝ)))
  have hmemWℝ : ∀ idx, realJordanVec b₀ bℂ idx ∈ Wℝ := fun idx ↦ Submodule.subset_span ⟨idx, rfl⟩
  have hmemWℂ : ∀ v ∈ Wℝ, embedRealVec v ∈ Wℂ := fun v hv ↦ Submodule.subset_span ⟨v, hv, rfl⟩
  have h0_le : genImagSpace M 0 ≤ Wℂ := fun z hz ↦ by
    obtain ⟨hre, him⟩ := realPart_imagPart_mem_zeroRealSpace hz
    have hmem_part : ∀ (u : Fin N → ℝ), u ∈ zeroRealSpace M → u ∈ Wℝ := fun u hu ↦ by
      have hmap := Submodule.mem_map_of_mem (f := (zeroRealSpace M).subtype)
        (show (⟨u, hu⟩ : zeroRealSpace M) ∈ Submodule.span ℝ (Set.range b₀) by
          rw [b₀.span_eq]; trivial)
      rw [Submodule.map_span] at hmap; refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨_, ⟨⟨k, r⟩, rfl⟩, rfl⟩; exact hmemWℝ (Sum.inl ⟨k, r⟩)
    rw [← embedRealVec_re_add_I_smul_im z]
    exact Wℂ.add_mem (hmemWℂ _ (hmem_part _ hre)) (Wℂ.smul_mem _ (hmemWℂ _ (hmem_part _ him)))
  have hpos_le : ∀ t : Fin rFreq, genImagSpace M (yOf t) ≤ Wℂ := fun t z hz ↦ by
    have hmap := Submodule.mem_map_of_mem (f := (genImagSpace M (yOf t)).subtype)
      (show (⟨z, hz⟩ : genImagSpace M (yOf t)) ∈ Submodule.span ℂ (Set.range (bℂ t)) by
        rw [(bℂ t).span_eq]; trivial)
    rw [Submodule.map_span] at hmap; refine Submodule.span_le.mpr ?_ hmap
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [← embedRealVec_re_add_I_smul_im ((genImagSpace M (yOf t)).subtype (bℂ t x))]
    have hre_mem : realPartVec ((genImagSpace M (yOf t)).subtype (bℂ t x)) ∈ Wℝ := by
      have h2 : (2 * x.2.1 + 1) / 2 = x.2.1 := by have := x.2.2; omega
      simpa [realJordanVec, realChainVec, h2] using
        hmemWℝ (Sum.inr ⟨t, x.1, ⟨2 * x.2.1 + 1, by omega⟩⟩)
    have him_mem : imagPartVec ((genImagSpace M (yOf t)).subtype (bℂ t x)) ∈ Wℝ := by
      simpa [realJordanVec, realChainVec, Nat.mul_div_right _ (by decide : 0 < 2)] using
        hmemWℝ (Sum.inr ⟨t, x.1, ⟨2 * x.2.1, by omega⟩⟩)
    exact Wℂ.add_mem (hmemWℂ _ hre_mem) (Wℂ.smul_mem _ (hmemWℂ _ him_mem))
  have hneg_le : ∀ t : Fin rFreq, genImagSpace M (-yOf t) ≤ Wℂ := fun t z hz ↦ by
    have hconj_Wℂ : ∀ w ∈ Wℂ, conjVec w ∈ Wℂ := fun w hw ↦ by
      induction hw using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨v, hv, rfl⟩
        rw [show conjVec (embedRealVec v) = embedRealVec v by
          ext; simp [conjVec, embedRealVec, Complex.conj_ofReal]]; exact hmemWℂ v hv
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [map_add]; exact Wℂ.add_mem ha hb
      | smul c x _ hx =>
        exact (show conjVec (c • x) = star c • conjVec x by ext; simp [conjVec]) ▸
          Wℂ.smul_mem _ hx
    have h1 := hconj_Wℂ _ (hpos_le t (by simpa using conjVec_mem_genImagSpace hz))
    rwa [conjVec_conjVec] at h1
  have hWℂ_top : Wℂ = ⊤ := by
    rw [eq_top_iff, ← iSup_genImagSpace_eq_top hspec]; refine iSup_le fun y ↦ ?_
    by_cases hbot : genImagSpace M y = ⊥
    · rw [hbot]; exact bot_le
    · rcases lt_trichotomy y 0 with hlt | rfl | hgt
      · have hne_neg : genImagSpace M (-y) ≠ ⊥ := fun heq ↦ hbot (eq_bot_iff.mpr fun z hz ↦ by
          have h0 : conjVec z = 0 := by have := conjVec_mem_genImagSpace hz; rwa [heq] at this
          simpa [conjVec_conjVec] using congr_arg conjVec h0)
        obtain ⟨t, ht⟩ := hyOf_mem (-y) (neg_pos.mpr hlt) hne_neg
        rw [show y = -yOf t by linarith]; exact hneg_le t
      · exact h0_le
      · obtain ⟨t, ht⟩ := hyOf_mem y hgt hbot; rw [← ht]; exact hpos_le t
  rw [eq_top_iff]; intro v _; have hvℂ : embedRealVec v ∈ Wℂ := by rw [hWℂ_top]; trivial
  have hre_im_map : ∀ w ∈ Wℂ, realPartVec w ∈ Wℝ ∧ imagPartVec w ∈ Wℝ := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, rfl⟩
      exact ⟨(show realPartVec (embedRealVec u) = u by ext; rfl) ▸ hu,
        (show imagPartVec (embedRealVec u) = 0 by ext; rfl) ▸ Submodule.zero_mem _⟩
    | zero => exact ⟨by rw [map_zero]; exact Submodule.zero_mem _,
        by rw [map_zero]; exact Submodule.zero_mem _⟩
    | add _ _ _ _ ha hb => exact ⟨by rw [map_add]; exact Wℝ.add_mem ha.1 hb.1,
        by rw [map_add]; exact Wℝ.add_mem ha.2 hb.2⟩
    | smul c x _ hx => exact ⟨(show realPartVec (c • x) = c.re • realPartVec x -
        c.im • imagPartVec x by ext; simp [realPartVec, imagPartVec]) ▸
        Wℝ.sub_mem (Wℝ.smul_mem _ hx.1) (Wℝ.smul_mem _ hx.2),
        (show imagPartVec (c • x) = c.re • imagPartVec x + c.im • realPartVec x by
        ext; simp [realPartVec, imagPartVec]) ▸
        Wℝ.add_mem (Wℝ.smul_mem _ hx.2) (Wℝ.smul_mem _ hx.1)⟩
  exact (show realPartVec (embedRealVec v) = v by ext; rfl) ▸ (hre_im_map _ hvℂ).1

private lemma exists_realJordanBasis_of_hasImaginarySpectrum {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ)
    (hspec : ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re = 0) :
    ∃ (q : ℕ) (n : Fin q → ℕ) (p : ℕ) (m : Fin p → ℕ) (b : Fin p → ℝ)
      (B : Module.Basis ((Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ))) ℝ
        (Fin N → ℝ)),
      (∀ k, 0 < n k) ∧ (∀ ℓ, 0 < m ℓ) ∧ (∀ ℓ, 0 < b ℓ) ∧ Monotone b ∧
      (∀ (k : Fin q) (r : Fin (n k)), M *ᵥ B (Sum.inl ⟨k, r⟩) =
        ∑ s : Fin (n k),
          (TauCeti.superdiagonalShift (n k) : Matrix (Fin (n k)) (Fin (n k)) ℝ) s r •
            B (Sum.inl ⟨k, s⟩)) ∧
      (∀ (ℓ : Fin p) (r : Fin (2 * m ℓ)), M *ᵥ B (Sum.inr ⟨ℓ, r⟩) =
        ∑ r' : Fin (2 * m ℓ),
          realComplexJordanBlock (m ℓ) 0 (b ℓ) r' r • B (Sum.inr ⟨ℓ, r'⟩)) := by
  classical
  obtain ⟨q, n, b₀, hn, hb₀_step⟩ := exists_reversed_jordanChainBasis (isNilpotent_zeroRealEnd M)
  let posFreqs : Finset ℝ :=
    ((M.map (algebraMap ℝ ℂ)).charpoly.roots.toFinset.image Complex.im).filter
      fun y ↦ 0 < y ∧ genImagSpace M y ≠ ⊥
  let rFreq := posFreqs.card; let yIso : Fin rFreq ≃o posFreqs := posFreqs.orderIsoOfFin rfl
  let yOf : Fin rFreq → ℝ := fun t ↦ (yIso t).1
  have hyOf_pos : ∀ t, 0 < yOf t := fun t ↦ (Finset.mem_filter.mp (yIso t).2).2.1
  have hyOf_mono : StrictMono yOf := fun _ _ h ↦ yIso.strictMono h
  have hyOf_mem : ∀ y, 0 < y → genImagSpace M y ≠ ⊥ → ∃ t, yOf t = y := fun y hy hne ↦ by
    have hpf : y ∈ posFreqs := Finset.mem_filter.mpr ⟨genImagSpace_ne_bot_mem_roots hne, hy, hne⟩
    exact ⟨yIso.symm ⟨y, hpf⟩, congr_arg Subtype.val (yIso.apply_symm_apply ⟨y, hpf⟩)⟩
  have hcℂ_ex : ∀ t : Fin rFreq, ∃ (d : ℕ) (len : Fin d → ℕ)
      (bt : Module.Basis (Σ j : Fin d, Fin (len j)) ℂ (genImagSpace M (yOf t))),
      (∀ j, 0 < len j) ∧ ∀ (j : Fin d) (s : Fin (len j)), imagShiftEnd M (yOf t) (bt ⟨j, s⟩) =
        if hs : 0 < s.1 then bt ⟨j, ⟨s.1 - 1, by omega⟩⟩ else 0 :=
    fun t ↦ exists_reversed_jordanChainBasis (isNilpotent_imagShiftEnd M (yOf t))
  let d : Fin rFreq → ℕ := fun t ↦ (hcℂ_ex t).choose
  let lenℂ : ∀ t : Fin rFreq, Fin (d t) → ℕ := fun t ↦ (hcℂ_ex t).choose_spec.choose
  let bℂ : ∀ t : Fin rFreq, Module.Basis (Σ j : Fin (d t), Fin (lenℂ t j)) ℂ
      (genImagSpace M (yOf t)) := fun t ↦ (hcℂ_ex t).choose_spec.choose_spec.choose
  have hlenℂ_pos : ∀ t j, 0 < lenℂ t j := fun t ↦ (hcℂ_ex t).choose_spec.choose_spec.choose_spec.1
  have hbℂ_step : ∀ t j s, imagShiftEnd M (yOf t) (bℂ t ⟨j, s⟩) =
      if hs : 0 < s.1 then bℂ t ⟨j, ⟨s.1 - 1, by omega⟩⟩ else 0 :=
    fun t ↦ (hcℂ_ex t).choose_spec.choose_spec.choose_spec.2
  let p := ∑ t : Fin rFreq, d t
  let σPair : (Σ t : Fin rFreq, Fin (d t)) ≃ Fin p := finSigmaFinEquiv
  let m : Fin p → ℕ := fun ℓ ↦ lenℂ (σPair.symm ℓ).1 (σPair.symm ℓ).2
  let b : Fin p → ℝ := fun ℓ ↦ yOf (σPair.symm ℓ).1
  have hb_mono : Monotone b := by
    intro ℓ₁ ℓ₂ hle; apply hyOf_mono.monotone
    have hcard : ∀ (t₁ t₂ : Fin rFreq) (j₁ : Fin (d t₁)) (j₂ : Fin (d t₂)),
        t₂ < t₁ → σPair ⟨t₂, j₂⟩ < σPair ⟨t₁, j₁⟩ := by
      intro t₁ t₂ j₁ j₂ ht; rw [Fin.lt_def]
      change (finSigmaFinEquiv ⟨t₂, j₂⟩ : ℕ) < (finSigmaFinEquiv ⟨t₁, j₁⟩ : ℕ)
      rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]; dsimp
      let f : ℕ → ℕ := fun k ↦ if hk : k < rFreq then d ⟨k, hk⟩ else 0
      have hsum_eq : ∀ u : Fin rFreq,
          ∑ i : Fin u, d (Fin.castLE u.2.le i) = ∑ k ∈ Finset.range u.1, f k := fun u ↦ by
        rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hlt : i.1 < rFreq := Nat.lt_trans i.2 u.2; simp [f, hlt]; rfl
      rw [hsum_eq, hsum_eq]
      have hle_sum : ∑ k ∈ Finset.range (t₂.1 + 1), f k ≤ ∑ k ∈ Finset.range t₁.1, f k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt ht))
      rw [Finset.sum_range_succ] at hle_sum
      have hj₂ : j₂.1 < d t₂ := j₂.2; have hft2 : f t₂.1 = d t₂ := by simp [f, t₂.2]
      rw [hft2] at hle_sum; omega
    by_contra hnot; rw [not_le] at hnot
    have hlt' := hcard _ _ (σPair.symm ℓ₁).2 (σPair.symm ℓ₂).2 hnot
    dsimp [σPair] at hlt'; simp only [Sigma.eta, Equiv.apply_symm_apply] at hlt'
    exact not_lt_of_ge hle hlt'
  let B_raw := Module.Basis.mk
    (linearIndependent_realJordanVec b₀ hyOf_pos hyOf_mono bℂ)
    (span_realJordanVec hspec b₀ hyOf_mem bℂ).ge
  let eR : (Σ t : Fin rFreq, Σ j : Fin (d t), Fin (2 * lenℂ t j)) ≃
      (Σ ℓ : Fin p, Fin (2 * m ℓ)) :=
    (Equiv.sigmaAssoc (fun (t : Fin rFreq) (j : Fin (d t)) ↦ Fin (2 * lenℂ t j))).symm.trans
      (Equiv.sigmaCongrLeft σPair.symm).symm
  let B := B_raw.reindex (Equiv.sumCongr (Equiv.refl _) eR)
  refine ⟨q, n, p, m, b, B, hn, fun ℓ ↦ hlenℂ_pos _ _, fun ℓ ↦ hyOf_pos _, hb_mono, ?_, ?_⟩
  · intro k r; have happ := congr_arg Subtype.val (hb₀_step k r)
    simp only [B, B_raw, Module.Basis.reindex_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Equiv.refl_symm, Equiv.coe_refl, id_eq, Sum.map_inl, Module.Basis.mk_apply, realJordanVec]
    change (zeroRealEnd M (b₀ ⟨k, r⟩) : Fin N → ℝ) = _; rw [happ]
    by_cases hr : 0 < r.1
    · simp only [hr, ↓reduceDIte]; let s₀ : Fin (n k) := ⟨r.1 - 1, by omega⟩
      rw [Finset.sum_eq_single s₀]
      · have hr_eq : (r : ℕ) = s₀.1 + 1 := by dsimp [s₀]; omega
        simp [TauCeti.superdiagonalShift_apply, hr_eq]
      · intro s _ hs; simp [TauCeti.superdiagonalShift_apply,
          show ¬ (r.1 = s.1 + 1) from fun heq ↦ hs (Fin.ext (by dsimp [s₀]; omega))]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hr, ↓reduceDIte, ZeroMemClass.coe_zero]; symm
      exact Finset.sum_eq_zero fun s _ ↦ by
        simp [TauCeti.superdiagonalShift_apply, show r.1 = 0 by omega]
  · intro ℓ r
    have hstep : ∀ s : Fin (m ℓ),
        (M.map (algebraMap ℝ ℂ)) *ᵥ
          (bℂ (σPair.symm ℓ).1 ⟨(σPair.symm ℓ).2, s⟩ : Fin N → ℂ) =
        ((b ℓ : ℂ) * Complex.I) •
          (bℂ (σPair.symm ℓ).1 ⟨(σPair.symm ℓ).2, s⟩ : Fin N → ℂ) +
        if hs : 0 < s.1 then (bℂ (σPair.symm ℓ).1 ⟨(σPair.symm ℓ).2,
          ⟨s.1 - 1, by have := s.2; dsimp [m] at this; omega⟩⟩ : Fin N → ℂ) else 0 := fun s ↦ by
      have happ := congr_arg Subtype.val (hbℂ_step (σPair.symm ℓ).1 (σPair.symm ℓ).2 s)
      change (M.map (algebraMap ℝ ℂ)) *ᵥ _ - ((b ℓ : ℂ) * Complex.I) • _ = _ at happ
      by_cases hs : 0 < s.1
      · simp only [hs, ↓reduceDIte] at happ ⊢; exact sub_eq_iff_eq_add'.mp happ
      · simp only [hs, ↓reduceDIte, ZeroMemClass.coe_zero, add_zero] at happ ⊢
        exact sub_eq_zero.mp happ
    have hmul := mulVec_realChainVec M (b ℓ) hstep r
    simp only [B, B_raw, eR, Module.Basis.reindex_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.sigmaCongrLeft_apply, Module.Basis.mk_apply, realJordanVec]; exact hmul

/-- **Real Jordan Canonical Form** (Horn & Johnson, *Matrix Analysis*, Theorem 3.4.5, purely
imaginary spectrum case): if every complex eigenvalue of a real `N × N` matrix `M` has zero
real part, then `M` is similar over `ℝ` to a block-diagonal real Jordan matrix consisting of
nilpotent blocks `J_{n_k}` and purely imaginary conjugate-pair blocks `C_{m_ℓ}(0, b_ℓ)` with
`0 < b_0 ≤ b_1 ≤ ... ≤ b_{p-1}`. -/
theorem exists_realJordanForm_of_hasImaginarySpectrum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hspec : ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ.re = 0) :
    ∃ (q : ℕ) (n : Fin q → ℕ) (p : ℕ) (m : Fin p → ℕ) (b : Fin p → ℝ)
      (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
      (P : Matrix (Fin N) (Fin N) ℝ),
      (∀ k, 0 < n k) ∧ (∀ ℓ, 0 < m ℓ) ∧ (∀ ℓ, 0 < b ℓ) ∧ Monotone b ∧
      IsUnit P ∧ P⁻¹ * M * P = realImaginaryJordanMatrix n m b e := by
  classical
  obtain ⟨q, n, p, m, b, B, hn, hm, hb, hb_mono, hB_inl, hB_inr⟩ :=
    exists_realJordanBasis_of_hasImaginarySpectrum M hspec
  let e := B.indexEquiv (Pi.basisFun ℝ (Fin N))
  let B' : Module.Basis (Fin N) ℝ (Fin N → ℝ) := B.reindex e
  let P : Matrix (Fin N) (Fin N) ℝ := (Pi.basisFun ℝ (Fin N)).toMatrix B'
  let Q : Matrix (Fin N) (Fin N) ℝ := B'.toMatrix (Pi.basisFun ℝ (Fin N))
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ (Fin N)) B'
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B' (Pi.basisFun ℝ (Fin N))
  have hMP : M * P = P * realImaginaryJordanMatrix n m b e := by
    refine Matrix.ext fun i j ↦ ?_
    have hMP_col : (M * P) i j = (M *ᵥ B' j) i := by
      rw [Matrix.mul_apply]; simp [Matrix.mulVec, dotProduct, P, Module.Basis.toMatrix_apply]
    have hPJ_col : (P * realImaginaryJordanMatrix n m b e) i j =
        (∑ j' : Fin N, realImaginaryJordanMatrix n m b e j' j • B' j') i := by
      rw [Matrix.mul_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j' _ ↦ by simp [P, Module.Basis.toMatrix_apply, mul_comm]
    rw [hMP_col, hPJ_col]; refine congr_fun ?_ i; rw [← Equiv.sum_comp e]
    rcases hj : e.symm j with ⟨k, r⟩ | ⟨ℓ, r⟩
    · have hj_eq : j = e (Sum.inl ⟨k, r⟩) := (Equiv.symm_apply_eq e).mp hj; subst hj_eq
      simp only [B', Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [hB_inl, Fintype.sum_sum_type, Finset.sum_eq_zero (fun (_ : Σ ℓ : Fin p, Fin (2 * m ℓ))
        _ ↦ by rw [realImaginaryJordanMatrix_apply_inr_inl, zero_smul]),
        add_zero, Fintype.sum_sigma, Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun s _ ↦ by simp
      · intro k' _ hk'; exact Finset.sum_eq_zero fun s _ ↦ by simp [hk']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have hj_eq : j = e (Sum.inr ⟨ℓ, r⟩) := (Equiv.symm_apply_eq e).mp hj; subst hj_eq
      simp only [B', Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [hB_inr, Fintype.sum_sum_type, Finset.sum_eq_zero (fun (_ : Σ k : Fin q, Fin (n k)) _ ↦
        by rw [realImaginaryJordanMatrix_apply_inl_inr, zero_smul]),
        zero_add, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
      · exact Finset.sum_congr rfl fun r' _ ↦ by simp
      · intro ℓ' _ hℓ'; exact Finset.sum_eq_zero fun r' _ ↦ by simp [hℓ']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  refine ⟨q, n, p, m, b, e, P, hn, hm, hb, hb_mono, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, ?_⟩
  rw [Matrix.inv_eq_right_inv hPQ, mul_assoc, hMP, ← mul_assoc, hQP, one_mul]

private lemma realJordan_mulVec_inl {N q p : ℕ} {n : Fin q → ℕ} {m : Fin p → ℕ} {b : Fin p → ℝ}
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (u : Fin N → ℝ) (k : Fin q) (r : Fin (n k)) :
    (realImaginaryJordanMatrix n m b e *ᵥ u) (e (Sum.inl ⟨k, r⟩)) =
      if hr : r.1 + 1 < n k then u (e (Sum.inl ⟨k, ⟨r.1 + 1, hr⟩⟩)) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.sum_eq_zero (fun (_ : Σ ℓ : Fin p,
    Fin (2 * m ℓ)) _ ↦ by rw [realImaginaryJordanMatrix_apply_inl_inr, zero_mul]),
    add_zero, Fintype.sum_sigma]
  by_cases hr : r.1 + 1 < n k
  · simp only [hr, ↓reduceDIte]; rw [Finset.sum_eq_single k, Finset.sum_eq_single ⟨r.1 + 1, hr⟩]
    · simp [TauCeti.superdiagonalShift_apply]
    · intro r' _ hr'; simp [TauCeti.superdiagonalShift_apply,
        show ¬ (r'.1 = r.1 + 1) from fun h ↦ hr' (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k' _ hk'; exact Finset.sum_eq_zero fun r' _ ↦ by
        simp [realImaginaryJordanMatrix_apply_inl, hk'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hr, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun r' _ ↦ ?_
    by_cases hk : k = k'
    · subst hk; simp [realImaginaryJordanMatrix_apply_inl, TauCeti.superdiagonalShift_apply,
        show ¬ (r'.1 = r.1 + 1) by omega]
    · simp [realImaginaryJordanMatrix_apply_inl, hk]

private lemma realJordan_pow_mulVec_inl {N q p : ℕ} {n : Fin q → ℕ} {m : Fin p → ℕ}
    {b : Fin p → ℝ} (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (d : ℕ) (u : Fin N → ℝ) (k : Fin q) (r : Fin (n k)) :
    (((realImaginaryJordanMatrix n m b e).toLin' ^ d) u) (e (Sum.inl ⟨k, r⟩)) =
      if hr : r.1 + d < n k then u (e (Sum.inl ⟨k, ⟨r.1 + d, hr⟩⟩)) else 0 := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_apply_eq_comp]; simp only [Matrix.toLin'_apply, realJordan_mulVec_inl]
    by_cases hr : r.1 + 1 < n k
    · simp only [hr, ↓reduceDIte, ih]; by_cases hr' : r.1 + 1 + d < n k
      · simp only [hr', show r.1 + (d + 1) < n k by omega, ↓reduceDIte]
        congr 2; exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))
      · simp only [hr', show ¬ (r.1 + (d + 1) < n k) by omega, ↓reduceDIte]
    · simp only [hr, show ¬ (r.1 + (d + 1) < n k) by omega, ↓reduceDIte]

private lemma realJordan_mulVec_inr {N q p : ℕ} {n : Fin q → ℕ} {m : Fin p → ℕ} {b : Fin p → ℝ}
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (u : Fin N → ℝ) (ℓ : Fin p) (r : Fin (2 * m ℓ)) :
    (realImaginaryJordanMatrix n m b e *ᵥ u) (e (Sum.inr ⟨ℓ, r⟩)) =
      (if r.1 % 2 = 0 then -b ℓ else b ℓ) *
        u (e (Sum.inr ⟨ℓ, ⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩⟩)) +
      if hs : r.1 / 2 + 1 < m ℓ then u (e (Sum.inr ⟨ℓ, ⟨r.1 + 2, by omega⟩⟩)) else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.sum_eq_zero (fun (_ : Σ k : Fin q,
    Fin (n k)) _ ↦ by rw [realImaginaryJordanMatrix_apply_inr_inl, zero_mul]),
    zero_add, Fintype.sum_sigma, Finset.sum_eq_single ℓ]
  · simp only [realImaginaryJordanMatrix_apply_inr, ↓reduceDIte]
    let rOpp : Fin (2 * m ℓ) := ⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩
    have hrOpp : rOpp.1 / 2 = r.1 / 2 ∧ ¬ (r.1 % 2 = rOpp.1 % 2) :=
      ⟨by dsimp [rOpp]; omega, by dsimp [rOpp]; omega⟩
    have hrOpp_idx : (⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩ : Fin (2 * m ℓ)) = rOpp := rfl
    by_cases hs : r.1 / 2 + 1 < m ℓ
    · let rNext : Fin (2 * m ℓ) := ⟨r.1 + 2, by omega⟩
      have hrNext_idx : (⟨r.1 + 2, by omega⟩ : Fin (2 * m ℓ)) = rNext := rfl
      have hne : rNext ≠ rOpp := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [rNext, rOpp] at this; omega
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rOpp), Finset.sum_eq_single rNext]
      · simp only [realComplexJordanBlock_apply_block, hrOpp.1, eq_false hrOpp.2,
          show rNext.1 / 2 = r.1 / 2 + 1 by dsimp [rNext]; omega,
          show rNext.1 % 2 = r.1 % 2 by dsimp [rNext]; omega,
          show ¬ (r.1 / 2 = r.1 / 2 + 1) by omega, and_self, ↓reduceIte, one_mul,
          hrOpp_idx, hrNext_idx, hs, ↓reduceDIte]
      · intro r' hr' hr'ne; rw [Finset.mem_erase] at hr'
        simp only [realComplexJordanBlock_apply_block]
        split_ifs with h1 h2 h3 h4 <;> try exact zero_mul _
        · exfalso; apply hr'.1; ext; dsimp [rOpp]; omega
        · exfalso; apply hr'.1; ext; dsimp [rOpp]; omega
        · exfalso; apply hr'ne; ext; dsimp [rNext]
          linarith [Nat.div_add_mod r.1 2, Nat.div_add_mod r'.1 2, h4.1, h4.2]
      · intro h; exact False.elim (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
    · simp only [hs, ↓reduceDIte, add_zero]; rw [Finset.sum_eq_single rOpp]
      · simp only [realComplexJordanBlock_apply_block, hrOpp.1, eq_false hrOpp.2, hrOpp_idx,
          ↓reduceIte]
      · intro r' _ hr'ne; simp only [realComplexJordanBlock_apply_block]
        split_ifs <;> try exact zero_mul _
        · exfalso; apply hr'ne; ext; dsimp [rOpp]; omega
        · exfalso; apply hr'ne; ext; dsimp [rOpp]; omega
        · exfalso; omega
      · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro ℓ' _ hℓ'; exact Finset.sum_eq_zero fun r' _ ↦ by
      simp [realImaginaryJordanMatrix_apply_inr, hℓ'.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma parity_ite_pair (p : ℕ) (b x y : ℝ) :
    (if p % 2 = 0 then -b else b) * ((if 1 - p % 2 = 0 then -b else b) * x + y) =
      -(b ^ 2 * x) + (if p % 2 = 0 then -b else b) * y := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;> simp [h] <;> ring

private lemma realJordan_quad_mulVec_inr {N q p : ℕ} {n : Fin q → ℕ} {m : Fin p → ℕ}
    {b : Fin p → ℝ} (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    (β : ℝ) (u : Fin N → ℝ) (ℓ : Fin p) (r : Fin (2 * m ℓ)) :
    (((realImaginaryJordanMatrix n m b e).toLin' ^ 2 +
        (β ^ 2) • (1 : Module.End ℝ (Fin N → ℝ))) u) (e (Sum.inr ⟨ℓ, r⟩)) =
      (β ^ 2 - b ℓ ^ 2) * u (e (Sum.inr ⟨ℓ, r⟩)) +
      (if hs1 : r.1 / 2 + 1 < m ℓ then
        (2 * (if r.1 % 2 = 0 then -b ℓ else b ℓ)) *
          u (e (Sum.inr ⟨ℓ, ⟨2 * (r.1 / 2 + 1) + (1 - r.1 % 2), by omega⟩⟩)) else 0) +
      (if hs2 : r.1 / 2 + 2 < m ℓ then
        u (e (Sum.inr ⟨ℓ, ⟨r.1 + 4, by omega⟩⟩)) else 0) := by
  change (realImaginaryJordanMatrix n m b e *ᵥ (realImaginaryJordanMatrix n m b e *ᵥ u) +
    (β ^ 2) • u) (e (Sum.inr ⟨ℓ, r⟩)) = _
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realJordan_mulVec_inr]
  let rOpp : Fin (2 * m ℓ) := ⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩
  have hrOpp_val : (⟨2 * (r.1 / 2) + (1 - r.1 % 2), by omega⟩ : Fin (2 * m ℓ)) = rOpp := rfl
  rw [hrOpp_val, realJordan_mulVec_inr]
  have h1 : rOpp.1 % 2 = 1 - r.1 % 2 := by dsimp [rOpp]; omega
  have h2 : rOpp.1 / 2 = r.1 / 2 := by dsimp [rOpp]; omega
  rw [show (⟨2 * (rOpp.1 / 2) + (1 - rOpp.1 % 2), by omega⟩ : Fin (2 * m ℓ)) = r from
    Fin.ext (by dsimp [rOpp]; omega)]
  by_cases hs1 : r.1 / 2 + 1 < m ℓ
  · have hs1' : rOpp.1 / 2 + 1 < m ℓ := by omega
    let rNext : Fin (2 * m ℓ) := ⟨r.1 + 2, by omega⟩
    have hrNext_val : (⟨r.1 + 2, by omega⟩ : Fin (2 * m ℓ)) = rNext := rfl
    simp only [hs1, hs1', ↓reduceDIte, hrNext_val, realJordan_mulVec_inr]
    have h4 : rNext.1 % 2 = r.1 % 2 := by dsimp [rNext]; omega
    have h5 : rNext.1 / 2 = r.1 / 2 + 1 := by dsimp [rNext]; omega
    rw [show (⟨2 * (rNext.1 / 2) + (1 - rNext.1 % 2), by omega⟩ : Fin (2 * m ℓ)) =
          ⟨2 * (r.1 / 2 + 1) + (1 - r.1 % 2), by omega⟩ from Fin.ext (by dsimp [rNext]; omega),
        show (⟨rOpp.1 + 2, by omega⟩ : Fin (2 * m ℓ)) =
          ⟨2 * (r.1 / 2 + 1) + (1 - r.1 % 2), by omega⟩ from Fin.ext (by dsimp [rOpp]; omega)]
    by_cases hs2 : r.1 / 2 + 2 < m ℓ
    · have hs2' : rNext.1 / 2 + 1 < m ℓ := by omega
      simp only [hs2, hs2', ↓reduceDIte]
      rw [show (⟨rNext.1 + 2, by omega⟩ : Fin (2 * m ℓ)) = ⟨r.1 + 4, by omega⟩ from Fin.ext rfl,
        h1, h4, parity_ite_pair]; ring
    · have hs2' : ¬ (rNext.1 / 2 + 1 < m ℓ) := by omega
      simp only [hs2, hs2', ↓reduceDIte, add_zero]; rw [h1, h4, parity_ite_pair]; ring
  · have hs1' : ¬ (rOpp.1 / 2 + 1 < m ℓ) := by omega
    have hs2 : ¬ (r.1 / 2 + 2 < m ℓ) := by omega
    simp only [hs1, hs1', hs2, ↓reduceDIte, add_zero]; rw [h1]
    rw [← add_zero ((if 1 - r.1 % 2 = 0 then -b ℓ else b ℓ) * _), parity_ite_pair]; ring

/-- **Invariant-subspace eigenvector dichotomy** for a matrix in purely imaginary real Jordan
form `J`: any nonzero `J`-invariant submodule `W ≤ (Fin N → ℝ)` contains either a nonzero
vector in the top-of-chain `0`-eigenspace (`J *ᵥ v = 0`, supported on index `0` of nilpotent
blocks), or a nonzero vector supported on the first `2 × 2` slice of blocks of a single positive
frequency `b ℓ₀` (`J *ᵥ (J *ᵥ v) = -(b ℓ₀)^2 • v`). -/
theorem exists_invSubmodule_eigenvector_of_realJordan {N q p : ℕ}
    {n : Fin q → ℕ} {m : Fin p → ℕ} {b : Fin p → ℝ} (hb : ∀ ℓ, 0 < b ℓ)
    (e : (Σ k : Fin q, Fin (n k)) ⊕ (Σ ℓ : Fin p, Fin (2 * m ℓ)) ≃ Fin N)
    {W : Submodule ℝ (Fin N → ℝ)} (hW_ne : W ≠ ⊥)
    (hW_inv : ∀ w ∈ W, realImaginaryJordanMatrix n m b e *ᵥ w ∈ W) :
    (∃ v ∈ W, v ≠ 0 ∧ realImaginaryJordanMatrix n m b e *ᵥ v = 0 ∧
      ∀ idx, v (e idx) ≠ 0 → ∃ (k : Fin q) (r : Fin (n k)), idx = Sum.inl ⟨k, r⟩ ∧ r.1 = 0) ∨
    (∃ (ℓ₀ : Fin p) (v : Fin N → ℝ), v ∈ W ∧ v ≠ 0 ∧
      realImaginaryJordanMatrix n m b e *ᵥ (realImaginaryJordanMatrix n m b e *ᵥ v) =
        (-(b ℓ₀) ^ 2) • v ∧
      ∀ idx, v (e idx) ≠ 0 →
        ∃ (ℓ : Fin p) (r : Fin (2 * m ℓ)),
          idx = Sum.inr ⟨ℓ, r⟩ ∧ b ℓ = b ℓ₀ ∧ r.1 / 2 = 0) := by
  classical
  let J := realImaginaryJordanMatrix n m b e; let T : Module.End ℝ (Fin N → ℝ) := J.toLin'
  let Q : ℝ → Module.End ℝ (Fin N → ℝ) := fun β ↦ T ^ 2 + (β ^ 2) • (1 : Module.End ℝ (Fin N → ℝ))
  have hT_pow : ∀ (d : ℕ) {w : Fin N → ℝ}, w ∈ W → (T ^ d) w ∈ W := fun d ↦ by
    induction d with
    | zero => exact fun hw ↦ hw
    | succ d ih => intro w hw; rw [pow_succ', mul_apply_eq_comp]; exact hW_inv _ (ih hw)
  have hQ_pow : ∀ (β : ℝ) (d : ℕ) {w : Fin N → ℝ}, w ∈ W → (Q β ^ d) w ∈ W := fun β d ↦ by
    induction d with
    | zero => exact fun hw ↦ hw
    | succ d ih =>
      intro w hw; rw [pow_succ', mul_apply_eq_comp]
      exact W.add_mem (hT_pow 2 (ih hw)) (W.smul_mem _ (ih hw))
  have hT_inr_zero : ∀ u, (∀ ℓ r, u (e (Sum.inr ⟨ℓ, r⟩)) = 0) →
      ∀ ℓ r, (T u) (e (Sum.inr ⟨ℓ, r⟩)) = 0 := fun u hu ℓ r ↦ by
    change (J *ᵥ u) (e (Sum.inr ⟨ℓ, r⟩)) = 0
    rw [realJordan_mulVec_inr, hu, mul_zero, zero_add]; split_ifs <;> simp [hu]
  have hQ_inl_zero : ∀ β u, (∀ k r, u (e (Sum.inl ⟨k, r⟩)) = 0) →
      ∀ k r, (Q β u) (e (Sum.inl ⟨k, r⟩)) = 0 := fun β u hu k r ↦ by
    change ((T ^ 2) u + (β ^ 2) • u) (e (Sum.inl ⟨k, r⟩)) = 0
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realJordan_pow_mulVec_inl, hu, mul_zero,
      add_zero]; split_ifs <;> simp [hu]
  by_cases hcase : ∃ w ∈ W, w ≠ 0 ∧ ∀ ℓ r, w (e (Sum.inr ⟨ℓ, r⟩)) = 0
  · obtain ⟨w, hwW, hw0, hwinr⟩ := hcase
    let S := Finset.univ.filter fun x : Σ k : Fin q, Fin (n k) ↦ w (e (Sum.inl x)) ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty] at hEmp; apply hw0; ext i
      obtain ⟨idx, rfl⟩ := e.surjective i; rcases idx with x | ⟨ℓ, r⟩
      · by_contra hx; have : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        rw [hEmp] at this; exact Finset.notMem_empty _ this
      · exact hwinr ℓ r
    let d₀ := S.sup fun x ↦ x.2.1
    obtain ⟨x₀, hx₀S, hx₀_eq⟩ := Finset.exists_mem_eq_sup S hS_ne fun x ↦ x.2.1
    have hx₀_ne : w (e (Sum.inl x₀)) ≠ 0 := (Finset.mem_filter.mp hx₀S).2; let v := (T ^ d₀) w
    have hvinr : ∀ ℓ r, v (e (Sum.inr ⟨ℓ, r⟩)) = 0 := by
      have : ∀ d ℓ r, ((T ^ d) w) (e (Sum.inr ⟨ℓ, r⟩)) = 0 := fun d ↦ by
        induction d with
        | zero => exact hwinr
        | succ d ih => rw [pow_succ', mul_apply_eq_comp]; exact hT_inr_zero _ ih
      exact this d₀
    have hv_supp : ∀ idx, v (e idx) ≠ 0 →
        ∃ (k : Fin q) (r : Fin (n k)), idx = Sum.inl ⟨k, r⟩ ∧ r.1 = 0 := fun idx hne ↦ by
      rcases idx with ⟨k, r⟩ | ⟨ℓ, r⟩
      · refine ⟨k, r, rfl, ?_⟩
        change (((T ^ d₀) w) (e (Sum.inl ⟨k, r⟩))) ≠ 0 at hne; rw [realJordan_pow_mulVec_inl] at hne
        by_cases hr : r.1 + d₀ < n k
        · simp only [hr, ↓reduceDIte] at hne
          have hmemS : (⟨k, ⟨r.1 + d₀, hr⟩⟩ : Σ k', Fin (n k')) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle := Finset.le_sup (f := fun x : Σ k', Fin (n k') ↦ x.2.1) hmemS
          change r.1 + d₀ ≤ S.sup (fun x ↦ x.2.1) at hle; rw [hx₀_eq] at hle; omega
        · simp only [hr, ↓reduceDIte, ne_eq, not_true_eq_false] at hne
      · exact False.elim (hne (hvinr ℓ r))
    refine Or.inl ⟨v, hT_pow d₀ hwW, ?_, ?_, hv_supp⟩
    · intro hv0; apply hx₀_ne
      have h0 : ((T ^ d₀) w) (e (Sum.inl ⟨x₀.1, ⟨0, by omega⟩⟩)) = 0 := congr_fun hv0 _
      rw [realJordan_pow_mulVec_inl] at h0
      have hlt : 0 + d₀ < n x₀.1 := by have := x₀.2.2; omega
      simp only [hlt, ↓reduceDIte] at h0
      have hidx : (⟨x₀.1, ⟨0 + d₀, hlt⟩⟩ : Σ k', Fin (n k')) = x₀ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      rwa [hidx] at h0
    · ext i; obtain ⟨idx, rfl⟩ := e.surjective i; rcases idx with ⟨k, r⟩ | ⟨ℓ, r⟩
      · simp only [realJordan_mulVec_inl, Pi.zero_apply]; split_ifs with hr
        · by_contra hne; obtain ⟨_, r', hsig, hr0⟩ := hv_supp _ hne
          cases Sum.inl.inj hsig; dsimp at hr0; omega
        · rfl
      · exact hT_inr_zero v hvinr ℓ r
  · push Not at hcase
    rw [Submodule.ne_bot_iff] at hW_ne; obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hW_ne
    let N_max := Finset.univ.sup n; let w₁ := (T ^ N_max) w₀
    have hw₁W : w₁ ∈ W := hT_pow N_max hw₀W
    have hw₁_inl : ∀ k r, w₁ (e (Sum.inl ⟨k, r⟩)) = 0 := fun k r ↦ by
      change ((T ^ N_max) w₀) (e (Sum.inl ⟨k, r⟩)) = 0; rw [realJordan_pow_mulVec_inl]
      have hge : ¬ (r.1 + N_max < n k) := by
        have := Finset.le_sup (f := n) (Finset.mem_univ k); omega
      simp [hge]
    have hw₁_ne : w₁ ≠ 0 := by
      obtain ⟨ℓ₁, r₁, hr₁⟩ := hcase w₀ hw₀W hw₀_ne
      let S₁ := Finset.univ.filter fun r : Fin (2 * m ℓ₁) ↦ w₀ (e (Sum.inr ⟨ℓ₁, r⟩)) ≠ 0
      have hS1 : S₁.Nonempty := ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩
      let s₁ := S₁.sup fun r ↦ r.1 / 2
      have hinv_T : ∀ d, (∀ r, s₁ < r.1 / 2 → ((T ^ d) w₀) (e (Sum.inr ⟨ℓ₁, r⟩)) = 0) ∧
          ∃ r, r.1 / 2 = s₁ ∧ ((T ^ d) w₀) (e (Sum.inr ⟨ℓ₁, r⟩)) ≠ 0 := fun d ↦ by
        induction d with
        | zero =>
          refine ⟨fun r hr ↦ ?_, ?_⟩
          · by_contra hne
            have hmemS₁ : r ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
            have hle := Finset.le_sup (f := fun r : Fin (2 * m ℓ₁) ↦ r.1 / 2) hmemS₁; omega
          · obtain ⟨r', hr'S, hr'eq⟩ := Finset.exists_mem_eq_sup S₁ hS1 fun r ↦ r.1 / 2
            exact ⟨r', hr'eq.symm, (Finset.mem_filter.mp hr'S).2⟩
        | succ d ih =>
          obtain ⟨hvan, r', hr's, hr'ne⟩ := ih; refine ⟨fun r hr ↦ ?_, ?_⟩
          · rw [pow_succ', mul_apply_eq_comp]; change (J *ᵥ ((T ^ d) w₀)) (e (Sum.inr ⟨ℓ₁, r⟩)) = 0
            rw [realJordan_mulVec_inr, hvan _ (by dsimp; omega), mul_zero, zero_add]
            split_ifs with hs; · exact hvan _ (by dsimp; omega)
            · rfl
          · let rOpp : Fin (2 * m ℓ₁) := ⟨2 * (r'.1 / 2) + (1 - r'.1 % 2), by omega⟩
            refine ⟨rOpp, by dsimp [rOpp]; omega, ?_⟩
            rw [pow_succ', mul_apply_eq_comp]
            change (J *ᵥ ((T ^ d) w₀)) (e (Sum.inr ⟨ℓ₁, rOpp⟩)) ≠ 0; rw [realJordan_mulVec_inr]
            rw [show (⟨2 * (rOpp.1 / 2) + (1 - rOpp.1 % 2), by dsimp [rOpp]; omega⟩ :
              Fin (2 * m ℓ₁)) = r' from Fin.ext (by dsimp [rOpp]; omega)]
            have htail : (if hs : rOpp.1 / 2 + 1 < m ℓ₁ then
                ((T ^ d) w₀) (e (Sum.inr ⟨ℓ₁, ⟨rOpp.1 + 2, by omega⟩⟩)) else 0) = 0 := by
              by_cases hs : rOpp.1 / 2 + 1 < m ℓ₁
              · simp only [hs, ↓reduceDIte]; exact hvan _ (by dsimp [rOpp]; omega)
              · simp only [hs, ↓reduceDIte]
            rw [htail, add_zero]; apply mul_ne_zero _ hr'ne
            split_ifs <;> have := hb ℓ₁ <;> linarith
      obtain ⟨_, r', _, hr'ne⟩ := hinv_T N_max; exact fun h0 ↦ hr'ne (congr_fun h0 _)
    let S_all := Finset.univ.filter fun y : Σ ℓ : Fin p, Fin (2 * m ℓ) ↦ w₁ (e (Sum.inr y)) ≠ 0
    have hSall_ne : S_all.Nonempty := by
      obtain ⟨ℓ₁, r₁, hr₁⟩ := hcase w₁ hw₁W hw₁_ne
      exact ⟨⟨ℓ₁, r₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₁⟩⟩
    let s_max := S_all.sup fun y ↦ y.2.1 / 2
    obtain ⟨y₀, hy₀S, hy₀_eq⟩ := Finset.exists_mem_eq_sup S_all hSall_ne fun y ↦ y.2.1 / 2
    let ℓ₀ := y₀.1; have hw₁_y₀ : w₁ (e (Sum.inr y₀)) ≠ 0 := (Finset.mem_filter.mp hy₀S).2
    have hw₁_bound : ∀ ℓ r, s_max < r.1 / 2 → w₁ (e (Sum.inr ⟨ℓ, r⟩)) = 0 := fun ℓ r hr ↦ by
      by_contra hne
      have hmemSall : (⟨ℓ, r⟩ : Σ ℓ', Fin (2 * m ℓ')) ∈ S_all :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle := Finset.le_sup (f := fun y : Σ ℓ', Fin (2 * m ℓ') ↦ y.2.1 / 2) hmemSall
      dsimp only at hle; change r.1 / 2 ≤ s_max at hle; omega
    have hif1 : ∀ (g : Fin N → ℝ) (ℓ : Fin p) (r : Fin (2 * m ℓ)),
        (∀ r', r.1 / 2 + 1 = r'.1 / 2 → g (e (Sum.inr ⟨ℓ, r'⟩)) = 0) →
        (if hs1 : r.1 / 2 + 1 < m ℓ then (2 * (if r.1 % 2 = 0 then -b ℓ else b ℓ)) *
          g (e (Sum.inr ⟨ℓ, ⟨2 * (r.1 / 2 + 1) + (1 - r.1 % 2), by omega⟩⟩)) else 0) = 0 := by
      intro g ℓ r hg; by_cases hs1 : r.1 / 2 + 1 < m ℓ
      · simp only [hs1, ↓reduceDIte]; rw [hg _ (by dsimp; omega), mul_zero]
      · simp only [hs1, ↓reduceDIte]
    have hif2 : ∀ (g : Fin N → ℝ) (ℓ : Fin p) (r : Fin (2 * m ℓ)),
        (∀ r', r.1 / 2 + 2 = r'.1 / 2 → g (e (Sum.inr ⟨ℓ, r'⟩)) = 0) →
        (if hs2 : r.1 / 2 + 2 < m ℓ then
          g (e (Sum.inr ⟨ℓ, ⟨r.1 + 4, by omega⟩⟩)) else 0) = 0 := by
      intro g ℓ r hg; by_cases hs2 : r.1 / 2 + 2 < m ℓ
      · simp only [hs2, ↓reduceDIte]; exact hg _ (by dsimp; omega)
      · simp only [hs2, ↓reduceDIte]
    have hQ_van : ∀ (β : ℝ) (u : Fin N → ℝ) (ℓ : Fin p) (s : ℕ) (r : Fin (2 * m ℓ)),
        (β = b ℓ ∨ s < r.1 / 2) → (∀ r', s < r'.1 / 2 → u (e (Sum.inr ⟨ℓ, r'⟩)) = 0) →
        s ≤ r.1 / 2 → (Q β u) (e (Sum.inr ⟨ℓ, r⟩)) = 0 := fun β u ℓ s r hcase0 hu hr ↦ by
      rw [realJordan_quad_mulVec_inr]
      have h0 : (β ^ 2 - b ℓ ^ 2) * u (e (Sum.inr ⟨ℓ, r⟩)) = 0 := by
        rcases hcase0 with rfl | hgt; · ring
        · rw [hu r hgt, mul_zero]
      rw [h0, zero_add, hif1 u ℓ r (fun _ h ↦ hu _ (by omega)),
        hif2 u ℓ r (fun _ h ↦ hu _ (by omega)), add_zero]
    have hQ_zero_blk : ∀ (β : ℝ) (u : Fin N → ℝ) (ℓ : Fin p),
        (∀ r, u (e (Sum.inr ⟨ℓ, r⟩)) = 0) → ∀ r, (Q β u) (e (Sum.inr ⟨ℓ, r⟩)) = 0 := by
      intro β u ℓ hu r; rw [realJordan_quad_mulVec_inr, hu r, mul_zero, zero_add]
      split_ifs <;> simp [hu]
    let L_diff : List (Fin p) := (Finset.univ.filter fun ℓ : Fin p ↦ b ℓ ≠ b ℓ₀).toList
    let applyDiff : List (Fin p) → Fin N → ℝ := List.foldr (fun ℓ w ↦ (Q (b ℓ) ^ (m ℓ)) w) w₁
    have hL_props : ∀ (L : List (Fin p)), (∀ ℓ ∈ L, b ℓ ≠ b ℓ₀) →
        let u := applyDiff L
        u ∈ W ∧ (∀ k r, u (e (Sum.inl ⟨k, r⟩)) = 0) ∧
        (∀ ℓ ∈ L, ∀ r, u (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
        (∀ ℓ r, s_max < r.1 / 2 → u (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
        (∃ r, r.1 / 2 = s_max ∧ u (e (Sum.inr ⟨ℓ₀, r⟩)) ≠ 0) := fun L ↦ by
      induction L with
      | nil => intro _; exact ⟨hw₁W, hw₁_inl, by simp, hw₁_bound, ⟨y₀.2, hy₀_eq.symm, hw₁_y₀⟩⟩
      | cons ℓ₁ L' ih =>
        intro hL; obtain ⟨huW, hu_inl, hu_L, hu_bnd, r_top, hr_top_s, hr_top_ne⟩ :=
          ih fun ℓ hℓ ↦ hL ℓ (List.mem_cons_of_mem _ hℓ)
        have hb_ne : b ℓ₁ ≠ b ℓ₀ := hL ℓ₁ List.mem_cons_self; set u := applyDiff L'
        have hstep_Q : ∀ d, let w' := (Q (b ℓ₁) ^ d) u
            (∀ k r, w' (e (Sum.inl ⟨k, r⟩)) = 0) ∧ (∀ ℓ ∈ L', ∀ r, w' (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
            (∀ ℓ r, s_max < r.1 / 2 → w' (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
            (∀ r : Fin (2 * m ℓ₁), m ℓ₁ ≤ r.1 / 2 + d → w' (e (Sum.inr ⟨ℓ₁, r⟩)) = 0) ∧
            w' (e (Sum.inr ⟨ℓ₀, r_top⟩)) ≠ 0 := fun d ↦ by
          induction d with
          | zero => exact ⟨hu_inl, hu_L, hu_bnd, fun r hr ↦ by have := r.2; omega, hr_top_ne⟩
          | succ d ihd =>
            obtain ⟨g1, g2, g3, g4, g5⟩ := ihd; set g := (Q (b ℓ₁) ^ d) u
            have hrew : (Q (b ℓ₁) ^ (d + 1)) u = Q (b ℓ₁) g := by rw [pow_succ', mul_apply_eq_comp]
            dsimp only; rw [hrew]
            refine ⟨hQ_inl_zero _ _ g1, fun ℓ hℓ ↦ hQ_zero_blk _ g ℓ (g2 ℓ hℓ),
              fun ℓ r hr ↦ hQ_van _ g ℓ s_max r (Or.inr hr) (g3 ℓ) (le_of_lt hr),
              fun r hr ↦ hQ_van _ g ℓ₁ (m ℓ₁ - (d + 1)) r (Or.inl rfl)
                (fun r' hr' ↦ g4 r' (by omega)) (by omega), ?_⟩
            rw [realJordan_quad_mulVec_inr, hif1 g ℓ₀ r_top (fun _ h ↦ g3 ℓ₀ _ (by omega)),
              hif2 g ℓ₀ r_top (fun _ h ↦ g3 ℓ₀ _ (by omega)), add_zero, add_zero]
            apply mul_ne_zero _ g5; intro hsq; apply hb_ne
            have h1 := hb ℓ₁; have h2 := hb ℓ₀
            nlinarith [sq_nonneg (b ℓ₁ - b ℓ₀), sq_nonneg (b ℓ₁ + b ℓ₀)]
        obtain ⟨s1, s2, s3, s4, s5⟩ := hstep_Q (m ℓ₁)
        refine ⟨hQ_pow (b ℓ₁) (m ℓ₁) huW, s1, ?_, s3, ⟨r_top, hr_top_s, s5⟩⟩
        intro ℓ hℓ r; rcases List.mem_cons.mp hℓ with rfl | hℓ'
        · exact s4 r (by omega)
        · exact s2 ℓ hℓ' r
    obtain ⟨hw₂W, hw₂_inl, hw₂_diff, hw₂_bnd, r_top, hr_top_s, hw₂_top⟩ :=
      hL_props L_diff fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hℓ)).2
    set w₂ := applyDiff L_diff
    have hshift : ∀ d ≤ s_max, let u := (Q (b ℓ₀) ^ d) w₂
        (∀ k r, u (e (Sum.inl ⟨k, r⟩)) = 0) ∧ (∀ ℓ, b ℓ ≠ b ℓ₀ → ∀ r, u (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
        (∀ ℓ r, s_max - d < r.1 / 2 → u (e (Sum.inr ⟨ℓ, r⟩)) = 0) ∧
        (∃ r, r.1 / 2 = s_max - d ∧ u (e (Sum.inr ⟨ℓ₀, r⟩)) ≠ 0) := fun d ↦ by
      induction d with
      | zero =>
        intro _; simp only [pow_zero, one_apply_eq_self, Nat.sub_zero]
        exact ⟨hw₂_inl, fun ℓ hℓ ↦ hw₂_diff ℓ (Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩)), hw₂_bnd, ⟨r_top, hr_top_s, hw₂_top⟩⟩
      | succ d ih =>
        intro hd; obtain ⟨g1, g2, g3, r_cur, hr_cur_s, hr_cur_ne⟩ := ih (by omega)
        set g := (Q (b ℓ₀) ^ d) w₂
        have hrew : (Q (b ℓ₀) ^ (d + 1)) w₂ = Q (b ℓ₀) g := by rw [pow_succ', mul_apply_eq_comp]
        dsimp only; rw [hrew]
        refine ⟨hQ_inl_zero _ _ g1, fun ℓ hℓ ↦ hQ_zero_blk _ g ℓ (g2 ℓ hℓ), fun ℓ r hr ↦ by
          by_cases hbeq : b ℓ = b ℓ₀
          · exact hQ_van _ g ℓ (s_max - d) r (Or.inl hbeq.symm) (g3 ℓ) (by omega)
          · exact hQ_zero_blk _ g ℓ (g2 ℓ hbeq) r, ?_⟩
        have hr_cur_div : r_cur.1 / 2 = s_max - d := hr_cur_s
        have hlt_down : 2 * (s_max - (d + 1)) + (1 - r_cur.1 % 2) < 2 * m ℓ₀ := by
          have := r_cur.2; omega
        let r_down : Fin (2 * m ℓ₀) := ⟨2 * (s_max - (d + 1)) + (1 - r_cur.1 % 2), hlt_down⟩
        refine ⟨r_down, by dsimp [r_down]; omega, ?_⟩
        rw [realJordan_quad_mulVec_inr, sub_self, zero_mul, zero_add]
        have hs1 : r_down.1 / 2 + 1 < m ℓ₀ := by dsimp [r_down]; omega
        simp only [hs1, ↓reduceDIte]
        have hr_down_div : r_down.1 / 2 = s_max - (d + 1) := by dsimp [r_down]; omega
        have hr_down_mod : r_down.1 % 2 = 1 - r_cur.1 % 2 := by dsimp [r_down]; omega
        have hr_cur_mod : 1 - (1 - r_cur.1 % 2) = r_cur.1 % 2 := by
          rcases Nat.mod_two_eq_zero_or_one r_cur.1 with hm | hm <;> simp [hm]
        have hback : (⟨2 * (r_down.1 / 2 + 1) + (1 - r_down.1 % 2),
            by omega⟩ : Fin (2 * m ℓ₀)) = r_cur := by
          ext; dsimp only
          have hsub : s_max - (d + 1) + 1 = s_max - d := by
            rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le' hd)]
          rw [hr_down_div, hr_down_mod, hr_cur_mod, hsub, ← hr_cur_div, Nat.div_add_mod]
        rw [hback, hif2 g ℓ₀ r_down (fun _ h ↦ g3 ℓ₀ _ (by dsimp [r_down] at h; omega)), add_zero]
        apply mul_ne_zero _ hr_cur_ne; split_ifs <;> have := hb ℓ₀ <;> linarith
    obtain ⟨hv_inl, hv_diff, hv_bnd, r_fin, hr_fin_s, hv_fin⟩ := hshift s_max (le_refl _)
    set v := (Q (b ℓ₀) ^ s_max) w₂
    have hv_supp : ∀ idx, v (e idx) ≠ 0 → ∃ (ℓ : Fin p) (r : Fin (2 * m ℓ)),
        idx = Sum.inr ⟨ℓ, r⟩ ∧ b ℓ = b ℓ₀ ∧ r.1 / 2 = 0 := fun idx hne ↦ by
      rcases idx with ⟨k, r⟩ | ⟨ℓ, r⟩
      · exact False.elim (hne (hv_inl k r))
      · refine ⟨ℓ, r, rfl, ?_, ?_⟩
        · by_contra hbeq; exact hne (hv_diff ℓ hbeq r)
        · by_contra hr0; exact hne (hv_bnd ℓ r (by omega))
    refine Or.inr ⟨ℓ₀, v, hQ_pow (b ℓ₀) s_max hw₂W, fun h0 ↦ hv_fin (congr_fun h0 _), ?_, hv_supp⟩
    have hQv : Q (b ℓ₀) v = 0 := by
      ext i; obtain ⟨idx, rfl⟩ := e.surjective i; rcases idx with ⟨k, r⟩ | ⟨ℓ, r⟩
      · exact hQ_inl_zero (b ℓ₀) v hv_inl k r
      · by_cases hbeq : b ℓ = b ℓ₀
        · exact hQ_van _ v ℓ 0 r (Or.inl hbeq.symm) (fun r' hr' ↦ hv_bnd ℓ r' (by omega))
            (Nat.zero_le _)
        · exact hQ_zero_blk _ v ℓ (hv_diff ℓ hbeq) r
    ext i; have h0 : (Q (b ℓ₀) v) i = 0 := congr_fun hQv i
    change ((T ^ 2) v + (b ℓ₀ ^ 2) • v) i = 0 at h0
    simp only [T, J, sq, mul_apply_eq_comp, Matrix.toLin'_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢; linarith

end RealJordanExistence

end Matrix
