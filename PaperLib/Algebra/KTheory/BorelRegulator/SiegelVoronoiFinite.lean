/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import all PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
import Mathlib.Analysis.MeanInequalities
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Siegel–Voronoï Finiteness on Congruence Fundamental Domains

Proves Siegel–Voronoï finiteness for every congruence Siegel cover `C : CongCover F₀ N` (`2 ≤ N`):
only finitely many `VoronoiFace F₀ N` have dual stars intersecting the orbit
`{ archProdToRyshkov q | q ∈ C.fundDom }` (`finite_voronoiFaces_fundDom`), together with finiteness
of the upper order ideal `{ M : VoronoiFace F₀ N | S ≤ M }` (`finite_upper_voronoiFaces`).

The proof establishes a diagonal-times-rational cusp factorization
`cusp_archMat_eq_diag_mul_ratMat` via transvection centralizers, then applies a uniform
Schur-complement upper-block truncation (`cusp_schur_bound`) to trap all Ryshkov argmins over
`C.fundDom` inside a single compact subset of `ryshkovSet F₀ N`.
-/

public noncomputable section

open Filter Function IsDedekindDomain Matrix MeasureTheory Module NumberField Set Submodule
open Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.HermiteOrbitBound
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.MinkowskiTorsionCap
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixGroups NNReal NumberField Pointwise
open scoped RealInnerProductSpace
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

namespace PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite

/-! ### 1. Archimedean Cusp Factorization and Matrix-Family Embedding Helpers -/

private theorem sum_normSq_ge_one_of_ne_zero {F₀ : Type} [Field F₀] [NumberField F₀]
    {x : 𝓞 F₀} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ∑ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2 := by
  classical
  have hprod_ge : (1 : ℝ) ≤ ∏ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ := by
    have hnorm := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := F₀) (E := ℂ)
      (algebraMap (𝓞 F₀) F₀ x)
    have hnorm_int : algebraMap ℤ ℚ (Algebra.norm ℤ x) =
        Algebra.norm ℚ (algebraMap (𝓞 F₀) F₀ x) :=
      (Algebra.norm_localization ℤ (nonZeroDivisors ℤ) x).symm
    have hne : Algebra.norm ℤ x ≠ 0 := by
      intro h0
      have hq : Algebra.norm ℚ (algebraMap (𝓞 F₀) F₀ x) = 0 := by
        rw [← hnorm_int, h0, map_zero]
      exact hx ((IsFractionRing.injective (𝓞 F₀) F₀)
        ((Algebra.norm_eq_zero_iff.mp hq).trans (map_zero _).symm))
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      have habs : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs hne
      exact_mod_cast habs
    have heq : |(Algebra.norm ℤ x : ℝ)| = ∏ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ := by
      have hc : ((Algebra.norm ℤ x : ℝ) : ℂ) = ∏ σ : F₀ →+* ℂ, σ (algebraMap (𝓞 F₀) F₀ x) := by
        rw [Complex.ofReal_intCast, ← map_intCast (algebraMap ℚ ℂ), ← eq_intCast (algebraMap ℤ ℚ),
          hnorm_int]
        let _ : Fintype (F₀ →ₐ[ℚ] ℂ) := minpoly.AlgHom.fintype ℚ F₀ ℂ
        let eRat : (F₀ →ₐ[ℚ] ℂ) ≃ (F₀ →+* ℂ) :=
          { toFun := AlgHom.toRingHom
            invFun := RingHom.toRatAlgHom
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact hnorm.trans (Fintype.prod_equiv eRat _ _ fun _ ↦ rfl)
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hc, norm_prod]
    linarith
  have hd_pos : 0 < (Module.finrank ℚ F₀ : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : (Finset.univ : Finset (F₀ →+* ℂ)).card = Module.finrank ℚ F₀ := by
    rw [Finset.card_univ, NumberField.Embeddings.card F₀ ℂ]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : F₀ →+* ℂ ↦ (Module.finrank ℚ F₀ : ℝ)⁻¹)
    (fun σ : F₀ →+* ℂ ↦ ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr hd_pos.le)
    (by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ hd_pos.ne'])
    (fun _ _ ↦ sq_nonneg _)
  have hprod_rpow : ∀ (s : Finset (F₀ →+* ℂ)) (f : (F₀ →+* ℂ) → ℝ),
      (∀ σ ∈ s, 0 ≤ f σ) →
      (∏ σ ∈ s, f σ) ^ (Module.finrank ℚ F₀ : ℝ)⁻¹ =
        ∏ σ ∈ s, (f σ) ^ (Module.finrank ℚ F₀ : ℝ)⁻¹ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]
  have hgm : (1 : ℝ) ≤
      ∏ σ : F₀ →+* ℂ, (‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2) ^ (Module.finrank ℚ F₀ : ℝ)⁻¹ := by
    rw [← hprod_rpow Finset.univ _ (fun _ _ ↦ sq_nonneg _)]
    have hsq : (1 : ℝ) ≤ ∏ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2 := by
      rw [Finset.prod_pow]
      nlinarith
    exact Real.one_le_rpow hsq (inv_nonneg.mpr hd_pos.le)
  have hsum_eq : ∑ σ : F₀ →+* ℂ, (Module.finrank ℚ F₀ : ℝ)⁻¹ *
      ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2 =
      (Module.finrank ℚ F₀ : ℝ)⁻¹ * ∑ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2 :=
    (Finset.mul_sum ..).symm
  rw [hsum_eq] at hamgm
  have h1le : (1 : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ)⁻¹ *
      ∑ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ x)‖ ^ 2 := hgm.trans hamgm
  have hmul := mul_le_mul_of_nonneg_left h1le hd_pos.le
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
  have hd1 : (1 : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F₀)
  linarith

private theorem comm_transvec_eq_scalar {𝕜 : Type*} [Field 𝕜] {N : ℕ} (hN : 2 ≤ N)
    {T : Matrix (Fin N) (Fin N) 𝕜}
    (hcomm : ∀ (i j : Fin N), i ≠ j →
      T * Matrix.transvection i j (1 : 𝕜) = Matrix.transvection i j (1 : 𝕜) * T) :
    T = (T ⟨0, by omega⟩ ⟨0, by omega⟩) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
  have hsingle : ∀ (i j : Fin N), i ≠ j →
      T * Matrix.single i j (1 : 𝕜) = Matrix.single i j (1 : 𝕜) * T := fun i j hij ↦ by
    have hc := hcomm i j hij
    simp only [Matrix.transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul] at hc
    exact add_left_cancel hc
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    by_cases hr0 : r = ⟨0, by omega⟩
    · rw [hr0]
    · have hc := congrFun (congrFun (hsingle ⟨0, by omega⟩ r (Ne.symm hr0)) ⟨0, by omega⟩) r
      simp only [Matrix.mul_apply, Matrix.single_apply, true_and, and_true, mul_ite, mul_one,
        mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hc
      exact hc.symm
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hrc, smul_eq_mul, mul_zero]
    have hc := congrFun (congrFun (hsingle c r (Ne.symm hrc)) r) r
    simp only [Matrix.mul_apply, Matrix.single_apply, Ne.symm hrc, false_and, and_true, mul_ite,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_const_zero,
      Finset.mem_univ, ↓reduceIte] at hc
    exact hc

private theorem cusp_archMat_factor {F₀ 𝕜 : Type} [Field F₀] [Field 𝕜] {N : ℕ} (hN : 2 ≤ N)
    (φ : F₀ →+* 𝕜) (ratM : GL (Fin N) F₀) (sc : Fin N → 𝕜ˣ) (A : GL (Fin N) 𝕜)
    (hEntry : ∀ (γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) (r c : Fin N),
      ((A * Matrix.GeneralLinearGroup.map (φ.comp (algebraMap (𝓞 F₀) F₀)) γ.toGL * A⁻¹ :
          GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) r c =
        (sc r : 𝕜) * φ (((ratM * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL *
          ratM⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) r c) * ((sc c)⁻¹ : 𝕜)) :
    ∃ μ : Fin N → 𝕜ˣ, (A : Matrix (Fin N) (Fin N) 𝕜) =
      Matrix.diagonal (fun i ↦ (μ i : 𝕜)) *
        (Matrix.GeneralLinearGroup.map φ ratM : Matrix (Fin N) (Fin N) 𝕜) := by
  let D : GL (Fin N) 𝕜 := TauCeti.diagGL sc
  let R : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.map φ ratM
  let T : GL (Fin N) 𝕜 := R⁻¹ * D⁻¹ * A
  have hcomm : ∀ (i j : Fin N), i ≠ j →
      T.val * Matrix.transvection i j (1 : 𝕜) = Matrix.transvection i j (1 : 𝕜) * T.val := by
    intro i j hij
    let γ : Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀) :=
      ⟨Matrix.transvection i j 1, Matrix.det_transvection_of_ne i j hij 1⟩
    let γk : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.map (φ.comp (algebraMap (𝓞 F₀) F₀)) γ.toGL
    have hconj : A * γk * A⁻¹ = D * R * γk * (D * R)⁻¹ := by
      apply Units.ext; ext r c
      rw [hEntry γ r c]
      have hD : D.val = Matrix.diagonal (fun l ↦ (sc l : 𝕜)) := TauCeti.diagGL_coe sc
      have hDi : (D⁻¹).val = Matrix.diagonal (fun l ↦ ((sc l)⁻¹ : 𝕜)) := by
        have h1 : (D⁻¹).val * D.val = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        calc (D⁻¹).val = (D⁻¹).val * 1 := (Matrix.mul_one _).symm
          _ = (D⁻¹).val * (D.val * Matrix.diagonal (fun l ↦ ((sc l)⁻¹ : 𝕜))) := by
              rw [hD]; congr 1
              ext u v; simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
                Matrix.one_apply]; split_ifs <;> simp
          _ = ((D⁻¹).val * D.val) * Matrix.diagonal (fun l ↦ ((sc l)⁻¹ : 𝕜)) := by
              rw [Matrix.mul_assoc]
          _ = _ := by rw [h1, Matrix.one_mul]
      have hmul : ((D * R * γk * (D * R)⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) r c =
          (sc r : 𝕜) * ((R * γk * R⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) r c *
            ((sc c)⁻¹ : 𝕜) := by
        rw [_root_.mul_inv_rev, show D * R * γk * (R⁻¹ * D⁻¹) = D * (R * γk * R⁻¹) * D⁻¹ by group,
          Units.val_mul, Units.val_mul, hD, hDi, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [hmul]; congr 2
      have hmap : R * γk * R⁻¹ = Matrix.GeneralLinearGroup.map φ
          (ratM * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) γ.toGL * ratM⁻¹) := by
        rw [map_mul, map_mul, map_inv]; rfl
      rw [hmap]; rfl
    have hTγ : T * γk = γk * T := by
      have h1 : (D * R)⁻¹ * (A * γk * A⁻¹) * A = (D * R)⁻¹ * (D * R * γk * (D * R)⁻¹) * A := by
        rw [hconj]
      have hL : (D * R)⁻¹ * (A * γk * A⁻¹) * A = T * γk := by
        dsimp only [T]; rw [_root_.mul_inv_rev]; group
      have hR : (D * R)⁻¹ * (D * R * γk * (D * R)⁻¹) * A = γk * T := by
        dsimp only [T]; rw [_root_.mul_inv_rev]; group
      rwa [hL, hR] at h1
    have hγ_val : (γk : Matrix (Fin N) (Fin N) 𝕜) = Matrix.transvection i j (1 : 𝕜) := by
      ext p q
      change φ (algebraMap (𝓞 F₀) F₀ (Matrix.transvection i j 1 p q)) = _
      simp only [Matrix.transvection, Matrix.add_apply, map_add, Matrix.one_apply,
        Matrix.single_apply]
      by_cases hpq : p = q <;> by_cases hpi : p = i <;>
        by_cases hqj : q = j <;> simp [hpq, hpi, hqj]
    have h2 : T.val * (γk : Matrix (Fin N) (Fin N) 𝕜) = (γk : Matrix (Fin N) (Fin N) 𝕜) * T.val :=
      by simpa only [Units.val_mul] using congrArg Units.val hTγ
    rwa [hγ_val] at h2
  have hT_sc := comm_transvec_eq_scalar hN hcomm
  set lam : 𝕜 := T.val ⟨0, by omega⟩ ⟨0, by omega⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have hT0 : T.val = 0 := by rw [hT_sc, h0, zero_smul]
    have h1 : (1 : Matrix (Fin N) (Fin N) 𝕜) = 0 := by
      rw [← Units.val_one, ← mul_inv_cancel T, Units.val_mul, hT0, Matrix.zero_mul]
    exact one_ne_zero (congrFun (congrFun h1 ⟨0, by omega⟩) ⟨0, by omega⟩)
  refine ⟨fun i ↦ Units.mk0 lam hlam_ne * sc i, ?_⟩
  have hA_eq : A.val = D.val * R.val * T.val := by
    have h1 : A = D * R * T := by dsimp only [T]; group
    rw [h1, Units.val_mul, Units.val_mul]
  change A.val = _
  rw [hA_eq, hT_sc, Matrix.mul_smul, Matrix.mul_one, ← Matrix.smul_mul]
  congr 1; rw [TauCeti.diagGL_coe]; ext i j; simp [Matrix.diagonal_apply]

private theorem cusp_archMat_eq_diag_mul_ratMat {F₀ : Type} [Field F₀] [NumberField F₀]
    {N : ℕ} (hN : 2 ≤ N) (C : CongCover F₀ N) (a : Fin C.numCusps) :
    ∃ (μR : RealPlace F₀ → Fin N → ℝˣ) (μC : ComplexPlace F₀ → Fin N → ℂˣ),
      (∀ w : RealPlace F₀, ((C.archMat a).1 w).1 =
        Matrix.diagonal (fun i ↦ (μR w i : ℝ)) *
          (Matrix.GeneralLinearGroup.map (realFieldHom w) (C.ratMat a) : Matrix _ _ ℝ)) ∧
      (∀ w : ComplexPlace F₀, ((C.archMat a).2 w).1 =
        Matrix.diagonal (fun i ↦ (μC w i : ℂ)) *
          (Matrix.GeneralLinearGroup.map (cpxFieldHom w) (C.ratMat a) : Matrix _ _ ℂ)) := by
  choose μR hμR using fun w : RealPlace F₀ ↦
    cusp_archMat_factor hN (realFieldHom w) (C.ratMat a) (C.realScale a w)
      ((C.archMat a).1 w).toGL (fun γ r c ↦ C.realEntry a a γ w r c)
  choose μC hμC using fun w : ComplexPlace F₀ ↦
    cusp_archMat_factor hN (cpxFieldHom w) (C.ratMat a) (C.cpxScale a w)
      ((C.archMat a).2 w).toGL (fun γ r c ↦ C.cpxEntry a a γ w r c)
  exact ⟨μR, μC, hμR, hμC⟩


private def embedMat {F₀ : Type} [Field F₀] {N : ℕ}
    (AR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ)
    (AC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ)
    (σ : F₀ →+* ℂ) : Matrix (Fin N) (Fin N) ℂ := by
  classical
  exact if hR : (InfinitePlace.mk σ).IsReal then
    (AR ⟨InfinitePlace.mk σ, hR⟩).map Complex.ofRealHom
  else if σ = cpxFieldHom ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ then
    AC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
  else
    (AC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩).map (starRingEnd ℂ)

private theorem embedMat_conj {F₀ : Type} [Field F₀] {N : ℕ}
    (AR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ)
    (AC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ) (σ : F₀ →+* ℂ) :
    embedMat AR AC (ComplexEmbedding.conjugate σ) = (embedMat AR AC σ).map (starRingEnd ℂ) := by
  classical
  unfold embedMat
  have hmk := InfinitePlace.mk_conjugate_eq σ
  by_cases hR : (InfinitePlace.mk σ).IsReal
  · have hR' : (InfinitePlace.mk (ComplexEmbedding.conjugate σ)).IsReal := hmk.symm ▸ hR
    rw [dite_eq_left hR', dite_eq_left hR]
    have hs : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate σ), hR'⟩ : RealPlace F₀) =
        ⟨InfinitePlace.mk σ, hR⟩ := Subtype.ext hmk
    rw [hs]; ext i j; simp
  · have hR' : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate σ)).IsReal := hmk.symm ▸ hR
    rw [dite_eq_right hR', dite_eq_right hR]
    let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
    have hs : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate σ),
        InfinitePlace.not_isReal_iff_isComplex.mp hR'⟩ : ComplexPlace F₀) = w := Subtype.ext hmk
    change (if ComplexEmbedding.conjugate σ = cpxFieldHom _ then AC _ else (AC _).map _) = _
    rw [hs]
    rcases emb_eq_cpxFieldHom_or_conj σ w.2 with hσ | hσ
    · have hne : ComplexEmbedding.conjugate σ ≠ cpxFieldHom w := fun h ↦
        cpxFieldHom_ne_conj w (hσ ▸ h)
      rw [ite_eq_right hne, ite_eq_left hσ]
    · have hcc : ComplexEmbedding.conjugate σ = cpxFieldHom w := by
        rw [hσ]; ext x; change starRingEnd ℂ (starRingEnd ℂ (cpxFieldHom w x)) = _; simp
      have hne : σ ≠ cpxFieldHom w := fun h ↦
        cpxFieldHom_ne_conj w (hσ.symm.trans h)
      rw [ite_eq_left hcc, ite_eq_right hne]
      ext i j; simp [w]

private theorem embedMat_mul {F₀ : Type} [Field F₀] {N : ℕ}
    (AR BR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ)
    (AC BC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ) (σ : F₀ →+* ℂ) :
    embedMat AR AC σ * embedMat BR BC σ =
      embedMat (fun w ↦ AR w * BR w) (fun w ↦ AC w * BC w) σ := by
  classical
  unfold embedMat
  split_ifs with hR hEq
  · exact Matrix.map_mul.symm
  · rfl
  · exact Matrix.map_mul.symm

private theorem embedMat_one {F₀ : Type} [Field F₀] {N : ℕ} (σ : F₀ →+* ℂ) :
    embedMat (F₀ := F₀) (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℝ))
      (fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ)) σ = 1 := by
  classical
  unfold embedMat
  split_ifs with hR hEq
  · exact (Complex.ofRealHom.mapMatrix).map_one
  · rfl
  · ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private theorem posDef_entry_le_of_diag_le {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.PosDef) {B : ℝ} (hB : 0 ≤ B) (hdiag : ∀ k, (M k k).re ≤ B) (i j : Fin N) :
    ‖M i j‖ ≤ B := by
  by_cases h0 : M i j = 0
  · rw [h0, norm_zero]; exact hB
  · let β : ℂ := star (M i j) / (‖M i j‖ : ℂ)
    let x : Fin N → ℂ := fun l ↦ (if l = i then (1 : ℂ) else 0) + (if l = j then -β else 0)
    have hnn : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
      if hx : x = 0 then by simp [hx]
      else (Complex.lt_def.mp (hM.dotProduct_mulVec_pos hx)).1.le
    have hβ_norm : ‖β‖ = 1 := by
      dsimp only [β]
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (norm_pos_iff.mpr h0), div_self (norm_pos_iff.mpr h0).ne']
    have hβ_mul : M i j * β = (‖M i j‖ : ℂ) := by
      dsimp only [β]
      rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _
          (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr h0).ne')]
    have hji : M j i = star (M i j) := by
      have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A j i) hM.1.eq
      simpa [Matrix.conjTranspose_apply] using hij.symm
    have heval : (star x ⬝ᵥ (M *ᵥ x)).re = (M i i).re + (M j j).re - 2 * ‖M i j‖ := by
      have hdot : star x ⬝ᵥ (M *ᵥ x) =
          M i i + (star (-β) * (-β)) * M j j + M i j * (-β) + star (-β) * M j i := by
        have hx_star : ∀ l : Fin N, star (x l) =
            (if l = i then (1 : ℂ) else 0) + (if l = j then star (-β) else 0) := fun l ↦ by
          dsimp only [x]; rw [star_add]
          congr 1 <;> split_ifs <;> simp
        simp only [dotProduct, mulVec, Pi.star_apply, hx_star, x, add_mul, mul_add,
          Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hdot, hji]
      have hsβ : star (-β) * (-β) = (1 : ℂ) := by
        rw [star_neg, neg_mul_neg, Complex.star_def, Complex.conj_mul', hβ_norm,
          Complex.ofReal_one, one_pow]
      have hconj_term : star (-β) * star (M i j) = -((‖M i j‖ : ℂ)) := by
        rw [star_neg, neg_mul, ← star_mul, hβ_mul, Complex.star_def, Complex.conj_ofReal]
      rw [hsβ, one_mul, mul_neg, hβ_mul, hconj_term]
      simp [Complex.add_re]
      ring
    rw [heval] at hnn
    linarith [hdiag i, hdiag j]

private theorem norm_le_of_entry_le {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) {y : ↥(hermSubspace F₀ N)} {B_y : ℝ} (hBy : 0 ≤ B_y)
    (hY_ent_le : ∀ σ i j, ‖fromHerm y σ i j‖ ≤ B_y) :
    ‖y‖ ≤ ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y + 1 := by
  have hnorm_sq : ‖y‖ ^ 2 ≤ ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y ^ 2 := by
    change ‖y.1‖ ^ 2 ≤ _
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p : Fin (Module.finrank ℚ F₀) × Fin N × Fin N × Fin 2, ‖y.1.ofLp p‖ ^ 2
        ≤ ∑ _p : Fin (Module.finrank ℚ F₀) × Fin N × Fin N × Fin 2, B_y ^ 2 := by
          refine Finset.sum_le_sum fun ⟨s, i, j, b⟩ _ ↦ ?_
          have hent := hY_ent_le (embFinEquiv F₀ s) i j
          have hcoord : |y.1.ofLp (s, i, j, b)| ≤ ‖fromHerm y (embFinEquiv F₀ s) i j‖ := by
            fin_cases b
            · have hre : (fromHerm y (embFinEquiv F₀ s) i j).re = y.1.ofLp (s, i, j, 0) := by
                change y.1.ofLp ((embFinEquiv F₀).symm (embFinEquiv F₀ s), i, j, 0) = _
                rw [Equiv.symm_apply_apply]
              exact hre ▸ Complex.abs_re_le_norm (fromHerm y (embFinEquiv F₀ s) i j)
            · have him : (fromHerm y (embFinEquiv F₀ s) i j).im = y.1.ofLp (s, i, j, 1) := by
                change y.1.ofLp ((embFinEquiv F₀).symm (embFinEquiv F₀ s), i, j, 1) = _
                rw [Equiv.symm_apply_apply]
              exact him ▸ Complex.abs_im_le_norm (fromHerm y (embFinEquiv F₀ s) i j)
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord.trans hent) 2
      _ = ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
  have hD_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2 := by
    have h1 : (1 : ℝ) ≤ (Module.finrank ℚ F₀ : ℝ) := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := F₀)
    have h2 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hsq_le : ‖y‖ ^ 2 ≤ (((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y + 1) ^ 2 := by
    have hD_sq : ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) ≤
        ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) ^ 2 := by nlinarith
    have h1 : ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y ^ 2 ≤
        (((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) * B_y) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hD_sq (sq_nonneg B_y)
    nlinarith [hnorm_sq, h1, mul_nonneg (by linarith : (0 : ℝ) ≤
      (Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) hBy]
  nlinarith [norm_nonneg y, mul_nonneg (by linarith : (0 : ℝ) ≤
    (Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) hBy]

private theorem cusp_schur_bound {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ} (hN : 2 ≤ N)
    (C : CongCover F₀ N) (a : Fin C.numCusps) :
    ∃ R : ℝ, ∀ q : ArchProd F₀ N,
      C.archMat a * q ∈ BalSiegel F₀ N C.ratioParam C.unipParam C.balParam →
      ∀ y ∈ ryshkovArgmin F₀ (archProdToRyshkov q).1, ‖y‖ ≤ R := by
  classical
  have hN1 : 1 ≤ N := by omega
  obtain ⟨μR, μC, hμR, hμC⟩ := cusp_archMat_eq_diag_mul_ratMat hN C a
  choose P_int hP_int using fun i j : Fin N ↦ (C.natClear a i j).1
  let Pmat : Matrix (Fin N) (Fin N) (𝓞 F₀) := Matrix.of P_int
  have hP_eq : (Pmat.map (algebraMap (𝓞 F₀) F₀)) =
      (C.natDenom a : F₀) • (C.ratMat a : Matrix (Fin N) (Fin N) F₀) := Matrix.ext fun i j ↦ by
    simpa [Pmat] using (hP_int i j).symm
  let μEmb : (F₀ →+* ℂ) → Fin N → ℂ := fun σ i ↦
    if hR : (InfinitePlace.mk σ).IsReal then (μR ⟨InfinitePlace.mk σ, hR⟩ i : ℝ)
    else if σ = cpxFieldHom ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ then
      (μC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ i : ℂ)
    else star (μC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩ i : ℂ)
  have hμ_ne : ∀ σ i, μEmb σ i ≠ 0 := fun σ i ↦ by
    unfold μEmb
    split_ifs with hR hEq
    · exact Complex.ofReal_ne_zero.mpr (μR _ i).ne_zero
    · exact (μC _ i).ne_zero
    · exact star_ne_zero.mpr (μC _ i).ne_zero
  let θEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    embedMat (fun w ↦ ((C.archMat a).1 w).1) (fun w ↦ ((C.archMat a).2 w).1)
  let θInvEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    embedMat (fun w ↦ (((C.archMat a)⁻¹).1 w).1) (fun w ↦ (((C.archMat a)⁻¹).2 w).1)
  have hθ_eq : ∀ σ,
      θEmb σ = Matrix.diagonal (μEmb σ) * (C.ratMat a : Matrix _ _ F₀).map σ := fun σ ↦ by
    dsimp only [θEmb, embedMat, μEmb]
    split_ifs with hR hEq
    · have hσ := emb_eq_realFieldHom σ hR
      rw [hμR ⟨InfinitePlace.mk σ, hR⟩, Matrix.map_mul]
      congr 1
      · ext i j; by_cases hij : i = j <;> simp [hij]
      · ext i j
        change Complex.ofRealHom (realFieldHom ⟨InfinitePlace.mk σ, hR⟩ ((C.ratMat a).val i j)) =
          σ ((C.ratMat a).val i j)
        exact (congrFun (congrArg DFunLike.coe hσ) ((C.ratMat a).val i j)).symm
    · rw [hμC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩]
      congr 1; ext i j
      change cpxFieldHom ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
          ((C.ratMat a).val i j) = σ ((C.ratMat a).val i j)
      exact (congrFun (congrArg DFunLike.coe hEq) ((C.ratMat a).val i j)).symm
    · let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      have hσ : σ = ComplexEmbedding.conjugate (cpxFieldHom w) :=
        (emb_eq_cpxFieldHom_or_conj σ w.2).resolve_left hEq
      rw [hμC w, Matrix.map_mul]
      congr 1
      · ext i j; by_cases hij : i = j <;> simp [hij, w]
      · ext i j
        change starRingEnd ℂ (cpxFieldHom w ((C.ratMat a).val i j)) = σ ((C.ratMat a).val i j)
        exact (congrFun (congrArg DFunLike.coe hσ) ((C.ratMat a).val i j)).symm
  have hθ_conj : ∀ σ, θEmb (ComplexEmbedding.conjugate σ) = (θEmb σ).map (starRingEnd ℂ) :=
    embedMat_conj _ _
  have hθInv_conj : ∀ σ, θInvEmb (ComplexEmbedding.conjugate σ) = (θInvEmb σ).map (starRingEnd ℂ) :=
    embedMat_conj _ _
  have hθ_mul : ∀ σ, θEmb σ * θInvEmb σ = 1 ∧ θInvEmb σ * θEmb σ = 1 := fun σ ↦ by
    refine ⟨?_, ?_⟩
    · rw [embedMat_mul]
      have hR : (fun w ↦ ((C.archMat a).1 w).1 * (((C.archMat a)⁻¹).1 w).1) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change ((C.archMat a * (C.archMat a)⁻¹).1 w).1 = 1
          rw [mul_inv_cancel]; rfl
      have hC : (fun w ↦ ((C.archMat a).2 w).1 * (((C.archMat a)⁻¹).2 w).1) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change ((C.archMat a * (C.archMat a)⁻¹).2 w).1 = 1
          rw [mul_inv_cancel]; rfl
      rw [hR, hC, embedMat_one]
    · rw [embedMat_mul]
      have hR : (fun w ↦ (((C.archMat a)⁻¹).1 w).1 * ((C.archMat a).1 w).1) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change (((C.archMat a)⁻¹ * C.archMat a).1 w).1 = 1
          rw [inv_mul_cancel]; rfl
      have hC : (fun w ↦ (((C.archMat a)⁻¹).2 w).1 * ((C.archMat a).2 w).1) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change (((C.archMat a)⁻¹ * C.archMat a).2 w).1 = 1
          rw [inv_mul_cancel]; rfl
      rw [hR, hC, embedMat_one]
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (F₀ →+* ℂ))
  have hpair_ne : (Finset.univ : Finset ((F₀ →+* ℂ) × Fin N)).Nonempty :=
    ⟨(σ₀, ⟨0, hN1⟩), Finset.mem_univ _⟩
  let cmin : ℝ := Finset.univ.inf' hpair_ne fun p : (F₀ →+* ℂ) × Fin N ↦
    ((C.natDenom a : ℝ) ^ 2)⁻¹ * ‖μEmb p.1 p.2‖ ^ 2
  have hcmin_pos : 0 < cmin := (Finset.lt_inf'_iff hpair_ne).mpr fun p _ ↦
    mul_pos (inv_pos.mpr (sq_pos_of_pos (Nat.cast_pos.mpr (C.natPos a))))
      (sq_pos_of_pos (norm_pos_iff.mpr (hμ_ne p.1 p.2)))
  let α : ℝ := cmin⁻¹
  have hα_pos : 0 < α := inv_pos.mpr hcmin_pos
  have hθ_ent_bdd : ∃ C_θ : ℝ, 0 ≤ C_θ ∧ ∀ σ i j, ‖θEmb σ i j‖ ≤ C_θ := by
    let S : Finset ((F₀ →+* ℂ) × Fin N × Fin N) := Finset.univ
    refine ⟨∑ p ∈ S, ‖θEmb p.1 p.2.1 p.2.2‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      fun σ i j ↦ ?_⟩
    exact Finset.single_le_sum (f := fun p : (F₀ →+* ℂ) × Fin N × Fin N ↦ ‖θEmb p.1 p.2.1 p.2.2‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (σ, i, j))
  obtain ⟨C_θ, hCθ_nn, hθ_ent⟩ := hθ_ent_bdd
  have hB_pos : 0 < C.balParam := lt_of_lt_of_le zero_lt_one C.oneLeBal
  let c₁ : ℝ := min C.ratioParam 1
  have hc₁_pos : 0 < c₁ := lt_min C.posRatio zero_lt_one
  have hc₁_le1 : c₁ ≤ 1 := min_le_right C.ratioParam 1
  have hc₁_le : c₁ ≤ C.ratioParam := min_le_left C.ratioParam 1
  have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ F₀ : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let C_Z : ℝ := α * ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) * C.balParam ^ 4 * c₁ ^ (-(2 * N : ℤ)))
  have hCZ_pos : 0 < C_Z := by positivity
  let C_U : ℝ := (1 + C.unipParam) ^ N
  have hCU_nn : 0 ≤ C_U := by have := C.nonnegUnip; positivity
  let C_W : ℝ := (N : ℝ) * C_U * C_θ
  let R : ℝ := ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) ^ 2 * 2) *
    ((N : ℝ) ^ 2 * C_W ^ 2 * C_Z) + 1
  refine ⟨R, fun q hq_bal y hy ↦ ?_⟩
  obtain ⟨t, ht_pos, ht_rat, _, hR_iw, hC_iw⟩ := hq_bal
  choose uR dR kR huR huMR hdR_pos hdR_rat hdR_bal hkR hxR using hR_iw
  choose uC dC kC huC huMC hdC_pos hdC_rat hdC_bal hkC hxC using hC_iw
  let uEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    embedMat (fun w ↦ (uR w : Matrix _ _ ℝ)) (fun w ↦ (uC w : Matrix _ _ ℂ))
  let uInvEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ :=
    embedMat (fun w ↦ (((uR w)⁻¹ : GL (Fin N) ℝ) : Matrix _ _ ℝ))
      (fun w ↦ (((uC w)⁻¹ : GL (Fin N) ℂ) : Matrix _ _ ℂ))
  let dEmb : (F₀ →+* ℂ) → Fin N → ℝ := fun σ ↦
    if hR : (InfinitePlace.mk σ).IsReal then dR ⟨InfinitePlace.mk σ, hR⟩
    else dC ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
  have hu_conj : ∀ σ, uEmb (ComplexEmbedding.conjugate σ) = (uEmb σ).map (starRingEnd ℂ) :=
    embedMat_conj _ _
  have huInv_conj : ∀ σ, uInvEmb (ComplexEmbedding.conjugate σ) = (uInvEmb σ).map (starRingEnd ℂ) :=
    embedMat_conj _ _
  have hu_mul_inv : ∀ σ, uEmb σ * uInvEmb σ = 1 ∧ uInvEmb σ * uEmb σ = 1 := fun σ ↦ by
    refine ⟨?_, ?_⟩
    · rw [embedMat_mul]
      have hR : (fun w ↦ (uR w : Matrix (Fin N) (Fin N) ℝ) *
          (((uR w)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ)) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change ((uR w * (uR w)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = 1
          rw [mul_inv_cancel]; rfl
      have hC : (fun w ↦ (uC w : Matrix (Fin N) (Fin N) ℂ) *
          (((uC w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change ((uC w * (uC w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1
          rw [mul_inv_cancel]; rfl
      rw [hR, hC, embedMat_one]
    · rw [embedMat_mul]
      have hR : (fun w ↦ (((uR w)⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *
          (uR w : Matrix (Fin N) (Fin N) ℝ)) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change (((uR w)⁻¹ * uR w : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = 1
          rw [inv_mul_cancel]; rfl
      have hC : (fun w ↦ (((uC w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) *
          (uC w : Matrix (Fin N) (Fin N) ℂ)) = fun _ ↦ 1 :=
        funext fun w ↦ by
          change (((uC w)⁻¹ * uC w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1
          rw [inv_mul_cancel]; rfl
      rw [hR, hC, embedMat_one]
  have huInv_ut : ∀ σ, (uInvEmb σ).IsUpperUnitriangular := fun σ ↦ by
    unfold uInvEmb embedMat
    split_ifs with hR hEq
    · let w : RealPlace F₀ := ⟨InfinitePlace.mk σ, hR⟩
      have ht := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huR w))
      rw [Matrix.isUpperUnitriangular_def] at ht ⊢
      exact ⟨fun i j hji ↦ by
          change Complex.ofRealHom (((uR w)⁻¹ : GL (Fin N) ℝ).1 i j) = 0
          rw [ht.1 hji, map_zero],
        fun i ↦ by
          change Complex.ofRealHom (((uR w)⁻¹ : GL (Fin N) ℝ).1 i i) = 1
          rw [ht.2 i, map_one]⟩
    · let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      exact TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huC w))
    · let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      have ht := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huC w))
      rw [Matrix.isUpperUnitriangular_def] at ht ⊢
      exact ⟨fun i j hji ↦ by
          change (starRingEnd ℂ) (((uC w)⁻¹ : GL (Fin N) ℂ).1 i j) = 0
          rw [ht.1 hji, map_zero],
        fun i ↦ by
          change (starRingEnd ℂ) (((uC w)⁻¹ : GL (Fin N) ℂ).1 i i) = 1
          rw [ht.2 i, map_one]⟩
  have huInv_ent : ∀ σ i j, ‖uInvEmb σ i j‖ ≤ C_U := fun σ i j ↦ by
    unfold uInvEmb embedMat
    split_ifs with hR hEq
    · let w : RealPlace F₀ := ⟨InfinitePlace.mk σ, hR⟩
      have ht := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huR w))
      have hle := Dynamics.norm_inv_upperUnitriangular_le (huR w) C.nonnegUnip (huMR w)
      change ‖(((uR w)⁻¹ : GL (Fin N) ℝ).1 i j : ℂ)‖ ≤ C_U
      rw [Complex.norm_real]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hle i j hij
      · rw [ht.apply_diag i, norm_one]; exact one_le_pow₀ (by linarith [C.nonnegUnip])
      · rw [ht.isUpperTriangular hji, norm_zero]; positivity
    · let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      have ht := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huC w))
      have hle := Dynamics.norm_inv_upperUnitriangular_le (huC w) C.nonnegUnip (huMC w)
      change ‖(((uC w)⁻¹ : GL (Fin N) ℂ).1 i j)‖ ≤ C_U
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hle i j hij
      · rw [ht.apply_diag i, norm_one]; exact one_le_pow₀ (by linarith [C.nonnegUnip])
      · rw [ht.isUpperTriangular hji, norm_zero]; positivity
    · let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      have ht := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem (huC w))
      have hle := Dynamics.norm_inv_upperUnitriangular_le (huC w) C.nonnegUnip (huMC w)
      change ‖starRingEnd ℂ (((uC w)⁻¹ : GL (Fin N) ℂ).1 i j)‖ ≤ C_U
      rw [Complex.norm_conj]
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hle i j hij
      · rw [ht.apply_diag i, norm_one]; exact one_le_pow₀ (by linarith [C.nonnegUnip])
      · rw [ht.isUpperTriangular hji, norm_zero]; positivity
  let WEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ := fun σ ↦ θInvEmb σ * uEmb σ
  let WInvEmb : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ := fun σ ↦ uInvEmb σ * θEmb σ
  have hW_mul : ∀ σ, WEmb σ * WInvEmb σ = 1 ∧ WInvEmb σ * WEmb σ = 1 := fun σ ↦ by
    dsimp only [WEmb, WInvEmb]
    refine ⟨?_, ?_⟩
    · calc θInvEmb σ * uEmb σ * (uInvEmb σ * θEmb σ)
          = θInvEmb σ * (uEmb σ * uInvEmb σ) * θEmb σ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hu_mul_inv σ).1, Matrix.mul_one, (hθ_mul σ).2]
    · calc uInvEmb σ * θEmb σ * (θInvEmb σ * uEmb σ)
          = uInvEmb σ * (θEmb σ * θInvEmb σ) * uEmb σ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hθ_mul σ).1, Matrix.mul_one, (hu_mul_inv σ).2]
  have hW_conj : ∀ σ, WEmb (ComplexEmbedding.conjugate σ) = (WEmb σ).map (starRingEnd ℂ) :=
    fun σ ↦ by dsimp only [WEmb]; rw [hθInv_conj, hu_conj, Matrix.map_mul]
  have hWInv_conj : ∀ σ, WInvEmb (ComplexEmbedding.conjugate σ) = (WInvEmb σ).map (starRingEnd ℂ) :=
    fun σ ↦ by dsimp only [WInvEmb]; rw [huInv_conj, hθ_conj, Matrix.map_mul]
  have hWInv_ent : ∀ σ i j, ‖WInvEmb σ i j‖ ≤ C_W := fun σ i j ↦ by
    dsimp only [WInvEmb]
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l : Fin N, ‖uInvEmb σ i l * θEmb σ l j‖
        ≤ ∑ _l : Fin N, (C_U * C_θ) := Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (huInv_ent σ i l) (hθ_ent σ l j) (norm_nonneg _) (by positivity)
      _ = C_W := by simp [Finset.sum_const, nsmul_eq_mul, C_W, mul_assoc]
  have hd_bal : ∀ σ i, C.balParam⁻¹ * t i ≤ dEmb σ i ∧ dEmb σ i ≤ C.balParam * t i := fun σ i ↦ by
    unfold dEmb
    split_ifs with hR
    · exact hdR_bal _ i
    · exact hdC_bal _ i
  have hQ_eq : ∀ σ, fromHerm (archProdToRyshkov q).1 σ =
      WEmb σ * Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * (WEmb σ)ᴴ := fun σ ↦ by
    have hdiag_sq : ∀ {𝕜 : Type} [RCLike 𝕜] (d : Fin N → ℝ),
        Matrix.diagonal (fun i ↦ (d i : 𝕜)) * (Matrix.diagonal (fun i ↦ (d i : 𝕜)))ᴴ =
          Matrix.diagonal (fun i ↦ ((d i ^ 2 : ℝ) : 𝕜)) := fun {𝕜} _ d ↦ by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.diagonal_conjTranspose, sq, RCLike.ofReal_mul]
      · simp [Matrix.diagonal_conjTranspose, hij]
    change fromHerm (archHermToRyshkov F₀ N (archConeAct q (archConeBasepoint F₀ N)).1) σ = _
    rw [fromHerm_archHermToRyshkov]
    change (if hR : (InfinitePlace.mk σ).IsReal then
        (((archConeAct q (archConeBasepoint F₀ N)).1.1 ⟨InfinitePlace.mk σ, hR⟩).1).map
          Complex.ofReal
      else
        let w : ComplexPlace F₀ :=
          ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
        if σ = cpxFieldHom w then ((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1
        else (((archConeAct q (archConeBasepoint F₀ N)).1.2 w).1).map star) = _
    unfold WEmb θInvEmb uEmb embedMat dEmb
    by_cases hR : (InfinitePlace.mk σ).IsReal
    · rw [dite_eq_left hR, dite_eq_left hR, dite_eq_left hR, dite_eq_left hR]
      let w : RealPlace F₀ := ⟨InfinitePlace.mk σ, hR⟩
      have hkU : (kR w : Matrix (Fin N) (Fin N) ℝ) * (kR w : Matrix (Fin N) (Fin N) ℝ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp
          (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp (hkR w))
      have hqw : (q.1 w).1 = (((C.archMat a)⁻¹).1 w).1 * ((C.archMat a * q).1 w).1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul]
        change (q.1 w).1 = (((C.archMat a)⁻¹ * (C.archMat a * q)).1 w).1
        rw [inv_mul_cancel_left]
      have hreal : (q.1 w).1 * (1 : Matrix (Fin N) (Fin N) ℝ) * (q.1 w).1ᴴ =
          ((((C.archMat a)⁻¹).1 w).1 * (uR w : Matrix _ _ ℝ)) *
            Matrix.diagonal (fun i ↦ dR w i ^ 2) *
            ((((C.archMat a)⁻¹).1 w).1 * (uR w : Matrix _ _ ℝ))ᴴ := by
        rw [Matrix.mul_one, hqw, hxR w, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        have h1 : (((C.archMat a)⁻¹).1 w).1 * ((uR w : Matrix _ _ ℝ) *
              Matrix.diagonal (fun i ↦ dR w i) * (kR w : Matrix _ _ ℝ)) *
              ((kR w : Matrix _ _ ℝ)ᴴ *
                ((Matrix.diagonal (fun i ↦ dR w i))ᴴ * (uR w : Matrix _ _ ℝ)ᴴ) *
                (((C.archMat a)⁻¹).1 w).1ᴴ) =
            (((C.archMat a)⁻¹).1 w).1 * (uR w : Matrix _ _ ℝ) * Matrix.diagonal (fun i ↦ dR w i) *
              ((kR w : Matrix _ _ ℝ) * (kR w : Matrix _ _ ℝ)ᴴ) *
              (Matrix.diagonal (fun i ↦ dR w i))ᴴ * (uR w : Matrix _ _ ℝ)ᴴ *
              (((C.archMat a)⁻¹).1 w).1ᴴ := by simp only [Matrix.mul_assoc]
        rw [h1, hkU, Matrix.mul_one]
        have h2 : (((C.archMat a)⁻¹).1 w).1 * (uR w : Matrix _ _ ℝ) *
              Matrix.diagonal (fun i ↦ dR w i) * (Matrix.diagonal (fun i ↦ dR w i))ᴴ *
              (uR w : Matrix _ _ ℝ)ᴴ * (((C.archMat a)⁻¹).1 w).1ᴴ =
            (((C.archMat a)⁻¹).1 w).1 * (uR w : Matrix _ _ ℝ) *
              (Matrix.diagonal (fun i ↦ dR w i) * (Matrix.diagonal (fun i ↦ dR w i))ᴴ) *
              ((uR w : Matrix _ _ ℝ)ᴴ * (((C.archMat a)⁻¹).1 w).1ᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [h2, show Matrix.diagonal (fun i ↦ dR w i) * (Matrix.diagonal (fun i ↦ dR w i))ᴴ =
          Matrix.diagonal (fun i ↦ dR w i ^ 2) from hdiag_sq (𝕜 := ℝ) (dR w)]
      change ((q.1 w).1 * 1 * (q.1 w).1ᴴ).map Complex.ofRealHom = _
      rw [hreal, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
      congr 1
      · congr 1; ext i j; by_cases hij : i = j <;> simp [hij, w]
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.map_mul]
        congr 1 <;> (ext i j; simp [Matrix.conjTranspose_apply, w])
    · rw [dite_eq_right hR, dite_eq_right hR, dite_eq_right hR, dite_eq_right hR]
      let w : ComplexPlace F₀ := ⟨InfinitePlace.mk σ, InfinitePlace.not_isReal_iff_isComplex.mp hR⟩
      have hkU : (kC w : Matrix (Fin N) (Fin N) ℂ) * (kC w : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp
          (TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp (hkC w))
      have hqw : (q.2 w).1 = (((C.archMat a)⁻¹).2 w).1 * ((C.archMat a * q).2 w).1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul]
        change (q.2 w).1 = (((C.archMat a)⁻¹ * (C.archMat a * q)).2 w).1
        rw [inv_mul_cancel_left]
      have hcpx : (q.2 w).1 * (1 : Matrix (Fin N) (Fin N) ℂ) * (q.2 w).1ᴴ =
          ((((C.archMat a)⁻¹).2 w).1 * (uC w : Matrix _ _ ℂ)) *
            Matrix.diagonal (fun i ↦ ((dC w i ^ 2 : ℝ) : ℂ)) *
            ((((C.archMat a)⁻¹).2 w).1 * (uC w : Matrix _ _ ℂ))ᴴ := by
        rw [Matrix.mul_one, hqw, hxC w, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        have h1 : (((C.archMat a)⁻¹).2 w).1 * ((uC w : Matrix _ _ ℂ) *
              Matrix.diagonal (fun i ↦ (dC w i : ℂ)) * (kC w : Matrix _ _ ℂ)) *
              ((kC w : Matrix _ _ ℂ)ᴴ *
                ((Matrix.diagonal (fun i ↦ (dC w i : ℂ)))ᴴ * (uC w : Matrix _ _ ℂ)ᴴ) *
                (((C.archMat a)⁻¹).2 w).1ᴴ) =
            (((C.archMat a)⁻¹).2 w).1 * (uC w : Matrix _ _ ℂ) *
              Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
              ((kC w : Matrix _ _ ℂ) * (kC w : Matrix _ _ ℂ)ᴴ) *
              (Matrix.diagonal (fun i ↦ (dC w i : ℂ)))ᴴ * (uC w : Matrix _ _ ℂ)ᴴ *
              (((C.archMat a)⁻¹).2 w).1ᴴ := by simp only [Matrix.mul_assoc]
        rw [h1, hkU, Matrix.mul_one]
        have h2 : (((C.archMat a)⁻¹).2 w).1 * (uC w : Matrix _ _ ℂ) *
              Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
              (Matrix.diagonal (fun i ↦ (dC w i : ℂ)))ᴴ *
              (uC w : Matrix _ _ ℂ)ᴴ * (((C.archMat a)⁻¹).2 w).1ᴴ =
            (((C.archMat a)⁻¹).2 w).1 * (uC w : Matrix _ _ ℂ) *
              (Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
                (Matrix.diagonal (fun i ↦ (dC w i : ℂ)))ᴴ) *
              ((uC w : Matrix _ _ ℂ)ᴴ * (((C.archMat a)⁻¹).2 w).1ᴴ) := by
          simp only [Matrix.mul_assoc]
        rw [h2, show Matrix.diagonal (fun i ↦ (dC w i : ℂ)) *
            (Matrix.diagonal (fun i ↦ (dC w i : ℂ)))ᴴ =
          Matrix.diagonal (fun i ↦ ((dC w i ^ 2 : ℝ) : ℂ)) from hdiag_sq (𝕜 := ℂ) (dC w)]
      by_cases hEq : σ = cpxFieldHom w
      · rw [ite_eq_left hEq, ite_eq_left hEq, ite_eq_left hEq]
        exact hcpx
      · rw [ite_eq_right hEq, ite_eq_right hEq, ite_eq_right hEq]
        change ((q.2 w).1 * 1 * (q.2 w).1ᴴ).map (starRingEnd ℂ) = _
        rw [hcpx, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
        congr 1
        · congr 1; ext i j; by_cases hij : i = j <;> simp [hij, w]
        · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.map_mul]
          congr 1
  let Z : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ := fun σ ↦ (WEmb σ)ᴴ * fromHerm y σ * WEmb σ
  have hHerm_conj : ∀ (A B : Matrix (Fin N) (Fin N) ℂ), B.IsHermitian → (Aᴴ * B * A).IsHermitian :=
    fun A B hB ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  have hZ_pd : ∀ σ, (Z σ).PosDef := fun σ ↦ by
    have hH : (Z σ).IsHermitian := hHerm_conj (WEmb σ) (fromHerm y σ) (y.2.1 σ)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    have hux : WEmb σ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
      have h1 := congrArg (WInvEmb σ *ᵥ ·) h0
      rwa [mulVec_mulVec, (hW_mul σ).2, one_mulVec, mulVec_zero] at h1)
    have heq : star x ⬝ᵥ (Z σ *ᵥ x) = star (WEmb σ *ᵥ x) ⬝ᵥ (fromHerm y σ *ᵥ (WEmb σ *ᵥ x)) := by
      dsimp only [Z]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [heq]
    exact (hy.1.1.1 σ).dotProduct_mulVec_pos hux
  have hZ_conj : ∀ σ, Z (ComplexEmbedding.conjugate σ) = (Z σ).map (starRingEnd ℂ) := fun σ ↦ by
    change (WEmb (ComplexEmbedding.conjugate σ))ᴴ * fromHerm y (ComplexEmbedding.conjugate σ) *
        WEmb (ComplexEmbedding.conjugate σ) =
      ((WEmb σ)ᴴ * fromHerm y σ * WEmb σ).map (starRingEnd ℂ)
    have hWH : (WEmb (ComplexEmbedding.conjugate σ))ᴴ = ((WEmb σ)ᴴ).map (starRingEnd ℂ) := by
      rw [hW_conj]; ext i j; simp
    have hyc : fromHerm y (ComplexEmbedding.conjugate σ) =
        (fromHerm y σ).map (starRingEnd ℂ) := y.2.2 σ
    rw [hWH, hW_conj, hyc, ← Matrix.map_mul, ← Matrix.map_mul]
  have hZ_diag_le : ∀ σ k, (Z σ k k).re ≤ C_Z := fun σ₀ k ↦ by
    let Zt : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ := fun σ ↦
      Matrix.of fun i j ↦
        if i.1 < k.1 ∧ j.1 < k.1 then Z σ i j
        else if k.1 ≤ i.1 ∧ i = j then (α : ℂ) else 0
    have hZt_pd : ∀ σ, (Zt σ).PosDef := fun σ ↦ by
      have hH : (Zt σ).IsHermitian := by
        rw [Matrix.IsHermitian, ← Matrix.ext_iff]
        intro i j
        simp only [Matrix.conjTranspose_apply, Zt, Matrix.of_apply]
        split_ifs with h1 h2 h3 h4 h5 h6
        · have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (hZ_pd σ).1.eq
          simpa [Matrix.conjTranspose_apply] using hij
        · omega
        · omega
        · omega
        · simp
        · omega
        · omega
        · omega
        · simp
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
      let xlo : Fin N → ℂ := fun i ↦ if i.1 < k.1 then x i else 0
      have hquad : star x ⬝ᵥ (Zt σ *ᵥ x) =
          star xlo ⬝ᵥ (Z σ *ᵥ xlo) +
            ∑ i : Fin N, if k.1 ≤ i.1 then ((α * ‖x i‖ ^ 2 : ℝ) : ℂ) else 0 := by
        simp only [dotProduct, mulVec, Zt, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.1 < k.1
        · have hnot : ¬ k.1 ≤ i.1 := by omega
          simp only [hi, hnot, ↓reduceIte, add_zero, xlo, true_and]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j.1 < k.1 <;> simp [hj]
        · have hge : k.1 ≤ i.1 := by omega
          simp only [hi, hge, ↓reduceIte, false_and, true_and, xlo, star_zero, zero_mul,
            Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Complex.ofReal_mul, Complex.star_def]
            have hconj : (starRingEnd ℂ) (x i) * ((α : ℂ) * x i) =
                (α : ℂ) * ((starRingEnd ℂ) (x i) * x i) := by ring
            rw [hconj, Complex.conj_mul', Complex.ofReal_pow]
          · intro j _ hji; simp [hji.symm]
          · intro hm; exact False.elim (hm (Finset.mem_univ i))
      rw [hquad]
      have hnn2 : (0 : ℂ) ≤ ∑ i : Fin N, if k.1 ≤ i.1 then ((α * ‖x i‖ ^ 2 : ℝ) : ℂ) else 0 := by
        rw [Complex.le_def]
        simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
        refine ⟨Finset.sum_nonneg fun i _ ↦ ?_, (Finset.sum_eq_zero fun i _ ↦ ?_).symm⟩
        · by_cases hik : k.1 ≤ i.1
          · rw [ite_eq_left hik, Complex.ofReal_re]; positivity
          · rw [ite_eq_right hik, Complex.zero_re]
        · by_cases hik : k.1 ≤ i.1
          · rw [ite_eq_left hik, Complex.ofReal_im]
          · rw [ite_eq_right hik, Complex.zero_im]
      by_cases hlo : xlo = 0
      · obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
        have hjk : k.1 ≤ j.1 := by
          by_contra hlt
          have h0 : xlo j = 0 := congrFun hlo j
          simp only [xlo, Nat.lt_of_not_ge hlt, ↓reduceIte] at h0
          exact hj h0
        have hpos2 : (0 : ℂ) < ∑ i : Fin N, if k.1 ≤ i.1 then ((α * ‖x i‖ ^ 2 : ℝ) : ℂ) else 0 := by
          rw [Complex.lt_def]
          simp only [Complex.zero_re, Complex.zero_im, Complex.re_sum, Complex.im_sum]
          refine ⟨lt_of_lt_of_le (mul_pos hα_pos (sq_pos_of_pos (norm_pos_iff.mpr hj))) ?_,
            (Finset.sum_eq_zero fun i _ ↦ by
              by_cases hik : k.1 ≤ i.1
              · rw [ite_eq_left hik, Complex.ofReal_im]
              · rw [ite_eq_right hik, Complex.zero_im]).symm⟩
          have hterm : (if k.1 ≤ j.1 then ((α * ‖x j‖ ^ 2 : ℝ) : ℂ) else 0).re = α * ‖x j‖ ^ 2 := by
            rw [ite_eq_left hjk, Complex.ofReal_re]
          rw [← hterm]
          exact Finset.single_le_sum
            (f := fun i : Fin N ↦ (if k.1 ≤ i.1 then ((α * ‖x i‖ ^ 2 : ℝ) : ℂ) else 0).re)
            (fun i _ ↦ by
              by_cases hik : k.1 ≤ i.1
              · rw [ite_eq_left hik, Complex.ofReal_re]; positivity
              · rw [ite_eq_right hik, Complex.zero_re])
            (Finset.mem_univ j)
        rw [hlo, mulVec_zero, dotProduct_zero, zero_add]
        exact hpos2
      · exact lt_of_lt_of_le ((hZ_pd σ).dotProduct_mulVec_pos hlo) (le_add_of_nonneg_right hnn2)
    let YtFam : (F₀ →+* ℂ) → Matrix (Fin N) (Fin N) ℂ := fun σ ↦
      (WInvEmb σ)ᴴ * Zt σ * WInvEmb σ
    have hYt_pd : ∀ σ, (YtFam σ).PosDef := fun σ ↦ by
      have hH : (YtFam σ).IsHermitian := hHerm_conj (WInvEmb σ) (Zt σ) (hZt_pd σ).1
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
      have hux : WInvEmb σ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
        have h1 := congrArg (WEmb σ *ᵥ ·) h0
        rwa [mulVec_mulVec, (hW_mul σ).1, one_mulVec, mulVec_zero] at h1)
      have heq : star x ⬝ᵥ (YtFam σ *ᵥ x) =
          star (WInvEmb σ *ᵥ x) ⬝ᵥ (Zt σ *ᵥ (WInvEmb σ *ᵥ x)) := by
        dsimp only [YtFam]
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
      rw [heq]
      exact (hZt_pd σ).dotProduct_mulVec_pos hux
    have hYt_conj : ∀ σ, YtFam (ComplexEmbedding.conjugate σ) = (YtFam σ).map star := fun σ ↦ by
      change (WInvEmb (ComplexEmbedding.conjugate σ))ᴴ * Zt (ComplexEmbedding.conjugate σ) *
          WInvEmb (ComplexEmbedding.conjugate σ) =
        ((WInvEmb σ)ᴴ * Zt σ * WInvEmb σ).map (starRingEnd ℂ)
      have hWIH : (WInvEmb (ComplexEmbedding.conjugate σ))ᴴ =
          ((WInvEmb σ)ᴴ).map (starRingEnd ℂ) := by
        rw [hWInv_conj]; ext i j; simp
      have hZtc : Zt (ComplexEmbedding.conjugate σ) = (Zt σ).map (starRingEnd ℂ) := by
        ext i j
        simp only [Zt, Matrix.of_apply, Matrix.map_apply]
        split_ifs
        · exact congrFun (congrFun (hZ_conj σ) i) j
        · simp
        · simp
      rw [hWIH, hWInv_conj, hZtc, ← Matrix.map_mul, ← Matrix.map_mul]
    obtain ⟨yt, hyt_eq⟩ := exists_herm_family F₀ YtFam (fun σ ↦ (hYt_pd σ).1) hYt_conj
    have hyt_cone : yt ∈ archCone F₀ N := by
      change IsArchMetric F₀ N (fromHerm yt)
      rw [hyt_eq]
      exact ⟨hYt_pd, hYt_conj⟩
    have hyt_rysh : yt ∈ ryshkovSet F₀ N := by
      refine ⟨hyt_cone, ?_⟩
      obtain ⟨_, ⟨v, hv_ne, hv_min⟩, _⟩ := archMin_pos_and_finite F₀ hN1 hyt_cone
      rw [← hv_min, hyt_eq]
      let v' : Fin N → 𝓞 F₀ := Pmat *ᵥ v
      have hθv : ∀ (σ : F₀ →+* ℂ) (i : Fin N),
          (θEmb σ *ᵥ fun l ↦ σ (algebraMap (𝓞 F₀) F₀ (v l))) i =
            ((C.natDenom a : ℝ) : ℂ)⁻¹ * μEmb σ i * σ (algebraMap (𝓞 F₀) F₀ (v' i)) := fun σ i ↦ by
        rw [hθ_eq σ, ← mulVec_mulVec, Matrix.mulVec_diagonal]
        have hnat_ne : (C.natDenom a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (C.natPos a).ne'
        have hrv : ((C.ratMat a : Matrix (Fin N) (Fin N) F₀).map σ *ᵥ
              fun l ↦ σ (algebraMap (𝓞 F₀) F₀ (v l))) i =
            ((C.natDenom a : ℝ) : ℂ)⁻¹ * σ (algebraMap (𝓞 F₀) F₀ (v' i)) := by
          have hmul : (C.natDenom a : ℂ) *
              ((C.ratMat a : Matrix (Fin N) (Fin N) F₀).map σ *ᵥ
                fun l ↦ σ (algebraMap (𝓞 F₀) F₀ (v l))) i =
              σ (algebraMap (𝓞 F₀) F₀ (v' i)) := by
            simp only [mulVec, dotProduct, v', map_sum, map_mul, Finset.mul_sum, Matrix.map_apply]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hpl := congrArg σ (hP_int i l)
            rw [map_mul, map_natCast] at hpl
            calc (C.natDenom a : ℂ) * (σ ((C.ratMat a : Matrix _ _ F₀) i l) *
                    σ (algebraMap (𝓞 F₀) F₀ (v l)))
                = ((C.natDenom a : ℂ) * σ ((C.ratMat a : Matrix _ _ F₀) i l)) *
                    σ (algebraMap (𝓞 F₀) F₀ (v l)) := by ring
              _ = σ (algebraMap (𝓞 F₀) F₀ (Pmat i l)) * σ (algebraMap (𝓞 F₀) F₀ (v l)) := by
                    rw [hpl]; rfl
          rw [← hmul, Complex.ofReal_natCast, inv_mul_cancel_left₀ hnat_ne]
        rw [hrv]; ring
      by_cases hhi : ∃ j : Fin N, k.1 ≤ j.1 ∧ v' j ≠ 0
      · let S_hi : Finset (Fin N) := Finset.univ.filter fun j ↦ k.1 ≤ j.1 ∧ v' j ≠ 0
        have hS_ne : S_hi.Nonempty := by
          obtain ⟨j, hjk, hjv⟩ := hhi
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, hjv⟩⟩
        let jmax : Fin N := S_hi.max' hS_ne
        have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem S_hi hS_ne)
        have habove : ∀ l : Fin N, jmax < l → v' l = 0 := fun l hl ↦ by
          by_contra hne
          have hlS : l ∈ S_hi := Finset.mem_filter.mpr
            ⟨Finset.mem_univ l, le_trans hjmax_mem.2.1 (le_of_lt hl), hne⟩
          exact not_le_of_gt hl (Finset.le_max' S_hi l hlS)
        have hterm_ge : ∀ σ : F₀ →+* ℂ,
            ‖σ (algebraMap (𝓞 F₀) F₀ (v' jmax))‖ ^ 2 ≤
              (star (fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
                (YtFam σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i)))).re := fun σ ↦ by
          let w : Fin N → ℂ := WInvEmb σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))
          have hw_eq : star (fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
                (YtFam σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) =
              star w ⬝ᵥ (Zt σ *ᵥ w) := by
            dsimp only [YtFam, w]
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
          rw [hw_eq]
          let wlo : Fin N → ℂ := fun i ↦ if i.1 < k.1 then w i else 0
          have hq : star w ⬝ᵥ (Zt σ *ᵥ w) =
              star wlo ⬝ᵥ (Z σ *ᵥ wlo) +
                ∑ i : Fin N, if k.1 ≤ i.1 then ((α * ‖w i‖ ^ 2 : ℝ) : ℂ) else 0 := by
            simp only [dotProduct, mulVec, Zt, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 < k.1
            · have hnot : ¬ k.1 ≤ i.1 := by omega
              simp only [hi, hnot, ↓reduceIte, add_zero, wlo, true_and]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j.1 < k.1 <;> simp [hj]
            · have hge : k.1 ≤ i.1 := by omega
              simp only [hi, hge, ↓reduceIte, false_and, true_and, wlo, star_zero, zero_mul,
                Finset.sum_const_zero, zero_add]
              rw [Finset.sum_eq_single i]
              · simp only [↓reduceIte, Complex.ofReal_mul, Complex.star_def]
                have hconj : (starRingEnd ℂ) (w i) * ((α : ℂ) * w i) =
                    (α : ℂ) * ((starRingEnd ℂ) (w i) * w i) := by ring
                rw [hconj, Complex.conj_mul', Complex.ofReal_pow]
              · intro j _ hji; simp [hji.symm]
              · intro hm; exact False.elim (hm (Finset.mem_univ i))
          rw [hq, Complex.add_re, Complex.re_sum]
          have hnn_lo : 0 ≤ (star wlo ⬝ᵥ (Z σ *ᵥ wlo)).re :=
            if h : wlo = 0 then by simp [h]
            else (Complex.lt_def.mp ((hZ_pd σ).dotProduct_mulVec_pos h)).1.le
          have hw_jmax : w jmax = ((C.natDenom a : ℝ) : ℂ)⁻¹ * μEmb σ jmax *
              σ (algebraMap (𝓞 F₀) F₀ (v' jmax)) := by
            have hmv : w jmax = ∑ l : Fin N, uInvEmb σ jmax l *
                (θEmb σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) l := by
              change ((uInvEmb σ * θEmb σ) *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) jmax = _
              rw [← mulVec_mulVec]; rfl
            rw [hmv, Finset.sum_eq_single jmax]
            · rw [(huInv_ut σ).apply_diag jmax, one_mul, hθv σ jmax]
            · intro l _ hlj
              rcases lt_or_gt_of_ne hlj with hlt | hgt
              · have hu0 : uInvEmb σ jmax l = 0 := (huInv_ut σ).isUpperTriangular hlt
                rw [hu0, zero_mul]
              · rw [hθv σ l, habove l hgt, map_zero, map_zero, mul_zero, mul_zero]
            · intro hm; exact False.elim (hm (Finset.mem_univ jmax))
          have hle_sum : α * ‖w jmax‖ ^ 2 ≤
              ∑ i : Fin N, (if k.1 ≤ i.1 then ((α * ‖w i‖ ^ 2 : ℝ) : ℂ) else 0).re := by
            have heq_j : (if k.1 ≤ jmax.1 then ((α * ‖w jmax‖ ^ 2 : ℝ) : ℂ) else 0).re =
                α * ‖w jmax‖ ^ 2 := by rw [ite_eq_left hjmax_mem.2.1, Complex.ofReal_re]
            rw [← heq_j]
            exact Finset.single_le_sum
              (f := fun i : Fin N ↦ (if k.1 ≤ i.1 then ((α * ‖w i‖ ^ 2 : ℝ) : ℂ) else 0).re)
              (fun i _ ↦ by
                by_cases hik : k.1 ≤ i.1
                · rw [ite_eq_left hik, Complex.ofReal_re]; positivity
                · rw [ite_eq_right hik, Complex.zero_re])
              (Finset.mem_univ jmax)
          have hnorm_wj : ‖w jmax‖ ^ 2 =
              ((C.natDenom a : ℝ) ^ 2)⁻¹ * ‖μEmb σ jmax‖ ^ 2 *
                ‖σ (algebraMap (𝓞 F₀) F₀ (v' jmax))‖ ^ 2 := by
            rw [hw_jmax, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Nat.cast_pos.mpr (C.natPos a)), mul_pow, mul_pow, inv_pow]
          have hcmin_le : cmin ≤ ((C.natDenom a : ℝ) ^ 2)⁻¹ * ‖μEmb σ jmax‖ ^ 2 :=
            Finset.inf'_le (fun p : (F₀ →+* ℂ) × Fin N ↦
              ((C.natDenom a : ℝ) ^ 2)⁻¹ * ‖μEmb p.1 p.2‖ ^ 2) (Finset.mem_univ (σ, jmax))
          have h1le : 1 ≤ α * (((C.natDenom a : ℝ) ^ 2)⁻¹ * ‖μEmb σ jmax‖ ^ 2) := by
            dsimp only [α]
            exact (inv_mul_cancel₀ hcmin_pos.ne').symm.trans_le
              (mul_le_mul_of_nonneg_left hcmin_le hα_pos.le)
          have hαw : ‖σ (algebraMap (𝓞 F₀) F₀ (v' jmax))‖ ^ 2 ≤ α * ‖w jmax‖ ^ 2 := by
            rw [hnorm_wj, ← mul_assoc]
            exact le_mul_of_one_le_left (sq_nonneg _) h1le
          linarith
        calc (1 : ℝ) ≤ ∑ σ : F₀ →+* ℂ, ‖σ (algebraMap (𝓞 F₀) F₀ (v' jmax))‖ ^ 2 :=
              sum_normSq_ge_one_of_ne_zero hjmax_mem.2.2
          _ ≤ archTraceEval F₀ YtFam v := Finset.sum_le_sum fun σ _ ↦ hterm_ge σ
      · push Not at hhi
        have heq_eval : archTraceEval F₀ YtFam v = archTraceEval F₀ (fromHerm y) v := by
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg Complex.re ?_
          let w : Fin N → ℂ := WInvEmb σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))
          have hw_zero : ∀ i : Fin N, k.1 ≤ i.1 → w i = 0 := fun i hi ↦ by
            have hmv : w i = ∑ l : Fin N, uInvEmb σ i l *
                (θEmb σ *ᵥ fun r ↦ σ (algebraMap (𝓞 F₀) F₀ (v r))) l := by
              change ((uInvEmb σ * θEmb σ) *ᵥ fun r ↦ σ (algebraMap (𝓞 F₀) F₀ (v r))) i = _
              rw [← mulVec_mulVec]; rfl
            rw [hmv]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            rcases lt_or_ge l i with hli | hil
            · have hu0 : uInvEmb σ i l = 0 := (huInv_ut σ).isUpperTriangular hli
              rw [hu0, zero_mul]
            · rw [hθv σ l, hhi l (le_trans hi hil), map_zero, map_zero, mul_zero, mul_zero]
          have hL : star (fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
                (YtFam σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) =
              star w ⬝ᵥ (Zt σ *ᵥ w) := by
            dsimp only [YtFam, w]
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
          have hR : star (fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) ⬝ᵥ
                (fromHerm y σ *ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) =
              star w ⬝ᵥ (Z σ *ᵥ w) := by
            have hw_inv : WEmb σ *ᵥ w = fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i)) := by
              dsimp only [w]
              rw [mulVec_mulVec, (hW_mul σ).1, one_mulVec]
            have h1 : star w ⬝ᵥ (Z σ *ᵥ w) =
                star (WEmb σ *ᵥ w) ⬝ᵥ (fromHerm y σ *ᵥ (WEmb σ *ᵥ w)) := by
              calc star w ⬝ᵥ (((WEmb σ)ᴴ * fromHerm y σ * WEmb σ) *ᵥ w)
                  = star w ⬝ᵥ ((WEmb σ)ᴴ *ᵥ (fromHerm y σ *ᵥ (WEmb σ *ᵥ w))) := by
                      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
                _ = (star w ᵥ* (WEmb σ)ᴴ) ⬝ᵥ (fromHerm y σ *ᵥ (WEmb σ *ᵥ w)) :=
                      dotProduct_mulVec _ _ _
                _ = star (WEmb σ *ᵥ w) ⬝ᵥ (fromHerm y σ *ᵥ (WEmb σ *ᵥ w)) := by
                      congr 1; exact (star_mulVec (WEmb σ) w).symm
            exact (h1.trans (by rw [hw_inv])).symm
          rw [hL, hR]
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hi : i.1 < k.1
          · by_cases hj : j.1 < k.1
            · simp only [Zt, Matrix.of_apply, hi, hj, and_self, ↓reduceIte]
            · rw [hw_zero j (by omega)]; simp
          · rw [hw_zero i (by omega)]; simp
        rw [heq_eval]
        exact hy.1.2.trans (archMin_le_archTraceEval F₀ hy.1.1 hv_ne)
    have hmin_le := hy.2 yt hyt_rysh
    rw [inner_eq_trace, inner_eq_trace] at hmin_le
    have htr_y : ∀ σ, ((fromHerm (archProdToRyshkov q).1 σ * fromHerm y σ).trace).re =
        ∑ i : Fin N, dEmb σ i ^ 2 * (Z σ i i).re := fun σ ↦ by
      rw [hQ_eq σ]
      have hcyc : (WEmb σ * Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * (WEmb σ)ᴴ *
            fromHerm y σ).trace =
          (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * Z σ).trace := by
        calc (WEmb σ * Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * (WEmb σ)ᴴ *
              fromHerm y σ).trace
            = (WEmb σ * (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) *
                ((WEmb σ)ᴴ * fromHerm y σ))).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) *
                ((WEmb σ)ᴴ * fromHerm y σ) * WEmb σ).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * Z σ).trace := by
                dsimp only [Z]; simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]
    have htr_yt : ∀ σ, ((fromHerm (archProdToRyshkov q).1 σ * fromHerm yt σ).trace).re =
        ∑ i : Fin N, dEmb σ i ^ 2 * (if i.1 < k.1 then (Z σ i i).re else α) := fun σ ↦ by
      rw [hQ_eq σ, hyt_eq]
      have hcyc : (WEmb σ * Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * (WEmb σ)ᴴ *
            YtFam σ).trace =
          (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * Zt σ).trace := by
        dsimp only [YtFam]
        have h1 : (WEmb σ)ᴴ * (WInvEmb σ)ᴴ = 1 := by
          rw [← conjTranspose_mul, (hW_mul σ).2, conjTranspose_one]
        calc (WEmb σ * Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * (WEmb σ)ᴴ *
              ((WInvEmb σ)ᴴ * Zt σ * WInvEmb σ)).trace
            = (WEmb σ * (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) *
                ((WEmb σ)ᴴ * (WInvEmb σ)ᴴ) * Zt σ) * WInvEmb σ).trace := by
              simp only [Matrix.mul_assoc]
          _ = (WEmb σ * (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) * Zt σ) *
                WInvEmb σ).trace := by rw [h1, Matrix.mul_one]
          _ = (WInvEmb σ * WEmb σ * (Matrix.diagonal (fun i ↦ ((dEmb σ i ^ 2 : ℝ) : ℂ)) *
                Zt σ)).trace := by
              rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = _ := by rw [(hW_mul σ).2, Matrix.one_mul]
      rw [hcyc, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Zt, Matrix.of_apply, Complex.re_ofReal_mul]
      by_cases hi : i.1 < k.1
      · simp only [hi, and_self, ↓reduceIte]
      · have hge : k.1 ≤ i.1 := by omega
        simp only [hi, hge, and_self, ↓reduceIte, Complex.ofReal_re]
    simp_rw [htr_y, htr_yt] at hmin_le
    have htail :
        ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, (if k.1 ≤ i.1 then dEmb σ i ^ 2 * (Z σ i i).re else 0) ≤
        α * ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, (if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0) := by
      have hsub : (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, dEmb σ i ^ 2 * (Z σ i i).re) -
          (∑ σ : F₀ →+* ℂ, ∑ i : Fin N,
            dEmb σ i ^ 2 * (if i.1 < k.1 then (Z σ i i).re else α)) ≤ 0 := by linarith
      have hEq : (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, dEmb σ i ^ 2 * (Z σ i i).re) -
          (∑ σ : F₀ →+* ℂ, ∑ i : Fin N,
            dEmb σ i ^ 2 * (if i.1 < k.1 then (Z σ i i).re else α)) =
          (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ i ^ 2 * (Z σ i i).re else 0) -
          α * (∑ σ : F₀ →+* ℂ, ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i.1 < k.1
        · have hnot : ¬ k.1 ≤ i.1 := by omega
          simp [hi, hnot]
        · have hge : k.1 ≤ i.1 := by omega
          simp [hi, hge, mul_comm]
      linarith
    have hZ_nn : ∀ σ i, 0 ≤ (Z σ i i).re := by
      intro σ i
      have hne : (fun j : Fin N ↦ if j = i then (1 : ℂ) else 0) ≠ 0 :=
        fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 i)
      have hp : 0 < (star (fun j : Fin N ↦ if j = i then (1 : ℂ) else 0) ⬝ᵥ
          (Z σ *ᵥ fun j : Fin N ↦ if j = i then (1 : ℂ) else 0)).re :=
        (Complex.lt_def.mp ((hZ_pd σ).dotProduct_mulVec_pos hne)).1
      have hq : star (fun j : Fin N ↦ if j = i then (1 : ℂ) else 0) ⬝ᵥ
          (Z σ *ᵥ fun j : Fin N ↦ if j = i then (1 : ℂ) else 0) = Z σ i i := by
        simp [dotProduct, mulVec]
      rw [hq] at hp
      exact hp.le
    have hsingle : dEmb σ₀ k ^ 2 * (Z σ₀ k k).re ≤
        α * ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0 := by
      have h1 : dEmb σ₀ k ^ 2 * (Z σ₀ k k).re ≤
          ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ₀ i ^ 2 * (Z σ₀ i i).re else 0 := by
        have hk_eq : (if k.1 ≤ k.1 then dEmb σ₀ k ^ 2 * (Z σ₀ k k).re else 0) =
            dEmb σ₀ k ^ 2 * (Z σ₀ k k).re := ite_eq_left le_rfl
        rw [← hk_eq]
        exact Finset.single_le_sum
          (f := fun i : Fin N ↦ if k.1 ≤ i.1 then dEmb σ₀ i ^ 2 * (Z σ₀ i i).re else 0)
          (fun i _ ↦ by
            by_cases hik : k.1 ≤ i.1
            · rw [ite_eq_left hik]; exact mul_nonneg (sq_nonneg _) (hZ_nn σ₀ i)
            · rw [ite_eq_right hik])
          (Finset.mem_univ k)
      have h2 : (∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ₀ i ^ 2 * (Z σ₀ i i).re else 0) ≤
          ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ i ^ 2 * (Z σ i i).re else 0 :=
        Finset.single_le_sum
          (f := fun σ : F₀ →+* ℂ ↦
            ∑ i : Fin N, if k.1 ≤ i.1 then dEmb σ i ^ 2 * (Z σ i i).re else 0)
          (fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ by
            by_cases hik : k.1 ≤ i.1
            · rw [ite_eq_left hik]; exact mul_nonneg (sq_nonneg _) (hZ_nn σ i)
            · rw [ite_eq_right hik])
          (Finset.mem_univ σ₀)
      exact (h1.trans h2).trans htail
    have ht_step : ∀ (i : Fin N), k.1 ≤ i.1 → t i ≤ c₁ ^ (-(N : ℤ)) * t k := fun i hik ↦ by
      have hind : ∀ s : ℕ, ∀ hs : k.1 + s < N, c₁ ^ s * t ⟨k.1 + s, hs⟩ ≤ t k := fun s ↦ by
        induction s with
        | zero => intro _; simp
        | succ s ihs =>
          intro hs
          have hs' : k.1 + s < N := by omega
          have hrat : c₁ * t ⟨k.1 + (s + 1), hs⟩ ≤ t ⟨k.1 + s, hs'⟩ :=
            (mul_le_mul_of_nonneg_right hc₁_le (ht_pos _).le).trans (ht_rat (k.1 + s) hs)
          calc c₁ ^ (s + 1) * t ⟨k.1 + (s + 1), hs⟩
              = c₁ ^ s * (c₁ * t ⟨k.1 + (s + 1), hs⟩) := by rw [pow_succ]; ring
            _ ≤ c₁ ^ s * t ⟨k.1 + s, hs'⟩ := mul_le_mul_of_nonneg_left hrat (by positivity)
            _ ≤ t k := ihs hs'
      have h1 := hind (i.1 - k.1) (by omega)
      have hi_eq : (⟨k.1 + (i.1 - k.1), by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq] at h1
      have hpow_le : c₁ ^ N ≤ c₁ ^ (i.1 - k.1) :=
        pow_le_pow_of_le_one hc₁_pos.le hc₁_le1 (by omega)
      have h2 : c₁ ^ N * t i ≤ t k :=
        (mul_le_mul_of_nonneg_right hpow_le (ht_pos i).le).trans h1
      have hmul := mul_le_mul_of_nonneg_left h2 (zpow_pos hc₁_pos (-(N : ℤ))).le
      rwa [← mul_assoc, ← zpow_natCast c₁ N, ← zpow_add₀ hc₁_pos.ne', neg_add_cancel,
        zpow_zero, one_mul] at hmul
    have hrhs_le : α * ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, (if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0) ≤
        α * ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) *
          C.balParam ^ 2 * c₁ ^ (-(2 * N : ℤ)) * t k ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
      have hterm : ∀ σ (i : Fin N),
          (if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0) ≤
            C.balParam ^ 2 * c₁ ^ (-(2 * N : ℤ)) * t k ^ 2 := fun σ i ↦ by
        by_cases hik : k.1 ≤ i.1
        · rw [ite_eq_left hik]
          have hd1 : dEmb σ i ≤ C.balParam * (c₁ ^ (-(N : ℤ)) * t k) :=
            (hd_bal σ i).2.trans (mul_le_mul_of_nonneg_left (ht_step i hik) hB_pos.le)
          have hd_nn : 0 ≤ dEmb σ i :=
            le_trans (mul_nonneg (inv_nonneg.mpr hB_pos.le) (ht_pos i).le) (hd_bal σ i).1
          have hsq := pow_le_pow_left₀ hd_nn hd1 2
          have hz : (c₁ ^ (-(N : ℤ))) ^ 2 = c₁ ^ (-(2 * N : ℤ)) := by
            rw [← zpow_natCast (c₁ ^ (-(N : ℤ))) 2, ← _root_.zpow_mul]
            congr 1; ring
          calc dEmb σ i ^ 2 ≤ (C.balParam * (c₁ ^ (-(N : ℤ)) * t k)) ^ 2 := hsq
            _ = C.balParam ^ 2 * (c₁ ^ (-(N : ℤ))) ^ 2 * t k ^ 2 := by ring
            _ = C.balParam ^ 2 * c₁ ^ (-(2 * N : ℤ)) * t k ^ 2 := by rw [hz]
        · rw [ite_eq_right hik]; positivity
      have hsum_le : ∑ σ : F₀ →+* ℂ, ∑ i : Fin N, (if k.1 ≤ i.1 then dEmb σ i ^ 2 else 0) ≤
          ∑ _σ : F₀ →+* ℂ, ∑ _i : Fin N, (C.balParam ^ 2 * c₁ ^ (-(2 * N : ℤ)) * t k ^ 2) :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun i _ ↦ hterm σ i
      refine hsum_le.trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card F₀ ℂ, nsmul_eq_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hlhs_ge : C.balParam⁻¹ ^ 2 * t k ^ 2 * (Z σ₀ k k).re ≤ dEmb σ₀ k ^ 2 * (Z σ₀ k k).re := by
      have hsq := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hB_pos.le) (ht_pos k).le)
        (hd_bal σ₀ k).1 2
      rw [mul_pow] at hsq
      exact mul_le_mul_of_nonneg_right hsq (hZ_nn σ₀ k)
    have hcomb := (hlhs_ge.trans hsingle).trans hrhs_le
    have htk2 : 0 < t k ^ 2 := sq_pos_of_pos (ht_pos k)
    have hB2 : 0 < C.balParam ^ 2 := sq_pos_of_pos hB_pos
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hB2.le htk2.le)
    have hL : (C.balParam ^ 2 / t k ^ 2) * (C.balParam⁻¹ ^ 2 * t k ^ 2 * (Z σ₀ k k).re) =
        (Z σ₀ k k).re := by field_simp [hB_pos.ne', (ht_pos k).ne']
    have hR : (C.balParam ^ 2 / t k ^ 2) * (α * ((Module.finrank ℚ F₀ : ℝ) * (N : ℝ) *
        C.balParam ^ 2 * c₁ ^ (-(2 * N : ℤ)) * t k ^ 2)) = C_Z := by
      dsimp only [C_Z]; field_simp [(ht_pos k).ne']
    linarith
  have hZ_ent_le : ∀ σ i j, ‖Z σ i j‖ ≤ C_Z := fun σ i j ↦
    posDef_entry_le_of_diag_le (hZ_pd σ) hCZ_pos.le (hZ_diag_le σ) i j
  have hCW_nn : 0 ≤ C_W := by positivity
  have hY_ent_le : ∀ σ i j, ‖fromHerm y σ i j‖ ≤ (N : ℝ) ^ 2 * C_W ^ 2 * C_Z := fun σ i j ↦ by
    have hY_eq : fromHerm y σ = (WInvEmb σ)ᴴ * Z σ * WInvEmb σ := by
      dsimp only [Z]
      have hH : (WInvEmb σ)ᴴ * (WEmb σ)ᴴ = 1 := by
        rw [← conjTranspose_mul, (hW_mul σ).1, conjTranspose_one]
      calc fromHerm y σ = 1 * fromHerm y σ * 1 := by simp
        _ = ((WInvEmb σ)ᴴ * (WEmb σ)ᴴ) * fromHerm y σ * (WEmb σ * WInvEmb σ) := by
            rw [hH, (hW_mul σ).1]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hY_eq, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ l : Fin N, ‖((WInvEmb σ)ᴴ * Z σ) i l * WInvEmb σ l j‖
        ≤ ∑ l : Fin N, ∑ r : Fin N, ‖star (WInvEmb σ r i) * Z σ r l * WInvEmb σ l j‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ le_of_eq ?_)
          simp [Matrix.conjTranspose_apply]
      _ ≤ ∑ _l : Fin N, ∑ _r : Fin N, (C_W ^ 2 * C_Z) := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
          have h1 := hWInv_ent σ r i
          have h2 := hZ_ent_le σ r l
          have h3 := hWInv_ent σ l j
          calc ‖WInvEmb σ r i‖ * ‖Z σ r l‖ * ‖WInvEmb σ l j‖
              ≤ (C_W * C_Z) * C_W :=
                mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _)
                  (by positivity)
            _ = C_W ^ 2 * C_Z := by ring
      _ = (N : ℝ) ^ 2 * C_W ^ 2 * C_Z := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact norm_le_of_entry_le hN1 (by positivity) hY_ent_le

/-- **Siegel–Voronoï Finiteness on `C.fundDom`**: only finitely many `VoronoiFace F₀ N` have
dual stars intersecting `{ g · I | g ∈ C.fundDom }` (`\label{thm:br-svf-siegel-voronoi}`). -/
theorem finite_voronoiFaces_fundDom {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 2 ≤ N) (C : CongCover F₀ N) :
    { S : VoronoiFace F₀ N | ∃ q ∈ C.fundDom, archProdToRyshkov q ∈ voronoiStar F₀ S }.Finite := by
  classical
  have hN1 : 1 ≤ N := by omega
  choose ROf hROf using fun a : Fin C.numCusps ↦ cusp_schur_bound hN C a
  let Rmax : ℝ := 1 + ∑ a : Fin C.numCusps, max (ROf a) 0
  have hRmax_pos : 0 < Rmax := by
    have : 0 ≤ ∑ a : Fin C.numCusps, max (ROf a) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    linarith
  let K : Set ↥(hermSubspace F₀ N) := ryshkovSet F₀ N ∩ Metric.closedBall 0 Rmax
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : ↥(hermSubspace F₀ N)) Rmax).inter_left (ryshkovSet_closed F₀ hN1)
  by_cases hKne : K.Nonempty
  · obtain ⟨ε, hε_pos, hε_margin⟩ := cone_margin_pos F₀ hN1 hK_cpt (fun _ hy ↦ hy.1.1) hKne
    let Vfin : Finset (Fin N → 𝓞 F₀) :=
      (sublevel_finite F₀ (isArchMetric_stdArchMetric F₀ N) ε⁻¹).toFinset
    have hsub_V : ∀ S : VoronoiFace F₀ N,
        (∃ q ∈ C.fundDom, archProdToRyshkov q ∈ voronoiStar F₀ S) → S.vecs ⊆ Vfin := by
      rintro S ⟨q, hq_fund, hq_star⟩ v hvS
      have hq_cone : (archProdToRyshkov q).1 ∈ archCone F₀ N := (archProdToRyshkov q).2
      obtain ⟨⟨yq, hyq_arg⟩, _, _⟩ := argmin_nonempty_bdry F₀ hN1 hq_cone
      have hyq_norm : ‖yq‖ ≤ Rmax := by
        have h1 := hROf (C.cuspIdx q) q (C.fundSiegel q hq_fund) yq hyq_arg
        have h2 : max (ROf (C.cuspIdx q)) 0 ≤ ∑ a : Fin C.numCusps, max (ROf a) 0 :=
          Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ (C.cuspIdx q))
        dsimp only [Rmax]
        linarith [le_max_left (ROf (C.cuspIdx q)) 0]
      have hyq_K : yq ∈ K := ⟨hyq_arg.1, by simpa [Metric.mem_closedBall] using hyq_norm⟩
      have hmarg := hε_margin yq hyq_K
      have hv_face := hq_star v hvS
      have hvm := (mem_faceSet F₀ (archProdToRyshkov q).1 v).mp hv_face
      have hnn : 0 ≤ inner ℝ (rankOneHerm F₀ v) (yq - ε • stdHerm F₀ N) := by
        rw [inner_rankOne]
        exact (archMin_pos_and_finite F₀ hN1 hmarg).1.le.trans
          (archMin_le_archTraceEval F₀ hmarg hvm.1)
      rw [inner_sub_right, real_inner_smul_right (rankOneHerm F₀ v) (stdHerm F₀ N) ε,
        hvm.2 yq hyq_arg, inner_rankOne, stdHerm_eval] at hnn
      rw [Set.Finite.mem_toFinset]
      change archTraceEval F₀ (stdArchMetric F₀ N) v ≤ ε⁻¹
      rw [← one_div, le_div_iff₀ hε_pos]
      linarith
    have himg : VoronoiFace.vecs ''
        { S : VoronoiFace F₀ N | ∃ q ∈ C.fundDom, archProdToRyshkov q ∈ voronoiStar F₀ S } ⊆
        (Vfin.powerset : Set (Finset (Fin N → 𝓞 F₀))) := by
      rintro _ ⟨S, hS, rfl⟩
      exact Finset.mem_powerset.mpr (hsub_V S hS)
    exact ((Vfin.powerset.finite_toSet).subset himg).of_finite_image
      (fun _ _ _ _ h ↦ VoronoiFace.ext h)
  · have hemp : { S : VoronoiFace F₀ N |
        ∃ q ∈ C.fundDom, archProdToRyshkov q ∈ voronoiStar F₀ S } = ∅ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨q, hq_fund, _⟩
      obtain ⟨⟨yq, hyq_arg⟩, _, _⟩ := argmin_nonempty_bdry F₀ hN1 (archProdToRyshkov q).2
      have hyq_norm : ‖yq‖ ≤ Rmax := by
        have h1 := hROf (C.cuspIdx q) q (C.fundSiegel q hq_fund) yq hyq_arg
        have h2 : max (ROf (C.cuspIdx q)) 0 ≤ ∑ a : Fin C.numCusps, max (ROf a) 0 :=
          Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ (C.cuspIdx q))
        dsimp only [Rmax]
        linarith [le_max_left (ROf (C.cuspIdx q)) 0]
      exact hKne ⟨yq, hyq_arg.1, by simpa [Metric.mem_closedBall] using hyq_norm⟩
    rw [hemp]
    exact Set.finite_empty

/-- Finiteness of the upper order ideal `{ M : VoronoiFace F₀ N | S ≤ M }` above any
`VoronoiFace F₀ N` (`\label{prop:br-svf-upper}`). -/
theorem finite_upper_voronoiFaces {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    (hN : 1 ≤ N) (S : VoronoiFace F₀ N) :
    { M : VoronoiFace F₀ N | S ≤ M }.Finite := by
  classical
  let qS : ↥(hermSubspace F₀ N) := ∑ v ∈ S.vecs, rankOneHerm F₀ v
  have hqS_cone : qS ∈ archCone F₀ N := by
    obtain ⟨M, hcols, hdet⟩ := face_has_frame F₀ hN S
    refine ⟨fun σ ↦ Matrix.PosDef.of_dotProduct_mulVec_pos (qS.2.1 σ) fun x hx ↦ ?_, qS.2.2⟩
    have hterm_eq : ∀ v : Fin N → 𝓞 F₀,
        star x ⬝ᵥ (fromHerm (rankOneHerm F₀ v) σ *ᵥ x) =
          ((Complex.normSq (star x ⬝ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) : ℝ) : ℂ) :=
      fun v ↦ by
        let w : Fin N → ℂ := fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))
        have h1 : star x ⬝ᵥ (fromHerm (rankOneHerm F₀ v) σ *ᵥ x) =
            (star x ⬝ᵥ w) * star (star x ⬝ᵥ w) := by
          simp only [dotProduct, mulVec, rankOne_eval, Pi.star_apply, Finset.mul_sum, star_sum,
            star_mul', star_star, Finset.sum_mul, w]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, Complex.star_def, Complex.mul_conj]
    have hsum_eq : star x ⬝ᵥ (fromHerm qS σ *ᵥ x) =
        ((∑ v ∈ S.vecs, Complex.normSq (star x ⬝ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))) : ℝ) :
          ℂ) := by
      have hfrom : fromHerm qS σ = ∑ v ∈ S.vecs, fromHerm (rankOneHerm F₀ v) σ := by
        dsimp only [qS]
        have h := fromHerm_sum S.vecs (fun _ ↦ (1 : ℝ)) (rankOneHerm F₀)
        simp only [one_smul] at h
        simpa [Finset.sum_apply] using congrFun h σ
      rw [hfrom, sum_mulVec, dotProduct_sum]
      simp_rw [hterm_eq, Complex.ofReal_sum]
    rw [hsum_eq, Complex.lt_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    let Mσ : Matrix (Fin N) (Fin N) ℂ := M.map (σ.comp (algebraMap (𝓞 F₀) F₀))
    have hMσ_det : Mσ.det ≠ 0 := by
      change ((σ.comp (algebraMap (𝓞 F₀) F₀)).mapMatrix M).det ≠ 0
      rw [← RingHom.map_det]
      exact fun h0 ↦ hdet ((IsFractionRing.injective (𝓞 F₀) F₀)
        (σ.injective (h0.trans (map_zero _).symm)))
    have hnot0 : Mσᵀ *ᵥ star x ≠ 0 := fun h0 ↦ hx (by
      have hdetT : Mσᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
      have hstar0 : star x = 0 := by
        by_contra hs0
        exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp ⟨star x, hs0, h0⟩)
      simpa using congrArg star hstar0)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hnot0
    have hdot_ne : star x ⬝ᵥ (fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (M.col j i))) ≠ 0 := by
      intro hz
      apply hj
      simpa [Mσ, mulVec, dotProduct, mul_comm] using hz
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hdot_ne)
      (Finset.single_le_sum
        (f := fun v : Fin N → 𝓞 F₀ ↦
          Complex.normSq (star x ⬝ᵥ fun i ↦ σ (algebraMap (𝓞 F₀) F₀ (v i))))
        (fun _ _ ↦ Complex.normSq_nonneg _) (hcols j))
  let L : Set ↥(hermSubspace F₀ N) :=
    { y | y ∈ ryshkovSet F₀ N ∧ inner ℝ qS y ≤ (S.vecs.card : ℝ) }
  have hL_bdd : Bornology.IsBounded L :=
    (ryshkov_sublevel_bdd F₀ hN isCompact_singleton (Set.singleton_subset_iff.mpr hqS_cone)
      (S.vecs.card : ℝ)).subset fun _ hy ↦ ⟨hy.1, qS, rfl, hy.2⟩
  let _ : FiniteDimensional ℝ ↥(hermSubspace F₀ N) :=
    FiniteDimensional.finiteDimensional_submodule (hermSubspace F₀ N)
  have hclL_rysh : closure L ⊆ ryshkovSet F₀ N :=
    closure_minimal (fun _ hy ↦ hy.1) (ryshkovSet_closed F₀ hN)
  by_cases hLne : (closure L).Nonempty
  · obtain ⟨ε, hε_pos, hε_margin⟩ := cone_margin_pos F₀ hN
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hL_bdd.closure)
      (fun _ hy ↦ (hclL_rysh hy).1) hLne
    let Vfin : Finset (Fin N → 𝓞 F₀) :=
      (sublevel_finite F₀ (isArchMetric_stdArchMetric F₀ N) ε⁻¹).toFinset
    have hsub_V : ∀ M : VoronoiFace F₀ N, S ≤ M → M.vecs ⊆ Vfin := fun M hSM v hv ↦ by
      obtain ⟨qM, hqM, hM_eq⟩ := face_vecs_eq F₀ hN M
      obtain ⟨⟨yM, hyM_arg⟩, _, _⟩ := argmin_nonempty_bdry F₀ hN hqM
      have hyM_L : yM ∈ L := by
        refine ⟨hyM_arg.1, ?_⟩
        dsimp only [qS]
        rw [sum_inner]
        have heq : ∑ u ∈ S.vecs, inner ℝ (rankOneHerm F₀ u) yM = (S.vecs.card : ℝ) := by
          have hall : ∀ u ∈ S.vecs, inner ℝ (rankOneHerm F₀ u) yM = 1 := fun u hu ↦
            ((mem_faceSet F₀ qM u).mp ((mem_faceFinset F₀ hN hqM u).mp
              ((hM_eq hqM).symm ▸ hSM hu))).2 yM hyM_arg
          rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact heq.le
      have hmarg := hε_margin yM (subset_closure hyM_L)
      have hvm := (mem_faceSet F₀ qM v).mp ((mem_faceFinset F₀ hN hqM v).mp ((hM_eq hqM).symm ▸ hv))
      have hnn : 0 ≤ inner ℝ (rankOneHerm F₀ v) (yM - ε • stdHerm F₀ N) := by
        rw [inner_rankOne]
        exact (archMin_pos_and_finite F₀ hN hmarg).1.le.trans
          (archMin_le_archTraceEval F₀ hmarg hvm.1)
      rw [inner_sub_right, real_inner_smul_right (rankOneHerm F₀ v) (stdHerm F₀ N) ε,
        hvm.2 yM hyM_arg, inner_rankOne, stdHerm_eval] at hnn
      rw [Set.Finite.mem_toFinset]
      change archTraceEval F₀ (stdArchMetric F₀ N) v ≤ ε⁻¹
      rw [← one_div, le_div_iff₀ hε_pos]
      linarith
    have himg : VoronoiFace.vecs '' { M : VoronoiFace F₀ N | S ≤ M } ⊆
        (Vfin.powerset : Set (Finset (Fin N → 𝓞 F₀))) := by
      rintro _ ⟨M, hSM, rfl⟩
      exact Finset.mem_powerset.mpr (hsub_V M hSM)
    exact ((Vfin.powerset.finite_toSet).subset himg).of_finite_image
      (fun _ _ _ _ h ↦ VoronoiFace.ext h)
  · have hemp : { M : VoronoiFace F₀ N | S ≤ M } = ∅ := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hSM
      obtain ⟨qM, hqM, hM_eq⟩ := face_vecs_eq F₀ hN M
      obtain ⟨⟨yM, hyM_arg⟩, _, _⟩ := argmin_nonempty_bdry F₀ hN hqM
      refine hLne ⟨yM, subset_closure ⟨hyM_arg.1, ?_⟩⟩
      dsimp only [qS]
      rw [sum_inner]
      have hall : ∀ u ∈ S.vecs, inner ℝ (rankOneHerm F₀ u) yM = 1 := fun u hu ↦
        ((mem_faceSet F₀ qM u).mp ((mem_faceFinset F₀ hN hqM u).mp
          ((hM_eq hqM).symm ▸ hSM hu))).2 yM hyM_arg
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hemp]
    exact Set.finite_empty


/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `finite_voronoiFaces_fundDom` and
`finite_upper_voronoiFaces` (`\label{prop:br-svf-ground}`). -/
theorem ground_siegel_voronoi_finite :
    { S : VoronoiFace ℚ 12 |
      ∃ q ∈ (congCover ℚ (by omega)).fundDom,
        archProdToRyshkov q ∈ voronoiStar ℚ S }.Finite :=
  finite_voronoiFaces_fundDom (by omega) (congCover ℚ (by omega))

end PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite

end
