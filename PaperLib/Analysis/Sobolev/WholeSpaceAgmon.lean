/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import PaperLib.Analysis.FunctionalSpaces.SobolevInequality
import PaperLib.Analysis.PDE.HelmholtzDecomposition.Basic
import PaperLib.Analysis.Sobolev.HessianLaplacian
import PaperLib.Analysis.Sobolev.WholeSpaceMorrey

/-!
# Three-Dimensional Whole-Space Agmon Inequality

This module establishes the scale-invariant three-dimensional whole-space Agmon inequality on
`EuclideanSpace ℝ (Fin 3)`: every `u ∈ C²(ℝ³, ℝ)` satisfying `u ∈ L²(ℝ³)`, `D u ∈ L²(ℝ³)`, and
`Δ u ∈ L²(ℝ³)` belongs to `L^∞(ℝ³)` and satisfies
`‖u x‖ ≤ C * ‖D u‖_{L²}^{1/2} * ‖Δ u‖_{L²}^{1/2}` for all `x ∈ ℝ³` (and the corresponding
`L^∞` estimate), proved under standard Lean axioms.

The proof combines:
1. the whole-space Morrey embedding `W^{1,(6,6)}(ℝ³) ↪ L^∞(ℝ³)`
   (`PaperLib.Sobolev.exists_toReal_eLpNorm_top_le_add_fderiv_of_finrank_lt`),
2. the subcritical whole-space Gagliardo--Nirenberg--Sobolev inequality at `p = 2, p* = 6`
   (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp`),
3. the Calderón--Zygmund `L²` Hessian--Laplacian estimate
   (`PaperLib.Sobolev.exists_eLpNorm_secondDeriv_le_laplacian`),
4. homogeneous Haar dilation scaling (`MeasureTheory.eLpNorm_comp_smul_haar` and
   `MeasureTheory.eLpNorm_fderiv_comp_smul_haar`), and
5. harmonic `L²` Liouville vanishing (`PaperLib.PDE.eq_zero_of_laplacian_eq_zero_of_memLp`) when
   `‖Δ u‖_{L²} = 0`.

## Main results

* `PaperLib.Sobolev.exists_pos_norm_le_agmon_three`: existence of a universal constant `C > 0`
  for the scale-invariant 3D whole-space Agmon `L^∞` inequality.

## References

* S. Agmon, *Lectures on Elliptic Boundary Value Problems*, American Mathematical Society, 2010
  (DOI: `10.1090/chel/369`).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (DOI: `10.1007/978-0-387-70914-7`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics **19**,
  American Mathematical Society, 2010 (DOI: `10.1090/gsm/019`).
-/

public section

noncomputable section

namespace PaperLib.Sobolev

open Filter InnerProductSpace Module _root_.MeasureTheory
open scoped ContDiff ENNReal Laplacian NNReal Topology

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma laplacian_comp_smul {u : Vec3 → ℝ} (hu : ContDiff ℝ 2 u) {r : ℝ} (x : Vec3) :
    Δ (fun y : Vec3 ↦ u (r • y)) x = r ^ 2 * Δ u (r • x) := by
  let L : Vec3 →L[ℝ] Vec3 := r • ContinuousLinearMap.id ℝ Vec3
  have hcomp : (fun y : Vec3 ↦ u (r • y)) = u ∘ L := by
    ext y
    simp [L]
  have hf1 : ∀ y : Vec3, fderiv ℝ (u ∘ L) y = (fderiv ℝ u (L y)).comp L := fun y ↦
    ((hu.differentiable (by norm_num) (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) (L x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (L x)
  have hf2 : fderiv ℝ (fderiv ℝ (u ∘ L)) x =
      ((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ u) (L x)).comp L) := by
    have hfun : fderiv ℝ (u ∘ L) =
        fun y : Vec3 ↦ ((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip L) (fderiv ℝ u (L y)) := by
      ext y v
      simp [hf1 y]
    have h_comp : HasFDerivAt
        (fun y : Vec3 ↦ ((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip L) (fderiv ℝ u (L y)))
        (((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip L).comp
          ((fderiv ℝ (fderiv ℝ u) (L x)).comp L)) x :=
      ((ContinuousLinearMap.compL ℝ Vec3 Vec3 ℝ).flip L).hasFDerivAt.comp x
        (hdu.hasFDerivAt.comp x L.hasFDerivAt)
    rw [hfun]
    exact h_comp.fderiv
  let b := stdOrthonormalBasis ℝ Vec3
  have hdiff_uL : DifferentiableAt ℝ (fderiv ℝ (u ∘ L)) x :=
    ((hu.comp L.contDiff).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hLx : L x = r • x := by simp [L]
  rw [hcomp, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff_uL,
    ← hLx, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (u ∘ L) y (b k)) x (b k) =
      fderiv ℝ (fderiv ℝ (u ∘ L)) x (b k) (b k) := by
    have hfun : (fun y ↦ fderiv ℝ (u ∘ L) y (b k)) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (b k)) ∘ fderiv ℝ (u ∘ L) := rfl
    have hd :=
      ((ContinuousLinearMap.apply ℝ ℝ (b k)).hasFDerivAt.comp x hdiff_uL.hasFDerivAt).fderiv
    rw [hfun, hd]
    rfl
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ u y (b k)) (L x) (b k) =
      fderiv ℝ (fderiv ℝ u) (L x) (b k) (b k) := by
    have hfun : (fun y ↦ fderiv ℝ u y (b k)) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (b k)) ∘ fderiv ℝ u := rfl
    have hd :=
      ((ContinuousLinearMap.apply ℝ ℝ (b k)).hasFDerivAt.comp (L x) hdu.hasFDerivAt).fderiv
    rw [hfun, hd]
    rfl
  rw [h1, h2, hf2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, smul_apply, ContinuousLinearMap.id_apply, L]
  rw [(fderiv ℝ (fderiv ℝ u) (r • x)).map_smul, smul_apply,
    (fderiv ℝ (fderiv ℝ u) (r • x) (b k)).map_smul]
  simp only [smul_eq_mul]
  ring

private lemma continuous_laplacian_of_contDiff {u : Vec3 → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Δ u) := by
  let b := stdOrthonormalBasis ℝ Vec3
  have hfun : Δ u = fun y : Vec3 ↦
      ∑ k : Fin (finrank ℝ Vec3), fderiv ℝ (fun z ↦ fderiv ℝ u z (b k)) y (b k) :=
    funext fun y ↦ laplacian_eq_sum_fderiv_basis b hu y
  rw [hfun]
  have hterm : ∀ k : Fin (finrank ℝ Vec3),
      Continuous (fun y : Vec3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (b k)) y (b k)) := fun k ↦ by
    have hk : ContDiff ℝ 1 (fun z ↦ fderiv ℝ u z (b k)) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hk.continuous_fderiv one_ne_zero).clm_apply continuous_const
  fun_prop

private lemma exists_agmon_three_unscaled :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {v : Vec3 → ℝ}, ContDiff ℝ 2 v →
      MemLp v 2 volume → MemLp (fderiv ℝ v) 2 volume → MemLp (Δ v) 2 volume →
      MemLp v ⊤ volume ∧
        (∀ x : Vec3, ‖v x‖ ≤
          C₀ * ((eLpNorm (fderiv ℝ v) 2 volume).toReal + (eLpNorm (Δ v) 2 volume).toReal)) := by
  have hdim : finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  have h3lt6 : (finrank ℝ Vec3 : ℝ≥0) < 6 := by
    rw [hdim]
    norm_num
  have h1le6 : (1 : ℝ≥0) ≤ 6 := by norm_num
  obtain ⟨C_mor, hC_mor_pos, hmor⟩ :=
    exists_toReal_eLpNorm_top_le_add_fderiv_of_finrank_lt (E := Vec3) (F := ℝ) (μ := volume)
      h3lt6 h1le6
  have h1le2 : (1 : ℝ≥0) ≤ 2 := by norm_num
  have h2lt3 : (2 : ℝ) < finrank ℝ Vec3 := by
    rw [hdim]
    norm_num
  have h6eq : ((6 : ℝ≥0) : ℝ)⁻¹ = ((2 : ℝ≥0) : ℝ)⁻¹ - (finrank ℝ Vec3 : ℝ)⁻¹ := by
    rw [hdim]
    norm_num
  let C_gns1 : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Vec3) 2
  have hC_gns1_pos : 0 < C_gns1 :=
    sNormLESNormFDerivOfEqConst_pos (F := ℝ) (volume : Measure Vec3) h1le2 h2lt3
  let C_gns2 : ℝ≥0 := SNormLESNormFDerivOfEqConst (Vec3 →L[ℝ] ℝ) (volume : Measure Vec3) 2
  have hC_gns2_pos : 0 < C_gns2 :=
    sNormLESNormFDerivOfEqConst_pos (F := Vec3 →L[ℝ] ℝ) (volume : Measure Vec3) h1le2 h2lt3
  obtain ⟨C_cz, hC_cz_pos, hcz⟩ :=
    exists_eLpNorm_secondDeriv_le_laplacian (E := Vec3) (p := 2) (by norm_num) (by norm_num)
  let C₀ : ℝ := C_mor * max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz)
  have hC₀_pos : 0 < C₀ := by
    have hmax_pos : 0 < max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz) :=
      lt_max_of_lt_left (NNReal.coe_pos.mpr hC_gns1_pos)
    exact mul_pos hC_mor_pos hmax_pos
  refine ⟨C₀, hC₀_pos, fun {v} hv hv2 hdv2 hΔ2 ↦ ?_⟩
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hv6_mem : MemLp v (6 : ℝ≥0) volume :=
    memLp_of_contDiff_of_memLp_fderiv (E := Vec3) (F := ℝ) volume hv1 hv2 hdv2 h1le2 h2lt3 h6eq
  have hv6_le : eLpNorm v (6 : ℝ≥0) volume ≤ (C_gns1 : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 2 volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp (E := Vec3) (F := ℝ) volume hv1 hv2 h1le2 h2lt3 h6eq
  have hv6_toReal :
      (eLpNorm v (6 : ℝ≥0) volume).toReal ≤
        (C_gns1 : ℝ) * (eLpNorm (fderiv ℝ v) 2 volume).toReal := by
    have hfin : (C_gns1 : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 2 volume ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hdv2.eLpNorm_ne_top
    have hr := ENNReal.toReal_mono hfin hv6_le
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
  obtain ⟨hd2v_mem, _, hd2v_le, hd2v_toReal⟩ := hcz hv hdv2 hΔ2 hΔ2
  have hdv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
  have hdv6_mem : MemLp (fderiv ℝ v) (6 : ℝ≥0) volume :=
    memLp_of_contDiff_of_memLp_fderiv (E := Vec3) (F := Vec3 →L[ℝ] ℝ) volume
      hdv1 hdv2 hd2v_mem h1le2 h2lt3 h6eq
  have hdv6_le :
      eLpNorm (fderiv ℝ v) (6 : ℝ≥0) volume ≤
        (C_gns2 : ℝ≥0∞) * eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq_of_memLp (E := Vec3) (F := Vec3 →L[ℝ] ℝ) volume
      hdv1 hdv2 h1le2 h2lt3 h6eq
  have hdv6_toReal :
      (eLpNorm (fderiv ℝ v) (6 : ℝ≥0) volume).toReal ≤
        (C_gns2 : ℝ) * C_cz * (eLpNorm (Δ v) 2 volume).toReal := by
    have hfin : (C_gns2 : ℝ≥0∞) * eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hd2v_mem.eLpNorm_ne_top
    have hr := ENNReal.toReal_mono hfin hdv6_le
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
    calc (eLpNorm (fderiv ℝ v) (6 : ℝ≥0) volume).toReal
        ≤ (C_gns2 : ℝ) * (eLpNorm (fderiv ℝ (fderiv ℝ v)) 2 volume).toReal := hr
      _ ≤ (C_gns2 : ℝ) * (C_cz * (eLpNorm (Δ v) 2 volume).toReal) :=
          mul_le_mul_of_nonneg_left hd2v_toReal C_gns2.coe_nonneg
      _ = (C_gns2 : ℝ) * C_cz * (eLpNorm (Δ v) 2 volume).toReal := by ring
  obtain ⟨hv_top, hpt, _⟩ := hmor hv1 hv6_mem hdv6_mem
  refine ⟨hv_top, fun x ↦ ?_⟩
  have hsum :
      (eLpNorm v (6 : ℝ≥0) volume).toReal + (eLpNorm (fderiv ℝ v) (6 : ℝ≥0) volume).toReal ≤
        max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz) *
          ((eLpNorm (fderiv ℝ v) 2 volume).toReal + (eLpNorm (Δ v) 2 volume).toReal) := by
    have h1 : (C_gns1 : ℝ) * (eLpNorm (fderiv ℝ v) 2 volume).toReal ≤
        max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz) * (eLpNorm (fderiv ℝ v) 2 volume).toReal :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
    have h2 : (C_gns2 : ℝ) * C_cz * (eLpNorm (Δ v) 2 volume).toReal ≤
        max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz) * (eLpNorm (Δ v) 2 volume).toReal :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg
    linarith
  calc ‖v x‖
      ≤ C_mor * ((eLpNorm v (6 : ℝ≥0) volume).toReal +
          (eLpNorm (fderiv ℝ v) (6 : ℝ≥0) volume).toReal) := hpt x
    _ ≤ C_mor * (max (C_gns1 : ℝ) ((C_gns2 : ℝ) * C_cz) *
          ((eLpNorm (fderiv ℝ v) 2 volume).toReal + (eLpNorm (Δ v) 2 volume).toReal)) :=
        mul_le_mul_of_nonneg_left hsum hC_mor_pos.le
    _ = C₀ * ((eLpNorm (fderiv ℝ v) 2 volume).toReal + (eLpNorm (Δ v) 2 volume).toReal) := by
        simp [C₀, mul_assoc]

/-- **Three-dimensional whole-space Agmon inequality.** There exists a universal constant `C > 0`
such that every `u ∈ C²(ℝ³, ℝ)` with `u ∈ L²(ℝ³)`, `fderiv ℝ u ∈ L²(ℝ³)`, and `Δ u ∈ L²(ℝ³)`
satisfies `u ∈ L^∞(ℝ³)` and the scale-invariant pointwise and `L^∞` multiplicative bounds
`‖u x‖ ≤ C * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ (1 / 2) *`
`(eLpNorm (Δ u) 2 volume).toReal ^ (1 / 2)`. -/
theorem exists_pos_norm_le_agmon_three :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin 3) → ℝ}, ContDiff ℝ 2 u →
      MemLp u 2 volume → MemLp (fderiv ℝ u) 2 volume → MemLp (Δ u) 2 volume →
      MemLp u ⊤ volume ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ≤
          C * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm (Δ u) 2 volume).toReal ^ (1 / 2 : ℝ)) ∧
        (eLpNorm u ⊤ volume).toReal ≤
          C * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ (1 / 2 : ℝ) *
            (eLpNorm (Δ u) 2 volume).toReal ^ (1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_agmon_three_unscaled
  refine ⟨2 * C₀, by positivity, fun {u} hu hu2 hdu2 hΔ2 ↦ ?_⟩
  obtain ⟨hu_top, _⟩ := hC₀ hu hu2 hdu2 hΔ2
  have hdim : finrank ℝ Vec3 = 3 := finrank_euclideanSpace_fin
  have hscaled : ∀ {r : ℝ}, 0 < r → ∀ x : Vec3,
      ‖u x‖ ≤ C₀ * (r ^ (-(1 / 2 : ℝ)) * (eLpNorm (fderiv ℝ u) 2 volume).toReal +
        r ^ (1 / 2 : ℝ) * (eLpNorm (Δ u) 2 volume).toReal) := by
    intro r hr x
    let ur : Vec3 → ℝ := fun y ↦ u (r • y)
    have hL : ContDiff ℝ 2 (fun y : Vec3 ↦ r • y) :=
      (r • ContinuousLinearMap.id ℝ Vec3).contDiff
    have hur : ContDiff ℝ 2 ur := hu.comp hL
    have hur2_eq : eLpNorm ur 2 volume =
        ENNReal.ofReal (r ^ (-(3 : ℝ) / 2)) * eLpNorm u 2 volume := by
      have h := eLpNorm_comp_smul_haar (volume : Measure Vec3) u hr (q := 2) (by norm_num)
      simpa [ur, hdim] using h
    have hur2 : MemLp ur 2 volume :=
      memLp_iff.mpr <| by
        rw [hur2_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu2.eLpNorm_lt_top
    have hdur2_eq : eLpNorm (fderiv ℝ ur) 2 volume =
        ENNReal.ofReal (r ^ (-(1 / 2 : ℝ))) * eLpNorm (fderiv ℝ u) 2 volume := by
      have h := eLpNorm_fderiv_comp_smul_haar (volume : Measure Vec3) u hr (p := 2) (by norm_num)
      simp only [ENNReal.coe_ofNat, hdim] at h
      dsimp only [ur]
      rw [h]
      congr 3
      norm_num
    have hdur2 : MemLp (fderiv ℝ ur) 2 volume :=
      memLp_iff.mpr <| by
        rw [hdur2_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdu2.eLpNorm_lt_top
    have hΔur_fun : Δ ur = (r ^ 2) • fun y : Vec3 ↦ Δ u (r • y) :=
      funext fun y ↦ laplacian_comp_smul hu y
    have hΔur2_eq : eLpNorm (Δ ur) 2 volume =
        ENNReal.ofReal (r ^ (1 / 2 : ℝ)) * eLpNorm (Δ u) 2 volume := by
      rw [hΔur_fun, eLpNorm_const_smul]
      have hc := eLpNorm_comp_smul_haar (volume : Measure Vec3) (Δ u) hr (q := 2) (by norm_num)
      simp only [ENNReal.coe_ofNat, hdim] at hc
      rw [hc, ← mul_assoc, ← ofReal_norm (r ^ 2), Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [← Real.rpow_two r, ← Real.rpow_add hr]
      congr 1
      norm_num
    have hΔur2 : MemLp (Δ ur) 2 volume :=
      memLp_iff.mpr <| by
        rw [hΔur2_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΔ2.eLpNorm_lt_top
    obtain ⟨_, hpt_r⟩ := hC₀ hur hur2 hdur2 hΔur2
    have hux : u x = ur (r⁻¹ • x) := by
      simp [ur, smul_smul, hr.ne']
    have hpt := hpt_r (r⁻¹ • x)
    rw [← hux] at hpt
    have hdur2_toReal :
        (eLpNorm (fderiv ℝ ur) 2 volume).toReal =
          r ^ (-(1 / 2 : ℝ)) * (eLpNorm (fderiv ℝ u) 2 volume).toReal := by
      rw [hdur2_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hΔur2_toReal :
        (eLpNorm (Δ ur) 2 volume).toReal =
          r ^ (1 / 2 : ℝ) * (eLpNorm (Δ u) 2 volume).toReal := by
      rw [hΔur2_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rwa [hdur2_toReal, hΔur2_toReal] at hpt
  have hpt_all : ∀ x : Vec3, ‖u x‖ ≤
      2 * C₀ * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm (Δ u) 2 volume).toReal ^ (1 / 2 : ℝ) := by
    intro x
    set A : ℝ := (eLpNorm (fderiv ℝ u) 2 volume).toReal
    set B : ℝ := (eLpNorm (Δ u) 2 volume).toReal
    have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
    have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ 2 * C₀ * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by positivity
    by_cases hB0 : B = 0
    · have hΔ_norm0 : eLpNorm (Δ u) 2 volume = 0 := by
        rw [ENNReal.toReal_eq_zero_iff] at hB0
        rcases hB0 with h0 | htop
        · exact h0
        · exact absurd htop hΔ2.eLpNorm_ne_top
      have hΔ_ae : Δ u =ᵐ[volume] 0 :=
        (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hΔ_norm0
      have hΔ_cont : Continuous (Δ u) := continuous_laplacian_of_contDiff hu
      have hΔ_eq0 : ∀ y : Vec3, Δ u y = 0 := fun y ↦ by
        by_contra hy
        have hopen : IsOpen {z : Vec3 | Δ u z ≠ 0} := isOpen_ne.preimage hΔ_cont
        have hpos : 0 < volume {z : Vec3 | Δ u z ≠ 0} := hopen.measure_pos volume ⟨y, hy⟩
        have hzero : volume {z : Vec3 | Δ u z ≠ 0} = 0 :=
          ae_iff.mp (hΔ_ae.mono fun _ hz ↦ hz)
        exact hpos.ne' hzero
      have hu0 : ∀ y : Vec3, u y = 0 :=
        PaperLib.PDE.eq_zero_of_laplacian_eq_zero_of_memLp hu hu2 (by norm_num) (by norm_num) hΔ_eq0
      rw [hu0 x, norm_zero]
      exact hrhs_nn
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      by_cases hA0 : A = 0
      · have hle_eps : ∀ ε : ℝ, 0 < ε → ‖u x‖ ≤ ε := by
          intro ε hε
          let r : ℝ := (ε / (C₀ * B + 1)) ^ 2
          have hr_pos : 0 < r := by positivity
          have h1 := hscaled hr_pos x
          simp only [A, hA0, mul_zero, zero_add] at h1
          have hr_sqrt : r ^ (1 / 2 : ℝ) = ε / (C₀ * B + 1) := by
            dsimp only [r]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hr_sqrt] at h1
          have h2 : C₀ * (ε / (C₀ * B + 1) * B) = ε * ((C₀ * B) / (C₀ * B + 1)) := by ring
          rw [h2] at h1
          have hfrac : (C₀ * B) / (C₀ * B + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          exact h1.trans (mul_le_of_le_one_right hε.le hfrac)
        have hu0 : ‖u x‖ ≤ 0 := le_of_forall_pos_le_add fun ε hε ↦ by
          simpa using hle_eps ε hε
        exact hu0.trans hrhs_nn
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hr_pos : 0 < A / B := div_pos hA_pos hB_pos
        have h1 := hscaled hr_pos x
        have hterm1 : (A / B) ^ (-(1 / 2 : ℝ)) * A = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
          have hA1 : A = A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hA_pos]
            norm_num
          calc (A / B) ^ (-(1 / 2 : ℝ)) * A
              = B ^ (1 / 2 : ℝ) / A ^ (1 / 2 : ℝ) * A := by
                rw [Real.rpow_neg (div_nonneg hA_nn hB_nn), Real.div_rpow hA_nn hB_nn, inv_div]
            _ = B ^ (1 / 2 : ℝ) * (A / A ^ (1 / 2 : ℝ)) := by ring
            _ = B ^ (1 / 2 : ℝ) * ((A ^ (1 / 2 : ℝ) * A ^ (1 / 2 : ℝ)) / A ^ (1 / 2 : ℝ)) := by
                conv_lhs => rhs; arg 1; rw [hA1]
            _ = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
                rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hA_pos _).ne']
                ring
        have hterm2 : (A / B) ^ (1 / 2 : ℝ) * B = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
          have hB1 : B = B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hB_pos]
            norm_num
          calc (A / B) ^ (1 / 2 : ℝ) * B
              = A ^ (1 / 2 : ℝ) * (B / B ^ (1 / 2 : ℝ)) := by
                rw [Real.div_rpow hA_nn hB_nn, div_mul_eq_mul_div, mul_div_assoc]
            _ = A ^ (1 / 2 : ℝ) * ((B ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)) / B ^ (1 / 2 : ℝ)) := by
                conv_lhs => rhs; arg 1; rw [hB1]
            _ = A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
                rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hB_pos _).ne']
        rw [hterm1, hterm2] at h1
        linarith
  refine ⟨hu_top, hpt_all, ?_⟩
  have hle_enn : eLpNorm u ⊤ volume ≤
      ENNReal.ofReal (2 * C₀ * (eLpNorm (fderiv ℝ u) 2 volume).toReal ^ (1 / 2 : ℝ) *
        (eLpNorm (Δ u) 2 volume).toReal ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_exponent_top hu.continuous.aestronglyMeasurable]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpt_all x)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

example : ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContDiff ℝ 2 u ∧ MemLp u 2 volume ∧ MemLp (fderiv ℝ u) 2 volume ∧
      MemLp (Δ u) 2 volume ∧ u 0 = 1 := by
  let η : ContDiffBump (0 : Vec3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hcd : ContDiff ℝ 2 (η : Vec3 → ℝ) := (η.contDiff : ContDiff ℝ ∞ _).of_le (by simp)
  have hcs : HasCompactSupport (η : Vec3 → ℝ) := η.hasCompactSupport
  refine ⟨η, hcd, hcd.continuous.memLp_of_hasCompactSupport hcs, ?_, ?_,
    η.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))⟩
  · have hdf : Continuous (fderiv ℝ (η : Vec3 → ℝ)) :=
      hcd.continuous_fderiv (by norm_num)
    exact hdf.memLp_of_hasCompactSupport (hcs.fderiv ℝ)
  · let b := stdOrthonormalBasis ℝ Vec3
    have hfun : Δ (η : Vec3 → ℝ) = fun y : Vec3 ↦
        ∑ k : Fin (finrank ℝ Vec3), fderiv ℝ (fun z ↦ fderiv ℝ (η : Vec3 → ℝ) z (b k)) y (b k) :=
      funext fun y ↦ laplacian_eq_sum_fderiv_basis b hcd y
    have hterm_cs : ∀ k : Fin (finrank ℝ Vec3), HasCompactSupport
        (fun y : Vec3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ (η : Vec3 → ℝ) z (b k)) y (b k)) :=
      fun k ↦
        (((hcs.fderiv ℝ).comp_left (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (b k)) rfl).fderiv ℝ).comp_left
          (g := fun L : Vec3 →L[ℝ] ℝ ↦ L (b k)) rfl
    have hcs_lap : HasCompactSupport (Δ (η : Vec3 → ℝ)) := by
      rw [hfun]
      have hs : (fun y : Vec3 ↦ ∑ k : Fin (finrank ℝ Vec3),
          fderiv ℝ (fun z ↦ fderiv ℝ (η : Vec3 → ℝ) z (b k)) y (b k)) =
          ∑ k : Fin (finrank ℝ Vec3),
            fun y : Vec3 ↦ fderiv ℝ (fun z ↦ fderiv ℝ (η : Vec3 → ℝ) z (b k)) y (b k) := by
        ext y
        simp only [Finset.sum_apply]
      rw [hs]
      exact HasCompactSupport.finset_sum fun k _ ↦ hterm_cs k
    exact (continuous_laplacian_of_contDiff hcd).memLp_of_hasCompactSupport hcs_lap

end PaperLib.Sobolev

end
