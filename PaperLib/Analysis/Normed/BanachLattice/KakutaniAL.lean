/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.Normed.BanachLattice.ALSpace
import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import PaperLib.Analysis.Normed.BanachLattice.DisjointSequence
import PaperLib.Analysis.Normed.BanachLattice.Kakutani
import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import PaperLib.MeasureTheory.Measure.MutuallySingularFamily
import PaperLib.MeasureTheory.Measure.RadonDecomposition
import PaperLib.MeasureTheory.Measure.RegularRieszMarkov
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Zorn
import TauCeti.MeasureTheory.Function.Lp.Order
import TauCeti.MeasureTheory.VectorMeasure.Variation.Regular

/-!
# Kakutani's Representation Theorem for Abstract `L`-Spaces and Contractive Projections

This module develops Kakutani's concrete $L^1(\mu)$ representation theorem for abstract $L$-spaces
(`HasALNorm`) and its application to ranges of contractive projections, proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Disjoint-union gluing for $L^1$ spaces**:
   - `PaperLib.BanachLattice.lpLpOneEquivMeasureSum`: for any family of measurable spaces
     `(K i)_{i : I}` with measures `μ i : Measure (K i)`, the $\ell^1$-direct sum
     `lp (fun i ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1` is linearly isometrically equivalent to
     `MeasureTheory.Lp ℝ 1 (MeasureTheory.Measure.sum (fun i ↦ (μ i).map (Sigma.mk i)))`.
2. **Kakutani's $AL$-space representation theorem**:
   - `PaperLib.BanachLattice.exists_measure_linearIsometryEquiv_lp_one_of_hasALNorm`: every
     complete real normed lattice `E : Type u` with `HasSolidNorm E` and `HasALNorm E` is linearly
     isometrically equivalent to `MeasureTheory.Lp ℝ 1 μ` for some measurable space `Ω : Type u`
     and measure `μ : Measure Ω`.
3. **Range of a contractive projection on an $AL$-space**:
   - `PaperLib.BanachLattice.exists_measure_linearIsometryEquiv_range_of_norm_proj_le_one`: the
     range of any contractive idempotent continuous linear operator `P : Z →L[ℝ] Z` (`P.comp P = P`,
     `‖P‖ ≤ 1`) on a complete $AL$-space `Z : Type u` is linearly isometrically equivalent to
     `MeasureTheory.Lp ℝ 1 μ` for some measure space `(Ω, μ)` with `Ω : Type u`.

## Main declarations

- `PaperLib.BanachLattice.lpLpOneEquivMeasureSum`
- `PaperLib.BanachLattice.exists_measure_linearIsometryEquiv_lp_one_of_hasALNorm`
- `PaperLib.BanachLattice.exists_measure_linearIsometryEquiv_range_of_norm_proj_le_one`

## References

- S. Kakutani, *Concrete Representation of Abstract $(L)$-Spaces and the Mean Ergodic Theorem*,
  Ann. of Math. (2) **42** (1941), 523–537, doi:10.2307/1968915.
- H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer, 1974,
  doi:10.1007/978-3-642-65970-6.
- P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, doi:10.1007/978-3-642-76724-1.
- H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Springer, 1974,
  doi:10.1007/978-3-642-65762-7.
-/

public section

open BanachLattice Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.BanachLattice

universe u

/-! ### 1. Disjoint-Union Gluing for `Lp ℝ 1` -/

section DisjointUnionLpOne

private lemma measurable_sigmaMk' {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    (i : I) : Measurable (Sigma.mk i : K i → Σ j, K j) :=
  fun _ hU ↦ (MeasurableSpace.measurableSet_iInf.mp hU) i

private noncomputable def lpOneRep {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) (i : I) :
    K i → ℝ :=
  (MeasureTheory.Lp.aestronglyMeasurable (f i)).mk (f i)

private lemma measurable_lpOneRep {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) (i : I) :
    Measurable (lpOneRep f i) :=
  (MeasureTheory.Lp.aestronglyMeasurable (f i)).stronglyMeasurable_mk.measurable

private lemma lpOneRep_ae_eq {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) (i : I) :
    (f i : K i → ℝ) =ᵐ[μ i] lpOneRep f i :=
  (MeasureTheory.Lp.aestronglyMeasurable (f i)).ae_eq_mk

private noncomputable def glueLpOneFun {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) :
    (Σ i : I, K i) → ℝ :=
  fun ⟨i, x⟩ ↦ lpOneRep f i x

private lemma measurable_glueLpOneFun {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) :
    Measurable (glueLpOneFun f) := by
  intro s hs; rw [MeasurableSpace.measurableSet_iInf]
  intro i; exact (measurable_lpOneRep f i) hs

private lemma ae_eq_of_forall_ae_eq_sum {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} {g₁ g₂ : (Σ i : I, K i) → ℝ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (h : ∀ i : I, (fun x ↦ g₁ ⟨i, x⟩) =ᵐ[μ i] fun x ↦ g₂ ⟨i, x⟩) :
    g₁ =ᵐ[MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))] g₂ := by
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  have hs : MeasurableSet {ω : Σ i : I, K i | ¬ g₁ ω = g₂ ω} :=
    (measurableSet_eq_fun hg₁ hg₂).compl
  rw [MeasureTheory.Measure.sum_apply _ hs, CompleteLattice.summable.tsum_eq_zero_iff]
  intro i
  rw [MeasureTheory.Measure.map_apply (measurable_sigmaMk' i) hs]
  exact MeasureTheory.ae_iff.mp (h i)

private lemma eLpNorm_glueLpOneFun {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    (μ : ∀ i, Measure (K i)) (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) :
    MeasureTheory.eLpNorm (glueLpOneFun f) 1
        (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))) =
      ENNReal.ofReal ‖f‖ := by
  have hg_meas : Measurable (glueLpOneFun f) := measurable_glueLpOneFun f
  rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable,
    MeasureTheory.lintegral_sum_measure]
  have hterm : ∀ i : I,
      ∫⁻ ω, ‖glueLpOneFun f ω‖ₑ ∂((μ i).map (Sigma.mk i)) = ENNReal.ofReal ‖f i‖ := fun i ↦ by
    rw [MeasureTheory.lintegral_map hg_meas.eNorm (measurable_sigmaMk' i)]
    have hcongr : (fun x : K i ↦ ‖glueLpOneFun f ⟨i, x⟩‖ₑ) =ᵐ[μ i]
        fun x : K i ↦ ‖(f i : K i → ℝ) x‖ₑ :=
      (lpOneRep_ae_eq f i).symm.mono fun x hx ↦ by dsimp [glueLpOneFun]; rw [hx]
    rw [MeasureTheory.lintegral_congr_ae hcongr,
      ← MeasureTheory.eLpNorm_one_eq_lintegral_eNorm (MeasureTheory.Lp.aestronglyMeasurable (f i)),
      ← ENNReal.ofReal_toReal (MeasureTheory.Lp.eLpNorm_ne_top (f i)),
      ← MeasureTheory.Lp.norm_def (f i)]
  simp_rw [hterm]
  have hsum : Summable fun i : I ↦ ‖f i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp f).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
  let f_nn : I → ℝ≥0 := fun i ↦ ⟨‖f i‖, norm_nonneg (f i)⟩
  have hsum_nn : Summable f_nn :=
    NNReal.summable_coe.mp (show Summable fun i : I ↦ (f_nn i : ℝ) from hsum)
  have htsum_eq : ∑' i : I, ENNReal.ofReal ‖f i‖ = ENNReal.ofReal (∑' i : I, ‖f i‖) := by
    have hcoe : (fun i : I ↦ ENNReal.ofReal ‖f i‖) = fun i : I ↦ (f_nn i : ℝ≥0∞) := by
      ext i; exact ENNReal.ofReal_eq_coe_nnreal (norm_nonneg (f i))
    rw [hcoe, ← ENNReal.coe_tsum hsum_nn, ENNReal.ofReal_eq_coe_nnreal
      (tsum_nonneg fun i ↦ norm_nonneg (f i))]
    congr 1; exact NNReal.eq (NNReal.coe_tsum (f := f_nn))
  have hfnorm : HasSum (fun i : I ↦ ‖f i‖) ‖f‖ := by
    simpa using lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) f
  rw [htsum_eq, hfnorm.tsum_eq]

private lemma memLp_glueLpOneFun {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    (μ : ∀ i, Measure (K i)) (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) :
    MeasureTheory.MemLp (glueLpOneFun f) 1
      (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))) := by
  change MeasureTheory.eLpNorm (glueLpOneFun f) 1
    (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))) < ⊤
  rw [eLpNorm_glueLpOneFun μ f]
  exact ENNReal.ofReal_lt_top

private noncomputable def lpLpOneToMeasureSum {I : Type u} {K : I → Type u}
    [∀ i, MeasurableSpace (K i)] (μ : ∀ i, Measure (K i)) :
    lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1 →ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))) where
  toFun f := (memLp_glueLpOneFun μ f).toLp (glueLpOneFun f)
  map_add' f₁ f₂ := by
    refine MeasureTheory.Lp.ext ?_
    refine ((memLp_glueLpOneFun μ (f₁ + f₂)).coeFn_toLp).trans ?_
    refine (ae_eq_of_forall_ae_eq_sum (measurable_glueLpOneFun (f₁ + f₂))
      ((measurable_glueLpOneFun f₁).add (measurable_glueLpOneFun f₂)) fun i ↦ ?_).trans ?_
    · exact ((lpOneRep_ae_eq (f₁ + f₂) i).symm.trans
        (MeasureTheory.Lp.coeFn_add (f₁ i) (f₂ i))).trans
        ((lpOneRep_ae_eq f₁ i).add (lpOneRep_ae_eq f₂ i))
    · exact ((memLp_glueLpOneFun μ f₁).coeFn_toLp.add
        (memLp_glueLpOneFun μ f₂).coeFn_toLp).symm.trans
        (MeasureTheory.Lp.coeFn_add ((memLp_glueLpOneFun μ f₁).toLp (glueLpOneFun f₁))
          ((memLp_glueLpOneFun μ f₂).toLp (glueLpOneFun f₂))).symm
  map_smul' c f := by
    refine MeasureTheory.Lp.ext ?_
    refine ((memLp_glueLpOneFun μ (c • f)).coeFn_toLp).trans ?_
    refine (ae_eq_of_forall_ae_eq_sum (measurable_glueLpOneFun (c • f))
      ((measurable_glueLpOneFun f).const_smul c) fun i ↦ ?_).trans ?_
    · exact ((lpOneRep_ae_eq (c • f) i).symm.trans
        (MeasureTheory.Lp.coeFn_smul c (f i))).trans ((lpOneRep_ae_eq f i).const_smul c)
    · exact ((memLp_glueLpOneFun μ f).coeFn_toLp.const_smul c).symm.trans
        (MeasureTheory.Lp.coeFn_smul c ((memLp_glueLpOneFun μ f).toLp (glueLpOneFun f))).symm
  norm_map' f := by
    change ‖(memLp_glueLpOneFun μ f).toLp (glueLpOneFun f)‖ = ‖f‖
    rw [MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (memLp_glueLpOneFun μ f).coeFn_toLp,
      eLpNorm_glueLpOneFun μ f, ENNReal.toReal_ofReal (norm_nonneg f)]

private lemma lpLpOneToMeasureSum_surjective {I : Type u} {K : I → Type u}
    [∀ i, MeasurableSpace (K i)] (μ : ∀ i, Measure (K i)) :
    Function.Surjective (lpLpOneToMeasureSum μ) := by
  intro G
  let ν : Measure (Σ i : I, K i) := MeasureTheory.Measure.sum (fun i ↦ (μ i).map (Sigma.mk i))
  let g₀ : (Σ i : I, K i) → ℝ := (MeasureTheory.Lp.aestronglyMeasurable G).mk G
  have hg₀_meas : Measurable g₀ :=
    (MeasureTheory.Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable
  have hg₀_ae : (G : (Σ i : I, K i) → ℝ) =ᵐ[ν] g₀ :=
    (MeasureTheory.Lp.aestronglyMeasurable G).ae_eq_mk
  have hg₀_eLp : MeasureTheory.eLpNorm g₀ 1 ν =
      ∑' i : I, MeasureTheory.eLpNorm (fun x : K i ↦ g₀ ⟨i, x⟩) 1 (μ i) := by
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hg₀_meas.aestronglyMeasurable,
      MeasureTheory.lintegral_sum_measure]
    refine tsum_congr fun i ↦ ?_
    rw [MeasureTheory.lintegral_map hg₀_meas.eNorm (measurable_sigmaMk' i)]
    have hcomp : Measurable (fun x : K i ↦ g₀ ⟨i, x⟩) := hg₀_meas.comp (measurable_sigmaMk' i)
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hcomp.aestronglyMeasurable]
  have htsum_lt_top : ∑' i : I, MeasureTheory.eLpNorm (fun x : K i ↦ g₀ ⟨i, x⟩) 1 (μ i) < ⊤ := by
    rw [← hg₀_eLp, ← MeasureTheory.eLpNorm_congr_ae hg₀_ae]
    exact MeasureTheory.Lp.eLpNorm_lt_top G
  have hmem_i : ∀ i : I, MeasureTheory.MemLp (fun x : K i ↦ g₀ ⟨i, x⟩) 1 (μ i) := fun i ↦
    lt_of_le_of_lt
      (le_tsum (fun j ↦ MeasureTheory.eLpNorm (fun x : K j ↦ g₀ ⟨j, x⟩) 1 (μ j)) i)
      htsum_lt_top
  let f₀ : ∀ i : I, MeasureTheory.Lp ℝ 1 (μ i) := fun i ↦ (hmem_i i).toLp (fun x ↦ g₀ ⟨i, x⟩)
  have hf₀_norm : ∀ i : I,
      ENNReal.ofReal ‖f₀ i‖ = MeasureTheory.eLpNorm (fun x : K i ↦ g₀ ⟨i, x⟩) 1 (μ i) := fun i ↦ by
    rw [MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (hmem_i i).coeFn_toLp,
      ENNReal.ofReal_toReal (hmem_i i).eLpNorm_lt_top.ne]
  let f_nn : I → ℝ≥0 := fun i ↦ ⟨‖f₀ i‖, norm_nonneg _⟩
  have hsum_nn : Summable f_nn := by
    refine ENNReal.tsum_coe_ne_top_iff_summable.mp ?_
    have hcoe : (fun i : I ↦ (f_nn i : ℝ≥0∞)) =
        fun i : I ↦ MeasureTheory.eLpNorm (fun x : K i ↦ g₀ ⟨i, x⟩) 1 (μ i) := by
      ext i; rw [← hf₀_norm i, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hcoe]; exact htsum_lt_top.ne
  have hf₀_mem : Memℓp f₀ 1 := by
    refine memℓp_gen ?_
    have hsum_r : Summable fun i : I ↦ ‖f₀ i‖ := NNReal.summable_coe.mpr hsum_nn
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hsum_r
  let f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1 := ⟨f₀, hf₀_mem⟩
  refine ⟨f, MeasureTheory.Lp.ext ?_⟩
  refine ((memLp_glueLpOneFun μ f).coeFn_toLp).trans ?_
  refine (ae_eq_of_forall_ae_eq_sum (measurable_glueLpOneFun f) hg₀_meas fun i ↦ ?_).trans
    hg₀_ae.symm
  exact (lpOneRep_ae_eq f i).symm.trans (hmem_i i).coeFn_toLp

/-- **Disjoint-union gluing for $L^1$ spaces**: for any family of measurable spaces `(K i)_{i : I}`
with measures `μ i : Measure (K i)`, `lp (fun i ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1` is linearly
isometrically equivalent to
`MeasureTheory.Lp ℝ 1 (MeasureTheory.Measure.sum (fun i ↦ (μ i).map (Sigma.mk i)))`. -/
noncomputable def lpLpOneEquivMeasureSum {I : Type u} {K : I → Type u}
    [∀ i, MeasurableSpace (K i)] (μ : ∀ i, Measure (K i)) :
    lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1 ≃ₗᵢ[ℝ]
      MeasureTheory.Lp ℝ 1 (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))) :=
  LinearIsometryEquiv.ofSurjective (lpLpOneToMeasureSum μ) (lpLpOneToMeasureSum_surjective μ)

private lemma ae_eq_fiber_of_ae_eq_sum {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    {μ : ∀ i, Measure (K i)} {g₁ g₂ : (Σ i : I, K i) → ℝ}
    (h : g₁ =ᵐ[MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))] g₂) (i : I) :
    (fun x ↦ g₁ ⟨i, x⟩) =ᵐ[μ i] fun x ↦ g₂ ⟨i, x⟩ := by
  obtain ⟨B, hB_sub, hB_meas, hB_null⟩ :=
    exists_measurable_superset_of_null (MeasureTheory.ae_iff.mp h)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine measure_mono_null (fun x hx ↦ hB_sub hx)
    (show (μ i) (Sigma.mk i ⁻¹' B) = 0 from ?_)
  rw [← MeasureTheory.Measure.map_apply (measurable_sigmaMk' i) hB_meas]
  have hle : ((μ i).map (Sigma.mk i)) B ≤
      (MeasureTheory.Measure.sum (fun j : I ↦ (μ j).map (Sigma.mk j))) B := by
    rw [MeasureTheory.Measure.sum_apply _ hB_meas]
    exact le_tsum (fun j ↦ ((μ j).map (Sigma.mk j)) B) i
  exact nonpos_iff_eq_zero.mp (hle.trans_eq hB_null)

/-- Fiberwise almost-everywhere evaluation formula for `lpLpOneEquivMeasureSum`. -/
theorem lpLpOneEquivMeasureSum_apply {I : Type u} {K : I → Type u} [∀ i, MeasurableSpace (K i)]
    (μ : ∀ i, Measure (K i)) (f : lp (fun i : I ↦ MeasureTheory.Lp ℝ 1 (μ i)) 1) (i : I) :
    (fun x : K i ↦ (lpLpOneEquivMeasureSum μ f : (Σ j : I, K j) → ℝ) ⟨i, x⟩) =ᵐ[μ i]
      (f i : K i → ℝ) := by
  have hcoe : lpLpOneEquivMeasureSum μ f = lpLpOneToMeasureSum μ f := rfl
  rw [hcoe]
  exact (ae_eq_fiber_of_ae_eq_sum (memLp_glueLpOneFun μ f).coeFn_toLp i).trans
    (lpOneRep_ae_eq f i).symm

/-- Inverse fiberwise almost-everywhere evaluation formula for `lpLpOneEquivMeasureSum`. -/
theorem lpLpOneEquivMeasureSum_symm_apply {I : Type u} {K : I → Type u}
    [∀ i, MeasurableSpace (K i)] (μ : ∀ i, Measure (K i))
    (G : MeasureTheory.Lp ℝ 1
      (MeasureTheory.Measure.sum (fun i : I ↦ (μ i).map (Sigma.mk i))))
    (i : I) :
    (((lpLpOneEquivMeasureSum μ).symm G i : MeasureTheory.Lp ℝ 1 (μ i)) : K i → ℝ) =ᵐ[μ i]
      fun x : K i ↦ (G : (Σ j : I, K j) → ℝ) ⟨i, x⟩ := by
  have h := (lpLpOneEquivMeasureSum_apply μ ((lpLpOneEquivMeasureSum μ).symm G) i).symm
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h

end DisjointUnionLpOne

/-! ### 2. Principal Band Projections, Sublattice Algebra, and Disjoint Band Series -/

section PrincipalBandSublattice

private lemma posPart_sub_negPart_eq_self {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {a b : E} (hab : a ⊓ b = 0) :
    (a - b)⁺ = a ∧ (a - b)⁻ = b := by
  have hsup : a + b = a ⊔ b := by rw [← inf_add_sup a b, hab, zero_add]
  refine ⟨?_, ?_⟩
  · rw [posPart_def]
    calc (a - b) ⊔ 0 = (a + (-b)) ⊔ (b + (-b)) := by rw [sub_eq_add_neg, add_neg_cancel]
      _ = (a ⊔ b) + (-b) := (sup_add _ _ _).symm
      _ = (a + b) - b := by rw [← hsup, sub_eq_add_neg]
      _ = a := add_sub_cancel_right a b
  · rw [negPart_def, neg_sub]
    calc (b - a) ⊔ 0 = (b + (-a)) ⊔ (a + (-a)) := by rw [sub_eq_add_neg, add_neg_cancel]
      _ = (b ⊔ a) + (-a) := (sup_add _ _ _).symm
      _ = (a + b) - a := by rw [sup_comm, ← hsup, sub_eq_add_neg]
      _ = b := add_sub_cancel_left a b

private lemma abs_add_eq_add_abs_of_abs_inf_eq_zero' {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x y : E} (h : |x| ⊓ |y| = 0) : |x + y| = |x| + |y| := by
  have hle {a b : E} (hab : |a| ⊓ |b| = 0) : |a| ≤ |a + b| := by
    have h1 : |a| = 0 ⊔ (|a| - |b|) := by rw [← sub_self |a|, ← sub_inf, hab, sub_zero]
    have h2 : |a| - |b| ≤ |a + b| :=
      sub_le_iff_le_add.mpr (by simpa [abs_neg] using abs_add_le (a + b) (-b))
    exact h1 ▸ sup_le (abs_nonneg _) h2
  have hsup : |x| + |y| = |x| ⊔ |y| := by rw [← inf_add_sup |x| |y|, h, zero_add]
  exact le_antisymm (abs_add_le x y)
    (hsup ▸ sup_le (hle h) (add_comm y x ▸ hle (inf_comm |x| |y| ▸ h)))

private lemma abs_principalBandProj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) (x : E) :
    |principalBandProj he x| = principalBandProj he |x| := by
  let P := principalBandProj he
  have hp0 : 0 ≤ P x⁺ := principalBandProj_nonneg he (posPart_nonneg x)
  have hn0 : 0 ≤ P x⁻ := principalBandProj_nonneg he (negPart_nonneg x)
  have hdisj : P x⁺ ⊓ P x⁻ = 0 := le_antisymm
    ((inf_le_inf (principalBandProj_le he (posPart_nonneg x))
      (principalBandProj_le he (negPart_nonneg x))).trans_eq (posPart_inf_negPart_eq_zero x))
    (le_inf hp0 hn0)
  have hsub : P x = P x⁺ - P x⁻ := by rw [← map_sub, posPart_sub_negPart]
  have hadd : P |x| = P x⁺ + P x⁻ := by rw [← map_add, posPart_add_negPart]
  obtain ⟨hpos_eq, hneg_eq⟩ := posPart_sub_negPart_eq_self hdisj
  rw [← hsub] at hpos_eq hneg_eq
  rw [← posPart_add_negPart (P x), hpos_eq, hneg_eq, hadd]

private lemma principalBandProj_posPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) (x : E) :
    principalBandProj he x⁺ = (principalBandProj he x)⁺ := by
  have h1 : principalBandProj he x = principalBandProj he x⁺ - principalBandProj he x⁻ := by
    rw [← map_sub, posPart_sub_negPart]
  have h2 : principalBandProj he |x| = principalBandProj he x⁺ + principalBandProj he x⁻ := by
    rw [← map_add, posPart_add_negPart]
  have h3 := abs_principalBandProj_eq he x
  have h4 : (principalBandProj he x)⁺ + (principalBandProj he x)⁻ =
      principalBandProj he x⁺ + principalBandProj he x⁻ := by rw [posPart_add_negPart, h3, h2]
  have h5 : (principalBandProj he x)⁺ - (principalBandProj he x)⁻ =
      principalBandProj he x⁺ - principalBandProj he x⁻ := by rw [posPart_sub_negPart, h1]
  have h6 : (2 : ℝ) • principalBandProj he x⁺ = (2 : ℝ) • (principalBandProj he x)⁺ := by
    rw [two_smul, two_smul]
    calc principalBandProj he x⁺ + principalBandProj he x⁺
        = (principalBandProj he x⁺ + principalBandProj he x⁻) +
            (principalBandProj he x⁺ - principalBandProj he x⁻) := by abel
      _ = ((principalBandProj he x)⁺ + (principalBandProj he x)⁻) +
            ((principalBandProj he x)⁺ - (principalBandProj he x)⁻) := by rw [h4, h5]
      _ = (principalBandProj he x)⁺ + (principalBandProj he x)⁺ := by abel
  exact smul_right_injective E two_ne_zero h6

private lemma principalBandProj_negPart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) (x : E) :
    principalBandProj he x⁻ = (principalBandProj he x)⁻ := by
  simpa only [posPart_neg, map_neg] using principalBandProj_posPart he (-x)

private lemma principalBandProj_eq_self_of_nonneg_le_nsmul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e x : E} (he : 0 ≤ e) (hx0 : 0 ≤ x) {n : ℕ}
    (hxn : x ≤ n • e) : principalBandProj he x = x := by
  refine tendsto_nhds_unique (tendsto_principalBandProj_of_nonneg he hx0) ?_
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩)
  exact (inf_eq_left.mpr (hxn.trans (nsmul_le_nsmul_left he hk))).symm

private lemma principalBandProj_comp_of_inf_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e₁ e₂ : E} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hdisj : e₁ ⊓ e₂ = 0) :
    (principalBandProj he₁).comp (principalBandProj he₂) = 0 := by
  suffices hpos : ∀ ⦃x : E⦄, 0 ≤ x → principalBandProj he₁ (principalBandProj he₂ x) = 0 by
    ext x
    rw [ContinuousLinearMap.comp_apply, zero_apply, ← posPart_sub_negPart x, map_sub, map_sub,
      hpos (posPart_nonneg x), hpos (negPart_nonneg x), sub_self]
  intro x hx
  have h0 : principalBandProj he₁ (principalBandProj he₂ x) ⊓
      principalBandProj he₂ (principalBandProj he₂ x) = 0 :=
    principalBandProj_inf_principalBandProj_eq_zero he₁ he₂ hdisj
      (principalBandProj_nonneg he₂ hx)
  have hidem : principalBandProj he₂ (principalBandProj he₂ x) = principalBandProj he₂ x := by
    rw [← ContinuousLinearMap.comp_apply, principalBandProj_comp_of_le he₂ he₂ le_rfl]
  have hle : principalBandProj he₁ (principalBandProj he₂ x) ≤ principalBandProj he₂ x :=
    principalBandProj_le he₁ (principalBandProj_nonneg he₂ hx)
  rwa [hidem, inf_eq_left.mpr hle] at h0

private lemma mem_range_principalBandProj_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) {x : E} :
    x ∈ LinearMap.range (principalBandProj he).toLinearMap ↔ principalBandProj he x = x := by
  refine ⟨?_, fun h ↦ ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  change ((principalBandProj he).comp (principalBandProj he)) y = principalBandProj he y
  rw [principalBandProj_comp_of_le he he le_rfl]

private lemma isClosed_range_principalBandProj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) :
    IsClosed (LinearMap.range (principalBandProj he).toLinearMap : Set E) := by
  have heq : (LinearMap.range (principalBandProj he).toLinearMap : Set E) =
      {x : E | principalBandProj he x = x} := by
    ext x; exact mem_range_principalBandProj_iff he
  rw [heq]; exact isClosed_eq (principalBandProj he).continuous continuous_id

private lemma norm_principalBandProj_abs_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : E} (he : 0 ≤ e) (x : E) :
    ‖principalBandProj he x‖ = ‖principalBandProj he |x|‖ := by
  rw [← norm_abs_eq_norm (principalBandProj he x), abs_principalBandProj_eq he x]

private lemma inf_nsmul_le_principalBandProj {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e x : E} (he : 0 ≤ e) (hx : 0 ≤ x) (n : ℕ) :
    x ⊓ n • e ≤ principalBandProj he x :=
  ge_of_tendsto (tendsto_principalBandProj_of_nonneg he hx)
    (Filter.eventually_atTop.mpr ⟨n, fun _ hnm ↦ inf_le_inf_left x (nsmul_le_nsmul_left he hnm)⟩)

private lemma abs_sum_eq_sum_abs_of_pairwise_inf_eq_zero {ι E : Type*} [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] (s : Finset ι) (a : ι → E)
    (hdisj : Pairwise fun i j ↦ |a i| ⊓ |a j| = 0) :
    |∑ i ∈ s, a i| = ∑ i ∈ s, |a i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    have hinf_sum : |a j| ⊓ |∑ i ∈ t, a i| = 0 := by
      rw [ih]; clear ih
      induction t using Finset.induction_on with
      | empty => simp [abs_nonneg]
      | insert k u hku ihu =>
        rw [Finset.sum_insert hku]
        refine le_antisymm ?_ (le_inf (abs_nonneg _)
          (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))
        have hjk : j ≠ k := fun h ↦ hjt (h ▸ Finset.mem_insert_self k u)
        have hju : j ∉ u := fun h ↦ hjt (Finset.mem_insert_of_mem h)
        calc |a j| ⊓ (|a k| + ∑ i ∈ u, |a i|)
            ≤ |a j| ⊓ |a k| + |a j| ⊓ ∑ i ∈ u, |a i| :=
              inf_add_le_add_inf (abs_nonneg _) (abs_nonneg _)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          _ = 0 := by rw [hdisj hjk, ihu hju, add_zero]
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt,
      abs_add_eq_add_abs_of_abs_inf_eq_zero' hinf_sum, ih]

end PrincipalBandSublattice

section DisjointBandSeries

private lemma finset_sum_principalBandProj_aux {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) {x : E} (hx : 0 ≤ x) (F : Finset I) :
    (∑ i ∈ F, principalBandProj (he i) x ≤ x) ∧
      ∀ j ∉ F, (∑ i ∈ F, principalBandProj (he i) x) ⊓ principalBandProj (he j) x = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hx, fun j _ ↦ ?_⟩
    simp [inf_eq_left.mpr (principalBandProj_nonneg (he j) hx)]
  | insert a s has ih =>
    have hsum_s_nonneg : 0 ≤ ∑ i ∈ s, principalBandProj (he i) x :=
      Finset.sum_nonneg fun i _ ↦ principalBandProj_nonneg (he i) hx
    have ha_disj : (∑ i ∈ s, principalBandProj (he i) x) ⊓ principalBandProj (he a) x = 0 :=
      ih.2 a has
    have hadd_eq_sup :
        principalBandProj (he a) x + ∑ i ∈ s, principalBandProj (he i) x =
          principalBandProj (he a) x ⊔ ∑ i ∈ s, principalBandProj (he i) x := by
      rw [← inf_add_sup, inf_comm, ha_disj, zero_add]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [Finset.sum_insert has, hadd_eq_sup]
      exact sup_le (principalBandProj_le (he a) hx) ih.1
    · have hj_ne_a : a ≠ j := fun h ↦ hj (h ▸ Finset.mem_insert_self a s)
      have hj_not_s : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [Finset.sum_insert has]
      refine le_antisymm ?_ (le_inf (add_nonneg (principalBandProj_nonneg (he a) hx) hsum_s_nonneg)
        (principalBandProj_nonneg (he j) hx))
      calc (principalBandProj (he a) x + ∑ i ∈ s, principalBandProj (he i) x) ⊓
              principalBandProj (he j) x
          ≤ principalBandProj (he a) x ⊓ principalBandProj (he j) x +
              (∑ i ∈ s, principalBandProj (he i) x) ⊓ principalBandProj (he j) x :=
            add_inf_le_add_inf (principalBandProj_nonneg (he a) hx) hsum_s_nonneg
              (principalBandProj_nonneg (he j) hx)
        _ = 0 := by
            rw [principalBandProj_inf_principalBandProj_eq_zero (he a) (he j) (hdisj hj_ne_a) hx,
              ih.2 j hj_not_s, add_zero]

private lemma finset_sum_principalBandProj_le_of_nonneg {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) {x : E} (hx : 0 ≤ x) (F : Finset I) :
    ∑ i ∈ F, principalBandProj (he i) x ≤ x :=
  (finset_sum_principalBandProj_aux he hdisj hx F).1

private lemma finset_sum_norm_principalBandProj_le {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] [HasALNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) (x : E) (F : Finset I) :
    ∑ i ∈ F, ‖principalBandProj (he i) x‖ ≤ ‖x‖ := by
  have h1 : ∑ i ∈ F, ‖principalBandProj (he i) x‖ = ∑ i ∈ F, ‖principalBandProj (he i) |x|‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_principalBandProj_abs_eq (he i) x
  have h2 : ∑ i ∈ F, ‖principalBandProj (he i) |x|‖ = ‖∑ i ∈ F, principalBandProj (he i) |x|‖ :=
    (HasALNorm.norm_sum_eq_sum_norm_of_nonneg F _ fun i _ ↦
      principalBandProj_nonneg (he i) (abs_nonneg x)).symm
  have h3 : ‖∑ i ∈ F, principalBandProj (he i) |x|‖ ≤ ‖|x|‖ :=
    HasALNorm.norm_le_norm_of_nonneg_of_le
      (Finset.sum_nonneg fun i _ ↦ principalBandProj_nonneg (he i) (abs_nonneg x))
      (finset_sum_principalBandProj_le_of_nonneg he hdisj (abs_nonneg x) F)
  simpa only [norm_abs_eq_norm] using (h1.trans h2).trans_le h3

private lemma summable_norm_principalBandProj {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] [HasALNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) (x : E) :
    Summable fun i : I ↦ ‖principalBandProj (he i) x‖ :=
  summable_of_sum_le (fun _ ↦ norm_nonneg _) (finset_sum_norm_principalBandProj_le he hdisj x)

private lemma summable_principalBandProj {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasOrderContinuousNorm E] [HasALNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) (x : E) :
    Summable fun i : I ↦ principalBandProj (he i) x :=
  (summable_norm_principalBandProj he hdisj x).of_norm

private lemma tsum_principalBandProj_nonneg_le {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasOrderContinuousNorm E] [HasALNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) {x : E} (hx : 0 ≤ x) :
    0 ≤ ∑' i : I, principalBandProj (he i) x ∧ ∑' i : I, principalBandProj (he i) x ≤ x := by
  have hs := (summable_principalBandProj he hdisj x).hasSum
  refine ⟨isClosed_nonneg.mem_of_tendsto hs (Filter.Eventually.of_forall fun F ↦
      Finset.sum_nonneg fun i _ ↦ principalBandProj_nonneg (he i) hx),
    isClosed_Iic.mem_of_tendsto hs (Filter.Eventually.of_forall fun F ↦
      finset_sum_principalBandProj_le_of_nonneg he hdisj hx F)⟩

private lemma principalBandProj_tsum_principalBandProj {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasOrderContinuousNorm E] [HasALNorm E] {e : I → E} (he : ∀ i, 0 ≤ e i)
    (hdisj : Pairwise fun i j ↦ e i ⊓ e j = 0) (j : I) (x : E) :
    principalBandProj (he j) (∑' i : I, principalBandProj (he i) x) =
      principalBandProj (he j) x := by
  have hs := ((summable_principalBandProj he hdisj x).hasSum).map
    (principalBandProj (he j)) (principalBandProj (he j)).continuous
  rw [← hs.tsum_eq, tsum_eq_single j]
  · dsimp only [Function.comp_def]
    rw [← ContinuousLinearMap.comp_apply, principalBandProj_comp_of_le (he j) (he j) le_rfl]
  · intro i hij
    dsimp only [Function.comp_def]
    rw [← ContinuousLinearMap.comp_apply,
      principalBandProj_comp_of_inf_eq_zero (he j) (he i) (hdisj hij.symm), zero_apply]

end DisjointBandSeries

/-! ### 3. Kakutani's `AL`-Space Representation Theorem -/

section KakutaniALTheorem

private lemma dualEquiv_bipositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {e : OrderedDual E} (he : IsAMSpaceWithUnit (OrderedDual E) e) :
    let K := KakutaniSpectrum (OrderedDual E) e
    let κ := kakutaniEquiv he
    ∀ Φ : OrderedDual (OrderedDual E), 0 ≤ Φ ↔ ∀ f : C(K, ℝ), 0 ≤ f →
        0 ≤ ((OrderedDual.ofOrderedDual Φ).comp
          κ.symm.toLinearIsometry.toContinuousLinearMap) f := by
  intro K κ Φ
  refine ⟨fun hΦ f hf ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have hφ : (0 : OrderedDual E) ≤ κ.symm f := by
      rw [← kakutaniEquiv_le_iff he, map_zero, κ.apply_symm_apply]; exact hf
    exact hΦ (κ.symm f) hφ
  · have hf : (0 : C(K, ℝ)) ≤ κ φ := by
      rw [← map_zero κ, kakutaniEquiv_le_iff he]; exact hφ
    have h1 := h (κ φ) hf
    change 0 ≤ OrderedDual.ofOrderedDual Φ φ
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, κ.symm_apply_apply] using h1

private lemma tendsto_lp_trunc_of_nonneg {K : Type u} [MeasurableSpace K] (μ₀ : Measure K)
    [IsFiniteMeasure μ₀] {f : MeasureTheory.Lp ℝ 1 μ₀} (hf0 : 0 ≤ f) :
    Tendsto (fun n : ℕ ↦ f ⊓ ((n : ℝ) • (MeasureTheory.memLp_const (μ := μ₀) (1 : ℝ)).toLp
        fun _ ↦ 1)) atTop (𝓝 f) := by
  let oneL1 : MeasureTheory.Lp ℝ 1 μ₀ := (MeasureTheory.memLp_const (μ := μ₀) (1 : ℝ)).toLp
    fun _ ↦ 1
  let fn : ℕ → MeasureTheory.Lp ℝ 1 μ₀ := fun n ↦ f ⊓ ((n : ℝ) • oneL1)
  have hone : (oneL1 : K → ℝ) =ᵐ[μ₀] fun _ ↦ 1 :=
    (MeasureTheory.memLp_const (μ := μ₀) (1 : ℝ)).coeFn_toLp
  have hfn_ae : ∀ n : ℕ, (fn n : K → ℝ) =ᵐ[μ₀] fun ω ↦ min ((f : K → ℝ) ω) (n : ℝ) := fun n ↦ by
    filter_upwards [MeasureTheory.Lp.coeFn_inf f ((n : ℝ) • oneL1),
      MeasureTheory.Lp.coeFn_smul (n : ℝ) oneL1, hone] with ω hinf hsmul h1
    rw [hinf, Pi.inf_apply, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  have hf_ae0 : ∀ᵐ ω ∂μ₀, 0 ≤ (f : K → ℝ) ω := (MeasureTheory.Lp.coeFn_nonneg (f := f)).mpr hf0
  have hnorm_eq : ∀ n : ℕ, ‖f - fn n‖ =
      ∫ ω, ((f : K → ℝ) ω - min ((f : K → ℝ) ω) (n : ℝ)) ∂μ₀ := fun n ↦ by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub f (fn n), hfn_ae n, hf_ae0] with ω hsub hfn _
    rw [hsub, Pi.sub_apply, hfn, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂μ₀,
      ‖(f : K → ℝ) ω - min ((f : K → ℝ) ω) (n : ℝ)‖ ≤ ‖(f : K → ℝ) ω‖ := fun n ↦ by
    filter_upwards [hf_ae0] with ω h0
    have hmin0 : 0 ≤ min ((f : K → ℝ) ω) (n : ℝ) := le_min h0 (Nat.cast_nonneg n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)), abs_of_nonneg h0]
    linarith
  have hlim_ae : ∀ᵐ ω ∂μ₀,
      Tendsto (fun n : ℕ ↦ (f : K → ℝ) ω - min ((f : K → ℝ) ω) (n : ℝ)) atTop (𝓝 0) := by
    filter_upwards with ω
    obtain ⟨N, hN⟩ := exists_nat_ge ((f : K → ℝ) ω)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle : (f : K → ℝ) ω ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    change 0 = (f : K → ℝ) ω - min ((f : K → ℝ) ω) (n : ℝ)
    rw [min_eq_left hle, sub_self]
  have hint_lim : Tendsto
      (fun n : ℕ ↦ ∫ ω, ((f : K → ℝ) ω - min ((f : K → ℝ) ω) (n : ℝ)) ∂μ₀)
      atTop (𝓝 (∫ _ : K, (0 : ℝ) ∂μ₀)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ ‖(f : K → ℝ) ω‖)
      (fun n ↦ (MeasureTheory.Lp.aestronglyMeasurable f).sub
        ((MeasureTheory.Lp.aestronglyMeasurable (fn n)).congr (hfn_ae n)))
      (MeasureTheory.L1.integrable_coeFn f).norm hbound hlim_ae
  rw [MeasureTheory.integral_zero] at hint_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hint_lim.congr fun n ↦ by rw [norm_sub_rev, ← hnorm_eq n]

private noncomputable def linearIsometryEquivOfRangeEq {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E₁ →ₗᵢ[ℝ] F) (g : E₂ →ₗᵢ[ℝ] F) (hrange : Set.range f = Set.range g) :
    E₁ ≃ₗᵢ[ℝ] E₂ :=
  let R := LinearMap.range g.toLinearMap
  let fR : E₁ →ₗᵢ[ℝ] R :=
    { toLinearMap := f.toLinearMap.codRestrict R fun x ↦ by
        change f x ∈ Set.range g; rw [← hrange]; exact ⟨x, rfl⟩
      norm_map' := fun x ↦ f.norm_map x }
  let gR : E₂ →ₗᵢ[ℝ] R :=
    { toLinearMap := g.toLinearMap.codRestrict R fun y ↦ ⟨y, rfl⟩
      norm_map' := fun y ↦ g.norm_map y }
  have hfR : Function.Surjective fR := fun ⟨z, y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ : z ∈ Set.range f := by rw [hrange]; exact ⟨y, hy⟩
    exact ⟨x, Subtype.ext hx⟩
  (LinearIsometryEquiv.ofSurjective fR hfR).trans
    (LinearIsometryEquiv.ofSurjective gR fun ⟨_, y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩).symm

private lemma principalBandProj_linearIsometryEquiv_lp_one {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasALNorm E]
    [HasOrderContinuousNorm E] {u : E} (hu : 0 ≤ u) :
    ∃ (K : Type u) (_ : MeasurableSpace K) (μ₀ : Measure K),
      Nonempty (LinearMap.range (principalBandProj hu).toLinearMap ≃ₗᵢ[ℝ]
        MeasureTheory.Lp ℝ 1 μ₀) := by
  let e := OrderedDual.toOrderedDual (NormedSpace.alNormFunctional (E := E))
  let he := OrderedDual.isAMSpaceWithUnit_alNormFunctional E
  let K : Type u := KakutaniSpectrum (OrderedDual E) e
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let κ := kakutaniEquiv he
  let κDual : OrderedDual (OrderedDual E) ≃ₗᵢ[ℝ] StrongDual ℝ C(K, ℝ) :=
    { toFun := fun Φ ↦ (OrderedDual.ofOrderedDual Φ).comp (κ.symm : C(K, ℝ) →L[ℝ] OrderedDual E)
      invFun := fun ψ ↦ OrderedDual.toOrderedDual (ψ.comp (κ : OrderedDual E →L[ℝ] C(K, ℝ)))
      left_inv := fun Φ ↦ by ext φ; simp [κ]
      right_inv := fun ψ ↦ by ext f; simp [κ]
      map_add' := fun _ _ ↦ by ext f; simp
      map_smul' := fun _ _ ↦ by ext f; simp
      norm_map' := fun Φ ↦ by
        change ‖(OrderedDual.ofOrderedDual Φ).comp (κ.symm : C(K, ℝ) →L[ℝ] OrderedDual E)‖ = ‖Φ‖
        rw [ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, OrderedDual.norm_ofOrderedDual] }
  let spectralEquiv : OrderedDual (OrderedDual E) ≃ₗᵢ[ℝ] RegularRadonSignedMeasure K :=
    κDual.trans (compactSignedRieszMarkovEquiv (K := K))
  have hspectral_nonneg : ∀ Φ : OrderedDual (OrderedDual E), 0 ≤ spectralEquiv Φ ↔ 0 ≤ Φ :=
    fun Φ ↦ by
      change 0 ≤ compactSignedRieszMarkovEquiv (κDual Φ) ↔ 0 ≤ Φ
      rw [compactSignedRieszMarkovEquiv_nonneg_iff]
      change (∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ ((OrderedDual.ofOrderedDual Φ).comp
        κ.symm.toLinearIsometry.toContinuousLinearMap) f) ↔ 0 ≤ Φ
      exact (dualEquiv_bipositive he Φ).symm
  have hspectral_le : ∀ Φ₁ Φ₂ : OrderedDual (OrderedDual E),
      spectralEquiv Φ₁ ≤ spectralEquiv Φ₂ ↔ Φ₁ ≤ Φ₂ := fun Φ₁ Φ₂ ↦ by
    rw [← sub_nonneg, ← map_sub, hspectral_nonneg, sub_nonneg]
  let Ψ : E →ₗᵢ[ℝ] RegularRadonSignedMeasure K :=
    { toLinearMap := spectralEquiv.toLinearMap.comp OrderedDual.inclusionCLM.toLinearMap
      norm_map' := fun x ↦ by
        change ‖spectralEquiv (OrderedDual.inclusionCLM x)‖ = ‖x‖
        rw [spectralEquiv.norm_map, OrderedDual.norm_inclusionCLM_apply] }
  have hΨ_le_iff : ∀ x y : E, Ψ x ≤ Ψ y ↔ x ≤ y := fun x y ↦ by
    change spectralEquiv (OrderedDual.inclusionCLM x) ≤
      spectralEquiv (OrderedDual.inclusionCLM y) ↔ x ≤ y
    rw [hspectral_le, OrderedDual.inclusion_le_iff]
  have hΨ_nonneg_iff : ∀ x : E, 0 ≤ Ψ x ↔ 0 ≤ x := fun x ↦ by
    simpa only [map_zero] using hΨ_le_iff 0 x
  let μ₀ : Measure K :=
    ((Ψ u : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.posPart : Measure K)
  have hΨu_nonneg : 0 ≤ Ψ u := (hΨ_nonneg_iff u).mpr hu
  have hneg0 : (Ψ u : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    RadonSignedMeasure.negPart_eq_zero_of_nonneg hΨu_nonneg
  have hΨu_eq : (Ψ u : RadonSignedMeasure K) = RadonSignedMeasure.ofMeasure μ₀ := by
    refine RadonSignedMeasure.ext ?_
    ext s hs
    rw [(Ψ u : RadonSignedMeasure K).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hs,
      hneg0, RadonSignedMeasure.coe_toSignedMeasure, RadonSignedMeasure.ofMeasure_apply hs]
    simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero, sub_zero]
    rfl
  have hμ₀_fin : IsFiniteMeasure μ₀ := inferInstance
  have : μ₀.Regular := RadonSignedMeasure.regularSubmodule.instRegularPosPart (Ψ u)
  let B_u : Submodule ℝ E := LinearMap.range (principalBandProj hu).toLinearMap
  have : CompleteSpace B_u := (isClosed_range_principalBandProj hu).completeSpace_coe
  let T : B_u →ₗᵢ[ℝ] RadonSignedMeasure K :=
    (Submodule.subtypeₗᵢ (RadonSignedMeasure.regularSubmodule K)).comp (Ψ.comp B_u.subtypeₗᵢ)
  let ι := RadonSignedMeasure.iotaLp μ₀
  have hT_closed : IsClosed (Set.range T) :=
    T.isometry.antilipschitzWith.isClosed_range T.isometry.uniformContinuous
  have hι_closed : IsClosed (Set.range ι) :=
    ι.isometry.antilipschitzWith.isClosed_range ι.isometry.uniformContinuous
  have hι_sub_T : Set.range ι ⊆ Set.range T := by
    have hnonneg : ∀ f : MeasureTheory.Lp ℝ 1 μ₀, 0 ≤ f → ι f ∈ Set.range T := by
      intro f hf0
      let oneL1 : MeasureTheory.Lp ℝ 1 μ₀ :=
        (MeasureTheory.memLp_const (μ := μ₀) (1 : ℝ)).toLp fun _ ↦ 1
      let fn : ℕ → MeasureTheory.Lp ℝ 1 μ₀ := fun n ↦ f ⊓ ((n : ℝ) • oneL1)
      have hone : (oneL1 : K → ℝ) =ᵐ[μ₀] fun _ ↦ 1 :=
        (MeasureTheory.memLp_const (μ := μ₀) (1 : ℝ)).coeFn_toLp
      have hfn_ae : ∀ n : ℕ, (fn n : K → ℝ) =ᵐ[μ₀] fun ω ↦ min ((f : K → ℝ) ω) (n : ℝ) :=
        fun n ↦ by
          filter_upwards [MeasureTheory.Lp.coeFn_inf f ((n : ℝ) • oneL1),
            MeasureTheory.Lp.coeFn_smul (n : ℝ) oneL1, hone] with ω hinf hsmul h1
          rw [hinf, Pi.inf_apply, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
      have hf_ae0 : ∀ᵐ ω ∂μ₀, 0 ≤ (f : K → ℝ) ω := (MeasureTheory.Lp.coeFn_nonneg (f := f)).mpr hf0
      have hfn_mem : ∀ n : ℕ, ι (fn n) ∈ Set.range T := fun n ↦ by
        have hreg_n : (ι (fn n)).toSignedMeasure.totalVariation.Regular :=
          (RadonSignedMeasure.totalVariation_iotaLp_absolutelyContinuous μ₀ (fn n)).regular
        let σn : RegularRadonSignedMeasure K := ⟨ι (fn n), hreg_n⟩
        have hσ0 : 0 ≤ σn := by
          change (0 : RadonSignedMeasure K) ≤ ι (fn n)
          rw [RadonSignedMeasure.nonneg_iff]
          intro s hs; rw [RadonSignedMeasure.iotaLp_apply (fn n) hs]
          refine MeasureTheory.integral_nonneg_of_ae ?_
          filter_upwards [MeasureTheory.ae_restrict_of_ae hf_ae0,
            MeasureTheory.ae_restrict_of_ae (hfn_ae n)] with ω h0 hmin
          rw [hmin]; exact le_min h0 (Nat.cast_nonneg n)
        have hσn_le : σn ≤ (n : ℝ) • Ψ u := by
          change ι (fn n) ≤ (n : ℝ) • (Ψ u : RadonSignedMeasure K)
          rw [hΨu_eq, RadonSignedMeasure.le_iff]
          intro s hs
          rw [RadonSignedMeasure.iotaLp_apply (fn n) hs, RadonSignedMeasure.smul_apply,
            RadonSignedMeasure.ofMeasure_apply hs]
          have hint_le : ∫ ω in s, (fn n : K → ℝ) ω ∂μ₀ ≤ ∫ _ in s, (n : ℝ) ∂μ₀ :=
            MeasureTheory.integral_mono_ae
              (MeasureTheory.L1.integrable_coeFn (fn n)).integrableOn
              (MeasureTheory.integrableOn_const (hs := MeasureTheory.measure_ne_top μ₀ s))
              (MeasureTheory.ae_restrict_of_ae <| (hfn_ae n).mono fun ω hmin ↦
                hmin.symm ▸ min_le_right _ _)
          simpa [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] using hint_le
        let Φn : OrderedDual (OrderedDual E) := spectralEquiv.symm σn
        have hΦ0 : 0 ≤ Φn := by
          rw [← hspectral_nonneg, spectralEquiv.apply_symm_apply]; exact hσ0
        have hΦu : Φn ≤ OrderedDual.inclusionCLM ((n : ℝ) • u) := by
          rw [← hspectral_le, spectralEquiv.apply_symm_apply]
          change σn ≤ Ψ ((n : ℝ) • u); rw [map_smul]; exact hσn_le
        have hd_nonneg : ∀ g : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ g z) →
            0 ≤ OrderedDual.toDoubleDual Φn g := fun g hg ↦
          OrderedDual.toDoubleDual_nonneg_iff.mp hΦ0 g hg
        have hd_le : ∀ g : StrongDual ℝ E, (∀ ⦃z : E⦄, 0 ≤ z → 0 ≤ g z) →
            OrderedDual.toDoubleDual Φn g ≤ g ((n : ℝ) • u) := fun g hg ↦ by
          have hpos := OrderedDual.toDoubleDual_nonneg_iff.mp (sub_nonneg.mpr hΦu) g hg
          rw [map_sub, OrderedDual.toDoubleDual_inclusionCLM] at hpos
          change 0 ≤ g ((n : ℝ) • u) - OrderedDual.toDoubleDual Φn g at hpos; linarith
        obtain ⟨xn, hxIcc, hxn⟩ :=
          exists_eq_inclusionInDoubleDual_of_nonneg_le_of_hasOrderContinuousNorm
            (smul_nonneg (Nat.cast_nonneg n) hu) hd_nonneg hd_le
        have hxn_nsmul : xn ≤ n • u := by simpa only [← Nat.cast_smul_eq_nsmul ℝ] using hxIcc.2
        have hxn_B : xn ∈ B_u := by
          rw [mem_range_principalBandProj_iff hu]
          exact principalBandProj_eq_self_of_nonneg_le_nsmul hu hxIcc.1 hxn_nsmul
        have hΦ_eq : OrderedDual.inclusionCLM xn = Φn := by
          apply OrderedDual.toDoubleDual.injective
          rw [OrderedDual.toDoubleDual_inclusionCLM]; exact hxn
        refine ⟨⟨xn, hxn_B⟩, ?_⟩
        change (spectralEquiv (OrderedDual.inclusionCLM xn) : RadonSignedMeasure K) = ι (fn n)
        rw [hΦ_eq, spectralEquiv.apply_symm_apply]
      exact hT_closed.mem_of_tendsto ((ι.continuous.tendsto f).comp
        (tendsto_lp_trunc_of_nonneg μ₀ hf0)) (Filter.Eventually.of_forall hfn_mem)
    rintro _ ⟨f, rfl⟩
    rw [← posPart_sub_negPart f, map_sub]
    obtain ⟨⟨x₁, hx₁⟩, h₁⟩ := hnonneg f⁺ (posPart_nonneg f)
    obtain ⟨⟨x₂, hx₂⟩, h₂⟩ := hnonneg f⁻ (negPart_nonneg f)
    exact ⟨⟨x₁, hx₁⟩ - ⟨x₂, hx₂⟩, by rw [map_sub, h₁, h₂]⟩
  have hT_sub_ι : Set.range T ⊆ Set.range ι := by
    have hnonneg : ∀ x : E, x ∈ B_u → 0 ≤ x → (Ψ x : RadonSignedMeasure K) ∈ Set.range ι := by
      intro x hxB hx0
      have hlim_x : Tendsto (fun n : ℕ ↦ x ⊓ n • u) atTop (𝓝 x) := by
        simpa only [(mem_range_principalBandProj_iff hu).mp hxB] using
          tendsto_principalBandProj_of_nonneg hu hx0
      have hmem_n : ∀ n : ℕ, (Ψ (x ⊓ n • u) : RadonSignedMeasure K) ∈ Set.range ι := fun n ↦ by
        let xn := x ⊓ n • u
        have hxn0 : 0 ≤ xn := le_inf hx0 (nsmul_nonneg hu n)
        have hxn_le : xn ≤ (n : ℝ) • u := by rw [Nat.cast_smul_eq_nsmul ℝ]; exact inf_le_right
        have hΨ0 : (0 : RadonSignedMeasure K) ≤ (Ψ xn : RadonSignedMeasure K) :=
          (hΨ_nonneg_iff xn).mpr hxn0
        have hΨ_le : (Ψ xn : RadonSignedMeasure K) ≤ (n : ℝ) • RadonSignedMeasure.ofMeasure μ₀ := by
          rw [← hΨu_eq, ← Submodule.coe_smul, ← map_smul Ψ]
          exact (hΨ_le_iff xn ((n : ℝ) • u)).mpr hxn_le
        let ρn := (Ψ xn : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.posPart
        have hneg_n :
            (Ψ xn : RadonSignedMeasure K).toSignedMeasure.toJordanDecomposition.negPart = 0 :=
          RadonSignedMeasure.negPart_eq_zero_of_nonneg hΨ0
        have hΨ_eq_ρn : (Ψ xn : RadonSignedMeasure K).toSignedMeasure = ρn.toSignedMeasure := by
          ext s hs
          rw [(Ψ xn : RadonSignedMeasure K).toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
            hs, Measure.toSignedMeasure_apply_measurable hs, hneg_n]
          simp only [measureReal_def, FunLike.coe_zero, Pi.zero_apply, ENNReal.toReal_zero,
            sub_zero]
          rfl
        have hρn_ac : ρn ≪ μ₀ := by
          intro A hμA
          obtain ⟨B, hAB, hB_meas, hμB⟩ := exists_measurable_superset_of_null hμA
          have hμB_real : μ₀.real B = 0 := by rw [measureReal_def, hμB, ENNReal.toReal_zero]
          have hle_real : ρn.real B ≤ (n : ℝ) * μ₀.real B := by
            have h1 := RadonSignedMeasure.le_iff.mp hΨ_le B hB_meas
            rw [RadonSignedMeasure.smul_apply, RadonSignedMeasure.ofMeasure_apply hB_meas,
              ← RadonSignedMeasure.coe_toSignedMeasure, hΨ_eq_ρn,
              Measure.toSignedMeasure_apply_measurable hB_meas] at h1
            exact h1
          rw [hμB_real, mul_zero] at hle_real
          exact measure_mono_null hAB ((measureReal_eq_zero_iff (measure_ne_top ρn B)).mp
            (le_antisymm hle_real measureReal_nonneg))
        have hacv : (Ψ xn : RadonSignedMeasure K).toSignedMeasure ≪ᵥ
            μ₀.toENNRealVectorMeasure := fun A hA ↦ by
          by_cases hAm : MeasurableSet A
          · rw [Measure.toENNRealVectorMeasure_apply_measurable hAm] at hA
            rw [hΨ_eq_ρn, Measure.toSignedMeasure_apply_measurable hAm,
              measureReal_def, hρn_ac hA, ENNReal.toReal_zero]
          · exact VectorMeasure.not_measurable _ hAm
        have hwd := (SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq
          (Ψ xn : RadonSignedMeasure K).toSignedMeasure μ₀).mp hacv
        refine ⟨measurePiLp μ₀ (Ψ xn : RadonSignedMeasure K).toSignedMeasure, ?_⟩
        apply RadonSignedMeasure.ext
        rw [RadonSignedMeasure.toSignedMeasure_iotaLp, measureIotaLp_measurePiLp,
          SignedMeasure.acPart_def, measureIota_def, hwd]
      have hlim : Tendsto (fun n : ℕ ↦ (Ψ (x ⊓ n • u) : RadonSignedMeasure K)) atTop
          (𝓝 (Ψ x : RadonSignedMeasure K)) :=
        (((Submodule.subtypeₗᵢ (RadonSignedMeasure.regularSubmodule K)).comp Ψ).continuous.tendsto
          x).comp hlim_x
      exact hι_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_n)
    rintro _ ⟨⟨x, hxB⟩, rfl⟩
    have hxB_eq : principalBandProj hu x = x := (mem_range_principalBandProj_iff hu).mp hxB
    obtain ⟨f₁, hf₁⟩ := hnonneg x⁺ (by
      rw [mem_range_principalBandProj_iff hu, principalBandProj_posPart hu x, hxB_eq])
      (posPart_nonneg x)
    obtain ⟨f₂, hf₂⟩ := hnonneg x⁻ (by
      rw [mem_range_principalBandProj_iff hu, principalBandProj_negPart hu x, hxB_eq])
      (negPart_nonneg x)
    refine ⟨f₁ - f₂, ?_⟩
    rw [map_sub, hf₁, hf₂]
    change (Ψ x⁺ : RadonSignedMeasure K) - (Ψ x⁻ : RadonSignedMeasure K) =
      (Ψ x : RadonSignedMeasure K)
    rw [← Submodule.coe_sub, ← map_sub Ψ, posPart_sub_negPart]
  exact ⟨K, inferInstance, μ₀, ⟨linearIsometryEquivOfRangeEq T ι (le_antisymm hT_sub_ι hι_sub_T)⟩⟩

private lemma exists_maximal_pairwise_disjoint {E : Type*} (P : E → Prop) (R : E → E → Prop) :
    ∃ S ⊆ {x : E | P x}, S.Pairwise R ∧
      ∀ T ⊆ {x : E | P x}, T.Pairwise R → S ⊆ T → T ⊆ S := by
  let M : Set (Set E) := {A : Set E | A ⊆ {x : E | P x} ∧ A.Pairwise R}
  have hchain : ∀ c ⊆ M, IsChain (· ⊆ ·) c → ∃ ub ∈ M, ∀ s ∈ c, s ⊆ ub := by
    intro c hcM hc_chain
    refine ⟨⋃₀ c, ⟨sUnion_subset fun A hA ↦ (hcM hA).1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro u ⟨A₁, hA₁, hu⟩ v ⟨A₂, hA₂, hv⟩ huv
    rcases hc_chain.total hA₁ hA₂ with hsub | hsub
    · exact (hcM hA₂).2 (hsub hu) hv huv
    · exact (hcM hA₁).2 hu (hsub hv) huv
  obtain ⟨S, hSM, hS_max⟩ := zorn_subset M hchain
  exact ⟨S, hSM.1, hSM.2, fun T hTP hTR hST ↦ hS_max ⟨hTP, hTR⟩ hST⟩

private noncomputable def lpCongrOne {I : Type*} {F₁ F₂ : I → Type*}
    [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)]
    [∀ i, NormedAddCommGroup (F₂ i)] [∀ i, NormedSpace ℝ (F₂ i)]
    (φ : ∀ i, F₁ i ≃ₗᵢ[ℝ] F₂ i) :
    lp F₁ 1 ≃ₗᵢ[ℝ] lp F₂ 1 where
  toFun f := ⟨fun i ↦ φ i (f i), memℓp_gen <| by
    simpa only [LinearIsometryEquiv.norm_map, ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp f).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)⟩
  invFun g := ⟨fun i ↦ (φ i).symm (g i), memℓp_gen <| by
    simpa only [LinearIsometryEquiv.norm_map, ENNReal.toReal_one, Real.rpow_one] using
      (lp.memℓp g).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)⟩
  left_inv f := lp.ext (funext fun i ↦ (φ i).symm_apply_apply (f i))
  right_inv g := lp.ext (funext fun i ↦ (φ i).apply_symm_apply (g i))
  map_add' f₁ f₂ := lp.ext (funext fun i ↦ map_add (φ i) (f₁ i) (f₂ i))
  map_smul' c f := lp.ext (funext fun i ↦ map_smul (φ i) c (f i))
  norm_map' f := by
    have hpos : 0 < (1 : ℝ≥0∞).toReal := by simp
    have h1 := lp.hasSum_norm hpos ⟨fun i ↦ φ i (f i), memℓp_gen <| by
      simpa only [LinearIsometryEquiv.norm_map, ENNReal.toReal_one, Real.rpow_one] using
        (lp.memℓp f).summable hpos⟩
    have h2 := lp.hasSum_norm hpos f
    simp only [ENNReal.toReal_one, Real.rpow_one, LinearIsometryEquiv.norm_map] at h1 h2
    exact h1.unique h2

private noncomputable def bandDecompEquivLp {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm E] [HasALNorm E] {S : Set E} (hS_nonneg : ∀ u : S, 0 ≤ u.1)
    (hS_disj : Pairwise fun u v : S ↦ u.1 ⊓ v.1 = 0)
    (hmax : ∀ r : E, 0 ≤ r → (∀ u : S, r ⊓ u.1 = 0) → r = 0) :
    E ≃ₗᵢ[ℝ] lp (fun u : S ↦ LinearMap.range (principalBandProj (hS_nonneg u)).toLinearMap) 1 :=
  let P : ∀ u : S, E →L[ℝ] E := fun u ↦ principalBandProj (hS_nonneg u)
  let B : S → Type u := fun u ↦ LinearMap.range (P u).toLinearMap
  have hhasSum_nonneg : ∀ ⦃x : E⦄, 0 ≤ x → HasSum (fun u : S ↦ P u x) x := by
    intro x hx
    let s := ∑' u : S, P u x
    obtain ⟨_, hsx⟩ := tsum_principalBandProj_nonneg_le hS_nonneg hS_disj hx
    let r := x - s
    have hr0 : 0 ≤ r := sub_nonneg.mpr hsx
    have hPr : ∀ v : S, P v r = 0 := fun v ↦ by
      dsimp [r]; rw [map_sub, principalBandProj_tsum_principalBandProj hS_nonneg hS_disj v x,
        sub_self]
    have hr_disj : ∀ v : S, r ⊓ v.1 = 0 := fun v ↦ le_antisymm
      (by have h1 := inf_nsmul_le_principalBandProj (hS_nonneg v) hr0 1
          rwa [one_nsmul, hPr v] at h1) (le_inf hr0 (hS_nonneg v))
    have hxs : s = x := (sub_eq_zero.mp (hmax r hr0 hr_disj)).symm
    have hsum_s : HasSum (fun u : S ↦ P u x) s :=
      (summable_principalBandProj hS_nonneg hS_disj x).hasSum
    rwa [hxs] at hsum_s
  have htsum_norm : ∀ x : E, ∑' u : S, ‖P u x‖ = ‖x‖ := fun x ↦ by
    have hnorm_lim : Tendsto (fun F : Finset S ↦ ‖∑ u ∈ F, P u |x|‖) atTop (𝓝 ‖|x|‖) :=
      (continuous_norm.tendsto |x|).comp (hhasSum_nonneg (abs_nonneg x))
    have hsum_eq : ∀ F : Finset S, ‖∑ u ∈ F, P u |x|‖ = ∑ u ∈ F, ‖P u x‖ := fun F ↦ by
      rw [HasALNorm.norm_sum_eq_sum_norm_of_nonneg F _ fun u _ ↦
        principalBandProj_nonneg (hS_nonneg u) (abs_nonneg x)]
      exact Finset.sum_congr rfl fun u _ ↦ (norm_principalBandProj_abs_eq (hS_nonneg u) x).symm
    simp_rw [hsum_eq, norm_abs_eq_norm] at hnorm_lim
    exact HasSum.tsum_eq hnorm_lim
  have hmem_lp : ∀ x : E, Memℓp (fun u : S ↦ (⟨P u x, x, rfl⟩ : B u)) 1 := fun x ↦
    memℓp_gen <| by
      change Summable fun u : S ↦ ‖P u x‖ ^ (1 : ℝ≥0∞).toReal
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact summable_norm_principalBandProj hS_nonneg hS_disj x
  let π : E →ₗᵢ[ℝ] lp (fun u : S ↦ B u) 1 :=
    { toFun := fun x ↦ ⟨fun u ↦ ⟨P u x, x, rfl⟩, hmem_lp x⟩
      map_add' := fun x y ↦ lp.ext (funext fun u ↦ Subtype.ext (map_add (P u) x y))
      map_smul' := fun c x ↦ lp.ext (funext fun u ↦ Subtype.ext (map_smul (P u) c x))
      norm_map' := fun x ↦ by
        have hpos : 0 < (1 : ℝ≥0∞).toReal := by simp
        have hsum_x := lp.hasSum_norm hpos
          (⟨fun u ↦ ⟨P u x, x, rfl⟩, hmem_lp x⟩ : lp (fun u : S ↦ B u) 1)
        simp only [ENNReal.toReal_one, Real.rpow_one] at hsum_x
        have hsum_x' : HasSum (fun u : S ↦ ‖P u x‖)
            ‖(⟨fun u ↦ ⟨P u x, x, rfl⟩, hmem_lp x⟩ : lp (fun u : S ↦ B u) 1)‖ := hsum_x
        change ‖(⟨fun u ↦ ⟨P u x, x, rfl⟩, hmem_lp x⟩ : lp (fun u : S ↦ B u) 1)‖ = ‖x‖
        rw [← hsum_x'.tsum_eq]; exact htsum_norm x }
  have hπ_surj : Function.Surjective π := by
    intro f
    have hf_sum : Summable fun u : S ↦ (f u : E) := Summable.of_norm <| by
      have h := (lp.memℓp f).summable (by simp : 0 < (1 : ℝ≥0∞).toReal)
      simp only [ENNReal.toReal_one, Real.rpow_one] at h; exact h
    refine ⟨∑' u : S, (f u : E), lp.ext (funext fun v ↦ Subtype.ext ?_)⟩
    change P v (∑' u : S, (f u : E)) = (f v : E)
    have hmap := hf_sum.hasSum.map (P v) (P v).continuous
    rw [← hmap.tsum_eq, tsum_eq_single v]
    · dsimp only [Function.comp_def]
      exact (mem_range_principalBandProj_iff (hS_nonneg v)).mp (f v).2
    · intro u huv; dsimp only [Function.comp_def]
      have hu_eq : (f u : E) = P u (f u : E) :=
        ((mem_range_principalBandProj_iff (hS_nonneg u)).mp (f u).2).symm
      rw [hu_eq, ← ContinuousLinearMap.comp_apply,
        principalBandProj_comp_of_inf_eq_zero (hS_nonneg v) (hS_nonneg u) (hS_disj huv.symm),
        zero_apply]
  LinearIsometryEquiv.ofSurjective π hπ_surj

/-- **Kakutani's Representation Theorem for Abstract $L$-Spaces**: every complete real normed
lattice `E : Type u` with `HasSolidNorm E` and `HasALNorm E` is linearly isometrically equivalent
to `MeasureTheory.Lp ℝ 1 μ` for some measurable space `Ω : Type u` and measure `μ : Measure Ω`. -/
theorem exists_measure_linearIsometryEquiv_lp_one_of_hasALNorm (E : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasALNorm E] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      Nonempty (E ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 μ) := by
  have : IsKBSpace E := HasALNorm.isKBSpace
  have : HasOrderContinuousNorm E := HasALNorm.hasOrderContinuousNorm
  obtain ⟨S, hSP, hS_pw, hS_max⟩ := exists_maximal_pairwise_disjoint
    (fun u : E ↦ 0 ≤ u ∧ u ≠ 0) (fun u v : E ↦ u ⊓ v = 0)
  have hS_nonneg : ∀ u : S, 0 ≤ u.1 := fun u ↦ (hSP u.2).1
  have hS_disj : Pairwise fun u v : S ↦ u.1 ⊓ v.1 = 0 := fun u v huv ↦
    hS_pw u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  have hmax_zero : ∀ r : E, 0 ≤ r → (∀ u : S, r ⊓ u.1 = 0) → r = 0 := by
    intro r hr0 hr_disj; by_contra hr_ne
    have hsub := hS_max (insert r S) (insert_subset ⟨hr0, hr_ne⟩ hSP)
      (Set.pairwise_insert.mpr ⟨hS_pw, fun u hu _ ↦
        ⟨hr_disj ⟨u, hu⟩, (inf_comm u r).trans (hr_disj ⟨u, hu⟩)⟩⟩) (subset_insert r S)
    have hrr : r ⊓ r = 0 := hr_disj ⟨r, hsub (mem_insert r S)⟩
    rw [inf_idem] at hrr; exact hr_ne hrr
  let e_lp := bandDecompEquivLp hS_nonneg hS_disj hmax_zero
  choose K mK μ₀ hBK using fun u : S ↦ principalBandProj_linearIsometryEquiv_lp_one (hS_nonneg u)
  let e_fib := lpCongrOne fun u : S ↦ Classical.choice (hBK u)
  exact ⟨Σ u : S, K u, inferInstance,
    MeasureTheory.Measure.sum (fun u : S ↦ (μ₀ u).map (Sigma.mk u)),
    ⟨e_lp.trans (e_fib.trans (lpLpOneEquivMeasureSum (I := S) (K := K) μ₀))⟩⟩

end KakutaniALTheorem

/-! ### 4. Ranges of Contractive Projections on `AL`-Spaces -/

section ContractiveProjection

private lemma hasSum_le_tsum_of_nonneg {I Z : Type*} [NormedAddCommGroup Z]
    [PartialOrder Z] [IsOrderedAddMonoid Z] [OrderClosedTopology Z] {f : I → Z}
    (hf0 : ∀ i, 0 ≤ f i) (hf_sum : Summable f) (j : I) : f j ≤ ∑' i : I, f i := by
  classical
  have hs := hf_sum.hasSum
  have hev : ∀ᶠ F : Finset I in atTop, f j ≤ ∑ i ∈ F, f i :=
    Filter.eventually_atTop.mpr ⟨{j}, fun F hF ↦
      Finset.single_le_sum (fun i _ ↦ hf0 i) (hF (Finset.mem_singleton_self j))⟩
  exact ge_of_tendsto hs hev

private lemma norm_eq_add_posPart_negPart' {Z : Type*} [NormedAddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [HasSolidNorm Z] [HasALNorm Z] (x : Z) :
    ‖x‖ = ‖x⁺‖ + ‖x⁻‖ := by
  rw [← norm_abs_eq_norm x, ← posPart_add_negPart x,
    HasALNorm.norm_add_eq_add (posPart_nonneg x) (negPart_nonneg x)]

private lemma exists_signFlipIsometry_of_pairwise_abs_inf {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] [HasALNorm Z]
    [HasOrderContinuousNorm Z] {S : Set Z}
    (hS_disj : S.Pairwise fun y₁ y₂ ↦ |y₁| ⊓ |y₂| = 0) :
    ∃ Φ : Z ≃ₗᵢ[ℝ] Z, (∀ z : Z, |Φ z| = |z|) ∧ (∀ y ∈ S, Φ y = |y|) := by
  have hneg_le_abs : ∀ z : Z, z⁻ ≤ |z| := fun z ↦ by
    rw [← posPart_add_negPart z]; exact le_add_of_nonneg_left (posPart_nonneg z)
  have hpos_le_abs : ∀ z : Z, z⁺ ≤ |z| := fun z ↦ by
    rw [← posPart_add_negPart z]; exact le_add_of_nonneg_right (negPart_nonneg z)
  have hneg_disj : Pairwise fun y₁ y₂ : S ↦ y₁.1⁻ ⊓ y₂.1⁻ = 0 := fun y₁ y₂ hy ↦
    le_antisymm ((inf_le_inf (hneg_le_abs y₁.1) (hneg_le_abs y₂.1)).trans_eq
      (hS_disj y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hy)))
        (le_inf (negPart_nonneg _) (negPart_nonneg _))
  let hS_neg : ∀ y : S, 0 ≤ y.1⁻ := fun y ↦ negPart_nonneg y.1
  let Qy : ∀ y : S, Z →L[ℝ] Z := fun y ↦ principalBandProj (hS_neg y)
  let Qm_fun : Z → Z := fun z ↦ ∑' y : S, Qy y z
  have hQm_sum : ∀ z : Z, Summable fun y : S ↦ Qy y z := fun z ↦
    summable_principalBandProj hS_neg hneg_disj z
  have hQm_bound : ∀ z : Z, ‖Qm_fun z‖ ≤ 1 * ‖z‖ := fun z ↦ by
    rw [one_mul]
    exact (norm_tsum_le_tsum_norm (summable_norm_principalBandProj hS_neg hneg_disj z)).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _)
        (finset_sum_norm_principalBandProj_le hS_neg hneg_disj z))
  let Qm : Z →L[ℝ] Z := LinearMap.mkContinuous
    { toFun := Qm_fun
      map_add' := fun z₁ z₂ ↦ by
        dsimp [Qm_fun]; simp_rw [map_add]; exact (hQm_sum z₁).tsum_add (hQm_sum z₂)
      map_smul' := fun c z ↦ by
        dsimp [Qm_fun]; simp_rw [map_smul]; exact ((hQm_sum z).hasSum.const_smul c).tsum_eq }
    1 hQm_bound
  have hQm_nonneg : ∀ ⦃z : Z⦄, 0 ≤ z → 0 ≤ Qm z ∧ Qm z ≤ z := fun z hz ↦
    tsum_principalBandProj_nonneg_le hS_neg hneg_disj hz
  have hQm_idem : Qm.comp Qm = Qm := by
    ext z; rw [ContinuousLinearMap.comp_apply]
    exact tsum_congr fun y ↦ principalBandProj_tsum_principalBandProj hS_neg hneg_disj y z
  have hQm_abs : ∀ z : Z, |Qm z| = Qm |z| := fun z ↦ by
    have hlim1 : Tendsto (fun F : Finset S ↦ |∑ y ∈ F, Qy y z|) atTop (𝓝 |Qm z|) :=
      ((continuous_id.sup continuous_neg).tendsto (Qm z)).comp (hQm_sum z).hasSum
    have heq : ∀ F : Finset S, |∑ y ∈ F, Qy y z| = ∑ y ∈ F, Qy y |z| := fun F ↦ by
      have hdisj_Qy : Pairwise fun y₁ y₂ : S ↦ |Qy y₁ z| ⊓ |Qy y₂ z| = 0 := fun y₁ y₂ hy ↦ by
        dsimp only
        rw [abs_principalBandProj_eq (hS_neg y₁) z, abs_principalBandProj_eq (hS_neg y₂) z]
        exact principalBandProj_inf_principalBandProj_eq_zero (hS_neg y₁) (hS_neg y₂)
          (hneg_disj hy) (abs_nonneg z)
      rw [abs_sum_eq_sum_abs_of_pairwise_inf_eq_zero F (fun y ↦ Qy y z) hdisj_Qy]
      exact Finset.sum_congr rfl fun y _ ↦ abs_principalBandProj_eq (hS_neg y) z
    exact tendsto_nhds_unique (hlim1.congr heq) (hQm_sum |z|).hasSum
  have habs_sub_Qm : ∀ z : Z, |z - Qm z| = |z| - Qm |z| := fun z ↦ by
    have hlim1 : Tendsto (fun F : Finset S ↦ |z - ∑ y ∈ F, Qy y z|) atTop (𝓝 |z - Qm z|) :=
      ((continuous_id.sup continuous_neg).tendsto (z - Qm z)).comp
        (tendsto_const_nhds.sub (hQm_sum z).hasSum)
    have hlim2 : Tendsto (fun F : Finset S ↦ |z| - ∑ y ∈ F, Qy y |z|) atTop (𝓝 (|z| - Qm |z|)) :=
      tendsto_const_nhds.sub (hQm_sum |z|).hasSum
    have heq : ∀ F : Finset S, |z - ∑ y ∈ F, Qy y z| = |z| - ∑ y ∈ F, Qy y |z| := fun F ↦ by
      let aF : Z := z⁺ - ∑ y ∈ F, Qy y z⁺
      let bF : Z := z⁻ - ∑ y ∈ F, Qy y z⁻
      have haF0 : 0 ≤ aF := sub_nonneg.mpr
        (finset_sum_principalBandProj_le_of_nonneg hS_neg hneg_disj (posPart_nonneg z) F)
      have hbF0 : 0 ≤ bF := sub_nonneg.mpr
        (finset_sum_principalBandProj_le_of_nonneg hS_neg hneg_disj (negPart_nonneg z) F)
      have hab_disj : aF ⊓ bF = 0 := le_antisymm
        ((inf_le_inf (sub_le_self _ (Finset.sum_nonneg fun y _ ↦
          principalBandProj_nonneg (hS_neg y) (posPart_nonneg z)))
          (sub_le_self _ (Finset.sum_nonneg fun y _ ↦
            principalBandProj_nonneg (hS_neg y) (negPart_nonneg z)))).trans_eq
          (posPart_inf_negPart_eq_zero z)) (le_inf haF0 hbF0)
      obtain ⟨hpos_ab, hneg_ab⟩ := posPart_sub_negPart_eq_self hab_disj
      have hdiff_eq : z - ∑ y ∈ F, Qy y z = aF - bF := by
        dsimp [aF, bF]; conv_lhs => rw [← posPart_sub_negPart z]
        simp_rw [map_sub, Finset.sum_sub_distrib]; abel
      have hadd_eq : |z| - ∑ y ∈ F, Qy y |z| = aF + bF := by
        dsimp [aF, bF]; rw [← posPart_add_negPart z]
        simp_rw [map_add, Finset.sum_add_distrib]; abel
      rw [hdiff_eq, hadd_eq, ← posPart_add_negPart (aF - bF), hpos_ab, hneg_ab]
    exact tendsto_nhds_unique (hlim1.congr heq) hlim2
  have hQm_inf_sub : ∀ {w : Z}, 0 ≤ w → Qm w ⊓ (w - Qm w) = 0 := fun {w} hw ↦ by
    let c : Z := Qm w ⊓ (w - Qm w)
    have hc0 : 0 ≤ c := le_inf (hQm_nonneg hw).1 (sub_nonneg.mpr (hQm_nonneg hw).2)
    have hQm_c : Qm c = 0 := by
      refine le_antisymm ?_ (hQm_nonneg hc0).1
      have hmono : Qm c ≤ Qm (w - Qm w) := by
        rw [← sub_nonneg, ← map_sub]
        exact (hQm_nonneg (sub_nonneg.mpr (inf_le_right : c ≤ w - Qm w))).1
      have hsub0 : Qm (w - Qm w) = 0 := by
        rw [map_sub, ← ContinuousLinearMap.comp_apply, hQm_idem, sub_self]
      exact hmono.trans_eq hsub0
    have hQy_c : ∀ y : S, Qy y c = 0 := fun y ↦ by
      refine le_antisymm ?_ (principalBandProj_nonneg (hS_neg y) hc0)
      have hle := hasSum_le_tsum_of_nonneg (fun u ↦ principalBandProj_nonneg (hS_neg u) hc0)
        (hQm_sum c) y
      change Qy y c ≤ Qm c at hle; rwa [hQm_c] at hle
    have hc_inf_Qy : ∀ y : S, c ⊓ Qy y w = 0 := fun y ↦ by
      have hlim : Tendsto (fun n : ℕ ↦ c ⊓ (w ⊓ n • y.1⁻)) atTop (𝓝 (c ⊓ Qy y w)) :=
        Tendsto.inf_nhds tendsto_const_nhds (tendsto_principalBandProj_of_nonneg (hS_neg y) hw)
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ symm ?_)
      refine le_antisymm ?_ (le_inf hc0 (le_inf hw (nsmul_nonneg (hS_neg y) n)))
      calc c ⊓ (w ⊓ n • y.1⁻) ≤ c ⊓ n • y.1⁻ := inf_le_inf_left c inf_le_right
        _ ≤ Qy y c := inf_nsmul_le_principalBandProj (hS_neg y) hc0 n
        _ = 0 := hQy_c y
    have hlim_c : Tendsto (fun F : Finset S ↦ c ⊓ ∑ y ∈ F, Qy y w) atTop (𝓝 (c ⊓ Qm w)) :=
      Tendsto.inf_nhds tendsto_const_nhds (hQm_sum w).hasSum
    have hc_inf_Qm : c ⊓ Qm w = 0 := by
      refine tendsto_nhds_unique hlim_c (tendsto_const_nhds.congr fun F ↦ symm ?_)
      classical
      induction F using Finset.induction_on with
      | empty => simp [inf_eq_right.mpr hc0]
      | insert y t hyt ih =>
        rw [Finset.sum_insert hyt]
        refine le_antisymm ?_ (le_inf hc0 (add_nonneg (principalBandProj_nonneg (hS_neg y) hw)
          (Finset.sum_nonneg fun u _ ↦ principalBandProj_nonneg (hS_neg u) hw)))
        calc c ⊓ (Qy y w + ∑ u ∈ t, Qy u w)
            ≤ c ⊓ Qy y w + c ⊓ ∑ u ∈ t, Qy u w :=
              inf_add_le_add_inf hc0 (principalBandProj_nonneg (hS_neg y) hw)
                (Finset.sum_nonneg fun u _ ↦ principalBandProj_nonneg (hS_neg u) hw)
          _ = 0 := by rw [hc_inf_Qy y, ih, add_zero]
    rwa [inf_eq_left.mpr (inf_le_left : c ≤ Qm w)] at hc_inf_Qm
  let S_op : Z →L[ℝ] Z := ContinuousLinearMap.id ℝ Z - (2 : ℝ) • Qm
  have hS_invol : S_op.comp S_op = ContinuousLinearMap.id ℝ Z := by
    ext z; simp only [S_op, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply]
    have hq : Qm (Qm z) = Qm z := by rw [← ContinuousLinearMap.comp_apply, hQm_idem]
    rw [map_sub, map_smul, hq]; module
  have hS_abs : ∀ z : Z, |S_op z| = |z| := fun z ↦ by
    let a := Qm z; let b := z - Qm z
    have hdisj_ab : |a| ⊓ |b| = 0 := by
      rw [show |a| = Qm |z| from hQm_abs z, show |b| = |z| - Qm |z| from habs_sub_Qm z]
      exact hQm_inf_sub (abs_nonneg z)
    have h1 : S_op z = b - a := by
      simp only [S_op, sub_apply, ContinuousLinearMap.id_apply, smul_apply, a, b]; module
    have h2 : z = b + a := by dsimp [a, b]; abel
    rw [h1, h2, sub_eq_add_neg,
      abs_add_eq_add_abs_of_abs_inf_eq_zero' (by simpa only [abs_neg] using inf_comm |a| |b| ▸
        hdisj_ab),
      abs_add_eq_add_abs_of_abs_inf_eq_zero' (inf_comm |a| |b| ▸ hdisj_ab), abs_neg]
  let Φ : Z ≃ₗᵢ[ℝ] Z :=
    { toFun := S_op, invFun := S_op
      left_inv := fun z ↦ by rw [← ContinuousLinearMap.comp_apply, hS_invol]; rfl
      right_inv := fun z ↦ by rw [← ContinuousLinearMap.comp_apply, hS_invol]; rfl
      map_add' := fun z₁ z₂ ↦ map_add S_op z₁ z₂
      map_smul' := fun c z ↦ map_smul S_op c z
      norm_map' := fun z ↦ by
        change ‖S_op z‖ = ‖z‖
        rw [← norm_abs_eq_norm (S_op z), hS_abs z, norm_abs_eq_norm z] }
  refine ⟨Φ, hS_abs, fun y hyS ↦ ?_⟩
  have hQm_pos : Qm y⁺ = 0 := by
    have hzero : ∀ w : S, Qy w y⁺ = 0 := fun w ↦ by
      by_cases hwy : w.1 = y
      · have hw_eq : w = ⟨y, hyS⟩ := Subtype.ext hwy
        subst hw_eq
        exact principalBandProj_eq_zero_of_inf_eq_zero (negPart_nonneg y) (posPart_nonneg y)
          (posPart_inf_negPart_eq_zero y)
      · have hdisj_wy : y⁺ ⊓ w.1⁻ = 0 := le_antisymm
          ((inf_le_inf (hpos_le_abs y) (hneg_le_abs w.1)).trans_eq (hS_disj hyS w.2 (Ne.symm hwy)))
          (le_inf (posPart_nonneg y) (negPart_nonneg w.1))
        exact principalBandProj_eq_zero_of_inf_eq_zero (hS_neg w) (posPart_nonneg y) hdisj_wy
    change ∑' w : S, Qy w y⁺ = 0
    simp only [hzero, tsum_zero]
  have hQm_neg : Qm y⁻ = y⁻ := by
    change ∑' w : S, Qy w y⁻ = y⁻
    rw [tsum_eq_single ⟨y, hyS⟩]
    · exact principalBandProj_self (negPart_nonneg y)
    · intro w hw
      exact principalBandProj_eq_zero_of_inf_eq_zero (hS_neg w) (negPart_nonneg y)
        (inf_comm w.1⁻ y⁻ ▸ hneg_disj hw)
  have hQm_y : Qm y = -y⁻ := by
    conv_lhs => rw [← posPart_sub_negPart y]
    rw [map_sub, hQm_pos, hQm_neg, zero_sub]
  change S_op y = |y|
  simp only [S_op, sub_apply, ContinuousLinearMap.id_apply, smul_apply, hQm_y]
  calc y - (2 : ℝ) • (-y⁻) = (y⁺ - y⁻) + (y⁻ + y⁻) := by
        rw [posPart_sub_negPart, smul_neg, two_smul, sub_neg_eq_add]
    _ = y⁺ + y⁻ := by abel
    _ = |y| := posPart_add_negPart y

private lemma range_mem_abs_of_contractive_proj_nonneg_maximal {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] [HasALNorm Z]
    [HasOrderContinuousNorm Z]
    (P : Z →L[ℝ] Z) (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1)
    {S : Set Z} (hS_mem : ∀ u ∈ S, u ∈ LinearMap.range P.toLinearMap ∧ 0 ≤ u)
    (hS_disj : S.Pairwise fun u v ↦ u ⊓ v = 0)
    (hS_max : ∀ y ∈ LinearMap.range P.toLinearMap, (∀ u ∈ S, |y| ⊓ u = 0) → y = 0) :
    ∀ y ∈ LinearMap.range P.toLinearMap, |y| ∈ LinearMap.range P.toLinearMap := by
  let Y : Submodule ℝ Z := LinearMap.range P.toLinearMap
  have hY_iff : ∀ z : Z, z ∈ Y ↔ P z = z := fun z ↦ ⟨by
    rintro ⟨w, rfl⟩; change (P.comp P) w = P w; rw [hP_idem], fun h ↦ ⟨z, h⟩⟩
  have hY_closed : IsClosed (Y : Set Z) := by
    have heq : (Y : Set Z) = {z : Z | P z = z} := by ext z; exact hY_iff z
    rw [heq]; exact isClosed_eq P.continuous continuous_id
  have hP_le : ∀ z : Z, ‖P z‖ ≤ ‖z‖ := fun z ↦
    (P.le_opNorm z).trans
      ((mul_le_mul_of_nonneg_right hP_norm (norm_nonneg z)).trans_eq (one_mul _))
  have hclaim_a_Icc : ∀ {u : Z}, u ∈ Y → 0 ≤ u →
      ∀ {x : Z}, 0 ≤ x → x ≤ u → 0 ≤ P x ∧ P x ≤ u := by
    intro u huY hu0 x hx0 hxu
    let a := P x; let b := P (u - x)
    have hab : a + b = u := by
      dsimp [a, b]; rw [← map_add, add_sub_cancel]; exact (hY_iff u).mp huY
    have hnorm_u : ‖u‖ = ‖x‖ + ‖u - x‖ := by
      rw [← HasALNorm.norm_add_eq_add hx0 (sub_nonneg.mpr hxu), add_sub_cancel]
    let φ := NormedSpace.alNormFunctional (E := Z)
    have hφ_u : φ u = ‖u‖ := NormedSpace.alNormFunctional_apply_of_nonneg hu0
    have hφ_ab : φ u = (‖a⁺‖ - ‖a⁻‖) + (‖b⁺‖ - ‖b⁻‖) := by
      rw [← hab, map_add, NormedSpace.alNormFunctional_apply, NormedSpace.alNormFunctional_apply]
    have hnorm_a : ‖a‖ = ‖a⁺‖ + ‖a⁻‖ := norm_eq_add_posPart_negPart' a
    have hnorm_b : ‖b‖ = ‖b⁺‖ + ‖b⁻‖ := norm_eq_add_posPart_negPart' b
    have hneg_zero : ‖a⁻‖ = 0 ∧ ‖b⁻‖ = 0 := by
      have ha_le : ‖a‖ ≤ ‖x‖ := hP_le x
      have hb_le : ‖b‖ ≤ ‖u - x‖ := hP_le (u - x)
      have hna := norm_nonneg a⁻; have hnb := norm_nonneg b⁻
      constructor <;> linarith
    exact ⟨negPart_eq_zero.mp (norm_eq_zero.mp hneg_zero.1),
      hab ▸ le_add_of_nonneg_right (negPart_eq_zero.mp (norm_eq_zero.mp hneg_zero.2))⟩
  have hclaim_a_band : ∀ {u : Z} (huY : u ∈ Y) (hu0 : 0 ≤ u),
      ∀ w ∈ LinearMap.range (principalBandProj hu0).toLinearMap,
        P w ∈ LinearMap.range (principalBandProj hu0).toLinearMap ∧ (0 ≤ w → 0 ≤ P w) := by
    intro u huY hu0
    let B_u := LinearMap.range (principalBandProj hu0).toLinearMap
    have hB_closed : IsClosed (B_u : Set Z) := isClosed_range_principalBandProj hu0
    have hnonneg : ∀ w ∈ B_u, 0 ≤ w → P w ∈ B_u ∧ 0 ≤ P w := by
      intro w hwB hw0
      have hlim : Tendsto (fun n : ℕ ↦ P (w ⊓ n • u)) atTop (𝓝 (P w)) := by
        refine (P.continuous.tendsto w).comp ?_
        simpa only [(mem_range_principalBandProj_iff hu0).mp hwB] using
          tendsto_principalBandProj_of_nonneg hu0 hw0
      have hstep : ∀ n : ℕ, P (w ⊓ n • u) ∈ B_u ∧ 0 ≤ P (w ⊓ n • u) := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [zero_smul, inf_eq_right.mpr hw0, map_zero]; exact ⟨B_u.zero_mem, le_rfl⟩
        · have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          let z := (n : ℝ)⁻¹ • (w ⊓ n • u)
          have hz0 : 0 ≤ z :=
            smul_nonneg (inv_nonneg.mpr hn_pos.le) (le_inf hw0 (nsmul_nonneg hu0 n))
          have hzu : z ≤ u := by
            have h1 : w ⊓ n • u ≤ (n : ℝ) • u := by rw [Nat.cast_smul_eq_nsmul]; exact inf_le_right
            simpa [z, hn_pos.ne'] using smul_le_smul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
          obtain ⟨hPz0, hPzu⟩ := hclaim_a_Icc huY hu0 hz0 hzu
          have hP_eq : P (w ⊓ n • u) = (n : ℝ) • P z := by
            dsimp [z]; rw [map_smul, smul_inv_smul₀ hn_pos.ne']
          have hP0 : 0 ≤ P (w ⊓ n • u) := hP_eq ▸ smul_nonneg hn_pos.le hPz0
          have hP_le_nu : P (w ⊓ n • u) ≤ n • u := by
            rw [hP_eq, ← Nat.cast_smul_eq_nsmul ℝ]
            exact smul_le_smul_of_nonneg_left hPzu hn_pos.le
          exact ⟨(mem_range_principalBandProj_iff hu0).mpr
            (principalBandProj_eq_self_of_nonneg_le_nsmul hu0 hP0 hP_le_nu), hP0⟩
      exact ⟨hB_closed.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hstep n).1),
        isClosed_nonneg.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hstep n).2)⟩
    intro w hwB
    refine ⟨?_, fun hw0 ↦ (hnonneg w hwB hw0).2⟩
    have hw_eq := (mem_range_principalBandProj_iff hu0).mp hwB
    have hwp : w⁺ ∈ B_u := by
      rw [mem_range_principalBandProj_iff hu0, principalBandProj_posPart hu0 w, hw_eq]
    have hwm : w⁻ ∈ B_u := by
      rw [mem_range_principalBandProj_iff hu0, principalBandProj_negPart hu0 w, hw_eq]
    rw [← posPart_sub_negPart w, map_sub]
    exact B_u.sub_mem (hnonneg w⁺ hwp (posPart_nonneg w)).1 (hnonneg w⁻ hwm (negPart_nonneg w)).1
  have hclaim_b : ∀ {u : Z} (huY : u ∈ Y) (hu0 : 0 ≤ u) {y : Z}, y ∈ Y →
      principalBandProj hu0 y ∈ Y := by
    intro u huY hu0 y hyY
    let Q := principalBandProj hu0
    let w := Q y; let v := y - w
    have hwB : w ∈ LinearMap.range Q.toLinearMap := ⟨y, rfl⟩
    have hdiff_B : w - P w ∈ LinearMap.range Q.toLinearMap :=
      (LinearMap.range Q.toLinearMap).sub_mem hwB (hclaim_a_band huY hu0 w hwB).1
    have hQv : Q v = 0 := by
      dsimp [v, w]; rw [map_sub, ← ContinuousLinearMap.comp_apply,
        principalBandProj_comp_of_le hu0 hu0 le_rfl, sub_self]
    have hQ_abs_diff : Q |w - P w| = |w - P w| := by
      rw [← abs_principalBandProj_eq hu0 (w - P w),
        (mem_range_principalBandProj_iff hu0).mp hdiff_B]
    have hQ_abs_v : Q |v| = 0 := by rw [← abs_principalBandProj_eq hu0 v, hQv, abs_zero]
    have hdisj : |w - P w| ⊓ |v| = 0 := by
      have hlim : Tendsto (fun n : ℕ ↦ (|w - P w| ⊓ n • u) ⊓ |v|) atTop
          (𝓝 (Q |w - P w| ⊓ |v|)) :=
        (tendsto_principalBandProj_of_nonneg hu0 (abs_nonneg _)).inf_nhds tendsto_const_nhds
      rw [hQ_abs_diff] at hlim
      refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ symm ?_)
      refine le_antisymm ?_ (le_inf (le_inf (abs_nonneg _) (nsmul_nonneg hu0 n)) (abs_nonneg _))
      calc (|w - P w| ⊓ n • u) ⊓ |v| ≤ |v| ⊓ n • u :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ ≤ Q |v| := inf_nsmul_le_principalBandProj hu0 (abs_nonneg v) n
        _ = 0 := hQ_abs_v
    have hnorm_sum : ‖(w - P w) + v‖ = ‖w - P w‖ + ‖v‖ := by
      rw [norm_add_eq_norm_abs_add_abs_of_abs_inf_eq_zero hdisj,
        HasALNorm.norm_add_eq_add (abs_nonneg _) (abs_nonneg _),
        norm_abs_eq_norm, norm_abs_eq_norm]
    have hsum_eq : (w - P w) + v = P v := by
      have h1 : (w - P w) + v = y - P w := by dsimp [v]; abel
      rw [h1, ← (hY_iff y).mp hyY, ← map_sub]
    have hnorm_le : ‖w - P w‖ + ‖v‖ ≤ ‖v‖ := by rw [← hnorm_sum, hsum_eq]; exact hP_le v
    exact (hY_iff w).mpr (sub_eq_zero.mp (norm_eq_zero.mp
      (by linarith [norm_nonneg (w - P w)]))).symm
  have hclaim_c : ∀ {u : Z} (huY : u ∈ Y) (hu0 : 0 ≤ u) {w : Z},
      w ∈ Y → w ∈ LinearMap.range (principalBandProj hu0).toLinearMap → |w| ∈ Y := by
    intro u huY hu0 w hwY hwB
    have hPw : P w = w := (hY_iff w).mp hwY
    have hwp : w⁺ ∈ LinearMap.range (principalBandProj hu0).toLinearMap := by
      rw [mem_range_principalBandProj_iff hu0, principalBandProj_posPart hu0 w,
        (mem_range_principalBandProj_iff hu0).mp hwB]
    have hwm : w⁻ ∈ LinearMap.range (principalBandProj hu0).toLinearMap := by
      rw [mem_range_principalBandProj_iff hu0, principalBandProj_negPart hu0 w,
        (mem_range_principalBandProj_iff hu0).mp hwB]
    have habsB : |w| ∈ LinearMap.range (principalBandProj hu0).toLinearMap :=
      posPart_add_negPart w ▸ (LinearMap.range (principalBandProj hu0).toLinearMap).add_mem hwp hwm
    have hle1 : w ≤ P |w| := by
      have hdiff_B := (LinearMap.range (principalBandProj hu0).toLinearMap).sub_mem habsB hwB
      have hP_pos := (hclaim_a_band huY hu0 (|w| - w) hdiff_B).2 (sub_nonneg.mpr (le_abs_self w))
      rw [map_sub, hPw, sub_nonneg] at hP_pos; exact hP_pos
    have hle2 : -w ≤ P |w| := by
      have hdiff_B := (LinearMap.range (principalBandProj hu0).toLinearMap).add_mem habsB hwB
      have hdiff0 : 0 ≤ |w| + w := by rw [← sub_neg_eq_add, sub_nonneg]; exact neg_le_abs w
      have hP_pos := (hclaim_a_band huY hu0 (|w| + w) hdiff_B).2 hdiff0
      rw [map_add, hPw, ← sub_neg_eq_add, sub_nonneg] at hP_pos; exact hP_pos
    have hnorm_sub : ‖P |w| - |w|‖ = ‖P |w|‖ - ‖|w|‖ :=
      HasALNorm.norm_sub_eq_sub_of_nonneg_of_le (abs_nonneg w) (sup_le hle1 hle2)
    have h0 : ‖P |w| - |w|‖ ≤ 0 := by linarith [hP_le |w|]
    exact (hY_iff |w|).mpr (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))))
  have hS_nonneg : ∀ u : S, 0 ≤ u.1 := fun u ↦ (hS_mem u.1 u.2).2
  have hS_disj' : Pairwise fun u v : S ↦ u.1 ⊓ v.1 = 0 := fun u v huv ↦
    hS_disj u.2 v.2 (Subtype.coe_ne_coe.mpr huv)
  intro y hyY
  have hy_sum : Summable fun u : S ↦ principalBandProj (hS_nonneg u) y :=
    summable_principalBandProj hS_nonneg hS_disj' y
  let s : Z := ∑' u : S, principalBandProj (hS_nonneg u) y
  have hsY : s ∈ Y := hY_closed.mem_of_tendsto hy_sum.hasSum
    (Filter.Eventually.of_forall fun F ↦ Y.sum_mem fun u _ ↦
      hclaim_b (hS_mem u.1 u.2).1 (hS_nonneg u) hyY)
  let r : Z := y - s
  have hr_disj : ∀ u : S, |r| ⊓ u.1 = 0 := fun u ↦ by
    have hQu_r : principalBandProj (hS_nonneg u) r = 0 := by
      dsimp [r, s]
      rw [map_sub, principalBandProj_tsum_principalBandProj hS_nonneg hS_disj' u y, sub_self]
    have hQu_abs : principalBandProj (hS_nonneg u) |r| = 0 := by
      rw [← abs_principalBandProj_eq (hS_nonneg u) r, hQu_r, abs_zero]
    refine le_antisymm ?_ (le_inf (abs_nonneg r) (hS_nonneg u))
    have h1 := inf_nsmul_le_principalBandProj (hS_nonneg u) (abs_nonneg r) 1
    rwa [one_nsmul, hQu_abs] at h1
  have hy_eq_s : y = s := sub_eq_zero.mp (hS_max r (Y.sub_mem hyY hsY) fun u huS ↦ hr_disj ⟨u, huS⟩)
  have hdisj_Qy : Pairwise fun u v : S ↦
      |principalBandProj (hS_nonneg u) y| ⊓ |principalBandProj (hS_nonneg v) y| = 0 := by
    intro u v huv
    rw [abs_principalBandProj_eq (hS_nonneg u) y, abs_principalBandProj_eq (hS_nonneg v) y]
    exact principalBandProj_inf_principalBandProj_eq_zero (hS_nonneg u) (hS_nonneg v)
      (hS_disj' huv) (abs_nonneg y)
  have habs_sum : Summable fun u : S ↦ |principalBandProj (hS_nonneg u) y| := by
    refine Summable.of_norm ?_
    simpa only [norm_abs_eq_norm] using summable_norm_principalBandProj hS_nonneg hS_disj' y
  have hlim_abs : Tendsto (fun F : Finset S ↦ |∑ u ∈ F, principalBandProj (hS_nonneg u) y|)
      atTop (𝓝 |y|) := by
    have hlim_y : Tendsto (fun F : Finset S ↦ ∑ u ∈ F, principalBandProj (hS_nonneg u) y)
        atTop (𝓝 y) := by
      conv_rhs => rw [hy_eq_s]
      exact hy_sum.hasSum
    exact ((continuous_id.sup continuous_neg).tendsto y).comp hlim_y
  have hy_abs_eq : |y| = ∑' u : S, |principalBandProj (hS_nonneg u) y| :=
    tendsto_nhds_unique (hlim_abs.congr fun F ↦
      abs_sum_eq_sum_abs_of_pairwise_inf_eq_zero F _ hdisj_Qy) habs_sum.hasSum
  rw [hy_abs_eq]
  refine hY_closed.mem_of_tendsto habs_sum.hasSum
    (Filter.Eventually.of_forall fun F ↦ Y.sum_mem fun u _ ↦ ?_)
  exact hclaim_c (hS_mem u.1 u.2).1 (hS_nonneg u)
    (hclaim_b (hS_mem u.1 u.2).1 (hS_nonneg u) hyY) ⟨y, rfl⟩

/-- **Kakutani's Representation for Ranges of Contractive Projections**: if `P : Z →L[ℝ] Z` is a
contractive idempotent continuous linear operator (`P.comp P = P`, `‖P‖ ≤ 1`) on a complete real
normed lattice `Z : Type u` with `HasSolidNorm Z` and `HasALNorm Z`, then its range
`LinearMap.range P.toLinearMap` is linearly isometrically equivalent to `MeasureTheory.Lp ℝ 1 μ`
for some measurable space `Ω : Type u` and measure `μ : Measure Ω`. -/
theorem exists_measure_linearIsometryEquiv_range_of_norm_proj_le_one {Z : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [Lattice Z] [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z] [HasALNorm Z]
    (P : Z →L[ℝ] Z) (hP_idem : P.comp P = P) (hP_norm : ‖P‖ ≤ 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      Nonempty (LinearMap.range P.toLinearMap ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 μ) := by
  have : IsKBSpace Z := HasALNorm.isKBSpace
  have : HasOrderContinuousNorm Z := HasALNorm.hasOrderContinuousNorm
  let Y : Submodule ℝ Z := LinearMap.range P.toLinearMap
  obtain ⟨S, hSP, hS_pw, hS_max⟩ := exists_maximal_pairwise_disjoint
    (fun y : Z ↦ y ∈ Y ∧ y ≠ 0) (fun y₁ y₂ : Z ↦ |y₁| ⊓ |y₂| = 0)
  have hS_max_zero : ∀ y ∈ Y, (∀ u ∈ S, |y| ⊓ |u| = 0) → y = 0 := by
    intro y hyY hy_disj; by_contra hy_ne
    have hsub := hS_max (insert y S) (insert_subset ⟨hyY, hy_ne⟩ hSP)
      (Set.pairwise_insert.mpr ⟨hS_pw, fun u hu _ ↦
        ⟨hy_disj u hu, inf_comm |y| |u| ▸ hy_disj u hu⟩⟩) (subset_insert y S)
    have hyy : |y| ⊓ |y| = 0 := hy_disj y (hsub (mem_insert y S))
    rw [inf_idem] at hyy
    exact hy_ne (le_antisymm ((le_abs_self y).trans hyy.le)
      (neg_nonpos.mp ((neg_le_abs y).trans hyy.le)))
  obtain ⟨Φ, hΦ_abs, hΦ_S⟩ := exists_signFlipIsometry_of_pairwise_abs_inf hS_pw
  let P' : Z →L[ℝ] Z := (Φ : Z →L[ℝ] Z).comp (P.comp (Φ.symm : Z →L[ℝ] Z))
  have hP'_idem : P'.comp P' = P' := by
    ext z
    change Φ (P (Φ.symm (Φ (P (Φ.symm z))))) = Φ (P (Φ.symm z))
    rw [Φ.symm_apply_apply, ← ContinuousLinearMap.comp_apply, hP_idem]
  have hP'_norm : ‖P'‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]; change ‖Φ (P (Φ.symm z))‖ ≤ ‖z‖; rw [Φ.norm_map]
    calc ‖P (Φ.symm z)‖ ≤ ‖P‖ * ‖Φ.symm z‖ := P.le_opNorm _
      _ ≤ 1 * ‖z‖ := mul_le_mul hP_norm (Φ.symm.norm_map z).le (norm_nonneg _) zero_le_one
      _ = ‖z‖ := one_mul _
  let Y' : Submodule ℝ Z := LinearMap.range P'.toLinearMap
  have hY'_iff : ∀ w : Z, w ∈ Y' ↔ Φ.symm w ∈ Y := fun w ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩; exact ⟨Φ.symm z, by simp [P']⟩
    · rintro ⟨x, hx⟩; refine ⟨Φ x, ?_⟩
      change Φ (P (Φ.symm (Φ x))) = w
      have hx' : P x = Φ.symm w := hx
      rw [Φ.symm_apply_apply, hx', Φ.apply_symm_apply]
  let S' : Set Z := Φ '' S
  have hS'_mem : ∀ u ∈ S', u ∈ Y' ∧ 0 ≤ u := by
    rintro _ ⟨y, hyS, rfl⟩
    exact ⟨(hY'_iff (Φ y)).mpr (by rw [Φ.symm_apply_apply]; exact (hSP hyS).1),
      by rw [hΦ_S y hyS]; exact abs_nonneg y⟩
  have hS'_disj : S'.Pairwise fun u₁ u₂ ↦ u₁ ⊓ u₂ = 0 := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne
    rw [hΦ_S y₁ hy₁, hΦ_S y₂ hy₂]; exact hS_pw hy₁ hy₂ fun h ↦ hne (congrArg Φ h)
  have hS'_max : ∀ w ∈ Y', (∀ u ∈ S', |w| ⊓ u = 0) → w = 0 := by
    intro w hwY' hw_disj
    have hΦ_symm_abs : |Φ.symm w| = |w| := by rw [← hΦ_abs (Φ.symm w), Φ.apply_symm_apply]
    have hy0 : Φ.symm w = 0 := hS_max_zero (Φ.symm w) ((hY'_iff w).mp hwY') fun u huS ↦ by
      rw [hΦ_symm_abs, ← hΦ_S u huS]; exact hw_disj (Φ u) ⟨u, huS, rfl⟩
    rw [← Φ.apply_symm_apply w, hy0, map_zero]
  have hY'_abs : ∀ w ∈ Y', |w| ∈ Y' :=
    range_mem_abs_of_contractive_proj_nonneg_maximal P' hP'_idem hP'_norm hS'_mem hS'_disj hS'_max
  have hY'_sup : ∀ ⦃w₁ w₂ : Z⦄, w₁ ∈ Y' → w₂ ∈ Y' → w₁ ⊔ w₂ ∈ Y' := fun w₁ w₂ hw₁ hw₂ ↦ by
    have hpos : (w₁ - w₂)⁺ ∈ Y' := by
      have heq : (w₁ - w₂)⁺ = (2⁻¹ : ℝ) • ((w₁ - w₂) + |w₁ - w₂|) := by
        have h2 : (2 : ℝ) • (w₁ - w₂)⁺ = (w₁ - w₂) + |w₁ - w₂| := by
          rw [two_smul, ← posPart_add_negPart (w₁ - w₂)]
          nth_rw 3 [← posPart_sub_negPart (w₁ - w₂)]
          abel
        rw [← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [heq]
      exact Y'.smul_mem _ (Y'.add_mem (Y'.sub_mem hw₁ hw₂) (hY'_abs _ (Y'.sub_mem hw₁ hw₂)))
    have hsup_eq : w₁ ⊔ w₂ = (w₁ - w₂)⁺ + w₂ := by
      rw [posPart_def, sup_add, sub_add_cancel, zero_add]
    rw [hsup_eq]; exact Y'.add_mem hpos hw₂
  have hY'_inf : ∀ ⦃w₁ w₂ : Z⦄, w₁ ∈ Y' → w₂ ∈ Y' → w₁ ⊓ w₂ ∈ Y' := fun w₁ w₂ hw₁ hw₂ ↦ by
    have hinf_eq : w₁ ⊓ w₂ = -((-w₁) ⊔ (-w₂)) := by rw [neg_sup, neg_neg, neg_neg]
    rw [hinf_eq]; exact Y'.neg_mem (hY'_sup (Y'.neg_mem hw₁) (Y'.neg_mem hw₂))
  let _ : Lattice Y' := Subtype.lattice hY'_sup hY'_inf
  let _ : IsOrderedAddMonoid Y' :=
    Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl
  let _ : PosSMulMono ℝ Y' := PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)
  let _ : HasSolidNorm Y' := { solid := fun _ _ h ↦ HasSolidNorm.solid (α := Z) h }
  let _ : HasALNorm Y' :=
    { norm_add_eq_add := fun _ _ hx hy ↦ HasALNorm.norm_add_eq_add (E := Z) hx hy }
  have hY'_closed : IsClosed (Y' : Set Z) := by
    have heq : (Y' : Set Z) = {w : Z | P' w = w} := by
      ext w; exact ⟨by rintro ⟨z, rfl⟩; change (P'.comp P') z = P' z; rw [hP'_idem], fun h ↦ ⟨w, h⟩⟩
    rw [heq]; exact isClosed_eq P'.continuous continuous_id
  have : CompleteSpace Y' := hY'_closed.completeSpace_coe
  obtain ⟨Ω, mΩ, μ, ⟨eY'⟩⟩ := exists_measure_linearIsometryEquiv_lp_one_of_hasALNorm Y'
  let eYY' : Y ≃ₗᵢ[ℝ] Y' :=
    { toFun := fun y ↦ ⟨Φ y.1, (hY'_iff (Φ y.1)).mpr (by rw [Φ.symm_apply_apply]; exact y.2)⟩
      invFun := fun w ↦ ⟨Φ.symm w.1, (hY'_iff w.1).mp w.2⟩
      left_inv := fun y ↦ Subtype.ext (Φ.symm_apply_apply y.1)
      right_inv := fun w ↦ Subtype.ext (Φ.apply_symm_apply w.1)
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add Φ y₁.1 y₂.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul Φ c y.1)
      norm_map' := fun y ↦ Φ.norm_map y.1 }
  exact ⟨Ω, mΩ, μ, ⟨eYY'.trans eY'⟩⟩

end ContractiveProjection

end PaperLib.BanachLattice
