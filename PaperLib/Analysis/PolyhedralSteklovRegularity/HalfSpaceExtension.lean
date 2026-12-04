/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convolution.HalfSpaceMollifier
public import PaperLib.Analysis.PolyhedralSteklovRegularity.HalfSpaceTrace
public import TauCeti.Analysis.Sobolev.W1p.Translation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Half-space `H^{1/2}(E) → H^1(ℝ_+ × E)` mollifier extension

This module defines the flat `H^{1/2}` submodule `flatHHalfSubmodule`, establishes the `L²` value
and gradient bounds for `halfSpaceMollifierRaw`, bundles the linear extension operator
`halfSpaceExtension : flatHHalfSubmodule E →ₗ[ℝ] H¹(ℝ_+ × E)`, and proves vertical translation
continuity in `H¹(ℝ_+ × E)` and `L²(E)` convergence of horizontal slices as `ε → 0⁺`.

## Main declarations

* `TauCeti.flatHHalfSubmodule`: the `ℝ`-submodule `{f ∈ L²(E) | flatSlobodeckijEnergy f ≠ ⊤}`.
* `TauCeti.halfSpaceExtensionConst`: explicit positive extension constant.
* `TauCeti.halfSpaceExtension`: bounded linear extension `flatHHalfSubmodule E →ₗ[ℝ] H¹(ℝ_+ × E)`.
* `TauCeti.value_halfSpaceExtension_ae`: a.e. equality with `halfSpaceMollifierRaw`.
* `TauCeti.norm_halfSpaceExtension_sq_le`: quantitative `H¹` norm estimate.
* `TauCeti.tendsto_translate_halfSpace_nhdsWithin`: vertical shifts converge in `H¹(ℝ_+ × E)`.
* `TauCeti.tendsto_halfSpaceMollifierRaw_slice_Lp`: horizontal slices converge in `L²(E)`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Module Set Filter Topology
open PaperLib.Analysis.Convolution
open scoped ENNReal NNReal ContDiff Gradient

section FlatSubmodule

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The real vector subspace `H^{1/2}(E) ⊆ L²(E)` of functions with finite flat Slobodeckij
energy. -/
def flatHHalfSubmodule : Submodule ℝ (Lp ℝ 2 (volume : Measure E)) where
  carrier := {f | flatSlobodeckijEnergy (f : E → ℝ) ≠ ⊤}
  zero_mem' := by
    change flatSlobodeckijEnergy ((0 : Lp ℝ 2 (volume : Measure E)) : E → ℝ) ≠ ⊤
    rw [flatSlobodeckijEnergy_congr_ae (Lp.coeFn_zero ℝ 2 (volume : Measure E)),
      flatSlobodeckijEnergy_zero]
    exact ENNReal.zero_ne_top
  add_mem' {f g} hf hg := by
    change flatSlobodeckijEnergy ((f + g : Lp ℝ 2 (volume : Measure E)) : E → ℝ) ≠ ⊤
    rw [flatSlobodeckijEnergy_congr_ae (Lp.coeFn_add f g)]
    have hle := flatSlobodeckijEnergy_add_le (f₁ := (f : E → ℝ)) (f₂ := (g : E → ℝ))
      (Lp.aestronglyMeasurable f).aemeasurable
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (by simp) hf, ENNReal.mul_ne_top (by simp) hg⟩) hle
  smul_mem' c {f} hf := by
    change flatSlobodeckijEnergy ((c • f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) ≠ ⊤
    rw [flatSlobodeckijEnergy_congr_ae (Lp.coeFn_smul c f), flatSlobodeckijEnergy_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

/-- Membership characterization for `TauCeti.flatHHalfSubmodule`. -/
@[simp] theorem mem_flatHHalfSubmodule_iff {f : Lp ℝ 2 (volume : Measure E)} :
    f ∈ flatHHalfSubmodule E ↔ flatSlobodeckijEnergy (f : E → ℝ) ≠ ⊤ := Iff.rfl

end FlatSubmodule

section HalfSpaceExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `L²` value and gradient bounds on `normalHalfSpace 0` -/

section Consts
variable (E)

private def halfSpaceValConst : ℝ :=
  ((volume : Measure E).real (closedBall (0 : E) 1) * stdSpatialMollifierBound E) ^ 2

private def halfSpaceCoreGradConst : ℝ :=
  kernelDerivConst E ^ 2 * (volume : Measure E).real (ball (0 : E) 1) / ((finrank ℝ E : ℝ) + 1)

/-- Explicit positive constant in the half-space `H^{1/2} → H^1` extension bound. -/
def halfSpaceExtensionConst : ℝ :=
  max ((1 + 2 * stdTimeBumpDerivBound ^ 2) * halfSpaceValConst E)
    (2 * halfSpaceCoreGradConst E)

end Consts

private theorem halfSpaceValConst_pos : 0 < halfSpaceValConst E := by
  have hv : 0 < (volume : Measure E).real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos
      (measure_closedBall_pos (volume : Measure E) (0 : E) zero_lt_one).ne'
      measure_closedBall_lt_top.ne
  have hm := stdSpatialMollifierBound_pos (E := E)
  rw [halfSpaceValConst]; positivity

private theorem halfSpaceCoreGradConst_nonneg : 0 ≤ halfSpaceCoreGradConst E := by
  have h1 := kernelDerivConst_nonneg (E := E)
  have h2 : 0 ≤ (volume : Measure E).real (ball (0 : E) 1) := ENNReal.toReal_nonneg
  rw [halfSpaceCoreGradConst]; positivity

/-- Positivity of `TauCeti.halfSpaceExtensionConst`. -/
theorem halfSpaceExtensionConst_pos : 0 < halfSpaceExtensionConst E := by
  have hv := halfSpaceValConst_pos (E := E)
  have h1 : 0 < (1 + 2 * stdTimeBumpDerivBound ^ 2) * halfSpaceValConst E := by positivity
  exact lt_of_lt_of_le h1 (le_max_left _ _)

private theorem lintegral_halfSpaceMollifierCore_slice_sq_le (f : Lp ℝ 2 (volume : Measure E))
    {t : ℝ} (ht : 0 < t) :
    ∫⁻ y : E, ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (t, y))) ^ 2) ≤
      ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
  let B₁ : Set E := closedBall (0 : E) 1
  let Mρ := stdSpatialMollifierBound E
  have hMρ : 0 ≤ Mρ := (stdSpatialMollifierBound_pos (E := E)).le
  have hpt : ∀ y : E,
      ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (t, y))) ^ 2) ≤
        volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y - t • z)) ^ 2) := by
    intro y
    have hch : halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (t, y)) =
        ∫ z : E in B₁, stdSpatialMollifier E z * f (y - t • z) := by
      rw [halfSpaceMollifierCore_apply,
        integral_stdSpatialKernel_mul_eq (f : E → ℝ) (by simpa using ht)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [stdSpatialMollifier_eq_zero_of_notMem_closedBall hz, zero_mul]).symm
    have hint : IntegrableOn (fun z : E ↦ stdSpatialMollifier E z * f (y - t • z)) B₁
        (volume : Measure E) := by
      have hf_comp := memLp_comp_sub_smul f y ht
      have hf_on := integrableOn_closedBall_of_memLp hf_comp 0 1
      refine (hf_on.norm.const_mul Mρ).mono'
        (((stdSpatialMollifier_contDiff (E := E)).continuous.aestronglyMeasurable).mul
          hf_comp.aestronglyMeasurable.restrict)
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_stdSpatialMollifier_le z) (abs_nonneg _)
    rw [hch]
    calc
      ENNReal.ofReal ((∫ z : E in B₁, stdSpatialMollifier E z * f (y - t • z)) ^ 2)
        ≤ volume B₁ * ∫⁻ z : E in B₁,
            ENNReal.ofReal ((stdSpatialMollifier E z * f (y - t • z)) ^ 2) :=
          sq_integral_le_measure_mul_lintegral_sq measure_closedBall_lt_top.ne hint
      _ ≤ volume B₁ * ∫⁻ z : E in B₁,
            ENNReal.ofReal (Mρ ^ 2) * ENNReal.ofReal ((f (y - t • z)) ^ 2) := by
          gcongr with z
          rw [← ENNReal.ofReal_mul (sq_nonneg Mρ), mul_pow]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          rw [← sq_abs (stdSpatialMollifier E z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_stdSpatialMollifier_le z) 2
      _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
            ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y - t • z)) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have hmeas_F : AEMeasurable
      (fun p : E × E ↦ ENNReal.ofReal ((f (p.1 - t • p.2)) ^ 2))
      ((volume : Measure E).prod ((volume : Measure E).restrict B₁)) := by
    have hcomp : AEMeasurable (fun p : E × E ↦ f (p.1 + (-t) • p.2))
        ((volume : Measure E).prod ((volume : Measure E).restrict B₁)) :=
      (Lp.aestronglyMeasurable f).aemeasurable.comp_fst.comp_quasiMeasurePreserving
        (measurePreserving_prod_shear_left (-t) B₁).quasiMeasurePreserving
    have heq : (fun p : E × E ↦ ENNReal.ofReal ((f (p.1 - t • p.2)) ^ 2)) =
        fun p : E × E ↦ ENNReal.ofReal ((f (p.1 + (-t) • p.2)) ^ 2) := by
      ext p; simp [sub_eq_add_neg, neg_smul]
    rw [heq]; exact (hcomp.pow_const 2).ennreal_ofReal
  calc
    ∫⁻ y : E, ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (t, y))) ^ 2)
      ≤ ∫⁻ y : E, volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y - t • z)) ^ 2) :=
        lintegral_mono hpt
    _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ y : E, ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y - t • z)) ^ 2) :=
        lintegral_const_mul' _ _
          (ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top)
    _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ∫⁻ y : E, ENNReal.ofReal ((f (y - t • z)) ^ 2) := by
        rw [lintegral_lintegral_swap hmeas_F]
    _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ _ : E in B₁, ENNReal.ofReal (‖f‖ ^ 2) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
        rw [lintegral_sub_right_eq_self (fun y : E ↦ ENNReal.ofReal ((f y) ^ 2)) (t • z)]
        simpa [Real.norm_eq_abs, sq_abs] using lintegral_ofReal_norm_sq_eq_ofReal_norm_sq f
    _ = ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [setLIntegral_const, ← mul_assoc, mul_right_comm (volume B₁ * _),
          mul_right_comm (volume B₁), ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
          ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [halfSpaceValConst, Measure.real]; ring

private theorem lintegral_normalHalfSpace_eq_lintegral_Ioi {F : WithLp 2 (ℝ × E) → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0, F x =
      ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : E, F (WithLp.toLp 2 (t, y)) := by
  have hpre : (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E)) ⁻¹'
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) = Ioi (0 : ℝ) ×ˢ univ := by
    ext ⟨t, y⟩; simp [mem_normalHalfSpace]
  have hemb := (WithLp.volume_preserving_toLp ℝ E).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  rw [← hemb, hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hmp : MeasurePreserving (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have h1 := (WithLp.volume_preserving_toLp ℝ E).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
    simpa only [hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] using h1
  exact lintegral_prod _ (hF.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)

private theorem lintegral_halfSpaceMollifierRaw_sq_le (f : Lp ℝ 2 (volume : Measure E)) :
    ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
        ENNReal.ofReal ((halfSpaceMollifierRaw (f : E → ℝ) x) ^ 2) ≤
      ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
  have hm : AEMeasurable
      (fun x : WithLp 2 (ℝ × E) ↦ ENNReal.ofReal ((halfSpaceMollifierRaw (f : E → ℝ) x) ^ 2))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (((continuousOn_halfSpaceMollifierRaw f).aestronglyMeasurable
      (normalHalfSpace 0).isOpen.measurableSet).aemeasurable.pow_const 2).ennreal_ofReal
  rw [lintegral_normalHalfSpace_eq_lintegral_Ioi hm]
  calc
    ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : E,
        ENNReal.ofReal ((halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (t, y))) ^ 2)
      ≤ ∫⁻ t : ℝ in Ioi 0,
          (Ioc (0 : ℝ) 1).indicator (fun _ ↦
            ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2)) t := by
        refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht ↦ ?_)
        have ht0 : 0 < t := ht
        by_cases ht1 : t ≤ 1
        · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
          refine (lintegral_mono fun y ↦ ?_).trans
            (lintegral_halfSpaceMollifierCore_slice_sq_le f ht0)
          refine ENNReal.ofReal_le_ofReal ?_
          rw [halfSpaceMollifierRaw_apply, WithLp.toLp_fst, mul_pow]
          have hχ : (stdTimeBump t) ^ 2 ≤ 1 := by
            nlinarith [stdTimeBump.nonneg (x := t), stdTimeBump.le_one (x := t)]
          simpa using mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
        · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2)]
          have hzero : ∀ y : E,
              halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (t, y)) = 0 := fun y ↦ by
            rw [halfSpaceMollifierRaw_apply, WithLp.toLp_fst,
              stdTimeBump_eq_zero_of_one_lt (lt_of_not_ge ht1), zero_mul]
          simp [hzero]
    _ = ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.2 Ioc_subset_Ioi_self, setLIntegral_const, Real.volume_Ioc, sub_zero,
          ENNReal.ofReal_one, mul_one]

private theorem lintegral_fderiv_halfSpaceMollifierCore_sq_le (f : Lp ℝ 2 (volume : Measure E)) :
    ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
        ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2) ≤
      ENNReal.ofReal (halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (f : E → ℝ) := by
  let d := finrank ℝ E
  let Ck := kernelDerivConst E
  have hCk : 0 ≤ Ck := kernelDerivConst_nonneg (E := E)
  have hcont_fderiv : ContinuousOn (fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (contDiffOn_one_halfSpaceMollifierCore f).continuousOn_fderiv_of_isOpen
      (normalHalfSpace 0).isOpen le_rfl
  have hm_fderiv : AEMeasurable
      (fun x : WithLp 2 (ℝ × E) ↦
        ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    ((hcont_fderiv.norm.aestronglyMeasurable
      (normalHalfSpace 0).isOpen.measurableSet).aemeasurable.pow_const 2).ennreal_ofReal
  rw [lintegral_normalHalfSpace_eq_lintegral_Ioi hm_fderiv]
  have hpt : ∀ (t : ℝ), 0 < t → ∀ y : E,
      ENNReal.ofReal
          (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) (WithLp.toLp 2 (t, y))‖ ^ 2) ≤
        ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
          ∫⁻ w : E, (closedBall y t).indicator
            (fun w ↦ ENNReal.ofReal ((t ^ (d + 2))⁻¹) * ENNReal.ofReal ((f w - f y) ^ 2)) w := by
    intro t ht y
    let x := WithLp.toLp 2 (t, y)
    have hx : 0 < x.fst := ht
    have hxsnd : x.snd = y := rfl
    have hf_on : IntegrableOn (fun w : E ↦ |f w - f y|) (closedBall y t) (volume : Measure E) := by
      have hf1 := integrableOn_closedBall_of_memLp (Lp.memLp f) y t
      have hc : IntegrableOn (fun _ : E ↦ f y) (closedBall y t) volume :=
        integrableOn_const (hs := measure_closedBall_lt_top.ne)
      exact (hf1.sub hc).norm.congr (Filter.Eventually.of_forall fun w ↦ Real.norm_eq_abs _)
    have hnorm : ‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ≤
        Ck * (t ^ (d + 1))⁻¹ * ∫ w : E in closedBall y t, |f w - f y| := by
      rw [fderiv_halfSpaceMollifierCore_eq_diff f hx, hxsnd]
      have hset : ∫ w : E, (f w - f y) • stdSpatialKernelDeriv x w =
          ∫ w : E in closedBall y t, (f w - f y) • stdSpatialKernelDeriv x w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          rw [stdSpatialKernelDeriv_eq_zero_of_notMem_closedBall hx (by simpa [x] using hw),
            smul_zero]).symm
      rw [hset, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hf_on.const_mul _) (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_eq_abs, mul_comm (Ck * _)]
      exact mul_le_mul_of_nonneg_left (norm_stdSpatialKernelDeriv_le hx w) (abs_nonneg _)
    have hsq : ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2) ≤
        ENNReal.ofReal ((Ck * (t ^ (d + 1))⁻¹) ^ 2) *
          ENNReal.ofReal ((∫ w : E in closedBall y t, |f w - f y|) ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    refine hsq.trans ?_
    have hcs := sq_integral_le_measure_mul_lintegral_sq measure_closedBall_lt_top.ne hf_on
    have hvol : volume (closedBall y t) = ENNReal.ofReal (t ^ d) * volume (ball (0 : E) 1) :=
      Measure.addHaar_closedBall volume y ht.le
    calc
      ENNReal.ofReal ((Ck * (t ^ (d + 1))⁻¹) ^ 2) *
          ENNReal.ofReal ((∫ w : E in closedBall y t, |f w - f y|) ^ 2)
        ≤ ENNReal.ofReal ((Ck * (t ^ (d + 1))⁻¹) ^ 2) *
            (volume (closedBall y t) *
              ∫⁻ w : E in closedBall y t, ENNReal.ofReal ((|f w - f y|) ^ 2)) :=
          mul_le_mul_right hcs _
      _ = ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
            (ENNReal.ofReal ((t ^ (d + 2))⁻¹) *
              ∫⁻ w : E in closedBall y t, ENNReal.ofReal ((f w - f y) ^ 2)) := by
          simp_rw [sq_abs]
          rw [hvol, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
          have halg : (Ck * (t ^ (d + 1))⁻¹) ^ 2 * t ^ d = Ck ^ 2 * (t ^ (d + 2))⁻¹ := by
            have hne : t ≠ 0 := ht.ne'
            rw [mul_pow, inv_pow, ← pow_mul]
            field_simp [hne]; ring
          rw [halg, ENNReal.ofReal_mul (sq_nonneg Ck), mul_right_comm (ENNReal.ofReal (Ck ^ 2)),
            mul_assoc]
      _ = ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
            ∫⁻ w : E, (closedBall y t).indicator
              (fun w ↦ ENNReal.ofReal ((t ^ (d + 2))⁻¹) * ENNReal.ofReal ((f w - f y) ^ 2)) w := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_closedBall]
  let f₀ : E → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable f).measurable_mk
  have hf₀_ae : (f : E → ℝ) =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
  let G : ℝ → E × E → ℝ≥0∞ := fun t p ↦
    if ‖p.2 - p.1‖ ≤ t then
      ENNReal.ofReal ((t ^ (d + 2))⁻¹) * ENNReal.ofReal ((f₀ p.2 - f₀ p.1) ^ 2)
    else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {q : ℝ × (E × E) | ‖q.2.2 - q.2.1‖ ≤ q.1} :=
      isClosed_le (continuous_norm.comp ((continuous_snd.comp continuous_snd).sub
        (continuous_fst.comp continuous_snd))) continuous_fst |>.measurableSet
    have hval : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal ((q.1 ^ (d + 2))⁻¹) * ENNReal.ofReal ((f₀ q.2.2 - f₀ q.2.1) ^ 2)) :=
      ((measurable_fst.pow_const (d + 2)).inv.ennreal_ofReal).mul
        ((((hf₀_meas.comp (measurable_snd.comp measurable_snd)).sub
          (hf₀_meas.comp (measurable_fst.comp measurable_snd))).pow_const 2).ennreal_ofReal)
    exact Measurable.ite hset hval measurable_const
  have hstep1 :
      ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : E,
          ENNReal.ofReal
            (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) (WithLp.toLp 2 (t, y))‖ ^ 2)
        ≤ ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
            ∫⁻ t : ℝ in Ioi 0, ∫⁻ p : E × E, G t p ∂((volume : Measure E).prod volume) := by
    rw [← lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have hinner : ∫⁻ y : E,
          ENNReal.ofReal
            (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) (WithLp.toLp 2 (t, y))‖ ^ 2)
        ≤ ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
            ∫⁻ y : E, ∫⁻ w : E, G t (y, w) := by
      rw [← lintegral_const_mul' _ _
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)]
      refine (lintegral_mono (hpt t ht)).trans_eq ?_
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with y hy
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hf₀_ae] with w hw
      by_cases hball : w ∈ closedBall y t
      · have hdist : ‖w - y‖ ≤ t := by simpa [mem_closedBall, dist_eq_norm] using hball
        simp [G, indicator_of_mem hball, hdist, hy, hw]
      · have hdist : ¬ ‖w - y‖ ≤ t := by simpa [mem_closedBall, dist_eq_norm] using hball
        simp [G, indicator_of_notMem hball, hdist]
    refine hinner.trans_eq ?_
    congr 1
    exact (lintegral_prod (G t)
      (hG_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  refine hstep1.trans ?_
  rw [lintegral_lintegral_swap hG_meas.aemeasurable]
  have hinner_t : ∀ p : E × E,
      ∫⁻ t : ℝ in Ioi 0, G t p ≤
        ENNReal.ofReal (((d : ℝ) + 1)⁻¹) *
          ENNReal.ofReal ((f₀ p.1 - f₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + 1)) := by
    intro ⟨y, w⟩
    by_cases hwy : w = y
    · subst hwy
      have hzero : ∀ t : ℝ, G t (w, w) = 0 := fun t ↦ by simp [G]
      simp [hzero]
    · have hr : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hwy)
      have hite : ∀ t ∈ Ioi (0 : ℝ), G t (y, w) =
          (Ici ‖w - y‖).indicator (fun t ↦ ENNReal.ofReal ((t ^ (d + 2))⁻¹)) t *
            ENNReal.ofReal ((f₀ w - f₀ y) ^ 2) := fun t _ ↦ by
        by_cases hle : ‖w - y‖ ≤ t
        · simp [G, hle]
        · simp [G, hle]
      rw [setLIntegral_congr_fun measurableSet_Ioi hite,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.2 (Ici_subset_Ioi.2 hr)]
      have hIci : ∫⁻ t : ℝ in Ici ‖w - y‖, ENNReal.ofReal ((t ^ (d + 2))⁻¹) =
          ∫⁻ t : ℝ in Ioi ‖w - y‖, ENNReal.ofReal ((t ^ (d + 2))⁻¹) :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
      rw [hIci]
      refine (mul_le_mul_left (lintegral_Ioi_inv_pow_add_two_le d hr) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hnorm : ‖w - y‖ = ‖y - w‖ := norm_sub_rev w y
      have hrpow : ‖y - w‖ ^ ((d : ℝ) + 1) = ‖y - w‖ ^ (d + 1) := by
        rw [← Real.rpow_natCast]; push_cast; rfl
      rw [hnorm, hrpow, mul_inv, div_eq_mul_inv]
      ring
  calc
    ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
        ∫⁻ p : E × E, (∫⁻ t : ℝ in Ioi 0, G t p) ∂((volume : Measure E).prod volume)
      ≤ ENNReal.ofReal (Ck ^ 2) * volume (ball (0 : E) 1) *
          ∫⁻ p : E × E, ENNReal.ofReal (((d : ℝ) + 1)⁻¹) *
            ENNReal.ofReal ((f₀ p.1 - f₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + 1))
              ∂((volume : Measure E).prod volume) :=
        mul_le_mul_right (lintegral_mono hinner_t) _
    _ = ENNReal.ofReal (halfSpaceCoreGradConst E) *
          ∫⁻ p : E × E, ENNReal.ofReal ((f₀ p.1 - f₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + 1))
            ∂((volume : Measure E).prod volume) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
          ← ENNReal.ofReal_mul (sq_nonneg Ck), ← ENNReal.ofReal_mul (by positivity)]
        rfl
    _ = ENNReal.ofReal (halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (f : E → ℝ) := by
        congr 1
        rw [flatSlobodeckijEnergy_congr_ae hf₀_ae, flatSlobodeckijEnergy_def]
        have hm_e : Measurable (fun p : E × E ↦
            ENNReal.ofReal ((f₀ p.1 - f₀ p.2) ^ 2 / ‖p.1 - p.2‖ ^ ((d : ℝ) + 1))) :=
          ((((hf₀_meas.comp measurable_fst).sub (hf₀_meas.comp measurable_snd)).pow_const 2).div
            ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const
              _)).ennreal_ofReal
        exact lintegral_prod _ hm_e.aemeasurable

private theorem lintegral_gradient_halfSpaceMollifierRaw_sq_le (f : Lp ℝ 2 (volume : Measure E)) :
    ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
        ENNReal.ofReal (‖∇ (halfSpaceMollifierRaw (f : E → ℝ)) x‖ ^ 2) ≤
      ENNReal.ofReal (2 * stdTimeBumpDerivBound ^ 2 * halfSpaceValConst E) *
          ENNReal.ofReal (‖f‖ ^ 2) +
        ENNReal.ofReal (2 * halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (f : E → ℝ) := by
  let Mχ := stdTimeBumpDerivBound
  have hMχ : 0 ≤ Mχ := stdTimeBumpDerivBound_nonneg
  have hpt : ∀ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
      ENNReal.ofReal (‖∇ (halfSpaceMollifierRaw (f : E → ℝ)) x‖ ^ 2) ≤
        ENNReal.ofReal (2 * Mχ ^ 2) *
          (Ioc (0 : ℝ) 1).indicator
            (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst +
        ENNReal.ofReal 2 *
          ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2) := by
    intro x hx
    rw [norm_gradient_eq_norm_fderiv]
    have hχ_fd : HasFDerivAt (fun p : WithLp 2 (ℝ × E) ↦ stdTimeBump p.fst)
        (deriv (fun r : ℝ ↦ stdTimeBump r) x.fst • WithLp.fstL 2 ℝ ℝ E) x :=
      ((stdTimeBump.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
        x.fst).hasDerivAt.comp_hasFDerivAt x (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt
    have hcore_fd : HasFDerivAt (halfSpaceMollifierCore (f : E → ℝ))
        (fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x) x :=
      ((contDiffOn_one_halfSpaceMollifierCore f).differentiableOn one_ne_zero x hx).differentiableAt
        ((normalHalfSpace 0).isOpen.mem_nhds hx) |>.hasFDerivAt
    have hprod := hχ_fd.mul hcore_fd
    have hnorm_le : ‖fderiv ℝ (halfSpaceMollifierRaw (f : E → ℝ)) x‖ ≤
        |deriv (fun r : ℝ ↦ stdTimeBump r) x.fst| * |halfSpaceMollifierCore (f : E → ℝ) x| +
          |stdTimeBump x.fst| * ‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ := by
      rw [show halfSpaceMollifierRaw (f : E → ℝ) =
        (fun p ↦ stdTimeBump p.fst) * halfSpaceMollifierCore (f : E → ℝ) from
          funext fun p ↦ halfSpaceMollifierRaw_apply _ p, hprod.fderiv]
      calc
        ‖stdTimeBump x.fst • fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x +
            halfSpaceMollifierCore (f : E → ℝ) x •
              (deriv (fun r : ℝ ↦ stdTimeBump r) x.fst • WithLp.fstL 2 ℝ ℝ E)‖
          ≤ ‖stdTimeBump x.fst • fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ +
              ‖halfSpaceMollifierCore (f : E → ℝ) x •
                (deriv (fun r : ℝ ↦ stdTimeBump r) x.fst • WithLp.fstL 2 ℝ ℝ E)‖ :=
            norm_add_le _ _
        _ ≤ |stdTimeBump x.fst| * ‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ +
              |halfSpaceMollifierCore (f : E → ℝ) x| *
                (|deriv (fun r : ℝ ↦ stdTimeBump r) x.fst| * 1) := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_eq_abs]
            gcongr; exact WithLp.norm_fstL_le_one 2 ℝ ℝ E
        _ = _ := by ring
    have hsq_le : ‖fderiv ℝ (halfSpaceMollifierRaw (f : E → ℝ)) x‖ ^ 2 ≤
        2 * (|deriv (fun r : ℝ ↦ stdTimeBump r) x.fst| ^ 2 *
          (halfSpaceMollifierCore (f : E → ℝ) x) ^ 2) +
        2 * (|stdTimeBump x.fst| ^ 2 *
          ‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have h2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
        nlinarith [sq_nonneg (a - b)]
      refine h1.trans ((h2 _ _).trans_eq ?_)
      simp only [mul_pow, sq_abs]
    have hterm2 : |stdTimeBump x.fst| ^ 2 ≤ 1 := by
      rw [sq_abs]; nlinarith [stdTimeBump.nonneg (x := x.fst), stdTimeBump.le_one (x := x.fst)]
    have hterm1 : ENNReal.ofReal
        (2 * (|deriv (fun r : ℝ ↦ stdTimeBump r) x.fst| ^ 2 *
          (halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) ≤
        ENNReal.ofReal (2 * Mχ ^ 2) *
          (Ioc (0 : ℝ) 1).indicator
            (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst := by
      have hx0 : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
      by_cases ht1 : x.fst ≤ 1
      · rw [indicator_of_mem (show x.fst ∈ Ioc (0 : ℝ) 1 from ⟨hx0, ht1⟩),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd := pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_stdTimeBump_le x.fst) 2
        nlinarith [sq_nonneg (halfSpaceMollifierCore (f : E → ℝ) x)]
      · rw [indicator_of_notMem (show x.fst ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2), mul_zero,
          deriv_stdTimeBump_eq_zero_of_one_lt (lt_of_not_ge ht1)]
        simp
    refine (ENNReal.ofReal_le_ofReal hsq_le).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add hterm1 ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖]
  have hm_core_ind : AEMeasurable
      (fun x : WithLp 2 (ℝ × E) ↦ (Ioc (0 : ℝ) 1).indicator
        (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have hm_core : AEMeasurable
        (fun x : WithLp 2 (ℝ × E) ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2))
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
      (((contDiffOn_one_halfSpaceMollifierCore f).continuousOn.aestronglyMeasurable
        (normalHalfSpace 0).isOpen.measurableSet).aemeasurable.pow_const 2).ennreal_ofReal
    have heq : (fun x : WithLp 2 (ℝ × E) ↦ (Ioc (0 : ℝ) 1).indicator
        (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst) =
        ((WithLp.fstL 2 ℝ ℝ E) ⁻¹' Ioc (0 : ℝ) 1).indicator
          (fun x ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) := by
      ext x; by_cases hx : x.fst ∈ Ioc (0 : ℝ) 1 <;> simp [hx]
    rw [heq]
    exact hm_core.indicator (measurableSet_Ioc.preimage (WithLp.fstL 2 ℝ ℝ E).continuous.measurable)
  have h1_int : ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
      (Ioc (0 : ℝ) 1).indicator
        (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst ≤
      ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_normalHalfSpace_eq_lintegral_Ioi hm_core_ind]
    calc
      ∫⁻ t : ℝ in Ioi 0, ∫⁻ y : E,
          (Ioc (0 : ℝ) 1).indicator
            (fun _ ↦ ENNReal.ofReal
              ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (t, y))) ^ 2)) t
        ≤ ∫⁻ t : ℝ in Ioi 0,
            (Ioc (0 : ℝ) 1).indicator (fun _ ↦
              ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2)) t := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun t ht ↦ ?_)
          have ht0 : 0 < t := ht
          by_cases ht1 : t ≤ 1
          · simp only [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
            exact lintegral_halfSpaceMollifierCore_slice_sq_le f ht0
          · simp [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2)]
      _ = ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.2 Ioc_subset_Ioi_self, setLIntegral_const, Real.volume_Ioc, sub_zero,
            ENNReal.ofReal_one, mul_one]
  calc
    ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
        ENNReal.ofReal (‖∇ (halfSpaceMollifierRaw (f : E → ℝ)) x‖ ^ 2)
      ≤ ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
          (ENNReal.ofReal (2 * Mχ ^ 2) *
            (Ioc (0 : ℝ) 1).indicator
              (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst +
          ENNReal.ofReal 2 *
            ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2)) :=
        setLIntegral_mono_ae' (normalHalfSpace 0).isOpen.measurableSet
          (Filter.Eventually.of_forall hpt)
    _ = ENNReal.ofReal (2 * Mχ ^ 2) *
          (∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
            (Ioc (0 : ℝ) 1).indicator
              (fun _ ↦ ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) x) ^ 2)) x.fst) +
        ENNReal.ofReal 2 *
          (∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
            ENNReal.ofReal (‖fderiv ℝ (halfSpaceMollifierCore (f : E → ℝ)) x‖ ^ 2)) := by
        rw [lintegral_add_left' (hm_core_ind.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * Mχ ^ 2) *
          (ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2)) +
        ENNReal.ofReal 2 *
          (ENNReal.ofReal (halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (f : E → ℝ)) :=
        add_le_add (mul_le_mul_right h1_int _)
          (mul_le_mul_right (lintegral_fderiv_halfSpaceMollifierCore_sq_le f) _)
    _ = ENNReal.ofReal (2 * Mχ ^ 2 * halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) +
        ENNReal.ofReal (2 * halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (f : E → ℝ) := by
        rw [← mul_assoc, ← mul_assoc]
        congr 1
        · rw [← ENNReal.ofReal_mul (by positivity)]
        · rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### The bundled linear half-space extension operator -/

private theorem exists_halfSpaceExtension (f : flatHHalfSubmodule E) :
    ∃ u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2,
      W1p.value u =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        halfSpaceMollifierRaw ((f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) ∧
      W1p.gradient u =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        ∇ (halfSpaceMollifierRaw ((f : Lp ℝ 2 (volume : Measure E)) : E → ℝ)) := by
  let g : Lp ℝ 2 (volume : Measure E) := f.1
  have hfin_val : ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
      ENNReal.ofReal (‖halfSpaceMollifierRaw (g : E → ℝ) x‖ ^ 2) < ⊤ := by
    have hle := lintegral_halfSpaceMollifierRaw_sq_le g
    simp only [Real.norm_eq_abs, sq_abs]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hfin_grad : ∫⁻ x : WithLp 2 (ℝ × E) in normalHalfSpace (E := E) 0,
      ENNReal.ofReal (‖∇ (halfSpaceMollifierRaw (g : E → ℝ)) x‖ ^ 2) < ⊤ := by
    have hle := lintegral_gradient_halfSpaceMollifierRaw_sq_le g
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_top_iff_ne_top.2 ((mem_flatHHalfSubmodule_iff E).1 f.2))⟩)
  have hv : MemLp (halfSpaceMollifierRaw (g : E → ℝ)) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    memLp_two_of_lintegral_ofReal_norm_sq_lt_top
      ((continuousOn_halfSpaceMollifierRaw g).aestronglyMeasurable
        (normalHalfSpace 0).isOpen.measurableSet) hfin_val
  have hgrad_cont : ContinuousOn (∇ (halfSpaceMollifierRaw (g : E → ℝ)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.continuous.comp_continuousOn
      ((contDiffOn_one_halfSpaceMollifierRaw g).continuousOn_fderiv_of_isOpen
        (normalHalfSpace 0).isOpen le_rfl)
  have hg : MemLp (∇ (halfSpaceMollifierRaw (g : E → ℝ))) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    memLp_two_of_lintegral_ofReal_norm_sq_lt_top
      (hgrad_cont.aestronglyMeasurable (normalHalfSpace 0).isOpen.measurableSet) hfin_grad
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (contDiffOn_one_halfSpaceMollifierRaw g) hv hg

/-- Linear half-space extension `H^{1/2}(E) → H^1(ℝ_+ × E)`. -/
def halfSpaceExtension :
    flatHHalfSubmodule E →ₗ[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2 where
  toFun f := (exists_halfSpaceExtension f).choose
  map_add' f g := by
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [(exists_halfSpaceExtension (f + g)).choose_spec.1,
      W1p.value_add_ae (exists_halfSpaceExtension f).choose
        (exists_halfSpaceExtension g).choose,
      (exists_halfSpaceExtension f).choose_spec.1,
      (exists_halfSpaceExtension g).choose_spec.1] with x hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    exact halfSpaceMollifierRaw_add f.1 g.1 x
  map_smul' c f := by
    apply W1p.ext_value
    apply Lp.ext
    simp only [RingHom.id_apply]
    filter_upwards [(exists_halfSpaceExtension (c • f)).choose_spec.1,
      W1p.value_smul_ae c (exists_halfSpaceExtension f).choose,
      (exists_halfSpaceExtension f).choose_spec.1] with x hcf hsmul hf
    rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]
    exact halfSpaceMollifierRaw_smul c f.1 x

/-- Almost everywhere on `normalHalfSpace 0`, the value of `halfSpaceExtension f` equals the
explicit `C¹` mollifier `halfSpaceMollifierRaw f`. -/
theorem value_halfSpaceExtension_ae (f : flatHHalfSubmodule E) :
    W1p.value (halfSpaceExtension f) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      halfSpaceMollifierRaw ((f : Lp ℝ 2 (volume : Measure E)) : E → ℝ) :=
  (exists_halfSpaceExtension f).choose_spec.1

/-- Quantitative `H^1` norm bound for `TauCeti.halfSpaceExtension`. -/
theorem norm_halfSpaceExtension_sq_le (f : flatHHalfSubmodule E) :
    ‖halfSpaceExtension f‖ ^ 2 ≤
      halfSpaceExtensionConst E *
        (‖(f : Lp ℝ 2 (volume : Measure E))‖ ^ 2 +
          (flatSlobodeckijEnergy ((f : Lp ℝ 2 (volume : Measure E)) : E → ℝ)).toReal) := by
  let u := halfSpaceExtension f
  let g : Lp ℝ 2 (volume : Measure E) := f.1
  have hval_ae : W1p.value u =ᵐ[
      volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      halfSpaceMollifierRaw (g : E → ℝ) := value_halfSpaceExtension_ae f
  have hgrad_ae : W1p.gradient u =ᵐ[
      volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      ∇ (halfSpaceMollifierRaw (g : E → ℝ)) := (exists_halfSpaceExtension f).choose_spec.2
  have hval_le : ENNReal.ofReal (‖W1p.value u‖ ^ 2) ≤
      ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖g‖ ^ 2) := by
    rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq (W1p.value u)]
    refine (lintegral_congr_ae ?_).le.trans (lintegral_halfSpaceMollifierRaw_sq_le g)
    filter_upwards [hval_ae] with x hx
    rw [Real.norm_eq_abs, sq_abs, hx]
  have hgrad_le : ENNReal.ofReal (‖W1p.gradient u‖ ^ 2) ≤
      ENNReal.ofReal (2 * stdTimeBumpDerivBound ^ 2 * halfSpaceValConst E) *
          ENNReal.ofReal (‖g‖ ^ 2) +
        ENNReal.ofReal (2 * halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (g : E → ℝ) := by
    rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq (W1p.gradient u)]
    refine (lintegral_congr_ae ?_).le.trans (lintegral_gradient_halfSpaceMollifierRaw_sq_le g)
    filter_upwards [hgrad_ae] with x hx
    rw [hx]
  have hsum_enn : ENNReal.ofReal (‖u‖ ^ 2) ≤
      ENNReal.ofReal (halfSpaceExtensionConst E *
        (‖g‖ ^ 2 + (flatSlobodeckijEnergy (g : E → ℝ)).toReal)) := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    calc
      ENNReal.ofReal (‖W1p.value u‖ ^ 2) + ENNReal.ofReal (‖W1p.gradient u‖ ^ 2)
        ≤ ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖g‖ ^ 2) +
          (ENNReal.ofReal (2 * stdTimeBumpDerivBound ^ 2 * halfSpaceValConst E) *
              ENNReal.ofReal (‖g‖ ^ 2) +
            ENNReal.ofReal (2 * halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (g : E → ℝ)) :=
          add_le_add hval_le hgrad_le
      _ = ENNReal.ofReal ((1 + 2 * stdTimeBumpDerivBound ^ 2) * halfSpaceValConst E) *
            ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal (2 * halfSpaceCoreGradConst E) * flatSlobodeckijEnergy (g : E → ℝ) := by
          rw [← add_assoc, ← add_mul, ← ENNReal.ofReal_add (halfSpaceValConst_pos (E := E)).le
            (by have := halfSpaceValConst_pos (E := E); positivity)]
          have halg : halfSpaceValConst E +
              2 * stdTimeBumpDerivBound ^ 2 * halfSpaceValConst E =
              (1 + 2 * stdTimeBumpDerivBound ^ 2) * halfSpaceValConst E := by ring
          rw [halg]
      _ ≤ ENNReal.ofReal (halfSpaceExtensionConst E) * ENNReal.ofReal (‖g‖ ^ 2) +
          ENNReal.ofReal (halfSpaceExtensionConst E) * flatSlobodeckijEnergy (g : E → ℝ) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = ENNReal.ofReal (halfSpaceExtensionConst E *
            (‖g‖ ^ 2 + (flatSlobodeckijEnergy (g : E → ℝ)).toReal)) := by
          have hfin : flatSlobodeckijEnergy (g : E → ℝ) =
              ENNReal.ofReal (flatSlobodeckijEnergy (g : E → ℝ)).toReal :=
            (ENNReal.ofReal_toReal ((mem_flatHHalfSubmodule_iff E).1 f.2)).symm
          rw [← mul_add]
          conv_lhs => rw [hfin]
          rw [← ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (halfSpaceExtensionConst_pos (E := E)).le]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (halfSpaceExtensionConst_pos (E := E)).le
    (add_nonneg (sq_nonneg _) ENNReal.toReal_nonneg))).1 hsum_enn

/-! ### Normal translation continuity in `H^1(ℝ_+ × E)` and slice convergence in `L²(E)` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Shifting by `(ε, 0)` with `ε > 0` maps `normalHalfSpace 0` into itself. -/
theorem mapsTo_add_normalShift {ε : ℝ} (hε : 0 < ε) :
    MapsTo (· + WithLp.toLp 2 (ε, (0 : E)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  intro x hx
  have hx' : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
  refine (mem_normalHalfSpace 0 _).2 ?_
  simpa [WithLp.ofLp_add] using add_pos hx' hε

private theorem tendsto_Lp_translate_normalHalfSpace {F : Type*} [NormedAddCommGroup F]
    (g : Lp F 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    Tendsto
      (fun ε : ℝ ↦
        (eLpNorm (fun x : WithLp 2 (ℝ × E) ↦ g (x + WithLp.toLp 2 (ε, (0 : E))) - g x) 2
          (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let S : Set (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let gExt : WithLp 2 (ℝ × E) → F := S.indicator (g : WithLp 2 (ℝ × E) → F)
  have hgExt : MemLp gExt 2 (volume : Measure (WithLp 2 (ℝ × E))) :=
    (memLp_indicator_iff_restrict (normalHalfSpace 0).isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp g)
  have hshift_tend : Tendsto (fun ε : ℝ ↦ WithLp.toLp 2 (ε, (0 : E))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦ WithLp.toLp 2 (ε, (0 : E))) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have h0 : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := rfl
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htend_ext :=
    (hgExt.tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp hshift_tend
  have htend_real : Tendsto
      (fun ε : ℝ ↦ (eLpNorm (fun x : WithLp 2 (ℝ × E) ↦
        gExt (x + WithLp.toLp 2 (ε, (0 : E))) - gExt x) 2 volume).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_ext
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ htend_real
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hae_eq : (fun x : WithLp 2 (ℝ × E) ↦ g (x + WithLp.toLp 2 (ε, (0 : E))) - g x)
      =ᵐ[volume.restrict S]
      (fun x : WithLp 2 (ℝ × E) ↦ gExt (x + WithLp.toLp 2 (ε, (0 : E))) - gExt x) := by
    filter_upwards [ae_restrict_mem (normalHalfSpace 0).isOpen.measurableSet] with x hx
    have hx' : x + WithLp.toLp 2 (ε, (0 : E)) ∈ S := mapsTo_add_normalShift hε hx
    simp [gExt, indicator_of_mem hx, indicator_of_mem hx']
  have hle : eLpNorm (fun x : WithLp 2 (ℝ × E) ↦ g (x + WithLp.toLp 2 (ε, (0 : E))) - g x) 2
        (volume.restrict S) ≤
      eLpNorm (fun x : WithLp 2 (ℝ × E) ↦ gExt (x + WithLp.toLp 2 (ε, (0 : E))) - gExt x) 2
        volume := by
    rw [eLpNorm_congr_ae hae_eq]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfin : eLpNorm (fun x : WithLp 2 (ℝ × E) ↦
      gExt (x + WithLp.toLp 2 (ε, (0 : E))) - gExt x) 2 volume ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hgExt.eLpNorm_lt_top.ne) ?_
    exact eLpNorm_comp_add_sub_le_two_mul hgExt.aestronglyMeasurable one_le_two _
  exact ENNReal.toReal_mono hfin hle

private theorem tendsto_value_translate_halfSpace
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    Tendsto
      (fun ε : ℝ ↦ W1p.value (if hε : 0 < ε then
        W1p.translate (mapsTo_add_normalShift hε) u else u))
      (𝓝[>] (0 : ℝ)) (𝓝 (W1p.value u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_Lp_translate_normalHalfSpace (W1p.value u)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [hε, ↓reduceDIte, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (W1p.value (W1p.translate (mapsTo_add_normalShift hε) u))
      (W1p.value u),
    W1p.value_translate_ae (mapsTo_add_normalShift hε) u] with x hsub htr
  rw [hsub, Pi.sub_apply, htr]

private theorem tendsto_gradient_translate_halfSpace
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    Tendsto
      (fun ε : ℝ ↦ W1p.gradient (if hε : 0 < ε then
        W1p.translate (mapsTo_add_normalShift hε) u else u))
      (𝓝[>] (0 : ℝ)) (𝓝 (W1p.gradient u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_Lp_translate_normalHalfSpace (W1p.gradient u)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [hε, ↓reduceDIte, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.translate (mapsTo_add_normalShift hε) u))
      (W1p.gradient u),
    W1p.gradient_translate_ae (mapsTo_add_normalShift hε) u] with x hsub htr
  rw [hsub, Pi.sub_apply, htr]

/-- Vertical translation `u(· + (ε, 0))` converges to `u` in `H^1(ℝ_+ × E)` as `ε → 0⁺`. -/
theorem tendsto_translate_halfSpace_nhdsWithin
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace 0) 2) :
    Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then W1p.translate (mapsTo_add_normalShift hε) u else u)
      (𝓝[>] (0 : ℝ)) (𝓝 u) :=
  W1p.tendsto_iff_value_gradient.2
    ⟨tendsto_value_translate_halfSpace u, tendsto_gradient_translate_halfSpace u⟩

/-- Every horizontal slice `y ↦ halfSpaceMollifierRaw f (ε, y)` lies in `L²(E)`. -/
theorem memLp_halfSpaceMollifierRaw_slice (f : Lp ℝ 2 (volume : Measure E)) (ε : ℝ) :
    MemLp (fun y : E ↦ halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (ε, y))) 2
      (volume : Measure E) := by
  by_cases hε : 0 < ε
  · have hcont : Continuous
        (fun y : E ↦ halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (ε, y))) := by
      have hmap : Continuous (fun y : E ↦ WithLp.toLp 2 (ε, y)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_const.prodMk continuous_id)
      exact (continuousOn_halfSpaceMollifierRaw f).comp_continuous hmap fun y ↦ by
        simpa [mem_normalHalfSpace] using hε
    refine memLp_two_of_lintegral_ofReal_norm_sq_lt_top hcont.aestronglyMeasurable ?_
    have hle : ∫⁻ y : E,
        ENNReal.ofReal (‖halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (ε, y))‖ ^ 2) ≤
        ENNReal.ofReal (halfSpaceValConst E) * ENNReal.ofReal (‖f‖ ^ 2) := by
      refine (lintegral_mono fun y ↦ ?_).trans (lintegral_halfSpaceMollifierCore_slice_sq_le f hε)
      simp only [Real.norm_eq_abs, sq_abs, halfSpaceMollifierRaw_apply, WithLp.toLp_fst, mul_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      have hχ : (stdTimeBump ε) ^ 2 ≤ 1 := by
        nlinarith [stdTimeBump.nonneg (x := ε), stdTimeBump.le_one (x := ε)]
      simpa using mul_le_mul_of_nonneg_right hχ (sq_nonneg _)
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · have hzero : (fun y : E ↦ halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (ε, y))) = 0 := by
      ext y
      rw [halfSpaceMollifierRaw_apply,
        halfSpaceMollifierCore_eq_zero_of_not_pos _ (by simpa using hε),
        mul_zero, Pi.zero_apply]
    rw [hzero]; exact MemLp.zero

private theorem lintegral_halfSpaceMollifierCore_slice_sub_sq_le
    (f : Lp ℝ 2 (volume : Measure E)) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ y : E,
        ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) - f y) ^ 2) ≤
      volume (closedBall (0 : E) 1) * ENNReal.ofReal (stdSpatialMollifierBound E ^ 2) *
        ∫⁻ z : E in closedBall (0 : E) 1,
          (eLpNorm (fun y : E ↦ f (y + -(ε • z)) - f y) 2 (volume : Measure E)) ^ (2 : ℝ) := by
  let B₁ : Set E := closedBall (0 : E) 1
  let Mρ := stdSpatialMollifierBound E
  have hMρ : 0 ≤ Mρ := (stdSpatialMollifierBound_pos (E := E)).le
  have hpt : ∀ y : E,
      ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) - f y) ^ 2) ≤
        volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y + -(ε • z)) - f y) ^ 2) := by
    intro y
    have hch : halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) =
        ∫ z : E, stdSpatialMollifier E z * f (y - ε • z) := by
      rw [halfSpaceMollifierCore_apply]
      exact integral_stdSpatialKernel_mul_eq (f : E → ℝ) (by simpa using hε)
    have hint1 : Integrable (fun z : E ↦ stdSpatialMollifier E z * f (y - ε • z))
        (volume : Measure E) := by
      have hf_comp := memLp_comp_sub_smul f y hε
      have hf_on := integrableOn_closedBall_of_memLp hf_comp 0 1
      have hdom : Integrable (B₁.indicator (fun z : E ↦ Mρ * |f (y - ε • z)|)) volume :=
        (IntegrableOn.integrable_indicator (hf_on.norm.const_mul Mρ)
          measurableSet_closedBall).congr
          (Filter.Eventually.of_forall fun z ↦ by simp [B₁, Real.norm_eq_abs])
      refine hdom.mono'
        (((stdSpatialMollifier_contDiff (E := E)).continuous.aestronglyMeasurable).mul
          hf_comp.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B₁
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_stdSpatialMollifier_le z) (abs_nonneg _)
      · rw [stdSpatialMollifier_eq_zero_of_notMem_closedBall hz, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) z
    have hint2 : Integrable (fun z : E ↦ stdSpatialMollifier E z * f y) (volume : Measure E) :=
      (stdSpatialMollifier_integrable (E := E)).mul_const (f y)
    have hdiff : halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) - f y =
        ∫ z : E in B₁, stdSpatialMollifier E z * (f (y + -(ε • z)) - f y) := by
      have h1 : halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) - f y =
          ∫ z : E, (stdSpatialMollifier E z * f (y - ε • z) - stdSpatialMollifier E z * f y) := by
        conv_lhs =>
          rw [hch, ← one_mul (f y), ← stdSpatialMollifier_integral_eq_one (E := E),
            ← integral_mul_const, ← integral_sub hint1 hint2]
      rw [h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        simp [stdSpatialMollifier_eq_zero_of_notMem_closedBall hz]]
      refine setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
      rw [sub_eq_add_neg y (ε • z), mul_sub]
    have hint_diff : IntegrableOn (fun z : E ↦ stdSpatialMollifier E z * (f (y + -(ε • z)) - f y))
        B₁ volume := by
      have hsub_int := (hint1.sub hint2).integrableOn (s := B₁)
      refine hsub_int.congr_fun (fun z _ ↦ ?_) measurableSet_closedBall
      dsimp only [Pi.sub_apply]
      rw [sub_eq_add_neg y (ε • z), mul_sub]
    rw [hdiff]
    calc
      ENNReal.ofReal ((∫ z : E in B₁, stdSpatialMollifier E z * (f (y + -(ε • z)) - f y)) ^ 2)
        ≤ volume B₁ * ∫⁻ z : E in B₁,
            ENNReal.ofReal ((stdSpatialMollifier E z * (f (y + -(ε • z)) - f y)) ^ 2) :=
          sq_integral_le_measure_mul_lintegral_sq measure_closedBall_lt_top.ne hint_diff
      _ ≤ volume B₁ * ∫⁻ z : E in B₁,
            ENNReal.ofReal (Mρ ^ 2) * ENNReal.ofReal ((f (y + -(ε • z)) - f y) ^ 2) := by
          gcongr with z
          rw [← ENNReal.ofReal_mul (sq_nonneg Mρ), mul_pow]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          rw [← sq_abs (stdSpatialMollifier E z)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_stdSpatialMollifier_le z) 2
      _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
            ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y + -(ε • z)) - f y) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have hmeas_F : AEMeasurable
      (fun p : E × E ↦ ENNReal.ofReal ((f (p.1 + -(ε • p.2)) - f p.1) ^ 2))
      ((volume : Measure E).prod ((volume : Measure E).restrict B₁)) := by
    have h1 : AEMeasurable (fun p : E × E ↦ f (p.1 + (-ε) • p.2))
        ((volume : Measure E).prod ((volume : Measure E).restrict B₁)) :=
      (Lp.aestronglyMeasurable f).aemeasurable.comp_fst.comp_quasiMeasurePreserving
        (measurePreserving_prod_shear_left (-ε) B₁).quasiMeasurePreserving
    have h2 : AEMeasurable (fun p : E × E ↦ f p.1)
        ((volume : Measure E).prod ((volume : Measure E).restrict B₁)) :=
      (Lp.aestronglyMeasurable f).aemeasurable.comp_fst
    have heq : (fun p : E × E ↦ ENNReal.ofReal ((f (p.1 + -(ε • p.2)) - f p.1) ^ 2)) =
        fun p : E × E ↦ ENNReal.ofReal ((f (p.1 + (-ε) • p.2) - f p.1) ^ 2) := by
      ext p; simp [neg_smul]
    rw [heq]; exact ((h1.sub h2).pow_const 2).ennreal_ofReal
  calc
    ∫⁻ y : E,
        ENNReal.ofReal ((halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)) - f y) ^ 2)
      ≤ ∫⁻ y : E, volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ENNReal.ofReal ((f (y + -(ε • z)) - f y) ^ 2) :=
        lintegral_mono hpt
    _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁, ∫⁻ y : E, ENNReal.ofReal ((f (y + -(ε • z)) - f y) ^ 2) := by
        rw [lintegral_const_mul' _ _
            (ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top),
          lintegral_lintegral_swap hmeas_F]
    _ = volume B₁ * ENNReal.ofReal (Mρ ^ 2) *
          ∫⁻ z : E in B₁,
            (eLpNorm (fun y : E ↦ f (y + -(ε • z)) - f y) 2 (volume : Measure E)) ^ (2 : ℝ) := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_closedBall fun z _ ↦ ?_
        have hm_z : AEStronglyMeasurable (fun y : E ↦ f (y + -(ε • z)) - f y)
            (volume : Measure E) :=
          ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
            (measurePreserving_add_right volume (-(ε • z))).quasiMeasurePreserving).sub
            (Lp.aestronglyMeasurable f)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top hm_z]
        simp only [ENNReal.toReal_ofNat]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
          sq_abs]

/-- Horizontal slices `y ↦ halfSpaceMollifierRaw f (ε, y)` converge to `f` in `L²(E)` as
`ε → 0⁺`. -/
theorem tendsto_halfSpaceMollifierRaw_slice_Lp (f : Lp ℝ 2 (volume : Measure E)) :
    Tendsto
      (fun ε : ℝ ↦ (memLp_halfSpaceMollifierRaw_slice f ε).toLp
        (fun y : E ↦ halfSpaceMollifierRaw (f : E → ℝ) (WithLp.toLp 2 (ε, y))))
      (𝓝[>] (0 : ℝ)) (𝓝 f) := by
  let B₁ : Set E := closedBall (0 : E) 1
  have hcore_mem : ∀ ε : ℝ, 0 < ε →
      MemLp (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y))) 2
        (volume : Measure E) := by
    intro ε hε
    have hcont : Continuous
        (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y))) := by
      have hmap : Continuous (fun y : E ↦ WithLp.toLp 2 (ε, y)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_const.prodMk continuous_id)
      exact (contDiffOn_one_halfSpaceMollifierCore f).continuousOn.comp_continuous hmap fun y ↦ by
        simpa [mem_normalHalfSpace] using hε
    refine memLp_two_of_lintegral_ofReal_norm_sq_lt_top hcont.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, sq_abs] using
      lt_of_le_of_lt (lintegral_halfSpaceMollifierCore_slice_sq_le f hε)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hcore_tend : Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        (hcore_mem ε hε).toLp
          (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y))) else f)
      (𝓝[>] (0 : ℝ)) (𝓝 f) := by
    refine tendsto_of_seq_tendsto fun seq hseq ↦ ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hseq_pos : ∀ᶠ n in atTop, 0 < seq n := hseq self_mem_nhdsWithin
    have hseq0 : Tendsto seq atTop (𝓝 (0 : ℝ)) := hseq.mono_right nhdsWithin_le_nhds
    let F : ℕ → E → ℝ≥0∞ := fun n z ↦
      (eLpNorm (fun y : E ↦ f (y + -(seq n • z)) - f y) 2 (volume : Measure E)) ^ (2 : ℝ)
    let bound : E → ℝ≥0∞ := fun _ ↦ (2 * eLpNorm (f : E → ℝ) 2 (volume : Measure E)) ^ (2 : ℝ)
    have hF_meas : ∀ n : ℕ, AEMeasurable (F n) ((volume : Measure E).restrict B₁) := by
      intro n
      have h1 : AEMeasurable (fun p : E × E ↦ f (p.2 + (-seq n) • p.1))
          (((volume : Measure E).restrict B₁).prod (volume : Measure E)) :=
        (Lp.aestronglyMeasurable f).aemeasurable.comp_snd.comp_quasiMeasurePreserving
          (measurePreserving_prod_shear_right (-seq n) B₁).quasiMeasurePreserving
      have h2 : AEMeasurable (fun p : E × E ↦ f p.2)
          (((volume : Measure E).restrict B₁).prod (volume : Measure E)) :=
        (Lp.aestronglyMeasurable f).aemeasurable.comp_snd
      have hm_prod : AEMeasurable
          (fun p : E × E ↦ ENNReal.ofReal ((f (p.2 + -(seq n • p.1)) - f p.2) ^ 2))
          (((volume : Measure E).restrict B₁).prod (volume : Measure E)) := by
        have heq : (fun p : E × E ↦ ENNReal.ofReal ((f (p.2 + -(seq n • p.1)) - f p.2) ^ 2)) =
            fun p : E × E ↦ ENNReal.ofReal ((f (p.2 + (-seq n) • p.1) - f p.2) ^ 2) := by
          ext p; simp [neg_smul]
        rw [heq]; exact ((h1.sub h2).pow_const 2).ennreal_ofReal
      refine (AEMeasurable.lintegral_prod_right' hm_prod).congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      have hm_z : AEStronglyMeasurable (fun y : E ↦ f (y + -(seq n • z)) - f y)
          (volume : Measure E) :=
        ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (-(seq n • z))).quasiMeasurePreserving).sub
          (Lp.aestronglyMeasurable f)
      rw [show F n z = (eLpNorm (fun y : E ↦ f (y + -(seq n • z)) - f y) 2 volume) ^ (2 : ℝ)
        from rfl,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) (by norm_num) ENNReal.ofNat_ne_top hm_z]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
        sq_abs]
    have hF_bound : ∀ n : ℕ, F n ≤ᵐ[(volume : Measure E).restrict B₁] bound := fun n ↦
      Filter.Eventually.of_forall fun z ↦
        ENNReal.rpow_le_rpow
          (eLpNorm_comp_add_sub_le_two_mul (Lp.aestronglyMeasurable f) one_le_two _) (by positivity)
    have hbound_fin : ∫⁻ z : E in B₁, bound z ≠ ⊤ := by
      rw [setLIntegral_const]
      refine ENNReal.mul_ne_top ?_ measure_closedBall_lt_top.ne
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top f))
    have hF_lim : ∀ᵐ z : E ∂(volume : Measure E).restrict B₁,
        Tendsto (fun n ↦ F n z) atTop (𝓝 0) := Filter.Eventually.of_forall fun z ↦ by
      have hz0 : Tendsto (fun n ↦ -(seq n • z)) atTop (𝓝 (0 : E)) := by
        simpa using (hseq0.smul_const z).neg
      have ht0 :=
        ((Lp.memLp f).tendsto_eLpNorm_comp_add_sub one_le_two ENNReal.ofNat_ne_top).comp hz0
      simpa [F, Function.comp_def] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp ht0
    have hint_tend : Tendsto (fun n ↦ ∫⁻ z : E in B₁, F n z) atTop (𝓝 0) := by
      simpa using
        tendsto_lintegral_of_dominated_convergence' bound hF_meas hF_bound hbound_fin hF_lim
    have hmul_tend : Tendsto
        (fun n ↦ volume B₁ * ENNReal.ofReal (stdSpatialMollifierBound E ^ 2) *
          ∫⁻ z : E in B₁, F n z) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hint_tend
        (Or.inr (ENNReal.mul_ne_top measure_closedBall_lt_top.ne ENNReal.ofReal_ne_top))
    have hsq_enn : Tendsto
        (fun n ↦ ENNReal.ofReal (‖(if hε : 0 < seq n then
          (hcore_mem (seq n) hε).toLp
            (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (seq n, y)))
          else f) - f‖ ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
        (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
      filter_upwards [hseq_pos] with n hn
      simp only [hn, ↓reduceDIte]
      rw [← lintegral_ofReal_norm_sq_eq_ofReal_norm_sq]
      refine (lintegral_congr_ae ?_).le.trans
        (lintegral_halfSpaceMollifierCore_slice_sub_sq_le f hn)
      filter_upwards [Lp.coeFn_sub
          ((hcore_mem (seq n) hn).toLp
            (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (seq n, y)))) f,
        (hcore_mem (seq n) hn).coeFn_toLp] with y hsub hto
      rw [Real.norm_eq_abs, sq_abs, hsub, Pi.sub_apply, hto]
    have hsq_real : Tendsto
        (fun n ↦ ‖(if hε : 0 < seq n then
          (hcore_mem (seq n) hε).toLp
            (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (seq n, y)))
          else f) - f‖ ^ 2) atTop (𝓝 0) := by
      have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hsq_enn
      simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero]
        using htoReal
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_real
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hχ_tend : Tendsto (fun ε : ℝ ↦ stdTimeBump ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← stdTimeBump_zero]
    exact stdTimeBump.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsmul := hχ_tend.smul hcore_tend
  rw [one_smul] at hsmul
  refine hsmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [hε, ↓reduceDIte]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (stdTimeBump ε)
      ((hcore_mem ε hε).toLp
        (fun y : E ↦ halfSpaceMollifierCore (f : E → ℝ) (WithLp.toLp 2 (ε, y)))),
    (hcore_mem ε hε).coeFn_toLp,
    (memLp_halfSpaceMollifierRaw_slice f ε).coeFn_toLp] with y hsmul_ae hcore_ae hraw_ae
  rw [hsmul_ae, Pi.smul_apply, smul_eq_mul, hcore_ae, hraw_ae, halfSpaceMollifierRaw_apply,
    WithLp.toLp_fst]

end HalfSpaceExtension

end TauCeti
