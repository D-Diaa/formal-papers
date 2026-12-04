module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.C11BoundaryShear
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification
import TauCeti.Analysis.Sobolev.Wkp.Translation
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# $W^{2,2}$ Exterior Extension and Zero-Trace Criterion on Bounded $C^{1,1}$ Domains

Using the global volume-preserving $C^{1,1}$ shear diffeomorphisms from `C11BoundaryShear`, this
module proves:

1. **Three-term Hestenes $W^{2,2}$ half-space extension**
   (`exists_wkp_two_extension_lowerHalfSpace3`) directly on $\mathbb{R}^3$.
2. **Global exterior $W^{2,2}$ extension**
   (`exists_wkp_two_global_extension_of_exterior`): any $\Phi_{\mathrm{ext}} \in
   W^{2,2}((\overline{\Omega})^c)$ on a bounded uniformly $C^{1,1}$ domain extends to
   $\Psi \in W^{2,2}(\mathbb{R}^3)$.
3. **Zero-trace criterion from exterior vanishing**
   (`restrictL_mem_w1p0Submodule_of_ae_zero_exterior`): any $P \in W^{1,2}(\mathbb{R}^3)$
   vanishing almost everywhere on $(\overline{\Omega})^c$ restricts into $W^{1,2}_0(\Omega)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal Distributions Topology

namespace MeasureTheory

private lemma wkp_value_two_eq_w1p {U : Opens Euclid3}
    (u : Wkp (volume : Measure Euclid3) U 2 2) :
    Wkp.value 2 u = W1p.value (Wkp.lowerOrder 1 u) :=
  (Wkp.value_succ 1 u).trans (Wkp.value_one _)

private lemma wkp_value_sub {U : Opens Euclid3}
    (u v : Wkp (volume : Measure Euclid3) U 2 2) :
    Wkp.value 2 (u - v) = Wkp.value 2 u - Wkp.value 2 v := by
  simpa only [← Wkp.valueL_apply] using
    map_sub (Wkp.valueL (mu := volume) (Omega := U) (p := 2) 2) u v

private lemma ae_top_eq_volume :
    ae ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) =
      ae (volume : Measure Euclid3) := by
  simp

private lemma ae_of_ae_top {p : Euclid3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3), p x) :
    ∀ᵐ x ∂(volume : Measure Euclid3), p x :=
  h.filter_mono (le_of_eq ae_top_eq_volume.symm)

private lemma ae_top_of_ae {p : Euclid3 → Prop}
    (h : ∀ᵐ x ∂(volume : Measure Euclid3), p x) :
    ∀ᵐ x ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3), p x :=
  h.filter_mono (le_of_eq ae_top_eq_volume)

/-! ### Section 1: Direct 3-Term Hestenes $W^{2,2}$ Half-Space Extension on $\mathbb{R}^3$ -/

private def eNeg3 : Euclid3 ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) where
  toFun v := (-(v 2), tangentialCoord v)
  invFun p := euclideanSplitJoin p.2 (-p.1)
  left_inv v := by
    have h := euclideanSplitJoin_tangentialCoord_verticalCoord v
    simpa [verticalCoord_euclid3] using h
  right_inv p := by
    ext
    · simp
    · simp
  map_add' x y := by
    ext
    · change -(x 2 + y 2) = -(x 2) + -(y 2); ring
    · simp
  map_smul' c x := by
    ext
    · change -(c * x 2) = c * -(x 2); ring
    · simp
  continuous_toFun :=
    (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous.neg.prodMk
      tangentialProjCLM.continuous
  continuous_invFun := by
    let L : (ℝ × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] Euclid3 :=
      { toFun := fun p ↦ euclideanSplitJoin p.2 (-p.1)
        map_add' := fun p q ↦ by
          ext i
          fin_cases i
          · simp [euclideanSplitJoin_apply]
          · simp [euclideanSplitJoin_apply]
          · simp [euclideanSplitJoin_apply, add_comm]
        map_smul' := fun c p ↦ by
          ext i
          fin_cases i <;> simp [euclideanSplitJoin_apply, mul_neg] }
    exact L.continuous_of_finiteDimensional

private def reflectLower3 (f : Euclid3 → ℝ) (v : Euclid3) : ℝ :=
  TauCeti.HalfSpaceExtension.halfSpaceReflection 3 (fun y ↦ f (eNeg3.symm y)) (eNeg3 v)

private def scaleVertCLE (a : ℝ) (ha : a ≠ 0) : Euclid3 ≃L[ℝ] Euclid3 :=
  eNeg3.trans
    ({ toFun := fun p ↦ (a * p.1, p.2)
       invFun := fun p ↦ (a⁻¹ * p.1, p.2)
       left_inv := fun p ↦ by ext <;> simp [ha]
       right_inv := fun p ↦ by ext <;> simp [ha]
       map_add' := fun p q ↦ by ext <;> simp [mul_add]
       map_smul' := fun c p ↦ by ext <;> simp [mul_left_comm]
       continuous_toFun := (continuous_const.mul continuous_fst).prodMk continuous_snd
       continuous_invFun := (continuous_const.mul continuous_fst).prodMk continuous_snd } :
      (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2)))
    |>.trans eNeg3.symm

private lemma eNeg3_scaleVertCLE (a : ℝ) (ha : a ≠ 0) (v : Euclid3) :
    eNeg3 (scaleVertCLE a ha v) = TauCeti.HalfSpaceExtension.timeScale a (eNeg3 v) := by
  ext <;> simp [scaleVertCLE]

private lemma volume_hyperplane3_eq_zero :
    (volume : Measure Euclid3) {v : Euclid3 | v 2 = 0} = 0 := by
  let S : Submodule ℝ Euclid3 :=
    LinearMap.ker (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).toLinearMap
  have hne : S ≠ ⊤ := by
    intro htop
    have hmem : chartVertVec ∈ S := by rw [htop]; trivial
    simp [S, chartVertVec_apply] at hmem
  have hset : {v : Euclid3 | v 2 = 0} = (S : Set Euclid3) := by
    ext v
    simp [S]
  rw [hset]
  exact Measure.addHaar_submodule volume S hne

private lemma exists_reflectLower3_wkp_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
      ∃ w : Wkp (volume : Measure Euclid3) ⊤ 2 2,
        (Wkp.value 2 w : Euclid3 → ℝ) =ᵐ[volume] reflectLower3 φ ∧
        ‖w‖ ≤ C * ‖Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2
          (Wkp.ofTestFunctionₗ (mu := (volume : Measure Euclid3)) (p := 2) 2 φ)‖ := by
  let S : Fin 3 → Euclid3 ≃L[ℝ] Euclid3 :=
    fun j ↦ scaleVertCLE (higherReflectionNode j) (higherReflectionNode_neg j).ne
  have hSmaps : ∀ j : Fin 3,
      MapsTo (S j) (upperHalfSpace3 : Set Euclid3) (lowerHalfSpace3 : Set Euclid3) := by
    intro j v hv
    have hα : higherReflectionNode j < 0 := higherReflectionNode_neg j
    have hv2 : (S j v) 2 = higherReflectionNode j * v 2 := by
      change (euclideanSplitJoin (tangentialCoord v)
        (-(higherReflectionNode j * (-v 2)))) 2 = higherReflectionNode j * v 2
      rw [euclideanSplitJoin_apply]
      simp
    change (S j v) 2 < 0
    rw [hv2]
    exact mul_neg_of_neg_of_pos hα hv
  have hdet_pos : ∀ j : Fin 3, 0 < |(S j : Euclid3 →L[ℝ] Euclid3).det| := fun j ↦
    abs_pos.2 (LinearEquiv.isUnit_det' (S j).toLinearEquiv).ne_zero
  have hmap : ∀ j : Fin 3,
      ((volume : Measure Euclid3).restrict (upperHalfSpace3 : Set Euclid3)).map (S j) ≤
        (ENNReal.ofReal |(S j : Euclid3 →L[ℝ] Euclid3).det|)⁻¹ •
          (volume : Measure Euclid3).restrict (lowerHalfSpace3 : Set Euclid3) := fun j ↦
    map_restrict_le_smul_restrict_of_differentiableOn volume upperHalfSpace3.isOpen
      (S j).differentiable.differentiableOn (S j).injective.injOn (hSmaps j) (hdet_pos j)
      fun x _ ↦ by rw [(S j).fderiv]
  let cJ : Fin 3 → ℝ := fun j ↦
    |higherReflectionCoeff 3 j| * (1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖) ^ 2 *
      ((ENNReal.ofReal |(S j : Euclid3 →L[ℝ] Euclid3).det|)⁻¹ ^ ((1 : ℝ≥0∞) / 2).toReal).toReal
  let K0 : ℝ := 1 + ∑ j : Fin 3, cJ j
  have hK0_nonneg : 0 ≤ K0 := by
    have hsum : 0 ≤ ∑ j : Fin 3, cJ j := Finset.sum_nonneg fun j _ ↦ by
      dsimp only [cJ]; positivity
    linarith
  refine ⟨3 * K0, by positivity, fun φ ↦ ?_⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : Euclid3 → ℝ) := φ.contDiff
  have href_cd : ContDiff ℝ 2 (reflectLower3 φ) := by
    have hcomp : ContDiffOn ℝ 2
        (fun y : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (φ : Euclid3 → ℝ) (eNeg3.symm y))
        (TauCeti.HalfSpaceExtension.upperHalfSpace (EuclideanSpace ℝ (Fin 2))) :=
      ((hφ_cd.of_le (by simp)).comp eNeg3.symm.contDiff).contDiffOn
    exact (TauCeti.HalfSpaceExtension.contDiff_halfSpaceReflection (n := 2) (K := 3)
      (by omega) _ hcomp).comp eNeg3.contDiff
  let uH : Wkp (volume : Measure Euclid3) lowerHalfSpace3 2 2 :=
    Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2
      (Wkp.ofTestFunctionₗ (mu := (volume : Measure Euclid3)) (p := 2) 2 φ)
  have huH_val : (Wkp.value 2 uH : Euclid3 → ℝ) =ᵐ[volume.restrict (lowerHalfSpace3 : Set Euclid3)]
      (φ : Euclid3 → ℝ) :=
    Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : lowerHalfSpace3 ≤ ⊤) 2 φ
  have hφ_mem : ∀ m ≤ 2,
      MemLp (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
        (volume.restrict (lowerHalfSpace3 : Set Euclid3)) :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 uH (hφ_cd.of_le (by simp)).contDiffOn huH_val
  have hφ_lp : ∀ m ≤ 2,
      lpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
        (volume.restrict (lowerHalfSpace3 : Set Euclid3)) ≤ ‖uH‖ :=
    Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 uH (hφ_cd.of_le (by simp)).contDiffOn huH_val
  have hderiv_bound : ∀ m ≤ 2,
      MemLp (iteratedFDeriv ℝ m (reflectLower3 φ)) 2 (volume : Measure Euclid3) ∧
      lpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2 (volume : Measure Euclid3) ≤ K0 * ‖uH‖ := by
    intro m hm
    have heq_low : iteratedFDeriv ℝ m (reflectLower3 φ) =ᵐ[
        volume.restrict (lowerHalfSpace3 : Set Euclid3)]
        iteratedFDeriv ℝ m (φ : Euclid3 → ℝ) := by
      filter_upwards [ae_restrict_mem lowerHalfSpace3.isOpen.measurableSet] with v hv
      have hev : reflectLower3 φ =ᶠ[𝓝 v] (φ : Euclid3 → ℝ) := by
        filter_upwards [lowerHalfSpace3.isOpen.mem_nhds hv] with y hy
        have hy0 : 0 ≤ (eNeg3 y).1 := by
          change 0 ≤ -(y 2)
          exact neg_nonneg.mpr (le_of_lt hy)
        simp [reflectLower3, TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg 3 _ hy0]
      exact (hev.iteratedFDeriv ℝ m).self_of_nhds
    have hnorm_low : eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
        (volume.restrict (lowerHalfSpace3 : Set Euclid3)) =
        eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
          (volume.restrict (lowerHalfSpace3 : Set Euclid3)) :=
      eLpNorm_congr_ae heq_low
    have heq_up : ∀ v ∈ (upperHalfSpace3 : Set Euclid3),
        iteratedFDeriv ℝ m (reflectLower3 φ) v =
          ∑ j : Fin 3, higherReflectionCoeff 3 j •
            (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ) (S j v)).compContinuousLinearMap
              (fun _ ↦ (S j : Euclid3 →L[ℝ] Euclid3)) := by
      intro v hv
      have hev : reflectLower3 φ =ᶠ[𝓝 v]
          fun y ↦ ∑ j : Fin 3, higherReflectionCoeff 3 j • (φ : Euclid3 → ℝ) (S j y) := by
        filter_upwards [upperHalfSpace3.isOpen.mem_nhds hv] with y hy
        have hy0 : (eNeg3 y).1 < 0 := by
          change -(y 2) < 0
          exact neg_lt_zero.mpr hy
        simp only [reflectLower3, TauCeti.HalfSpaceExtension.halfSpaceReflection_of_neg 3 _ hy0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hSj : eNeg3.symm (TauCeti.HalfSpaceExtension.timeScale (higherReflectionNode j)
            (eNeg3 y)) = S j y := by
          rw [← eNeg3_scaleVertCLE, eNeg3.symm_apply_apply]
        rw [hSj]
      rw [(hev.iteratedFDeriv ℝ m).self_of_nhds]
      have hsum_cd : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
          ContDiffAt ℝ m (fun y ↦ higherReflectionCoeff 3 j • (φ : Euclid3 → ℝ) (S j y)) v :=
        fun j _ ↦ ((hφ_cd.of_le (by simp)).comp (S j).contDiff).const_smul _ |>.contDiffAt
      rw [iteratedFDeriv_fun_sum_apply hsum_cd]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change iteratedFDeriv ℝ m (higherReflectionCoeff 3 j • ((φ : Euclid3 → ℝ) ∘ S j)) v = _
      rw [iteratedFDeriv_const_smul_apply
        (((hφ_cd.of_le (by simp)).comp (S j).contDiff).contDiffAt)]
      congr 1
      exact (S j : Euclid3 →L[ℝ] Euclid3).iteratedFDeriv_comp_right hφ_cd v (by simp)
    let term : Fin 3 → Euclid3 → (Euclid3 [×m]→L[ℝ] ℝ) := fun j v ↦
      higherReflectionCoeff 3 j •
        (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ) (S j v)).compContinuousLinearMap
          (fun _ ↦ (S j : Euclid3 →L[ℝ] Euclid3))
    have hterm_meas : ∀ j : Fin 3,
        AEStronglyMeasurable (term j) (volume.restrict (upperHalfSpace3 : Set Euclid3)) := by
      intro j
      have h1 : Continuous (fun v ↦ iteratedFDeriv ℝ m (φ : Euclid3 → ℝ) (S j v)) :=
        (hφ_cd.continuous_iteratedFDeriv (by simp)).comp (S j).continuous
      have h2 : Continuous (term j) := by
        have hc := Continuous.const_smul
          ((ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin m ↦ (S j : Euclid3 →L[ℝ] Euclid3))).continuous.comp h1)
          (higherReflectionCoeff 3 j)
        exact hc
      exact h2.aestronglyMeasurable
    have hterm_le : ∀ j : Fin 3,
        eLpNorm (term j) 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) ≤
          ENNReal.ofReal (cJ j) *
            eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
              (volume.restrict (lowerHalfSpace3 : Set Euclid3)) := by
      intro j
      have hpt : ∀ v, ‖term j v‖ ≤
          (|higherReflectionCoeff 3 j| * (1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖) ^ 2) *
            ‖iteratedFDeriv ℝ m (φ : Euclid3 → ℝ) (S j v)‖ := fun v ↦ by
        dsimp only [term]
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hbase : ‖(S j : Euclid3 →L[ℝ] Euclid3)‖ ≤
            1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖ := by linarith
        calc ‖(S j : Euclid3 →L[ℝ] Euclid3)‖ ^ m
            ≤ (1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖) ^ m := pow_le_pow_left₀ (norm_nonneg _) hbase m
          _ ≤ (1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖) ^ 2 :=
              pow_le_pow_right₀ (by linarith [norm_nonneg (S j : Euclid3 →L[ℝ] Euclid3)]) hm
      have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hterm_meas j) (Eventually.of_forall hpt) 2
      have h2 := eLpNorm_comp_le_of_map_le_smul (g := iteratedFDeriv ℝ m (φ : Euclid3 → ℝ))
        (S j).continuous.aemeasurable (hmap j) 2
      have hstep : eLpNorm (term j) 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) ≤
          ENNReal.ofReal (|higherReflectionCoeff 3 j| *
            (1 + ‖(S j : Euclid3 →L[ℝ] Euclid3)‖) ^ 2) *
          ((ENNReal.ofReal |(S j : Euclid3 →L[ℝ] Euclid3).det|)⁻¹ ^ ((1 : ℝ≥0∞) / 2).toReal *
            eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
              (volume.restrict (lowerHalfSpace3 : Set Euclid3))) :=
        h1.trans (by gcongr; exact h2)
      refine hstep.trans ?_
      rw [← mul_assoc]
      have hfin : (ENNReal.ofReal |(S j : Euclid3 →L[ℝ] Euclid3).det|)⁻¹ ^
          ((1 : ℝ≥0∞) / 2).toReal ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
          (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hdet_pos j)).ne')
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    have hnorm_up : eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
        (volume.restrict (upperHalfSpace3 : Set Euclid3)) ≤
        (∑ j : Fin 3, ENNReal.ofReal (cJ j)) *
          eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
            (volume.restrict (lowerHalfSpace3 : Set Euclid3)) := by
      have hcongr : eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
          (volume.restrict (upperHalfSpace3 : Set Euclid3)) =
          eLpNorm ((term 0 + term 1) + term 2) 2
            (volume.restrict (upperHalfSpace3 : Set Euclid3)) := by
        refine eLpNorm_congr_ae ((ae_restrict_mem upperHalfSpace3.isOpen.measurableSet).mono ?_)
        intro v hv
        rw [heq_up v hv, Fin.sum_univ_three]
        rfl
      rw [hcongr]
      have htri1 := eLpNorm_add_le (f := term 0 + term 1) (g := term 2)
        (μ := volume.restrict (upperHalfSpace3 : Set Euclid3)) one_le_two
      have htri2 := eLpNorm_add_le (f := term 0) (g := term 1)
        (μ := volume.restrict (upperHalfSpace3 : Set Euclid3)) one_le_two
      have hsum_le : eLpNorm ((term 0 + term 1) + term 2) 2
          (volume.restrict (upperHalfSpace3 : Set Euclid3)) ≤
          eLpNorm (term 0) 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) +
          eLpNorm (term 1) 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) +
          eLpNorm (term 2) 2 (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
        htri1.trans (add_le_add htri2 le_rfl)
      refine hsum_le.trans ?_
      rw [Fin.sum_univ_three, add_mul, add_mul]
      exact add_le_add (add_le_add (hterm_le 0) (hterm_le 1)) (hterm_le 2)
    have hvol_eq : (volume : Measure Euclid3).restrict
        ((lowerHalfSpace3 : Set Euclid3) ∪ (upperHalfSpace3 : Set Euclid3)) = volume := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      rw [ae_iff]
      have hcompl : {v : Euclid3 | v ∉ ((lowerHalfSpace3 : Set Euclid3) ∪
          (upperHalfSpace3 : Set Euclid3))} = {v : Euclid3 | v 2 = 0} := by
        ext v
        simp only [mem_ofPred_eq, mem_union, not_or, SetLike.mem_coe, mem_lowerHalfSpace3,
          mem_upperHalfSpace3, not_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
      rw [hcompl]
      exact volume_hyperplane3_eq_zero
    have htotal : eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2 (volume : Measure Euclid3) ≤
        ENNReal.ofReal K0 *
          eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
            (volume.restrict (lowerHalfSpace3 : Set Euclid3)) := by
      calc eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2 (volume : Measure Euclid3)
          = eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
              ((volume : Measure Euclid3).restrict
                ((lowerHalfSpace3 : Set Euclid3) ∪ (upperHalfSpace3 : Set Euclid3))) := by
              rw [hvol_eq]
        _ ≤ eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
              (volume.restrict (lowerHalfSpace3 : Set Euclid3) +
                volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
              eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
        _ ≤ eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
              (volume.restrict (lowerHalfSpace3 : Set Euclid3)) +
              eLpNorm (iteratedFDeriv ℝ m (reflectLower3 φ)) 2
                (volume.restrict (upperHalfSpace3 : Set Euclid3)) :=
              eLpNorm_add_measure_le _ one_le_two
        _ ≤ 1 * eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
              (volume.restrict (lowerHalfSpace3 : Set Euclid3)) +
              (∑ j : Fin 3, ENNReal.ofReal (cJ j)) *
                eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
                  (volume.restrict (lowerHalfSpace3 : Set Euclid3)) := by
              rw [hnorm_low, one_mul]
              exact add_le_add le_rfl hnorm_up
        _ = ENNReal.ofReal K0 *
              eLpNorm (iteratedFDeriv ℝ m (φ : Euclid3 → ℝ)) 2
                (volume.restrict (lowerHalfSpace3 : Set Euclid3)) := by
              rw [← add_mul]
              congr 1
              rw [show K0 = 1 + ∑ j : Fin 3, cJ j from rfl,
                ENNReal.ofReal_add zero_le_one
                  (Finset.sum_nonneg fun j _ ↦ by dsimp [cJ]; positivity),
                ENNReal.ofReal_one,
                ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by dsimp [cJ]; positivity]
    have hmem_ref : MemLp (iteratedFDeriv ℝ m (reflectLower3 φ)) 2 (volume : Measure Euclid3) :=
      lt_of_le_of_lt htotal
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hφ_mem m hm).eLpNorm_lt_top)
    refine ⟨hmem_ref, ?_⟩
    rw [lpNorm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hφ_mem m hm).eLpNorm_ne_top) htotal).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0_nonneg]
    exact mul_le_mul_of_nonneg_left (hφ_lp m hm) hK0_nonneg
  have htop_vol : (volume : Measure Euclid3).restrict
      ((⊤ : Opens Euclid3) : Set Euclid3) = volume := by simp
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := (volume : Measure Euclid3))
    (Omega := ⊤) (p := 2) 2 href_cd.contDiffOn fun i hi ↦ by
      rw [htop_vol]; exact (hderiv_bound i hi).1
  refine ⟨w, ae_of_ae_top hw, ?_⟩
  have hnorm_w := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 w href_cd.contDiffOn hw
  rw [htop_vol] at hnorm_w
  have hsum_le : ∑ i ∈ Finset.range 3,
      lpNorm (iteratedFDeriv ℝ i (reflectLower3 φ)) 2 (volume : Measure Euclid3) ≤
      ∑ _i ∈ Finset.range 3, K0 * ‖uH‖ :=
    Finset.sum_le_sum fun i hi ↦ (hderiv_bound i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
  refine hnorm_w.trans (hsum_le.trans ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  change 3 * (K0 * ‖uH‖) ≤ 3 * K0 * ‖uH‖
  rw [mul_assoc]

/-- **Three-term Hestenes $W^{2,2}$ extension from `lowerHalfSpace3` to `⊤` on $\mathbb{R}^3$**
for any $W^{2,2}$ function vanishing outside a compact set. -/
theorem exists_wkp_two_extension_lowerHalfSpace3 {K : Set Euclid3} (hK : IsCompact K)
    (u : Wkp (volume : Measure Euclid3) lowerHalfSpace3 2 2)
    (hu : ∀ᵐ x ∂(volume : Measure Euclid3).restrict lowerHalfSpace3,
      x ∉ K → Wkp.value 2 u x = 0) :
    ∃ w : Wkp (volume : Measure Euclid3) ⊤ 2 2,
      Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2 w = u := by
  let bump : ℕ → ContDiffBump (0 : Euclid3) := fun n ↦
    { rIn := 1 / (2 * ((n : ℝ) + 1))
      rOut := 1 / ((n : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith }
  let shift : ℕ → Euclid3 := fun n ↦ (-(2 / ((n : ℝ) + 1))) • chartVertVec
  have hphi_tend : Tendsto (fun n : ℕ ↦ (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hshift_tend : Tendsto shift atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ -((2 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ -(2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (-(2 * 0))) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).neg
      simpa only [mul_one_div, mul_zero, neg_zero] using h0
    simpa [shift] using h1.smul_const chartVertVec
  have hball : ∀ n : ℕ, ∀ x ∈ (lowerHalfSpace3 : Set Euclid3),
      closedBall (x + shift n) (bump n).rOut ⊆ lowerHalfSpace3 ∨
      Disjoint (closedBall (x + shift n) (bump n).rOut) K := by
    intro n x hx
    left
    intro y hy
    rw [mem_closedBall, dist_eq_norm] at hy
    have hcoord_le : |(y - (x + shift n)) 2| ≤ ‖y - (x + shift n)‖ := by
      simpa using PiLp.norm_apply_le (y - (x + shift n)) (2 : Fin 3)
    have hdiff : (y - (x + shift n)) 2 = y 2 - (x 2 - 2 / ((n : ℝ) + 1)) := by
      simp [shift, chartVertVec_apply]; ring
    rw [hdiff] at hcoord_le
    have hle : y 2 - (x 2 - 2 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) :=
      (abs_le.mp (hcoord_le.trans hy)).2
    have hxneg : x 2 < 0 := hx
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change y 2 < 0
    have h2 : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
    linarith
  have hmem := Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift (by simp)
    hK hphi_tend hshift_tend hball 2 u hu
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨v, hv_range, hv_tend⟩ := hmem
  choose φ hφ using hv_range
  obtain ⟨C, hC_nonneg, hext⟩ := exists_reflectLower3_wkp_bound
  choose W hW_val hW_norm using fun n ↦ hext (φ n)
  have hW_res : ∀ n, Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2 (W n) = v n := fun n ↦ by
    rw [← hφ n]
    refine Wkp.ext 2 (Lp.ext ?_)
    filter_upwards [Wkp.value_restrictL_ae (le_top : lowerHalfSpace3 ≤ ⊤) 2 (W n),
      ae_restrict_of_ae (hW_val n),
      Wkp.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : lowerHalfSpace3 ≤ ⊤) 2 (φ n),
      ae_restrict_mem lowerHalfSpace3.isOpen.measurableSet] with x h1 h2 h3 hx
    rw [h1, h2, h3]
    have hx0 : 0 ≤ (eNeg3 x).1 := by
      change 0 ≤ -(x 2)
      exact neg_nonneg.mpr (le_of_lt hx)
    simp [reflectLower3, TauCeti.HalfSpaceExtension.halfSpaceReflection_of_nonneg 3 _ hx0]
  have hW_diff : ∀ n m, ‖W n - W m‖ ≤ C * ‖v n - v m‖ := fun n m ↦ by
    obtain ⟨Wdiff, hWdiff_val, hWdiff_norm⟩ := hext (φ n - φ m)
    have hEq : W n - W m = Wdiff := by
      refine Wkp.ext 2 (Lp.ext ?_)
      have hsub_ae : (Wkp.value 2 (W n - W m) : Euclid3 → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          fun x ↦ Wkp.value 2 (W n) x - Wkp.value 2 (W m) x := by
        rw [wkp_value_sub]
        exact Lp.coeFn_sub (Wkp.value 2 (W n)) (Wkp.value 2 (W m))
      filter_upwards [hsub_ae, ae_top_of_ae (hW_val n), ae_top_of_ae (hW_val m),
        ae_top_of_ae hWdiff_val] with x hsub h1 h2 h3
      rw [hsub, h1, h2, h3]
      have hsubfun : (fun y ↦ ((φ n - φ m : 𝓓((⊤ : Opens Euclid3), ℝ)) : Euclid3 → ℝ)
          (eNeg3.symm y)) =
          (fun y ↦ (φ n : Euclid3 → ℝ) (eNeg3.symm y)) +
            (-1 : ℝ) • (fun y ↦ (φ m : Euclid3 → ℝ) (eNeg3.symm y)) := by
        ext y
        simp [sub_eq_add_neg]
      unfold reflectLower3
      rw [hsubfun, TauCeti.HalfSpaceExtension.halfSpaceReflection_add,
        TauCeti.HalfSpaceExtension.halfSpaceReflection_smul]
      simp [sub_eq_add_neg]
    rw [hEq, ← hφ n, ← hφ m]
    simpa only [map_sub] using hWdiff_norm
  have hW_cauchy : CauchySeq W := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_tend.cauchySeq (ε / (C + 1)) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have h2 : ‖v n - v m‖ < ε / (C + 1) := by simpa [dist_eq_norm] using hN n hn m hm
    calc ‖W n - W m‖ ≤ C * ‖v n - v m‖ := hW_diff n m
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2.le hC_nonneg
      _ < (C + 1) * (ε / (C + 1)) := by nlinarith [div_pos hε (by linarith : (0 : ℝ) < C + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  refine ⟨w, ?_⟩
  have hres_tend := ((Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2).continuous.tendsto w).comp
    hw_tend
  have hres_eq : (fun n ↦ Wkp.restrictL (le_top : lowerHalfSpace3 ≤ ⊤) 2 (W n)) = v :=
    funext hW_res
  rw [Function.comp_def, hres_eq] at hres_tend
  exact tendsto_nhds_unique hres_tend hv_tend

/-! ### Section 2: Global Exterior $H^2$ Extension (Pillar 2) -/

/-- **Pillar 2 (Global exterior $W^{2,2}$ extension on a bounded $C^{1,1}$ domain)**: every
`Φ_ext ∈ W^{2,2}((closure Ω)ᶜ)` extends to a global function `Ψ ∈ W^{2,2}(ℝ³)`. -/
theorem exists_wkp_two_global_extension_of_exterior {Ω : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω)
    (Φ_ext : Wkp (volume : Measure Euclid3) ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩ 2 2) :
    ∃ Ψ : Wkp (volume : Measure Euclid3) ⊤ 2 2,
      Wkp.restrictL (le_top : (⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩ : Opens Euclid3) ≤ ⊤)
        2 Ψ = Φ_ext := by
  let Ω_ext : Opens Euclid3 := ⟨(closure Ω)ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨_, _, _, _, hr₀, hM, hopen, _⟩ := hasCkHolderBoundary_iff.mp hC11
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_ball (0 : Euclid3)).mp hbdd.closure
  let R : ℝ := max R₀ 1
  have hR_sub : closure Ω ⊆ closedBall (0 : Euclid3) R :=
    hR₀.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  obtain ⟨χ_tot, hχ_cd, -, hχ_one, hχ_cpt, -⟩ :=
    (isCompact_closedBall (0 : Euclid3) R).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  -- Step 1: Outer piece `(1 - χ_tot) Φ_ext` extends by zero across `(interior (χ_tot ⁻¹' {1}))ᶜ`.
  obtain ⟨w_χ, hw_χ⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hχ_cd hχ_cpt Φ_ext
  let K_out : Set Euclid3 := (interior (χ_tot ⁻¹' {1}))ᶜ
  have hK_out_closed : IsClosed K_out := isOpen_interior.isClosed_compl
  have hK_out_sub : ((⊤ : Opens Euclid3) : Set Euclid3) ∩ K_out ⊆ Ω_ext := by
    intro x hx hxcl
    exact hx.2 (hχ_one (hR_sub hxcl))
  have hsub_ext_ae : (Wkp.value 2 (Φ_ext - w_χ) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω_ext]
      fun x ↦ Wkp.value 2 Φ_ext x - Wkp.value 2 w_χ x := by
    rw [wkp_value_sub]
    exact Lp.coeFn_sub (Wkp.value 2 Φ_ext) (Wkp.value 2 w_χ)
  have hw_out_zero : ∀ᵐ x ∂(volume : Measure Euclid3).restrict Ω_ext,
      x ∉ K_out → Wkp.value 2 (Φ_ext - w_χ) x = 0 := by
    filter_upwards [hsub_ext_ae, hw_χ] with x hsub hmul hxK
    have hx1 : χ_tot x = 1 := interior_subset (not_not.mp hxK)
    rw [hsub, hmul, hx1, one_mul, sub_self]
  obtain ⟨Ψ_out, hΨ_out⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := ⊤)
    hK_out_closed hK_out_sub 2 (Φ_ext - w_χ) hw_out_zero
  -- Step 2: Finite boundary atlas + smooth partition of unity on `tsupport χ_tot`.
  obtain ⟨N, charts, hcov_F⟩ := exists_finite_c11_boundary_cover hbdd hC11
  let U : Option (Option (Fin N)) → Set Euclid3 := fun a ↦
    match a with
    | none => Ω
    | some none => (closure Ω)ᶜ
    | some (some i) => (charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3)
  have hUo : ∀ a, IsOpen (U a) := by
    rintro (_ | _ | i)
    · exact hopen
    · exact isClosed_closure.isOpen_compl
    · exact ((charts i).chart.shearHomeomorph (charts i).contDiff.continuous).isOpenMap _
        (shearSmallBox r₀ M).isOpen
  have hUc : tsupport χ_tot ⊆ ⋃ a, U a := fun x _ ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · by_cases hxcl : x ∈ closure Ω
      · have hxF : x ∈ frontier Ω := by
          rw [frontier, hopen.interior_eq]
          exact ⟨hxcl, hxΩ⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov_F hxF)
        exact mem_iUnion.mpr ⟨some (some i), hi⟩
      · exact mem_iUnion.mpr ⟨some none, hxcl⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3)
    (isClosed_tsupport χ_tot) U hUo hUc
  let ψ_ext : Euclid3 → ℝ := fun x ↦ χ_tot x * ρ (some none) x
  let ψ_int : Euclid3 → ℝ := fun x ↦ χ_tot x * ρ none x
  let ψ : Fin N → Euclid3 → ℝ := fun i x ↦ χ_tot x * ρ (some (some i)) x
  have hψ_ext_cd : ContDiff ℝ ∞ ψ_ext := hχ_cd.mul (ρ (some none)).contMDiff.contDiff
  have hψ_ext_cpt : HasCompactSupport ψ_ext := hχ_cpt.mul_right
  have hψ_ext_supp : tsupport ψ_ext ⊆ Ω_ext := tsupport_mul_subset_right.trans (hρ (some none))
  have hψ_int_supp : tsupport ψ_int ⊆ Ω := tsupport_mul_subset_right.trans (hρ none)
  have hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ i) :=
    fun i ↦ hχ_cd.mul (ρ (some (some i))).contMDiff.contDiff
  have hψ_cpt : ∀ i, HasCompactSupport (ψ i) := fun i ↦ hχ_cpt.mul_right
  have hψ_supp : ∀ i, tsupport (ψ i) ⊆
      (charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3) :=
    fun i ↦ tsupport_mul_subset_right.trans (hρ (some (some i)))
  have hpart : ∀ x : Euclid3, (1 - χ_tot x) + ψ_int x + ψ_ext x + ∑ i : Fin N, ψ i x = 1 := by
    intro x
    by_cases hx : x ∈ tsupport χ_tot
    · have hsum1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype, Fintype.sum_option, Fintype.sum_option] at hsum1
      dsimp only [ψ_int, ψ_ext, ψ]
      rw [← Finset.mul_sum]
      linear_combination χ_tot x * hsum1
    · have h0 : χ_tot x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [ψ_int, ψ_ext, ψ, h0]
  -- Step 3: Exterior-interior piece `ψ_ext * Φ_ext` extends by zero to `⊤`.
  obtain ⟨w_ext, hw_ext⟩ :=
    Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hψ_ext_cd hψ_ext_cpt Φ_ext
  obtain ⟨Ψ_ext, hΨ_ext⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := ⊤)
    (isClosed_tsupport ψ_ext) (fun x hx ↦ hψ_ext_supp hx.2) 2 w_ext (by
      filter_upwards [hw_ext] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_mul])
  -- Step 4: Boundary chart pieces `ψ i * Φ_ext`.
  have hchart_ext : ∀ i : Fin N, ∃ Ψi : Wkp (volume : Measure Euclid3) ⊤ 2 2,
      (Wkp.value 2 Ψi : Euclid3 → ℝ) =ᵐ[volume.restrict Ω_ext]
        fun x ↦ ψ i x * Wkp.value 2 Φ_ext x := by
    intro i
    let d := charts i
    let C := d.chart
    have hdiff : Differentiable ℝ C.profile := d.contDiff.differentiable one_ne_zero
    have hcont : Continuous C.profile := d.contDiff.continuous
    let box : Opens Euclid3 := shearBox r₀ M
    let Vbox : Opens Euclid3 :=
      ⟨C.shearForward '' (box : Set Euclid3),
        (C.shearHomeomorph hcont).isOpenMap _ box.isOpen⟩
    obtain ⟨u1, hu1⟩ :=
      Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 (hψ_cd i) (hψ_cpt i) Φ_ext
    let u2 : Wkp (volume : Measure Euclid3) (Ω_ext ⊓ Vbox) 2 2 := Wkp.restrictL inf_le_left 2 u1
    have hmaps_fwd : MapsTo C.shearForward ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3)
        ((Ω_ext ⊓ Vbox : Opens Euclid3) : Set Euclid3) := fun v hv ↦ by
      refine ⟨?_, ⟨v, hv.1, rfl⟩⟩
      exact (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
        d.matchesCylinder hv.1).2.2.mpr hv.2
    obtain ⟨u3, hu3⟩ := exists_wkp_two_comp_of_c11
      (U := box ⊓ lowerHalfSpace3) (V := Ω_ext ⊓ Vbox) (Φ := C.shearForward)
      (L := 1 + M) (c := 1) (K := ⟨M, hM.le⟩)
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v)
      zero_lt_one (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
      (C.lipschitzWith_fderiv_shearForward hM.le hdiff d.fderiv_lip).lipschitzOnWith u2
    have hmap_fwd : ((volume : Measure Euclid3).restrict
        (box ⊓ lowerHalfSpace3 : Opens Euclid3)).map C.shearForward ≤
        (ENNReal.ofReal 1)⁻¹ • (volume : Measure Euclid3).restrict (Ω_ext ⊓ Vbox) :=
      map_restrict_le_smul_restrict_of_differentiableOn volume (box ⊓ lowerHalfSpace3).isOpen
        (C.differentiable_shearForward hdiff).differentiableOn
        C.shearForward_injective.injOn hmaps_fwd zero_lt_one
        (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
    have hac_fwd := Measure.absolutelyContinuous_of_le_smul hmap_fwd
    have hu3_val : (Wkp.value 2 u3 : Euclid3 → ℝ) =ᵐ[volume.restrict (box ⊓ lowerHalfSpace3)]
        fun v ↦ ψ i (C.shearForward v) * Wkp.value 2 Φ_ext (C.shearForward v) := by
      have hval1 : (Wkp.value 2 u3 : Euclid3 → ℝ) =ᵐ[volume.restrict (box ⊓ lowerHalfSpace3)]
          fun v ↦ Wkp.value 2 u2 (C.shearForward v) := by
        rw [wkp_value_two_eq_w1p u3, hu3]
        have hcomp := W1p.value_compL_ae (mu := (volume : Measure Euclid3))
          (U := box ⊓ lowerHalfSpace3) (V := Ω_ext ⊓ Vbox) C.shearForward ENNReal.ofNat_ne_top
          (C.differentiable_shearForward hdiff).differentiableOn
          C.shearForward_injective.injOn hmaps_fwd
          (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
          (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) (Wkp.lowerOrder 1 u2)
        filter_upwards [hcomp] with v hv
        rw [hv, ← wkp_value_two_eq_w1p u2]
      have hu2_val : (Wkp.value 2 u2 : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω_ext ⊓ Vbox)]
          fun x ↦ ψ i x * Wkp.value 2 Φ_ext x := by
        have hsub_le : ((Ω_ext ⊓ Vbox : Opens Euclid3) : Set Euclid3) ⊆ (Ω_ext : Set Euclid3) :=
          SetLike.coe_subset_coe.mpr inf_le_left
        filter_upwards [Wkp.value_restrictL_ae (inf_le_left : Ω_ext ⊓ Vbox ≤ Ω_ext) 2 u1,
          ae_restrict_of_ae_restrict_of_subset hsub_le hu1] with x h1 h2
        rw [h1, h2]
      exact hval1.trans (ae_comp_of_map_absolutelyContinuous
        (C.shearHomeomorph hcont).continuous_toFun.aemeasurable hac_fwd hu2_val)
    let Ki : Set Euclid3 := C.shearInverse '' tsupport (ψ i)
    have hKi_cpt : IsCompact Ki :=
      (hψ_cpt i).isCompact.image (C.shearHomeomorph hcont).continuous_invFun
    have hKi_sub_box : Ki ⊆ (box : Set Euclid3) := by
      rintro v ⟨x, hx, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hψ_supp i hx
      have hvw : C.shearInverse x = w := by rw [← hwx, C.shearInverse_shearForward]
      rw [hvw]
      exact closure_shearSmallBox_subset_shearBox hr₀ hM.le (subset_closure hw)
    have hu3_zero : ∀ᵐ v ∂(volume : Measure Euclid3).restrict (box ⊓ lowerHalfSpace3),
        v ∉ Ki → Wkp.value 2 u3 v = 0 := by
      filter_upwards [hu3_val] with v hv hvK
      rw [hv]
      have hxnot : C.shearForward v ∉ tsupport (ψ i) := fun hx ↦
        hvK ⟨C.shearForward v, hx, C.shearInverse_shearForward v⟩
      rw [image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
    have hKi_sub_inter :
        (lowerHalfSpace3 : Set Euclid3) ∩ Ki ⊆
          ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3) :=
      fun v hv ↦ ⟨hKi_sub_box hv.2, hv.1⟩
    obtain ⟨u4, hu4⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed
      (V := lowerHalfSpace3) hKi_cpt.isClosed hKi_sub_inter 2 u3 hu3_zero
    have hu4_zero : ∀ᵐ v ∂(volume : Measure Euclid3).restrict lowerHalfSpace3,
        v ∉ Ki → Wkp.value 2 u4 v = 0 :=
      Wkp.value_ae_eq_zero_of_value_ae_eq_indicator hu3_zero hu4
    obtain ⟨u5, hu5⟩ := exists_wkp_two_extension_lowerHalfSpace3 hKi_cpt u4 hu4_zero
    obtain ⟨η, hη_cd, -, hη_one, hη_cpt, hη_supp⟩ :=
      hKi_cpt.exists_contDiff_cutoff box.isOpen hKi_sub_box
    obtain ⟨u6, hu6⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hη_cd hη_cpt u5
    have hmaps_top : MapsTo C.shearInverse ((⊤ : Opens Euclid3) : Set Euclid3)
        ((⊤ : Opens Euclid3) : Set Euclid3) := fun _ _ ↦ trivial
    obtain ⟨Ψi, hΨi⟩ := exists_wkp_two_comp_of_c11
      (U := ⊤) (V := ⊤) (Φ := C.shearInverse) (L := 1 + M) (c := 1) (K := ⟨M, hM.le⟩)
      (C.differentiable_shearInverse hdiff).differentiableOn
      C.shearInverse_injective.injOn hmaps_top
      (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x)
      zero_lt_one (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
      (C.lipschitzWith_fderiv_shearInverse hM.le hdiff d.fderiv_lip).lipschitzOnWith u6
    refine ⟨Ψi, ?_⟩
    have hmap_inv : ((volume : Measure Euclid3).restrict
        ((⊤ : Opens Euclid3) : Set Euclid3)).map C.shearInverse ≤
        (ENNReal.ofReal 1)⁻¹ •
          (volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3) :=
      map_restrict_le_smul_restrict_of_differentiableOn volume (⊤ : Opens Euclid3).isOpen
        (C.differentiable_shearInverse hdiff).differentiableOn
        C.shearInverse_injective.injOn hmaps_top zero_lt_one
        (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
    have hac_inv := Measure.absolutelyContinuous_of_le_smul hmap_inv
    have hΨi_top : (Wkp.value 2 Ψi : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        fun x ↦ η (C.shearInverse x) * Wkp.value 2 u5 (C.shearInverse x) := by
      have h1 : (Wkp.value 2 Ψi : Euclid3 → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          fun x ↦ Wkp.value 2 u6 (C.shearInverse x) := by
        rw [wkp_value_two_eq_w1p Ψi, hΨi]
        have hcomp := W1p.value_compL_ae (mu := (volume : Measure Euclid3))
          (U := ⊤) (V := ⊤) C.shearInverse ENNReal.ofNat_ne_top
          (C.differentiable_shearInverse hdiff).differentiableOn
          C.shearInverse_injective.injOn hmaps_top
          (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
          (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x]) (Wkp.lowerOrder 1 u6)
        filter_upwards [hcomp] with x hx
        rw [hx, ← wkp_value_two_eq_w1p u6]
      exact h1.trans (ae_comp_of_map_absolutelyContinuous
        (C.shearHomeomorph hcont).continuous_invFun.aemeasurable hac_inv hu6)
    have hu5_low : ∀ᵐ v ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        v ∈ (lowerHalfSpace3 : Set Euclid3) → Wkp.value 2 u5 v = Wkp.value 2 u4 v := by
      have h := Wkp.value_restrictL_ae (le_top : lowerHalfSpace3 ≤ ⊤) 2 u5
      rw [hu5] at h
      have h' := (ae_restrict_iff' lowerHalfSpace3.isOpen.measurableSet).mp h
      exact ae_top_of_ae (h'.mono fun v hv hmem ↦ (hv hmem).symm)
    have hu4_top : ∀ᵐ v ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        v ∈ (lowerHalfSpace3 : Set Euclid3) →
          Wkp.value 2 u4 v = ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3).indicator
            (Wkp.value 2 u3) v :=
      ae_top_of_ae ((ae_restrict_iff' lowerHalfSpace3.isOpen.measurableSet).mp hu4)
    have hu3_top : ∀ᵐ v ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        v ∈ ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3) →
          Wkp.value 2 u3 v = ψ i (C.shearForward v) * Wkp.value 2 Φ_ext (C.shearForward v) :=
      ae_top_of_ae ((ae_restrict_iff' (box ⊓ lowerHalfSpace3).isOpen.measurableSet).mp hu3_val)
    have hcomp_all := ae_comp_of_map_absolutelyContinuous
      (C.shearHomeomorph hcont).continuous_invFun.aemeasurable hac_inv
      (hu5_low.and (hu4_top.and hu3_top))
    have hmono : ae ((volume : Measure Euclid3).restrict (Ω_ext : Set Euclid3)) ≤
        ae ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    filter_upwards [hΨi_top.filter_mono hmono, hcomp_all.filter_mono hmono,
      ae_restrict_mem Ω_ext.isOpen.measurableSet] with x hxΨ ⟨h5, h4, h3⟩ hxext
    rw [hxΨ]
    by_cases hbox : C.shearInverse x ∈ (box : Set Euclid3)
    · have hlow : C.shearInverse x ∈ (lowerHalfSpace3 : Set Euclid3) := by
        have hiff := (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
          d.matchesCylinder hbox).2.2
        rw [C.shearForward_shearInverse] at hiff
        exact hiff.mp hxext
      have hbl : C.shearInverse x ∈ ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3) :=
        ⟨hbox, hlow⟩
      have h5' : Wkp.value 2 u5 (C.shearInverse x) = Wkp.value 2 u4 (C.shearInverse x) :=
        h5 hlow
      have h4' : Wkp.value 2 u4 (C.shearInverse x) =
          ((box ⊓ lowerHalfSpace3 : Opens Euclid3) : Set Euclid3).indicator
            (Wkp.value 2 u3) (C.shearInverse x) := h4 hlow
      have h3' : Wkp.value 2 u3 (C.shearInverse x) =
          ψ i (C.shearForward (C.shearInverse x)) *
            Wkp.value 2 Φ_ext (C.shearForward (C.shearInverse x)) := h3 hbl
      rw [h5', h4', indicator_of_mem hbl, h3', C.shearForward_shearInverse]
      by_cases hxsupp : x ∈ tsupport (ψ i)
      · have hKmem : C.shearInverse x ∈ Ki := ⟨x, hxsupp, rfl⟩
        rw [interior_subset (hη_one hKmem), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hxsupp, zero_mul, mul_zero]
    · have hη0 : η (C.shearInverse x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hbox (hη_supp h))
      have hψ0 : ψ i x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h ↦ hbox (hKi_sub_box ⟨x, h, rfl⟩))
      rw [hη0, hψ0, zero_mul, zero_mul]
  choose Ψ_chart hΨ_chart using hchart_ext
  -- Step 5: Assemble the global `W^{2,2}(ℝ³)` extension.
  refine ⟨Ψ_out + Ψ_ext + ∑ i : Fin N, Ψ_chart i, ?_⟩
  refine Wkp.ext 2 (Lp.ext ?_)
  have hmono : ae ((volume : Measure Euclid3).restrict (Ω_ext : Set Euclid3)) ≤
      ae ((volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3)) :=
    ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
  have hsum_val : (Wkp.value 2 (∑ i : Fin N, Ψ_chart i) : Euclid3 → ℝ) =ᵐ[volume.restrict Ω_ext]
      fun x ↦ ∑ i : Fin N, Wkp.value 2 (Ψ_chart i) x :=
    (Wkp.value_finsetSum_ae 2 Finset.univ Ψ_chart).filter_mono hmono
  have hadd_val : (Wkp.value 2 (Ψ_out + Ψ_ext + ∑ i : Fin N, Ψ_chart i) : Euclid3 → ℝ)
      =ᵐ[volume.restrict Ω_ext]
      fun x ↦ Wkp.value 2 Ψ_out x + Wkp.value 2 Ψ_ext x +
        Wkp.value 2 (∑ i : Fin N, Ψ_chart i) x := by
    have h1 : (Wkp.value 2 (Ψ_out + Ψ_ext + ∑ i : Fin N, Ψ_chart i) : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        fun x ↦ Wkp.value 2 (Ψ_out + Ψ_ext) x + Wkp.value 2 (∑ i : Fin N, Ψ_chart i) x := by
      rw [Wkp.value_add]
      exact Lp.coeFn_add (Wkp.value 2 (Ψ_out + Ψ_ext)) (Wkp.value 2 (∑ i : Fin N, Ψ_chart i))
    have h2 : (Wkp.value 2 (Ψ_out + Ψ_ext) : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        fun x ↦ Wkp.value 2 Ψ_out x + Wkp.value 2 Ψ_ext x := by
      rw [Wkp.value_add]
      exact Lp.coeFn_add (Wkp.value 2 Ψ_out) (Wkp.value 2 Ψ_ext)
    filter_upwards [h1.filter_mono hmono, h2.filter_mono hmono] with x hx1 hx2
    rw [hx1, hx2]
  filter_upwards [Wkp.value_restrictL_ae (le_top : Ω_ext ≤ ⊤) 2
      (Ψ_out + Ψ_ext + ∑ i : Fin N, Ψ_chart i),
    hadd_val, hsum_val, hΨ_out.filter_mono hmono, hΨ_ext.filter_mono hmono,
    hsub_ext_ae, hw_χ, hw_ext, ae_all_iff.mpr hΨ_chart,
    ae_restrict_mem Ω_ext.isOpen.measurableSet]
    with x hres hadd hsum hout hext hsub hmulχ hmulext hchart hxext
  rw [hres, hadd, hsum, hout, hext, indicator_of_mem hxext, indicator_of_mem hxext,
    hsub, hmulχ, hmulext]
  have hsum_eq : ∑ i : Fin N, Wkp.value 2 (Ψ_chart i) x =
      (∑ i : Fin N, ψ i x) * Wkp.value 2 Φ_ext x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ hchart i
  rw [hsum_eq]
  have hψ_int0 : ψ_int x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hxext (subset_closure (hψ_int_supp h))
  have hpartx := hpart x
  rw [hψ_int0, add_zero] at hpartx
  calc Wkp.value 2 Φ_ext x - χ_tot x * Wkp.value 2 Φ_ext x +
        ψ_ext x * Wkp.value 2 Φ_ext x + (∑ i : Fin N, ψ i x) * Wkp.value 2 Φ_ext x
      = (1 - χ_tot x + ψ_ext x + ∑ i : Fin N, ψ i x) * Wkp.value 2 Φ_ext x := by ring
    _ = 1 * Wkp.value 2 Φ_ext x := by rw [hpartx]
    _ = Wkp.value 2 Φ_ext x := one_mul _

/-! ### Section 3: Zero-Trace Criterion from Exterior Vanishing (Pillar 3) -/

/-- A whole-space $W^{1,2}(\mathbb{R}^3)$ function vanishing almost everywhere outside
`upperHalfSpace3 = {v | 0 < v 2}` restricts into $W^{1,2}_0(\mathrm{upperHalfSpace3})$. -/
theorem restrictL_mem_w1p0Submodule_upperHalfSpace3
    (w : W1p (volume : Measure Euclid3) ⊤ 2)
    (hw : ∀ᵐ v ∂(volume : Measure Euclid3),
      v ∉ (upperHalfSpace3 : Set Euclid3) → W1p.value w v = 0) :
    W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) w ∈
      w1p0Submodule (volume : Measure Euclid3) upperHalfSpace3 2 := by
  let tr : ℝ → W1p (volume : Measure Euclid3) ⊤ 2 := fun s ↦
    W1p.translate (Omega := ⊤) (V := ⊤) (h := (-s) • chartVertVec) (fun _ _ ↦ trivial) w
  have htr_mem : ∀ s : ℝ, 0 < s →
      W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) (tr s) ∈
        w1p0Submodule (volume : Measure Euclid3) upperHalfSpace3 2 := by
    intro s hs
    let χ : Euclid3 → ℝ := fun v ↦ Real.smoothTransition ((2 / s) * v 2 - 1)
    have hproj : ContDiff ℝ ∞ (fun v : Euclid3 ↦ v 2) :=
      (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).contDiff
    have hχ_cd : ContDiff ℝ ∞ χ :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul hproj).sub contDiff_const)
    obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    let M : ℝ := max 1 ((2 / s) * max L 0)
    have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have hχM : ∀ v ∈ (⊤ : Opens Euclid3), |χ v| ≤ M := fun v _ ↦
      (Real.smoothTransition.abs_le_one _).trans (le_max_left _ _)
    have hχgM : ∀ v ∈ (⊤ : Opens Euclid3), ‖∇ χ v‖ ≤ M := fun v _ ↦ by
      have hfderiv : HasFDerivAt χ
          ((deriv Real.smoothTransition ((2 / s) * v 2 - 1) * (2 / s)) •
            (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) v := by
        have h1 : HasFDerivAt (fun y : Euclid3 ↦ (2 / s) * y 2 - 1)
            ((2 / s) • (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)) v :=
          (((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).hasFDerivAt
            (x := v)).const_mul (2 / s)).sub_const (1 : ℝ)
        have h2 : HasDerivAt Real.smoothTransition
            (deriv Real.smoothTransition ((2 / s) * v 2 - 1)) ((2 / s) * v 2 - 1) :=
          ((Real.smoothTransition.contDiff (n := (1 : ℕ))).differentiable one_ne_zero _).hasDerivAt
        have h3 := h2.comp_hasFDerivAt v h1
        refine h3.congr_fderiv ?_
        ext y
        simp [mul_assoc]
      rw [gradient, LinearIsometryEquiv.norm_map, hfderiv.fderiv, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by positivity : 0 < 2 / s)]
      have hproj_norm : ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          simpa using PiLp.norm_apply_le y (2 : Fin 3)
      have hderiv_le : |deriv Real.smoothTransition ((2 / s) * v 2 - 1)| ≤ max L 0 :=
        (by simpa [Real.norm_eq_abs] using hL ((2 / s) * v 2 - 1) :
          |deriv Real.smoothTransition ((2 / s) * v 2 - 1)| ≤ L).trans (le_max_left L 0)
      calc (|deriv Real.smoothTransition ((2 / s) * v 2 - 1)| * (2 / s)) *
            ‖(EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)‖
          ≤ (max L 0 * (2 / s)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hderiv_le (by positivity)) hproj_norm
              (norm_nonneg _) (by positivity)
        _ = (2 / s) * max L 0 := by ring
        _ ≤ M := le_max_right _ _
    have hts : tsupport χ ⊆ (upperHalfSpace3 : Set Euclid3) := by
      have hsub : Function.support χ ⊆ {v : Euclid3 | s / 2 ≤ v 2} := fun v hv ↦ by
        by_contra hlt
        have hlt' : v 2 < s / 2 := not_le.mp hlt
        have hle : (2 / s) * v 2 - 1 ≤ 0 := by
          have h1 : (2 / s) * v 2 ≤ (2 / s) * (s / 2) :=
            mul_le_mul_of_nonneg_left hlt'.le (by positivity)
          have h2 : (2 / s) * (s / 2) = 1 := by field_simp
          linarith
        exact hv (Real.smoothTransition.zero_of_nonpos hle)
      have hclosed : IsClosed {v : Euclid3 | s / 2 ≤ v 2} :=
        isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous
      exact (closure_minimal hsub hclosed).trans fun v (hv : s / 2 ≤ v 2) ↦
        show (0 : ℝ) < v 2 by linarith
    have hmul_eq : W1p.contDiffSMul χ hχ_cd hM hχM hχgM (tr s) = tr s := by
      refine W1p.ext_value (Lp.ext ?_)
      have hval_tr : (W1p.value (tr s) : Euclid3 → ℝ) =ᵐ[volume]
          fun v ↦ W1p.value w (v + (-s) • chartVertVec) :=
        ae_of_ae_top (W1p.value_translate_ae (Omega := ⊤) (V := ⊤) (h := (-s) • chartVertVec)
          (fun _ _ ↦ trivial) w)
      have hshift_zero := (measurePreserving_add_right (volume : Measure Euclid3)
        ((-s) • chartVertVec)).quasiMeasurePreserving.ae hw
      filter_upwards [W1p.value_contDiffSMul_ae hχ_cd hM hχM hχgM (tr s),
        ae_restrict_of_ae hval_tr, ae_restrict_of_ae hshift_zero] with v h1 h2 h3
      rw [h1, h2, smul_eq_mul]
      by_cases hvs : s ≤ v 2
      · have hge : 1 ≤ (2 / s) * v 2 - 1 := by
          have h1 : (2 / s) * s ≤ (2 / s) * v 2 := mul_le_mul_of_nonneg_left hvs (by positivity)
          have h2 : (2 / s) * s = 2 := by field_simp
          linarith
        rw [show χ v = 1 from Real.smoothTransition.one_of_one_le hge, one_mul]
      · have hnot : v + (-s) • chartVertVec ∉ (upperHalfSpace3 : Set Euclid3) := by
          change ¬ (0 < (v + (-s) • chartVertVec) 2)
          simp only [PiLp.add_apply, PiLp.smul_apply, chartVertVec_apply, ↓reduceIte,
            smul_eq_mul, mul_one, not_lt]
          linarith [not_le.mp hvs]
        rw [h3 hnot, mul_zero]
    have hmem := W1p.restrictL_contDiffSMul_mem_w1p0Submodule (by simp) hχ_cd hM hχM hχgM hts (tr s)
    rwa [hmul_eq] at hmem
  have hg : Continuous fun s : ℝ ↦ (-s) • chartVertVec := continuous_neg.smul continuous_const
  have hcont : Continuous tr :=
    ((Wkp.continuous_translate (by simp) 1 w).comp hg).congr fun s ↦
      Wkp.translate_one_eq_W1p_translate _ w
  have h0 : tr 0 = w :=
    (Wkp.translate_one_eq_W1p_translate ((-(0 : ℝ)) • chartVertVec) w).symm.trans <| by
      rw [neg_zero, zero_smul]
      exact Wkp.translate_zero 1 w
  have htend := ((W1p.restrictL (U := upperHalfSpace3) le_top).continuous.comp hcont).tendsto 0
    |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  dsimp only [Function.comp_def] at htend
  rw [h0] at htend
  exact (w1p0Submodule volume upperHalfSpace3 2).isClosed.mem_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun s hs ↦ htr_mem s hs)

private lemma contDiffSMul_mem_w1p0Submodule_of_chart {Ω : Set Euclid3} {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) (hopen : IsOpen Ω)
    (d : C11BoundaryChart r₀ M Ω)
    (P : W1p (volume : Measure Euclid3) ⊤ 2)
    (hzero : ∀ᵐ x ∂(volume : Measure Euclid3), x ∈ (closure Ω)ᶜ → W1p.value P x = 0)
    {ψ : Euclid3 → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ d.chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3))
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ) (hψM : ∀ x, |ψ x| ≤ Mψ) (hgM : ∀ x, ‖∇ ψ x‖ ≤ Mψ) :
    W1p.contDiffSMul ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (W1p.restrictL (le_top : (⟨Ω, hopen⟩ : Opens Euclid3) ≤ ⊤) P) ∈
      w1p0Submodule (volume : Measure Euclid3) ⟨Ω, hopen⟩ 2 := by
  let Ω_open : Opens Euclid3 := ⟨Ω, hopen⟩
  let C := d.chart
  have hdiff : Differentiable ℝ C.profile := d.contDiff.differentiable one_ne_zero
  have hcont : Continuous C.profile := d.contDiff.continuous
  let box : Opens Euclid3 := shearBox r₀ M
  let Vbox : Opens Euclid3 :=
    ⟨C.shearForward '' (box : Set Euclid3), (C.shearHomeomorph hcont).isOpenMap _ box.isOpen⟩
  let Pψ : W1p (volume : Measure Euclid3) ⊤ 2 :=
    W1p.contDiffSMul ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) P
  have hmaps_top_fwd : MapsTo C.shearForward ((⊤ : Opens Euclid3) : Set Euclid3)
      ((⊤ : Opens Euclid3) : Set Euclid3) := fun _ _ ↦ trivial
  let Q : W1p (volume : Measure Euclid3) ⊤ 2 :=
    W1p.compL C.shearForward ENNReal.ofNat_ne_top
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_top_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) Pψ
  have hmap_fwd : ((volume : Measure Euclid3).restrict
      ((⊤ : Opens Euclid3) : Set Euclid3)).map C.shearForward ≤
      (ENNReal.ofReal 1)⁻¹ •
        (volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3) :=
    map_restrict_le_smul_restrict_of_differentiableOn volume (⊤ : Opens Euclid3).isOpen
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_top_fwd zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v])
  have hac_fwd := Measure.absolutelyContinuous_of_le_smul hmap_fwd
  have hQ_val : (W1p.value Q : Euclid3 → ℝ) =ᵐ[volume]
      fun v ↦ ψ (C.shearForward v) * W1p.value P (C.shearForward v) := by
    have h1 := W1p.value_compL_ae (mu := (volume : Measure Euclid3)) (U := ⊤) (V := ⊤)
      C.shearForward ENNReal.ofNat_ne_top
      (C.differentiable_shearForward hdiff).differentiableOn
      C.shearForward_injective.injOn hmaps_top_fwd
      (fun v _ ↦ C.norm_fderiv_shearForward_le hdiff d.fderiv_le v) zero_lt_one
      (fun v _ ↦ by rw [C.abs_det_fderiv_shearForward hdiff v]) Pψ
    have h2 := ae_comp_of_map_absolutelyContinuous
      (C.shearHomeomorph hcont).continuous_toFun.aemeasurable hac_fwd
      (W1p.value_contDiffSMul_ae hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x) P)
    exact ae_of_ae_top (h1.trans h2)
  have hzero_pull : ∀ᵐ v ∂(volume : Measure Euclid3),
      C.shearForward v ∈ (closure Ω)ᶜ → W1p.value P (C.shearForward v) = 0 :=
    ae_of_ae_top (ae_comp_of_map_absolutelyContinuous
      (C.shearHomeomorph hcont).continuous_toFun.aemeasurable hac_fwd (ae_top_of_ae hzero))
  have hvol0 : ∀ᵐ v ∂(volume : Measure Euclid3), v 2 ≠ 0 := by
    rw [ae_iff]
    simpa using volume_hyperplane3_eq_zero
  have hQ_zero : ∀ᵐ v ∂(volume : Measure Euclid3),
      v ∉ (upperHalfSpace3 : Set Euclid3) → W1p.value Q v = 0 := by
    filter_upwards [hQ_val, hzero_pull, hvol0] with v hv hzp hne hvnot
    rw [hv]
    have hvneg : v 2 < 0 := lt_of_le_of_ne (not_lt.mp hvnot) hne
    by_cases hvbox : v ∈ (box : Set Euclid3)
    · have hex : C.shearForward v ∈ (closure Ω)ᶜ :=
        (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
          d.matchesCylinder hvbox).2.2.mpr hvneg
      rw [hzp hex, mul_zero]
    · have hxnot : C.shearForward v ∉ tsupport ψ := fun h ↦ by
        obtain ⟨w, hw, hwx⟩ := hψ_supp h
        have hvw : v = w := C.shearForward_injective hwx.symm
        exact hvbox (hvw ▸ closure_shearSmallBox_subset_shearBox hr₀ hM.le (subset_closure hw))
      rw [image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
  have hQ_w0 : W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) Q ∈
      w1p0Submodule (volume : Measure Euclid3) upperHalfSpace3 2 :=
    restrictL_mem_w1p0Submodule_upperHalfSpace3 Q hQ_zero
  let Ki : Set Euclid3 := C.shearInverse '' tsupport ψ
  have hKi_cpt : IsCompact Ki :=
    hψ_cpt.isCompact.image (C.shearHomeomorph hcont).continuous_invFun
  have hKi_sub_box : Ki ⊆ (box : Set Euclid3) := by
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hψ_supp hx
    have hvw : C.shearInverse x = w := by rw [← hwx, C.shearInverse_shearForward]
    rw [hvw]
    exact closure_shearSmallBox_subset_shearBox hr₀ hM.le (subset_closure hw)
  have hQ_van : ∀ᵐ v ∂(volume : Measure Euclid3).restrict upperHalfSpace3,
      v ∉ Ki → W1p.value (W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) Q) v = 0 := by
    filter_upwards [W1p.value_restrictL_ae (le_top : upperHalfSpace3 ≤ ⊤) Q,
      ae_restrict_of_ae hQ_val] with v h1 h2 hvK
    rw [h1, h2]
    have hxnot : C.shearForward v ∉ tsupport ψ := fun hx ↦
      hvK ⟨C.shearForward v, hx, C.shearInverse_shearForward v⟩
    rw [image_eq_zero_of_notMem_tsupport hxnot, zero_mul]
  have hR_w0 : W1p.restrictL (inf_le_left : upperHalfSpace3 ⊓ box ≤ upperHalfSpace3)
      (W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) Q) ∈
      w1p0Submodule (volume : Measure Euclid3) (upperHalfSpace3 ⊓ box) 2 :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hKi_cpt hKi_sub_box hQ_w0 hQ_van
  have hpre_eq : ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3) =
      C.shearInverse ⁻¹' ((upperHalfSpace3 ⊓ box : Opens Euclid3) : Set Euclid3) := by
    ext x
    simp only [Opens.coe_inf, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hxΩ, v, hvbox, rfl⟩
      rw [C.shearInverse_shearForward]
      exact ⟨(C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
        d.matchesCylinder hvbox).1.mp hxΩ, hvbox⟩
    · rintro ⟨hup, hbox⟩
      refine ⟨?_, C.shearInverse x, hbox, C.shearForward_shearInverse x⟩
      have hiff := (C.shearForward_mem_iff hr₀ hM.le hopen d.profile_zero d.profile_lip
        d.matchesCylinder hbox).1
      rw [C.shearForward_shearInverse] at hiff
      exact hiff.mpr hup
  have hmaps_inv : MapsTo C.shearInverse ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3)
      ((upperHalfSpace3 ⊓ box : Opens Euclid3) : Set Euclid3) := fun x hx ↦
    (Set.ext_iff.mp hpre_eq x).mp hx
  let R : W1p (volume : Measure Euclid3) (upperHalfSpace3 ⊓ box) 2 :=
    W1p.restrictL (inf_le_left : upperHalfSpace3 ⊓ box ≤ upperHalfSpace3)
      (W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) Q)
  let S_i : W1p (volume : Measure Euclid3) (Ω_open ⊓ Vbox) 2 :=
    W1p.compL C.shearInverse ENNReal.ofNat_ne_top
      (C.differentiable_shearInverse hdiff).differentiableOn
      C.shearInverse_injective.injOn hmaps_inv
      (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
      (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x]) R
  have hS_w0 : S_i ∈ w1p0Submodule (volume : Measure Euclid3) (Ω_open ⊓ Vbox) 2 :=
    W1p.compL_mem_w1p0Submodule C.shearInverse ENNReal.ofNat_ne_top _ _ _ _ _ _
      (C.isProperMap_shearInverse hcont) hpre_eq hR_w0
  let E_i : W1p0 (volume : Measure Euclid3) Ω_open 2 :=
    W1p0.extendByZeroL (inf_le_left : Ω_open ⊓ Vbox ≤ Ω_open) ⟨S_i, hS_w0⟩
  have hEq : W1p.contDiffSMul ψ hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
      (W1p.restrictL (le_top : Ω_open ≤ ⊤) P) =
      (E_i : W1p (volume : Measure Euclid3) Ω_open 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmap_inv : ((volume : Measure Euclid3).restrict (Ω_open ⊓ Vbox : Opens Euclid3)).map
        C.shearInverse ≤ (ENNReal.ofReal 1)⁻¹ •
          (volume : Measure Euclid3).restrict (upperHalfSpace3 ⊓ box) :=
      map_restrict_le_smul_restrict_of_differentiableOn volume (Ω_open ⊓ Vbox).isOpen
        (C.differentiable_shearInverse hdiff).differentiableOn
        C.shearInverse_injective.injOn hmaps_inv zero_lt_one
        (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x])
    have hac_inv := Measure.absolutelyContinuous_of_le_smul hmap_inv
    have hR_val : (W1p.value R : Euclid3 → ℝ) =ᵐ[volume.restrict (upperHalfSpace3 ⊓ box)]
        fun v ↦ ψ (C.shearForward v) * W1p.value P (C.shearForward v) := by
      filter_upwards [W1p.value_restrictL_ae
          (inf_le_left : upperHalfSpace3 ⊓ box ≤ upperHalfSpace3)
          (W1p.restrictL (le_top : upperHalfSpace3 ≤ ⊤) Q),
        ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left : (upperHalfSpace3 : Set Euclid3) ∩ box ⊆ upperHalfSpace3)
          (W1p.value_restrictL_ae (le_top : upperHalfSpace3 ≤ ⊤) Q),
        ae_restrict_of_ae hQ_val] with v h1 h2 h3
      rw [h1, h2, h3]
    have hS_val : (W1p.value S_i : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω_open ⊓ Vbox)]
        fun x ↦ ψ x * W1p.value P x := by
      have hcomp := W1p.value_compL_ae (mu := (volume : Measure Euclid3))
        (U := Ω_open ⊓ Vbox) (V := upperHalfSpace3 ⊓ box) C.shearInverse ENNReal.ofNat_ne_top
        (C.differentiable_shearInverse hdiff).differentiableOn
        C.shearInverse_injective.injOn hmaps_inv
        (fun x _ ↦ C.norm_fderiv_shearInverse_le hdiff d.fderiv_le x) zero_lt_one
        (fun x _ ↦ by rw [C.abs_det_fderiv_shearInverse hdiff x]) R
      filter_upwards [hcomp, ae_comp_of_map_absolutelyContinuous
          (C.shearHomeomorph hcont).continuous_invFun.aemeasurable hac_inv hR_val] with x h1 h2
      have h2' : W1p.value R (C.shearInverse x) =
          ψ (C.shearForward (C.shearInverse x)) *
            W1p.value P (C.shearForward (C.shearInverse x)) := h2
      rw [h1, h2', C.shearForward_shearInverse]
    have hE_val : (W1p.value (E_i : W1p (volume : Measure Euclid3) Ω_open 2) : Euclid3 → ℝ) =ᵐ[
        volume.restrict (Ω_open : Set Euclid3)]
        ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3).indicator (W1p.value S_i) := by
      rw [W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ ℝ (Ω_open ⊓ Vbox).isOpen.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr inf_le_left) (W1p.value S_i)
    have hS_on : ∀ᵐ x ∂(volume : Measure Euclid3).restrict (Ω_open : Set Euclid3),
        x ∈ ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3) →
          W1p.value S_i x = ψ x * W1p.value P x :=
      ae_restrict_of_ae ((ae_restrict_iff' (Ω_open ⊓ Vbox).isOpen.measurableSet).mp hS_val)
    filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hMψ (fun x _ ↦ hψM x) (fun x _ ↦ hgM x)
        (W1p.restrictL (le_top : Ω_open ≤ ⊤) P),
      W1p.value_restrictL_ae (le_top : Ω_open ≤ ⊤) P, hE_val, hS_on,
      ae_restrict_mem Ω_open.isOpen.measurableSet] with x hmul hres hE hS hxΩ
    rw [hmul, hres, hE, smul_eq_mul]
    by_cases hxV : x ∈ (Vbox : Set Euclid3)
    · have hmem : x ∈ ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3) := ⟨hxΩ, hxV⟩
      rw [indicator_of_mem hmem, hS hmem]
    · have hnot : x ∉ ((Ω_open ⊓ Vbox : Opens Euclid3) : Set Euclid3) := fun h ↦ hxV h.2
      have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        obtain ⟨w, hw, rfl⟩ := hψ_supp h
        exact hxV ⟨w, closure_shearSmallBox_subset_shearBox hr₀ hM.le (subset_closure hw), rfl⟩
      rw [indicator_of_notMem hnot, hψ0, zero_mul]
  rw [hEq]
  exact E_i.2

/-- **Pillar 3 (Zero-trace criterion from exterior vanishing)**: any `P ∈ W^{1,2}(ℝ³)` vanishing
almost everywhere on `(closure Ω)ᶜ` restricts into `W^{1,2}_0(Ω)` on a bounded $C^{1,1}$ domain. -/
theorem restrictL_mem_w1p0Submodule_of_ae_zero_exterior {Ω : Set Euclid3} {r₀ M : ℝ}
    (hbdd : Bornology.IsBounded Ω) (hC11 : HasCkHolderBoundary 1 1 r₀ M Ω)
    (P : W1p (volume : Measure Euclid3) ⊤ 2)
    (hzero : ∀ᵐ x ∂(volume : Measure Euclid3), x ∈ (closure Ω)ᶜ → W1p.value P x = 0) :
    W1p.restrictL (le_top : (⟨Ω, hC11.isOpen⟩ : Opens Euclid3) ≤ ⊤) P ∈
      w1p0Submodule (volume : Measure Euclid3) ⟨Ω, hC11.isOpen⟩ 2 := by
  let Ω_open : Opens Euclid3 := ⟨Ω, hC11.isOpen⟩
  obtain ⟨_, _, _, _, hr₀, hM, hopen, _⟩ := hasCkHolderBoundary_iff.mp hC11
  obtain ⟨N, charts, hcov_F⟩ := exists_finite_c11_boundary_cover hbdd hC11
  let U : Option (Fin N) → Set Euclid3 := fun a ↦
    match a with
    | none => Ω
    | some i => (charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3)
  have hUo : ∀ a, IsOpen (U a) := by
    rintro (_ | i)
    · exact hopen
    · exact ((charts i).chart.shearHomeomorph (charts i).contDiff.continuous).isOpenMap _
        (shearSmallBox r₀ M).isOpen
  have hUb : ∀ a, Bornology.IsBounded (U a) := by
    rintro (_ | i)
    · exact hbdd
    · have hbox_cpt : IsCompact ((charts i).chart.shearForward ''
          closure (shearSmallBox r₀ M : Set Euclid3)) :=
        (isCompact_closure_shearSmallBox hr₀ hM.le).image
          ((charts i).chart.shearHomeomorph (charts i).contDiff.continuous).continuous_toFun
      exact hbox_cpt.isBounded.subset (image_mono subset_closure)
  have hUc : closure Ω ⊆ ⋃ a, U a := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxF : x ∈ frontier Ω := by
        rw [frontier, hopen.interior_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov_F hxF)
      exact mem_iUnion.mpr ⟨some i, hi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Euclid3)
    isClosed_closure U hUo hUc
  let ψ₀ : Euclid3 → ℝ := ρ none
  let ψ : Fin N → Euclid3 → ℝ := fun i ↦ ρ (some i)
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ := (ρ none).contMDiff.contDiff
  have hψ₀_cpt : HasCompactSupport ψ₀ :=
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb none).subset (hρ none))
  have hψ₀_supp : tsupport ψ₀ ⊆ Ω := hρ none
  have hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i ↦ (ρ (some i)).contMDiff.contDiff
  have hψ_cpt : ∀ i, HasCompactSupport (ψ i) := fun i ↦
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb (some i)).subset (hρ (some i)))
  have hψ_supp : ∀ i, tsupport (ψ i) ⊆
      (charts i).chart.shearForward '' (shearSmallBox r₀ M : Set Euclid3) :=
    fun i ↦ hρ (some i)
  obtain ⟨M₀, hM₀, hψ₀M, hgM₀⟩ :=
    (hψ₀_cd.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ₀_cpt
  have hbound_i : ∀ i, ∃ Mi : ℝ, 0 ≤ Mi ∧ (∀ x, |ψ i x| ≤ Mi) ∧ (∀ x, ‖∇ (ψ i) x‖ ≤ Mi) :=
    fun i ↦ ((hψ_cd i).of_le (by simp)).exists_abs_le_and_norm_gradient_le (hψ_cpt i)
  choose Mi hMi hψiM hgiM using hbound_i
  let P_Ω : W1p (volume : Measure Euclid3) Ω_open 2 := W1p.restrictL le_top P
  have hsplit : P_Ω =
      W1p.contDiffSMul ψ₀ hψ₀_cd hM₀ (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) P_Ω +
      ∑ i : Fin N, W1p.contDiffSMul (ψ i) (hψ_cd i) (hMi i)
        (fun x _ ↦ hψiM i x) (fun x _ ↦ hgiM i x) P_Ω := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_add_ae
        (W1p.contDiffSMul ψ₀ hψ₀_cd hM₀ (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) P_Ω)
        (∑ i : Fin N, W1p.contDiffSMul (ψ i) (hψ_cd i) (hMi i)
          (fun x _ ↦ hψiM i x) (fun x _ ↦ hgiM i x) P_Ω),
      W1p.value_contDiffSMul_ae hψ₀_cd hM₀ (fun x _ ↦ hψ₀M x) (fun x _ ↦ hgM₀ x) P_Ω,
      W1p.value_finsetSum_ae Finset.univ (fun i : Fin N ↦
        W1p.contDiffSMul (ψ i) (hψ_cd i) (hMi i) (fun x _ ↦ hψiM i x) (fun x _ ↦ hgiM i x) P_Ω),
      ae_all_iff.mpr fun i ↦ W1p.value_contDiffSMul_ae (hψ_cd i) (hMi i)
        (fun x _ ↦ hψiM i x) (fun x _ ↦ hgiM i x) P_Ω,
      ae_restrict_mem Ω_open.isOpen.measurableSet] with x hadd h0 hsum hi hxΩ
    rw [hadd, Pi.add_apply, h0, hsum]
    have h1 := ρ.sum_eq_one (subset_closure hxΩ)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at h1
    simp only [hi, smul_eq_mul, ← Finset.sum_mul, ← add_mul]
    rw [show ψ₀ x + ∑ i : Fin N, ψ i x = 1 from h1, one_mul]
  change P_Ω ∈ w1p0Submodule (volume : Measure Euclid3) Ω_open 2
  rw [hsplit]
  refine add_mem (W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp)
    hψ₀_cd hM₀ _ _ hψ₀_cpt hψ₀_supp P_Ω) (Submodule.sum_mem _ fun i _ ↦ ?_)
  exact contDiffSMul_mem_w1p0Submodule_of_chart hr₀ hM hopen (charts i) P hzero
    (hψ_cd i) (hψ_cpt i) (hψ_supp i) (hMi i) (hψiM i) (hgiM i)

end MeasureTheory
