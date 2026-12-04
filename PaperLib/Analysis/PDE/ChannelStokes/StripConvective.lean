module

public import PaperLib.Analysis.PDE.ChannelStokes.StripEmbeddings

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Channel Strip Convective Bilinear Operators and Sharp Estimates

Coordinate partial derivatives `∂_i : H^2(Ω) → H^1(Ω)` and convective bilinear operators
`(u · ∇) w` on unit channel slices, global `L^2(S)`, and uniformly local `𝕏^0(S)`, together
with their translation-invariant sharp bounds.

## Main declarations

* `partialDerivW1p`, `value_partialDerivW1p_ae`, `norm_partialDerivW1p_le`: coordinate partial
  derivatives `∂_i w ∈ H^1(Ω)` of `w ∈ H^2(Ω)`.
* `convectiveSlice`, `convectiveSlice_ae`, `convectiveConst`, `norm_convectiveSlice_le`,
  `norm_convectiveSlice_h2_le`: unit-slice convective product `(u · ∇) w ∈ L^2(S_{a,a+1})` and
  translation-invariant `H^1 × H^2 → L^2` / `H^2 × H^2 → L^2` bounds.
* `convectiveGlobal`, `convectiveGlobal_ae`, `norm_convectiveGlobal_le`, `convectiveGlobalVec`,
  `norm_convectiveGlobalVec_le`: global convective product `(u · ∇) w ∈ L^2(S)`.
* `convectiveUniformLocal`, `slice_convectiveUniformLocal`, `norm_convectiveUniformLocal_le`,
  `norm_convectiveUniformLocal_h2_le`, `convectiveUniformLocalVec`,
  `norm_convectiveUniformLocalVec_le`: uniformly local convective product
  `(u · ∇) w ∈ 𝕏^0(S)`.
-/

public section

noncomputable section

namespace TauCeti.PDE.ChannelStokes

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Private Measure & Gluing Utilities -/

section Helpers

private theorem channelBox_mono_nat' {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    channelBox (n₁ + 1 : ℝ) ≤ channelBox (n₂ + 1 : ℝ) := by
  have hle : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.2 h
  exact channelSlice_mono (by linarith) (by linarith)

private theorem grad_restrictL_ae {U V : Opens (EuclideanSpace ℝ (Fin 2))} (hUV : U ≤ V)
    (u : Wkp volume V 2 1) :
    (W1p.gradient (Wkp.restrictL hUV 1 u) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      =ᵐ[volume.restrict (U : Set _)] W1p.gradient u := by
  have h := Wkp.iteratedGradient_restrictL_ae hUV 0 u
  simpa only [Wkp.iteratedGradient_zero] using h

end Helpers

/-! ### Section 2b: Convective Bilinear Operators & Bounds -/

section Convective

/-- Coordinate partial derivative `∂_i w ∈ H^1(Ω)` of `w ∈ H^2(Ω)`. -/
def partialDerivW1p {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (w : Wkp volume Ω 2 2) : W1p volume Ω 2 := by
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let gradW1 : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)
  let valMem : MemLp (fun x ↦ P (gradW1 x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := P.comp_memLp gradW1
  let Riesz : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) ℝ P)
  let hessW2 : Lp (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Wkp.iteratedGradient 1 w
  let gradMem : MemLp (fun x ↦ Riesz (hessW2 x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := Riesz.comp_memLp hessW2
  have hweak : HasWeakFDerivOn volume Ω (valMem.toLp _)
      (fun x ↦ innerSL ℝ (gradMem.toLp _ x)) := by
    have h0 := (Wkp.hasWeakFDerivOn_iteratedGradient 0 w).clm_comp P
    refine (h0.congr_ae valMem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [gradMem.coeFn_toLp] with x hx
    rw [hx]
    ext v
    simp [Riesz, hessW2, innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
  exact W1p.mk (valMem.toLp _) (gradMem.toLp _) hweak

theorem value_partialDerivW1p_ae {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (w : Wkp volume Ω 2 2) :
    (W1p.value (partialDerivW1p i w) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (W1p.gradient (Wkp.lowerOrder 1 w) x) i := by
  unfold partialDerivW1p
  rw [W1p.value_mk]
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let gradW1 : Lp (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)
  have h := (P.comp_memLp gradW1).coeFn_toLp
  refine h.trans (Eventually.of_forall fun x ↦ ?_)
  change (gradW1 x) i = (W1p.gradient (Wkp.lowerOrder 1 w) x) i
  rw [show gradW1 = W1p.gradient (Wkp.lowerOrder 1 w) from Wkp.iteratedGradient_zero _]

theorem norm_partialDerivW1p_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (i : Fin 2)
    (w : Wkp volume Ω 2 2) : ‖partialDerivW1p i w‖ ≤ ‖w‖ := by
  have hv : ‖W1p.value (partialDerivW1p i w)‖ ≤ ‖Wkp.lowerOrder 1 w‖ := by
    have h1 :
        ‖W1p.value (partialDerivW1p i w)‖ ≤ ‖W1p.gradient (Wkp.lowerOrder 1 w)‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
          ((value_partialDerivW1p_ae i w).mono fun x hx ↦ by
            rw [hx]; exact PiLp.norm_apply_le _ i))
    exact h1.trans (W1p.norm_gradient_le (Wkp.lowerOrder 1 w))
  have hg : ‖W1p.gradient (partialDerivW1p i w)‖ ≤ ‖Wkp.iteratedGradient 1 w‖ := by
    let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
    let Riesz : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2)) ℝ P)
    let hessW2 : Lp (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
      Wkp.iteratedGradient 1 w
    have hgm : (W1p.gradient (partialDerivW1p i w) : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))]
        fun x ↦ Riesz (hessW2 x) := by
      unfold partialDerivW1p; rw [W1p.gradient_mk]
      exact (Riesz.comp_memLp hessW2).coeFn_toLp
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (hgm.mono fun x hx ↦ ?_))
    rw [hx]
    have hp : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v ↦ by
      rw [one_mul]; exact PiLp.norm_apply_le v i
    change ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
        (P.comp (hessW2 x))‖ ≤ ‖hessW2 x‖
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  have hsq1 := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (partialDerivW1p i w)
  have hsq2 := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 w
  have hv2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hv
  have hg2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hg
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

private theorem memLp_mul_two_of_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun x ↦ f x * g x) 2 μ ∧
      eLpNorm (fun x ↦ f x * g x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]; norm_num
    rw [h4, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hle : eLpNorm (fun x ↦ f x * g x) 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ := by
    simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm (p := 4) (q := 4) (r := 2) (fun a b : ℝ ↦ a * b) 1
        continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simp [nnNorm_mul])
  have hlt : eLpNorm (fun x ↦ f x * g x) 2 μ < (∞ : ℝ≥0∞) :=
    hle.trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top)
  exact ⟨memLp_iff.2 hlt, hle⟩

private theorem memLp_convectiveSlice (a : ℝ)
    (u : Fin 2 → W1p volume (channelSlice a (a + 1)) 2)
    (w : Wkp volume (channelSlice a (a + 1)) 2 2) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 2
      (volume.restrict (channelSlice a (a + 1) : Set _)) := by
  have hterm (i : Fin 2) :
      MemLp (fun p ↦ W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 2
        (volume.restrict (channelSlice a (a + 1) : Set _)) := by
    have hu4 : MemLp (W1p.value (u i)) 4 (volume.restrict (channelSlice a (a + 1) : Set _)) :=
      (Lp.memLp (sliceH1ToL4 a (u i))).ae_eq (sliceH1ToL4_ae a (u i))
    have hw4 : MemLp (fun p ↦ (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 4
        (volume.restrict (channelSlice a (a + 1) : Set _)) :=
      (Lp.memLp (sliceH1ToL4 a (partialDerivW1p i w))).ae_eq
        ((sliceH1ToL4_ae a (partialDerivW1p i w)).trans (value_partialDerivW1p_ae i w))
    exact (memLp_mul_two_of_four hu4 hw4).1
  rw [show (fun p ↦ ∑ i : Fin 2, W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) =
    fun p ↦ W1p.value (u 0) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 0 +
      W1p.value (u 1) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 1 by
    ext p; exact Fin.sum_univ_two _]
  exact (hterm 0).add (hterm 1)

/-- Convective product `(u · ∇) w ∈ L^2(S_{a,a+1})` on a unit channel slice. -/
def convectiveSlice (a : ℝ)
    (u : Fin 2 → W1p volume (channelSlice a (a + 1)) 2)
    (w : Wkp volume (channelSlice a (a + 1)) 2 2) :
    Lp ℝ 2 (volume.restrict (channelSlice a (a + 1) : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_convectiveSlice a u w).toLp _

theorem convectiveSlice_ae (a : ℝ)
    (u : Fin 2 → W1p volume (channelSlice a (a + 1)) 2)
    (w : Wkp volume (channelSlice a (a + 1)) 2 2) :
    (convectiveSlice a u w : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)]
      fun p ↦ ∑ i : Fin 2, W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i :=
  (memLp_convectiveSlice a u w).coeFn_toLp

/-- Translation-invariant convective constant `2 * ‖sliceH1ToL4Zero‖^2`. -/
def convectiveConst : ℝ := 2 * ‖sliceH1ToL4Zero‖ ^ 2

theorem convectiveConst_nonneg : 0 ≤ convectiveConst := by unfold convectiveConst; positivity

/-- **Translation-invariant unit-slice convective bound (`H^1 × H^2 → L^2`)**, with constant
`convectiveConst` independent of `a : ℝ`. -/
theorem norm_convectiveSlice_le (a : ℝ)
    (u : Fin 2 → W1p volume (channelSlice a (a + 1)) 2)
    (w : Wkp volume (channelSlice a (a + 1)) 2 2) :
    ‖convectiveSlice a u w‖ ≤ convectiveConst * ‖u‖ * ‖w‖ := by
  have hterm (i : Fin 2) :
      eLpNorm (fun p ↦ W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 2
          (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
        ENNReal.ofReal (‖sliceH1ToL4Zero‖ ^ 2 * ‖u‖ * ‖w‖) := by
    have hu4 : MemLp (W1p.value (u i)) 4 (volume.restrict (channelSlice a (a + 1) : Set _)) :=
      (Lp.memLp (sliceH1ToL4 a (u i))).ae_eq (sliceH1ToL4_ae a (u i))
    have hw4 : MemLp (fun p ↦ (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 4
        (volume.restrict (channelSlice a (a + 1) : Set _)) :=
      (Lp.memLp (sliceH1ToL4 a (partialDerivW1p i w))).ae_eq
        ((sliceH1ToL4_ae a (partialDerivW1p i w)).trans (value_partialDerivW1p_ae i w))
    have hmul := (memLp_mul_two_of_four hu4 hw4).2
    have h1 : eLpNorm (W1p.value (u i)) 4 (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
        ENNReal.ofReal (‖sliceH1ToL4Zero‖ * ‖u‖) := by
      have heq : eLpNorm (W1p.value (u i)) 4 (volume.restrict (channelSlice a (a + 1) : Set _)) =
          ‖sliceH1ToL4 a (u i)‖ₑ := by
        rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (sliceH1ToL4_ae a (u i)).symm
      rw [heq, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sliceH1ToL4_le a (u i)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg sliceH1ToL4Zero)))
    have h2 : eLpNorm (fun p ↦ (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 4
        (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
        ENNReal.ofReal (‖sliceH1ToL4Zero‖ * ‖w‖) := by
      have heq : eLpNorm (fun p ↦ (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 4
            (volume.restrict (channelSlice a (a + 1) : Set _)) =
          ‖sliceH1ToL4 a (partialDerivW1p i w)‖ₑ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae
          ((sliceH1ToL4_ae a (partialDerivW1p i w)).trans (value_partialDerivW1p_ae i w)).symm
      rw [heq, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sliceH1ToL4_le a (partialDerivW1p i w)).trans
        (mul_le_mul_of_nonneg_left (norm_partialDerivW1p_le i w) (norm_nonneg sliceH1ToL4Zero)))
    calc _ ≤ ENNReal.ofReal (‖sliceH1ToL4Zero‖ * ‖u‖) *
              ENNReal.ofReal (‖sliceH1ToL4Zero‖ * ‖w‖) := hmul.trans (mul_le_mul' h1 h2)
      _ = ENNReal.ofReal (‖sliceH1ToL4Zero‖ ^ 2 * ‖u‖ * ‖w‖) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hfn :
      (fun p ↦ ∑ i : Fin 2, W1p.value (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) =
      (fun p ↦ W1p.value (u 0) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 0) +
      (fun p ↦ W1p.value (u 1) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 1) := by
    ext p; exact Fin.sum_univ_two _
  unfold convectiveSlice; rw [Lp.norm_toLp, hfn]
  have hle : eLpNorm
      ((fun p ↦ W1p.value (u 0) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 0) +
       (fun p ↦ W1p.value (u 1) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 1)) 2
      (volume.restrict (channelSlice a (a + 1) : Set _)) ≤
      ENNReal.ofReal (convectiveConst * ‖u‖ * ‖w‖) := by
    have hadd := eLpNorm_add_le (μ := volume.restrict (channelSlice a (a + 1) : Set _))
      (f := fun p ↦ W1p.value (u 0) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 0)
      (g := fun p ↦ W1p.value (u 1) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) 1) one_le_two
    calc _ ≤ ENNReal.ofReal (‖sliceH1ToL4Zero‖ ^ 2 * ‖u‖ * ‖w‖) +
              ENNReal.ofReal (‖sliceH1ToL4Zero‖ ^ 2 * ‖u‖ * ‖w‖) :=
            hadd.trans (add_le_add (hterm 0) (hterm 1))
      _ = ENNReal.ofReal (convectiveConst * ‖u‖ * ‖w‖) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; unfold convectiveConst; ring
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ convectiveConst * ‖u‖ * ‖w‖ by
    have := convectiveConst_nonneg; positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- Unit-slice convective bound for `u ∈ H^2 × H^2`, `w ∈ H^2`. -/
theorem norm_convectiveSlice_h2_le (a : ℝ)
    (u : Fin 2 → Wkp volume (channelSlice a (a + 1)) 2 2)
    (w : Wkp volume (channelSlice a (a + 1)) 2 2) :
    ‖convectiveSlice a (fun i ↦ Wkp.lowerOrder 1 (u i)) w‖ ≤
      convectiveConst * ‖u‖ * ‖w‖ := by
  refine (norm_convectiveSlice_le a (fun i ↦ Wkp.lowerOrder 1 (u i)) w).trans ?_
  have hle : ‖fun i : Fin 2 ↦ Wkp.lowerOrder 1 (u i)‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦
      (Wkp.norm_lowerOrder_le 1 (u i)).trans (norm_le_pi_norm u i)
  have := convectiveConst_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle this) (norm_nonneg _)

private theorem memLp_convectiveGlobal
    (u : Fin 2 → Wkp volume channelStrip 2 2) (w : Wkp volume channelStrip 2 2) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, Wkp.value 2 (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 2
      (volume.restrict (channelStrip : Set _)) ∧
    eLpNorm (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∑ i : Fin 2, Wkp.value 2 (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i) 2
      (volume.restrict (channelStrip : Set _)) ≤
        ENNReal.ofReal (convectiveConst * ‖u‖ * ‖w‖) := by
  let w1 : W1p volume channelStrip 2 := Wkp.lowerOrder 1 w
  let F : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∑ i : Fin 2, Wkp.value 2 (u i) p * (W1p.gradient w1 p) i
  have hmeas : AEStronglyMeasurable F (volume.restrict (channelStrip : Set _)) := by
    have h0 : AEStronglyMeasurable
        (fun p ↦ Wkp.value 2 (u 0) p * (W1p.gradient w1 p) 0)
        (volume.restrict (channelStrip : Set _)) :=
      (Lp.aestronglyMeasurable _).mul
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))
    have h1 : AEStronglyMeasurable
        (fun p ↦ Wkp.value 2 (u 1) p * (W1p.gradient w1 p) 1)
        (volume.restrict (channelStrip : Set _)) :=
      (Lp.aestronglyMeasurable _).mul
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _))
    rw [show F = fun p ↦ Wkp.value 2 (u 0) p * (W1p.gradient w1 p) 0 +
        Wkp.value 2 (u 1) p * (W1p.gradient w1 p) 1 by
      ext p; exact Fin.sum_univ_two _]
    exact h0.add h1
  have hslice_ae (n : ℤ) :
      F =ᵐ[volume.restrict (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _)]
        convectiveSlice (n : ℝ)
          (fun i ↦ (Wkp.lowerOrder 1
            (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) _) 2 (u i)) :
            W1p volume (channelSlice (n : ℝ) ((n : ℝ) + 1)) 2))
          (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) _) 2 w) := by
    let uRes : Fin 2 → W1p volume (channelSlice (n : ℝ) ((n : ℝ) + 1)) 2 :=
      fun i ↦ Wkp.lowerOrder 1 (Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) _) 2 (u i))
    let wRes : Wkp volume (channelSlice (n : ℝ) ((n : ℝ) + 1)) 2 2 :=
      Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) _) 2 w
    have hgRes : (W1p.gradient (Wkp.lowerOrder 1 wRes) : _ → _)
        =ᵐ[volume.restrict (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _)] W1p.gradient w1 := by
      have hres : Wkp.lowerOrder 1 wRes =
          Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 w1 :=
        Wkp.lowerOrder_restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 1 w
      rw [hres]; exact grad_restrictL_ae _ _
    filter_upwards [(convectiveSlice_ae (n : ℝ) uRes wRes).symm,
      Wkp.value_restrictL_ae (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 (u 0),
      Wkp.value_restrictL_ae (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 (u 1),
      hgRes] with p hconv hu0 hu1 hgw
    have hl0 : W1p.value (uRes 0) p = Wkp.value 2 (u 0) p := by
      have h1 : W1p.value (uRes 0) = Wkp.value 1 (uRes 0) :=
        (Wkp.value_one (uRes 0)).symm
      rw [h1]
      change (Wkp.value 1 (Wkp.lowerOrder 1 (Wkp.restrictL _ 2 (u 0))) : _ → ℝ) p = _
      rw [← Wkp.value_succ 1]; exact hu0
    have hl1 : W1p.value (uRes 1) p = Wkp.value 2 (u 1) p := by
      have h1 : W1p.value (uRes 1) = Wkp.value 1 (uRes 1) :=
        (Wkp.value_one (uRes 1)).symm
      rw [h1]
      change (Wkp.value 1 (Wkp.lowerOrder 1 (Wkp.restrictL _ 2 (u 1))) : _ → ℝ) p = _
      rw [← Wkp.value_succ 1]; exact hu1
    dsimp only [F]
    rw [Fin.sum_univ_two, ← hl0, ← hl1, ← hgw]
    exact (Fin.sum_univ_two _).symm.trans hconv
  have hpiece (n : ℤ) :
      ∫⁻ p in (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _),
          ‖F p‖ₑ ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal ((convectiveConst * ‖u‖) ^ 2 *
          ‖Wkp.restrictL
            (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 w‖ ^ 2) := by
    let un :=
      fun i ↦ Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 (u i)
    let wn := Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 w
    let un1 : Fin 2 → W1p volume (channelSlice (n : ℝ) ((n : ℝ) + 1)) 2 :=
      fun i ↦ Wkp.lowerOrder 1 (un i)
    have h1 :
        ∫⁻ p in (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _),
          ‖F p‖ₑ ^ (2 : ℝ) ∂volume =
        ‖convectiveSlice (n : ℝ) un1 wn‖ₑ ^ (2 : ℝ) := by
      have hl :
          ∫⁻ p in (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _),
            ‖F p‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ p in (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _),
            ‖(convectiveSlice (n : ℝ) un1 wn : _ → ℝ) p‖ₑ ^ (2 : ℝ) ∂volume :=
        lintegral_congr_ae ((hslice_ae n).mono fun p hp ↦ by dsimp only; rw [hp])
      rw [hl, Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable _)]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul]; norm_num
    rw [h1, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two]
    refine ENNReal.ofReal_le_ofReal ?_
    have hun : ‖un‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦
      (Wkp.norm_restrictL_le _ 2 (u i)).trans (norm_le_pi_norm u i)
    have hbd : ‖convectiveSlice (n : ℝ) un1 wn‖ ≤ convectiveConst * ‖u‖ * ‖wn‖ :=
      (norm_convectiveSlice_h2_le (n : ℝ) un wn).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hun convectiveConst_nonneg)
          (norm_nonneg _))
    calc ‖convectiveSlice (n : ℝ) un1 wn‖ ^ 2
        ≤ (convectiveConst * ‖u‖ * ‖wn‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by have := convectiveConst_nonneg; positivity)).2 hbd
      _ = (convectiveConst * ‖u‖) ^ 2 * ‖wn‖ ^ 2 := by ring
  have hcover :
      (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2))))
        =ᵐ[volume] (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsub :
        (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) :
          Set (EuclideanSpace ℝ (Fin 2)))) ⊆
          (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) :=
      iUnion_subset fun n ↦ channelSlice_subset_channelStrip (n : ℝ) ((n : ℝ) + 1)
    have hvert (c : ℝ) : volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} = 0 := by
      have hpre : {p : EuclideanSpace ℝ (Fin 2) | p 0 = c} =
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
            (Set.univ.pi ![({c} : Set ℝ), Set.univ]) := by
        ext p; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mem_singleton_iff, mem_univ, and_true]; rfl
      have hmeas_pi : MeasurableSet (Set.univ.pi ![({c} : Set ℝ), Set.univ]) :=
        MeasurableSet.univ_pi (fun i : Fin 2 ↦ by
          fin_cases i
          · exact measurableSet_singleton c
          · exact MeasurableSet.univ)
      rw [hpre,
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
          hmeas_pi.nullMeasurableSet]
      change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) _ = 0
      rw [Measure.pi_pi, Fin.prod_univ_two]; simp
    have hdiff :
        (channelStrip : Set _) \ (⋃ n : ℤ, (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set _)) ⊆
          ⋃ n : ℤ, {p : EuclideanSpace ℝ (Fin 2) | p 0 = (n : ℝ)} := by
      intro p ⟨hpS, hpU⟩; by_contra hnot
      simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
      rw [SetLike.mem_coe, mem_channelStrip_iff] at hpS
      exact hpU (mem_iUnion.2 ⟨⌊p 0⌋, by
        rw [SetLike.mem_coe, mem_channelSlice_iff]
        exact ⟨lt_of_le_of_ne (Int.floor_le (p 0)) (Ne.symm (hnot ⌊p 0⌋)),
          Int.lt_floor_add_one (p 0), hpS⟩⟩)
    exact ae_eq_set.2 ⟨measure_mono_null (sdiff_eq_empty.2 hsub).subset measure_empty,
      measure_mono_null hdiff (measure_iUnion_null fun n ↦ hvert n)⟩
  have hdisj : Pairwise fun m n : ℤ ↦
      Disjoint (channelSlice (m : ℝ) ((m : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2)))
        (channelSlice (n : ℝ) ((n : ℝ) + 1) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro m n hmn; rw [Set.disjoint_left]; intro p hpm hpn
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hpm hpn
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith [hpm.2.1, hpn.1]
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 h
      linarith [hpn.2.1, hpm.1]
  obtain ⟨hs, htsum⟩ := tsum_norm_sq_intSlice 2 w
  have hlint_le : ∫⁻ p in (channelStrip : Set _), ‖F p‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal ((convectiveConst * ‖u‖ * ‖w‖) ^ 2) := by
    rw [← setLIntegral_congr hcover,
      lintegral_iUnion (fun n : ℤ ↦ measurableSet_channelSlice (n : ℝ) ((n : ℝ) + 1)) hdisj]
    calc _ ≤ ∑' n : ℤ, ENNReal.ofReal ((convectiveConst * ‖u‖) ^ 2 *
              ‖Wkp.restrictL
                (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 w‖ ^ 2) :=
            tsum_le_tsum hpiece
      _ = ENNReal.ofReal (∑' n : ℤ, (convectiveConst * ‖u‖) ^ 2 *
            ‖Wkp.restrictL (channelSlice_le_channelStrip (n : ℝ) ((n : ℝ) + 1)) 2 w‖ ^ 2) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hs.mul_left _)).symm
      _ = ENNReal.ofReal ((convectiveConst * ‖u‖ * ‖w‖) ^ 2) := by
            rw [tsum_mul_left, htsum]; congr 1; ring
  have help : eLpNorm F 2 (volume.restrict (channelStrip : Set _)) ≤
      ENNReal.ofReal (convectiveConst * ‖u‖ * ‖w‖) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
    simp only [ENNReal.toReal_ofNat, one_div]
    calc _ ≤ (ENNReal.ofReal ((convectiveConst * ‖u‖ * ‖w‖) ^ 2)) ^ (2⁻¹ : ℝ) :=
            ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ = ENNReal.ofReal (convectiveConst * ‖u‖ * ‖w‖) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
              show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
              Real.sqrt_sq (by have := convectiveConst_nonneg; positivity)]
  have hlt : eLpNorm F 2 (volume.restrict (channelStrip : Set _)) < (∞ : ℝ≥0∞) :=
    help.trans_lt ENNReal.ofReal_lt_top
  exact ⟨memLp_iff.2 hlt, help⟩

/-- Global convective product `(u · ∇) w ∈ L^2(S)` for
`u : Fin 2 → H^2(S)`, `w ∈ H^2(S)`. -/
def convectiveGlobal (u : Fin 2 → Wkp volume channelStrip 2 2) (w : Wkp volume channelStrip 2 2) :
    Wkp volume channelStrip 2 0 := (memLp_convectiveGlobal u w).1.toLp _

theorem convectiveGlobal_ae (u : Fin 2 → Wkp volume channelStrip 2 2)
    (w : Wkp volume channelStrip 2 2) :
    (Wkp.value 0 (convectiveGlobal u w) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict channelStrip]
      fun p ↦ ∑ i : Fin 2, Wkp.value 2 (u i) p * (W1p.gradient (Wkp.lowerOrder 1 w) p) i := by
  rw [Wkp.value_zero]; exact (memLp_convectiveGlobal u w).1.coeFn_toLp

/-- **Global `L^2(S)` convective bilinear bound:**
`‖(u · ∇) w‖_{L^2(S)} ≤ c₁ * ‖u‖_{H^2} * ‖w‖_{H^2}`. -/
theorem norm_convectiveGlobal_le (u : Fin 2 → Wkp volume channelStrip 2 2)
    (w : Wkp volume channelStrip 2 2) :
    ‖convectiveGlobal u w‖ ≤ convectiveConst * ‖u‖ * ‖w‖ := by
  unfold convectiveGlobal; rw [Lp.norm_toLp]
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ convectiveConst * ‖u‖ * ‖w‖ by
    have := convectiveConst_nonneg; positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (memLp_convectiveGlobal u w).2

/-- Vector-valued global convective product `(u · ∇) w ∈ L^2(S; ℝ²)`. -/
def convectiveGlobalVec (u w : Fin 2 → Wkp volume channelStrip 2 2) :
    Fin 2 → Wkp volume channelStrip 2 0 := fun j ↦ convectiveGlobal u (w j)

@[simp] theorem convectiveGlobalVec_apply (u w : Fin 2 → Wkp volume channelStrip 2 2)
    (j : Fin 2) :
    convectiveGlobalVec u w j = convectiveGlobal u (w j) := by rfl

theorem norm_convectiveGlobalVec_le (u w : Fin 2 → Wkp volume channelStrip 2 2) :
    ‖convectiveGlobalVec u w‖ ≤ convectiveConst * ‖u‖ * ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (by have := convectiveConst_nonneg; positivity)).2 fun j ↦
    (norm_convectiveGlobal_le u (w j)).trans (by
      have := convectiveConst_nonneg
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (by positivity))

private theorem exists_convectiveUniformLocal
    (u : UniformLocalSobolevVec 1) (w : UniformLocalSobolev 2) :
    ∃ v : UniformLocalSobolev 0, ∀ a : ℝ,
      v.slice a (a + 1) =
        convectiveSlice a (fun i ↦ (u i).slice a (a + 1)) (w.slice a (a + 1)) := by
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n p ↦
    ∑ i : Fin 2, W1p.value ((u i).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) p *
      (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) p) i
  have hcompat (n₁ n₂ : ℕ) :
      F n₁ =ᵐ[volume.restrict
        ((channelBox (n₁ + 1 : ℝ) : Set _) ∩
          (channelBox (n₂ + 1 : ℝ) : Set _))] F n₂ := by
    let N := max n₁ n₂
    have hstep (k : ℕ) (hk : k ≤ N) :
        F k =ᵐ[volume.restrict (channelBox (k + 1 : ℝ) : Set _)] F N := by
      have hsub := channelBox_mono_nat' hk
      have hu (i : Fin 2) :
          (W1p.value ((u i).slice (-(k + 1 : ℝ)) (k + 1 : ℝ)) : _ → ℝ)
            =ᵐ[volume.restrict (channelBox (k + 1 : ℝ) : Set _)]
            W1p.value ((u i).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)) := by
        have hres : Wkp.restrictL hsub 1 ((u i).slice (-(N + 1 : ℝ)) (N + 1 : ℝ)) =
            (u i).slice (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
          rw [UniformLocalSobolev.slice_def, UniformLocalSobolev.slice_def]
          exact restrictL_sliceWkp _ (by have := Nat.cast_le (α := ℝ).2 hk; linarith)
            (by have := Nat.cast_le (α := ℝ).2 hk; linarith)
        rw [← hres, ← Wkp.value_one, ← Wkp.value_one]
        exact Wkp.value_restrictL_ae hsub 1 _
      have hgw :
          (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(k + 1 : ℝ)) (k + 1 : ℝ))) : _ → _)
            =ᵐ[volume.restrict (channelBox (k + 1 : ℝ) : Set _)]
            W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(N + 1 : ℝ)) (N + 1 : ℝ))) := by
        have hres : Wkp.restrictL hsub 2 (w.slice (-(N + 1 : ℝ)) (N + 1 : ℝ)) =
            w.slice (-(k + 1 : ℝ)) (k + 1 : ℝ) := by
          rw [UniformLocalSobolev.slice_def, UniformLocalSobolev.slice_def]
          exact restrictL_sliceWkp _ (by have := Nat.cast_le (α := ℝ).2 hk; linarith)
            (by have := Nat.cast_le (α := ℝ).2 hk; linarith)
        have hlo : Wkp.lowerOrder 1 (w.slice (-(k + 1 : ℝ)) (k + 1 : ℝ)) =
            Wkp.restrictL hsub 1 (Wkp.lowerOrder 1 (w.slice (-(N + 1 : ℝ)) (N + 1 : ℝ))) := by
          rw [← hres, Wkp.lowerOrder_restrictL hsub 1]
        rw [hlo]
        exact grad_restrictL_ae hsub _
      filter_upwards [hu 0, hu 1, hgw] with p h0 h1 hg
      simp only [F, Fin.sum_univ_two, h0, h1, hg]
    have hL : F n₁ =ᵐ[volume.restrict
        ((channelBox (n₁ + 1 : ℝ) : Set _) ∩ (channelBox (n₂ + 1 : ℝ) : Set _))] F N :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hstep n₁ (le_max_left _ _))
    have hR : F n₂ =ᵐ[volume.restrict
        ((channelBox (n₁ + 1 : ℝ) : Set _) ∩ (channelBox (n₂ + 1 : ℝ) : Set _))] F N :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hstep n₂ (le_max_right _ _))
    exact hL.trans hR.symm
  obtain ⟨f, hf⟩ := TauCeti.exists_forall_ae_eq_restrict_of_ae_eq_restrict_inter
    (L := fun n : ℕ ↦ (channelBox (n + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2))))
    (fun n ↦ (channelBox (n + 1 : ℝ)).isOpen.measurableSet) hcompat
  have hmeas : AEStronglyMeasurable f (volume.restrict (channelStrip : Set _)) := by
    rw [← iUnion_channelBox_eq_channelStrip]
    refine aestronglyMeasurable_iUnion_iff.2 fun n ↦ ?_
    have hFn : AEStronglyMeasurable (F n)
        (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) := by
      have h0 : AEStronglyMeasurable
          (fun p ↦ W1p.value ((u 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) p *
            (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) p) 0)
          (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) :=
        (Lp.aestronglyMeasurable _).mul
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable _))
      have h1 : AEStronglyMeasurable
          (fun p ↦ W1p.value ((u 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) p *
            (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) p) 1)
          (volume.restrict (channelBox (n + 1 : ℝ) : Set _)) :=
        (Lp.aestronglyMeasurable _).mul
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable _))
      rw [show F n = fun p ↦ W1p.value ((u 0).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) p *
            (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) p) 0 +
          W1p.value ((u 1).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) p *
            (W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) p) 1 by
        ext p; exact Fin.sum_univ_two _]
      exact h0.add h1
    exact hFn.congr (hf n).symm
  let fAE : EuclideanSpace ℝ (Fin 2) →ₘ[volume.restrict (channelStrip : Set _)] ℝ :=
    AEEqFun.mk f hmeas
  have hunit (a : ℝ) :
      (Wkp.value 0 (convectiveSlice a
        (fun i ↦ ((u i).slice a (a + 1) : W1p volume (channelSlice a (a + 1)) 2))
        (w.slice a (a + 1))) : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)] fAE := by
    rw [Wkp.value_zero]
    set n : ℕ := Nat.ceil (max |a| |a + 1|)
    have hle_a : -(n + 1 : ℝ) ≤ a := by
      have h1 : -a ≤ (n : ℝ) :=
        (le_abs_self (-a)).trans (by rw [abs_neg]; exact (le_max_left _ _).trans (Nat.le_ceil _))
      linarith
    have hle_a1 : a + 1 ≤ (n + 1 : ℝ) := by
      have h1 : a + 1 ≤ (n : ℝ) :=
        (le_abs_self (a + 1)).trans ((le_max_right _ _).trans (Nat.le_ceil _))
      linarith
    have hsub : channelSlice a (a + 1) ≤ channelBox (n + 1 : ℝ) :=
      channelSlice_mono hle_a hle_a1
    have hu (i : Fin 2) :
        (W1p.value (((u i).slice a (a + 1) : W1p volume (channelSlice a (a + 1)) 2)) : _ → ℝ)
          =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)]
          W1p.value ((u i).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) := by
      have hres : Wkp.restrictL hsub 1 ((u i).slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          (u i).slice a (a + 1) := by
        rw [UniformLocalSobolev.slice_def, UniformLocalSobolev.slice_def]
        exact restrictL_sliceWkp _ hle_a hle_a1
      rw [← hres, ← Wkp.value_one, ← Wkp.value_one]
      exact Wkp.value_restrictL_ae hsub 1 _
    have hgw : (W1p.gradient (Wkp.lowerOrder 1 (w.slice a (a + 1))) : _ → _)
        =ᵐ[volume.restrict (channelSlice a (a + 1) : Set _)]
        W1p.gradient (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) := by
      have hres : Wkp.restrictL hsub 2 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          w.slice a (a + 1) := by
        rw [UniformLocalSobolev.slice_def, UniformLocalSobolev.slice_def]
        exact restrictL_sliceWkp _ hle_a hle_a1
      have hlo : Wkp.lowerOrder 1 (w.slice a (a + 1)) =
          Wkp.restrictL hsub 1 (Wkp.lowerOrder 1 (w.slice (-(n + 1 : ℝ)) (n + 1 : ℝ))) := by
        rw [← hres, Wkp.lowerOrder_restrictL hsub 1]
      rw [hlo]
      exact grad_restrictL_ae hsub _
    let ua : Fin 2 → W1p volume (channelSlice a (a + 1)) 2 := fun i ↦ (u i).slice a (a + 1)
    filter_upwards [convectiveSlice_ae a ua (w.slice a (a + 1)),
      hu 0, hu 1, hgw, ae_restrict_of_ae_restrict_of_subset hsub (hf n).symm,
      ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a (a + 1))
        (AEEqFun.coeFn_mk f hmeas).symm] with p hc h0 h1 hg hfn hmk
    rw [hc, ← hmk, ← hfn]
    dsimp only [F, ua]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, hg]
  have hpiece (N : ℕ) :
      MemLp ((channelBox (N + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2))).indicator fAE)
        2 (volume.restrict (channelStrip : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hbox_mem : MemLp fAE 2 (volume.restrict (channelBox (N + 1 : ℝ) : Set _)) := by
      have hcov : channelBox (N + 1 : ℝ) ≤
          ⨆ k : Fin (4 * (N + 1)),
            channelBox (N + 1 : ℝ) ⊓ channelSlice (-(N + 1 : ℝ) - 1 / 4 + (k : ℝ) / 2)
              (-(N + 1 : ℝ) - 1 / 4 + (k : ℝ) / 2 + 1) := by
        intro p hp_mem
        have hp : -((N : ℝ) + 1) < p 0 ∧ p 0 < (N : ℝ) + 1 ∧ -1 < p 1 ∧ p 1 < 1 :=
          mem_channelSlice_iff.1 hp_mem
        rw [Opens.mem_iSup]
        have h0_nn : 0 ≤ 2 * (p 0 + ((N : ℝ) + 1)) := by linarith [hp.1]
        set nidx : ℤ := ⌊2 * (p 0 + ((N : ℝ) + 1))⌋
        set idx : ℕ := nidx.toNat
        have hidx_cast : (idx : ℝ) = (nidx : ℝ) := by
          dsimp only [idx]
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.2 h0_nn)]
        have hfl_le : (idx : ℝ) ≤ 2 * (p 0 + ((N : ℝ) + 1)) := by
          rw [hidx_cast]; exact Int.floor_le _
        have hfl_lt : 2 * (p 0 + ((N : ℝ) + 1)) < (idx : ℝ) + 1 := by
          rw [hidx_cast]; exact Int.lt_floor_add_one _
        have hidx_lt : idx < 4 * (N + 1) := by
          exact_mod_cast (by push_cast; linarith [hp.2.1] :
            (idx : ℝ) < ((4 * (N + 1) : ℕ) : ℝ))
        refine ⟨⟨idx, hidx_lt⟩, hp_mem, mem_channelSlice_iff.2 ⟨?_, ?_, hp.2.2⟩⟩ <;>
          linarith
      let pieces : ∀ k : Fin (4 * (N + 1)),
          Wkp volume (channelBox (N + 1 : ℝ) ⊓
            channelSlice (-(N + 1 : ℝ) - 1 / 4 + (k : ℝ) / 2)
              (-(N + 1 : ℝ) - 1 / 4 + (k : ℝ) / 2 + 1)) 2 0 := fun k ↦
        Wkp.restrictL inf_le_right 0
          (convectiveSlice (-(N + 1 : ℝ) - 1 / 4 + (k : ℝ) / 2)
            (fun i ↦ (u i).slice _ _) (w.slice _ _))
      obtain ⟨v, hv, -, -⟩ := Wkp.exists_glue (fun _ ↦ inf_le_left) hcov 0 pieces fun k ↦
        (Wkp.value_restrictL_ae inf_le_right 0 _).trans
          (ae_restrict_of_ae_restrict_of_subset inf_le_right (hunit _))
      rw [Wkp.value_zero] at hv
      exact (Lp.memLp v).ae_eq hv
    rw [memLp_indicator_iff_restrict (measurableSet_channelSlice _ _).nullMeasurableSet,
      Measure.restrict_restrict (measurableSet_channelSlice _ _),
      inter_eq_left.2 (channelSlice_subset_channelStrip _ _)]
    exact hbox_mem
  let seq : ℕ → UniformLocalSobolev 0 := fun N ↦
    UniformLocalSobolev.ofWkpL 0 ((hpiece N).toLp _)
  have hseq_bd : IsBounded (Set.range seq) := by
    refine isBounded_iff_forall_norm_le.2 ⟨convectiveConst * ‖u‖ * ‖w‖, ?_⟩
    rintro _ ⟨N, rfl⟩
    refine UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ ?_
    have hle : ‖(seq N).slice a (a + 1)‖ ≤
        ‖convectiveSlice a (fun i ↦ (u i).slice a (a + 1)) (w.slice a (a + 1))‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      filter_upwards [(seq N).value_slice_ae a (a + 1), hunit a,
        ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a (a + 1))
          (hpiece N).coeFn_toLp] with p hp1 hp2 hp3
      rw [Wkp.value_zero] at hp1 hp2
      have hp_eq : (seq N).toAEEqFun p = ((hpiece N).toLp _ : _ → ℝ) p := by
        change (UniformLocalSobolev.ofWkpL 0 ((hpiece N).toLp _)).toAEEqFun p = _
        rw [UniformLocalSobolev.toAEEqFun_ofWkpL, Wkp.value_zero]
      rw [hp1, hp_eq, hp3, hp2]
      by_cases hpB : p ∈ (channelBox (N + 1 : ℝ) : Set (EuclideanSpace ℝ (Fin 2)))
      · rw [indicator_of_mem hpB]
      · rw [indicator_of_notMem hpB, norm_zero]; exact norm_nonneg _
    refine hle.trans ((norm_convectiveSlice_le a _ _).trans ?_)
    have hus : ‖fun i : Fin 2 ↦ ((u i).slice a (a + 1) :
        W1p volume (channelSlice a (a + 1)) 2)‖ ≤ ‖u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦
        ((u i).norm_slice_unit_le a).trans (norm_le_pi_norm u i)
    have := convectiveConst_nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left hus this) (w.norm_slice_unit_le a)
      (norm_nonneg _) (by positivity)
  obtain ⟨uLim, φ, hφ_mono, hweak⟩ := exists_subseq_tendsto_toWeakSpace_channelBox 0 hseq_bd
  refine ⟨uLim, fun a ↦ ?_⟩
  set N : ℕ := Nat.ceil (max |a| |a + 1|) + 1
  have hle_a : -(N : ℝ) ≤ a := by
    have h1 : -a ≤ (Nat.ceil (max |a| |a + 1|) : ℝ) :=
      (le_abs_self (-a)).trans (by rw [abs_neg]; exact (le_max_left _ _).trans (Nat.le_ceil _))
    push_cast [N]; linarith
  have hle_a1 : a + 1 ≤ (N : ℝ) := by
    have h1 : a + 1 ≤ (Nat.ceil (max |a| |a + 1|) : ℝ) :=
      (le_abs_self (a + 1)).trans ((le_max_right _ _).trans (Nat.le_ceil _))
    push_cast [N]; linarith
  have hsub : channelSlice a (a + 1) ≤ channelBox (N : ℝ) := channelSlice_mono hle_a hle_a1
  let ca := convectiveSlice a (fun i ↦ (u i).slice a (a + 1)) (w.slice a (a + 1))
  let R := Wkp.restrictL (mu := volume) (p := 2) hsub 0
  have hwa : Tendsto (fun k ↦ toWeakSpace ℝ _ ((seq (φ k)).slice a (a + 1)))
      atTop (𝓝 (toWeakSpace ℝ _ (uLim.slice a (a + 1)))) := by
    have hR := (WeakSpace.map R).continuous.continuousAt.tendsto.comp (hweak N)
    have h1 : ∀ k, R ((seq (φ k)).slice (-(N : ℝ)) (N : ℝ)) = (seq (φ k)).slice a (a + 1) :=
      fun k ↦ UniformLocalSobolev.restrictL_slice (seq (φ k)) hle_a hle_a1
    have h2 : R (uLim.slice (-(N : ℝ)) (N : ℝ)) = uLim.slice a (a + 1) :=
      UniformLocalSobolev.restrictL_slice uLim hle_a hle_a1
    change Tendsto (fun k ↦ toWeakSpace ℝ _ (R ((seq (φ k)).slice (-(N : ℝ)) (N : ℝ))))
      atTop (𝓝 (toWeakSpace ℝ _ (R (uLim.slice (-(N : ℝ)) (N : ℝ))))) at hR
    simpa only [h1, h2] using hR
  have hev : ∀ᶠ k in atTop, (seq (φ k)).slice a (a + 1) = ca := by
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    have hNk : N ≤ φ k + 1 := by
      have : N ≤ φ k := hk.trans (hφ_mono.id_le k)
      omega
    have hsubN : channelSlice a (a + 1) ≤ channelBox ((φ k : ℝ) + 1) :=
      hsub.trans (channelSlice_mono
        (by exact_mod_cast (by omega : -(φ k + 1 : ℤ) ≤ -(N : ℤ)))
        (by exact_mod_cast hNk))
    apply Wkp.ext 0; apply Lp.ext
    filter_upwards [(seq (φ k)).value_slice_ae a (a + 1), hunit a,
      ae_restrict_of_ae_restrict_of_subset (channelSlice_subset_channelStrip a (a + 1))
        (hpiece (φ k)).coeFn_toLp,
      ae_restrict_mem (measurableSet_channelSlice a (a + 1))] with p hp1 hp2 hp3 hpS
    rw [Wkp.value_zero] at hp1 hp2
    have hp_eq : (seq (φ k)).toAEEqFun p = ((hpiece (φ k)).toLp _ : _ → ℝ) p := by
      change (UniformLocalSobolev.ofWkpL 0 ((hpiece (φ k)).toLp _)).toAEEqFun p = _
      rw [UniformLocalSobolev.toAEEqFun_ofWkpL, Wkp.value_zero]
    have hpBox : p ∈ (channelBox (φ k + 1 : ℝ) : Set _) := hsubN hpS
    change (Wkp.value 0 ((seq (φ k)).slice a (a + 1)) : _ → ℝ) p =
      (Wkp.value 0 ca : _ → ℝ) p
    rw [Wkp.value_zero, Wkp.value_zero, hp1, hp_eq, hp3, indicator_of_mem hpBox, ← hp2]
  have hconst : Tendsto (fun k ↦ toWeakSpace ℝ _ ((seq (φ k)).slice a (a + 1)))
      atTop (𝓝 (toWeakSpace ℝ _ ca)) :=
    tendsto_const_nhds.congr' (hev.mono fun k hk ↦ by dsimp only; rw [hk])
  exact (toWeakSpace ℝ _).injective (tendsto_nhds_unique hwa hconst)

/-- Uniformly local convective product `(u · ∇) w ∈ 𝕏^0(S)` for
`u ∈ 𝕏^1(S; ℝ²)`, `w ∈ 𝕏^2(S)`. -/
def convectiveUniformLocal (u : UniformLocalSobolevVec 1) (w : UniformLocalSobolev 2) :
    UniformLocalSobolev 0 := (exists_convectiveUniformLocal u w).choose

theorem slice_convectiveUniformLocal (u : UniformLocalSobolevVec 1) (w : UniformLocalSobolev 2)
    (a : ℝ) :
    (convectiveUniformLocal u w).slice a (a + 1) =
      convectiveSlice a (fun i ↦ (u i).slice a (a + 1)) (w.slice a (a + 1)) :=
  (exists_convectiveUniformLocal u w).choose_spec a

/-- **Uniformly local convective bilinear bound (`𝕏^1 × 𝕏^2 → 𝕏^0`).** -/
theorem norm_convectiveUniformLocal_le (u : UniformLocalSobolevVec 1) (w : UniformLocalSobolev 2) :
    ‖convectiveUniformLocal u w‖ ≤ convectiveConst * ‖u‖ * ‖w‖ :=
  UniformLocalSobolev.norm_le_of_forall_unitSlice fun a ↦ by
    rw [slice_convectiveUniformLocal]
    refine (norm_convectiveSlice_le a
      (fun i ↦ (u i).slice a (a + 1)) (w.slice a (a + 1))).trans ?_
    have hus : ‖fun i : Fin 2 ↦ ((u i).slice a (a + 1) :
        W1p volume (channelSlice a (a + 1)) 2)‖ ≤ ‖u‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦
        ((u i).norm_slice_unit_le a).trans (norm_le_pi_norm u i)
    have := convectiveConst_nonneg
    exact mul_le_mul (mul_le_mul_of_nonneg_left hus this) (w.norm_slice_unit_le a)
      (norm_nonneg _) (by positivity)

/-- **Uniformly local convective bilinear bound (`𝕏^2 × 𝕏^2 → 𝕏^0`).** -/
theorem norm_convectiveUniformLocal_h2_le (u : UniformLocalSobolevVec 2)
    (w : UniformLocalSobolev 2) :
    ‖convectiveUniformLocal (fun i ↦ UniformLocalSobolev.lowerOrderL 1 (u i)) w‖ ≤
      convectiveConst * ‖u‖ * ‖w‖ := by
  refine (norm_convectiveUniformLocal_le _ w).trans ?_
  have hle : ‖fun i : Fin 2 ↦ UniformLocalSobolev.lowerOrderL 1 (u i)‖ ≤ ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun i ↦
      (UniformLocalSobolev.norm_lowerOrderL_le 1 (u i)).trans (norm_le_pi_norm u i)
  have := convectiveConst_nonneg
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle this) (norm_nonneg _)

/-- Vector-valued uniformly local convective product `(u · ∇) w ∈ 𝕏^0(S; ℝ²)`. -/
def convectiveUniformLocalVec (u : UniformLocalSobolevVec 1) (w : UniformLocalSobolevVec 2) :
    UniformLocalSobolevVec 0 := fun j ↦ convectiveUniformLocal u (w j)

@[simp] theorem convectiveUniformLocalVec_apply (u : UniformLocalSobolevVec 1)
    (w : UniformLocalSobolevVec 2) (j : Fin 2) :
    convectiveUniformLocalVec u w j = convectiveUniformLocal u (w j) := by rfl

theorem norm_convectiveUniformLocalVec_le (u : UniformLocalSobolevVec 1)
    (w : UniformLocalSobolevVec 2) :
    ‖convectiveUniformLocalVec u w‖ ≤ convectiveConst * ‖u‖ * ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (by have := convectiveConst_nonneg; positivity)).2 fun j ↦
    (norm_convectiveUniformLocal_le u (w j)).trans (by
      have := convectiveConst_nonneg
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w j) (by positivity))

end Convective

end TauCeti.PDE.ChannelStokes
