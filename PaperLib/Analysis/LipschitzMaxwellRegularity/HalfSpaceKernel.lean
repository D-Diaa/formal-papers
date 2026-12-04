module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Convolution Kernel and $C^1$ Regularity for the Upper Half-Space Lift

This module constructs the smooth compactly supported 2D mollifier `liftRho`, vertical cutoff
`liftChi`, zero-mean derivative kernels `liftKTan` and `liftKRad`, and the explicit upper
half-space convolution lift `ifHlfSpceLift` together with its classical gradient
`halfSpaceLiftGrad` on $\mathbb{R}^3_+ = \{x \in \mathbb{R}^3 : 0 < x_2\}$.

## Main declarations

* `MeasureTheory.ifUpprHlf3`: open upper half-space $\{x \in \mathbb{R}^3 : 0 < x_2\}$.
* `MeasureTheory.measurePreserving_euclideanSplitJoin3`: Lebesgue measure preservation for
  $(x', t) \mapsto (x', t) \in \mathbb{R}^3$.
* `MeasureTheory.ifHlfSpceLift`, `MeasureTheory.halfSpaceLiftGrad`: explicit convolution extension
  and its classical gradient on `ifUpprHlf3`.
* `MeasureTheory.contDiffOn_ifHlfSpceLift`, `MeasureTheory.hasFDerivAt_halfSpaceLift`,
  `MeasureTheory.continuousOn_halfSpaceLiftGrad`: $C^1$ regularity on `ifUpprHlf3`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-- Open upper half-space $\{x \in \mathbb{R}^3 : 0 < x_2\}$ as an `Opens Euclid3`. -/
def ifUpprHlf3 : Opens Euclid3 :=
  ⟨{x : Euclid3 | 0 < x 2}, isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous⟩

/-- Membership characterization for `ifUpprHlf3`. -/
@[grind =] theorem mem_ifUpprHlf3 {x : Euclid3} :
    x ∈ (ifUpprHlf3 : Set Euclid3) ↔ 0 < x 2 := by rfl

/-- Measure-preserving equivalence between $\mathbb{R}^2 \times \mathbb{R}$ and $\mathbb{R}^3$ via
`euclideanSplitJoin`. -/
theorem measurePreserving_euclideanSplitJoin3 :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 p.1 p.2)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (fun p : (Fin 2 → ℝ) × ℝ ↦ Fin.insertNth (2 : Fin 3) p.2 p.1)
      ((volume : Measure (Fin 2 → ℝ)).prod volume) (volume : Measure (Fin 3 → ℝ)) := by
    have hsw : MeasurePreserving (Prod.swap : (Fin 2 → ℝ) × ℝ → ℝ × (Fin 2 → ℝ))
        (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
    have hpi : MeasurePreserving
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).symm)
        (volume.prod volume) (volume : Measure (Fin 3 → ℝ)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (2 : Fin 3)).symm
    exact hpi.comp hsw
  have h2 : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (WithLp.ofLp p.1, p.2))
      (volume.prod volume) ((volume : Measure (Fin 2 → ℝ)).prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).prod (MeasurePreserving.id volume)
  have h3 := (PiLp.volume_preserving_toLp (Fin 3)).comp (h1.comp h2)
  have hfun : (WithLp.toLp 2 ∘
      (fun p : (Fin 2 → ℝ) × ℝ ↦ Fin.insertNth (2 : Fin 3) p.2 p.1) ∘
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (WithLp.ofLp p.1, p.2)) =
      fun p ↦ @euclideanSplitJoin 3 p.1 p.2 := by
    funext p; ext i
    fin_cases i <;> simp [Fin.insertNth, Fin.succAboveCases, euclideanSplitJoin_apply]
  rwa [hfun] at h3

/-- Continuous linear map projecting $\mathbb{R}^3$ onto its first two tangential coordinates. -/
def tangentialCoord3CLM : Euclid3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by ext i; simp [tangentialCoord_apply] }
    1 (fun x ↦ by simpa using norm_tangentialCoord_le x)

/-- Evaluation of `tangentialCoord3CLM`. -/
@[simp] theorem tangentialCoord3CLM_apply (x : Euclid3) :
    tangentialCoord3CLM x = tangentialCoord x := by rfl

/-- Homeomorphism identifying $\mathbb{R}^2 \times \mathbb{R}$ with $\mathbb{R}^3$ via
`euclideanSplitJoin`. -/
def splitHomeo3 : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ Euclid3 where
  toFun p := @euclideanSplitJoin 3 p.1 p.2
  invFun x := (tangentialCoord x, verticalCoord x)
  left_inv p := by
    ext i
    · simp [tangentialCoord_euclideanSplitJoin]
    · exact verticalCoord_euclideanSplitJoin (by decide : 0 < 3) p.1 p.2
  right_inv x := euclideanSplitJoin_tangentialCoord_verticalCoord x
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 0
      rw [show (fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 0) =
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ Prod.fst from
          funext fun a ↦ by simp [euclideanSplitJoin_apply]]
      exact ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).comp continuous_fst
    · change Continuous fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 1
      rw [show (fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 1) =
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ Prod.fst from
          funext fun a ↦ by simp [euclideanSplitJoin_apply]]
      exact ((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).comp continuous_fst
    · change Continuous fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 2
      rw [show (fun a : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 a.1 a.2 2) =
          Prod.snd from funext fun a ↦ by simp [euclideanSplitJoin_apply]]
      exact continuous_snd
  continuous_invFun := tangentialCoord3CLM.continuous.prodMk (continuous_verticalCoord 3)

/-- Evaluation of `splitHomeo3`. -/
@[simp] theorem splitHomeo3_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    splitHomeo3 p = @euclideanSplitJoin 3 p.1 p.2 := by rfl

/-- Continuity of the coordinate join map $\mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^3$. -/
theorem continuous_euclideanSplitJoin3 :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ @euclideanSplitJoin 3 p.1 p.2) :=
  splitHomeo3.continuous.congr splitHomeo3_apply

/-- Slice Lebesgue integral identity on `ifUpprHlf3`. -/
theorem lintegral_upperHalf3_eq {F : Euclid3 → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (ifUpprHlf3 : Set Euclid3))) :
    ∫⁻ x in (ifUpprHlf3 : Set Euclid3), F x =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x' : EuclideanSpace ℝ (Fin 2), F (@euclideanSplitJoin 3 x' t) := by
  have hmp : MeasurePreserving splitHomeo3 (volume.prod volume) volume := by
    have hfun : (⇑splitHomeo3) = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        @euclideanSplitJoin 3 p.1 p.2 := funext splitHomeo3_apply
    rw [hfun]
    exact measurePreserving_euclideanSplitJoin3
  have hpre : splitHomeo3 ⁻¹' (ifUpprHlf3 : Set Euclid3) = univ ×ˢ Ioi (0 : ℝ) := by
    ext ⟨x', t⟩
    change 0 < (@euclideanSplitJoin 3 x' t) 2 ↔ _
    simp [euclideanSplitJoin_apply]
  have h1 := hmp.setLIntegral_comp_preimage_emb splitHomeo3.measurableEmbedding F
    (ifUpprHlf3 : Set Euclid3)
  have hmp_res : MeasurePreserving splitHomeo3
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioi (0 : ℝ))))
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
    have hr := hmp.restrict_preimage_emb splitHomeo3.measurableEmbedding (ifUpprHlf3 : Set Euclid3)
    rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hr
    exact hr
  have hFa : AEMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (splitHomeo3 p))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    hF.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving
  rw [← h1, hpre, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hFa]
  simp only [splitHomeo3_apply]

/-- Slice Bochner integral identity on $\{x \in \mathbb{R}^3 : a < x_2\}$. -/
theorem integral_Ioi_slice_eq {a : ℝ} {F : Euclid3 → ℝ}
    (hF : IntegrableOn F {x : Euclid3 | a < x 2} volume) :
    ∫ x in {x : Euclid3 | a < x 2}, F x =
      ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi a, F (@euclideanSplitJoin 3 x' t) := by
  have hmp : MeasurePreserving splitHomeo3 (volume.prod volume) volume := by
    have hfun : (⇑splitHomeo3) = fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        @euclideanSplitJoin 3 p.1 p.2 := funext splitHomeo3_apply
    rw [hfun]
    exact measurePreserving_euclideanSplitJoin3
  have hpre : splitHomeo3 ⁻¹' {x : Euclid3 | a < x 2} = univ ×ˢ Ioi a := by
    ext ⟨x', t⟩; simp [splitHomeo3_apply, euclideanSplitJoin_apply]
  have h1 := hmp.setIntegral_preimage_emb splitHomeo3.measurableEmbedding F
    {x : Euclid3 | a < x 2}
  have hmp_res : MeasurePreserving splitHomeo3
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioi a)))
      (volume.restrict {x : Euclid3 | a < x 2}) := by
    have hr := hmp.restrict_preimage_emb splitHomeo3.measurableEmbedding {x : Euclid3 | a < x 2}
    rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at hr
    exact hr
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (splitHomeo3 p))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume.restrict (Ioi a))) :=
    hmp_res.integrable_comp_of_integrable hF
  rw [← h1, hpre, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hint]
  simp only [splitHomeo3_apply]

/-! ### Fixed smooth mollifier and vertical cutoff -/

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

private def liftBump2 : ContDiffBump (0 : Euclid2) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def liftBump1 : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized smooth radial mollifier on $\mathbb{R}^2$ supported in $B(0, 1/2)$. -/
def liftRho : EuclideanSpace ℝ (Fin 2) → ℝ := liftBump2.normed volume

/-- Smooth vertical cutoff on $\mathbb{R}$ equal to $1$ near $0$ and supported in $(-1/2, 1/2)$. -/
def liftChi : ℝ → ℝ := liftBump1

theorem contDiff_liftRho : ContDiff ℝ ∞ liftRho := liftBump2.contDiff_normed

theorem hasCompactSupport_liftRho : HasCompactSupport liftRho :=
  liftBump2.hasCompactSupport_normed

theorem integral_liftRho : ∫ y' : EuclideanSpace ℝ (Fin 2), liftRho y' = 1 :=
  liftBump2.integral_normed

theorem liftRho_eq_zero_of_norm_ge {y' : EuclideanSpace ℝ (Fin 2)} (hy : 1 / 2 ≤ ‖y'‖) :
    liftRho y' = 0 := by
  by_contra hne
  have hmem : y' ∈ Function.support liftRho := hne
  rw [liftRho, liftBump2.support_normed_eq, mem_ball, dist_zero_right] at hmem
  change ‖y'‖ < 1 / 2 at hmem
  linarith

theorem contDiff_liftChi : ContDiff ℝ ∞ liftChi := liftBump1.contDiff

theorem liftChi_zero : liftChi 0 = 1 :=
  liftBump1.one_of_mem_closedBall (by simp [liftBump1])

theorem abs_liftChi_le_one (t : ℝ) : |liftChi t| ≤ 1 := by
  have hnn : 0 ≤ liftChi t := liftBump1.nonneg
  have hle : liftChi t ≤ 1 := liftBump1.le_one
  exact abs_le.mpr ⟨by linarith, hle⟩

theorem liftChi_eq_zero_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : liftChi t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support liftChi := hne
  rw [liftChi, liftBump1.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  change |t| < 1 / 2 at hmem
  linarith [le_abs_self t]

theorem liftChi_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : liftChi t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support liftChi := hne
  rw [liftChi, liftBump1.support_eq, mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  change |t| < 1 / 2 at hmem
  linarith [neg_le_abs t]

theorem deriv_liftChi_eq_zero_of_ge {t : ℝ} (ht : 1 / 2 < t) : deriv liftChi t = 0 := by
  have hev : liftChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact liftChi_eq_zero_of_ge hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_liftChi_eq_zero_of_le {t : ℝ} (ht : t < -1 / 2) : deriv liftChi t = 0 := by
  have hev : liftChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact liftChi_eq_zero_of_le hs.le
  rw [hev.deriv_eq, deriv_const]

/-- Tangential derivative kernel $\partial_k \rho$ on $\mathbb{R}^2$. -/
def liftKTan (k : Fin 2) (y' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ liftRho y' (EuclideanSpace.single k 1)

/-- Radial derivative kernel $-2 \rho(y') - D\rho(y') y'$ on $\mathbb{R}^2$. -/
def liftKRad (y' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * liftRho y' - fderiv ℝ liftRho y' y'

theorem contDiff_liftKTan (k : Fin 2) : ContDiff ℝ ∞ (liftKTan k) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.comp
    (contDiff_liftRho.fderiv_right (by simp))

theorem contDiff_liftKRad : ContDiff ℝ ∞ liftKRad := by
  have h1 : ContDiff ℝ ∞ (fun y' : Euclid2 ↦ fderiv ℝ liftRho y' y') :=
    (contDiff_liftRho.fderiv_right (by simp)).clm_apply contDiff_id
  exact (contDiff_const.mul contDiff_liftRho).sub h1

private lemma fderiv_liftRho_eq_zero_of_norm_gt {y' : Euclid2} (hy : 1 / 2 < ‖y'‖) :
    fderiv ℝ liftRho y' = 0 := by
  have hev : liftRho =ᶠ[𝓝 y'] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact liftRho_eq_zero_of_norm_ge (le_of_lt hz)
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem liftKTan_eq_zero_of_norm_gt (k : Fin 2) {y' : EuclideanSpace ℝ (Fin 2)}
    (hy : 1 / 2 < ‖y'‖) : liftKTan k y' = 0 := by
  simp [liftKTan, fderiv_liftRho_eq_zero_of_norm_gt hy]

theorem liftKRad_eq_zero_of_norm_gt {y' : EuclideanSpace ℝ (Fin 2)} (hy : 1 / 2 < ‖y'‖) :
    liftKRad y' = 0 := by
  simp [liftKRad, liftRho_eq_zero_of_norm_ge hy.le, fderiv_liftRho_eq_zero_of_norm_gt hy]

theorem hasCompactSupport_liftKTan (k : Fin 2) : HasCompactSupport (liftKTan k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid2) (1 / 2))
    fun y' hy' ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      exact hy' (liftKTan_eq_zero_of_norm_gt k (not_le.mp hlt))

theorem hasCompactSupport_liftKRad : HasCompactSupport liftKRad :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid2) (1 / 2))
    fun y' hy' ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      exact hy' (liftKRad_eq_zero_of_norm_gt (not_le.mp hlt))

theorem integral_liftKTan (k : Fin 2) : ∫ y' : EuclideanSpace ℝ (Fin 2), liftKTan k y' = 0 :=
  TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (contDiff_liftRho.of_le (by simp)) hasCompactSupport_liftRho (EuclideanSpace.single k 1)

theorem integral_liftKRad : ∫ y' : EuclideanSpace ℝ (Fin 2), liftKRad y' = 0 := by
  have hcd (k : Fin 2) : ContDiff ℝ ∞ (fun z : Euclid2 ↦ z k * liftRho z) :=
    (EuclideanSpace.proj k : Euclid2 →L[ℝ] ℝ).contDiff.mul contDiff_liftRho
  have h0 : ∫ y' : Euclid2,
      fderiv ℝ (fun z : Euclid2 ↦ z 0 * liftRho z) y' (EuclideanSpace.single 0 1) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((hcd 0).of_le (by simp)) hasCompactSupport_liftRho.mul_left (EuclideanSpace.single 0 1)
  have h1 : ∫ y' : Euclid2,
      fderiv ℝ (fun z : Euclid2 ↦ z 1 * liftRho z) y' (EuclideanSpace.single 1 1) = 0 :=
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
      ((hcd 1).of_le (by simp)) hasCompactSupport_liftRho.mul_left (EuclideanSpace.single 1 1)
  have hpt : ∀ y' : Euclid2, liftKRad y' =
      -(fderiv ℝ (fun z : Euclid2 ↦ z 0 * liftRho z) y' (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun z : Euclid2 ↦ z 1 * liftRho z) y' (EuclideanSpace.single 1 1)) := by
    intro y'
    have hρd := contDiff_liftRho.differentiable (by simp) y'
    have hp0 : HasFDerivAt (fun z : Euclid2 ↦ z 0)
        (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ) y' :=
      (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ).hasFDerivAt
    have hp1 : HasFDerivAt (fun z : Euclid2 ↦ z 1)
        (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ) y' :=
      (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ).hasFDerivAt
    have hd0 : HasFDerivAt (fun z : Euclid2 ↦ z 0 * liftRho z)
        (y' 0 • fderiv ℝ liftRho y' +
          liftRho y' • (EuclideanSpace.proj (0 : Fin 2) : Euclid2 →L[ℝ] ℝ)) y' :=
      hp0.mul hρd.hasFDerivAt
    have hd1 : HasFDerivAt (fun z : Euclid2 ↦ z 1 * liftRho z)
        (y' 1 • fderiv ℝ liftRho y' +
          liftRho y' • (EuclideanSpace.proj (1 : Fin 2) : Euclid2 →L[ℝ] ℝ)) y' :=
      hp1.mul hρd.hasFDerivAt
    rw [hd0.fderiv, hd1.fderiv]
    have hy : y' = y' 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        y' 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    have hlin : fderiv ℝ liftRho y' y' =
        y' 0 * fderiv ℝ liftRho y' (EuclideanSpace.single 0 1) +
        y' 1 * fderiv ℝ liftRho y' (EuclideanSpace.single 1 1) := by
      conv_lhs => arg 2; rw [hy]
      simp [map_add, map_smul, smul_eq_mul]
    simp only [liftKRad, hlin, add_apply, smul_apply,
      EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, ↓reduceIte]
    ring
  have hi (k : Fin 2) : Integrable
      (fun y' : Euclid2 ↦
        fderiv ℝ (fun z : Euclid2 ↦ z k * liftRho z) y' (EuclideanSpace.single k 1)) volume := by
    have hc : Continuous (fun y' : Euclid2 ↦
        fderiv ℝ (fun z : Euclid2 ↦ z k * liftRho z) y' (EuclideanSpace.single k 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp
        ((hcd k).continuous_fderiv (by simp))
    exact hc.integrable_of_hasCompactSupport (hasCompactSupport_liftRho.mul_left.fderiv_apply ℝ _)
  simp_rw [hpt]
  rw [integral_neg, integral_add (hi 0) (hi 1), h0, h1, add_zero, neg_zero]

/-! ### Convolution lift, kernel derivatives, and $C^1$ regularity on $\mathbb{R}^3_+$ -/

/-- Explicit upper half-space convolution extension of a boundary function $g$ on $\mathbb{R}^2$. -/
def ifHlfSpceLift (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) : ℝ :=
  liftChi (x 2) * ∫ y' : Euclid2, liftRho y' * g (tangentialCoord x - x 2 • y')

/-- Explicit classical gradient formula for `ifHlfSpceLift g` on `ifUpprHlf3`. -/
def halfSpaceLiftGrad (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | ⟨0, _⟩ => liftChi (x 2) * (x 2)⁻¹ *
        ∫ y' : Euclid2, liftKTan 0 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))
    | ⟨1, _⟩ => liftChi (x 2) * (x 2)⁻¹ *
        ∫ y' : Euclid2, liftKTan 1 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))
    | ⟨2, _⟩ =>
        (deriv liftChi (x 2) *
          ∫ y' : Euclid2, liftRho y' * g (tangentialCoord x - x 2 • y')) +
        (liftChi (x 2) * (x 2)⁻¹ *
          ∫ y' : Euclid2, liftKRad y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)))

@[simp] theorem ifHlfSpceLift_apply (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    ifHlfSpceLift g x =
      liftChi (x 2) *
        ∫ y' : EuclideanSpace ℝ (Fin 2), liftRho y' * g (tangentialCoord x - x 2 • y') := by rfl

@[simp] theorem halfSpaceLiftGrad_apply_zero (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    halfSpaceLiftGrad g x 0 = liftChi (x 2) * (x 2)⁻¹ *
      ∫ y' : EuclideanSpace ℝ (Fin 2),
        liftKTan 0 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)) := by rfl

@[simp] theorem halfSpaceLiftGrad_apply_one (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    halfSpaceLiftGrad g x 1 = liftChi (x 2) * (x 2)⁻¹ *
      ∫ y' : EuclideanSpace ℝ (Fin 2),
        liftKTan 1 y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x)) := by rfl

@[simp] theorem halfSpaceLiftGrad_apply_two (g : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Euclid3) :
    halfSpaceLiftGrad g x 2 =
      (deriv liftChi (x 2) *
        ∫ y' : EuclideanSpace ℝ (Fin 2), liftRho y' * g (tangentialCoord x - x 2 • y')) +
      (liftChi (x 2) * (x 2)⁻¹ *
        ∫ y' : EuclideanSpace ℝ (Fin 2),
          liftKRad y' * (g (tangentialCoord x - x 2 • y') - g (tangentialCoord x))) := by rfl

theorem integral_kernel_comp_sub_smul {K g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (x' : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ∫ y' : EuclideanSpace ℝ (Fin 2), K y' * g (x' - t • y') =
      t⁻¹ ^ 2 * ∫ z' : EuclideanSpace ℝ (Fin 2), K (t⁻¹ • (x' - z')) * g z' := by
  have h1 : ∫ z' : Euclid2, K (t⁻¹ • (x' - z')) * g z' =
      ∫ w' : Euclid2, K (t⁻¹ • w') * g (x' - w') :=
    (integral_sub_left_eq_self (fun z' ↦ K (t⁻¹ • (x' - z')) * g z') volume x').symm.trans
      (integral_congr_ae (Eventually.of_forall fun w' ↦ by simp))
  have h2 : ∫ y' : Euclid2, K y' * g (x' - t • y') =
      ∫ y' : Euclid2, K (t⁻¹ • (t • y')) * g (x' - t • y') :=
    integral_congr_ae (Eventually.of_forall fun y' ↦ by dsimp only; rw [inv_smul_smul₀ ht.ne'])
  rw [h1, h2, Measure.integral_comp_smul_of_nonneg (hR := ht.le) volume
    (fun w' : Euclid2 ↦ K (t⁻¹ • w') * g (x' - w')) t]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]

theorem integrable_kernel_mul_g {K g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_cont : Continuous K) (hK_supp : HasCompactSupport K)
    (hg : MemLp g 2 volume) (x' : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun z' : EuclideanSpace ℝ (Fin 2) ↦ K (t⁻¹ • (x' - z')) * g z') volume := by
  have h1 : Continuous (fun z' : Euclid2 ↦ K (t⁻¹ • (x' - z'))) :=
    hK_cont.comp ((continuous_const.sub continuous_id').const_smul t⁻¹)
  have h2 : HasCompactSupport (fun z' : Euclid2 ↦ K (t⁻¹ • (x' - z'))) := by
    obtain ⟨R, hR⟩ := hK_supp.isCompact.isBounded.subset_closedBall (0 : Euclid2)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x' (t * max R 0)) fun z' hz' ↦ ?_
    have hmem : t⁻¹ • (x' - z') ∈ closedBall (0 : Euclid2) R := hR (subset_tsupport K hz')
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)] at hmem
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    calc ‖x' - z'‖ = t * (t⁻¹ * ‖x' - z'‖) := by field_simp [ht.ne']
      _ ≤ t * R := mul_le_mul_of_nonneg_left hmem ht.le
      _ ≤ t * max R 0 := mul_le_mul_of_nonneg_left (le_max_left R 0) ht.le
  exact (h1.memLp_of_hasCompactSupport (p := 2) h2).integrable_mul hg

theorem integral_zero_mean_sub {K g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_cont : Continuous K) (hK_supp : HasCompactSupport K)
    (hK_int : ∫ y' : EuclideanSpace ℝ (Fin 2), K y' = 0)
    (hg : MemLp g 2 volume) (x' : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    ∫ y' : EuclideanSpace ℝ (Fin 2), K y' * (g (x' - t • y') - g x') =
      t⁻¹ ^ 2 * ∫ z' : EuclideanSpace ℝ (Fin 2), K (t⁻¹ • (x' - z')) * g z' := by
  have h0 : Integrable (fun w' : Euclid2 ↦ K (t⁻¹ • w') * g (x' - w')) volume := by
    have := (integrable_kernel_mul_g hK_cont hK_supp hg x' ht).comp_sub_left x'
    simpa only [sub_sub_cancel] using this
  have h1 : Integrable (fun y' : Euclid2 ↦ K y' * g (x' - t • y')) volume :=
    (h0.comp_smul ht.ne').congr (Eventually.of_forall fun y' ↦ by simp [inv_smul_smul₀ ht.ne'])
  have h2 : Integrable (fun y' : Euclid2 ↦ K y' * g x') volume :=
    (hK_cont.integrable_of_hasCompactSupport hK_supp).mul_const (g x')
  have hsub : (fun y' : Euclid2 ↦ K y' * (g (x' - t • y') - g x')) =
      fun y' ↦ K y' * g (x' - t • y') - K y' * g x' := by ext y'; ring
  rw [hsub, integral_sub h1 h2, integral_mul_const, hK_int, zero_mul, sub_zero,
    integral_kernel_comp_sub_smul x' ht]

theorem aestronglyMeasurable_kernel_conv {K g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_cont : Continuous K) (hg : MemLp g 2 volume) :
    AEStronglyMeasurable
      (fun x : Euclid3 ↦
        ∫ y' : EuclideanSpace ℝ (Fin 2), K y' * g (tangentialCoord x - x 2 • y'))
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := by
  have hprod : AEStronglyMeasurable
      (fun p : Euclid3 × Euclid2 ↦ K ((p.1 2)⁻¹ • (tangentialCoord p.1 - p.2)) * g p.2)
      ((volume.restrict (ifUpprHlf3 : Set Euclid3)).prod volume) := by
    have hc : ContinuousOn
        (fun p : Euclid3 × Euclid2 ↦ K ((p.1 2)⁻¹ • (tangentialCoord p.1 - p.2)))
        ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) := by
      have ht : ContinuousOn (fun p : Euclid3 × Euclid2 ↦ p.1 2)
          ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) :=
        ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous.comp
          continuous_fst).continuousOn
      exact hK_cont.comp_continuousOn
        ((ht.inv₀ fun p hp ↦ hp.1.ne').smul
          ((tangentialCoord3CLM.continuous.comp continuous_fst).sub continuous_snd).continuousOn)
    have hm1 : AEStronglyMeasurable
        (fun p : Euclid3 × Euclid2 ↦ K ((p.1 2)⁻¹ • (tangentialCoord p.1 - p.2)))
        ((volume.restrict (ifUpprHlf3 : Set Euclid3)).prod volume) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure Euclid2)), Measure.prod_restrict]
      exact hc.aestronglyMeasurable (ifUpprHlf3.isOpen.measurableSet.prod MeasurableSet.univ)
    exact hm1.mul hg.aestronglyMeasurable.comp_snd
  have hG : AEStronglyMeasurable
      (fun x : Euclid3 ↦ ∫ z' : Euclid2, K ((x 2)⁻¹ • (tangentialCoord x - z')) * g z')
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) := hprod.integral_prod_right'
  have hinv : AEStronglyMeasurable (fun x : Euclid3 ↦ (x 2)⁻¹ ^ 2)
      (volume.restrict (ifUpprHlf3 : Set Euclid3)) :=
    ((((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous.continuousOn.inv₀
      fun x (hx : 0 < x 2) ↦ hx.ne').pow 2)).aestronglyMeasurable ifUpprHlf3.isOpen.measurableSet
  refine (hinv.mul hG).congr ?_
  filter_upwards [ae_restrict_mem ifUpprHlf3.isOpen.measurableSet] with x hx
  exact (integral_kernel_comp_sub_smul (tangentialCoord x) hx).symm

private def liftKernel (x : Euclid3) (z' : Euclid2) : ℝ :=
  liftChi (x 2) * (x 2)⁻¹ ^ 2 * liftRho ((x 2)⁻¹ • (tangentialCoord x - z'))

private def liftKernelFDeriv (x : Euclid3) (z' : Euclid2) : Euclid3 →L[ℝ] ℝ :=
  let t := x 2
  let y' := t⁻¹ • (tangentialCoord x - z')
  let c0 := liftChi t * t⁻¹ ^ 3 * liftKTan 0 y'
  let c1 := liftChi t * t⁻¹ ^ 3 * liftKTan 1 y'
  let c2 := deriv liftChi t * t⁻¹ ^ 2 * liftRho y' + liftChi t * t⁻¹ ^ 3 * liftKRad y'
  c0 • (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ) +
    c1 • (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ) +
    c2 • (EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ)

private lemma hasFDerivAt_liftKernel {x : Euclid3} (hx : 0 < x 2) (z' : Euclid2) :
    HasFDerivAt (fun y ↦ liftKernel y z') (liftKernelFDeriv x z') x := by
  have ht0 : x 2 ≠ 0 := hx.ne'
  set t := x 2
  set w := tangentialCoord x - z'
  set y' := t⁻¹ • w
  let p2 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hproj2 : HasFDerivAt (fun y : Euclid3 ↦ y 2) p2 x := p2.hasFDerivAt
  have hinv : HasFDerivAt (fun y : Euclid3 ↦ (y 2)⁻¹) ((-(t ^ 2)⁻¹) • p2) x :=
    (hasDerivAt_inv ht0).comp_hasFDerivAt x hproj2
  have hinvsq : HasFDerivAt (fun y : Euclid3 ↦ (y 2)⁻¹ ^ 2)
      ((2 * t⁻¹ * (-(t ^ 2)⁻¹)) • p2) x := by
    have hsq := (hasDerivAt_pow 2 (t⁻¹)).comp_hasFDerivAt x hinv
    have heq : ((2 : ℕ) * t⁻¹ ^ (2 - 1)) • (-(t ^ 2)⁻¹) • p2 =
        (2 * t⁻¹ * (-(t ^ 2)⁻¹)) • p2 := by
      ext v; simp [smul_apply]; ring
    rwa [heq] at hsq
  have hchi : HasFDerivAt (fun y : Euclid3 ↦ liftChi (y 2)) (deriv liftChi t • p2) x :=
    ((contDiff_liftChi.differentiable (by simp) t).hasDerivAt).comp_hasFDerivAt x hproj2
  have hpref : HasFDerivAt (fun y : Euclid3 ↦ liftChi (y 2) * (y 2)⁻¹ ^ 2)
      ((deriv liftChi t * t⁻¹ ^ 2 - 2 * liftChi t * t⁻¹ ^ 3) • p2) x := by
    have hm : HasFDerivAt (fun y : Euclid3 ↦ liftChi (y 2) * (y 2)⁻¹ ^ 2) _ x := hchi.mul hinvsq
    have heq : liftChi (x 2) • (2 * t⁻¹ * -(t ^ 2)⁻¹) • p2 +
        (x 2)⁻¹ ^ 2 • deriv liftChi t • p2 =
        (deriv liftChi t * t⁻¹ ^ 2 - 2 * liftChi t * t⁻¹ ^ 3) • p2 := by
      ext v
      simp only [add_apply, smul_apply, p2, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, t]
      field_simp [ht0]; ring
    rwa [heq] at hm
  have hw : HasFDerivAt (fun y : Euclid3 ↦ tangentialCoord y - z') tangentialCoord3CLM x :=
    tangentialCoord3CLM.hasFDerivAt.sub_const z'
  have hu : HasFDerivAt (fun y : Euclid3 ↦ (y 2)⁻¹ • (tangentialCoord y - z'))
      (t⁻¹ • tangentialCoord3CLM + ((-(t ^ 2)⁻¹) • p2).smulRight w) x :=
    hinv.smul hw
  have hrho : HasFDerivAt (fun y : Euclid3 ↦ liftRho ((y 2)⁻¹ • (tangentialCoord y - z')))
      ((fderiv ℝ liftRho y').comp
        (t⁻¹ • tangentialCoord3CLM + ((-(t ^ 2)⁻¹) • p2).smulRight w)) x :=
    (contDiff_liftRho.differentiable (by simp) y').hasFDerivAt.comp x hu
  have hprod : HasFDerivAt (fun y : Euclid3 ↦ liftKernel y z') _ x := hpref.mul hrho
  have heq : (liftChi (x 2) * (x 2)⁻¹ ^ 2) •
        (fderiv ℝ liftRho y').comp
          (t⁻¹ • tangentialCoord3CLM + ((-(t ^ 2)⁻¹) • p2).smulRight w) +
      liftRho ((x 2)⁻¹ • (tangentialCoord x - z')) •
        (deriv liftChi t * t⁻¹ ^ 2 - 2 * liftChi t * t⁻¹ ^ 3) • p2 =
      liftKernelFDeriv x z' := by
    ext v
    have hv_tan : tangentialCoord v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    have hfr_tan : fderiv ℝ liftRho y' (tangentialCoord v) =
        v 0 * liftKTan 0 y' + v 1 * liftKTan 1 y' := by
      conv_lhs => rw [hv_tan]
      simp [liftKTan, map_add, map_smul, smul_eq_mul]
    have hfr_w : fderiv ℝ liftRho y' w = t * fderiv ℝ liftRho y' y' := by
      have : w = t • y' := by simp [y', smul_smul, mul_inv_cancel₀ ht0]
      conv_lhs => rw [this]
      simp [map_smul, smul_eq_mul]
    simp only [liftKernelFDeriv, liftKRad, p2, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      tangentialCoord3CLM_apply, EuclideanSpace.proj, PiLp.proj_apply, map_add, map_smul,
      smul_eq_mul]
    rw [hfr_tan, hfr_w]
    dsimp only [y', w, t]
    have ht0' : x 2 ≠ 0 := hx.ne'
    field_simp [ht0']; ring
  rwa [heq] at hprod

private lemma continuousOn_liftKernelFDeriv :
    ContinuousOn (fun p : Euclid3 × Euclid2 ↦ liftKernelFDeriv p.1 p.2)
      ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) := by
  have ht : ContinuousOn (fun p : Euclid3 × Euclid2 ↦ p.1 2)
      ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) :=
    ((EuclideanSpace.proj (2 : Fin 3) : Euclid3 →L[ℝ] ℝ).continuous.comp
      continuous_fst).continuousOn
  have hinv : ContinuousOn (fun p : Euclid3 × Euclid2 ↦ (p.1 2)⁻¹)
      ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) := ht.inv₀ fun p hp ↦ hp.1.ne'
  have hy : ContinuousOn (fun p : Euclid3 × Euclid2 ↦ (p.1 2)⁻¹ • (tangentialCoord p.1 - p.2))
      ((ifUpprHlf3 : Set Euclid3) ×ˢ univ) :=
    hinv.smul ((tangentialCoord3CLM.continuous.comp continuous_fst).sub continuous_snd).continuousOn
  have hchi := contDiff_liftChi.continuous.comp_continuousOn ht
  have hdchi := (contDiff_liftChi.continuous_deriv (by simp)).comp_continuousOn ht
  have hrho := contDiff_liftRho.continuous.comp_continuousOn hy
  have hk0 := (contDiff_liftKTan 0).continuous.comp_continuousOn hy
  have hk1 := (contDiff_liftKTan 1).continuous.comp_continuousOn hy
  have hkr := contDiff_liftKRad.continuous.comp_continuousOn hy
  unfold liftKernelFDeriv
  refine (((hchi.mul (hinv.pow 3)).mul hk0).smul continuousOn_const).add
    (((hchi.mul (hinv.pow 3)).mul hk1).smul continuousOn_const) |>.add
    ((((hdchi.mul (hinv.pow 2)).mul hrho).add ((hchi.mul (hinv.pow 3)).mul hkr)).smul
      continuousOn_const)

private lemma liftKernelFDeriv_eq_zero_of_far {x₀ x : Euclid3} (hx₀ : 0 < x₀ 2)
    (hx : x ∈ closedBall x₀ (x₀ 2 / 2)) {z' : Euclid2}
    (hz : z' ∉ closedBall (tangentialCoord x₀) (2 * x₀ 2)) :
    liftKernelFDeriv x z' = 0 := by
  rw [mem_closedBall, dist_eq_norm] at hx hz
  push Not at hz
  have hx_tan : ‖tangentialCoord x - tangentialCoord x₀‖ ≤ x₀ 2 / 2 := by
    rw [← tangentialCoord3CLM_apply, ← tangentialCoord3CLM_apply, ← map_sub]
    exact (norm_tangentialCoord_le _).trans hx
  have hx2_abs : |x 2 - x₀ 2| ≤ x₀ 2 / 2 := by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - x₀) (2 : Fin 3)).trans hx
  have hx2_le : x 2 ≤ 3 / 2 * x₀ 2 := by linarith [(abs_le.mp hx2_abs).2]
  have hx2_pos : 0 < x 2 := by linarith [(abs_le.mp hx2_abs).1]
  have hdiff : 3 / 2 * x₀ 2 < ‖tangentialCoord x - z'‖ := by
    have htri : ‖z' - tangentialCoord x₀‖ ≤ ‖tangentialCoord x - z'‖ +
        ‖tangentialCoord x - tangentialCoord x₀‖ := by
      have : z' - tangentialCoord x₀ =
          (tangentialCoord x - tangentialCoord x₀) - (tangentialCoord x - z') := by abel
      rw [this]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith
  have hnorm_gt : 1 / 2 < ‖(x 2)⁻¹ • (tangentialCoord x - z')‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx2_pos.le)]
    have h1 : 1 < (x 2)⁻¹ * ‖tangentialCoord x - z'‖ := by
      rw [lt_inv_mul_iff₀ hx2_pos, mul_one]; linarith
    linarith
  simp only [liftKernelFDeriv, liftRho_eq_zero_of_norm_ge hnorm_gt.le,
    liftKTan_eq_zero_of_norm_gt 0 hnorm_gt, liftKTan_eq_zero_of_norm_gt 1 hnorm_gt,
    liftKRad_eq_zero_of_norm_gt hnorm_gt, mul_zero, add_zero, zero_smul]

private lemma integral_liftKernelFDeriv_eq_innerSL {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    {x : Euclid3} (hx : 0 < x 2) :
    (∫ z' : Euclid2, g z' • liftKernelFDeriv x z') = innerSL ℝ (halfSpaceLiftGrad g x) := by
  have hi_k0 := integrable_kernel_mul_g (contDiff_liftKTan 0).continuous
    (hasCompactSupport_liftKTan 0) hg (tangentialCoord x) hx
  have hi_k1 := integrable_kernel_mul_g (contDiff_liftKTan 1).continuous
    (hasCompactSupport_liftKTan 1) hg (tangentialCoord x) hx
  have hi_rho := integrable_kernel_mul_g contDiff_liftRho.continuous
    hasCompactSupport_liftRho hg (tangentialCoord x) hx
  have hi_kr := integrable_kernel_mul_g contDiff_liftKRad.continuous
    hasCompactSupport_liftKRad hg (tangentialCoord x) hx
  let p0 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p1 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let p2 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hF'x_int : Integrable (fun z' : Euclid2 ↦ g z' • liftKernelFDeriv x z') volume := by
    have h1 := ((hi_k0.const_mul (liftChi (x 2) * (x 2)⁻¹ ^ 3)).smul_const p0).add
      ((hi_k1.const_mul (liftChi (x 2) * (x 2)⁻¹ ^ 3)).smul_const p1) |>.add
      (((hi_rho.const_mul (deriv liftChi (x 2) * (x 2)⁻¹ ^ 2)).add
        (hi_kr.const_mul (liftChi (x 2) * (x 2)⁻¹ ^ 3))).smul_const p2)
    refine h1.congr (Eventually.of_forall fun z' ↦ ?_)
    ext v
    simp only [liftKernelFDeriv, p0, p1, p2, add_apply, smul_apply, Pi.add_apply,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  ext v
  rw [ContinuousLinearMap.integral_apply hF'x_int v]
  let f0 : Euclid2 → ℝ := fun z' ↦ (v 0 * (liftChi (x 2) * (x 2)⁻¹ ^ 3)) *
    (liftKTan 0 ((x 2)⁻¹ • (tangentialCoord x - z')) * g z')
  let f1 : Euclid2 → ℝ := fun z' ↦ (v 1 * (liftChi (x 2) * (x 2)⁻¹ ^ 3)) *
    (liftKTan 1 ((x 2)⁻¹ • (tangentialCoord x - z')) * g z')
  let f2 : Euclid2 → ℝ := fun z' ↦ (v 2 * (deriv liftChi (x 2) * (x 2)⁻¹ ^ 2)) *
    (liftRho ((x 2)⁻¹ • (tangentialCoord x - z')) * g z')
  let f3 : Euclid2 → ℝ := fun z' ↦ (v 2 * (liftChi (x 2) * (x 2)⁻¹ ^ 3)) *
    (liftKRad ((x 2)⁻¹ • (tangentialCoord x - z')) * g z')
  have hpt_v : ∀ z' : Euclid2, (g z' • liftKernelFDeriv x z') v =
      (f0 z' + f1 z') + (f2 z' + f3 z') := fun z' ↦ by
    simp only [f0, f1, f2, f3, liftKernelFDeriv, add_apply, smul_apply, EuclideanSpace.proj,
      PiLp.proj_apply, smul_eq_mul]
    ring
  simp_rw [hpt_v]
  have hf0 : Integrable f0 volume := hi_k0.const_mul _
  have hf1 : Integrable f1 volume := hi_k1.const_mul _
  have hf2 : Integrable f2 volume := hi_rho.const_mul _
  have hf3 : Integrable f3 volume := hi_kr.const_mul _
  have hf01 : Integrable (fun z' ↦ f0 z' + f1 z') volume := hf0.add hf1
  have hf23 : Integrable (fun z' ↦ f2 z' + f3 z') volume := hf2.add hf3
  rw [integral_add hf01 hf23, integral_add hf0 hf1, integral_add hf2 hf3]
  simp only [f0, f1, f2, f3, integral_const_mul]
  rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, halfSpaceLiftGrad, WithLp.ofLp_toLp]
  rw [integral_zero_mean_sub (contDiff_liftKTan 0).continuous (hasCompactSupport_liftKTan 0)
        (integral_liftKTan 0) hg (tangentialCoord x) hx,
      integral_zero_mean_sub (contDiff_liftKTan 1).continuous (hasCompactSupport_liftKTan 1)
        (integral_liftKTan 1) hg (tangentialCoord x) hx,
      integral_kernel_comp_sub_smul (tangentialCoord x) hx,
      integral_zero_mean_sub contDiff_liftKRad.continuous hasCompactSupport_liftKRad
        integral_liftKRad hg (tangentialCoord x) hx]
  ring

private lemma hasFDerivAt_and_continuousAt_halfSpaceLift {g : Euclid2 → ℝ} (hg : MemLp g 2 volume)
    {x₀ : Euclid3} (hx₀ : 0 < x₀ 2) :
    HasFDerivAt (ifHlfSpceLift g) (innerSL ℝ (halfSpaceLiftGrad g x₀)) x₀ ∧
      ContinuousAt (fun x ↦ innerSL ℝ (halfSpaceLiftGrad g x)) x₀ := by
  let s : Set Euclid3 := closedBall x₀ (x₀ 2 / 2)
  let K : Set Euclid2 := closedBall (tangentialCoord x₀) (2 * x₀ 2)
  have hs_nhds : s ∈ 𝓝 x₀ := closedBall_mem_nhds x₀ (half_pos hx₀)
  have hs_sub : s ⊆ (ifUpprHlf3 : Set Euclid3) := fun x hx ↦ by
    rw [mem_closedBall, dist_eq_norm] at hx
    have h := (PiLp.norm_apply_le (x - x₀) (2 : Fin 3)).trans hx
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_le] at h
    change 0 < x 2; linarith
  have hcomp_sk : IsCompact (s ×ˢ K) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hcomp_sk.exists_bound_of_continuousOn
    (continuousOn_liftKernelFDeriv.norm.mono (Set.prod_mono hs_sub (subset_univ K)))
  let M₀ : ℝ := max M 0
  let F : Euclid3 → Euclid2 → ℝ := fun x z' ↦ liftKernel x z' * g z'
  let F' : Euclid3 → Euclid2 → Euclid3 →L[ℝ] ℝ := fun x z' ↦ g z' • liftKernelFDeriv x z'
  have hF'_bound : ∀ x ∈ s, ∀ z' : Euclid2,
      ‖F' x z'‖ ≤ K.indicator (fun z' ↦ M₀ * ‖g z'‖) z' := by
    intro x hx z'
    by_cases hz : z' ∈ K
    · rw [indicator_of_mem hz, norm_smul]
      have hle : ‖liftKernelFDeriv x z'‖ ≤ M₀ := by
        have := hM (x, z') ⟨hx, hz⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_max_left M 0)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg (g z'))
    · rw [indicator_of_notMem hz]
      simp [F', liftKernelFDeriv_eq_zero_of_far hx₀ hx hz]
  have hbound_int : Integrable (K.indicator (fun z' ↦ M₀ * ‖g z'‖)) volume := by
    have hKm : MeasurableSet K := isClosed_closedBall.measurableSet
    have hKfin : volume K ≠ ⊤ :=
      (isCompact_closedBall (tangentialCoord x₀) (2 * x₀ 2)).measure_lt_top.ne
    have hM0_lp : MemLp (K.indicator (fun _ : Euclid2 ↦ M₀)) 2 volume :=
      memLp_indicator_const 2 hKm.nullMeasurableSet M₀ (Or.inr hKfin)
    refine (hM0_lp.integrable_mul hg.norm).congr (Eventually.of_forall fun z' ↦ ?_)
    by_cases hz : z' ∈ K <;> simp [hz]
  have hF_meas : ∀ x ∈ s, AEStronglyMeasurable (F x) volume := fun x _ ↦
    (continuous_const.mul (contDiff_liftRho.continuous.comp
      ((continuous_const.sub continuous_id').const_smul (x 2)⁻¹))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  have hF_int : Integrable (F x₀) volume := by
    have h1 := (integrable_kernel_mul_g contDiff_liftRho.continuous hasCompactSupport_liftRho
      hg (tangentialCoord x₀) hx₀).const_mul (liftChi (x₀ 2) * (x₀ 2)⁻¹ ^ 2)
    refine h1.congr (Eventually.of_forall fun z' ↦ ?_)
    simp only [F, liftKernel]; ring
  have hF'_meas : ∀ x ∈ s, AEStronglyMeasurable (F' x) volume := fun x hx ↦
    hg.aestronglyMeasurable.smul
      (continuousOn_liftKernelFDeriv.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨hs_sub hx, trivial⟩).aestronglyMeasurable
  have hdiff : ∀ z' : Euclid2, ∀ x ∈ s, HasFDerivAt (F · z') (F' x z') x := fun z' x hx ↦
    (hasFDerivAt_liftKernel (hs_sub hx) z').mul_const (g z')
  have hfd_int := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds
    (Filter.eventually_of_mem hs_nhds hF_meas) hF_int
    (hF'_meas x₀ (mem_closedBall_self (by positivity)))
    (Eventually.of_forall fun z' x hx ↦ hF'_bound x hx z') hbound_int
    (Eventually.of_forall hdiff)
  have hF_eq_lift : ifHlfSpceLift g =ᶠ[𝓝 x₀] fun x ↦ ∫ z' : Euclid2, F x z' := by
    filter_upwards [hs_nhds] with x hx
    rw [ifHlfSpceLift, integral_kernel_comp_sub_smul (tangentialCoord x) (hs_sub hx),
      ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z' ↦ by simp only [F, liftKernel]; ring)
  have hfd : HasFDerivAt (ifHlfSpceLift g) (innerSL ℝ (halfSpaceLiftGrad g x₀)) x₀ := by
    rw [← integral_liftKernelFDeriv_eq_innerSL hg hx₀]
    exact hfd_int.congr_of_eventuallyEq hF_eq_lift
  have hcont_int : ContinuousAt (fun x ↦ ∫ z' : Euclid2, F' x z') x₀ := by
    refine continuousAt_of_dominated (Filter.eventually_of_mem hs_nhds hF'_meas)
      (Filter.eventually_of_mem hs_nhds fun x hx ↦ Eventually.of_forall fun z' ↦ hF'_bound x hx z')
      hbound_int (Eventually.of_forall fun z' ↦ ?_)
    have hmem : (x₀, z') ∈ (ifUpprHlf3 : Set Euclid3) ×ˢ (univ : Set Euclid2) :=
      ⟨mem_ifUpprHlf3.mpr hx₀, trivial⟩
    have hc : ContinuousAt (fun x : Euclid3 ↦ liftKernelFDeriv x z') x₀ :=
      (continuousOn_liftKernelFDeriv.continuousAt
        ((ifUpprHlf3.isOpen.prod isOpen_univ).mem_nhds hmem)).comp
        (f := fun x : Euclid3 ↦ (x, z')) (continuous_id.prodMk continuous_const).continuousAt
    exact hc.const_smul (g z')
  have hcont : ContinuousAt (fun x ↦ innerSL ℝ (halfSpaceLiftGrad g x)) x₀ := by
    refine hcont_int.congr ?_
    filter_upwards [hs_nhds] with x hx
    exact integral_liftKernelFDeriv_eq_innerSL hg (hs_sub hx)
  exact ⟨hfd, hcont⟩

/-- Classical Fréchet differentiability of `ifHlfSpceLift g` on `ifUpprHlf3`. -/
theorem hasFDerivAt_halfSpaceLift {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 volume)
    {x : Euclid3} (hx : x ∈ (ifUpprHlf3 : Set Euclid3)) :
    HasFDerivAt (ifHlfSpceLift g) (innerSL ℝ (halfSpaceLiftGrad g x)) x :=
  (hasFDerivAt_and_continuousAt_halfSpaceLift hg hx).1

/-- Continuity of `halfSpaceLiftGrad g` on `ifUpprHlf3`. -/
theorem continuousOn_halfSpaceLiftGrad {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 volume) :
    ContinuousOn (halfSpaceLiftGrad g) (ifUpprHlf3 : Set Euclid3) := by
  have h1 : ContinuousOn (fun x ↦ innerSL ℝ (halfSpaceLiftGrad g x))
      (ifUpprHlf3 : Set Euclid3) :=
    fun x hx ↦ (hasFDerivAt_and_continuousAt_halfSpaceLift hg hx).2.continuousWithinAt
  exact ((InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_continuousOn h1).congr
    fun x _ ↦ ((InnerProductSpace.toDual ℝ Euclid3).symm_apply_apply (halfSpaceLiftGrad g x)).symm

/-- $C^1$ regularity of `ifHlfSpceLift g` on `ifUpprHlf3`. -/
theorem contDiffOn_ifHlfSpceLift {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : MemLp g 2 volume) :
    ContDiffOn ℝ 1 (ifHlfSpceLift g) (ifUpprHlf3 : Set Euclid3) := by
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_cast,
    contDiffOn_succ_iff_fderivWithin ifUpprHlf3.isOpen.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hasFDerivAt_halfSpaceLift hg hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [show (0 : ℕ) = (0 : WithTop ℕ∞) by norm_cast, contDiffOn_zero]
  have h1 : ContinuousOn (fun x ↦ innerSL ℝ (halfSpaceLiftGrad g x))
      (ifUpprHlf3 : Set Euclid3) :=
    fun x hx ↦ (hasFDerivAt_and_continuousAt_halfSpaceLift hg hx).2.continuousWithinAt
  exact h1.congr fun x hx ↦ by
    rw [fderivWithin_of_isOpen ifUpprHlf3.isOpen hx, (hasFDerivAt_halfSpaceLift hg hx).fderiv]

end MeasureTheory

end
