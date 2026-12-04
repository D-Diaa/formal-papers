module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolvent
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Constant-Coefficient Anisotropic Parabolic Resolvent `(∂_t + λ - tr(A D²))⁻¹`

Constructs the Bochner `W^{1,p}` pushforward `bochnerW1pMapL`, linear change-of-variables
operators on `L^p(ℝ^N)`, `L^p(ℝ^N × (0, T))`, and `W^{2,p}(ℝ^N)`, and the constant-coefficient
anisotropic whole-space parabolic resolvent `(∂_t + λ - tr((e ∘ e†) D²))⁻¹` with sharp
uniform-in-`(T, λ)` maximal `L^p` bounds (with exact Jacobian cancellation), zero initial trace,
exact strong PDE, and equivariance under orthogonal symmetries commuting with `e ∘ e†`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti Real TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Laplacian NNReal
open scoped RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Continuous Linear Pushforward on `BochnerW1p` -/

section BochnerMap

private lemma hasWeakFDerivOn_bochnerW1pMap {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (U : BochnerW1p T p X) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩
      ((ContinuousLinearMap.id ℝ (Lp Y p (volume.restrict (Ioo (0 : ℝ) T))))
        (L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pValue U)))
      ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (TauCeti.WeakDerivStep.weakFDeriv _ U)) := by
  have hbase := TauCeti.WeakDerivStep.hasWeakFDerivOn_base_prev _ U
  rw [ContinuousLinearMap.id_apply, ← bochnerW1pValue_def] at hbase
  rw [ContinuousLinearMap.id_apply]
  refine ((hbase.clm_comp L).congr_ae
    (L.coeFn_compLpL (bochnerW1pValue U)).symm).congr_ae_deriv ?_
  filter_upwards [(ContinuousLinearMap.compL ℝ ℝ X Y L).coeFn_compLpL
      (TauCeti.WeakDerivStep.weakFDeriv _ U)] with t ht
  exact (ContinuousLinearMap.compL_apply ℝ ℝ X Y L _).symm.trans ht.symm

private lemma norm_bochnerW1pMap_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (U : BochnerW1p T p X) :
    ‖bochnerW1pMk
        (L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pValue U))
        ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (TauCeti.WeakDerivStep.weakFDeriv _ U))
        (hasWeakFDerivOn_bochnerW1pMap L U)‖ ≤ ‖L‖ * ‖U‖ := by
  let V := bochnerW1pMk
    (L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pValue U))
    ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
      (TauCeti.WeakDerivStep.weakFDeriv _ U))
    (hasWeakFDerivOn_bochnerW1pMap L U)
  have hcomp : ‖ContinuousLinearMap.compL ℝ ℝ X Y L‖ ≤ ‖L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun M => by
      simpa only [ContinuousLinearMap.compL_apply] using ContinuousLinearMap.opNorm_comp_le L M
  have h1 : ‖TauCeti.WeakDerivStep.prev _ V‖ ≤ ‖L‖ * ‖TauCeti.WeakDerivStep.prev _ U‖ := by
    rw [← bochnerW1pValue_def, ← bochnerW1pValue_def, bochnerW1pValue_mk]
    exact ((L.compLpL p _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le L) (norm_nonneg _))
  have h2 : ‖TauCeti.WeakDerivStep.weakFDeriv _ V‖ ≤
      ‖L‖ * ‖TauCeti.WeakDerivStep.weakFDeriv _ U‖ := by
    change ‖TauCeti.WeakDerivStep.weakFDeriv _ (bochnerW1pMk _ _ _)‖ ≤ _
    rw [bochnerW1pMk_def, TauCeti.WeakDerivStep.weakFDeriv_mk]
    exact (((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_compLpL_le _).trans hcomp) (norm_nonneg _))
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg L) (norm_nonneg U)) ?_
  rw [TauCeti.WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq _ V,
    mul_pow, TauCeti.WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq _ U, mul_add]
  have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow] at hs1 hs2
  linarith

/-- Pushforward of `W^{1,p}(0, T; X)` along a continuous linear map `L : X →L[ℝ] Y`. -/
def bochnerW1pMapL (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) : BochnerW1p T p X →L[ℝ] BochnerW1p T p Y :=
  LinearMap.mkContinuous
    { toFun := fun U =>
        bochnerW1pMk
          (L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pValue U))
          ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
            (TauCeti.WeakDerivStep.weakFDeriv _ U))
          (hasWeakFDerivOn_bochnerW1pMap L U)
      map_add' := fun U V => by
        apply bochnerW1p_ext
        rw [bochnerW1pValue_mk, bochnerW1pValue_add (bochnerW1pMk _ _ _), bochnerW1pValue_mk,
          bochnerW1pValue_mk, bochnerW1pValue_add, map_add]
      map_smul' := fun c U => by
        apply bochnerW1p_ext
        simp only [RingHom.id_apply]
        rw [bochnerW1pValue_mk, bochnerW1pValue_smul c (bochnerW1pMk _ _ _), bochnerW1pValue_mk,
          bochnerW1pValue_smul, map_smul] }
    ‖L‖ (norm_bochnerW1pMap_le L)

@[simp]
theorem bochnerW1pValue_bochnerW1pMapL {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (U : BochnerW1p T p X) :
    bochnerW1pValue (bochnerW1pMapL T p L U) =
      L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pValue U) :=
  bochnerW1pValue_mk _ _ _

@[simp]
theorem bochnerW1pDeriv_bochnerW1pMapL {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (U : BochnerW1p T p X) :
    bochnerW1pDeriv (bochnerW1pMapL T p L U) =
      L.compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (bochnerW1pDeriv U) := by
  refine Lp.ext ?_
  have h1 : bochnerW1pDeriv (bochnerW1pMapL T p L U) =
      (ContinuousLinearMap.apply ℝ Y (1 : ℝ)).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
          (TauCeti.WeakDerivStep.weakFDeriv _ U)) := by
    rw [bochnerW1pDeriv_def]
    change (ContinuousLinearMap.apply ℝ Y (1 : ℝ)).compLpL p _
      (TauCeti.WeakDerivStep.weakFDeriv _ (bochnerW1pMk _ _ _)) = _
    rw [bochnerW1pMk_def, TauCeti.WeakDerivStep.weakFDeriv_mk]
    rfl
  rw [h1, bochnerW1pDeriv_def]
  filter_upwards [(ContinuousLinearMap.apply ℝ Y (1 : ℝ)).coeFn_compLpL
      ((ContinuousLinearMap.compL ℝ ℝ X Y L).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (TauCeti.WeakDerivStep.weakFDeriv _ U)),
    (ContinuousLinearMap.compL ℝ ℝ X Y L).coeFn_compLpL (TauCeti.WeakDerivStep.weakFDeriv _ U),
    L.coeFn_compLpL ((ContinuousLinearMap.apply ℝ X (1 : ℝ)).compLpL p
      (volume.restrict (Ioo (0 : ℝ) T)) (TauCeti.WeakDerivStep.weakFDeriv _ U)),
    (ContinuousLinearMap.apply ℝ X (1 : ℝ)).coeFn_compLpL
      (TauCeti.WeakDerivStep.weakFDeriv _ U)] with t ht1 ht2 ht3 ht4
  dsimp only [Opens.coe_mk] at ht2 ht4
  rw [ht1, ht2, ht3, ht4]
  rfl

theorem norm_bochnerW1pMapL_le {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (U : BochnerW1p T p X) :
    ‖bochnerW1pMapL T p L U‖ ≤ ‖L‖ * ‖U‖ :=
  norm_bochnerW1pMap_le L U

theorem bochnerW1pHasTraceZero_bochnerW1pMapL {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) {U : BochnerW1p T p X} {x₀ : X}
    (htr : bochnerW1pHasTraceZero U x₀) :
    bochnerW1pHasTraceZero (bochnerW1pMapL T p L U) (L x₀) := by
  rcases bochnerW1pHasTraceZero_iff.1 htr with ⟨hT, v, hvc, hva, hv0⟩
  refine bochnerW1pHasTraceZero_iff.2 ⟨hT, fun t => L (v t), L.continuous.comp_continuousOn hvc,
    ?_, by dsimp only; rw [hv0]⟩
  rw [bochnerW1pValue_bochnerW1pMapL]
  filter_upwards [L.coeFn_compLpL (bochnerW1pValue U), hva] with t h1 h2
  rw [h1, h2]

end BochnerMap

/-! ### Section 2: Linear Change-of-Variables CLMs on `L^p` and `W^{2,p}` -/

section LinearChangeOfVars

private lemma det_ne_zero_cle {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) :
    LinearMap.det (e : Euc N →ₗ[ℝ] Euc N) ≠ 0 :=
  (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

/-- Absolute inverse Jacobian `|(det e)⁻¹|` as an extended nonnegative real. -/
def detFactor {N : ℕ} (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) : ℝ≥0∞ :=
  ENNReal.ofReal |(LinearMap.det (e : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))⁻¹|

private lemma detFactor_ne_top {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) : detFactor e ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma detFactor_rpow_mul_symm {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) (p : ℝ≥0∞) :
    ((detFactor e.symm) ^ (1 / p).toReal).toReal *
      ((detFactor e) ^ (1 / p).toReal).toReal = 1 := by
  have hd : LinearMap.det (e.symm : Euc N →ₗ[ℝ] Euc N) *
      LinearMap.det (e : Euc N →ₗ[ℝ] Euc N) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (e.symm : Euc N →ₗ[ℝ] Euc N).comp (e : Euc N →ₗ[ℝ] Euc N) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  have hprod : |(LinearMap.det (e.symm : Euc N →ₗ[ℝ] Euc N))⁻¹| *
      |(LinearMap.det (e : Euc N →ₗ[ℝ] Euc N))⁻¹| = 1 := by
    rw [← abs_mul, ← mul_inv, hd, inv_one, abs_one]
  simp only [detFactor, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
    ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), hprod, Real.one_rpow]

private lemma map_volume_cle_eq {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) :
    Measure.map (e : Euc N → Euc N) (volume : Measure (Euc N)) =
      detFactor e • (volume : Measure (Euc N)) := by
  change Measure.map (e : Euc N →ₗ[ℝ] Euc N) (volume : Measure (Euc N)) = _
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Euc N)) (det_ne_zero_cle e)

private lemma map_volume_restrict_univ_le {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) :
    Measure.map e (volume.restrict (Set.univ : Set (Euc N))) ≤
      detFactor e • (volume.restrict (Set.univ : Set (Euc N))) := by
  rw [Measure.restrict_univ, map_volume_cle_eq]

private lemma map_parabolicCyl_univ_le {N : ℕ} (e : Euc N ≃L[ℝ] Euc N) (T : ℝ) :
    Measure.map (fun z : Euc N × ℝ => (e z.1, z.2))
        (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) ≤
      detFactor e • parabolicCylinderMeasure (Set.univ : Set (Euc N)) T := by
  rw [parabolicCylinderMeasure_def, Measure.restrict_univ]
  have hprod : Measure.map (Prod.map e id)
      ((volume : Measure (Euc N)).prod (volume.restrict (Ioo (0 : ℝ) T))) =
      (Measure.map e (volume : Measure (Euc N))).prod
        (Measure.map id (volume.restrict (Ioo (0 : ℝ) T))) :=
    (Measure.map_prod_map (volume : Measure (Euc N)) (volume.restrict (Ioo (0 : ℝ) T))
      e.continuous.measurable measurable_id).symm
  change Measure.map (Prod.map e id) _ ≤ _
  rw [hprod, Measure.map_id, map_volume_cle_eq, Measure.prod_smul_left]

/-- Pullback `f ↦ f ∘ e` on `L^p(volume.restrict Set.univ)` for a linear automorphism `e`. -/
def compCLESpaceL {N : ℕ} (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) →L[ℝ]
      Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) :=
  Lp.compOfMapLeSmul ℝ e.continuous.measurable (detFactor_ne_top e)
    (map_volume_restrict_univ_le e)

theorem coeFn_compCLESpaceL {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :
    (compCLESpaceL e p f : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => (f : EuclideanSpace ℝ (Fin N) → ℝ) (e x) :=
  Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) e.continuous.measurable (detFactor_ne_top e)
    (map_volume_restrict_univ_le e) f

theorem norm_compCLESpaceL_le {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :
    ‖compCLESpaceL e p f‖ ≤ ((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖ :=
  Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ) e.continuous.measurable (detFactor_ne_top e)
    (map_volume_restrict_univ_le e) f

/-- Pullback `f ↦ (x, t) ↦ f (e x, t)` on `L^p(ℝ^N × (0, T))` for a linear automorphism `e`. -/
def compCLECylL {N : ℕ} (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  Lp.compOfMapLeSmul ℝ ((e.continuous.comp continuous_fst).prodMk continuous_snd).measurable
    (detFactor_ne_top e) (map_parabolicCyl_univ_le e T)

theorem coeFn_compCLECylL {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (compCLECylL e T p f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      =ᵐ[parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T]
      fun z => (f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (e z.1, z.2) :=
  Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
    ((e.continuous.comp continuous_fst).prodMk continuous_snd).measurable
    (detFactor_ne_top e) (map_parabolicCyl_univ_le e T) f

theorem norm_compCLECylL_le {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖compCLECylL e T p f‖ ≤ ((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖ :=
  Lp.norm_compOfMapLeSmul_le (𝕜 := ℝ)
    ((e.continuous.comp continuous_fst).prodMk continuous_snd).measurable
    (detFactor_ne_top e) (map_parabolicCyl_univ_le e T) f

theorem compCLECylL_comp_symm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    compCLECylL e.symm T p (compCLECylL e T p f) = f := by
  refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (fun z : Euc N × ℝ => (e.symm z.1, z.2))
      (parabolicCylinderMeasure Set.univ T) (parabolicCylinderMeasure Set.univ T) :=
    ⟨((e.symm.continuous.comp continuous_fst).prodMk continuous_snd).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (map_parabolicCyl_univ_le e.symm T)⟩
  filter_upwards [coeFn_compCLECylL e.symm T p (compCLECylL e T p f),
    hqmp.ae_eq_comp (coeFn_compCLECylL e T p f)] with z h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2]
  simp

theorem curryCylL_compCLECylL {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    curryCylL N T p (compCLECylL e T p f) =
      (compCLESpaceL e p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (curryCylL N T p f) := by
  refine (eq_curryCylL_of_ae_slice hpt ?_).symm
  have hqmp : QuasiMeasurePreserving (e : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N))) (volume.restrict (Set.univ : Set (Euc N))) :=
    ⟨e.continuous.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (map_volume_restrict_univ_le e)⟩
  filter_upwards [(compCLESpaceL e p).coeFn_compLpL (curryCylL N T p f),
    coeFn_curryCylL hpt f,
    slice_ae_of_ae_eq_parabolicCylinderMeasure (coeFn_compCLECylL e T p f)] with t h1 h2 h3
  rw [h1]
  exact (coeFn_compCLESpaceL e p (curryCylL N T p f t)).trans
    ((hqmp.ae_eq_comp h2).trans h3.symm)

/-- Pullback `u ↦ u ∘ e` on `W^{2,p}(ℝ^N)` for a linear automorphism `e`. -/
def compCLEWkp2L {N : ℕ} (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2 →L[ℝ]
      TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2 :=
  TauCeti.Wkp.compL
    (TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv (k := 2)
      (U := (⊤ : Opens (Euc N))) (V := (⊤ : Opens (Euc N))) e (mapsTo_univ _ _)) hpt

theorem value_compCLEWkp2L_ae {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    (TauCeti.Wkp.value 2 (compCLEWkp2L e p hpt u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => (TauCeti.Wkp.value 2 u : EuclideanSpace ℝ (Fin N) → ℝ) (e x) :=
  TauCeti.Wkp.value_compL_ae
    (TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv (k := 2)
      (U := (⊤ : Opens (Euc N))) (V := (⊤ : Opens (Euc N))) e (mapsTo_univ _ _)) hpt u

theorem grad_compCLEWkp2L_ae {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e p hpt u)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) (e x)) := by
  have hcov := TauCeti.Wkp.IsChangeOfVariables.continuousLinearEquiv (k := 2)
    (U := (⊤ : Opens (Euc N))) (V := (⊤ : Opens (Euc N))) e (mapsTo_univ _ _)
  have hfo : TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e p hpt u) =
      TauCeti.W1p.compL (e : Euc N → Euc N) hpt hcov.differentiableOn hcov.injOn hcov.mapsTo
        hcov.norm_fderiv_le hcov.pos hcov.le_abs_det (TauCeti.Wkp.firstOrder 1 u) :=
    TauCeti.Wkp.firstOrder_compL hcov hpt u
  have hg := TauCeti.W1p.gradient_compL_ae (e : Euc N → Euc N) hpt hcov.differentiableOn
    hcov.injOn hcov.mapsTo hcov.norm_fderiv_le hcov.pos hcov.le_abs_det
    (TauCeti.Wkp.firstOrder 1 u)
  rw [← hfo] at hg
  filter_upwards [hg] with x hx
  rw [hx, e.fderiv]

theorem hess_compCLEWkp2L_ae {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    (TauCeti.Wkp.iteratedGradient 1 (compCLEWkp2L e p hpt u) :
        EuclideanSpace ℝ (Fin N) →
          TauCeti.IteratedGradient (EuclideanSpace ℝ (Fin N)) 1)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint ∘L
        TauCeti.Wkp.iteratedGradient 1 u (e x) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := by
  have htop : ((⊤ : Opens (Euc N)) : Set (Euc N)) = e ⁻¹' ((⊤ : Opens (Euc N)) : Set (Euc N)) := by
    simp
  obtain ⟨w, hw_val, hw_hess, -⟩ :=
    TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv (mu := volume) hpt e htop u
  have heq : compCLEWkp2L e p hpt u = w := by
    refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    exact (value_compCLEWkp2L_ae e hpt u).trans hw_val.symm
  rw [heq]
  exact hw_hess

/-- Anisotropic second-order trace operator `u ↦ tr(A ∘ D² u)` valued in
`L^p(volume.restrict Set.univ)`. -/
def wkpTraceOperatorUnivL {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2 →L[ℝ]
      Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ id
      ⟨measurable_id, by simp [Opens.coe_top]⟩).toContinuousLinearMap).comp
    (((TauCeti.traceCLM ℝ (Euc N)).comp
        (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)).compLpL p
      (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) |>.comp
      (TauCeti.Wkp.iteratedGradientL 1))

theorem coeFn_wkpTraceOperatorUnivL {N : ℕ}
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    (wkpTraceOperatorUnivL A p u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N)))]
      fun x => TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin N))
        (A ∘L TauCeti.Wkp.iteratedGradient 1 u x) := by
  have hmp : MeasurePreserving (id : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N)))
      (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N))) :=
    ⟨measurable_id, by simp [Opens.coe_top]⟩
  let T : (Euc N →L[ℝ] Euc N) →L[ℝ] ℝ :=
    (TauCeti.traceCLM ℝ (Euc N)).comp (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N) A)
  have h1 : (wkpTraceOperatorUnivL A p u : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      (T.compLpL p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))
        (TauCeti.Wkp.iteratedGradientL 1 u) : Euc N → ℝ) := by
    change ((Lp.compMeasurePreserving id hmp
      (T.compLpL p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))
        (TauCeti.Wkp.iteratedGradientL 1 u)) :
      Lp ℝ p (volume.restrict (Set.univ : Set (Euc N)))) : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))] _
    simpa only [Function.comp_id] using Lp.coeFn_compMeasurePreserving
      (T.compLpL p (volume.restrict ((⊤ : Opens (Euc N)) : Set (Euc N)))
        (TauCeti.Wkp.iteratedGradientL 1 u)) hmp
  have h2 := T.coeFn_compLpL (TauCeti.Wkp.iteratedGradientL 1 u)
  rw [TauCeti.Wkp.iteratedGradientL_apply] at h1 h2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]
  rfl

theorem wkpTraceOperatorUnivL_compCLEWkp2L_symm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (v : TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) :
    wkpTraceOperatorUnivL
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p
        (compCLEWkp2L e.symm p hpt v) =
      compCLESpaceL e.symm p (wkpWeakLaplacianUnivL N p v) := by
  refine Lp.ext ?_
  have hqmp : QuasiMeasurePreserving (e.symm : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N))) (volume.restrict (Set.univ : Set (Euc N))) :=
    ⟨e.symm.continuous.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (map_volume_restrict_univ_le e.symm)⟩
  have hlap_ae : (wkpWeakLaplacianUnivL N p v : Euc N → ℝ)
      =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
      fun y => TauCeti.traceCLM ℝ (Euc N) (TauCeti.Wkp.iteratedGradient 1 v y) := by
    filter_upwards [coeFn_wkpWeakLaplacianUnivL v, wkpWeakLaplacian_apply_ae v] with y hy1 hy2
    exact hy1.trans (hy2.trans (TauCeti.traceCLM_apply _).symm)
  have hadj_cancel : (e : Euc N →L[ℝ] Euc N).adjoint ∘L (e.symm : Euc N →L[ℝ] Euc N).adjoint =
      ContinuousLinearMap.id ℝ (Euc N) := by
    apply ContinuousLinearMap.ext
    intro x
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hcomp_cancel : (e.symm : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N) =
      ContinuousLinearMap.id ℝ (Euc N) := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  filter_upwards [
    coeFn_wkpTraceOperatorUnivL ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint)
      (compCLEWkp2L e.symm p hpt v),
    hess_compCLEWkp2L_ae e.symm hpt v,
    coeFn_compCLESpaceL e.symm p (wkpWeakLaplacianUnivL N p v),
    hqmp.ae_eq_comp hlap_ae] with x htr hhess hcs hlap
  simp only [Function.comp_apply] at hlap
  rw [htr, hhess, hcs, hlap]
  have hmul : ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
      ((e.symm : Euc N →L[ℝ] Euc N).adjoint ∘L TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L
        (e.symm : Euc N →L[ℝ] Euc N)) =
      (e : Euc N →L[ℝ] Euc N) ∘L
        (TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L (e.symm : Euc N →L[ℝ] Euc N)) := by
    calc ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
          ((e.symm : Euc N →L[ℝ] Euc N).adjoint ∘L TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L
            (e.symm : Euc N →L[ℝ] Euc N))
        = (e : Euc N →L[ℝ] Euc N) ∘L
            (((e : Euc N →L[ℝ] Euc N).adjoint ∘L (e.symm : Euc N →L[ℝ] Euc N).adjoint) ∘L
              (TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L (e.symm : Euc N →L[ℝ] Euc N))) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (e : Euc N →L[ℝ] Euc N) ∘L
            (TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L (e.symm : Euc N →L[ℝ] Euc N)) := by
          rw [hadj_cancel, ContinuousLinearMap.id_comp]
  rw [hmul, ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc,
    hcomp_cancel, ContinuousLinearMap.comp_id]

end LinearChangeOfVars

/-! ### Section 3: Conjugated Anisotropic Whole-Space Resolvent Operators -/

section ConjugatedResolvent

/-- Anisotropic whole-space cylinder resolvent `(∂_t + λ - tr((e ∘ e†) D²))⁻¹` on
`L^p(ℝ^N × (0, T))`. -/
def conjResolventCyl {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (compCLECylL e.symm T p).comp
    ((wholeSpaceResolventCyl N T lam p hpt).comp (compCLECylL e T p))

@[simp]
theorem conjResolventCyl_apply {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    conjResolventCyl e T lam p hpt f =
      compCLECylL e.symm T p (wholeSpaceResolventCyl N T lam p hpt (compCLECylL e T p f)) := by
  rw [conjResolventCyl]
  rfl

/-- Anisotropic whole-space resolvent time derivative `∂_t (∂_t + λ - tr((e ∘ e†) D²))⁻¹`. -/
def conjResolventDt {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) :=
  (compCLECylL e.symm T p).comp
    ((wholeSpaceResolventDt N T lam hlam p hpt).comp (compCLECylL e T p))

@[simp]
theorem conjResolventDt_apply {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    conjResolventDt e T lam hlam p hpt f =
      compCLECylL e.symm T p (wholeSpaceResolventDt N T lam hlam p hpt (compCLECylL e T p f)) := by
  rw [conjResolventDt]
  rfl

/-- Anisotropic whole-space Bochner `W^{1,p}` time-regularity resolvent. -/
def conjResolventTm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      BochnerW1p T p
        (Lp ℝ p (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin N))))) :=
  (bochnerW1pMapL T p (compCLESpaceL e.symm p)).comp
    ((wholeSpaceResolventTm N T lam hlam p hpt).comp (compCLECylL e T p))

private lemma clm_comp_comp_apply {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Z →L[ℝ] W) (M : Y →L[ℝ] Z) (N : X →L[ℝ] Y) (x : X) :
    (L.comp (M.comp N)) x = L (M (N x)) := rfl

private lemma clm_map_pde_eq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : X →L[ℝ] Y) {a b c d : X} {lam : ℝ} (h : a + lam • b - c = d) :
    S a + lam • S b - S c = S d := by
  rw [← map_smul, ← map_add, ← map_sub, h]

theorem conjResolventTm_apply {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    conjResolventTm e T lam hlam p hpt f =
      bochnerW1pMapL T p (compCLESpaceL e.symm p)
        (wholeSpaceResolventTm N T lam hlam p hpt (compCLECylL e T p f)) :=
  clm_comp_comp_apply (bochnerW1pMapL T p (compCLESpaceL e.symm p))
    (wholeSpaceResolventTm N T lam hlam p hpt) (compCLECylL e T p) f

private lemma compLpL_comp_eq_of_forall {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L₁ : Y →L[ℝ] W) (L₂ : X →L[ℝ] Y) (M₁ : Z →L[ℝ] W) (M₂ : X →L[ℝ] Z)
    (h : ∀ x, L₁ (L₂ x) = M₁ (M₂ x)) (u : Lp X p μ) :
    L₁.compLpL p μ (L₂.compLpL p μ u) = M₁.compLpL p μ (M₂.compLpL p μ u) := by
  refine Lp.ext ?_
  filter_upwards [L₁.coeFn_compLpL (L₂.compLpL p μ u), L₂.coeFn_compLpL u,
    M₁.coeFn_compLpL (M₂.compLpL p μ u), M₂.coeFn_compLpL u] with t h1 h2 h3 h4
  rw [h1, h2, h3, h4, h]

private lemma eq_pde_of_eq {X : Type*} [AddGroup X] [SMul ℝ X]
    {a a' b b' c c' d d' : X} {lam : ℝ}
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (hpde : a' + lam • b' - c' = d') (h4 : d' = d) :
    a + lam • b - c = d := by
  rw [h1, h2, h3, hpde, h4]

/-- Anisotropic whole-space spatial `L^p(0, T; W^{2,p}(ℝ^N))` resolvent. -/
def conjResolventSp {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T) →L[ℝ]
      Lp (TauCeti.Wkp volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p 2) p
        (volume.restrict (Ioo (0 : ℝ) T)) :=
  ((compCLEWkp2L e.symm p hpt).compLpL p (volume.restrict (Ioo (0 : ℝ) T))).comp
    ((wholeSpaceResolventSp N T lam hlam p hpt).comp (compCLECylL e T p))

theorem conjResolventSp_apply {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (T lam : ℝ) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    conjResolventSp e T lam hlam p hpt f =
      (compCLEWkp2L e.symm p hpt).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt (compCLECylL e T p f)) :=
  clm_comp_comp_apply ((compCLEWkp2L e.symm p hpt).compLpL p (volume.restrict (Ioo (0 : ℝ) T)))
    (wholeSpaceResolventSp N T lam hlam p hpt) (compCLECylL e T p) f

theorem bochnerW1pValue_conjResolventTm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pValue (conjResolventTm e T lam hlam p hpt.ne f) =
      curryCylL N T p (conjResolventCyl e T lam p hpt.ne f) := by
  let S := (compCLESpaceL e.symm p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
  have h1 : bochnerW1pValue (conjResolventTm e T lam hlam p hpt.ne f) =
      S (bochnerW1pValue (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    (congrArg bochnerW1pValue (conjResolventTm_apply e T lam hlam hpt.ne f)).trans
      (bochnerW1pValue_bochnerW1pMapL (compCLESpaceL e.symm p) _)
  have h2 : S (bochnerW1pValue
        (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) =
      S (curryCylL N T p (wholeSpaceResolventCyl N T lam p hpt.ne (compCLECylL e T p f))) :=
    congrArg S (bochnerW1pValue_wholeSpaceResolventTm hlam hp1 hpt (compCLECylL e T p f))
  have h3 : S (curryCylL N T p
        (wholeSpaceResolventCyl N T lam p hpt.ne (compCLECylL e T p f))) =
      curryCylL N T p (conjResolventCyl e T lam p hpt.ne f) :=
    (curryCylL_compCLECylL e.symm T hpt.ne _).symm.trans
      (congrArg (curryCylL N T p) (conjResolventCyl_apply e T lam hpt.ne f).symm)
  exact h1.trans (h2.trans h3)

theorem bochnerW1pDeriv_conjResolventTm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pDeriv (conjResolventTm e T lam hlam p hpt.ne f) =
      curryCylL N T p (conjResolventDt e T lam hlam p hpt.ne f) := by
  let S := (compCLESpaceL e.symm p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
  have h1 : bochnerW1pDeriv (conjResolventTm e T lam hlam p hpt.ne f) =
      S (bochnerW1pDeriv (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    (congrArg bochnerW1pDeriv (conjResolventTm_apply e T lam hlam hpt.ne f)).trans
      (bochnerW1pDeriv_bochnerW1pMapL (compCLESpaceL e.symm p) _)
  have h2 : S (bochnerW1pDeriv
        (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) =
      S (curryCylL N T p (wholeSpaceResolventDt N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    congrArg S (bochnerW1pDeriv_wholeSpaceResolventTm hlam hp1 hpt (compCLECylL e T p f))
  have h3 : S (curryCylL N T p
        (wholeSpaceResolventDt N T lam hlam p hpt.ne (compCLECylL e T p f))) =
      curryCylL N T p (conjResolventDt e T lam hlam p hpt.ne f) :=
    (curryCylL_compCLECylL e.symm T hpt.ne _).symm.trans
      (congrArg (curryCylL N T p) (conjResolventDt_apply e T lam hlam hpt.ne f).symm)
  exact h1.trans (h2.trans h3)

theorem valueL_compLpL_conjResolventSp {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    (wkp2ValL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (conjResolventSp e T lam hlam p hpt.ne f) =
      curryCylL N T p (conjResolventCyl e T lam p hpt.ne f) := by
  refine eq_curryCylL_of_ae_slice hpt.ne ?_
  have hsp_val := valueL_compLpL_wholeSpaceResolventSp hlam hp1 hpt (compCLECylL e T p f)
  have hqmp : QuasiMeasurePreserving (e.symm : Euc N → Euc N)
      (volume.restrict (Set.univ : Set (Euc N))) (volume.restrict (Set.univ : Set (Euc N))) :=
    ⟨e.symm.continuous.aemeasurable,
      Measure.absolutelyContinuous_of_le_smul (map_volume_restrict_univ_le e.symm)⟩
  have hcur : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.Wkp.value 2 (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f) t) :
        Euc N → ℝ) =ᵐ[volume.restrict (Set.univ : Set (Euc N))]
        fun y => (wholeSpaceResolventCyl N T lam p hpt.ne (compCLECylL e T p f) :
          Euc N × ℝ → ℝ) (y, t) := by
    have h0 := (wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
      (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))
    rw [hsp_val] at h0
    filter_upwards [h0, coeFn_curryCylL hpt.ne
      (wholeSpaceResolventCyl N T lam p hpt.ne (compCLECylL e T p f))] with t ht1 ht2
    rw [wkp2ValL_apply] at ht1
    rw [← ht1]
    exact ht2
  filter_upwards [(wkp2ValL (⊤ : Opens (Euc N)) p).coeFn_compLpL
      (conjResolventSp e T lam hlam p hpt.ne f),
    (compCLEWkp2L e.symm p hpt.ne).coeFn_compLpL
      (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f)),
    hcur,
    slice_ae_of_ae_eq_parabolicCylinderMeasure
      (coeFn_compCLECylL e.symm T p
        (wholeSpaceResolventCyl N T lam p hpt.ne (compCLECylL e T p f)))] with
    t ht1 ht2 ht3 ht4
  rw [ht1]
  change (wkp2ValL (⊤ : Opens (Euc N)) p
    (((compCLEWkp2L e.symm p hpt.ne).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
      (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))) t) : Euc N → ℝ)
    =ᵐ[volume.restrict (Set.univ : Set (Euc N))] _
  rw [ht2, wkp2ValL_apply]
  exact (value_compCLEWkp2L_ae e.symm hpt.ne _).trans
    ((hqmp.ae_eq_comp ht3).trans ht4.symm)

theorem bochnerW1pHasTraceZero_conjResolventTm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hT : 0 < T) (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pHasTraceZero (conjResolventTm e T lam hlam p hpt.ne f) 0 := by
  simpa only [conjResolventTm_apply, map_zero] using
    bochnerW1pHasTraceZero_bochnerW1pMapL (compCLESpaceL e.symm p)
      (bochnerW1pHasTraceZero_wholeSpaceResolventTm hT hlam hp1 hpt (compCLECylL e T p f))

/-- Exact anisotropic parabolic PDE `∂_t U_tm + λ U_tm - tr((e ∘ e†) D² U_sp) = f`. -/
theorem conjResolvent_pde {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    bochnerW1pDeriv (conjResolventTm e T lam hlam p hpt.ne f) +
        lam • bochnerW1pValue (conjResolventTm e T lam hlam p hpt.ne f) -
        (wkpTraceOperatorUnivL
          ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
            (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (conjResolventSp e T lam hlam p hpt.ne f) =
      curryCylL N T p f := by
  let S := (compCLESpaceL e.symm p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
  have hpde := clm_map_pde_eq S (wholeSpaceResolvent_pde hlam hp1 hpt (compCLECylL e T p f))
  have h1 : bochnerW1pDeriv (conjResolventTm e T lam hlam p hpt.ne f) =
      S (bochnerW1pDeriv (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    (congrArg bochnerW1pDeriv (conjResolventTm_apply e T lam hlam hpt.ne f)).trans
      (bochnerW1pDeriv_bochnerW1pMapL (compCLESpaceL e.symm p) _)
  have h2 : bochnerW1pValue (conjResolventTm e T lam hlam p hpt.ne f) =
      S (bochnerW1pValue (wholeSpaceResolventTm N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    (congrArg bochnerW1pValue (conjResolventTm_apply e T lam hlam hpt.ne f)).trans
      (bochnerW1pValue_bochnerW1pMapL (compCLESpaceL e.symm p) _)
  have h3 : (wkpTraceOperatorUnivL
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T)) (conjResolventSp e T lam hlam p hpt.ne f) =
      S ((wkpWeakLaplacianUnivL N p).compLpL p (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))) :=
    (congrArg ((wkpTraceOperatorUnivL
          ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
            (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T)))
        (conjResolventSp_apply e T lam hlam hpt.ne f)).trans
      (compLpL_comp_eq_of_forall
        (wkpTraceOperatorUnivL
          ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
            (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) p)
        (compCLEWkp2L e.symm p hpt.ne) (compCLESpaceL e.symm p) (wkpWeakLaplacianUnivL N p)
        (wkpTraceOperatorUnivL_compCLEWkp2L_symm e hpt.ne)
        (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f)))
  have h4 : S (curryCylL N T p (compCLECylL e T p f)) = curryCylL N T p f :=
    (curryCylL_compCLECylL e.symm T hpt.ne (compCLECylL e T p f)).symm.trans
      (congrArg (curryCylL N T p) (compCLECylL_comp_symm e T p f))
  exact eq_pde_of_eq h1 h2 h3 hpde h4

/-- Exact `λ⁻¹` cylinder bound with Jacobian cancellation (constant `1`, independent of `e`). -/
theorem norm_conjResolventCyl_le {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    ‖conjResolventCyl e T lam p hpt f‖ ≤ lam⁻¹ * ‖f‖ := by
  have h1 := norm_compCLECylL_le e.symm T p
    (wholeSpaceResolventCyl N T lam p hpt (compCLECylL e T p f))
  have h2 : ‖wholeSpaceResolventCyl N T lam p hpt (compCLECylL e T p f)‖ ≤
      lam⁻¹ * ‖compCLECylL e T p f‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_wholeSpaceResolventCyl_le hlam hpt) (norm_nonneg _))
  have h3 := norm_compCLECylL_le e T p f
  have hfac := detFactor_rpow_mul_symm e p
  calc ‖conjResolventCyl e T lam p hpt f‖
      ≤ ((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ‖wholeSpaceResolventCyl N T lam p hpt (compCLECylL e T p f)‖ := h1
    _ ≤ ((detFactor e.symm) ^ (1 / p).toReal).toReal *
          (lam⁻¹ * (((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hlam.le))
    _ = (((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ((detFactor e) ^ (1 / p).toReal).toReal) * (lam⁻¹ * ‖f‖) := by ring
    _ = lam⁻¹ * ‖f‖ := by rw [hfac, one_mul]

/-- Uniform-in-`(e, T, λ)` maximal `L^p` time-derivative bound (Jacobian cancels identically). -/
theorem exists_norm_conjResolventDt_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖conjResolventDt e T lam hlam p hpt.ne f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_wholeSpaceResolventDt_le N hp1 hpt
  refine ⟨C, hC0, fun e {T lam} hlam f => ?_⟩
  have h1 := norm_compCLECylL_le e.symm T p
    (wholeSpaceResolventDt N T lam hlam p hpt.ne (compCLECylL e T p f))
  have h2 := hC hlam (compCLECylL e T p f)
  have h3 := norm_compCLECylL_le e T p f
  have hfac := detFactor_rpow_mul_symm e p
  calc ‖conjResolventDt e T lam hlam p hpt.ne f‖
      ≤ ((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ‖wholeSpaceResolventDt N T lam hlam p hpt.ne (compCLECylL e T p f)‖ := h1
    _ ≤ ((detFactor e.symm) ^ (1 / p).toReal).toReal *
          (C * (((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖)) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hC0.le)
    _ = (((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ((detFactor e) ^ (1 / p).toReal).toReal) * (C * ‖f‖) := by ring
    _ = C * ‖f‖ := by rw [hfac, one_mul]

private lemma norm_grad_compCLEWkp2L_symm_le {N : ℕ}
    (e : Euc N ≃L[ℝ] Euc N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (v : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    ‖wkp2GradL (⊤ : Opens (Euc N)) p (compCLEWkp2L e.symm p hpt v)‖ ≤
      ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * ((detFactor e.symm) ^ (1 / p).toReal).toReal *
        ‖wkp2GradL (⊤ : Opens (Euc N)) p v‖ := by
  have hg := grad_compCLEWkp2L_ae e.symm hpt v
  have hadj_norm : ‖(e.symm : Euc N →L[ℝ] Euc N).adjoint‖ = ‖(e.symm : Euc N →L[ℝ] Euc N)‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hpt_le : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Euc N)),
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e.symm p hpt v)) x‖ ≤
        ‖(e.symm : Euc N →L[ℝ] Euc N)‖ *
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) (e.symm x)‖ := by
    filter_upwards [hg] with x hx
    rw [hx, ← hadj_norm]
    exact ContinuousLinearMap.le_opNorm _ _
  have heLp : eLpNorm
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e.symm p hpt v))) p
      (volume.restrict (Set.univ : Set (Euc N))) ≤
      ENNReal.ofReal ‖(e.symm : Euc N →L[ℝ] Euc N)‖ *
        (detFactor e.symm ^ (1 / p).toReal *
          eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v)) p
            (volume.restrict (Set.univ : Set (Euc N)))) := by
    have hstep : eLpNorm
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e.symm p hpt v))) p
        (volume.restrict (Set.univ : Set (Euc N))) ≤
        ENNReal.ofReal ‖(e.symm : Euc N →L[ℝ] Euc N)‖ *
          eLpNorm (fun x => TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) (e.symm x)) p
            (volume.restrict (Set.univ : Set (Euc N))) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := p)
        (Lp.aestronglyMeasurable
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (compCLEWkp2L e.symm p hpt v)))) hpt_le
    have hcomp := Measure.eLpNorm_comp_continuousLinearEquiv (volume : Measure (Euc N))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v) : Euc N → Euc N) e.symm p
    rw [Measure.restrict_univ] at hstep ⊢
    exact hstep.trans_eq (congrArg (ENNReal.ofReal ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * ·) hcomp)
  rw [wkp2GradL_apply, wkp2GradL_apply, Lp.norm_def, Lp.norm_def]
  have hne : ENNReal.ofReal ‖(e.symm : Euc N →L[ℝ] Euc N)‖ *
      (detFactor e.symm ^ (1 / p).toReal *
        eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v)) p
          (volume.restrict (Set.univ : Set (Euc N)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (detFactor_ne_top e.symm)) (Lp.eLpNorm_ne_top _))
  have hreal := ENNReal.toReal_mono hne heLp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _),
    ← mul_assoc] at hreal
  exact hreal

private lemma norm_hess_compCLEWkp2L_symm_le {N : ℕ}
    (e : Euc N ≃L[ℝ] Euc N) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (v : TauCeti.Wkp volume (⊤ : Opens (Euc N)) p 2) :
    ‖wkp2HessL (⊤ : Opens (Euc N)) p (compCLEWkp2L e.symm p hpt v)‖ ≤
      ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 * ((detFactor e.symm) ^ (1 / p).toReal).toReal *
        ‖wkp2HessL (⊤ : Opens (Euc N)) p v‖ := by
  have hh := hess_compCLEWkp2L_ae e.symm hpt v
  have hadj_norm : ‖(e.symm : Euc N →L[ℝ] Euc N).adjoint‖ = ‖(e.symm : Euc N →L[ℝ] Euc N)‖ :=
    LinearIsometryEquiv.norm_map _ _
  have hpt_le : ∀ᵐ x ∂volume.restrict (Set.univ : Set (Euc N)),
      ‖TauCeti.Wkp.iteratedGradient 1 (compCLEWkp2L e.symm p hpt v) x‖ ≤
        ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 *
          ‖TauCeti.Wkp.iteratedGradient 1 v (e.symm x)‖ := by
    filter_upwards [hh] with x hx
    rw [hx]
    calc ‖(e.symm : Euc N →L[ℝ] Euc N).adjoint ∘L
            TauCeti.Wkp.iteratedGradient 1 v (e.symm x) ∘L (e.symm : Euc N →L[ℝ] Euc N)‖
        ≤ ‖(e.symm : Euc N →L[ℝ] Euc N).adjoint‖ *
            (‖TauCeti.Wkp.iteratedGradient 1 v (e.symm x)‖ * ‖(e.symm : Euc N →L[ℝ] Euc N)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 *
            ‖TauCeti.Wkp.iteratedGradient 1 v (e.symm x)‖ := by rw [hadj_norm]; ring
  have heLp : eLpNorm
      (TauCeti.Wkp.iteratedGradient 1 (compCLEWkp2L e.symm p hpt v)) p
      (volume.restrict (Set.univ : Set (Euc N))) ≤
      ENNReal.ofReal (‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2) *
        (detFactor e.symm ^ (1 / p).toReal *
          eLpNorm (TauCeti.Wkp.iteratedGradient 1 v) p
            (volume.restrict (Set.univ : Set (Euc N)))) := by
    have hstep : eLpNorm
        (TauCeti.Wkp.iteratedGradient 1 (compCLEWkp2L e.symm p hpt v)) p
        (volume.restrict (Set.univ : Set (Euc N))) ≤
        ENNReal.ofReal (‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2) *
          eLpNorm (fun x => TauCeti.Wkp.iteratedGradient 1 v (e.symm x)) p
            (volume.restrict (Set.univ : Set (Euc N))) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := p)
        (Lp.aestronglyMeasurable (TauCeti.Wkp.iteratedGradient 1 (compCLEWkp2L e.symm p hpt v)))
        hpt_le
    have hcomp := Measure.eLpNorm_comp_continuousLinearEquiv (volume : Measure (Euc N))
      (TauCeti.Wkp.iteratedGradient 1 v : Euc N → TauCeti.IteratedGradient (Euc N) 1) e.symm p
    rw [Measure.restrict_univ] at hstep ⊢
    exact hstep.trans_eq
      (congrArg (ENNReal.ofReal (‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2) * ·) hcomp)
  rw [wkp2HessL_apply, wkp2HessL_apply, Lp.norm_def, Lp.norm_def]
  have hne : ENNReal.ofReal (‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2) *
      (detFactor e.symm ^ (1 / p).toReal *
        eLpNorm (TauCeti.Wkp.iteratedGradient 1 v) p
          (volume.restrict (Set.univ : Set (Euc N)))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (detFactor_ne_top e.symm)) (Lp.eLpNorm_ne_top _))
  have hreal := ENNReal.toReal_mono hne heLp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ← mul_assoc] at hreal
  exact hreal

private lemma norm_compLpL_comp_le_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : X →L[ℝ] Y) (M : X →L[ℝ] X) {K : ℝ}
    (hK : ∀ x : X, ‖L (M x)‖ ≤ K * ‖L x‖) (u : Lp X p μ) :
    ‖L.compLpL p μ (M.compLpL p μ u)‖ ≤ K * ‖L.compLpL p μ u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := K) ?_
  filter_upwards [L.coeFn_compLpL (M.compLpL p μ u), M.coeFn_compLpL u,
    L.coeFn_compLpL u] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3]
  exact hK (u t)

/-- Sharp uniform-in-`(e, T, λ)` spatial gradient bound
`‖∇ u‖_p ≤ C ‖e⁻¹‖ λ^{-1/2} ‖f‖_p`. -/
theorem exists_norm_grad_conjResolventSp_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (conjResolventSp e T lam hlam p hpt.ne f)‖ ≤
        C * ‖(e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
          lam ^ (-1 / 2 : ℝ) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_grad_wholeSpaceResolventSp_le N hp1 hpt
  refine ⟨C, hC0, fun e {T lam} hlam f => ?_⟩
  let K := ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * ((detFactor e.symm) ^ (1 / p).toReal).toReal
  have hK0 : 0 ≤ K := mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg
  have hlp : ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (conjResolventSp e T lam hlam p hpt.ne f)‖ ≤
      K * ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))‖ :=
    norm_compLpL_comp_le_mul (wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p)
      (compCLEWkp2L e.symm p hpt.ne) (norm_grad_compCLEWkp2L_symm_le e hpt.ne)
      (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))
  have h2 := hC hlam (compCLECylL e T p f)
  have h3 := norm_compCLECylL_le e T p f
  have hfac := detFactor_rpow_mul_symm e p
  have hpow0 : 0 ≤ C * lam ^ (-1 / 2 : ℝ) := mul_nonneg hC0.le (Real.rpow_nonneg hlam.le _)
  calc ‖(wkp2GradL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (conjResolventSp e T lam hlam p hpt.ne f)‖
      ≤ K * (C * lam ^ (-1 / 2 : ℝ) * (((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖)) :=
        hlp.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 hpow0)) hK0)
    _ = (((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ((detFactor e) ^ (1 / p).toReal).toReal) *
        (C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * lam ^ (-1 / 2 : ℝ) * ‖f‖) := by
        dsimp only [K]; ring
    _ = C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ * lam ^ (-1 / 2 : ℝ) * ‖f‖ := by rw [hfac, one_mul]

/-- Sharp uniform-in-`(e, T, λ)` spatial Hessian bound
`‖D² u‖_p ≤ C ‖e⁻¹‖² ‖f‖_p`. -/
theorem exists_norm_hess_conjResolventSp_le (N : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
      {T lam : ℝ} (hlam : 0 < lam)
      (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)),
      ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (conjResolventSp e T lam hlam p hpt.ne f)‖ ≤
        C * ‖(e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ^ 2 * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hess_wholeSpaceResolventSp_le N hp1 hpt
  refine ⟨C, hC0, fun e {T lam} hlam f => ?_⟩
  let K := ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 * ((detFactor e.symm) ^ (1 / p).toReal).toReal
  have hK0 : 0 ≤ K := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hlp : ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (conjResolventSp e T lam hlam p hpt.ne f)‖ ≤
      K * ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
        (volume.restrict (Ioo (0 : ℝ) T))
        (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))‖ :=
    norm_compLpL_comp_le_mul (wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p)
      (compCLEWkp2L e.symm p hpt.ne) (norm_hess_compCLEWkp2L_symm_le e hpt.ne)
      (wholeSpaceResolventSp N T lam hlam p hpt.ne (compCLECylL e T p f))
  have h2 := hC hlam (compCLECylL e T p f)
  have h3 := norm_compCLECylL_le e T p f
  have hfac := detFactor_rpow_mul_symm e p
  calc ‖(wkp2HessL (⊤ : Opens (EuclideanSpace ℝ (Fin N))) p).compLpL p
          (volume.restrict (Ioo (0 : ℝ) T))
          (conjResolventSp e T lam hlam p hpt.ne f)‖
      ≤ K * (C * (((detFactor e) ^ (1 / p).toReal).toReal * ‖f‖)) :=
        hlp.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h3 hC0.le)) hK0)
    _ = (((detFactor e.symm) ^ (1 / p).toReal).toReal *
          ((detFactor e) ^ (1 / p).toReal).toReal) *
        (C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 * ‖f‖) := by
        dsimp only [K]; ring
    _ = C * ‖(e.symm : Euc N →L[ℝ] Euc N)‖ ^ 2 * ‖f‖ := by rw [hfac, one_mul]

end ConjugatedResolvent

/-! ### Section 4: Orthogonal Symmetry Equivariance and SPD Factorization -/

section SymmetryAndFactorization

/-- If a linear isometry `R` commutes with `e ∘ e†`, then `O := e⁻¹ ∘ R ∘ e` is a linear
isometry equivalence. -/
def linearIsometryEquivConjOfComm {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hcomm : (R.toLinearIsometry.toContinuousLinearMap) ∘L
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) =
      ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) ∘L
        R.toLinearIsometry.toContinuousLinearMap) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
  let O : Euc N ≃L[ℝ] Euc N := e.trans (R.toContinuousLinearEquiv.trans e.symm)
  { O.toLinearEquiv with
    norm_map' := fun x => by
      have hOOt : (O : Euc N →L[ℝ] Euc N) ∘L (O : Euc N →L[ℝ] Euc N).adjoint =
          ContinuousLinearMap.id ℝ (Euc N) := by
        have hO : (O : Euc N →L[ℝ] Euc N) =
            (e.symm : Euc N →L[ℝ] Euc N) ∘L
              (R.toLinearIsometry.toContinuousLinearMap ∘L (e : Euc N →L[ℝ] Euc N)) := by
          apply ContinuousLinearMap.ext; intro y; rfl
        have hRsymm : R.toLinearIsometry.toContinuousLinearMap ∘L
            R.toLinearIsometry.toContinuousLinearMap.adjoint =
            ContinuousLinearMap.id ℝ (Euc N) := by
          apply ContinuousLinearMap.ext
          intro y
          refine ext_inner_right ℝ fun z => ?_
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
          have h1 : ⟪R (R.toLinearIsometry.toContinuousLinearMap.adjoint y), z⟫_ℝ =
              ⟪R (R.toLinearIsometry.toContinuousLinearMap.adjoint y), R (R.symm z)⟫_ℝ := by
            rw [R.apply_symm_apply]
          rw [show (R.toLinearIsometry.toContinuousLinearMap)
                (R.toLinearIsometry.toContinuousLinearMap.adjoint y) =
                R (R.toLinearIsometry.toContinuousLinearMap.adjoint y) from rfl,
            h1, R.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
          exact congrArg (fun w => ⟪y, w⟫_ℝ) (R.apply_symm_apply z)
        have hRA : R.toLinearIsometry.toContinuousLinearMap ∘L
            ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
            R.toLinearIsometry.toContinuousLinearMap.adjoint =
            (e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint := by
          rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc,
            ContinuousLinearMap.comp_assoc, hRsymm, ContinuousLinearMap.comp_id]
        have he_id : (e.symm : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N) =
            ContinuousLinearMap.id ℝ (Euc N) := by
          apply ContinuousLinearMap.ext; intro y; simp
        have headj_id : (e : Euc N →L[ℝ] Euc N).adjoint ∘L (e.symm : Euc N →L[ℝ] Euc N).adjoint =
            ContinuousLinearMap.id ℝ (Euc N) := by
          apply ContinuousLinearMap.ext
          intro y
          refine ext_inner_right ℝ fun z => ?_
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
          simp
        rw [hO, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
        calc ((e.symm : Euc N →L[ℝ] Euc N) ∘L
              (R.toLinearIsometry.toContinuousLinearMap ∘L (e : Euc N →L[ℝ] Euc N))) ∘L
              (((e : Euc N →L[ℝ] Euc N).adjoint ∘L
                R.toLinearIsometry.toContinuousLinearMap.adjoint) ∘L
                (e.symm : Euc N →L[ℝ] Euc N).adjoint)
            = (e.symm : Euc N →L[ℝ] Euc N) ∘L
                ((R.toLinearIsometry.toContinuousLinearMap ∘L
                  ((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
                  R.toLinearIsometry.toContinuousLinearMap.adjoint) ∘L
                  (e.symm : Euc N →L[ℝ] Euc N).adjoint) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = (e.symm : Euc N →L[ℝ] Euc N) ∘L
                (((e : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N).adjoint) ∘L
                  (e.symm : Euc N →L[ℝ] Euc N).adjoint) := by rw [hRA]
          _ = ((e.symm : Euc N →L[ℝ] Euc N) ∘L (e : Euc N →L[ℝ] Euc N)) ∘L
                ((e : Euc N →L[ℝ] Euc N).adjoint ∘L (e.symm : Euc N →L[ℝ] Euc N).adjoint) := by
              simp only [ContinuousLinearMap.comp_assoc]
          _ = ContinuousLinearMap.id ℝ (Euc N) := by
              rw [he_id, headj_id, ContinuousLinearMap.id_comp]
      have hOt_eq : ∀ y, (O : Euc N →L[ℝ] Euc N).adjoint y = O.symm y := fun y => by
        have h1 : O ((O : Euc N →L[ℝ] Euc N).adjoint y) = y :=
          ContinuousLinearMap.ext_iff.1 hOOt y
        simpa using congrArg O.symm h1
      have hOt_norm : ∀ y, ‖(O : Euc N →L[ℝ] Euc N).adjoint y‖ = ‖y‖ := fun y => by
        have hsq : ‖(O : Euc N →L[ℝ] Euc N).adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ContinuousLinearMap.adjoint_inner_left]
          exact congrArg (fun z => ⟪y, z⟫_ℝ) (ContinuousLinearMap.ext_iff.1 hOOt y)
        nlinarith [norm_nonneg ((O : Euc N →L[ℝ] Euc N).adjoint y), norm_nonneg y]
      have hx := hOt_norm (O x)
      rw [hOt_eq, O.symm_apply_apply] at hx
      exact hx.symm }

/-- Reflection/orthogonal equivariance of the anisotropic resolvent when `R` commutes with
`e ∘ e†`. -/
theorem conjResolventCyl_compIsoCylL {N : ℕ}
    (e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (R : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (hcomm : (R.toLinearIsometry.toContinuousLinearMap) ∘L
        ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
          (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) =
      ((e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) ∘L
        R.toLinearIsometry.toContinuousLinearMap)
    {T lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    (f : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (EuclideanSpace ℝ (Fin N))) T)) :
    conjResolventCyl e T lam p hpt (compIsoCylL R T p f) =
      compIsoCylL R T p (conjResolventCyl e T lam p hpt f) := by
  let O := linearIsometryEquivConjOfComm e R hcomm
  have hO_apply : ∀ y, O y = e.symm (R (e y)) := fun _ => rfl
  have h1 : compCLECylL e T p (compIsoCylL R T p f) =
      compIsoCylL O T p (compCLECylL e T p f) := by
    refine Lp.ext ?_
    have hqE : QuasiMeasurePreserving (fun z : Euc N × ℝ => (e z.1, z.2))
        (parabolicCylinderMeasure Set.univ T) (parabolicCylinderMeasure Set.univ T) :=
      ⟨((e.continuous.comp continuous_fst).prodMk continuous_snd).aemeasurable,
        Measure.absolutelyContinuous_of_le_smul (map_parabolicCyl_univ_le e T)⟩
    have hqO : QuasiMeasurePreserving (fun z : Euc N × ℝ => (O z.1, z.2))
        (parabolicCylinderMeasure Set.univ T) (parabolicCylinderMeasure Set.univ T) := by
      have hmp : MeasurePreserving (fun z : Euc N × ℝ => (O z.1, z.2))
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
        rw [parabolicCylinderMeasure_def, Measure.restrict_univ]
        exact O.measurePreserving.prod (MeasurePreserving.id _)
      exact hmp.quasiMeasurePreserving
    filter_upwards [coeFn_compCLECylL e T p (compIsoCylL R T p f),
      hqE.ae_eq_comp (coeFn_compIsoCylL R T p f),
      coeFn_compIsoCylL O T p (compCLECylL e T p f),
      hqO.ae_eq_comp (coeFn_compCLECylL e T p f)] with z hz1 hz2 hz3 hz4
    simp only [Function.comp_apply] at hz2 hz4
    rw [hz1, hz2, hz3, hz4]
    simp [hO_apply]
  have h2 : ∀ g : Lp ℝ p (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T),
      compCLECylL e.symm T p (compIsoCylL O T p g) =
        compIsoCylL R T p (compCLECylL e.symm T p g) := fun g => by
    refine Lp.ext ?_
    have hqEs : QuasiMeasurePreserving (fun z : Euc N × ℝ => (e.symm z.1, z.2))
        (parabolicCylinderMeasure Set.univ T) (parabolicCylinderMeasure Set.univ T) :=
      ⟨((e.symm.continuous.comp continuous_fst).prodMk continuous_snd).aemeasurable,
        Measure.absolutelyContinuous_of_le_smul (map_parabolicCyl_univ_le e.symm T)⟩
    have hqR : QuasiMeasurePreserving (fun z : Euc N × ℝ => (R z.1, z.2))
        (parabolicCylinderMeasure Set.univ T) (parabolicCylinderMeasure Set.univ T) := by
      have hmp : MeasurePreserving (fun z : Euc N × ℝ => (R z.1, z.2))
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T)
          (parabolicCylinderMeasure (Set.univ : Set (Euc N)) T) := by
        rw [parabolicCylinderMeasure_def, Measure.restrict_univ]
        exact R.measurePreserving.prod (MeasurePreserving.id _)
      exact hmp.quasiMeasurePreserving
    filter_upwards [coeFn_compCLECylL e.symm T p (compIsoCylL O T p g),
      hqEs.ae_eq_comp (coeFn_compIsoCylL O T p g),
      coeFn_compIsoCylL R T p (compCLECylL e.symm T p g),
      hqR.ae_eq_comp (coeFn_compCLECylL e.symm T p g)] with z hz1 hz2 hz3 hz4
    simp only [Function.comp_apply] at hz2 hz4
    rw [hz1, hz2, hz3, hz4]
    simp [hO_apply]
  rw [conjResolventCyl_apply, conjResolventCyl_apply, h1,
    wholeSpaceResolventCyl_compIsoCylL hlam hpt O, h2]

/-- Every symmetric positive-definite operator `A` on `ℝ^N` (`1 ≤ N`) with `μ ‖ξ‖² ≤ ⟪A ξ, ξ⟫`
factors as `A = e ∘ e†` with `‖e⁻¹‖ ≤ (√μ)⁻¹`. -/
theorem exists_factor_of_isSymmetric_posDef {N : ℕ} (hN : 1 ≤ N)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hSym : (A : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ ξ : EuclideanSpace ℝ (Fin N), μ * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) :
    ∃ e : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N),
      (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∘L
        (e : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint = A ∧
      ‖(e.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ (√μ)⁻¹ := by
  obtain ⟨e, hee, -, he⟩ :=
    A.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric hSym hμ hpos
      (ν := EuclideanSpace.single ⟨0, hN⟩ 1)
  exact ⟨e, hee, ContinuousLinearMap.opNorm_le_bound _ (by positivity) he⟩

end SymmetryAndFactorization

end TauCeti.PDE
