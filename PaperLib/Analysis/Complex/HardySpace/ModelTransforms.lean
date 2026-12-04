/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.VectorModelSpace
public import PaperLib.Analysis.Complex.HardySpace.OperatorFrostman

import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Anti-Analytic Conjugation and Operator Crofoot Transforms on Vector Model Spaces

This module constructs the two fundamental unitary equivalences between vector-valued model spaces
on an arbitrary complex Hilbert space $H$:

1. **Dual inner symbol and anti-analytic conjugation (`dualSymbol`, `modelFlipAmb`, `modelFlip`)**:
   Reflecting and taking pointwise adjoints, $\widetilde{F}(t) = F(-t)^*$, preserves $H^\infty$,
   inner symbols, and pure inner symbols, with $\widehat{\widetilde{F}}(n) = \widehat{F}(n)^*$ and
   $\widetilde{F}(w) = F(\overline{w})^*$. The unitary conjugation
   $(\tau_\Theta^{\mathrm{amb}} f)(t) = e^{-2\pi i t} \Theta(-t)^* f(-t)$ maps
   `VectorModelSpace Θ` isometrically onto `VectorModelSpace (dualSymbol Θ)` with adjoint
   `modelFlip (dualSymbol Θ)`, intertwining $S_\Theta$ with $S_{\widetilde{\Theta}}^*$ and
   $D_\Theta$ with the dual defect operator $\widetilde{D}_\Theta = I - S_\Theta^* S_\Theta$.
2. **Dual defect spaces and kernels (`dualModelDefectOp`, `dualModelSzegoKernel`,
   `dualModelDefectSpace`)**: Under $\tau_{\widetilde{\Theta}}$, the dual defect space
   $\widetilde{\mathcal{D}}_\Theta = \{\bar{z}(\Theta(z) - \Theta(0)) x\}$ satisfies
   $\widetilde{D}_\Theta(\widetilde{k}_0^\Theta x) = \widetilde{k}_0^\Theta((I - \Theta(0)^*
   \Theta(0)) x)$ and $\langle f, \widetilde{k}_w^\Theta x \rangle =
   \langle (\tau_\Theta f)(\overline{w}), x \rangle$.
3. **Frostman inner shift and operator Crofoot transform (`frostmanSymbol`, `crofootTransformAmb`,
   `crofootTransform`)**: For a strict contraction $W \in \mathcal{L}(H)$ ($\|W\| < 1$) and an
   inner symbol $\Theta$, the Frostman symbol
   $\Theta^W = -W + D_{W^*}(I - \Theta W^*)^{-1}\Theta D_W$ is an inner symbol (pure iff $\Theta$
   is pure) satisfying $(\Theta^W)^{-W} = \Theta$, and $J_W^{\Theta,\mathrm{amb}} =
   M_{D_{W^*}(I - \Theta W^*)^{-1}}$ restricts to a unitary equivalence
   $J_W^\Theta \colon K_\Theta \xrightarrow{\sim} K_{\Theta^W}$ with inverse and adjoint
   $J_{-W}^{\Theta^W}$, preserving $K_\Theta^\infty$.

All results are proved under standard Lean axioms.

## Main declarations

* `VectorHardy.dualSymbol`, `VectorHardy.IsInnerSymbol.dual`, `VectorHardy.IsPureInner.dual`:
  reflection-adjoint dual symbol $\widetilde{\Theta}(t) = \Theta(-t)^*$.
* `VectorHardy.modelFlipAmb`, `VectorHardy.modelFlip`, `VectorHardy.modelFlip_compressedShift`:
  anti-analytic conjugation
  $\tau_\Theta \colon K_\Theta \simeq_{\mathrm{li}} K_{\widetilde{\Theta}}$
  intertwining $S_\Theta$ with $S_{\widetilde{\Theta}}^*$.
* `VectorHardy.dualModelDefectOp`, `VectorHardy.dualModelSzegoKernel`,
  `VectorHardy.dualModelDefectSpace`, `VectorHardy.dualModelDefectOp_kernel`: dual defect
  operator, dual kernel, and corrected dual defect action.
* `VectorHardy.frostmanSymbol`, `VectorHardy.isInnerSymbol_frostmanSymbol`,
  `VectorHardy.isPureInner_frostmanSymbol`, `VectorHardy.frostmanSymbol_involution`: Frostman
  shift $\Theta^W$ on inner symbols.
* `VectorHardy.crofootTransformAmb`, `VectorHardy.crofootTransform`,
  `VectorHardy.coe_crofootTransform_symm`: generalized operator Crofoot unitary
  $J_W^\Theta \colon K_\Theta \simeq_{\mathrm{li}} K_{\Theta^W}$.
-/

public section

noncomputable section

open Filter MeasureTheory Submodule Topology
open scoped ENNReal InnerProductSpace ComplexConjugate InnerProduct

namespace VectorHardy

private lemma one_comp_self {𝕜 E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [AddCommMonoid F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F] (A : E →L[𝕜] F) :
    (1 : F →L[𝕜] F) ∘L A = A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

private lemma self_comp_one {𝕜 E F : Type*} [Semiring 𝕜] [AddCommMonoid E] [AddCommMonoid F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F] (A : E →L[𝕜] F) :
    A ∘L (1 : E →L[𝕜] E) = A :=
  ContinuousLinearMap.ext fun _ ↦ rfl

section DualAndTau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma mpNeg :
    MeasurePreserving (fun t : UnitAddCircle ↦ -t) circleMeasure circleMeasure :=
  Measure.measurePreserving_neg circleMeasure

private lemma ae_neg {p : UnitAddCircle → Prop} (h : ∀ᵐ t ∂circleMeasure, p t) :
    ∀ᵐ t ∂circleMeasure, p (-t) := by
  change circleMeasure {t | ¬p (-t)} = 0
  change circleMeasure {t | ¬p t} = 0 at h
  rw [show {t : UnitAddCircle | ¬p (-t)} = (fun t ↦ -t) ⁻¹' {t | ¬p t} from rfl]
  exact mpNeg.quasiMeasurePreserving.preimage_null h

/-- Reflection-adjoint dual symbol $\widetilde{F}(t) = F(-t)^*$ in
$L^\infty(\mathbb{T}; \mathcal{L}(H))$. -/
def dualSymbol (F : Lp (H →L[ℂ] H) ∞ circleMeasure) : Lp (H →L[ℂ] H) ∞ circleMeasure :=
  star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t) mpNeg F)

/-- Almost-everywhere pointwise formula for `dualSymbol F`. -/
theorem coeFn_dualSymbol (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    (dualSymbol F : UnitAddCircle → (H →L[ℂ] H)) =ᵐ[circleMeasure] fun t ↦ (F (-t))† := by
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t) mpNeg F),
    Lp.coeFn_compMeasurePreserving F mpNeg] with t hs hc
  rw [dualSymbol, hs, Pi.star_apply, ContinuousLinearMap.star_eq_adjoint, hc]
  rfl

/-- `dualSymbol` is an involution: $\widetilde{\widetilde{F}} = F$. -/
@[simp]
theorem dualSymbol_dualSymbol (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    dualSymbol (dualSymbol F) = F := by
  apply Lp.ext
  filter_upwards [coeFn_dualSymbol (dualSymbol F), ae_neg (coeFn_dualSymbol F)] with t ht1 ht2
  rw [ht1, ht2]; simp

/-- `dualSymbol 1 = 1`. -/
@[simp]
theorem dualSymbol_one :
    dualSymbol (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_dualSymbol (1 : Lp (H →L[ℂ] H) ∞ circleMeasure),
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
    ae_neg (Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure))] with t h1 h2 h3
  rw [h1, h3, h2]
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]; rfl

/-- `dualSymbol` reverses multiplication: $\widetilde{F G} = \widetilde{G} \widetilde{F}$. -/
theorem dualSymbol_mul (F G : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    dualSymbol (F * G) = dualSymbol G * dualSymbol F := by
  apply Lp.ext
  have hmul : ((F * G : Lp (H →L[ℂ] H) ∞ circleMeasure) :
      UnitAddCircle → (H →L[ℂ] H)) =ᵐ[circleMeasure] fun t ↦ F t * G t := Lp.coeFn_mul F G
  filter_upwards [coeFn_dualSymbol (F * G), Lp.coeFn_mul (dualSymbol G) (dualSymbol F),
    coeFn_dualSymbol G, coeFn_dualSymbol F, ae_neg hmul] with
    t h1 h2 h3 h4 h5
  rw [h1, h2, Pi.mul_apply, h3, h4, h5]
  simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]

/-- `dualSymbol` preserves the $L^\infty$ norm. -/
@[simp]
theorem norm_dualSymbol (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    ‖dualSymbol F‖ = ‖F‖ := by rw [dualSymbol, norm_star, Lp.norm_compMeasurePreserving]

/-- Fourier coefficients of `dualSymbol F` are the adjoints of the Fourier coefficients of `F`. -/
@[simp]
theorem fourierCoeff_dualSymbol (F : Lp (H →L[ℂ] H) ∞ circleMeasure) (n : ℤ) :
    fourierCoeff (dualSymbol F : UnitAddCircle → (H →L[ℂ] H)) n =
      (fourierCoeff (F : UnitAddCircle → (H →L[ℂ] H)) n)† := by
  rw [dualSymbol, fourierCoeff_star_op, Lp.fourierCoeff_compMeasurePreserving_neg, neg_neg]

/-- `dualSymbol F ∈ hardyInfty` iff `F ∈ hardyInfty`. -/
theorem dualSymbol_mem_hardyInfty_iff (F : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    dualSymbol F ∈ hardyInfty (H →L[ℂ] H) ↔ F ∈ hardyInfty (H →L[ℂ] H) := by
  simp only [mem_hardyInfty_iff, fourierCoeff_dualSymbol]
  exact ⟨fun h n hn ↦ ContinuousLinearMap.adjoint.injective (by simpa using h n hn),
    fun h n hn ↦ by rw [h n hn, map_zero]⟩

/-- Disk evaluation of `dualSymbol F`: $\widetilde{F}(w) = F(\overline{w})^*$. -/
theorem opDiskEval_dualSymbol {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (dualSymbol F) ((dualSymbol_mem_hardyInfty_iff F).mpr hF) w =
      (opDiskEval F hF (conj w))† := by
  have hwc : ‖conj w‖ < 1 := by simpa using hw
  have hsum : HasSum
      (fun n : ℕ ↦ (conj w) ^ n • fourierCoeff (F : UnitAddCircle → (H →L[ℂ] H)) (n : ℤ))
      (opDiskEval F hF (conj w)) := by
    rw [opDiskEval_def]
    simpa only [fourierCoeff_linftyToL2] using
      hasSum_diskEval ⟨linftyToL2 F, (linftyToL2_mem_hardySubmodule_iff F).mpr hF⟩ hwc
  have hadj := hsum.map ContinuousLinearMap.adjoint ContinuousLinearMap.adjoint.continuous
  rw [opDiskEval_def]
  refine (hasSum_diskEval ⟨linftyToL2 (dualSymbol F),
    (linftyToL2_mem_hardySubmodule_iff _).mpr ((dualSymbol_mem_hardyInfty_iff F).mpr hF)⟩
    hw).unique ?_
  convert hadj using 1
  funext n
  simp [fourierCoeff_linftyToL2, fourierCoeff_dualSymbol, ContinuousLinearMap.adjoint.map_smulₛₗ]

/-- The dual of an inner symbol is an inner symbol. -/
theorem IsInnerSymbol.dual {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    IsInnerSymbol (dualSymbol Θ) := by
  rw [isInnerSymbol_iff]
  refine ⟨(dualSymbol_mem_hardyInfty_iff Θ).mpr hΘ.mem_hardyInfty, ?_⟩
  filter_upwards [coeFn_dualSymbol Θ, ae_neg hΘ.ae_unitary] with
    t hd ⟨h1, h2⟩
  rw [hd]
  refine ⟨?_, ?_⟩
  · simpa using h2
  · simpa using h1

/-- The dual of a pure inner symbol is pure inner. -/
theorem IsPureInner.dual {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hp : IsPureInner Θ) :
    IsPureInner (dualSymbol Θ) := by
  refine isPureInner_iff.mpr ⟨hp.isInnerSymbol.dual, fun _ ↦ ?_⟩
  rw [opDiskEval_zero_arg, fourierCoeff_dualSymbol,
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
  exact hp.norm_fourierCoeff_zero_lt_one

private def circleReflectL2 :
    Lp H 2 circleMeasure ≃ₗᵢ[ℂ] Lp H 2 circleMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ mpNeg mpNeg (Eventually.of_forall neg_neg)

omit [CompleteSpace H] in
private lemma fourierCoeff_circleReflectL2 (v : Lp H 2 circleMeasure) (k : ℤ) :
    fourierCoeff (circleReflectL2 v : UnitAddCircle → H) k =
      fourierCoeff (v : UnitAddCircle → H) (-k) := by
  have hcr : circleReflectL2 v = Lp.compMeasurePreserving (fun t : UnitAddCircle ↦ -t) mpNeg v :=
    Lp.compMeasurePreservingₗᵢEquiv_apply ℂ mpNeg mpNeg (Eventually.of_forall neg_neg) v
  rw [hcr, Lp.fourierCoeff_compMeasurePreserving_neg]

/-- Ambient conjugation operator $\tau_\Theta^{\mathrm{amb}} \colon L^2(\mathbb{T}; H) \to
L^2(\mathbb{T}; H)$, acting a.e. by $(\tau_\Theta^{\mathrm{amb}} f)(t) =
e^{-2\pi i t} \Theta(-t)^* f(-t)$. -/
def modelFlipAmb (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure :=
  opMulL2 (fourierLp (T := 1) ∞ (-1) • (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)) ∘L
    opMulL2 (dualSymbol Θ) ∘L (circleReflectL2 (H := H) :
      Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure)

/-- Almost-everywhere action of `modelFlipAmb Θ`. -/
theorem coeFn_modelFlipAmb (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H 2 circleMeasure) :
    (modelFlipAmb Θ f : UnitAddCircle → H) =ᵐ[circleMeasure]
      fun t ↦ fourier (-1) t • (((Θ (-t))†) (f (-t))) := by
  rw [modelFlipAmb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    opMulL2_smul_one]
  filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1))
      (opMulL2 (dualSymbol Θ) ((circleReflectL2 (H := H) :
        Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure) f)),
    coeFn_fourierLp (T := 1) ∞ (-1),
    coeFn_opMulL2 (dualSymbol Θ) ((circleReflectL2 (H := H) :
      Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure) f),
    coeFn_dualSymbol Θ,
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ mpNeg mpNeg (Eventually.of_forall neg_neg) f] with
    t h1 h2 h3 h4 h5
  have h5' : (((circleReflectL2 (H := H) :
      Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure) f : Lp H 2 circleMeasure) :
      UnitAddCircle → H) t = f (-t) := by
    rw [LinearIsometryEquiv.coe_coe'']
    exact h5
  rw [h1, h2, h3, h4, h5']

/-- Composition of `modelFlipAmb (dualSymbol Θ)` and `modelFlipAmb Θ` is the identity for inner
`Θ`. -/
@[simp]
theorem modelFlipAmb_dual_comp_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    modelFlipAmb (dualSymbol Θ) ∘L modelFlipAmb Θ = 1 := by
  ext f : 1
  apply Lp.ext
  have h1 := coeFn_modelFlipAmb (dualSymbol Θ) (modelFlipAmb Θ f)
  have h2 := ae_neg (coeFn_modelFlipAmb Θ f)
  have h3 := ae_neg (coeFn_dualSymbol Θ)
  filter_upwards [h1, h2, h3, hΘ.ae_unitary] with t ht1 ht2 ht3 ⟨_, hU2⟩
  rw [ContinuousLinearMap.comp_apply, ht1, ht2, ht3, one_apply_eq_self, neg_neg,
    ContinuousLinearMap.adjoint_adjoint, map_smul, smul_smul]
  have hf0 : (-1 : ℤ) + -(-1 : ℤ) = 0 := by ring
  have hneg : fourier (-1 : ℤ) (-t) = fourier (-(-1 : ℤ)) t := by
    simp [fourier_apply, smul_neg, neg_smul]
  rw [hneg, ← fourier_add, hf0, fourier_zero, one_smul]
  exact DFunLike.congr_fun hU2 (f t)

/-- Adjoint of `modelFlipAmb Θ` is `modelFlipAmb (dualSymbol Θ)`. -/
@[simp]
theorem adjoint_modelFlipAmb (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    (modelFlipAmb Θ)† = modelFlipAmb (dualSymbol Θ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  have hL : (∫ t : UnitAddCircle, ⟪(modelFlipAmb (dualSymbol Θ) f) t, g t⟫_ℂ ∂circleMeasure) =
      ∫ t : UnitAddCircle,
        ⟪fourier (-1) t • (((dualSymbol Θ (-t))†) (f (-t))), g t⟫_ℂ ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modelFlipAmb (dualSymbol Θ) f] with t ht
    rw [ht]
  have hR : (∫ t : UnitAddCircle, ⟪f t, (modelFlipAmb Θ g) t⟫_ℂ ∂circleMeasure) =
      ∫ t : UnitAddCircle,
        ⟪f t, fourier (-1) t • (((Θ (-t))†) (g (-t)))⟫_ℂ ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modelFlipAmb Θ g] with t ht
    rw [ht]
  rw [hL, hR, ← integral_neg_eq_self (μ := circleMeasure)
    (fun t : UnitAddCircle ↦ ⟪f t, fourier (-1) t • (((Θ (-t))†) (g (-t)))⟫_ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_neg (coeFn_dualSymbol Θ)] with t hdt
  rw [hdt, ContinuousLinearMap.adjoint_adjoint, neg_neg, inner_smul_left, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, ← fourier_neg]
  have hneg : fourier (-1 : ℤ) (-t) = fourier (1 : ℤ) t := by
    simp [fourier_apply, smul_neg, neg_smul]
  rw [hneg, neg_neg]

private lemma modelFlipAmb_toeplitz_mem_orthogonal {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (g : HardySpace H) :
    modelFlipAmb Θ ((opToeplitz Θ g : HardySpace H) : Lp H 2 circleMeasure) ∈
      (hardySubmodule H)ᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]
  intro n
  have hae : (modelFlipAmb Θ ((opToeplitz Θ g : HardySpace H) : Lp H 2 circleMeasure) :
      UnitAddCircle → H) =ᵐ[circleMeasure]
      (Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1))
        (circleReflectL2 (g : Lp H 2 circleMeasure)) : UnitAddCircle → H) := by
    filter_upwards [coeFn_modelFlipAmb Θ ((opToeplitz Θ g : HardySpace H) : Lp H 2 circleMeasure),
      ae_neg (coeFn_opMulL2 Θ (g : Lp H 2 circleMeasure)),
      ae_neg hΘ.ae_unitary,
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1))
        (circleReflectL2 (g : Lp H 2 circleMeasure)),
      coeFn_fourierLp (T := 1) ∞ (-1),
      Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ mpNeg mpNeg (Eventually.of_forall neg_neg)
        (g : Lp H 2 circleMeasure)] with t ht1 ht2 ⟨hU1, _⟩ ht4 ht5 ht6
    rw [ht1, coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty, ht2, ht4, ht5]
    have hg0 : ((Θ (-t))†) (Θ (-t) ((g : Lp H 2 circleMeasure) (-t))) =
        (g : Lp H 2 circleMeasure) (-t) := DFunLike.congr_fun hU1 _
    have ht6' : (circleReflectL2 (g : Lp H 2 circleMeasure) : UnitAddCircle → H) t =
        (g : Lp H 2 circleMeasure) (-t) := ht6
    rw [hg0, ht6']
  rw [congrFun (fourierCoeff_congr_ae hae) n, fourierCoeff_fourierLp_smul, sub_neg_eq_add,
    fourierCoeff_circleReflectL2]
  exact (mem_hardySubmodule_iff _).mp g.2 (-(n + 1 : ℤ)) (by omega)

private lemma modelFlipAmb_orthogonal_mem_toeplitz {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {u : Lp H 2 circleMeasure} (hu : u ∈ (hardySubmodule H)ᗮ) :
    ∃ g : HardySpace H,
      modelFlipAmb (dualSymbol Θ) u =
        ((opToeplitz Θ g : HardySpace H) : Lp H 2 circleMeasure) := by
  let v : Lp H 2 circleMeasure :=
    Lp.multiplicationOperator (fourierLp (T := 1) ∞ (-1)) (circleReflectL2 u)
  have hv : v ∈ hardySubmodule H := by
    rw [mem_hardySubmodule_iff]
    intro n hn
    rw [fourierCoeff_fourierLp_smul, sub_neg_eq_add, fourierCoeff_circleReflectL2]
    have hk : 0 ≤ -(n + 1 : ℤ) := by omega
    obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hk_eq]
    exact (mem_hardySubmodule_orthogonal_iff u).mp hu k
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty]
  apply Lp.ext
  filter_upwards [coeFn_modelFlipAmb (dualSymbol Θ) u,
    ae_neg (coeFn_dualSymbol Θ),
    coeFn_opMulL2 Θ v,
    Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1)) (circleReflectL2 u),
    coeFn_fourierLp (T := 1) ∞ (-1),
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ mpNeg mpNeg (Eventually.of_forall neg_neg) u] with
    t h1 h2 h3 h4 h5 h6
  have h6' : (circleReflectL2 u : UnitAddCircle → H) t = u (-t) := h6
  rw [h1, h2, h3, h4, h5, h6']
  simp

/-- `modelFlipAmb Θ` maps `VectorModelSpace Θ` into `vectorModelSubmodule (dualSymbol Θ)`. -/
theorem modelFlipAmb_mem_dual_vectorModelSubmodule {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) :
    ∃ h : modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure) ∈ hardySubmodule H,
      (⟨modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure), h⟩ : HardySpace H) ∈
        vectorModelSubmodule (dualSymbol Θ) := by
  have hH2 : modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure) ∈ hardySubmodule H := by
    have horth : modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure) ∈
        (hardySubmodule H)ᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hd := adjoint_modelFlipAmb (dualSymbol Θ)
      rw [dualSymbol_dualSymbol] at hd
      rw [← hd, ContinuousLinearMap.adjoint_inner_right]
      obtain ⟨g, hg⟩ := modelFlipAmb_orthogonal_mem_toeplitz hΘ hu
      rw [hg]
      exact (mem_vectorModelSubmodule_iff Θ (f : HardySpace H)).mp f.2 g
    rw [Submodule.orthogonal_orthogonal] at horth
    exact horth
  refine ⟨hH2, ?_⟩
  rw [mem_vectorModelSubmodule_iff]
  intro g
  change ⟪((opToeplitz (dualSymbol Θ) g : HardySpace H) : Lp H 2 circleMeasure),
    modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = 0
  have hd := adjoint_modelFlipAmb (dualSymbol Θ)
  rw [dualSymbol_dualSymbol] at hd
  rw [← hd, ContinuousLinearMap.adjoint_inner_right]
  exact (Submodule.mem_orthogonal' _ _).mp
    (modelFlipAmb_toeplitz_mem_orthogonal hΘ.dual g) _ (f : HardySpace H).2

/-- Unitary anti-analytic conjugation $\tau_\Theta \colon K_\Theta \simeq_{\mathrm{li}}
K_{\widetilde{\Theta}}$. -/
def modelFlip {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    VectorModelSpace Θ ≃ₗᵢ[ℂ] VectorModelSpace (dualSymbol Θ) where
  toFun f :=
    ⟨⟨modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure),
      (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ f).1⟩,
      (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ f).2⟩
  invFun g :=
    ⟨⟨modelFlipAmb (dualSymbol Θ) ((g : HardySpace H) : Lp H 2 circleMeasure),
      (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ.dual g).1⟩,
      by
        have hm := (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ.dual g).2
        rwa [dualSymbol_dualSymbol] at hm⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext
    exact map_add (modelFlipAmb Θ) _ _
  map_smul' c _ := by
    apply Subtype.ext; apply Subtype.ext
    exact map_smul (modelFlipAmb Θ) c _
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext
    change modelFlipAmb (dualSymbol Θ)
      (modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure)) = _
    rw [← ContinuousLinearMap.comp_apply, modelFlipAmb_dual_comp_self hΘ,
      one_apply_eq_self]
  right_inv g := by
    apply Subtype.ext; apply Subtype.ext
    change modelFlipAmb Θ
      (modelFlipAmb (dualSymbol Θ) ((g : HardySpace H) : Lp H 2 circleMeasure)) = _
    have hcomp := modelFlipAmb_dual_comp_self hΘ.dual
    rw [dualSymbol_dualSymbol] at hcomp
    rw [← ContinuousLinearMap.comp_apply, hcomp, one_apply_eq_self]
  norm_map' f := by
    let y : VectorModelSpace (dualSymbol Θ) :=
      ⟨⟨modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure),
        (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ f).1⟩,
        (modelFlipAmb_mem_dual_vectorModelSubmodule hΘ f).2⟩
    change ‖y‖ = ‖f‖
    have hnorm : ‖y‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      change RCLike.re ⟪modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure),
        modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ =
        RCLike.re ⟪((f : HardySpace H) : Lp H 2 circleMeasure),
          ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_modelFlipAmb,
        ← ContinuousLinearMap.comp_apply, modelFlipAmb_dual_comp_self hΘ,
        one_apply_eq_self]
    nlinarith [norm_nonneg y, norm_nonneg f]

/-- Coercion of `modelFlip hΘ f` to `L²(T; H)` applies `modelFlipAmb Θ`. -/
@[simp]
theorem coe_modelFlip {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (f : VectorModelSpace Θ) :
    (((modelFlip hΘ f : VectorModelSpace (dualSymbol Θ)) : HardySpace H) :
      Lp H 2 circleMeasure) = modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure) := by
  rw [modelFlip]; rfl

/-- Coercion of `(modelFlip hΘ).symm g` to `L²(T; H)` applies `modelFlipAmb (dualSymbol Θ)`. -/
@[simp]
theorem coe_modelFlip_symm {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (g : VectorModelSpace (dualSymbol Θ)) :
    ((((modelFlip hΘ).symm g : VectorModelSpace Θ) : HardySpace H) : Lp H 2 circleMeasure) =
      modelFlipAmb (dualSymbol Θ) ((g : HardySpace H) : Lp H 2 circleMeasure) := by
  rw [modelFlip]; rfl

/-- Adjoint of `modelFlip hΘ` equals `(modelFlip hΘ).symm`. -/
theorem adjoint_modelFlip {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    ((modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ))†) =
      ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) :=
  (modelFlip hΘ).adjoint_eq_symm

/-- Conjugation of `compressedShift Θ` by `modelFlip hΘ` yields
`(compressedShift (dualSymbol Θ))†`. -/
theorem modelFlip_compressedShift {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) ∘L
        compressedShift Θ ∘L
        ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) =
      (compressedShift (dualSymbol Θ))† := by
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'']
  rw [← (modelFlip hΘ).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪compressedShift Θ ((modelFlip hΘ).symm f), (modelFlip hΘ).symm g⟫_ℂ =
    ⟪f, compressedShift (dualSymbol Θ) g⟫_ℂ
  rw [compressedShift_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, inner_right_modelProj,
    compressedShift_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, inner_left_modelProj]
  change ⟪(hardyShift (((modelFlip hΘ).symm f : VectorModelSpace Θ) : HardySpace H) :
      Lp H 2 circleMeasure),
    ((((modelFlip hΘ).symm g : VectorModelSpace Θ) : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ =
    ⟪((f : HardySpace H) : Lp H 2 circleMeasure),
      (hardyShift (g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ
  rw [coe_hardyShift_apply, coe_hardyShift_apply, coe_modelFlip_symm, coe_modelFlip_symm,
    L2.inner_def, L2.inner_def]
  have h1 : (∫ t : UnitAddCircle, ⟪(Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1)
      (modelFlipAmb (dualSymbol Θ) ((f : HardySpace H) : Lp H 2 circleMeasure))) t,
      (modelFlipAmb (dualSymbol Θ) ((g : HardySpace H) : Lp H 2 circleMeasure)) t⟫_ℂ
      ∂circleMeasure) =
      ∫ t : UnitAddCircle,
        ⟪((f : HardySpace H) : Lp H 2 circleMeasure) (-t),
          fourier (-1 : ℤ) t • ((g : HardySpace H) : Lp H 2 circleMeasure) (-t)⟫_ℂ
        ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1)
        (modelFlipAmb (dualSymbol Θ) ((f : HardySpace H) : Lp H 2 circleMeasure)),
      coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_modelFlipAmb (dualSymbol Θ) ((f : HardySpace H) : Lp H 2 circleMeasure),
      coeFn_modelFlipAmb (dualSymbol Θ) ((g : HardySpace H) : Lp H 2 circleMeasure),
      ae_neg (coeFn_dualSymbol Θ), hΘ.ae_unitary] with
      t hm hft hf1 hg1 hdt ⟨hU1, _⟩
    rw [hm, hft, hf1, hg1, hdt, ContinuousLinearMap.adjoint_adjoint, neg_neg, smul_smul]
    have hmul1 : fourier (1 : ℤ) t * fourier (-1 : ℤ) t = 1 := by
      rw [← fourier_add]; simp
    rw [hmul1, one_smul, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, hU1, one_apply_eq_self, ← inner_smul_right]
  have h2 : (∫ t : UnitAddCircle,
      ⟪((f : HardySpace H) : Lp H 2 circleMeasure) t,
        (Lp.multiplicationOperator (fourierLp (T := 1) ∞ 1)
          ((g : HardySpace H) : Lp H 2 circleMeasure)) t⟫_ℂ ∂circleMeasure) =
      ∫ t : UnitAddCircle,
        ⟪((f : HardySpace H) : Lp H 2 circleMeasure) t,
          fourier (1 : ℤ) t • ((g : HardySpace H) : Lp H 2 circleMeasure) t⟫_ℂ ∂circleMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ 1)
        ((g : HardySpace H) : Lp H 2 circleMeasure),
      coeFn_fourierLp (T := 1) ∞ 1] with t hm hft
    rw [hm, hft]
  rw [h1, h2, ← integral_neg_eq_self (μ := circleMeasure)
    (fun t : UnitAddCircle ↦ ⟪((f : HardySpace H) : Lp H 2 circleMeasure) (-t),
      fourier (-1 : ℤ) t • ((g : HardySpace H) : Lp H 2 circleMeasure) (-t)⟫_ℂ)]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hneg : fourier (-1 : ℤ) (-t) = fourier (1 : ℤ) t := by
    simp [fourier_apply, smul_neg, neg_smul]
  dsimp only
  rw [neg_neg, hneg]

/-- The dual model defect operator $\widetilde{D}_\Theta = I - S_\Theta^* S_\Theta$. -/
def dualModelDefectOp (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    VectorModelSpace Θ →L[ℂ] VectorModelSpace Θ :=
  1 - (compressedShift Θ)† ∘L compressedShift Θ

/-- Conjugation relation $\widetilde{D}_\Theta = \tau_\Theta^* D_{\widetilde{\Theta}}
\tau_\Theta$. -/
theorem dualModelDefectOp_eq_conj {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    dualModelDefectOp Θ =
      ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
        modelDefectOp (dualSymbol Θ) ∘L
        (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) := by
  have h1 : ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
      ((compressedShift (dualSymbol Θ))†) ∘L
      (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) =
      compressedShift Θ := by
    rw [← modelFlip_compressedShift hΘ]
    ext x
    simp [ContinuousLinearMap.comp_apply]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.symm_symm, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc] at h2
  rw [dualModelDefectOp, modelDefectOp_def]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    one_comp_self, ContinuousLinearMap.comp_assoc]
  have hsym : ((modelFlip hΘ).symm :
      VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
      (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) = 1 := by
    ext x; simp
  have hforw : (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) ∘L
      ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) = 1 := by
    ext x; simp
  have hmul : (compressedShift Θ)† ∘L compressedShift Θ =
      ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
        compressedShift (dualSymbol Θ) ∘L
        (compressedShift (dualSymbol Θ))† ∘L
        (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) := by
    calc (compressedShift Θ)† ∘L compressedShift Θ
        = (((modelFlip hΘ).symm :
              VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
            compressedShift (dualSymbol Θ) ∘L
            (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ))) ∘L
          (((modelFlip hΘ).symm :
              VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
            ((compressedShift (dualSymbol Θ))†) ∘L
            (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ))) := by
          rw [← h2, ← h1]
      _ = ((modelFlip hΘ).symm :
              VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
            compressedShift (dualSymbol Θ) ∘L
            ((modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) ∘L
              ((modelFlip hΘ).symm :
                VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ)) ∘L
            ((compressedShift (dualSymbol Θ))†) ∘L
            (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by
          rw [hforw, one_comp_self]
  rw [hsym, hmul]

/-- Dual reproducing kernel $\widetilde{\mathbf{k}}_w^\Theta x =
\tau_{\widetilde{\Theta}}(\mathbf{k}_{\overline{w}}^{\widetilde{\Theta}} x)$ in
`VectorModelSpace Θ`. -/
def dualModelSzegoKernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (w : Metric.ball (0 : ℂ) 1) : H →L[ℂ] VectorModelSpace Θ :=
  ((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ) ∘L
    modelSzegoKernel (dualSymbol Θ) ⟨conj (w : ℂ), by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using w.2⟩

/-- Reproducing identity $\langle f, \widetilde{\mathbf{k}}_w^\Theta x \rangle =
\langle (\tau_\Theta f)(\overline{w}), x \rangle$. -/
theorem inner_left_dualModelSzegoKernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) (w : Metric.ball (0 : ℂ) 1) (x : H) :
    ⟪f, dualModelSzegoKernel hΘ w x⟫_ℂ =
      ⟪diskEval (modelFlip hΘ f : HardySpace H) (conj (w : ℂ)), x⟫_ℂ := by
  rw [dualModelSzegoKernel, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    ← (modelFlip hΘ).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    inner_left_modelSzegoKernel]

/-- Action of `dualModelDefectOp Θ` via `dualModelSzegoKernel`:
$\widetilde{D}_\Theta f = \widetilde{\mathbf{k}}_0^\Theta((\tau_\Theta f)(0))$. -/
theorem dualModelDefectOp_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (f : VectorModelSpace Θ) :
    dualModelDefectOp Θ f =
      dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩
        (diskEval (modelFlip hΘ f : HardySpace H) 0) := by
  rw [dualModelDefectOp_eq_conj hΘ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', modelDefectOp_apply hΘ.dual]
  simp [dualModelSzegoKernel]

/-- Exact dual defect action on $\widetilde{\mathbf{k}}_0^\Theta x$:
$\widetilde{D}_\Theta(\widetilde{\mathbf{k}}_0^\Theta x) =
\widetilde{\mathbf{k}}_0^\Theta((I - \Theta(0)^* \Theta(0)) x)$. -/
theorem dualModelDefectOp_kernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (x : H) :
    dualModelDefectOp Θ (dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) =
      dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩
        ((1 - (opDiskEval Θ hΘ.mem_hardyInfty 0)† ∘L opDiskEval Θ hΘ.mem_hardyInfty 0) x) := by
  rw [dualModelDefectOp_eq_conj hΘ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, dualModelSzegoKernel, ContinuousLinearMap.comp_apply]
  have h1 : (modelFlip hΘ : VectorModelSpace Θ →L[ℂ] VectorModelSpace (dualSymbol Θ))
      (((modelFlip hΘ).symm : VectorModelSpace (dualSymbol Θ) →L[ℂ] VectorModelSpace Θ)
        (modelSzegoKernel (dualSymbol Θ) ⟨0, Metric.mem_ball_self zero_lt_one⟩ x)) =
      modelSzegoKernel (dualSymbol Θ) ⟨0, Metric.mem_ball_self zero_lt_one⟩ x := by
    simp
  simp only [map_zero] at h1 ⊢
  rw [h1, modelDefectOp_kernel hΘ.dual x]
  have hev : opDiskEval (dualSymbol Θ) hΘ.dual.mem_hardyInfty 0 =
      (opDiskEval Θ hΘ.mem_hardyInfty 0)† := by
    rw [opDiskEval_dualSymbol hΘ.mem_hardyInfty (w := 0) (by norm_num), map_zero]
  rw [hev, ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- The dual defect subspace $\widetilde{\mathcal{D}}_\Theta =
\mathrm{ran}(\widetilde{\mathbf{k}}_0^\Theta) \subseteq K_\Theta$. -/
def dualModelDefectSpace {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    Submodule ℂ (VectorModelSpace Θ) :=
  LinearMap.range (dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩).toLinearMap

/-- Every zero-dual-kernel vector `dualModelSzegoKernel hΘ 0 x` lies in
`dualModelDefectSpace hΘ`. -/
theorem dualModelSzegoKernel_zero_mem_dualModelDefectSpace {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (x : H) :
    dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x ∈
      dualModelDefectSpace hΘ :=
  ⟨x, rfl⟩

/-- Membership characterization for `dualModelDefectSpace hΘ`. -/
@[simp]
theorem mem_dualModelDefectSpace_iff {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (u : VectorModelSpace Θ) :
    u ∈ dualModelDefectSpace hΘ ↔
      ∃ x : H, dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x = u :=
  Iff.rfl

/-- Every value of `dualModelDefectOp Θ` lies in `dualModelDefectSpace hΘ`. -/
theorem dualModelDefectOp_mem_dualModelDefectSpace {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) :
    dualModelDefectOp Θ f ∈ dualModelDefectSpace hΘ := by
  rw [dualModelDefectOp_apply hΘ f]
  exact dualModelSzegoKernel_zero_mem_dualModelDefectSpace hΘ _

/-- Piecewise action of `compressedShift Θ` on vectors orthogonal to `dualModelDefectSpace hΘ`. -/
theorem compressedShift_orthogonal_dualDefect {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {f : VectorModelSpace Θ}
    (hf : f ∈ (dualModelDefectSpace hΘ : Submodule ℂ (VectorModelSpace Θ))ᗮ) :
    ((compressedShift Θ f : HardySpace H) : Lp H 2 circleMeasure) =ᵐ[circleMeasure]
      fun t ↦ fourier (1 : ℤ) t • (((f : HardySpace H) : Lp H 2 circleMeasure) t) := by
  have htau : modelFlip hΘ f ∈ (modelDefectSpace (dualSymbol Θ))ᗮ := by
    rw [mem_modelDefectSpace_orthogonal_iff]
    apply ext_inner_right ℂ
    intro x
    have hx := (Submodule.mem_orthogonal' _ _).mp hf _
      (dualModelSzegoKernel_zero_mem_dualModelDefectSpace hΘ x)
    rw [inner_left_dualModelSzegoKernel] at hx
    simpa using hx
  have hadj := compressedShift_adjoint_orthogonal_defect hΘ.dual htau
  have hS : compressedShift Θ f =
      (modelFlip hΘ).symm (((compressedShift (dualSymbol Θ))†) (modelFlip hΘ f)) := by
    have heq := congrArg (fun T : VectorModelSpace (dualSymbol Θ) →L[ℂ]
        VectorModelSpace (dualSymbol Θ) ↦
      (modelFlip hΘ).symm (T (modelFlip hΘ f))) (modelFlip_compressedShift hΘ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply] at heq
    exact heq
  rw [hS, coe_modelFlip_symm]
  have hev := ae_neg hadj
  filter_upwards [coeFn_modelFlipAmb (dualSymbol Θ)
      ((((((compressedShift (dualSymbol Θ))†) (modelFlip hΘ f) :
        VectorModelSpace (dualSymbol Θ)) : HardySpace H) : Lp H 2 circleMeasure)),
    hev, ae_neg (coeFn_dualSymbol Θ),
    ae_neg (coeFn_modelFlipAmb Θ ((f : HardySpace H) : Lp H 2 circleMeasure)),
    hΘ.ae_unitary] with t ht1 ht2 ht3 ht5 ⟨_, hU2⟩
  rw [ht1, ht2, ht3, ContinuousLinearMap.adjoint_adjoint, neg_neg]
  change fourier (-1 : ℤ) t • (Θ t) (fourier (-1 : ℤ) (-t) •
    ((((modelFlip hΘ f : VectorModelSpace (dualSymbol Θ)) : HardySpace H) :
      Lp H 2 circleMeasure) (-t))) = _
  have htau_ae : (((modelFlip hΘ f : VectorModelSpace (dualSymbol Θ)) : HardySpace H) :
      Lp H 2 circleMeasure) (-t) =
      fourier (-1 : ℤ) (-t) •
        (((Θ (- -t))†) (((f : HardySpace H) : Lp H 2 circleMeasure) (- -t))) := by
    rw [coe_modelFlip hΘ f]
    exact ht5
  rw [htau_ae, neg_neg, map_smul, map_smul, ← ContinuousLinearMap.comp_apply (Θ t) ((Θ t)†) _,
    DFunLike.congr_fun hU2 _, smul_smul, smul_smul]
  have hcoeff : fourier (-1 : ℤ) t * (fourier (-1 : ℤ) (-t) * fourier (-1 : ℤ) (-t)) =
      fourier (1 : ℤ) t := by
    have hneg : fourier (-1 : ℤ) (-t) = fourier (1 : ℤ) t := by
      simp [fourier_apply, smul_neg, neg_smul]
    rw [hneg, ← fourier_add, ← fourier_add]; simp
  rw [one_apply_eq_self, mul_assoc, hcoeff]

/-- Piecewise action of `compressedShift Θ` on $\widetilde{\mathbf{k}}_0^\Theta x$. -/
theorem compressedShift_dualDefectKernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (x : H) :
    ((compressedShift Θ (dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) :
      HardySpace H) : Lp H 2 circleMeasure) =ᵐ[circleMeasure]
      fun t ↦ -((1 - Θ t ∘L (opDiskEval Θ hΘ.mem_hardyInfty 0)†)
        (opDiskEval Θ hΘ.mem_hardyInfty 0 x)) := by
  have hS : compressedShift Θ
      (dualModelSzegoKernel hΘ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) =
      (modelFlip hΘ).symm (((compressedShift (dualSymbol Θ))†)
        (modelSzegoKernel (dualSymbol Θ) ⟨0, Metric.mem_ball_self zero_lt_one⟩ x)) := by
    rw [dualModelSzegoKernel, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'']
    simp only [map_zero]
    have heq := congrArg (fun T : VectorModelSpace (dualSymbol Θ) →L[ℂ]
        VectorModelSpace (dualSymbol Θ) ↦ (modelFlip hΘ).symm (T (modelSzegoKernel (dualSymbol Θ)
          ⟨0, Metric.mem_ball_self zero_lt_one⟩ x))) (modelFlip_compressedShift hΘ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_coe'',
      LinearIsometryEquiv.symm_apply_apply] at heq
    exact heq
  rw [hS, coe_modelFlip_symm]
  have hev := ae_neg (compressedShift_adjoint_kernel_zero hΘ.dual x)
  have h0 : opDiskEval (dualSymbol Θ) hΘ.dual.mem_hardyInfty 0 =
      (opDiskEval Θ hΘ.mem_hardyInfty 0)† := by
    rw [opDiskEval_dualSymbol hΘ.mem_hardyInfty (w := 0) (by norm_num), map_zero]
  filter_upwards [coeFn_modelFlipAmb (dualSymbol Θ) _, hev,
    ae_neg (coeFn_dualSymbol Θ), hΘ.ae_unitary] with t ht1 ht2 ht3 ⟨_, hU2⟩
  have hneg : fourier (-1 : ℤ) (-t) = fourier (1 : ℤ) t := by
    simp [fourier_apply, smul_neg, neg_smul]
  rw [ht1, ht2, ht3, h0, neg_neg, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_adjoint, map_neg, map_smul, smul_neg, smul_smul, hneg,
    ← fourier_add, neg_add_cancel, fourier_zero, one_smul]
  simp only [sub_apply, map_sub, one_apply_eq_self, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (Θ t) ((Θ t)†) _, DFunLike.congr_fun hU2 _,
    one_apply_eq_self]

end DualAndTau

section FrostmanAndCrofoot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma ae_norm_le_one_of_inner {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : ∀ᵐ t ∂circleMeasure, ‖Θ t‖ ≤ 1 := by
  filter_upwards [hΘ.ae_unitary] with t ⟨ht, _⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Θ t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, ht, one_apply_eq_self,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  nlinarith [norm_nonneg (Θ t x), norm_nonneg x]

/-- For an inner symbol `Θ` and strict contraction `W`,
`‖Θ * Lp.const ∞ circleMeasure (W†)‖ < 1`. -/
theorem norm_mul_const_adjoint_lt_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {W : H →L[ℂ] H} (hW : ‖W‖ < 1) :
    ‖Θ * Lp.const ∞ circleMeasure (W†)‖ < 1 := by
  have hle : ‖Θ * Lp.const ∞ circleMeasure (W†)‖ ≤ ‖W‖ := by
    refine Lp.norm_top_le_of_ae_bound (norm_nonneg W) ?_
    filter_upwards [Lp.coeFn_mul Θ (Lp.const ∞ circleMeasure (W†)),
      Lp.coeFn_const ∞ circleMeasure (W†), ae_norm_le_one_of_inner hΘ] with t hmul hconst hΘt
    rw [hmul, Pi.mul_apply, hconst, Function.const_apply]
    change ‖Θ t ∘L W†‖ ≤ ‖W‖
    calc ‖Θ t ∘L W†‖ ≤ ‖Θ t‖ * ‖W†‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖W‖ := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint W]
        exact mul_le_mul_of_nonneg_right hΘt (norm_nonneg W)
      _ = ‖W‖ := one_mul _
  exact hle.trans_lt hW

private lemma norm_const_adjoint_mul_lt_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {W : H →L[ℂ] H} (hW : ‖W‖ < 1) :
    ‖Lp.const ∞ circleMeasure (W†) * Θ‖ < 1 := by
  have hle : ‖Lp.const ∞ circleMeasure (W†) * Θ‖ ≤ ‖W‖ := by
    refine Lp.norm_top_le_of_ae_bound (norm_nonneg W) ?_
    filter_upwards [Lp.coeFn_mul (Lp.const ∞ circleMeasure (W†)) Θ,
      Lp.coeFn_const ∞ circleMeasure (W†), ae_norm_le_one_of_inner hΘ] with t hmul hconst hΘt
    rw [hmul, Pi.mul_apply, hconst, Function.const_apply]
    change ‖W† ∘L Θ t‖ ≤ ‖W‖
    calc ‖W† ∘L Θ t‖ ≤ ‖W†‖ * ‖Θ t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖W‖ * 1 := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint W]
        exact mul_le_mul_of_nonneg_left hΘt (norm_nonneg W)
      _ = ‖W‖ := mul_one _
  exact hle.trans_lt hW

/-- The $H^\infty(\mathbb{T}; \mathcal{L}(H))$ resolvent $(I - \Theta W^*)^{-1}$ for an inner
symbol $\Theta$ and strict contraction $W$. -/
def frostmanResolvent {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) : Lp (H →L[ℂ] H) ∞ circleMeasure :=
  (Units.oneSub (Θ * Lp.const ∞ circleMeasure (W†))
    (norm_mul_const_adjoint_lt_one hΘ hW))⁻¹.1

/-- `frostmanResolvent` belongs to `hardyInfty (H →L[ℂ] H)`. -/
theorem frostmanResolvent_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    frostmanResolvent hΘ W hW ∈ hardyInfty (H →L[ℂ] H) :=
  mem_hardyInfty_inv_one_sub
    (mem_hardyInfty_mul hΘ.mem_hardyInfty (const_mem_hardyInfty (W†)))
    (norm_mul_const_adjoint_lt_one hΘ hW)

/-- Right-inverse identity `(1 - Θ * Lp.const ∞ circleMeasure (W†)) * frostmanResolvent = 1`. -/
theorem one_sub_mul_frostmanResolvent {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    (1 - Θ * Lp.const ∞ circleMeasure (W†)) * frostmanResolvent hΘ W hW = 1 := by
  have hu :=
    (Units.oneSub (Θ * Lp.const ∞ circleMeasure (W†))
      (norm_mul_const_adjoint_lt_one hΘ hW)).mul_inv
  simpa only [Units.val_oneSub, frostmanResolvent] using hu

/-- Left-inverse identity `frostmanResolvent * (1 - Θ * Lp.const ∞ circleMeasure (W†)) = 1`. -/
theorem frostmanResolvent_mul_one_sub {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    frostmanResolvent hΘ W hW * (1 - Θ * Lp.const ∞ circleMeasure (W†)) = 1 := by
  have hu :=
    (Units.oneSub (Θ * Lp.const ∞ circleMeasure (W†))
      (norm_mul_const_adjoint_lt_one hΘ hW)).inv_mul
  simpa only [Units.val_oneSub, frostmanResolvent] using hu

/-- Almost-everywhere pointwise identification of `frostmanResolvent` with
`(oneSubAdjointComp W (Θ t) hW ht).symm`. -/
theorem ae_frostmanResolvent {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ∀ᵐ t ∂circleMeasure, ∀ ht : ‖Θ t‖ ≤ 1,
      frostmanResolvent hΘ W hW t =
        ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H) := by
  have hm := one_sub_mul_frostmanResolvent hΘ W hW
  filter_upwards [Lp.coeFn_mul (1 - Θ * Lp.const ∞ circleMeasure (W†))
      (frostmanResolvent hΘ W hW),
    Lp.coeFn_sub (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
      (Θ * Lp.const ∞ circleMeasure (W†)),
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
    Lp.coeFn_mul Θ (Lp.const ∞ circleMeasure (W†)),
    Lp.coeFn_const ∞ circleMeasure (W†)] with t hmul hsub h1 hmul2 hconst
  intro ht
  have hprod : (1 - Θ t ∘L W†) ∘L frostmanResolvent hΘ W hW t = 1 := by
    have ht1 : ((1 - Θ * Lp.const ∞ circleMeasure (W†)) * frostmanResolvent hΘ W hW) t =
        (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) t := congrArg (fun g ↦ g t) hm
    rw [hmul, Pi.mul_apply, hsub, Pi.sub_apply, h1, hmul2, Pi.mul_apply, hconst,
      Function.const_apply] at ht1
    exact ht1
  set S : H →L[ℂ] H := ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H)
  calc frostmanResolvent hΘ W hW t
      = (S ∘L (1 - Θ t ∘L W†)) ∘L frostmanResolvent hΘ W hW t := by
        rw [oneSubAdjointComp_symm_comp W (Θ t) hW ht]; exact (one_comp_self _).symm
    _ = S ∘L ((1 - Θ t ∘L W†) ∘L frostmanResolvent hΘ W hW t) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = S := by rw [hprod, self_comp_one]

/-- Disk evaluation of `frostmanResolvent` matches `(1 - Θ(w) W†)⁻¹`. -/
theorem opDiskEval_frostmanResolvent {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (frostmanResolvent hΘ W hW) (frostmanResolvent_mem_hardyInfty hΘ W hW) w =
      ((oneSubAdjointComp W (opDiskEval Θ hΘ.mem_hardyInfty w) hW
        (hΘ.norm_opDiskEval_le_one hw)).symm : H →L[ℂ] H) := by
  have hmemX : Θ * Lp.const ∞ circleMeasure (W†) ∈ hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul hΘ.mem_hardyInfty (const_mem_hardyInfty (W†))
  have hinv := (opDiskEval_inv_one_sub hmemX (norm_mul_const_adjoint_lt_one hΘ hW) hw).1
  have hev : opDiskEval (Θ * Lp.const ∞ circleMeasure (W†)) hmemX w =
      opDiskEval Θ hΘ.mem_hardyInfty w ∘L W† := by
    rw [opDiskEval_mul hΘ.mem_hardyInfty (const_mem_hardyInfty (W†)) hw,
      opDiskEval_const (W†) hw]
  change (1 - opDiskEval (Θ * Lp.const ∞ circleMeasure (W†)) hmemX w) ∘L
      opDiskEval (frostmanResolvent hΘ W hW) (frostmanResolvent_mem_hardyInfty hΘ W hW) w =
    1 at hinv
  rw [hev] at hinv
  set S : H →L[ℂ] H :=
    ((oneSubAdjointComp W (opDiskEval Θ hΘ.mem_hardyInfty w) hW
      (hΘ.norm_opDiskEval_le_one hw)).symm : H →L[ℂ] H)
  calc opDiskEval (frostmanResolvent hΘ W hW) (frostmanResolvent_mem_hardyInfty hΘ W hW) w
      = (S ∘L (1 - opDiskEval Θ hΘ.mem_hardyInfty w ∘L W†)) ∘L
          opDiskEval (frostmanResolvent hΘ W hW) (frostmanResolvent_mem_hardyInfty hΘ W hW) w := by
        rw [oneSubAdjointComp_symm_comp W _ hW _]
        exact (one_comp_self _).symm
    _ = S ∘L ((1 - opDiskEval Θ hΘ.mem_hardyInfty w ∘L W†) ∘L
          opDiskEval (frostmanResolvent hΘ W hW) (frostmanResolvent_mem_hardyInfty hΘ W hW) w) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = S := by rw [hinv, self_comp_one]

/-- The Frostman inner shift $\Theta^W = -W + D_{W^*}(I - \Theta W^*)^{-1}\Theta D_W$ of an
inner symbol $\Theta$ by a strict contraction $W$. -/
def frostmanSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) : Lp (H →L[ℂ] H) ∞ circleMeasure :=
  -(Lp.const ∞ circleMeasure W) +
    Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ *
      Lp.const ∞ circleMeasure (defectOp W)

/-- `frostmanSymbol` belongs to `hardyInfty (H →L[ℂ] H)`. -/
theorem frostmanSymbol_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    frostmanSymbol hΘ W hW ∈ hardyInfty (H →L[ℂ] H) :=
  (hardyInfty (H →L[ℂ] H)).add_mem
    ((hardyInfty (H →L[ℂ] H)).neg_mem (const_mem_hardyInfty W))
    (mem_hardyInfty_mul
      (mem_hardyInfty_mul
        (mem_hardyInfty_mul (const_mem_hardyInfty (defectOp (W†)))
          (frostmanResolvent_mem_hardyInfty hΘ W hW))
        hΘ.mem_hardyInfty)
      (const_mem_hardyInfty (defectOp W)))

/-- Almost-everywhere pointwise equality between `frostmanSymbol hΘ W hW` and
`operatorFrostman W (Θ t) hW ht`. -/
theorem ae_frostmanSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ∀ᵐ t ∂circleMeasure, ∀ ht : ‖Θ t‖ ≤ 1,
      frostmanSymbol hΘ W hW t = operatorFrostman W (Θ t) hW ht := by
  have hA := Lp.coeFn_add (-(Lp.const ∞ circleMeasure W))
    (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ *
      Lp.const ∞ circleMeasure (defectOp W))
  have hN := Lp.coeFn_neg (Lp.const ∞ circleMeasure W)
  have hCW := Lp.coeFn_const ∞ circleMeasure W
  have hCDs := Lp.coeFn_const ∞ circleMeasure (defectOp (W†))
  have hCD := Lp.coeFn_const ∞ circleMeasure (defectOp W)
  have hM1 := Lp.coeFn_mul
    (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ)
    (Lp.const ∞ circleMeasure (defectOp W))
  have hM2 := Lp.coeFn_mul
    (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW) Θ
  have hM3 := Lp.coeFn_mul (Lp.const ∞ circleMeasure (defectOp (W†))) (frostmanResolvent hΘ W hW)
  filter_upwards [hA, hN, hCW, hCDs, hCD, hM1, hM2, hM3, ae_frostmanResolvent hΘ W hW] with
    t ha hn hcw hcds hcd hm1 hm2 hm3 hR
  intro ht
  rw [frostmanSymbol, ha, Pi.add_apply, hn, Pi.neg_apply, hcw, Function.const_apply,
    hm1, Pi.mul_apply, hm2, Pi.mul_apply, hm3, Pi.mul_apply, hcds, Function.const_apply,
    hcd, Function.const_apply, hR ht, operatorFrostman_def]
  change -W + ((defectOp (W†) ∘L ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H)) ∘L
      Θ t) ∘L defectOp W =
    -W + defectOp (W†) ∘L ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H) ∘L
      Θ t ∘L defectOp W
  simp only [ContinuousLinearMap.comp_assoc]

/-- The Frostman shift of an inner symbol is an inner symbol. -/
theorem isInnerSymbol_frostmanSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    IsInnerSymbol (frostmanSymbol hΘ W hW) := by
  rw [isInnerSymbol_iff]
  refine ⟨frostmanSymbol_mem_hardyInfty hΘ W hW, ?_⟩
  filter_upwards [ae_frostmanSymbol hΘ W hW, ae_norm_le_one_of_inner hΘ, hΘ.ae_unitary] with
    t hfs ht ⟨hU1, hU2⟩
  rw [hfs ht]
  have hu := unitary_operatorFrostman W (Θ t) hW ht ⟨hU2, hU1⟩
  exact ⟨hu.2, hu.1⟩

/-- Disk evaluation of `frostmanSymbol` equals `operatorFrostman` of the disk evaluation. -/
theorem opDiskEval_frostmanSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    opDiskEval (frostmanSymbol hΘ W hW) (frostmanSymbol_mem_hardyInfty hΘ W hW) w =
      operatorFrostman W (opDiskEval Θ hΘ.mem_hardyInfty w) hW (hΘ.norm_opDiskEval_le_one hw) := by
  have h1 : -(Lp.const ∞ circleMeasure W) ∈ hardyInfty (H →L[ℂ] H) :=
    (hardyInfty (H →L[ℂ] H)).neg_mem (const_mem_hardyInfty W)
  have h2 : Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW ∈
      hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul (const_mem_hardyInfty (defectOp (W†)))
      (frostmanResolvent_mem_hardyInfty hΘ W hW)
  have h3 : Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ ∈
      hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul h2 hΘ.mem_hardyInfty
  have h4 : Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ *
      Lp.const ∞ circleMeasure (defectOp W) ∈ hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul h3 (const_mem_hardyInfty (defectOp W))
  have hneg : opDiskEval (-(Lp.const ∞ circleMeasure W)) h1 w = -W := by
    have hsm : (-(Lp.const ∞ circleMeasure W) : Lp (H →L[ℂ] H) ∞ circleMeasure) =
        (-1 : ℂ) • Lp.const ∞ circleMeasure W := by simp
    have hs := opDiskEval_smul (-1 : ℂ) (const_mem_hardyInfty W) w
    rw [opDiskEval_const W hw] at hs
    calc opDiskEval (-(Lp.const ∞ circleMeasure W)) h1 w
        = opDiskEval ((-1 : ℂ) • Lp.const ∞ circleMeasure W)
            ((hardyInfty (H →L[ℂ] H)).smul_mem (-1 : ℂ) (const_mem_hardyInfty W)) w := by
          rw [opDiskEval_def, opDiskEval_def]
          congr 1
          exact Subtype.ext (congrArg linftyToL2 hsm)
      _ = (-1 : ℂ) • W := hs
      _ = -W := by simp
  have hadd := opDiskEval_add h1 h4 hw
  have hsum : opDiskEval (frostmanSymbol hΘ W hW) (frostmanSymbol_mem_hardyInfty hΘ W hW) w =
      opDiskEval (-(Lp.const ∞ circleMeasure W)) h1 w +
        opDiskEval (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW * Θ *
          Lp.const ∞ circleMeasure (defectOp W)) h4 w := by
    rw [← hadd, opDiskEval_def, opDiskEval_def]
    rfl
  rw [hsum, hneg, opDiskEval_mul h3 (const_mem_hardyInfty (defectOp W)) hw,
    opDiskEval_mul h2 hΘ.mem_hardyInfty hw,
    opDiskEval_mul (const_mem_hardyInfty (defectOp (W†)))
      (frostmanResolvent_mem_hardyInfty hΘ W hW) hw,
    opDiskEval_const (defectOp (W†)) hw, opDiskEval_const (defectOp W) hw,
    opDiskEval_frostmanResolvent hΘ W hW hw, operatorFrostman_def]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The Frostman shift preserves pureness of inner symbols. -/
theorem isPureInner_frostmanSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    IsPureInner (frostmanSymbol hp.isInnerSymbol W hW) := by
  refine isPureInner_iff.mpr ⟨isInnerSymbol_frostmanSymbol hp.isInnerSymbol W hW, fun h ↦ ?_⟩
  have hev := opDiskEval_frostmanSymbol hp.isInnerSymbol W hW (w := 0) (by norm_num)
  have heq : opDiskEval (frostmanSymbol hp.isInnerSymbol W hW) h 0 =
      opDiskEval (frostmanSymbol hp.isInnerSymbol W hW)
        (frostmanSymbol_mem_hardyInfty hp.isInnerSymbol W hW) 0 := rfl
  rw [heq, hev]
  exact norm_operatorFrostman_lt_one W _ hW hp.norm_opDiskEval_zero_lt_one

/-- Involution identity: `(Θ^W)^{-W} = Θ`. -/
@[simp]
theorem frostmanSymbol_involution {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    frostmanSymbol (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW) = Θ := by
  apply Lp.ext
  have hWn : ‖-W‖ < 1 := by simpa using hW
  have hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
  filter_upwards [ae_frostmanSymbol hΘ' (-W) hWn, ae_norm_le_one_of_inner hΘ',
    ae_frostmanSymbol hΘ W hW, ae_norm_le_one_of_inner hΘ] with t hfs2 ht2 hfs1 ht1
  have hdep : ∀ (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1),
      T = operatorFrostman W (Θ t) hW ht1 →
      operatorFrostman (-W) T hWn hT =
        operatorFrostman (-W) (operatorFrostman W (Θ t) hW ht1) hWn
          (norm_operatorFrostman_le_one W (Θ t) hW ht1) := by
    rintro T hT rfl; rfl
  rw [hfs2 ht2, hdep (frostmanSymbol hΘ W hW t) ht2 (hfs1 ht1),
    operatorFrostman_involution W (Θ t) hW ht1]

/-- A Frostman shift `frostmanSymbol hΘ W hW` is pure inner iff `Θ` is pure inner. -/
theorem isPureInner_frostmanSymbol_iff {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    IsPureInner (frostmanSymbol hΘ W hW) ↔ IsPureInner Θ := by
  constructor
  · intro hp
    have hinv := isPureInner_frostmanSymbol hp (-W) (by simpa using hW)
    rwa [frostmanSymbol_involution hΘ W hW] at hinv
  · intro hp
    exact isPureInner_frostmanSymbol hp W hW

/-- Ambient operator Crofoot transform
$J_W^{\Theta,\mathrm{amb}} = M_{D_{W^*}(I - \Theta W^*)^{-1}}$ on $L^2(\mathbb{T}; H)$. -/
def crofootTransformAmb {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure :=
  opMulL2 (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW)

/-- Definitional characterization of `crofootTransformAmb`. -/
theorem crofootTransformAmb_def {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    crofootTransformAmb hΘ W hW =
      opMulL2 (Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW) :=
  (rfl)

private lemma crofootTransformAmb_congr {Θ₁ Θ₂ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ₁ : IsInnerSymbol Θ₁) (hΘ₂ : IsInnerSymbol Θ₂) (hEq : Θ₁ = Θ₂)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    crofootTransformAmb hΘ₁ W hW = crofootTransformAmb hΘ₂ W hW := by
  subst hEq; rfl

/-- `crofootTransformAmb` preserves `hardySubmodule H`. -/
theorem crofootTransformAmb_mem_hardySubmodule {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1)
    {f : Lp H 2 circleMeasure} (hf : f ∈ hardySubmodule H) :
    crofootTransformAmb hΘ W hW f ∈ hardySubmodule H := by
  rw [crofootTransformAmb]
  exact (opMulL2_mem_hardySubmodule_iff _).mp
    (mem_hardyInfty_mul (const_mem_hardyInfty (defectOp (W†)))
      (frostmanResolvent_mem_hardyInfty hΘ W hW)) f hf

private lemma crofootTransformAmb_adjoint_comp_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    (crofootTransformAmb hΘ W hW)† ∘L crofootTransformAmb hΘ W hW =
      1 +
        opMulL2 (Θ * Lp.const ∞ circleMeasure (W†) * frostmanResolvent hΘ W hW) +
        (opMulL2 (Θ * Lp.const ∞ circleMeasure (W†) * frostmanResolvent hΘ W hW))† := by
  set D : Lp (H →L[ℂ] H) ∞ circleMeasure := Lp.const ∞ circleMeasure (defectOp (W†))
  set R : Lp (H →L[ℂ] H) ∞ circleMeasure := frostmanResolvent hΘ W hW
  set X : Lp (H →L[ℂ] H) ∞ circleMeasure := Θ * Lp.const ∞ circleMeasure (W†) * R
  have hRX : R = 1 + X := by
    have h1 := one_sub_mul_frostmanResolvent hΘ W hW
    rw [sub_mul, one_mul] at h1
    exact eq_add_of_sub_eq h1
  have hring : R + star R - 1 = 1 + X + star X := by
    have hstar : star (1 + X) = (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) + star X := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (1 + X), Lp.coeFn_add (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) X,
        Lp.coeFn_add (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) (star X),
        Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure), Lp.coeFn_star X] with
        t hs1 ha1 ha2 h1 hsx
      rw [hs1, Pi.star_apply, ha1, Pi.add_apply, h1, Pi.one_apply, star_add, star_one, ha2,
        Pi.add_apply, h1, Pi.one_apply, hsx, Pi.star_apply]
    rw [hRX, hstar]
    abel
  have hsym : star (D * R) * (D * R) = R + star R - 1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (star (D * R)) (D * R), Lp.coeFn_star (D * R),
      Lp.coeFn_mul D R, Lp.coeFn_const ∞ circleMeasure (defectOp (W†)),
      Lp.coeFn_sub (R + star R) 1, Lp.coeFn_add R (star R),
      Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
      Lp.coeFn_star R, ae_frostmanResolvent hΘ W hW, ae_norm_le_one_of_inner hΘ,
      hΘ.ae_unitary] with t hm1 hs hm2 hc hsub hadd h1 hsr hR ht ⟨hU1, _⟩
    have hDsq : defectOp (W†) ∘L defectOp (W†) = 1 - W ∘L W† := defectOp_adjoint_sq hW.le
    have hcr := crofoot_resolvent_identity_symm W (Θ t) hW ht hU1
    rw [hm1, Pi.mul_apply, hs, Pi.star_apply, hm2, Pi.mul_apply, hc, Function.const_apply,
      hsub, Pi.sub_apply, hadd, Pi.add_apply, h1, hsr, Pi.star_apply, hR ht]
    change (((defectOp (W†) ∘L ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H))†) ∘L
        (defectOp (W†) ∘L ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H))) =
      ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H) +
        ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H)† - 1
    rw [ContinuousLinearMap.adjoint_comp, defectOp_adjoint, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (defectOp (W†)) (defectOp (W†)) _, hDsq]
    exact hcr
  rw [crofootTransformAmb, adjoint_opMulL2, ← opMulL2_mul, hsym, hring, opMulL2_add, opMulL2_add,
    opMulL2_one, adjoint_opMulL2]
  rfl

/-- `crofootTransformAmb` preserves inner products on `VectorModelSpace Θ`. -/
theorem inner_crofootTransformAmb {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) (f g : VectorModelSpace Θ) :
    ⟪crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure),
      crofootTransformAmb hΘ W hW ((g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ =
      ⟪((f : HardySpace H) : Lp H 2 circleMeasure),
        ((g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ := by
  set Y : Lp (H →L[ℂ] H) ∞ circleMeasure :=
    Lp.const ∞ circleMeasure (W†) * frostmanResolvent hΘ W hW
  set X : Lp (H →L[ℂ] H) ∞ circleMeasure :=
    Θ * Lp.const ∞ circleMeasure (W†) * frostmanResolvent hΘ W hW
  have hY : Y ∈ hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul (const_mem_hardyInfty (W†)) (frostmanResolvent_mem_hardyInfty hΘ W hW)
  have hXY : X = Θ * Y := mul_assoc _ _ _
  have hzero : ∀ u v : VectorModelSpace Θ,
      ⟪opMulL2 X ((u : HardySpace H) : Lp H 2 circleMeasure),
        ((v : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = 0 := by
    intro u v
    have hu : opMulL2 Y ((u : HardySpace H) : Lp H 2 circleMeasure) ∈ hardySubmodule H :=
      (opMulL2_mem_hardySubmodule_iff Y).mp hY _ (u : HardySpace H).2
    have heq : opMulL2 X ((u : HardySpace H) : Lp H 2 circleMeasure) =
        ((opToeplitz Θ ⟨opMulL2 Y ((u : HardySpace H) : Lp H 2 circleMeasure), hu⟩ :
          HardySpace H) : Lp H 2 circleMeasure) := by
      rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty, hXY, opMulL2_mul]
      rfl
    rw [heq]
    exact (mem_vectorModelSubmodule_iff Θ (v : HardySpace H)).mp v.2 _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    crofootTransformAmb_adjoint_comp_self hΘ W hW, add_apply, add_apply, one_apply_eq_self,
    inner_add_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right, hzero f g]
  have hconj : ⟪((f : HardySpace H) : Lp H 2 circleMeasure),
      opMulL2 X ((g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hzero g f, map_zero]
  rw [hconj, add_zero, add_zero]

/-- `crofootTransformAmb` maps `VectorModelSpace Θ` into `vectorModelSubmodule (frostmanSymbol)`. -/
theorem crofootTransformAmb_mem_vectorModelSubmodule {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) (f : VectorModelSpace Θ) :
    ∃ h : crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure) ∈
        hardySubmodule H,
      (⟨crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure), h⟩ :
        HardySpace H) ∈ vectorModelSubmodule (frostmanSymbol hΘ W hW) := by
  have hH2 := crofootTransformAmb_mem_hardySubmodule hΘ W hW (f : HardySpace H).2
  refine ⟨hH2, ?_⟩
  rw [mem_vectorModelSubmodule_iff]
  intro h
  have hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
  set Z : Lp (H →L[ℂ] H) ∞ circleMeasure :=
    (Units.oneSub (Lp.const ∞ circleMeasure (W†) * Θ)
      (norm_const_adjoint_mul_lt_one hΘ hW))⁻¹.1
  have hZ_mem : Z ∈ hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_inv_one_sub
      (mem_hardyInfty_mul (const_mem_hardyInfty (W†)) hΘ.mem_hardyInfty)
      (norm_const_adjoint_mul_lt_one hΘ hW)
  have hZ_inv : Z * (1 - Lp.const ∞ circleMeasure (W†) * Θ) = 1 := by
    have hu :=
      (Units.oneSub (Lp.const ∞ circleMeasure (W†) * Θ)
        (norm_const_adjoint_mul_lt_one hΘ hW)).inv_mul
    simpa only [Units.val_oneSub, Z] using hu
  set D : Lp (H →L[ℂ] H) ∞ circleMeasure := Lp.const ∞ circleMeasure (defectOp (W†))
  set R : Lp (H →L[ℂ] H) ∞ circleMeasure := frostmanResolvent hΘ W hW
  have hsym : star (D * R) * frostmanSymbol hΘ W hW =
      Θ * (Z * Lp.const ∞ circleMeasure (defectOp W)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul (star (D * R)) (frostmanSymbol hΘ W hW), Lp.coeFn_star (D * R),
      Lp.coeFn_mul D R, Lp.coeFn_const ∞ circleMeasure (defectOp (W†)),
      Lp.coeFn_mul Θ (Z * Lp.const ∞ circleMeasure (defectOp W)),
      Lp.coeFn_mul Z (Lp.const ∞ circleMeasure (defectOp W)),
      Lp.coeFn_const ∞ circleMeasure (defectOp W),
      Lp.coeFn_mul Z (1 - Lp.const ∞ circleMeasure (W†) * Θ),
      Lp.coeFn_sub (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) (Lp.const ∞ circleMeasure (W†) * Θ),
      Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
      Lp.coeFn_mul (Lp.const ∞ circleMeasure (W†)) Θ, Lp.coeFn_const ∞ circleMeasure (W†),
      ae_frostmanResolvent hΘ W hW, ae_frostmanSymbol hΘ W hW, ae_norm_le_one_of_inner hΘ,
      hΘ.ae_unitary] with
      t hm hs hdr hd hm2 hm3 hdw hzmul hzsub h1t hwt hwc hR hfs ht ⟨hU1, _⟩
    have hZt : Z t ∘L (1 - W† ∘L Θ t) = 1 := by
      have hz1 : (Z * (1 - Lp.const ∞ circleMeasure (W†) * Θ)) t =
          (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) t := congrArg (fun g ↦ g t) hZ_inv
      rw [hzmul, Pi.mul_apply, hzsub, Pi.sub_apply, h1t, hwt, Pi.mul_apply, hwc,
        Function.const_apply] at hz1
      exact hz1
    have hQ : ((oneSubAdjointComp (W†) ((Θ t)†) (by simpa using hW)
        (by simpa using ht)).symm : H →L[ℂ] H)† = Z t := by
      set Q : H →L[ℂ] H :=
        ((oneSubAdjointComp (W†) ((Θ t)†) (by simpa using hW)
          (by simpa using ht)).symm : H →L[ℂ] H)
      have hcomp :=
        comp_oneSubAdjointComp_symm_adjoint (W†) ((Θ t)†) (by simpa using hW) (by simpa using ht)
      simp only [ContinuousLinearMap.adjoint_adjoint] at hcomp
      calc Q† = (Z t ∘L (1 - W† ∘L Θ t)) ∘L Q† := by
            rw [hZt]; exact (one_comp_self _).symm
        _ = Z t ∘L ((1 - W† ∘L Θ t) ∘L Q†) := ContinuousLinearMap.comp_assoc _ _ _
        _ = Z t := by rw [hcomp, self_comp_one]
    have hadj := congrArg ContinuousLinearMap.adjoint
      (adjoint_operatorFrostman_comp_defectOp_symm W (Θ t) hW ht hU1)
    simp only [ContinuousLinearMap.adjoint_comp, defectOp_adjoint,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] at hadj
    rw [hm, Pi.mul_apply, hs, Pi.star_apply, hdr, Pi.mul_apply, hd, Function.const_apply,
      hR ht, hfs ht, hm2, Pi.mul_apply, hm3, Pi.mul_apply, hdw, Function.const_apply]
    change (((defectOp (W†) ∘L ((oneSubAdjointComp W (Θ t) hW ht).symm : H →L[ℂ] H))†) ∘L
        operatorFrostman W (Θ t) hW ht) = Θ t ∘L Z t ∘L defectOp W
    rw [ContinuousLinearMap.adjoint_comp, defectOp_adjoint, ContinuousLinearMap.comp_assoc]
    simpa only [hQ, ContinuousLinearMap.comp_assoc] using hadj
  have hZW : Z * Lp.const ∞ circleMeasure (defectOp W) ∈ hardyInfty (H →L[ℂ] H) :=
    mem_hardyInfty_mul hZ_mem (const_mem_hardyInfty (defectOp W))
  have hZW_h : opMulL2 (Z * Lp.const ∞ circleMeasure (defectOp W)) (h : Lp H 2 circleMeasure) ∈
      hardySubmodule H :=
    (opMulL2_mem_hardySubmodule_iff _).mp hZW _ h.2
  change ⟪((opToeplitz (frostmanSymbol hΘ W hW) h : HardySpace H) : Lp H 2 circleMeasure),
    crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = 0
  rw [coe_opToeplitz_of_mem_hardyInfty hΘ'.mem_hardyInfty, crofootTransformAmb]
  change ⟪opMulL2 (frostmanSymbol hΘ W hW) (h : Lp H 2 circleMeasure),
    opMulL2 (D * R) ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_opMulL2, ← ContinuousLinearMap.comp_apply,
    ← opMulL2_mul, hsym, opMulL2_mul, ContinuousLinearMap.comp_apply]
  have htoe : opMulL2 Θ
      (opMulL2 (Z * Lp.const ∞ circleMeasure (defectOp W)) (h : Lp H 2 circleMeasure)) =
      ((opToeplitz Θ ⟨opMulL2 (Z * Lp.const ∞ circleMeasure (defectOp W))
        (h : Lp H 2 circleMeasure), hZW_h⟩ : HardySpace H) : Lp H 2 circleMeasure) := by
    rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty]
  rw [htoe]
  exact (mem_vectorModelSubmodule_iff Θ (f : HardySpace H)).mp f.2 _

/-- Composition `crofootTransformAmb hΘ' (-W) hWn ∘L crofootTransformAmb hΘ W hW = 1` on
`L²(T; H)`. -/
theorem crofootTransformAmb_comp_symm {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW) ∘L
        crofootTransformAmb hΘ W hW = 1 := by
  have hWn : ‖-W‖ < 1 := by simpa using hW
  have hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
  set D1 : Lp (H →L[ℂ] H) ∞ circleMeasure := Lp.const ∞ circleMeasure (defectOp (W†))
  set R1 : Lp (H →L[ℂ] H) ∞ circleMeasure := frostmanResolvent hΘ W hW
  set D2 : Lp (H →L[ℂ] H) ∞ circleMeasure := Lp.const ∞ circleMeasure (defectOp ((-W)†))
  set R2 : Lp (H →L[ℂ] H) ∞ circleMeasure := frostmanResolvent hΘ' (-W) hWn
  have hsym : (D2 * R2) * (D1 * R1) = 1 := by
    apply Lp.ext
    have hinv2 := frostmanResolvent_mul_one_sub hΘ' (-W) hWn
    filter_upwards [Lp.coeFn_mul (D2 * R2) (D1 * R1), Lp.coeFn_mul D1 R1, Lp.coeFn_mul D2 R2,
      Lp.coeFn_const ∞ circleMeasure (defectOp (W†)),
      Lp.coeFn_const ∞ circleMeasure (defectOp ((-W)†)),
      Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure),
      Lp.coeFn_mul R2 (1 - frostmanSymbol hΘ W hW * Lp.const ∞ circleMeasure ((-W)†)),
      Lp.coeFn_sub (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
        (frostmanSymbol hΘ W hW * Lp.const ∞ circleMeasure ((-W)†)),
      Lp.coeFn_mul (frostmanSymbol hΘ W hW) (Lp.const ∞ circleMeasure ((-W)†)),
      Lp.coeFn_const ∞ circleMeasure ((-W)†),
      ae_frostmanResolvent hΘ W hW, ae_frostmanSymbol hΘ W hW,
      ae_norm_le_one_of_inner hΘ] with
      t hm hm1 hm2 hcd1 hcd2 h1t hr2m hr2s hthw hwnc hR1 hfs ht
    have hprod : R2 t ∘L (1 + frostmanSymbol hΘ W hW t ∘L W†) = 1 := by
      have ht1 : (R2 * (1 - frostmanSymbol hΘ W hW * Lp.const ∞ circleMeasure ((-W)†))) t =
          (1 : Lp (H →L[ℂ] H) ∞ circleMeasure) t := congrArg (fun g ↦ g t) hinv2
      rw [hr2m, Pi.mul_apply, hr2s, Pi.sub_apply, h1t, hthw, Pi.mul_apply, hwnc,
        Function.const_apply] at ht1
      change R2 t ∘L (1 - frostmanSymbol hΘ W hW t ∘L (-W)†) = 1 at ht1
      simpa only [map_neg, ContinuousLinearMap.comp_neg, sub_neg_eq_add] using ht1
    have hone_add : 1 + frostmanSymbol hΘ W hW t ∘L W† =
        defectOp (W†) ∘L R1 t ∘L defectOp (W†) := by
      rw [hfs ht, hR1 ht]
      exact one_add_operatorFrostman_comp_adjoint W (Θ t) hW ht
    set Dsi : H →L[ℂ] H := ((defectOpInv (W†) (by simpa using hW)).symm : H →L[ℂ] H)
    have hstep1 : R2 t ∘L defectOp (W†) ∘L R1 t = Dsi := by
      calc R2 t ∘L defectOp (W†) ∘L R1 t
          = (R2 t ∘L defectOp (W†) ∘L R1 t) ∘L (defectOp (W†) ∘L Dsi) := by
            rw [comp_defectOpInv_symm (W†) (by simpa using hW), self_comp_one]
        _ = (R2 t ∘L (defectOp (W†) ∘L R1 t ∘L defectOp (W†))) ∘L Dsi := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = Dsi := by rw [← hone_add, hprod, one_comp_self]
    have hD2 : defectOp ((-W)†) = defectOp (W†) := by simp
    rw [hm, Pi.mul_apply, hm2, Pi.mul_apply, hm1, Pi.mul_apply, hcd2, Function.const_apply,
      hcd1, Function.const_apply, h1t, hD2]
    change defectOp (W†) ∘L R2 t ∘L defectOp (W†) ∘L R1 t = 1
    rw [hstep1, comp_defectOpInv_symm (W†) (by simpa using hW)]
  rw [crofootTransformAmb, crofootTransformAmb, ← opMulL2_mul, hsym, opMulL2_one]
  rfl

/-- Generalized operator Crofoot unitary transform
$J_W^\Theta \colon K_\Theta \simeq_{\mathrm{li}} K_{\Theta^W}$. -/
def crofootTransform {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    VectorModelSpace Θ ≃ₗᵢ[ℂ] VectorModelSpace (frostmanSymbol hΘ W hW) where
  toFun f :=
    ⟨⟨crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure),
      (crofootTransformAmb_mem_vectorModelSubmodule hΘ W hW f).1⟩,
      (crofootTransformAmb_mem_vectorModelSubmodule hΘ W hW f).2⟩
  invFun g :=
    let hWn : ‖-W‖ < 1 := by simpa using hW
    let hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
    ⟨⟨crofootTransformAmb hΘ' (-W) hWn ((g : HardySpace H) : Lp H 2 circleMeasure),
      (crofootTransformAmb_mem_vectorModelSubmodule hΘ' (-W) hWn g).1⟩,
      by
        have hm := (crofootTransformAmb_mem_vectorModelSubmodule hΘ' (-W) hWn g).2
        rwa [frostmanSymbol_involution hΘ W hW] at hm⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; exact map_add (crofootTransformAmb hΘ W hW) _ _
  map_smul' c _ := by
    apply Subtype.ext; apply Subtype.ext; exact map_smul (crofootTransformAmb hΘ W hW) c _
  left_inv f := by
    apply Subtype.ext; apply Subtype.ext
    change crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW)
      (crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure)) = _
    rw [← ContinuousLinearMap.comp_apply, crofootTransformAmb_comp_symm hΘ W hW,
      one_apply_eq_self]
  right_inv g := by
    have hWn : ‖-W‖ < 1 := by simpa using hW
    have hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
    apply Subtype.ext; apply Subtype.ext
    change crofootTransformAmb hΘ W hW
      (crofootTransformAmb hΘ' (-W) hWn ((g : HardySpace H) : Lp H 2 circleMeasure)) = _
    have hc := crofootTransformAmb_comp_symm hΘ' (-W) hWn
    have heq := crofootTransformAmb_congr
      (isInnerSymbol_frostmanSymbol hΘ' (-W) hWn) hΘ (frostmanSymbol_involution hΘ W hW) W hW
    have hWnn : (-(-W)) = W := neg_neg W
    have hc' : crofootTransformAmb hΘ W hW ∘L crofootTransformAmb hΘ' (-W) hWn = 1 := by
      calc crofootTransformAmb hΘ W hW ∘L crofootTransformAmb hΘ' (-W) hWn
          = crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ' (-W) hWn) W hW ∘L
              crofootTransformAmb hΘ' (-W) hWn := by rw [heq]
        _ = crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ' (-W) hWn) (-(-W))
              (by simpa using hWn) ∘L crofootTransformAmb hΘ' (-W) hWn := by
              simp_rw [hWnn]
        _ = 1 := hc
    rw [← ContinuousLinearMap.comp_apply, hc', one_apply_eq_self]
  norm_map' f := by
    let y : VectorModelSpace (frostmanSymbol hΘ W hW) :=
      ⟨⟨crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure),
        (crofootTransformAmb_mem_vectorModelSubmodule hΘ W hW f).1⟩,
        (crofootTransformAmb_mem_vectorModelSubmodule hΘ W hW f).2⟩
    change ‖y‖ = ‖f‖
    have hnorm : ‖y‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      change RCLike.re ⟪crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure),
          crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ =
        RCLike.re ⟪((f : HardySpace H) : Lp H 2 circleMeasure),
          ((f : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ
      rw [inner_crofootTransformAmb hΘ W hW f f]
    nlinarith [norm_nonneg y, norm_nonneg f]

/-- Coercion of `crofootTransform hΘ W hW f` to `L²(T; H)` applies `crofootTransformAmb`. -/
@[simp]
theorem coe_crofootTransform {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) (f : VectorModelSpace Θ) :
    (((crofootTransform hΘ W hW f : VectorModelSpace (frostmanSymbol hΘ W hW)) :
        HardySpace H) : Lp H 2 circleMeasure) =
      crofootTransformAmb hΘ W hW ((f : HardySpace H) : Lp H 2 circleMeasure) := by
  rw [crofootTransform]; rfl

/-- Coercion of `(crofootTransform hΘ W hW).symm g` to `L²(T; H)` applies
`crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ W hW) (-W)`. -/
@[simp]
theorem coe_crofootTransform_symm {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) (g : VectorModelSpace (frostmanSymbol hΘ W hW)) :
    ((((crofootTransform hΘ W hW).symm g : VectorModelSpace Θ) : HardySpace H) :
        Lp H 2 circleMeasure) =
      crofootTransformAmb (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW)
        ((g : HardySpace H) : Lp H 2 circleMeasure) := by
  rw [crofootTransform]; rfl

/-- Adjoint of `crofootTransform hΘ W hW` equals `(crofootTransform hΘ W hW).symm`. -/
theorem adjoint_crofootTransform {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    ((crofootTransform hΘ W hW :
        VectorModelSpace Θ →L[ℂ] VectorModelSpace (frostmanSymbol hΘ W hW))†) =
      ((crofootTransform hΘ W hW).symm :
        VectorModelSpace (frostmanSymbol hΘ W hW) →L[ℂ] VectorModelSpace Θ) :=
  (crofootTransform hΘ W hW).adjoint_eq_symm

/-- `crofootTransform` preserves $K_\Theta^\infty$. -/
theorem crofootTransform_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) {f : VectorModelSpace Θ}
    (hf : f ∈ modelHardyInftySubmodule Θ) :
    crofootTransform hΘ W hW f ∈ modelHardyInftySubmodule (frostmanSymbol hΘ W hW) := by
  rcases (mem_modelHardyInftySubmodule_iff _ _).mp hf with ⟨fInfty, hfInfty, hl⟩
  set S := Lp.const ∞ circleMeasure (defectOp (W†)) * frostmanResolvent hΘ W hW
  have hS : S ∈ hardyInfty (H →L[ℂ] H) := mem_hardyInfty_mul
    (const_mem_hardyInfty (defectOp (W†))) (frostmanResolvent_mem_hardyInfty hΘ W hW)
  refine (mem_modelHardyInftySubmodule_iff _ _).mpr
    ⟨opMulInfty S fInfty, (linftyToL2_mem_hardySubmodule_iff _).mp ?_, ?_⟩
  · rw [linftyToL2_opMulInfty]
    exact (opMulL2_mem_hardySubmodule_iff S).mp hS _
      ((linftyToL2_mem_hardySubmodule_iff fInfty).mpr hfInfty)
  · rw [coe_crofootTransform, crofootTransformAmb, linftyToL2_opMulInfty, hl]

/-- `(crofootTransform hΘ W hW).symm` preserves $K_{\Theta^W}^\infty$. -/
theorem crofootTransform_symm_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1)
    {g : VectorModelSpace (frostmanSymbol hΘ W hW)}
    (hg : g ∈ modelHardyInftySubmodule (frostmanSymbol hΘ W hW)) :
    (crofootTransform hΘ W hW).symm g ∈ modelHardyInftySubmodule Θ := by
  rcases (mem_modelHardyInftySubmodule_iff _ _).mp hg with ⟨gInfty, hgInfty, hl⟩
  have hWn : ‖-W‖ < 1 := by simpa using hW
  have hΘ' := isInnerSymbol_frostmanSymbol hΘ W hW
  set S := Lp.const ∞ circleMeasure (defectOp ((-W)†)) * frostmanResolvent hΘ' (-W) hWn
  have hS : S ∈ hardyInfty (H →L[ℂ] H) := mem_hardyInfty_mul
    (const_mem_hardyInfty (defectOp ((-W)†))) (frostmanResolvent_mem_hardyInfty hΘ' (-W) hWn)
  refine (mem_modelHardyInftySubmodule_iff _ _).mpr ⟨opMulInfty S gInfty,
    (linftyToL2_mem_hardySubmodule_iff _).mp ?_, ?_⟩
  · rw [linftyToL2_opMulInfty]
    exact (opMulL2_mem_hardySubmodule_iff S).mp hS _
      ((linftyToL2_mem_hardySubmodule_iff gInfty).mpr hgInfty)
  · rw [coe_crofootTransform_symm, crofootTransformAmb, linftyToL2_opMulInfty, hl]

/-- Inverse relation `(1 + Θ^W W*) * frostmanResolvent hΘ' (-W) hWn = 1`. -/
theorem one_add_frostmanSymbol_mul_adjoint {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (W : H →L[ℂ] H) (hW : ‖W‖ < 1) :
    (1 + frostmanSymbol hΘ W hW * Lp.const ∞ circleMeasure (W†)) *
        frostmanResolvent (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW) = 1 := by
  have h :=
    one_sub_mul_frostmanResolvent (isInnerSymbol_frostmanSymbol hΘ W hW) (-W) (by simpa using hW)
  have hneg : Lp.const ∞ circleMeasure ((-W)†) = -Lp.const ∞ circleMeasure (W†) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_const ∞ circleMeasure ((-W)†),
      Lp.coeFn_neg (Lp.const ∞ circleMeasure (W†)),
      Lp.coeFn_const ∞ circleMeasure (W†)] with t hc1 hn hc2
    rw [hc1, Function.const_apply, hn, Pi.neg_apply, hc2, Function.const_apply, map_neg]
  simpa only [hneg, mul_neg, sub_neg_eq_add] using h

end FrostmanAndCrofoot

end VectorHardy
