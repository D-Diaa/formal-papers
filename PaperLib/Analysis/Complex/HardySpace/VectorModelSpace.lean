/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.OperatorSymbols

/-!
# Vector-Valued Model Spaces, Reproducing Kernels, and Compressed Shifts

This module develops vector-valued model spaces $K_\Theta = H^2(\mathbb{T}; H) \ominus
\Theta H^2(\mathbb{T}; H)$ associated with operator-valued inner symbols $\Theta$ on an
arbitrary complex Hilbert space $H$, without finite-dimensionality assumptions:

1. **Inner and pure inner symbols (`IsInnerSymbol`, `IsPureInner`)**: Two-sided inner symbols
   $\Theta \in H^\infty(\mathbb{T}; \mathcal{L}(H))$ (unitary almost everywhere on $\mathbb{T}$,
   stronger than a.e. isometric on infinite-dimensional $H$), inducing unitary $L^2$ multipliers
   `opMulL2 Θ` and isometric block Toeplitz operators `opToeplitz Θ`, together with the strict
   contraction condition $\|\Theta(0)\| < 1$ (coinciding with Sz.-Nagy–Foias pureness when
   $H$ is finite-dimensional).
2. **Model space and projections (`vectorModelSubmodule`, `VectorModelSpace`, `modelProj`,
   `modelAmbientProj`)**: Closed $S^*$-invariant subspace
   $K_\Theta = (\mathrm{ran}(T_\Theta))^\perp$, with ambient projection
   $P_\Theta = P_+ - M_\Theta P_+ M_{\Theta^*}$.
3. **Model reproducing kernels and density (`modelSzegoKernel`, `dense_modelHardyInfty`)**:
   Explicit kernels $k_w^\Theta x = k_w x - T_\Theta(k_w(\Theta(w)^* x)) \in K_\Theta^\infty$
   reproducing evaluation $f \mapsto f(w)$, proving density of $K_\Theta^\infty$ in $K_\Theta$.
4. **Compressed shift, defect operator, and pure defect inverse (`compressedShift`,
   `modelDefectOp`, `modelDefectSpace`, `modelDefectInverse`)**: Action of $S_\Theta$,
   $S_\Theta^* = S^*|_{K_\Theta}$, strong stability $(S_\Theta^*)^n f \to 0$,
   $D_\Theta f = k_0^\Theta(f(0))$, and for pure inner $\Theta$, the bounded inverse
   $\Omega_\Theta \colon \mathcal{D}_\Theta \to H$ satisfying $\Omega_\Theta D_\Theta f = f(0)$.

All results are proved under standard Lean axioms.

## Main declarations

* `VectorHardy.IsInnerSymbol`, `VectorHardy.IsPureInner`: operator-valued inner and pure inner
  symbols.
* `VectorHardy.vectorModelSubmodule`, `VectorHardy.VectorModelSpace`: model space $K_\Theta$.
* `VectorHardy.modelProj`, `VectorHardy.modelAmbientProj`, `VectorHardy.modelAmbientProj_eq`:
  orthogonal model projection and its formula $P_+ - M_\Theta P_+ M_{\Theta^*}$.
* `VectorHardy.modelSzegoKernel`, `VectorHardy.diskEval_modelSzegoKernel`,
  `VectorHardy.inner_modelSzegoKernel`, `VectorHardy.dense_modelHardyInfty`: reproducing kernels
  and density of $K_\Theta^\infty$.
* `VectorHardy.compressedShift`, `VectorHardy.coe_adjoint_compressedShift`,
  `VectorHardy.tendsto_compressedShift_adjoint_pow_apply`: compressed shift and stability.
* `VectorHardy.modelDefectOp`, `VectorHardy.modelDefectSpace`,
  `VectorHardy.modelDefectInverse`: defect operator, defect space, and pure defect inverse.
-/

public section

noncomputable section

open Filter MeasureTheory Submodule Topology
open scoped ENNReal InnerProductSpace ComplexConjugate InnerProduct

namespace VectorHardy

section ModelSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator-valued symbol $\Theta \in L^\infty(\mathbb{T}; \mathcal{L}(H))$ is a
**two-sided inner** symbol if $\Theta \in H^\infty(\mathbb{T}; \mathcal{L}(H))$ and $\Theta(t)$ is
unitary on $H$ for almost every $t \in \mathbb{T}$. On infinite-dimensional $H$, this is strictly
stronger than the one-sided (a.e. isometric) notion of inner function. -/
def IsInnerSymbol (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) : Prop :=
  Θ ∈ hardyInfty (H →L[ℂ] H) ∧
    ∀ᵐ t ∂circleMeasure, (Θ t)† ∘L Θ t = 1 ∧ Θ t ∘L (Θ t)† = 1

/-- Characterization of `IsInnerSymbol`. -/
theorem isInnerSymbol_iff {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} :
    IsInnerSymbol Θ ↔
      Θ ∈ hardyInfty (H →L[ℂ] H) ∧
        ∀ᵐ t ∂circleMeasure, (Θ t)† ∘L Θ t = 1 ∧ Θ t ∘L (Θ t)† = 1 :=
  Iff.rfl

/-- Membership of an inner symbol in `hardyInfty (H →L[ℂ] H)`. -/
theorem IsInnerSymbol.mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : Θ ∈ hardyInfty (H →L[ℂ] H) :=
  hΘ.1

/-- Almost-everywhere unitarity of an inner symbol. -/
theorem IsInnerSymbol.ae_unitary {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : ∀ᵐ t ∂circleMeasure, (Θ t)† ∘L Θ t = 1 ∧ Θ t ∘L (Θ t)† = 1 :=
  hΘ.2

/-- Left inverse identity `star Θ * Θ = 1` in `L∞` for an inner symbol. -/
theorem IsInnerSymbol.star_mul_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : star Θ * Θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (star Θ) Θ, Lp.coeFn_star Θ,
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure), hΘ.ae_unitary] with t hm hs h1 hU
  rw [hm, Pi.mul_apply, hs, Pi.star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def, hU.1, h1]
  rfl

/-- Right inverse identity `Θ * star Θ = 1` in `L∞` for an inner symbol. -/
theorem IsInnerSymbol.mul_star_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : Θ * star Θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul Θ (star Θ), Lp.coeFn_star Θ,
    Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure), hΘ.ae_unitary] with t hm hs h1 hU
  rw [hm, Pi.mul_apply, hs, Pi.star_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def, hU.2, h1]
  rfl

/-- Left-unitary operator relation `(opMulL2 Θ)† ∘L opMulL2 Θ = 1` for an inner symbol. -/
theorem IsInnerSymbol.opMulL2_adjoint_comp_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : (opMulL2 Θ)† ∘L opMulL2 Θ = 1 := by
  rw [adjoint_opMulL2, ← opMulL2_mul, hΘ.star_mul_self, opMulL2_one]
  rfl

/-- Right-unitary operator relation `opMulL2 Θ ∘L (opMulL2 Θ)† = 1` for an inner symbol. -/
theorem IsInnerSymbol.opMulL2_comp_adjoint_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : opMulL2 Θ ∘L (opMulL2 Θ)† = 1 := by
  rw [adjoint_opMulL2, ← opMulL2_mul, hΘ.mul_star_self, opMulL2_one]
  rfl

/-- `opMulL2 Θ` preserves norms on `L²(T; H)` when `Θ` is inner. -/
theorem IsInnerSymbol.norm_opMulL2_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : Lp H 2 circleMeasure) : ‖opMulL2 Θ f‖ = ‖f‖ := by
  have hsq : ‖opMulL2 Θ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, hΘ.opMulL2_adjoint_comp_self,
      one_apply_eq_self, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  nlinarith [norm_nonneg (opMulL2 Θ f), norm_nonneg f]

/-- `opMulL2 Θ` is an isometry on `L²(T; H)` when `Θ` is inner. -/
theorem IsInnerSymbol.isometry_opMulL2 {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : Isometry (opMulL2 Θ) :=
  AddMonoidHomClass.isometry_of_norm _ hΘ.norm_opMulL2_apply

/-- Every inner symbol satisfies `‖Θ‖ ≤ 1`. -/
theorem IsInnerSymbol.norm_le_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : ‖Θ‖ ≤ 1 := by
  refine Lp.norm_top_le_of_ae_bound zero_le_one ?_
  filter_upwards [hΘ.ae_unitary] with t ⟨ht, _⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖Θ t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.comp_apply, ht, one_apply_eq_self,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  nlinarith [norm_nonneg (Θ t x), norm_nonneg x]

/-- For an inner symbol `Θ`, every disk evaluation `Θ(w)` (`‖w‖ < 1`) is a contraction. -/
theorem IsInnerSymbol.norm_opDiskEval_le_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖opDiskEval Θ hΘ.mem_hardyInfty w‖ ≤ 1 :=
  (norm_opDiskEval_le hΘ.mem_hardyInfty hw).trans hΘ.norm_le_one

/-- A two-sided inner symbol `Θ` satisfies `IsPureInner Θ` if it is strictly contractive at `0`,
i.e., `‖Θ(0)‖ < 1`. This coincides with Sz.-Nagy–Foias pureness (`‖Θ(0) x‖ < ‖x‖` for all
`x ≠ 0`) when `H` is finite-dimensional, and is strictly stronger in infinite dimensions. -/
def IsPureInner (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) : Prop :=
  IsInnerSymbol Θ ∧ ‖fourierCoeff (Θ : UnitAddCircle → (H →L[ℂ] H)) 0‖ < 1

/-- Characterization of `IsPureInner` via `opDiskEval`. -/
theorem isPureInner_iff {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} :
    IsPureInner Θ ↔ IsInnerSymbol Θ ∧ ∀ h : Θ ∈ hardyInfty (H →L[ℂ] H), ‖opDiskEval Θ h 0‖ < 1 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ by simpa [opDiskEval_zero_arg] using h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨h1, by simpa [opDiskEval_zero_arg] using h2 h1.mem_hardyInfty⟩⟩

/-- Extract `IsInnerSymbol` from `IsPureInner`. -/
theorem IsPureInner.isInnerSymbol {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) : IsInnerSymbol Θ :=
  hp.1

/-- Pureness gives `‖fourierCoeff (Θ : UnitAddCircle → (H →L[ℂ] H)) 0‖ < 1`. -/
theorem IsPureInner.norm_fourierCoeff_zero_lt_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) : ‖fourierCoeff (Θ : UnitAddCircle → (H →L[ℂ] H)) 0‖ < 1 :=
  hp.2

/-- Pureness gives `‖opDiskEval Θ h 0‖ < 1`. -/
theorem IsPureInner.norm_opDiskEval_zero_lt_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) : ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0‖ < 1 :=
  (isPureInner_iff.mp hp).2 hp.isInnerSymbol.mem_hardyInfty

/-- `opToeplitz Θ` is an isometry on `HardySpace H` when `Θ` is inner. -/
theorem IsInnerSymbol.norm_opToeplitz_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : HardySpace H) : ‖opToeplitz Θ f‖ = ‖f‖ := by
  change ‖(opToeplitz Θ f : Lp H 2 circleMeasure)‖ = ‖(f : Lp H 2 circleMeasure)‖
  rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty, hΘ.norm_opMulL2_apply]

/-- `opToeplitz Θ` is an isometry for an inner symbol `Θ`. -/
theorem IsInnerSymbol.isometry_opToeplitz {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : Isometry (opToeplitz Θ) :=
  AddMonoidHomClass.isometry_of_norm _ hΘ.norm_opToeplitz_apply

/-- `(opToeplitz Θ)† ∘L opToeplitz Θ = 1` for an inner symbol `Θ`. -/
theorem IsInnerSymbol.opToeplitz_adjoint_comp_self {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) : (opToeplitz Θ)† ∘L opToeplitz Θ = 1 := by
  ext f : 1
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply, adjoint_opToeplitz, coe_opToeplitz_apply,
    coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty,
    ← ContinuousLinearMap.comp_apply (opMulL2 (star Θ)) (opMulL2 Θ),
    ← opMulL2_mul, hΘ.star_mul_self, opMulL2_one, ContinuousLinearMap.id_apply,
    hardyAmbientProj_coe]
  rfl

/-- The range of `opToeplitz Θ` is closed in `HardySpace H` when `Θ` is inner. -/
theorem IsInnerSymbol.isClosed_range_opToeplitz {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) :
    IsClosed (LinearMap.range (opToeplitz Θ).toLinearMap : Set (HardySpace H)) :=
  hΘ.isometry_opToeplitz.isClosedEmbedding.isClosed_range

/-- Membership in `LinearMap.range (opToeplitz Θ).toLinearMap` for an inner symbol `Θ`. -/
theorem IsInnerSymbol.mem_range_opToeplitz_iff {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : HardySpace H) :
    f ∈ LinearMap.range (opToeplitz Θ).toLinearMap ↔
      ∃ g : HardySpace H, (f : Lp H 2 circleMeasure) = opMulL2 Θ (g : Lp H 2 circleMeasure) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty g⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, Subtype.ext ?_⟩
    exact (coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty g).trans hg.symm

/-- `opToeplitz F` commutes with `hardyShift` for every `F ∈ hardyInfty (H →L[ℂ] H)`. -/
theorem opToeplitz_hardyShift {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) (f : HardySpace H) :
    opToeplitz F (hardyShift f) = hardyShift (opToeplitz F f) := by
  let zSym : Lp (H →L[ℂ] H) ∞ circleMeasure :=
    fourierLp (T := 1) ∞ 1 • (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
  have hcomm : F * zSym = zSym * F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_mul F zSym, Lp.coeFn_mul zSym F,
      Lp.coeFn_lpSMul (r := ∞) (fourierLp (T := 1) ∞ 1) (1 : Lp (H →L[ℂ] H) ∞ circleMeasure),
      Lp.coeFn_one (E := H →L[ℂ] H) (μ := circleMeasure)] with t h1 h2 h3 h4
    ext x
    simp [h1, h2, h3, h4, zSym]
  have hz : ∀ g : HardySpace H,
      (hardyShift g : Lp H 2 circleMeasure) = opMulL2 zSym (g : Lp H 2 circleMeasure) := fun g ↦ by
    rw [coe_hardyShift_apply, opMulL2_smul_one]
  apply Subtype.ext
  rw [coe_opToeplitz_of_mem_hardyInfty hF, hz, hz, coe_opToeplitz_of_mem_hardyInfty hF,
    ← ContinuousLinearMap.comp_apply, ← opMulL2_mul, hcomm, opMulL2_mul,
    ContinuousLinearMap.comp_apply]

/-- The vector-valued model space $K_\Theta = H^2(\mathbb{T}; H) \ominus \Theta H^2(\mathbb{T}; H)$,
defined as the orthogonal complement of $\mathrm{ran}(T_\Theta)$ in `HardySpace H`. -/
def vectorModelSubmodule (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) : Submodule ℂ (HardySpace H) :=
  (LinearMap.range (opToeplitz Θ).toLinearMap)ᗮ

/-- Carrier type of the model space $K_\Theta$. -/
abbrev VectorModelSpace (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :=
  ↥(vectorModelSubmodule Θ)

/-- Definitional unfolding of `vectorModelSubmodule`. -/
theorem vectorModelSubmodule_def (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    vectorModelSubmodule Θ = (LinearMap.range (opToeplitz Θ).toLinearMap)ᗮ :=
  (rfl)

/-- `vectorModelSubmodule Θ` is closed in `HardySpace H`. -/
theorem isClosed_vectorModelSubmodule (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    IsClosed (vectorModelSubmodule Θ : Set (HardySpace H)) :=
  (LinearMap.range (opToeplitz Θ).toLinearMap).isClosed_orthogonal

/-- Every model space `VectorModelSpace Θ` is a complete Hilbert space. -/
instance instCompleteSpaceVectorModelSpace (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    CompleteSpace (VectorModelSpace Θ) :=
  (isClosed_vectorModelSubmodule Θ).completeSpace_coe

/-- Orthogonal-complement characterization of membership in `vectorModelSubmodule Θ`. -/
theorem mem_vectorModelSubmodule_iff (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : HardySpace H) :
    f ∈ vectorModelSubmodule Θ ↔ ∀ g : HardySpace H, ⟪opToeplitz Θ g, f⟫_ℂ = 0 := by
  rw [vectorModelSubmodule_def, Submodule.mem_orthogonal]
  exact ⟨fun h g ↦ h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩

/-- For `F ∈ hardyInfty (H →L[ℂ] H)`, `vectorModelSubmodule F` is `hardyBackwardShift`-invariant. -/
theorem hardyBackwardShift_mem_vectorModelSubmodule {F : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hF : F ∈ hardyInfty (H →L[ℂ] H)) {f : HardySpace H} (hf : f ∈ vectorModelSubmodule F) :
    hardyBackwardShift f ∈ vectorModelSubmodule F := by
  rw [mem_vectorModelSubmodule_iff] at hf ⊢
  intro g
  rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right, ← opToeplitz_hardyShift hF g]
  exact hf (hardyShift g)

/-- For `f ∈ hardyInfty H`, `hardyBackwardShift` preserves membership in
`linftyToL2 (hardyInfty H)`. -/
theorem hardyBackwardShift_mem_hardyInfty {f : Lp H ∞ circleMeasure} (hf : f ∈ hardyInfty H) :
    ∃ g ∈ hardyInfty H,
      linftyToL2 g =
        (hardyBackwardShift ⟨linftyToL2 f, (linftyToL2_mem_hardySubmodule_iff f).mpr hf⟩ :
          Lp H 2 circleMeasure) := by
  let fH : HardySpace H := ⟨linftyToL2 f, (linftyToL2_mem_hardySubmodule_iff f).mpr hf⟩
  let zInv : Lp (H →L[ℂ] H) ∞ circleMeasure :=
    fourierLp (T := 1) ∞ (-1) • (1 : Lp (H →L[ℂ] H) ∞ circleMeasure)
  let g : Lp H ∞ circleMeasure :=
    opMulInfty zInv (f - Lp.const ∞ circleMeasure (diskEval fH 0))
  have hl : linftyToL2 g = (hardyBackwardShift fH : Lp H 2 circleMeasure) := by
    apply Lp.ext
    rw [linftyToL2_opMulInfty, map_sub, opMulL2_smul_one]
    filter_upwards [coe_hardyBackwardShift_apply fH,
      Lp.multiplicationOperator_ae (fourierLp (T := 1) ∞ (-1))
        (linftyToL2 f - linftyToL2 (Lp.const ∞ circleMeasure (diskEval fH 0))),
      coeFn_fourierLp (T := 1) ∞ (-1),
      Lp.coeFn_sub (linftyToL2 f) (linftyToL2 (Lp.const ∞ circleMeasure (diskEval fH 0))),
      coeFn_linftyToL2 (Lp.const ∞ circleMeasure (diskEval fH 0)),
      Lp.coeFn_const ∞ circleMeasure (diskEval fH 0)] with t hb hm hf1 hsub hlconst hc
    rw [hb, hm, hf1, hsub, Pi.sub_apply, hlconst, hc, Function.const_apply]
  refine ⟨g, (linftyToL2_mem_hardySubmodule_iff g).mp ?_, hl⟩
  rw [hl]
  exact (hardyBackwardShift fH).2

/-- Orthogonal projection $P_\Theta \colon H^2(\mathbb{T}; H) \to K_\Theta$. -/
def modelProj (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    HardySpace H →L[ℂ] VectorModelSpace Θ :=
  (vectorModelSubmodule Θ).orthogonalProjectionOnto

/-- Definitional characterization of `modelProj`. -/
theorem modelProj_def (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    modelProj Θ = (vectorModelSubmodule Θ).orthogonalProjectionOnto :=
  (rfl)

/-- Orthogonal projection $P_\Theta$ regarded as an operator $L^2(\mathbb{T}; H) \to K_\Theta$. -/
def modelProjL2 (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Lp H 2 circleMeasure →L[ℂ] VectorModelSpace Θ :=
  modelProj Θ ∘L hardyProj

/-- Definitional characterization of `modelProjL2`. -/
theorem modelProjL2_def (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    modelProjL2 Θ = modelProj Θ ∘L hardyProj :=
  (rfl)

/-- Ambient $L^2$ orthogonal projection $P_\Theta^{\mathrm{amb}} \colon L^2(\mathbb{T}; H) \to
L^2(\mathbb{T}; H)$ onto $K_\Theta$. -/
def modelAmbientProj (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Lp H 2 circleMeasure →L[ℂ] Lp H 2 circleMeasure :=
  (hardySubmodule H).subtypeL ∘L (vectorModelSubmodule Θ).starProjection ∘L hardyProj

/-- Coercing `modelProjL2 Θ f` to `L²` gives `modelAmbientProj Θ f`. -/
@[simp]
theorem coe_modelProjL2_apply (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : Lp H 2 circleMeasure) :
    ((modelProjL2 Θ f : HardySpace H) : Lp H 2 circleMeasure) = modelAmbientProj Θ f :=
  (rfl)

/-- `modelProj Θ` fixes elements of `VectorModelSpace Θ`. -/
@[simp]
theorem modelProj_coe (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : VectorModelSpace Θ) :
    modelProj Θ (f : HardySpace H) = f :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self f

/-- `modelAmbientProj Θ` fixes elements of `VectorModelSpace Θ`. -/
@[simp]
theorem modelAmbientProj_coe (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : VectorModelSpace Θ) :
    modelAmbientProj Θ ((f : HardySpace H) : Lp H 2 circleMeasure) =
      ((f : HardySpace H) : Lp H 2 circleMeasure) := by
  change (((modelProj Θ (hardyProj ((f : HardySpace H) : Lp H 2 circleMeasure))) :
    HardySpace H) : Lp H 2 circleMeasure) = _
  rw [hardyProj_coe, modelProj_coe]

/-- Pairing a model vector against `modelProj Θ f` drops the projection. -/
theorem inner_left_modelProj (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : VectorModelSpace Θ) (g : HardySpace H) :
    ⟪f, modelProj Θ g⟫_ℂ = ⟪(f : HardySpace H), g⟫_ℂ := by
  rw [modelProj_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- Pairing `modelProj Θ f` against a model vector drops the projection. -/
theorem inner_right_modelProj (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : HardySpace H) (g : VectorModelSpace Θ) :
    ⟪modelProj Θ f, g⟫_ℂ = ⟪f, (g : HardySpace H)⟫_ℂ := by
  rw [← inner_conj_symm, inner_left_modelProj, inner_conj_symm]

/-- Pairing `modelProjL2 Θ f` against a model vector in `L²` drops the projection. -/
theorem inner_right_modelProjL2 (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : Lp H 2 circleMeasure) (g : VectorModelSpace Θ) :
    ⟪modelProjL2 Θ f, g⟫_ℂ = ⟪f, ((g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ := by
  rw [modelProjL2, ContinuousLinearMap.comp_apply, inner_right_modelProj, hardyProj_def]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right g.1 f

/-- Explicit ambient projection formula $P_\Theta = P_+ - M_\Theta P_+ M_{\Theta^*}$ for any
operator-valued inner symbol $\Theta$. -/
theorem modelAmbientProj_eq {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    modelAmbientProj Θ =
      hardyAmbientProj - opMulL2 Θ ∘L hardyAmbientProj ∘L opMulL2 (star Θ) := by
  ext f : 1
  let g : HardySpace H := hardyProj (opMulL2 (star Θ) f)
  let pH : HardySpace H := hardyProj f - opToeplitz Θ g
  have hp_mem : pH ∈ vectorModelSubmodule Θ := by
    rw [mem_vectorModelSubmodule_iff]
    intro h
    rw [inner_sub_right]
    have h1 : ⟪opToeplitz Θ h, hardyProj f⟫_ℂ =
        ⟪opMulL2 Θ (h : Lp H 2 circleMeasure), f⟫_ℂ := by
      change ⟪((opToeplitz Θ h : HardySpace H) : Lp H 2 circleMeasure),
        (hardyProj f : Lp H 2 circleMeasure)⟫_ℂ = _
      rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty, coe_hardyProj_apply,
        hardyAmbientProj_def, Submodule.starProjection_apply]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        ⟨opMulL2 Θ (h : Lp H 2 circleMeasure),
          (opMulL2_mem_hardySubmodule_iff Θ).mp hΘ.mem_hardyInfty _ h.2⟩ f
    have h2 : ⟪opToeplitz Θ h, opToeplitz Θ g⟫_ℂ =
        ⟪opMulL2 Θ (h : Lp H 2 circleMeasure), f⟫_ℂ := by
      change ⟪((opToeplitz Θ h : HardySpace H) : Lp H 2 circleMeasure),
        ((opToeplitz Θ g : HardySpace H) : Lp H 2 circleMeasure)⟫_ℂ = _
      rw [coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty,
        coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
        hΘ.opMulL2_adjoint_comp_self, one_apply_eq_self]
      change ⟪h, g⟫_ℂ = _
      rw [show g = hardyProj (opMulL2 (star Θ) f) from rfl, hardyProj_def,
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← adjoint_opMulL2,
        ContinuousLinearMap.adjoint_inner_right]
    rw [h1, h2, sub_self]
  have horth : hardyProj f - pH ∈ (vectorModelSubmodule Θ)ᗮ := by
    have hdiff : hardyProj f - pH = opToeplitz Θ g := by simp [pH]
    rw [hdiff, vectorModelSubmodule_def]
    exact Submodule.le_orthogonal_orthogonal _ ⟨g, rfl⟩
  have hproj : (vectorModelSubmodule Θ).starProjection (hardyProj f) = pH :=
    Submodule.eq_starProjection_of_mem_orthogonal hp_mem horth
  change ((vectorModelSubmodule Θ).starProjection (hardyProj f) : Lp H 2 circleMeasure) =
    hardyAmbientProj f - opMulL2 Θ (hardyAmbientProj (opMulL2 (star Θ) f))
  rw [hproj]
  simp only [pH, g, Submodule.coe_sub, coe_hardyProj_apply,
    coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty]

/-- Vector model-space reproducing kernel $\mathbf{k}_w^\Theta x = P_\Theta(\mathbf{k}_w x)$. -/
def modelSzegoKernel (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (w : Metric.ball (0 : ℂ) 1) : H →L[ℂ] VectorModelSpace Θ :=
  modelProj Θ ∘L szegoKernel w

/-- Explicit formula
$\mathbf{k}_w^\Theta x = \mathbf{k}_w x - T_\Theta(\mathbf{k}_w(\Theta(w)^* x))$ for inner
$\Theta$. -/
theorem coe_modelSzegoKernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (w : Metric.ball (0 : ℂ) 1) (x : H) :
    (modelSzegoKernel Θ w x : HardySpace H) =
      szegoKernel w x -
        opToeplitz Θ (szegoKernel w (((opDiskEval Θ hΘ.mem_hardyInfty (w : ℂ))†) x)) := by
  apply Subtype.ext
  have hcoe : ((modelSzegoKernel Θ w x : HardySpace H) : Lp H 2 circleMeasure) =
      modelAmbientProj Θ (szegoKernel w x : Lp H 2 circleMeasure) := by
    rw [modelSzegoKernel, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← hardyProj_coe (szegoKernel w x)]
    rfl
  have hstar : hardyAmbientProj (opMulL2 (star Θ) (szegoKernel w x : Lp H 2 circleMeasure)) =
      (opToeplitz (star Θ) (szegoKernel w x) : Lp H 2 circleMeasure) := by
    rw [coe_opToeplitz_apply]
  rw [hcoe, modelAmbientProj_eq hΘ, sub_apply, hardyAmbientProj_coe,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Submodule.coe_sub,
    hstar, ← adjoint_opToeplitz, opToeplitz_adjoint_szegoKernel hΘ.mem_hardyInfty w x,
    coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty]

/-- Disk evaluation of `modelSzegoKernel Θ w x` at `z ∈ 𝔻`. -/
theorem diskEval_modelSzegoKernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (w : Metric.ball (0 : ℂ) 1) (x : H) {z : ℂ} (hz : ‖z‖ < 1) :
    diskEval (modelSzegoKernel Θ w x : HardySpace H) z =
      (1 - conj (w : ℂ) * z)⁻¹ •
        (x - opDiskEval Θ hΘ.mem_hardyInfty z (((opDiskEval Θ hΘ.mem_hardyInfty (w : ℂ))†) x)) := by
  rw [coe_modelSzegoKernel hΘ w x, diskEval_sub _ _ hz, diskEval_szegoKernel w x hz,
    diskEval_opToeplitz hΘ.mem_hardyInfty _ hz, diskEval_szegoKernel w _ hz, map_smul, smul_sub]

/-- Reproducing property of `modelSzegoKernel Θ w x`. -/
theorem inner_modelSzegoKernel (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (w : Metric.ball (0 : ℂ) 1) (x : H) (f : VectorModelSpace Θ) :
    ⟪modelSzegoKernel Θ w x, f⟫_ℂ = ⟪x, diskEval (f : HardySpace H) w⟫_ℂ := by
  rw [modelSzegoKernel, ContinuousLinearMap.comp_apply, inner_right_modelProj,
    inner_szegoKernel]

/-- Conjugate-symmetric reproducing property of `modelSzegoKernel Θ w x`. -/
theorem inner_left_modelSzegoKernel (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : VectorModelSpace Θ) (w : Metric.ball (0 : ℂ) 1) (x : H) :
    ⟪f, modelSzegoKernel Θ w x⟫_ℂ = ⟪diskEval (f : HardySpace H) w, x⟫_ℂ := by
  rw [← inner_conj_symm, inner_modelSzegoKernel, inner_conj_symm]

/-- Every model-space reproducing kernel lies in $K_\Theta^\infty$. -/
theorem modelSzegoKernel_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (w : Metric.ball (0 : ℂ) 1) (x : H) :
    ∃ g ∈ hardyInfty H,
      linftyToL2 g = ((modelSzegoKernel Θ w x : HardySpace H) : Lp H 2 circleMeasure) := by
  let y : H := ((opDiskEval Θ hΘ.mem_hardyInfty (w : ℂ))†) x
  let g : Lp H ∞ circleMeasure := szegoKernelInfty w x - opMulInfty Θ (szegoKernelInfty w y)
  have hl : linftyToL2 g =
      ((modelSzegoKernel Θ w x : HardySpace H) : Lp H 2 circleMeasure) := by
    rw [coe_modelSzegoKernel hΘ w x, Submodule.coe_sub, map_sub, linftyToL2_opMulInfty,
      coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty, szegoKernel_def, szegoKernel_def]
  refine ⟨g, (linftyToL2_mem_hardySubmodule_iff g).mp ?_, hl⟩
  rw [hl]
  exact (modelSzegoKernel Θ w x : HardySpace H).2

/-- The subspace $K_\Theta^\infty = K_\Theta \cap H^\infty(H)$ inside `VectorModelSpace Θ`. -/
def modelHardyInftySubmodule (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    Submodule ℂ (VectorModelSpace Θ) where
  carrier := {f | ∃ g ∈ hardyInfty H, linftyToL2 g = ((f : HardySpace H) : Lp H 2 circleMeasure)}
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hl₁⟩ ⟨g₂, hg₂, hl₂⟩
    refine ⟨g₁ + g₂, (hardyInfty H).add_mem hg₁ hg₂, ?_⟩
    rw [map_add, hl₁, hl₂]; rfl
  zero_mem' := ⟨0, (hardyInfty H).zero_mem, by simp⟩
  smul_mem' c := by
    rintro f ⟨g, hg, hl⟩
    refine ⟨c • g, (hardyInfty H).smul_mem c hg, ?_⟩
    rw [map_smul, hl]; rfl

/-- Membership characterization for `modelHardyInftySubmodule Θ`. -/
theorem mem_modelHardyInftySubmodule_iff (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : VectorModelSpace Θ) :
    f ∈ modelHardyInftySubmodule Θ ↔
      ∃ g ∈ hardyInfty H, linftyToL2 g = ((f : HardySpace H) : Lp H 2 circleMeasure) :=
  Iff.rfl

/-- When `Θ` is inner, $K_\Theta^\infty$ is dense in `VectorModelSpace Θ`. -/
theorem dense_modelHardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) :
    Dense (modelHardyInftySubmodule Θ : Set (VectorModelSpace Θ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply (eqOn_diskEval_zero_iff (f : HardySpace H)).mp
  intro w hw
  set wb : Metric.ball (0 : ℂ) 1 := ⟨w, by simpa only [Metric.mem_ball, dist_zero_right] using hw⟩
  apply ext_inner_right ℂ
  intro x
  have hmem : modelSzegoKernel Θ wb x ∈ (modelHardyInftySubmodule Θ).topologicalClosure :=
    Submodule.le_topologicalClosure _ (modelSzegoKernel_mem_hardyInfty hΘ wb x)
  have horth := (Submodule.mem_orthogonal _ _).mp hf _ hmem
  rw [inner_modelSzegoKernel] at horth
  rw [inner_zero_left, ← inner_conj_symm]
  change starRingEnd ℂ ⟪x, diskEval (f : HardySpace H) (wb : ℂ)⟫_ℂ = 0
  rw [horth, map_zero]

/-- The compressed shift $S_\Theta = P_\Theta S|_{K_\Theta}$ on `VectorModelSpace Θ`. -/
def compressedShift (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    VectorModelSpace Θ →L[ℂ] VectorModelSpace Θ :=
  modelProj Θ ∘L hardyShift ∘L (vectorModelSubmodule Θ).subtypeL

/-- Definitional characterization of `compressedShift`. -/
theorem compressedShift_def (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    compressedShift Θ = modelProj Θ ∘L hardyShift ∘L (vectorModelSubmodule Θ).subtypeL :=
  (rfl)

/-- Coercion of `compressedShift Θ f` to `HardySpace H`. -/
theorem coe_compressedShift_apply (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (f : VectorModelSpace Θ) :
    (compressedShift Θ f : HardySpace H) =
      (vectorModelSubmodule Θ).starProjection (hardyShift (f : HardySpace H)) :=
  (rfl)

/-- For an inner symbol `Θ`, `S_Θ (P_Θ g) = P_Θ (S g)` for every `g : HardySpace H`. -/
theorem compressedShift_modelProj {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (g : HardySpace H) :
    compressedShift Θ (modelProj Θ g) = modelProj Θ (hardyShift g) := by
  apply Subtype.ext
  have hv : hardyShift ((vectorModelSubmodule Θ)ᗮ.starProjection g) ∈
      (vectorModelSubmodule Θ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hadj : ⟪u, hardyShift ((vectorModelSubmodule Θ)ᗮ.starProjection g)⟫_ℂ =
        ⟪hardyBackwardShift u, (vectorModelSubmodule Θ)ᗮ.starProjection g⟫_ℂ := by
      rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_left]
    rw [hadj]
    exact (Submodule.mem_orthogonal _ _).mp
      ((vectorModelSubmodule Θ)ᗮ.starProjection_apply_mem g) _
      (hardyBackwardShift_mem_vectorModelSubmodule hΘ.mem_hardyInfty hu)
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal
    (K := vectorModelSubmodule Θ) g
  change (vectorModelSubmodule Θ).starProjection
      (hardyShift ((vectorModelSubmodule Θ).starProjection g)) =
    (vectorModelSubmodule Θ).starProjection (hardyShift g)
  conv_rhs => rw [← hsplit, map_add, map_add,
    (vectorModelSubmodule Θ).starProjection_apply_eq_zero_iff.mpr hv, add_zero]

/-- For an inner symbol `Θ`, the adjoint `(compressedShift Θ)†` is the restriction of
`hardyBackwardShift` to `VectorModelSpace Θ`. -/
@[simp]
theorem coe_adjoint_compressedShift {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) :
    ((((compressedShift Θ)†) f : VectorModelSpace Θ) : HardySpace H) =
      hardyBackwardShift (f : HardySpace H) := by
  apply ext_inner_left ℂ
  intro g
  have hinv := hardyBackwardShift_mem_vectorModelSubmodule hΘ.mem_hardyInfty f.2
  change ⟪g, (((compressedShift Θ)†) f : HardySpace H)⟫_ℂ = _
  calc ⟪g, (((compressedShift Θ)†) f : HardySpace H)⟫_ℂ
      = ⟪modelProj Θ g, ((compressedShift Θ)†) f⟫_ℂ :=
        (inner_right_modelProj Θ g (((compressedShift Θ)†) f)).symm
    _ = ⟪compressedShift Θ (modelProj Θ g), f⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪(compressedShift Θ (modelProj Θ g) : HardySpace H), (f : HardySpace H)⟫_ℂ := rfl
    _ = ⟪hardyShift (modelProj Θ g : HardySpace H), (f : HardySpace H)⟫_ℂ := by
        rw [coe_compressedShift_apply, Submodule.starProjection_apply]
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right f _
    _ = ⟪(modelProj Θ g : HardySpace H), hardyBackwardShift (f : HardySpace H)⟫_ℂ := by
        rw [hardyBackwardShift_def, ← ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪g, hardyBackwardShift (f : HardySpace H)⟫_ℂ := by
        exact inner_right_modelProj Θ g ⟨hardyBackwardShift (f : HardySpace H), hinv⟩

/-- Iterated powers of `(compressedShift Θ)†` agree with iterated powers of `hardyBackwardShift`. -/
theorem coe_adjoint_compressedShift_pow {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (n : ℕ) (f : VectorModelSpace Θ) :
    (((((compressedShift Θ)† ^ n) f : VectorModelSpace Θ) : HardySpace H)) =
      (hardyBackwardShift ^ n) (f : HardySpace H) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_adjoint_compressedShift hΘ, ih, pow_succ',
      mul_apply_eq_comp]

/-- `(compressedShift Θ)†` maps $K_\Theta^\infty$ into $K_\Theta^\infty$. -/
theorem adjoint_compressedShift_mem_hardyInfty {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {f : VectorModelSpace Θ}
    (hf : f ∈ modelHardyInftySubmodule Θ) :
    ((compressedShift Θ)†) f ∈ modelHardyInftySubmodule Θ := by
  rcases hf with ⟨g, hg, hl⟩
  rcases hardyBackwardShift_mem_hardyInfty hg with ⟨g', hg', hl'⟩
  refine ⟨g', hg', ?_⟩
  change _ = ((((((compressedShift Θ)†) f : VectorModelSpace Θ) : HardySpace H) :
    Lp H 2 circleMeasure))
  rw [coe_adjoint_compressedShift hΘ, hl']
  congr 2
  exact Subtype.ext hl

/-- Iterated compressed shifts satisfy `S_Θ^n f = P_Θ (S^n f)` when `Θ` is inner. -/
theorem coe_compressedShift_pow_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (n : ℕ) (f : VectorModelSpace Θ) :
    ((compressedShift Θ ^ n) f : HardySpace H) =
      (vectorModelSubmodule Θ).starProjection ((hardyShift ^ n) (f : HardySpace H)) := by
  have hproj_shift : ∀ h : HardySpace H,
      (vectorModelSubmodule Θ).starProjection
          (hardyShift ((vectorModelSubmodule Θ).starProjection h)) =
        (vectorModelSubmodule Θ).starProjection (hardyShift h) := fun h ↦
    congrArg Subtype.val (compressedShift_modelProj hΘ h)
  induction n with
  | zero =>
    simp [Submodule.starProjection_eq_self_iff.mpr f.2]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_compressedShift_apply, ih, hproj_shift]
    conv_rhs => rw [pow_succ', mul_apply_eq_comp]

/-- Strong stability: `‖((compressedShift Θ)† ^ n) f‖ → 0` for every `f ∈ VectorModelSpace Θ`. -/
theorem tendsto_compressedShift_adjoint_pow_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) :
    Tendsto (fun n : ℕ ↦ ‖((compressedShift Θ)† ^ n) f‖) atTop (𝓝 0) := by
  have h := tendsto_hardyBackwardShift_pow_apply (f : HardySpace H)
  refine h.congr fun n ↦ ?_
  change ‖((hardyBackwardShift ^ n) (f : HardySpace H))‖ =
    ‖((((compressedShift Θ)† ^ n) f : VectorModelSpace Θ) : HardySpace H)‖
  rw [coe_adjoint_compressedShift_pow hΘ n f]

/-- The model defect operator $D_\Theta = I_{K_\Theta} - S_\Theta S_\Theta^*$. -/
def modelDefectOp (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    VectorModelSpace Θ →L[ℂ] VectorModelSpace Θ :=
  1 - compressedShift Θ ∘L (compressedShift Θ)†

/-- Definitional characterization of `modelDefectOp`. -/
theorem modelDefectOp_def (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    modelDefectOp Θ = 1 - compressedShift Θ ∘L (compressedShift Θ)† :=
  (rfl)

/-- `modelDefectOp Θ` is self-adjoint. -/
@[simp]
theorem adjoint_modelDefectOp (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) :
    (modelDefectOp Θ)† = modelDefectOp Θ := by
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc ⟪f, modelDefectOp Θ g⟫_ℂ
      = ⟪f, g⟫_ℂ - ⟪f, compressedShift Θ (((compressedShift Θ)†) g)⟫_ℂ := by
        rw [modelDefectOp, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
          inner_sub_right]
    _ = ⟪f, g⟫_ℂ - ⟪((compressedShift Θ)†) f, ((compressedShift Θ)†) g⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪f, g⟫_ℂ - ⟪compressedShift Θ (((compressedShift Θ)†) f), g⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪modelDefectOp Θ f, g⟫_ℂ := by
        rw [modelDefectOp, sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
          inner_sub_left]

/-- The model defect subspace $\mathcal{D}_\Theta = \mathrm{ran}(\mathbf{k}_0^\Theta) \subseteq
K_\Theta$. -/
def modelDefectSpace (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) : Submodule ℂ (VectorModelSpace Θ) :=
  LinearMap.range (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩).toLinearMap

/-- Every zero-kernel vector `modelSzegoKernel Θ 0 x` lies in `modelDefectSpace Θ`. -/
theorem modelSzegoKernel_zero_mem_modelDefectSpace (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (x : H) :
    modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x ∈ modelDefectSpace Θ :=
  ⟨x, rfl⟩

/-- Membership characterization for `modelDefectSpace Θ`. -/
@[simp]
theorem mem_modelDefectSpace_iff (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (u : VectorModelSpace Θ) :
    u ∈ modelDefectSpace Θ ↔
      ∃ x : H, modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x = u :=
  Iff.rfl

/-- A model vector is orthogonal to $\mathcal{D}_\Theta$ iff its value at `0` vanishes. -/
theorem mem_modelDefectSpace_orthogonal_iff (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure)
    (f : VectorModelSpace Θ) :
    f ∈ (modelDefectSpace Θ)ᗮ ↔ diskEval (f : HardySpace H) 0 = 0 := by
  rw [modelDefectSpace, Submodule.mem_orthogonal]
  constructor
  · intro h
    apply ext_inner_right ℂ
    intro x
    have h0 := h (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) ⟨x, rfl⟩
    rw [inner_modelSzegoKernel] at h0
    change ⟪x, diskEval (f : HardySpace H) 0⟫_ℂ = 0 at h0
    rw [inner_zero_left, ← inner_conj_symm, h0, map_zero]
  · rintro h0 _ ⟨x, rfl⟩
    simp only [ContinuousLinearMap.coe_coe]
    rw [inner_modelSzegoKernel]
    change ⟪x, diskEval (f : HardySpace H) 0⟫_ℂ = 0
    rw [h0, inner_zero_right]

/-- Action of `modelDefectOp Θ`: $D_\Theta f = \mathbf{k}_0^\Theta(f(0))$. -/
theorem modelDefectOp_apply {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ)
    (f : VectorModelSpace Θ) :
    modelDefectOp Θ f =
      modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ (diskEval (f : HardySpace H) 0) := by
  apply Subtype.ext
  rw [modelDefectOp, sub_apply, one_apply_eq_self, Submodule.coe_sub,
    ContinuousLinearMap.comp_apply, coe_compressedShift_apply, coe_adjoint_compressedShift hΘ]
  have hsub := congrArg ((vectorModelSubmodule Θ).starProjection)
    (one_sub_hardyShift_comp_adjoint (f : HardySpace H))
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub,
    Submodule.starProjection_eq_self_iff.mpr f.2] at hsub
  exact hsub

/-- Every value of `modelDefectOp Θ` lies in `modelDefectSpace Θ`. -/
theorem modelDefectOp_mem_modelDefectSpace {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (f : VectorModelSpace Θ) :
    modelDefectOp Θ f ∈ modelDefectSpace Θ := by
  rw [modelDefectOp_apply hΘ f]
  exact modelSzegoKernel_zero_mem_modelDefectSpace Θ _

/-- Explicit action of `modelDefectOp Θ` on $\mathbf{k}_0^\Theta x$:
$D_\Theta(\mathbf{k}_0^\Theta x) = \mathbf{k}_0^\Theta((I - \Theta(0)\Theta(0)^*) x)$. -/
theorem modelDefectOp_kernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hΘ : IsInnerSymbol Θ) (x : H) :
    modelDefectOp Θ (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) =
      modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩
        ((1 - opDiskEval Θ hΘ.mem_hardyInfty 0 ∘L (opDiskEval Θ hΘ.mem_hardyInfty 0)†) x) := by
  rw [modelDefectOp_apply hΘ, diskEval_modelSzegoKernel hΘ _ x (by norm_num)]
  simp

/-- Piecewise formula for `(compressedShift Θ)†` on vectors orthogonal to `modelDefectSpace Θ`. -/
theorem compressedShift_adjoint_orthogonal_defect {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) {f : VectorModelSpace Θ} (hf : f ∈ (modelDefectSpace Θ)ᗮ) :
    (((((compressedShift Θ)†) f : VectorModelSpace Θ) : HardySpace H) : Lp H 2 circleMeasure)
      =ᵐ[circleMeasure]
      fun t ↦ fourier (-1) t • (((f : HardySpace H) : Lp H 2 circleMeasure) t) := by
  rw [coe_adjoint_compressedShift hΘ]
  have h0 : diskEval (f : HardySpace H) 0 = 0 :=
    (mem_modelDefectSpace_orthogonal_iff Θ f).mp hf
  filter_upwards [coe_hardyBackwardShift_apply (f : HardySpace H)] with t ht
  rw [ht, h0, sub_zero]

/-- Piecewise formula for `(compressedShift Θ)†` on a kernel vector $\mathbf{k}_0^\Theta x$. -/
theorem compressedShift_adjoint_kernel_zero {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hΘ : IsInnerSymbol Θ) (x : H) :
    (((((compressedShift Θ)†) (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x) :
      VectorModelSpace Θ) : HardySpace H) : Lp H 2 circleMeasure) =ᵐ[circleMeasure]
      fun t ↦ -(fourier (-1) t •
        ((Θ t - opDiskEval Θ hΘ.mem_hardyInfty 0) (((opDiskEval Θ hΘ.mem_hardyInfty 0)†) x))) := by
  rw [coe_adjoint_compressedShift hΘ]
  let w0 : Metric.ball (0 : ℂ) 1 := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  let y : H := ((opDiskEval Θ hΘ.mem_hardyInfty 0)†) x
  have hk := coe_modelSzegoKernel hΘ w0 x
  have htoe : ((opToeplitz Θ (szegoKernel w0 y) : HardySpace H) : Lp H 2 circleMeasure) =
      opMulL2 Θ (szegoKernel w0 y : Lp H 2 circleMeasure) :=
    coe_opToeplitz_of_mem_hardyInfty hΘ.mem_hardyInfty _
  have h0 : diskEval (modelSzegoKernel Θ w0 x : HardySpace H) 0 =
      x - opDiskEval Θ hΘ.mem_hardyInfty 0 y := by
    rw [diskEval_modelSzegoKernel hΘ w0 x (by norm_num)]
    simp [w0, y]
  filter_upwards [coe_hardyBackwardShift_apply (modelSzegoKernel Θ w0 x : HardySpace H),
    coeFn_szegoKernel w0 x,
    coeFn_opMulL2 Θ (szegoKernel w0 y : Lp H 2 circleMeasure),
    coeFn_szegoKernel w0 y,
    Lp.coeFn_sub (szegoKernel w0 x : Lp H 2 circleMeasure)
      ((opToeplitz Θ (szegoKernel w0 y) : HardySpace H) : Lp H 2 circleMeasure)] with
    t hb hkx hmul hky hsub
  have hcoe : ((modelSzegoKernel Θ w0 x : HardySpace H) : Lp H 2 circleMeasure) =
      (szegoKernel w0 x : Lp H 2 circleMeasure) -
        ((opToeplitz Θ (szegoKernel w0 y) : HardySpace H) : Lp H 2 circleMeasure) := by
    rw [hk]; rfl
  have htoet : ((opToeplitz Θ (szegoKernel w0 y) : HardySpace H) : Lp H 2 circleMeasure) t =
      Θ t y := by
    rw [htoe, hmul, hky]
    simp [w0]
  rw [hb, h0, hcoe, hsub, Pi.sub_apply, hkx, htoet]
  simp only [w0, y, map_zero, zero_mul, sub_zero, inv_one, one_smul, sub_apply,
    sub_sub_sub_cancel_left]
  rw [← smul_neg, neg_sub]

private lemma norm_opDiskEval_comp_adjoint_lt_one {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) :
    ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0 ∘L
      (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)†‖ < 1 := by
  have h := hp.norm_opDiskEval_zero_lt_one
  calc ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0 ∘L
        (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)†‖
      ≤ ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0‖ *
          ‖(opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)†‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0‖ *
          ‖opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0‖ := by simp
    _ < 1 := by nlinarith [norm_nonneg (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)]

/-- For a pure inner symbol `Θ`, the bounded inverse $\Omega_\Theta \colon \mathcal{D}_\Theta
\to H$ of $x \mapsto \mathbf{k}_0^\Theta x$. -/
def modelDefectInverse (Θ : Lp (H →L[ℂ] H) ∞ circleMeasure) (hp : IsPureInner Θ) :
    modelDefectSpace Θ →L[ℂ] H :=
  let u := Units.oneSub
    (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0 ∘L
      (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)†)
    (norm_opDiskEval_comp_adjoint_lt_one hp)
  let eval0 : HardySpace H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ diskEval f 0
        map_add' := fun f g ↦ diskEval_add f g (by norm_num)
        map_smul' := fun c f ↦ diskEval_smul c f 0 }
      1 fun f ↦ by
        have h := norm_diskEval_le f (w := 0) (by norm_num)
        simpa using h
  (u⁻¹.1 : H →L[ℂ] H) ∘L eval0 ∘L (vectorModelSubmodule Θ).subtypeL ∘L
    (modelDefectSpace Θ).subtypeL

/-- Fundamental inverse property $\Omega_\Theta(\mathbf{k}_0^\Theta x) = x$ for pure inner `Θ`. -/
@[simp]
theorem modelDefectInverse_kernel {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure} (hp : IsPureInner Θ)
    (x : H) :
    modelDefectInverse Θ hp
      ⟨modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x,
        modelSzegoKernel_zero_mem_modelDefectSpace Θ x⟩ = x := by
  let u := Units.oneSub
    (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0 ∘L
      (opDiskEval Θ hp.isInnerSymbol.mem_hardyInfty 0)†)
    (norm_opDiskEval_comp_adjoint_lt_one hp)
  have h0 : diskEval (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x : HardySpace H) 0 =
      (u : H →L[ℂ] H) x := by
    rw [diskEval_modelSzegoKernel hp.isInnerSymbol _ x (by norm_num)]
    simp [u, Units.val_oneSub]
  change (u⁻¹.1 : H →L[ℂ] H)
    (diskEval (modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ x : HardySpace H) 0) = x
  rw [h0, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, u.inv_mul,
    one_apply_eq_self]

/-- Key defect inversion identity $\Omega_\Theta(D_\Theta f) = f(0)$ for pure inner `Θ`. -/
@[simp]
theorem modelDefectInverse_comp_modelDefectOp {Θ : Lp (H →L[ℂ] H) ∞ circleMeasure}
    (hp : IsPureInner Θ) (f : VectorModelSpace Θ) :
    modelDefectInverse Θ hp
        ⟨modelDefectOp Θ f, modelDefectOp_mem_modelDefectSpace hp.isInnerSymbol f⟩ =
      diskEval (f : HardySpace H) 0 := by
  have hdef : (⟨modelDefectOp Θ f, modelDefectOp_mem_modelDefectSpace hp.isInnerSymbol f⟩ :
      modelDefectSpace Θ) =
      ⟨modelSzegoKernel Θ ⟨0, Metric.mem_ball_self zero_lt_one⟩ (diskEval (f : HardySpace H) 0),
        modelSzegoKernel_zero_mem_modelDefectSpace Θ _⟩ :=
    Subtype.ext (modelDefectOp_apply hp.isInnerSymbol f)
  rw [hdef, modelDefectInverse_kernel]

end ModelSpace

end VectorHardy
