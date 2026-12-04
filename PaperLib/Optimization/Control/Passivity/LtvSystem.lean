/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Passivity.LtvRegularity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Linear Time-Varying Carathéodory Systems, Fundamental Matrices, and Passivity

Continuous-time linear time-varying (LTV) state-space systems
`h'(t) = A(t) h(t) + B(t) u(t)`, `y(t) = C(t) h(t) + D(t) u(t)` on arbitrary order-connected
time intervals `T : Set ℝ` over `𝕜` (`[RCLike 𝕜]`), under minimal local Carathéodory regularity
`A ∈ L¹_loc`, `B, C ∈ L²_loc`, `D ∈ L^∞_loc`:

1. **Regularity & Solutions**: `PaperLib.Dynamics.IsLtvRegularOn` (with the elementwise sup
   matrix norm `Matrix.Norms.Elementwise`, bridged to `PaperLib.Dynamics.matrixL2Norm` and
   entrywise $L^p_{\mathrm{loc}}$), `PaperLib.Dynamics.IsLtvSolutionOn` (closure under restriction,
   zero, addition, scaling, piecewise concatenation, local AC, and a.e. differentiability),
   `PaperLib.Dynamics.ltvOutput`, `PaperLib.Dynamics.IsLtvPassiveOn`, and
   `PaperLib.Dynamics.IsLtvStrictlyDissipativeOn`.
2. **Global Carathéodory LTV Solver (`PaperLib.Dynamics.ltvSol`)**: forward-backward global
   existence, uniqueness, linearity, and piecewise input-switching concatenation on arbitrary
   order-connected domains `T`.
3. **Fundamental Transition Matrix (`PaperLib.Dynamics.ltvTransition`) and Inverse
   (`PaperLib.Dynamics.ltvInvTransition`)**: local absolute continuity, identity at `t₀`, two-sided
   invertibility `Ψ(t) * Φ(t) = 1 = Φ(t) * Ψ(t)` via the AC product rule, nonvanishing
   determinant, homogeneous trajectory representation, and cocycle composition.
4. **Non-Vacuity & Sharpness Witnesses**: discontinuous piecewise-constant passive LTV witness on
   `[0, ∞)` with explicit exponential-clamped trajectory, non-uniqueness without an initial
   condition, and failure of `L¹_loc` regularity for `t ↦ t⁻¹ • 1`.

## Main declarations

* `PaperLib.Dynamics.IsLtvRegularOn`, `PaperLib.Dynamics.IsLtvSolutionOn`,
  `PaperLib.Dynamics.ltvOutput`, `PaperLib.Dynamics.IsLtvPassiveOn`,
  `PaperLib.Dynamics.IsLtvStrictlyDissipativeOn`.
* `PaperLib.Dynamics.ltvSol`, `PaperLib.Dynamics.ltvSol_self`,
  `PaperLib.Dynamics.isLtvSolutionOn_ltvSol`, `PaperLib.Dynamics.eqOn_ltvSol_of_isLtvSolutionOn`,
  `PaperLib.Dynamics.ltvSol_add`, `PaperLib.Dynamics.ltvSol_smul`,
  `PaperLib.Dynamics.ltvSol_piecewise_eq`.
* `PaperLib.Dynamics.ltvTransition`, `PaperLib.Dynamics.ltvInvTransition`,
  `PaperLib.Dynamics.isLocallyMatrixACOn_ltvTransition`,
  `PaperLib.Dynamics.isLocallyMatrixACOn_ltvInvTransition`,
  `PaperLib.Dynamics.ltvTransition_self`, `PaperLib.Dynamics.ltvInvTransition_self`,
  `PaperLib.Dynamics.ltvInvTransition_mul_ltvTransition`,
  `PaperLib.Dynamics.ltvTransition_mul_ltvInvTransition`,
  `PaperLib.Dynamics.ltvTransition_det_ne_zero`, `PaperLib.Dynamics.ltvTransition_mulVec`.
* `PaperLib.Dynamics.ltvWitness_discontinuous_passive`,
  `PaperLib.Dynamics.ltvWitness_nonunique_without_initial`,
  `PaperLib.Dynamics.ltvWitness_not_isLtvRegularOn_inv`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
  MatrixOrder NNReal Topology

namespace PaperLib.Dynamics

section RegularityAndBridges

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

/-- A matrix-valued map is `AEStronglyMeasurable` iff all of its entries are. -/
theorem aestronglyMeasurable_matrix_iff_apply [Finite ι] [Finite κ] {μ : Measure ℝ}
    (M : ℝ → Matrix ι κ 𝕜) :
    AEStronglyMeasurable M μ ↔ ∀ i j, AEStronglyMeasurable (fun t ↦ M t i j) μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  constructor
  · intro hM i j
    have hlip : LipschitzWith 1 (fun A : Matrix ι κ 𝕜 ↦ A i j) :=
      LipschitzWith.of_dist_le_mul fun A B ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul]
        exact (norm_le_pi_norm ((A - B) i) j).trans (norm_le_pi_norm (A - B) i)
    exact hlip.continuous.comp_aestronglyMeasurable hM
  · intro h
    have h1 : ∀ i, AEStronglyMeasurable (fun t j ↦ M t i j) μ := fun i ↦
      aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_pi_iff.mpr fun j ↦ (h i j).aemeasurable)
    have h2 : AEStronglyMeasurable (fun t i j ↦ M t i j) μ :=
      aestronglyMeasurable_iff_aemeasurable.mpr
        (aemeasurable_pi_iff.mpr fun i ↦ (h1 i).aemeasurable)
    have hlip : LipschitzWith 1 (fun (f : ι → κ → 𝕜) ↦ (f : Matrix ι κ 𝕜)) :=
      LipschitzWith.of_dist_le_mul fun f g ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦
            (norm_le_pi_norm ((f - g) i) j).trans (norm_le_pi_norm (f - g) i)
    exact hlip.continuous.comp_aestronglyMeasurable h2

section WithFintype

variable [Fintype ι] [Fintype κ]

/-- Local regularity predicate for an LTV state-space quadruple `(A, B, C, D)` on `T : Set ℝ`:
`A ∈ L¹_loc(T)`, `B ∈ L²_loc(T)`, `C ∈ L²_loc(T)`, and `D ∈ L^∞_loc(T)` with respect to the
entrywise sup matrix norm. -/
@[expose] def IsLtvRegularOn (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜) : Prop :=
  IsLocallyL1On T A ∧ IsLocallyL2On T B ∧ IsLocallyL2On T C ∧ IsLocallyLInfOn T D

/-- Definitional unfolding of `PaperLib.Dynamics.IsLtvRegularOn`. -/
theorem isLtvRegularOn_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜) :
    IsLtvRegularOn T A B C D =
      (IsLocallyL1On T A ∧ IsLocallyL2On T B ∧ IsLocallyL2On T C ∧ IsLocallyLInfOn T D) := rfl

@[grind =]
theorem isLtvRegularOn_iff {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} :
    IsLtvRegularOn T A B C D ↔
      IsLocallyL1On T A ∧ IsLocallyL2On T B ∧ IsLocallyL2On T C ∧ IsLocallyLInfOn T D := Iff.rfl

theorem IsLtvRegularOn.isLocallyL1On_A {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    (h : IsLtvRegularOn T A B C D) : IsLocallyL1On T A := h.1

theorem IsLtvRegularOn.isLocallyL2On_B {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    (h : IsLtvRegularOn T A B C D) : IsLocallyL2On T B := h.2.1

theorem IsLtvRegularOn.isLocallyL2On_C {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    (h : IsLtvRegularOn T A B C D) : IsLocallyL2On T C := h.2.2.1

theorem IsLtvRegularOn.isLocallyLInfOn_D {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    (h : IsLtvRegularOn T A B C D) : IsLocallyLInfOn T D := h.2.2.2

theorem IsLtvRegularOn.mono_set {T₁ T₂ : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    (h : IsLtvRegularOn T₂ A B C D) (hsub : T₁ ⊆ T₂) : IsLtvRegularOn T₁ A B C D :=
  ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, h.2.2.1.mono_set hsub, h.2.2.2.mono_set hsub⟩

private lemma memLp_finset_sum {α : Type*} [Fintype α] {p : ℝ≥0∞} {μ : Measure ℝ}
    (f : α → ℝ → ℝ) (hf : ∀ i, MemLp (f i) p μ) : MemLp (fun t ↦ ∑ i, f i t) p μ := by
  classical
  have hfin : ∀ s : Finset α, MemLp (fun t ↦ ∑ i ∈ s, f i t) p μ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact MemLp.zero
    | @insert i s hi ih =>
        have heq : (fun t ↦ ∑ j ∈ insert i s, f j t) = f i + fun t ↦ ∑ j ∈ s, f j t := by
          ext t; exact Finset.sum_insert hi
        rw [heq]; exact (hf i).add ih
  exact hfin Finset.univ

/-- A matrix-valued map is locally $L^p$ iff every entry is locally $L^p$. -/
theorem isLocallyLpOn_matrix_iff_apply {p : ℝ≥0∞} {T : Set ℝ}
    (M : ℝ → Matrix ι κ 𝕜) :
    IsLocallyLpOn p T M ↔ ∀ i j, IsLocallyLpOn p T (fun t ↦ M t i j) := by
  simp only [isLocallyLpOn_iff]
  constructor
  · intro h i j a b hab hsub
    have hM := h a b hab hsub
    exact hM.norm.mono' ((aestronglyMeasurable_matrix_iff_apply M).mp hM.aestronglyMeasurable i j)
      (Eventually.of_forall fun t ↦
        (norm_le_pi_norm (M t i) j).trans (norm_le_pi_norm (M t) i))
  · intro h a b hab hsub
    have hsum : MemLp (fun t ↦ ∑ i : ι, ∑ j : κ, ‖M t i j‖) p (volume.restrict (Icc a b)) :=
      memLp_finset_sum _ fun i ↦ memLp_finset_sum _ fun j ↦ (h i j a b hab hsub).norm
    refine hsum.mono' ((aestronglyMeasurable_matrix_iff_apply M).mpr fun i j ↦
        (h i j a b hab hsub).aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    have hnn : 0 ≤ ∑ i : ι, ∑ j : κ, ‖M t i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    exact (pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hnn).mpr fun j ↦
      (Finset.single_le_sum (f := fun j ↦ ‖M t i j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : κ, ‖M t i j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))

/-- The elementwise sup norm of a matrix is bounded above by `matrixL2Norm M`. -/
theorem norm_matrix_le_matrixL2Norm (M : Matrix ι κ 𝕜) : ‖M‖ ≤ matrixL2Norm M :=
  (pi_norm_le_iff_of_nonneg (matrixL2Norm_nonneg M)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (matrixL2Norm_nonneg M)).mpr fun j ↦
      norm_apply_le_matrixL2Norm M i j

/-- The Euclidean operator norm `matrixL2Norm M` is bounded by `√(|ι| |κ|) * ‖M‖`. -/
theorem matrixL2Norm_le_card_mul_norm (M : Matrix ι κ 𝕜) :
    matrixL2Norm M ≤ Real.sqrt (Fintype.card ι * Fintype.card κ) * ‖M‖ :=
  matrixL2Norm_le_card_mul_entry M (norm_nonneg M) fun i j ↦
    (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private noncomputable def toEuclideanOpCLM [DecidableEq κ] :
    Matrix ι κ 𝕜 →L[𝕜] (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap M.toEuclideanLin
      map_add' := fun M N ↦ by ext v; simp [map_add]
      map_smul' := fun c M ↦ by ext v; simp [map_smul] }
    (Real.sqrt (Fintype.card ι * Fintype.card κ))
    fun M ↦ by
      have h := matrixL2Norm_le_card_mul_norm M
      rwa [matrixL2Norm_def] at h

private lemma norm_toEuclideanOpCLM [DecidableEq κ] (M : Matrix ι κ 𝕜) :
    ‖(toEuclideanOpCLM M : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι)‖ = matrixL2Norm M := by
  change ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖ = matrixL2Norm M
  rw [matrixL2Norm_def]

/-- A matrix-valued map `M` belongs to `L^p(μ)` iff `t ↦ (M t).toEuclideanLin`
(as a `ContinuousLinearMap`) belongs to `L^p(μ)`. -/
theorem memLp_toLpLinCLM_iff [DecidableEq κ]
    {p : ℝ≥0∞} {μ : Measure ℝ} (M : ℝ → Matrix ι κ 𝕜) :
    MemLp (fun t ↦ LinearMap.toContinuousLinearMap (M t).toEuclideanLin) p μ ↔
      MemLp M p μ := by
  have hnorm : ∀ t, ‖LinearMap.toContinuousLinearMap (M t).toEuclideanLin‖ = matrixL2Norm (M t) :=
    fun t ↦ (matrixL2Norm_def (M t)).symm
  have haes : AEStronglyMeasurable
      (fun t ↦ LinearMap.toContinuousLinearMap (M t).toEuclideanLin) μ ↔
        AEStronglyMeasurable M μ := ⟨fun hL ↦ (aestronglyMeasurable_matrix_iff_apply M).mpr
    fun i j ↦ by
      have heval : (fun t ↦ M t i j) =
          fun t ↦ (LinearMap.toContinuousLinearMap (M t).toEuclideanLin)
            (EuclideanSpace.single j (1 : 𝕜)) i := by
        ext t; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]
      rw [heval]
      exact (PiLp.continuous_apply 2 (fun _ : ι ↦ 𝕜) i).comp_aestronglyMeasurable
        ((ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 ι)
          (EuclideanSpace.single j (1 : 𝕜))).continuous.comp_aestronglyMeasurable hL),
    fun hM ↦ toEuclideanOpCLM.continuous.comp_aestronglyMeasurable hM⟩
  constructor
  · intro hL
    refine hL.norm.mono' (haes.mp hL.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [hnorm t]; exact norm_matrix_le_matrixL2Norm (M t)
  · intro hM
    refine (hM.norm.const_mul (Real.sqrt (Fintype.card ι * Fintype.card κ))).mono'
      (haes.mpr hM.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [hnorm t]; exact matrixL2Norm_le_card_mul_norm (M t)

/-- Under `IsLocallyL1On T A`, the operator norm `matrixL2Norm (A t)` is integrable on every
compact subinterval `[a, b] ⊆ T`. -/
theorem IsLocallyL1On.integrableOn_matrixL2Norm {T : Set ℝ} {A : ℝ → Matrix ι κ 𝕜}
    (hA : IsLocallyL1On T A) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn (fun t ↦ matrixL2Norm (A t)) (Icc a b) := by
  have hInt := hA.integrableOn hab hsub
  have hmeas : AEStronglyMeasurable (fun t ↦ matrixL2Norm (A t)) (volume.restrict (Icc a b)) := by
    classical
    have hcont : Continuous (fun M : Matrix ι κ 𝕜 ↦ matrixL2Norm M) := by
      simp_rw [← norm_toEuclideanOpCLM]
      exact continuous_norm.comp (toEuclideanOpCLM (𝕜 := 𝕜) (ι := ι) (κ := κ)).continuous
    exact hcont.comp_aestronglyMeasurable hInt.aestronglyMeasurable
  refine (hInt.norm.const_mul (Real.sqrt (Fintype.card ι * Fintype.card κ))).mono' hmeas ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (matrixL2Norm_nonneg _)]
  exact matrixL2Norm_le_card_mul_norm (A t)

/-- If `M ∈ L¹_loc(T)` and `x` is continuous on `[a, b] ⊆ T`, then `t ↦ (M t).toEuclideanLin (x t)`
is integrable on `[a, b]`. -/
theorem IsLocallyL1On.integrableOn_toEuclideanLin_continuousOn [DecidableEq κ] {T : Set ℝ}
    {M : ℝ → Matrix ι κ 𝕜} (hM : IsLocallyL1On T M) {x : ℝ → EuclideanSpace 𝕜 κ}
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) (hx : ContinuousOn x (Icc a b)) :
    IntegrableOn (fun t ↦ (M t).toEuclideanLin (x t)) (Icc a b) := by
  have hM_int := hM.integrableOn hab hsub
  have hL_meas : AEStronglyMeasurable
      (fun t ↦ toEuclideanOpCLM (M t)) (volume.restrict (Icc a b)) :=
    toEuclideanOpCLM.continuous.comp_aestronglyMeasurable hM_int.aestronglyMeasurable
  have hx_meas : AEStronglyMeasurable x (volume.restrict (Icc a b)) :=
    hx.aestronglyMeasurable measurableSet_Icc
  have hprod_meas : AEStronglyMeasurable (fun t ↦ (M t).toEuclideanLin (x t))
      (volume.restrict (Icc a b)) := by
    change AEStronglyMeasurable
      (fun t ↦ (toEuclideanOpCLM (M t) : EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 ι) (x t))
      (volume.restrict (Icc a b))
    exact (isBoundedBilinearMap_apply (𝕜 := 𝕜)).continuous.comp_aestronglyMeasurable
      (hL_meas.prodMk hx_meas)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
  refine ((hM.integrableOn_matrixL2Norm hab hsub).mul_const (max K 0)).mono' hprod_meas ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun t ht ↦ ?_
  calc ‖(M t).toEuclideanLin (x t)‖
      ≤ matrixL2Norm (M t) * ‖x t‖ := norm_toEuclideanLin_le (M t) (x t)
    _ ≤ matrixL2Norm (M t) * max K 0 :=
        mul_le_mul_of_nonneg_left ((hK t ht).trans (le_max_left K 0)) (matrixL2Norm_nonneg _)

omit [Fintype ι] in
private lemma toEuclideanLin_bilin_continuous [DecidableEq κ] :
    Continuous (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦ p.1.toEuclideanLin p.2) := by
  have heq : (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦ p.1.toEuclideanLin p.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦ ∑ j : κ, p.1 i j * p.2 j := by
    ext p i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ 𝕜)).comp (continuous_pi fun i ↦ ?_)
  classical
  have hsum : ∀ s : Finset κ, Continuous (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦
      ∑ j ∈ s, p.1 i j * p.2 j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert j s hj ih =>
        have heq' : (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦
            ∑ k ∈ insert j s, p.1 i k * p.2 k) =
            fun p ↦ p.1 i j * p.2 j + ∑ k ∈ s, p.1 i k * p.2 k := by
          ext p; exact Finset.sum_insert hj
        rw [heq']
        have h1 : Continuous (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦ p.1 i j) :=
          (continuous_apply j).comp
            ((continuous_apply (A := fun _ : ι ↦ κ → 𝕜) i).comp continuous_fst)
        have h2 : Continuous (fun p : Matrix ι κ 𝕜 × EuclideanSpace 𝕜 κ ↦ p.2 j) :=
          (PiLp.continuous_apply 2 (fun _ : κ ↦ 𝕜) j).comp continuous_snd
        exact (h1.mul h2).add ih
  exact hsum Finset.univ

private lemma toEuclideanLin_bilin_bound [DecidableEq κ] (M : Matrix ι κ 𝕜)
    (v : EuclideanSpace 𝕜 κ) :
    ‖M.toEuclideanLin v‖ ≤
      (⟨Real.sqrt (Fintype.card ι * Fintype.card κ), Real.sqrt_nonneg _⟩ : ℝ≥0) *
        ‖M‖ * ‖v‖ := by
  calc ‖M.toEuclideanLin v‖
      ≤ matrixL2Norm M * ‖v‖ := norm_toEuclideanLin_le M v
    _ ≤ (Real.sqrt (Fintype.card ι * Fintype.card κ) * ‖M‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (matrixL2Norm_le_card_mul_norm M) (norm_nonneg v)
    _ = (⟨Real.sqrt (Fintype.card ι * Fintype.card κ), Real.sqrt_nonneg _⟩ : ℝ≥0) *
          ‖M‖ * ‖v‖ := rfl

/-- If `B ∈ L²_loc(T)` and `u ∈ L²_loc(T)`, then `t ↦ (B t).toEuclideanLin (u t)` is integrable
on every compact subinterval `[a, b] ⊆ T`. -/
theorem IsLocallyL2On.integrableOn_toEuclideanLin [DecidableEq κ] {T : Set ℝ}
    {B : ℝ → Matrix ι κ 𝕜} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hB : IsLocallyL2On T B) (hu : IsLocallyL2On T u)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn (fun t ↦ (B t).toEuclideanLin (u t)) (Icc a b) :=
  IsLocallyL2On.integrableOn_bilinear (fun M v ↦ M.toEuclideanLin v)
    ⟨Real.sqrt (Fintype.card ι * Fintype.card κ), Real.sqrt_nonneg _⟩
    toEuclideanLin_bilin_continuous toEuclideanLin_bilin_bound hB hu hab hsub

end WithFintype

end RegularityAndBridges

section SolutionsAndPassivity

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Carathéodory integral solution predicate on `T : Set ℝ` for `h'(t) = A(t) h(t) + B(t) u(t)`. -/
@[expose] def IsLtvSolutionOn (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (h : ℝ → EuclideanSpace 𝕜 ι) (u : ℝ → EuclideanSpace 𝕜 κ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
    AbsolutelyContinuousOnInterval h a b ∧
      ∀ t ∈ Icc a b,
        h t = h a + ∫ s in a..t, ((A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s))

/-- Definitional unfolding of `PaperLib.Dynamics.IsLtvSolutionOn`. -/
theorem isLtvSolutionOn_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (h : ℝ → EuclideanSpace 𝕜 ι) (u : ℝ → EuclideanSpace 𝕜 κ) :
    IsLtvSolutionOn T A B h u =
      (∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        AbsolutelyContinuousOnInterval h a b ∧
          ∀ t ∈ Icc a b,
            h t = h a + ∫ s in a..t, ((A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s))) :=
  rfl

@[grind =]
theorem isLtvSolutionOn_iff {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ} :
    IsLtvSolutionOn T A B h u ↔
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
        AbsolutelyContinuousOnInterval h a b ∧
          ∀ t ∈ Icc a b,
            h t = h a + ∫ s in a..t, ((A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s)) :=
  Iff.rfl

theorem IsLtvSolutionOn.locallyACOn {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hs : IsLtvSolutionOn T A B h u) : IsLocallyACOn T h :=
  fun a b hab hsub ↦ (hs a b hab hsub).1

theorem IsLtvSolutionOn.continuousOn {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hs : IsLtvSolutionOn T A B h u) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ContinuousOn h (Icc a b) :=
  hs.locallyACOn.continuousOn hab hsub

theorem IsLtvSolutionOn.mono_set {T₁ T₂ : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hs : IsLtvSolutionOn T₂ A B h u) (hsub : T₁ ⊆ T₂) : IsLtvSolutionOn T₁ A B h u :=
  fun a b hab h ↦ hs a b hab (h.trans hsub)

/-- Almost-everywhere differential equation on an order-connected domain `T` for any regular
LTV solution `(h, u)`. -/
theorem IsLtvSolutionOn.ae_hasDerivAt {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B) (hu : IsLocallyL2On T u)
    (hs : IsLtvSolutionOn T A B h u) :
    ∀ᵐ t ∂volume.restrict T,
      HasDerivAt h ((A t).toEuclideanLin (h t) + (B t).toEuclideanLin (u t)) t := by
  refine ae_restrict_of_forall_Icc_subset hT fun a b hab hsub ↦ ?_
  have hg_int : IntegrableOn
      (fun s ↦ (A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s)) (Icc a b) :=
    (hA.integrableOn_toEuclideanLin_continuousOn hab hsub (hs.continuousOn hab hsub)).add
      (hB.integrableOn_toEuclideanLin hu hab hsub)
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg_int).mpr (hs a b hab hsub).2).2

/-- The zero trajectory `(0, 0)` is an LTV solution on `T`. -/
theorem IsLtvSolutionOn.zero (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜) :
    IsLtvSolutionOn T A B 0 0 := fun _ _ _ _ ↦
  ⟨(LipschitzWith.const (0 : EuclideanSpace 𝕜 ι)).lipschitzOnWith.absolutelyContinuousOnInterval,
    fun _ _ ↦ by simp⟩

/-- Sum of two regular LTV solutions `(h₁, u₁)` and `(h₂, u₂)` is an LTV solution for `u₁ + u₂`. -/
theorem IsLtvSolutionOn.add {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h₁ h₂ : ℝ → EuclideanSpace 𝕜 ι} {u₁ u₂ : ℝ → EuclideanSpace 𝕜 κ}
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu₁ : IsLocallyL2On T u₁) (hu₂ : IsLocallyL2On T u₂)
    (hs₁ : IsLtvSolutionOn T A B h₁ u₁) (hs₂ : IsLtvSolutionOn T A B h₂ u₂) :
    IsLtvSolutionOn T A B (fun t ↦ h₁ t + h₂ t) (fun t ↦ u₁ t + u₂ t) := by
  intro a b hab hsub
  refine ⟨(hs₁.locallyACOn a b hab hsub).add (hs₂.locallyACOn a b hab hsub), fun t ht ↦ ?_⟩
  have hg₁ := (hA.integrableOn_toEuclideanLin_continuousOn hab hsub
    (hs₁.continuousOn hab hsub)).add (hB.integrableOn_toEuclideanLin hu₁ hab hsub)
  have hg₂ := (hA.integrableOn_toEuclideanLin_continuousOn hab hsub
    (hs₂.continuousOn hab hsub)).add (hB.integrableOn_toEuclideanLin hu₂ hab hsub)
  have hsub_t : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hi₁ : IntervalIntegrable
      (fun s ↦ (A s).toEuclideanLin (h₁ s) + (B s).toEuclideanLin (u₁ s)) volume a t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg₁).mono_set hsub_t
  have hi₂ : IntervalIntegrable
      (fun s ↦ (A s).toEuclideanLin (h₂ s) + (B s).toEuclideanLin (u₂ s)) volume a t :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg₂).mono_set hsub_t
  have hadd : (∫ s in a..t,
      ((A s).toEuclideanLin ((fun r ↦ h₁ r + h₂ r) s) +
        (B s).toEuclideanLin ((fun r ↦ u₁ r + u₂ r) s))) =
      (∫ s in a..t, ((A s).toEuclideanLin (h₁ s) + (B s).toEuclideanLin (u₁ s))) +
      (∫ s in a..t, ((A s).toEuclideanLin (h₂ s) + (B s).toEuclideanLin (u₂ s))) := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [Pi.add_apply]
    simp only [map_add]
    abel
  dsimp only
  rw [hadd, (hs₁ a b hab hsub).2 t ht, (hs₂ a b hab hsub).2 t ht]
  abel

/-- Scalar multiple `c : 𝕜` of an LTV solution `(h, u)` is an LTV solution for `c • u`. -/
theorem IsLtvSolutionOn.smul {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (c : 𝕜) (hs : IsLtvSolutionOn T A B h u) :
    IsLtvSolutionOn T A B (fun t ↦ c • h t) (fun t ↦ c • u t) := by
  intro a b hab hsub
  have hlip : LipschitzWith ‖c‖₊ (fun x : EuclideanSpace 𝕜 ι ↦ c • x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  refine ⟨hlip.comp_absolutelyContinuousOnInterval (hs.locallyACOn a b hab hsub), fun t ht ↦ ?_⟩
  have hsm : (∫ s in a..t,
      ((A s).toEuclideanLin ((fun r ↦ c • h r) s) +
        (B s).toEuclideanLin ((fun r ↦ c • u r) s))) =
      c • ∫ s in a..t, ((A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s)) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only
    simp only [map_smul, smul_add]
  dsimp only
  rw [hsm, (hs a b hab hsub).2 t ht, smul_add]

/-- Concatenating two regular LTV solutions `(h₁, u₁)` and `(h₂, u₂)` at a junction time `τ`
where `h₁ τ = h₂ τ` produces an LTV solution on `T`. -/
theorem IsLtvSolutionOn.piecewise {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h₁ h₂ : ℝ → EuclideanSpace 𝕜 ι} {u₁ u₂ : ℝ → EuclideanSpace 𝕜 κ} (τ : ℝ)
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu₁ : IsLocallyL2On T u₁) (hu₂ : IsLocallyL2On T u₂)
    (hs₁ : IsLtvSolutionOn T A B h₁ u₁) (hs₂ : IsLtvSolutionOn T A B h₂ u₂)
    (hjoin : h₁ τ = h₂ τ) :
    IsLtvSolutionOn T A B (fun t ↦ if t ≤ τ then h₁ t else h₂ t)
      (fun t ↦ if t ≤ τ then u₁ t else u₂ t) := by
  let h : ℝ → EuclideanSpace 𝕜 ι := fun t ↦ if t ≤ τ then h₁ t else h₂ t
  let u : ℝ → EuclideanSpace 𝕜 κ := fun t ↦ if t ≤ τ then u₁ t else u₂ t
  let G : ℝ → EuclideanSpace 𝕜 ι := fun s ↦ (A s).toEuclideanLin (h s) + (B s).toEuclideanLin (u s)
  have hu : IsLocallyL2On T u := hu₁.piecewise τ hu₂
  intro a b hab hsub
  have hcont_h : ContinuousOn h (Icc a b) := by
    by_cases hbτ : b ≤ τ
    · exact (hs₁.continuousOn hab hsub).congr fun s hs ↦ by simp [h, hs.2.trans hbτ]
    · push Not at hbτ
      by_cases haτ : τ < a
      · exact (hs₂.continuousOn hab hsub).congr fun s hs ↦ by
          simp [h, not_le.mpr (haτ.trans_le hs.1)]
      · push Not at haτ
        have h1 : ContinuousOn h (Icc a τ) :=
          (hs₁.continuousOn haτ ((Icc_subset_Icc_right hbτ.le).trans hsub)).congr
            fun s hs ↦ by simp [h, hs.2]
        have h2 : ContinuousOn h (Icc τ b) :=
          (hs₂.continuousOn hbτ.le ((Icc_subset_Icc_left haτ).trans hsub)).congr fun s hs ↦ by
            by_cases heqτ : s = τ
            · subst heqτ; simp [h, hjoin]
            · simp [h, not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm heqτ))]
        simpa only [Icc_union_Icc_eq_Icc haτ hbτ.le] using
          h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hg_int : IntegrableOn G (Icc a b) :=
    (hA.integrableOn_toEuclideanLin_continuousOn hab hsub hcont_h).add
      (hB.integrableOn_toEuclideanLin hu hab hsub)
  have heq : ∀ t ∈ Icc a b, h t = h a + ∫ s in a..t, G s := by
    by_cases hbτ : b ≤ τ
    · intro t ht
      rw [show h a = h₁ a by simp [h, hab.trans hbτ], show h t = h₁ t by simp [h, ht.2.trans hbτ],
        (hs₁ a b hab hsub).2 t ht]
      exact congrArg (h₁ a + ·) (intervalIntegral.integral_congr fun s hs ↦ by
        simp [G, h, u, (uIcc_of_le ht.1 ▸ hs).2.trans (ht.2.trans hbτ)])
    · push Not at hbτ
      by_cases haτ : τ < a
      · intro t ht
        rw [show h a = h₂ a by simp [h, not_le.mpr haτ],
          show h t = h₂ t by simp [h, not_le.mpr (haτ.trans_le ht.1)],
          (hs₂ a b hab hsub).2 t ht]
        exact congrArg (h₂ a + ·) (intervalIntegral.integral_congr fun s hs ↦ by
          simp [G, h, u, not_le.mpr (haτ.trans_le (uIcc_of_le ht.1 ▸ hs).1)])
      · push Not at haτ
        have hsub₁ : Icc a τ ⊆ T := (Icc_subset_Icc_right hbτ.le).trans hsub
        have hsub₂ : Icc τ b ⊆ T := (Icc_subset_Icc_left haτ).trans hsub
        intro t ht
        by_cases htτ : t ≤ τ
        · rw [show h a = h₁ a by simp [h, haτ], show h t = h₁ t by simp [h, htτ],
            (hs₁ a τ haτ hsub₁).2 t ⟨ht.1, htτ⟩]
          exact congrArg (h₁ a + ·) (intervalIntegral.integral_congr fun s hs ↦ by
            simp [G, h, u, (uIcc_of_le ht.1 ▸ hs).2.trans htτ])
        · push Not at htτ
          have h₁τ : h₁ τ = h₁ a + ∫ s in a..τ, G s := by
            rw [(hs₁ a τ haτ hsub₁).2 τ (right_mem_Icc.mpr haτ)]
            exact congrArg (h₁ a + ·) (intervalIntegral.integral_congr fun s hs ↦ by
              simp [G, h, u, (uIcc_of_le haτ ▸ hs).2])
          have h₂t : h₂ t = h₂ τ + ∫ s in τ..t, G s := by
            rw [(hs₂ τ t htτ.le ((Icc_subset_Icc_right ht.2).trans hsub₂)).2 t
              (right_mem_Icc.mpr htτ.le)]
            refine congrArg (h₂ τ + ·) (intervalIntegral.integral_congr_ae ?_)
            exact Eventually.of_forall fun s hs ↦ by
              rw [uIoc_of_le htτ.le] at hs; simp [G, h, u, not_le.mpr hs.1]
          have hi : IntervalIntegrable G volume a b :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int
          have hi₁ : IntervalIntegrable G volume a τ := hi.mono_set
            (by rw [uIcc_of_le hab, uIcc_of_le haτ]; exact Icc_subset_Icc_right hbτ.le)
          have hi₂ : IntervalIntegrable G volume τ t := hi.mono_set
            (by rw [uIcc_of_le hab, uIcc_of_le htτ.le]; exact Icc_subset_Icc haτ ht.2)
          rw [show h a = h₁ a by simp [h, haτ], show h t = h₂ t by simp [h, not_le.mpr htτ],
            h₂t, ← hjoin, h₁τ, add_assoc, intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg_int).mpr heq).1, heq⟩

/-- State-space LTV output `y(t) = C(t) h(t) + D(t) u(t)`. -/
@[expose] def ltvOutput (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (h : ℝ → EuclideanSpace 𝕜 ι) (u : ℝ → EuclideanSpace 𝕜 κ) (t : ℝ) : EuclideanSpace 𝕜 κ :=
  (C t).toEuclideanLin (h t) + (D t).toEuclideanLin (u t)

/-- Definitional unfolding of `PaperLib.Dynamics.ltvOutput`. -/
theorem ltvOutput_def (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (h : ℝ → EuclideanSpace 𝕜 ι) (u : ℝ → EuclideanSpace 𝕜 κ) :
    ltvOutput C D h u = fun t ↦ (C t).toEuclideanLin (h t) + (D t).toEuclideanLin (u t) := rfl

@[simp, grind =]
theorem ltvOutput_apply (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (h : ℝ → EuclideanSpace 𝕜 ι) (u : ℝ → EuclideanSpace 𝕜 κ) (t : ℝ) :
    ltvOutput C D h u t = (C t).toEuclideanLin (h t) + (D t).toEuclideanLin (u t) := rfl

/-- When `h` is continuous on compact subintervals of `T`, `C ∈ L²_loc(T)`, `D ∈ L^∞_loc(T)`,
and `u ∈ L²_loc(T)`, the output `ltvOutput C D h u` belongs to `L²_loc(T)`. -/
theorem isLocallyL2On_ltvOutput {T : Set ℝ} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hC : IsLocallyL2On T C) (hD : IsLocallyLInfOn T D)
    (hh : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ContinuousOn h (Icc a b))
    (hu : IsLocallyL2On T u) :
    IsLocallyL2On T (ltvOutput C D h u) := by
  have hh_linf : IsLocallyLInfOn T h := fun a b hab hsub ↦ by
    have hcont := hh a b hab hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) (max M 0)
      (by rw [ae_restrict_iff' measurableSet_Icc]
          exact Eventually.of_forall fun t ht ↦ (hM t ht).trans (le_max_left M 0))
  have hCont_swap : Continuous (uncurry fun (v : EuclideanSpace 𝕜 ι) (M : Matrix κ ι 𝕜) ↦
      M.toEuclideanLin v) := by
    change Continuous (fun p : EuclideanSpace 𝕜 ι × Matrix κ ι 𝕜 ↦
      (toEuclideanOpCLM (𝕜 := 𝕜) (ι := κ) (κ := ι) p.2) p.1)
    exact (isBoundedBilinearMap_apply (𝕜 := 𝕜)).continuous.comp
      (((toEuclideanOpCLM (𝕜 := 𝕜) (ι := κ) (κ := ι)).continuous.comp continuous_snd).prodMk
        continuous_fst)
  have hCh : IsLocallyL2On T (fun t ↦ (C t).toEuclideanLin (h t)) :=
    IsLocallyL2On.bilinear_of_lInf (fun v M ↦ M.toEuclideanLin v)
      ⟨Real.sqrt (Fintype.card κ * Fintype.card ι), Real.sqrt_nonneg _⟩
      hCont_swap
      (fun v M ↦ by
        calc ‖M.toEuclideanLin v‖
            ≤ matrixL2Norm M * ‖v‖ := norm_toEuclideanLin_le M v
          _ ≤ (Real.sqrt (Fintype.card κ * Fintype.card ι) * ‖M‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (matrixL2Norm_le_card_mul_norm M) (norm_nonneg v)
          _ = (⟨Real.sqrt (Fintype.card κ * Fintype.card ι), Real.sqrt_nonneg _⟩ : ℝ≥0) *
                ‖v‖ * ‖M‖ := by ring)
      hh_linf hC
  have hDu : IsLocallyL2On T (fun t ↦ (D t).toEuclideanLin (u t)) :=
    IsLocallyL2On.bilinear_of_lInf (fun M v ↦ M.toEuclideanLin v)
      ⟨Real.sqrt (Fintype.card κ * Fintype.card κ), Real.sqrt_nonneg _⟩
      toEuclideanLin_bilin_continuous toEuclideanLin_bilin_bound hD hu
  simpa only [ltvOutput_def] using hCh.add hDu

/-- The supply-rate integrand `t ↦ RCLike.re ⟪u t, ltvOutput C D h u t⟫_𝕜` is integrable on every
compact subinterval `[a, b] ⊆ T`. -/
theorem integrableOn_inner_ltvOutput {T : Set ℝ} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hC : IsLocallyL2On T C) (hD : IsLocallyLInfOn T D)
    (hh : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ContinuousOn h (Icc a b))
    (hu : IsLocallyL2On T u) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    IntegrableOn (fun t ↦ RCLike.re ⟪u t, ltvOutput C D h u t⟫_𝕜) (Icc a b) :=
  IsLocallyL2On.integrableOn_bilinear (fun x y ↦ RCLike.re ⟪x, y⟫_𝕜) 1
    (RCLike.continuous_re.comp continuous_inner)
    (fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs]
      exact (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm x y))
    hu (isLocallyL2On_ltvOutput hC hD hh hu) hab hsub

/-- Passivity of an LTV system `(A, B, C, D)` on `T` with respect to a storage function `V`. -/
@[expose] def IsLtvPassiveOn (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜) (V : ℝ → EuclideanSpace 𝕜 ι → ℝ) : Prop :=
  (∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
    ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
      ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
        V t₁ (h t₁) - V t₀ (h t₀) ≤ ∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜

/-- Definitional unfolding of `PaperLib.Dynamics.IsLtvPassiveOn`. -/
theorem isLtvPassiveOn_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜) (V : ℝ → EuclideanSpace 𝕜 ι → ℝ) :
    IsLtvPassiveOn T A B C D V =
      ((∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
        ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
          ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
            V t₁ (h t₁) - V t₀ (h t₀) ≤ ∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) :=
  rfl

@[grind =]
theorem isLtvPassiveOn_iff {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ} :
    IsLtvPassiveOn T A B C D V ↔
      (∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
        ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
          ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
            V t₁ (h t₁) - V t₀ (h t₀) ≤ ∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜 :=
  Iff.rfl

/-- Strict state dissipativity of an LTV system `(A, B, C, D)` with index `β` and storage `V`. -/
@[expose] def IsLtvStrictlyDissipativeOn (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜) (β : ℝ)
    (V : ℝ → EuclideanSpace 𝕜 ι → ℝ) : Prop :=
  (∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
    ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
      ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
        V t₁ (h t₁) - V t₀ (h t₀) ≤
          (∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) - β * ∫ τ in t₀..t₁, ‖h τ‖ ^ 2

/-- Definitional unfolding of `PaperLib.Dynamics.IsLtvStrictlyDissipativeOn`. -/
theorem isLtvStrictlyDissipativeOn_def (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (B : ℝ → Matrix ι κ 𝕜) (C : ℝ → Matrix κ ι 𝕜) (D : ℝ → Matrix κ κ 𝕜)
    (β : ℝ) (V : ℝ → EuclideanSpace 𝕜 ι → ℝ) :
    IsLtvStrictlyDissipativeOn T A B C D β V =
      ((∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
        ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
          ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
            V t₁ (h t₁) - V t₀ (h t₀) ≤
              (∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) -
                β * ∫ τ in t₀..t₁, ‖h τ‖ ^ 2) :=
  rfl

@[grind =]
theorem isLtvStrictlyDissipativeOn_iff {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    {β : ℝ} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ} :
    IsLtvStrictlyDissipativeOn T A B C D β V ↔
      (∀ t ∈ T, ∀ h, 0 ≤ V t h) ∧
        ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → Icc t₀ t₁ ⊆ T →
          ∀ h u, IsLocallyL2On T u → IsLtvSolutionOn T A B h u →
            V t₁ (h t₁) - V t₀ (h t₀) ≤
              (∫ τ in t₀..t₁, RCLike.re ⟪u τ, ltvOutput C D h u τ⟫_𝕜) -
                β * ∫ τ in t₀..t₁, ‖h τ‖ ^ 2 :=
  Iff.rfl

/-- Strict state dissipativity with `0 ≤ β` implies passivity. -/
theorem IsLtvStrictlyDissipativeOn.isLtvPassiveOn {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {C : ℝ → Matrix κ ι 𝕜} {D : ℝ → Matrix κ κ 𝕜}
    {β : ℝ} {V : ℝ → EuclideanSpace 𝕜 ι → ℝ}
    (hβ : 0 ≤ β) (hs : IsLtvStrictlyDissipativeOn T A B C D β V) :
    IsLtvPassiveOn T A B C D V := by
  refine ⟨hs.1, fun t₀ t₁ hle hsub h u hu hsol ↦ ?_⟩
  have h1 := hs.2 t₀ t₁ hle hsub h u hu hsol
  have hnn : 0 ≤ β * ∫ τ in t₀..t₁, ‖h τ‖ ^ 2 :=
    mul_nonneg hβ (intervalIntegral.integral_nonneg hle fun τ _ ↦ sq_nonneg _)
  linarith

end SolutionsAndPassivity

section GlobalCaratheodory

private noncomputable def globalCaratheodorySol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : Set ℝ) (F : ℝ → E → E) (k : ℝ → ℝ)
    (t₀ : ℝ) (x₀ : E) (t : ℝ) : E := by
  classical
  exact if t₀ ≤ t then
    if h : Icc t₀ t ⊆ T ∧ ODE.IsCaratheodoryLipschitzOn F t₀ t k then h.2.forwardSol x₀ t else x₀
  else
    if h : Icc t t₀ ⊆ T ∧ ODE.IsCaratheodoryLipschitzOn F t t₀ k then h.2.backwardSol x₀ t else x₀

private lemma globalCaratheodorySol_self {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : Set ℝ) (F : ℝ → E → E) (k : ℝ → ℝ)
    (t₀ : ℝ) (x₀ : E) :
    globalCaratheodorySol T F k t₀ x₀ t₀ = x₀ := by
  classical
  simp only [globalCaratheodorySol, le_refl, ↓reduceIte]
  split_ifs with h
  · exact h.2.forwardSol_initial x₀
  · rfl

private lemma globalCaratheodorySol_eq_forwardSol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} {F : ℝ → E → E} {k : ℝ → ℝ}
    {t₀ M : ℝ} (hM_le : t₀ ≤ M) (hM_sub : Icc t₀ M ⊆ T)
    (hF : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ODE.IsCaratheodoryLipschitzOn F a b k)
    (x₀ : E) :
    EqOn (globalCaratheodorySol T F k t₀ x₀) ((hF t₀ M hM_le hM_sub).forwardSol x₀) (Icc t₀ M) := by
  classical
  intro t ht
  have hfM := hF t₀ M hM_le hM_sub
  have ht_sub : Icc t₀ t ⊆ T := (Icc_subset_Icc_right ht.2).trans hM_sub
  have hft := hF t₀ t ht.1 ht_sub
  have heq : globalCaratheodorySol T F k t₀ x₀ t = hft.forwardSol x₀ t := by
    simp only [globalCaratheodorySol, ht.1, ↓reduceIte]
    exact dite_eq_left ⟨ht_sub, hft⟩
  rw [heq]
  have huniq : EqOn (hfM.forwardSol x₀) (hft.forwardSol x₀) (Icc t₀ t) :=
    hft.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((hfM.continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right ht.2))
      (fun r hr ↦ hfM.forwardSol_eq_add_intervalIntegral x₀ r (Icc_subset_Icc_right ht.2 hr))
  exact (huniq (right_mem_Icc.mpr ht.1)).symm

private lemma globalCaratheodorySol_eq_backwardSol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} {F : ℝ → E → E} {k : ℝ → ℝ}
    {m t₀ : ℝ} (hm_le : m ≤ t₀) (hm_sub : Icc m t₀ ⊆ T)
    (hF : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ODE.IsCaratheodoryLipschitzOn F a b k)
    (x₀ : E) :
    EqOn (globalCaratheodorySol T F k t₀ x₀)
      ((hF m t₀ hm_le hm_sub).backwardSol x₀) (Icc m t₀) := by
  classical
  intro t ht
  rcases ht.2.eq_or_lt with h_eq | hlt
  · rw [h_eq, globalCaratheodorySol_self, (hF m t₀ hm_le hm_sub).backwardSol_terminal]
  · have hfm := hF m t₀ hm_le hm_sub
    have ht_sub : Icc t t₀ ⊆ T := (Icc_subset_Icc_left ht.1).trans hm_sub
    have hft := hF t t₀ hlt.le ht_sub
    have heq : globalCaratheodorySol T F k t₀ x₀ t = hft.backwardSol x₀ t := by
      simp only [globalCaratheodorySol, not_le.mpr hlt, ↓reduceIte]
      exact dite_eq_left ⟨ht_sub, hft⟩
    rw [heq]
    have huniq : EqOn (hfm.backwardSol x₀) (hft.backwardSol x₀) (Icc t t₀) :=
      hft.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((hfm.continuousOn_backwardSol x₀).mono (Icc_subset_Icc_left ht.1))
        (fun r hr ↦ hfm.backwardSol_eq_sub_intervalIntegral x₀ r (Icc_subset_Icc_left ht.1 hr))
    exact (huniq (left_mem_Icc.mpr hlt.le)).symm

private lemma globalCaratheodorySol_ac_and_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} (hT : T.OrdConnected)
    {F : ℝ → E → E} {k : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hF : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ODE.IsCaratheodoryLipschitzOn F a b k)
    (x₀ : E) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    AbsolutelyContinuousOnInterval (globalCaratheodorySol T F k t₀ x₀) a b ∧
      ∀ t ∈ Icc a b, globalCaratheodorySol T F k t₀ x₀ t =
        globalCaratheodorySol T F k t₀ x₀ a +
          ∫ s in a..t, F s (globalCaratheodorySol T F k t₀ x₀ s) := by
  let x := globalCaratheodorySol T F k t₀ x₀
  let m := min a t₀
  let M := max b t₀
  have hm_le : m ≤ t₀ := min_le_right a t₀
  have hM_le : t₀ ≤ M := le_max_right b t₀
  have hm_mem : m ∈ T := by
    rcases le_total a t₀ with h | h <;> [simpa [m, h] using hsub (left_mem_Icc.mpr hab);
      simpa [m, h] using ht₀]
  have hM_mem : M ∈ T := by
    rcases le_total b t₀ with h | h <;> [simpa [M, h] using ht₀;
      simpa [M, h] using hsub (right_mem_Icc.mpr hab)]
  have hmM_le : m ≤ M := hm_le.trans hM_le
  have hmM_sub : Icc m M ⊆ T := by
    simpa only [uIcc_of_le hmM_le] using hT.uIcc_subset hm_mem hM_mem
  have hm_sub : Icc m t₀ ⊆ T := (Icc_subset_Icc_right hM_le).trans hmM_sub
  have hM_sub : Icc t₀ M ⊆ T := (Icc_subset_Icc_left hm_le).trans hmM_sub
  have hfm := hF m t₀ hm_le hm_sub
  have hfM := hF t₀ M hM_le hM_sub
  have hleft := globalCaratheodorySol_eq_backwardSol hm_le hm_sub hF x₀
  have hright := globalCaratheodorySol_eq_forwardSol hM_le hM_sub hF x₀
  have hF_int_mM : IntegrableOn (fun s ↦ F s (x s)) (Icc m M) := by
    rw [← Icc_union_Icc_eq_Icc hm_le hM_le]
    exact (hfm.integrableOn_comp ((hfm.continuousOn_backwardSol x₀).congr fun _ h ↦ hleft h)).union
      (hfM.integrableOn_comp ((hfM.continuousOn_forwardSol x₀).congr fun _ h ↦ hright h))
  have hF_int_ab : IntegrableOn (fun s ↦ F s (x s)) (Icc a b) :=
    hF_int_mM.mono_set (Icc_subset_Icc (min_le_left a t₀) (le_max_left b t₀))
  have hx_from_t₀ : ∀ t ∈ Icc m M, x t = x₀ + ∫ s in t₀..t, F s (x s) := fun t ht ↦ by
    dsimp only [x]
    rcases le_total t₀ t with ht_ge | ht_le
    · have h_sub : uIcc t₀ t ⊆ Icc t₀ M := (uIcc_of_le ht_ge).symm ▸ Icc_subset_Icc_right ht.2
      rw [hright ⟨ht_ge, ht.2⟩, hfM.forwardSol_eq_add_intervalIntegral x₀ t ⟨ht_ge, ht.2⟩]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by rw [hright (h_sub hs)]
    · have h_sub : uIcc t₀ t ⊆ Icc m t₀ :=
        uIcc_comm t₀ t ▸ (uIcc_of_le ht_le).symm ▸ Icc_subset_Icc_left ht.1
      rw [hleft ⟨ht.1, ht_le⟩, hfm.backwardSol_eq_sub_intervalIntegral x₀ t ⟨ht.1, ht_le⟩,
        sub_eq_add_neg, ← intervalIntegral.integral_symm t t₀]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by rw [hleft (h_sub hs)]
  have heq_ab : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, F s (x s) := fun t ht ↦ by
    have hhi : IntervalIntegrable (fun s ↦ F s (x s)) volume m M :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hmM_le).mpr hF_int_mM
    have ha_i : IntervalIntegrable (fun s ↦ F s (x s)) volume t₀ a := hhi.mono_set
      (uIcc_of_le hmM_le ▸ uIcc_subset_Icc ⟨hm_le, hM_le⟩
        ⟨min_le_left a t₀, hab.trans (le_max_left b t₀)⟩)
    have ht_i : IntervalIntegrable (fun s ↦ F s (x s)) volume t₀ t := hhi.mono_set
      (uIcc_of_le hmM_le ▸ uIcc_subset_Icc ⟨hm_le, hM_le⟩
        ⟨(min_le_left a t₀).trans ht.1, ht.2.trans (le_max_left b t₀)⟩)
    rw [hx_from_t₀ t ⟨(min_le_left a t₀).trans ht.1, ht.2.trans (le_max_left b t₀)⟩,
      hx_from_t₀ a ⟨min_le_left a t₀, hab.trans (le_max_left b t₀)⟩,
      ← intervalIntegral.integral_interval_sub_left ht_i ha_i]
    abel
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hF_int_ab).mpr heq_ab).1, heq_ab⟩

private lemma eqOn_globalCaratheodorySol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : Set ℝ} (hT : T.OrdConnected)
    {F : ℝ → E → E} {k : ℝ → ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hF : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T → ODE.IsCaratheodoryLipschitzOn F a b k)
    {y : ℝ → E}
    (hy : ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
      ContinuousOn y (Icc a b) ∧ ∀ t ∈ Icc a b, y t = y a + ∫ s in a..t, F s (y s)) :
    EqOn y (globalCaratheodorySol T F k t₀ (y t₀)) T := by
  intro t ht
  rcases le_total t₀ t with hle | hle
  · have hsub : Icc t₀ t ⊆ T := by simpa only [uIcc_of_le hle] using hT.uIcc_subset ht₀ ht
    have hft := hF t₀ t hle hsub
    have huniq := hft.eqOn_forwardSol_of_eq_add_intervalIntegral (hy t₀ t hle hsub).1
      (hy t₀ t hle hsub).2
    have hfwd := globalCaratheodorySol_eq_forwardSol hle hsub hF (y t₀)
    exact (huniq (right_mem_Icc.mpr hle)).trans (hfwd (right_mem_Icc.mpr hle)).symm
  · have hsub : Icc t t₀ ⊆ T := by simpa only [uIcc_of_le hle] using hT.uIcc_subset ht ht₀
    have hft := hF t t₀ hle hsub
    have hy_cont := (hy t t₀ hle hsub).1
    have hy_eq := (hy t t₀ hle hsub).2
    have hi : IntervalIntegrable (fun s ↦ F s (y s)) volume t t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hft.integrableOn_comp hy_cont)
    have hy_back : ∀ r ∈ Icc t t₀, y r = y t₀ - ∫ s in r..t₀, F s (y s) := fun r hr ↦ by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le hle])))
        (hi.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le hle])))
      rw [hy_eq t₀ (right_mem_Icc.mpr hle), hy_eq r hr, ← hsplit]
      abel
    have huniq := hft.eqOn_backwardSol_of_eq_sub_intervalIntegral hy_cont hy_back
    have hback := globalCaratheodorySol_eq_backwardSol hle hsub hF (y t₀)
    exact (huniq (left_mem_Icc.mpr hle)).trans (hback (left_mem_Icc.mpr hle)).symm

end GlobalCaratheodory

section LtvSolver

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

private lemma isCaratheodoryLipschitzOn_ltv [DecidableEq ι] [DecidableEq κ] {T : Set ℝ}
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {u : ℝ → EuclideanSpace 𝕜 κ}
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B) (hu : IsLocallyL2On T u)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s x ↦ (A s).toEuclideanLin x + (B s).toEuclideanLin (u s))
      a b (fun s ↦ matrixL2Norm (A s)) := by
  have hA_int := hA.integrableOn hab hsub
  have hBu_int := hB.integrableOn_toEuclideanLin hu hab hsub
  have hA_op : AEStronglyMeasurable (fun s ↦ toEuclideanOpCLM (A s))
      (volume.restrict (Icc a b)) :=
    toEuclideanOpCLM.continuous.comp_aestronglyMeasurable hA_int.aestronglyMeasurable
  refine ⟨hab, hA.integrableOn_matrixL2Norm hab hsub,
    Eventually.of_forall fun _ ↦ matrixL2Norm_nonneg _, fun x ↦ ?_, ?_,
    Eventually.of_forall fun s x y ↦ ?_⟩
  · exact ((ContinuousLinearMap.apply 𝕜 (EuclideanSpace 𝕜 ι) x).continuous.comp_aestronglyMeasurable
      hA_op).add hBu_int.aestronglyMeasurable
  · simpa only [map_zero, zero_add] using hBu_int
  · rw [add_sub_add_right_eq_sub, ← map_sub]
    exact norm_toEuclideanLin_le (A s) (x - y)

/-- Global Carathéodory LTV solution operator on `T : Set ℝ` solving
`h'(t) = A(t) h(t) + B(t) u(t)` with initial condition `h(t₀) = h₀`, glued forward for `t₀ ≤ t`
and backward for `t < t₀`. -/
noncomputable def ltvSol (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (u : ℝ → EuclideanSpace 𝕜 κ) (t₀ : ℝ) (h₀ : EuclideanSpace 𝕜 ι) (t : ℝ) :
    EuclideanSpace 𝕜 ι :=
  let _ := Classical.decEq ι
  let _ := Classical.decEq κ
  globalCaratheodorySol T (fun s x ↦ (A s).toEuclideanLin x + (B s).toEuclideanLin (u s))
    (fun s ↦ matrixL2Norm (A s)) t₀ h₀ t

@[simp, grind =]
theorem ltvSol_self (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜)
    (u : ℝ → EuclideanSpace 𝕜 κ) (t₀ : ℝ) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvSol T A B u t₀ h₀ t₀ = h₀ := by
  classical exact globalCaratheodorySol_self T _ _ t₀ h₀

private lemma ltvSol_eq_global [DecidableEq ι] [DecidableEq κ] (T : Set ℝ)
    (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜) (u : ℝ → EuclideanSpace 𝕜 κ)
    (t₀ : ℝ) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvSol T A B u t₀ h₀ =
      globalCaratheodorySol T (fun s x ↦ (A s).toEuclideanLin x + (B s).toEuclideanLin (u s))
        (fun s ↦ matrixL2Norm (A s)) t₀ h₀ := by
  unfold ltvSol; congr!

/-- On an order-connected domain `T` containing `t₀`, `ltvSol` is an `IsLtvSolutionOn` whenever
`A ∈ L¹_loc(T)`, `B ∈ L²_loc(T)`, and `u ∈ L²_loc(T)`. -/
theorem isLtvSolutionOn_ltvSol [DecidableEq ι] [DecidableEq κ] {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜} {u : ℝ → EuclideanSpace 𝕜 κ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu : IsLocallyL2On T u) (h₀ : EuclideanSpace 𝕜 ι) :
    IsLtvSolutionOn T A B (ltvSol T A B u t₀ h₀) u := by
  rw [ltvSol_eq_global]
  exact fun a b hab hsub ↦ globalCaratheodorySol_ac_and_integral hT ht₀
    (fun c d hcd hcd_sub ↦ isCaratheodoryLipschitzOn_ltv hA hB hu hcd hcd_sub) h₀ hab hsub

/-- Global uniqueness: any `IsLtvSolutionOn T A B h u` agrees on `T` with
`ltvSol T A B u t₀ (h t₀)`. -/
theorem eqOn_ltvSol_of_isLtvSolutionOn [DecidableEq ι] [DecidableEq κ] {T : Set ℝ}
    (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} {B : ℝ → Matrix ι κ 𝕜}
    {h : ℝ → EuclideanSpace 𝕜 ι} {u : ℝ → EuclideanSpace 𝕜 κ}
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu : IsLocallyL2On T u) (hsol : IsLtvSolutionOn T A B h u) :
    EqOn h (ltvSol T A B u t₀ (h t₀)) T := by
  rw [ltvSol_eq_global]
  exact eqOn_globalCaratheodorySol hT ht₀
    (fun c d hcd hcd_sub ↦ isCaratheodoryLipschitzOn_ltv hA hB hu hcd hcd_sub)
    (fun a b hab hsub ↦ ⟨hsol.continuousOn hab hsub, (hsol a b hab hsub).2⟩)

/-- Superposition (additivity in initial state and control input) for `ltvSol` on `T`. -/
theorem ltvSol_add {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {u₁ u₂ : ℝ → EuclideanSpace 𝕜 κ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu₁ : IsLocallyL2On T u₁) (hu₂ : IsLocallyL2On T u₂) (h₁ h₂ : EuclideanSpace 𝕜 ι) :
    EqOn (ltvSol T A B (fun t ↦ u₁ t + u₂ t) t₀ (h₁ + h₂))
      (fun t ↦ ltvSol T A B u₁ t₀ h₁ t + ltvSol T A B u₂ t₀ h₂ t) T := by
  classical
  have hs := (isLtvSolutionOn_ltvSol hT ht₀ hA hB hu₁ h₁).add hA hB hu₁ hu₂
    (isLtvSolutionOn_ltvSol hT ht₀ hA hB hu₂ h₂)
  have huniq := eqOn_ltvSol_of_isLtvSolutionOn hT ht₀ hA hB (hu₁.add hu₂) hs
  intro t ht
  have hinit : ltvSol T A B u₁ t₀ h₁ t₀ + ltvSol T A B u₂ t₀ h₂ t₀ = h₁ + h₂ := by simp
  rw [← hinit]
  exact (huniq ht).symm

/-- Homogeneity (scaling in initial state and control input) for `ltvSol` on `T`. -/
theorem ltvSol_smul {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {u : ℝ → EuclideanSpace 𝕜 κ} {t₀ : ℝ} (ht₀ : t₀ ∈ T)
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B) (hu : IsLocallyL2On T u)
    (c : 𝕜) (h₀ : EuclideanSpace 𝕜 ι) :
    EqOn (ltvSol T A B (fun t ↦ c • u t) t₀ (c • h₀))
      (fun t ↦ c • ltvSol T A B u t₀ h₀ t) T := by
  classical
  have hs := (isLtvSolutionOn_ltvSol hT ht₀ hA hB hu h₀).smul c
  have huniq := eqOn_ltvSol_of_isLtvSolutionOn hT ht₀ hA hB (hu.smul c) hs
  intro t ht
  have hinit : c • ltvSol T A B u t₀ h₀ t₀ = c • h₀ := by simp
  rw [← hinit]
  exact (huniq ht).symm

/-- Switching the control input from `u₁` to `u₂` at time `τ ∈ T` with `t₀ ≤ τ` agrees with
the `u₁`-trajectory on `T ∩ Iic τ` and restarts as the `u₂`-trajectory from `(τ, h₁ τ)` on
`T ∩ Ici τ`. -/
theorem ltvSol_piecewise_eq {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜}
    {B : ℝ → Matrix ι κ 𝕜} {u₁ u₂ : ℝ → EuclideanSpace 𝕜 κ} {t₀ τ : ℝ}
    (ht₀ : t₀ ∈ T) (hτ : τ ∈ T) (ht₀τ : t₀ ≤ τ)
    (hA : IsLocallyL1On T A) (hB : IsLocallyL2On T B)
    (hu₁ : IsLocallyL2On T u₁) (hu₂ : IsLocallyL2On T u₂) (h₀ : EuclideanSpace 𝕜 ι) :
    EqOn (ltvSol T A B (fun t ↦ if t ≤ τ then u₁ t else u₂ t) t₀ h₀)
        (ltvSol T A B u₁ t₀ h₀) (T ∩ Iic τ) ∧
      EqOn (ltvSol T A B (fun t ↦ if t ≤ τ then u₁ t else u₂ t) t₀ h₀)
        (ltvSol T A B u₂ τ (ltvSol T A B u₁ t₀ h₀ τ)) (T ∩ Ici τ) := by
  classical
  let x₁ := ltvSol T A B u₁ t₀ h₀
  let x₂ := ltvSol T A B u₂ τ (x₁ τ)
  have hs₁ := isLtvSolutionOn_ltvSol hT ht₀ hA hB hu₁ h₀
  have hs₂ := isLtvSolutionOn_ltvSol hT hτ hA hB hu₂ (x₁ τ)
  have hs := hs₁.piecewise τ hA hB hu₁ hu₂ hs₂ (by simp [x₁])
  have huniq := eqOn_ltvSol_of_isLtvSolutionOn hT ht₀ hA hB (hu₁.piecewise τ hu₂) hs
  have hx0 : (if t₀ ≤ τ then x₁ t₀ else x₂ t₀) = h₀ := by simp [ht₀τ, x₁]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h_eq := (huniq ht.1).symm
    rw [hx0] at h_eq
    simpa only [x₁, show t ≤ τ from ht.2, ↓reduceIte] using h_eq
  · have h_eq := (huniq ht.1).symm
    rw [hx0] at h_eq
    rcases (ht.2 : τ ≤ t).eq_or_lt with rfl | hlt
    · simpa [x₂] using h_eq
    · simpa [not_le.mpr hlt, x₂] using h_eq

end LtvSolver

section TransitionMatrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private noncomputable def ltvHomSol (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (t₀ : ℝ)
    (h₀ : EuclideanSpace 𝕜 ι) (t : ℝ) : EuclideanSpace 𝕜 ι :=
  ltvSol (κ := Empty) T A 0 0 t₀ h₀ t

/-- Fundamental state-transition matrix `Φ(t₀, t)` of `h'(t) = A(t) h(t)`, whose `j`-th column is
the trajectory starting from the `j`-th standard basis vector at `t₀`. -/
noncomputable def ltvTransition (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (t₀ t : ℝ) : Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ (ltvHomSol T A t₀ (EuclideanSpace.single j (1 : 𝕜)) t) i

private lemma isCaratheodoryLipschitzOn_invTransition {T : Set ℝ} {A : ℝ → Matrix ι ι 𝕜}
    (hA : IsLocallyL1On T A) {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ODE.IsCaratheodoryLipschitzOn
      (fun s (X : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) ↦
        -(X.comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))))
      a b (fun s ↦ matrixL2Norm (A s)) := by
  have hA_int := hA.integrableOn hab hsub
  have hA_clm : AEStronglyMeasurable
      (fun s ↦ (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))
      (volume.restrict (Icc a b)) :=
    (Matrix.continuous_toEuclideanCLM (𝕜 := 𝕜) (ι := ι)).comp_aestronglyMeasurable
      hA_int.aestronglyMeasurable
  refine ⟨hab, hA.integrableOn_matrixL2Norm hab hsub,
    Eventually.of_forall fun _ ↦ matrixL2Norm_nonneg _, fun X ↦ ?_, ?_,
    Eventually.of_forall fun s X Y ↦ ?_⟩
  · have hcomp : Continuous (fun L : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι ↦
        -(X.comp L)) :=
      ((ContinuousLinearMap.compL 𝕜 (EuclideanSpace 𝕜 ι) (EuclideanSpace 𝕜 ι)
        (EuclideanSpace 𝕜 ι) X).continuous).neg
    exact hcomp.comp_aestronglyMeasurable hA_clm
  · simpa only [ContinuousLinearMap.zero_comp, neg_zero] using integrableOn_zero
  · have heq : -(X.comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))) -
        -(Y.comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))) =
        (Y - X).comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s)) := by ext v; simp; abel
    rw [heq]
    have hnormA : ‖((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s) :
        EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)‖ = matrixL2Norm (A s) := by
      have heq_clm : ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s) :
          EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) =
          LinearMap.toContinuousLinearMap (A s).toEuclideanLin :=
        ContinuousLinearMap.ext fun _ ↦ Matrix.toEuclideanCLM_apply _ _
      rw [heq_clm, matrixL2Norm_def]
    calc ‖(Y - X).comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))‖
        ≤ ‖Y - X‖ * ‖(Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = matrixL2Norm (A s) * ‖X - Y‖ := by rw [hnormA, norm_sub_rev, mul_comm]

private noncomputable def ltvInvTransitionCLM (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜)
    (t₀ t : ℝ) : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι :=
  globalCaratheodorySol T
    (fun s X ↦ -(X.comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s))))
    (fun s ↦ matrixL2Norm (A s)) t₀ 1 t

/-- Adjoint / inverse transition matrix `Ψ(t₀, t)` solving `Ψ'(t) = -Ψ(t) * A(t)` with
`Ψ(t₀, t₀) = 1`. -/
noncomputable def ltvInvTransition (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (t₀ t : ℝ) :
    Matrix ι ι 𝕜 :=
  (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)).symm (ltvInvTransitionCLM T A t₀ t)

@[simp, grind =]
theorem ltvTransition_self (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (t₀ : ℝ) :
    ltvTransition T A t₀ t₀ = 1 := by
  ext i j
  simp [ltvTransition, ltvHomSol, Matrix.one_apply, EuclideanSpace.single, PiLp.single_apply]

@[simp, grind =]
theorem ltvInvTransition_self (T : Set ℝ) (A : ℝ → Matrix ι ι 𝕜) (t₀ : ℝ) :
    ltvInvTransition T A t₀ t₀ = 1 := by
  simp [ltvInvTransition, ltvInvTransitionCLM, globalCaratheodorySol_self, map_one]

private noncomputable def evalEntryCLM (i j : ι) :
    (EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) →L[ℝ] 𝕜 where
  toFun X := ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)).symm X) i j
  map_add' X Y := by simp
  map_smul' c X := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul 𝕜 c X, map_smul, Matrix.smul_apply, algebraMap_smul]
  cont := by
    have hlip : LipschitzWith 1 (fun M : Matrix ι ι 𝕜 ↦ M i j) :=
      LipschitzWith.of_dist_le_mul fun M N ↦ by
        simp only [dist_eq_norm, NNReal.coe_one, one_mul]
        exact (norm_le_pi_norm ((M - N) i) j).trans (norm_le_pi_norm (M - N) i)
    exact hlip.continuous.comp (Matrix.continuous_toEuclideanCLM_symm (ι := ι) (𝕜 := 𝕜))

/-- Entrywise local absolute continuity of `ltvTransition T A t₀` on `T`. -/
theorem isLocallyMatrixACOn_ltvTransition {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A) :
    IsLocallyMatrixACOn T (ltvTransition T A t₀) := by
  refine isLocallyMatrixACOn_iff.mpr fun a b hab hsub i j ↦ ?_
  have hs := isLtvSolutionOn_ltvSol (κ := Empty) hT ht₀ hA (isLocallyLpOn_zero 2 T)
    (isLocallyLpOn_zero 2 T) (EuclideanSpace.single j (1 : 𝕜))
  have hac := hs.locallyACOn a b hab hsub
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace 𝕜 ι ↦ v i) :=
    LipschitzWith.of_dist_le_mul fun v w ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      exact PiLp.norm_apply_le (v - w) i
  exact hlip.comp_absolutelyContinuousOnInterval hac

/-- Entrywise local absolute continuity of `ltvInvTransition T A t₀` on `T`. -/
theorem isLocallyMatrixACOn_ltvInvTransition {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A) :
    IsLocallyMatrixACOn T (ltvInvTransition T A t₀) := by
  refine isLocallyMatrixACOn_iff.mpr fun a b hab hsub i j ↦ ?_
  have hsol := globalCaratheodorySol_ac_and_integral hT ht₀
    (fun c d hcd hsub' ↦ isCaratheodoryLipschitzOn_invTransition hA hcd hsub') 1 hab hsub
  have hcomp := (evalEntryCLM (𝕜 := 𝕜) i j).lipschitzWith.comp_absolutelyContinuousOnInterval
    hsol.1
  dsimp only [ltvInvTransition, ltvInvTransitionCLM, evalEntryCLM] at hcomp ⊢
  exact hcomp

private lemma ltvTransition_ae_hasDerivAt_entry {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A)
    {a b : ℝ} (hsub : Icc a b ⊆ T) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ i j : ι,
      HasDerivAt (fun t ↦ ltvTransition T A t₀ t i j) ((A s * ltvTransition T A t₀ s) i j) s := by
  have hcol : ∀ j : ι, ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt (fun t ↦ ltvHomSol T A t₀ (EuclideanSpace.single j (1 : 𝕜)) t)
        ((A s).toEuclideanLin (ltvHomSol T A t₀ (EuclideanSpace.single j (1 : 𝕜)) s)) s := by
    intro j
    have hs := isLtvSolutionOn_ltvSol (κ := Empty) hT ht₀ hA (isLocallyLpOn_zero 2 T)
      (isLocallyLpOn_zero 2 T) (EuclideanSpace.single j (1 : 𝕜))
    have hae := ae_restrict_of_ae_restrict_of_subset hsub
      (hs.ae_hasDerivAt hT hA (isLocallyLpOn_zero 2 T) (isLocallyLpOn_zero 2 T))
    dsimp only [ltvHomSol]
    filter_upwards [hae] with s hs
    simpa [map_zero] using hs
  filter_upwards [ae_all_iff.mpr hcol] with s hs i j
  let π : EuclideanSpace 𝕜 ι →L[ℝ] 𝕜 :=
    { toFun := fun v ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_apply 2 (fun _ : ι ↦ 𝕜) i }
  refine (π.hasFDerivAt.comp_hasDerivAt s (hs j)).congr_deriv ?_
  change ((A s).toEuclideanLin (ltvHomSol T A t₀ (EuclideanSpace.single j (1 : 𝕜)) s)) i =
    (A s * ltvTransition T A t₀ s) i j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, ltvTransition, Matrix.of_apply]

private lemma ltvInvTransition_ae_hasDerivAt_entry {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ : ℝ} (ht₀ : t₀ ∈ T) (hA : IsLocallyL1On T A)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ T) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ i j : ι,
      HasDerivAt (fun t ↦ ltvInvTransition T A t₀ t i j)
        (-(ltvInvTransition T A t₀ s * A s) i j) s := by
  have hsol := globalCaratheodorySol_ac_and_integral hT ht₀
    (fun c d hcd hsub' ↦ isCaratheodoryLipschitzOn_invTransition hA hcd hsub') 1 hab hsub
  have hcont : ContinuousOn (ltvInvTransitionCLM T A t₀) (Icc a b) :=
    hsol.1.continuousOn.mono (by rw [uIcc_of_le hab])
  have hf_int := (isCaratheodoryLipschitzOn_invTransition hA hab hsub).integrableOn_comp hcont
  have hae := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hf_int).mpr hsol.2).2
  filter_upwards [hae] with s hs i j
  refine ((evalEntryCLM i j).hasFDerivAt.comp_hasDerivAt s hs).congr_deriv ?_
  change ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)).symm
    (-(ltvInvTransitionCLM T A t₀ s).comp
      ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s)))) i j =
    -(ltvInvTransition T A t₀ s * A s) i j
  rw [map_neg,
    show (ltvInvTransitionCLM T A t₀ s).comp ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s)) =
      (ltvInvTransitionCLM T A t₀ s) * ((Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)) (A s)) from rfl,
    map_mul, (Matrix.toEuclideanCLM (𝕜 := 𝕜) (n := ι)).symm_apply_apply]
  rfl

omit [DecidableEq ι] in
private lemma ac_sum_mul {f g : ι → ℝ → 𝕜} {a b : ℝ}
    (hf : ∀ k, AbsolutelyContinuousOnInterval (f k) a b)
    (hg : ∀ k, AbsolutelyContinuousOnInterval (g k) a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ ∑ k : ι, f k s * g k s) a b := by
  classical
  have hfin : ∀ s' : Finset ι,
      AbsolutelyContinuousOnInterval (fun s ↦ ∑ k ∈ s', f k s * g k s) a b := fun s' ↦ by
    induction s' using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (LipschitzWith.const (0 : 𝕜)).lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert k s' hk ih =>
        have hmul : AbsolutelyContinuousOnInterval (fun s ↦ f k s * g k s) a b :=
          ((hf k).prodMk (hg k)).comp_of_contDiffAt fun _ _ ↦ contDiff_mul.contDiffAt
        have heq : (fun s ↦ ∑ l ∈ insert k s', f l s * g l s) =
            (fun s ↦ f k s * g k s) + fun s ↦ ∑ l ∈ s', f l s * g l s := by
          ext s; exact Finset.sum_insert hk
        rw [heq]; exact hmul.add ih
  exact hfin Finset.univ

/-- Left inverse identity `ltvInvTransition T A t₀ t * ltvTransition T A t₀ t = 1` for `t ∈ T`. -/
theorem ltvInvTransition_mul_ltvTransition {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hA : IsLocallyL1On T A) :
    ltvInvTransition T A t₀ t * ltvTransition T A t₀ t = 1 := by
  let a := min t₀ t
  let b := max t₀ t
  have hab : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ T := by
    rcases le_total t₀ t with h | h
    · simpa only [a, b, min_eq_left h, max_eq_right h, uIcc_of_le h] using hT.uIcc_subset ht₀ ht
    · simpa only [a, b, min_eq_right h, max_eq_left h, uIcc_of_le h] using hT.uIcc_subset ht ht₀
  have hAC_Φ := isLocallyMatrixACOn_ltvTransition hT ht₀ hA a b hab hsub
  have hAC_Ψ := isLocallyMatrixACOn_ltvInvTransition hT ht₀ hA a b hab hsub
  have hD_Φ := ltvTransition_ae_hasDerivAt_entry hT ht₀ hA hsub
  have hD_Ψ := ltvInvTransition_ae_hasDerivAt_entry hT ht₀ hA hab hsub
  ext i j
  let P : ℝ → 𝕜 := fun s ↦ (ltvInvTransition T A t₀ s * ltvTransition T A t₀ s) i j
  have hP_ac : AbsolutelyContinuousOnInterval P a b := by
    have heq : P = fun s ↦ ∑ k : ι, ltvInvTransition T A t₀ s i k *
        ltvTransition T A t₀ s k j := by ext s; simp [P, Matrix.mul_apply]
    rw [heq]
    exact ac_sum_mul (fun k ↦ hAC_Ψ i k) (fun k ↦ hAC_Φ k j)
  have hP_deriv : ∀ᵐ s, s ∈ uIcc a b → HasDerivAt P 0 s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hD_Φ,
      (ae_restrict_iff' measurableSet_Icc).mp hD_Ψ] with s hsΦ hsΨ hs
    have hs_Icc : s ∈ Icc a b := uIcc_of_le hab ▸ hs
    have hsum_d : HasDerivAt
        (fun r ↦ ∑ k : ι, ltvInvTransition T A t₀ r i k * ltvTransition T A t₀ r k j)
        (∑ k : ι, (-(ltvInvTransition T A t₀ s * A s) i k * ltvTransition T A t₀ s k j +
          ltvInvTransition T A t₀ s i k * (A s * ltvTransition T A t₀ s) k j)) s :=
      HasDerivAt.fun_sum fun k _ ↦ (hsΨ hs_Icc i k).mul (hsΦ hs_Icc k j)
    refine hsum_d.congr_deriv ?_
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib,
      ← Matrix.mul_apply, Matrix.mul_assoc, neg_add_cancel]
  obtain ⟨C, hC⟩ := hP_ac.const_of_ae_hasDerivAt_zero hP_deriv
  have ht₀_mem : t₀ ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  calc (ltvInvTransition T A t₀ t * ltvTransition T A t₀ t) i j
      = P t := rfl
    _ = C := hC t ht_mem
    _ = P t₀ := (hC t₀ ht₀_mem).symm
    _ = (1 : Matrix ι ι 𝕜) i j := by simp [P]

/-- Right inverse identity `ltvTransition T A t₀ t * ltvInvTransition T A t₀ t = 1` for `t ∈ T`. -/
theorem ltvTransition_mul_ltvInvTransition {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hA : IsLocallyL1On T A) :
    ltvTransition T A t₀ t * ltvInvTransition T A t₀ t = 1 :=
  mul_eq_one_comm.mp (ltvInvTransition_mul_ltvTransition hT ht₀ ht hA)

/-- Nonvanishing determinant `(ltvTransition T A t₀ t).det ≠ 0` for all `t ∈ T`. -/
theorem ltvTransition_det_ne_zero {T : Set ℝ} (hT : T.OrdConnected)
    {A : ℝ → Matrix ι ι 𝕜} {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hA : IsLocallyL1On T A) :
    (ltvTransition T A t₀ t).det ≠ 0 := by
  have hmul : (ltvInvTransition T A t₀ t).det * (ltvTransition T A t₀ t).det = 1 := by
    rw [← Matrix.det_mul, ltvInvTransition_mul_ltvTransition hT ht₀ ht hA, Matrix.det_one]
  exact right_ne_zero_of_mul_eq_one hmul

omit [DecidableEq ι] in
private lemma ltvSol_zero_eq_ltvHomSol {κ : Type*} [Fintype κ] (T : Set ℝ)
    (A : ℝ → Matrix ι ι 𝕜) (B : ℝ → Matrix ι κ 𝕜) (t₀ t : ℝ) (h₀ : EuclideanSpace 𝕜 ι) :
    ltvSol T A B 0 t₀ h₀ t = ltvHomSol T A t₀ h₀ t := by
  unfold ltvHomSol ltvSol
  simp only [Pi.zero_apply, map_zero, add_zero]

/-- Homogeneous trajectory representation: for any initial state `h₀`,
`(ltvTransition T A t₀ t).toEuclideanLin h₀ = ltvSol T A B 0 t₀ h₀ t` for all `t ∈ T`. -/
theorem ltvTransition_mulVec {κ : Type*} [Fintype κ]
    {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜} (B : ℝ → Matrix ι κ 𝕜)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) (hA : IsLocallyL1On T A) (h₀ : EuclideanSpace 𝕜 ι) :
    (ltvTransition T A t₀ t).toEuclideanLin h₀ = ltvSol T A B 0 t₀ h₀ t := by
  classical
  rw [ltvSol_zero_eq_ltvHomSol T A B t₀ t h₀]
  have hrepr : h₀ = ∑ j : ι, h₀ j • EuclideanSpace.single j (1 : 𝕜) := by
    ext i; simp [Finset.sum_apply, Pi.smul_apply, EuclideanSpace.single, Pi.single_apply]
  have hlin_sum : ∀ s : Finset ι,
      ltvHomSol T A t₀ (∑ j ∈ s, h₀ j • EuclideanSpace.single j (1 : 𝕜)) t =
        ∑ j ∈ s, h₀ j • ltvHomSol T A t₀ (EuclideanSpace.single j (1 : 𝕜)) t := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have h0 := eqOn_ltvSol_of_isLtvSolutionOn (κ := Empty) hT ht₀ hA
          (isLocallyLpOn_zero 2 T) (isLocallyLpOn_zero 2 T) (IsLtvSolutionOn.zero T A 0) ht
        simpa only [ltvHomSol, Finset.sum_empty, Pi.zero_apply] using h0.symm
    | @insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
        have hadd := ltvSol_add (κ := Empty) hT ht₀ hA (isLocallyLpOn_zero 2 T)
          (isLocallyLpOn_zero 2 T) (isLocallyLpOn_zero 2 T)
          (h₀ j • EuclideanSpace.single j (1 : 𝕜))
          (∑ k ∈ s, h₀ k • EuclideanSpace.single k (1 : 𝕜)) ht
        have hsm := ltvSol_smul (κ := Empty) hT ht₀ hA (isLocallyLpOn_zero 2 T)
          (isLocallyLpOn_zero 2 T) (h₀ j) (EuclideanSpace.single j (1 : 𝕜)) ht
        have hzero : (fun t : ℝ ↦ (0 : ℝ → EuclideanSpace 𝕜 Empty) t +
            (0 : ℝ → EuclideanSpace 𝕜 Empty) t) = 0 := by ext r; simp
        have hzero' : (fun t : ℝ ↦ h₀ j • (0 : ℝ → EuclideanSpace 𝕜 Empty) t) = 0 := by
          ext r; simp
        rw [hzero] at hadd; rw [hzero'] at hsm
        dsimp only [ltvHomSol] at ih hadd hsm ⊢
        rw [hadd, hsm]
  conv_lhs => rw [hrepr, map_sum]
  conv_rhs => rw [hrepr, hlin_sum Finset.univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; congr 1; ext i
  simp [ltvTransition, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single]

/-- Cocycle identity `ltvTransition T A t₁ t₂ * ltvTransition T A t₀ t₁ = ltvTransition T A t₀ t₂`
for `t₀, t₁, t₂ ∈ T`. -/
theorem ltvTransition_cocycle {T : Set ℝ} (hT : T.OrdConnected) {A : ℝ → Matrix ι ι 𝕜}
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ T) (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hA : IsLocallyL1On T A) :
    ltvTransition T A t₁ t₂ * ltvTransition T A t₀ t₁ = ltvTransition T A t₀ t₂ := by
  apply Matrix.toEuclideanLin.injective
  ext1 v
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  change (ltvTransition T A t₁ t₂).toEuclideanLin ((ltvTransition T A t₀ t₁).toEuclideanLin v) =
    (ltvTransition T A t₀ t₂).toEuclideanLin v
  rw [ltvTransition_mulVec (κ := Empty) hT 0 ht₁ ht₂ hA,
    ltvTransition_mulVec (κ := Empty) hT 0 ht₀ ht₁ hA,
    ltvTransition_mulVec (κ := Empty) hT 0 ht₀ ht₂ hA]
  have hs := isLtvSolutionOn_ltvSol (κ := Empty) hT ht₀ hA (isLocallyLpOn_zero 2 T)
    (isLocallyLpOn_zero 2 T) v
  exact (eqOn_ltvSol_of_isLtvSolutionOn hT ht₁ hA (isLocallyLpOn_zero 2 T)
    (isLocallyLpOn_zero 2 T) hs ht₂).symm

end TransitionMatrix

section Witnesses

/-- **Positive discontinuous passive LTV witness:** on `T = [0, ∞)` with discontinuous
piecewise-constant state matrix `A(t) = -1_{[0,1]}(t)`, `B = C = 1`, `D = 0`, and quadratic
storage `V(t, h) = (1/2) ‖h‖²`, the system is `IsLtvRegularOn`, has explicit zero-input
solution `ltvSol T A B 0 0 h₀ t = exp (-min t 1) • h₀`, and satisfies `IsLtvPassiveOn`. -/
theorem ltvWitness_discontinuous_passive :
    let T : Set ℝ := Ici 0
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ if t ≤ 1 then (-1 : Matrix (Fin 1) (Fin 1) ℝ) else 0
    let B : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let D : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 0
    let V : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2
    IsLtvRegularOn T A B C D ∧
      (∀ (h₀ : EuclideanSpace ℝ (Fin 1)) {t : ℝ}, 0 ≤ t →
        ltvSol T A B 0 0 h₀ t = Real.exp (-min t 1) • h₀) ∧
      IsLtvPassiveOn T A B C D V := by
  intro T A B C D V
  have hA_apply : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)),
      (A t).toEuclideanLin v = (if t ≤ 1 then (-1 : ℝ) else 0) • v := fun t v ↦ by
    ext i; fin_cases i; by_cases ht : t ≤ 1 <;> simp [A, ht, Matrix.toEuclideanLin]
  have hA_l1 : IsLocallyL1On T A := fun a b _ _ ↦ by
    have heq : A = Set.piecewise (Iic 1) (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 := by
      ext t i j; by_cases ht : t ≤ 1 <;> simp [A, Set.piecewise, ht]
    refine MemLp.of_bound (heq ▸ AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet
      aestronglyMeasurable_const aestronglyMeasurable_const) 1 (Eventually.of_forall fun t ↦ ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
    by_cases ht : t ≤ 1 <;> [fin_cases i; skip] <;> [fin_cases j; skip] <;> simp [A, ht]
  have hB_l2 : IsLocallyL2On T B := isLocallyLpOn_const 2 T 1
  have hC_l2 : IsLocallyL2On T C := isLocallyLpOn_const 2 T 1
  have hD_linf : IsLocallyLInfOn T D := isLocallyLpOn_zero ⊤ T
  refine ⟨⟨hA_l1, hB_l2, hC_l2, hD_linf⟩, ?_, ?_⟩
  · intro h₀ t ht0
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ Real.exp (-min s 1) • h₀
    have hx_sol : IsLtvSolutionOn T A B x 0 := fun a b hab hsub ↦ by
      have hx_cont : Continuous x :=
        (Real.continuous_exp.comp (continuous_id.min continuous_const).neg).smul continuous_const
      have hx_eq : ∀ s ∈ Icc a b,
          x s = x a + ∫ r in a..s, ((A r).toEuclideanLin (x r) + (B r).toEuclideanLin 0) := by
        intro s hs
        let f : ℝ → ℝ := fun z ↦ Real.exp (-min z 1)
        let f' : ℝ → ℝ := fun z ↦ if z ≤ 1 then -Real.exp (-z) else 0
        have hf_cont : ContinuousOn f (Icc a s) :=
          (Real.continuous_exp.comp (continuous_id.min continuous_const).neg).continuousOn
        have hf_der : ∀ r ∈ Ioo a s \ ({1} : Set ℝ), HasDerivAt f (f' r) r := fun r ⟨_, hr1⟩ ↦ by
          rcases lt_or_gt_of_ne (by simpa using hr1) with hlt | hgt
          · have hmin : (fun z ↦ Real.exp (-z)) =ᶠ[𝓝 r] f :=
              Filter.mem_of_superset (Iio_mem_nhds hlt) fun z (hz : z < 1) ↦ by
                change Real.exp (-z) = Real.exp (-min z 1); rw [min_eq_left hz.le]
            rw [show f' r = -Real.exp (-r) from ite_eq_left hlt.le]
            exact (((hasDerivAt_id r).neg.exp).congr_deriv (by dsimp; ring)).congr_of_eventuallyEq
              hmin.symm
          · have hmin : (fun _ : ℝ ↦ Real.exp (-1)) =ᶠ[𝓝 r] f :=
              Filter.mem_of_superset (Ioi_mem_nhds hgt) fun z (hz : 1 < z) ↦ by
                change Real.exp (-1) = Real.exp (-min z 1); rw [min_eq_right hz.le]
            rw [show f' r = 0 from ite_eq_right (not_le.mpr hgt)]
            exact (hasDerivAt_const r (Real.exp (-1))).congr_of_eventuallyEq hmin.symm
        have hf'_int : IntervalIntegrable f' volume a s := by
          have heq : f' = Set.piecewise (Iic 1) (fun z ↦ -Real.exp (-z)) 0 := by
            ext z; by_cases hz : z ≤ 1 <;> simp [f', Set.piecewise, hz]
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1, heq]
          have h1 : MemLp (fun z ↦ -Real.exp (-z)) 1
              ((volume.restrict (Icc a s)).restrict (Iic 1)) :=
            (memLp_one_iff_integrable.mpr
              (Real.continuous_exp.comp continuous_neg).neg.continuousOn.integrableOn_Icc
              ).restrict (Iic 1)
          exact memLp_one_iff_integrable.mp
            (MemLp.piecewise measurableSet_Iic.nullMeasurableSet h1 MemLp.zero)
        have hint_scalar := integral_eq_of_hasDerivAt_off_countable_of_le f f' hs.1
          (Set.countable_singleton 1) hf_cont hf_der hf'_int
        have hcongr : ∫ r in a..s, ((A r).toEuclideanLin (x r) + (B r).toEuclideanLin 0) =
            ∫ r in a..s, f' r • h₀ := by
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [map_zero, add_zero, hA_apply]; by_cases hr : r ≤ 1 <;> simp [x, f', hr]
        rw [hcongr, intervalIntegral.integral_smul_const, hint_scalar]
        dsimp only [x, f]; rw [sub_smul, add_sub_cancel]
      have hg_int : IntegrableOn
          (fun r ↦ (A r).toEuclideanLin (x r) + (B r).toEuclideanLin 0) (Icc a b) :=
        (hA_l1.integrableOn_toEuclideanLin_continuousOn hab hsub hx_cont.continuousOn).add
          (hB_l2.integrableOn_toEuclideanLin (isLocallyLpOn_zero 2 T) hab hsub)
      exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hab hg_int).mpr hx_eq).1, hx_eq⟩
    have huniq := eqOn_ltvSol_of_isLtvSolutionOn ordConnected_Ici (mem_Ici.mpr le_rfl)
      hA_l1 hB_l2 (isLocallyLpOn_zero 2 T) hx_sol ht0
    simpa only [x, min_eq_left zero_le_one, neg_zero, Real.exp_zero, one_smul] using huniq.symm
  · refine ⟨fun _ _ _ ↦ by positivity, fun t₀ t₁ hle hsub h u hu hsol ↦ ?_⟩
    have hφ_ac : AbsolutelyContinuousOnInterval (fun t ↦ V t (h t)) t₀ t₁ := by
      have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) :=
        LipschitzWith.of_dist_le_mul fun v w ↦ by
          simp only [dist_eq_norm, NNReal.coe_one, one_mul]
          exact PiLp.norm_apply_le (v - w) 0
      have h0 := hlip.comp_absolutelyContinuousOnInterval (hsol.locallyACOn t₀ t₁ hle hsub)
      have heq_V : (fun t ↦ V t (h t)) = fun t ↦ (1 / 2 : ℝ) * (h t 0 * h t 0) := by
        ext t; dsimp only [V]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq]
      have hhalf : LipschitzWith 1 (fun x : ℝ ↦ (1 / 2 : ℝ) * x) :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_one, one_mul,
            abs_of_nonneg (by positivity)]; linarith [abs_nonneg (x - y)]
      rw [heq_V]; exact hhalf.comp_absolutelyContinuousOnInterval (h0.mul h0)
    have h_ae := ae_restrict_of_ae_restrict_of_subset hsub
      (hsol.ae_hasDerivAt ordConnected_Ici hA_l1 hB_l2 hu)
    have hφ_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
        deriv (fun s ↦ V s (h s)) t ≤ RCLike.re ⟪u t, ltvOutput C D h u t⟫_ℝ := by
      filter_upwards [h_ae] with t ht
      have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖h s‖ ^ 2)
          ⟪h t, (A t).toEuclideanLin (h t) + (B t).toEuclideanLin (u t)⟫_ℝ t := by
        have heq_in : (fun s ↦ (1 / 2 : ℝ) * ‖h s‖ ^ 2) =
            fun s ↦ (1 / 2 : ℝ) * ⟪h s, h s⟫_ℝ := by ext s; rw [real_inner_self_eq_norm_sq]
        rw [heq_in]; refine ((ht.inner ℝ ht).const_mul (1 / 2 : ℝ)).congr_deriv ?_
        rw [real_inner_comm]; ring
      rw [hsq.deriv, inner_add_right]
      have hA_nonpos : ⟪h t, (A t).toEuclideanLin (h t)⟫_ℝ ≤ 0 := by
        rw [hA_apply]; by_cases ht1 : t ≤ 1
        · rw [ite_eq_left ht1, real_inner_smul_right, real_inner_self_eq_norm_sq]
          nlinarith [sq_nonneg ‖h t‖]
        · simp [ht1]
      have hBu_eq : ⟪h t, (B t).toEuclideanLin (u t)⟫_ℝ =
          RCLike.re ⟪u t, ltvOutput C D h u t⟫_ℝ := by
        simp [B, C, D, ltvOutput_apply, real_inner_comm]
      linarith
    rw [← hφ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hle hφ_ac.intervalIntegrable_deriv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (integrableOn_inner_ltvOutput hC_l2 hD_linf (fun a b hab hs ↦ hsol.continuousOn hab hs)
          hu hle hsub))
      hφ_deriv

/-- **Negative sharpness witness (non-uniqueness without initial condition):** without fixing
an initial state `h(t₀) = h₀`, the homogeneous LTV equation `h'(t) = 0` on `[0, ∞)` admits
distinct solutions `h₁ = 0` and `h₂ = 1`. -/
theorem ltvWitness_nonunique_without_initial :
    ∃ h₁ h₂ : ℝ → EuclideanSpace ℝ (Fin 1),
      IsLtvSolutionOn (Ici 0) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) h₁ (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∧
      IsLtvSolutionOn (Ici 0) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
        (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) h₂ (0 : ℝ → EuclideanSpace ℝ (Fin 1)) ∧
      h₁ ≠ h₂ := by
  refine ⟨0, fun _ ↦ EuclideanSpace.single 0 1, IsLtvSolutionOn.zero _ _ _,
    fun a b _ _ ↦ ⟨(LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun t _ ↦ by simp⟩,
    fun heq ↦ by have h0 := congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 1) ↦ f 0 0) heq; simp at h0⟩

/-- **Negative sharpness witness (off `L¹_loc` failure):** `A(t) = t⁻¹ • 1` on `T = [0, ∞)` is not
locally `L¹` on `[0, 1] ⊆ T` and hence fails `IsLtvRegularOn`. -/
theorem ltvWitness_not_isLtvRegularOn_inv :
    ¬ IsLtvRegularOn (Ici 0) (fun t : ℝ ↦ t⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) := by
  intro hReg
  have h00 := (isLocallyLpOn_matrix_iff_apply
    (fun t : ℝ ↦ t⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))).mp hReg.isLocallyL1On_A 0 0
  have hEntry : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Icc 0 1) := by
    simpa only [smul_eq_mul, Matrix.smul_apply, Matrix.one_apply_eq, mul_one] using
      IsLocallyL1On.integrableOn h00 zero_le_one (fun _ hx ↦ hx.1)
  have hIv := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hEntry
  rw [intervalIntegrable_inv_iff, uIcc_of_le zero_le_one] at hIv
  rcases hIv with h | h
  · norm_num at h
  · exact h (left_mem_Icc.mpr zero_le_one)

end Witnesses

end PaperLib.Dynamics
