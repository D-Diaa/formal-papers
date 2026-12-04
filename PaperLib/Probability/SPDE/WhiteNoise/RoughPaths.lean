/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurveParallelTransport
public import PaperLib.Geometry.Riemannian.FrameDevelopment
public import PaperLib.Probability.RoughPath.BrownianLift
public import PaperLib.Probability.RoughPath.PVariation.RoughIntegral
public import PaperLib.Probability.RoughPath.RoughIntegral
public import PaperLib.Probability.SingularSPDE.LyonsCorollaries
public import PaperLib.Probability.SingularSPDE.RegularityStructure
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace

/-!
# Rough-Path Regularity Bridges, Cartan Horizontal Lifts, and Riemannian Brownian Motion

This module bridges step-two rough path theory, Hairer's regularity structures, and geometric
stochastic analysis on Riemannian manifolds across `PaperLib/Probability/RoughPath/*`,
`PaperLib/Probability/SingularSPDE/*`, `PaperLib/Geometry/Riemannian/CurveParallelTransport`,
`PaperLib/Geometry/Riemannian/FrameDevelopment`, and `TauCeti`:

1. **Drift-Shifted Rough Lifts, Itô–Stratonovich Germ Conversion, and the Hairer–Gubinelli
   Regularity Structure Bridge**:
   invariance of `RoughPath.IsChenMultiplicativeOn` under single-parameter second-level drift
   perturbations (`PaperLib.RoughPath.driftShiftedArea`), exact conversion of
   `RoughPath.pRoughGerm`, and realization of Gubinelli controlled rough paths
   (`RoughPath.IsControlledPath`) as Hairer $2\alpha$-modelled distributions
   (`ProbabilityTheory.IsModelledDistributionOn`) over a canonical analytical model
   (`PaperLib.RoughPath.isAnalyticalModelOn_roughModel`,
   `PaperLib.RoughPath.isControlledPath_iff_isModelledDistributionOn`).
2. **Cartan Horizontal Frame Lift of Smooth Curves**:
   horizontal lift `PaperLib.RiemannianGeometry.horizontalFrameLift` of any $C^\infty$ curve
   $\gamma : \mathbb{R} \to M$ into `TauCeti.OrthonormalFrameBundle` via Levi–Civita
   `parallelTransport`, with cocycle transitivity, Levi–Civita parallelism, frame-bundle continuity,
   and right $O(V)$-equivariance.
3. **Riemannian Brownian Motion and Horizontal Stochastic Development**:
   the Borel-adapted half-Laplace–Beltrami martingale problem
   `PaperLib.ProbabilityTheory.IsBorelRiemannianBrownianMotion` (with harmonic martingale
   preservation and Dynkin's expectation formula), horizontal frame-bundle stochastic development
   `PaperLib.ProbabilityTheory.IsHorizontalStochasticDevelopment` (via Borel adaptation on
   $\mathcal{O}(M)$ and the Bochner horizontal Laplacian Itô characterization on
   $C_c^\infty(\mathcal{O}(M))$) with its constructive projection theorem
   (`.isBorelRiemannianBrownianMotion_proj`), and unconditional standard-Lean-axioms base cases,
   flat Euclidean horizontal development and Brownian witnesses, and hypothesis sharpness (including
   $d = 2$ vertical-spin rejection).

## Main definitions

* `PaperLib.RoughPath.driftShiftedArea`, `PaperLib.RoughPath.RoughModelFiber`,
  `PaperLib.RoughPath.roughStructureGroup`, `PaperLib.RoughPath.roughModelEval`,
  `PaperLib.RoughPath.roughControlledLift`
* `PaperLib.RiemannianGeometry.horizontalFrameLift`
* `PaperLib.ProbabilityTheory.IsBorelRiemannianBrownianMotion`,
  `PaperLib.ProbabilityTheory.IsHorizontalStochasticDevelopment`

## Main results

* `PaperLib.RoughPath.isChenMultiplicativeOn_driftShiftedArea_iff`,
  `PaperLib.RoughPath.pRoughGerm_driftShiftedArea`,
  `PaperLib.RoughPath.isAlgebraicModelOn_roughModel`,
  `PaperLib.RoughPath.isAnalyticalModelOn_roughModel`,
  `PaperLib.RoughPath.isControlledPath_iff_isModelledDistributionOn`
* `PaperLib.RiemannianGeometry.horizontalFrameLift_trans`,
  `PaperLib.RiemannianGeometry.horizontalFrameLift_smul`,
  `PaperLib.RiemannianGeometry.continuous_horizontalFrameLift`
* `PaperLib.ProbabilityTheory.IsBorelRiemannianBrownianMotion`
  (`.martingale_of_laplaceBeltrami_eq_zero`, `.integral_eq_add_half_laplaceBeltrami`),
  `PaperLib.ProbabilityTheory.IsHorizontalStochasticDevelopment`
  (`.isBorelRiemannianBrownianMotion_proj`)
* `PaperLib.ProbabilityTheory.exists_horizontalStochasticDevelopment_fin_zero`,
  `PaperLib.ProbabilityTheory.isHorizontalStochasticDevelopment_euclideanSpace`,
  `PaperLib.ProbabilityTheory.isBorelRiemannianBrownianMotion_euclideanSpace`,
  `PaperLib.ProbabilityTheory.not_isBorelRiemannianBrownianMotion_const_euclidean`,
  `PaperLib.ProbabilityTheory.not_isHorizontalStochasticDevelopment_spinning_euclidean`

## References

* J. Eells and K. D. Elworthy, "Wiener integration on certain manifolds", *Problems in Non-Linear
  Analysis* (CIME, Varenna, 1970), Edizioni Cremonese, Rome, 1971, pp. 67–94.
* P. Malliavin, "Formules de la moyenne, calcul de perturbations et théorèmes d'annulation pour
  les formes harmoniques", *J. Funct. Anal.* 17 (1974), 274–291.
* P. Malliavin, "Stochastic Jacobi fields", *Partial Differential Equations and Geometry*
  (Park City, 1977), Marcel Dekker, New York, 1979, pp. 203–235.
* K. D. Elworthy, *Stochastic Differential Equations on Manifolds*, London Math. Soc. Lecture
  Note Ser. 70, Cambridge Univ. Press, 1982, Ch. VII.
* N. Ikeda and S. Watanabe, *Stochastic Differential Equations and Diffusion Processes*, 2nd ed.,
  North-Holland, 1989, Ch. V §4 Theorem 4.1.
* E. P. Hsu, *Stochastic Analysis on Manifolds*, Grad. Stud. Math. 38, AMS, 2002,
  Theorems 2.3.5 & 3.2.1.
* M. Gubinelli, "Controlling rough paths", *J. Funct. Anal.* 216(1) (2004), 86–140.
* M. Hairer, "A theory of regularity structures", *Invent. Math.* 198(2) (2014), 269–504.
* P. K. Friz and M. Hairer, *A Course on Rough Paths*, 2nd ed., Springer, 2020, §13.3.
-/

public section

noncomputable section

universe u

open Bundle Filter Finset Manifold MeasureTheory MulOpposite PaperLib ProbabilityTheory
open RiemannianGeometry RoughPath Set TauCeti
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Section 1: Drift-shifted rough lifts and Hairer–Gubinelli regularity bridge -/

namespace PaperLib.RoughPath

section DriftShift

/-- Second-level rough-path area shifted by the chordal increment of a single-parameter drift
$A : \mathbb{R} \to W$: $\widetilde{\mathbb{X}}(s, t) = \mathbb{X}(s, t) + (A(t) - A(s))$.
This perturbation connects Itô and Stratonovich Brownian rough-path lifts. -/
@[expose] def driftShiftedArea {W : Type*} [AddCommGroup W] (𝕏 : ℝ × ℝ → W) (A : ℝ → W)
    (st : ℝ × ℝ) : W :=
  𝕏 st + (A st.2 - A st.1)

theorem driftShiftedArea_def {W : Type*} [AddCommGroup W] (𝕏 : ℝ × ℝ → W) (A : ℝ → W) :
    driftShiftedArea 𝕏 A = fun st ↦ 𝕏 st + (A st.2 - A st.1) := rfl

theorem driftShiftedArea_apply {W : Type*} [AddCommGroup W] (𝕏 : ℝ × ℝ → W) (A : ℝ → W)
    (st : ℝ × ℝ) :
    driftShiftedArea 𝕏 A st = 𝕏 st + (A st.2 - A st.1) := rfl

@[simp]
theorem driftShiftedArea_zero_right {W : Type*} [AddCommGroup W] (𝕏 : ℝ × ℝ → W) :
    driftShiftedArea 𝕏 0 = 𝕏 := by
  ext st; simp [driftShiftedArea_apply]

theorem driftShiftedArea_diag {W : Type*} [AddCommGroup W] {𝕏 : ℝ × ℝ → W} (A : ℝ → W)
    {t : ℝ} (h𝕏 : 𝕏 (t, t) = 0) :
    driftShiftedArea 𝕏 A (t, t) = 0 := by
  simp [driftShiftedArea_apply, h𝕏]

/-- **Center-Drift Invariance of Step-Two Chen Multiplicativity**: adding the chordal increment
$A(t) - A(s)$ of any single-parameter map $A : \mathbb{R} \to W$ to the second-level lift leaves
`IsChenMultiplicativeOn` invariant. -/
theorem isChenMultiplicativeOn_driftShiftedArea_iff {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [SMulCommClass R R W]
    (B : V →ₗ[R] V →ₗ[R] W) (X : ℝ × ℝ → V) (𝕏 : ℝ × ℝ → W) (A : ℝ → W) (S : Set ℝ) :
    IsChenMultiplicativeOn B (fun st ↦ (X st, driftShiftedArea 𝕏 A st)) S ↔
      IsChenMultiplicativeOn B (fun st ↦ (X st, 𝕏 st)) S := by
  constructor <;> intro h s u t hs hu ht
  · have hst := h hs hu ht
    dsimp only at hst
    ext
    · simpa only [fst_chenMul] using congrArg Prod.fst hst
    · have hsnd := congrArg Prod.snd hst
      simp only [snd_chenMul, driftShiftedArea_apply] at hsnd ⊢
      have htel : (A u - A s) + (A t - A u) = A t - A s := by abel
      have h1 : 𝕏 (s, t) + (A t - A s) =
          (𝕏 (s, u) + 𝕏 (u, t) + B (X (s, u)) (X (u, t))) + (A t - A s) := by
        calc 𝕏 (s, t) + (A t - A s)
            = (𝕏 (s, u) + (A u - A s)) + (𝕏 (u, t) + (A t - A u)) + B (X (s, u)) (X (u, t)) := hsnd
          _ = (𝕏 (s, u) + 𝕏 (u, t) + B (X (s, u)) (X (u, t))) + ((A u - A s) + (A t - A u)) := by
              abel
          _ = (𝕏 (s, u) + 𝕏 (u, t) + B (X (s, u)) (X (u, t))) + (A t - A s) := by rw [htel]
      exact add_right_cancel h1
  · have hst := h hs hu ht
    dsimp only at hst
    ext
    · simpa only [fst_chenMul] using congrArg Prod.fst hst
    · have hsnd := congrArg Prod.snd hst
      simp only [snd_chenMul, driftShiftedArea_apply] at hsnd ⊢
      rw [hsnd]; abel

/-- **Itô–Stratonovich Rough-Germ Conversion Identity**: shifting the second-level lift by
$A(t) - A(s)$ shifts `pRoughGerm` by the contraction $\Lambda(Y'(s))(A(t) - A(s))$. -/
theorem pRoughGerm_driftShiftedArea {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℝ → V) (𝕏 : ℝ × ℝ → W) (A : ℝ → W)
    (Λ : (V →L[ℝ] V →L[ℝ] F) →L[ℝ] (W →L[ℝ] F))
    (Y : ℝ → V →L[ℝ] F) (Y' : ℝ → V →L[ℝ] V →L[ℝ] F) (st : ℝ × ℝ) :
    pRoughGerm X (driftShiftedArea 𝕏 A) Λ Y Y' st =
      pRoughGerm X 𝕏 Λ Y Y' st + Λ (Y' st.1) (A st.2 - A st.1) := by
  simp only [pRoughGerm_apply, driftShiftedArea_apply, map_add, add_assoc]

end DriftShift

section HairerGubinelliBridge

/-- Two-sector graded regularity-structure fiber $T_0 = E$, $T_1 = (V \toL[\mathbb{R}] E)$ encoding
Gubinelli controlled rough paths $(Y, Y')$ inside Hairer's regularity-structure framework. -/
abbrev RoughModelFiber (V E : Type u) [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Fin 2 → Type u
  | ⟨0, _⟩ => E
  | ⟨1, _⟩ => V →L[ℝ] E

instance instSeminormedAddCommGroupRoughModelFiber (V E : Type u)
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ a : Fin 2, SeminormedAddCommGroup (RoughModelFiber V E a)
  | ⟨0, _⟩ => inferInstanceAs (SeminormedAddCommGroup E)
  | ⟨1, _⟩ => inferInstanceAs (SeminormedAddCommGroup (V →L[ℝ] E))

instance instNormedSpaceRoughModelFiber (V E : Type u)
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ a : Fin 2, NormedSpace ℝ (RoughModelFiber V E a)
  | ⟨0, _⟩ => inferInstanceAs (NormedSpace ℝ E)
  | ⟨1, _⟩ => inferInstanceAs (NormedSpace ℝ (V →L[ℝ] E))

/-- Structure-group transport operator $\Gamma_{y, x}(\tau_0, \tau_1) =
(\tau_0 + \tau_1(X(x, y)),\, \tau_1)$ on `RoughModelFiber V E` induced by
$X : T_0 \times T_0 \to V$. -/
@[expose] def roughStructureGroup {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : T₀ × T₀ → V) (y x : T₀) :
    (∀ a, RoughModelFiber V E a) →L[ℝ] (∀ a, RoughModelFiber V E a) :=
  ContinuousLinearMap.pi fun a ↦
    match a with
    | ⟨0, h0⟩ => ContinuousLinearMap.proj (R := ℝ) (φ := RoughModelFiber V E) ⟨0, h0⟩ +
        (ContinuousLinearMap.apply ℝ E (X (x, y))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := RoughModelFiber V E) ⟨1, by decide⟩)
    | ⟨1, h1⟩ => ContinuousLinearMap.proj (R := ℝ) (φ := RoughModelFiber V E) ⟨1, h1⟩

@[simp, grind =]
theorem roughStructureGroup_apply_zero {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : T₀ × T₀ → V) (y x : T₀) (τ : ∀ a, RoughModelFiber V E a) :
    roughStructureGroup X y x τ 0 = τ 0 + (τ 1 : V →L[ℝ] E) (X (x, y)) := rfl

@[simp, grind =]
theorem roughStructureGroup_apply_one {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : T₀ × T₀ → V) (y x : T₀) (τ : ∀ a, RoughModelFiber V E a) :
    roughStructureGroup X y x τ 1 = τ 1 := rfl

/-- Increment evaluation map $P_x(z)(\tau_0, \tau_1) = \tau_1(X(x, z)) \in E$ for the step-two
rough regularity structure over $X$. -/
@[expose] def roughModelEval {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : T₀ × T₀ → V) (x z : T₀) :
    (∀ a, RoughModelFiber V E a) →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ E (X (x, z))).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := RoughModelFiber V E) ⟨1, by decide⟩)

theorem roughModelEval_apply {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (X : T₀ × T₀ → V) (x z : T₀) (τ : ∀ a, RoughModelFiber V E a) :
    roughModelEval X x z τ = (τ 1 : V →L[ℝ] E) (X (x, z)) := rfl

/-- Graded section lift $t \mapsto (Y(t), Y'(t)) \in \prod_{a : \mathrm{Fin}\,2} T_a$ of a candidate
controlled pair $(Y, Y')$. -/
@[expose] def roughControlledLift {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : T₀ → E) (Y' : T₀ → V →L[ℝ] E) (t : T₀) : ∀ a, RoughModelFiber V E a
  | ⟨0, _⟩ => Y t
  | ⟨1, _⟩ => Y' t

@[simp, grind =]
theorem roughControlledLift_zero {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : T₀ → E) (Y' : T₀ → V →L[ℝ] E) (t : T₀) :
    roughControlledLift Y Y' t 0 = Y t := rfl

@[simp, grind =]
theorem roughControlledLift_one {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : T₀ → E) (Y' : T₀ → V →L[ℝ] E) (t : T₀) :
    roughControlledLift Y Y' t 1 = Y' t := rfl

/-- **Algebraic Model Theorem for Rough Drivers**: for any Chasles-additive increment
$X : T_0 \times T_0 \to V$ ($X(x, z) = X(x, y) + X(y, z)$) and positive homogeneity $\alpha > 0$,
`(roughModelEval X, roughStructureGroup X)` is a Hairer algebraic model on `Set.univ` with
homogeneity grading `![0, α]`. -/
theorem isAlgebraicModelOn_roughModel {T₀ : Type*} {V E : Type u} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : T₀ × T₀ → V} (hX_add : ∀ x y z : T₀, X (x, z) = X (x, y) + X (y, z))
    {α : ℝ} (hα : 0 < α) :
    IsAlgebraicModelOn (T := RoughModelFiber V E) ![0, α] Set.univ
      (roughModelEval (E := E) X) (roughStructureGroup (E := E) X) := by
  have hdiag : ∀ x : T₀, X (x, x) = 0 := fun x ↦
    add_left_cancel ((hX_add x x x).symm.trans (add_zero (X (x, x))).symm)
  refine ⟨fun x _ ↦ ?_, fun x _ y _ z _ ↦ ?_, fun x _ y _ τ b hτ ↦ ?_, fun x _ ↦ ?_,
    fun x _ y _ z _ τ ↦ ?_⟩
  · ext τ b
    fin_cases b
    · simp [hdiag x]
    · simp
  · ext τ b
    fin_cases b
    · simp [hX_add z y x, add_assoc]
    · simp
  · fin_cases b
    · have h1 : (τ 1 : V →L[ℝ] E) = 0 := hτ 1 (by simpa using hα)
      simp [h1]
    · simp
  · ext τ
    simp [roughModelEval_apply, hdiag x]
  · simp [roughModelEval_apply, hdiag y, hX_add x y z]

/-- **Analytical Model Theorem for $\alpha$-Hölder Rough Drivers**: when $X$ is Chasles-additive
and satisfies `TwoParamHolderWith C α X` with $0 < \alpha$,
`(roughModelEval X, roughStructureGroup X)` is an analytical regularity-structure model on
`Set.univ` with constants $(C, C)$. -/
theorem isAnalyticalModelOn_roughModel {T₀ : Type*} {V E : Type u} [PseudoMetricSpace T₀]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {X : T₀ × T₀ → V} {C α : ℝ≥0}
    (hX_add : ∀ x y z : T₀, X (x, z) = X (x, y) + X (y, z))
    (hX_hol : TwoParamHolderWith C α X) (hα : 0 < α) :
    IsAnalyticalModelOn (T := RoughModelFiber V E) ![0, (α : ℝ)] Set.univ
      (roughModelEval (E := E) X) (roughStructureGroup (E := E) X) (C : ℝ) (C : ℝ) := by
  refine ⟨isAlgebraicModelOn_roughModel hX_add (NNReal.coe_pos.mpr hα), C.2, C.2, ?_, ?_⟩
  · intro x _ y _ a τ hτ
    fin_cases a
    · have h1 : (τ 1 : V →L[ℝ] E) = 0 := hτ 1 (by decide)
      rw [roughModelEval_apply, h1]
      simp only [zero_apply, norm_zero, Fin.zero_eta, Matrix.cons_val_zero,
        Real.rpow_zero, mul_one]
      exact mul_nonneg C.2 (norm_nonneg _)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, roughModelEval_apply]
      calc ‖(τ 1 : V →L[ℝ] E) (X (x, y))‖
          ≤ ‖(τ 1 : V →L[ℝ] E)‖ * ‖X (x, y)‖ := (τ 1 : V →L[ℝ] E).le_opNorm (X (x, y))
        _ ≤ ‖(τ 1 : V →L[ℝ] E)‖ * ((C : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hX_hol x y) (norm_nonneg _)
        _ = (C : ℝ) * ‖τ 1‖ * dist x y ^ (α : ℝ) := by ring
  · intro x _ y _ a b hba τ hτ
    fin_cases a <;> fin_cases b
    · simp at hba
    · simp at hba
    · have h0 : (τ 0 : E) = 0 := hτ 0 (by decide)
      simp only [Fin.mk_one, Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero, sub_zero,
        roughStructureGroup_apply_zero, h0, zero_add]
      calc ‖(τ 1 : V →L[ℝ] E) (X (y, x))‖
          ≤ ‖(τ 1 : V →L[ℝ] E)‖ * ‖X (y, x)‖ := (τ 1 : V →L[ℝ] E).le_opNorm (X (y, x))
        _ ≤ ‖(τ 1 : V →L[ℝ] E)‖ * ((C : ℝ) * dist y x ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hX_hol y x) (norm_nonneg _)
        _ = (C : ℝ) * ‖τ 1‖ * dist x y ^ (α : ℝ) := by rw [dist_comm y x]; ring
    · simp at hba

/-- **Hairer–Gubinelli Controlled-Path / Modelled-Distribution Equivalence**
(Gubinelli 2004; Hairer 2014, Example 4.13; Friz–Hairer 2020, §13.3): for any $\alpha > 0$, a pair
$(Y, Y')$ satisfies `RoughPath.IsControlledPath α X Y Y'` if and only if its graded lift
`roughControlledLift Y Y'` belongs to Hairer's space $\mathcal{D}^{2\alpha}(\Gamma)$
(`ProbabilityTheory.IsModelledDistributionOn`) on `Set.univ` with homogeneity grading `![0, α]`. -/
theorem isControlledPath_iff_isModelledDistributionOn {T₀ : Type*} {V E : Type u}
    [PseudoMetricSpace T₀] [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : 0 < α) (X : T₀ × T₀ → V) (Y : T₀ → E) (Y' : T₀ → V →L[ℝ] E) :
    IsControlledPath α X Y Y' ↔
      IsModelledDistributionOn (T := RoughModelFiber V E) ![0, (α : ℝ)] Set.univ
        (roughStructureGroup (E := E) X) (2 * (α : ℝ)) (roughControlledLift Y Y') := by
  have hα_real : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα
  constructor
  · rintro ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
    refine ⟨(C₁ : ℝ) + (C₂ : ℝ), add_nonneg C₁.2 C₂.2, fun x _ y _ b _ ↦ ?_⟩
    fin_cases b
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, sub_zero, roughControlledLift_zero,
        roughStructureGroup_apply_zero, roughControlledLift_one]
      rw [sub_add_eq_sub_sub]
      calc ‖Y y - Y x - (Y' x) (X (x, y))‖
          = ‖controlledRemainder X Y Y' (x, y)‖ := rfl
        _ ≤ (C₂ : ℝ) * dist x y ^ ((2 * α : ℝ≥0) : ℝ) := hC₂ x y
        _ = (C₂ : ℝ) * dist x y ^ (2 * (α : ℝ)) := by push_cast; rfl
        _ ≤ ((C₁ : ℝ) + (C₂ : ℝ)) * dist x y ^ (2 * (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left C₁.2)
              (Real.rpow_nonneg dist_nonneg _)
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, roughControlledLift_one,
        roughStructureGroup_apply_one, show 2 * (α : ℝ) - (α : ℝ) = (α : ℝ) by ring]
      exact (hC₁ x y).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right C₂.2)
          (Real.rpow_nonneg dist_nonneg _))
  · rintro ⟨Cf, hCf_nn, hbound⟩
    refine ⟨⟨⟨Cf, hCf_nn⟩, fun s t ↦ ?_⟩, ⟨⟨Cf, hCf_nn⟩, fun s t ↦ ?_⟩⟩
    · have hb1 := hbound s (Set.mem_univ s) t (Set.mem_univ t) 1
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hα_real])
      change ‖Y' t - Y' s‖ ≤ Cf * dist s t ^ (α : ℝ)
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero,
        roughControlledLift_one, roughStructureGroup_apply_one,
        show 2 * (α : ℝ) - (α : ℝ) = (α : ℝ) by ring] using hb1
    · have hb0 := hbound s (Set.mem_univ s) t (Set.mem_univ t) 0
        (by simp only [Matrix.cons_val_zero]; linarith [hα_real])
      simp only [Matrix.cons_val_zero, sub_zero, roughControlledLift_zero,
        roughStructureGroup_apply_zero, roughControlledLift_one] at hb0
      rw [sub_add_eq_sub_sub] at hb0
      change ‖controlledRemainder X Y Y' (s, t)‖ ≤ Cf * dist s t ^ ((2 * α : ℝ≥0) : ℝ)
      simpa only [controlledRemainder_apply, NNReal.coe_mul, NNReal.coe_ofNat] using hb0

end HairerGubinelliBridge

end PaperLib.RoughPath

/-! ### Section 2: Cartan horizontal lift of smooth curves to the orthonormal frame bundle -/

namespace PaperLib.RiemannianGeometry

section HorizontalFrameLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Cartan Horizontal Frame Lift** of a $C^\infty$ curve $\gamma : \mathbb{R} \to M$ starting
from an orthonormal frame $u_0 : V \simeq_{\ell i} T_{\gamma(t_0)} M$ at $t_0$, transporting $u_0$
along $\gamma$ via Levi–Civita `parallelTransport`. -/
@[expose] def horizontalFrameLift {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (t : ℝ) :
    TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x) V where
  proj := γ t
  frame := u₀.trans (parallelTransport hγ t₀ t)

theorem horizontalFrameLift_def {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (t : ℝ) :
    horizontalFrameLift hγ t₀ u₀ t = ⟨γ t, u₀.trans (parallelTransport hγ t₀ t)⟩ := rfl

@[simp, grind =]
theorem horizontalFrameLift_proj {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (t : ℝ) :
    (horizontalFrameLift hγ t₀ u₀ t).proj = γ t := rfl

theorem horizontalFrameLift_frame_apply {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (t : ℝ) (v : V) :
    (horizontalFrameLift hγ t₀ u₀ t).frame v = parallelSection hγ t₀ (u₀ v) t := rfl

@[simp]
theorem horizontalFrameLift_self {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) :
    horizontalFrameLift hγ t₀ u₀ t₀ = ⟨γ t₀, u₀⟩ := by
  rw [horizontalFrameLift_def, TauCeti.OrthonormalFrameBundle.mk_eq_mk_iff, parallelTransport_refl]
  ext v; rfl

/-- Cocycle property of `horizontalFrameLift` along intermediate times $t_0, t_1, t_2$. -/
theorem horizontalFrameLift_trans {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ t₁ t₂ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) :
    horizontalFrameLift hγ t₁ (horizontalFrameLift hγ t₀ u₀ t₁).frame t₂ =
      horizontalFrameLift hγ t₀ u₀ t₂ := by
  apply TauCeti.OrthonormalFrameBundle.mk_eq_mk_iff.mpr
  have htr := parallelTransport_trans hγ t₀ t₁ t₂
  ext v
  exact DFunLike.congr_fun htr (u₀ v)

/-- Right $O(V)$-equivariance of `horizontalFrameLift` under the principal unitary action on
`TauCeti.OrthonormalFrameBundle`. -/
theorem horizontalFrameLift_smul [CompleteSpace V] {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (g : (unitary (V →L[ℝ] V))ᵐᵒᵖ) (t : ℝ) :
    g • horizontalFrameLift hγ t₀ u₀ t =
      horizontalFrameLift hγ t₀ ((Unitary.linearIsometryEquiv g.unop).trans u₀) t := by
  apply TauCeti.OrthonormalFrameBundle.mk_eq_mk_iff.mpr
  ext v; rfl

/-- Every vector $v \in V$ evaluated along `horizontalFrameLift` forms a Levi–Civita parallel
vector field along $\gamma$. -/
theorem alongCurve_horizontalFrameLift_frame {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) (v : V) (t : ℝ) :
    CovariantDerivative.alongCurve (CovariantDerivative.leviCivitaConnection I M) γ
      (fun s ↦ (horizontalFrameLift hγ t₀ u₀ s).frame v) t = 0 :=
  alongCurve_parallelSection hγ t₀ (u₀ v) t

/-- `horizontalFrameLift` defines a continuous path in the frame-bundle topology on
`TauCeti.OrthonormalFrameBundle`. -/
@[fun_prop]
theorem continuous_horizontalFrameLift {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) γ)
    (t₀ : ℝ) (u₀ : V ≃ₗᵢ[ℝ] TangentSpace I (γ t₀)) :
    Continuous (horizontalFrameLift hγ t₀ u₀) := by
  rw [TauCeti.OrthonormalFrameBundle.continuous_iff]
  intro v
  exact (contMDiff_parallelSection hγ t₀ (u₀ v)).continuous

end HorizontalFrameLift

end PaperLib.RiemannianGeometry

/-! ### Section 3: Riemannian Brownian motion and Eells–Elworthy–Malliavin development -/

namespace PaperLib.ProbabilityTheory

section TimeIntegralAdaptation

private lemma nnvolume_Ioc_zero (u : ℝ≥0) :
    nnvolume (Ioc 0 u) = ENNReal.ofReal (u : ℝ) := by
  rw [TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.ofReal_coe_nnreal]

private lemma stronglyAdapted_integral_Iic_nnvolume {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}
    (hY_ad : StronglyAdapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun s ↦ Y s ω)) :
    StronglyAdapted ℱ (fun t ω ↦ ∫ s in Set.Iic t, Y s ω ∂nnvolume) := by
  let A : ℝ≥0 → Ω → ℝ := fun s _ ↦ (s : ℝ)
  have hA_ad : StronglyAdapted ℱ A := fun _ ↦ stronglyMeasurable_const
  have hA_cont : ∀ ω, Continuous (fun s ↦ A s ω) := fun _ ↦ NNReal.continuous_coe
  have hst := hY_ad.stieltjesProcessIntegral hA_ad hY_cont hA_cont
  have heq : (fun t ω ↦ ∫ s in Set.Iic t, Y s ω ∂nnvolume) = stieltjesProcessIntegral Y A := by
    ext t ω
    have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Ioc 0 t) nnvolume :=
      integrableOn_const (hs := by rw [nnvolume_Ioc_zero]; exact ENNReal.ofReal_ne_top)
    have hA_eq : ∀ u ∈ Icc 0 t, A u ω = ∫ _ in Ioc 0 u, (1 : ℝ) ∂nnvolume := by
      intro u _
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc_zero,
        ENNReal.toReal_ofReal u.coe_nonneg]
    rw [stieltjesProcessIntegral_eq_integral_mul Y (b := fun _ _ ↦ (1 : ℝ)) h1 hA_eq]
    simp only [mul_one]
    have hres : nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
      rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    rw [hres]
  rw [heq]; exact hst

end TimeIntegralAdaptation

section RiemannianBrownianMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Riemannian Brownian Motion** on $(M, g)$ starting at $x_0 \in M$ on a filtered probability
space $(\Omega, \mathcal{F}, P)$: an $\mathcal{F}$-adapted sample-continuous process $X$ with
$X_0 = x_0$ $P$-a.s. solving the Stroock–Varadhan martingale problem for the half-Laplace–Beltrami
generator $\frac{1}{2}\Delta_M$ (`TauCeti.Manifold.laplaceBeltrami`) on smooth compactly supported
test functions $f \in C_c^\infty(M)$. -/
@[expose] def IsBorelRiemannianBrownianMotion (x₀ : M)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → M) : Prop :=
  IsProbabilityMeasure P ∧
    Adapted ℱ X ∧
    (∀ ω, Continuous (fun t ↦ X t ω)) ∧
    (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
    ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f → HasCompactSupport f →
      Martingale
        (fun t ω ↦ f (X t ω) - f (X 0 ω) -
          (1 / 2 : ℝ) * ∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume)
        ℱ P

omit [BorelSpace M] in
variable (I) in
theorem isBorelRiemannianBrownianMotion_def (x₀ : M)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X : ℝ≥0 → Ω → M) :
    IsBorelRiemannianBrownianMotion I x₀ ℱ P X =
      (IsProbabilityMeasure P ∧
        Adapted ℱ X ∧
        (∀ ω, Continuous (fun t ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f → HasCompactSupport f →
          Martingale
            (fun t ω ↦ f (X t ω) - f (X 0 ω) -
              (1 / 2 : ℝ) *
                ∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume)
            ℱ P) := rfl

omit [BorelSpace M] in
theorem isBorelRiemannianBrownianMotion_iff {x₀ : M}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℝ≥0 → Ω → M} :
    IsBorelRiemannianBrownianMotion I x₀ ℱ P X ↔
      IsProbabilityMeasure P ∧
        Adapted ℱ X ∧
        (∀ ω, Continuous (fun t ↦ X t ω)) ∧
        (∀ᵐ ω ∂P, X 0 ω = x₀) ∧
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f → HasCompactSupport f →
          Martingale
            (fun t ω ↦ f (X t ω) - f (X 0 ω) -
              (1 / 2 : ℝ) *
                ∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume)
            ℱ P := Iff.rfl

omit [BorelSpace M] in
/-- **Lévy–Harmonic Martingale Property**: composing a Riemannian Brownian motion with any smooth
compactly supported $\Delta_M$-harmonic function ($\Delta_M f \equiv 0$, e.g. locally constant or
harmonic functions on compact components) produces a centered $(\mathcal{F}, P)$-martingale. -/
theorem IsBorelRiemannianBrownianMotion.martingale_of_laplaceBeltrami_eq_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x₀ : M} {X : ℝ≥0 → Ω → M} (hX : IsBorelRiemannianBrownianMotion I x₀ ℱ P X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f)
    (hharm : ∀ x : M, TauCeti.Manifold.laplaceBeltrami I f x = 0) :
    Martingale (fun t ω ↦ f (X t ω) - f (X 0 ω)) ℱ P := by
  simpa [hharm] using hX.2.2.2.2 f hf hsupp

/-- **Dynkin's Formula for Riemannian Brownian Motion**: for every $f \in C_c^\infty(M)$ and
$t \ge 0$, $\mathbb{E}[f(X_t)] = f(x_0) + \frac{1}{2}\mathbb{E}\bigl[\int_0^t \Delta_M f(X_s)\,
\mathrm{d}s\bigr]$. -/
theorem IsBorelRiemannianBrownianMotion.integral_eq_add_half_laplaceBeltrami
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x₀ : M} {X : ℝ≥0 → Ω → M} (hX : IsBorelRiemannianBrownianMotion I x₀ ℱ P X)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hsupp : HasCompactSupport f)
    (t : ℝ≥0) :
    ∫ ω, f (X t ω) ∂P =
      f x₀ + (1 / 2 : ℝ) *
        ∫ ω, (∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume) ∂P := by
  have := hX.1
  have hm := hX.2.2.2.2 f hf hsupp
  have hset := hm.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [Measure.restrict_univ] at hset
  have h0 : ∀ ω, (f (X 0 ω) - f (X 0 ω) -
      (1 / 2 : ℝ) *
        ∫ s in Set.Iic (0 : ℝ≥0), TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume) = 0 := by
    intro ω; simp
  simp only [h0, integral_zero] at hset
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hf.continuous
  have hint_s (s : ℝ≥0) : Integrable (fun ω ↦ f (X s ω)) P :=
    Integrable.of_bound
      (hf.continuous.stronglyMeasurable.comp_measurable
        ((hX.2.1 s).mono (ℱ.le s) le_rfl)).aestronglyMeasurable
      C (.of_forall fun ω ↦ hC (X s ω))
  have hint_diff : Integrable (fun ω ↦ f (X t ω) - f (X 0 ω)) P := (hint_s t).sub (hint_s 0)
  let D : Ω → ℝ :=
    fun ω ↦ ∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f (X s ω) ∂nnvolume
  have hint_halfD : Integrable (fun ω ↦ (1 / 2 : ℝ) * D ω) P := by
    have hsub := hint_diff.sub (hm.integrable t)
    exact hsub.congr (.of_forall fun ω ↦ by dsimp only [Pi.sub_apply, D]; ring)
  have hsplit : ∫ ω, (f (X t ω) - f (X 0 ω) - (1 / 2 : ℝ) * D ω) ∂P =
      (∫ ω, f (X t ω) ∂P) - (∫ ω, f (X 0 ω) ∂P) - (1 / 2 : ℝ) * ∫ ω, D ω ∂P := by
    rw [integral_sub hint_diff hint_halfD, integral_sub (hint_s t) (hint_s 0),
      integral_const_mul]
  have hf0 : ∫ ω, f (X 0 ω) ∂P = f x₀ := by
    have hae : (fun ω ↦ f (X 0 ω)) =ᵐ[P] fun _ ↦ f x₀ :=
      hX.2.2.2.1.mono fun ω hω ↦ congrArg f hω
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  dsimp only [D] at hsplit
  linarith [hset, hsplit, hf0]

end RiemannianBrownianMotion

section HorizontalStochasticDevelopment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Horizontal Stochastic Development** (`IsHorizontalStochasticDevelopment`) on the Riemannian
orthonormal frame bundle `TauCeti.OrthonormalFrameBundle` driven by a $d$-dimensional filtered
Brownian motion $B$: a Borel-adapted, sample-continuous frame process $U_t(\omega) = (X_t(\omega),
e_t(\omega))$ starting at $u_0$ satisfying the Bochner horizontal Laplacian Itô characterization
$F(U_t) - F(U_0) = \sum_{k=0}^{d-1} \int_0^t (H_k F)(U_s)\,\mathrm{d}B_s^k +
\frac{1}{2}\int_0^t \sum_{k=0}^{d-1} (H_k^2 F)(U_s)\,\mathrm{d}s$ for every smooth compactly
supported test function $F \in C_c^\infty(\mathcal{O}(M))$ on the frame bundle. Testing all of
$C_c^\infty(\mathcal{O}(M))$ pins both the horizontal base diffusion and the Levi–Civita stochastic
parallel transport of the orthonormal frame (forbidding arbitrary vertical $O(d)$ rotations). -/
@[expose] def IsHorizontalStochasticDevelopment {d : ℕ}
    (u₀ : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (U : ℝ≥0 → Ω → TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) : Prop :=
  let : MeasurableSpace (TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) := borel _
  Adapted ℱ U ∧
    (∀ ω, Continuous (fun t ↦ U t ω)) ∧
    (∀ᵐ ω ∂P, U 0 ω = u₀) ∧
    (∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)) ∧
    ∀ F : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
        (EuclideanSpace ℝ (Fin d)) → ℝ,
      PaperLib.RiemannianGeometry.IsContMDiffFrameBundle I F → HasCompactSupport F →
      (∀ k : Fin d, BrownianIntegrable ℱ P
        (fun s ω ↦ PaperLib.RiemannianGeometry.frameHorizDeriv I F k (U s ω))) ∧
      ∀ t : ℝ≥0,
        (fun ω ↦ F (U t ω) - F (U 0 ω)) =ᵐ[P] fun ω ↦
          indepMultiIto hB
            (fun k s ω' ↦ PaperLib.RiemannianGeometry.frameHorizDeriv I F k (U s ω')) t ω +
          (1 / 2 : ℝ) *
            ∫ s in Set.Iic t,
              ∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k (U s ω)
                ∂nnvolume

/-- **Eells–Elworthy–Malliavin Projection Theorem**: the basepoint projection
$\pi \circ U$ of any horizontal stochastic development on `TauCeti.OrthonormalFrameBundle` is a
Riemannian Brownian motion on $(M, g)$ starting at $u_0.\mathrm{proj}$. -/
theorem IsHorizontalStochasticDevelopment.isBorelRiemannianBrownianMotion_proj
    [MeasurableSpace M] [BorelSpace M]
    {d : ℕ} {u₀ : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
    {U : ℝ≥0 → Ω → TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))}
    (hU : IsHorizontalStochasticDevelopment I u₀ ℱ P hB U) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := (⊤ : ℕ∞)) (by simp)
    IsBorelRiemannianBrownianMotion I u₀.proj ℱ P (fun t ω ↦ (U t ω).proj) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := (⊤ : ℕ∞)) (by simp)
  let : MeasurableSpace (TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin d))) := borel _
  rcases hU with ⟨hU_ad, hU_cont, hU0, hcB, hdev⟩
  have hX_ad : Adapted ℱ (fun t ω ↦ (U t ω).proj) := by
    intro t
    have hproj_meas : Measurable (TauCeti.OrthonormalFrameBundle.proj :
        TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
          (EuclideanSpace ℝ (Fin d)) → M) := by
      rw [BorelSpace.measurable_eq (α := M)]
      exact TauCeti.OrthonormalFrameBundle.continuous_proj.borel_measurable
    exact hproj_meas.comp (hU_ad t)
  have hX_cont : ∀ ω, Continuous (fun t ↦ (U t ω).proj) := fun ω ↦
    TauCeti.OrthonormalFrameBundle.continuous_proj.comp (hU_cont ω)
  refine ⟨hB.isProbabilityMeasure, hX_ad, hX_cont,
    hU0.mono fun ω hω ↦ congrArg TauCeti.OrthonormalFrameBundle.proj hω,
    fun f hf hsupp ↦ ?_⟩
  obtain ⟨hH, hito⟩ := hdev (fun u ↦ f u.proj)
    (PaperLib.RiemannianGeometry.isContMDiffFrameBundle_comp_proj I hf)
    (PaperLib.RiemannianGeometry.hasCompactSupport_comp_proj I hsupp)
  have hderiv_eq : (fun k s ω' ↦
      PaperLib.RiemannianGeometry.frameHorizDeriv I (fun u ↦ f u.proj) k (U s ω')) =
      fun k s ω' ↦ ⟪TauCeti.Manifold.mgradient I f ((U s ω').proj),
        (U s ω').frame (EuclideanSpace.single k 1)⟫_ℝ := by
    ext k s ω'; exact PaperLib.RiemannianGeometry.frameHorizDeriv_comp_proj I hf (U s ω') k
  have hH' : ∀ k : Fin d, BrownianIntegrable ℱ P
      (fun s ω ↦ ⟪TauCeti.Manifold.mgradient I f ((U s ω).proj),
        (U s ω).frame (EuclideanSpace.single k 1)⟫_ℝ) := fun k ↦ (congrFun hderiv_eq k) ▸ hH k
  have hmart := hB.martingale_indepMultiIto hcB hH'
  have hLB_cont : Continuous (TauCeti.Manifold.laplaceBeltrami I f) :=
    (TauCeti.Manifold.contMDiff_laplaceBeltrami (I := I) (n := 0) (m := 2) (k := 1)
      (by norm_num) (by norm_num) (hf.of_le (by simp))).continuous
  have hdr_ad := stronglyAdapted_integral_Iic_nnvolume
    (fun s ↦ hLB_cont.stronglyMeasurable.comp_measurable (hX_ad s))
    (fun ω ↦ hLB_cont.comp (hX_cont ω))
  have hlhs_ad : StronglyAdapted ℱ (fun t ω ↦ f ((U t ω).proj) - f ((U 0 ω).proj) -
      (1 / 2 : ℝ) *
        ∫ s in Set.Iic t, TauCeti.Manifold.laplaceBeltrami I f ((U s ω).proj) ∂nnvolume) :=
    fun t ↦ ((hf.continuous.stronglyMeasurable.comp_measurable (hX_ad t)).sub
      ((hf.continuous.stronglyMeasurable.comp_measurable (hX_ad 0)).mono
        (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ t)))).sub ((hdr_ad t).const_mul (1 / 2 : ℝ))
  refine hmart.congr hlhs_ad fun t ↦ ?_
  filter_upwards [hito t] with ω hω
  simp_rw [hderiv_eq, PaperLib.RiemannianGeometry.sum_frameHorizSecondDeriv_comp_proj I hf] at hω
  linarith

end HorizontalStochasticDevelopment

section HorizontalDevelopmentWitnesses

/-- **Unconditional Zero-Dimensional Base Case ($d = 0$)**: any initial frame $u_0 \in
\mathcal{O}_{\mathbb{R}^0}(M)$ on a smooth boundaryless Hausdorff Riemannian manifold $(M, g)$
admits an unconditional horizontal stochastic development on `MultiWienerSpace (Fin 0)` via the
constant frame trajectory. -/
theorem exists_horizontalStochasticDevelopment_fin_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I (⊤ : ℕ∞) M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    (u₀ : TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
      (EuclideanSpace ℝ (Fin 0))) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 0 → ℝ≥0 → Ω → ℝ)
      (hB : IsFilteredIndepPreBrownian ℱ B P)
      (U : ℝ≥0 → Ω → TauCeti.OrthonormalFrameBundle ℝ E (fun x : M ↦ TangentSpace I x)
        (EuclideanSpace ℝ (Fin 0))),
      IsHorizontalStochasticDevelopment I u₀ ℱ P hB U := by
  let hB : IsFilteredIndepPreBrownian (multiWienerFiltration (Fin 0))
      (fun k : Fin 0 ↦ multiWienerCoord k) (multiWienerMeasure (Fin 0)) :=
    isFilteredIndepPreBrownian_multiWiener (Fin 0)
  refine ⟨MultiWienerSpace (Fin 0), inferInstance, multiWienerMeasure (Fin 0),
    multiWienerFiltration (Fin 0), fun k ↦ multiWienerCoord k, hB, fun _ _ ↦ u₀,
    fun _ ↦ measurable_const, fun _ ↦ continuous_const, .of_forall fun _ ↦ rfl,
    fun k ↦ Fin.elim0 k, fun F _ _ ↦ ⟨fun k ↦ Fin.elim0 k, fun t ↦ .of_forall fun ω ↦ ?_⟩⟩
  simp only [sub_self, Finset.univ_eq_empty, Finset.sum_empty, integral_zero, mul_zero, add_zero]
  rw [indepMultiIto_apply, Finset.univ_eq_empty, Finset.sum_empty]

private lemma measurable_pi_of_coord {α ι : Type*} {mα : MeasurableSpace α}
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)] {g : α → ∀ i, Y i}
    (hg : ∀ i, Measurable[mα, inferInstance] (fun a ↦ g a i)) :
    Measurable[mα, inferInstance] g := by
  let _ : MeasurableSpace α := mα
  exact measurable_pi_iff.mpr hg

private lemma parallelSection_modelWithCornersSelf {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {γ : ℝ → V}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (⊤ : ℕ∞) γ) (t₀ : ℝ) (w : V) (t : ℝ) :
    _root_.RiemannianGeometry.parallelSection (I := 𝓘(ℝ, V)) hγ t₀ w t = w := by
  let cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, V) V
  have hcov : ∀ x : V, ContMDiffCovariantDerivativeOn V (⊤ : ℕ∞) cov.toFun
      (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x).baseSet :=
    _root_.RiemannianGeometry.leviCivita_contMDiffCovariantDerivativeOn
  have hP_diff : ∀ s : ℝ, DifferentiableAt ℝ
      (Manifold.sectionCoord ℝ γ
        (_root_.RiemannianGeometry.parallelSection (I := 𝓘(ℝ, V)) hγ t₀ w) (γ s)) s := fun s ↦
    TauCeti.Manifold.differentiableAt_sectionCoord γ _
      ((_root_.RiemannianGeometry.contMDiff_parallelSection hγ t₀ w s).mdifferentiableAt
        (by simp))
      (FiberBundle.mem_baseSet_trivializationAt V (TangentSpace 𝓘(ℝ, V)) (γ s))
  let W : ∀ r : ℝ, TangentSpace 𝓘(ℝ, V) (γ r) := fun _ ↦ w
  have hW_diff : ∀ s : ℝ, DifferentiableAt ℝ (Manifold.sectionCoord ℝ γ W (γ s)) s := fun s ↦ by
    have heq : Manifold.sectionCoord ℝ γ W (γ s) = fun _ : ℝ ↦ w := by
      ext r; rw [TauCeti.Manifold.sectionCoord_apply]; simp [W]; rfl
    rw [heq]; exact differentiableAt_const w
  have hW_zero : ∀ s : ℝ, cov.alongCurve γ W s = 0 := by
    intro s
    rw [← CovariantDerivative.alongCurveWithin_univ]
    let σ : Π y : V, TangentSpace 𝓘(ℝ, V) y := fun _ ↦ w
    have hσ_md : MDiffAt (T% σ) (γ s) := by
      rw [mdifferentiableAt_section]
      have hconst : (fun b : V ↦ (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (γ s) ⟨b, σ b⟩).2) =
          fun _ : V ↦ w := funext fun b ↦ by simp [σ]
      rw [hconst]; exact mdifferentiableAt_const
    have hpull' := CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin cov γ
      σ (uniqueDiffOn_univ s (Set.mem_univ s))
      ((hγ s).mdifferentiableAt (by simp)).mdifferentiableWithinAt hσ_md
    rw [Manifold.curveVelocityWithin_univ] at hpull'
    change cov.alongCurveWithin γ (fun x ↦ σ (γ x)) Set.univ s = _ at hpull'
    rw [hpull']
    have hlc := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (F := V)
      (V := σ) (x := γ s) (differentiableAt_const w)
      ((tangentSpaceCastModel 𝓘(ℝ, V) (γ s)) (Manifold.curveVelocity 𝓘(ℝ, V) γ s))
    rw [fderiv_const_apply] at hlc
    dsimp only [cov]
    rw [← ContinuousLinearEquiv.symm_apply_apply (tangentSpaceCastModel 𝓘(ℝ, V) (γ s))
      (Manifold.curveVelocity 𝓘(ℝ, V) γ s)]
    exact (tangentSpaceCastModel 𝓘(ℝ, V) (γ s)).injective (hlc.trans (map_zero _).symm)
  exact CovariantDerivative.eq_of_alongCurve_eq_zero_of_contMDiff cov hcov hγ hP_diff hW_diff
    (fun s ↦ _root_.RiemannianGeometry.alongCurve_parallelSection hγ t₀ w s) hW_zero
    (_root_.RiemannianGeometry.parallelSection_apply_self hγ t₀ w) t

private lemma horizTestLift_frame_modelWithCornersSelf {d : ℕ}
    (u : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x)
      (EuclideanSpace ℝ (Fin d)))
    (k : Fin d) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ((PaperLib.RiemannianGeometry.horizTestLift
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) u k t).frame v :
        EuclideanSpace ℝ (Fin d)) = u.frame v := by
  let I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))
  have h1 := PaperLib.RiemannianGeometry.horizTestLift_frame_apply (I := I) u k t v
  have hzero := PaperLib.RiemannianGeometry.horizTestCurve_zero I u k
  have h2 := parallelSection_modelWithCornersSelf
    (PaperLib.RiemannianGeometry.contMDiff_horizTestCurve I u k) 0 ((hzero.symm ▸ u.frame) v) t
  have h3 : ((hzero.symm ▸ u.frame) v : EuclideanSpace ℝ (Fin d)) = u.frame v := by
    generalize PaperLib.RiemannianGeometry.horizTestCurve I u k 0 = y at hzero
    subst hzero; rfl
  exact h1.trans (h2.trans h3)

/-- **Canonical Flat Euclidean Horizontal Development Witness**: on `EuclideanSpace ℝ (Fin d)`
equipped with its standard flat Riemannian structure `modelWithCornersSelf ℝ _`, for every
initial orthonormal frame $u_0$, the constant-frame Brownian lift
$U_t(\omega) = (u_0.\mathrm{proj} + u_0.\mathrm{frame}(W_t(\omega)),\, u_0.\mathrm{frame})$ on
`MultiWienerSpace (Fin d)` satisfies `IsHorizontalStochasticDevelopment` under standard Lean
axioms. -/
theorem isHorizontalStochasticDevelopment_euclideanSpace (d : ℕ)
    (u₀ : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x)
      (EuclideanSpace ℝ (Fin d))) :
    let V := EuclideanSpace ℝ (Fin d)
    let I := modelWithCornersSelf ℝ V
    let castV : ∀ {x : V}, TangentSpace I x → V := fun z ↦ z
    let U : ℝ≥0 → MultiWienerSpace (Fin d) →
        TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V :=
      fun t ω ↦ ⟨u₀.proj +
        castV (u₀.frame (WithLp.toLp 2 (fun k : Fin d ↦ multiWienerCoord k t ω))), u₀.frame⟩
    IsHorizontalStochasticDevelopment I u₀ (multiWienerFiltration (Fin d))
      (multiWienerMeasure (Fin d)) (isFilteredIndepPreBrownian_multiWiener (Fin d)) U := by
  intro V I castV U
  let ℱ := multiWienerFiltration (Fin d)
  let P := multiWienerMeasure (Fin d)
  let B : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ := fun k ↦ multiWienerCoord k
  let hB : IsFilteredIndepPreBrownian ℱ B P := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hcB : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  let e₀ : V ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := u₀.frame.toLinearEquiv
      norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact u₀.frame.inner_map_map v v }
  let toV : (Fin d → ℝ) ≃L[ℝ] V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
  let X : ℝ≥0 → MultiWienerSpace (Fin d) → V := fun t ω ↦ u₀.proj + e₀ (toV (fun k ↦ B k t ω))
  have hX_ad : Adapted ℱ X := fun t ↦ measurable_const.add
    (e₀.continuous.measurable.comp
      (toV.continuous.measurable.comp (measurable_pi_of_coord fun k ↦ hB.2.2.1 k t)))
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦ continuous_const.add
    (e₀.continuous.comp
      (toV.continuous.comp (continuous_pi fun k ↦ continuous_multiWienerCoord k ω)))
  have hX0 : ∀ ω, X 0 ω = u₀.proj := fun ω ↦ by
    have h0 : (fun k : Fin d ↦ B k 0 ω) = 0 := funext fun k ↦ multiWienerCoord_zero k ω
    simp [X, h0]
  have hX_pred : IsStronglyPredictable ℱ X :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hX_ad t).stronglyMeasurable) hX_cont
  let constFrame : V → TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V :=
    fun x ↦ ⟨x, u₀.frame⟩
  have hconst_cont : Continuous constFrame := by
    rw [TauCeti.OrthonormalFrameBundle.continuous_iff]
    intro v
    exact ((tangentBundleModelSpaceHomeomorph I).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := e₀ v)))).congr fun _ ↦ rfl
  refine ⟨fun t ↦ ?_, fun ω ↦ hconst_cont.comp (hX_cont ω), .of_forall fun ω ↦ ?_, hcB,
    fun F hF_sm hF_supp ↦ ?_⟩
  · let : MeasurableSpace
        (TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V) := borel _
    exact hconst_cont.borel_measurable.comp (BorelSpace.measurable_eq (α := V) ▸ hX_ad t)
  · change constFrame (X 0 ω) = ⟨u₀.proj, u₀.frame⟩; rw [hX0 ω]
  · let g : V → ℝ := fun x ↦ F (constFrame x)
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
      rw [contDiff_iff_contDiffAt]; intro x
      obtain ⟨s, G, hs_open, hx_mem, _, hG_cd, hFG⟩ := hF_sm (constFrame x)
      refine (contMDiff_iff_contDiff.mp
        (hG_cd.comp (contMDiff_id.prodMk
          (contMDiff_const (c := e₀.toContinuousLinearMap))))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hconst_cont.isOpen_preimage s hs_open).mem_nhds hx_mem] with y hy
      have htriv : PaperLib.RiemannianGeometry.frameTrivMap I x (constFrame y) =
          (y, e₀.toContinuousLinearMap) := Prod.ext rfl <| ContinuousLinearMap.ext fun v ↦ by
        rw [PaperLib.RiemannianGeometry.frameTrivMap_snd]; simp; rfl
      exact (hFG (constFrame y) hy).trans (congrArg G htriv)
    have hg_c2 : ContDiff ℝ 2 g := hg_cd.of_le (by norm_num)
    have hg_md : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) g := contMDiff_iff_contDiff.mpr hg_cd
    have hg_supp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
      (hF_supp.isCompact.image TauCeti.OrthonormalFrameBundle.continuous_proj)
      fun x hx ↦ ⟨constFrame x, subset_tsupport F hx, rfl⟩
    have hhor_lift (x : V) (k : Fin d) (t : ℝ) :
        PaperLib.RiemannianGeometry.horizTestLift I (constFrame x) k t =
          constFrame (PaperLib.RiemannianGeometry.horizTestCurve I (constFrame x) k t) :=
      TauCeti.OrthonormalFrameBundle.mk_eq_mk_iff.mpr <| LinearIsometryEquiv.ext fun v ↦
        horizTestLift_frame_modelWithCornersSelf (constFrame x) k t v
    have hderiv_eq (k : Fin d) (x : V) :
        PaperLib.RiemannianGeometry.frameHorizDeriv I F k (constFrame x) =
          fderiv ℝ g x (e₀ (EuclideanSpace.single k 1)) := by
      have h1 : PaperLib.RiemannianGeometry.frameHorizDeriv I F k (constFrame x) =
          PaperLib.RiemannianGeometry.frameHorizDeriv I (fun w ↦ g w.proj) k (constFrame x) :=
        congrArg (fun φ : ℝ → ℝ ↦ deriv φ 0) <| funext fun t ↦
          show F (horizTestLift I (constFrame x) k t) = g (horizTestLift I (constFrame x) k t).proj
            by rw [hhor_lift]
      rw [h1, PaperLib.RiemannianGeometry.frameHorizDeriv_comp_proj I hg_md (constFrame x) k,
        TauCeti.Manifold.inner_mgradient]
      dsimp only [constFrame]
      change (mfderiv I 𝓘(ℝ) g x) (e₀ (EuclideanSpace.single k 1)) = _
      rw [mfderiv_eq_fderiv]; rfl
    have hsum_eq (x : V) :
        ∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k (constFrame x) =
          TauCeti.Manifold.laplaceBeltrami I g x := by
      have hcongr (k : Fin d) :
          PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k (constFrame x) =
            PaperLib.RiemannianGeometry.frameHorizSecondDeriv I
              (fun w ↦ g w.proj) k (constFrame x) :=
        PaperLib.RiemannianGeometry.frameHorizSecondDeriv_congr I k (constFrame x) fun t ↦ by
          rw [hhor_lift]
      simp_rw [hcongr]
      exact PaperLib.RiemannianGeometry.sum_frameHorizSecondDeriv_comp_proj I hg_md (constFrame x)
    let σ : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → V :=
      fun k _ _ ↦ e₀ (EuclideanSpace.single k (1 : ℝ))
    have hσ_bi : ∀ (k j : Fin d), BrownianIntegrable ℱ P (fun s ω ↦ (σ k s ω).ofLp j) :=
      fun k j ↦ ⟨by dsimp only [σ]; exact stronglyMeasurable_const,
        fun _ ↦ by dsimp only [σ]; exact memLp_const _⟩
    have hX_sde : ∀ (T : ℝ≥0) (j : Fin d), ∀ᵐ ω ∂P, ∀ t ≤ T,
        (X t ω).ofLp j = (X 0 ω).ofLp j +
          multiLocalItoIntegral hB (fun k s ω' ↦ (σ k s ω').ofLp j) t ω +
          ∫ _ in Set.Iic t, (0 : V).ofLp j ∂nnvolume := by
      intro T j
      have hloc := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB (fun k ↦ hσ_bi k j)
      have hall_k : ∀ᵐ ω ∂P, ∀ k : Fin d, ∀ t,
          (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun _ _ ↦ (e₀ (EuclideanSpace.single k 1)).ofLp j) t ω =
            (e₀ (EuclideanSpace.single k 1)).ofLp j * (B k t ω - B k 0 ω) := ae_all_iff.mpr
        fun k ↦ (hB.coord_isFilteredPreBrownianReal k).itoIntegral_const_indist (hcB k)
          (ξ := fun _ ↦ (e₀ (EuclideanSpace.single k 1)).ofLp j)
          stronglyMeasurable_const (memLp_const _)
      filter_upwards [hloc, hall_k] with ω hl hk_eq t _
      simp only [PiLp.zero_apply, integral_zero, add_zero, hX0 ω]
      rw [hl t, indepMultiIto_apply]
      have hsum_ito : ∑ k : Fin d, (hB.coord_isFilteredPreBrownianReal k).itoIntegral
            (fun s ω' ↦ (σ k s ω').ofLp j) t ω =
          ∑ k : Fin d, B k t ω * (e₀ (EuclideanSpace.single k 1)).ofLp j :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [hk_eq k t, show B k 0 ω = 0 from multiWienerCoord_zero k ω, sub_zero, mul_comm]
      have htoV : toV (fun k ↦ B k t ω) =
          ∑ k : Fin d, B k t ω • EuclideanSpace.single k (1 : ℝ) := by
        ext i; simp [toV, EuclideanSpace.single, Pi.single_apply, mul_ite]; rfl
      have hlin : (e₀ (toV (fun k ↦ B k t ω))).ofLp j =
          ∑ k : Fin d, B k t ω * (e₀ (EuclideanSpace.single k 1)).ofLp j := by
        rw [htoV, map_sum]; simp_rw [map_smul]; simp [V]
      rw [hsum_ito, ← hlin]; rfl
    obtain ⟨Cg, hCg⟩ := (hg_supp.fderiv ℝ).exists_bound_of_continuous
      (hg_c2.fderiv_right (m := 1) (by norm_num)).continuous
    let H : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → ℝ :=
      fun k s ω ↦ PaperLib.RiemannianGeometry.frameHorizDeriv I F k (U s ω)
    have hH_eq (k : Fin d) (s : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
        H k s ω = fderiv ℝ g (X s ω) (e₀ (EuclideanSpace.single k 1)) := hderiv_eq k (X s ω)
    have hH_bi : ∀ k : Fin d, BrownianIntegrable ℱ P (H k) := fun k ↦ by
      rw [show H k = fun s ω ↦ fderiv ℝ g (X s ω) (e₀ (EuclideanSpace.single k 1)) from
        funext₂ (hH_eq k)]
      have hc_fk : Continuous
          (fun z : V ↦ fderiv ℝ g z (e₀ (EuclideanSpace.single k (1 : ℝ)))) :=
        (ContinuousLinearMap.apply ℝ ℝ (e₀ (EuclideanSpace.single k (1 : ℝ)))).continuous.comp
          (hg_c2.fderiv_right (m := 1) (by norm_num)).continuous
      have hpred : IsStronglyPredictable ℱ
          (fun s ω ↦ fderiv ℝ g (X s ω) (e₀ (EuclideanSpace.single k 1))) := by
        let : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin d)) := ℱ.predictable
        exact hc_fk.stronglyMeasurable.comp_measurable hX_pred.measurable
      refine ⟨hpred, fun S ↦ (memLp_const Cg).mono
        (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun q ↦ ?_)⟩
      have hle := (fderiv ℝ g (X q.1 q.2)).le_opNorm (e₀ (EuclideanSpace.single k (1 : ℝ)))
      have he1 : ‖e₀ (EuclideanSpace.single k (1 : ℝ))‖ ≤ 1 := by
        rw [e₀.norm_map, ← EuclideanSpace.basisFun_apply]
        exact ((EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 k).le
      rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hCg 0))]
      exact hle.trans
        ((mul_le_mul_of_nonneg_left he1 (norm_nonneg _)).trans (by linarith [hCg (X q.1 q.2)]))
    refine ⟨hH_bi, fun t ↦ ?_⟩
    have hito := hB.ito_formula_contDiff_vector_predictable hcB hg_c2 (T := t) (b := 0)
      hX_pred (.of_forall hX_cont) (fun k j ↦ (hσ_bi k j).locallyBrownianIntegrable)
      (fun _ ↦ .of_forall fun _ ↦ integrableOn_zero) (hX_sde t)
    have hloc_H := hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hH_bi
    let b : OrthonormalBasis (Fin d) ℝ V := (EuclideanSpace.basisFun (Fin d) ℝ).map e₀
    have hLB_eq : ∀ z : V,
        (∑ k : Fin d, fderiv ℝ (fderiv ℝ g) z (e₀ (EuclideanSpace.single k (1 : ℝ)))
          (e₀ (EuclideanSpace.single k (1 : ℝ)))) =
          TauCeti.Manifold.laplaceBeltrami I g z := fun z ↦ by
      rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian hg_c2 z,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show b k = e₀ (EuclideanSpace.single k (1 : ℝ)) by
        simp [b, EuclideanSpace.basisFun_apply], iteratedFDeriv_two_apply]; rfl
    filter_upwards [hito, hloc_H] with ω hω hl
    have hω_t := hω t le_rfl
    simp only [Pi.zero_apply, map_zero, zero_add, σ] at hω_t
    have hloc_eq : multiLocalItoIntegral hB
        (fun k s ω' ↦ fderiv ℝ g (X s ω') (e₀ (EuclideanSpace.single k 1))) t ω =
        indepMultiIto hB H t ω := by
      have hfn : (fun k s ω' ↦ fderiv ℝ g (X s ω') (e₀ (EuclideanSpace.single k 1))) = H :=
        funext fun k ↦ funext fun s ↦ funext fun ω' ↦ (hH_eq k s ω').symm
      rw [hfn]; exact hl t
    have hint_eq : ∫ s in Set.Iic t, (1 / 2 : ℝ) * (∑ k : Fin d, fderiv ℝ (fderiv ℝ g) (X s ω)
          (e₀ (EuclideanSpace.single k 1)) (e₀ (EuclideanSpace.single k 1))) ∂nnvolume =
        (1 / 2 : ℝ) * ∫ s in Set.Iic t,
          ∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k (U s ω)
            ∂nnvolume := by
      simp_rw [hLB_eq, ← fun s ↦ hsum_eq (X s ω)]; exact integral_const_mul (1 / 2 : ℝ) _
    change g (X t ω) - g (X 0 ω) = _
    rw [hloc_eq, hint_eq] at hω_t; exact hω_t

/-- **Canonical Flat Euclidean Brownian Witness**: on `EuclideanSpace ℝ (Fin d)` equipped with its
standard flat Riemannian structure `modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))`, the shifted
multidimensional Wiener process $X_t(\omega) = x_0 + W_t(\omega)$ on `MultiWienerSpace (Fin d)`
satisfies `IsBorelRiemannianBrownianMotion` under standard Lean axioms. -/
theorem isBorelRiemannianBrownianMotion_euclideanSpace
    (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let V := EuclideanSpace ℝ (Fin d)
    let X : ℝ≥0 → MultiWienerSpace (Fin d) → V :=
      fun t ω ↦ x₀ + WithLp.toLp 2 (fun k : Fin d ↦ multiWienerCoord k t ω)
    IsBorelRiemannianBrownianMotion (modelWithCornersSelf ℝ V) x₀
      (multiWienerFiltration (Fin d)) (multiWienerMeasure (Fin d)) X := by
  let V := EuclideanSpace ℝ (Fin d)
  let I := modelWithCornersSelf ℝ V
  let refFrame : V ≃ₗᵢ[ℝ] TangentSpace I x₀ :=
    { toLinearEquiv := LinearEquiv.refl ℝ V
      norm_map' := fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl }
  exact (isHorizontalStochasticDevelopment_euclideanSpace d
    ⟨x₀, refFrame⟩).isBorelRiemannianBrownianMotion_proj

/-- **Sharpness Counterexample ($d \ge 1$)**: in positive dimension $d \ge 1$, the deterministic
constant process $X_t(\omega) = x_0$ on `EuclideanSpace ℝ (Fin d)` is adapted, continuous, and
starts at $x_0$, yet is *not* a Riemannian Brownian motion because it violates the half-$\Delta_M$
martingale law on radial bump functions. -/
theorem not_isBorelRiemannianBrownianMotion_const_euclidean {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ IsBorelRiemannianBrownianMotion (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x₀ ℱ P
      (fun _ _ ↦ x₀) := by
  intro hbm
  let V := EuclideanSpace ℝ (Fin d)
  let f : V → ℝ := fun y ↦ (1 - Real.smoothTransition (‖y - x₀‖ ^ 2 - 1)) * ‖y - x₀‖ ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const))).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hf : ContMDiff (modelWithCornersSelf ℝ V) 𝓘(ℝ) (⊤ : ℕ∞) f :=
    contMDiff_iff_contDiff.mpr hf_cd
  have hsupp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ 2) fun y hy ↦ ?_
    rw [Function.mem_support] at hy; by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    have h1 : 1 ≤ ‖y - x₀‖ ^ 2 - 1 := by nlinarith [norm_nonneg (y - x₀)]
    exact hy (by simp [f, Real.smoothTransition.one_of_one_le h1])
  have hloc_eq : f =ᶠ[𝓝 x₀] fun y : V ↦ ‖y - x₀‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hle : ‖y - x₀‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg (y - x₀)]
    simp [f, Real.smoothTransition.zero_of_nonpos hle]
  have hLB_x0 : TauCeti.Manifold.laplaceBeltrami (modelWithCornersSelf ℝ V) f x₀ = 2 * d := by
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian (hf_cd.of_le (by norm_num)) x₀,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
        (EuclideanSpace.basisFun (Fin d) ℝ)]
    dsimp only
    rw [(hloc_eq.iteratedFDeriv ℝ 2).self_of_nhds,
      iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z : V ↦ ‖z‖ ^ 2) 2 x₀ x₀, sub_self]
    have hnorm0 := congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z : V ↦ ‖z‖ ^ 2)
        (EuclideanSpace.basisFun (Fin d) ℝ)) 0
    rw [← hnorm0, ← TauCeti.Manifold.laplaceBeltrami_eq_laplacian (contDiff_norm_sq ℝ) 0,
      TauCeti.Manifold.laplaceBeltrami_norm_sq, finrank_euclideanSpace_fin]
  have hdyn := hbm.integral_eq_add_half_laplaceBeltrami hf hsupp 1
  change ∫ _, f x₀ ∂P = f x₀ + (1 / 2 : ℝ) * ∫ _, (∫ _ in Set.Iic (1 : ℝ≥0),
    TauCeti.Manifold.laplaceBeltrami (modelWithCornersSelf ℝ V) f x₀ ∂nnvolume) ∂P at hdyn
  rw [hLB_x0, show f x₀ = 0 by simp [f], setIntegral_const, Measure.real, TauCeti.nnvolume_Iic]
    at hdyn
  simp only [ENNReal.coe_one, ENNReal.toReal_one, smul_eq_mul, one_mul, integral_const,
    probReal_univ, zero_add] at hdyn
  linarith [show (0 : ℝ) < d from by exact_mod_cast hd]

private lemma exists_unit_vec_inner_lt_one_of_ne_refl {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {R₁ : V ≃ₗᵢ[ℝ] V} (hR₁ : R₁ ≠ LinearIsometryEquiv.refl ℝ V) :
    ∃ e₀ : V, ‖e₀‖ = 1 ∧ ⟪R₁ e₀, e₀⟫_ℝ < 1 := by
  obtain ⟨w, hw⟩ : ∃ w : V, R₁ w ≠ w := by
    by_contra hall; push Not at hall; exact hR₁ (LinearIsometryEquiv.ext hall)
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (map_zero _)
  let e₀ : V := (‖w‖⁻¹) • w
  have he0_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have he0_ne : R₁ e₀ ≠ e₀ := fun heq ↦ hw <| by
    have hw_eq : w = ‖w‖ • e₀ := by
      simp [e₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    conv_lhs => rw [hw_eq, map_smul, heq, ← hw_eq]
  have hsq : 0 < ‖R₁ e₀ - e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he0_ne))
  have hnorm_sq : ‖R₁ e₀ - e₀‖ ^ 2 = 2 - 2 * ⟪R₁ e₀, e₀⟫_ℝ := by
    rw [norm_sub_sq_real, R₁.norm_map, he0_norm, one_pow]; ring
  exact ⟨e₀, he0_norm, by linarith⟩

private lemma contDiff_radialUnitBump {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : V ↦ 1 - Real.smoothTransition (‖z‖ ^ 2 - 1)) :=
  contDiff_const.sub <|
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)

private lemma exists_radialUnitBump_fderiv2_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : V,
      ‖fderiv ℝ (fderiv ℝ (fun z : V ↦ 1 - Real.smoothTransition (‖z‖ ^ 2 - 1))) x‖ ≤ M := by
  let Φ : V → ℝ := fun z ↦ 1 - Real.smoothTransition (‖z‖ ^ 2 - 1)
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_radialUnitBump
  have hcont : Continuous (fun x : V ↦ ‖fderiv ℝ (fderiv ℝ Φ) x‖) :=
    (((hΦ_cd.of_le (by norm_num) : ContDiff ℝ 2 Φ).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) le_rfl).continuous.norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : V) 2
  · exact (norm_norm (fderiv ℝ (fderiv ℝ Φ) x) ▸ hM x hx).trans (le_max_left _ _)
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hloc : Φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy2 : 2 < ‖y‖ := by linarith [norm_sub_norm_le x y, norm_sub_rev x y]
      have h1 : 1 ≤ ‖y‖ ^ 2 - 1 := by nlinarith [norm_nonneg y]
      simp [Φ, Real.smoothTransition.one_of_one_le h1]
    have hloc1 : fderiv ℝ Φ =ᶠ[𝓝 x] 0 :=
      hloc.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq.trans (by simp)
    rw [hloc1.fderiv_eq, Pi.zero_def, fderiv_const_apply]
    refine (ContinuousLinearMap.opNorm_le_iff (le_max_right M 0)).mpr fun v ↦ ?_
    rw [zero_apply]
    exact (ContinuousLinearMap.opNorm_le_iff
      (mul_nonneg (le_max_right M 0) (norm_nonneg v))).mpr fun w ↦ by
      rw [zero_apply, Real.norm_eq_abs, abs_zero]
      exact mul_nonneg (mul_nonneg (le_max_right M 0) (norm_nonneg v)) (norm_nonneg w)

private lemma norm_fderiv2_scaled_comp_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {Φ : V → ℝ} (hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ) {M : ℝ}
    (hM : ∀ x : V, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M) (hM_nn : 0 ≤ M)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (x₀ y : V) :
    ‖fderiv ℝ (fderiv ℝ (fun z : V ↦ Φ (ρ⁻¹ • (z - x₀)))) y‖ ≤ M / ρ ^ 2 := by
  let L : V →L[ℝ] V := ρ⁻¹ • ContinuousLinearMap.id ℝ V
  have hL_norm : ‖L‖ ≤ ρ⁻¹ := by
    rw [ContinuousLinearMap.opNorm_le_iff (inv_nonneg.mpr hρ_pos.le)]
    intro z; simp [L, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
  have ha (z : V) : HasFDerivAt (fun x : V ↦ ρ⁻¹ • (x - x₀)) L z :=
    ((hasFDerivAt_id z).sub_const x₀).const_smul ρ⁻¹
  have hfd1_eq : fderiv ℝ (fun z : V ↦ Φ (ρ⁻¹ • (z - x₀))) =
      fun z : V ↦ (ContinuousLinearMap.compL ℝ V V ℝ).flip L (fderiv ℝ Φ (ρ⁻¹ • (z - x₀))) :=
    funext fun z ↦ ((hΦ_cd.differentiable (by simp) _).hasFDerivAt.comp z (ha z)).fderiv
  have hΦ_fd2 := ((hΦ_cd.of_le (by norm_num) : ContDiff ℝ 2 Φ).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num) (ρ⁻¹ • (y - x₀))
  have hcomp2 : HasFDerivAt (fderiv ℝ (fun z : V ↦ Φ (ρ⁻¹ • (z - x₀))))
      (((ContinuousLinearMap.compL ℝ V V ℝ).flip L).comp
        ((fderiv ℝ (fderiv ℝ Φ) (ρ⁻¹ • (y - x₀))).comp L)) y := by
    rw [hfd1_eq]
    exact ((ContinuousLinearMap.compL ℝ V V ℝ).flip L).hasFDerivAt.comp y
      (hΦ_fd2.hasFDerivAt.comp y (ha y))
  rw [hcomp2.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hflip : ‖(ContinuousLinearMap.compL ℝ V V ℝ).flip L‖ ≤ ‖L‖ := by
    rw [ContinuousLinearMap.opNorm_le_iff (norm_nonneg L)]
    intro T; exact (ContinuousLinearMap.opNorm_comp_le T L).trans (by rw [mul_comm])
  have hcomp_le : ‖(fderiv ℝ (fderiv ℝ Φ) (ρ⁻¹ • (y - x₀))).comp L‖ ≤ M * ρ⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hM _) hL_norm (norm_nonneg _) hM_nn)
  calc ‖(ContinuousLinearMap.compL ℝ V V ℝ).flip L‖ *
        ‖(fderiv ℝ (fderiv ℝ Φ) (ρ⁻¹ • (y - x₀))).comp L‖
      ≤ ρ⁻¹ * (M * ρ⁻¹) := by gcongr; exact hflip.trans hL_norm
    _ = M / ρ ^ 2 := by ring

private lemma abs_sum_frameHorizSecondDeriv_radialInner_le {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {B : ℝ} (hψ_bound : ∀ y, ‖fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B)
    (e₀ v₀ : EuclideanSpace ℝ (Fin d)) (he0 : ‖e₀‖ = 1) (hv0 : ‖v₀‖ = 1)
    (u : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x)
      (EuclideanSpace ℝ (Fin d))) :
    let I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))
    let castV : ∀ {x : EuclideanSpace ℝ (Fin d)},
        TangentSpace I x → EuclideanSpace ℝ (Fin d) := fun z ↦ z
    |∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I
        (fun w ↦ ψ w.proj * ⟪castV (w.frame e₀), v₀⟫_ℝ) k u| ≤ d * B := by
  intro I castV
  let F : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace I x) (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun w ↦ ψ w.proj * ⟪castV (w.frame e₀), v₀⟫_ℝ
  let c : ℝ := ⟪castV (u.frame e₀), v₀⟫_ℝ
  have hc_le : |c| ≤ 1 := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    have hnorm : ‖castV (u.frame e₀)‖ = ‖u.frame e₀‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
    rw [hnorm, u.frame.norm_map e₀, he0, hv0, one_mul]
  have hterm_eq (k : Fin d) :
      PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k u =
        c * PaperLib.RiemannianGeometry.frameHorizSecondDeriv I (fun w ↦ ψ w.proj) k u := by
    have hfn : ∀ t, F (PaperLib.RiemannianGeometry.horizTestLift I u k t) =
        c * ψ (PaperLib.RiemannianGeometry.horizTestLift I u k t).proj := fun t ↦ by
      change ψ (PaperLib.RiemannianGeometry.horizTestLift I u k t).proj *
        ⟪castV ((PaperLib.RiemannianGeometry.horizTestLift I u k t).frame e₀), v₀⟫_ℝ = _
      rw [horizTestLift_frame_modelWithCornersSelf u k t e₀, mul_comm]
    have hct : ContDiffAt ℝ (2 : ℕ)
        (fun t ↦ ψ (PaperLib.RiemannianGeometry.horizTestLift I u k t).proj) 0 := by
      have hcomp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) (⊤ : ℕ∞)
          (fun t ↦ ψ (PaperLib.RiemannianGeometry.horizTestLift I u k t).proj) :=
        (contMDiff_iff_contDiff.mpr hψ_cd).comp
          (PaperLib.RiemannianGeometry.contMDiff_horizTestCurve I u k)
      exact ((contMDiff_iff_contDiff.mp hcomp).of_le (by norm_num)).contDiffAt
    exact (PaperLib.RiemannianGeometry.frameHorizSecondDeriv_congr I k u hfn).trans
      (PaperLib.RiemannianGeometry.frameHorizSecondDeriv_const_mul I c k u hct)
  have hsum_proj := PaperLib.RiemannianGeometry.sum_frameHorizSecondDeriv_comp_proj I
    (contMDiff_iff_contDiff.mpr hψ_cd) u
  change |∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k u| ≤ d * B
  simp_rw [hterm_eq, ← Finset.mul_sum]
  rw [hsum_proj, TauCeti.Manifold.laplaceBeltrami_eq_laplacian (hψ_cd.of_le (by norm_num)) u.proj,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
      (EuclideanSpace.basisFun (Fin d) ℝ), abs_mul]
  have hsum_le : |∑ k : Fin d, iteratedFDeriv ℝ 2 ψ u.proj
      ![(EuclideanSpace.basisFun (Fin d) ℝ) k, (EuclideanSpace.basisFun (Fin d) ℝ) k]| ≤
        d * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 (k : Fin d) : |iteratedFDeriv ℝ 2 ψ u.proj
        ![(EuclideanSpace.basisFun (Fin d) ℝ) k, (EuclideanSpace.basisFun (Fin d) ℝ) k]| ≤ B := by
      rw [iteratedFDeriv_two_apply, ← Real.norm_eq_abs]
      have hk1 : ‖(EuclideanSpace.basisFun (Fin d) ℝ) k‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 k
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans ?_
      simpa [hk1] using hψ_bound u.proj
    exact (Finset.sum_le_sum fun k _ ↦ h1 k).trans (by simp)
  exact (mul_le_mul hc_le hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma isContMDiffFrameBundle_mul_inner {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (e₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    let I := modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))
    let castV : ∀ {x : EuclideanSpace ℝ (Fin d)},
        TangentSpace I x → EuclideanSpace ℝ (Fin d) := fun z ↦ z
    PaperLib.RiemannianGeometry.IsContMDiffFrameBundle I
      (fun u ↦ ψ u.proj * ⟪castV (u.frame e₀), v₀⟫_ℝ) := by
  intro I castV u
  let V := EuclideanSpace ℝ (Fin d)
  let G : V × (V →L[ℝ] V) → ℝ := fun p ↦ ψ p.1 * ⟪p.2 e₀, v₀⟫_ℝ
  have hG_cd : ContMDiff (I.prod 𝓘(ℝ, V →L[ℝ] V)) 𝓘(ℝ) (⊤ : ℕ∞) G :=
    ((contMDiff_iff_contDiff.mpr hψ_cd).comp contMDiff_fst).mul
      ((contMDiff_iff_contDiff.mpr
        (ContDiff.inner ℝ (ContinuousLinearMap.apply ℝ V e₀).contDiff contDiff_const)).comp
          contMDiff_snd)
  refine ⟨Set.univ, G, isOpen_univ, mem_univ u, fun _ _ ↦ trivial, hG_cd, fun w _ ↦ ?_⟩
  have h1 : (PaperLib.RiemannianGeometry.frameTrivMap I u.proj w).2 =
      w.frame.toContinuousLinearMap := by
    rw [PaperLib.RiemannianGeometry.frameTrivMap_snd]
    exact ContinuousLinearMap.ext fun x ↦ by simp; rfl
  dsimp only [G, castV]; rw [PaperLib.RiemannianGeometry.frameTrivMap_fst, h1]; rfl

private lemma hasCompactSupport_scaledRadialUnitBump {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ρ : ℝ} (hρ_pos : 0 < ρ) (x₀ : V) :
    HasCompactSupport (fun y : V ↦ 1 - Real.smoothTransition (‖ρ⁻¹ • (y - x₀)‖ ^ 2 - 1)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (2 * ρ))
    fun y hy ↦ ?_
  rw [Function.mem_support] at hy; by_contra hnot
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
  have hball : 2 < ‖ρ⁻¹ • (y - x₀)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), lt_inv_mul_iff₀ hρ_pos]; linarith
  have h1 : 1 ≤ ‖ρ⁻¹ • (y - x₀)‖ ^ 2 - 1 := by nlinarith [norm_nonneg (ρ⁻¹ • (y - x₀))]
  exact hy (by simp [Real.smoothTransition.one_of_one_le h1])

private lemma spinning_euclidean_integral_false {d : ℕ}
    (u₀ : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x)
      (EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (R : ℝ≥0 → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
    (hU : IsHorizontalStochasticDevelopment (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
      u₀ ℱ P hB (fun t ω ↦ ⟨X t ω, (R t).trans u₀.frame⟩))
    (t₁ : ℝ≥0) (e₀ : EuclideanSpace ℝ (Fin d)) (he0_norm : ‖e₀‖ = 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_nonneg : ∀ z, 0 ≤ ψ z) (hψ_le_one : ∀ z, ψ z ≤ 1)
    (hψ0 : ψ u₀.proj = 1) {Bnd : ℝ}
    (hL_bound : ∀ u, |∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
        (fun w ↦ ψ w.proj *
          ⟪(w.frame e₀ : EuclideanSpace ℝ (Fin d)),
            (u₀.frame e₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ) k u| ≤ Bnd)
    (hBnd_lt : (t₁ : ℝ) * Bnd / 2 < 1 - max ⟪R t₁ e₀, e₀⟫_ℝ 0) : False := by
  let V := EuclideanSpace ℝ (Fin d)
  let I := modelWithCornersSelf ℝ V
  let castV : ∀ {x : V}, TangentSpace I x → V := fun z ↦ z
  have hnorm_tangent : ∀ (x : V) (z : TangentSpace I x), ‖castV z‖ = ‖z‖ := fun x z ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
  let v₀ : V := castV (u₀.frame e₀)
  have hv0_norm : ‖v₀‖ = 1 :=
    (hnorm_tangent u₀.proj (u₀.frame e₀)).trans ((u₀.frame.norm_map e₀).trans he0_norm)
  let U : ℝ≥0 → Ω → TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V :=
    fun t ω ↦ ⟨X t ω, (R t).trans u₀.frame⟩
  let F : TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V → ℝ :=
    fun u ↦ ψ u.proj * ⟪castV (u.frame e₀), v₀⟫_ℝ
  have hF_sm : PaperLib.RiemannianGeometry.IsContMDiffFrameBundle I F :=
    isContMDiffFrameBundle_mul_inner hψ_cd e₀ v₀
  have hF_supp : HasCompactSupport F :=
    (PaperLib.RiemannianGeometry.hasCompactSupport_comp_proj I hψ_supp).mul_right
  let : MeasurableSpace (TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V) :=
    borel _
  rcases hU with ⟨hU_ad, _, hU0, hcB, hdev⟩
  have := hB.isProbabilityMeasure
  obtain ⟨hH, hito⟩ := hdev F hF_sm hF_supp
  have hX_meas (t : ℝ≥0) : Measurable (fun ω ↦ X t ω) := by
    have hproj_meas : Measurable (TauCeti.OrthonormalFrameBundle.proj :
        TauCeti.OrthonormalFrameBundle ℝ V (fun x : V ↦ TangentSpace I x) V → V) :=
      BorelSpace.measurable_eq (α := V) ▸
        TauCeti.OrthonormalFrameBundle.continuous_proj.borel_measurable
    exact hproj_meas.comp ((hU_ad t).mono (ℱ.le t) le_rfl)
  have hF_bound : ∀ t ω, |F (U t ω)| ≤ 1 := fun t ω ↦ by
    have h_in : |⟪castV ((U t ω).frame e₀), v₀⟫_ℝ| ≤ 1 := by
      refine (abs_real_inner_le_norm _ _).trans_eq ?_
      rw [hnorm_tangent (U t ω).proj ((U t ω).frame e₀), (U t ω).frame.norm_map e₀,
        he0_norm, hv0_norm, one_mul]
    calc |F (U t ω)| = ψ (X t ω) * |⟪castV ((U t ω).frame e₀), v₀⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (hψ_nonneg _)]
      _ ≤ 1 * 1 := mul_le_mul (hψ_le_one _) h_in (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hF_int (t : ℝ≥0) : Integrable (fun ω ↦ F (U t ω)) P := by
    have hfun : (fun ω ↦ F (U t ω)) = fun ω ↦ ψ (X t ω) * ⟪castV (u₀.frame (R t e₀)), v₀⟫_ℝ := rfl
    have hmeas : Measurable (fun ω ↦ F (U t ω)) := by
      rw [hfun]; exact (hψ_cd.continuous.measurable.comp (hX_meas t)).mul_const _
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bound t ω)
  have hFU0 : ∫ ω, F (U 0 ω) ∂P = 1 := by
    have hU0_eq : (fun ω ↦ F (U 0 ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := hU0.mono fun ω hω ↦ by
      have hX0 : X 0 ω = u₀.proj := congrArg TauCeti.OrthonormalFrameBundle.proj hω
      dsimp only [F, U]; rw [hX0, hR0, LinearIsometryEquiv.refl_trans]
      have hin0 : ⟪castV (u₀.frame e₀), v₀⟫_ℝ = 1 := by
        change ⟪v₀, v₀⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hv0_norm, one_pow]
      rw [hψ0, hin0, mul_one]
    rw [integral_congr_ae hU0_eq, integral_const, probReal_univ, one_smul]
  have hFUt1 : ∫ ω, F (U t₁ ω) ∂P ≤ max ⟪R t₁ e₀, e₀⟫_ℝ 0 := by
    have hpt : ∀ ω, F (U t₁ ω) ≤ max ⟪R t₁ e₀, e₀⟫_ℝ 0 := fun ω ↦ by
      have hin : ⟪castV ((U t₁ ω).frame e₀), v₀⟫_ℝ = ⟪R t₁ e₀, e₀⟫_ℝ := by
        change @inner ℝ (TangentSpace I u₀.proj) _ (u₀.frame (R t₁ e₀)) (u₀.frame e₀) = _
        exact u₀.frame.inner_map_map (R t₁ e₀) e₀
      dsimp only [F, U] at hin ⊢
      rw [hin]
      exact ((mul_le_mul_of_nonneg_left (le_max_left _ _) (hψ_nonneg _)).trans
        (mul_le_mul (hψ_le_one _) le_rfl (le_max_right _ _) zero_le_one)).trans_eq (one_mul _)
    exact (integral_mono (hF_int t₁) (integrable_const _) hpt).trans_eq (by simp [probReal_univ])
  let H : Fin d → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    PaperLib.RiemannianGeometry.frameHorizDeriv I F k (U s ω)
  let D : Ω → ℝ := fun ω ↦ ∫ s in Set.Iic t₁,
    ∑ k : Fin d, PaperLib.RiemannianGeometry.frameHorizSecondDeriv I F k (U s ω) ∂nnvolume
  have hD_bound : ∀ ω, |(1 / 2 : ℝ) * D ω| ≤ (t₁ : ℝ) * Bnd / 2 := fun ω ↦ by
    have hD_le : ‖D ω‖ ≤ Bnd * nnvolume.real (Set.Iic t₁) :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (by simp [TauCeti.nnvolume_Iic]) fun s _ ↦ hL_bound (U s ω)
    rw [Measure.real, TauCeti.nnvolume_Iic, ENNReal.coe_toReal, Real.norm_eq_abs] at hD_le
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hD_int_eq : ∫ ω, (1 / 2 : ℝ) * D ω ∂P = ∫ ω, F (U t₁ ω) ∂P - 1 := by
    have hH' : ∀ k : Fin d, BrownianIntegrable ℱ P (H k) := hH
    have hae : (fun ω ↦ (1 / 2 : ℝ) * D ω) =ᵐ[P]
        fun ω ↦ (F (U t₁ ω) - F (U 0 ω)) - indepMultiIto hB H t₁ ω :=
      (hito t₁).mono fun ω hω ↦ by dsimp only [D, H] at hω ⊢; linarith
    have h1 : Integrable (fun ω ↦ F (U t₁ ω) - F (U 0 ω)) P := (hF_int t₁).sub (hF_int 0)
    have h2 : Integrable (fun ω ↦ indepMultiIto hB H t₁ ω) P :=
      (hB.memLp_indepMultiIto hcB hH' t₁).integrable one_le_two
    have hI_zero : ∫ ω, indepMultiIto hB H t₁ ω ∂P = 0 :=
      hB.integral_indepMultiIto_eq_zero hcB hH' t₁
    rw [integral_congr_ae hae, integral_sub h1 h2, integral_sub (hF_int t₁) (hF_int 0),
      hFU0, hI_zero, sub_zero]
  have h_abs_int : |∫ ω, F (U t₁ ω) ∂P - 1| ≤ (t₁ : ℝ) * Bnd / 2 := by
    rw [← hD_int_eq]
    simpa [Real.norm_eq_abs, probReal_univ] using MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := P) (f := fun ω ↦ (1 / 2 : ℝ) * D ω) (.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hD_bound ω)
  linarith [hFUt1, h_abs_int, neg_le_abs (∫ ω, F (U t₁ ω) ∂P - 1), hBnd_lt]

private lemma exists_scaledRadialUnitBump_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (c : ℝ) (t₁ : ℝ≥0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ Bnd : ℝ), 0 < ρ ∧ (t₁ : ℝ) * (c * Bnd) / 2 < δ ∧ ∀ x₀ y : V,
      ‖fderiv ℝ (fderiv ℝ (fun z : V ↦
        1 - Real.smoothTransition (‖ρ⁻¹ • (z - x₀)‖ ^ 2 - 1))) y‖ ≤ Bnd := by
  obtain ⟨M, hM_nn, hM⟩ := exists_radialUnitBump_fderiv2_bound (V := V)
  let ρ : ℝ := max 1 (((t₁ : ℝ) * (c * M)) / (2 * δ) + 1)
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ1
  have hρ_bound : (t₁ : ℝ) * (c * (M / ρ ^ 2)) / 2 < δ := by
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
      (by linarith [le_max_right 1 (((t₁ : ℝ) * (c * M)) / (2 * δ) + 1)] :
        ((t₁ : ℝ) * (c * M)) / (2 * δ) < ρ)
    have h_sq : (t₁ : ℝ) * (c * M) < δ * (2 * ρ ^ 2) :=
      (hmul.trans_le (mul_le_mul_of_nonneg_right (le_self_pow₀ hρ1 (by norm_num : (2 : ℕ) ≠ 0))
        (by positivity))).trans_eq (by ring)
    rw [show (t₁ : ℝ) * (c * (M / ρ ^ 2)) / 2 = (t₁ : ℝ) * (c * M) / (2 * ρ ^ 2) by ring,
      div_lt_iff₀ (by positivity)]
    exact h_sq
  exact ⟨ρ, M / ρ ^ 2, hρ_pos, hρ_bound, fun x₀ y ↦
    norm_fderiv2_scaled_comp_le contDiff_radialUnitBump hM hM_nn hρ_pos x₀ y⟩

/-- **Vertical-Spin Rejection ($O(d)$ Gauge Non-Constancy)**: on flat Euclidean space
`EuclideanSpace ℝ (Fin d)` equipped with `modelWithCornersSelf ℝ _`, for any initial frame $u_0$,
any $d$-dimensional filtered Brownian motion $(\Omega, \mathcal{F}, P, B)$, any base process $X$,
and any vertical orthogonal gauge trajectory $R : \mathbb{R}_{\ge 0} \to O(d)$ with $R(0) = I$
and $R(t_1) \ne I$ at some $t_1 \ge 0$, the vertically rotated frame process
$U_t(\omega) = (X_t(\omega),\, u_0.\mathrm{frame} \circ R(t))$ fails to be a horizontal
stochastic development. In particular, in $d = 2$ with $R(\tfrac{\pi}{2} t)$, the base projection
$W_t$ is a Euclidean Brownian motion while the spinning frame violates horizontal parallel
transport. -/
theorem not_isHorizontalStochasticDevelopment_spinning_euclidean {d : ℕ}
    (u₀ : TauCeti.OrthonormalFrameBundle ℝ (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x)
      (EuclideanSpace ℝ (Fin d)))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    {B : Fin d → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (R : ℝ≥0 → (EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)))
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
    (ht₁ : ∃ t₁ : ℝ≥0, R t₁ ≠ LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) :
    ¬ IsHorizontalStochasticDevelopment (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d)))
        u₀ ℱ P hB (fun t ω ↦ ⟨X t ω, (R t).trans u₀.frame⟩) := by
  intro hU
  obtain ⟨t₁, hRt₁⟩ := ht₁
  obtain ⟨e₀, he0_norm, hc₁_lt⟩ := exists_unit_vec_inner_lt_one_of_ne_refl hRt₁
  have hδ : 0 < 1 - max ⟪R t₁ e₀, e₀⟫_ℝ 0 := by linarith [max_lt hc₁_lt zero_lt_one]
  obtain ⟨ρ, Bnd, hρ_pos, hρ_bound, hBnd⟩ :=
    exists_scaledRadialUnitBump_bound (V := EuclideanSpace ℝ (Fin d)) d t₁ hδ
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ 1 - Real.smoothTransition (‖ρ⁻¹ • (y - u₀.proj)‖ ^ 2 - 1)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_radialUnitBump.comp ((contDiff_const (c := ρ⁻¹)).smul (contDiff_id.sub contDiff_const))
  have hψ0 : ψ u₀.proj = 1 := by
    simp [ψ, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  let castV : ∀ {x : EuclideanSpace ℝ (Fin d)},
      TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) x →
        EuclideanSpace ℝ (Fin d) := fun z ↦ z
  have hv0_norm : ‖castV (u₀.frame e₀)‖ = 1 := by
    have hnt : ‖castV (u₀.frame e₀)‖ = ‖u₀.frame e₀‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
    exact hnt.trans ((u₀.frame.norm_map e₀).trans he0_norm)
  exact spinning_euclidean_integral_false u₀ hB X R hR0 hU t₁ e₀ he0_norm hψ_cd
    (hasCompactSupport_scaledRadialUnitBump hρ_pos u₀.proj)
    (fun z ↦ sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (fun z ↦ sub_le_self 1 (Real.smoothTransition.nonneg _)) hψ0
    (fun u ↦ abs_sum_frameHorizSecondDeriv_radialInner_le hψ_cd (hBnd u₀.proj) e₀
      (castV (u₀.frame e₀)) he0_norm hv0_norm u)
    hρ_bound

end HorizontalDevelopmentWitnesses

end PaperLib.ProbabilityTheory
