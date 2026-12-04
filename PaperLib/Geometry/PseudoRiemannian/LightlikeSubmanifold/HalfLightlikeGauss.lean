module

public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeCarrier
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pullback Connections and Gauss–Weingarten Calculus on Smooth Half-Lightlike Submanifolds

This module specializes the general vector-bundle pullback covariant derivative
(`CovariantDerivative.pullback`) along a smooth half-lightlike immersion $\iota : M \to (N,
\overline{g})$ and develops the full Duggal–Bejancu **Gauss–Weingarten operator calculus** for an
arbitrary ambient linear connection $\overline{\nabla}$ on $TN$ (requiring neither metric
compatibility nor torsion-freeness):

1. **Pullback covariant derivative and curvature naturality** (`pullbackConn`,
   `instContMDiffCovariantDerivativePullbackConn`, `curvatureTensor_pullbackConn_apply`): pulls back
   any ambient tangent connection `cov` on `TN` to a `CovariantDerivative` on $\iota^* TN$, proving
   chain-rule compatibility `pullbackConn_comp` on ambient vector fields, `C^∞` regularity over
   Hausdorff `N`, and exact agreement of `(H.pullbackConn cov).curvatureTensor` with the ambient
   curvature tensor evaluated along `mfderiv I J H.imm`.
2. **Induced connection, second fundamental forms, shape operators, and connection `1`-forms**:
   defines `inducedConn` ($\nabla$), `screenConnOp` ($\nabla^*$), `secondFFB` ($B$), `secondFFD`
   ($D$), `screenSecondFFC` ($C$), full tangential shape operators `shapeN` ($A_N : TM \to TM$) and
   `shapeW` ($A_W : TM \to TM$), screen-valued radical shape operator `shapeEStar`
   ($A_E^* : TM \to S(TM)$), and connection `1`-forms `formTau` ($\tau$), `formRho` ($\rho$),
   `formPhi` ($\phi$), `formScreenTransSelf` ($\varepsilon \overline{g}(\overline{\nabla} W, W)$),
   and `formDelta` ($\delta = -\lambda \circ \nabla E$), proving $C^\infty$ smoothness of all
   operators and forms.
3. **The five Gauss–Weingarten decomposition equations**: establishes `gauss_eq`,
   `weingarten_nullTransSec_eq`, `weingarten_screenTransSec_eq_general`, `screen_gauss_eq`, and
   `rad_weingarten_eq`.

## Main declarations

- `Manifold.HalfLightlikeSubmanifold.pullbackConn`,
  `Manifold.HalfLightlikeSubmanifold.pullbackConn_comp`,
  `Manifold.HalfLightlikeSubmanifold.curvatureTensor_pullbackConn_apply`
- `Manifold.HalfLightlikeSubmanifold.inducedConn`,
  `Manifold.HalfLightlikeSubmanifold.screenConnOp`,
  `Manifold.HalfLightlikeSubmanifold.secondFFB`, `Manifold.HalfLightlikeSubmanifold.secondFFD`,
  `Manifold.HalfLightlikeSubmanifold.screenSecondFFC`
- `Manifold.HalfLightlikeSubmanifold.shapeN`, `Manifold.HalfLightlikeSubmanifold.shapeW`,
  `Manifold.HalfLightlikeSubmanifold.shapeEStar`, `Manifold.HalfLightlikeSubmanifold.formTau`,
  `Manifold.HalfLightlikeSubmanifold.formRho`, `Manifold.HalfLightlikeSubmanifold.formPhi`,
  `Manifold.HalfLightlikeSubmanifold.formScreenTransSelf`,
  `Manifold.HalfLightlikeSubmanifold.formDelta`
- `Manifold.HalfLightlikeSubmanifold.gauss_eq`,
  `Manifold.HalfLightlikeSubmanifold.weingarten_nullTransSec_eq`,
  `Manifold.HalfLightlikeSubmanifold.weingarten_screenTransSec_eq_general`,
  `Manifold.HalfLightlikeSubmanifold.screen_gauss_eq`,
  `Manifold.HalfLightlikeSubmanifold.rad_weingarten_eq`
-/

public section

open Bundle CovariantDerivative FiberBundle Function Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Submodule Topology

noncomputable section

namespace Manifold

namespace HalfLightlikeSubmanifold

/-! ### 1. Pullback Connection Along `H.imm` and Curvature Naturality -/

section PullbackConnection
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pullback covariant derivative of an ambient tangent connection `cov` along `H.imm`. -/
def pullbackConn (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) :
    CovariantDerivative I F ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact cov.pullback I H.imm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.pullbackConn cov` as `cov.pullback I H.imm`. -/
theorem pullbackConn_eq_pullback (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) :
    have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
    have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
      TangentBundle.contMDiffVectorBundle
    H.pullbackConn cov = cov.pullback I H.imm := by
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Chain-rule formula for `H.pullbackConn cov` on a pulled-back ambient vector field `σ ∘ H.imm`.
-/
theorem pullbackConn_comp (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {σ : Π z : N, TangentSpace J z} {x : M} (hf : MDifferentiableAt I J H.imm x)
    (hσ : MDiffAt (T% σ) (H.imm x)) :
    H.pullbackConn cov (fun y ↦ σ (H.imm y)) x = (cov σ (H.imm x)).comp (mfderiv I J H.imm x) := by
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact cov.pullback_comp H.imm hf hσ

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Applied chain-rule formula for `H.pullbackConn cov` on `σ ∘ H.imm`. -/
theorem pullbackConn_comp_apply (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {σ : Π z : N, TangentSpace J z} {x : M} (hf : MDifferentiableAt I J H.imm x)
    (hσ : MDiffAt (T% σ) (H.imm x)) (u : TangentSpace I x) :
    H.pullbackConn cov (fun y ↦ σ (H.imm y)) x u = cov σ (H.imm x) (mfderiv I J H.imm x u) :=
  congrArg (fun L ↦ L u) (H.pullbackConn_comp cov hf hσ)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Additivity of `H.pullbackConn cov` on pushed-forward tangent vector fields `Y + Z`. -/
theorem pullbackConn_mfderiv_add_apply
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    id (α := TangentSpace J (H.imm x))
        (H.pullbackConn cov (fun y ↦ mfderiv I J H.imm y ((Y + Z) y)) x u) =
      id (α := TangentSpace J (H.imm x))
          (H.pullbackConn cov (fun y ↦ mfderiv I J H.imm y (Y y)) x u) +
        id (α := TangentSpace J (H.imm x))
          (H.pullbackConn cov (fun y ↦ mfderiv I J H.imm y (Z y)) x u) := by
  let sY : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Y y)
  let sZ : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Z y)
  have hpush : (fun y : M ↦ (mfderiv I J H.imm y ((Y + Z) y) :
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) = sY + sZ :=
    funext fun y ↦ map_add (mfderiv I J H.imm y) (Y y) (Z y)
  have hadd := (H.pullbackConn cov).isCovariantDerivativeOnUniv.add
    (H.mdifferentiableAt_mfderiv_section hY) (H.mdifferentiableAt_mfderiv_section hZ)
  exact congrArg (fun L ↦ id (α := TangentSpace J (H.imm x)) (L u))
    ((congrArg (fun s ↦ H.pullbackConn cov s x) hpush).trans hadd)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Leibniz rule for `H.pullbackConn cov` on pushed-forward scaled vector fields `f • Y`. -/
theorem pullbackConn_mfderiv_smul_apply
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    {f : M → ℝ} {Y : Π y : M, TangentSpace I y} {x : M} (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    id (α := TangentSpace J (H.imm x))
        (H.pullbackConn cov (fun y ↦ mfderiv I J H.imm y ((f • Y) y)) x u) =
      f x • id (α := TangentSpace J (H.imm x))
          (H.pullbackConn cov (fun y ↦ mfderiv I J H.imm y (Y y)) x u) +
        mvfderiv I f x u • mfderiv I J H.imm x (Y x) := by
  let sY : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Y y)
  have hpush : (fun y : M ↦ (mfderiv I J H.imm y ((f • Y) y) :
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) = f • sY :=
    funext fun y ↦ map_smul (mfderiv I J H.imm y) (f y) (Y y)
  have hleb := (H.pullbackConn cov).isCovariantDerivativeOnUniv.leibniz
    (H.mdifferentiableAt_mfderiv_section hY) hf
  exact congrArg (fun L ↦ id (α := TangentSpace J (H.imm x)) (L u))
    ((congrArg (fun s ↦ H.pullbackConn cov s x) hpush).trans hleb)

omit [T2Space M] in
/-- Pulling back a `C^∞` ambient connection on `TN` (over Hausdorff `N`) along `H.imm` yields a
`C^∞` connection on the pullback bundle $\iota^* TN$. -/
instance instContMDiffCovariantDerivativePullbackConn [T2Space N]
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (H.pullbackConn cov) ∞ := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact contMDiffCovariantDerivative_pullback cov H.imm H.imm.contMDiff

/-- **Pullback curvature identity** along `H.imm`: the curvature tensor of `H.pullbackConn cov`
equals the ambient curvature tensor evaluated on `mfderiv I J H.imm x u₁` and
`mfderiv I J H.imm x u₂`. -/
theorem curvatureTensor_pullbackConn_apply [T2Space N]
    (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u₁ u₂ : TangentSpace I x)
    (v : TangentSpace J (H.imm x)) :
    (H.pullbackConn cov).curvatureTensor x u₁ u₂ v =
      cov.curvatureTensor (H.imm x) (mfderiv I J H.imm x u₁) (mfderiv I J H.imm x u₂) v := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : IsManifold J (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact cov.curvatureTensor_pullback_apply H.imm x u₁ u₂ v

end PullbackConnection

/-! ### 2. Gauss–Weingarten Operators, Smoothness, and Decomposition Equations -/

section GaussWeingarten
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))

private lemma contMDiff_clm_of_apply (L : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (hL : ∀ X : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ L x (X x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (L x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]; exact hL

private lemma contMDiff_oneForm_of_apply (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ X : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% X) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro X hX x; rw [contMDiffAt_section_iff]
  simpa [Trivial.fiberBundle_trivializationAt'] using hθ X hX x

private lemma contMDiff_bilin_of_apply
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ∀ X Y : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ B x (X x) (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro X hX
  exact contMDiff_oneForm_of_apply (fun x ↦ B x (X x)) fun Y hY ↦ hB X Y hX hY

/-- **Induced linear connection** $\nabla$ on `TM`, projecting the pullback ambient covariant
derivative `(H.pullbackConn covAmb) (d\iota Y)` tangentially along $\mathrm{tr}(TM)$. -/
def inducedConn : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := (H.ambientTanProj x).comp
    (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x)
  isCovariantDerivativeOnUniv :=
    { add := fun {Y Z x} hY hZ _ ↦ by
        ext u
        exact (congrArg (H.ambientTanProj x)
          (H.pullbackConn_mfderiv_add_apply covAmb hY hZ u)).trans (map_add _ _ _)
      leibniz := fun {Y f x} hY hf _ ↦ by
        ext u
        refine (congrArg (H.ambientTanProj x)
          (H.pullbackConn_mfderiv_smul_apply covAmb hf hY u)).trans ?_
        rw [map_add, map_smul, map_smul, H.ambientTanProj_mfderiv]; rfl }

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.inducedConn covAmb`. -/
theorem inducedConn_def (Y : Π y : M, TangentSpace I y) (x : M) :
    H.inducedConn covAmb Y x = (H.ambientTanProj x).comp
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.inducedConn covAmb` via `H.ambientTanProj` and `H.pullbackConn`. -/
@[grind =] theorem inducedConn_apply (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) : H.inducedConn covAmb Y x u =
      H.ambientTanProj x (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u) := by rfl

/-- Smoothness instance for `H.inducedConn covAmb` whenever `N` is Hausdorff and `covAmb` is `C^∞`.
-/
instance instContMDiffCovariantDerivativeInducedConn [T2Space N]
    [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiffCovariantDerivative (H.inducedConn covAmb) ∞ where
  contMDiff.contMDiff {Y} hY := by
    have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
    have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
    have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
      TangentBundle.contMDiffVectorBundle
    have hY' : CMDiff ∞ (T% Y) := contMDiffOn_univ.mp (hY.of_le (by simp))
    let A : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x →L[ℝ] TangentSpace I x :=
      H.ambientTanProj
    have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] E) x (A x)) :=
      H.contMDiff_ambientTanProj
    let sY : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
      fun y ↦ mfderiv I J H.imm y (Y y)
    have hdY : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (sY x)) :=
      H.contMDiff_mfderiv_section hY'
    have hpb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] F)
          (E := fun y ↦ TangentSpace I y →L[ℝ]
            ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y) x
          (H.pullbackConn covAmb sY x)) := by
      have hdY1 : ContMDiff I (I.prod 𝓘(ℝ, F)) (∞ + 1) (fun x ↦ TotalSpace.mk' F x (sY x)) :=
        by simpa using hdY
      exact contMDiffOn_univ.mp
        (((H.pullbackConn covAmb).contMDiffCovariantDerivativeOn_of_isOpen isOpen_univ).contMDiff
          hdY1.contMDiffOn)
    exact (hA.clm_bundle_comp hpb).contMDiffOn

/-- **Screen connection operator** $(\nabla^*_u Y)_x = P_x(\nabla_u(PY)_x)$ on `M`. -/
def screenConnOp (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    TangentSpace I x :=
  H.screenProj x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unfolded definition of `H.screenConnOp covAmb`. -/
theorem screenConnOp_def (Y : Π y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) :
    H.screenConnOp covAmb Y x u =
      H.screenProj x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem screenProj_screenConnOp (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) :
    H.screenProj x (H.screenConnOp covAmb Y x u) = H.screenConnOp covAmb Y x u :=
  H.screenProj_idem x _

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem radForm_screenConnOp (Y : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) : H.radForm x (H.screenConnOp covAmb Y x u) = 0 :=
  H.radForm_screenProj x _

/-- Smoothness of `H.screenConnOp covAmb Y` applied to smooth `X, Y`. -/
theorem contMDiff_screenConnOp [T2Space N] [ContMDiffCovariantDerivative covAmb ∞]
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun x ↦ H.screenConnOp covAmb Y x (X x))) :=
  H.contMDiff_screenProj.clm_bundle_apply
    ((H.inducedConn covAmb).contMDiff_apply hX (H.contMDiff_screenProj.clm_bundle_apply hY))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma tensorialAt_pair_pullbackConn_mfderiv (x : M) (c : ℝ) (w : TangentSpace J (H.imm x))
    (hortho : ∀ u : TangentSpace I x, gAmb (H.imm x) (mfderiv I J H.imm x u) w = 0) :
    let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
    TensorialAt I E (fun Y ↦ c • ((gAmb (H.imm x)).flip w ∘L
      H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x)) x :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  { add := fun {Y Z} hY hZ ↦ by
      have hlin (v₁ v₂ : TangentSpace J (H.imm x)) :
          c * gAmb (H.imm x) (v₁ + v₂) w =
            c * gAmb (H.imm x) v₁ w + c * gAmb (H.imm x) v₂ w := by
        rw [map_add, add_apply, mul_add]
      ext u
      exact (congrArg (fun v : TangentSpace J (H.imm x) ↦ c * gAmb (H.imm x) v w)
        (H.pullbackConn_mfderiv_add_apply covAmb hY hZ u)).trans (hlin _ _)
    smul := fun {f Y} hf hY ↦ by
      have hlin (r dr : ℝ) (v : TangentSpace J (H.imm x)) (u₀ : TangentSpace I x) :
          c * gAmb (H.imm x) (r • v + dr • mfderiv I J H.imm x u₀) w =
            r * (c * gAmb (H.imm x) v w) := by
        rw [map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply, hortho u₀, smul_zero,
          add_zero, smul_eq_mul]
        ring
      ext u
      exact (congrArg (fun v : TangentSpace J (H.imm x) ↦ c * gAmb (H.imm x) v w)
        (H.pullbackConn_mfderiv_smul_apply covAmb hf hY u)).trans (hlin _ _ _ _) }

private def secondFFBAux (Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  (1 : ℝ) • ((gAmb (H.imm x)).flip (mfderiv I J H.imm x (H.radSec x)) ∘L
    H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma tensorialAt_secondFFBAux (x : M) :
    TensorialAt I E (fun Y ↦ secondFFBAux H covAmb Y x) x :=
  H.tensorialAt_pair_pullbackConn_mfderiv covAmb x 1 (mfderiv I J H.imm x (H.radSec x))
    (H.apply_mfderiv_radSec x)

/-- **Null second fundamental form** $B_x(u, v) = \overline{g}(\overline{\nabla}_u d\iota(V),
d\iota(E_x))$ on `TM`. -/
def secondFFB (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (TensorialAt.mkHom (fun Y ↦ secondFFBAux H covAmb Y x) x
    (tensorialAt_secondFFBAux H covAmb x)).flip

omit [T2Space M] in
/-- Evaluation of `H.secondFFB covAmb` on a vector field `Y` differentiable at `x`. -/
theorem secondFFB_apply_of_mdiffAt {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) : H.secondFFB covAmb x u (Y x) =
      gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u)
        (mfderiv I J H.imm x (H.radSec x)) := by
  simp only [secondFFB, ContinuousLinearMap.flip_apply, TensorialAt.mkHom_apply _ hY,
    secondFFBAux, one_smul]
  rfl

omit [T2Space M] in
/-- Pointwise evaluation of `H.secondFFB covAmb x u v` via `FiberBundle.extend E v`. -/
theorem secondFFB_apply_eq_extend (x : M) (u v : TangentSpace I x) :
    H.secondFFB covAmb x u v =
      gAmb (H.imm x) (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u)
        (mfderiv I J H.imm x (H.radSec x)) := by
  simpa using H.secondFFB_apply_of_mdiffAt covAmb (mdifferentiableAt_extend I E v) u

/-- Smoothness of `H.secondFFB covAmb` on `M`. -/
theorem contMDiff_secondFFB [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      (H.secondFFB covAmb x)) :=
  contMDiff_bilin_of_apply (H.secondFFB covAmb) fun X Y hX hY ↦
    (H.contMDiff_gAmb_apply
      (s₁ := fun y ↦ H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Y z)) y (X y))
      ((H.pullbackConn covAmb).contMDiff_apply hX (H.contMDiff_mfderiv_section hY))
      (H.contMDiff_mfderiv_section H.contMDiff_radSec)).congr fun y ↦
        H.secondFFB_apply_of_mdiffAt covAmb (hY.mdifferentiable (by simp) y) (X y)

private def secondFFDAux (Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  H.screenTransSign • ((gAmb (H.imm x)).flip (H.screenTransSec x) ∘L
    H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x)

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma tensorialAt_secondFFDAux (x : M) :
    TensorialAt I E (fun Y ↦ secondFFDAux H covAmb Y x) x :=
  H.tensorialAt_pair_pullbackConn_mfderiv covAmb x H.screenTransSign (H.screenTransSec x)
    (H.apply_mfderiv_screenTransSec x)

/-- **Screen-transversal second fundamental form**
$D_x(u, v) = \varepsilon \overline{g}(\overline{\nabla}_u d\iota(V), W_x)$ on `TM`. -/
def secondFFD (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (TensorialAt.mkHom (fun Y ↦ secondFFDAux H covAmb Y x) x
    (tensorialAt_secondFFDAux H covAmb x)).flip

omit [T2Space M] in
/-- Evaluation of `H.secondFFD covAmb` on a vector field `Y` differentiable at `x`. -/
theorem secondFFD_apply_of_mdiffAt {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) : H.secondFFD covAmb x u (Y x) =
      H.screenTransSign * gAmb (H.imm x)
        (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u) (H.screenTransSec x) := by
  simp only [secondFFD, ContinuousLinearMap.flip_apply, TensorialAt.mkHom_apply _ hY]
  rfl

omit [T2Space M] in
/-- Pointwise evaluation of `H.secondFFD covAmb x u v` via `FiberBundle.extend E v`. -/
theorem secondFFD_apply_eq_extend (x : M) (u v : TangentSpace I x) :
    H.secondFFD covAmb x u v = H.screenTransSign * gAmb (H.imm x)
      (H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (extend E v y)) x u)
      (H.screenTransSec x) := by
  simpa using H.secondFFD_apply_of_mdiffAt covAmb (mdifferentiableAt_extend I E v) u

/-- Smoothness of `H.secondFFD covAmb` on `M`. -/
theorem contMDiff_secondFFD [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      (H.secondFFD covAmb x)) :=
  contMDiff_bilin_of_apply (H.secondFFD covAmb) fun X Y hX hY ↦
    ((contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := H.screenTransSign)).mul
      (H.contMDiff_gAmb_apply
        (s₁ := fun y ↦ H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Y z)) y (X y))
        ((H.pullbackConn covAmb).contMDiff_apply hX (H.contMDiff_mfderiv_section hY))
        H.contMDiff_screenTransSec)).congr fun y ↦
          H.secondFFD_apply_of_mdiffAt covAmb (hY.mdifferentiable (by simp) y) (X y)

private def screenSecondFFCAux (Y : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  H.radForm x ∘L H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma tensorialAt_screenSecondFFCAux (x : M) :
    TensorialAt I E (fun Y ↦ screenSecondFFCAux H covAmb Y x) x where
  add {Y Z} hY hZ := by
    have hP := H.contMDiff_screenProj.mdifferentiable (by simp) x
    have hadd : (fun y ↦ H.screenProj y ((Y + Z) y)) =
        (fun y ↦ H.screenProj y (Y y)) + (fun y ↦ H.screenProj y (Z y)) :=
      funext fun y ↦ map_add (H.screenProj y) (Y y) (Z y)
    ext u
    have hcov := (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add
      (hP.clm_bundle_apply hY) (hP.clm_bundle_apply hZ)
    change H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y ((Y + Z) y)) x u) =
      H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u) +
        H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Z y)) x u)
    rw [hadd, hcov]; simp [map_add]
  smul {f Y} hf hY := by
    have hP := H.contMDiff_screenProj.mdifferentiable (by simp) x
    have hsmul : (fun y ↦ H.screenProj y ((f • Y) y)) = f • (fun y ↦ H.screenProj y (Y y)) :=
      funext fun y ↦ map_smul (H.screenProj y) (f y) (Y y)
    ext u
    have hcov := (H.inducedConn covAmb).isCovariantDerivativeOnUniv.leibniz
      (hP.clm_bundle_apply hY) hf
    change H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y ((f • Y) y)) x u) =
      f x * H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u)
    rw [hsmul, hcov]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul]
    rw [H.radForm_screenProj, mul_zero, add_zero]

/-- **Screen second fundamental form** $C_x(u, v) = \lambda_x(\nabla_u(PV))$ on `TM`
(satisfying $C_x(u, E_x) = 0$ and $C_x(u, P_x v) = C_x(u, v)$). -/
def screenSecondFFC (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  (TensorialAt.mkHom (fun Y ↦ screenSecondFFCAux H covAmb Y x) x
    (tensorialAt_screenSecondFFCAux H covAmb x)).flip

omit [T2Space M] in
/-- Evaluation of `H.screenSecondFFC covAmb` on a vector field `Y` differentiable at `x`. -/
theorem screenSecondFFC_apply_of_mdiffAt {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    H.screenSecondFFC covAmb x u (Y x) =
      H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u) := by
  simp only [screenSecondFFC, ContinuousLinearMap.flip_apply, TensorialAt.mkHom_apply _ hY]
  rfl

omit [T2Space M] in
/-- Pointwise evaluation of `H.screenSecondFFC covAmb x u v` via `FiberBundle.extend E v`. -/
theorem screenSecondFFC_apply_eq_extend (x : M) (u v : TangentSpace I x) :
    H.screenSecondFFC covAmb x u v =
      H.radForm x (H.inducedConn covAmb (fun y ↦ H.screenProj y (extend E v y)) x u) := by
  simpa using H.screenSecondFFC_apply_of_mdiffAt covAmb (mdifferentiableAt_extend I E v) u

omit [T2Space M] in
@[simp, grind =] theorem screenSecondFFC_radSec_right (x : M) (u : TangentSpace I x) :
    H.screenSecondFFC covAmb x u (H.radSec x) = 0 := by
  rw [H.screenSecondFFC_apply_of_mdiffAt covAmb (H.contMDiff_radSec.mdifferentiable (by simp) x) u]
  have h0 : (fun y ↦ H.screenProj y (H.radSec y)) = 0 := funext H.screenProj_radSec
  rw [h0, (H.inducedConn covAmb).zero, Pi.zero_apply, zero_apply, map_zero]

omit [T2Space M] in
@[simp, grind =] theorem screenSecondFFC_screenProj_right (x : M) (u v : TangentSpace I x) :
    H.screenSecondFFC covAmb x u (H.screenProj x v) = H.screenSecondFFC covAmb x u v := by
  obtain ⟨c, hc⟩ := H.exists_eq_screenProj_add_smul_radSec x v
  conv_rhs => rw [hc]
  simp [map_add, map_smul]

/-- Smoothness of `H.screenSecondFFC covAmb` on `M`. -/
theorem contMDiff_screenSecondFFC [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      (H.screenSecondFFC covAmb x)) :=
  contMDiff_bilin_of_apply (H.screenSecondFFC covAmb) fun X Y hX hY ↦ by
    have hcovPY := (H.inducedConn covAmb).contMDiff_apply hX
      (H.contMDiff_screenProj.clm_bundle_apply hY)
    have hrad := H.contMDiff_radForm.clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hcovPY
    have hfun : ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ H.radForm y (H.inducedConn covAmb (fun z ↦ H.screenProj z (Y z)) y (X y))) :=
      fun x ↦ by
        simpa [Trivial.fiberBundle_trivializationAt'] using
          (contMDiffAt_totalSpace_iff.mp (hrad x)).2
    exact hfun.congr fun y ↦
      H.screenSecondFFC_apply_of_mdiffAt covAmb (hY.mdifferentiable (by simp) y) (X y)

/-- **Null shape operator** $A_N : TM \to TM$, defined tangentially by
$A_N u = -\mathrm{ambientTanProj}(\overline{\nabla}_u N)$. -/
def shapeN (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(H.ambientTanProj x ∘L H.pullbackConn covAmb H.nullTransSec x)

/-- **Screen-transversal shape operator** $A_W : TM \to TM$, defined tangentially by
$A_W u = -\mathrm{ambientTanProj}(\overline{\nabla}_u W)$. -/
def shapeW (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(H.ambientTanProj x ∘L H.pullbackConn covAmb H.screenTransSec x)

/-- **Radical shape operator** $A^*_E : TM \to S(TM)$, defined by
$A^*_E u = -P(\nabla_u E)$. -/
def shapeEStar (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  -(H.screenProj x ∘L H.inducedConn covAmb H.radSec x)

/-- **Null connection `1`-form** $\tau_x(u) = \overline{g}(\overline{\nabla}_u N, d\iota_x E_x)$.
-/
def formTau (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  (gAmb (H.imm x)).flip (mfderiv I J H.imm x (H.radSec x)) ∘L
    H.pullbackConn covAmb H.nullTransSec x

/-- **Mixed transversal `1`-form** $\rho_x(u) = \varepsilon \overline{g}(\overline{\nabla}_u N,
W_x)$. -/
def formRho (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  H.screenTransSign • ((gAmb (H.imm x)).flip (H.screenTransSec x) ∘L
    H.pullbackConn covAmb H.nullTransSec x)

/-- **Mixed screen-transversal `1`-form**
$\phi_x(u) = \overline{g}(\overline{\nabla}_u W, d\iota_x E_x)$. -/
def formPhi (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  (gAmb (H.imm x)).flip (mfderiv I J H.imm x (H.radSec x)) ∘L
    H.pullbackConn covAmb H.screenTransSec x

/-- **Screen-transversal self `1`-form**
$\omega^W_x(u) = \varepsilon \overline{g}(\overline{\nabla}_u W, W_x)$ (vanishing whenever
$\overline{\nabla}$ preserves unit causal length along $W$, including Levi-Civita and
semi-symmetric non-metric connections). -/
def formScreenTransSelf (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
  H.screenTransSign • ((gAmb (H.imm x)).flip (H.screenTransSec x) ∘L
    H.pullbackConn covAmb H.screenTransSec x)

/-- **Radical Weingarten `1`-form** $\delta_x(u) = -\lambda_x(\nabla_u E_x)$ on `TM`. -/
def formDelta (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  -(H.radForm x ∘L H.inducedConn covAmb H.radSec x)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.shapeN covAmb`. -/
theorem shapeN_def (x : M) : H.shapeN covAmb x =
    -(H.ambientTanProj x ∘L H.pullbackConn covAmb H.nullTransSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.shapeN covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem shapeN_apply (x : M) (u : TangentSpace I x) :
    H.shapeN covAmb x u =
      -H.ambientTanProj x (H.pullbackConn covAmb H.nullTransSec x u) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.shapeW covAmb`. -/
theorem shapeW_def (x : M) : H.shapeW covAmb x =
    -(H.ambientTanProj x ∘L H.pullbackConn covAmb H.screenTransSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.shapeW covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem shapeW_apply (x : M) (u : TangentSpace I x) :
    H.shapeW covAmb x u =
      -H.ambientTanProj x (H.pullbackConn covAmb H.screenTransSec x u) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.shapeEStar covAmb`. -/
theorem shapeEStar_def (x : M) : H.shapeEStar covAmb x =
    -(H.screenProj x ∘L H.inducedConn covAmb H.radSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.shapeEStar covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem shapeEStar_apply (x : M) (u : TangentSpace I x) :
    H.shapeEStar covAmb x u = -H.screenProj x (H.inducedConn covAmb H.radSec x u) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem screenProj_shapeEStar (x : M) (u : TangentSpace I x) :
    H.screenProj x (H.shapeEStar covAmb x u) = H.shapeEStar covAmb x u := by
  rw [shapeEStar_apply, map_neg, H.screenProj_idem]

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem radForm_shapeEStar (x : M) (u : TangentSpace I x) :
    H.radForm x (H.shapeEStar covAmb x u) = 0 := by
  rw [shapeEStar_apply, map_neg, H.radForm_screenProj, neg_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.formTau covAmb`. -/
theorem formTau_def (x : M) : H.formTau covAmb x =
    let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
    (gAmb (H.imm x)).flip (mfderiv I J H.imm x (H.radSec x)) ∘L
      H.pullbackConn covAmb H.nullTransSec x := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.formTau covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem formTau_apply (x : M) (u : TangentSpace I x) :
    H.formTau covAmb x u =
      gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u)
        (mfderiv I J H.imm x (H.radSec x)) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.formRho covAmb`. -/
theorem formRho_def (x : M) : H.formRho covAmb x =
    let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
    H.screenTransSign •
      ((gAmb (H.imm x)).flip (H.screenTransSec x) ∘L H.pullbackConn covAmb H.nullTransSec x) := by
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.formRho covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem formRho_apply (x : M) (u : TangentSpace I x) :
    H.formRho covAmb x u = H.screenTransSign *
      gAmb (H.imm x) (H.pullbackConn covAmb H.nullTransSec x u) (H.screenTransSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.formPhi covAmb`. -/
theorem formPhi_def (x : M) : H.formPhi covAmb x =
    let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
    (gAmb (H.imm x)).flip (mfderiv I J H.imm x (H.radSec x)) ∘L
      H.pullbackConn covAmb H.screenTransSec x := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.formPhi covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem formPhi_apply (x : M) (u : TangentSpace I x) :
    H.formPhi covAmb x u =
      gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u)
        (mfderiv I J H.imm x (H.radSec x)) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.formScreenTransSelf covAmb`. -/
theorem formScreenTransSelf_def (x : M) : H.formScreenTransSelf covAmb x =
    let _ := (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).isNormableSpace
    H.screenTransSign • ((gAmb (H.imm x)).flip (H.screenTransSec x) ∘L
      H.pullbackConn covAmb H.screenTransSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.formScreenTransSelf covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem formScreenTransSelf_apply (x : M) (u : TangentSpace I x) :
    H.formScreenTransSelf covAmb x u = H.screenTransSign *
      gAmb (H.imm x) (H.pullbackConn covAmb H.screenTransSec x u) (H.screenTransSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.formDelta covAmb`. -/
theorem formDelta_def (x : M) : H.formDelta covAmb x =
    -(H.radForm x ∘L H.inducedConn covAmb H.radSec x) := by rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.formDelta covAmb` at `u : TangentSpace I x`. -/
@[grind =] theorem formDelta_apply (x : M) (u : TangentSpace I x) :
    H.formDelta covAmb x u = -H.radForm x (H.inducedConn covAmb H.radSec x u) := by rfl

/-- Smoothness of `H.shapeN covAmb`. -/
theorem contMDiff_shapeN [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (H.shapeN covAmb x)) :=
  let A : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x →L[ℝ] TangentSpace I x :=
    H.ambientTanProj
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] E) x (A x)) :=
    H.contMDiff_ambientTanProj
  contMDiff_clm_of_apply (H.shapeN covAmb) fun _ hX ↦
    (hA.clm_bundle_apply
      ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_nullTransSec)).neg_section

/-- Smoothness of `H.shapeW covAmb`. -/
theorem contMDiff_shapeW [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (H.shapeW covAmb x)) :=
  let A : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x →L[ℝ] TangentSpace I x :=
    H.ambientTanProj
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] E) x (A x)) :=
    H.contMDiff_ambientTanProj
  contMDiff_clm_of_apply (H.shapeW covAmb) fun _ hX ↦
    (hA.clm_bundle_apply
      ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_screenTransSec)).neg_section

/-- Smoothness of `H.shapeEStar covAmb`. -/
theorem contMDiff_shapeEStar [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (H.shapeEStar covAmb x)) :=
  contMDiff_clm_of_apply (H.shapeEStar covAmb) fun _ hX ↦
    (H.contMDiff_screenProj.clm_bundle_apply
      ((H.inducedConn covAmb).contMDiff_apply hX H.contMDiff_radSec)).neg_section

/-- Smoothness of `H.formTau covAmb`. -/
theorem contMDiff_formTau [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.formTau covAmb x)) :=
  contMDiff_oneForm_of_apply (H.formTau covAmb) fun X hX ↦
    H.contMDiff_gAmb_apply (s₁ := fun y ↦ H.pullbackConn covAmb H.nullTransSec y (X y))
      ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_nullTransSec)
      (H.contMDiff_mfderiv_section H.contMDiff_radSec)

/-- Smoothness of `H.formRho covAmb`. -/
theorem contMDiff_formRho [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.formRho covAmb x)) :=
  contMDiff_oneForm_of_apply (H.formRho covAmb) fun X hX ↦
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := H.screenTransSign)).mul
      (H.contMDiff_gAmb_apply (s₁ := fun y ↦ H.pullbackConn covAmb H.nullTransSec y (X y))
        ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_nullTransSec)
        H.contMDiff_screenTransSec)

/-- Smoothness of `H.formPhi covAmb`. -/
theorem contMDiff_formPhi [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.formPhi covAmb x)) :=
  contMDiff_oneForm_of_apply (H.formPhi covAmb) fun X hX ↦
    H.contMDiff_gAmb_apply (s₁ := fun y ↦ H.pullbackConn covAmb H.screenTransSec y (X y))
      ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_screenTransSec)
      (H.contMDiff_mfderiv_section H.contMDiff_radSec)

/-- Smoothness of `H.formScreenTransSelf covAmb`. -/
theorem contMDiff_formScreenTransSelf [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.formScreenTransSelf covAmb x)) :=
  contMDiff_oneForm_of_apply (H.formScreenTransSelf covAmb) fun X hX ↦
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := H.screenTransSign)).mul
      (H.contMDiff_gAmb_apply (s₁ := fun y ↦ H.pullbackConn covAmb H.screenTransSec y (X y))
        ((H.pullbackConn covAmb).contMDiff_apply hX H.contMDiff_screenTransSec)
        H.contMDiff_screenTransSec)

/-- Smoothness of `H.formDelta covAmb`. -/
theorem contMDiff_formDelta [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.formDelta covAmb x)) :=
  contMDiff_oneForm_of_apply (H.formDelta covAmb) fun X hX ↦ fun x ↦ by
    have hcov := (H.inducedConn covAmb).contMDiff_apply hX H.contMDiff_radSec
    have hrad := H.contMDiff_radForm.clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hcov
    have hpt : ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ H.radForm y (H.inducedConn covAmb H.radSec y (X y))) x := by
      simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp (hrad x)).2
    exact hpt.neg

/-! ### 3. The Five Gauss–Weingarten Decomposition Equations -/

omit [T2Space M] in
/-- **Gauss formula** on a half-lightlike submanifold:
$\overline{\nabla}_u d\iota(Y) = d\iota_x(\nabla_u Y) + B_x(u, Y_x) N_x + D_x(u, Y_x) W_x$. -/
theorem gauss_eq {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    H.pullbackConn covAmb (fun y ↦ mfderiv I J H.imm y (Y y)) x u =
      mfderiv I J H.imm x (H.inducedConn covAmb Y x u) +
        H.secondFFB covAmb x u (Y x) • H.nullTransSec x +
        H.secondFFD covAmb x u (Y x) • H.screenTransSec x := by
  rw [H.secondFFB_apply_of_mdiffAt covAmb hY u, H.secondFFD_apply_of_mdiffAt covAmb hY u]
  exact H.eq_mfderiv_ambientTanProj_add_transversal x _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Weingarten equation for the canonical null transversal section `N`**:
$\overline{\nabla}_u N = -d\iota_x(A_N u) + \tau_x(u) N_x + \rho_x(u) W_x$. -/
theorem weingarten_nullTransSec_eq (x : M) (u : TangentSpace I x) :
    H.pullbackConn covAmb H.nullTransSec x u =
      -mfderiv I J H.imm x (H.shapeN covAmb x u) +
        H.formTau covAmb x u • H.nullTransSec x +
        H.formRho covAmb x u • H.screenTransSec x := by
  rw [H.shapeN_apply, map_neg, neg_neg, H.formTau_apply, H.formRho_apply]
  exact H.eq_mfderiv_ambientTanProj_add_transversal x _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Weingarten equation for the unit screen-transversal section `W`** (general ambient
connection):
$\overline{\nabla}_u W = -d\iota_x(A_W u) + \phi_x(u) N_x + \omega^W_x(u) W_x$. -/
theorem weingarten_screenTransSec_eq_general (x : M) (u : TangentSpace I x) :
    H.pullbackConn covAmb H.screenTransSec x u =
      -mfderiv I J H.imm x (H.shapeW covAmb x u) +
        H.formPhi covAmb x u • H.nullTransSec x +
        H.formScreenTransSelf covAmb x u • H.screenTransSec x := by
  rw [H.shapeW_apply, map_neg, neg_neg, H.formPhi_apply, H.formScreenTransSelf_apply]
  exact H.eq_mfderiv_ambientTanProj_add_transversal x _

omit [T2Space M] in
/-- **Screen Gauss equation**:
$\nabla_u(PY)_x = \nabla^*_u Y + C_x(u, Y_x) E_x$. -/
theorem screen_gauss_eq {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    H.inducedConn covAmb (fun y ↦ H.screenProj y (Y y)) x u =
      H.screenConnOp covAmb Y x u + H.screenSecondFFC covAmb x u (Y x) • H.radSec x := by
  rw [H.screenSecondFFC_apply_of_mdiffAt covAmb hY u, H.screenConnOp_def]
  exact H.eq_screenProj_add_radForm_smul x _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Radical Weingarten equation**:
$\nabla_u E_x = -A^*_E u - \delta_x(u) E_x$. -/
theorem rad_weingarten_eq (x : M) (u : TangentSpace I x) :
    H.inducedConn covAmb H.radSec x u =
      -H.shapeEStar covAmb x u - H.formDelta covAmb x u • H.radSec x := by
  rw [H.shapeEStar_apply, H.formDelta_apply, neg_neg, neg_smul, sub_neg_eq_add]
  exact H.eq_screenProj_add_radForm_smul x _

end GaussWeingarten

end HalfLightlikeSubmanifold

end Manifold
