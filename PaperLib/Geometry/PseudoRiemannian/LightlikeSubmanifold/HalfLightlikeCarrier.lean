module

public import PaperLib.Geometry.Contact.IndefiniteAlmostContact
public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.NullSplitting
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Smooth Half-Lightlike Submanifolds, Null Transversal Sections, and Screen-Radical Volume

This module develops the global manifold-level carrier and bundle decompositions of codimension-`2`
**half-lightlike submanifolds** $\iota : M \to (N, \overline{g})$ of finite-dimensional
pseudo-Riemannian manifolds:

1. **Smooth half-lightlike submanifold carrier** (`Manifold.HalfLightlikeSubmanifold`): bundles a
   smooth immersion `imm : C^∞⟮I, M; J, N⟯` (`IsImmersion I J ∞ imm`), a smooth nowhere-vanishing
   radical generator `radSec`, a smooth unit screen-transversal section `screenTransSec` of causal
   sign `screenTransSign ∈ {-1, 1}`, and a smooth idempotent screen projection `screenProj`
   assembling at each point `x : M` into a `LinearMap.BilinForm.HalfLightlikeSplitting`
   (`toSplitting`).
2. **Smooth Duggal–Bejancu transversal and projections**: proves `C^∞` smoothness of the induced
   degenerate metric `inducedMetric`, the canonical lightlike transversal section `nullTransSec`
   (`contMDiff_nullTransSec`), the radical `1`-form `radForm` (`contMDiff_radForm`), and the
   ambient tangential projection `ambientTanProj` (`contMDiff_ambientTanProj`).
3. **Canonical screen-radical metric and Borel volume measure**: constructs the smooth
   nondegenerate metric `screenRadMetric` ($g_{\mathrm{sr}} = g + \lambda \otimes \lambda$) on `M`
   together with its orientation-free Borel volume measure `volumeMeasure`.
4. **Ambient Reeb decomposition, screen-change transformations, and explicit constructor**:
   decomposes the Reeb vector field of an ambient `IndefiniteAlmostContactMetric` (`reebA`,
   `reebB`, `reebE`, `reebScreen`), establishes the smooth Duggal–Bejancu screen-change law
   (`changeScreen`, `nullTransSec_changeScreen`), and provides `ofNullTransSec`.

## Main declarations

- `Manifold.HalfLightlikeSubmanifold`, `Manifold.HalfLightlikeSubmanifold.toSplitting`,
  `Manifold.HalfLightlikeSubmanifold.inducedMetric`
- `Manifold.HalfLightlikeSubmanifold.nullTransSec`,
  `Manifold.HalfLightlikeSubmanifold.contMDiff_nullTransSec`,
  `Manifold.HalfLightlikeSubmanifold.radForm`,
  `Manifold.HalfLightlikeSubmanifold.ambientTanProj`
- `Manifold.HalfLightlikeSubmanifold.screenRadMetric`,
  `Manifold.HalfLightlikeSubmanifold.volumeMeasure`
- `Manifold.HalfLightlikeSubmanifold.reebA`, `Manifold.HalfLightlikeSubmanifold.reebB`,
  `Manifold.HalfLightlikeSubmanifold.reebE`, `Manifold.HalfLightlikeSubmanifold.reebScreen`
- `Manifold.HalfLightlikeSubmanifold.changeScreen`,
  `Manifold.HalfLightlikeSubmanifold.nullTransSec_changeScreen`,
  `Manifold.HalfLightlikeSubmanifold.ofNullTransSec`
-/

public section

open Bundle CovariantDerivative FiberBundle Function MeasureTheory Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Matrix Submodule Topology

noncomputable section

namespace Manifold

/-! ### 1. Smooth Half-Lightlike Submanifold Carrier and Pointwise Splitting -/

section Carrier
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  (I : ModelWithCorners ℝ E HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M] {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HN]
  (J : ModelWithCorners ℝ F HN) (N : Type*) [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold J ∞ N] (gAmb : ContMDiffNondegenerateMetric (I := J) (M := N))

/-- A smooth **half-lightlike submanifold** $\iota : M \to (N, \overline{g})$ of codimension `2`
equipped with a smooth radical generator `radSec`, a smooth unit screen-transversal section
`screenTransSec` of causal sign `screenTransSign ∈ {-1, 1}`, and a smooth idempotent screen
projection `screenProj` assembling fiberwise into a `HalfLightlikeSplitting`. -/
structure HalfLightlikeSubmanifold where
  /-- Underlying `C^∞` immersion map $\iota : M \to N$. -/
  imm : C^∞⟮I, M; J, N⟯
  /-- Smooth immersion property of `imm`. -/
  isImmersion : IsImmersion I J ∞ imm
  /-- Smooth nowhere-vanishing radical vector field $E \in \mathfrak{X}(M)$. -/
  radSec : Π x : M, TangentSpace I x
  /-- Smoothness of `radSec`. -/
  contMDiff_radSec : CMDiff ∞ (T% radSec)
  /-- `radSec` vanishes nowhere on `M`. -/
  radSec_ne_zero : ∀ x : M, radSec x ≠ 0
  /-- Smooth unit screen-transversal section $W \in \Gamma(\iota^* TN)$. -/
  screenTransSec : Π x : M, TangentSpace J (imm x)
  /-- Smoothness of `screenTransSec` in the pullback tangent bundle. -/
  contMDiff_screenTransSec : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦
    TotalSpace.mk' F (E := (imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (screenTransSec x))
  /-- Causal sign $\varepsilon = \overline{g}(W, W) \in \{-1, 1\}$ of `screenTransSec`. -/
  screenTransSign : ℝ
  /-- Unit causal sign condition $\varepsilon^2 = 1$. -/
  screenTransSign_sq : screenTransSign ^ 2 = 1
  /-- Normalization $\overline{g}(W_x, W_x) = \varepsilon$ at every `x : M`. -/
  apply_screenTransSec_self : ∀ x : M,
    gAmb (imm x) (screenTransSec x) (screenTransSec x) = screenTransSign
  /-- Smooth fiberwise screen projection $P : TM \to TM$ onto $S(TM)$ along $\mathbb{R}E$. -/
  screenProj : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of `screenProj` as a section of $\mathrm{End}(TM)$. -/
  contMDiff_screenProj : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦
    TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (screenProj x))
  /-- At every `x`, $\mathrm{Rad}(d\iota_x(T_x M)) = \mathbb{R} \cdot d\iota_x(E_x)$. -/
  subspaceRadical_eq_span : ∀ x : M,
    (gAmb (imm x)).toBilinForm.subspaceRadical
      (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x))) =
      ℝ ∙ mfderiv I J imm x (radSec x)
  /-- Direct-sum spanning $\mathbb{R} d\iota_x(E_x) \sqcup d\iota_x(P_x(T_x M)) = d\iota_x(T_x M)$.
  -/
  sup_screen : ∀ x : M,
    (ℝ ∙ mfderiv I J imm x (radSec x)) ⊔
      LinearMap.range ((mfderiv I J imm x).comp (screenProj x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)) =
      LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x))
  /-- Disjointness of $\mathbb{R} d\iota_x(E_x)$ and $d\iota_x(P_x(T_x M))$. -/
  disjoint_screen : ∀ x : M,
    Disjoint (ℝ ∙ mfderiv I J imm x (radSec x))
      (LinearMap.range ((mfderiv I J imm x).comp (screenProj x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)))
  /-- Orthogonality $W_x \in d\iota_x(T_x M)^\perp$. -/
  screenTrans_le_orthogonal : ∀ x : M,
    (ℝ ∙ screenTransSec x) ≤ (gAmb (imm x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)))
  /-- Orthogonal decomposition
  $\mathbb{R} d\iota_x(E_x) \sqcup \mathbb{R} W_x = d\iota_x(T_x M)^\perp$. -/
  sup_screenTrans : ∀ x : M,
    (ℝ ∙ mfderiv I J imm x (radSec x)) ⊔ (ℝ ∙ screenTransSec x) =
      (gAmb (imm x)).toBilinForm.orthogonal
        (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)))
  /-- Kernel condition $P_x(E_x) = 0$. -/
  screenProj_radSec : ∀ x : M, screenProj x (radSec x) = 0
  /-- Idempotence $P_x(P_x u) = P_x u$. -/
  screenProj_idem : ∀ (x : M) (u : TangentSpace I x), screenProj x (screenProj x u) = screenProj x u
end Carrier

namespace HalfLightlikeSubmanifold

section Pointwise
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ∞ M] {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)

/-- Extensionality for `HalfLightlikeSubmanifold`. -/
@[ext (iff := false)]
theorem ext {H₁ H₂ : HalfLightlikeSubmanifold I M J N gAmb} (himm : H₁.imm = H₂.imm)
    (hrad : H₁.radSec = H₂.radSec) (hW : ∀ x, HEq (H₁.screenTransSec x) (H₂.screenTransSec x))
    (hsign : H₁.screenTransSign = H₂.screenTransSign) (hP : H₁.screenProj = H₂.screenProj) :
    H₁ = H₂ := by
  rcases H₁ with ⟨i₁, _, r₁, _, _, w₁, _, s₁, _, _, p₁, _, _, _, _, _, _, _, _⟩
  rcases H₂ with ⟨i₂, _, r₂, _, _, w₂, _, s₂, _, _, p₂, _, _, _, _, _, _, _, _⟩
  dsimp only at himm hrad hW hsign hP
  subst himm; subst hrad; subst hsign; subst hP
  have hw : w₁ = w₂ := funext fun x ↦ eq_of_heq (hW x); subst hw; rfl

/-- Smooth vector bundle instance at order `∞` for the pullback tangent bundle along `H.imm`. -/
instance instContMDiffVectorBundlePullbackTop :
    ContMDiffVectorBundle ∞ F ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) I := by
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  exact ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I H.imm

/-- Smooth vector bundle instance at order `1` for the pullback tangent bundle along `H.imm`. -/
instance instContMDiffVectorBundlePullbackOne :
    ContMDiffVectorBundle 1 F ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
  ContMDiffVectorBundle.of_le (n := ∞) (by simp)

/-- At every point `x : M`, `mfderiv I J H.imm x` has a continuous linear left inverse. -/
theorem isDiffImmersionAt (x : M) : IsDiffImmersionAt I J H.imm x :=
  H.isImmersion.isDiffImmersionAt (by simp) x

/-- At every point `x : M`, `mfderiv I J H.imm x` is injective. -/
theorem mfderiv_injective (x : M) : Injective (mfderiv I J H.imm x) :=
  H.isImmersion.mfderiv_injective (by simp) x

/-- Pointwise pushed-forward radical vector $d\iota_x(E_x)$ is nonzero. -/
theorem mfderiv_radSec_ne_zero (x : M) : mfderiv I J H.imm x (H.radSec x) ≠ 0 :=
  fun h0 ↦ H.radSec_ne_zero x (H.mfderiv_injective x (by simpa using h0))

/-- Pointwise `screenTransSign ≠ 0`. -/
theorem screenTransSign_ne_zero : H.screenTransSign ≠ 0 := fun h0 ↦ by
  have hsq := H.screenTransSign_sq; rw [h0] at hsq; norm_num at hsq

/-- Disjointness of $\mathbb{R} d\iota_x(E_x)$ and $\mathbb{R} W_x$ at `x : M`. -/
theorem disjoint_screenTrans_at (x : M) :
    Disjoint (ℝ ∙ mfderiv I J H.imm x (H.radSec x)) (ℝ ∙ H.screenTransSec x) := by
  rw [Submodule.disjoint_def]; intro v hvE hvW
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvE
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hvW
  have hortho : gAmb (H.imm x) (H.screenTransSec x) (mfderiv I J H.imm x (H.radSec x)) = 0 := by
    rw [gAmb.apply_comm]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp
      (H.screenTrans_le_orthogonal x (Submodule.mem_span_singleton_self _))
      _ (LinearMap.mem_range_self _ (H.radSec x))
  have hpair := congrArg (gAmb (H.imm x) (H.screenTransSec x)) hd
  simp only [map_smul, smul_eq_mul, H.apply_screenTransSec_self x, hortho, mul_zero] at hpair
  rw [← hd, (mul_eq_zero.mp hpair).resolve_right H.screenTransSign_ne_zero, zero_smul]

/-- Pointwise `LinearMap.BilinForm.HalfLightlikeSplitting` induced at `x : M` by `H`. -/
@[expose] def toSplitting (x : M) : (gAmb (H.imm x)).toBilinForm.HalfLightlikeSplitting where
  subspace :=
    LinearMap.range (mfderiv I J H.imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x))
  screen := LinearMap.range ((mfderiv I J H.imm x).comp (H.screenProj x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x))
  screenTrans := ℝ ∙ H.screenTransSec x
  radGen := mfderiv I J H.imm x (H.radSec x)
  screenTransGen := H.screenTransSec x
  isSymm := gAmb.symm (H.imm x)
  nondegenerate := gAmb.nondegenerate (H.imm x)
  radGen_ne_zero := H.mfderiv_radSec_ne_zero x
  subspaceRadical_eq_span := H.subspaceRadical_eq_span x
  screen_le := by rintro _ ⟨u, rfl⟩; exact ⟨H.screenProj x u, rfl⟩
  sup_screen := H.sup_screen x
  disjoint_screen := H.disjoint_screen x
  screenTrans_eq_span := rfl
  screenTrans_le_orthogonal := H.screenTrans_le_orthogonal x
  sup_screenTrans := H.sup_screenTrans x
  disjoint_screenTrans := H.disjoint_screenTrans_at x
  screenTransSign_sq := by
    change (gAmb (H.imm x) (H.screenTransSec x) (H.screenTransSec x)) ^ 2 = 1
    rw [H.apply_screenTransSec_self x]; exact H.screenTransSign_sq

@[simp, grind =] theorem toSplitting_subspace (x : M) : (H.toSplitting x).subspace =
    LinearMap.range (mfderiv I J H.imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) := rfl

@[simp, grind =] theorem toSplitting_screen (x : M) : (H.toSplitting x).screen =
    LinearMap.range ((mfderiv I J H.imm x).comp (H.screenProj x) :
      TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) := rfl

@[simp, grind =] theorem toSplitting_screenTrans (x : M) :
    (H.toSplitting x).screenTrans = ℝ ∙ H.screenTransSec x := rfl

@[simp, grind =] theorem toSplitting_radGen (x : M) :
    (H.toSplitting x).radGen = mfderiv I J H.imm x (H.radSec x) := rfl

@[simp, grind =] theorem toSplitting_screenTransGen (x : M) :
    (H.toSplitting x).screenTransGen = H.screenTransSec x := rfl

/-- Pushing forward a smooth vector field along `H.imm` yields a smooth pullback section. -/
theorem contMDiff_mfderiv_section {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (mfderiv I J H.imm x (Y x))) :=
  (Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
    ⟨contMDiff_id, (H.imm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hY⟩

/-- Differentiability at `x` of the pushed-forward section `y ↦ mfderiv I J H.imm y (Y y)`. -/
theorem mdifferentiableAt_mfderiv_section {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (mfderiv I J H.imm y (Y y))) x := by
  let s : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Y y)
  have himm_tm :=
    (H.imm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).mdifferentiable (by simp)
  have hlift : MDifferentiableAt I (J.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := TangentSpace J) (H.imm y) (s y)) x := (himm_tm _).comp x hY
  change MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) x
  rw [mdifferentiableAt_section]; rw [mdifferentiableAt_totalSpace] at hlift; exact hlift.2

/-- Pairing two smooth sections of the pullback tangent bundle with `gAmb` is smooth. -/
theorem contMDiff_gAmb_apply {s₁ s₂ : Π x : M, TangentSpace J (H.imm x)}
    (hs₁ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (s₁ x)))
    (hs₂ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (s₂ x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ gAmb (H.imm x) (s₁ x) (s₂ x)) := fun x ↦ by
  have hl₁ := ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).comp hs₁) x
  have hl₂ := ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).comp hs₂) x
  have hg := ((gAmb.contMDiff.comp H.imm.contMDiff) x).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Trivial N ℝ) hl₁ hl₂
  simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp hg).2

/-- Pairing two differentiable sections of the pullback tangent bundle with `gAmb` is
differentiable. -/
theorem mdifferentiableAt_gAmb_apply {s₁ s₂ : Π y : M, TangentSpace J (H.imm y)} {x : M}
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y)) x)
    (hs₂ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y))
      x) : MDiffAt (fun y ↦ gAmb (H.imm y) (s₁ y) (s₂ y)) x := by
  have hl₁ : MDifferentiableAt I (J.prod 𝓘(ℝ, F)) (fun y ↦ Pullback.lift H.imm
      (TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₁ y))) x :=
    ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).mdifferentiable (by simp) _).comp x hs₁
  have hl₂ : MDifferentiableAt I (J.prod 𝓘(ℝ, F)) (fun y ↦ Pullback.lift H.imm
      (TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s₂ y))) x :=
    ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).mdifferentiable (by simp) _).comp x hs₂
  have hg := ((gAmb.contMDiff.comp H.imm.contMDiff).mdifferentiable (by simp) x).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Trivial N ℝ) hl₁ hl₂
  rw [mdifferentiableAt_totalSpace] at hg
  simpa [Trivial.fiberBundle_trivializationAt'] using hg.2

/-- **Induced degenerate metric** $g = \iota^* \overline{g}$ on `M`. -/
@[expose] def inducedMetric (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv I J H.imm x)).comp
    ((gAmb (H.imm x)).comp (mfderiv I J H.imm x))

/-- Unapplied definition of `H.inducedMetric`. -/
theorem inducedMetric_def (x : M) : H.inducedMetric x =
    (ContinuousLinearMap.precomp ℝ (mfderiv I J H.imm x)).comp
      ((gAmb (H.imm x)).comp (mfderiv I J H.imm x)) := rfl

/-- Evaluation of `H.inducedMetric` via `gAmb` and `mfderiv I J H.imm`. -/
@[grind =] theorem inducedMetric_apply (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x u v = gAmb (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v) := rfl

/-- Symmetry $g_x(u, v) = g_x(v, u)$ of `inducedMetric`. -/
theorem inducedMetric_comm (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x u v = H.inducedMetric x v u := gAmb.apply_comm (H.imm x) _ _

@[simp, grind =] theorem apply_radSec_mfderiv (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x)) (mfderiv I J H.imm x u) = 0 :=
  (H.toSplitting x).apply_radGen_of_mem_subspace (LinearMap.mem_range_self _ u)

@[simp, grind =] theorem apply_mfderiv_radSec (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x (H.radSec x)) = 0 :=
  (H.toSplitting x).apply_of_mem_subspace_radGen (LinearMap.mem_range_self _ u)

@[simp, grind =] theorem inducedMetric_radSec_left (x : M) (u : TangentSpace I x) :
    H.inducedMetric x (H.radSec x) u = 0 := H.apply_radSec_mfderiv x u

@[simp, grind =] theorem inducedMetric_radSec_right (x : M) (u : TangentSpace I x) :
    H.inducedMetric x u (H.radSec x) = 0 := H.apply_mfderiv_radSec x u

@[simp, grind =] theorem apply_screenTransSec_mfderiv (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (H.screenTransSec x) (mfderiv I J H.imm x u) = 0 :=
  (H.toSplitting x).apply_screenTransGen_of_mem_subspace (LinearMap.mem_range_self _ u)

@[simp, grind =] theorem apply_mfderiv_screenTransSec (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (mfderiv I J H.imm x u) (H.screenTransSec x) = 0 :=
  (H.toSplitting x).apply_of_mem_subspace_screenTransGen (LinearMap.mem_range_self _ u)

/-- Every tangent vector `u` differs from `H.screenProj x u` by a multiple of `H.radSec x`. -/
theorem exists_eq_screenProj_add_smul_radSec (x : M) (u : TangentSpace I x) :
    ∃ c : ℝ, u = H.screenProj x u + c • H.radSec x := by
  have hmem : mfderiv I J H.imm x u ∈ (ℝ ∙ mfderiv I J H.imm x (H.radSec x)) ⊔
      LinearMap.range ((mfderiv I J H.imm x).comp (H.screenProj x) :
        TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) := by rw [H.sup_screen x]; exact ⟨u, rfl⟩
  obtain ⟨r, hr, s, ⟨v, rfl⟩, hrs⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
  have hu : u = c • H.radSec x + H.screenProj x v :=
    H.mfderiv_injective x (by rw [map_add, map_smul]; exact hrs.symm)
  have hPu : H.screenProj x u = H.screenProj x v := by
    rw [hu, map_add, map_smul, H.screenProj_radSec x, smul_zero, zero_add, H.screenProj_idem x v]
  exact ⟨c, by rw [hPu, add_comm]; exact hu⟩

@[simp, grind =] theorem inducedMetric_screenProj_left (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x (H.screenProj x u) v = H.inducedMetric x u v := by
  obtain ⟨c, hc⟩ := H.exists_eq_screenProj_add_smul_radSec x u
  conv_rhs => rw [hc]
  simp [map_add, map_smul]

@[simp, grind =] theorem inducedMetric_screenProj_right (x : M) (u v : TangentSpace I x) :
    H.inducedMetric x u (H.screenProj x v) = H.inducedMetric x u v := by
  rw [H.inducedMetric_comm, H.inducedMetric_screenProj_left, H.inducedMetric_comm]

/-- Pairing two differentiable vector fields on `M` with `inducedMetric` is differentiable. -/
theorem mdifferentiableAt_inducedMetric_apply {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ H.inducedMetric y (Y y) (Z y)) x :=
  H.mdifferentiableAt_gAmb_apply (H.mdifferentiableAt_mfderiv_section hY)
    (H.mdifferentiableAt_mfderiv_section hZ)
end Pointwise

/-! ### 2. Null Transversal Smoothness, Radical `1`-Form, and Screen-Radical Volume -/

section NullTransSmoothness
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Codimension-`2` dimension relation at `x : M` for any half-lightlike submanifold. -/
theorem finrank_add_two_of_point (H : HalfLightlikeSubmanifold I M J N gAmb) (x : M) :
    Module.finrank ℝ E + 2 = Module.finrank ℝ F := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  have hE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
    (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq
  have hinj : Injective (mfderiv I J H.imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) :=
    H.mfderiv_injective x
  have hsub : Module.finrank ℝ (H.toSplitting x).subspace = Module.finrank ℝ E :=
    (LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)).symm.trans hE
  have hcod := (H.toSplitting x).finrank_subspace_add_two
  have hF : Module.finrank ℝ (TangentSpace J (H.imm x)) = Module.finrank ℝ F :=
    (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (H.imm x)).toLinearEquiv.finrank_eq
  omega

private lemma contMDiff_oneForm_of_eval (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (hθ : ∀ Y : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% Y) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro Y hY x; rw [contMDiffAt_section_iff]
  simpa [Trivial.fiberBundle_trivializationAt'] using hθ Y hY x

private lemma contMDiff_bilin_of_eval
    (B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ∀ Y Z : Π x : M, TangentSpace I x,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ B x (Y x) (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro Y hY
  exact contMDiff_oneForm_of_eval (fun x ↦ B x (Y x)) fun Z hZ ↦ hB Y Z hY hZ

variable (H : HalfLightlikeSubmanifold I M J N gAmb)

omit [FiniteDimensional ℝ F] in
/-- Smoothness of `H.inducedMetric` as a section of the bilinear-form bundle on `TM`. -/
theorem contMDiff_inducedMetric : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦
    TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      x (H.inducedMetric x)) :=
  contMDiff_bilin_of_eval H.inducedMetric fun _ _ hY hZ ↦
    H.contMDiff_gAmb_apply (H.contMDiff_mfderiv_section hY) (H.contMDiff_mfderiv_section hZ)

/-- Canonical **null transversal section** $N \in \Gamma(\iota^* TN)$ determined uniquely at every
`x : M` by `(H.toSplitting x).nullTrans`. -/
@[expose] def nullTransSec (x : M) : TangentSpace J (H.imm x) :=
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).nullTrans

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pointwise characterization of `H.nullTransSec` via `(H.toSplitting x).nullTrans`. -/
theorem nullTransSec_def (x : M) :
    have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
      VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
    H.nullTransSec x = (H.toSplitting x).nullTrans := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_nullTransSec_self (x : M) :
    gAmb (H.imm x) (H.nullTransSec x) (H.nullTransSec x) = 0 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_nullTrans_self

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_radSec_nullTransSec (x : M) :
    gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x)) (H.nullTransSec x) = 1 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_radGen_nullTrans

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_nullTransSec_radSec (x : M) :
    gAmb (H.imm x) (H.nullTransSec x) (mfderiv I J H.imm x (H.radSec x)) = 1 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_nullTrans_radGen

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_nullTransSec_screenTransSec (x : M) :
    gAmb (H.imm x) (H.nullTransSec x) (H.screenTransSec x) = 0 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_nullTrans_screenTransGen

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_screenTransSec_nullTransSec (x : M) :
    gAmb (H.imm x) (H.screenTransSec x) (H.nullTransSec x) = 0 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_screenTransGen_nullTrans

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_screenProj_nullTransSec (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (mfderiv I J H.imm x (H.screenProj x u)) (H.nullTransSec x) = 0 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_of_mem_screen_nullTrans ⟨u, rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem apply_nullTransSec_screenProj (x : M) (u : TangentSpace I x) :
    gAmb (H.imm x) (H.nullTransSec x) (mfderiv I J H.imm x (H.screenProj x u)) = 0 :=
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  (H.toSplitting x).apply_nullTrans_of_mem_screen ⟨u, rfl⟩

/-- **Smoothness of the canonical null transversal section** `H.nullTransSec`. -/
theorem contMDiff_nullTransSec : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦
    TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x
      (H.nullTransSec x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  let n₀ : ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x₀ := H.nullTransSec x₀
  obtain ⟨Z₀, hZ₀, hZ₀_x₀⟩ := exists_contMDiff_section_eq I F ∞ n₀
  let μ : Π x : M, TangentSpace I x →L[ℝ] ℝ := fun x ↦
    (gAmb (H.imm x) (Z₀ x)).comp (mfderiv I J H.imm x)
  have hμ_eval (x : M) (u : TangentSpace I x) :
      μ x u = gAmb (H.imm x) (Z₀ x) (mfderiv I J H.imm x u) := rfl
  have hμ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) x (μ x)) :=
    contMDiff_oneForm_of_eval μ fun _ hY ↦
      H.contMDiff_gAmb_apply (s₁ := fun y ↦ Z₀ y) hZ₀ (H.contMDiff_mfderiv_section hY)
  let Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x ↦
    H.inducedMetric x + (μ x).smulRight (μ x)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk'
      (E →L[ℝ] E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
      (Φ x)) :=
    contMDiff_bilin_of_eval Φ fun _ _ hY hZ ↦
      (H.contMDiff_gAmb_apply (H.contMDiff_mfderiv_section hY)
        (H.contMDiff_mfderiv_section hZ)).add
        ((H.contMDiff_gAmb_apply (s₁ := fun y ↦ Z₀ y) hZ₀ (H.contMDiff_mfderiv_section hY)).mul
          (H.contMDiff_gAmb_apply (s₁ := fun y ↦ Z₀ y) hZ₀ (H.contMDiff_mfderiv_section hZ)))
  have hμE_x₀ : μ x₀ (H.radSec x₀) = 1 := by
    rw [hμ_eval, show (Z₀ x₀ : TangentSpace J (H.imm x₀)) = H.nullTransSec x₀ from hZ₀_x₀]
    exact H.apply_nullTransSec_radSec x₀
  have hΦ_eval (x : M) (u v : TangentSpace I x) :
      Φ x u v = H.inducedMetric x u v + μ x u * μ x v := rfl
  have hΦ_inv_x₀ : (Φ x₀).IsInvertible := by
    refine ContinuousLinearMap.isInvertible_of_injective fun u v huv ↦ ?_
    let u' : TangentSpace I x₀ := u
    let v' : TangentSpace I x₀ := v
    let w : TangentSpace I x₀ := u' - v'
    suffices hw0 : w = 0 from sub_eq_zero.mp hw0
    have hu : Φ x₀ w = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    have : FiniteDimensional ℝ (TangentSpace J (H.imm x₀)) :=
      VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x₀)
    have hE : Φ x₀ w (H.radSec x₀) = 0 := by rw [hu, zero_apply]
    rw [hΦ_eval, H.inducedMetric_radSec_right, hμE_x₀, mul_one, zero_add] at hE
    have hscr : ∀ s : (H.toSplitting x₀).screen,
        gAmb (H.imm x₀) (mfderiv I J H.imm x₀ (H.screenProj x₀ w)) s = 0 := by
      rintro ⟨_, ⟨z, rfl⟩⟩
      have hv : Φ x₀ w (H.screenProj x₀ z) = 0 := by rw [hu, zero_apply]
      rw [hΦ_eval, hE, zero_mul, add_zero, ← H.inducedMetric_screenProj_left x₀ w,
        H.inducedMetric_apply] at hv
      exact hv
    have hPu_zero : mfderiv I J H.imm x₀ (H.screenProj x₀ w) = 0 :=
      congrArg Subtype.val <| (H.toSplitting x₀).nondegenerate_restrict_screen.1
        ⟨mfderiv I J H.imm x₀ (H.screenProj x₀ w), ⟨w, rfl⟩⟩ hscr
    have hPu0 : H.screenProj x₀ w = 0 := H.mfderiv_injective x₀ (by simpa using hPu_zero)
    obtain ⟨c, hc⟩ := H.exists_eq_screenProj_add_smul_radSec x₀ w
    rw [hPu0, zero_add] at hc
    have hc0 : c = 0 :=
      (by rw [hc, map_smul, hμE_x₀, smul_eq_mul, mul_one] : μ x₀ w = c).symm.trans hE
    rw [hc, hc0, zero_smul]
  let α : Π x : M, TangentSpace I x →L[ℝ] ℝ := fun x ↦ (μ x).comp (H.screenProj x)
  have hα := hμ.clm_bundle_comp H.contMDiff_screenProj
  let wSec : Π x : M, TangentSpace I x := fun x ↦ H.screenProj x ((Φ x).inverse (α x))
  have hwSec : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (T% wSec) x₀ :=
    (H.contMDiff_screenProj x₀).clm_bundle_apply
      (((hΦ x₀).clm_bundle_inverse hΦ_inv_x₀).clm_bundle_apply (hα x₀))
  let dwSec : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    fun x ↦ mfderiv I J H.imm x (wSec x)
  have hdwSec : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (dwSec x)) x₀ :=
    (Pullback.contMDiffAt_iff H.imm H.imm.contMDiff.contMDiffAt).mpr ⟨contMDiffAt_id,
      ((H.imm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt).comp x₀ hwSec⟩
  let cW : M → ℝ := fun x ↦ H.screenTransSign * gAmb (H.imm x) (Z₀ x) (H.screenTransSec x)
  have hcW : ContMDiff I 𝓘(ℝ) ∞ cW :=
    contMDiff_const.mul (H.contMDiff_gAmb_apply (s₁ := fun y ↦ Z₀ y) hZ₀ H.contMDiff_screenTransSec)
  let wPull : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x := H.screenTransSec
  let Z₁ : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    (Z₀ - dwSec) - cW • wPull
  have hZ₁ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (Z₁ x)) x₀ :=
    ((hZ₀ x₀).sub_section hdwSec).sub_section
      ((hcW x₀).smul_section (H.contMDiff_screenTransSec x₀))
  let μE : M → ℝ := fun x ↦ gAmb (H.imm x) (Z₀ x) (mfderiv I J H.imm x (H.radSec x))
  have hμE_smooth : ContMDiff I 𝓘(ℝ) ∞ μE :=
    H.contMDiff_gAmb_apply (s₁ := fun y ↦ Z₀ y) hZ₀ (H.contMDiff_mfderiv_section H.contMDiff_radSec)
  have hμE_ne : μE x₀ ≠ 0 := by rw [show μE x₀ = 1 from hμE_x₀]; exact one_ne_zero
  let Z' : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    (fun x ↦ (μE x)⁻¹) • Z₁
  have hZ' : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (Z' x)) x₀ :=
    ((hμE_smooth x₀).inv₀ hμE_ne).smul_section hZ₁
  have hgZ' : ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ gAmb (H.imm x) (Z' x) (Z' x)) x₀ := by
    have hl := ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).contMDiffAt).comp x₀ hZ'
    have hg := ((gAmb.contMDiff.comp H.imm.contMDiff) x₀).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Trivial N ℝ) hl hl
    simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp hg).2
  let dRad : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    fun x ↦ mfderiv I J H.imm x (H.radSec x)
  let cN : M → ℝ := fun x ↦ 1 / 2 * gAmb (H.imm x) (Z' x) (Z' x)
  let N_loc : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x := Z' - cN • dRad
  have hN_loc : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (N_loc x)) x₀ :=
    hZ'.sub_section (((contMDiffAt_const (c := (1 / 2 : ℝ))).mul hgZ').smul_section
      (H.contMDiff_mfderiv_section H.contMDiff_radSec x₀))
  refine hN_loc.congr_of_eventuallyEq ?_
  filter_upwards [(hΦ.continuous.continuousAt).eventually_clm_bundle_isInvertible hΦ_inv_x₀,
    hμE_smooth.continuous.continuousAt.eventually_ne hμE_ne] with x hx_inv hx_μ
  apply congrArg (TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  let z₀x : TangentSpace J (H.imm x) := Z₀ x
  let z'x : TangentSpace J (H.imm x) := Z' x
  let nlocx : TangentSpace J (H.imm x) := N_loc x
  have hZ'_val : z'x =
      (μE x)⁻¹ • (z₀x - mfderiv I J H.imm x (wSec x) - cW x • H.screenTransSec x) := rfl
  have hN_Z' : nlocx = z'x - cN x • mfderiv I J H.imm x (H.radSec x) := rfl
  have hN_val : nlocx = (μE x)⁻¹ • (z₀x - mfderiv I J H.imm x (wSec x) - cW x • H.screenTransSec x)
      - cN x • mfderiv I J H.imm x (H.radSec x) := rfl
  have hpairZ' : gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x)) z'x = 1 := by
    rw [hZ'_val]; simp only [map_smul, map_sub, smul_eq_mul, H.apply_radSec_mfderiv,
      gAmb.apply_comm (H.imm x) (mfderiv I J H.imm x (H.radSec x)) (H.screenTransSec x),
      H.apply_screenTransSec_mfderiv, mul_zero, sub_zero]
    rw [gAmb.apply_comm (H.imm x) (mfderiv I J H.imm x (H.radSec x)) z₀x]
    exact inv_mul_cancel₀ hx_μ
  symm; change nlocx = (H.toSplitting x).nullTrans
  refine (H.toSplitting x).nullTrans_unique ?_ ?_ ?_ ?_
  · have hΦ_app : Φ x ((Φ x).inverse (α x)) = α x :=
      ((hx_inv.inverse_apply_eq (x := (Φ x).inverse (α x)) (y := α x)).mp rfl).symm
    have hE_eq : Φ x ((Φ x).inverse (α x)) (H.radSec x) = α x (H.radSec x) :=
      congrArg (fun f : TangentSpace I x →L[ℝ] ℝ ↦ f (H.radSec x)) hΦ_app
    have hαE : α x (H.radSec x) = 0 := by simp [α, H.screenProj_radSec]
    rw [hΦ_eval, hαE, H.inducedMetric_radSec_right, zero_add] at hE_eq
    have hμ_zero : μ x ((Φ x).inverse (α x)) = 0 := (mul_eq_zero.mp hE_eq).resolve_right hx_μ
    rintro _ ⟨v, rfl⟩
    have hv_eq : Φ x ((Φ x).inverse (α x)) (H.screenProj x v) = α x (H.screenProj x v) :=
      congrArg (fun f : TangentSpace I x →L[ℝ] ℝ ↦ f (H.screenProj x v)) hΦ_app
    have hαP : α x (H.screenProj x v) =
        gAmb (H.imm x) z₀x (mfderiv I J H.imm x (H.screenProj x v)) := by
      change μ x (H.screenProj x (H.screenProj x v)) = _; rw [H.screenProj_idem]; rfl
    rw [hΦ_eval, hμ_zero, zero_mul, add_zero, hαP] at hv_eq
    have hw_pair : gAmb (H.imm x) (mfderiv I J H.imm x (wSec x))
        (mfderiv I J H.imm x (H.screenProj x v)) =
        gAmb (H.imm x) z₀x (mfderiv I J H.imm x (H.screenProj x v)) := by
      rw [← H.inducedMetric_apply, H.inducedMetric_screenProj_left]; exact hv_eq
    change gAmb (H.imm x) nlocx (mfderiv I J H.imm x (H.screenProj x v)) = 0; rw [hN_val]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      H.apply_screenTransSec_mfderiv, H.apply_radSec_mfderiv]
    rw [hw_pair]; ring
  · change gAmb (H.imm x) nlocx (H.screenTransSec x) = 0
    have hε : H.screenTransSign * H.screenTransSign = 1 := by simpa [sq] using H.screenTransSign_sq
    rw [hN_val]; simp only [cW, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      H.apply_mfderiv_screenTransSec, H.apply_screenTransSec_self]
    linear_combination -(μE x)⁻¹ * gAmb (H.imm x) z₀x (H.screenTransSec x) * hε
  · change gAmb (H.imm x) (mfderiv I J H.imm x (H.radSec x)) nlocx = 1
    rw [hN_Z', map_sub, map_smul, smul_eq_mul, hpairZ', H.apply_radSec_mfderiv]; ring
  · change gAmb (H.imm x) nlocx nlocx = 0
    have hpairZ'_symm : gAmb (H.imm x) z'x (mfderiv I J H.imm x (H.radSec x)) = 1 := by
      rw [gAmb.apply_comm]; exact hpairZ'
    have hcN_eq : cN x = 1 / 2 * gAmb (H.imm x) z'x z'x := rfl
    rw [hN_Z', hcN_eq]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hpairZ', hpairZ'_symm, H.apply_radSec_mfderiv]
    ring

/-- **Radical `1`-form** $\lambda_x(u) = \overline{g}(N_x, d\iota_x u)$ on `TM`. -/
@[expose] def radForm (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (gAmb (H.imm x) (H.nullTransSec x)).comp (mfderiv I J H.imm x)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unapplied definition of `H.radForm`. -/
theorem radForm_def (x : M) :
    H.radForm x = (gAmb (H.imm x) (H.nullTransSec x)).comp (mfderiv I J H.imm x) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluation of `H.radForm` against `H.nullTransSec`. -/
@[grind =] theorem radForm_apply (x : M) (u : TangentSpace I x) :
    H.radForm x u = gAmb (H.imm x) (H.nullTransSec x) (mfderiv I J H.imm x u) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Symmetric pairing form of `H.radForm`. -/
theorem radForm_apply_symm (x : M) (u : TangentSpace I x) :
    H.radForm x u = gAmb (H.imm x) (mfderiv I J H.imm x u) (H.nullTransSec x) :=
  gAmb.apply_comm (H.imm x) _ _

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem radForm_radSec (x : M) : H.radForm x (H.radSec x) = 1 :=
  H.apply_nullTransSec_radSec x

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem radForm_screenProj (x : M) (u : TangentSpace I x) :
    H.radForm x (H.screenProj x u) = 0 := H.apply_nullTransSec_screenProj x u

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Canonical tangent decomposition $u = P_x u + \lambda_x(u) E_x$ on `T_x M`. -/
theorem eq_screenProj_add_radForm_smul (x : M) (u : TangentSpace I x) :
    u = H.screenProj x u + H.radForm x u • H.radSec x := by
  obtain ⟨c, hc⟩ := H.exists_eq_screenProj_add_smul_radSec x u
  have hc_eq : H.radForm x u = c := by conv_lhs => rw [hc]; simp [map_add, map_smul]
  rw [hc_eq]; exact hc

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Compatibility of `H.screenProj x` with `(H.toSplitting x).screenProj` under `mfderiv`. -/
theorem mfderiv_screenProj_eq (x : M) (u : TangentSpace I x) :
    have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
      VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
    mfderiv I J H.imm x (H.screenProj x u) =
      ((H.toSplitting x).screenProj ⟨mfderiv I J H.imm x u, LinearMap.mem_range_self _ u⟩ :
        TangentSpace J (H.imm x)) := by
  intro _; rw [(H.toSplitting x).screenProj_apply, (H.toSplitting x).radForm_apply]
  have h := congrArg (mfderiv I J H.imm x) (H.eq_screenProj_add_radForm_smul x u)
  rw [map_add, map_smul, H.radForm_apply_symm] at h; exact eq_sub_of_add_eq h.symm

/-- Smoothness of `H.radForm` as a section of $T^*M$. -/
theorem contMDiff_radForm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦
    TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (H.radForm x)) :=
  contMDiff_oneForm_of_eval H.radForm fun _ hY ↦
    H.contMDiff_gAmb_apply H.contMDiff_nullTransSec (H.contMDiff_mfderiv_section hY)

/-- Differentiability at `x` of `y ↦ H.radForm y (Y y)` for differentiable `Y`. -/
theorem mdifferentiableAt_radForm_apply {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (fun y ↦ H.radForm y (Y y)) x := by
  have h := (H.contMDiff_radForm.mdifferentiable (by simp) x).clm_bundle_apply hY
  rw [mdifferentiableAt_totalSpace] at h
  simpa [Trivial.fiberBundle_trivializationAt'] using h.2

/-- **Canonical nondegenerate screen-radical metric**
$g_{\mathrm{sr}}(u, v) = g(u, v) + \lambda(u)\lambda(v)$ on `M`. -/
def screenRadMetric : ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    { toFun := fun x ↦ H.inducedMetric x + (H.radForm x).smulRight (H.radForm x)
      contMDiff_toFun := contMDiff_bilin_of_eval _ fun _ _ hY hZ ↦
        (H.contMDiff_gAmb_apply (H.contMDiff_mfderiv_section hY)
          (H.contMDiff_mfderiv_section hZ)).add
          ((H.contMDiff_gAmb_apply H.contMDiff_nullTransSec
            (H.contMDiff_mfderiv_section hY)).mul
            (H.contMDiff_gAmb_apply H.contMDiff_nullTransSec
              (H.contMDiff_mfderiv_section hZ))) }
  symm x := ⟨fun u v ↦ by
    change H.inducedMetric x u v + H.radForm x u * H.radForm x v =
      H.inducedMetric x v u + H.radForm x v * H.radForm x u
    rw [H.inducedMetric_comm, mul_comm]⟩
  nondegenerate x := by
    have hleft (u : TangentSpace I x)
        (hu : ∀ v, H.inducedMetric x u v + H.radForm x u * H.radForm x v = 0) : u = 0 := by
      have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
        VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
      have hE := hu (H.radSec x)
      rw [H.inducedMetric_radSec_right, H.radForm_radSec, mul_one, zero_add] at hE
      have hscr : ∀ s : (H.toSplitting x).screen,
          gAmb (H.imm x) (mfderiv I J H.imm x (H.screenProj x u)) s = 0 := by
        rintro ⟨_, ⟨z, rfl⟩⟩
        have hz := hu (H.screenProj x z)
        rw [hE, zero_mul, add_zero, ← H.inducedMetric_screenProj_left,
          H.inducedMetric_apply] at hz
        exact hz
      have hPu_zero : mfderiv I J H.imm x (H.screenProj x u) = 0 :=
        congrArg Subtype.val <| (H.toSplitting x).nondegenerate_restrict_screen.1
          ⟨mfderiv I J H.imm x (H.screenProj x u), ⟨u, rfl⟩⟩ hscr
      have hPu0 : H.screenProj x u = 0 := H.mfderiv_injective x (by simpa using hPu_zero)
      rw [H.eq_screenProj_add_radForm_smul x u, hPu0, hE, zero_smul, add_zero]
    exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ by
      rw [H.inducedMetric_comm, mul_comm]
      exact hv u⟩

@[simp, grind =] theorem screenRadMetric_apply (x : M) (u v : TangentSpace I x) :
    H.screenRadMetric x u v = H.inducedMetric x u v + H.radForm x u * H.radForm x v := by rfl

/-- Pairing `H.radSec x` on the left in `H.screenRadMetric` recovers `H.radForm x`. -/
@[grind =] theorem screenRadMetric_radSec_left (x : M) (v : TangentSpace I x) :
    H.screenRadMetric x (H.radSec x) v = H.radForm x v := by simp

/-- Pairing `H.radSec x` on the right in `H.screenRadMetric` recovers `H.radForm x`. -/
@[grind =] theorem screenRadMetric_radSec_right (x : M) (u : TangentSpace I x) :
    H.screenRadMetric x u (H.radSec x) = H.radForm x u := by simp

/-- `H.radSec x` is unit spacelike with respect to `H.screenRadMetric`. -/
@[grind =] theorem screenRadMetric_radSec_self (x : M) :
    H.screenRadMetric x (H.radSec x) (H.radSec x) = 1 := by simp

/-- On screen-projected left arguments, `H.screenRadMetric` coincides with `H.inducedMetric`. -/
@[grind =] theorem screenRadMetric_screenProj_left (x : M) (u v : TangentSpace I x) :
    H.screenRadMetric x (H.screenProj x u) v = H.inducedMetric x u v := by simp

/-- On screen-projected right arguments, `H.screenRadMetric` coincides with `H.inducedMetric`. -/
@[grind =] theorem screenRadMetric_screenProj_right (x : M) (u v : TangentSpace I x) :
    H.screenRadMetric x u (H.screenProj x v) = H.inducedMetric x u v := by simp

/-- **Canonical Borel volume measure** on `M` associated with `H.screenRadMetric`. -/
def volumeMeasure [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] : Measure M :=
  H.screenRadMetric.volume

/-- Unfolded characterization of `H.volumeMeasure` as `H.screenRadMetric.volume`. -/
theorem volumeMeasure_def [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] :
    H.volumeMeasure = H.screenRadMetric.volume := by rfl

/-! ### 3. Ambient Tangential Projection and Reeb Decomposition -/

/-- **Ambient tangential projection** $T_{H.imm(x)}N \to T_x M$ along
$\mathrm{tr}(TM) = \mathbb{R}N \oplus \mathbb{R}W$. -/
def ambientTanProj (x : M) : TangentSpace J (H.imm x) →L[ℝ] TangentSpace I x :=
  let _ := FiberBundle.t2Space E (TangentSpace I) x
  let _ := FiberBundle.t2Space F (TangentSpace J) (H.imm x)
  let _ := VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  let e := LinearEquiv.ofInjective
    (mfderiv I J H.imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) (H.mfderiv_injective x)
  (e.symm.toLinearMap.comp (H.toSplitting x).ambientTanProj).toContinuousLinearMap

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Pushing forward `H.ambientTanProj x v` recovers `(H.toSplitting x).ambientTanProj v`. -/
theorem mfderiv_ambientTanProj (x : M) (v : TangentSpace J (H.imm x)) :
    have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
      VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
    mfderiv I J H.imm x (H.ambientTanProj x v) =
      ((H.toSplitting x).ambientTanProj v : TangentSpace J (H.imm x)) := by
  intro _
  let e := LinearEquiv.ofInjective
    (mfderiv I J H.imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) (H.mfderiv_injective x)
  exact congrArg Subtype.val (e.apply_symm_apply ((H.toSplitting x).ambientTanProj v))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Explicit ambient formula for `mfderiv I J H.imm x (H.ambientTanProj x v)`. -/
theorem mfderiv_ambientTanProj_eq_sub (x : M) (v : TangentSpace J (H.imm x)) :
    mfderiv I J H.imm x (H.ambientTanProj x v) =
      v - gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) • H.nullTransSec x -
        (H.screenTransSign * gAmb (H.imm x) v (H.screenTransSec x)) • H.screenTransSec x := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  rw [H.mfderiv_ambientTanProj, (H.toSplitting x).coe_ambientTanProj,
    (H.toSplitting x).nullTransCoeff_apply, (H.toSplitting x).screenTransCoeff_apply]
  change _ = _
  rw [H.toSplitting_screenTransGen, H.toSplitting_radGen,
    show ((gAmb (H.imm x)).toBilinForm (H.screenTransSec x) (H.screenTransSec x)) =
      H.screenTransSign from H.apply_screenTransSec_self x]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem ambientTanProj_mfderiv (x : M) (u : TangentSpace I x) :
    H.ambientTanProj x (mfderiv I J H.imm x u) = u := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  refine H.mfderiv_injective x ?_; rw [H.mfderiv_ambientTanProj]
  exact congrArg Subtype.val ((H.toSplitting x).ambientTanProj_coe_subspace ⟨_, ⟨u, rfl⟩⟩)

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem ambientTanProj_nullTransSec (x : M) :
    H.ambientTanProj x (H.nullTransSec x) = 0 := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  refine H.mfderiv_injective x ?_; rw [H.mfderiv_ambientTanProj, map_zero]
  exact congrArg Subtype.val (H.toSplitting x).ambientTanProj_nullTrans

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem ambientTanProj_screenTransSec (x : M) :
    H.ambientTanProj x (H.screenTransSec x) = 0 := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  refine H.mfderiv_injective x ?_; rw [H.mfderiv_ambientTanProj, map_zero]
  exact congrArg Subtype.val (H.toSplitting x).ambientTanProj_screenTransGen

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Evaluating `H.radForm x` on `H.ambientTanProj x v` pairs `v` with `H.nullTransSec x`. -/
theorem radForm_ambientTanProj (x : M) (v : TangentSpace J (H.imm x)) :
    H.radForm x (H.ambientTanProj x v) = gAmb (H.imm x) v (H.nullTransSec x) := by
  rw [H.radForm_apply_symm, H.mfderiv_ambientTanProj_eq_sub]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, H.apply_nullTransSec_self,
    H.apply_screenTransSec_nullTransSec, mul_zero, sub_zero]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unique ambient decomposition $v = d\iota_x(\mathrm{ambientTanProj}_x v) + c_N N_x + c_W W_x$. -/
theorem eq_mfderiv_ambientTanProj_add_transversal (x : M) (v : TangentSpace J (H.imm x)) :
    v = mfderiv I J H.imm x (H.ambientTanProj x v) +
      gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) • H.nullTransSec x +
      (H.screenTransSign * gAmb (H.imm x) v (H.screenTransSec x)) • H.screenTransSec x := by
  rw [H.mfderiv_ambientTanProj_eq_sub]; abel

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Uniqueness criterion for the ambient decomposition $v = d\iota_x u + c_N N_x + c_W W_x$. -/
theorem eq_ambientTanProj_and_coeffs_iff (x : M) (v : TangentSpace J (H.imm x))
    (u : TangentSpace I x) (cN cW : ℝ) :
    v = mfderiv I J H.imm x u + cN • H.nullTransSec x + cW • H.screenTransSec x ↔
      H.ambientTanProj x v = u ∧
        gAmb (H.imm x) v (mfderiv I J H.imm x (H.radSec x)) = cN ∧
        H.screenTransSign * gAmb (H.imm x) v (H.screenTransSec x) = cW := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  have hiff := (H.toSplitting x).eq_ambientTanProj_and_coeffs_iff v
    ⟨mfderiv I J H.imm x u, ⟨u, rfl⟩⟩ cN cW
  refine Iff.trans (by exact hiff) (and_congr ?_ (and_congr ?_ ?_))
  · refine ⟨fun h ↦ H.mfderiv_injective x ?_, fun h ↦ Subtype.ext ?_⟩
    · rw [H.mfderiv_ambientTanProj]; exact (congrArg Subtype.val h).symm
    · rw [← h, ← H.mfderiv_ambientTanProj]
  · rw [(H.toSplitting x).nullTransCoeff_apply, eq_comm]; rfl
  · rw [(H.toSplitting x).screenTransCoeff_apply, eq_comm]
    have hsign : (gAmb (H.imm x)).toBilinForm (H.toSplitting x).screenTransGen
        (H.toSplitting x).screenTransGen = H.screenTransSign := H.apply_screenTransSec_self x
    rw [hsign]; rfl

/-- Smoothness of `H.ambientTanProj` as a section of $\mathrm{Hom}(\iota^* TN, TM)$. -/
theorem contMDiff_ambientTanProj : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦
    TotalSpace.mk' (F →L[ℝ] E) (E := fun y : M ↦
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ] TangentSpace I y) x
      (H.ambientTanProj x)) := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let A : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y →L[ℝ] TangentSpace I y :=
    H.ambientTanProj
  change ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] E) x (A x))
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro s hs x₀
  refine ContMDiffAt.vectorField_of_mfderiv (f := H.imm) (n := ∞) (m := ∞)
    H.imm.contMDiff.contMDiffAt (by simp) (isDiffImmersionAt_iff.mp (H.isDiffImmersionAt x₀)) ?_
  let cN : M → ℝ := fun x ↦ gAmb (H.imm x) (s x) (mfderiv I J H.imm x (H.radSec x))
  have hcN : ContMDiff I 𝓘(ℝ) ∞ cN :=
    H.contMDiff_gAmb_apply (s₁ := fun y ↦ s y) hs (H.contMDiff_mfderiv_section H.contMDiff_radSec)
  let cW : M → ℝ := fun x ↦ H.screenTransSign * gAmb (H.imm x) (s x) (H.screenTransSec x)
  have hcW : ContMDiff I 𝓘(ℝ) ∞ cW :=
    contMDiff_const.mul (H.contMDiff_gAmb_apply (s₁ := fun y ↦ s y) hs H.contMDiff_screenTransSec)
  let nPull : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x := H.nullTransSec
  let wPull : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x := H.screenTransSec
  let sSub : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    (s - cN • nPull) - cW • wPull
  have hsSub : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (sSub x)) :=
    (hs.sub_section (hcN.smul_section H.contMDiff_nullTransSec)).sub_section
      (hcW.smul_section H.contMDiff_screenTransSec)
  have hsub : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x
      (mfderiv I J H.imm x (H.ambientTanProj x (s x)))) :=
    hsSub.congr fun x ↦ congrArg
      (TotalSpace.mk' F (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x)
      (H.mfderiv_ambientTanProj_eq_sub x (s x))
  exact ((Pullback.contMDiff_lift H.imm H.imm.contMDiff).comp hsub) x₀

/-! #### Ambient Reeb Decomposition Along an Indefinite Almost Contact Metric Structure -/

section ReebDecomp
variable (SAmb : IndefiniteAlmostContactMetric J N gAmb)

/-- Null-transversal Reeb component $a(x) = \eta(N_x)$. -/
@[expose] def reebA (x : M) : ℝ := SAmb.η (H.imm x) (H.nullTransSec x)

/-- Radical Reeb component $b(x) = \eta(d\iota_x E_x)$. -/
@[expose] def reebB (x : M) : ℝ := SAmb.η (H.imm x) (mfderiv I J H.imm x (H.radSec x))

/-- Screen-transversal Reeb component $e(x) = \varepsilon \eta(W_x)$. -/
@[expose] def reebE (x : M) : ℝ := H.screenTransSign * SAmb.η (H.imm x) (H.screenTransSec x)

/-- Screen-projected tangential Reeb vector field $\xi_S(x) = P_x(\mathrm{ambientTanProj}_x(\xi))$.
-/
@[expose] def reebScreen (x : M) : TangentSpace I x :=
  H.screenProj x (H.ambientTanProj x (SAmb.ξ (H.imm x)))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unfolded definition of `H.reebA`. -/
theorem reebA_def (x : M) : H.reebA SAmb x = SAmb.η (H.imm x) (H.nullTransSec x) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[grind =] theorem reebA_apply (x : M) :
    H.reebA SAmb x = SAmb.η (H.imm x) (H.nullTransSec x) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Unfolded definition of `H.reebB`. -/
theorem reebB_def (x : M) :
    H.reebB SAmb x = SAmb.η (H.imm x) (mfderiv I J H.imm x (H.radSec x)) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
@[grind =] theorem reebB_apply (x : M) :
    H.reebB SAmb x = SAmb.η (H.imm x) (mfderiv I J H.imm x (H.radSec x)) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Unfolded definition of `H.reebE`. -/
theorem reebE_def (x : M) :
    H.reebE SAmb x = H.screenTransSign * SAmb.η (H.imm x) (H.screenTransSec x) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
@[grind =] theorem reebE_apply (x : M) :
    H.reebE SAmb x = H.screenTransSign * SAmb.η (H.imm x) (H.screenTransSec x) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Unfolded definition of `H.reebScreen`. -/
theorem reebScreen_def (x : M) :
    H.reebScreen SAmb x = H.screenProj x (H.ambientTanProj x (SAmb.ξ (H.imm x))) := rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem screenProj_reebScreen (x : M) :
    H.screenProj x (H.reebScreen SAmb x) = H.reebScreen SAmb x := H.screenProj_idem x _

omit [FiniteDimensional ℝ E] [T2Space M] in
@[simp, grind =] theorem radForm_reebScreen (x : M) :
    H.radForm x (H.reebScreen SAmb x) = 0 := H.radForm_screenProj x _

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Full decomposition of $\xi_{\iota(x)}$ into screen, radical, and transversal components. -/
theorem reeb_decomp_eq (x : M) :
    SAmb.ξ (H.imm x) = mfderiv I J H.imm x (H.reebScreen SAmb x) +
      H.reebA SAmb x • mfderiv I J H.imm x (H.radSec x) +
      H.reebB SAmb x • H.nullTransSec x + H.reebE SAmb x • H.screenTransSec x := by
  have h1 := H.eq_mfderiv_ambientTanProj_add_transversal x (SAmb.ξ (H.imm x))
  have h2 := H.eq_screenProj_add_radForm_smul x (H.ambientTanProj x (SAmb.ξ (H.imm x)))
  have hrad : H.radForm x (H.ambientTanProj x (SAmb.ξ (H.imm x))) = H.reebA SAmb x := by
    rw [H.radForm_ambientTanProj, SAmb.apply_ξ_left]; rfl
  conv_lhs => rw [h1, h2]
  rw [map_add, map_smul, hrad, SAmb.apply_ξ_left, SAmb.apply_ξ_left]; rfl

/-- Smoothness of `H.reebA SAmb`. -/
theorem contMDiff_reebA : ContMDiff I 𝓘(ℝ) ∞ (H.reebA SAmb) := by
  have h : H.reebA SAmb = fun x ↦ gAmb (H.imm x) (SAmb.ξ (H.imm x)) (H.nullTransSec x) :=
    funext fun x ↦ (SAmb.apply_ξ_left _ _).symm
  rw [h]; exact H.contMDiff_gAmb_apply
    ((Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩) H.contMDiff_nullTransSec

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Smoothness of `H.reebB SAmb`. -/
theorem contMDiff_reebB : ContMDiff I 𝓘(ℝ) ∞ (H.reebB SAmb) := by
  have h : H.reebB SAmb =
      fun x ↦ gAmb (H.imm x) (SAmb.ξ (H.imm x)) (mfderiv I J H.imm x (H.radSec x)) :=
    funext fun x ↦ (SAmb.apply_ξ_left _ _).symm
  rw [h]; exact H.contMDiff_gAmb_apply
    ((Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩)
    (H.contMDiff_mfderiv_section H.contMDiff_radSec)

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
/-- Smoothness of `H.reebE SAmb`. -/
theorem contMDiff_reebE : ContMDiff I 𝓘(ℝ) ∞ (H.reebE SAmb) := by
  have h : H.reebE SAmb =
      fun x ↦ H.screenTransSign * gAmb (H.imm x) (SAmb.ξ (H.imm x)) (H.screenTransSec x) :=
    funext fun x ↦ congrArg (H.screenTransSign * ·) (SAmb.apply_ξ_left _ _).symm
  rw [h]; exact contMDiff_const.mul (H.contMDiff_gAmb_apply
    ((Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩) H.contMDiff_screenTransSec)

/-- Smoothness of `H.reebScreen SAmb`. -/
theorem contMDiff_reebScreen : CMDiff ∞ (T% (H.reebScreen SAmb)) := by
  let A : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x →L[ℝ] TangentSpace I x :=
    H.ambientTanProj
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] E) x (A x)) :=
    H.contMDiff_ambientTanProj
  let ξPull : Π x : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x :=
    fun x ↦ SAmb.ξ (H.imm x)
  have hξ : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F x (ξPull x)) :=
    (Pullback.contMDiff_iff H.imm H.imm.contMDiff).mpr
      ⟨contMDiff_id, SAmb.contMDiff_ξ_section.comp H.imm.contMDiff⟩
  exact H.contMDiff_screenProj.clm_bundle_apply (hA.clm_bundle_apply hξ)
end ReebDecomp

/-! ### 4. Smooth Screen-Change Transformation -/

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] in
private lemma range_changeScreen_screenProj (W_S : Π x : M, TangentSpace I x) (x : M)
    (hmemW : mfderiv I J H.imm x (W_S x) ∈ (H.toSplitting x).screen) :
    LinearMap.range ((mfderiv I J H.imm x).comp
      (H.screenProj x - (H.inducedMetric x (W_S x)).smulRight (H.radSec x)) :
        TangentSpace I x →ₗ[ℝ] TangentSpace J (H.imm x)) =
      ((H.toSplitting x).changeScreen hmemW).screen := by
  let T : TangentSpace J (H.imm x) →ₗ[ℝ] TangentSpace J (H.imm x) :=
    LinearMap.id - ((gAmb (H.imm x)).toBilinForm.flip (mfderiv I J H.imm x (W_S x))).smulRight
      (H.toSplitting x).radGen
  have hstep (u : TangentSpace I x) :
      mfderiv I J H.imm x ((H.screenProj x - (H.inducedMetric x (W_S x)).smulRight (H.radSec x))
        u) = T (mfderiv I J H.imm x (H.screenProj x u)) := by
    have hlhs : mfderiv I J H.imm x
        ((H.screenProj x - (H.inducedMetric x (W_S x)).smulRight (H.radSec x)) u) =
        mfderiv I J H.imm x (H.screenProj x u) -
          H.inducedMetric x (W_S x) u • mfderiv I J H.imm x (H.radSec x) := by simp [map_smul]
    have hrhs : T (mfderiv I J H.imm x (H.screenProj x u)) =
        mfderiv I J H.imm x (H.screenProj x u) -
          H.inducedMetric x (H.screenProj x u) (W_S x) • mfderiv I J H.imm x (H.radSec x) := rfl
    rw [hlhs, hrhs, H.inducedMetric_screenProj_left, H.inducedMetric_comm x (W_S x)]
  ext v; rw [(H.toSplitting x).changeScreen_screen hmemW, Submodule.mem_map]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨mfderiv I J H.imm x (H.screenProj x u), ⟨u, rfl⟩,
    (hstep u).symm.trans hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, (hstep u).trans hu⟩⟩

omit [FiniteDimensional ℝ F] in
/-- **Smooth screen-change transformation** of `H` along a smooth screen vector field `W_S`. -/
@[expose] def changeScreen (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) : HalfLightlikeSubmanifold I M J N gAmb :=
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hmemW (x : M) : mfderiv I J H.imm x (W_S x) ∈ (H.toSplitting x).screen :=
    ⟨W_S x, by simp [hscr x]⟩
  { imm := H.imm
    isImmersion := H.isImmersion
    radSec := H.radSec
    contMDiff_radSec := H.contMDiff_radSec
    radSec_ne_zero := H.radSec_ne_zero
    screenTransSec := H.screenTransSec
    contMDiff_screenTransSec := H.contMDiff_screenTransSec
    screenTransSign := H.screenTransSign
    screenTransSign_sq := H.screenTransSign_sq
    apply_screenTransSec_self := H.apply_screenTransSec_self
    screenProj x := H.screenProj x - (H.inducedMetric x (W_S x)).smulRight (H.radSec x)
    contMDiff_screenProj := by
      rw [TauCeti.Manifold.contMDiff_hom_iff]; intro Y hY
      have hgY := H.contMDiff_gAmb_apply (H.contMDiff_mfderiv_section hWS)
        (H.contMDiff_mfderiv_section hY)
      exact (H.contMDiff_screenProj.clm_bundle_apply hY).sub_section
        (hgY.smul_section H.contMDiff_radSec)
    subspaceRadical_eq_span := H.subspaceRadical_eq_span
    sup_screen x := by
      rw [H.range_changeScreen_screenProj W_S x (hmemW x)]
      have hsup := ((H.toSplitting x).changeScreen (hmemW x)).sup_screen
      rwa [(H.toSplitting x).changeScreen_radGen (hmemW x),
        (H.toSplitting x).changeScreen_subspace (hmemW x)] at hsup
    disjoint_screen x := by
      rw [H.range_changeScreen_screenProj W_S x (hmemW x)]
      have hdisj := ((H.toSplitting x).changeScreen (hmemW x)).disjoint_screen
      rwa [(H.toSplitting x).changeScreen_radGen (hmemW x)] at hdisj
    screenTrans_le_orthogonal := H.screenTrans_le_orthogonal
    sup_screenTrans := H.sup_screenTrans
    screenProj_radSec x := by simp [H.screenProj_radSec]
    screenProj_idem x u := by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, map_sub, map_smul,
        H.screenProj_radSec, H.screenProj_idem, H.inducedMetric_radSec_right, zero_smul,
        sub_zero, smul_zero]
      exact congrArg (H.screenProj x u - · • H.radSec x)
        (H.inducedMetric_screenProj_right x (W_S x) u) }

omit [FiniteDimensional ℝ F] in
@[simp, grind =] theorem changeScreen_imm (W_S : Π x : M, TangentSpace I x) (hWS) (hscr) :
    (H.changeScreen W_S hWS hscr).imm = H.imm := rfl

omit [FiniteDimensional ℝ F] in
@[simp, grind =] theorem changeScreen_radSec (W_S : Π x : M, TangentSpace I x) (hWS) (hscr) :
    (H.changeScreen W_S hWS hscr).radSec = H.radSec := rfl

omit [FiniteDimensional ℝ F] in
@[simp, grind =] theorem changeScreen_screenTransSec (W_S : Π x : M, TangentSpace I x) (hWS)
    (hscr) : (H.changeScreen W_S hWS hscr).screenTransSec = H.screenTransSec := rfl

omit [FiniteDimensional ℝ F] in
@[simp, grind =] theorem changeScreen_screenTransSign (W_S : Π x : M, TangentSpace I x) (hWS)
    (hscr) : (H.changeScreen W_S hWS hscr).screenTransSign = H.screenTransSign := rfl

omit [FiniteDimensional ℝ F] in
@[simp, grind =] theorem changeScreen_screenProj_apply (W_S : Π x : M, TangentSpace I x) (hWS)
    (hscr) (x : M) (u : TangentSpace I x) :
    (H.changeScreen W_S hWS hscr).screenProj x u =
      H.screenProj x u - H.inducedMetric x (W_S x) u • H.radSec x := rfl

omit [FiniteDimensional ℝ F] in
/-- Pointwise `toSplitting` of `H.changeScreen` coincides with `HalfLightlikeSplitting.changeScreen`
along `mfderiv I J H.imm x (W_S x)`. -/
theorem toSplitting_changeScreen (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M)
    (hmemW : mfderiv I J H.imm x (W_S x) ∈ (H.toSplitting x).screen := ⟨W_S x, by simp [hscr x]⟩) :
    (H.changeScreen W_S hWS hscr).toSplitting x = (H.toSplitting x).changeScreen hmemW :=
  LinearMap.BilinForm.HalfLightlikeSplitting.ext
    ((H.toSplitting x).changeScreen_subspace hmemW).symm
    (H.range_changeScreen_screenProj W_S x hmemW)
    ((H.toSplitting x).changeScreen_screenTrans hmemW).symm
    ((H.toSplitting x).changeScreen_radGen hmemW).symm
    ((H.toSplitting x).changeScreen_screenTransGen hmemW).symm

/-- **Duggal–Bejancu smooth screen-change formula** for `nullTransSec`:
$N'_x = N_x - \frac{1}{2} g_x(W_S(x), W_S(x)) d\iota_x(E_x) + d\iota_x(W_S(x))$. -/
theorem nullTransSec_changeScreen (W_S : Π x : M, TangentSpace I x) (hWS : CMDiff ∞ (T% W_S))
    (hscr : ∀ x, H.screenProj x (W_S x) = W_S x) (x : M) :
    (H.changeScreen W_S hWS hscr).nullTransSec x = H.nullTransSec x -
      (1 / 2 * H.inducedMetric x (W_S x) (W_S x)) • mfderiv I J H.imm x (H.radSec x) +
      mfderiv I J H.imm x (W_S x) := by
  have : FiniteDimensional ℝ (TangentSpace J (H.imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (H.imm x)
  have hmemW : mfderiv I J H.imm x (W_S x) ∈ (H.toSplitting x).screen := ⟨W_S x, by simp [hscr x]⟩
  change ((H.changeScreen W_S hWS hscr).toSplitting x).nullTrans = _
  exact (congrArg LinearMap.BilinForm.HalfLightlikeSplitting.nullTrans
    (H.toSplitting_changeScreen W_S hWS hscr x hmemW)).trans
    ((H.toSplitting x).nullTrans_changeScreen hmemW)
end NullTransSmoothness

/-! ### 5. Explicit Constructor from a Smooth Null Transversal Section -/

section Constructor
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [IsManifold J ∞ N] (gAmb : ContMDiffNondegenerateMetric (I := J) (M := N))

/-- Convenience constructor building a `HalfLightlikeSubmanifold` from an explicit smooth
`nullTransSec` and six scalar pairing identities. -/
@[expose] def ofNullTransSec (imm : C^∞⟮I, M; J, N⟯) (hImm : IsImmersion I J ∞ imm)
    (radSec : Π x : M, TangentSpace I x) (hRad : CMDiff ∞ (T% radSec))
    (screenTransSec : Π x : M, TangentSpace J (imm x))
    (hScreenTrans : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦
      TotalSpace.mk' F (E := (imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (screenTransSec x)))
    (nullTransSec : Π x : M, TangentSpace J (imm x))
    (hNullTrans : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦
      TotalSpace.mk' F (E := (imm : M → N) *ᵖ (TangentSpace J : N → Type _)) x (nullTransSec x)))
    (screenTransSign : ℝ) (hSignSq : screenTransSign ^ 2 = 1)
    (hCodim : Module.finrank ℝ E + 2 = Module.finrank ℝ F)
    (hRadOrtho : ∀ x (u : TangentSpace I x),
      gAmb (imm x) (mfderiv I J imm x (radSec x)) (mfderiv I J imm x u) = 0)
    (hScreenTransOrtho : ∀ x (u : TangentSpace I x),
      gAmb (imm x) (screenTransSec x) (mfderiv I J imm x u) = 0)
    (hScreenTransSelf : ∀ x, gAmb (imm x) (screenTransSec x) (screenTransSec x) = screenTransSign)
    (hRadNull : ∀ x, gAmb (imm x) (mfderiv I J imm x (radSec x)) (nullTransSec x) = 1)
    (_hNullSelf : ∀ x, gAmb (imm x) (nullTransSec x) (nullTransSec x) = 0)
    (_hNullScreenTrans : ∀ x, gAmb (imm x) (nullTransSec x) (screenTransSec x) = 0) :
    HalfLightlikeSubmanifold I M J N gAmb :=
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have : IsManifold J (∞ + 1) N := by simpa using ‹IsManifold J ∞ N›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ F (TangentSpace J : N → Type _) J :=
    TangentBundle.contMDiffVectorBundle
  let P : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x := fun x ↦
    ContinuousLinearMap.id ℝ (TangentSpace I x) -
      ((gAmb (imm x) (nullTransSec x)).comp (mfderiv I J imm x)).smulRight (radSec x)
  have hNullRad (x : M) : gAmb (imm x) (nullTransSec x) (mfderiv I J imm x (radSec x)) = 1 :=
    gAmb.apply_comm (imm x) _ _ ▸ hRadNull x
  have hinj (x : M) : Injective (mfderiv I J imm x) := hImm.mfderiv_injective (by simp) x
  have hRadNe (x : M) : radSec x ≠ 0 := fun h0 ↦ by
    have h1 := hRadNull x; rw [h0, map_zero, map_zero, zero_apply] at h1; exact zero_ne_one h1
  have hdENe (x : M) : mfderiv I J imm x (radSec x) ≠ 0 :=
    fun h0 ↦ hRadNe x (hinj x (by simpa using h0))
  have hSignNe : screenTransSign ≠ 0 := fun h0 ↦ by rw [h0] at hSignSq; norm_num at hSignSq
  have hWNe (x : M) : screenTransSec x ≠ 0 := fun h0 ↦ by
    have h1 := hScreenTransSelf x; rw [h0, map_zero] at h1; exact hSignNe h1.symm
  have hdisjEW (x : M) : Disjoint (ℝ ∙ mfderiv I J imm x (radSec x)) (ℝ ∙ screenTransSec x) := by
    rw [Submodule.disjoint_def]; intro v hvE hvW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvE
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hvW
    have hp := congrArg (gAmb (imm x) (screenTransSec x)) hd
    simp only [map_smul, smul_eq_mul, hScreenTransSelf, hScreenTransOrtho, mul_zero] at hp
    rw [← hd, (mul_eq_zero.mp hp).resolve_right hSignNe, zero_smul]
  have hsupOrth (x : M) : (ℝ ∙ mfderiv I J imm x (radSec x)) ⊔ (ℝ ∙ screenTransSec x) =
      (gAmb (imm x)).toBilinForm.orthogonal
        (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x))) := by
    have : FiniteDimensional ℝ (TangentSpace J (imm x)) :=
      VectorBundle.finiteDimensional ℝ F (TangentSpace J) (imm x)
    have hle : (ℝ ∙ mfderiv I J imm x (radSec x)) ⊔ (ℝ ∙ screenTransSec x) ≤
        (gAmb (imm x)).toBilinForm.orthogonal (LinearMap.range
          (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x))) := by
      refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      · refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_; rintro _ ⟨u, rfl⟩
        exact (gAmb.apply_comm (imm x) _ _).trans (hRadOrtho x u)
      · refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_; rintro _ ⟨u, rfl⟩
        exact (gAmb.apply_comm (imm x) _ _).trans (hScreenTransOrtho x u)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have hdim_sup : Module.finrank ℝ ↥((ℝ ∙ mfderiv I J imm x (radSec x)) ⊔
        (ℝ ∙ screenTransSec x)) = 2 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (ℝ ∙ mfderiv I J imm x (radSec x)) (ℝ ∙ screenTransSec x)
      rwa [(hdisjEW x).eq_bot, finrank_bot, add_zero, finrank_span_singleton (hdENe x),
        finrank_span_singleton (hWNe x)] at h
    have hE : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).toLinearEquiv.finrank_eq
    have hdim_W : Module.finrank ℝ
        (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x))) =
        Module.finrank ℝ E :=
      (LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ (hinj x))).symm.trans hE
    have horth := (gAmb (imm x)).toBilinForm.finrank_add_finrank_orthogonal'
      (LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)))
    rw [(gAmb.nondegenerate (imm x)).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at horth
    have hF : Module.finrank ℝ (TangentSpace J (imm x)) = Module.finrank ℝ F :=
      (VectorBundle.continuousLinearEquivAt ℝ F (TangentSpace J) (imm x)).toLinearEquiv.finrank_eq
    omega
  { imm := imm, isImmersion := hImm, radSec := radSec, contMDiff_radSec := hRad
    radSec_ne_zero := hRadNe, screenTransSec := screenTransSec
    contMDiff_screenTransSec := hScreenTrans, screenTransSign := screenTransSign
    screenTransSign_sq := hSignSq, apply_screenTransSec_self := hScreenTransSelf, screenProj := P
    contMDiff_screenProj := by
      rw [TauCeti.Manifold.contMDiff_hom_iff]; intro Y hY
      have hdY := (imm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hY
      have hlN := (Pullback.contMDiff_lift imm imm.contMDiff).comp hNullTrans
      have hg : ContMDiff I 𝓘(ℝ) ∞
          (fun x ↦ gAmb (imm x) (nullTransSec x) (mfderiv I J imm x (Y x))) := fun x ↦ by
        have hx := ((gAmb.contMDiff.comp imm.contMDiff) x).clm_bundle_apply₂
          (F₃ := ℝ) (E₃ := Trivial N ℝ) (hlN x) (hdY x)
        simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp hx).2
      exact hY.sub_section (hg.smul_section hRad)
    subspaceRadical_eq_span x := by
      ext v; rw [LinearMap.BilinForm.subspaceRadical_def, Submodule.mem_inf, ← hsupOrth x,
        Submodule.mem_span_singleton]
      refine ⟨fun ⟨hvW, hvO⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
      · obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hvO
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
        obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
        obtain ⟨u, hu⟩ : d • screenTransSec x ∈
            LinearMap.range (mfderiv I J imm x : TangentSpace I x →ₗ[ℝ] TangentSpace J _) := by
          simpa using Submodule.sub_mem _ hvW (Submodule.smul_mem _ c ⟨radSec x, rfl⟩)
        have hu' : mfderiv I J imm x u = d • screenTransSec x := hu
        have hp := congrArg (gAmb (imm x) (screenTransSec x)) hu'
        rw [hScreenTransOrtho x u, map_smul, smul_eq_mul, hScreenTransSelf] at hp
        exact ⟨c, by simp [(mul_eq_zero.mp hp.symm).resolve_right hSignNe]⟩
      · subst hc; exact ⟨⟨c • radSec x, map_smul _ _ _⟩,
          Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)⟩
    sup_screen x := by
      refine le_antisymm (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨radSec x, rfl⟩)) ?_) ?_
      · rintro _ ⟨u, rfl⟩; exact ⟨P x u, rfl⟩
      rintro _ ⟨u, rfl⟩
      have hmem : mfderiv I J imm x (P x u) ∈
          LinearMap.range ((mfderiv I J imm x).comp (P x) :
            TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)) := ⟨u, rfl⟩
      refine Submodule.mem_sup.mpr ⟨gAmb (imm x) (nullTransSec x) (mfderiv I J imm x u) •
        mfderiv I J imm x (radSec x), Submodule.mem_span_singleton.mpr ⟨_, rfl⟩,
        mfderiv I J imm x (P x u), hmem, ?_⟩
      simp only [P, sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, map_sub, map_smul]
      abel
    disjoint_screen x := by
      rw [Submodule.disjoint_def]; rintro v hvE ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvE
      have hp : c = 0 := by
        have h1 := congrArg (gAmb (imm x) (nullTransSec x)) hc
        have hPu : ((mfderiv I J imm x).comp (P x) :
            TangentSpace I x →ₗ[ℝ] TangentSpace J (imm x)) u = mfderiv I J imm x u -
            gAmb (imm x) (nullTransSec x) (mfderiv I J imm x u) •
              mfderiv I J imm x (radSec x) := by
          change mfderiv I J imm x (P x u) = _; simp [P, map_smul]
        rw [hPu, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hNullRad] at h1; linarith
      rw [← hc, hp, zero_smul]
    screenTrans_le_orthogonal x := by rw [← hsupOrth x]; exact le_sup_right
    sup_screenTrans := hsupOrth
    screenProj_radSec x := by simp [P, hNullRad]
    screenProj_idem x u := by simp [P, hNullRad] }

@[simp, grind =] theorem ofNullTransSec_imm (imm : C^∞⟮I, M; J, N⟯) (hImm) (radSec) (hRad)
    (screenTransSec) (hScreenTrans) (nullTransSec) (hNullTrans) (screenTransSign : ℝ) (hSignSq)
    (hCodim) (hRadOrtho) (hScreenTransOrtho) (hScreenTransSelf) (hRadNull) (hNullSelf)
    (hNullScreenTrans) :
    (ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec hNullTrans
      screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
      hNullSelf hNullScreenTrans).imm = imm := rfl

@[simp, grind =] theorem ofNullTransSec_radSec (imm : C^∞⟮I, M; J, N⟯) (hImm) (radSec) (hRad)
    (screenTransSec) (hScreenTrans) (nullTransSec) (hNullTrans) (screenTransSign : ℝ) (hSignSq)
    (hCodim) (hRadOrtho) (hScreenTransOrtho) (hScreenTransSelf) (hRadNull) (hNullSelf)
    (hNullScreenTrans) :
    (ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec hNullTrans
      screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
      hNullSelf hNullScreenTrans).radSec = radSec := rfl

@[simp, grind =] theorem ofNullTransSec_screenTransSec (imm : C^∞⟮I, M; J, N⟯) (hImm) (radSec)
    (hRad) (screenTransSec) (hScreenTrans) (nullTransSec) (hNullTrans) (screenTransSign : ℝ)
    (hSignSq) (hCodim) (hRadOrtho) (hScreenTransOrtho) (hScreenTransSelf) (hRadNull) (hNullSelf)
    (hNullScreenTrans) :
    (ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec hNullTrans
      screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
      hNullSelf hNullScreenTrans).screenTransSec = screenTransSec := rfl

@[simp, grind =] theorem ofNullTransSec_screenTransSign (imm : C^∞⟮I, M; J, N⟯) (hImm) (radSec)
    (hRad) (screenTransSec) (hScreenTrans) (nullTransSec) (hNullTrans) (screenTransSign : ℝ)
    (hSignSq) (hCodim) (hRadOrtho) (hScreenTransOrtho) (hScreenTransSelf) (hRadNull) (hNullSelf)
    (hNullScreenTrans) :
    (ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec hNullTrans
      screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
      hNullSelf hNullScreenTrans).screenTransSign = screenTransSign := rfl

/-- The canonical `nullTransSec` of `ofNullTransSec` recovers the explicitly supplied
`nullTransSec`. -/
@[simp, grind =] theorem nullTransSec_ofNullTransSec (imm : C^∞⟮I, M; J, N⟯) (hImm) (radSec)
    (hRad) (screenTransSec) (hScreenTrans) (nullTransSec) (hNullTrans) (screenTransSign : ℝ)
    (hSignSq) (hCodim) (hRadOrtho) (hScreenTransOrtho) (hScreenTransSelf) (hRadNull) (hNullSelf)
    (hNullScreenTrans) (x : M) :
    (ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec hNullTrans
      screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
      hNullSelf hNullScreenTrans).nullTransSec x = nullTransSec x := by
  have : FiniteDimensional ℝ (TangentSpace J (imm x)) :=
    VectorBundle.finiteDimensional ℝ F (TangentSpace J) (imm x)
  let H₀ := ofNullTransSec gAmb imm hImm radSec hRad screenTransSec hScreenTrans nullTransSec
    hNullTrans screenTransSign hSignSq hCodim hRadOrtho hScreenTransOrtho hScreenTransSelf hRadNull
    hNullSelf hNullScreenTrans
  symm; refine (H₀.toSplitting x).nullTrans_unique ?_ (hNullScreenTrans x) (hRadNull x)
    (hNullSelf x)
  rintro _ ⟨u, rfl⟩
  change gAmb (imm x) (nullTransSec x) (mfderiv I J imm x (H₀.screenProj x u)) = 0
  have hP : H₀.screenProj x u =
      u - gAmb (imm x) (nullTransSec x) (mfderiv I J imm x u) • radSec x := rfl
  have hNR : gAmb (imm x) (nullTransSec x) (mfderiv I J imm x (radSec x)) = 1 :=
    gAmb.apply_comm (imm x) _ _ ▸ hRadNull x
  rw [hP, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, hNR]; ring
end Constructor

end HalfLightlikeSubmanifold

end Manifold
