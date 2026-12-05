module

public import PaperLib.Geometry.WaveFront.PlanarCalculus

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wave Fronts, Adapted Coordinates, and Singularity Criteria (`WaveFront.Defs`)

Core canonical definitions and structural characterizations for wave fronts in Euclidean $3$-space,
adapted coordinate systems, planar and surface map singularities via local $C^\infty$
$\mathcal{A}$-equivalence, Whitney–Rieger–Saji jet criteria, principal curvatures, ridges, and
rational boundedness of Gaussian curvature:

1. **Local $\mathcal{A}$-equivalence & canonical singularity types**:
   `WaveFront.IsPlanarAEquivAt`, `WaveFront.IsSurfaceAEquivAt`, normal forms
   `WaveFront.planarFoldModel`, `WaveFront.planarCuspModel`, `WaveFront.planarSwallowtailModel`,
   `WaveFront.planarLipsModel`, `WaveFront.planarBeaksModel`, `WaveFront.cuspidalEdgeModel`,
   `WaveFront.swallowtailFrontModel`, and genuine $\mathcal{A}$-equivalence singularity predicates
   `WaveFront.IsPlanarFoldAt`, `WaveFront.IsPlanarCuspAt`, `WaveFront.IsPlanarSwallowtailAt`,
   `WaveFront.IsPlanarLipsAt`, `WaveFront.IsPlanarBeaksAt`, `WaveFront.IsCuspidalEdgeAt`, and
   `WaveFront.IsSwallowtailFrontAt`.
2. **Intrinsic Whitney–Rieger–Saji jet criteria**:
   `WaveFront.SatisfiesPlanarFoldCriterionAt`, `WaveFront.SatisfiesPlanarCuspCriterionAt`,
   `WaveFront.SatisfiesPlanarSwallowtailCriterionAt`, `WaveFront.SatisfiesPlanarLipsCriterionAt`,
   `WaveFront.SatisfiesPlanarBeaksCriterionAt`, with invariance under nonvanishing rescalings of
   the identifier $\Lambda$ and extended null vector field $\eta$.
3. **Frontals, wave fronts, and adapted coordinates**:
   `WaveFront.IsFrontalOn`, `WaveFront.IsFrontOn`, `WaveFront.signedAreaDensity`,
   `WaveFront.gaussIdentifier`, `WaveFront.IsSingularPoint`,
   `WaveFront.IsNonDegenerateSingularPoint`, `WaveFront.IsFirstKindAdapted`,
   `WaveFront.IsSecondKindAdapted`, `WaveFront.IsStronglyAdaptedSecondKind`, and the
   non-degeneracy and sign-change theorems for the signed area density $\lambda$.
4. **Ridges and rational boundedness / continuity**:
   `WaveFront.IsRidgePointAt`, `WaveFront.IsKthOrderRidgeAt`,
   `WaveFront.IsRationallyBoundedAt`, `WaveFront.IsRationallyContinuousAt`, with positive and
   negative witnesses.

## Main declarations

* `WaveFront.IsPlanarAEquivAt`, `WaveFront.IsSurfaceAEquivAt`: local smooth
  $\mathcal{A}$-equivalence of map germs $\mathbb{R}^2 \to \mathbb{R}^2$ and
  $\mathbb{R}^2 \to \mathbb{R}^3$.
* `WaveFront.IsPlanarFoldAt`, `WaveFront.IsPlanarCuspAt`, `WaveFront.IsPlanarSwallowtailAt`,
  `WaveFront.IsPlanarLipsAt`, `WaveFront.IsPlanarBeaksAt`, `WaveFront.IsCuspidalEdgeAt`,
  `WaveFront.IsSwallowtailFrontAt`: canonical $\mathcal{A}$-equivalence singularity predicates.
* `WaveFront.SatisfiesPlanarFoldCriterionAt`, `WaveFront.SatisfiesPlanarCuspCriterionAt`,
  `WaveFront.SatisfiesPlanarSwallowtailCriterionAt`, `WaveFront.SatisfiesPlanarLipsCriterionAt`,
  `WaveFront.SatisfiesPlanarBeaksCriterionAt`: Whitney–Rieger–Saji intrinsic jet criteria and
  rescaling invariance (`of_mul_smul`, `satisfiesPlanarFoldCriterionAt_iff_of_identifier_null`,
  `satisfiesPlanarLipsCriterionAt_iff_of_identifier`).
* `WaveFront.IsFrontalOn`, `WaveFront.IsFrontOn`, `WaveFront.signedAreaDensity`,
  `WaveFront.gaussIdentifier`, `WaveFront.IsNonDegenerateSingularPoint`,
  `WaveFront.IsFirstKindAdapted`, `WaveFront.IsSecondKindAdapted`,
  `WaveFront.IsStronglyAdaptedSecondKind`.
* `WaveFront.IsRidgePointAt`, `WaveFront.IsKthOrderRidgeAt`,
  `WaveFront.IsRationallyBoundedAt`, `WaveFront.IsRationallyContinuousAt`.
-/

@[expose] public section

open Filter InnerProductGeometry Matrix Set Topology WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace WaveFront

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Local smooth $\mathcal{A}$-equivalence and normal forms -/

section AEquivalenceAndModels

/-- Local smooth $\mathcal{A}$-equivalence of planar map germs $f, g : \mathbb{R}^2 \to
\mathbb{R}^2$ at $(p_1, p_2)$: there exist local smooth diffeomorphisms $\theta$ near $p_1$
(sending $p_1 \mapsto p_2$) and $\Theta$ near $f(p_1)$ (sending $f(p_1) \mapsto g(p_2)$) such that
$f(q) \in \Theta.\mathrm{source}$ and $\Theta(f(q)) = g(\theta(q))$ for all $q$ near $p_1$. -/
def IsPlanarAEquivAt (f g : ℝ² → ℝ²) (p₁ p₂ : ℝ²) : Prop :=
  ∃ (θ Θ : OpenPartialHomeomorph ℝ² ℝ²),
    p₁ ∈ θ.source ∧ θ p₁ = p₂ ∧ ContDiffAt ℝ ∞ θ p₁ ∧ ContDiffAt ℝ ∞ θ.symm p₂ ∧
    f p₁ ∈ Θ.source ∧ Θ (f p₁) = g p₂ ∧ ContDiffAt ℝ ∞ Θ (f p₁) ∧
      ContDiffAt ℝ ∞ Θ.symm (g p₂) ∧
    ∀ᶠ q in 𝓝 p₁, f q ∈ Θ.source ∧ Θ (f q) = g (θ q)

/-- Definitional unfolding of `WaveFront.IsPlanarAEquivAt`. -/
theorem isPlanarAEquivAt_def (f g : ℝ² → ℝ²) (p₁ p₂ : ℝ²) :
    IsPlanarAEquivAt f g p₁ p₂ ↔
      ∃ (θ Θ : OpenPartialHomeomorph ℝ² ℝ²),
        p₁ ∈ θ.source ∧ θ p₁ = p₂ ∧ ContDiffAt ℝ ∞ θ p₁ ∧ ContDiffAt ℝ ∞ θ.symm p₂ ∧
        f p₁ ∈ Θ.source ∧ Θ (f p₁) = g p₂ ∧ ContDiffAt ℝ ∞ Θ (f p₁) ∧
          ContDiffAt ℝ ∞ Θ.symm (g p₂) ∧
        ∀ᶠ q in 𝓝 p₁, f q ∈ Θ.source ∧ Θ (f q) = g (θ q) := Iff.rfl

/-- Local smooth $\mathcal{A}$-equivalence of planar map germs is reflexive. -/
theorem IsPlanarAEquivAt.refl (f : ℝ² → ℝ²) (p : ℝ²) : IsPlanarAEquivAt f f p p :=
  ⟨OpenPartialHomeomorph.refl ℝ², OpenPartialHomeomorph.refl ℝ²,
    mem_univ p, rfl, contDiffAt_id, contDiffAt_id,
    mem_univ (f p), rfl, contDiffAt_id, contDiffAt_id,
    Eventually.of_forall fun q ↦ ⟨mem_univ (f q), rfl⟩⟩

/-- Local smooth $\mathcal{A}$-equivalence of planar map germs is symmetric. -/
theorem IsPlanarAEquivAt.symm {f g : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f g p₁ p₂) : IsPlanarAEquivAt g f p₂ p₁ := by
  obtain ⟨θ, Θ, hp₁, hθp, hθ, hθs, hfp₁, hΘfp, hΘ, hΘs, heq⟩ := h
  have hp₂ : p₂ ∈ θ.symm.source := hθp ▸ θ.map_source hp₁
  have hθsp : θ.symm p₂ = p₁ := hθp ▸ θ.left_inv hp₁
  have hgp₂ : g p₂ ∈ Θ.symm.source := hΘfp ▸ Θ.map_source hfp₁
  have hΘsp : Θ.symm (g p₂) = f p₁ := hΘfp ▸ Θ.left_inv hfp₁
  refine ⟨θ.symm, Θ.symm, hp₂, hθsp, hθs, hθ, hgp₂, hΘsp, hΘs, hΘ, ?_⟩
  have hpull := hθs.continuousAt.tendsto.eventually (hθsp ▸ heq)
  filter_upwards [θ.open_target.mem_nhds hp₂, hpull] with q hqt ⟨hfsrc, hq⟩
  have hq' : Θ (f (θ.symm q)) = g q := by rwa [θ.right_inv hqt] at hq
  exact ⟨hq' ▸ Θ.map_source hfsrc, by rw [← hq', Θ.left_inv hfsrc]⟩

/-- Local smooth $\mathcal{A}$-equivalence of planar map germs is transitive. -/
theorem IsPlanarAEquivAt.trans {f g k : ℝ² → ℝ²} {p₁ p₂ p₃ : ℝ²}
    (h₁ : IsPlanarAEquivAt f g p₁ p₂) (h₂ : IsPlanarAEquivAt g k p₂ p₃) :
    IsPlanarAEquivAt f k p₁ p₃ := by
  obtain ⟨θ₁, Θ₁, hp₁, hθ₁p, hθ₁, hθ₁s, hfp₁, hΘ₁fp, hΘ₁, hΘ₁s, heq₁⟩ := h₁
  obtain ⟨θ₂, Θ₂, hp₂, hθ₂p, hθ₂, hθ₂s, hgp₂, hΘ₂gp, hΘ₂, hΘ₂s, heq₂⟩ := h₂
  have hθ₂sp : θ₂.symm p₃ = p₂ := hθ₂p ▸ θ₂.left_inv hp₂
  have hΘ₂sp : Θ₂.symm (k p₃) = g p₂ := hΘ₂gp ▸ Θ₂.left_inv hgp₂
  refine ⟨θ₁.trans θ₂, Θ₁.trans Θ₂, ⟨hp₁, by simpa [hθ₁p] using hp₂⟩, by simp [hθ₁p, hθ₂p],
    (hθ₁p ▸ hθ₂).comp p₁ hθ₁, (hθ₂sp ▸ hθ₁s).comp p₃ hθ₂s,
    ⟨hfp₁, by simpa [hΘ₁fp] using hgp₂⟩, by simp [hΘ₁fp, hΘ₂gp],
    (hΘ₁fp ▸ hΘ₂).comp (f p₁) hΘ₁, (hΘ₂sp ▸ hΘ₁s).comp (k p₃) hΘ₂s, ?_⟩
  have hpull := hθ₁.continuousAt.tendsto.eventually (hθ₁p ▸ heq₂)
  filter_upwards [heq₁, hpull] with q ⟨hf₁, hq₁⟩ ⟨hg₂, hq₂⟩
  exact ⟨⟨hf₁, by simpa [hq₁] using hg₂⟩, by simp [hq₁, hq₂]⟩

/-- Under `IsPlanarAEquivAt f g p₁ p₂`, `f` inherits smoothness at `p₁` from smoothness of `g` at
`p₂`. -/
theorem IsPlanarAEquivAt.contDiffAt_left {f g : ℝ² → ℝ²} {p₁ p₂ : ℝ²}
    (h : IsPlanarAEquivAt f g p₁ p₂) (hg : ContDiffAt ℝ ∞ g p₂) :
    ContDiffAt ℝ ∞ f p₁ := by
  obtain ⟨θ, Θ, _, hθp, hθ, _, _, _, _, hΘs, heq⟩ := h
  have hcomp : ContDiffAt ℝ ∞ (fun q ↦ Θ.symm (g (θ q))) p₁ :=
    (hθp ▸ hΘs).comp p₁ ((hθp ▸ hg).comp p₁ hθ)
  exact hcomp.congr_of_eventuallyEq
    (heq.mono fun q ⟨hfq, hq⟩ ↦ by dsimp only; rw [← hq, Θ.left_inv hfq])

/-- Local smooth $\mathcal{A}$-equivalence of surface map germs $f, g : \mathbb{R}^2 \to
\mathbb{R}^3$ at $(p_1, p_2)$. -/
def IsSurfaceAEquivAt (f g : ℝ² → ℝ³) (p₁ p₂ : ℝ²) : Prop :=
  ∃ (θ : OpenPartialHomeomorph ℝ² ℝ²) (Θ : OpenPartialHomeomorph ℝ³ ℝ³),
    p₁ ∈ θ.source ∧ θ p₁ = p₂ ∧ ContDiffAt ℝ ∞ θ p₁ ∧ ContDiffAt ℝ ∞ θ.symm p₂ ∧
    f p₁ ∈ Θ.source ∧ Θ (f p₁) = g p₂ ∧ ContDiffAt ℝ ∞ Θ (f p₁) ∧
      ContDiffAt ℝ ∞ Θ.symm (g p₂) ∧
    ∀ᶠ q in 𝓝 p₁, f q ∈ Θ.source ∧ Θ (f q) = g (θ q)

/-- Definitional unfolding of `WaveFront.IsSurfaceAEquivAt`. -/
theorem isSurfaceAEquivAt_def (f g : ℝ² → ℝ³) (p₁ p₂ : ℝ²) :
    IsSurfaceAEquivAt f g p₁ p₂ ↔
      ∃ (θ : OpenPartialHomeomorph ℝ² ℝ²) (Θ : OpenPartialHomeomorph ℝ³ ℝ³),
        p₁ ∈ θ.source ∧ θ p₁ = p₂ ∧ ContDiffAt ℝ ∞ θ p₁ ∧ ContDiffAt ℝ ∞ θ.symm p₂ ∧
        f p₁ ∈ Θ.source ∧ Θ (f p₁) = g p₂ ∧ ContDiffAt ℝ ∞ Θ (f p₁) ∧
          ContDiffAt ℝ ∞ Θ.symm (g p₂) ∧
        ∀ᶠ q in 𝓝 p₁, f q ∈ Θ.source ∧ Θ (f q) = g (θ q) := Iff.rfl

/-- Local smooth $\mathcal{A}$-equivalence of surface map germs is reflexive. -/
theorem IsSurfaceAEquivAt.refl (f : ℝ² → ℝ³) (p : ℝ²) : IsSurfaceAEquivAt f f p p :=
  ⟨OpenPartialHomeomorph.refl ℝ², OpenPartialHomeomorph.refl ℝ³,
    mem_univ p, rfl, contDiffAt_id, contDiffAt_id,
    mem_univ (f p), rfl, contDiffAt_id, contDiffAt_id,
    Eventually.of_forall fun q ↦ ⟨mem_univ (f q), rfl⟩⟩

/-- Local smooth $\mathcal{A}$-equivalence of surface map germs is symmetric. -/
theorem IsSurfaceAEquivAt.symm {f g : ℝ² → ℝ³} {p₁ p₂ : ℝ²}
    (h : IsSurfaceAEquivAt f g p₁ p₂) : IsSurfaceAEquivAt g f p₂ p₁ := by
  obtain ⟨θ, Θ, hp₁, hθp, hθ, hθs, hfp₁, hΘfp, hΘ, hΘs, heq⟩ := h
  have hp₂ : p₂ ∈ θ.symm.source := hθp ▸ θ.map_source hp₁
  have hθsp : θ.symm p₂ = p₁ := hθp ▸ θ.left_inv hp₁
  have hgp₂ : g p₂ ∈ Θ.symm.source := hΘfp ▸ Θ.map_source hfp₁
  have hΘsp : Θ.symm (g p₂) = f p₁ := hΘfp ▸ Θ.left_inv hfp₁
  refine ⟨θ.symm, Θ.symm, hp₂, hθsp, hθs, hθ, hgp₂, hΘsp, hΘs, hΘ, ?_⟩
  have hpull := hθs.continuousAt.tendsto.eventually (hθsp ▸ heq)
  filter_upwards [θ.open_target.mem_nhds hp₂, hpull] with q hqt ⟨hfsrc, hq⟩
  have hq' : Θ (f (θ.symm q)) = g q := by rwa [θ.right_inv hqt] at hq
  exact ⟨hq' ▸ Θ.map_source hfsrc, by rw [← hq', Θ.left_inv hfsrc]⟩

/-- Local smooth $\mathcal{A}$-equivalence of surface map germs is transitive. -/
theorem IsSurfaceAEquivAt.trans {f g k : ℝ² → ℝ³} {p₁ p₂ p₃ : ℝ²}
    (h₁ : IsSurfaceAEquivAt f g p₁ p₂) (h₂ : IsSurfaceAEquivAt g k p₂ p₃) :
    IsSurfaceAEquivAt f k p₁ p₃ := by
  obtain ⟨θ₁, Θ₁, hp₁, hθ₁p, hθ₁, hθ₁s, hfp₁, hΘ₁fp, hΘ₁, hΘ₁s, heq₁⟩ := h₁
  obtain ⟨θ₂, Θ₂, hp₂, hθ₂p, hθ₂, hθ₂s, hgp₂, hΘ₂gp, hΘ₂, hΘ₂s, heq₂⟩ := h₂
  have hθ₂sp : θ₂.symm p₃ = p₂ := hθ₂p ▸ θ₂.left_inv hp₂
  have hΘ₂sp : Θ₂.symm (k p₃) = g p₂ := hΘ₂gp ▸ Θ₂.left_inv hgp₂
  refine ⟨θ₁.trans θ₂, Θ₁.trans Θ₂, ⟨hp₁, by simpa [hθ₁p] using hp₂⟩, by simp [hθ₁p, hθ₂p],
    (hθ₁p ▸ hθ₂).comp p₁ hθ₁, (hθ₂sp ▸ hθ₁s).comp p₃ hθ₂s,
    ⟨hfp₁, by simpa [hΘ₁fp] using hgp₂⟩, by simp [hΘ₁fp, hΘ₂gp],
    (hΘ₁fp ▸ hΘ₂).comp (f p₁) hΘ₁, (hΘ₂sp ▸ hΘ₁s).comp (k p₃) hΘ₂s, ?_⟩
  have hpull := hθ₁.continuousAt.tendsto.eventually (hθ₁p ▸ heq₂)
  filter_upwards [heq₁, hpull] with q ⟨hf₁, hq₁⟩ ⟨hg₂, hq₂⟩
  exact ⟨⟨hf₁, by simpa [hq₁] using hg₂⟩, by simp [hq₁, hq₂]⟩

/-- Under `IsSurfaceAEquivAt f g p₁ p₂`, `f` inherits smoothness at `p₁` from smoothness of `g` at
`p₂`. -/
theorem IsSurfaceAEquivAt.contDiffAt_left {f g : ℝ² → ℝ³} {p₁ p₂ : ℝ²}
    (h : IsSurfaceAEquivAt f g p₁ p₂) (hg : ContDiffAt ℝ ∞ g p₂) :
    ContDiffAt ℝ ∞ f p₁ := by
  obtain ⟨θ, Θ, _, hθp, hθ, _, _, _, _, hΘs, heq⟩ := h
  have hcomp : ContDiffAt ℝ ∞ (fun q ↦ Θ.symm (g (θ q))) p₁ :=
    (hθp ▸ hΘs).comp p₁ ((hθp ▸ hg).comp p₁ hθ)
  exact hcomp.congr_of_eventuallyEq
    (heq.mono fun q ⟨hfq, hq⟩ ↦ by dsimp only; rw [← hq, Θ.left_inv hfq])

/-- Canonical normal form $(u, v) \mapsto (u, v^2)$ of a planar fold singularity. -/
def planarFoldModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 2]

/-- Canonical normal form $(u, v) \mapsto (u, v^3 + u v)$ of a planar cusp singularity. -/
def planarCuspModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 3 + q 0 * q 1]

/-- Canonical normal form $(u, v) \mapsto (u, v^4 + u v)$ of a planar swallowtail singularity. -/
def planarSwallowtailModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 4 + q 0 * q 1]

/-- Canonical normal form $(u, v) \mapsto (u, v^3 + u^2 v)$ of a planar lips singularity. -/
def planarLipsModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 3 + q 0 ^ 2 * q 1]

/-- Canonical normal form $(u, v) \mapsto (u, v^3 - u^2 v)$ of a planar beaks singularity. -/
def planarBeaksModel (q : ℝ²) : ℝ² := toLp 2 ![q 0, q 1 ^ 3 - q 0 ^ 2 * q 1]

/-- Canonical normal form $(u, v) \mapsto (u, v^2, v^3)$ of a cuspidal edge front. -/
def cuspidalEdgeModel (q : ℝ²) : ℝ³ := toLp 2 ![q 0, q 1 ^ 2, q 1 ^ 3]

/-- Canonical normal form $(u, v) \mapsto (u, 3 v^4 + u v^2, 4 v^3 + 2 u v)$ of a swallowtail
front. -/
def swallowtailFrontModel (q : ℝ²) : ℝ³ :=
  toLp 2 ![q 0, 3 * q 1 ^ 4 + q 0 * q 1 ^ 2, 4 * q 1 ^ 3 + 2 * q 0 * q 1]

/-- Coordinate evaluation of `WaveFront.planarFoldModel`. -/
@[simp, grind =] theorem planarFoldModel_apply (q : ℝ²) :
    planarFoldModel q = toLp 2 ![q 0, q 1 ^ 2] := rfl

/-- Coordinate evaluation of `WaveFront.planarCuspModel`. -/
@[simp, grind =] theorem planarCuspModel_apply (q : ℝ²) :
    planarCuspModel q = toLp 2 ![q 0, q 1 ^ 3 + q 0 * q 1] := rfl

/-- Coordinate evaluation of `WaveFront.planarSwallowtailModel`. -/
@[simp, grind =] theorem planarSwallowtailModel_apply (q : ℝ²) :
    planarSwallowtailModel q = toLp 2 ![q 0, q 1 ^ 4 + q 0 * q 1] := rfl

/-- Coordinate evaluation of `WaveFront.planarLipsModel`. -/
@[simp, grind =] theorem planarLipsModel_apply (q : ℝ²) :
    planarLipsModel q = toLp 2 ![q 0, q 1 ^ 3 + q 0 ^ 2 * q 1] := rfl

/-- Coordinate evaluation of `WaveFront.planarBeaksModel`. -/
@[simp, grind =] theorem planarBeaksModel_apply (q : ℝ²) :
    planarBeaksModel q = toLp 2 ![q 0, q 1 ^ 3 - q 0 ^ 2 * q 1] := rfl

/-- Coordinate evaluation of `WaveFront.cuspidalEdgeModel`. -/
@[simp, grind =] theorem cuspidalEdgeModel_apply (q : ℝ²) :
    cuspidalEdgeModel q = toLp 2 ![q 0, q 1 ^ 2, q 1 ^ 3] := rfl

/-- Coordinate evaluation of `WaveFront.swallowtailFrontModel`. -/
@[simp, grind =] theorem swallowtailFrontModel_apply (q : ℝ²) :
    swallowtailFrontModel q =
      toLp 2 ![q 0, 3 * q 1 ^ 4 + q 0 * q 1 ^ 2, 4 * q 1 ^ 3 + 2 * q 0 * q 1] := rfl

/-- A planar map germ `g : ℝ² → ℝ²` at `p` is a **fold** if `(g, p)` is locally $C^\infty$
$\mathcal{A}$-equivalent to `planarFoldModel` `(u, v) ↦ (u, v^2)` at `0`. -/
def IsPlanarFoldAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop := IsPlanarAEquivAt g planarFoldModel p 0

/-- A planar map germ `g : ℝ² → ℝ²` at `p` is a **cusp** if `(g, p)` is locally $C^\infty$
$\mathcal{A}$-equivalent to `planarCuspModel` `(u, v) ↦ (u, v^3 + u v)` at `0`. -/
def IsPlanarCuspAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop := IsPlanarAEquivAt g planarCuspModel p 0

/-- A planar map germ `g : ℝ² → ℝ²` at `p` is a **swallowtail** if `(g, p)` is locally $C^\infty$
$\mathcal{A}$-equivalent to `planarSwallowtailModel` `(u, v) ↦ (u, v^4 + u v)` at `0`. -/
def IsPlanarSwallowtailAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  IsPlanarAEquivAt g planarSwallowtailModel p 0

/-- A planar map germ `g : ℝ² → ℝ²` at `p` is a **lips** singularity if `(g, p)` is locally
$C^\infty$ $\mathcal{A}$-equivalent to `planarLipsModel` `(u, v) ↦ (u, v^3 + u^2 v)` at `0`. -/
def IsPlanarLipsAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop := IsPlanarAEquivAt g planarLipsModel p 0

/-- A planar map germ `g : ℝ² → ℝ²` at `p` is a **beaks** singularity if `(g, p)` is locally
$C^\infty$ $\mathcal{A}$-equivalent to `planarBeaksModel` `(u, v) ↦ (u, v^3 - u^2 v)` at `0`. -/
def IsPlanarBeaksAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop := IsPlanarAEquivAt g planarBeaksModel p 0

/-- A surface map germ `f : ℝ² → ℝ³` at `p` is a **cuspidal edge** if `(f, p)` is locally
$C^\infty$ $\mathcal{A}$-equivalent to `cuspidalEdgeModel` `(u, v) ↦ (u, v^2, v^3)` at `0`. -/
def IsCuspidalEdgeAt (f : ℝ² → ℝ³) (p : ℝ²) : Prop := IsSurfaceAEquivAt f cuspidalEdgeModel p 0

/-- A surface map germ `f : ℝ² → ℝ³` at `p` is a **swallowtail** if `(f, p)` is locally $C^\infty$
$\mathcal{A}$-equivalent to `swallowtailFrontModel` `(u, v) ↦ (u, 3 v^4 + u v^2, 4 v^3 + 2 u v)`
at `0`. -/
def IsSwallowtailFrontAt (f : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  IsSurfaceAEquivAt f swallowtailFrontModel p 0

/-- Definitional unfolding of `WaveFront.IsPlanarFoldAt`. -/
theorem isPlanarFoldAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarFoldAt g p ↔ IsPlanarAEquivAt g planarFoldModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsPlanarCuspAt`. -/
theorem isPlanarCuspAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarCuspAt g p ↔ IsPlanarAEquivAt g planarCuspModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsPlanarSwallowtailAt`. -/
theorem isPlanarSwallowtailAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarSwallowtailAt g p ↔ IsPlanarAEquivAt g planarSwallowtailModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsPlanarLipsAt`. -/
theorem isPlanarLipsAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarLipsAt g p ↔ IsPlanarAEquivAt g planarLipsModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsPlanarBeaksAt`. -/
theorem isPlanarBeaksAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarBeaksAt g p ↔ IsPlanarAEquivAt g planarBeaksModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsCuspidalEdgeAt`. -/
theorem isCuspidalEdgeAt_def (f : ℝ² → ℝ³) (p : ℝ²) :
    IsCuspidalEdgeAt f p ↔ IsSurfaceAEquivAt f cuspidalEdgeModel p 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.IsSwallowtailFrontAt`. -/
theorem isSwallowtailFrontAt_def (f : ℝ² → ℝ³) (p : ℝ²) :
    IsSwallowtailFrontAt f p ↔ IsSurfaceAEquivAt f swallowtailFrontModel p 0 := Iff.rfl

/-- Positive witness: `planarFoldModel` is a planar fold at `0`. -/
theorem isPlanarFoldAt_planarFoldModel_zero : IsPlanarFoldAt planarFoldModel 0 := .refl _ 0

/-- Positive witness: `planarCuspModel` is a planar cusp at `0`. -/
theorem isPlanarCuspAt_planarCuspModel_zero : IsPlanarCuspAt planarCuspModel 0 := .refl _ 0

/-- Positive witness: `planarSwallowtailModel` is a planar swallowtail at `0`. -/
theorem isPlanarSwallowtailAt_planarSwallowtailModel_zero :
    IsPlanarSwallowtailAt planarSwallowtailModel 0 := .refl _ 0

/-- Positive witness: `planarLipsModel` is a planar lips singularity at `0`. -/
theorem isPlanarLipsAt_planarLipsModel_zero : IsPlanarLipsAt planarLipsModel 0 := .refl _ 0

/-- Positive witness: `planarBeaksModel` is a planar beaks singularity at `0`. -/
theorem isPlanarBeaksAt_planarBeaksModel_zero : IsPlanarBeaksAt planarBeaksModel 0 := .refl _ 0

/-- Positive witness: `cuspidalEdgeModel` is a cuspidal edge at `0`. -/
theorem isCuspidalEdgeAt_cuspidalEdgeModel_zero : IsCuspidalEdgeAt cuspidalEdgeModel 0 := .refl _ 0

/-- Positive witness: `swallowtailFrontModel` is a swallowtail front at `0`. -/
theorem isSwallowtailFrontAt_swallowtailFrontModel_zero :
    IsSwallowtailFrontAt swallowtailFrontModel 0 := .refl _ 0

end AEquivalenceAndModels

/-! ### 2. Intrinsic Whitney–Rieger–Saji criteria for planar map singularities -/

section PlanarCriteria

/-- A smooth vector field `η : ℝ² → ℝ²` is an **extended null vector field** of a planar map
`g : ℝ² → ℝ²` with singularity identifier `Λ : ℝ² → ℝ` at `p` if `η` is $C^\infty$ near `p`,
`η p ≠ 0`, and `fderiv ℝ g q (η q) = 0` at every singular point `q` near `p` (where `Λ q = 0`). -/
def IsPlanarNullFieldAt (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ContDiffAt ℝ ∞ η p ∧ η p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, Λ q = 0 → fderiv ℝ g q (η q) = 0

/-- Definitional unfolding of `WaveFront.IsPlanarNullFieldAt`. -/
theorem isPlanarNullFieldAt_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) :
    IsPlanarNullFieldAt g Λ η p ↔
      ContDiffAt ℝ ∞ η p ∧ η p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, Λ q = 0 → fderiv ℝ g q (η q) = 0 := Iff.rfl

/-- An identifier `Λ : ℝ² → ℝ` is a **singularity identifier** of `g : ℝ² → ℝ²` at `p` if
`Λ` is smooth near `p` and agrees with `planarJacDet g` up to a smooth nonvanishing factor near
`p`. -/
def IsPlanarIdentifierAt (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ContDiffAt ℝ ∞ Λ p ∧
    ∃ μ : ℝ² → ℝ, ContDiffAt ℝ ∞ μ p ∧ μ p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, planarJacDet g q = μ q * Λ q

/-- Definitional unfolding of `WaveFront.IsPlanarIdentifierAt`. -/
theorem isPlanarIdentifierAt_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (p : ℝ²) :
    IsPlanarIdentifierAt g Λ p ↔
      ContDiffAt ℝ ∞ Λ p ∧
        ∃ μ : ℝ² → ℝ, ContDiffAt ℝ ∞ μ p ∧ μ p ≠ 0 ∧
          ∀ᶠ q in 𝓝 p, planarJacDet g q = μ q * Λ q := Iff.rfl

/-- The planar Jacobian determinant `planarJacDet g` is always a canonical singularity identifier
for any smooth planar map `g`. -/
theorem isPlanarIdentifierAt_planarJacDet {g : ℝ² → ℝ²} {p : ℝ²} (hg : ContDiffAt ℝ ∞ g p) :
    IsPlanarIdentifierAt g (planarJacDet g) p := by
  have hU : ContDiffAt ℝ ∞ (partialU g) p := hg.partialU (m := ∞) (by simp)
  have hV : ContDiffAt ℝ ∞ (partialV g) p := hg.partialV (m := ∞) (by simp)
  have hproj (i : Fin 2) : ContDiff ℝ ∞ (fun v : ℝ² ↦ v i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i).contDiff
  have hdet : ContDiffAt ℝ ∞ (planarJacDet g) p := by
    have hfun : planarJacDet g = fun q ↦
        partialU g q 0 * partialV g q 1 - partialU g q 1 * partialV g q 0 := funext fun _ ↦ rfl
    rw [hfun]
    exact (((hproj 0).contDiffAt.comp p hU).mul ((hproj 1).contDiffAt.comp p hV)).sub
      (((hproj 1).contDiffAt.comp p hU).mul ((hproj 0).contDiffAt.comp p hV))
  exact ⟨hdet, fun _ ↦ 1, contDiffAt_const, one_ne_zero,
    Eventually.of_forall fun _ ↦ (one_mul _).symm⟩

/-- Any two singularity identifiers of `g` at `p` vanish at `p` simultaneously. -/
theorem IsPlanarIdentifierAt.eq_zero_iff {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {p : ℝ²}
    (hΛ : IsPlanarIdentifierAt g Λ p) : Λ p = 0 ↔ planarJacDet g p = 0 := by
  obtain ⟨_, μ, _, hμ0, heq⟩ := hΛ
  rw [heq.self_of_nhds, mul_eq_zero, or_iff_right hμ0]

/-- If `Λ` is a singularity identifier of `g` at `p` with `Λ p = 0`, then `fderiv ℝ Λ p = 0` iff
`fderiv ℝ (planarJacDet g) p = 0`. -/
theorem IsPlanarIdentifierAt.fderiv_eq_zero_iff {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {p : ℝ²}
    (hΛ : IsPlanarIdentifierAt g Λ p) (hΛ0 : Λ p = 0) :
    fderiv ℝ Λ p = 0 ↔ fderiv ℝ (planarJacDet g) p = 0 := by
  obtain ⟨hΛc, μ, hμc, hμ0, heq⟩ := hΛ
  have hμd := hμc.differentiableAt (by simp)
  have hΛd := hΛc.differentiableAt (by simp)
  have heq' : planarJacDet g =ᶠ[𝓝 p] fun q ↦ μ q * Λ q := heq
  rw [heq'.fderiv_eq, fderiv_fun_mul hμd hΛd, hΛ0, zero_smul, add_zero, smul_eq_zero]
  simp [hμ0]

/-- Whitney–Rieger–Saji **fold criterion** with identifier `Λ` and null field `η`:
corank 1 at `p` (`Λ p = 0`, `fderiv ℝ g p ≠ 0`) and `η Λ (p) ≠ 0`. -/
def HasPlanarFoldWith (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
    dirDeriv η Λ p ≠ 0

/-- Whitney–Rieger–Saji **cusp criterion** with identifier `Λ` and null field `η`:
corank 1, `dΛ(p) ≠ 0`, `η Λ (p) = 0`, and `η² Λ (p) ≠ 0`. -/
def HasPlanarCuspWith (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
    fderiv ℝ Λ p ≠ 0 ∧ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0

/-- Whitney–Rieger–Saji **swallowtail criterion** with identifier `Λ` and null field `η`:
corank 1, `dΛ(p) ≠ 0`, `η Λ (p) = 0`, `η² Λ (p) = 0`, and `η³ Λ (p) ≠ 0`. -/
def HasPlanarSwallowtailWith (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
    fderiv ℝ Λ p ≠ 0 ∧ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧
    iterDirDeriv η 3 Λ p ≠ 0

/-- Whitney–Rieger–Saji **lips criterion** with identifier `Λ`:
corank 1, `dΛ(p) = 0`, and `det(Hess Λ(p)) > 0`. -/
def HasPlanarLipsWith (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (p : ℝ²) : Prop :=
  IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧
    fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det

/-- Whitney–Rieger–Saji **beaks criterion** with identifier `Λ` and null field `η`:
corank 1, `dΛ(p) = 0`, `det(Hess Λ(p)) < 0`, and `η² Λ (p) ≠ 0`. -/
def HasPlanarBeaksWith (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
    fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0

/-- Definitional unfolding of `WaveFront.HasPlanarFoldWith`. -/
theorem hasPlanarFoldWith_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) :
    HasPlanarFoldWith g Λ η p ↔
      IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
        dirDeriv η Λ p ≠ 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.HasPlanarCuspWith`. -/
theorem hasPlanarCuspWith_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) :
    HasPlanarCuspWith g Λ η p ↔
      IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
        fderiv ℝ Λ p ≠ 0 ∧ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.HasPlanarSwallowtailWith`. -/
theorem hasPlanarSwallowtailWith_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) :
    HasPlanarSwallowtailWith g Λ η p ↔
      IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
        fderiv ℝ Λ p ≠ 0 ∧ dirDeriv η Λ p = 0 ∧ iterDirDeriv η 2 Λ p = 0 ∧
        iterDirDeriv η 3 Λ p ≠ 0 := Iff.rfl

/-- Definitional unfolding of `WaveFront.HasPlanarLipsWith`. -/
theorem hasPlanarLipsWith_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (p : ℝ²) :
    HasPlanarLipsWith g Λ p ↔
      IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧
        fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det := Iff.rfl

/-- Definitional unfolding of `WaveFront.HasPlanarBeaksWith`. -/
theorem hasPlanarBeaksWith_def (g : ℝ² → ℝ²) (Λ : ℝ² → ℝ) (η : ℝ² → ℝ²) (p : ℝ²) :
    HasPlanarBeaksWith g Λ η p ↔
      IsPlanarCorankOneAt g p ∧ IsPlanarIdentifierAt g Λ p ∧ IsPlanarNullFieldAt g Λ η p ∧
        fderiv ℝ Λ p = 0 ∧ (planarHessian Λ p).det < 0 ∧ iterDirDeriv η 2 Λ p ≠ 0 := Iff.rfl

/-- Intrinsic Whitney–Rieger–Saji **fold** differential criterion predicate. -/
def SatisfiesPlanarFoldCriterionAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ∃ Λ η, HasPlanarFoldWith g Λ η p

/-- Intrinsic Whitney–Rieger–Saji **cusp** differential criterion predicate. -/
def SatisfiesPlanarCuspCriterionAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ∃ Λ η, HasPlanarCuspWith g Λ η p

/-- Intrinsic Whitney–Rieger–Saji **swallowtail** differential criterion predicate. -/
def SatisfiesPlanarSwallowtailCriterionAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ∃ Λ η, HasPlanarSwallowtailWith g Λ η p

/-- Intrinsic Whitney–Rieger–Saji **lips** differential criterion predicate. -/
def SatisfiesPlanarLipsCriterionAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ∃ Λ, HasPlanarLipsWith g Λ p

/-- Intrinsic Whitney–Rieger–Saji **beaks** differential criterion predicate. -/
def SatisfiesPlanarBeaksCriterionAt (g : ℝ² → ℝ²) (p : ℝ²) : Prop :=
  ∃ Λ η, HasPlanarBeaksWith g Λ η p

/-- Definitional unfolding of `WaveFront.SatisfiesPlanarFoldCriterionAt`. -/
theorem satisfiesPlanarFoldCriterionAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    SatisfiesPlanarFoldCriterionAt g p ↔ ∃ Λ η, HasPlanarFoldWith g Λ η p := Iff.rfl

/-- Definitional unfolding of `WaveFront.SatisfiesPlanarCuspCriterionAt`. -/
theorem satisfiesPlanarCuspCriterionAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    SatisfiesPlanarCuspCriterionAt g p ↔ ∃ Λ η, HasPlanarCuspWith g Λ η p := Iff.rfl

/-- Definitional unfolding of `WaveFront.SatisfiesPlanarSwallowtailCriterionAt`. -/
theorem satisfiesPlanarSwallowtailCriterionAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    SatisfiesPlanarSwallowtailCriterionAt g p ↔ ∃ Λ η, HasPlanarSwallowtailWith g Λ η p := Iff.rfl

/-- Definitional unfolding of `WaveFront.SatisfiesPlanarLipsCriterionAt`. -/
theorem satisfiesPlanarLipsCriterionAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    SatisfiesPlanarLipsCriterionAt g p ↔ ∃ Λ, HasPlanarLipsWith g Λ p := Iff.rfl

/-- Definitional unfolding of `WaveFront.SatisfiesPlanarBeaksCriterionAt`. -/
theorem satisfiesPlanarBeaksCriterionAt_def (g : ℝ² → ℝ²) (p : ℝ²) :
    SatisfiesPlanarBeaksCriterionAt g p ↔ ∃ Λ η, HasPlanarBeaksWith g Λ η p := Iff.rfl

/-- Two smooth singularity identifiers `Λ₁, Λ₂` of `g` at `p` are related by
`Λ₂ =ᶠ[𝓝 p] μ * Λ₁` for a smooth function `μ` with `μ p ≠ 0`. -/
theorem IsPlanarIdentifierAt.exists_mul_eventuallyEq {g : ℝ² → ℝ²} {Λ₁ Λ₂ : ℝ² → ℝ} {p : ℝ²}
    (h₁ : IsPlanarIdentifierAt g Λ₁ p) (h₂ : IsPlanarIdentifierAt g Λ₂ p) :
    ∃ μ : ℝ² → ℝ, ContDiffAt ℝ ∞ μ p ∧ μ p ≠ 0 ∧ Λ₂ =ᶠ[𝓝 p] fun q ↦ μ q * Λ₁ q := by
  obtain ⟨_, μ₁, hμ₁c, hμ₁0, heq₁⟩ := h₁
  obtain ⟨_, μ₂, hμ₂c, hμ₂0, heq₂⟩ := h₂
  refine ⟨fun q ↦ μ₁ q / μ₂ q, hμ₁c.div hμ₂c hμ₂0, div_ne_zero hμ₁0 hμ₂0, ?_⟩
  filter_upwards [heq₁, heq₂, hμ₂c.continuousAt.eventually_ne hμ₂0] with q hq₁ hq₂ hμ₂q
  have h12 : μ₂ q * Λ₂ q = μ₁ q * Λ₁ q := hq₂.symm.trans hq₁
  rw [div_mul_eq_mul_div, eq_div_iff hμ₂q, mul_comm (Λ₂ q)]
  exact h12

/-- For a corank-1 planar map `g` at `p`, any two extended null fields `η₁, η₂` agree up to a
nonzero scalar at `p`. -/
theorem IsPlanarNullFieldAt.exists_smul_at {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {η₁ η₂ : ℝ² → ℝ²} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p) (hΛ : IsPlanarIdentifierAt g Λ p)
    (hη₁ : IsPlanarNullFieldAt g Λ η₁ p) (hη₂ : IsPlanarNullFieldAt g Λ η₂ p) :
    ∃ c : ℝ, c ≠ 0 ∧ η₂ p = c • η₁ p := by
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hk₁ : fderiv ℝ g p (η₁ p) = 0 := hη₁.2.2.self_of_nhds hΛ0
  have hk₂ : fderiv ℝ g p (η₂ p) = 0 := hη₂.2.2.self_of_nhds hΛ0
  have hne := hcor.2
  rw [fderiv_ne_zero_iff_partialU_or_partialV] at hne
  have hexp₁ : η₁ p 0 • partialU g p + η₁ p 1 • partialV g p = 0 := by
    rwa [← fderiv_eq_partialU_add_partialV]
  have hexp₂ : η₂ p 0 • partialU g p + η₂ p 1 • partialV g p = 0 := by
    rwa [← fderiv_eq_partialU_add_partialV]
  have hdet : η₁ p 0 * η₂ p 1 - η₁ p 1 * η₂ p 0 = 0 := by
    rcases hne with hu | hv
    · have hcomb : (η₁ p 0 * η₂ p 1 - η₁ p 1 * η₂ p 0) • partialU g p = 0 := by
        have h1 := congrArg (fun v : ℝ² ↦ η₂ p 1 • v) hexp₁
        have h2 := congrArg (fun v : ℝ² ↦ η₁ p 1 • v) hexp₂
        simp only [smul_add, smul_smul, smul_zero] at h1 h2
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero] at hsub
        rw [← hsub]; module
      exact (smul_eq_zero.mp hcomb).resolve_right hu
    · have hcomb : (η₁ p 0 * η₂ p 1 - η₁ p 1 * η₂ p 0) • partialV g p = 0 := by
        have h1 := congrArg (fun v : ℝ² ↦ η₁ p 0 • v) hexp₂
        have h2 := congrArg (fun v : ℝ² ↦ η₂ p 0 • v) hexp₁
        simp only [smul_add, smul_smul, smul_zero] at h1 h2
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero] at hsub
        rw [← hsub]; module
      exact (smul_eq_zero.mp hcomb).resolve_right hv
  by_cases h0 : η₁ p 0 ≠ 0
  · refine ⟨η₂ p 0 / η₁ p 0, ?_, ?_⟩
    · intro hc
      have h20 : η₂ p 0 = 0 := (div_eq_zero_iff.mp hc).resolve_right h0
      have h21 : η₂ p 1 = 0 := by
        rw [h20, mul_zero, sub_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h0
      exact hη₂.2.1 (by ext i; fin_cases i <;> assumption)
    · ext i; fin_cases i
      · simp [div_mul_cancel₀ _ h0]
      · change η₂ p 1 = (η₂ p 0 / η₁ p 0) * η₁ p 1
        rw [div_mul_eq_mul_div, eq_div_iff h0]; linarith
  · push Not at h0
    have h1 : η₁ p 1 ≠ 0 := fun h1 ↦ hη₁.2.1 (by ext i; fin_cases i <;> assumption)
    refine ⟨η₂ p 1 / η₁ p 1, ?_, ?_⟩
    · intro hc
      have h21 : η₂ p 1 = 0 := (div_eq_zero_iff.mp hc).resolve_right h1
      have h20 : η₂ p 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h1
      exact hη₂.2.1 (by ext i; fin_cases i <;> assumption)
    · ext i; fin_cases i
      · change η₂ p 0 = (η₂ p 1 / η₁ p 1) * η₁ p 0
        rw [h0, mul_zero]
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h1
      · simp [div_mul_cancel₀ _ h1]

/-- **Identifier and null-field independence of the fold criterion**: if `(Λ, η)` is any
singularity identifier and extended null field of `g` at a corank-1 point `p`, then
`SatisfiesPlanarFoldCriterionAt g p ↔ dirDeriv η Λ p ≠ 0`. -/
theorem satisfiesPlanarFoldCriterionAt_iff_of_identifier_null {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ}
    {η : ℝ² → ℝ²} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p) (hΛ : IsPlanarIdentifierAt g Λ p)
    (hη : IsPlanarNullFieldAt g Λ η p) :
    SatisfiesPlanarFoldCriterionAt g p ↔ dirDeriv η Λ p ≠ 0 := by
  refine ⟨fun ⟨Λ', η', _, hΛ', hη', hne'⟩ ↦ ?_, fun hne ↦ ⟨Λ, η, hcor, hΛ, hη, hne⟩⟩
  obtain ⟨μ, hμc, hμ0, heq⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hη'_on : IsPlanarNullFieldAt g Λ η' p := by
    refine ⟨hη'.1, hη'.2.1, ?_⟩
    filter_upwards [heq, hη'.2.2] with q hq hnull hΛq
    exact hnull (by simp [hq, hΛq])
  obtain ⟨c, hc0, hsmul⟩ := hη.exists_smul_at hcor hΛ hη'_on
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hdir : dirDeriv η' Λ' p = c * (μ p * dirDeriv η Λ p) := by
    rw [dirDeriv_def, heq.fderiv_eq, hsmul, map_smul, smul_eq_mul]
    congr 1
    exact dirDeriv_mul_of_eq_zero (hμc.differentiableAt (by simp))
      (hΛ.1.differentiableAt (by simp)) hΛ0
  rw [hdir] at hne'
  intro h0; exact hne' (by simp [h0])

/-- **Identifier independence of the lips criterion**: for any singularity identifier `Λ` of `g`
at a corank-1 point `p`,
`SatisfiesPlanarLipsCriterionAt g p ↔ fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det`. -/
theorem satisfiesPlanarLipsCriterionAt_iff_of_identifier {g : ℝ² → ℝ²} {Λ : ℝ² → ℝ} {p : ℝ²}
    (hcor : IsPlanarCorankOneAt g p) (hΛ : IsPlanarIdentifierAt g Λ p) :
    SatisfiesPlanarLipsCriterionAt g p ↔ fderiv ℝ Λ p = 0 ∧ 0 < (planarHessian Λ p).det := by
  refine ⟨fun ⟨Λ', _, hΛ', hcrit', hpos'⟩ ↦ ?_, fun ⟨hc, hp⟩ ↦ ⟨Λ, hcor, hΛ, hc, hp⟩⟩
  obtain ⟨μ, hμc, hμ0, heq⟩ := hΛ.exists_mul_eventuallyEq hΛ'
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hcrit : fderiv ℝ Λ p = 0 := by
    rw [hΛ.fderiv_eq_zero_iff hΛ0, ← hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1)]
    exact hcrit'
  have hhess : planarHessian Λ' p = planarHessian (fun q ↦ μ q * Λ q) p := by
    ext i j
    simp only [planarHessian_apply]
    have hf : (fun q ↦ fderiv ℝ Λ' q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
        fun q ↦ fderiv ℝ (fun r ↦ μ r * Λ r) q (EuclideanSpace.single j 1) :=
      heq.eventually_nhds.mono fun q (hq : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r) ↦ by
        dsimp only; rw [hq.fderiv_eq]
    rw [hf.fderiv_eq]
  have hdet : (planarHessian Λ' p).det = (μ p) ^ 2 * (planarHessian Λ p).det := by
    rw [hhess]
    exact planarHessian_det_mul_of_critical (hμc.of_le (by simp)) (hΛ.1.of_le (by simp)) hΛ0 hcrit
  rw [hdet] at hpos'
  exact ⟨hcrit, (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hμ0)).mp hpos'⟩

/-- **Identifier and null-field independence of the beaks criterion** under smooth nonvanishing
rescalings `Λ' = μ * Λ` and `η' = c * η`. -/
theorem HasPlanarBeaksWith.of_mul_smul {g : ℝ² → ℝ²} {Λ Λ' μ c : ℝ² → ℝ} {η η' : ℝ² → ℝ²}
    {p : ℝ²} (hb : HasPlanarBeaksWith g Λ η p)
    (hΛ' : IsPlanarIdentifierAt g Λ' p) (hμ : ContDiffAt ℝ ∞ μ p) (hμ0 : μ p ≠ 0)
    (heqΛ : Λ' =ᶠ[𝓝 p] fun q ↦ μ q * Λ q)
    (hη' : IsPlanarNullFieldAt g Λ' η' p) (hc : ContDiffAt ℝ ∞ c p) (hc0 : c p ≠ 0)
    (heqη : η' =ᶠ[𝓝 p] fun q ↦ c q • η q) :
    HasPlanarBeaksWith g Λ' η' p := by
  obtain ⟨hcor, hΛ, hη, hcrit, hneg, h2ne⟩ := hb
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hcrit' : fderiv ℝ Λ' p = 0 := by
    rw [hΛ'.fderiv_eq_zero_iff (hΛ'.eq_zero_iff.mpr hcor.1), ← hΛ.fderiv_eq_zero_iff hΛ0]
    exact hcrit
  have hdet' : (planarHessian Λ' p).det < 0 := by
    have hhess : planarHessian Λ' p = planarHessian (fun q ↦ μ q * Λ q) p := by
      ext i j; simp only [planarHessian_apply]
      have hf : (fun q ↦ fderiv ℝ Λ' q (EuclideanSpace.single j 1)) =ᶠ[𝓝 p]
          fun q ↦ fderiv ℝ (fun r ↦ μ r * Λ r) q (EuclideanSpace.single j 1) :=
        heqΛ.eventually_nhds.mono fun q (hq : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r) ↦ by
          dsimp only; rw [hq.fderiv_eq]
      rw [hf.fderiv_eq]
    rw [hhess, planarHessian_det_mul_of_critical (hμ.of_le (by simp)) (hΛ.1.of_le (by simp))
      hΛ0 hcrit]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hμ0) hneg
  have h1 : dirDeriv η Λ p = 0 := by rw [dirDeriv_def, hcrit]; simp
  have hμΛ_c2 : ContDiffAt ℝ 2 (fun q ↦ μ q * Λ q) p := (hμ.mul hΛ.1).of_le (by simp)
  have hη_c1 : ContDiffAt ℝ 1 η p := hη.1.of_le (by simp)
  have hXμΛ_d : DifferentiableAt ℝ (dirDeriv η (fun q ↦ μ q * Λ q)) p :=
    (hη_c1.dirDeriv hμΛ_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2_eq : iterDirDeriv η' 2 Λ' p = (c p) ^ 2 * (μ p * iterDirDeriv η 2 Λ p) := by
    have h1_ev : dirDeriv η' Λ' =ᶠ[𝓝 p] dirDeriv (fun q ↦ c q • η q) (fun q ↦ μ q * Λ q) := by
      filter_upwards [heqη, heqΛ.eventually_nhds] with q hqη (hqΛ : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r)
      rw [dirDeriv_def, dirDeriv_def, hqη, hqΛ.fderiv_eq]
    rw [iterDirDeriv_two, dirDeriv_def, heqη.self_of_nhds, h1_ev.fderiv_eq]
    change iterDirDeriv (fun q ↦ c q • η q) 2 (fun q ↦ μ q * Λ q) p = _
    have hdir0 : dirDeriv η (fun q ↦ μ q * Λ q) p = 0 := by
      rw [dirDeriv_mul_of_eq_zero (hμ.differentiableAt (by simp))
        (hΛ.1.differentiableAt (by simp)) hΛ0, h1, mul_zero]
    rw [iterDirDeriv_two_smul_field_of_eq_zero (hc.differentiableAt (by simp)) hXμΛ_d hdir0,
      iterDirDeriv_two_mul_of_eq_zero hη_c1 (hμ.of_le (by simp)) (hΛ.1.of_le (by simp)) hΛ0 h1,
      smul_eq_mul]
  refine ⟨hcor, hΛ', hη', hcrit', hdet', ?_⟩
  rw [h2_eq]
  exact mul_ne_zero (pow_ne_zero 2 hc0) (mul_ne_zero hμ0 h2ne)

/-- **Identifier and null-field independence of the cusp criterion** under smooth nonvanishing
rescalings `Λ' = μ * Λ` and `η' = c * η`. -/
theorem HasPlanarCuspWith.of_mul_smul {g : ℝ² → ℝ²} {Λ Λ' μ c : ℝ² → ℝ} {η η' : ℝ² → ℝ²}
    {p : ℝ²} (hc_cusp : HasPlanarCuspWith g Λ η p)
    (hΛ' : IsPlanarIdentifierAt g Λ' p) (hμ : ContDiffAt ℝ ∞ μ p) (hμ0 : μ p ≠ 0)
    (heqΛ : Λ' =ᶠ[𝓝 p] fun q ↦ μ q * Λ q)
    (hη' : IsPlanarNullFieldAt g Λ' η' p) (hc : ContDiffAt ℝ ∞ c p) (hc0 : c p ≠ 0)
    (heqη : η' =ᶠ[𝓝 p] fun q ↦ c q • η q) :
    HasPlanarCuspWith g Λ' η' p := by
  obtain ⟨hcor, hΛ, hη, hreg, h1, h2ne⟩ := hc_cusp
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hreg' : fderiv ℝ Λ' p ≠ 0 := by
    intro h0
    exact hreg ((hΛ.fderiv_eq_zero_iff hΛ0).mpr ((hΛ'.fderiv_eq_zero_iff
      (hΛ'.eq_zero_iff.mpr hcor.1)).mp h0))
  have hdir0 : dirDeriv η (fun q ↦ μ q * Λ q) p = 0 := by
    rw [dirDeriv_mul_of_eq_zero (hμ.differentiableAt (by simp))
      (hΛ.1.differentiableAt (by simp)) hΛ0, h1, mul_zero]
  have h1' : dirDeriv η' Λ' p = 0 := by
    rw [dirDeriv_def, heqη.self_of_nhds, heqΛ.fderiv_eq, map_smul, smul_eq_mul]
    change c p * dirDeriv η (fun q ↦ μ q * Λ q) p = 0
    rw [hdir0, mul_zero]
  have hμΛ_c2 : ContDiffAt ℝ 2 (fun q ↦ μ q * Λ q) p := (hμ.mul hΛ.1).of_le (by simp)
  have hη_c1 : ContDiffAt ℝ 1 η p := hη.1.of_le (by simp)
  have hXμΛ_d : DifferentiableAt ℝ (dirDeriv η (fun q ↦ μ q * Λ q)) p :=
    (hη_c1.dirDeriv hμΛ_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2' : iterDirDeriv η' 2 Λ' p = (c p) ^ 2 * (μ p * iterDirDeriv η 2 Λ p) := by
    have h1_ev : dirDeriv η' Λ' =ᶠ[𝓝 p] dirDeriv (fun q ↦ c q • η q) (fun q ↦ μ q * Λ q) := by
      filter_upwards [heqη, heqΛ.eventually_nhds] with q hqη (hqΛ : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r)
      rw [dirDeriv_def, dirDeriv_def, hqη, hqΛ.fderiv_eq]
    rw [iterDirDeriv_two, dirDeriv_def, heqη.self_of_nhds, h1_ev.fderiv_eq]
    change iterDirDeriv (fun q ↦ c q • η q) 2 (fun q ↦ μ q * Λ q) p = _
    rw [iterDirDeriv_two_smul_field_of_eq_zero (hc.differentiableAt (by simp)) hXμΛ_d hdir0,
      iterDirDeriv_two_mul_of_eq_zero hη_c1 (hμ.of_le (by simp)) (hΛ.1.of_le (by simp)) hΛ0 h1,
      smul_eq_mul]
  refine ⟨hcor, hΛ', hη', hreg', h1', ?_⟩
  rw [h2']
  exact mul_ne_zero (pow_ne_zero 2 hc0) (mul_ne_zero hμ0 h2ne)

/-- **Identifier and null-field independence of the swallowtail criterion** under smooth
nonvanishing rescalings `Λ' = μ * Λ` and `η' = c * η`. -/
theorem HasPlanarSwallowtailWith.of_mul_smul {g : ℝ² → ℝ²} {Λ Λ' μ c : ℝ² → ℝ}
    {η η' : ℝ² → ℝ²} {p : ℝ²} (hsw : HasPlanarSwallowtailWith g Λ η p)
    (hΛ' : IsPlanarIdentifierAt g Λ' p) (hμ : ContDiffAt ℝ ∞ μ p) (hμ0 : μ p ≠ 0)
    (heqΛ : Λ' =ᶠ[𝓝 p] fun q ↦ μ q * Λ q)
    (hη' : IsPlanarNullFieldAt g Λ' η' p) (hc : ContDiffAt ℝ ∞ c p) (hc0 : c p ≠ 0)
    (heqη : η' =ᶠ[𝓝 p] fun q ↦ c q • η q) :
    HasPlanarSwallowtailWith g Λ' η' p := by
  obtain ⟨hcor, hΛ, hη, hreg, h1, h2, h3ne⟩ := hsw
  have hΛ0 : Λ p = 0 := hΛ.eq_zero_iff.mpr hcor.1
  have hreg' : fderiv ℝ Λ' p ≠ 0 := by
    intro h0
    exact hreg ((hΛ.fderiv_eq_zero_iff hΛ0).mpr ((hΛ'.fderiv_eq_zero_iff
      (hΛ'.eq_zero_iff.mpr hcor.1)).mp h0))
  have hdir0 : dirDeriv η (fun q ↦ μ q * Λ q) p = 0 := by
    rw [dirDeriv_mul_of_eq_zero (hμ.differentiableAt (by simp))
      (hΛ.1.differentiableAt (by simp)) hΛ0, h1, mul_zero]
  have hdir20 : iterDirDeriv η 2 (fun q ↦ μ q * Λ q) p = 0 := by
    rw [iterDirDeriv_two_mul_of_eq_zero (hη.1.of_le (by simp)) (hμ.of_le (by simp))
      (hΛ.1.of_le (by simp)) hΛ0 h1, h2, mul_zero]
  have h1_ev : dirDeriv η' Λ' =ᶠ[𝓝 p] dirDeriv (fun q ↦ c q • η q) (fun q ↦ μ q * Λ q) := by
    filter_upwards [heqη, heqΛ.eventually_nhds] with q hqη (hqΛ : Λ' =ᶠ[𝓝 q] fun r ↦ μ r * Λ r)
    rw [dirDeriv_def, dirDeriv_def, hqη, hqΛ.fderiv_eq]
  have h2_ev : iterDirDeriv η' 2 Λ' =ᶠ[𝓝 p]
      iterDirDeriv (fun q ↦ c q • η q) 2 (fun q ↦ μ q * Λ q) := by
    filter_upwards [heqη, h1_ev.eventually_nhds] with q hqη
      (hq1 : dirDeriv η' Λ' =ᶠ[𝓝 q] dirDeriv (fun r ↦ c r • η r) (fun r ↦ μ r * Λ r))
    rw [iterDirDeriv_two, iterDirDeriv_two, dirDeriv_def, dirDeriv_def, hqη, hq1.fderiv_eq]
  have hμΛ_c2 : ContDiffAt ℝ 2 (fun q ↦ μ q * Λ q) p := (hμ.mul hΛ.1).of_le (by simp)
  have hη_c1 : ContDiffAt ℝ 1 η p := hη.1.of_le (by simp)
  have hXμΛ_d : DifferentiableAt ℝ (dirDeriv η (fun q ↦ μ q * Λ q)) p :=
    (hη_c1.dirDeriv hμΛ_c2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1' : dirDeriv η' Λ' p = 0 := by
    rw [h1_ev.self_of_nhds, dirDeriv_smul_field, hdir0, smul_zero]
  have h2' : iterDirDeriv η' 2 Λ' p = 0 := by
    rw [h2_ev.self_of_nhds, iterDirDeriv_two_smul_field_of_eq_zero (hc.differentiableAt (by simp))
      hXμΛ_d hdir0, hdir20, smul_zero]
  have h3' : iterDirDeriv η' 3 Λ' p = (c p) ^ 3 * (μ p * iterDirDeriv η 3 Λ p) := by
    rw [iterDirDeriv_succ, dirDeriv_def, heqη.self_of_nhds, h2_ev.fderiv_eq]
    change iterDirDeriv (fun q ↦ c q • η q) 3 (fun q ↦ μ q * Λ q) p = _
    rw [iterDirDeriv_three_smul_field_of_eq_zero (hη.1.of_le (by simp)) (hc.of_le (by simp))
        ((hμ.mul hΛ.1).of_le (by simp)) hdir0 hdir20,
      iterDirDeriv_three_mul_of_eq_zero (hη.1.of_le (by simp)) (hμ.of_le (by simp))
        (hΛ.1.of_le (by simp)) hΛ0 h1 h2, smul_eq_mul]
  refine ⟨hcor, hΛ', hη', hreg', h1', h2', ?_⟩
  rw [h3']
  exact mul_ne_zero (pow_ne_zero 3 hc0) (mul_ne_zero hμ0 h3ne)

/-- Helper lemma for planar maps of the special form `(u, v) ↦ (u, F(u, v))`: computes
`planarJacDet`. -/
theorem planarJacDet_graph {F : ℝ² → ℝ} {p : ℝ²} (hF : DifferentiableAt ℝ F p) :
    planarJacDet (fun q : ℝ² ↦ toLp 2 ![q 0, F q]) p = partialV F p := by
  let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  have hfun : (fun q : ℝ² ↦ (toLp 2 ![q 0, F q] : ℝ²)) =
      fun q ↦ q 0 • e0 + F q • e1 := by
    funext q; ext i; fin_cases i <;> simp [e0, e1]
  have hp0 : DifferentiableAt ℝ (fun q : ℝ² ↦ q 0) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have h0_smul : DifferentiableAt ℝ (fun q : ℝ² ↦ q 0 • e0) p :=
    hp0.fun_smul (differentiableAt_const e0)
  have hF_smul : DifferentiableAt ℝ (fun q : ℝ² ↦ F q • e1) p :=
    hF.fun_smul (differentiableAt_const e1)
  have hU : partialU (fun q : ℝ² ↦ (toLp 2 ![q 0, F q] : ℝ²)) p =
      (1 : ℝ) • e0 + partialU F p • e1 := by
    rw [hfun, partialU_add h0_smul hF_smul, partialU_smul hp0 (differentiableAt_const e0),
      partialU_smul hF (differentiableAt_const e1), partialU_const, partialU_const,
      smul_zero, add_zero, smul_zero, add_zero]
    have h1 : partialU (fun q : ℝ² ↦ q 0) p = 1 := by
      rw [partialU_def]
      simpa using ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv) ▸ rfl
    rw [h1]
  have hV : partialV (fun q : ℝ² ↦ (toLp 2 ![q 0, F q] : ℝ²)) p = partialV F p • e1 := by
    rw [hfun, partialV_add h0_smul hF_smul, partialV_smul hp0 (differentiableAt_const e0),
      partialV_smul hF (differentiableAt_const e1), partialV_const, partialV_const,
      smul_zero, add_zero, smul_zero, add_zero]
    have h0 : partialV (fun q : ℝ² ↦ q 0) p = 0 := by
      rw [partialV_def]
      simpa using ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fderiv) ▸ rfl
    rw [h0, zero_smul, zero_add]
  rw [planarJacDet_def, hU, hV]
  simp [e0, e1]

/-- Positive witness for `SatisfiesPlanarFoldCriterionAt`: `planarFoldModel` `(u, v) ↦ (u, v^2)`
satisfies the fold differential criterion at `0`. -/
theorem satisfiesPlanarFoldCriterionAt_planarFoldModel_zero :
    SatisfiesPlanarFoldCriterionAt planarFoldModel 0 := by
  let e0 : ℝ² := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single 1 (1 : ℝ)
  have hF : ContDiff ℝ ∞ (fun q : ℝ² ↦ q 1 ^ 2) :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff).pow 2
  have hmod : ContDiff ℝ ∞ planarFoldModel := by
    have hfun : planarFoldModel = fun q : ℝ² ↦ q 0 • e0 + (q 1 ^ 2) • e1 := by
      funext q; ext i; fin_cases i <;> simp [e0, e1]
    rw [hfun]
    exact (((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff).smul contDiff_const).add
      (hF.smul contDiff_const)
  have hjac : planarJacDet planarFoldModel = fun q : ℝ² ↦ 2 * q 1 := by
    funext q
    rw [show planarFoldModel = fun r : ℝ² ↦ toLp 2 ![r 0, r 1 ^ 2] from rfl,
      planarJacDet_graph (hF.differentiable (by simp) q),
      partialV_eq_deriv (hF.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ (toLp 2 ![q 0, t] : ℝ²) 1 ^ 2) = fun t : ℝ ↦ t ^ 2 := by
      funext t; simp
    rw [h1]
    simp [(hasDerivAt_pow 2 (q 1)).deriv]
  have hcor : IsPlanarCorankOneAt planarFoldModel 0 := by
    refine ⟨by simp [hjac], fun h0 ↦ ?_⟩
    have hU : partialU planarFoldModel 0 = e0 := by
      rw [partialU_eq_deriv (hmod.differentiable (by simp) 0)]
      have h1 : (fun t : ℝ ↦ planarFoldModel (toLp 2 ![t, (0 : ℝ²) 1])) =
          fun t : ℝ ↦ t • e0 := by
        funext t; ext i; fin_cases i <;> simp [e0]
      rw [h1]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0).deriv
    have hU0 : partialU planarFoldModel 0 = 0 := by simp [partialU_def, h0]
    have h01 := congrArg (fun v : ℝ² ↦ v 0) (hU.symm.trans hU0)
    simp [e0] at h01
  let η : ℝ² → ℝ² := fun _ ↦ e1
  have hη : IsPlanarNullFieldAt planarFoldModel (planarJacDet planarFoldModel) η 0 := by
    refine ⟨contDiffAt_const, fun h ↦ by
        have h01 := congrArg (fun v : ℝ² ↦ v 1) h; simp [η, e1] at h01,
      Eventually.of_forall fun q hq ↦ ?_⟩
    have hq1 : q 1 = 0 := by rw [hjac] at hq; linarith
    change partialV planarFoldModel q = 0
    rw [partialV_eq_deriv (hmod.differentiable (by simp) q)]
    have h1 : (fun t : ℝ ↦ planarFoldModel (toLp 2 ![q 0, t])) =
        fun t : ℝ ↦ q 0 • e0 + t ^ 2 • e1 := by
      funext t; ext i; fin_cases i <;> simp [e0, e1]
    rw [h1]
    have hd : HasDerivAt (fun t : ℝ ↦ q 0 • e0 + t ^ 2 • e1) ((0 : ℝ²) + (2 * q 1) • e1) (q 1) :=
      (hasDerivAt_const (q 1) (q 0 • e0)).fun_add
        (by simpa using (hasDerivAt_pow 2 (q 1)).smul_const e1)
    rw [hd.deriv, hq1]; simp
  refine ⟨planarJacDet planarFoldModel, η, hcor,
    isPlanarIdentifierAt_planarJacDet hmod.contDiffAt, hη, ?_⟩
  change partialV (planarJacDet planarFoldModel) 0 ≠ 0
  have hd2 : DifferentiableAt ℝ (fun q : ℝ² ↦ 2 * q 1) 0 :=
    (differentiableAt_const (2 : ℝ)).fun_mul
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  rw [hjac, partialV_eq_deriv hd2]
  have h1 : (fun t : ℝ ↦ 2 * (toLp 2 ![(0 : ℝ²) 0, t] : ℝ²) 1) = fun t : ℝ ↦ 2 * t := by
    funext t; simp
  rw [h1]
  have hd : deriv (fun t : ℝ ↦ 2 * t) 0 = 2 := by simp
  change deriv (fun t : ℝ ↦ 2 * t) 0 ≠ 0
  rw [hd]; norm_num

/-- Negative witness: the identity map on `ℝ²` does not satisfy the fold criterion at `0`. -/
theorem not_satisfiesPlanarFoldCriterionAt_id_zero :
    ¬ SatisfiesPlanarFoldCriterionAt (id : ℝ² → ℝ²) 0 :=
  fun ⟨_, _, hcor, _⟩ ↦ not_isPlanarCorankOneAt_id hcor

/-- Negative witness: the identity map on `ℝ²` does not satisfy the lips criterion at `0`. -/
theorem not_satisfiesPlanarLipsCriterionAt_id_zero :
    ¬ SatisfiesPlanarLipsCriterionAt (id : ℝ² → ℝ²) 0 :=
  fun ⟨_, hcor, _⟩ ↦ not_isPlanarCorankOneAt_id hcor

end PlanarCriteria

/-! ### 3. Frontals, wave fronts, and adapted coordinate systems -/

section FrontsAndAdaptedCoordinates

/-- The **signed area density function** $\lambda(q) = \det(f_u, f_v, \nu)(q)$ of a frontal
`(f, ν)` on `ℝ²`. -/
def signedAreaDensity (f ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  tripleProduct3 (partialU f q) (partialV f q) (ν q)

/-- Definitional unfolding of `WaveFront.signedAreaDensity`. -/
theorem signedAreaDensity_def (f ν : ℝ² → ℝ³) (q : ℝ²) :
    signedAreaDensity f ν q =
      tripleProduct3 (partialU f q) (partialV f q) (ν q) := rfl

/-- The **Gauss-map singularity identifier** $\Lambda(q) = \det(\nu_u, \nu_v, \nu)(q)$ of a
unit normal map `ν : ℝ² → ℝ³`. -/
def gaussIdentifier (ν : ℝ² → ℝ³) (q : ℝ²) : ℝ :=
  tripleProduct3 (partialU ν q) (partialV ν q) (ν q)

/-- Definitional unfolding of `WaveFront.gaussIdentifier`. -/
theorem gaussIdentifier_def (ν : ℝ² → ℝ³) (q : ℝ²) :
    gaussIdentifier ν q =
      tripleProduct3 (partialU ν q) (partialV ν q) (ν q) := rfl

/-- A pair `(f, ν)` is a **smooth frontal** on an open set `U ⊆ ℝ²` if `f` and `ν` are $C^\infty$
on `U`, `‖ν q‖ = 1`, and `inner ℝ (fderiv ℝ f q w) (ν q) = 0` for all `q ∈ U` and `w : ℝ²`. -/
def IsFrontalOn (f ν : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ ν U ∧
    ∀ q ∈ U, ‖ν q‖ = 1 ∧ inner ℝ (partialU f q) (ν q) = 0 ∧ inner ℝ (partialV f q) (ν q) = 0

/-- Definitional unfolding of `WaveFront.IsFrontalOn`. -/
theorem isFrontalOn_def (f ν : ℝ² → ℝ³) (U : Set ℝ²) :
    IsFrontalOn f ν U ↔
      IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ ContDiffOn ℝ ∞ ν U ∧
        ∀ q ∈ U, ‖ν q‖ = 1 ∧
          inner ℝ (partialU f q) (ν q) = 0 ∧ inner ℝ (partialV f q) (ν q) = 0 := Iff.rfl

/-- Openness of the domain of a smooth frontal. -/
theorem IsFrontalOn.isOpen {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U) : IsOpen U := h.1

/-- Smoothness of the surface map `f` of a frontal. -/
theorem IsFrontalOn.contDiffOn_front {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U) :
    ContDiffOn ℝ ∞ f U := h.2.1

/-- Smoothness of the unit normal map `ν` of a frontal. -/
theorem IsFrontalOn.contDiffOn_normal {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U) :
    ContDiffOn ℝ ∞ ν U := h.2.2.1

/-- Unit length of `ν` on `U` for a frontal. -/
theorem IsFrontalOn.norm_normal_eq_one {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U)
    {q : ℝ²} (hq : q ∈ U) : ‖ν q‖ = 1 := (h.2.2.2 q hq).1

/-- Orthogonality of `∂_u f` to `ν` on `U` for a frontal. -/
theorem IsFrontalOn.inner_partialU_normal {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U)
    {q : ℝ²} (hq : q ∈ U) : inner ℝ (partialU f q) (ν q) = 0 := (h.2.2.2 q hq).2.1

/-- Orthogonality of `∂_v f` to `ν` on `U` for a frontal. -/
theorem IsFrontalOn.inner_partialV_normal {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontalOn f ν U)
    {q : ℝ²} (hq : q ∈ U) : inner ℝ (partialV f q) (ν q) = 0 := (h.2.2.2 q hq).2.2

/-- A frontal `(f, ν)` is a **(wave) front** on `U` if the Legendrian lift
$L_f = (f, \nu) : U \to \mathbb{R}^3 \times \mathbb{R}^3$ is an immersion at every $q \in U$,
equivalently `fderiv ℝ f q w = 0 ∧ fderiv ℝ ν q w = 0 → w = 0`. -/
def IsFrontOn (f ν : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  IsFrontalOn f ν U ∧
    ∀ q ∈ U, ∀ w : ℝ², fderiv ℝ f q w = 0 → fderiv ℝ ν q w = 0 → w = 0

/-- Definitional unfolding of `WaveFront.IsFrontOn`. -/
theorem isFrontOn_def (f ν : ℝ² → ℝ³) (U : Set ℝ²) :
    IsFrontOn f ν U ↔
      IsFrontalOn f ν U ∧
        ∀ q ∈ U, ∀ w : ℝ², fderiv ℝ f q w = 0 → fderiv ℝ ν q w = 0 → w = 0 := Iff.rfl

/-- Underlying frontal condition of a wave front. -/
theorem IsFrontOn.isFrontalOn {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontOn f ν U) :
    IsFrontalOn f ν U := h.1

/-- Legendrian immersion condition of a wave front. -/
theorem IsFrontOn.legendrian_immersion {f ν : ℝ² → ℝ³} {U : Set ℝ²} (h : IsFrontOn f ν U)
    {q : ℝ²} (hq : q ∈ U) {w : ℝ²} (hfw : fderiv ℝ f q w = 0) (hνw : fderiv ℝ ν q w = 0) :
    w = 0 := h.2 q hq w hfw hνw

/-- A point `p ∈ U` is a **singular point** of `f` if `fderiv ℝ f p` is not injective
(equivalently `signedAreaDensity f ν p = 0` for a frontal `(f, ν)`). -/
def IsSingularPoint (f : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  ¬ Function.Injective (fderiv ℝ f p)

/-- Characterization of `WaveFront.IsSingularPoint`. -/
@[simp, grind =] theorem isSingularPoint_iff (f : ℝ² → ℝ³) (p : ℝ²) :
    IsSingularPoint f p ↔ ¬ Function.Injective (fderiv ℝ f p) := Iff.rfl

/-- For a frontal `(f, ν)` on `U`, `p ∈ U` is a singular point of `f` iff
`signedAreaDensity f ν p = 0`. -/
theorem IsFrontalOn.isSingularPoint_iff_signedAreaDensity_eq_zero {f ν : ℝ² → ℝ³} {U : Set ℝ²}
    (hf : IsFrontalOn f ν U) {p : ℝ²} (hp : p ∈ U) :
    IsSingularPoint f p ↔ signedAreaDensity f ν p = 0 := by
  obtain ⟨_, _, _, horth⟩ := hf
  obtain ⟨hν1, hfu, hfv⟩ := horth p hp
  have hnc : ParametricSurface.normalCross f p = cross3 (partialU f p) (partialV f p) := by
    rw [ParametricSurface.normalCross_def, cross3_def, partialU_eq_paramTangent,
      partialV_eq_paramTangent]
  have hperp : inner ℝ (cross3 (partialU f p) (partialV f p)) (ν p) =
      signedAreaDensity f ν p := by
    rw [signedAreaDensity_def, tripleProduct3_eq_inner_cross3_left]
  have hcol : cross3 (partialU f p) (partialV f p) = signedAreaDensity f ν p • ν p := by
    by_cases h0 : ParametricSurface.normalCross f p = 0
    · rw [hnc] at h0
      rw [h0, ← hperp, h0, inner_zero_left, zero_smul]
    · have hν_mem : ν p ∈ (fderiv ℝ f p).rangeᗮ := by
        rw [Submodule.mem_orthogonal]
        rintro _ ⟨w, rfl⟩
        change inner ℝ (fderiv ℝ f p w) (ν p) = 0
        rw [fderiv_eq_partialU_add_partialV, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hfu, hfv, mul_zero, mul_zero, add_zero]
      have hν_eq := ParametricSurface.eq_smul_unitNormal_of_mem_orthogonal h0 hν_mem
      set c := inner ℝ (ParametricSurface.unitNormal f p) (ν p)
      have hc2 : c ^ 2 = 1 := by
        have h1 : ‖ν p‖ = |c| * ‖ParametricSurface.unitNormal f p‖ := by
          conv_lhs => rw [hν_eq]
          rw [norm_smul, Real.norm_eq_abs]
        rw [hν1, ParametricSurface.norm_unitNormal_of_ne_zero h0, mul_one] at h1
        rw [← sq_abs, ← h1]; norm_num
      have hcross_eq : ParametricSurface.normalCross f p =
          ‖ParametricSurface.normalCross f p‖ • ParametricSurface.unitNormal f p := by
        rw [ParametricSurface.unitNormal_def, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
      rw [← hperp, ← hnc]
      calc ParametricSurface.normalCross f p
          = (‖ParametricSurface.normalCross f p‖ * c * c) • ParametricSurface.unitNormal f p := by
              rw [mul_assoc, ← sq, hc2, mul_one]; exact hcross_eq
        _ = (‖ParametricSurface.normalCross f p‖ * c) • ν p := by
              rw [hν_eq, smul_smul]
        _ = inner ℝ (ParametricSurface.normalCross f p) (ν p) • ν p := by
              congr 1
              conv_rhs => rw [hcross_eq]
              rw [real_inner_smul_left]
  rw [isSingularPoint_iff, ParametricSurface.injective_fderiv_iff_normalCross_ne_zero, not_not,
    hnc, hcol, smul_eq_zero]
  have hνne : ν p ≠ 0 := by intro h; rw [h, norm_zero] at hν1; norm_num at hν1
  simp [hνne]

/-- A singular point `p ∈ U` of a frontal `(f, ν)` is **non-degenerate** if
`signedAreaDensity f ν p = 0` and `fderiv ℝ (signedAreaDensity f ν) p ≠ 0`. -/
def IsNonDegenerateSingularPoint (f ν : ℝ² → ℝ³) (p : ℝ²) : Prop :=
  signedAreaDensity f ν p = 0 ∧ fderiv ℝ (signedAreaDensity f ν) p ≠ 0

/-- Characterization of `WaveFront.IsNonDegenerateSingularPoint`. -/
@[simp, grind =] theorem isNonDegenerateSingularPoint_iff (f ν : ℝ² → ℝ³) (p : ℝ²) :
    IsNonDegenerateSingularPoint f ν p ↔
      signedAreaDensity f ν p = 0 ∧ fderiv ℝ (signedAreaDensity f ν) p ≠ 0 := Iff.rfl

/-- An **adapted coordinate system of the first kind** (around a cuspidal edge at `p`) on an open
neighborhood `U` of `p` with smooth factor `h : ℝ² → ℝ³`:
1. `(f, ν)` is a front on `U`,
2. `h` is $C^\infty$ on `U` with `f_v(q) = (q 1 - p 1) • h(q)` and `inner ℝ (h q) (ν q) = 0`,
3. `tripleProduct3 (f_u q) (h q) (ν q) > 0` on `U` (positively oriented frame `{f_u, h, ν}`). -/
def IsFirstKindAdapted (f ν h : ℝ² → ℝ³) (U : Set ℝ²) (p : ℝ²) : Prop :=
  IsFrontOn f ν U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ h U ∧
    (∀ q ∈ U, partialV f q = (q 1 - p 1) • h q) ∧
    (∀ q ∈ U, inner ℝ (h q) (ν q) = 0) ∧
    (∀ q ∈ U, 0 < tripleProduct3 (partialU f q) (h q) (ν q))

/-- Definitional unfolding of `WaveFront.IsFirstKindAdapted`. -/
theorem isFirstKindAdapted_def (f ν h : ℝ² → ℝ³) (U : Set ℝ²) (p : ℝ²) :
    IsFirstKindAdapted f ν h U p ↔
      IsFrontOn f ν U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ h U ∧
        (∀ q ∈ U, partialV f q = (q 1 - p 1) • h q) ∧
        (∀ q ∈ U, inner ℝ (h q) (ν q) = 0) ∧
        (∀ q ∈ U, 0 < tripleProduct3 (partialU f q) (h q) (ν q)) := Iff.rfl

/-- Underlying wave front condition of a first-kind adapted system. -/
theorem IsFirstKindAdapted.isFrontOn {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : IsFrontOn f ν U := ha.1

/-- Openness of the domain of a first-kind adapted system. -/
theorem IsFirstKindAdapted.isOpen {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : IsOpen U := ha.1.1.1

/-- Membership of the basepoint `p ∈ U`. -/
theorem IsFirstKindAdapted.mem_domain {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : p ∈ U := ha.2.1

/-- Smoothness of `f` on `U`. -/
theorem IsFirstKindAdapted.contDiffOn_front {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : ContDiffOn ℝ ∞ f U := ha.1.1.2.1

/-- Smoothness of `ν` on `U`. -/
theorem IsFirstKindAdapted.contDiffOn_normal {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : ContDiffOn ℝ ∞ ν U := ha.1.1.2.2.1

/-- Smoothness of the adapted factor `h` on `U`. -/
theorem IsFirstKindAdapted.contDiffOn_h {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) : ContDiffOn ℝ ∞ h U := ha.2.2.1

/-- Unit-normal property `‖ν q‖ = 1` on `U`. -/
theorem IsFirstKindAdapted.norm_normal_eq_one {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) : ‖ν q‖ = 1 :=
  ha.1.1.norm_normal_eq_one hq

/-- First-kind factorization `∂_v f q = (q 1 - p 1) • h q` on `U`. -/
theorem IsFirstKindAdapted.partialV_eq {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    partialV f q = (q 1 - p 1) • h q := ha.2.2.2.1 q hq

/-- Orthogonality `⟨h q, ν q⟩ = 0` on `U`. -/
theorem IsFirstKindAdapted.inner_h_normal {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    inner ℝ (h q) (ν q) = 0 := ha.2.2.2.2.1 q hq

/-- Positive frame orientation `det(∂_u f q, h q, ν q) > 0` on `U`. -/
theorem IsFirstKindAdapted.tripleProduct3_pos {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    0 < tripleProduct3 (partialU f q) (h q) (ν q) := ha.2.2.2.2.2 q hq

/-- An **adapted coordinate system of the second kind** around `p` on an open neighborhood `U` of
`p` with smooth function `ε : ℝ → ℝ` (`ε(p 0) = 0`) and smooth factor `h : ℝ² → ℝ³`:
1. `(f, ν)` is a front on `U`,
2. `ε` is $C^\infty$ near `p 0` with `ε (p 0) = 0`, `h` is $C^\infty$ on `U`,
3. `f_u(q) + ε(q 0) • f_v(q) = (q 1 - p 1) • h(q)` and `inner ℝ (h q) (ν q) = 0` on `U`,
4. `tripleProduct3 (h q) (f_v q) (ν q) > 0` on `U` (positively oriented frame `{h, f_v, ν}`). -/
def IsSecondKindAdapted (f ν h : ℝ² → ℝ³) (ε : ℝ → ℝ) (U : Set ℝ²) (p : ℝ²) : Prop :=
  IsFrontOn f ν U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ h U ∧
    ContDiffOn ℝ ∞ (fun q : ℝ² ↦ ε (q 0)) U ∧ ε (p 0) = 0 ∧
    (∀ q ∈ U, partialU f q + ε (q 0) • partialV f q = (q 1 - p 1) • h q) ∧
    (∀ q ∈ U, inner ℝ (h q) (ν q) = 0) ∧
    (∀ q ∈ U, 0 < tripleProduct3 (h q) (partialV f q) (ν q))

/-- Definitional unfolding of `WaveFront.IsSecondKindAdapted`. -/
theorem isSecondKindAdapted_def (f ν h : ℝ² → ℝ³) (ε : ℝ → ℝ) (U : Set ℝ²) (p : ℝ²) :
    IsSecondKindAdapted f ν h ε U p ↔
      IsFrontOn f ν U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ h U ∧
        ContDiffOn ℝ ∞ (fun q : ℝ² ↦ ε (q 0)) U ∧ ε (p 0) = 0 ∧
        (∀ q ∈ U, partialU f q + ε (q 0) • partialV f q = (q 1 - p 1) • h q) ∧
        (∀ q ∈ U, inner ℝ (h q) (ν q) = 0) ∧
        (∀ q ∈ U, 0 < tripleProduct3 (h q) (partialV f q) (ν q)) := Iff.rfl

/-- Underlying wave front condition of a second-kind adapted system. -/
theorem IsSecondKindAdapted.isFrontOn {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : IsFrontOn f ν U := ha.1

/-- Openness of the domain of a second-kind adapted system. -/
theorem IsSecondKindAdapted.isOpen {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : IsOpen U := ha.1.1.1

/-- Membership of the basepoint `p ∈ U`. -/
theorem IsSecondKindAdapted.mem_domain {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : p ∈ U := ha.2.1

/-- Smoothness of `f` on `U`. -/
theorem IsSecondKindAdapted.contDiffOn_front {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : ContDiffOn ℝ ∞ f U := ha.1.1.2.1

/-- Smoothness of `ν` on `U`. -/
theorem IsSecondKindAdapted.contDiffOn_normal {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : ContDiffOn ℝ ∞ ν U := ha.1.1.2.2.1

/-- Smoothness of the adapted factor `h` on `U`. -/
theorem IsSecondKindAdapted.contDiffOn_h {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : ContDiffOn ℝ ∞ h U := ha.2.2.1

/-- Smoothness of `q ↦ ε (q 0)` on `U`. -/
theorem IsSecondKindAdapted.contDiffOn_eps {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : ContDiffOn ℝ ∞ (fun q : ℝ² ↦ ε (q 0)) U :=
  ha.2.2.2.1

/-- Vanishing of `ε` at `p 0`. -/
theorem IsSecondKindAdapted.eps_at_p {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) : ε (p 0) = 0 := ha.2.2.2.2.1

/-- Unit-normal property `‖ν q‖ = 1` on `U`. -/
theorem IsSecondKindAdapted.norm_normal_eq_one {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) : ‖ν q‖ = 1 :=
  ha.1.1.norm_normal_eq_one hq

/-- Second-kind factorization `∂_u f q + ε(q 0) • ∂_v f q = (q 1 - p 1) • h q` on `U`. -/
theorem IsSecondKindAdapted.partialU_add_eq {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    partialU f q + ε (q 0) • partialV f q = (q 1 - p 1) • h q := ha.2.2.2.2.2.1 q hq

/-- Orthogonality `⟨h q, ν q⟩ = 0` on `U`. -/
theorem IsSecondKindAdapted.inner_h_normal {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    inner ℝ (h q) (ν q) = 0 := ha.2.2.2.2.2.2.1 q hq

/-- Positive frame orientation `det(h q, ∂_v f q, ν q) > 0` on `U`. -/
theorem IsSecondKindAdapted.tripleProduct3_pos {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ} {U : Set ℝ²} {p : ℝ²}
    (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    0 < tripleProduct3 (h q) (partialV f q) (ν q) := ha.2.2.2.2.2.2.2 q hq

/-- A **strongly adapted coordinate system of the second kind** centered at `p` additionally
satisfies `inner ℝ (partialV (partialU f) p) (partialV f p) = 0`. -/
def IsStronglyAdaptedSecondKind (f ν h : ℝ² → ℝ³) (ε : ℝ → ℝ) (U : Set ℝ²) (p : ℝ²) : Prop :=
  IsSecondKindAdapted f ν h ε U p ∧ inner ℝ (partialV (partialU f) p) (partialV f p) = 0

/-- Definitional unfolding of `WaveFront.IsStronglyAdaptedSecondKind`. -/
theorem isStronglyAdaptedSecondKind_def (f ν h : ℝ² → ℝ³) (ε : ℝ → ℝ) (U : Set ℝ²) (p : ℝ²) :
    IsStronglyAdaptedSecondKind f ν h ε U p ↔
      IsSecondKindAdapted f ν h ε U p ∧
        inner ℝ (partialV (partialU f) p) (partialV f p) = 0 := Iff.rfl

/-- Underlying second-kind adapted system of a strongly adapted system. -/
theorem IsStronglyAdaptedSecondKind.isSecondKindAdapted {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsStronglyAdaptedSecondKind f ν h ε U p) :
    IsSecondKindAdapted f ν h ε U p := ha.1

/-- Strong orthogonality `⟨∂_v ∂_u f p, ∂_v f p⟩ = 0`. -/
theorem IsStronglyAdaptedSecondKind.inner_partialVU_partialV {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsStronglyAdaptedSecondKind f ν h ε U p) :
    inner ℝ (partialV (partialU f) p) (partialV f p) = 0 := ha.2

/-- Along a first-kind adapted coordinate system, `signedAreaDensity f ν q = (q 1 - p 1) *
tripleProduct3 (f_u q) (h q) (ν q)`. -/
theorem IsFirstKindAdapted.signedAreaDensity_eq {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    signedAreaDensity f ν q =
      (q 1 - p 1) * tripleProduct3 (partialU f q) (h q) (ν q) := by
  rw [signedAreaDensity_def, ha.partialV_eq hq, tripleProduct3_smul_mid]

/-- Along a second-kind adapted coordinate system, `signedAreaDensity f ν q = (q 1 - p 1) *
tripleProduct3 (h q) (f_v q) (ν q)`. -/
theorem IsSecondKindAdapted.signedAreaDensity_eq {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    signedAreaDensity f ν q =
      (q 1 - p 1) * tripleProduct3 (h q) (partialV f q) (ν q) := by
  have hfu : partialU f q = (q 1 - p 1) • h q - ε (q 0) • partialV f q :=
    eq_sub_of_add_eq (ha.partialU_add_eq hq)
  rw [signedAreaDensity_def, hfu, tripleProduct3_eq_inner_cross3_left, cross3_sub_left,
    cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, sub_zero, real_inner_smul_left,
    ← tripleProduct3_eq_inner_cross3_left]

/-- Smoothness of the 3D cross product on `ℝ³ × ℝ³`. -/
theorem contDiff_cross3_prod :
    ContDiff ℝ ∞ (fun z : ℝ³ × ℝ³ ↦ cross3 z.1 z.2) := by
  have hcomp : (fun z : ℝ³ × ℝ³ ↦ cross3 z.1 z.2) =
      fun z ↦ (z.1 1 * z.2 2 - z.1 2 * z.2 1) • EuclideanSpace.single 0 (1 : ℝ) +
        (z.1 2 * z.2 0 - z.1 0 * z.2 2) • EuclideanSpace.single 1 (1 : ℝ) +
        (z.1 0 * z.2 1 - z.1 1 * z.2 0) • EuclideanSpace.single 2 (1 : ℝ) := by
    funext z; ext i; fin_cases i
    · simpa [EuclideanSpace.single] using cross3_apply_zero z.1 z.2
    · simpa [EuclideanSpace.single] using cross3_apply_one z.1 z.2
    · simpa [EuclideanSpace.single] using cross3_apply_two z.1 z.2
  rw [hcomp]
  have c1 (i : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ³ ↦ z.1 i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst
  have c2 (i : Fin 3) : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ³ ↦ z.2 i) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_snd
  exact ((((c1 1).mul (c2 2)).sub ((c1 2).mul (c2 1))).smul contDiff_const).add
    ((((c1 2).mul (c2 0)).sub ((c1 0).mul (c2 2))).smul contDiff_const) |>.add
    ((((c1 0).mul (c2 1)).sub ((c1 1).mul (c2 0))).smul contDiff_const)

/-- In a first-kind adapted coordinate system, `p` is a non-degenerate singular point of `(f, ν)`
with `partialV (signedAreaDensity f ν) p > 0`. -/
theorem IsFirstKindAdapted.isNonDegenerateSingularPoint {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) :
    IsNonDegenerateSingularPoint f ν p ∧ 0 < partialV (signedAreaDensity f ν) p := by
  have hopen := ha.1.1.1
  have hpU := ha.2.1
  have hdet_pos := ha.2.2.2.2.2 p hpU
  have h0 : signedAreaDensity f ν p = 0 := by rw [ha.signedAreaDensity_eq hpU, sub_self, zero_mul]
  let D : ℝ² → ℝ := fun q ↦ tripleProduct3 (partialU f q) (h q) (ν q)
  have hD_diff : DifferentiableAt ℝ D p := by
    have hfu' : DifferentiableAt ℝ (partialU f) p :=
      ((ha.1.1.2.1.partialU hopen (m := 1) (by simp)).differentiableOn one_ne_zero p
        hpU).differentiableAt (hopen.mem_nhds hpU)
    have hh : DifferentiableAt ℝ h p :=
      (ha.2.2.1.differentiableOn (by simp) p hpU).differentiableAt (hopen.mem_nhds hpU)
    have hν : DifferentiableAt ℝ ν p :=
      (ha.1.1.2.2.1.differentiableOn (by simp) p hpU).differentiableAt (hopen.mem_nhds hpU)
    have hD_eq : D = fun q ↦ inner ℝ (cross3 (partialU f q) (h q)) (ν q) :=
      funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
    rw [hD_eq]
    exact ((contDiff_cross3_prod.differentiable (by simp)
      (partialU f p, h p)).comp p (hfu'.prodMk hh)).inner ℝ hν
  have hev : signedAreaDensity f ν =ᶠ[𝓝 p] fun q ↦ (q 1 - p 1) * D q :=
    Filter.eventually_of_mem (hopen.mem_nhds hpU) fun q hq ↦ ha.signedAreaDensity_eq hq
  have hv_diff : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 - p 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.sub
      (differentiableAt_const _)
  have hparV : partialV (signedAreaDensity f ν) p = D p := by
    rw [partialV_def, hev.fderiv_eq, ← partialV_def, partialV_mul hv_diff hD_diff, sub_self,
      zero_mul, add_zero]
    have h1 : partialV (fun q : ℝ² ↦ q 1 - p 1) p = 1 := by
      let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
      change partialV (fun q : ℝ² ↦ P1 q - p 1) p = 1
      rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
        partialV_def, P1.fderiv]
      simp [P1]
    rw [h1, one_mul]
  refine ⟨⟨h0, ?_⟩, hparV ▸ hdet_pos⟩
  rw [fderiv_ne_zero_iff_partialU_or_partialV]
  exact Or.inr (hparV ▸ hdet_pos.ne')

/-- In a second-kind adapted coordinate system, `p` is a non-degenerate singular point of `(f, ν)`
with `partialV (signedAreaDensity f ν) p > 0`. -/
theorem IsSecondKindAdapted.isNonDegenerateSingularPoint {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) :
    IsNonDegenerateSingularPoint f ν p ∧ 0 < partialV (signedAreaDensity f ν) p := by
  have hopen := ha.1.1.1
  have hpU := ha.2.1
  have hdet_pos := ha.2.2.2.2.2.2.2 p hpU
  have h0 : signedAreaDensity f ν p = 0 := by rw [ha.signedAreaDensity_eq hpU, sub_self, zero_mul]
  let D : ℝ² → ℝ := fun q ↦ tripleProduct3 (h q) (partialV f q) (ν q)
  have hD_diff : DifferentiableAt ℝ D p := by
    have hfv' : DifferentiableAt ℝ (partialV f) p :=
      ((ha.1.1.2.1.partialV hopen (m := 1) (by simp)).differentiableOn one_ne_zero p
        hpU).differentiableAt (hopen.mem_nhds hpU)
    have hh : DifferentiableAt ℝ h p :=
      (ha.2.2.1.differentiableOn (by simp) p hpU).differentiableAt (hopen.mem_nhds hpU)
    have hν : DifferentiableAt ℝ ν p :=
      (ha.1.1.2.2.1.differentiableOn (by simp) p hpU).differentiableAt (hopen.mem_nhds hpU)
    have hD_eq : D = fun q ↦ inner ℝ (cross3 (h q) (partialV f q)) (ν q) :=
      funext fun _ ↦ tripleProduct3_eq_inner_cross3_left _ _ _
    rw [hD_eq]
    exact ((contDiff_cross3_prod.differentiable (by simp)
      (h p, partialV f p)).comp p (hh.prodMk hfv')).inner ℝ hν
  have hev : signedAreaDensity f ν =ᶠ[𝓝 p] fun q ↦ (q 1 - p 1) * D q :=
    Filter.eventually_of_mem (hopen.mem_nhds hpU) fun q hq ↦ ha.signedAreaDensity_eq hq
  have hv_diff : DifferentiableAt ℝ (fun q : ℝ² ↦ q 1 - p 1) p :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt.sub
      (differentiableAt_const _)
  have hparV : partialV (signedAreaDensity f ν) p = D p := by
    rw [partialV_def, hev.fderiv_eq, ← partialV_def, partialV_mul hv_diff hD_diff, sub_self,
      zero_mul, add_zero]
    have h1 : partialV (fun q : ℝ² ↦ q 1 - p 1) p = 1 := by
      let P1 : ℝ² →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
      change partialV (fun q : ℝ² ↦ P1 q - p 1) p = 1
      rw [partialV_sub P1.differentiableAt (differentiableAt_const _), partialV_const, sub_zero,
        partialV_def, P1.fderiv]
      simp [P1]
    rw [h1, one_mul]
  refine ⟨⟨h0, ?_⟩, hparV ▸ hdet_pos⟩
  rw [fderiv_ne_zero_iff_partialU_or_partialV]
  exact Or.inr (hparV ▸ hdet_pos.ne')

/-- Along a first-kind adapted coordinate system, the signed area density `λ` changes sign across
the singular curve `v = p 1`: it is strictly positive for `q 1 > p 1` and strictly negative for
`q 1 < p 1`. -/
theorem IsFirstKindAdapted.signedAreaDensity_sign {f ν h : ℝ² → ℝ³} {U : Set ℝ²} {p : ℝ²}
    (ha : IsFirstKindAdapted f ν h U p) {q : ℝ²} (hq : q ∈ U) :
    (p 1 < q 1 → 0 < signedAreaDensity f ν q) ∧
    (q 1 < p 1 → signedAreaDensity f ν q < 0) := by
  have hpos := ha.2.2.2.2.2 q hq
  rw [ha.signedAreaDensity_eq hq]
  exact ⟨fun hlt ↦ mul_pos (sub_pos.mpr hlt) hpos,
    fun hlt ↦ mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos⟩

/-- Along a second-kind adapted coordinate system, the signed area density `λ` changes sign across
the singular curve `v = p 1`: it is strictly positive for `q 1 > p 1` and strictly negative for
`q 1 < p 1`. -/
theorem IsSecondKindAdapted.signedAreaDensity_sign {f ν h : ℝ² → ℝ³} {ε : ℝ → ℝ}
    {U : Set ℝ²} {p : ℝ²} (ha : IsSecondKindAdapted f ν h ε U p) {q : ℝ²} (hq : q ∈ U) :
    (p 1 < q 1 → 0 < signedAreaDensity f ν q) ∧
    (q 1 < p 1 → signedAreaDensity f ν q < 0) := by
  have hpos := ha.2.2.2.2.2.2.2 q hq
  rw [ha.signedAreaDensity_eq hq]
  exact ⟨fun hlt ↦ mul_pos (sub_pos.mpr hlt) hpos,
    fun hlt ↦ mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos⟩

/-! ### 4. Ridge points and rational boundedness / continuity of Gaussian curvature -/

/-- A point `p` is a **ridge point** relative to a bounded principal curvature `κ` and its
principal vector field `V` if `V κ (p) = 0`. -/
def IsRidgePointAt (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) : Prop :=
  dirDeriv V κ p = 0

/-- Characterization of `WaveFront.IsRidgePointAt`. -/
@[simp, grind =] theorem isRidgePointAt_iff (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) :
    IsRidgePointAt V κ p ↔ dirDeriv V κ p = 0 := Iff.rfl

/-- A point `p` is a **$k$-th order ridge point** ($k \ge 1$) relative to `(V, κ)` if
`V^{(m)} κ (p) = 0` for all `1 ≤ m ≤ k` and `V^{(k+1)} κ (p) ≠ 0`. -/
def IsKthOrderRidgeAt (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) (k : ℕ) : Prop :=
  (∀ m, 1 ≤ m → m ≤ k → iterDirDeriv V m κ p = 0) ∧ iterDirDeriv V (k + 1) κ p ≠ 0

/-- Characterization of `WaveFront.IsKthOrderRidgeAt`. -/
@[simp, grind =] theorem isKthOrderRidgeAt_iff (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) (k : ℕ) :
    IsKthOrderRidgeAt V κ p k ↔
      (∀ m, 1 ≤ m → m ≤ k → iterDirDeriv V m κ p = 0) ∧ iterDirDeriv V (k + 1) κ p ≠ 0 := Iff.rfl

/-- First-order ridge point characterization: `V κ (p) = 0` and `V² κ (p) ≠ 0`. -/
theorem isKthOrderRidgeAt_one_iff (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) :
    IsKthOrderRidgeAt V κ p 1 ↔ dirDeriv V κ p = 0 ∧ iterDirDeriv V 2 κ p ≠ 0 := by
  simp only [isKthOrderRidgeAt_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 1 le_rfl le_rfl, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩⟩
  intro m hm1 hml
  obtain rfl : m = 1 := by omega
  exact h1

/-- Second-order ridge point characterization: `V κ (p) = 0`, `V² κ (p) = 0`, and
`V³ κ (p) ≠ 0`. -/
theorem isKthOrderRidgeAt_two_iff (V : ℝ² → ℝ²) (κ : ℝ² → ℝ) (p : ℝ²) :
    IsKthOrderRidgeAt V κ p 2 ↔
      dirDeriv V κ p = 0 ∧ iterDirDeriv V 2 κ p = 0 ∧ iterDirDeriv V 3 κ p ≠ 0 := by
  simp only [isKthOrderRidgeAt_iff]
  refine ⟨fun ⟨h1, h3⟩ ↦ ⟨h1 1 (by omega) (by omega), h1 2 (by omega) (by omega), h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun m hm1 hml ↦ ?_, h3⟩⟩
  interval_cases m
  · exact h1
  · exact h2

/-- A function `K : ℝ² → ℝ` defined on regular points near `p` (off the singular locus `v = p 1`)
is **rationally bounded** at `p` if for every regular $C^\infty$ curve `c : ℝ → ℝ²` with `c 0 = p`
crossing the singular curve `v = p 1` transversely (`deriv (fun t ↦ (c t) 1) 0 ≠ 0`), `K ∘ c` is
bounded on a punctured neighborhood of `0`. -/
def IsRationallyBoundedAt (K : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p → deriv (fun t ↦ c t 1) 0 ≠ 0 →
    ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), |K (c t)| ≤ M

/-- Definitional unfolding of `WaveFront.IsRationallyBoundedAt`. -/
theorem isRationallyBoundedAt_def (K : ℝ² → ℝ) (p : ℝ²) :
    IsRationallyBoundedAt K p ↔
      ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p → deriv (fun t ↦ c t 1) 0 ≠ 0 →
        ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] (0 : ℝ), |K (c t)| ≤ M := Iff.rfl

/-- A function `K : ℝ² → ℝ` is **rationally continuous** at `p` if there exists a limit value
`L : ℝ` such that for every smooth transverse curve `c : ℝ → ℝ²` through `p` (`c 0 = p`,
`deriv (fun t ↦ c t 1) 0 ≠ 0`), `K (c t) → L` as `t → 0` (`t ≠ 0`). -/
def IsRationallyContinuousAt (K : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ∃ L : ℝ, ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p → deriv (fun t ↦ c t 1) 0 ≠ 0 →
    Tendsto (fun t ↦ K (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 L)

/-- Definitional unfolding of `WaveFront.IsRationallyContinuousAt`. -/
theorem isRationallyContinuousAt_def (K : ℝ² → ℝ) (p : ℝ²) :
    IsRationallyContinuousAt K p ↔
      ∃ L : ℝ, ∀ c : ℝ → ℝ², ContDiffAt ℝ ∞ c 0 → c 0 = p → deriv (fun t ↦ c t 1) 0 ≠ 0 →
        Tendsto (fun t ↦ K (c t)) (𝓝[≠] (0 : ℝ)) (𝓝 L) := Iff.rfl

/-- Rational continuity implies rational boundedness. -/
theorem IsRationallyContinuousAt.isRationallyBoundedAt {K : ℝ² → ℝ} {p : ℝ²}
    (h : IsRationallyContinuousAt K p) : IsRationallyBoundedAt K p := by
  obtain ⟨L, hL⟩ := h
  intro c hc hc0 htr
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [(hL c hc hc0 htr).eventually (Metric.ball_mem_nhds L zero_lt_one)] with t ht
  have hdist : |K (c t) - L| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have h1 := abs_sub_abs_le_abs_sub (K (c t)) L
  linarith

/-- Positive witness: any function continuous at `p` is rationally continuous (and hence rationally
bounded) at `p`. -/
theorem isRationallyContinuousAt_of_continuousAt {K : ℝ² → ℝ} {p : ℝ²} (hK : ContinuousAt K p) :
    IsRationallyContinuousAt K p := by
  refine ⟨K p, fun c hc hc0 _ ↦ ?_⟩
  have h1 : Tendsto c (𝓝[≠] (0 : ℝ)) (𝓝 p) :=
    (hc0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact hK.tendsto.comp h1

/-- Negative witness: `q ↦ (q 1)⁻¹` is not rationally bounded at `0`. -/
theorem not_isRationallyBoundedAt_inv_coord :
    ¬ IsRationallyBoundedAt (fun q : ℝ² ↦ (q 1)⁻¹) 0 := by
  intro h
  let c : ℝ → ℝ² := fun t ↦ toLp 2 ![0, t]
  have hc : ContDiffAt ℝ ∞ c 0 := by
    have hfun : c = fun t : ℝ ↦ t • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²) := by
      funext t; ext i; fin_cases i <;> simp [c]
    rw [hfun]; exact (contDiff_id.smul contDiff_const).contDiffAt
  have htr : deriv (fun t ↦ c t 1) 0 ≠ 0 := by
    have h1 : (fun t ↦ c t 1) = id := by funext t; simp [c]
    rw [h1]; simp
  obtain ⟨M, hM⟩ := h c hc (by ext i; fin_cases i <;> simp [c]) htr
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM
  obtain ⟨δ, hδ, hball⟩ := hM
  let t := min (δ / 2) ((|M| + 2)⁻¹)
  have ht_pos : 0 < t := lt_min (half_pos hδ) (inv_pos.mpr (by positivity))
  have ht_lt : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hbound : |(c t 1)⁻¹| ≤ M := hball ht_lt (Set.mem_compl_singleton_iff.mpr ht_pos.ne')
  have hct : c t 1 = t := by simp [c]
  rw [hct, abs_inv, abs_of_pos ht_pos] at hbound
  have hle : t ≤ (|M| + 2)⁻¹ := min_le_right _ _
  have hge : |M| + 2 ≤ t⁻¹ := by
    rw [← inv_inv (|M| + 2)]
    exact inv_anti₀ ht_pos hle
  linarith [le_abs_self M]

end FrontsAndAdaptedCoordinates

end

end WaveFront
