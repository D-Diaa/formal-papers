/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LocalConeChart
public import PaperLib.Analysis.Microlocal.ManifoldWaveFront
public import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import PaperLib.Geometry.Lorentzian.WickMetric

/-!
# Dual Lorentzian Metrics, Cotangent Light Cones, and Positive Rays

This module develops the cotangent-bundle geometry associated with a smooth nondegenerate
Lorentzian metric `(X, g, τ)`:

* **Dual metric and principal symbol** (`namespace TauCeti.Manifold.ContMDiffNondegenerateMetric`):
  defines the inverse metric `dualMetric` on each cotangent fibre `TangentSpace I x →L[ℝ] ℝ` via
  the sharp musical isomorphism and the quadratic principal symbol `cotangentPrincipalSymbol` on
  `TauCeti.CotangentBundle I X`, establishing bilinearity, symmetry, musical compatibility with
  `flat`, conformal scaling `(Θ² g₀)⁻¹ = Θ⁻² g₀⁻¹`, fiberwise homogeneity of degree `2`, and
  global `C^∞` smoothness `contMDiff_cotangentPrincipalSymbol`.
* **Characteristic set and covector cones** (`namespace Lorentzian`): defines the characteristic
  set `characteristicSet g = Σ(□_g)`, pointwise causal classes of covectors
  (`IsLightlikeCovector`, `IsTimelikeCovector`, `IsCausalCovector`, `IsSpacelikeCovector`), future-
  and past-pointing null covectors (`IsFutureLightlikeCovector`, `IsPastLightlikeCovector`), the
  Lorentzian dichotomy `IsLorentzianMetric.isFutureOrPastLightlikeCovector`, subset cone bundles
  `futureLightConeCovector`, `pastLightConeCovector`, `lightConeCovector`, conformal invariance,
  the `ℝ⁺`-ray quotient `PositiveRay I X` with projection `rayProj` and well-defined predicate
  `IsFutureLightlikeRay`, and concrete positive and negative witnesses on `2`-dimensional
  Minkowski space `minkowskiMetric2`.

All results are proved under standard Lean axioms.

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.dualMetric`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.cotangentPrincipalSymbol`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.contMDiff_cotangentPrincipalSymbol`
* `Lorentzian.characteristicSet`, `Lorentzian.IsLightlikeCovector`,
  `Lorentzian.IsTimelikeCovector`, `Lorentzian.IsCausalCovector`,
  `Lorentzian.IsSpacelikeCovector`
* `Lorentzian.IsFutureLightlikeCovector`, `Lorentzian.IsPastLightlikeCovector`,
  `TauCeti.Manifold.IsLorentzianMetric.isFutureOrPastLightlikeCovector`
* `Lorentzian.futureLightConeCovector`, `Lorentzian.pastLightConeCovector`,
  `Lorentzian.lightConeCovector`, `Lorentzian.isCone_characteristicSet`
* `Lorentzian.positiveRaySetoid`, `Lorentzian.PositiveRay`, `Lorentzian.rayProj`,
  `Lorentzian.IsFutureLightlikeRay`
* `Lorentzian.exists_futureLightlikeCovector_minkowski2`,
  `Lorentzian.exists_spacelikeCovector_minkowski2`,
  `Lorentzian.not_isFutureLightlikeCovector_minkowski2`
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold

/-! ### 1. Dual Metric and Principal Symbol on the Cotangent Bundle -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section DualMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **dual (inverse) metric** `g⁻¹_x(ξ, η) = g_x(ξ♯, η♯)` on the cotangent fibre
`TangentSpace I x →L[ℝ] ℝ`. -/
def dualMetric (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (x : X)
    (ξ η : TangentSpace I x →L[ℝ] ℝ) : ℝ :=
  g x (g.sharp x ξ.toLinearMap) (g.sharp x η.toLinearMap)

theorem dualMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    g.dualMetric = fun x ξ η ↦ g x (g.sharp x ξ.toLinearMap) (g.sharp x η.toLinearMap) := by
  unfold dualMetric
  rfl

/-- Evaluation of `g.dualMetric x ξ η` as the pairing `ξ (g.sharp x η)`. -/
theorem dualMetric_eq_apply_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ η = ξ (g.sharp x η.toLinearMap) := by
  unfold dualMetric
  exact g.apply_sharp_apply x ξ.toLinearMap (g.sharp x η.toLinearMap)

/-- Symmetry of the dual metric. -/
theorem dualMetric_comm (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ η = g.dualMetric x η ξ := by
  unfold dualMetric
  exact g.apply_comm x (g.sharp x ξ.toLinearMap) (g.sharp x η.toLinearMap)

/-- Pairing flat musical duals under `g.dualMetric` recovers `g`. -/
theorem dualMetric_flat_flat (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v w : TangentSpace I x) :
    g.dualMetric x (g.flat x v).toContinuousLinearMap (g.flat x w).toContinuousLinearMap =
      g x v w := by
  have hflat (u : TangentSpace I x) :
      (g.flat x u).toContinuousLinearMap.toLinearMap = g.flat x u := by
    ext y; rfl
  rw [dualMetric_def]
  dsimp only
  rw [hflat v, hflat w, g.sharp_flat_apply, g.sharp_flat_apply]

/-- Pairing continuous flat covectors `g x v` and `g x w` under `g.dualMetric` recovers `g x v w`.
-/
theorem dualMetric_apply_metric (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v w : TangentSpace I x) :
    g.dualMetric x (g x v) (g x w) = g x v w := by
  have heq (u : TangentSpace I x) :
      (g x u).toLinearMap = g.flat x u := by
    ext y
    exact (g.flat_apply_apply x u y).symm
  rw [dualMetric_eq_apply_sharp, heq w, g.sharp_flat_apply]

theorem dualMetric_smul_left (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (c : ℝ) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x (c • ξ) η = c * g.dualMetric x ξ η := by
  rw [dualMetric_eq_apply_sharp, smul_apply, smul_eq_mul, dualMetric_eq_apply_sharp]

theorem dualMetric_smul_right (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (c : ℝ) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ (c • η) = c * g.dualMetric x ξ η := by
  rw [dualMetric_comm, dualMetric_smul_left, dualMetric_comm]

@[simp]
theorem dualMetric_neg_left (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x (-ξ) η = -g.dualMetric x ξ η := by
  rw [dualMetric_eq_apply_sharp, neg_apply, dualMetric_eq_apply_sharp]

@[simp]
theorem dualMetric_neg_right (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ (-η) = -g.dualMetric x ξ η := by
  rw [dualMetric_comm, dualMetric_neg_left, dualMetric_comm]

theorem dualMetric_add_left (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ₁ ξ₂ η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x (ξ₁ + ξ₂) η = g.dualMetric x ξ₁ η + g.dualMetric x ξ₂ η := by
  rw [dualMetric_eq_apply_sharp, add_apply, dualMetric_eq_apply_sharp, dualMetric_eq_apply_sharp]

theorem dualMetric_add_right (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ η₁ η₂ : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ (η₁ + η₂) = g.dualMetric x ξ η₁ + g.dualMetric x ξ η₂ := by
  rw [dualMetric_comm, dualMetric_add_left, dualMetric_comm, dualMetric_comm g x η₂]

@[simp]
theorem dualMetric_zero_left (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (η : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x 0 η = 0 := by
  rw [dualMetric_eq_apply_sharp, zero_apply]

@[simp]
theorem dualMetric_zero_right (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    g.dualMetric x ξ 0 = 0 := by
  rw [dualMetric_comm, dualMetric_zero_left]

/-- Conformal scaling law for the dual metric: `(Θ² g)⁻¹ = (Θ²)⁻¹ g⁻¹`. -/
theorem dualMetric_conformalScale (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (x : X) (ξ η : TangentSpace I x →L[ℝ] ℝ) :
    (g.conformalScale Θ hΘ hΘ_pos).dualMetric x ξ η = (Θ x ^ 2)⁻¹ * g.dualMetric x ξ η := by
  rw [dualMetric_eq_apply_sharp, g.sharp_conformalScale Θ hΘ hΘ_pos x η.toLinearMap,
    map_smul, smul_eq_mul, ← dualMetric_eq_apply_sharp]

/-- The **cotangent principal symbol** `g⁻¹(ξ, ξ)` of the wave/d'Alembert operator associated to
`g` on `CotangentBundle I X`. -/
def cotangentPrincipalSymbol (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : ℝ :=
  g.dualMetric z.proj z.2 z.2

theorem cotangentPrincipalSymbol_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    g.cotangentPrincipalSymbol = fun z ↦ g.dualMetric z.proj z.2 z.2 := by
  unfold cotangentPrincipalSymbol
  rfl

@[simp, grind =]
theorem cotangentPrincipalSymbol_apply (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    g.cotangentPrincipalSymbol z = g.dualMetric z.proj z.2 z.2 := by
  unfold cotangentPrincipalSymbol
  rfl

/-- Evaluation of `g.cotangentPrincipalSymbol z` as `z.2 (g.sharp z.proj z.2.toLinearMap)`. -/
theorem cotangentPrincipalSymbol_eq_apply_sharp
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (z : CotangentBundle I X) :
    g.cotangentPrincipalSymbol z = z.2 (g.sharp z.proj z.2.toLinearMap) :=
  g.dualMetric_eq_apply_sharp z.proj z.2 z.2

/-- Degree-`2` homogeneity of `cotangentPrincipalSymbol` under fiberwise scaling. -/
theorem cotangentPrincipalSymbol_fiberSmul
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (c : ℝ) (z : CotangentBundle I X) :
    g.cotangentPrincipalSymbol (CotangentBundle.fiberSmul c z) =
      c ^ 2 * g.cotangentPrincipalSymbol z := by
  rw [cotangentPrincipalSymbol_apply, CotangentBundle.fiberSmul_proj,
    CotangentBundle.fiberSmul_snd, dualMetric_smul_left, dualMetric_smul_right,
    ← cotangentPrincipalSymbol_apply]
  ring

/-- Conformal scaling law for `cotangentPrincipalSymbol`. -/
theorem cotangentPrincipalSymbol_conformalScale
    (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    (g.conformalScale Θ hΘ hΘ_pos).cotangentPrincipalSymbol z =
      (Θ z.proj ^ 2)⁻¹ * g.cotangentPrincipalSymbol z :=
  g.dualMetric_conformalScale Θ hΘ hΘ_pos z.proj z.2 z.2

/-- The principal symbol `g.cotangentPrincipalSymbol : T* X → ℝ` is `C^∞` on the cotangent
bundle. -/
theorem contMDiff_cotangentPrincipalSymbol
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞ g.cotangentPrincipalSymbol := by
  have hproj :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I ∞ (fun z : CotangentBundle I X ↦ z.proj) :=
    contMDiff_proj _
  have hinv :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞
        (fun z : CotangentBundle I X ↦
          (TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E) z.proj (g z.proj).inverse :
            TotalSpace ((E →L[ℝ] ℝ) →L[ℝ] E)
              (fun x : X ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x))) :=
    g.contMDiff_inverse.comp hproj
  have hz :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : CotangentBundle I X ↦
          (TotalSpace.mk' (E →L[ℝ] ℝ) z.proj z.2 : CotangentBundle I X)) :=
    contMDiff_id
  have hsharp :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun z : CotangentBundle I X ↦ TotalSpace.mk' E z.proj
          (g.sharp z.proj z.2.toLinearMap)) :=
    (hinv.clm_bundle_apply hz).congr fun z ↦ by
      simp only [inverse_apply]
  have hpair :
      ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : CotangentBundle I X ↦
          TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) z.proj
            (z.2 (g.sharp z.proj z.2.toLinearMap))) :=
    hz.clm_bundle_apply (E₂ := Bundle.Trivial X ℝ) hsharp
  intro z₀
  have hval :
      ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ) ∞
        (fun z : CotangentBundle I X ↦ z.2 (g.sharp z.proj z.2.toLinearMap)) z₀ := by
    simpa using (contMDiffAt_totalSpace_iff.mp (hpair z₀)).2
  exact hval.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ g.cotangentPrincipalSymbol_eq_apply_sharp z)

/-- Continuity of `cotangentPrincipalSymbol` on `CotangentBundle I X`. -/
theorem continuous_cotangentPrincipalSymbol
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    Continuous g.cotangentPrincipalSymbol :=
  g.contMDiff_cotangentPrincipalSymbol.continuous

end DualMetric

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 2. Characteristic Set, Covector Causal Cones, and Positive Rays -/

namespace Lorentzian

open TauCeti TauCeti.Manifold

section CovectorCones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **characteristic set** `Σ(□_g)` of the metric `g`, consisting of all nonzero covectors on
which `g.cotangentPrincipalSymbol` vanishes. -/
def characteristicSet (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    Set (CotangentBundle I X) :=
  {z ∈ CotangentBundle.punctured I X | g.cotangentPrincipalSymbol z = 0}

theorem characteristicSet_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    characteristicSet g =
      {z ∈ CotangentBundle.punctured I X | g.cotangentPrincipalSymbol z = 0} := by
  unfold characteristicSet
  rfl

@[simp, grind =]
theorem mem_characteristicSet_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {z : CotangentBundle I X} :
    z ∈ characteristicSet g ↔ z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z = 0 := by
  unfold characteristicSet
  rw [mem_ofPred_eq, CotangentBundle.mem_punctured_iff]

theorem characteristicSet_subset_punctured (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    characteristicSet g ⊆ CotangentBundle.punctured I X := by
  intro z hz
  rw [CotangentBundle.mem_punctured_iff]
  exact ((mem_characteristicSet_iff g).mp hz).1

/-- A covector `z : CotangentBundle I X` is **lightlike** (null) for `g` if `z.2 ≠ 0` and
`g.cotangentPrincipalSymbol z = 0`. -/
def IsLightlikeCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Prop :=
  z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z = 0

theorem isLightlikeCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsLightlikeCovector g z ↔ z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z = 0 := Iff.rfl

@[simp, grind =]
theorem isLightlikeCovector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsLightlikeCovector g z ↔ z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z = 0 := Iff.rfl

theorem characteristicSet_eq_setOf_isLightlikeCovector
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    characteristicSet g = {z : CotangentBundle I X | IsLightlikeCovector g z} := by
  ext z; simp only [mem_characteristicSet_iff, mem_ofPred_eq, isLightlikeCovector_iff]

/-- A covector `z : CotangentBundle I X` is **timelike** for `g` if
`g.cotangentPrincipalSymbol z < 0`. -/
def IsTimelikeCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Prop :=
  g.cotangentPrincipalSymbol z < 0

theorem isTimelikeCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsTimelikeCovector g z ↔ g.cotangentPrincipalSymbol z < 0 := Iff.rfl

@[simp, grind =]
theorem isTimelikeCovector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsTimelikeCovector g z ↔ g.cotangentPrincipalSymbol z < 0 := Iff.rfl

/-- A covector `z : CotangentBundle I X` is **causal** for `g` if `z.2 ≠ 0` and
`g.cotangentPrincipalSymbol z ≤ 0`. -/
def IsCausalCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Prop :=
  z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z ≤ 0

theorem isCausalCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsCausalCovector g z ↔ z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z ≤ 0 := Iff.rfl

@[simp, grind =]
theorem isCausalCovector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsCausalCovector g z ↔ z.2 ≠ 0 ∧ g.cotangentPrincipalSymbol z ≤ 0 := Iff.rfl

/-- A covector `z : CotangentBundle I X` is **spacelike** for `g` if
`0 < g.cotangentPrincipalSymbol z`. -/
def IsSpacelikeCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) : Prop :=
  0 < g.cotangentPrincipalSymbol z

theorem isSpacelikeCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsSpacelikeCovector g z ↔ 0 < g.cotangentPrincipalSymbol z := Iff.rfl

@[simp, grind =]
theorem isSpacelikeCovector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsSpacelikeCovector g z ↔ 0 < g.cotangentPrincipalSymbol z := Iff.rfl

private theorem sharp_ne_zero_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} (ξ : TangentSpace I x →L[ℝ] ℝ) :
    g.sharp x ξ.toLinearMap ≠ 0 ↔ ξ ≠ 0 := by
  have hinj : g.sharp x ξ.toLinearMap = 0 ↔ ξ.toLinearMap = 0 :=
    (g.sharp x).map_eq_zero_iff
  have hcoe : ξ.toLinearMap = 0 ↔ ξ = 0 := by
    constructor
    · intro h; ext v; exact DFunLike.congr_fun h v
    · rintro rfl; rfl
  exact not_congr (hinj.trans hcoe)

theorem IsLightlikeCovector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsLightlikeCovector g z) : z.2 ≠ 0 := hz.1

theorem IsTimelikeCovector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsTimelikeCovector g z) : z.2 ≠ 0 := by
  intro h0
  rw [isTimelikeCovector_iff, ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_apply,
    h0, ContMDiffNondegenerateMetric.dualMetric_zero_left] at hz
  exact lt_irrefl 0 hz

theorem IsCausalCovector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsCausalCovector g z) : z.2 ≠ 0 := hz.1

theorem IsSpacelikeCovector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsSpacelikeCovector g z) : z.2 ≠ 0 := by
  intro h0
  rw [isSpacelikeCovector_iff, ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_apply,
    h0, ContMDiffNondegenerateMetric.dualMetric_zero_left] at hz
  exact lt_irrefl 0 hz

theorem IsLightlikeCovector.isCausalCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsLightlikeCovector g z) : IsCausalCovector g z :=
  ⟨hz.1, hz.2.le⟩

theorem IsTimelikeCovector.isCausalCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {z : CotangentBundle I X} (hz : IsTimelikeCovector g z) : IsCausalCovector g z :=
  ⟨hz.ne_zero, hz.le⟩

theorem isLightlikeCovector_iff_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsLightlikeCovector g z ↔
      IsLightlikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) := by
  rw [isLightlikeCovector_iff, isLightlikeVector_iff, sharp_ne_zero_iff, and_comm]
  rfl

theorem isTimelikeCovector_iff_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsTimelikeCovector g z ↔
      IsTimelikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) := by
  rw [isTimelikeCovector_iff, isTimelikeVector_iff]
  rfl

theorem isCausalCovector_iff_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsCausalCovector g z ↔
      IsCausalVector g z.proj (g.sharp z.proj z.2.toLinearMap) := by
  rw [isCausalCovector_iff, isCausalVector_iff, sharp_ne_zero_iff, and_comm]
  rfl

theorem isSpacelikeCovector_iff_sharp (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (z : CotangentBundle I X) :
    IsSpacelikeCovector g z ↔
      IsSpacelikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) := by
  rw [isSpacelikeCovector_iff, isSpacelikeVector_iff]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ X] in
private theorem fiberSmul_snd_ne_zero_iff {c : ℝ} (hc : c ≠ 0) (z : CotangentBundle I X) :
    (CotangentBundle.fiberSmul c z).2 ≠ 0 ↔ z.2 ≠ 0 := by
  refine not_congr ⟨fun h0 ↦ ?_, fun hz0 ↦ ?_⟩
  · have h2 : (CotangentBundle.fiberSmul c⁻¹ (CotangentBundle.fiberSmul c z)).2 = 0 := by
      rw [CotangentBundle.fiberSmul_snd, h0, smul_zero]
      rfl
    rwa [CotangentBundle.fiberSmul_fiberSmul, inv_mul_cancel₀ hc,
      CotangentBundle.fiberSmul_one] at h2
  · rw [CotangentBundle.fiberSmul_snd, hz0, smul_zero]
    rfl

theorem isLightlikeCovector_fiberSmul_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {c : ℝ} (hc : c ≠ 0) (z : CotangentBundle I X) :
    IsLightlikeCovector g (CotangentBundle.fiberSmul c z) ↔ IsLightlikeCovector g z := by
  rw [isLightlikeCovector_iff, isLightlikeCovector_iff, fiberSmul_snd_ne_zero_iff hc z,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_fiberSmul,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero]
  simp [hc]

theorem isTimelikeCovector_fiberSmul_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {c : ℝ} (hc : c ≠ 0) (z : CotangentBundle I X) :
    IsTimelikeCovector g (CotangentBundle.fiberSmul c z) ↔ IsTimelikeCovector g z := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [isTimelikeCovector_iff, isTimelikeCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_fiberSmul, mul_neg_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hc2, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hneg, _⟩)
  · exact h
  · exact False.elim (lt_asymm hc2 hneg)

theorem isCausalCovector_fiberSmul_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {c : ℝ} (hc : c ≠ 0) (z : CotangentBundle I X) :
    IsCausalCovector g (CotangentBundle.fiberSmul c z) ↔ IsCausalCovector g z := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [isCausalCovector_iff, isCausalCovector_iff, fiberSmul_snd_ne_zero_iff hc z,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_fiberSmul, mul_nonpos_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl ⟨hc2.le, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hle, _⟩)
  · exact h
  · exact False.elim (not_le_of_gt hc2 hle)

theorem isSpacelikeCovector_fiberSmul_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {c : ℝ} (hc : c ≠ 0) (z : CotangentBundle I X) :
    IsSpacelikeCovector g (CotangentBundle.fiberSmul c z) ↔ IsSpacelikeCovector g z := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [isSpacelikeCovector_iff, isSpacelikeCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_fiberSmul, mul_pos_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hc2, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hneg, _⟩)
  · exact h
  · exact False.elim (lt_asymm hc2 hneg)

theorem isLightlikeCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsLightlikeCovector (g₀.conformalScale Θ hΘ hΘ_pos) z ↔ IsLightlikeCovector g₀ z := by
  have hpos : 0 < (Θ z.proj ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hΘ_pos z.proj))
  simp only [isLightlikeCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_conformalScale,
    mul_eq_zero, hpos.ne', false_or]

theorem isTimelikeCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsTimelikeCovector (g₀.conformalScale Θ hΘ hΘ_pos) z ↔ IsTimelikeCovector g₀ z := by
  have hpos : 0 < (Θ z.proj ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hΘ_pos z.proj))
  rw [isTimelikeCovector_iff, isTimelikeCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_conformalScale, mul_neg_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hpos, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hneg, _⟩)
  · exact h
  · exact False.elim (lt_asymm hpos hneg)

theorem isCausalCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsCausalCovector (g₀.conformalScale Θ hΘ hΘ_pos) z ↔ IsCausalCovector g₀ z := by
  have hpos : 0 < (Θ z.proj ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hΘ_pos z.proj))
  rw [isCausalCovector_iff, isCausalCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_conformalScale, mul_nonpos_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl ⟨hpos.le, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hle, _⟩)
  · exact h
  · exact False.elim (not_le_of_gt hpos hle)

theorem isSpacelikeCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsSpacelikeCovector (g₀.conformalScale Θ hΘ hΘ_pos) z ↔ IsSpacelikeCovector g₀ z := by
  have hpos : 0 < (Θ z.proj ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hΘ_pos z.proj))
  rw [isSpacelikeCovector_iff, isSpacelikeCovector_iff,
    ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_conformalScale, mul_pos_iff]
  refine ⟨?_, fun h ↦ Or.inl ⟨hpos, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hneg, _⟩)
  · exact h
  · exact False.elim (lt_asymm hpos hneg)

theorem characteristicSet_conformalScale
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    characteristicSet (g₀.conformalScale Θ hΘ hΘ_pos) = characteristicSet g₀ := by
  simp only [characteristicSet_eq_setOf_isLightlikeCovector, isLightlikeCovector_conformalScale_iff]

end CovectorCones

section TimeOrientedCovectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Transporting a time orientation `τ` for `g₀` to the conformally rescaled metric
`g₀.conformalScale Θ hΘ hΘ_pos` with the same underlying smooth timelike vector field. -/
def conformalTimeOrientation {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) :
    TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos) where
  timeField := τ.timeField
  timelike x := by
    rw [ContMDiffNondegenerateMetric.conformalScale_apply]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (hΘ_pos x)) (τ.timelike x)

@[simp]
theorem conformalTimeOrientation_apply {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_pos : ∀ x, 0 < Θ x) (x : X) :
    conformalTimeOrientation τ Θ hΘ hΘ_pos x = τ x := by
  unfold conformalTimeOrientation
  rfl

variable [FiniteDimensional ℝ E]

section FixedMetric

variable {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- A covector `z : CotangentBundle I X` is **future-pointing lightlike** with respect to `τ` if
it is lightlike for `g` and satisfies `z.2 (τ z.proj) < 0`. -/
def IsFutureLightlikeCovector (τ : TimeOrientation g) (z : CotangentBundle I X) : Prop :=
  IsLightlikeCovector g z ∧ z.2 (τ z.proj) < 0

theorem isFutureLightlikeCovector_def (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ z ↔ IsLightlikeCovector g z ∧ z.2 (τ z.proj) < 0 := Iff.rfl

@[simp, grind =]
theorem isFutureLightlikeCovector_iff (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ z ↔ IsLightlikeCovector g z ∧ z.2 (τ z.proj) < 0 := Iff.rfl

theorem isFutureLightlikeCovector_iff_eq_zero (τ : TimeOrientation g)
    (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ z ↔ g.cotangentPrincipalSymbol z = 0 ∧ z.2 (τ z.proj) < 0 := by
  rw [isFutureLightlikeCovector_iff, isLightlikeCovector_iff]
  refine ⟨fun ⟨h, hlt⟩ ↦ ⟨h.2, hlt⟩, fun ⟨h0, hlt⟩ ↦ ⟨⟨fun hzero ↦ ?_, h0⟩, hlt⟩⟩
  rw [hzero, zero_apply] at hlt
  exact lt_irrefl 0 hlt

theorem IsFutureLightlikeCovector.isLightlikeCovector {τ : TimeOrientation g}
    {z : CotangentBundle I X} (hz : IsFutureLightlikeCovector τ z) :
    IsLightlikeCovector g z := hz.1

theorem IsFutureLightlikeCovector.ne_zero {τ : TimeOrientation g}
    {z : CotangentBundle I X} (hz : IsFutureLightlikeCovector τ z) : z.2 ≠ 0 := hz.1.ne_zero

theorem isFutureLightlikeCovector_iff_sharp (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ z ↔
      IsLightlikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) ∧
        IsFutureCausalVector τ z.proj (g.sharp z.proj z.2.toLinearMap) := by
  rw [isFutureLightlikeCovector_iff, isLightlikeCovector_iff_sharp, isFutureCausalVector_iff]
  have hpair : g z.proj (τ z.proj) (g.sharp z.proj z.2.toLinearMap) = z.2 (τ z.proj) :=
    g.apply_apply_sharp z.proj z.2.toLinearMap (τ z.proj)
  rw [hpair]
  refine ⟨fun ⟨hl, hlt⟩ ↦ ⟨hl, ((isLightlikeVector_iff g z.proj _).mp hl).1.le, hlt⟩, ?_⟩
  rintro ⟨hl, -, hlt⟩
  exact ⟨hl, hlt⟩

theorem isFutureLightlikeCovector_fiberSmul_iff (τ : TimeOrientation g) {c : ℝ} (hc : 0 < c)
    (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ (CotangentBundle.fiberSmul c z) ↔
      IsFutureLightlikeCovector τ z := by
  rw [isFutureLightlikeCovector_iff, isFutureLightlikeCovector_iff,
    isLightlikeCovector_fiberSmul_iff g hc.ne' z, CotangentBundle.fiberSmul_proj,
    CotangentBundle.fiberSmul_snd, smul_apply, smul_eq_mul, mul_neg_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inl ⟨hc, h⟩⟩
  rintro (⟨_, h⟩ | ⟨hneg, _⟩)
  · exact h
  · exact False.elim (lt_asymm hc hneg)

theorem IsFutureLightlikeCovector.not_neg {τ : TimeOrientation g} {z : CotangentBundle I X}
    (hz : IsFutureLightlikeCovector τ z) :
    ¬ IsFutureLightlikeCovector τ (CotangentBundle.fiberSmul (-1) z) := by
  intro hneg
  have h1 := hz.2
  have h2 := hneg.2
  rw [CotangentBundle.fiberSmul_proj, CotangentBundle.fiberSmul_snd, smul_apply, smul_eq_mul] at h2
  linarith

/-- A covector `z : CotangentBundle I X` is **past-pointing lightlike** with respect to `τ` if
it is future-pointing lightlike for `reverseTimeOrientation τ`. -/
def IsPastLightlikeCovector (τ : TimeOrientation g) (z : CotangentBundle I X) : Prop :=
  IsFutureLightlikeCovector (reverseTimeOrientation τ) z

theorem isPastLightlikeCovector_def (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ z ↔ IsFutureLightlikeCovector (reverseTimeOrientation τ) z :=
  Iff.rfl

@[simp, grind =]
theorem isPastLightlikeCovector_iff (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ z ↔ IsLightlikeCovector g z ∧ 0 < z.2 (τ z.proj) := by
  rw [isPastLightlikeCovector_def, isFutureLightlikeCovector_iff, reverseTimeOrientation_apply,
    map_neg, neg_lt_zero]

theorem isPastLightlikeCovector_iff_eq_zero (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ z ↔ g.cotangentPrincipalSymbol z = 0 ∧ 0 < z.2 (τ z.proj) := by
  rw [isPastLightlikeCovector_def, isFutureLightlikeCovector_iff_eq_zero,
    reverseTimeOrientation_apply, map_neg, neg_lt_zero]

theorem IsPastLightlikeCovector.isLightlikeCovector {τ : TimeOrientation g}
    {z : CotangentBundle I X} (hz : IsPastLightlikeCovector τ z) :
    IsLightlikeCovector g z := ((isPastLightlikeCovector_iff τ z).mp hz).1

theorem IsPastLightlikeCovector.ne_zero {τ : TimeOrientation g}
    {z : CotangentBundle I X} (hz : IsPastLightlikeCovector τ z) : z.2 ≠ 0 :=
  hz.isLightlikeCovector.ne_zero

theorem IsFutureLightlikeCovector.not_isPastLightlikeCovector {τ : TimeOrientation g}
    {z : CotangentBundle I X} (hz : IsFutureLightlikeCovector τ z) :
    ¬ IsPastLightlikeCovector τ z := by
  rw [isPastLightlikeCovector_iff]
  intro hp
  linarith [hz.2, hp.2]

theorem isFutureLightlikeCovector_reverse_iff (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsFutureLightlikeCovector (reverseTimeOrientation τ) z ↔ IsPastLightlikeCovector τ z :=
  Iff.rfl

theorem isPastLightlikeCovector_reverse_iff (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector (reverseTimeOrientation τ) z ↔ IsFutureLightlikeCovector τ z := by
  rw [isPastLightlikeCovector_def, reverseTimeOrientation_involutive]

theorem isPastLightlikeCovector_neg_iff (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ (CotangentBundle.fiberSmul (-1) z) ↔
      IsFutureLightlikeCovector τ z := by
  rw [isPastLightlikeCovector_iff, isFutureLightlikeCovector_iff,
    isLightlikeCovector_fiberSmul_iff g (by norm_num : (-1 : ℝ) ≠ 0) z,
    CotangentBundle.fiberSmul_proj, CotangentBundle.fiberSmul_snd, smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨hl, hpos⟩; exact ⟨hl, by linarith⟩
  · rintro ⟨hl, hneg⟩; exact ⟨hl, by linarith⟩

theorem isPastLightlikeCovector_fiberSmul_iff (τ : TimeOrientation g) {c : ℝ} (hc : 0 < c)
    (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ (CotangentBundle.fiberSmul c z) ↔ IsPastLightlikeCovector τ z :=
  isFutureLightlikeCovector_fiberSmul_iff (reverseTimeOrientation τ) hc z

theorem isPastLightlikeCovector_fiberSmul_neg_iff (τ : TimeOrientation g) {c : ℝ} (hc : c < 0)
    (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ (CotangentBundle.fiberSmul c z) ↔ IsFutureLightlikeCovector τ z := by
  have hc' : c ≠ 0 := hc.ne
  rw [isPastLightlikeCovector_iff, isFutureLightlikeCovector_iff,
    isLightlikeCovector_fiberSmul_iff g hc' z, CotangentBundle.fiberSmul_proj,
    CotangentBundle.fiberSmul_snd, smul_apply, smul_eq_mul, mul_pos_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ Or.inr ⟨hc, h⟩⟩
  rintro (⟨hpos, _⟩ | ⟨_, h⟩)
  · exact False.elim (lt_asymm hc hpos)
  · exact h

theorem isPastLightlikeCovector_iff_sharp (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ z ↔
      IsLightlikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) ∧
        IsFutureCausalVector (reverseTimeOrientation τ) z.proj (g.sharp z.proj z.2.toLinearMap) :=
  isFutureLightlikeCovector_iff_sharp (reverseTimeOrientation τ) z

end FixedMetric

theorem isFutureLightlikeCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g₀} (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    {τ' : TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos)} (hτ : ∀ x, τ' x = τ x)
    (z : CotangentBundle I X) :
    IsFutureLightlikeCovector τ' z ↔ IsFutureLightlikeCovector τ z := by
  simp only [isFutureLightlikeCovector_iff, isLightlikeCovector_conformalScale_iff, hτ]

theorem isFutureLightlikeCovector_conformalTimeOrientation_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsFutureLightlikeCovector (conformalTimeOrientation τ Θ hΘ hΘ_pos) z ↔
      IsFutureLightlikeCovector τ z :=
  isFutureLightlikeCovector_conformalScale_iff Θ hΘ hΘ_pos
    (conformalTimeOrientation_apply τ Θ hΘ hΘ_pos) z

theorem isPastLightlikeCovector_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g₀} (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    {τ' : TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos)} (hτ : ∀ x, τ' x = τ x)
    (z : CotangentBundle I X) :
    IsPastLightlikeCovector τ' z ↔ IsPastLightlikeCovector τ z := by
  simp only [isPastLightlikeCovector_iff, isLightlikeCovector_conformalScale_iff, hτ]

theorem isPastLightlikeCovector_conformalTimeOrientation_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (z : CotangentBundle I X) :
    IsPastLightlikeCovector (conformalTimeOrientation τ Θ hΘ hΘ_pos) z ↔
      IsPastLightlikeCovector τ z :=
  isPastLightlikeCovector_conformalScale_iff Θ hΘ hΘ_pos
    (conformalTimeOrientation_apply τ Θ hΘ hΘ_pos) z

end TimeOrientedCovectors

end Lorentzian

namespace TauCeti.Manifold

open Lorentzian

/-- **Future/past dichotomy for lightlike covectors.** On a Lorentzian manifold of signature
`(n, 1)` with time orientation `τ`, every lightlike covector is either future-pointing or
past-pointing lightlike. -/
theorem IsLorentzianMetric.isFutureOrPastLightlikeCovector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) {z : CotangentBundle I X} (hz : IsLightlikeCovector g z) :
    IsFutureLightlikeCovector τ z ∨ IsPastLightlikeCovector τ z := by
  have hv : IsLightlikeVector g z.proj (g.sharp z.proj z.2.toLinearMap) :=
    (isLightlikeCovector_iff_sharp g z).mp hz
  rcases hg.isFutureCausalVector_or_neg τ hv.isCausalVector with ⟨hf, _⟩ | ⟨hp, _⟩
  · left
    exact (isFutureLightlikeCovector_iff_sharp τ z).mpr ⟨hv, hf⟩
  · right
    rw [isPastLightlikeCovector_iff]
    refine ⟨hz, ?_⟩
    have hlt := ((isFutureCausalVector_iff τ z.proj _).mp hp).2
    have hpair : g z.proj (τ z.proj) (g.sharp z.proj z.2.toLinearMap) = z.2 (τ z.proj) :=
      g.apply_apply_sharp z.proj z.2.toLinearMap (τ z.proj)
    rw [map_neg, hpair] at hlt
    linarith

end TauCeti.Manifold

namespace Lorentzian

open TauCeti TauCeti.Manifold

section LightConeBundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **future lightlike covector bundle** `L^{*,+} W` over `W ⊆ X`. -/
def futureLightConeCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) : Set (CotangentBundle I X) :=
  {z | z.proj ∈ W ∧ IsFutureLightlikeCovector τ z}

theorem futureLightConeCovector_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    futureLightConeCovector τ W = {z | z.proj ∈ W ∧ IsFutureLightlikeCovector τ z} := by rfl

@[simp, grind =]
theorem mem_futureLightConeCovector_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) {z : CotangentBundle I X} :
    z ∈ futureLightConeCovector τ W ↔ z.proj ∈ W ∧ IsFutureLightlikeCovector τ z := Iff.rfl

/-- The **past lightlike covector bundle** `L^{*,-} W` over `W ⊆ X`. -/
def pastLightConeCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) : Set (CotangentBundle I X) :=
  {z | z.proj ∈ W ∧ IsPastLightlikeCovector τ z}

theorem pastLightConeCovector_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    pastLightConeCovector τ W = {z | z.proj ∈ W ∧ IsPastLightlikeCovector τ z} := by rfl

@[simp, grind =]
theorem mem_pastLightConeCovector_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) {z : CotangentBundle I X} :
    z ∈ pastLightConeCovector τ W ↔ z.proj ∈ W ∧ IsPastLightlikeCovector τ z := Iff.rfl

/-- The **full lightlike covector bundle** `L^* W` over `W ⊆ X`. -/
def lightConeCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (W : Set X) :
    Set (CotangentBundle I X) :=
  {z | z.proj ∈ W ∧ IsLightlikeCovector g z}

theorem lightConeCovector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (W : Set X) :
    lightConeCovector g W = {z | z.proj ∈ W ∧ IsLightlikeCovector g z} := by rfl

@[simp, grind =]
theorem mem_lightConeCovector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (W : Set X) {z : CotangentBundle I X} :
    z ∈ lightConeCovector g W ↔ z.proj ∈ W ∧ IsLightlikeCovector g z := Iff.rfl

theorem isCone_futureLightConeCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    CotangentBundle.IsCone (futureLightConeCovector τ W) := by
  rw [CotangentBundle.isCone_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
  · rw [CotangentBundle.mem_punctured_iff]
    exact hz.2.ne_zero
  · rw [mem_futureLightConeCovector_iff, CotangentBundle.fiberSmul_proj,
      isFutureLightlikeCovector_fiberSmul_iff τ ht z]
    exact hz

theorem isCone_pastLightConeCovector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    CotangentBundle.IsCone (pastLightConeCovector τ W) := by
  rw [CotangentBundle.isCone_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
  · rw [CotangentBundle.mem_punctured_iff]
    exact hz.2.ne_zero
  · rw [mem_pastLightConeCovector_iff, CotangentBundle.fiberSmul_proj,
      isPastLightlikeCovector_fiberSmul_iff τ ht z]
    exact hz

theorem isCone_lightConeCovector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (W : Set X) :
    CotangentBundle.IsCone (lightConeCovector g W) := by
  rw [CotangentBundle.isCone_iff]
  refine ⟨fun z hz ↦ ?_, fun z hz t ht ↦ ?_⟩
  · rw [CotangentBundle.mem_punctured_iff]
    exact hz.2.ne_zero
  · rw [mem_lightConeCovector_iff, CotangentBundle.fiberSmul_proj,
      isLightlikeCovector_fiberSmul_iff g ht.ne' z]
    exact hz

theorem futureLightConeCovector_mono {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) :
    futureLightConeCovector τ W₁ ⊆ futureLightConeCovector τ W₂ :=
  fun _ ⟨hp, hfl⟩ ↦ ⟨hW hp, hfl⟩

theorem pastLightConeCovector_mono {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) :
    pastLightConeCovector τ W₁ ⊆ pastLightConeCovector τ W₂ :=
  fun _ ⟨hp, hpl⟩ ↦ ⟨hW hp, hpl⟩

theorem lightConeCovector_mono (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {W₁ W₂ : Set X} (hW : W₁ ⊆ W₂) :
    lightConeCovector g W₁ ⊆ lightConeCovector g W₂ :=
  fun _ ⟨hp, hl⟩ ↦ ⟨hW hp, hl⟩

theorem futureLightConeCovector_reverse {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    futureLightConeCovector (reverseTimeOrientation τ) W = pastLightConeCovector τ W := by
  ext z
  simp only [mem_futureLightConeCovector_iff, mem_pastLightConeCovector_iff,
    isFutureLightlikeCovector_reverse_iff]

theorem pastLightConeCovector_reverse {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W : Set X) :
    pastLightConeCovector (reverseTimeOrientation τ) W = futureLightConeCovector τ W := by
  ext z
  simp only [mem_pastLightConeCovector_iff, mem_futureLightConeCovector_iff,
    isPastLightlikeCovector_reverse_iff]

theorem disjoint_futureLightConeCovector_pastLightConeCovector
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (W₁ W₂ : Set X) :
    Disjoint (futureLightConeCovector τ W₁) (pastLightConeCovector τ W₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_isPastLightlikeCovector h2.2

theorem futureLightConeCovector_conformalScale
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g₀} (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    {τ' : TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos)} (hτ : ∀ x, τ' x = τ x)
    (W : Set X) :
    futureLightConeCovector τ' W = futureLightConeCovector τ W := by
  ext z
  simp only [mem_futureLightConeCovector_iff,
    isFutureLightlikeCovector_conformalScale_iff Θ hΘ hΘ_pos hτ]

theorem futureLightConeCovector_conformalTimeOrientation
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (W : Set X) :
    futureLightConeCovector (conformalTimeOrientation τ Θ hΘ hΘ_pos) W =
      futureLightConeCovector τ W :=
  futureLightConeCovector_conformalScale Θ hΘ hΘ_pos
    (conformalTimeOrientation_apply τ Θ hΘ hΘ_pos) W

theorem pastLightConeCovector_conformalScale
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g₀} (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    {τ' : TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos)} (hτ : ∀ x, τ' x = τ x)
    (W : Set X) :
    pastLightConeCovector τ' W = pastLightConeCovector τ W := by
  ext z
  simp only [mem_pastLightConeCovector_iff,
    isPastLightlikeCovector_conformalScale_iff Θ hΘ hΘ_pos hτ]

theorem pastLightConeCovector_conformalTimeOrientation
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (W : Set X) :
    pastLightConeCovector (conformalTimeOrientation τ Θ hΘ hΘ_pos) W =
      pastLightConeCovector τ W :=
  pastLightConeCovector_conformalScale Θ hΘ hΘ_pos
    (conformalTimeOrientation_apply τ Θ hΘ hΘ_pos) W

theorem lightConeCovector_conformalScale
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) (W : Set X) :
    lightConeCovector (g₀.conformalScale Θ hΘ hΘ_pos) W = lightConeCovector g₀ W := by
  ext z
  simp only [mem_lightConeCovector_iff, isLightlikeCovector_conformalScale_iff]

theorem lightConeCovector_eq_union {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) (W : Set X) :
    lightConeCovector g W = futureLightConeCovector τ W ∪ pastLightConeCovector τ W := by
  ext z
  simp only [mem_lightConeCovector_iff, mem_union, mem_futureLightConeCovector_iff,
    mem_pastLightConeCovector_iff]
  refine ⟨fun ⟨hw, hl⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hg.isFutureOrPastLightlikeCovector τ hl with hf | hp
    · exact Or.inl ⟨hw, hf⟩
    · exact Or.inr ⟨hw, hp⟩
  · rcases h with ⟨hw, hf⟩ | ⟨hw, hp⟩
    · exact ⟨hw, hf.isLightlikeCovector⟩
    · exact ⟨hw, hp.isLightlikeCovector⟩

theorem characteristicSet_eq_lightConeCovector
    (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    characteristicSet g = lightConeCovector g Set.univ := by
  ext z
  simp only [mem_characteristicSet_iff, mem_lightConeCovector_iff, mem_univ,
    isLightlikeCovector_iff, true_and]

theorem isCone_characteristicSet (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    CotangentBundle.IsCone (characteristicSet g) := by
  rw [characteristicSet_eq_lightConeCovector]
  exact isCone_lightConeCovector g Set.univ

theorem characteristicSet_eq_union {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ : TimeOrientation g) :
    characteristicSet g =
      futureLightConeCovector τ Set.univ ∪ pastLightConeCovector τ Set.univ := by
  rw [characteristicSet_eq_lightConeCovector, lightConeCovector_eq_union hg τ Set.univ]

end LightConeBundles

section PositiveRays

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Positive-ray equivalence relation `z ≈ w ↔ ∃ c > 0, fiberSmul c z = w` on
`CotangentBundle I X`. -/
def positiveRaySetoid (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : Setoid (CotangentBundle I X) where
  r z w := ∃ c : ℝ, 0 < c ∧ CotangentBundle.fiberSmul c z = w
  iseqv :=
    { refl := fun z ↦ ⟨1, one_pos, CotangentBundle.fiberSmul_one z⟩
      symm := fun ⟨c, hc, hzw⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, by
        rw [← hzw, CotangentBundle.fiberSmul_fiberSmul, inv_mul_cancel₀ hc.ne',
          CotangentBundle.fiberSmul_one]⟩
      trans := fun ⟨c₁, hc₁, hzw⟩ ⟨c₂, hc₂, hwu⟩ ↦ ⟨c₂ * c₁, mul_pos hc₂ hc₁, by
        rw [← CotangentBundle.fiberSmul_fiberSmul, hzw, hwu]⟩ }

theorem positiveRaySetoid_iff {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {z w : CotangentBundle I X} :
    positiveRaySetoid I X z w ↔ ∃ c : ℝ, 0 < c ∧ CotangentBundle.fiberSmul c z = w := by
  unfold positiveRaySetoid
  rfl

/-- The quotient of `CotangentBundle I X` by positive real fiberwise scaling `ℝ⁺`. -/
@[expose]
def PositiveRay (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : Type _ :=
  Quotient (positiveRaySetoid I X)

/-- Canonical quotient map `CotangentBundle I X → PositiveRay I X`. -/
abbrev PositiveRay.mk {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (z : CotangentBundle I X) : PositiveRay I X :=
  Quotient.mk (positiveRaySetoid I X) z

theorem positiveRay_mk_eq_iff {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {z w : CotangentBundle I X} :
    PositiveRay.mk z = PositiveRay.mk w ↔
      ∃ c : ℝ, 0 < c ∧ CotangentBundle.fiberSmul c z = w :=
  Quotient.eq.trans positiveRaySetoid_iff

/-- The basepoint projection `PositiveRay I X → X`. -/
def rayProj {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (r : PositiveRay I X) : X :=
  Quotient.lift TotalSpace.proj (fun z w h ↦ by
    obtain ⟨c, _, hc⟩ := positiveRaySetoid_iff.mp h
    rw [← hc, CotangentBundle.fiberSmul_proj]) r

@[simp]
theorem rayProj_proj {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (z : CotangentBundle I X) :
    rayProj (Quotient.mk (positiveRaySetoid I X) z) = z.proj := by
  unfold rayProj
  rfl

theorem rayProj_eq_iff {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (z w : CotangentBundle I X) :
    rayProj (PositiveRay.mk z) = rayProj (PositiveRay.mk w) ↔ z.proj = w.proj := by
  rw [rayProj_proj, rayProj_proj]

theorem rayProj_eq_point_iff {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (r : PositiveRay I X) (x : X) :
    rayProj r = x ↔ ∃ z : CotangentBundle I X, PositiveRay.mk z = r ∧ z.proj = x := by
  induction r using Quotient.ind with
  | _ z =>
    rw [rayProj_proj]
    refine ⟨fun hz ↦ ⟨z, rfl, hz⟩, fun ⟨w, hw, hwx⟩ ↦ ?_⟩
    obtain ⟨c, _, hcw⟩ := positiveRay_mk_eq_iff.mp hw
    have hproj : (CotangentBundle.fiberSmul c w).proj = z.proj := congrArg TotalSpace.proj hcw
    rw [CotangentBundle.fiberSmul_proj, hwx] at hproj
    exact hproj.symm

section RayLightlike

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Well-defined future-pointing lightlike predicate on positive cotangent rays. -/
def IsFutureLightlikeRay {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (r : PositiveRay I X) : Prop :=
  Quotient.lift (fun z : CotangentBundle I X ↦ IsFutureLightlikeCovector τ z)
    (fun z w h ↦ propext (by
      obtain ⟨c, hc, hzw⟩ := positiveRaySetoid_iff.mp h
      rw [← hzw]
      exact (isFutureLightlikeCovector_fiberSmul_iff τ hc z).symm)) r

theorem isFutureLightlikeRay_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    IsFutureLightlikeRay τ =
      Quotient.lift (fun z : CotangentBundle I X ↦ IsFutureLightlikeCovector τ z)
        (fun z w h ↦ propext (by
          obtain ⟨c, hc, hzw⟩ := positiveRaySetoid_iff.mp h
          rw [← hzw]
          exact (isFutureLightlikeCovector_fiberSmul_iff τ hc z).symm)) := by
  unfold IsFutureLightlikeRay
  rfl

@[simp, grind =]
theorem isFutureLightlikeRay_mk {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (z : CotangentBundle I X) :
    IsFutureLightlikeRay τ (PositiveRay.mk z) ↔ IsFutureLightlikeCovector τ z := by
  unfold IsFutureLightlikeRay
  rfl

theorem isFutureLightlikeRay_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (r : PositiveRay I X) :
    IsFutureLightlikeRay τ r ↔
      ∃ z : CotangentBundle I X, PositiveRay.mk z = r ∧ IsFutureLightlikeCovector τ z := by
  induction r using Quotient.ind with
  | _ z =>
    rw [isFutureLightlikeRay_mk]
    refine ⟨fun hz ↦ ⟨z, rfl, hz⟩, fun ⟨w, hw, hwf⟩ ↦ ?_⟩
    obtain ⟨c, hc, hcw⟩ := positiveRay_mk_eq_iff.mp hw
    have hfl : IsFutureLightlikeCovector τ (CotangentBundle.fiberSmul c w) :=
      (isFutureLightlikeCovector_fiberSmul_iff τ hc w).mpr hwf
    rwa [hcw] at hfl

theorem isFutureLightlikeRay_conformalScale_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g₀} (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    {τ' : TimeOrientation (g₀.conformalScale Θ hΘ hΘ_pos)} (hτ : ∀ x, τ' x = τ x)
    (r : PositiveRay I X) :
    IsFutureLightlikeRay τ' r ↔ IsFutureLightlikeRay τ r := by
  induction r using Quotient.ind with
  | _ z =>
    simp only [isFutureLightlikeRay_mk,
      isFutureLightlikeCovector_conformalScale_iff Θ hΘ hΘ_pos hτ]

theorem isFutureLightlikeRay_conformalTimeOrientation_iff
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g₀) (Θ : X → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x)
    (r : PositiveRay I X) :
    IsFutureLightlikeRay (conformalTimeOrientation τ Θ hΘ hΘ_pos) r ↔
      IsFutureLightlikeRay τ r :=
  isFutureLightlikeRay_conformalScale_iff Θ hΘ hΘ_pos
    (conformalTimeOrientation_apply τ Θ hΘ hΘ_pos) r

end RayLightlike

end PositiveRays

/-! ### 3. Concrete Witnesses on Two-Dimensional Minkowski Space -/

section Minkowski2Witnesses

private def minkowski2NullCovector : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

private def minkowski2SpatialCovector : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ

private theorem minkowskiMetric2_sharp_null (x : ℝ × ℝ) :
    (minkowskiMetric2.sharp x
        (minkowski2NullCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ).toLinearMap : ℝ × ℝ) =
      ((1 : ℝ), (1 : ℝ)) := by
  let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((1 : ℝ), (1 : ℝ))
  have h := ((minkowskiMetric2.eq_sharp_iff x u
    (minkowski2NullCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ).toLinearMap).2 fun w ↦ by
    rw [minkowskiMetric2_apply]
    change (1 : ℝ) * (w : ℝ × ℝ).1 - (1 : ℝ) * (w : ℝ × ℝ).2 = (w : ℝ × ℝ).1 - (w : ℝ × ℝ).2
    ring).symm
  exact congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x ↦ (v : ℝ × ℝ)) h

private theorem minkowskiMetric2_sharp_spatial (x : ℝ × ℝ) :
    (minkowskiMetric2.sharp x
        (minkowski2SpatialCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ).toLinearMap : ℝ × ℝ) =
      ((1 : ℝ), (0 : ℝ)) := by
  let u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x := ((1 : ℝ), (0 : ℝ))
  have h := ((minkowskiMetric2.eq_sharp_iff x u
    (minkowski2SpatialCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ).toLinearMap).2 fun w ↦ by
    rw [minkowskiMetric2_apply]
    change (1 : ℝ) * (w : ℝ × ℝ).1 - (0 : ℝ) * (w : ℝ × ℝ).2 = (w : ℝ × ℝ).1
    ring).symm
  exact congrArg (fun v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x ↦ (v : ℝ × ℝ)) h

/-- **Positive witness (future/past lightlike covectors)**: on `2`-dimensional Minkowski space
`(ℝ × ℝ, dx² - dt², ∂_t)`, the covector `ξ(v) = v.1 - v.2` at `(0, 0)` is future-pointing
lightlike, while `-ξ` is past-pointing lightlike. -/
theorem exists_futureLightlikeCovector_minkowski2 :
    ∃ z : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      IsFutureLightlikeCovector minkowskiTimeOrientation2 z ∧
        IsPastLightlikeCovector minkowskiTimeOrientation2 (CotangentBundle.fiberSmul (-1) z) := by
  let z : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), (0 : ℝ))
      (minkowski2NullCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) →L[ℝ] ℝ)
  have hsym : minkowskiMetric2.cotangentPrincipalSymbol z = 0 := by
    rw [ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_eq_apply_sharp]
    change minkowski2NullCovector
      (minkowskiMetric2.sharp ((0 : ℝ), (0 : ℝ))
        (minkowski2NullCovector :
          TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) →L[ℝ] ℝ).toLinearMap : ℝ × ℝ) = 0
    rw [minkowskiMetric2_sharp_null]
    change (1 : ℝ) - 1 = 0
    ring
  have hlt : z.2 (minkowskiTimeOrientation2 z.proj) < 0 := by
    change minkowski2NullCovector (minkowskiTimeOrientation2 ((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) < 0
    rw [minkowskiTimeOrientation2_apply]
    change (0 : ℝ) - 1 < 0
    norm_num
  have hfut : IsFutureLightlikeCovector minkowskiTimeOrientation2 z :=
    (isFutureLightlikeCovector_iff_eq_zero minkowskiTimeOrientation2 z).mpr ⟨hsym, hlt⟩
  exact ⟨z, hfut, (isPastLightlikeCovector_neg_iff minkowskiTimeOrientation2 z).mpr hfut⟩

/-- **Witness (spacelike covector)**: on `2`-dimensional Minkowski space, `η(v) = v.1` at
`(0, 0)` is spacelike (`g⁻¹(η, η) = 1 > 0`). -/
theorem exists_spacelikeCovector_minkowski2 :
    ∃ z : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ), IsSpacelikeCovector minkowskiMetric2 z := by
  let z : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] ℝ) ((0 : ℝ), (0 : ℝ))
      (minkowski2SpatialCovector : TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) →L[ℝ] ℝ)
  refine ⟨z, ?_⟩
  rw [isSpacelikeCovector_iff, ContMDiffNondegenerateMetric.cotangentPrincipalSymbol_eq_apply_sharp]
  change 0 < minkowski2SpatialCovector
    (minkowskiMetric2.sharp ((0 : ℝ), (0 : ℝ))
      (minkowski2SpatialCovector :
        TangentSpace 𝓘(ℝ, ℝ × ℝ) ((0 : ℝ), (0 : ℝ)) →L[ℝ] ℝ).toLinearMap : ℝ × ℝ)
  rw [minkowskiMetric2_sharp_spatial]
  change (0 : ℝ) < 1
  norm_num

/-- **Negative witness**: on `2`-dimensional Minkowski space, `-ξ` (with `ξ(v) = v.1 - v.2`) at
`(0, 0)` is past-pointing lightlike and not future-pointing lightlike. -/
theorem not_isFutureLightlikeCovector_minkowski2 :
    ∃ z : CotangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ),
      IsPastLightlikeCovector minkowskiTimeOrientation2 z ∧
        ¬ IsFutureLightlikeCovector minkowskiTimeOrientation2 z := by
  obtain ⟨z, hfut, hpast⟩ := exists_futureLightlikeCovector_minkowski2
  exact ⟨CotangentBundle.fiberSmul (-1) z, hpast, hfut.not_neg⟩

end Minkowski2Witnesses

end Lorentzian

end
