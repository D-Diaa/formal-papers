/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.RepresentationTheory.Compact.ApproximateIdentity

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Weil's `Lᵖ` Compactness Criterion on Compact Topological Groups

This file develops right translation on `Lᵖ(G, μ_G; E)` for an arbitrary compact Borel topological
group `G` equipped with normalized Haar probability measure `μ_G = TauCeti.haarProb G`, uniform
right `Lᵖ`-equicontinuity, right-convolution smoothing by continuous kernels without product-measure
Fubini hypotheses, and Weil's necessary and sufficient criterion for total boundedness and relative
compactness in `Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`). Neither Hausdorff separation (`T2Space G`) nor second
countability (`SecondCountableTopology G`) of the compact group `G` is assumed. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MeasureTheory.Lp.compactRightTranslation`: right translation by `y : G` on `Lᵖ(G, μ_G; E)`
  bundled as a `𝕜`-linear isometric equivalence.
- `MeasureTheory.IsUniformlyRightLpEquicontinuous`: uniform right `Lᵖ`-equicontinuity predicate on
  subsets `K ⊆ Lᵖ(G, μ_G; E)`.
- `MeasureTheory.compactRightMollifyCLM`: right-convolution smoothing operator
  `Lᵖ(G, μ_G; E) →L[ℝ] C(G, E)` against a continuous real kernel `k : C(G, ℝ)`.
- `MeasureTheory.unitCircleFourierLp`: the `n`-th Fourier character on
  `Multiplicative (AddCircle (1 : ℝ))` viewed in `L²(G, μ_G; ℂ)`.

## Main results

- **Right translation API and strong continuity**: `MeasureTheory.Lp.compactRightTranslation_one`,
  `MeasureTheory.Lp.compactRightTranslation_mul`, `MeasureTheory.Lp.compactRightTranslation_inv`,
  `MeasureTheory.Lp.compactRightTranslation_toLp`,
  `MeasureTheory.Lp.compactRightTranslation_eq_of_scalars`, and
  `MeasureTheory.Lp.continuous_compactRightTranslation_apply`.
- **Uniform right `Lᵖ`-equicontinuity API**:
  `MeasureTheory.isUniformlyRightLpEquicontinuous_iff_exists_isOpen`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_iff_le`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_iff_compactRightTranslation`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_iff_rightRegularLp`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_singleton`,
  `MeasureTheory.IsUniformlyRightLpEquicontinuous.union`, and
  `MeasureTheory.IsUniformlyRightLpEquicontinuous.closure`.
- **Right-convolution smoothing and compactness**:
  `MeasureTheory.isCompactOperator_compactRightMollifyCLM`,
  `MeasureTheory.toLp_compactRightMollifyCLM_eq_integral`, and
  `MeasureTheory.norm_toLp_compactRightMollifyCLM_sub_le_of_isMollifier`.
- **Weil's `Lᵖ` compactness criterion**:
  `MeasureTheory.IsUniformlyRightLpEquicontinuous.of_totallyBounded`,
  `MeasureTheory.totallyBounded_of_isBounded_of_isUniformlyRightLpEquicontinuous`,
  `MeasureTheory.totallyBounded_iff_isBounded_and_isUniformlyRightLpEquicontinuous`,
  `MeasureTheory.isCompact_closure_iff_isBounded_and_isUniformlyRightLpEquicontinuous`,
  `MeasureTheory.totallyBounded_iff_isUniformlyRightLpEquicontinuous_of_isBounded`, and
  `MeasureTheory.weilCompactness_tfae`.
- **Canonical orbit and sharpness examples**:
  `MeasureTheory.isCompact_range_compactRightTranslation`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_range_compactRightTranslation`,
  `MeasureTheory.isUniformlyRightLpEquicontinuous_range_natSmul_toLp_one`,
  `MeasureTheory.not_isBounded_range_natSmul_toLp_one`,
  `MeasureTheory.not_totallyBounded_range_natSmul_toLp_one`,
  `MeasureTheory.orthonormal_unitCircleFourierLp`,
  `MeasureTheory.dist_unitCircleFourierLp_of_ne`,
  `MeasureTheory.isBounded_range_unitCircleFourierLp`,
  `MeasureTheory.not_totallyBounded_range_unitCircleFourierLp`, and
  `MeasureTheory.not_isUniformlyRightLpEquicontinuous_range_unitCircleFourierLp`.

## References

- A. Weil, *L'intégration dans les groupes topologiques et ses applications*, Actualités
  Scientifiques et Industrielles **869** / **1145**, Hermann, Paris, 1940 / 1951.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, New York, 2010, `doi:10.1007/978-0-387-70914-7`.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis, Vol. I*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften **115**, Springer-Verlag, New York, 1979,
  `doi:10.1007/978-1-4419-8638-2`.

## Tags

compact topological group, Haar measure, Weil compactness criterion, Lp equicontinuity
-/

public section

open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal Topology
open AddCircle Filter MeasureTheory Set TauCeti

namespace MeasureTheory

/-! ### 1. Right translation on `Lᵖ(G, μ_G; E)` -/

namespace Lp

section RightTranslationPrelim

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma continuous_mulRight_continuousMap :
    Continuous fun y : G ↦ ContinuousMap.mulRight (X := G) y :=
  (ContinuousMap.curry ⟨fun q : G × G ↦ q.2 * q.1, continuous_snd.mul continuous_fst⟩).continuous

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

private lemma continuous_compMeasurePreserving_mul_right {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp E p (haarProb G)) :
    Continuous fun y : G ↦
      compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f :=
  continuous_const.compMeasurePreservingLp continuous_mulRight_continuousMap
    (fun y ↦ measurePreserving_mul_right (haarProb G) y) hp

private lemma compMeasurePreserving_mul_right_one {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (f : Lp E p (haarProb G)) :
    compMeasurePreserving (· * (1 : G)) (measurePreserving_mul_right (haarProb G) 1) f = f := by
  apply Lp.ext
  filter_upwards [coeFn_compMeasurePreserving f
    (measurePreserving_mul_right (haarProb G) 1)] with x hx
  simpa only [Function.comp_apply, mul_one] using hx

private lemma norm_compMeasurePreserving_mul_right_sub_le {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : G) (f g : Lp E p (haarProb G)) :
    ‖compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f - f‖ ≤
      2 * ‖f - g‖ +
        ‖compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) g - g‖ := by
  set mp := measurePreserving_mul_right (haarProb G) y
  have hdecomp : compMeasurePreserving (· * y) mp f - f =
      compMeasurePreserving (· * y) mp (f - g) +
        (compMeasurePreserving (· * y) mp g - g) - (f - g) := by
    rw [map_sub]; abel
  calc
    ‖compMeasurePreserving (· * y) mp f - f‖
        ≤ ‖compMeasurePreserving (· * y) mp (f - g) +
            (compMeasurePreserving (· * y) mp g - g)‖ + ‖f - g‖ := by
          rw [hdecomp]; exact norm_sub_le _ _
    _ ≤ ‖compMeasurePreserving (· * y) mp (f - g)‖ +
          ‖compMeasurePreserving (· * y) mp g - g‖ + ‖f - g‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ = 2 * ‖f - g‖ + ‖compMeasurePreserving (· * y) mp g - g‖ := by
        rw [norm_compMeasurePreserving]; ring

end RightTranslationPrelim

section RightTranslation

variable (𝕜 E G : Type*) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Right translation by `y : G` on `Lᵖ(G, μ_G; E)` (`1 ≤ p ≤ ∞`) for a compact Borel topological
group `G` with normalized Haar probability measure `μ_G = TauCeti.haarProb G`, bundled as a
`𝕜`-linear isometric equivalence sending `[f]` to `[x ↦ f (x * y)]`. -/
noncomputable def compactRightTranslation (y : G) :
    Lp E p (haarProb G) ≃ₗᵢ[𝕜] Lp E p (haarProb G) :=
  compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_mul_right (haarProb G) y)
    (measurePreserving_mul_right (haarProb G) y⁻¹)
    (EventuallyEq.of_eq (funext fun x ↦ inv_mul_cancel_right x y))

/-- Definitional characterization of `MeasureTheory.Lp.compactRightTranslation`. -/
theorem compactRightTranslation_def (y : G) :
    compactRightTranslation 𝕜 E G p y =
      compMeasurePreservingₗᵢEquiv 𝕜 (measurePreserving_mul_right (haarProb G) y)
        (measurePreserving_mul_right (haarProb G) y⁻¹)
        (EventuallyEq.of_eq (funext fun x ↦ inv_mul_cancel_right x y)) := by rfl

/-- Underlying linear isometry of `MeasureTheory.Lp.compactRightTranslation`, identified with
`MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
theorem toLinearIsometry_compactRightTranslation (y : G) :
    (compactRightTranslation 𝕜 E G p y).toLinearIsometry =
      compMeasurePreservingₗᵢ 𝕜 (· * y) (measurePreserving_mul_right (haarProb G) y) := by
  ext f; simp [compactRightTranslation_def]

/-- Pointwise evaluation of `MeasureTheory.Lp.compactRightTranslation` in terms of
`MeasureTheory.Lp.compMeasurePreserving`. -/
theorem compactRightTranslation_apply (y : G) (f : Lp E p (haarProb G)) :
    compactRightTranslation 𝕜 E G p y f =
      compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f := by
  simp [compactRightTranslation_def]

/-- Pointwise evaluation of the inverse equivalence `(compactRightTranslation 𝕜 E G p y).symm`. -/
theorem compactRightTranslation_symm_apply (y : G) (f : Lp E p (haarProb G)) :
    (compactRightTranslation 𝕜 E G p y).symm f =
      compMeasurePreserving (· * y⁻¹) (measurePreserving_mul_right (haarProb G) y⁻¹) f := by
  simp [compactRightTranslation_def]

/-- Almost-everywhere representative formula for `MeasureTheory.Lp.compactRightTranslation`. -/
theorem coeFn_compactRightTranslation (y : G) (f : Lp E p (haarProb G)) :
    compactRightTranslation 𝕜 E G p y f =ᵐ[haarProb G] fun x ↦ f (x * y) := by
  rw [compactRightTranslation_apply]
  exact coeFn_compMeasurePreserving f (measurePreserving_mul_right (haarProb G) y)

/-- Right translation by the group identity `1 : G` is the identity equivalence `1`. -/
@[simp]
theorem compactRightTranslation_one :
    compactRightTranslation 𝕜 E G p (1 : G) = 1 := by
  ext f : 1
  rw [compactRightTranslation_apply, LinearIsometryEquiv.coe_one, id_eq]
  exact compMeasurePreserving_mul_right_one f

/-- Right translation is covariant in the group element: translating by `y * z` equals applying
`R_z` followed by `R_y`. -/
@[simp]
theorem compactRightTranslation_mul (y z : G) :
    compactRightTranslation 𝕜 E G p (y * z) =
      compactRightTranslation 𝕜 E G p y * compactRightTranslation 𝕜 E G p z := by
  ext f : 1
  rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, compactRightTranslation_apply,
    compactRightTranslation_apply, compactRightTranslation_apply]
  have hfun : (fun x : G ↦ x * (y * z)) = (fun x : G ↦ x * z) ∘ (fun x : G ↦ x * y) :=
    funext fun x ↦ (mul_assoc x y z).symm
  simp_rw [hfun]
  exact compMeasurePreserving_comp_apply f
    (measurePreserving_mul_right (haarProb G) z)
    (measurePreserving_mul_right (haarProb G) y)

/-- Right translation by `y⁻¹` is the group inverse of right translation by `y`. -/
@[simp]
theorem compactRightTranslation_inv (y : G) :
    compactRightTranslation 𝕜 E G p y⁻¹ = (compactRightTranslation 𝕜 E G p y)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← compactRightTranslation_mul, inv_mul_cancel, compactRightTranslation_one]

/-- The inverse equivalence `(compactRightTranslation 𝕜 E G p y).symm` is right translation by
`y⁻¹`. -/
@[simp]
theorem compactRightTranslation_symm (y : G) :
    (compactRightTranslation 𝕜 E G p y).symm = compactRightTranslation 𝕜 E G p y⁻¹ := by
  rw [compactRightTranslation_inv, LinearIsometryEquiv.inv_def]

/-- On the `Lᵖ` class of a continuous function `F : C(G, E)`, right translation acts by right
translation of `F`. -/
@[simp]
theorem compactRightTranslation_toLp [SecondCountableTopologyEither G E]
    (F : C(G, E)) (y : G) :
    compactRightTranslation 𝕜 E G p y (ContinuousMap.toLp p (haarProb G) 𝕜 F) =
      ContinuousMap.toLp p (haarProb G) 𝕜 (F.comp (.mulRight y)) := by
  rw [compactRightTranslation_apply]
  exact compMeasurePreserving_toLp 𝕜 F (.mulRight y) (measurePreserving_mul_right (haarProb G) y)

/-- Right translation preserves the `Lᵖ` norm. -/
theorem norm_compactRightTranslation (y : G) (f : Lp E p (haarProb G)) :
    ‖compactRightTranslation 𝕜 E G p y f‖ = ‖f‖ :=
  (compactRightTranslation 𝕜 E G p y).norm_map f

/-- Strong continuity of right translation on `Lᵖ(G, μ_G; E)` when `p ≠ ∞`: for every fixed
`f : Lp E p (haarProb G)`, the orbit map `y ↦ R_y f` is continuous on `G`. -/
theorem continuous_compactRightTranslation_apply (hp : p ≠ ∞) (f : Lp E p (haarProb G)) :
    Continuous fun y : G ↦ compactRightTranslation 𝕜 E G p y f := by
  simp_rw [compactRightTranslation_apply]
  exact continuous_compMeasurePreserving_mul_right hp f

end RightTranslation

section ChangeScalars

variable {E G : Type*} [NormedAddCommGroup E] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The action of `MeasureTheory.Lp.compactRightTranslation` on elements of `Lᵖ(G, μ_G; E)` is
independent of the scalar ring `𝕜`. -/
theorem compactRightTranslation_eq_of_scalars (𝕜₁ 𝕜₂ : Type*) [NormedRing 𝕜₁] [NormedRing 𝕜₂]
    [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E] [Module 𝕜₂ E] [IsBoundedSMul 𝕜₂ E]
    (y : G) (f : Lp E p (haarProb G)) :
    compactRightTranslation 𝕜₁ E G p y f = compactRightTranslation 𝕜₂ E G p y f := by
  rw [compactRightTranslation_apply, compactRightTranslation_apply]

/-- Scalar restriction from `ℂ` to `ℝ` for `MeasureTheory.Lp.compactRightTranslation`: the complex
and real right-translation operators agree pointwise on `Lᵖ(G, μ_G; E)`. -/
theorem compactRightTranslation_restrictScalars [Module ℂ E] [IsBoundedSMul ℂ E]
    [Module ℝ E] [IsBoundedSMul ℝ E] (y : G) (f : Lp E p (haarProb G)) :
    compactRightTranslation ℂ E G p y f = compactRightTranslation ℝ E G p y f :=
  compactRightTranslation_eq_of_scalars ℂ ℝ y f

end ChangeScalars

end Lp

/-! ### 2. Uniform right `Lᵖ`-equicontinuity -/

section Equicontinuity

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- A subset `K ⊆ Lᵖ(G, μ_G; E)` is **uniformly right `Lᵖ`-equicontinuous** if for every `ε > 0`
there exists a neighborhood `U ∈ 𝓝 1` in `G` such that `‖R_y f - f‖ < ε` for all `f ∈ K` and
`y ∈ U`. Formulated directly via `MeasureTheory.Lp.compMeasurePreserving` so no auxiliary scalar
ring appears in the predicate. -/
def IsUniformlyRightLpEquicontinuous (K : Set (Lp E p (haarProb G))) : Prop :=
  ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ K, ∀ y ∈ U,
    ‖Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f - f‖ < ε

/-- Definitional characterization of `MeasureTheory.IsUniformlyRightLpEquicontinuous`. -/
theorem isUniformlyRightLpEquicontinuous_def (K : Set (Lp E p (haarProb G))) :
    IsUniformlyRightLpEquicontinuous K ↔ ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ K, ∀ y ∈ U,
      ‖Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f - f‖ < ε :=
  Iff.rfl

/-- Open-neighborhood characterization of `MeasureTheory.IsUniformlyRightLpEquicontinuous`. -/
theorem isUniformlyRightLpEquicontinuous_iff_exists_isOpen (K : Set (Lp E p (haarProb G))) :
    IsUniformlyRightLpEquicontinuous K ↔
      ∀ ε > 0, ∃ O : Set G, IsOpen O ∧ (1 : G) ∈ O ∧ ∀ f ∈ K, ∀ y ∈ O,
        ‖Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f - f‖ <
          ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨U, hU, hKU⟩ := h ε hε
    obtain ⟨O, hOU, hOopen, hO1⟩ := mem_nhds_iff.mp hU
    exact ⟨O, hOopen, hO1, fun f hf y hy ↦ hKU f hf y (hOU hy)⟩
  · obtain ⟨O, hOopen, hO1, hKO⟩ := h ε hε
    exact ⟨O, hOopen.mem_nhds hO1, hKO⟩

/-- Non-strict inequality (`≤ ε`) characterization of
`MeasureTheory.IsUniformlyRightLpEquicontinuous`. -/
theorem isUniformlyRightLpEquicontinuous_iff_le (K : Set (Lp E p (haarProb G))) :
    IsUniformlyRightLpEquicontinuous K ↔ ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ K, ∀ y ∈ U,
      ‖Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) f - f‖ ≤ ε :=
  ⟨fun h ε hε ↦ let ⟨U, hU, hKU⟩ := h ε hε; ⟨U, hU, fun f hf y hy ↦ (hKU f hf y hy).le⟩,
    fun h ε hε ↦ let ⟨U, hU, hKU⟩ := h (ε / 2) (half_pos hε)
      ⟨U, hU, fun f hf y hy ↦ (hKU f hf y hy).trans_lt (half_lt_self hε)⟩⟩

/-- Compatibility of `MeasureTheory.IsUniformlyRightLpEquicontinuous` with
`MeasureTheory.Lp.compactRightTranslation` over any scalar ring `𝕜`. -/
theorem isUniformlyRightLpEquicontinuous_iff_compactRightTranslation (𝕜 : Type*) [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)] (K : Set (Lp E p (haarProb G))) :
    IsUniformlyRightLpEquicontinuous K ↔ ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ K, ∀ y ∈ U,
      ‖Lp.compactRightTranslation 𝕜 E G p y f - f‖ < ε := by
  simp_rw [isUniformlyRightLpEquicontinuous_def, Lp.compactRightTranslation_apply]

/-- Compatibility of `MeasureTheory.IsUniformlyRightLpEquicontinuous` with the right regular
representation `TauCeti.rightRegularLp` on `L²(G, μ_G; 𝕜)`. -/
theorem isUniformlyRightLpEquicontinuous_iff_rightRegularLp {𝕜 : Type*} [RCLike 𝕜]
    (K : Set (Lp 𝕜 2 (haarProb G))) :
    IsUniformlyRightLpEquicontinuous K ↔
      ∀ ε > 0, ∃ U ∈ 𝓝 (1 : G), ∀ f ∈ K, ∀ y ∈ U, ‖rightRegularLp 𝕜 G y f - f‖ < ε := by
  simp_rw [isUniformlyRightLpEquicontinuous_def, rightRegularLp_apply]

/-- The empty set in `Lᵖ(G, μ_G; E)` is uniformly right `Lᵖ`-equicontinuous. -/
@[simp]
theorem isUniformlyRightLpEquicontinuous_empty :
    IsUniformlyRightLpEquicontinuous (∅ : Set (Lp E p (haarProb G))) :=
  fun _ _ ↦ ⟨univ, univ_mem, fun _ hf ↦ False.elim hf⟩

/-- Subset monotonicity of `MeasureTheory.IsUniformlyRightLpEquicontinuous`. -/
theorem IsUniformlyRightLpEquicontinuous.mono {K₁ K₂ : Set (Lp E p (haarProb G))}
    (h : IsUniformlyRightLpEquicontinuous K₂) (hsub : K₁ ⊆ K₂) :
    IsUniformlyRightLpEquicontinuous K₁ :=
  fun ε hε ↦ let ⟨U, hU, hKU⟩ := h ε hε; ⟨U, hU, fun f hf y hy ↦ hKU f (hsub hf) y hy⟩

/-- The union of two uniformly right `Lᵖ`-equicontinuous sets is uniformly right
`Lᵖ`-equicontinuous. -/
theorem IsUniformlyRightLpEquicontinuous.union {K₁ K₂ : Set (Lp E p (haarProb G))}
    (h₁ : IsUniformlyRightLpEquicontinuous K₁) (h₂ : IsUniformlyRightLpEquicontinuous K₂) :
    IsUniformlyRightLpEquicontinuous (K₁ ∪ K₂) := fun ε hε ↦ by
  obtain ⟨U₁, hU₁, hK₁⟩ := h₁ ε hε
  obtain ⟨U₂, hU₂, hK₂⟩ := h₂ ε hε
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun f hf y hy ↦
    hf.elim (fun hf₁ ↦ hK₁ f hf₁ y hy.1) (fun hf₂ ↦ hK₂ f hf₂ y hy.2)⟩

/-- A binary union is uniformly right `Lᵖ`-equicontinuous if and only if each summand is. -/
@[simp]
theorem isUniformlyRightLpEquicontinuous_union {K₁ K₂ : Set (Lp E p (haarProb G))} :
    IsUniformlyRightLpEquicontinuous (K₁ ∪ K₂) ↔
      IsUniformlyRightLpEquicontinuous K₁ ∧ IsUniformlyRightLpEquicontinuous K₂ :=
  ⟨fun h ↦ ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.union h₂⟩

/-- Every singleton `{f}` in `Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`) is uniformly right
`Lᵖ`-equicontinuous by strong continuity of right translation at `1`. -/
@[simp]
theorem isUniformlyRightLpEquicontinuous_singleton [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp E p (haarProb G)) :
    IsUniformlyRightLpEquicontinuous ({f} : Set (Lp E p (haarProb G))) := by
  intro ε hε
  have hcont := (Lp.continuous_compMeasurePreserving_mul_right hp f).tendsto 1
  rw [Lp.compMeasurePreserving_mul_right_one] at hcont
  refine ⟨_, Metric.tendsto_nhds.mp hcont ε hε, fun g hg y hy ↦ ?_⟩
  rcases mem_singleton_iff.mp hg with rfl
  simpa only [mem_ofPred_eq, dist_eq_norm] using hy

/-- The norm closure of a uniformly right `Lᵖ`-equicontinuous set (`1 ≤ p ≤ ∞`) is uniformly right
`Lᵖ`-equicontinuous. -/
theorem IsUniformlyRightLpEquicontinuous.closure [Fact (1 ≤ p)]
    {K : Set (Lp E p (haarProb G))} (h : IsUniformlyRightLpEquicontinuous K) :
    IsUniformlyRightLpEquicontinuous (closure K) := by
  intro ε hε
  obtain ⟨U, hU, hKU⟩ := h (ε / 3) (by positivity)
  refine ⟨U, hU, fun g hg y hy ↦ ?_⟩
  obtain ⟨f, hfK, hgf⟩ := Metric.mem_closure_iff.mp hg (ε / 3) (by positivity)
  rw [dist_eq_norm] at hgf
  have htri := Lp.norm_compMeasurePreserving_mul_right_sub_le y g f
  linarith [hKU f hfK y hy]

end Equicontinuity

/-! ### 3. Right-convolution smoothing and compactness -/

section RightMollify

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]

private lemma integral_norm_le_lp_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp E p (haarProb G)) :
    ∫ y, ‖f y‖ ∂haarProb G ≤ ‖f‖ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have heLp : eLpNorm f 1 (haarProb G) ≤ eLpNorm f p (haarProb G) := by
    simpa [measure_univ] using
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := haarProb G) (f := f) hp one_pos
  have hreal : (eLpNorm f 1 (haarProb G)).toReal ≤ ‖f‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) heLp
  rwa [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)] at hreal

variable [NormedSpace ℝ E]

private lemma integrable_continuousMap_smul_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : C(G, ℝ))
    (f : Lp E p (haarProb G)) :
    Integrable (fun y ↦ φ y • f y) (haarProb G) := by
  have hf_int : Integrable f (haarProb G) := (Lp.memLp f).integrable Fact.out
  refine (hf_int.norm.const_mul ‖φ‖).mono'
    (φ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (norm_nonneg _)

private lemma norm_integral_continuousMap_smul_lp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (φ : C(G, ℝ))
    (f : Lp E p (haarProb G)) :
    ‖∫ y, φ y • f y ∂haarProb G‖ ≤ ‖φ‖ * ‖f‖ := by
  have hf_int : Integrable f (haarProb G) := (Lp.memLp f).integrable Fact.out
  calc
    ‖∫ y, φ y • f y ∂haarProb G‖
        ≤ ∫ y, ‖φ‖ * ‖f y‖ ∂haarProb G :=
          norm_integral_le_of_norm_le (hf_int.norm.const_mul ‖φ‖)
            (Eventually.of_forall fun y ↦ by
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm y) (norm_nonneg _))
    _ = ‖φ‖ * ∫ y, ‖f y‖ ∂haarProb G := integral_const_mul _ _
    _ ≤ ‖φ‖ * ‖f‖ := mul_le_mul_of_nonneg_left (integral_norm_le_lp_norm f) (norm_nonneg φ)

private noncomputable def pairContinuousMapCLM {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp E p (haarProb G)) : C(G, ℝ) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ y, φ y • f y ∂haarProb G
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [ContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_continuousMap_smul_lp φ₁ f)
          (integrable_continuousMap_smul_lp φ₂ f)
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, ContinuousMap.smul_apply, smul_eq_mul]
        simp_rw [mul_smul]
        exact integral_smul c _ }
    ‖f‖ fun φ ↦ by rw [mul_comm]; exact norm_integral_continuousMap_smul_lp_le φ f

private noncomputable def rightMollifySection (k : C(G, ℝ)) : C(G, C(G, ℝ)) :=
  ContinuousMap.curry ⟨fun q : G × G ↦ k (q.1⁻¹ * q.2), by fun_prop⟩

omit [MeasurableSpace G] [BorelSpace G] in
private lemma norm_rightMollifySection_le (k : C(G, ℝ)) (x : G) :
    ‖rightMollifySection k x‖ ≤ ‖k‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg k)).mpr fun y ↦ k.norm_coe_le_norm (x⁻¹ * y)

private lemma norm_rightMollifyPointwise_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) (x₁ x₂ : G) :
    ‖(∫ y, k (x₁⁻¹ * y) • f y ∂haarProb G) - ∫ y, k (x₂⁻¹ * y) • f y ∂haarProb G‖ ≤
      ‖rightMollifySection k x₁ - rightMollifySection k x₂‖ * ‖f‖ := by
  have hsub :
      (∫ y, k (x₁⁻¹ * y) • f y ∂haarProb G) - ∫ y, k (x₂⁻¹ * y) • f y ∂haarProb G =
        pairContinuousMapCLM f (rightMollifySection k x₁ - rightMollifySection k x₂) :=
    (map_sub (pairContinuousMapCLM f) (rightMollifySection k x₁) (rightMollifySection k x₂)).symm
  rw [hsub]
  exact norm_integral_continuousMap_smul_lp_le _ f

private noncomputable def compactRightMollifyLinear (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ)) :
    Lp E p (haarProb G) →ₗ[ℝ] C(G, E) where
  toFun f :=
    ⟨fun x ↦ pairContinuousMapCLM f (rightMollifySection k x),
      (pairContinuousMapCLM f).continuous.comp (rightMollifySection k).continuous⟩
  map_add' f₁ f₂ := by
    ext x
    change ∫ y, rightMollifySection k x y • (f₁ + f₂) y ∂haarProb G =
      (∫ y, rightMollifySection k x y • f₁ y ∂haarProb G) +
        ∫ y, rightMollifySection k x y • f₂ y ∂haarProb G
    rw [← integral_add (integrable_continuousMap_smul_lp (rightMollifySection k x) f₁)
      (integrable_continuousMap_smul_lp (rightMollifySection k x) f₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f₁ f₂] with y hy
    rw [hy, Pi.add_apply, smul_add]
  map_smul' c f := by
    ext x
    change ∫ y, rightMollifySection k x y • (c • f) y ∂haarProb G =
      c • ∫ y, rightMollifySection k x y • f y ∂haarProb G
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_comm]

/-- Right-convolution smoothing operator `M_k : Lᵖ(G, μ_G; E) →L[ℝ] C(G, E)` associated to a
continuous real kernel `k : C(G, ℝ)` on a compact group `G`, sending `f` to the continuous function
`x ↦ ∫ y, k (x⁻¹ * y) • f y ∂μ_G`. -/
noncomputable def compactRightMollifyCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ)) :
    Lp E p (haarProb G) →L[ℝ] C(G, E) :=
  LinearMap.mkContinuous (compactRightMollifyLinear p k) ‖k‖ fun f ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
      (norm_integral_continuousMap_smul_lp_le (rightMollifySection k x) f).trans
        (mul_le_mul_of_nonneg_right (norm_rightMollifySection_le k x) (norm_nonneg f))

/-- Pointwise evaluation formula for `MeasureTheory.compactRightMollifyCLM`. -/
theorem compactRightMollifyCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) (x : G) :
    compactRightMollifyCLM p k f x = ∫ y, k (x⁻¹ * y) • f y ∂haarProb G := by rfl

/-- Change-of-variables formula `(M_k f)(x) = ∫ z, k z • f (x * z) ∂μ_G` obtained from left
invariance of normalized Haar probability measure via `y = x * z`. -/
theorem compactRightMollifyCLM_apply_eq_integral_mul_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) (x : G) :
    compactRightMollifyCLM p k f x = ∫ z, k z • f (x * z) ∂haarProb G := by
  rw [compactRightMollifyCLM_apply, ← integral_mul_left_eq_self (fun y ↦ k (x⁻¹ * y) • f y) x]
  simp only [inv_mul_cancel_left]

/-- Uniform-norm bound `‖M_k f‖ ≤ ‖k‖ * ‖f‖` for `MeasureTheory.compactRightMollifyCLM`. -/
theorem norm_compactRightMollifyCLM_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) : ‖compactRightMollifyCLM p k f‖ ≤ ‖k‖ * ‖f‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦
    (norm_integral_continuousMap_smul_lp_le (rightMollifySection k x) f).trans
      (mul_le_mul_of_nonneg_right (norm_rightMollifySection_le k x) (norm_nonneg f))

/-- Operator-norm bound `‖M_k‖ ≤ ‖k‖` for `MeasureTheory.compactRightMollifyCLM`. -/
theorem norm_compactRightMollifyCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ)) :
    ‖compactRightMollifyCLM (E := E) p k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

/-- Pointwise oscillation bound for `MeasureTheory.compactRightMollifyCLM` in terms of the uniform
distance between translated kernel sections. -/
theorem norm_compactRightMollifyCLM_apply_sub_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) (x₁ x₂ : G) :
    ‖compactRightMollifyCLM p k f x₁ - compactRightMollifyCLM p k f x₂‖ ≤
      ‖(⟨fun y ↦ k (x₁⁻¹ * y) - k (x₂⁻¹ * y), by fun_prop⟩ : C(G, ℝ))‖ * ‖f‖ := by
  rw [compactRightMollifyCLM_apply, compactRightMollifyCLM_apply]
  exact norm_rightMollifyPointwise_sub_le k f x₁ x₂

/-- Smoothing against the zero kernel produces the zero operator. -/
@[simp]
theorem compactRightMollifyCLM_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    compactRightMollifyCLM (E := E) p (0 : C(G, ℝ)) = 0 := by
  ext f x; simp [compactRightMollifyCLM_apply]

/-- Right-convolution smoothing is additive in the continuous kernel `k`. -/
@[simp]
theorem compactRightMollifyCLM_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (k₁ k₂ : C(G, ℝ)) :
    compactRightMollifyCLM (E := E) p (k₁ + k₂) =
      compactRightMollifyCLM p k₁ + compactRightMollifyCLM p k₂ := by
  ext f x
  simp only [add_apply, ContinuousMap.add_apply, compactRightMollifyCLM_apply]
  have h₁ : Integrable (fun y ↦ k₁ (x⁻¹ * y) • f y) (haarProb G) :=
    integrable_continuousMap_smul_lp (rightMollifySection k₁ x) f
  have h₂ : Integrable (fun y ↦ k₂ (x⁻¹ * y) • f y) (haarProb G) :=
    integrable_continuousMap_smul_lp (rightMollifySection k₂ x) f
  rw [← integral_add h₁ h₂]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ add_smul _ _ _)

/-- Right-convolution smoothing is `ℝ`-homogeneous in the continuous kernel `k`. -/
@[simp]
theorem compactRightMollifyCLM_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) (k : C(G, ℝ)) :
    compactRightMollifyCLM (E := E) p (c • k) = c • compactRightMollifyCLM p k := by
  ext f x
  simp only [smul_apply, ContinuousMap.smul_apply, smul_eq_mul, compactRightMollifyCLM_apply]
  rw [← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_smul _ _ _)

/-- When `E` is finite-dimensional over `ℝ`, right-convolution smoothing
`compactRightMollifyCLM p k : Lᵖ(G, μ_G; E) →L[ℝ] C(G, E)` is a compact linear operator. -/
theorem isCompactOperator_compactRightMollifyCLM [FiniteDimensional ℝ E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : C(G, ℝ)) :
    IsCompactOperator (compactRightMollifyCLM (E := E) p k) := by
  let B := Metric.closedBall (0 : Lp E p (haarProb G)) 1
  let φ : B → C(G, E) := fun f ↦ compactRightMollifyCLM p k f.1
  have hnorm : ∀ f : B, ‖f.1‖ ≤ 1 := fun f ↦ by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using f.2
  -- Step 1: Equicontinuity of `M_k(B)` from uniform continuity of `rightMollifySection k`.
  have hequi : Equicontinuous fun f : B ↦ ⇑(φ f) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((rightMollifySection k).continuous.tendsto x₀) ε hε]
      with x hx f
    rw [dist_eq_norm] at hx ⊢
    calc
      ‖compactRightMollifyCLM p k f.1 x₀ - compactRightMollifyCLM p k f.1 x‖
          ≤ ‖rightMollifySection k x₀ - rightMollifySection k x‖ * ‖f.1‖ := by
            rw [compactRightMollifyCLM_apply, compactRightMollifyCLM_apply]
            exact norm_rightMollifyPointwise_sub_le k f.1 x₀ x
      _ ≤ ‖rightMollifySection k x₀ - rightMollifySection k x‖ * 1 :=
          mul_le_mul_of_nonneg_left (hnorm f) (norm_nonneg _)
      _ = ‖rightMollifySection k x - rightMollifySection k x₀‖ := by rw [mul_one, norm_sub_rev]
      _ < ε := hx
  -- Step 2: Pointwise compactness in `E` (`FiniteDimensional ℝ E`) and Arzelà–Ascoli conclusion.
  have hpt : ∀ x : G, ∃ Q : Set E, IsCompact Q ∧ ∀ f : B, φ f x ∈ Q := fun x ↦ by
    refine ⟨Metric.closedBall (0 : E) ‖k‖, isCompact_closedBall (0 : E) ‖k‖, fun f ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((compactRightMollifyCLM p k f.1).norm_coe_le_norm x).trans <|
      (norm_compactRightMollifyCLM_apply_le p k f.1).trans <|
        (mul_le_mul_of_nonneg_left (hnorm f) (norm_nonneg k)).trans_eq (mul_one _)
  refine (isCompactOperator_iff_image_closedBall_subset_compact
    (compactRightMollifyCLM (E := E) p k).toLinearMap one_pos).mpr
    ⟨closure (range φ), ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact subset_closure ⟨⟨f, hf⟩, rfl⟩

section IntegratedIdentity

variable [CompleteSpace E] [SecondCountableTopologyEither G E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def weightedRightTranslateCM (k : C(G, ℝ)) (F : C(G, E)) : C(G, C(G, E)) :=
  ContinuousMap.curry ⟨fun q : G × G ↦ k q.1 • F (q.2 * q.1), by fun_prop⟩

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace E]
  [SecondCountableTopologyEither G E] [Fact (1 ≤ p)] in
private lemma weightedRightTranslateCM_apply (k : C(G, ℝ)) (F : C(G, E)) (z : G) :
    weightedRightTranslateCM k F z = k z • F.comp (.mulRight z) := by
  ext x; rfl

private noncomputable def rightOrbitMap (hp : p ≠ ∞) (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) : C(G, Lp E p (haarProb G)) :=
  ⟨fun z ↦ k z • Lp.compactRightTranslation ℝ E G p z f,
    k.continuous.smul (Lp.continuous_compactRightTranslation_apply ℝ E G p hp f)⟩

private noncomputable def integratedRightTranslationCLM (hp : p ≠ ∞) (k : C(G, ℝ)) :
    Lp E p (haarProb G) →L[ℝ] Lp E p (haarProb G) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z, k z • Lp.compactRightTranslation ℝ E G p z f ∂haarProb G
      map_add' := fun f₁ f₂ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_continuousMap G (rightOrbitMap hp k f₁))
          (integrable_continuousMap G (rightOrbitMap hp k f₂))
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, map_smul]
        simp_rw [smul_comm (k _) c]
        exact integral_smul c _ }
    (∫ z, ‖k z‖ ∂haarProb G) fun f ↦ by
      calc
        ‖∫ z, k z • Lp.compactRightTranslation ℝ E G p z f ∂haarProb G‖
            ≤ ∫ z, ‖k z‖ * ‖f‖ ∂haarProb G :=
              norm_integral_le_of_norm_le ((integrable_continuousMap G k).norm.mul_const ‖f‖)
                (Eventually.of_forall fun z ↦ by rw [norm_smul, LinearIsometryEquiv.norm_map])
        _ = (∫ z, ‖k z‖ ∂haarProb G) * ‖f‖ := integral_mul_const _ _

private lemma toLp_compactRightMollifyCLM_toLp_eq_integral (k : C(G, ℝ)) (F : C(G, E)) :
    ContinuousMap.toLp p (haarProb G) ℝ
        (compactRightMollifyCLM p k (ContinuousMap.toLp p (haarProb G) ℝ F)) =
      ∫ z, k z • Lp.compactRightTranslation ℝ E G p z
        (ContinuousMap.toLp p (haarProb G) ℝ F) ∂haarProb G := by
  have hint : Integrable (weightedRightTranslateCM k F) (haarProb G) :=
    integrable_continuousMap G (weightedRightTranslateCM k F)
  have heq : compactRightMollifyCLM p k (ContinuousMap.toLp p (haarProb G) ℝ F) =
      ∫ z, weightedRightTranslateCM k F z ∂haarProb G := by
    ext x
    rw [compactRightMollifyCLM_apply]
    have htoLp : ∫ y, k (x⁻¹ * y) • (ContinuousMap.toLp p (haarProb G) ℝ F) y ∂haarProb G =
        ∫ y, k (x⁻¹ * y) • F y ∂haarProb G := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (E := E) (p := p) (haarProb G) (𝕜 := ℝ) F]
        with y hy
      rw [hy]
    rw [htoLp, ← integral_mul_left_eq_self (fun y ↦ k (x⁻¹ * y) • F y) x]
    simp only [inv_mul_cancel_left]
    simpa [weightedRightTranslateCM] using (ContinuousMap.evalCLM ℝ x).integral_comp_comm hint
  rw [heq, ← (ContinuousMap.toLp p (haarProb G) ℝ).integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [weightedRightTranslateCM_apply, map_smul, Lp.compactRightTranslation_toLp]

/-- Fubini-free identification of smoothed `Lᵖ` classes (`1 ≤ p < ∞`) with the `Lᵖ`-valued Bochner
integral of right translations weighted by `k`. Proved by currying on the dense subspace `C(G, E)`
and extending by continuity via `ContinuousMap.toLp_denseRange`. -/
theorem toLp_compactRightMollifyCLM_eq_integral (hp : p ≠ ∞) (k : C(G, ℝ))
    (f : Lp E p (haarProb G)) :
    ContinuousMap.toLp p (haarProb G) ℝ (compactRightMollifyCLM p k f) =
      ∫ z, k z • Lp.compactRightTranslation ℝ E G p z f ∂haarProb G := by
  let L := (ContinuousMap.toLp p (haarProb G) ℝ).comp (compactRightMollifyCLM (E := E) p k)
  let R := integratedRightTranslationCLM (G := G) (E := E) hp k
  exact congrFun ((ContinuousMap.toLp_denseRange E (haarProb G) ℝ hp).equalizer L.continuous
    R.continuous (funext fun F ↦ toLp_compactRightMollifyCLM_toLp_eq_integral k F)) f

/-- Mollifier approximation estimate in `Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`): if `k : C(G, ℝ)` is a
mollifying kernel supported in `U` and `‖R_z f - f‖ ≤ C` for every `z ∈ U`, then
`‖toLp (M_k f) - f‖ ≤ C`. -/
theorem norm_toLp_compactRightMollifyCLM_sub_le_of_isMollifier {U : Set G} {k : C(G, ℝ)}
    (hk : IsMollifier U k) (hp : p ≠ ∞) (f : Lp E p (haarProb G)) {C : ℝ}
    (hf : ∀ z ∈ U, ‖Lp.compactRightTranslation ℝ E G p z f - f‖ ≤ C) :
    ‖ContinuousMap.toLp p (haarProb G) ℝ (compactRightMollifyCLM p k f) - f‖ ≤ C := by
  -- Step 1: Express `toLp (M_k f) - f` as a Bochner integral against the unit-mass kernel `k`.
  have hint₁ : Integrable (fun z ↦ k z • Lp.compactRightTranslation ℝ E G p z f) (haarProb G) :=
    integrable_continuousMap G (rightOrbitMap hp k f)
  have hint₂ : Integrable (fun z ↦ k z • f) (haarProb G) :=
    (integrable_continuousMap G k).smul_const f
  have hself : ∫ z, k z • f ∂haarProb G = f := by
    rw [integral_smul_const, hk.integral_eq_one, one_smul]
  have hdiff : ContinuousMap.toLp p (haarProb G) ℝ (compactRightMollifyCLM p k f) - f =
      ∫ z, k z • (Lp.compactRightTranslation ℝ E G p z f - f) ∂haarProb G := by
    rw [toLp_compactRightMollifyCLM_eq_integral hp k f]
    nth_rewrite 2 [← hself]
    rw [← integral_sub hint₁ hint₂]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  -- Step 2: Bound the integrand using `z ∈ U` vs `k z = 0` outside `U`, then integrate `‖k‖`.
  rw [hdiff]
  calc
    ‖∫ z, k z • (Lp.compactRightTranslation ℝ E G p z f - f) ∂haarProb G‖
        ≤ ∫ z, ‖k z‖ * C ∂haarProb G :=
          norm_integral_le_of_norm_le ((integrable_continuousMap G k).norm.mul_const C)
            (Eventually.of_forall fun z ↦ by
              by_cases hz : z ∈ U
              · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf z hz) (norm_nonneg _)
              · simp [hk.eq_zero_of_notMem z hz])
    _ = C := by rw [integral_mul_const, hk.integral_norm_eq_one, one_mul]

end IntegratedIdentity

end RightMollify

/-! ### 4. Weil's `Lᵖ` compactness criterion on compact groups -/

section WeilCompactness

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Necessity in Weil's `Lᵖ` compactness criterion** (valid for any normed additive group `E`
and `1 ≤ p < ∞`): every totally bounded subset `K ⊆ Lᵖ(G, μ_G; E)` is uniformly right
`Lᵖ`-equicontinuous. -/
theorem IsUniformlyRightLpEquicontinuous.of_totallyBounded {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {K : Set (Lp E p (haarProb G))}
    (hK : TotallyBounded K) :
    IsUniformlyRightLpEquicontinuous K := by
  intro ε hε
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hK (ε / 3) (by positivity)
  have hsingle : ∀ g : t, ∃ U ∈ 𝓝 (1 : G), ∀ y ∈ U,
      ‖Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right (haarProb G) y) g.1 - g.1‖ <
        ε / 3 := fun g ↦ by
    obtain ⟨U, hU, hgU⟩ := isUniformlyRightLpEquicontinuous_singleton hp g.1 (ε / 3) (by positivity)
    exact ⟨U, hU, fun y hy ↦ hgU g.1 (mem_singleton g.1) y hy⟩
  choose U hU_nhds hU_lt using hsingle
  have : Finite t := htfin
  refine ⟨⋂ g : t, U g, iInter_mem.mpr hU_nhds, fun f hf y hy ↦ ?_⟩
  obtain ⟨g, hgt, hfg⟩ := mem_iUnion₂.mp (hcov hf)
  rw [Metric.mem_ball, dist_eq_norm] at hfg
  have htri := Lp.norm_compMeasurePreserving_mul_right_sub_le y f g
  linarith [hU_lt ⟨g, hgt⟩ y (mem_iInter.mp hy ⟨g, hgt⟩)]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Sufficiency in Weil's `Lᵖ` compactness criterion** (`1 ≤ p < ∞`, finite-dimensional real
normed target `E`): every norm-bounded and uniformly right `Lᵖ`-equicontinuous subset
`K ⊆ Lᵖ(G, μ_G; E)` is totally bounded. -/
theorem totallyBounded_of_isBounded_of_isUniformlyRightLpEquicontinuous (hp : p ≠ ∞)
    {K : Set (Lp E p (haarProb G))} (hbdd : Bornology.IsBounded K)
    (heq : IsUniformlyRightLpEquicontinuous K) :
    TotallyBounded K := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  -- Step 1: Pick a mollifier `k` on an `(ε / 3)`-equicontinuity set `U` and cover `T '' K`.
  obtain ⟨U, hU, hKU⟩ :=
    (isUniformlyRightLpEquicontinuous_iff_compactRightTranslation ℝ K).mp heq (ε / 3)
      (by positivity)
  obtain ⟨k, hk⟩ := exists_isMollifier ℝ hU
  let T : Lp E p (haarProb G) →L[ℝ] Lp E p (haarProb G) :=
    (ContinuousMap.toLp p (haarProb G) ℝ).comp (compactRightMollifyCLM p k)
  have hTcomp : IsCompactOperator T :=
    (isCompactOperator_compactRightMollifyCLM p k).clm_comp (ContinuousMap.toLp p (haarProb G) ℝ)
  have hTK_tb : TotallyBounded (T '' K) :=
    (hTcomp.isCompact_closure_image_of_bounded hbdd).totallyBounded.subset subset_closure
  obtain ⟨s, hsfin, hscov⟩ := Metric.totallyBounded_iff.mp hTK_tb (ε / 2) (half_pos hε)
  -- Step 2: Transfer the finite `(ε / 2)`-net for `T '' K` to an `ε`-net for `K`.
  refine ⟨s, hsfin, fun f hf ↦ ?_⟩
  obtain ⟨g, hgs, hfg⟩ := mem_iUnion₂.mp (hscov ⟨f, hf, rfl⟩)
  have hmoll : ‖T f - f‖ ≤ ε / 3 :=
    norm_toLp_compactRightMollifyCLM_sub_le_of_isMollifier hk hp f fun z hz ↦ (hKU f hf z hz).le
  refine mem_iUnion₂.mpr ⟨g, hgs, ?_⟩
  rw [Metric.mem_ball] at hfg ⊢
  calc
    dist f g ≤ dist f (T f) + dist (T f) g := dist_triangle f (T f) g
    _ = ‖T f - f‖ + dist (T f) g := by rw [dist_comm f (T f), dist_eq_norm]
    _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt hmoll hfg
    _ < ε := by linarith

/-- **Weil's `Lᵖ` compactness criterion (totally bounded form)**: for `1 ≤ p < ∞` and a
finite-dimensional real normed space `E`, a subset `K ⊆ Lᵖ(G, μ_G; E)` is totally bounded if and
only if it is norm-bounded and uniformly right `Lᵖ`-equicontinuous. -/
theorem totallyBounded_iff_isBounded_and_isUniformlyRightLpEquicontinuous (hp : p ≠ ∞)
    {K : Set (Lp E p (haarProb G))} :
    TotallyBounded K ↔ Bornology.IsBounded K ∧ IsUniformlyRightLpEquicontinuous K :=
  ⟨fun hK ↦ ⟨hK.isBounded, .of_totallyBounded hp hK⟩,
    fun ⟨hbdd, heq⟩ ↦ totallyBounded_of_isBounded_of_isUniformlyRightLpEquicontinuous hp hbdd heq⟩

/-- **Weil's `Lᵖ` compactness criterion (relative compactness form)**: for `1 ≤ p < ∞` and a
finite-dimensional real normed space `E`, the closure of `K ⊆ Lᵖ(G, μ_G; E)` is compact if and only
if `K` is norm-bounded and uniformly right `Lᵖ`-equicontinuous. -/
theorem isCompact_closure_iff_isBounded_and_isUniformlyRightLpEquicontinuous (hp : p ≠ ∞)
    {K : Set (Lp E p (haarProb G))} :
    IsCompact (closure K) ↔ Bornology.IsBounded K ∧ IsUniformlyRightLpEquicontinuous K := by
  rw [← totallyBounded_iff_isBounded_and_isUniformlyRightLpEquicontinuous hp]
  exact ⟨fun hK ↦ hK.totallyBounded.subset subset_closure,
    fun hK ↦ hK.closure.isCompact_of_isClosed isClosed_closure⟩

/-- Fixed-boundedness form of Weil's `Lᵖ` compactness criterion: a norm-bounded subset
`K ⊆ Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`, finite-dimensional `E`) is totally bounded if and only if it is
uniformly right `Lᵖ`-equicontinuous. -/
theorem totallyBounded_iff_isUniformlyRightLpEquicontinuous_of_isBounded (hp : p ≠ ∞)
    {K : Set (Lp E p (haarProb G))} (hbdd : Bornology.IsBounded K) :
    TotallyBounded K ↔ IsUniformlyRightLpEquicontinuous K := by
  rw [totallyBounded_iff_isBounded_and_isUniformlyRightLpEquicontinuous hp, and_iff_right hbdd]

/-- `List.TFAE` summary of Weil's `Lᵖ` compactness criterion on a compact group `G` (`1 ≤ p < ∞`,
finite-dimensional real normed space `E`). -/
theorem weilCompactness_tfae (hp : p ≠ ∞) (K : Set (Lp E p (haarProb G))) :
    List.TFAE [IsCompact (closure K), TotallyBounded K,
      Bornology.IsBounded K ∧ IsUniformlyRightLpEquicontinuous K] := by
  tfae_have 1 ↔ 3 := isCompact_closure_iff_isBounded_and_isUniformlyRightLpEquicontinuous hp
  tfae_have 2 ↔ 3 := totallyBounded_iff_isBounded_and_isUniformlyRightLpEquicontinuous hp
  tfae_finish

end FiniteDimensional

end WeilCompactness

/-! ### 5. Canonical orbit and hypothesis-sharpness witnesses -/

section Witnesses

section GeneralCompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- For any `f : Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`) on a compact group `G`, the right-translation orbit
`{R_y f | y ∈ G}` is compact in `Lᵖ(G, μ_G; E)`. -/
theorem isCompact_range_compactRightTranslation (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (f : Lp E p (haarProb G)) :
    IsCompact (range fun y : G ↦ Lp.compactRightTranslation 𝕜 E G p y f) :=
  isCompact_range (Lp.continuous_compactRightTranslation_apply 𝕜 E G p hp f)

/-- For any `f : Lᵖ(G, μ_G; E)` (`1 ≤ p < ∞`) on a compact group `G`, the right-translation orbit
`{R_y f | y ∈ G}` is norm-bounded and uniformly right `Lᵖ`-equicontinuous. -/
theorem isUniformlyRightLpEquicontinuous_range_compactRightTranslation (𝕜 : Type*) {E : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp E p (haarProb G)) :
    Bornology.IsBounded (range fun y : G ↦ Lp.compactRightTranslation 𝕜 E G p y f) ∧
      IsUniformlyRightLpEquicontinuous
        (range fun y : G ↦ Lp.compactRightTranslation 𝕜 E G p y f) := by
  have hcomp := isCompact_range_compactRightTranslation 𝕜 hp f
  exact ⟨hcomp.isBounded, .of_totallyBounded hp hcomp.totallyBounded⟩

/-- **Sharpness of boundedness (equicontinuity holds)**: on any compact group `G`, the family of
constant functions `{(n : ℝ) • 1 | n ∈ ℕ}` in `L²(G, μ_G; ℂ)` is uniformly right
`L²`-equicontinuous because every right translate of a constant function equals itself. -/
theorem isUniformlyRightLpEquicontinuous_range_natSmul_toLp_one :
    IsUniformlyRightLpEquicontinuous
      (range fun n : ℕ ↦ (n : ℝ) • ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ))) := by
  rw [isUniformlyRightLpEquicontinuous_iff_compactRightTranslation ℝ]
  refine fun ε hε ↦ ⟨univ, univ_mem, ?_⟩
  rintro _ ⟨n, rfl⟩ y -
  have hfix : Lp.compactRightTranslation ℝ ℂ G 2 y
      ((n : ℝ) • ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ))) =
        (n : ℝ) • ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ)) := by
    rw [map_smul, Lp.compactRightTranslation_eq_of_scalars ℝ ℂ, Lp.compactRightTranslation_toLp]
    rfl
  simpa only [hfix, sub_self, norm_zero] using hε

private lemma norm_toLp_one_eq_one :
    ‖ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ))‖ = 1 := by
  rw [Lp.norm_def,
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (haarProb G) (𝕜 := ℂ) 1)]
  change (eLpNorm (fun _ : G ↦ (1 : ℂ)) 2 (haarProb G)).toReal = 1
  rw [eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero (haarProb G))]
  simp [measure_univ]

/-- **Sharpness of boundedness (boundedness fails)**: on any compact group `G`, the constant family
`{(n : ℝ) • 1 | n ∈ ℕ}` in `L²(G, μ_G; ℂ)` is not norm-bounded. -/
theorem not_isBounded_range_natSmul_toLp_one :
    ¬ Bornology.IsBounded
      (range fun n : ℕ ↦ (n : ℝ) • ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ))) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hmem := hR ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_toLp_one_eq_one, mul_one,
    Real.norm_natCast] at hmem
  exact hn.not_ge hmem

/-- **Sharpness of boundedness (total boundedness fails)**: on any compact group `G`, the uniformly
right `L²`-equicontinuous constant family `{(n : ℝ) • 1 | n ∈ ℕ}` in `L²(G, μ_G; ℂ)` is not totally
bounded. -/
theorem not_totallyBounded_range_natSmul_toLp_one :
    ¬ TotallyBounded
      (range fun n : ℕ ↦ (n : ℝ) • ContinuousMap.toLp 2 (haarProb G) ℂ (1 : C(G, ℂ))) :=
  fun htb ↦ not_isBounded_range_natSmul_toLp_one htb.isBounded

end GeneralCompactGroup

section UnitCircleFourier

/-- The `n`-th Fourier character `x ↦ exp (2πi n x)` (`n ∈ ℕ`) on the compact circle group
`Multiplicative (AddCircle (1 : ℝ))`, viewed as an element of
`L²(Multiplicative (AddCircle (1 : ℝ)), μ_G; ℂ)`. -/
noncomputable def unitCircleFourierLp (n : ℕ) :
    Lp ℂ 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) :=
  ContinuousMap.toLp 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ℂ
    ((fourier (n : ℤ)).comp (ContinuousMap.mk Multiplicative.toAdd continuous_id))

/-- Definitional characterization of `MeasureTheory.unitCircleFourierLp`. -/
theorem unitCircleFourierLp_def (n : ℕ) :
    unitCircleFourierLp n =
      ContinuousMap.toLp 2 (haarProb (Multiplicative (AddCircle (1 : ℝ)))) ℂ
        ((fourier (n : ℤ)).comp (ContinuousMap.mk Multiplicative.toAdd continuous_id)) := by rfl

private lemma haarProb_multUnitAddCircle_eq :
    haarProb (Multiplicative (AddCircle (1 : ℝ))) = (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
  (Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    (G := Multiplicative (AddCircle (1 : ℝ))) haarAddCircle _).symm

/-- The Fourier character sequence `unitCircleFourierLp` is orthonormal in
`L²(Multiplicative (AddCircle (1 : ℝ)), μ_G; ℂ)`. -/
theorem orthonormal_unitCircleFourierLp :
    Orthonormal ℂ unitCircleFourierLp := by
  rw [orthonormal_iff_ite]
  intro m n
  have hortho :
      ∫ x : AddCircle (1 : ℝ), fourier (n : ℤ) x * conj (fourier (m : ℤ) x) ∂haarAddCircle =
        if m = n then 1 else 0 := by
    rw [← ContinuousMap.inner_toLp haarAddCircle (fourier (m : ℤ)) (fourier (n : ℤ)),
      orthonormal_iff_ite.mp orthonormal_fourier (m : ℤ) (n : ℤ)]
    simp only [Nat.cast_inj]
  rw [unitCircleFourierLp_def, unitCircleFourierLp_def, ContinuousMap.inner_toLp,
    haarProb_multUnitAddCircle_eq]
  exact hortho

/-- Every Fourier character `unitCircleFourierLp n` has `L²` norm `1`. -/
@[simp]
theorem norm_unitCircleFourierLp (n : ℕ) :
    ‖unitCircleFourierLp n‖ = 1 :=
  orthonormal_unitCircleFourierLp.norm_eq_one n

/-- Distinct Fourier characters `unitCircleFourierLp m` and `unitCircleFourierLp n` (`m ≠ n`) sit
at `L²` distance `√2`. -/
theorem dist_unitCircleFourierLp_of_ne {m n : ℕ} (hmn : m ≠ n) :
    dist (unitCircleFourierLp m) (unitCircleFourierLp n) = √2 := by
  rw [dist_eq_norm]
  have hinner : ⟪unitCircleFourierLp m, unitCircleFourierLp n⟫_ℂ = 0 :=
    orthonormal_unitCircleFourierLp.inner_eq_zero hmn
  have hsq : ‖unitCircleFourierLp m - unitCircleFourierLp n‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, norm_unitCircleFourierLp, norm_unitCircleFourierLp, hinner, map_zero,
      mul_zero, sub_zero]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Sharpness of equicontinuity (boundedness holds)**: the Fourier character family
`{unitCircleFourierLp n | n ∈ ℕ}` on `Multiplicative (AddCircle (1 : ℝ))` is norm-bounded in
`L²`. -/
theorem isBounded_range_unitCircleFourierLp :
    Bornology.IsBounded (range unitCircleFourierLp) :=
  Metric.isBounded_closedBall (x := 0) (r := 1) |>.subset <|
    range_subset_iff.mpr fun n ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, norm_unitCircleFourierLp]

/-- **Sharpness of equicontinuity (total boundedness fails)**: the Fourier character family
`{unitCircleFourierLp n | n ∈ ℕ}` on `Multiplicative (AddCircle (1 : ℝ))` is not totally bounded in
`L²`. -/
theorem not_totallyBounded_range_unitCircleFourierLp :
    ¬ TotallyBounded (range unitCircleFourierLp) := by
  intro htb
  -- Step 1: Cover the range by finitely many `(1 / 2)`-balls and extract colliding indices `m ≠ n`.
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
  have : Finite t := htfin
  have hball : ∀ n : ℕ, ∃ y : t, unitCircleFourierLp n ∈ Metric.ball y.1 (1 / 2) := fun n ↦ by
    obtain ⟨y, hyt, hny⟩ := mem_iUnion₂.mp (hcov ⟨n, rfl⟩)
    exact ⟨⟨y, hyt⟩, hny⟩
  choose c hc using hball
  obtain ⟨m, n, hmn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite c
  -- Step 2: Contrast `dist < 1` from the triangle inequality against `dist = √2`.
  have hdist : dist (unitCircleFourierLp m) (unitCircleFourierLp n) < 1 := by
    calc
      dist (unitCircleFourierLp m) (unitCircleFourierLp n)
          ≤ dist (unitCircleFourierLp m) (c m).1 + dist (c m).1 (unitCircleFourierLp n) :=
            dist_triangle _ _ _
      _ = dist (unitCircleFourierLp m) (c m).1 + dist (unitCircleFourierLp n) (c n).1 := by
          rw [hcmn, dist_comm (c n).1]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp (hc m)) (Metric.mem_ball.mp (hc n))
      _ = 1 := by norm_num
  rw [dist_unitCircleFourierLp_of_ne hmn] at hdist
  have hgt : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  exact hgt.not_gt hdist

/-- **Sharpness of equicontinuity (uniform right `L²`-equicontinuity fails)**: the norm-bounded
Fourier character family `{unitCircleFourierLp n | n ∈ ℕ}` on `Multiplicative (AddCircle (1 : ℝ))`
is not uniformly right `L²`-equicontinuous. -/
theorem not_isUniformlyRightLpEquicontinuous_range_unitCircleFourierLp :
    ¬ IsUniformlyRightLpEquicontinuous (range unitCircleFourierLp) :=
  fun heq ↦ not_totallyBounded_range_unitCircleFourierLp <|
    totallyBounded_of_isBounded_of_isUniformlyRightLpEquicontinuous (by simp)
      isBounded_range_unitCircleFourierLp heq

end UnitCircleFourier

end Witnesses

end MeasureTheory
