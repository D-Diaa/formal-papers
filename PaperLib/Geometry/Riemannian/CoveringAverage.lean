/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.BishopGromov

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# Integral Averages on Riemannian Coverings

Smooth Riemannian Galois (normal) coverings, Borel measure-preserving lifting sections on geodesic
balls, finite deck-group tilings of lifted balls, and two-sided Kapovitch–Wilking comparison bounds
for integral averages of nonnegative measurable functions under a lower Ricci curvature bound. All
results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Manifold.coveringAverageLowerConst`,
  `PaperLib.Manifold.coveringAverageUpperRadiusConst`,
  `PaperLib.Manifold.coveringAverageUpperConst`: explicit positive comparison constants.
- `PaperLib.Manifold.IsRiemannianGaloisCovering`: smooth surjective covering local Riemannian
  isometry with fiber-transitive deck isometries.
- `PaperLib.Manifold.coveringDeckActiveSet`, `PaperLib.Manifold.coveringDeckTileUnion`: active
  deck isometries and the resulting tiled union around a lifted ball.

## Main results

- `PaperLib.Manifold.exists_universalCover_isRiemannianGaloisCovering`: universal Riemannian Galois
  covering of a complete connected boundaryless manifold.
- `PaperLib.Manifold.exists_measurable_section_ball_of_isRiemannianGaloisCovering`,
  `PaperLib.Manifold.riemannianVolume_ball_le_covering`,
  `PaperLib.Manifold.riemannianVolume_real_ball_le_covering`: Borel lifting section and ball volume
  comparison.
- `PaperLib.Manifold.setLAverage_coveringDeckTileUnion_eq`,
  `PaperLib.Manifold.setAverage_coveringDeckTileUnion_eq`: finite deck tiling preserving averages.
- `PaperLib.Manifold.setLAverage_ball_covering_ge`, `PaperLib.Manifold.setAverage_ball_covering_ge`,
  `PaperLib.Manifold.setAverage_ball_one_covering_ge`: Kapovitch–Wilking lower bound.
- `PaperLib.Manifold.exists_setLAverage_ball_covering_le`,
  `PaperLib.Manifold.exists_setAverage_ball_covering_le`,
  `PaperLib.Manifold.exists_setAverage_ball_one_covering_le`: Kapovitch–Wilking upper bound.

## References

- J. Milnor, *A note on curvature and fundamental group*, J. Differential Geometry **2** (1968),
  1–7, doi:10.4310/jdg/1214501132.
- R. Brooks, *The fundamental group and the spectrum of the Laplacian*, Comment. Math. Helv. **56**
  (1981), 581–598, doi:10.1007/bf02566228.
- I. Chavel, *Eigenvalues in Riemannian Geometry*, Pure and Applied Mathematics **115**, Academic
  Press, 1984, doi:10.1016/s0079-8169(08)x6051-9.
- P. Petersen, *Riemannian Geometry*, Graduate Texts in Mathematics **171**, Springer, 1998,
  doi:10.1007/978-1-4757-6434-5.
- T. Sakai, *Riemannian Geometry*, Translations of Mathematical Monographs **149**, American
  Mathematical Society, 1996, doi:10.1090/mmono/149.
- V. Kapovitch and B. Wilking, *Structure of fundamental groups of manifolds with Ricci curvature
  bounded below*, Lemma 1.6, arXiv:1105.5955.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib.Manifold
universe u

private theorem lintegral_eq_measure_mul_setLAverage {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : μ s < ⊤) (f : α → ℝ≥0∞) :
    (∫⁻ x in s, f x ∂μ) = μ s * ⨍⁻ x in s, f x ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  symm; simpa only [Measure.restrict_apply_univ] using measure_mul_laverage (μ.restrict s) f

private theorem setLIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (A : ι → Set α) (f : α → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ s, A i, f x ∂μ) ≤ ∑ i ∈ s, ∫⁻ x in A i, f x ∂μ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
                         exact (lintegral_union_le f _ _).trans (add_le_add le_rfl ih)

private theorem setAverage_eq_toReal_setLAverage {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {F : α → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF_int : IntegrableOn F s μ) :
    ⨍ x in s, F x ∂μ = (⨍⁻ x in s, ENNReal.ofReal (F x) ∂μ).toReal := by
  rw [setAverage_eq, setLAverage_eq, ENNReal.toReal_div, measureReal_def, smul_eq_mul,
    div_eq_inv_mul,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hF_int.aestronglyMeasurable]

private theorem setLAverage_ofReal_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg : IntegrableOn g s μ) :
    (⨍⁻ x in s, ENNReal.ofReal (g x) ∂μ) ≠ ⊤ := (setLAverage_lt_top ((lintegral_mono fun x ↦ by
  simp [← ofReal_norm, Real.norm_of_nonneg (hg0 x)]).trans_lt hg.2).ne).ne

/-- Explicit positive unit-scale lower comparison constant `c(n, K) := V_K(1) / V_K(3)`. -/
@[expose] def coveringAverageLowerConst (n : ℕ) (K : ℝ) : ℝ :=
  modelBallVolume n K 1 / modelBallVolume n K 3

/-- Definitional unfolding of `coveringAverageLowerConst`. -/
theorem coveringAverageLowerConst_def (n : ℕ) (K : ℝ) :
    coveringAverageLowerConst n K = modelBallVolume n K 1 / modelBallVolume n K 3 := rfl

/-- Positivity of `coveringAverageLowerConst n K` for `1 ≤ n`. -/
theorem coveringAverageLowerConst_pos {n : ℕ} (hn : 1 ≤ n) (K : ℝ) :
    0 < coveringAverageLowerConst n K :=
  div_pos (modelBallVolume_pos hn zero_lt_one) (modelBallVolume_pos hn (by norm_num))

/-- Explicit positive scale-`r` upper comparison constant
`C(n, K, r) := (V_K(9r) / V_K(3r)) * (V_K(4r) / V_K(3r)) * (V_K(r) / V_K(r / 5))`. -/
@[expose] def coveringAverageUpperRadiusConst (n : ℕ) (K r : ℝ) : ℝ :=
  modelBallVolume n K (9 * r) / modelBallVolume n K (3 * r) *
    (modelBallVolume n K (4 * r) / modelBallVolume n K (3 * r)) *
    (modelBallVolume n K r / modelBallVolume n K (r / 5))

/-- Definitional unfolding of `coveringAverageUpperRadiusConst`. -/
theorem coveringAverageUpperRadiusConst_def (n : ℕ) (K r : ℝ) :
    coveringAverageUpperRadiusConst n K r =
      modelBallVolume n K (9 * r) / modelBallVolume n K (3 * r) *
        (modelBallVolume n K (4 * r) / modelBallVolume n K (3 * r)) *
        (modelBallVolume n K r / modelBallVolume n K (r / 5)) := rfl

/-- Positivity of `coveringAverageUpperRadiusConst n K r` for `1 ≤ n` and `0 < r`. -/
theorem coveringAverageUpperRadiusConst_pos {n : ℕ} (hn : 1 ≤ n) (K : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < coveringAverageUpperRadiusConst n K r := mul_pos (mul_pos
  (div_pos (modelBallVolume_pos hn (by positivity)) (modelBallVolume_pos hn (by positivity)))
  (div_pos (modelBallVolume_pos hn (by positivity)) (modelBallVolume_pos hn (by positivity))))
  (div_pos (modelBallVolume_pos hn hr) (modelBallVolume_pos hn (by positivity)))

/-- Explicit positive unit-scale upper comparison constant `C(n, K) := C(n, K, 1)`. -/
@[expose] def coveringAverageUpperConst (n : ℕ) (K : ℝ) : ℝ :=
  coveringAverageUpperRadiusConst n K 1

/-- Definitional unfolding of `coveringAverageUpperConst`. -/
theorem coveringAverageUpperConst_def (n : ℕ) (K : ℝ) :
    coveringAverageUpperConst n K = coveringAverageUpperRadiusConst n K 1 := rfl

/-- Positivity of `coveringAverageUpperConst n K` for `1 ≤ n`. -/
theorem coveringAverageUpperConst_pos {n : ℕ} (hn : 1 ≤ n) (K : ℝ) :
    0 < coveringAverageUpperConst n K := coveringAverageUpperRadiusConst_pos hn K zero_lt_one

/-! ### 1. Riemannian Galois coverings, metric contraction, and Ricci pullback -/

section CoveringManifolds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
section GaloisCoveringBasic
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
section Topological
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

variable (I J) in
/-- Smooth surjective covering local Riemannian isometry with fiber-transitive deck isometries. -/
@[expose] def IsRiemannianGaloisCovering (proj : M' → M) : Prop :=
  IsLocalRiemannianIsometry I J proj ∧ IsCoveringMap proj ∧ Surjective proj ∧
    ∀ ⦃y₁ y₂ : M'⦄, proj y₁ = proj y₂ →
      ∃ Φ : RiemannianIsometry I I M' M', proj ∘ Φ = proj ∧ Φ y₁ = y₂

/-- Definitional unfolding of `IsRiemannianGaloisCovering`. -/
theorem isRiemannianGaloisCovering_def (proj : M' → M) : IsRiemannianGaloisCovering I J proj =
    (IsLocalRiemannianIsometry I J proj ∧ IsCoveringMap proj ∧ Surjective proj ∧
      ∀ ⦃y₁ y₂ : M'⦄, proj y₁ = proj y₂ →
        ∃ Φ : RiemannianIsometry I I M' M', proj ∘ Φ = proj ∧ Φ y₁ = y₂) := rfl

/-- Characterization of `IsRiemannianGaloisCovering`. -/
@[grind =]
theorem isRiemannianGaloisCovering_iff {proj : M' → M} : IsRiemannianGaloisCovering I J proj ↔
    IsLocalRiemannianIsometry I J proj ∧ IsCoveringMap proj ∧ Surjective proj ∧
      ∀ ⦃y₁ y₂ : M'⦄, proj y₁ = proj y₂ →
        ∃ Φ : RiemannianIsometry I I M' M', proj ∘ Φ = proj ∧ Φ y₁ = y₂ := Iff.rfl

namespace IsRiemannianGaloisCovering
variable {proj : M' → M}

/-- A Riemannian Galois covering is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry (h : IsRiemannianGaloisCovering I J proj) :
    IsLocalRiemannianIsometry I J proj := h.1

/-- A Riemannian Galois covering is a topological covering map. -/
theorem isCoveringMap (h : IsRiemannianGaloisCovering I J proj) : IsCoveringMap proj := h.2.1

/-- A Riemannian Galois covering is surjective. -/
theorem surjective (h : IsRiemannianGaloisCovering I J proj) : Surjective proj := h.2.2.1

/-- Any two points in the same fiber of a Riemannian Galois covering are related by a deck
isometry. -/
theorem exists_deck_isometry (h : IsRiemannianGaloisCovering I J proj) {y₁ y₂ : M'}
    (hy : proj y₁ = proj y₂) : ∃ Φ : RiemannianIsometry I I M' M', proj ∘ Φ = proj ∧ Φ y₁ = y₂ :=
  h.2.2.2 hy
end IsRiemannianGaloisCovering

private theorem norm_mfderiv_of_isLocalRiemannianIsometry {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (y : M') (v : TangentSpace I y) :
    ‖mfderiv I J proj y v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (hloc.inner_mfderiv y v v)

private theorem pathELength_comp_of_isLocalRiemannianIsometry {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) {γ : ℝ → M'} {a b : ℝ} (hγ : CMDiff[Icc a b] 1 γ) :
    pathELength J (proj ∘ γ) a b = pathELength I γ a b := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hγt : MDiffAt γ t := ((hγ t (Ioo_subset_Icc_self ht)).contMDiffAt
    (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  have hder := mfderiv_comp_apply t (hloc.mdifferentiableAt (γ t)) hγt (1 : ℝ)
  change ‖mfderiv 𝓘(ℝ, ℝ) J (proj ∘ γ) t (1 : ℝ)‖ₑ = ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ
  rw [hder, ← ofReal_norm, norm_mfderiv_of_isLocalRiemannianIsometry hloc, ofReal_norm]

private theorem riemannianEDist_map_le_of_isLocalRiemannianIsometry {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (y₁ y₂ : M') :
    riemannianEDist J (proj y₁) (proj y₂) ≤ riemannianEDist I y₁ y₂ := by
  refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
  have hγ' : CMDiff[Icc 0 1] 1 (proj ∘ γ) := (hloc.contMDiff.of_le (by simp)).comp_contMDiffOn hγ
  have h := riemannianEDist_le_pathELength (x := proj y₁) (y := proj y₂) hγ'
    (by simp [h0]) (by simp [h1]) zero_le_one
  rwa [pathELength_comp_of_isLocalRiemannianIsometry hloc hγ] at h
end Topological

variable (I) in
/-- The identity map on any Riemannian manifold is a Riemannian Galois covering. -/
theorem isRiemannianGaloisCovering_id (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsRiemannianGaloisCovering I I (id : M → M) :=
  ⟨IsLocalRiemannianIsometry.id I M, IsCoveringMap.id, surjective_id,
    fun _ _ h ↦ ⟨RiemannianIsometry.refl I M, by ext; simp, by simpa using h⟩⟩

section PseudoEMetric
variable {M' : Type*} [PseudoEMetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [IsRiemannianManifold I M']
  {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H' M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]
private theorem lipschitzWith_one_of_isLocalRiemannianIsometry {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) : LipschitzWith 1 proj := fun y₁ y₂ ↦ by
  rw [ENNReal.coe_one, one_mul, IsRiemannianManifold.out (I := J),
    IsRiemannianManifold.out (I := I)]
  exact riemannianEDist_map_le_of_isLocalRiemannianIsometry hloc y₁ y₂

/-- A Riemannian Galois covering is `1`-Lipschitz in the extended metric sense. -/
theorem IsRiemannianGaloisCovering.lipschitzWith_one {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) : LipschitzWith 1 proj :=
  lipschitzWith_one_of_isLocalRiemannianIsometry hproj.isLocalRiemannianIsometry
end PseudoEMetric

/-- A Riemannian Galois covering is distance-nonincreasing. -/
theorem IsRiemannianGaloisCovering.dist_map_le {M' : Type*} [PseudoMetricSpace M']
    [ChartedSpace H M'] [RiemannianBundle (fun y : M' ↦ TangentSpace I y)]
    [IsRiemannianManifold I M'] {M : Type*} [PseudoMetricSpace M] [ChartedSpace H' M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) (y₁ y₂ : M') :
    dist (proj y₁) (proj y₂) ≤ dist y₁ y₂ := by
  simpa using hproj.lipschitzWith_one.dist_le_mul y₁ y₂

/-- Pullback of a quadratic Ricci curvature lower bound along a Riemannian Galois covering. -/
theorem IsRiemannianGaloisCovering.ricciTensor_ge [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [T2Space M'] [IsManifold I ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M] [IsManifold J ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
    [IsContMDiffRiemannianBundle J ∞ F (fun x : M ↦ TangentSpace J x)]
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {c : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      c * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w) (y : M') (v : TangentSpace I y) :
    c * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M').ricciTensor y v v := by
  have hloc := hproj.isLocalRiemannianIsometry
  rw [← hloc.ricciTensor_mfderiv y v v, ← norm_mfderiv_of_isLocalRiemannianIsometry hloc y v]
  exact hRic (proj y) (mfderiv I J proj y v)
end GaloisCoveringBasic

/-! ### 2. Geodesic lifting, completeness transfer, and the universal Riemannian Galois covering -/

section GeodesicLiftingAndUniversalCover
variable [FiniteDimensional ℝ E] [I.Boundaryless] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}

section SmoothLocal
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]

private theorem exists_smooth_curve_lift_of_isCoveringMap {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (y₀ : M') (hy₀ : proj y₀ = γ 0) :
    ∃ σ : ℝ → M', ContMDiff 𝓘(ℝ, ℝ) I ∞ σ ∧ σ 0 = y₀ ∧ proj ∘ σ = γ := by
  have hp_loc : IsLocalDiffeomorph I J ∞ proj := isLocalDiffeomorph_of_mfderiv_eq
    hloc.contMDiff (WithTop.coe_le_coe.mpr le_top) hloc.isInvertible_mfderiv
  obtain ⟨σ_map, ⟨hσ0, hσ_proj⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts ⟨γ, hγ.continuous⟩ (0 : ℝ) y₀ hy₀
  refine ⟨σ_map, fun t ↦ (hσ_proj ▸ hγ.contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (proj ∘ σ_map) t)
    |>.of_comp_isLocalDiffeomorph (hp_loc (σ_map t))
    σ_map.continuous.continuousAt.continuousWithinAt, hσ0, hσ_proj⟩

private theorem isRiemannianGaloisCovering_of_isRegular {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    (hreg : Deck.IsRegular proj) : IsRiemannianGaloisCovering I J proj := by
  have hp_loc : IsLocalDiffeomorph I J ∞ proj := isLocalDiffeomorph_of_mfderiv_eq
    hloc.contMDiff (WithTop.coe_le_coe.mpr le_top) hloc.isInvertible_mfderiv
  have hsmooth : ∀ ψ : deck proj, ContMDiff I I ∞ (ψ.1 : M' → M') := fun ψ y ↦
    (show ContMDiffAt I J ∞ (proj ∘ ψ.1) y by rw [deck.comp_eq ψ]; exact hloc.contMDiff.contMDiffAt)
      |>.of_comp_isLocalDiffeomorph (hp_loc (ψ.1 y)) ψ.1.continuous.continuousAt.continuousWithinAt
  refine ⟨hloc, hcov, hreg.1, fun y₁ y₂ hy ↦ ?_⟩; obtain ⟨φ, hφ⟩ := hreg.exists_apply_eq hy
  refine ⟨{ toDiffeomorph := ⟨φ.1.toEquiv, hsmooth φ, hsmooth φ⁻¹⟩, inner_mfderiv' := ?_ },
    deck.comp_eq φ, hφ⟩; intro y v w
  have hdiff : MDifferentiableAt I I (φ.1 : M' → M') y := (hsmooth φ).mdifferentiableAt (by simp)
  have haux : ∀ (f : M' → M), f = proj →
      inner ℝ (mfderiv I J f y v) (mfderiv I J f y w) = inner ℝ v w := fun f hf ↦ by
    subst hf; exact hloc.inner_mfderiv y v w
  change inner ℝ (mfderiv I I (φ.1 : M' → M') y v) (mfderiv I I (φ.1 : M' → M') y w) = inner ℝ v w
  rw [← hloc.inner_mfderiv (φ.1 y), ← mfderiv_comp_apply y (hloc.mdifferentiableAt (φ.1 y)) hdiff v,
    ← mfderiv_comp_apply y (hloc.mdifferentiableAt (φ.1 y)) hdiff w]
  exact haux (proj ∘ φ.1) (deck.comp_eq φ)
end SmoothLocal

section CompleteBase
variable [FiniteDimensional ℝ F] [J.Boundaryless] {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M'] [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [IsRiemannianManifold I M']
  {M : Type*} [MetricSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompleteSpace M]

/-- Completeness transfers upward along any smooth covering local Riemannian isometry. -/
theorem completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y)]
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj) :
    CompleteSpace M' := by
  rcases isEmpty_or_nonempty M' with hM' | ⟨⟨y₀⟩⟩; · infer_instance
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞) (F := F)
    (V := fun x : M ↦ TangentSpace J x)
  rw [completeSpace_iff_isGeodesicallyCompleteAt (I := I) y₀,
    isGeodesicallyCompleteAt_iff_forall_one_mem_geodesicInterval]
  intro v; let p : M := proj y₀; let w : TangentSpace J p := mfderiv I J proj y₀ v
  have hinterval : geodesicInterval J M p w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := J) p,
      preimage_univ]
  have hγM : IsGeodesicCurveOnFrom J (maximalGeodesic J M p w) univ p w :=
    hinterval ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := J) (M := M) p w
  obtain ⟨σ, hσ_smooth, hσ0, hσ_proj⟩ := exists_smooth_curve_lift_of_isCoveringMap hloc hcov
    (contMDiffOn_univ.mp hγM.isGeodesicCurveOn.contMDiffOn_infty) y₀ (by rw [maximalGeodesic_zero])
  have hσ_geo : IsGeodesicCurveOn I σ (Ioo (-1) 2) :=
    (hloc.isGeodesicCurveOn_comp_iff (hσ_smooth.contMDiffOn.of_le (by simp))).mp
      (hσ_proj.symm ▸ hγM.isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn (subset_univ _))
  have hσ_from : IsGeodesicCurveOnFrom I σ (Ioo (-1) 2) y₀ v := by
    refine ⟨hσ_geo, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)]
    have htm := tangentMap_curveVelocityLiftWithin (I := I) (J := J) (u := univ)
      (hloc.mdifferentiableAt (σ 0)) (hσ_smooth.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
    rw [hσ_proj, curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_univ, hγM.initial_eq] at htm
    have htm_v : tangentMap I J proj (TotalSpace.mk' E y₀ v) = TotalSpace.mk' F p w :=
      TotalSpace.ext rfl (heq_of_eq tangentMap_snd)
    have hgen : ∀ (y : M') (_hy : y = y₀) (u : TangentSpace I y),
        tangentMap I J proj (TotalSpace.mk' E y u) = tangentMap I J proj (TotalSpace.mk' E y₀ v) →
        TotalSpace.mk' E y u = TotalSpace.mk' E y₀ v := fun y hy u hu ↦ by
      subst hy
      have hz' : mfderiv I J proj y u = mfderiv I J proj y v := by simpa [tangentMap] using hu
      rw [(hloc.isInvertible_mfderiv y).injective hz']
    exact hgen (σ 0) hσ0 (curveVelocity I σ 0) (htm.trans htm_v.symm)
  exact hσ_from.subset_geodesicInterval ⟨by norm_num, by norm_num⟩

/-- **Minimizing geodesic lifting**: every `x : M` lifts to `y : M'` with `dist q y = dist p x`. -/
theorem exists_eq_and_dist_eq_of_isCoveringMap_of_isLocalRiemannianIsometry
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {q : M'} {p : M} (hp : proj q = p) (x : M) : ∃ y : M', proj y = x ∧ dist q y = dist p x := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞) (F := F)
    (V := fun x : M ↦ TangentSpace J x)
  have hexp : expDomain J M p = univ := expDomain_eq_univ_of_completeSpace (I := J) p
  obtain ⟨w, hwx, hwnorm⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x
  have hinterval : geodesicInterval J M p w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp, preimage_univ]
  have hγM : IsGeodesicCurveOnFrom J (maximalGeodesic J M p w) univ p w :=
    hinterval ▸ isGeodesicCurveOnFrom_maximalGeodesic (I := J) (M := M) p w
  obtain ⟨σ, hσ_smooth, hσ0, hσ_proj⟩ := exists_smooth_curve_lift_of_isCoveringMap hloc hcov
    (contMDiffOn_univ.mp hγM.isGeodesicCurveOn.contMDiffOn_infty) q
    (hp.trans (maximalGeodesic_zero p w).symm)
  have h1 : proj (σ 1) = x := by
    simpa only [Function.comp_apply, ← riemannianExp_def, hwx] using congrFun hσ_proj 1
  have hlip := (lipschitzWith_one_of_isLocalRiemannianIsometry hloc).dist_le_mul q (σ 1)
  refine ⟨σ 1, h1, le_antisymm ?_ (by simpa [← hp, h1] using hlip)⟩
  have hlen_le := TauCeti.IsRiemannianManifold.edist_le_pathELength
    (hσ_smooth.contMDiffOn.of_le (by simp)) (zero_le_one : (0 : ℝ) ≤ 1)
  have hlen_eq : pathELength I σ 0 1 = ENNReal.ofReal (dist p x) := by
    rw [← pathELength_comp_of_isLocalRiemannianIsometry hloc
      (hσ_smooth.contMDiffOn.of_le (by simp)), hσ_proj,
      pathELength_maximalGeodesic (hinterval ▸ mem_univ 0) (hinterval ▸ mem_univ 1)]
    simp only [sub_zero, ← ofReal_norm, hwnorm, ENNReal.ofReal_one, mul_one]
  rw [hσ0, hlen_eq, edist_dist] at hlen_le
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hlen_le

private theorem exists_mem_ball_and_map_eq_of_isCoveringMap
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {q : M'} {p : M} (hp : proj q = p) {r : ℝ} {x : M} (hx : x ∈ ball p r) :
    ∃ y ∈ ball q r, proj y = x := by
  obtain ⟨y, hyx, hdist⟩ :=
    exists_eq_and_dist_eq_of_isCoveringMap_of_isLocalRiemannianIsometry hloc hcov hp x
  exact ⟨y, by rw [mem_ball, dist_comm, hdist, dist_comm]; exact mem_ball.mp hx, hyx⟩

/-- **Geodesic ball lifting**: every `x ∈ B_r(p)` lifts to some `y ∈ B_r(q)` with `proj y = x`. -/
theorem IsRiemannianGaloisCovering.exists_mem_ball_and_map_eq
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {r : ℝ} {x : M} (hx : x ∈ ball p r) : ∃ y ∈ ball q r, proj y = x :=
  exists_mem_ball_and_map_eq_of_isCoveringMap hproj.isLocalRiemannianIsometry hproj.isCoveringMap
    hp hx

/-- The image of a ball `ball q r` under a Riemannian Galois covering is `ball (proj q) r`. -/
theorem IsRiemannianGaloisCovering.image_ball {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) (q : M') (r : ℝ) :
    proj '' ball q r = ball (proj q) r := Subset.antisymm
  (by rintro _ ⟨y, hy, rfl⟩; exact mem_ball.mpr ((hproj.dist_map_le y q).trans_lt (mem_ball.mp hy)))
  fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hproj.exists_mem_ball_and_map_eq rfl hx; exact mem_image_of_mem proj hy
end CompleteBase

/-- **Universal Riemannian Galois covering**: every complete, connected, boundaryless smooth
Riemannian manifold admits a complete, simply connected Riemannian Galois covering. -/
theorem exists_universalCover_isRiemannianGaloisCovering
    {M : Type u} [MetricSpace M] [ChartedSpace H M] [ConnectedSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [CompleteSpace M] (p : M) :
    ∃ (M' : Type u) (_ : MetricSpace M') (_ : CompleteSpace M') (_ : ChartedSpace H M')
      (_ : ConnectedSpace M') (_ : SimplyConnectedSpace M') (_ : IsManifold I ∞ M')
      (_ : RiemannianBundle (fun y : M' ↦ TangentSpace I y))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y))
      (_ : IsRiemannianManifold I M') (_ : MeasurableSpace M') (_ : BorelSpace M')
      (_ : LindelofSpace M') (_ : IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y))
      (q : M') (proj : M' → M), proj q = p ∧ IsRiemannianGaloisCovering I I proj := by
  let _ := I.locallyPathConnectedSpace_of_chartedSpace M
  let _ := I.pathConnectedSpace M; let _ := I.semilocallySimplyConnectedSpace M
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hproj_smooth : ContMDiff I I ((⊤ : ℕ∞) + 1) (UniversalCover.proj : UniversalCover p → M) :=
    UniversalCover.contMDiff_proj (I := I) (n := (⊤ : ℕ∞) + 1) p
  have hproj_inv : ∀ y : UniversalCover p,
      (mfderiv I I (UniversalCover.proj : UniversalCover p → M) y).IsInvertible := fun y ↦
    (UniversalCover.isLocalDiffeomorph_proj (I := I) (n := (⊤ : ℕ∞ω)) p).isInvertible_mfderiv
      (by simp) y
  let gU := gM.pullback (UniversalCover.proj (x₀ := p)) hproj_smooth fun y ↦ (hproj_inv y).injective
  let _ : RiemannianBundle (fun y : UniversalCover p ↦ TangentSpace I y) := ⟨gU.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : UniversalCover p ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle gU
  let _ : IsContinuousRiemannianBundle E (fun y : UniversalCover p ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : T2Space (UniversalCover p) := (UniversalCover.isCoveringMap p).t2Space
  let _ := I.locallyCompactSpace; let _ := ChartedSpace.locallyCompactSpace H (UniversalCover p)
  let _ : ConnectedSpace (UniversalCover p) := PathConnectedSpace.connectedSpace
  let _ : MetricSpace (UniversalCover p) :=
    TauCeti.MetricSpace.ofRiemannianMetric I (UniversalCover p)
  have hloc : IsLocalRiemannianIsometry I I (UniversalCover.proj : UniversalCover p → M) :=
    ⟨hproj_smooth.of_le le_self_add, hproj_inv, fun y v w ↦ by
      change inner ℝ (mfderiv I I UniversalCover.proj y v)
          (mfderiv I I UniversalCover.proj y w) = gU.inner y v w
      dsimp only [gU]
      rw [gM.pullback_inner, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl⟩
  have hcov := UniversalCover.isCoveringMap p
  let _ := completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry hloc hcov
  let _ : ProperSpace (UniversalCover p) := properSpace_of_completeSpace I
  let _ : MeasurableSpace (UniversalCover p) := borel (UniversalCover p)
  let _ : BorelSpace (UniversalCover p) := ⟨rfl⟩
  exact ⟨UniversalCover p, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, UniversalCover.basepointLift p,
    UniversalCover.proj, UniversalCover.proj_basepointLift p,
    isRiemannianGaloisCovering_of_isRegular hloc hcov (UniversalCover.isRegular_proj p)⟩
end GeodesicLiftingAndUniversalCover

/-! ### 3. Borel measure-preserving lifting sections on balls and volume monotonicity -/

section MeasurableBallSection
variable [FiniteDimensional ℝ E] [I.Boundaryless] {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M'] [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [IsRiemannianManifold I M']
  [MeasurableSpace M'] [BorelSpace M'] [LindelofSpace M']
  [IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace J x)]

private theorem exists_measurable_section_ball_of_isCoveringMap
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {q : M'} {p : M} (hp : proj q = p) (r : ℝ) :
    ∃ j : M → M', Measurable j ∧ MeasurableSet (j '' ball p r) ∧ (∀ x ∈ ball p r, proj (j x) = x) ∧
      (∀ x ∈ ball p r, j x ∈ ball q r) ∧
      MeasurePreserving j ((riemannianVolume J M).restrict (ball p r))
        ((riemannianVolume I M').restrict (j '' ball p r)) := by
  by_cases hr : r ≤ 0
  · have hbp : ball p r = ∅ := ball_eq_empty.mpr hr
    exact ⟨fun _ ↦ q, measurable_const, by simp [hbp], by simp [hbp], by simp [hbp],
      ⟨measurable_const, by simp [hbp]⟩⟩
  push Not at hr; let B := ball p r
  choose y hy_ball hy_proj using fun x : B ↦
    exists_mem_ball_and_map_eq_of_isCoveringMap hloc hcov hp x.2
  choose φ hφ_src hφ_eq using fun x : B ↦ hcov.isLocalHomeomorph (y x)
  let W : B → Set M' := fun x ↦
    (φ x).source ∩ ball q r ∩ (chartAt H (y x)).source ∩ proj ⁻¹' (chartAt H' x.1).source
  have hW_open : ∀ x : B, IsOpen (W x) := fun x ↦
    (((φ x).open_source.inter isOpen_ball).inter (chartAt H (y x)).open_source).inter
      ((chartAt H' x.1).open_source.preimage hcov.continuous)
  have hyW : ∀ x : B, y x ∈ W x := fun x ↦ ⟨⟨⟨hφ_src x, hy_ball x⟩, mem_chart_source H (y x)⟩,
    by rw [mem_preimage, hy_proj x]; exact mem_chart_source H' x.1⟩
  have hW_src : ∀ x : B, W x ⊆ (φ x).source := fun _ _ hz ↦ hz.1.1.1
  let U : B → Set M := fun x ↦ ((φ x) '' W x) ∩ B
  have hU_open : ∀ x : B, IsOpen (U x) := fun x ↦
    ((φ x).isOpen_image_of_subset_source (hW_open x) (hW_src x)).inter isOpen_ball
  have hxU : ∀ x : B, x.1 ∈ U x := fun x ↦ ⟨⟨y x, hyW x, by rw [← hφ_eq x, hy_proj x]⟩, x.2⟩
  have hU_tgt : ∀ x : B, U x ⊆ (φ x).target := by
    rintro x _ ⟨⟨w, hw, rfl⟩, -⟩; exact (φ x).map_source (hW_src x hw)
  have hsymm_W : ∀ (x : B) {z : M}, z ∈ U x → (φ x).symm z ∈ W x := by
    rintro x z ⟨⟨w, hw, rfl⟩, -⟩; rwa [(φ x).left_inv (hW_src x hw)]
  have hsymm_proj : ∀ (x : B) {z : M}, z ∈ U x → proj ((φ x).symm z) = z := fun x z hz ↦ by
    rw [hφ_eq x, (φ x).right_inv (hU_tgt x hz)]
  obtain ⟨t_sub, ht_cnt, hsub_cov⟩ := LindelofSpace.elim_nhds_subcover
    (fun x : B ↦ Subtype.val ⁻¹' U x)
    (fun x ↦ ((hU_open x).preimage continuous_subtype_val).mem_nhds (hxU x))
  rcases mem_iUnion₂.mp (hsub_cov.symm ▸ mem_univ (⟨p, mem_ball_self hr⟩ : B)) with ⟨x₀, hx₀, -⟩
  obtain ⟨c, hc_range⟩ := ht_cnt.exists_eq_range ⟨x₀, hx₀⟩; let V : ℕ → Set M := fun k ↦ U (c k)
  have hV_union : (⋃ k : ℕ, V k) = B := Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_right)
    fun z hz ↦ by
      rcases mem_iUnion₂.mp (hsub_cov.symm ▸ mem_univ (⟨z, hz⟩ : B)) with ⟨x, hxt, hzx⟩
      rcases hc_range ▸ hxt with ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, hzx⟩
  let D : ℕ → Set M := disjointed V
  have hD_meas : ∀ k, MeasurableSet (D k) :=
    MeasurableSet.disjointed fun k ↦ (hU_open (c k)).measurableSet
  have hD_sub : ∀ k, D k ⊆ V k := disjointed_subset V; have hD_disj := disjoint_disjointed V
  have hD_union : (⋃ k, D k) = B := iUnion_disjointed.trans hV_union; classical
  let s : ℕ → M → M' := fun k ↦ (V k).piecewise (φ (c k)).symm (fun _ ↦ q)
  have hs_meas : ∀ k, Measurable (s k) := fun k ↦
    ((φ (c k)).continuousOn_invFun.mono (hU_tgt (c k))).measurable_piecewise
      continuousOn_const (hU_open (c k)).measurableSet
  let j : M → M' := fun z ↦ if hz : ∃ k, z ∈ V k then s (Nat.find hz) z else q
  have hj_on_D : ∀ {k z}, z ∈ D k → j z = (φ (c k)).symm z := fun {k z} hzD ↦ by
    dsimp only [D] at hzD; rw [disjointed_eq_inter_compl] at hzD; rcases hzD with ⟨hzV, hzlt⟩
    have hz : ∃ i, z ∈ V i := ⟨k, hzV⟩
    have hfind : Nat.find hz = k := le_antisymm (Nat.find_min' hz hzV)
      (not_lt.mp fun hlt ↦ (mem_iInter₂.mp hzlt _ hlt) (Nat.find_spec hz))
    simp only [j, hz, ↓reduceDIte, hfind]; exact piecewise_eq_of_mem _ _ _ hzV
  have hj_out : ∀ {z}, z ∉ B → j z = q := fun {z} hzB ↦ by
    simp [j, show ¬ ∃ k, z ∈ V k from fun ⟨k, hk⟩ ↦ hzB (hV_union ▸ mem_iUnion.mpr ⟨k, hk⟩)]
  have hj_meas : Measurable j := fun S hS ↦ by
    have hpre : j ⁻¹' S = (Bᶜ ∩ (fun _ : M ↦ q) ⁻¹' S) ∪ ⋃ k, (D k ∩ s k ⁻¹' S) := by
      ext z; by_cases hzB : z ∈ B
      · obtain ⟨k, hzk⟩ := mem_iUnion.mp (hD_union.symm ▸ hzB)
        have hjz : j z = s k z :=
          (hj_on_D hzk).trans (piecewise_eq_of_mem _ _ _ (hD_sub k hzk)).symm
        refine ⟨fun hzS ↦ Or.inr (mem_iUnion.mpr ⟨k, hzk, by simpa [hjz] using hzS⟩), ?_⟩
        rintro (⟨hzBc, -⟩ | hzU); · exact (hzBc hzB).elim
        rcases mem_iUnion.mp hzU with ⟨i, hzi, hsi⟩
        obtain rfl : i = k := hD_disj.eq (not_disjoint_iff.mpr ⟨z, hzi, hzk⟩)
        simpa [hjz] using hsi
      · have hzD : ∀ k, z ∉ D k := fun k hzk ↦ hzB (hD_union ▸ mem_iUnion.mpr ⟨k, hzk⟩)
        simp [hzB, hj_out hzB, hzD]
    rw [hpre]; exact (isOpen_ball.measurableSet.compl.inter (measurable_const hS)).union
      (MeasurableSet.iUnion fun k ↦ (hD_meas k).inter (hs_meas k hS))
  have hj_proj : ∀ x ∈ B, proj (j x) = x := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hD_union.symm ▸ hx)
    rw [hj_on_D hxk]; exact hsymm_proj (c k) (hD_sub k hxk)
  have hj_ball : ∀ x ∈ B, j x ∈ ball q r := fun x hx ↦ by
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hD_union.symm ▸ hx)
    rw [hj_on_D hxk]; exact (hsymm_W (c k) (hD_sub k hxk)).1.1.2
  have hj_inj : InjOn j B := fun x₁ h₁ x₂ h₂ h ↦ by rw [← hj_proj x₁ h₁, ← hj_proj x₂ h₂, h]
  have hj_vol : ∀ {A : Set M}, MeasurableSet A → A ⊆ B → MeasurableSet (j '' A) ∧
      riemannianVolume I M' (j '' A) = riemannianVolume J M A := fun {A} hA hAB ↦ by
    have hA_decomp : A = ⋃ k, (A ∩ D k) := by rw [← inter_iUnion, hD_union, inter_eq_left.mpr hAB]
    have himg_piece : ∀ k, j '' (A ∩ D k) = (φ (c k)).source ∩ proj ⁻¹' (A ∩ D k) := fun k ↦ by
      have hsub_tgt : A ∩ D k ⊆ (φ (c k)).target :=
        (inter_subset_right.trans (hD_sub k)).trans (hU_tgt (c k))
      calc j '' (A ∩ D k) = (φ (c k)).symm '' (A ∩ D k) := image_congr fun _ hz ↦ hj_on_D hz.2
        _ = (φ (c k)).source ∩ (φ (c k)) ⁻¹' (A ∩ D k) :=
            (φ (c k)).symm_image_eq_source_inter_preimage hsub_tgt
        _ = (φ (c k)).source ∩ proj ⁻¹' (A ∩ D k) := by rw [← hφ_eq (c k)]
    have hmeas_piece : ∀ k, MeasurableSet (j '' (A ∩ D k)) := fun k ↦ by
      rw [himg_piece k]; exact (φ (c k)).open_source.measurableSet.inter
        ((hA.inter (hD_meas k)).preimage hcov.continuous.measurable)
    refine ⟨by rw [hA_decomp, image_iUnion]; exact MeasurableSet.iUnion hmeas_piece, ?_⟩
    have hdisj_A : Pairwise (Disjoint on fun k ↦ A ∩ D k) :=
      fun _ _ hk ↦ (hD_disj hk).mono inter_subset_right inter_subset_right
    have hdisj_img : Pairwise (Disjoint on fun k ↦ j '' (A ∩ D k)) := fun _ _ hk ↦
      disjoint_left.mpr fun _ ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
        (hdisj_A hk).le_bot ⟨hz₁, hj_inj (hAB hz₁.1) (hAB hz₂.1) (h₁.trans h₂.symm) ▸ hz₂⟩
    have hvol_piece : ∀ k, riemannianVolume I M' (j '' (A ∩ D k)) =
        riemannianVolume J M (A ∩ D k) := fun k ↦ by
      set Sk := j '' (A ∩ D k); have hSk_W : Sk ⊆ W (c k) := by
        rintro _ ⟨z, hz, rfl⟩; rw [hj_on_D hz.2]; exact hsymm_W (c k) (hD_sub k hz.2)
      have hπSk : proj '' Sk = A ∩ D k := Subset.antisymm
        (by rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [hj_proj x (hAB hx.1)])
        (fun z hz ↦ ⟨j z, mem_image_of_mem j hz, hj_proj z (hAB hz.1)⟩)
      have hSk_chart : Sk ⊆ (chartAt H (y (c k))).source := hSk_W.trans fun _ hw ↦ hw.1.2
      have hAD_chart : A ∩ D k ⊆ (chartAt H' (c k).1).source := by
        rw [← hπSk]; rintro _ ⟨w, hw, rfl⟩; exact (hSk_W hw).2
      have hinj_Sk : InjOn proj Sk := by
        rw [hφ_eq (c k)]; exact (φ (c k)).injOn.mono (hSk_W.trans (hW_src (c k)))
      rw [riemannianVolume_apply_of_subset hSk_chart, riemannianVolume_apply_of_subset hAD_chart,
        ← hπSk, chartRiemannianVolume_image_of_inner_mfderiv (hmeas_piece k) hinj_Sk hSk_chart
          (fun w hw ↦ (hSk_W hw).2) (fun w _ ↦ hloc.inner_mfderiv w)]
    conv_lhs => rw [hA_decomp, image_iUnion]
    conv_rhs => rw [hA_decomp]
    rw [measure_iUnion hdisj_img hmeas_piece, measure_iUnion hdisj_A fun k ↦ hA.inter (hD_meas k)]
    exact tsum_congr hvol_piece
  refine ⟨j, hj_meas, (hj_vol isOpen_ball.measurableSet Subset.rfl).1, hj_proj, hj_ball,
    hj_meas, ?_⟩
  ext S hS
  rw [Measure.map_apply hj_meas hS, Measure.restrict_apply (hj_meas hS), Measure.restrict_apply hS]
  have himg_eq : j '' (j ⁻¹' S ∩ B) = S ∩ j '' B := Subset.antisymm
    (by rintro _ ⟨z, ⟨hzS, hzB⟩, rfl⟩; exact ⟨hzS, mem_image_of_mem j hzB⟩)
    (by rintro _ ⟨hwS, z, hzB, rfl⟩; exact ⟨z, ⟨hwS, hzB⟩, rfl⟩)
  rw [← himg_eq]
  exact ((hj_vol ((hj_meas hS).inter isOpen_ball.measurableSet) inter_subset_right).2).symm

/-- **Borel measure-preserving lifting section on geodesic balls** into `B_r(q)`. -/
theorem exists_measurable_section_ball_of_isRiemannianGaloisCovering
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    (r : ℝ) : ∃ j : M → M', Measurable j ∧ MeasurableSet (j '' ball p r) ∧
      (∀ x ∈ ball p r, proj (j x) = x) ∧ (∀ x ∈ ball p r, j x ∈ ball q r) ∧
      MeasurePreserving j ((riemannianVolume J M).restrict (ball p r))
        ((riemannianVolume I M').restrict (j '' ball p r)) :=
  exists_measurable_section_ball_of_isCoveringMap hproj.isLocalRiemannianIsometry
    hproj.isCoveringMap hp r

/-- **Ball volume monotonicity under Riemannian coverings (`ℝ≥0∞` form)**. -/
theorem riemannianVolume_ball_le_covering {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj) {q : M'} {p : M}
    (hp : proj q = p) (r : ℝ) :
    riemannianVolume J M (ball p r) ≤ riemannianVolume I M' (ball q r) := by
  obtain ⟨j, hj_meas, -, -, hj_ball, hj_mp⟩ :=
    exists_measurable_section_ball_of_isCoveringMap hloc hcov hp r
  have hvol_eq : riemannianVolume J M (ball p r) = riemannianVolume I M' (j '' ball p r) := by
    simpa only [Measure.map_apply hj_meas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] using congrArg (fun μ ↦ μ univ) hj_mp.map_eq
  exact hvol_eq ▸ measure_mono (image_subset_iff.mpr hj_ball)

/-- **Ball volume monotonicity under Riemannian coverings (`ℝ` `.real` form)**. -/
theorem riemannianVolume_real_ball_le_covering
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y)] {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj) {q : M'} {p : M}
    (hp : proj q = p) (r : ℝ) :
    (riemannianVolume J M).real (ball p r) ≤ (riemannianVolume I M').real (ball q r) := by
  have : CompleteSpace M' := completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry hloc hcov
  have : ProperSpace M' := properSpace_of_completeSpace I
  exact ENNReal.toReal_mono measure_ball_ne_top (riemannianVolume_ball_le_covering hloc hcov hp r)
end MeasurableBallSection

/-! ### 4. Finite deck-group tilings and Kapovitch–Wilking bounds -/

section Defs
variable {M' : Type*} [PseudoMetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] {M : Type*}
variable (I) in
/-- Smooth Riemannian deck isometries `g` (`proj ∘ g = proj`) with `(g '' T ∩ B_r(q)).Nonempty`. -/
@[expose] def coveringDeckActiveSet (proj : M' → M) (q : M') (r : ℝ) (T : Set M') :
    Set (RiemannianIsometry I I M' M') := {g | proj ∘ g = proj ∧ (g '' T ∩ ball q r).Nonempty}

/-- Definitional unfolding of `coveringDeckActiveSet`. -/
theorem coveringDeckActiveSet_def (proj : M' → M) (q : M') (r : ℝ) (T : Set M') :
    coveringDeckActiveSet I proj q r T =
      {g : RiemannianIsometry I I M' M' | proj ∘ g = proj ∧ (g '' T ∩ ball q r).Nonempty} := rfl

/-- Membership characterization for `coveringDeckActiveSet`. -/
@[grind =]
theorem mem_coveringDeckActiveSet_iff {proj : M' → M} {q : M'} {r : ℝ} {T : Set M'}
    {g : RiemannianIsometry I I M' M'} :
    g ∈ coveringDeckActiveSet I proj q r T ↔ proj ∘ g = proj ∧ (g '' T ∩ ball q r).Nonempty :=
  Iff.rfl

variable (I) in
/-- Union `S = ⋃ g ∈ G₀, g '' T` of active deck translates of `T` meeting `B_r(q)`. -/
@[expose] def coveringDeckTileUnion (proj : M' → M) (q : M') (r : ℝ) (T : Set M') : Set M' :=
  ⋃ g ∈ coveringDeckActiveSet I proj q r T, g '' T

/-- Definitional unfolding of `coveringDeckTileUnion`. -/
theorem coveringDeckTileUnion_def (proj : M' → M) (q : M') (r : ℝ) (T : Set M') :
    coveringDeckTileUnion I proj q r T = ⋃ g ∈ coveringDeckActiveSet I proj q r T, g '' T := rfl

/-- Membership characterization for `coveringDeckTileUnion`. -/
@[grind =]
theorem mem_coveringDeckTileUnion_iff {proj : M' → M} {q : M'} {r : ℝ} {T : Set M'} {y : M'} :
    y ∈ coveringDeckTileUnion I proj q r T ↔
      ∃ g ∈ coveringDeckActiveSet I proj q r T, y ∈ g '' T := by
  simp only [coveringDeckTileUnion, mem_iUnion, exists_prop]
end Defs

section MetricTiling
variable {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [IsRiemannianManifold I M']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} {M : Type*} [MetricSpace M]
  [ChartedSpace H' M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]
/-- A section `j : M → M'` mapping `B_r(p)` into `B_r(q)` has image diameter at most `2 * r`. -/
theorem diam_image_section_ball_le {q : M'} {p : M} {r : ℝ} (hr : 0 ≤ r) {j : M → M'}
    (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r) : diam (j '' ball p r) ≤ 2 * r := by
  refine diam_le_of_forall_dist_le (by positivity) ?_; rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  have h₁ := mem_ball.mp (hj_ball x₁ hx₁)
  have h₂ : dist q (j x₂) < r := by rw [dist_comm]; exact mem_ball.mp (hj_ball x₂ hx₂)
  linarith [dist_triangle (j x₁) q (j x₂)]

variable (I) in
/-- Every active deck translate of `T = j '' B_r(p)` lies inside `B_{3r}(q)`. -/
theorem coveringDeckTileUnion_subset_ball_three_mul (proj : M' → M) {q : M'} {p : M} {r : ℝ}
    {j : M → M'} (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r) :
    coveringDeckTileUnion I proj q r (j '' ball p r) ⊆ ball q (3 * r) := by
  rintro y hy; rw [mem_coveringDeckTileUnion_iff] at hy
  rcases hy with ⟨g, ⟨-, _, ⟨⟨_, ⟨x₂, hx₂, rfl⟩, rfl⟩, hzq⟩⟩, _, ⟨x₁, hx₁, rfl⟩, rfl⟩
  rw [mem_ball] at hzq ⊢; have h₁ := mem_ball.mp (hj_ball x₁ hx₁)
  have h₂ : dist q (j x₂) < r := by rw [dist_comm]; exact mem_ball.mp (hj_ball x₂ hx₂)
  have hiso := (IsometryClass.isometry g).dist_eq (j x₁) (j x₂)
  linarith [dist_triangle (g (j x₁)) (g (j x₂)) q, dist_triangle (j x₁) q (j x₂)]

/-- Under a Riemannian Galois covering, `B_r(q)` is covered by the active deck translates. -/
theorem ball_subset_coveringDeckTileUnion {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p) {r : ℝ}
    {j : M → M'} (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) :
    ball q r ⊆ coveringDeckTileUnion I proj q r (j '' ball p r) := fun y hy ↦ by
  have hx : proj y ∈ ball p r := by
    rw [mem_ball, ← hp]; exact (hproj.dist_map_le y q).trans_lt (mem_ball.mp hy)
  obtain ⟨g, hg_comp, hgy⟩ := hproj.exists_deck_isometry (hj_proj (proj y) hx)
  have hyT : y ∈ g '' (j '' ball p r) := ⟨j (proj y), mem_image_of_mem j hx, hgy⟩
  exact mem_coveringDeckTileUnion_iff.mpr ⟨g, ⟨hg_comp, y, hyT, hy⟩, hyT⟩

/-- For `r > 0`, `coveringDeckActiveSet I proj q r (j '' B_r(p))` is nonempty. -/
theorem nonempty_coveringDeckActiveSet {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p) {r : ℝ}
    (hr : 0 < r) {j : M → M'} (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) :
    (coveringDeckActiveSet I proj q r (j '' ball p r)).Nonempty := by
  rcases mem_coveringDeckTileUnion_iff.mp
    (ball_subset_coveringDeckTileUnion hproj hp hj_proj (mem_ball_self hr)) with ⟨g, hg, -⟩
  exact ⟨g, hg⟩
end MetricTiling

private theorem measurePreserving_deck_restrict [FiniteDimensional ℝ E]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [MeasurableSpace M'] [BorelSpace M']
    [LindelofSpace M'] [IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y)]
    (g : RiemannianIsometry I I M' M') {T : Set M'} (hT : MeasurableSet T) :
    MeasurableSet (g '' T) ∧ MeasurePreserving g ((riemannianVolume I M').restrict T)
      ((riemannianVolume I M').restrict (g '' T)) := by
  have hg_img : (g : M' → M') '' T = (g.symm : M' → M') ⁻¹' T := Subset.antisymm
    (by rintro _ ⟨z, hz, rfl⟩; simpa using hz) (fun y hy ↦ ⟨g.symm y, hy, g.apply_symm_apply y⟩)
  have hmeas_gT : MeasurableSet (g '' T) := hg_img ▸ hT.preimage g.symm.continuous.measurable
  have hmeas_g : Measurable (g : M' → M') := g.continuous.measurable
  refine ⟨hmeas_gT, hmeas_g, ?_⟩; ext A hA
  rw [Measure.map_apply hmeas_g hA, Measure.restrict_apply (hA.preimage hmeas_g),
    Measure.restrict_apply hA, show g ⁻¹' A ∩ T = g ⁻¹' (A ∩ g '' T) from Subset.antisymm
      (fun z ⟨hzA, hzT⟩ ↦ ⟨hzA, z, hzT, rfl⟩)
      (by rintro z ⟨hzA, w, hwT, hwz⟩; exact ⟨hzA, g.injective hwz ▸ hwT⟩)]
  exact g.measurePreserving_riemannianVolume.measure_preimage (hA.inter hmeas_gT).nullMeasurableSet
section DisjointAndFinite
variable {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun y : M' ↦ TangentSpace I y)] [PreconnectedSpace M']
  {M : Type*} [MetricSpace M]

/-- On a preconnected covering manifold `M'`, the active deck translates are pairwise disjoint. -/
theorem pairwiseDisjoint_coveringDeckActiveSet_image {proj : M' → M} (hcov : IsCoveringMap proj)
    (q : M') (r : ℝ) {p : M} {j : M → M'} (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) :
    (coveringDeckActiveSet I proj q r (j '' ball p r)).PairwiseDisjoint
      (fun g ↦ g '' (j '' ball p r)) := by
  intro g₁ hg₁ g₂ hg₂ hne; refine disjoint_left.mpr ?_
  rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩ ⟨_, ⟨x₂, hx₂, rfl⟩, heq⟩
  have hx12 : x₁ = x₂ := (hj_proj x₁ hx₁).symm.trans <| (congrFun hg₁.1 (j x₁)).symm.trans <|
    (congrArg proj heq.symm).trans <| (congrFun hg₂.1 (j x₂)).trans (hj_proj x₂ hx₂)
  subst hx12; have hfun := hcov.eq_of_comp_eq g₁.continuous g₂.continuous (hg₁.1.trans hg₂.1.symm)
    (j x₁) heq.symm
  exact hne (RiemannianIsometry.ext fun z ↦ congrFun hfun z)

section FiniteDeck
variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M']
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y)] [IsRiemannianManifold I M']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
  [ChartedSpace H' M] [IsManifold J ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompleteSpace M]

/-- The active deck set `coveringDeckActiveSet I proj q r (j '' B_r(p))` is finite. -/
theorem finite_coveringDeckActiveSet {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj)
    (hcov : IsCoveringMap proj) {q : M'} {p : M} {r : ℝ} {j : M → M'}
    (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r) :
    (coveringDeckActiveSet I proj q r (j '' ball p r)).Finite := by
  by_cases hr : r ≤ 0
  · have hbq : ball q r = ∅ := ball_eq_empty.mpr hr
    exact (show coveringDeckActiveSet I proj q r (j '' ball p r) = ∅ by
      ext g; simp [coveringDeckActiveSet, hbq]) ▸ finite_empty
  push Not at hr
  have : CompleteSpace M' := completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry hloc hcov
  have : ProperSpace M' := properSpace_of_completeSpace I
  let K₀ : Set M' := closedBall q (3 * r) ∩ proj ⁻¹' {p}
  choose ψ hψ_src hψ_eq using fun z : M' ↦ hcov.isLocalHomeomorph z
  obtain ⟨F₀, hF₀_sub, hF₀_cov⟩ := ((isCompact_closedBall q (3 * r)).inter_right
    (isClosed_singleton.preimage hcov.continuous)).elim_nhds_subcover (fun z ↦ (ψ z).source)
    (fun z _ ↦ (ψ z).open_source.mem_nhds (hψ_src z))
  have hK₀_fin : K₀.Finite := F₀.finite_toSet.subset fun w hw ↦ by
    rcases mem_iUnion₂.mp (hF₀_cov hw) with ⟨z, hzF, hw_src⟩
    exact (ψ z).injOn hw_src (hψ_src z) (by rw [← hψ_eq z, mem_singleton_iff.mp hw.2,
      mem_singleton_iff.mp (hF₀_sub z hzF).2]) ▸ hzF
  have hp_mem : p ∈ ball p r := mem_ball_self hr
  have hmaps : MapsTo (fun g : RiemannianIsometry I I M' M' ↦ g (j p))
      (coveringDeckActiveSet I proj q r (j '' ball p r)) K₀ := fun g hg ↦
    ⟨ball_subset_closedBall (coveringDeckTileUnion_subset_ball_three_mul I proj hj_ball
      (mem_coveringDeckTileUnion_iff.mpr ⟨g, hg, mem_image_of_mem g (mem_image_of_mem j hp_mem)⟩)),
      by rw [mem_preimage, mem_singleton_iff]; exact (congrFun hg.1 (j p)).trans (hj_proj p hp_mem)⟩
  have hinj : InjOn (fun g : RiemannianIsometry I I M' M' ↦ g (j p))
      (coveringDeckActiveSet I proj q r (j '' ball p r)) := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    have hfun := hcov.eq_of_comp_eq g₁.continuous g₂.continuous (hg₁.1.trans hg₂.1.symm) (j p) heq
    exact RiemannianIsometry.ext fun z ↦ congrFun hfun z
  exact hK₀_fin.of_injOn hmaps hinj

/-- The deck-tiled union `coveringDeckTileUnion I proj q r (j '' B_r(p))` is Borel measurable. -/
theorem measurableSet_coveringDeckTileUnion [MeasurableSpace M'] [BorelSpace M'] [LindelofSpace M']
    [IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y)]
    {proj : M' → M} (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {q : M'} {p : M} {r : ℝ} {j : M → M'} (hT_meas : MeasurableSet (j '' ball p r))
    (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r) :
    MeasurableSet (coveringDeckTileUnion I proj q r (j '' ball p r)) :=
  (finite_coveringDeckActiveSet hloc hcov hj_proj hj_ball).measurableSet_biUnion fun g _ ↦
    (measurePreserving_deck_restrict g hT_meas).1
end FiniteDeck
end DisjointAndFinite

section SingleManifoldHelpers
variable [FiniteDimensional ℝ E] [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every Borel measurable locally bounded `F : M → ℝ` is integrable on every geodesic ball. -/
theorem integrableOn_ball_of_isLocallyBounded {F : M → ℝ} (hF : Measurable F)
    (hF_bdd : ∀ x : M, ∃ t ∈ 𝓝 x, Bornology.IsBounded (F '' t)) (p : M) (R : ℝ) :
    IntegrableOn F (ball p R) (riemannianVolume I M) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (Bornology.isBounded_image_of_isLocallyBounded_of_isCompact (isCompact_closedBall p R) hF_bdd)
  exact Measure.integrableOn_of_bounded measure_ball_ne_top hF.aestronglyMeasurable
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun x hx ↦
      hC (F x) (mem_image_of_mem F (ball_subset_closedBall hx)))

private theorem riemannianVolume_ball_doubling_ennreal (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (x : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : riemannianVolume I M (ball x R) ≤
      ENNReal.ofReal (modelBallVolume (finrank ℝ E) K R / modelBallVolume (finrank ℝ E) K r) *
        riemannianVolume I M (ball x r) := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hratio_nn : 0 ≤ modelBallVolume (finrank ℝ E) K R / modelBallVolume (finrank ℝ E) K r :=
    div_nonneg (modelBallVolume_pos (by omega) (hr.trans_le hrR)).le
      (modelBallVolume_pos (by omega) hr).le
  rw [← ENNReal.ofReal_toReal (measure_ball_ne_top (x := x) (r := R)),
    ← ENNReal.ofReal_toReal (measure_ball_ne_top (x := x) (r := r)), ← ENNReal.ofReal_mul hratio_nn]
  exact ENNReal.ofReal_le_ofReal (riemannianVolume_ball_doubling hdim hRic x hr hrR)
end SingleManifoldHelpers

section CoveringBoundsAndAverages
variable [FiniteDimensional ℝ E] [I.Boundaryless] {M' : Type*} [MetricSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M'] [RiemannianBundle (fun y : M' ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M' ↦ TangentSpace I y)]
  [IsRiemannianManifold I M'] [PreconnectedSpace M'] [MeasurableSpace M'] [BorelSpace M']
  [LindelofSpace M'] [IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace I y)]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [J.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle J ∞ E (fun x : M ↦ TangentSpace J x)]
  [IsRiemannianManifold J M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace J x)]

private theorem setLIntegral_coveringDeckTileUnion_eq {proj : M' → M}
    (hloc : IsLocalRiemannianIsometry I J proj) (hcov : IsCoveringMap proj)
    {q : M'} {p : M} {r : ℝ} {j : M → M'} (hT_meas : MeasurableSet (j '' ball p r))
    (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r)
    (hj_mp : MeasurePreserving j ((riemannianVolume J M).restrict (ball p r))
      ((riemannianVolume I M').restrict (j '' ball p r))) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in coveringDeckTileUnion I proj q r (j '' ball p r), f (proj y) ∂riemannianVolume I M' =
      ((finite_coveringDeckActiveSet hloc hcov hj_proj hj_ball).toFinset.card : ℝ≥0∞) *
        ∫⁻ x in ball p r, f x ∂riemannianVolume J M := by
  set hfin := finite_coveringDeckActiveSet hloc hcov hj_proj hj_ball
  have hS_eq : coveringDeckTileUnion I proj q r (j '' ball p r) =
      ⋃ g ∈ hfin.toFinset, g '' (j '' ball p r) := by ext y; simp [coveringDeckTileUnion]
  have hdisj : (hfin.toFinset : Set (RiemannianIsometry I I M' M')).PairwiseDisjoint
      (fun g ↦ g '' (j '' ball p r)) := by
    simpa using pairwiseDisjoint_coveringDeckActiveSet_image hcov q r hj_proj
  have hmeas_tile : ∀ g ∈ hfin.toFinset, MeasurableSet (g '' (j '' ball p r)) :=
    fun g _ ↦ (measurePreserving_deck_restrict g hT_meas).1
  rw [hS_eq, lintegral_biUnion_finset hdisj hmeas_tile, Finset.sum_congr rfl fun g hg ↦ ?_,
    Finset.sum_const, nsmul_eq_mul]
  have hlint := (((measurePreserving_deck_restrict g hT_meas).2).comp hj_mp).lintegral_comp
    (hf.comp hcov.continuous.measurable)
  change ∫⁻ x in ball p r, f (proj (g (j x))) ∂riemannianVolume J M =
    ∫⁻ y in g '' (j '' ball p r), f (proj y) ∂riemannianVolume I M' at hlint
  rw [← hlint]; exact setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ by
    rw [show proj (g (j x)) = proj (j x) from congrFun (hfin.mem_toFinset.mp hg).1 (j x),
      hj_proj x hx]

/-- **Deck-tiling integral average identity (`ℝ≥0∞` `setLAverage` form)**. -/
theorem setLAverage_coveringDeckTileUnion_eq {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p) {r : ℝ}
    (hr : 0 < r) {j : M → M'} (hT_meas : MeasurableSet (j '' ball p r))
    (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r)
    (hj_mp : MeasurePreserving j ((riemannianVolume J M).restrict (ball p r))
      ((riemannianVolume I M').restrict (j '' ball p r))) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ⨍⁻ y in coveringDeckTileUnion I proj q r (j '' ball p r), f (proj y) ∂riemannianVolume I M' =
      ⨍⁻ x in ball p r, f x ∂riemannianVolume J M := by
  have hlint := setLIntegral_coveringDeckTileUnion_eq
    hproj.isLocalRiemannianIsometry hproj.isCoveringMap hT_meas hj_proj hj_ball hj_mp hf
  have hvol := setLIntegral_coveringDeckTileUnion_eq hproj.isLocalRiemannianIsometry
    hproj.isCoveringMap hT_meas hj_proj hj_ball hj_mp (f := fun _ ↦ 1) measurable_const
  simp only [setLIntegral_one] at hvol
  set hfin := finite_coveringDeckActiveSet hproj.isLocalRiemannianIsometry hproj.isCoveringMap
    hj_proj hj_ball
  have hk0 : (hfin.toFinset.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr <| Finset.card_ne_zero.mpr <|
    hfin.toFinset_nonempty.mpr (nonempty_coveringDeckActiveSet hproj hp hr hj_proj)
  rw [setLAverage_eq, setLAverage_eq, hlint, hvol]
  exact ENNReal.mul_div_mul_left _ _ hk0 (ENNReal.natCast_ne_top _)

/-- Under a Riemannian Galois covering, a Borel measurable `F : M → ℝ` is integrable on `B_r(p)` if
and only if `F ∘ proj` is integrable on `B_r(q)`. -/
theorem integrableOn_comp_ball_iff {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj)
    {q : M'} {p : M} (hp : proj q = p) (r : ℝ) {F : M → ℝ} (hF : Measurable F) :
    IntegrableOn (F ∘ proj) (ball q r) (riemannianVolume I M') ↔
      IntegrableOn F (ball p r) (riemannianVolume J M) := by
  obtain ⟨j, -, hT_meas, hj_proj, hj_ball, hj_mp⟩ :=
    exists_measurable_section_ball_of_isRiemannianGaloisCovering hproj hp r
  have hlint := setLIntegral_coveringDeckTileUnion_eq
    hproj.isLocalRiemannianIsometry hproj.isCoveringMap hT_meas hj_proj hj_ball hj_mp hF.eNorm
  constructor
  · intro hint_up; refine ⟨hF.aestronglyMeasurable, ?_⟩
    have heq_T := hj_mp.lintegral_comp (hF.eNorm.comp hproj.isCoveringMap.continuous.measurable)
    change ∫⁻ x in ball p r, ‖F (proj (j x))‖ₑ ∂riemannianVolume J M =
      ∫⁻ y in j '' ball p r, ‖F (proj y)‖ₑ ∂riemannianVolume I M' at heq_T
    rw [setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ by rw [hj_proj x hx]] at heq_T
    change (∫⁻ x in ball p r, ‖F x‖ₑ ∂riemannianVolume J M) < ⊤
    exact heq_T.symm ▸ (hint_up.mono_set (image_subset_iff.mpr hj_ball)).2
  · intro hint_down; refine IntegrableOn.mono_set
      ⟨(hF.comp hproj.isCoveringMap.continuous.measurable).aestronglyMeasurable, ?_⟩
      (ball_subset_coveringDeckTileUnion hproj hp hj_proj)
    change (∫⁻ y in coveringDeckTileUnion I proj q r (j '' ball p r),
        ‖F (proj y)‖ₑ ∂riemannianVolume I M') < ⊤
    rw [hlint]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint_down.2

/-- **Deck-tiling integral average identity (`ℝ` Bochner `setAverage` form)**. -/
theorem setAverage_coveringDeckTileUnion_eq {proj : M' → M}
    (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p) {r : ℝ}
    (hr : 0 < r) {j : M → M'} (hT_meas : MeasurableSet (j '' ball p r))
    (hj_proj : ∀ x ∈ ball p r, proj (j x) = x) (hj_ball : ∀ x ∈ ball p r, j x ∈ ball q r)
    (hj_mp : MeasurePreserving j ((riemannianVolume J M).restrict (ball p r))
      ((riemannianVolume I M').restrict (j '' ball p r))) {F : M → ℝ} (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (hF_int : IntegrableOn F (ball p r) (riemannianVolume J M)) :
    ⨍ y in coveringDeckTileUnion I proj q r (j '' ball p r), F (proj y) ∂riemannianVolume I M' =
      ⨍ x in ball p r, F x ∂riemannianVolume J M := by
  have hlint := setLIntegral_coveringDeckTileUnion_eq
    hproj.isLocalRiemannianIsometry hproj.isCoveringMap hT_meas hj_proj hj_ball hj_mp hF.eNorm
  have hint_S : IntegrableOn (F ∘ proj) (coveringDeckTileUnion I proj q r (j '' ball p r))
      (riemannianVolume I M') := by
    refine ⟨(hF.comp hproj.isCoveringMap.continuous.measurable).aestronglyMeasurable, ?_⟩
    change (∫⁻ y in coveringDeckTileUnion I proj q r (j '' ball p r),
        ‖F (proj y)‖ₑ ∂riemannianVolume I M') < ⊤
    rw [hlint]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hF_int.2
  rw [setAverage_eq_toReal_setLAverage (fun y ↦ hF0 (proj y)) hint_S,
    setAverage_eq_toReal_setLAverage hF0 hF_int,
    setLAverage_coveringDeckTileUnion_eq hproj hp hr hT_meas hj_proj hj_ball hj_mp
      hF.ennreal_ofReal]

/-- **Kapovitch–Wilking lower bound (`ℝ≥0∞` `setLAverage` form)**. -/
theorem setLAverage_ball_covering_ge (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {r : ℝ} (hr : 0 < r) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (modelBallVolume (finrank ℝ E) K r / modelBallVolume (finrank ℝ E) K (3 * r)) *
      (⨍⁻ x in ball p r, f x ∂riemannianVolume J M) ≤
    ⨍⁻ y in ball q (3 * r), f (proj y) ∂riemannianVolume I M' := by
  have : CompleteSpace M' := completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry
    hproj.isLocalRiemannianIsometry hproj.isCoveringMap
  have : ProperSpace M' := properSpace_of_completeSpace I
  let μ := riemannianVolume J M; let μ' := riemannianVolume I M'
  let n := finrank ℝ E; set B₃ := ball q (3 * r); have hr3 : 0 < 3 * r := by positivity
  let cr := ENNReal.ofReal (modelBallVolume n K r / modelBallVolume n K (3 * r))
  obtain ⟨j, -, hT_meas, hj_proj, hj_ball, hj_mp⟩ :=
    exists_measurable_section_ball_of_isRiemannianGaloisCovering hproj hp r
  set S := coveringDeckTileUnion I proj q r (j '' ball p r)
  have hsub_rS : ball q r ⊆ S := ball_subset_coveringDeckTileUnion hproj hp hj_proj
  have hsub_S3 : S ⊆ B₃ := coveringDeckTileUnion_subset_ball_three_mul I proj hj_ball
  have havg_S := setLAverage_coveringDeckTileUnion_eq hproj hp hr hT_meas hj_proj hj_ball hj_mp hf
  have hVr : 0 < modelBallVolume n K r := modelBallVolume_pos (by omega) hr
  have hV3r : 0 < modelBallVolume n K (3 * r) := modelBallVolume_pos (by omega) hr3
  have hvol_3r_le_S : cr * μ' B₃ ≤ μ' S := by
    have hdoub := riemannianVolume_ball_doubling_ennreal hdim (hproj.ricciTensor_ge hRic) q hr
      (R := 3 * r) (by linarith)
    have hprod_one :
        cr * ENNReal.ofReal (modelBallVolume n K (3 * r) / modelBallVolume n K r) = 1 := by
      dsimp only [cr]; rw [← ENNReal.ofReal_mul (div_nonneg hVr.le hV3r.le),
        div_mul_div_cancel₀ hV3r.ne', div_self hVr.ne', ENNReal.ofReal_one]
    calc cr * μ' B₃ ≤ cr * (ENNReal.ofReal (modelBallVolume n K (3 * r) / modelBallVolume n K r) *
          μ' (ball q r)) := by gcongr
      _ = μ' (ball q r) := by rw [← mul_assoc, hprod_one, one_mul]
      _ ≤ μ' S := measure_mono hsub_rS
  rw [← ENNReal.mul_le_mul_iff_right (measure_ball_pos μ' q hr3).ne' measure_ball_ne_top]
  calc μ' B₃ * (cr * ⨍⁻ x in ball p r, f x ∂μ) = (cr * μ' B₃) * ⨍⁻ y in S, f (proj y) ∂μ' := by
        rw [← havg_S]; ring
    _ ≤ μ' S * ⨍⁻ y in S, f (proj y) ∂μ' := by gcongr
    _ = ∫⁻ y in S, f (proj y) ∂μ' := (lintegral_eq_measure_mul_setLAverage μ'
          ((measure_mono hsub_S3).trans_lt measure_ball_lt_top) _).symm
    _ ≤ μ' B₃ * ⨍⁻ y in B₃, f (proj y) ∂μ' := (lintegral_mono_set hsub_S3).trans_eq
          (lintegral_eq_measure_mul_setLAverage μ' measure_ball_lt_top _)

/-- **Kapovitch–Wilking lower bound (`ℝ` Bochner `setAverage` form)**. -/
theorem setAverage_ball_covering_ge (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {r : ℝ} (hr : 0 < r) {F : M → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF_int : IntegrableOn F (ball p (3 * r)) (riemannianVolume J M)) :
    (modelBallVolume (finrank ℝ E) K r / modelBallVolume (finrank ℝ E) K (3 * r)) *
      (⨍ x in ball p r, F x ∂riemannianVolume J M) ≤
    ⨍ y in ball q (3 * r), F (proj y) ∂riemannianVolume I M' := by
  have hn1 : 1 ≤ finrank ℝ E := by omega
  have hint_r := hF_int.mono_set (ball_subset_ball (by linarith))
  have hint_up := (integrableOn_comp_ball_iff hproj hp (3 * r) hF).mpr hF_int
  have hratio_nn :
      0 ≤ modelBallVolume (finrank ℝ E) K r / modelBallVolume (finrank ℝ E) K (3 * r) :=
    div_nonneg (modelBallVolume_pos hn1 hr).le (modelBallVolume_pos hn1 (by positivity)).le
  have hreal := ENNReal.toReal_mono (setLAverage_ofReal_ne_top (fun y ↦ hF0 (proj y)) hint_up)
    (setLAverage_ball_covering_ge hdim hRic hproj hp hr hF.ennreal_ofReal)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio_nn] at hreal
  rwa [setAverage_eq_toReal_setLAverage hF0 hint_r,
    setAverage_eq_toReal_setLAverage (fun y ↦ hF0 (proj y)) hint_up]

/-- **Kapovitch–Wilking lower bound at unit scale (`r = 1`)**. -/
theorem setAverage_ball_one_covering_ge (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {F : M → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF_int : IntegrableOn F (ball p 3) (riemannianVolume J M)) :
    coveringAverageLowerConst (finrank ℝ E) K * (⨍ x in ball p 1, F x ∂riemannianVolume J M) ≤
      ⨍ y in ball q 3, F (proj y) ∂riemannianVolume I M' := by
  simpa only [coveringAverageLowerConst_def, mul_one] using
    setAverage_ball_covering_ge hdim hRic hproj hp zero_lt_one hF hF0 (by simpa using hF_int)

/-- **Kapovitch–Wilking upper bound (`ℝ≥0∞` `setLAverage` form)**. -/
theorem exists_setLAverage_ball_covering_le (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {r : ℝ} (hr : 0 < r) {f : M → ℝ≥0∞} (hf : Measurable f) : ∃ p' ∈ ball p (3 * r),
      (⨍⁻ y in ball q (3 * r), f (proj y) ∂riemannianVolume I M') ≤
        ENNReal.ofReal (coveringAverageUpperRadiusConst (finrank ℝ E) K r) *
          ⨍⁻ x in ball p' r, f x ∂riemannianVolume J M := by
  have : ProperSpace M := properSpace_of_completeSpace J
  have : CompleteSpace M' := completeSpace_of_isCoveringMap_of_isLocalRiemannianIsometry
    hproj.isLocalRiemannianIsometry hproj.isCoveringMap
  have : ProperSpace M' := properSpace_of_completeSpace I
  let μ := riemannianVolume J M; let μ' := riemannianVolume I M'
  let n := finrank ℝ E; have hn1 : 1 ≤ n := (by omega); have hr3 : 0 < 3 * r := by positivity
  set B₃ := ball q (3 * r); set B₃p := ball p (3 * r)
  let c₉₃ := ENNReal.ofReal (modelBallVolume n K (9 * r) / modelBallVolume n K (3 * r))
  let c₄₃ := ENNReal.ofReal (modelBallVolume n K (4 * r) / modelBallVolume n K (3 * r))
  let cr₅ := ENNReal.ofReal (modelBallVolume n K r / modelBallVolume n K (r / 5))
  obtain ⟨j', -, hT'_meas, hj'_proj, hj'_ball, hj'_mp⟩ :=
    exists_measurable_section_ball_of_isRiemannianGaloisCovering hproj hp (3 * r)
  set S' := coveringDeckTileUnion I proj q (3 * r) (j' '' B₃p)
  have hsub_3S' : B₃ ⊆ S' := ball_subset_coveringDeckTileUnion hproj hp hj'_proj
  have hsub_S'9 : S' ⊆ ball q (9 * r) := by
    simpa only [show 3 * (3 * r) = 9 * r by ring] using
      coveringDeckTileUnion_subset_ball_three_mul I proj hj'_ball
  have havg_S' :=
    setLAverage_coveringDeckTileUnion_eq hproj hp hr3 hT'_meas hj'_proj hj'_ball hj'_mp hf
  have hvol_S'_le : μ' S' ≤ c₉₃ * μ' B₃ := (measure_mono hsub_S'9).trans
    (riemannianVolume_ball_doubling_ennreal hdim (hproj.ricciTensor_ge hRic) q hr3 (by linarith))
  have hstep1 : (⨍⁻ y in B₃, f (proj y) ∂μ') ≤ c₉₃ * ⨍⁻ x in B₃p, f x ∂μ := by
    rw [← ENNReal.mul_le_mul_iff_right (measure_ball_pos μ' q hr3).ne' measure_ball_ne_top]
    calc μ' B₃ * ⨍⁻ y in B₃, f (proj y) ∂μ' = ∫⁻ y in B₃, f (proj y) ∂μ' :=
          (lintegral_eq_measure_mul_setLAverage μ' measure_ball_lt_top _).symm
      _ ≤ ∫⁻ y in S', f (proj y) ∂μ' := lintegral_mono_set hsub_3S'
      _ = μ' S' * ⨍⁻ y in S', f (proj y) ∂μ' := lintegral_eq_measure_mul_setLAverage μ'
            ((measure_mono hsub_S'9).trans_lt measure_ball_lt_top) _
      _ ≤ (c₉₃ * μ' B₃) * ⨍⁻ y in S', f (proj y) ∂μ' := by gcongr
      _ = μ' B₃ * (c₉₃ * ⨍⁻ x in B₃p, f x ∂μ) := by rw [havg_S']; ring
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    B₃p id (fun _ ↦ r / 5) (r / 5) (fun _ _ ↦ le_rfl) 5 (by norm_num)
  have hu_ball_cov : B₃p ⊆ ⋃ z ∈ u, ball z r := fun x hx ↦ by
    obtain ⟨z, hzu, hxz⟩ := hu_cov x hx; rw [show 5 * (r / 5) = r by ring] at hxz
    exact mem_iUnion₂.mpr ⟨z, hzu, hxz (mem_ball_self (by positivity))⟩
  have hu_ne : u.Nonempty := by
    rcases mem_iUnion₂.mp (hu_ball_cov (mem_ball_self hr3)) with ⟨z, hzu, -⟩; exact ⟨z, hzu⟩
  obtain ⟨F_cov, -, hF_cov⟩ := (isCompact_closedBall p (3 * r)).elim_nhds_subcover
    (fun z ↦ ball z (r / 5)) fun z _ ↦ isOpen_ball.mem_nhds (mem_ball_self (by positivity))
  have hu_fin : u.Finite := by
    choose g_cov hg_cov using fun b : u ↦ show ∃ c : F_cov, b.1 ∈ ball c.1 (r / 5) from by
      rcases mem_iUnion₂.mp (hF_cov (ball_subset_closedBall (hu_sub b.2))) with ⟨c, hcF, hbc⟩
      exact ⟨⟨c, hcF⟩, hbc⟩
    have hinj_cov : Injective g_cov := fun b₁ b₂ heq ↦ Subtype.ext <| hu_disj.eq b₁.2 b₂.2 <|
      not_disjoint_iff.mpr ⟨(g_cov b₁).1, mem_ball_comm.mp (hg_cov b₁),
        heq ▸ mem_ball_comm.mp (hg_cov b₂)⟩
    have : Finite u := Finite.of_injective g_cov hinj_cov; exact Set.toFinite u
  let U_fin : Finset M := hu_fin.toFinset
  obtain ⟨p', hp'_mem, hp'_max⟩ := Finset.exists_max_image U_fin
    (fun z ↦ ⨍⁻ x in ball z r, f x ∂μ) (hu_fin.toFinset_nonempty.mpr hu_ne)
  refine ⟨p', hu_sub (hu_fin.mem_toFinset.mp hp'_mem), ?_⟩
  have hcov_fin : B₃p ⊆ ⋃ z ∈ U_fin, ball z r := fun x hx ↦ by
    rcases mem_iUnion₂.mp (hu_ball_cov hx) with ⟨z, hzu, hxz⟩
    exact mem_iUnion₂.mpr ⟨z, hu_fin.mem_toFinset.mpr hzu, hxz⟩
  have hdisj_fin : (U_fin : Set M).PairwiseDisjoint (fun z ↦ ball z (r / 5)) := by
    simpa [U_fin] using hu_disj
  have hsub_4r : (⋃ z ∈ U_fin, ball z (r / 5)) ⊆ ball p (4 * r) := by
    rintro w hw; rcases mem_iUnion₂.mp hw with ⟨z, hzU, hwz⟩
    have hzp := mem_ball.mp (hu_sub (hu_fin.mem_toFinset.mp hzU))
    rw [mem_ball] at hwz ⊢; linarith [dist_triangle w z p]
  have hsum_vol : (∑ z ∈ U_fin, μ (ball z r)) ≤ c₄₃ * cr₅ * μ B₃p := by
    calc (∑ z ∈ U_fin, μ (ball z r)) ≤ ∑ z ∈ U_fin, cr₅ * μ (ball z (r / 5)) :=
          Finset.sum_le_sum fun z _ ↦
            riemannianVolume_ball_doubling_ennreal hdim hRic z (by positivity) (by linarith)
      _ = cr₅ * μ (⋃ z ∈ U_fin, ball z (r / 5)) := by
          rw [← Finset.mul_sum,
            measure_biUnion_finset hdisj_fin fun _ _ ↦ isOpen_ball.measurableSet]
      _ ≤ cr₅ * (c₄₃ * μ B₃p) := mul_le_mul_right (measure_mono hsub_4r |>.trans
          (riemannianVolume_ball_doubling_ennreal hdim hRic p hr3 (by linarith))) _
      _ = c₄₃ * cr₅ * μ B₃p := by ring
  have hstep2 : (⨍⁻ x in B₃p, f x ∂μ) ≤ (c₄₃ * cr₅) * ⨍⁻ x in ball p' r, f x ∂μ := by
    rw [← ENNReal.mul_le_mul_iff_right (measure_ball_pos μ p hr3).ne' measure_ball_ne_top]
    calc μ B₃p * ⨍⁻ x in B₃p, f x ∂μ = ∫⁻ x in B₃p, f x ∂μ :=
          (lintegral_eq_measure_mul_setLAverage μ measure_ball_lt_top _).symm
      _ ≤ ∑ z ∈ U_fin, ∫⁻ x in ball z r, f x ∂μ :=
          (lintegral_mono_set hcov_fin).trans (setLIntegral_biUnion_finset_le _ _ _ _)
      _ = ∑ z ∈ U_fin, μ (ball z r) * ⨍⁻ x in ball z r, f x ∂μ := Finset.sum_congr rfl fun _ _ ↦
          lintegral_eq_measure_mul_setLAverage μ measure_ball_lt_top _
      _ ≤ ∑ z ∈ U_fin, μ (ball z r) * ⨍⁻ x in ball p' r, f x ∂μ :=
          Finset.sum_le_sum fun z hz ↦ by gcongr; exact hp'_max z hz
      _ = (∑ z ∈ U_fin, μ (ball z r)) * ⨍⁻ x in ball p' r, f x ∂μ := by rw [← Finset.sum_mul]
      _ ≤ (c₄₃ * cr₅ * μ B₃p) * ⨍⁻ x in ball p' r, f x ∂μ := by gcongr
      _ = μ B₃p * ((c₄₃ * cr₅) * ⨍⁻ x in ball p' r, f x ∂μ) := by ring
  have hc_eq : c₉₃ * (c₄₃ * cr₅) = ENNReal.ofReal (coveringAverageUpperRadiusConst n K r) := by
    dsimp only [c₉₃, c₄₃, cr₅, coveringAverageUpperRadiusConst]
    rw [← ENNReal.ofReal_mul (div_nonneg (modelBallVolume_pos hn1 (by positivity)).le
          (modelBallVolume_pos hn1 hr3).le),
      ← ENNReal.ofReal_mul (div_nonneg (modelBallVolume_pos hn1 (by positivity)).le
          (modelBallVolume_pos hn1 hr3).le), mul_assoc]
  exact hstep1.trans <| (mul_le_mul_right hstep2 _).trans_eq (by rw [← mul_assoc, hc_eq])

/-- **Kapovitch–Wilking upper bound (`ℝ` Bochner `setAverage` form)**. -/
theorem exists_setAverage_ball_covering_le (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {r : ℝ} (hr : 0 < r) {F : M → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF_int : IntegrableOn F (ball p (4 * r)) (riemannianVolume J M)) : ∃ p' ∈ ball p (3 * r),
      (⨍ y in ball q (3 * r), F (proj y) ∂riemannianVolume I M') ≤
        coveringAverageUpperRadiusConst (finrank ℝ E) K r *
          ⨍ x in ball p' r, F x ∂riemannianVolume J M := by
  obtain ⟨p', hp'_ball, henn⟩ :=
    exists_setLAverage_ball_covering_le hdim hRic hproj hp hr hF.ennreal_ofReal
  refine ⟨p', hp'_ball, ?_⟩
  have hint_p' : IntegrableOn F (ball p' r) (riemannianVolume J M) :=
    hF_int.mono_set fun x hx ↦ by rw [mem_ball] at hx hp'_ball ⊢; linarith [dist_triangle x p' p]
  have hint_up := (integrableOn_comp_ball_iff hproj hp (3 * r) hF).mpr
    (hF_int.mono_set (ball_subset_ball (by linarith)))
  have hC_pos := coveringAverageUpperRadiusConst_pos (n := finrank ℝ E) (by omega) K hr
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (setLAverage_ofReal_ne_top hF0 hint_p')) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at hreal
  rwa [setAverage_eq_toReal_setLAverage (fun y ↦ hF0 (proj y)) hint_up,
    setAverage_eq_toReal_setLAverage hF0 hint_p']

/-- **Kapovitch–Wilking upper bound at unit scale (`r = 1`)**. -/
theorem exists_setAverage_ball_one_covering_le (hdim : 2 ≤ finrank ℝ E) {K : ℝ}
    (hRic : ∀ (x : M) (w : TangentSpace J x),
      ((finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤ (leviCivitaConnection J M).ricciTensor x w w)
    {proj : M' → M} (hproj : IsRiemannianGaloisCovering I J proj) {q : M'} {p : M} (hp : proj q = p)
    {F : M → ℝ} (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x)
    (hF_int : IntegrableOn F (ball p 4) (riemannianVolume J M)) : ∃ p' ∈ ball p 3,
      (⨍ y in ball q 3, F (proj y) ∂riemannianVolume I M') ≤
        coveringAverageUpperConst (finrank ℝ E) K *
          ⨍ x in ball p' 1, F x ∂riemannianVolume J M := by
  simpa only [coveringAverageUpperConst_def, mul_one] using
    exists_setAverage_ball_covering_le hdim hRic hproj hp zero_lt_one hF hF0 (by simpa using hF_int)
end CoveringBoundsAndAverages

end CoveringManifolds

/-! ### 5. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Positive witness: the identity map on `ℝ²` is a Riemannian Galois covering. -/
private theorem isRiemannianGaloisCovering_id_euclideanPlane :
    IsRiemannianGaloisCovering 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (id : E₂ → E₂) :=
  isRiemannianGaloisCovering_id 𝓘(ℝ, E₂) E₂

/-- Negative witness: the constant zero map `ℝ² → ℝ²` is not a Riemannian Galois covering. -/
private theorem not_isRiemannianGaloisCovering_const_euclideanPlane :
    ¬ IsRiemannianGaloisCovering 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (fun _ : E₂ ↦ (0 : E₂)) := by
  intro hcov; obtain ⟨x, hx⟩ := hcov.surjective (EuclideanSpace.single 0 (1 : ℝ))
  simpa using congrArg (fun v : E₂ ↦ v 0) hx

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with nonconstant `F(x) = ‖x‖² + 1`. -/
private theorem exists_coveringAverage_witness_euclideanPlane :
    let _ : IsContinuousRiemannianBundle E₂ (fun x : E₂ ↦ TangentSpace 𝓘(ℝ, E₂) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E₂)) (n := ∞)
    ∃ (proj : E₂ → E₂) (F : E₂ → ℝ) (p' : E₂),
      IsRiemannianGaloisCovering 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) proj ∧ (∃ x₁ x₂ : E₂, F x₁ ≠ F x₂) ∧
      p' ∈ ball (0 : E₂) 3 ∧
      0 < coveringAverageLowerConst 2 0 *
        (⨍ x in ball (0 : E₂) 1, F x ∂riemannianVolume 𝓘(ℝ, E₂) E₂) ∧
      coveringAverageLowerConst 2 0 * (⨍ x in ball (0 : E₂) 1, F x ∂riemannianVolume 𝓘(ℝ, E₂) E₂) ≤
        (⨍ y in ball (0 : E₂) 3, F (proj y) ∂riemannianVolume 𝓘(ℝ, E₂) E₂) ∧
      (⨍ y in ball (0 : E₂) 3, F (proj y) ∂riemannianVolume 𝓘(ℝ, E₂) E₂) ≤
        coveringAverageUpperConst 2 0 *
          (⨍ x in ball p' 1, F x ∂riemannianVolume 𝓘(ℝ, E₂) E₂) := by
  let _ : IsContinuousRiemannianBundle E₂ (fun x : E₂ ↦ TangentSpace 𝓘(ℝ, E₂) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E₂)) (n := ∞)
  let vol₂ := riemannianVolume 𝓘(ℝ, E₂) E₂; let F : E₂ → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
  have hdim : 2 ≤ finrank ℝ E₂ := by simp
  have hRic : ∀ (x : E₂) (w : TangentSpace 𝓘(ℝ, E₂) x), ((finrank ℝ E₂ : ℝ) - 1) * 0 * ‖w‖ ^ 2 ≤
      (leviCivitaConnection 𝓘(ℝ, E₂) E₂).ricciTensor x w w := fun x w ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space]; simp
  have hF_cont : Continuous F := (continuous_norm.pow 2).add continuous_const
  have hF_meas := hF_cont.measurable; have hF0 : ∀ x, 0 ≤ F x := fun _ ↦ by positivity
  have hF_bdd : ∀ x : E₂, ∃ t ∈ 𝓝 x, Bornology.IsBounded (F '' t) := fun x ↦
    ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one,
      ((isCompact_closedBall x 1).image hF_cont).isBounded⟩
  have hcov := isRiemannianGaloisCovering_id_euclideanPlane
  have hlow := setAverage_ball_one_covering_ge hdim hRic hcov (q := (0 : E₂)) (p := (0 : E₂)) rfl
    hF_meas hF0 (integrableOn_ball_of_isLocallyBounded (I := 𝓘(ℝ, E₂)) hF_meas hF_bdd 0 3)
  obtain ⟨p', hp'_ball, hupp⟩ := exists_setAverage_ball_one_covering_le hdim hRic hcov
    (q := (0 : E₂)) (p := (0 : E₂)) rfl hF_meas hF0
    (integrableOn_ball_of_isLocallyBounded (I := 𝓘(ℝ, E₂)) hF_meas hF_bdd 0 4)
  rw [show finrank ℝ E₂ = 2 by simp] at hlow hupp
  have he₁_ne : (EuclideanSpace.single 0 (1 : ℝ) : E₂) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun v : E₂ ↦ v 0) h
  have hF_nonconst : ∃ x₁ x₂ : E₂, F x₁ ≠ F x₂ := ⟨0, EuclideanSpace.single 0 1,
    ne_of_lt (by dsimp [F]; rw [norm_zero]; nlinarith [norm_pos_iff.mpr he₁_ne])⟩
  have havg_pos : 0 < ⨍ x in ball (0 : E₂) 1, F x ∂vol₂ := by
    have hμ_pos : 0 < vol₂ (ball (0 : E₂) 1) := measure_ball_pos vol₂ 0 zero_lt_one
    have hint := integrableOn_ball_of_isLocallyBounded (I := 𝓘(ℝ, E₂)) hF_meas hF_bdd 0 1
    have h1_le : (1 : ℝ≥0∞) ≤ ⨍⁻ x in ball (0 : E₂) 1, ENNReal.ofReal (F x) ∂vol₂ := by
      rw [← setLAverage_one hμ_pos.ne' measure_ball_ne_top]
      refine setLAverage_mono_ae _ (Eventually.of_forall fun x ↦ ?_); rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by dsimp [F]; linarith [sq_nonneg ‖x‖])
    rw [setAverage_eq_toReal_setLAverage hF0 hint]; exact zero_lt_one.trans_le
      (by simpa using ENNReal.toReal_mono (setLAverage_ofReal_ne_top hF0 hint) h1_le)
  exact ⟨id, F, p', hcov, hF_nonconst, hp'_ball,
    mul_pos (coveringAverageLowerConst_pos (by omega) 0) havg_pos, hlow, hupp⟩
end Witnesses
end PaperLib.Manifold
