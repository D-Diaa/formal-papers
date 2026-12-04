/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Codimension-2 Null Loci, Weakly Holomorphic Subbundles, and Slope Stability

Foundations (under standard Lean axioms) for Mumford–Takemoto slope stability and the
Kobayashi–Hitchin subbundle
inequality on compact Kähler manifolds:
- Codimension-2 Hausdorff null loci (`IsCodimTwoNull`) and their zero Riemannian volume.
- Pointwise second fundamental form (`secondFundamentalFormAt`, `secondFundamentalFormNormSq`),
  Chern–Weil degrees and Mumford–Takemoto slopes (`kahlerBundleDegree`, `kahlerBundleSlope`,
  `kahlerSubbundleDegree`, `kahlerSubbundleSlope`), Uhlenbeck–Yau weakly holomorphic subbundles
  (`IsWeaklyHolomorphicSubbundle`), and slope semistability / stability / polystability
  (`IsKahlerSlopeSemistable`, `IsKahlerSlopeStable`, `IsKahlerSlopePolystable`).
- standard Lean axioms Einstein factor identity and Kobayashi–Hitchin subbundle inequality and
  equality
  characterization (`einstein_factor_eq_of_isHermitianEinstein`,
  `kahlerSubbundleSlope_eq_kahlerBundleSlope_sub_secondFundamentalForm`,
  `kahlerSubbundleSlope_le_kahlerBundleSlope_of_isHermitianEinstein`,
  `secondFundamentalFormNormSq_ae_eq_zero_of_kahlerSubbundleSlope_eq`).

## Main declarations

- `TauCeti.IsCodimTwoNull`, `TauCeti.secondFundamentalFormAt`,
  `TauCeti.secondFundamentalFormNormSq`, `TauCeti.kahlerBundleDegree`, `TauCeti.kahlerBundleSlope`,
  `TauCeti.IsWeaklyHolomorphicSubbundle`, `TauCeti.kahlerSubbundleDegree`,
  `TauCeti.kahlerSubbundleSlope`, `TauCeti.IsKahlerSlopeSemistable`,
  `TauCeti.IsKahlerSlopeStable`, `TauCeti.IsKahlerSlopePolystable`.
- `TauCeti.trace_eq_finrank_range_of_idempotent`,
  `TauCeti.einstein_factor_eq_of_isHermitianEinstein`,
  `TauCeti.kahlerSubbundleSlope_eq_kahlerBundleSlope_sub_secondFundamentalForm`,
  `TauCeti.kahlerSubbundleSlope_le_kahlerBundleSlope_of_isHermitianEinstein`,
  `TauCeti.secondFundamentalFormNormSq_ae_eq_zero_of_kahlerSubbundleSlope_eq`.
-/

@[expose] public section

open Bundle CovariantDerivative MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

/-! ### Codimension-2 null sets, weakly holomorphic subbundles, and slope stability -/

section CodimTwoNull

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A subset `Z ⊆ M` of a complex manifold is **codimension-2 Hausdorff null** if it is closed and
its image in every holomorphic chart has zero `(2 dim_ℂ M - 2)`-dimensional Hausdorff measure. -/
def IsCodimTwoNull (Z : Set M) : Prop :=
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  IsClosed Z ∧ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
    Measure.hausdorffMeasure ((2 * Module.finrank ℂ E - 2 : ℕ) : ℝ) (e '' (Z ∩ e.source)) = 0

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Characterization of `TauCeti.IsCodimTwoNull`. -/
@[simp, grind =]
theorem isCodimTwoNull_iff {Z : Set M} :
    IsCodimTwoNull E M Z ↔
      let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      IsClosed Z ∧ ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M,
        Measure.hausdorffMeasure ((2 * Module.finrank ℂ E - 2 : ℕ) : ℝ)
          (e '' (Z ∩ e.source)) = 0 := Iff.rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The empty set is codimension-2 Hausdorff null on every complex manifold. -/
theorem isCodimTwoNull_empty : IsCodimTwoNull E M ∅ := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  exact ⟨isClosed_empty, fun e _ ↦ by simp⟩

omit [FiniteDimensional ℂ E] in
/-- On a complex curve (`Module.finrank ℂ E = 1`), the only codimension-2 Hausdorff null set is the
empty set, so weakly holomorphic subbundles reduce automatically to global smooth holomorphic
subbundles. -/
theorem isCodimTwoNull_iff_eq_empty_of_finrank_eq_one (hdim : Module.finrank ℂ E = 1) (Z : Set M) :
    IsCodimTwoNull E M Z ↔ Z = ∅ := by
  refine ⟨fun hZ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ h ▸ isCodimTwoNull_empty E M⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have h0 := hZ.2 (chartAt E x) (IsManifold.subset_maximalAtlas (chart_mem_atlas E x))
  rw [hdim] at h0; simp only [mul_one, tsub_self, Nat.cast_zero] at h0
  have hne : (chartAt E x '' (Z ∩ (chartAt E x).source)).Nonempty :=
    ⟨chartAt E x x, x, ⟨hx, mem_chart_source E x⟩, rfl⟩
  have h1 : (1 : ENNReal) ≤
      Measure.hausdorffMeasure 0 (chartAt E x '' (Z ∩ (chartAt E x).source)) :=
    Measure.one_le_hausdorffMeasure_zero_of_nonempty hne
  rw [h0] at h1; exact not_le_of_gt zero_lt_one h1

variable {E M}

/-- Every codimension-2 Hausdorff null set on a Kähler manifold has zero Riemannian volume. -/
theorem IsCodimTwoNull.riemannianVolume_eq_zero [LindelofSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) {Z : Set M} (hZ : IsCodimTwoNull E M Z) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)
      (WithMetric.ofWithMetric ⁻¹' Z) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hnull : IsNullSet 𝓘(ℝ, E)
      (WithMetric.ofWithMetric ⁻¹' Z : Set (WithMetric hσ.toContMDiffRiemannianMetric)) := by
    rw [isNullSet_iff]; intro α μ _
    have hH := hZ.2 (chartAt E α.ofWithMetric)
      (IsManifold.subset_maximalAtlas (chart_mem_atlas E α.ofWithMetric))
    have hle : ((2 * Module.finrank ℂ E - 2 : ℕ) : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
      have hr : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
        simpa [Complex.finrank_real_complex] using (Module.finrank_mul_finrank ℝ ℂ E).symm
      rw [hr]; exact Nat.cast_le.mpr (Nat.sub_le _ _)
    have htop : Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)
        ((chartAt E α.ofWithMetric) '' (Z ∩ (chartAt E α.ofWithMetric).source)) = 0 :=
      le_antisymm ((Measure.hausdorffMeasure_mono hle _).trans hH.le) zero_le
    have hμH : μ ((chartAt E α.ofWithMetric) '' (Z ∩ (chartAt E α.ofWithMetric).source)) = 0 :=
      Measure.absolutelyContinuous_isAddHaarMeasure μ
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ)) htop
    have him : (extChartAt 𝓘(ℝ, E) α) ''
        ((WithMetric.ofWithMetric ⁻¹' Z) ∩ (extChartAt 𝓘(ℝ, E) α).source) =
        (chartAt E α.ofWithMetric) '' (Z ∩ (chartAt E α.ofWithMetric).source) := by
      ext y; constructor
      · rintro ⟨x, ⟨hxZ, hxs⟩, rfl⟩
        exact ⟨x.ofWithMetric, ⟨hxZ, by simpa [extChartAt_source] using hxs⟩,
          by simp [extChartAt]⟩
      · rintro ⟨x, ⟨hxZ, hxs⟩, rfl⟩
        exact ⟨WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x,
          ⟨hxZ, by simpa [extChartAt_source] using hxs⟩, by simp [extChartAt]⟩
    rwa [him]
  exact hnull.riemannianVolume_eq_zero

end CodimTwoNull

section StabilityAndKobayashi

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- Pointwise second fundamental form `β_P(x)(v)(w) = (1 - P_x) (∇_v (P ∘ extend w))` of a family
of bundle projections `P` with respect to `cov`. -/
def secondFundamentalFormAt (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (P : Π y : M, V y →L[ℂ] V y) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (w : V x) : V x :=
  let s : Π y : M, V y := fun y ↦ P y (FiberBundle.extend F w y)
  cov s x v - P x (cov s x v)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [VectorBundle ℝ F V] in
/-- Definitional characterization of `secondFundamentalFormAt`. -/
theorem secondFundamentalFormAt_def (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (P : Π y : M, V y →L[ℂ] V y) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    secondFundamentalFormAt cov P x v w =
      cov (fun y ↦ P y (FiberBundle.extend F w y)) x v -
        P x (cov (fun y ↦ P y (FiberBundle.extend F w y)) x v) := rfl

/-- Pointwise squared Hilbert–Schmidt norm `‖β_P(x)‖²` of the second fundamental form of `P`,
matching the Kobayashi–Griffiths subbundle curvature deficit in `HermitianYangMills.lean`. -/
def secondFundamentalFormNormSq [VectorBundle ℂ F V] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) (P : Π y : M, V y →L[ℂ] V y) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hσ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hσ x
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (V x) := h.complexInnerProductSpace hI x
  have : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  let e := stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)
  let b := stdOrthonormalBasis ℂ (V x)
  ∑ j, ∑ α,
    (‖secondFundamentalFormAt cov P x (e α) (P x (b j))‖ ^ 2 +
      ‖secondFundamentalFormAt cov P x
        (SmoothAlmostComplexStructure.ofComplexManifold E M x (e α)) (P x (b j))‖ ^ 2)

/-- `secondFundamentalFormNormSq` is everywhere nonnegative. -/
theorem secondFundamentalFormNormSq_nonneg [VectorBundle ℂ F V] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) (P : Π y : M, V y →L[ℂ] V y) (x : M) :
    0 ≤ secondFundamentalFormNormSq hσ h hI cov P x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- If the pointwise second fundamental form vanishes at `x`, then `secondFundamentalFormNormSq`
vanishes at `x`. -/
theorem secondFundamentalFormNormSq_eq_zero_of_eq_zero [VectorBundle ℂ F V] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) (P : Π y : M, V y →L[ℂ] V y) (x : M)
    (hβ : ∀ (v : TangentSpace 𝓘(ℝ, E) x) (w : V x), secondFundamentalFormAt cov P x v w = 0) :
    secondFundamentalFormNormSq hσ h hI cov P x = 0 := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  dsimp only [secondFundamentalFormNormSq]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [hβ, hβ]; simp [norm_zero]

/-- The Chern–Weil `σ`-degree of a holomorphic vector bundle `V` with smooth connection `cov` on a
Kähler manifold `(M, σ)`: `deg_σ(V, cov) = (2π)⁻¹ ∫_M Re tr_ℂ(i Λ_σ F_cov) dV_σ`. -/
def kahlerBundleDegree [T2Space M] [LindelofSpace M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
    (hσ : σ.IsKahler E) (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (2 * Real.pi)⁻¹ *
    ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
      (LinearMap.trace ℂ (V x.ofWithMetric) (kahlerCurvatureEnd hσ cov x.ofWithMetric)).re
      ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

/-- Definitional unfolding of `TauCeti.kahlerBundleDegree`. -/
theorem kahlerBundleDegree_def [T2Space M] [LindelofSpace M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (hσ : σ.IsKahler E)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞] :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    kahlerBundleDegree hσ cov =
      (2 * Real.pi)⁻¹ *
        ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
          (LinearMap.trace ℂ (V x.ofWithMetric) (kahlerCurvatureEnd hσ cov x.ofWithMetric)).re
          ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := rfl

/-- The Mumford–Takemoto `σ`-slope `μ_σ(V, cov) = deg_σ(V, cov) / rk_ℂ(V)`. -/
def kahlerBundleSlope [T2Space M] [LindelofSpace M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
    (hσ : σ.IsKahler E) (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    [ContMDiffCovariantDerivative cov ∞] : ℝ :=
  kahlerBundleDegree hσ cov / (Module.finrank ℂ F : ℝ)

/-- Definitional unfolding of `TauCeti.kahlerBundleSlope`. -/
theorem kahlerBundleSlope_def [T2Space M] [LindelofSpace M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (hσ : σ.IsKahler E)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞] :
    kahlerBundleSlope hσ cov = kahlerBundleDegree hσ cov / (Module.finrank ℂ F : ℝ) := rfl

/-- If `kahlerCurvatureEnd hσ cov` vanishes identically, then `kahlerBundleSlope hσ cov = 0`. -/
theorem kahlerBundleSlope_eq_zero_of_curv_eq_zero [T2Space M] [LindelofSpace M]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (hσ : σ.IsKahler E)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (hcurv : ∀ x : M, kahlerCurvatureEnd hσ cov x = 0) :
    kahlerBundleSlope hσ cov = 0 := by
  simp [kahlerBundleSlope, kahlerBundleDegree, hcurv]

variable [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]

/-- An **admissible Uhlenbeck–Yau weakly holomorphic subbundle** of proper rank `0 < p < rk_ℂ(V)`
defined off a closed codimension-2 Hausdorff null singular locus `Z ⊆ M`: a smooth Hermitian
orthogonal projection `P` of constant rank `p` on `Zᶜ`, satisfying `(1 - P) ∘ ∂bar_V ∘ P = 0` on
`Zᶜ` and finite `L²` second fundamental form (`W^{1,2}`). -/
def IsWeaklyHolomorphicSubbundle [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ) : Prop :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  IsCodimTwoNull E M Z ∧ 0 < p ∧ p < Module.finrank ℂ F ∧
    (∀ s : Π y : M, V y,
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) Zᶜ →
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ P y (s y))) Zᶜ) ∧
    (∀ x ∈ Zᶜ, ∀ u : V x, P x (P x u) = P x u) ∧
    (∀ x ∈ Zᶜ, ∀ u w : V x,
      (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
       let _ := h.complexInnerProductSpace hI x
       inner ℂ (P x u) w = inner ℂ u (P x w))) ∧
    (∀ x ∈ Zᶜ, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = p) ∧
    (∀ x ∈ Zᶜ, ∀ s : Π y : M, V y,
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
      ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (1 - P x) (holomorphicDbar E F V (fun y ↦ P y (s y)) x v) = 0) ∧
    IntegrableOn (fun x : WithMetric hσ.toContMDiffRiemannianMetric ↦
        secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric)
      (WithMetric.ofWithMetric ⁻¹' Zᶜ)
      (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

/-- Definitional characterization of `TauCeti.IsWeaklyHolomorphicSubbundle`. -/
theorem isWeaklyHolomorphicSubbundle_iff [LindelofSpace M] {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ} :
    IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p ↔
      have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      IsCodimTwoNull E M Z ∧ 0 < p ∧ p < Module.finrank ℂ F ∧
        (∀ s : Π y : M, V y,
          ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) Zᶜ →
          ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ P y (s y))) Zᶜ) ∧
        (∀ x ∈ Zᶜ, ∀ u : V x, P x (P x u) = P x u) ∧
        (∀ x ∈ Zᶜ, ∀ u w : V x,
          (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
           let _ := h.complexInnerProductSpace hI x
           inner ℂ (P x u) w = inner ℂ u (P x w))) ∧
        (∀ x ∈ Zᶜ, Module.finrank ℂ (LinearMap.range (P x).toLinearMap) = p) ∧
        (∀ x ∈ Zᶜ, ∀ s : Π y : M, V y,
          MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
          ∀ v : TangentSpace 𝓘(ℝ, E) x,
            (1 - P x) (holomorphicDbar E F V (fun y ↦ P y (s y)) x v) = 0) ∧
        IntegrableOn (fun x : WithMetric hσ.toContMDiffRiemannianMetric ↦
            secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric)
          (WithMetric.ofWithMetric ⁻¹' Zᶜ)
          (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := Iff.rfl

/-- The singular locus `Z` of a weakly holomorphic subbundle is codimension-2 Hausdorff null. -/
theorem IsWeaklyHolomorphicSubbundle.isCodimTwoNull [LindelofSpace M] {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p) : IsCodimTwoNull E M Z := hW.1

/-- An admissible weakly holomorphic subbundle has positive rank `0 < p`. -/
theorem IsWeaklyHolomorphicSubbundle.rank_pos [LindelofSpace M] {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p) : 0 < p := hW.2.1

/-- An admissible weakly holomorphic subbundle has proper rank `p < Module.finrank ℂ F`. -/
theorem IsWeaklyHolomorphicSubbundle.rank_lt [LindelofSpace M] {hσ : σ.IsKahler E}
    {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p) : p < Module.finrank ℂ F := hW.2.2.1

variable [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]

/-- The Chern–Weil degree of a weakly holomorphic subbundle `P` off `Z`, given by the
Kobayashi–Griffiths formula `(2π)⁻¹ ∫_{Zᶜ} (Re tr_ℂ(P ∘ i Λ_σ F_cov) - ‖β_P‖²) dV_σ`. -/
def kahlerSubbundleDegree [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) : ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (2 * Real.pi)⁻¹ *
    ∫ x in WithMetric.ofWithMetric ⁻¹' Zᶜ,
      ((LinearMap.trace ℂ (V x.ofWithMetric)
          ((P x.ofWithMetric).toLinearMap.comp (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re -
        secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric)
      ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- Definitional unfolding of `TauCeti.kahlerSubbundleDegree`. -/
theorem kahlerSubbundleDegree_def [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    kahlerSubbundleDegree hσ h hI cov Z P =
      (2 * Real.pi)⁻¹ *
        ∫ x in WithMetric.ofWithMetric ⁻¹' Zᶜ,
          ((LinearMap.trace ℂ (V x.ofWithMetric)
              ((P x.ofWithMetric).toLinearMap.comp (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re -
            secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric)
          ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := rfl

/-- The Mumford–Takemoto `σ`-slope `μ_σ(P) = deg_σ(P) / p` of a rank-`p` weakly holomorphic
subbundle `P`. -/
def kahlerSubbundleSlope [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ) : ℝ :=
  kahlerSubbundleDegree hσ h hI cov Z P / (p : ℝ)

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- Definitional unfolding of `TauCeti.kahlerSubbundleSlope`. -/
theorem kahlerSubbundleSlope_def [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ) :
    kahlerSubbundleSlope hσ h hI cov Z P p =
      kahlerSubbundleDegree hσ h hI cov Z P / (p : ℝ) := rfl

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- If both `kahlerCurvatureEnd hσ cov` and `secondFundamentalFormNormSq` vanish everywhere, then
`kahlerSubbundleSlope` vanishes. -/
theorem kahlerSubbundleSlope_eq_zero_of_curv_eq_zero [LindelofSpace M] (hσ : σ.IsKahler E)
    (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
    (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ)
    (hcurv : ∀ x : M, kahlerCurvatureEnd hσ cov x = 0)
    (hβ : ∀ x : M, secondFundamentalFormNormSq hσ h hI cov P x = 0) :
    kahlerSubbundleSlope hσ h hI cov Z P p = 0 := by
  simp [kahlerSubbundleSlope, kahlerSubbundleDegree, hcurv, hβ]

variable (F V) in
/-- **Mumford–Takemoto `σ`-slope semistability**: for every smooth Hermitian metric `(h, hI)` with
smooth Chern connection `cov`, every admissible weakly holomorphic subbundle `(Z, P, p)` satisfies
`μ_σ(P) ≤ μ_σ(V)`. -/
def IsKahlerSlopeSemistable [LindelofSpace M] (hσ : σ.IsKahler E) : Prop :=
  ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
    IsBundleChernConnection E F V h hI cov →
    ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
      IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p →
      kahlerSubbundleSlope hσ h hI cov Z P p ≤ kahlerBundleSlope hσ cov

/-- Definitional characterization of `TauCeti.IsKahlerSlopeSemistable`. -/
theorem isKahlerSlopeSemistable_iff [LindelofSpace M] {hσ : σ.IsKahler E} :
    IsKahlerSlopeSemistable F V hσ ↔
      ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
        (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
        (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
        IsBundleChernConnection E F V h hI cov →
        ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
          IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p →
          kahlerSubbundleSlope hσ h hI cov Z P p ≤ kahlerBundleSlope hσ cov := Iff.rfl

variable (F V) in
/-- **Mumford–Takemoto `σ`-slope stability**: for every smooth Hermitian metric `(h, hI)` with
smooth Chern connection `cov`, every admissible weakly holomorphic subbundle `(Z, P, p)` satisfies
`μ_σ(P) < μ_σ(V)`. -/
def IsKahlerSlopeStable [LindelofSpace M] (hσ : σ.IsKahler E) : Prop :=
  ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
    IsBundleChernConnection E F V h hI cov →
    ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
      IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p →
      kahlerSubbundleSlope hσ h hI cov Z P p < kahlerBundleSlope hσ cov

/-- Definitional characterization of `TauCeti.IsKahlerSlopeStable`. -/
theorem isKahlerSlopeStable_iff [LindelofSpace M] {hσ : σ.IsKahler E} :
    IsKahlerSlopeStable F V hσ ↔
      ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
        (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
        (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
        IsBundleChernConnection E F V h hI cov →
        ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
          IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p →
          kahlerSubbundleSlope hσ h hI cov Z P p < kahlerBundleSlope hσ cov := Iff.rfl

variable (F V) in
/-- **Mumford–Takemoto `σ`-slope polystability**: `V` is `σ`-slope semistable and decomposes as a
finite holomorphic direct sum `V = ⨁_{j=1}^m V_j` (given by global smooth holomorphic idempotent
projections `Q_j`) of slope-stable holomorphic summands of positive ranks `r_j` with equal slope
`μ_σ(V_j) = μ_σ(V)`. -/
def IsKahlerSlopePolystable [LindelofSpace M] (hσ : σ.IsKahler E) : Prop :=
  IsKahlerSlopeSemistable F V hσ ∧
    ∃ (m : ℕ) (r : Fin m → ℕ) (Q : Fin m → Π x : M, V x →L[ℂ] V x),
      (∀ j, 0 < r j) ∧ (∑ j : Fin m, r j = Module.finrank ℂ F) ∧
      (∀ j (s : Π y : M, V y),
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) →
        ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun x ↦ Q j x (s x)))) ∧
      (∀ j x u, Q j x (Q j x u) = Q j x u) ∧
      (∀ j k, j ≠ k → ∀ x u, Q j x (Q k x u) = 0) ∧
      (∀ x u, ∑ j : Fin m, Q j x u = u) ∧
      (∀ j x, Module.finrank ℂ (LinearMap.range (Q j x).toLinearMap) = r j) ∧
      (∀ j x (s : Π y : M, V y),
        MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
        ∀ v : TangentSpace 𝓘(ℝ, E) x,
          holomorphicDbar E F V (fun y ↦ Q j y (s y)) x v =
            Q j x (holomorphicDbar E F V s x v)) ∧
      ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
        (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
        (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
        IsBundleChernConnection E F V h hI cov →
        (∀ j x u w,
          (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
           let _ := h.complexInnerProductSpace hI x
           inner ℂ (Q j x u) w = inner ℂ u (Q j x w))) →
        ∀ j,
          (have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
           ((2 * Real.pi)⁻¹ *
             ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
               (LinearMap.trace ℂ (V x.ofWithMetric)
                 ((Q j x.ofWithMetric).toLinearMap.comp
                   (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re
               ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))) /
             (r j : ℝ) = kahlerBundleSlope hσ cov) ∧
          ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
            IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p → p < r j →
            (∀ x ∈ Zᶜ, ∀ u, P x (Q j x u) = P x u ∧ Q j x (P x u) = P x u) →
            kahlerSubbundleSlope hσ h hI cov Z P p < kahlerBundleSlope hσ cov

/-- Definitional characterization of `TauCeti.IsKahlerSlopePolystable`. -/
theorem isKahlerSlopePolystable_iff [LindelofSpace M] {hσ : σ.IsKahler E} :
    IsKahlerSlopePolystable F V hσ ↔
      IsKahlerSlopeSemistable F V hσ ∧
        ∃ (m : ℕ) (r : Fin m → ℕ) (Q : Fin m → Π x : M, V x →L[ℂ] V x),
          (∀ j, 0 < r j) ∧ (∑ j : Fin m, r j = Module.finrank ℂ F) ∧
          (∀ j (s : Π y : M, V y),
            ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) →
            ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun x ↦ Q j x (s x)))) ∧
          (∀ j x u, Q j x (Q j x u) = Q j x u) ∧
          (∀ j k, j ≠ k → ∀ x u, Q j x (Q k x u) = 0) ∧
          (∀ x u, ∑ j : Fin m, Q j x u = u) ∧
          (∀ j x, Module.finrank ℂ (LinearMap.range (Q j x).toLinearMap) = r j) ∧
          (∀ j x (s : Π y : M, V y),
            MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% s) x →
            ∀ v : TangentSpace 𝓘(ℝ, E) x,
              holomorphicDbar E F V (fun y ↦ Q j y (s y)) x v =
                Q j x (holomorphicDbar E F V s x v)) ∧
          ∀ (h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
            (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
            (cov : CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞],
            IsBundleChernConnection E F V h hI cov →
            (∀ j x u w,
              (let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
               let _ := h.complexInnerProductSpace hI x
               inner ℂ (Q j x u) w = inner ℂ u (Q j x w))) →
            ∀ j,
              (have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
               ((2 * Real.pi)⁻¹ *
                 ∫ x : WithMetric hσ.toContMDiffRiemannianMetric,
                   (LinearMap.trace ℂ (V x.ofWithMetric)
                     ((Q j x.ofWithMetric).toLinearMap.comp
                       (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re
                   ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric))) /
                 (r j : ℝ) = kahlerBundleSlope hσ cov) ∧
              ∀ (Z : Set M) (P : Π x : M, V x →L[ℂ] V x) (p : ℕ),
                IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p → p < r j →
                (∀ x ∈ Zᶜ, ∀ u, P x (Q j x u) = P x u ∧ Q j x (P x u) = P x u) →
                kahlerSubbundleSlope hσ h hI cov Z P p < kahlerBundleSlope hσ cov := Iff.rfl

/-- Every `σ`-slope-stable holomorphic vector bundle is `σ`-slope semistable. -/
theorem IsKahlerSlopeStable.isKahlerSlopeSemistable [LindelofSpace M] {hσ : σ.IsKahler E}
    (h : IsKahlerSlopeStable F V hσ) : IsKahlerSlopeSemistable F V hσ :=
  fun m hI cov _ hC Z P p hW ↦ (h m hI cov hC Z P p hW).le

/-- Every `σ`-slope-polystable holomorphic vector bundle is `σ`-slope semistable. -/
theorem IsKahlerSlopePolystable.isKahlerSlopeSemistable [LindelofSpace M] {hσ : σ.IsKahler E}
    (h : IsKahlerSlopePolystable F V hσ) : IsKahlerSlopeSemistable F V hσ := h.1

/-- Every nonzero-rank `σ`-slope-stable holomorphic vector bundle is `σ`-slope polystable. -/
theorem IsKahlerSlopeStable.isKahlerSlopePolystable [LindelofSpace M] {hσ : σ.IsKahler E}
    (hr : 0 < Module.finrank ℂ F) (h : IsKahlerSlopeStable F V hσ) :
    IsKahlerSlopePolystable F V hσ := by
  refine ⟨h.isKahlerSlopeSemistable, 1, fun _ ↦ Module.finrank ℂ F,
    fun _ x ↦ ContinuousLinearMap.id ℂ (V x), fun _ ↦ hr, by simp, fun _ _ hs ↦ hs,
    fun _ _ _ ↦ rfl, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk, fun _ _ ↦ by simp,
    fun _ x ↦ ?_, fun _ _ _ _ _ ↦ rfl, fun m hI cov _ hC _ _ ↦ ⟨by simp [kahlerBundleSlope,
      kahlerBundleDegree], fun Z P p hW _ _ ↦ h m hI cov hC Z P p hW⟩⟩
  rw [show LinearMap.range (ContinuousLinearMap.id ℂ (V x)).toLinearMap = ⊤ from
    LinearMap.range_id, finrank_top]
  exact ((trivializationAt F V x).linearEquivAt ℂ x (mem_baseSet_trivializationAt F V x)).finrank_eq

/-- Every holomorphic line bundle (`Module.finrank ℂ F = 1`) is automatically `σ`-slope stable. -/
theorem isKahlerSlopeStable_of_finrank_eq_one [LindelofSpace M] (hσ : σ.IsKahler E)
    (h1 : Module.finrank ℂ F = 1) : IsKahlerSlopeStable F V hσ :=
  fun _ _ _ _ _ _ _ _ hW ↦ by have := hW.rank_pos; have := hW.rank_lt; omega

/-- Every holomorphic line bundle (`Module.finrank ℂ F = 1`) is automatically `σ`-slope
polystable. -/
theorem isKahlerSlopePolystable_of_finrank_eq_one [LindelofSpace M] (hσ : σ.IsKahler E)
    (h1 : Module.finrank ℂ F = 1) : IsKahlerSlopePolystable F V hσ :=
  (isKahlerSlopeStable_of_finrank_eq_one hσ h1).isKahlerSlopePolystable (by omega)

/-- The trace of an idempotent endomorphism on a finite-dimensional complex vector space equals the
dimension of its range. -/
theorem trace_eq_finrank_range_of_idempotent {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (P : W →ₗ[ℂ] W) (hP : ∀ u, P (P u) = P u) :
    LinearMap.trace ℂ W P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  let R := LinearMap.range P; let K := LinearMap.ker P
  let e : W ≃ₗ[ℂ] R × K := LinearEquiv.ofLinearMap
    { toFun := fun u ↦ (⟨P u, u, rfl⟩, ⟨u - P u, by rw [LinearMap.mem_ker, map_sub, hP, sub_self]⟩)
      map_add' := fun u v ↦ by ext <;> simp [sub_eq_add_neg]; abel
      map_smul' := fun c u ↦ by ext <;> simp [smul_sub] }
    { toFun := fun p ↦ p.1.1 + p.2.1, map_add' := fun p q ↦ by simp; abel
      map_smul' := fun c p ↦ by simp }
    (LinearMap.ext fun ⟨⟨_, u, hu⟩, ⟨k, hk⟩⟩ ↦ by
      subst hu; ext <;> simp [hP, LinearMap.mem_ker.mp hk])
    (LinearMap.ext fun u ↦ by simp)
  have hconj : e.conj P = LinearMap.prodMap (LinearMap.id (R := ℂ) (M := R)) (0 : K →ₗ[ℂ] K) :=
    LinearMap.ext fun ⟨⟨_, u, hu⟩, ⟨k, hk⟩⟩ ↦ by
      subst hu; ext <;> simp [e, hP, LinearMap.mem_ker.mp hk]
  rw [← LinearMap.trace_conj' P e, hconj, LinearMap.trace_prodMap', LinearMap.trace_id, map_zero,
    add_zero]

omit [∀ x, ContinuousSMul ℂ (V x)] in
private theorem kahlerBundleSlope_eq_of_he [CompactSpace M] {hσ : σ.IsKahler E}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞] {γ : ℝ}
    (hr : 0 < Module.finrank ℂ F)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    kahlerBundleSlope hσ cov = (2 * Real.pi)⁻¹ * (riemannianTotalVolume 𝓘(ℝ, E)
      (WithMetric hσ.toContMDiffRiemannianMetric) * γ) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have htr (x : M) : (LinearMap.trace ℂ (V x) (kahlerCurvatureEnd hσ cov x)).re =
      (Module.finrank ℂ F : ℝ) * γ := by
    have : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
    have hfr := ((trivializationAt F V x).linearEquivAt ℂ x
      (mem_baseSet_trivializationAt F V x)).finrank_eq
    rw [hHE x, map_smul, LinearMap.trace_id, hfr, smul_eq_mul]; simp [mul_comm]
  rw [kahlerBundleSlope, kahlerBundleDegree]
  simp_rw [htr, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
  have hr_ne : (Module.finrank ℂ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- **standard Lean axioms Hermitian–Einstein factor formula**: if a smooth connection `cov`
satisfies
`i Λ_σ F_cov = γ • Id` on a compact nonempty Kähler manifold `(M, σ)` and
`0 < Module.finrank ℂ F`, then `γ = 2π μ_σ(V, cov) / Vol_σ(M)`. -/
theorem einstein_factor_eq_of_isHermitianEinstein [CompactSpace M] [Nonempty M]
    {hσ : σ.IsKahler E} {cov : CovariantDerivative 𝓘(ℝ, E) F V}
    [ContMDiffCovariantDerivative cov ∞] {γ : ℝ} (hr : 0 < Module.finrank ℂ F)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    γ = 2 * Real.pi * kahlerBundleSlope hσ cov /
      riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have : Nonempty (WithMetric hσ.toContMDiffRiemannianMetric) :=
    ⟨WithMetric.toWithMetric _ (Classical.arbitrary M)⟩
  have hvol_ne : riemannianTotalVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric) ≠ 0 :=
    riemannianTotalVolume_pos.ne'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [kahlerBundleSlope_eq_of_he hr hHE]; field_simp

/-- **standard Lean axioms Kobayashi–Hitchin slope-deficit identity**: on a compact Kähler
manifold `(M, σ)`,
if a smooth connection `cov` satisfies `i Λ_σ F_cov = γ • Id`, then every admissible weakly
holomorphic subbundle `(Z, P, p)` satisfies
`μ_σ(P) = μ_σ(V) - (2π p)⁻¹ ∫_{Zᶜ} ‖β_P‖² dV_σ`. -/
theorem kahlerSubbundleSlope_eq_kahlerBundleSlope_sub_secondFundamentalForm
    [CompactSpace M] {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞] {γ : ℝ}
    (hr : 0 < Module.finrank ℂ F)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    kahlerSubbundleSlope hσ h hI cov Z P p = kahlerBundleSlope hσ cov -
      (2 * Real.pi * (p : ℝ))⁻¹ *
        ∫ x in WithMetric.ofWithMetric ⁻¹' Zᶜ,
          secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric
        ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let μ := riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)
  let S : Set (WithMetric hσ.toContMDiffRiemannianMetric) := WithMetric.ofWithMetric ⁻¹' Zᶜ
  have hSc : Sᶜ = WithMetric.ofWithMetric ⁻¹' Z := by ext x; simp [S]
  have hcont : Continuous (WithMetric.ofWithMetric :
      WithMetric hσ.toContMDiffRiemannianMetric → M) := WithMetric.continuous_ofWithMetric
  have hμS : μ.real S = riemannianTotalVolume 𝓘(ℝ, E)
      (WithMetric hσ.toContMDiffRiemannianMetric) := by
    rw [riemannianTotalVolume_def, Measure.real, Measure.real]; congr 1
    have hmSc : MeasurableSet Sᶜ := by rw [hSc]; exact (hW.1.1.preimage hcont).measurableSet
    rw [← Set.union_compl_self S, measure_union disjoint_compl_right hmSc, hSc,
      hW.1.riemannianVolume_eq_zero hσ, add_zero]
  have htr_sub (x : WithMetric hσ.toContMDiffRiemannianMetric) (hx : x ∈ S) :
      (LinearMap.trace ℂ (V x.ofWithMetric)
        ((P x.ofWithMetric).toLinearMap.comp (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re =
        γ * (p : ℝ) := by
    have : FiniteDimensional ℂ (V x.ofWithMetric) :=
      VectorBundle.finiteDimensional ℂ F V x.ofWithMetric
    rw [hHE x.ofWithMetric, LinearMap.comp_smul, LinearMap.comp_id, map_smul,
      trace_eq_finrank_range_of_idempotent (P x.ofWithMetric).toLinearMap (hW.2.2.2.2.1 _ hx),
      hW.2.2.2.2.2.2.1 _ hx, smul_eq_mul]; simp
  have hmS : MeasurableSet S := (hW.1.1.isOpen_compl.preimage hcont).measurableSet
  have hint_c : IntegrableOn (fun _ : WithMetric hσ.toContMDiffRiemannianMetric ↦ γ * (p : ℝ))
      S μ := integrableOn_const (hs := measure_ne_top μ S)
  have hint_tr := hint_c.congr_fun (fun x hx ↦ (htr_sub x hx).symm) hmS
  have htr_int : ∫ x in S,
      (LinearMap.trace ℂ (V x.ofWithMetric)
        ((P x.ofWithMetric).toLinearMap.comp (kahlerCurvatureEnd hσ cov x.ofWithMetric))).re ∂μ =
      riemannianTotalVolume 𝓘(ℝ, E)
        (WithMetric hσ.toContMDiffRiemannianMetric) * (γ * (p : ℝ)) := by
    rw [setIntegral_congr_fun hmS htr_sub, setIntegral_const, smul_eq_mul, hμS]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hW.rank_pos.ne'
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [kahlerSubbundleSlope, kahlerSubbundleDegree, integral_sub hint_tr hW.2.2.2.2.2.2.2.2,
    htr_int, kahlerBundleSlope_eq_of_he hr hHE]
  field_simp [hp_ne, hpi_ne]; rfl

/-- **standard Lean axioms Kobayashi–Hitchin subbundle inequality**: on a compact Kähler
manifold `(M, σ)`, if
a smooth connection `cov` on `V` satisfies the Hermitian–Einstein equation `i Λ_σ F_cov = γ • Id`,
then every admissible weakly holomorphic subbundle `(Z, P, p)` satisfies `μ_σ(P) ≤ μ_σ(V)`. -/
theorem kahlerSubbundleSlope_le_kahlerBundleSlope_of_isHermitianEinstein [CompactSpace M]
    {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞] {γ : ℝ}
    (hr : 0 < Module.finrank ℂ F)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p) :
    kahlerSubbundleSlope hσ h hI cov Z P p ≤ kahlerBundleSlope hσ cov := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  rw [kahlerSubbundleSlope_eq_kahlerBundleSlope_sub_secondFundamentalForm hr hHE hW]
  have hnn : 0 ≤ ∫ x in WithMetric.ofWithMetric ⁻¹' Zᶜ,
      secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric
      ∂(riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)) :=
    integral_nonneg fun x ↦ secondFundamentalFormNormSq_nonneg hσ h hI cov P x.ofWithMetric
  have hcoeff : 0 ≤ (2 * Real.pi * (p : ℝ))⁻¹ := by positivity
  exact sub_le_self _ (mul_nonneg hcoeff hnn)

/-- **standard Lean axioms Kobayashi–Hitchin equality characterization**: when a weakly
holomorphic subbundle
`(Z, P, p)` of a Hermitian–Einstein bundle attains equality `μ_σ(P) = μ_σ(V)`, its squared second
fundamental form vanishes almost everywhere on `Zᶜ`. -/
theorem secondFundamentalFormNormSq_ae_eq_zero_of_kahlerSubbundleSlope_eq [CompactSpace M]
    {hσ : σ.IsKahler E} {h : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {cov : CovariantDerivative 𝓘(ℝ, E) F V} [ContMDiffCovariantDerivative cov ∞] {γ : ℝ}
    (hr : 0 < Module.finrank ℂ F)
    (hHE : ∀ x : M, kahlerCurvatureEnd hσ cov x = (γ : ℂ) • LinearMap.id)
    {Z : Set M} {P : Π x : M, V x →L[ℂ] V x} {p : ℕ}
    (hW : IsWeaklyHolomorphicSubbundle hσ h hI cov Z P p)
    (heq : kahlerSubbundleSlope hσ h hI cov Z P p = kahlerBundleSlope hσ cov) :
    have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    (fun x : WithMetric hσ.toContMDiffRiemannianMetric ↦
        secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric) =ᵐ[
      (riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)).restrict
        (WithMetric.ofWithMetric ⁻¹' Zᶜ)] 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  dsimp only
  let μ := riemannianVolume 𝓘(ℝ, E) (WithMetric hσ.toContMDiffRiemannianMetric)
  let S : Set (WithMetric hσ.toContMDiffRiemannianMetric) := WithMetric.ofWithMetric ⁻¹' Zᶜ
  let g : WithMetric hσ.toContMDiffRiemannianMetric → ℝ :=
    fun x ↦ secondFundamentalFormNormSq hσ h hI cov P x.ofWithMetric
  have hdiff : kahlerSubbundleSlope hσ h hI cov Z P p = kahlerBundleSlope hσ cov -
      (2 * Real.pi * (p : ℝ))⁻¹ * ∫ x in S, g x ∂μ :=
    kahlerSubbundleSlope_eq_kahlerBundleSlope_sub_secondFundamentalForm hr hHE hW
  have hcoeff_pos : 0 < (2 * Real.pi * (p : ℝ))⁻¹ := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hW.rank_pos
    positivity
  have hmul0 : (2 * Real.pi * (p : ℝ))⁻¹ * ∫ x in S, g x ∂μ = 0 :=
    sub_eq_self.mp (hdiff.symm.trans heq)
  have hint0 : ∫ x in S, g x ∂μ = 0 := (mul_eq_zero.mp hmul0).resolve_left hcoeff_pos.ne'
  have hint : Integrable g (μ.restrict S) := hW.2.2.2.2.2.2.2.2
  have hnn : 0 ≤ g := fun x ↦ secondFundamentalFormNormSq_nonneg hσ h hI cov P x.ofWithMetric
  exact (integral_eq_zero_iff_of_nonneg (f := g) hnn hint).mp hint0

end StabilityAndKobayashi

end TauCeti
end
