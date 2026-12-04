module

public import PaperLib.Analysis.Sobolev.Stratified.Calculus
public import PaperLib.Analysis.SubLaplacian.Basic
public import PaperLib.Geometry.Finsler.AlphaBeta
public import PaperLib.Geometry.Finsler.Basic
public import PaperLib.Geometry.Finsler.DualCalculus
public import PaperLib.Geometry.Finsler.Duality
public import PaperLib.Geometry.Finsler.Laplacian
public import PaperLib.Geometry.Finsler.ManifoldMetric
public import PaperLib.Geometry.Finsler.NormalComparison
public import PaperLib.Geometry.Finsler.Reversibility
public import PaperLib.Geometry.Finsler.VolumeDensity
public import PaperLib.Geometry.Finsler.WeightedRicci
public import PaperLib.Geometry.SubRiemannian.CarnotGroup
public import PaperLib.Geometry.SubRiemannian.CarnotHom
public import PaperLib.Geometry.SubRiemannian.ChowRashevsky
public import PaperLib.Geometry.SubRiemannian.FrameMetric
public import PaperLib.Geometry.SubRiemannian.HeisenbergMetric
public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import PaperLib.Geometry.SubRiemannian.PansuRademacher
public import PaperLib.Geometry.WeakFinsler.Basic
public import PaperLib.Geometry.WeakFinsler.PathLength
public import PaperLib.Geometry.WeakFinsler.WeakLength
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Topology.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Sub-Riemannian and Finsler Metric Comparison

Unified comparison bridges connecting bracket-generating Carnot--Carathéodory geometry,
smooth Finsler structures and weak Finsler tangent unit balls, Riemannian Laplacian and
weighted Ricci lower bounds, generalized `(α, β)` normal comparison and Busemann--Hausdorff
rigidity, Carnot--Heisenberg Pansu differentiability, Heisenberg sub-Laplacian sign
conventions, and sub-Riemannian metric geometry under standard Lean axioms.

## Main declarations

- Section 1 (`PaperLib.Manifold`): finite Carnot--Carathéodory distance and energy for
  bracket-generating distributions, induced `MetricSpace` and `IsLengthSpace` structures,
  and a contact-versus-foliated contrast witness.
- Section 2 (`PaperLib.FinslerGeometry`): weak Finsler tangent unit balls
  `tangentUnitBallWeakFinsler`, convexity/openness/Lagrangian/length/distance bridges, reverse
  and Riemannian bridges, and an exact asymmetric Randers plane distance witness.
- Section 3 (`PaperLib.FinslerGeometry`): Riemannian gradient/Laplacian and weighted Ricci
  identifications, round-sphere specialization, and generalized `(α, β)` normal comparison
  and Busemann--Hausdorff rigidity summaries.
- Section 4 (`PaperLib.CarnotGroup`, `PaperLib.SubLaplacian`): Pansu differentiability of Carnot
  homomorphism perturbations and Heisenberg Lipschitz maps, sub-Laplacian sign and frame
  witnesses, and Heisenberg metric/dimension comparison.
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
open scoped Bundle ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

/-! ### 1. Bracket-Generating Sub-Riemannian Metric and Length Space -/

namespace PaperLib.Manifold

open _root_.Manifold

section BracketGeneratingMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M] [IsManifold I ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
private lemma pathELength_and_pathEEnergy_lt_top_of_contMDiff {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    pathELength I γ 0 1 < ⊤ ∧ pathEEnergy I γ 0 1 < ⊤ := by
  have hs_cont : Continuous (fun t : ℝ ↦
      (Bundle.TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) :
        TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_id, ?_⟩
    have heq : (fun t : ℝ ↦ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀
        (Bundle.TotalSpace.mk' ℝ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))).2) = fun _ ↦ (1 : ℝ) := by
      ext t
      rw [trivializationAt_model_space_apply]
      rfl
    exact heq ▸ continuousAt_const
  have htan : Continuous (tangentMap 𝓘(ℝ, ℝ) I γ) :=
    hγ.continuous_tangentMap (by simp)
  have hspeed_cont : Continuous (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖) :=
    ((TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
      (htan.comp hs_cont)).congr fun _ ↦ rfl
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    hspeed_cont.continuousOn
  set C : ℝ := ‖mfderiv 𝓘(ℝ, ℝ) I γ t₀ 1‖
  have hlen : pathELength I γ 0 1 ≤ ENNReal.ofReal C := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal C := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (ht₀ ht)
      _ = ENNReal.ofReal C := by simp
  have henergy : pathEEnergy I γ 0 1 ≤ ENNReal.ofReal C ^ 2 := by
    rw [pathEEnergy_def]
    calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ ^ 2
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal C ^ 2 := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          rw [← ofReal_norm]
          exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ht₀ ht)) 2
      _ = ENNReal.ofReal C ^ 2 := by simp
  exact ⟨hlen.trans_lt ENNReal.ofReal_lt_top,
    henergy.trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)⟩

/-- On a connected boundaryless smooth Riemannian manifold with a bracket-generating horizontal
distribution `D`, the Carnot--Carathéodory extended distance is finite everywhere. -/
theorem carnotCaratheodoryEDist_lt_top_of_isBracketGenerating [T2Space M] [ConnectedSpace M]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D)
    (x y : M) : carnotCaratheodoryEDist I D x y < ⊤ := by
  have hy : y ∈ smoothHorizontalOrbit I D x := by
    rw [chow_rashevsky_smoothHorizontalOrbit hD x]
    exact mem_univ y
  obtain ⟨γ, h0, h1, hγ, hhor⟩ := mem_smoothHorizontalOrbit.mp hy
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (hγ.of_le (by simp)).contMDiffOn
  have hhorOn : IsHorizontalCurveOn I D γ (Icc 0 1) :=
    hhor.isHorizontalCurveOn (hγ.mdifferentiable (by simp)) (Icc 0 1)
  have hlen := (pathELength_and_pathEEnergy_lt_top_of_contMDiff hγ).1
  exact (carnotCaratheodoryEDist_le_pathELength hγ1 hhorOn h0 h1 zero_le_one).trans_lt hlen

/-- Finiteness (`≠ ⊤`) of the Carnot--Carathéodory extended distance for a bracket-generating
distribution on a connected boundaryless smooth Riemannian manifold. -/
theorem carnotCaratheodoryEDist_ne_top_of_isBracketGenerating [T2Space M] [ConnectedSpace M]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D)
    (x y : M) : carnotCaratheodoryEDist I D x y ≠ ⊤ :=
  (carnotCaratheodoryEDist_lt_top_of_isBracketGenerating hD x y).ne

/-- On a connected boundaryless smooth Riemannian manifold with a bracket-generating horizontal
distribution `D`, the sub-Riemannian extended energy is finite everywhere. -/
theorem subRiemannianEEnergy_lt_top_of_isBracketGenerating [T2Space M] [ConnectedSpace M]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D)
    (x y : M) : subRiemannianEEnergy I D x y < ⊤ := by
  have hy : y ∈ smoothHorizontalOrbit I D x := by
    rw [chow_rashevsky_smoothHorizontalOrbit hD x]
    exact mem_univ y
  obtain ⟨γ, h0, h1, hγ, hhor⟩ := mem_smoothHorizontalOrbit.mp hy
  have hγ1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
    (hγ.of_le (by simp)).contMDiffOn
  have hhorOn : IsHorizontalCurveOn I D γ (Icc 0 1) :=
    hhor.isHorizontalCurveOn (hγ.mdifferentiable (by simp)) (Icc 0 1)
  have henergy := (pathELength_and_pathEEnergy_lt_top_of_contMDiff hγ).2
  exact (subRiemannianEEnergy_le_pathEEnergy h0 h1 hγ1 hhorOn).trans_lt henergy

end BracketGeneratingMetric

namespace WithCarnotCaratheodory

open _root_.Manifold.WithCarnotCaratheodory

/-- Genuine `MetricSpace` on `WithCarnotCaratheodory I M D` induced by a bracket-generating
horizontal distribution on a connected boundaryless smooth Riemannian metric manifold. -/
@[reducible] def metricSpaceOfIsBracketGenerating
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ConnectedSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) :
    MetricSpace (WithCarnotCaratheodory I M D) :=
  metricSpaceOfNeTop (carnotCaratheodoryEDist_ne_top_of_isBracketGenerating hD)

/-- Under the bracket-generating hypothesis on a connected boundaryless smooth Riemannian
metric manifold, `WithCarnotCaratheodory I M D` equipped with its Carnot--Carathéodory metric
is a `TauCeti.IsLengthSpace`. -/
theorem isLengthSpace_of_isBracketGenerating
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ConnectedSpace M] [ChartedSpace H M]
    [BoundarylessManifold I M] [IsManifold I ∞ M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {D : (x : M) → Submodule ℝ (TangentSpace I x)} (hD : IsBracketGenerating I D) :
    let _ : MetricSpace (WithCarnotCaratheodory I M D) :=
      metricSpaceOfIsBracketGenerating hD
    TauCeti.IsLengthSpace (WithCarnotCaratheodory I M D) := by
  let _ : MetricSpace (WithCarnotCaratheodory I M D) :=
    metricSpaceOfIsBracketGenerating hD
  exact isLengthSpace_of_ne_top (carnotCaratheodoryEDist_ne_top_of_isBracketGenerating hD)

end WithCarnotCaratheodory


/-- **Contact-versus-foliated sub-Riemannian contrast witness.** The standard Heisenberg
contact distribution is non-involutive yet has finite Carnot--Carathéodory distance everywhere,
whereas the involutive planar horizontal foliation `planeHorizontalDist` has finite distance `1`
along the horizontal axis and infinite distance `⊤` off horizontal lines. -/
private theorem carnotCaratheodory_bracketGenerating_vs_foliated_witness :
    (IsContactDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil.horizontalDistribution ∧
      ¬ IsInvolutiveDistribution 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.horizontalDistribution ∧
      ∀ p q : TauCeti.Nil,
        carnotCaratheodoryEDist 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.horizontalDistribution p q < ⊤) ∧
      carnotCaratheodoryEDist (𝓡 2) planeHorizontalDist 0 (EuclideanSpace.single 0 1) = 1 ∧
      carnotCaratheodoryEDist (𝓡 2) planeHorizontalDist 0 (EuclideanSpace.single 1 1) = ⊤ := by
  refine ⟨⟨TauCeti.Nil.isContactDistribution_horizontalDistribution,
    TauCeti.Nil.not_isInvolutiveDistribution_horizontalDistribution, fun p q ↦ ?_⟩, ?_, ?_⟩
  · simpa only [TauCeti.Nil.subRiemannianEDist_def] using TauCeti.Nil.subRiemannianEDist_lt_top p q
  · rw [carnotCaratheodoryEDist_planeHorizontalDist]
    simp
  · rw [carnotCaratheodoryEDist_planeHorizontalDist]
    simp

end PaperLib.Manifold

/-! ### 2. Finsler Structures and Weak Finsler Tangent Unit Balls -/

namespace PaperLib.FinslerGeometry

open _root_.FinslerGeometry

section WeakFinslerBridgeDefs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The open tangent unit ball `{v ∈ TM | F(v.proj, v.2) < 1}` associated with a Finsler
functional `F` on `TangentSpace (𝓡 n)`. -/
def tangentUnitBallWeakFinsler (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    Set (TangentBundle (𝓡 n) M) :=
  {v : TangentBundle (𝓡 n) M | F v.proj v.snd < 1}

/-- Definitional unfolding of `tangentUnitBallWeakFinsler`. -/
theorem tangentUnitBallWeakFinsler_def (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    tangentUnitBallWeakFinsler F =
      {v : TangentBundle (𝓡 n) M | F v.proj v.snd < 1} := by rfl

/-- Membership characterization for `tangentUnitBallWeakFinsler`. -/
@[simp, grind =]
theorem mem_tangentUnitBallWeakFinsler {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {v : TangentBundle (𝓡 n) M} :
    v ∈ tangentUnitBallWeakFinsler F ↔ F v.proj v.snd < 1 := by rfl

end WeakFinslerBridgeDefs

section WeakFinslerBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Whenever `F x` is a tangent Minkowski norm at every point `x`, its strict unit ball
`tangentUnitBallWeakFinsler F` is a `Manifold.IsWeakFinslerStructure`. -/
theorem isWeakFinslerStructure_tangentUnitBallWeakFinsler
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x : M, IsTangentMinkowskiNorm (F x)) :
    Manifold.IsWeakFinslerStructure (𝓡 n) M (tangentUnitBallWeakFinsler F) := by
  rw [Manifold.isWeakFinslerStructure_iff]
  intro x
  refine ⟨convex_iff_forall_pos.mpr ?_, ?_⟩
  · intro ξ hξ η hη a b ha hb hab
    rw [Manifold.mem_weakFinslerFiber, mem_tangentUnitBallWeakFinsler] at hξ hη ⊢
    have h1 := (hF x).add_le (a • ξ) (b • η)
    rw [(hF x).smul_nonneg ha.le ξ, (hF x).smul_nonneg hb.le η] at h1
    have h2 : a * F x ξ + b * F x η < a * 1 + b * 1 :=
      add_lt_add (mul_lt_mul_of_pos_left hξ ha) (mul_lt_mul_of_pos_left hη hb)
    linarith
  · rw [Manifold.mem_weakFinslerFiber, mem_tangentUnitBallWeakFinsler]
    simp [(hF x).map_zero]

/-- For every smooth Finsler structure `F`, its strict tangent unit ball
`tangentUnitBallWeakFinsler F` is open in `TangentBundle (𝓡 n) M`. -/
theorem isOpen_tangentUnitBallWeakFinsler [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    IsOpen (tangentUnitBallWeakFinsler F) :=
  isOpen_Iio.preimage hF.continuous

/-- The Minkowski gauge Lagrangian of `tangentUnitBallWeakFinsler F` agrees with
`ENNReal.ofReal (F x ξ)` on every fiber. -/
theorem weakFinslerLagrangian_tangentUnitBallWeakFinsler
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x : M, IsTangentMinkowskiNorm (F x))
    (x : M) (ξ : TangentSpace (𝓡 n) x) :
    Manifold.weakFinslerLagrangian (𝓡 n) M (tangentUnitBallWeakFinsler F)
        (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x ξ) =
      ENNReal.ofReal (F x ξ) := by
  rw [Manifold.weakFinslerLagrangian_eq_sInf]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨t, _, hlt_t, ht_r⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have hF_lt_t : F x ξ < t := by
      by_contra hle
      push Not at hle
      exact hlt_t.not_ge (ENNReal.ofReal_le_ofReal hle)
    have ht_pos : 0 < t := ((hF x).nonneg ξ).trans_lt hF_lt_t
    have hmem : Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) x (t⁻¹ • ξ) ∈
        tangentUnitBallWeakFinsler F := by
      rw [mem_tangentUnitBallWeakFinsler]
      change F x (t⁻¹ • ξ) < 1
      rw [(hF x).smul_pos (inv_pos.mpr ht_pos), inv_mul_lt_iff₀ ht_pos, mul_one]
      exact hF_lt_t
    refine (sInf_le ?_).trans_lt ht_r
    exact ⟨t, ⟨ht_pos, hmem⟩, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨t, ⟨ht_pos, ht_mem⟩, rfl⟩
    rw [mem_tangentUnitBallWeakFinsler] at ht_mem
    change F x (t⁻¹ • ξ) < 1 at ht_mem
    rw [(hF x).smul_pos (inv_pos.mpr ht_pos), inv_mul_lt_iff₀ ht_pos, mul_one] at ht_mem
    exact ENNReal.ofReal_le_ofReal ht_mem.le

/-- Weak Finsler length induced by `tangentUnitBallWeakFinsler F` agrees with
`finslerCurveELength n F` for every interval path `γ`. -/
theorem weakFinslerLength_tangentUnitBallWeakFinsler
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x : M, IsTangentMinkowskiNorm (F x)) (γ : Metric.IntervalPath M) :
    Manifold.weakFinslerLength (𝓡 n) M (tangentUnitBallWeakFinsler F) γ =
      finslerCurveELength n F γ.toFun γ.a γ.b := by
  rw [Manifold.weakFinslerLength_def, finslerCurveELength_def]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  exact weakFinslerLagrangian_tangentUnitBallWeakFinsler hF (γ.toFun t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ.toFun t 1)

/-- Specialization of `weakFinslerLength_tangentUnitBallWeakFinsler` to curves on `[0, 1]`. -/
theorem weakFinslerLength_tangentUnitBallWeakFinsler_eq_finslerCurveELength
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x : M, IsTangentMinkowskiNorm (F x)) (γ : ℝ → M) :
    Manifold.weakFinslerLength (𝓡 n) M (tangentUnitBallWeakFinsler F)
        ⟨0, 1, zero_le_one, γ⟩ =
      finslerCurveELength n F γ 0 1 :=
  weakFinslerLength_tangentUnitBallWeakFinsler hF ⟨0, 1, zero_le_one, γ⟩

/-- Weak Finsler distance induced by `tangentUnitBallWeakFinsler F` is bounded above by the
smooth Finsler distance `finslerEDist n F`. -/
theorem weakFinslerDist_tangentUnitBallWeakFinsler_le_finslerEDist
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : ∀ x : M, IsTangentMinkowskiNorm (F x)) (x₁ x₂ : M) :
    Manifold.weakFinslerDist (𝓡 n) M (tangentUnitBallWeakFinsler F) x₁ x₂ ≤
      finslerEDist n F x₁ x₂ := by
  rw [Manifold.weakFinslerDist_def, finslerEDist_def]
  refine le_iInf₂ fun γ hγ ↦ le_iInf₂ fun h0 h1 ↦ ?_
  let p : Metric.IntervalPath M := ⟨0, 1, zero_le_one, γ⟩
  have hp : p ∈ Manifold.piecewiseC1Paths (𝓡 n) M :=
    Manifold.mem_piecewiseC1Paths.mpr
      (Or.inr (TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn zero_lt_one hγ))
  refine (Metric.weakLengthDist_le_of_mem _ hp h0 h1).trans_eq ?_
  exact weakFinslerLength_tangentUnitBallWeakFinsler_eq_finslerCurveELength hF γ

/-- Reversing `F` corresponds to fiberwise negation on `tangentUnitBallWeakFinsler`. -/
theorem tangentUnitBallWeakFinsler_reverseFinsler
    (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    tangentUnitBallWeakFinsler (reverseFinsler F) =
      (fun v : TangentBundle (𝓡 n) M ↦
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) v.proj (-v.snd)) ⁻¹'
        tangentUnitBallWeakFinsler F := by
  ext v
  simp [reverseFinsler_apply]

/-- For a Riemannian metric, `tangentUnitBallWeakFinsler (riemannianFinsler n)` is the open
Riemannian tangent unit ball `{v ∈ TM | ‖v.2‖ < 1}`. -/
theorem tangentUnitBallWeakFinsler_riemannianFinsler
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    tangentUnitBallWeakFinsler (riemannianFinsler n (M := M)) =
      {v : TangentBundle (𝓡 n) M | ‖v.snd‖ < 1} := by
  ext v
  simp [riemannianFinsler_apply]

end WeakFinslerBridge

section RandersWitness

private lemma randersPlane_eval (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace (𝓡 2) x) :
    randersPlaneFinsler x v =
      ‖NormedSpace.fromTangentSpace x v‖ +
        (1 / 2 : ℝ) * (NormedSpace.fromTangentSpace x v) 0 := by
  set w := NormedSpace.fromTangentSpace x v
  rw [randersPlaneFinsler_def, euclideanFinsler_apply]
  change alphaBetaNorm 1 (EuclideanSpace.single 0 (1 / 2 : ℝ)) (fun s ↦ 1 + s) w = _
  rw [alphaBetaNorm_apply]
  split_ifs with hw
  · simp [hw]
  · rw [riemannianNorm_one]
    have hnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hinner : ⟪EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ), w⟫ = (1 / 2 : ℝ) * w 0 := by
      simp [EuclideanSpace.inner_single_left]
    rw [hinner]
    field_simp

private lemma randersPlane_lower_forward (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace (𝓡 2) x) :
    (3 / 2 : ℝ) * (NormedSpace.fromTangentSpace x v) 0 ≤ randersPlaneFinsler x v := by
  rw [randersPlane_eval]
  set w := NormedSpace.fromTangentSpace x v
  have h0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
  rcases le_or_gt (w 0) 0 with hle | hgt
  · have h1 : -(w 0) ≤ ‖w‖ := by rwa [abs_of_nonpos hle] at h0
    linarith
  · have h1 : w 0 ≤ ‖w‖ := by rwa [abs_of_pos hgt] at h0
    linarith

private lemma randersPlane_lower_backward (x : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace (𝓡 2) x) :
    -(1 / 2 : ℝ) * (NormedSpace.fromTangentSpace x v) 0 ≤ randersPlaneFinsler x v := by
  rw [randersPlane_eval]
  set w := NormedSpace.fromTangentSpace x v
  have h0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le w 0
  have h1 : -(w 0) ≤ ‖w‖ := (neg_le_abs _).trans h0
  linarith

private lemma randersPlane_coord_integral_bound
    (γ : Metric.IntervalPath (EuclideanSpace ℝ (Fin 2)))
    (hγ : γ ∈ Manifold.piecewiseC1Paths (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    {c : ℝ}
    (hc : ∀ x v, c * (NormedSpace.fromTangentSpace x v) 0 ≤ randersPlaneFinsler x v) :
    ENNReal.ofReal (c * (γ.toFun γ.b 0 - γ.toFun γ.a 0)) ≤
      Manifold.weakFinslerLength (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        (tangentUnitBallWeakFinsler randersPlaneFinsler) γ := by
  rw [weakFinslerLength_tangentUnitBallWeakFinsler
    (fun x ↦ isFinslerStructure_randersPlaneFinsler.isTangentMinkowskiNorm x),
    finslerCurveELength_def]
  rcases Manifold.mem_piecewiseC1Paths.mp hγ with hab | hpw
  · rw [hab, sub_self, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hmain : ∀ u v : ℝ,
        TauCeti.Manifold.IsPiecewiseContMDiffOn (𝓡 2) 1 γ.toFun u v →
        ENNReal.ofReal (c * (γ.toFun v 0 - γ.toFun u 0)) ≤
          ∫⁻ t in Icc u v, ENNReal.ofReal
            (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1)) := by
      intro u v huv
      refine huv.induction_on (fun p q hpq hpiece ↦ ?_) (fun p q r hpq hqr ih₁ ih₂ ↦ ?_)
      · let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
        let f : ℝ → ℝ := fun t ↦ π₀ (γ.toFun t)
        let g₀ : ℝ → ℝ := fun t ↦ π₀ (fderivWithin ℝ γ.toFun (Icc p q) t 1)
        let f' : ℝ → ℝ := fun t ↦
          (NormedSpace.fromTangentSpace (γ.toFun t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1)) 0
        have hf_cont : ContinuousOn f (uIcc p q) := by
          rw [uIcc_of_le hpq.le]
          exact π₀.continuous.comp_continuousOn hpiece.continuousOn
        have hg₀_cont : ContinuousOn g₀ (Icc p q) := by
          have hd := (contMDiffOn_iff_contDiffOn.mp hpiece).continuousOn_fderivWithin
            (uniqueDiffOn_Icc hpq) le_rfl
          have hd1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
            (1 : ℝ)).continuous.comp_continuousOn hd
          exact π₀.continuous.comp_continuousOn hd1
        have hg₀_int : IntervalIntegrable g₀ volume p q :=
          (uIcc_of_le hpq.le ▸ hg₀_cont).intervalIntegrable
        have hf'_eq : ∀ t ∈ Ioo p q, g₀ t = f' t := fun t ht ↦ by
          have heq : fderivWithin ℝ γ.toFun (Icc p q) t = fderiv ℝ γ.toFun t :=
            fderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
          have hmf : NormedSpace.fromTangentSpace (γ.toFun t)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1) = fderiv ℝ γ.toFun t 1 := by
            rw [mfderiv_eq_fderiv]
            rfl
          dsimp only [g₀, f', π₀]
          rw [heq, hmf]
          rfl
        have hderiv_Ioo : ∀ t ∈ Ioo (min p q) (max p q),
            HasDerivWithinAt f (g₀ t) (Ioi t) t := by
          intro t ht
          rw [min_eq_left hpq.le, max_eq_right hpq.le] at ht
          have hmf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t :=
            (hpiece.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
          have hd : DifferentiableAt ℝ γ.toFun t :=
            mdifferentiableAt_iff_differentiableAt.mp hmf
          have hcomp := (π₀.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt
          have hf'_t : (π₀.comp (fderiv ℝ γ.toFun t)) 1 = g₀ t := by
            rw [hf'_eq t ht]
            have hmf' : NormedSpace.fromTangentSpace (γ.toFun t)
                (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1) = fderiv ℝ γ.toFun t 1 := by
              rw [mfderiv_eq_fderiv]
              rfl
            dsimp only [f', π₀]
            rw [hmf']
            rfl
          rw [hf'_t] at hcomp
          exact hcomp.hasDerivWithinAt
        have hftc : ∫ t in p..q, g₀ t = f q - f p :=
          intervalIntegral.integral_eq_sub_of_hasDeriv_right hf_cont hderiv_Ioo hg₀_int
        have hIoo_eq : ∫ t in Ioo p q, c * g₀ t = c * (f q - f p) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq.le,
            intervalIntegral.integral_const_mul, hftc]
        have hpos_int : IntegrableOn (fun t ↦ max (c * g₀ t) 0) (Ioo p q) volume :=
          (ContinuousOn.sup (continuousOn_const.mul hg₀_cont)
            continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hg_int_Ioo : IntegrableOn (fun t ↦ c * g₀ t) (Ioo p q) volume :=
          (continuousOn_const.mul hg₀_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have hmono_int : c * (f q - f p) ≤ ∫ t in Ioo p q, max (c * g₀ t) 0 := by
          rw [← hIoo_eq]
          exact setIntegral_mono_on hg_int_Ioo hpos_int measurableSet_Ioo
            fun t _ ↦ le_max_left _ _
        calc ENNReal.ofReal (c * (γ.toFun q 0 - γ.toFun p 0))
            ≤ ENNReal.ofReal (∫ t in Ioo p q, max (c * g₀ t) 0) :=
              ENNReal.ofReal_le_ofReal hmono_int
          _ = ∫⁻ t in Ioo p q, ENNReal.ofReal (max (c * g₀ t) 0) :=
              ofReal_integral_eq_lintegral_ofReal hpos_int
                (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
          _ ≤ ∫⁻ t in Ioo p q, ENNReal.ofReal
                (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              rw [hf'_eq t ht]
              exact ENNReal.ofReal_le_ofReal (max_le
                (hc (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1))
                ((isFinslerStructure_randersPlaneFinsler.isTangentMinkowskiNorm _).nonneg _))
          _ = ∫⁻ t in Icc p q, ENNReal.ofReal
                (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1)) := by
              rw [restrict_Ioo_eq_restrict_Icc]
      · have hsplit :
            ∫⁻ t in Icc p r, ENNReal.ofReal
                (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1)) =
              (∫⁻ t in Icc p q, ENNReal.ofReal
                (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1))) +
              (∫⁻ t in Icc q r, ENNReal.ofReal
                (randersPlaneFinsler (γ.toFun t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t 1))) := by
          rw [← Icc_union_Ioc_eq_Icc hpq.le hqr.le,
            lintegral_union measurableSet_Ioc
              (disjoint_iff_forall_ne.mpr fun _ hu _ hv ↦ (hu.2.trans_lt hv.1).ne),
            restrict_Ioc_eq_restrict_Icc]
        rw [hsplit]
        have hadd : c * (γ.toFun r 0 - γ.toFun p 0) =
            c * (γ.toFun q 0 - γ.toFun p 0) + c * (γ.toFun r 0 - γ.toFun q 0) := by ring
        rw [hadd]
        exact ENNReal.ofReal_add_le.trans (add_le_add ih₁ ih₂)
    exact hmain γ.a γ.b hpw

/-- **Asymmetric Randers plane witness.** On `EuclideanSpace ℝ (Fin 2)`, `randersPlaneFinsler`
satisfies `IsFinslerStructure 2`, induces an open `IsWeakFinslerStructure`, is non-reversible,
and attains distinct exact forward and backward distances `3 / 2` and `1 / 2` between `0` and
`e₀ = EuclideanSpace.single 0 1` under both `finslerEDist` and `weakFinslerDist`. -/
private theorem randersPlane_asymmetric_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Ωt := tangentUnitBallWeakFinsler randersPlaneFinsler
    IsFinslerStructure 2 randersPlaneFinsler ∧
      Manifold.IsWeakFinslerStructure (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Ωt ∧
      IsOpen Ωt ∧
      ¬ IsReversibleStructure randersPlaneFinsler ∧
      finslerEDist 2 randersPlaneFinsler 0 e₀ = ENNReal.ofReal (3 / 2) ∧
      finslerEDist 2 randersPlaneFinsler e₀ 0 = ENNReal.ofReal (1 / 2) ∧
      Manifold.weakFinslerDist (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Ωt 0 e₀ =
        ENNReal.ofReal (3 / 2) ∧
      Manifold.weakFinslerDist (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Ωt e₀ 0 =
        ENNReal.ofReal (1 / 2) := by
  dsimp only
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set Ωt := tangentUnitBallWeakFinsler randersPlaneFinsler
  have hF : IsFinslerStructure 2 randersPlaneFinsler := isFinslerStructure_randersPlaneFinsler
  have hMink : ∀ x, IsTangentMinkowskiNorm (randersPlaneFinsler x) :=
    fun x ↦ hF.isTangentMinkowskiNorm x
  have hfwd_ub : finslerEDist 2 randersPlaneFinsler 0 e₀ ≤ ENNReal.ofReal (3 / 2) := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc 0 1) :=
      (contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)).contMDiffOn
    refine (finslerEDist_le_finslerCurveELength hγ (by simp [γ]) (by simp [γ])).trans_eq ?_
    rw [finslerCurveELength_def]
    have heval : ∀ t : ℝ,
        randersPlaneFinsler (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = (3 / 2 : ℝ) := fun t ↦ by
      rw [randersPlane_eval]
      have hmf : NormedSpace.fromTangentSpace (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = e₀ := by
        rw [mfderiv_eq_fderiv]
        have hd : HasDerivAt γ e₀ t := by
          simpa using ((hasDerivAt_id t).smul_const e₀)
        change fderiv ℝ γ t 1 = e₀
        rw [hd.hasFDerivAt.fderiv]
        simp
      rw [hmf]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have he₀_0 : e₀ 0 = 1 := by simp [e₀]
      rw [he₀_norm, he₀_0]
      norm_num
    simp [heval]
  have hbwd_ub : finslerEDist 2 randersPlaneFinsler e₀ 0 ≤ ENNReal.ofReal (1 / 2) := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • e₀
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ (Icc 0 1) :=
      (contMDiff_iff_contDiff.mpr ((contDiff_const.sub contDiff_id).smul
        contDiff_const)).contMDiffOn
    refine (finslerEDist_le_finslerCurveELength hγ (by simp [γ]) (by simp [γ])).trans_eq ?_
    rw [finslerCurveELength_def]
    have heval : ∀ t : ℝ,
        randersPlaneFinsler (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = (1 / 2 : ℝ) := fun t ↦ by
      rw [randersPlane_eval]
      have hmf : NormedSpace.fromTangentSpace (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = -e₀ := by
        rw [mfderiv_eq_fderiv]
        have hd : HasDerivAt γ (-e₀) t := by
          simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const e₀)
        change fderiv ℝ γ t 1 = -e₀
        rw [hd.hasFDerivAt.fderiv]
        simp
      rw [hmf, norm_neg]
      have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      have hne₀_0 : (-e₀) 0 = -1 := by simp [e₀]
      rw [he₀_norm, hne₀_0]
      norm_num
    simp [heval]
  have hfwd_lb : ENNReal.ofReal (3 / 2) ≤
      Manifold.weakFinslerDist (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Ωt 0 e₀ := by
    rw [Manifold.weakFinslerDist_def, Metric.weakLengthDist_def]
    refine le_sInf ?_
    rintro _ ⟨γ, ⟨hγ, ha, hb⟩, rfl⟩
    have hbound := randersPlane_coord_integral_bound γ hγ randersPlane_lower_forward
    rw [ha, hb] at hbound
    simpa [e₀] using hbound
  have hbwd_lb : ENNReal.ofReal (1 / 2) ≤
      Manifold.weakFinslerDist (𝓡 2) (EuclideanSpace ℝ (Fin 2)) Ωt e₀ 0 := by
    rw [Manifold.weakFinslerDist_def, Metric.weakLengthDist_def]
    refine le_sInf ?_
    rintro _ ⟨γ, ⟨hγ, ha, hb⟩, rfl⟩
    have hbound := randersPlane_coord_integral_bound γ hγ randersPlane_lower_backward
    rw [ha, hb] at hbound
    simpa [e₀] using hbound
  have hwf_fwd_le := weakFinslerDist_tangentUnitBallWeakFinsler_le_finslerEDist hMink 0 e₀
  have hwf_bwd_le := weakFinslerDist_tangentUnitBallWeakFinsler_le_finslerEDist hMink e₀ 0
  refine ⟨hF, isWeakFinslerStructure_tangentUnitBallWeakFinsler hMink,
    isOpen_tangentUnitBallWeakFinsler hF, not_isReversibleStructure_randersPlaneFinsler, ?_, ?_,
    ?_, ?_⟩
  · exact le_antisymm hfwd_ub (hfwd_lb.trans hwf_fwd_le)
  · exact le_antisymm hbwd_ub (hbwd_lb.trans hwf_bwd_le)
  · exact le_antisymm (hwf_fwd_le.trans hfwd_ub) hfwd_lb
  · exact le_antisymm (hwf_bwd_le.trans hbwd_ub) hbwd_lb

end RandersWitness

/-! ### 3. Finsler--Riemannian Laplacian, Weighted Ricci, and Normal Comparison Bridges -/

section LaplacianAndWeightedRicci

/-- On `EuclideanSpace ℝ (Fin n)`, the Finsler gradient associated with the standard
Riemannian matrix norm `riemannianNorm 1` agrees pointwise with the Euclidean `gradient`. -/
theorem finslerGradient_riemannian_eq_gradient {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finslerGradient (fun _ y ↦ riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ) y) f x =
      gradient f x := by
  simp_rw [riemannianNorm_one]
  exact finslerGradient_euclidean f x

/-- On `EuclideanSpace ℝ (Fin n)`, the Finsler Laplacian associated with `riemannianNorm 1`
agrees pointwise with the Euclidean `Laplacian.laplacian`. -/
theorem finslerLaplacian_riemannian_eq_laplacian {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    finslerLaplacian (fun y : EuclideanSpace ℝ (Fin n) ↦
        riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ) y) u x =
      Laplacian.laplacian u x := by
  simp_rw [riemannianNorm_one]
  exact finslerLaplacian_norm_eq_laplacian u x

section ManifoldWeightedRicci

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SecondCountableTopology M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)]
  [T2Space M]

/-- On a smooth Riemannian manifold with its Riemannian volume measure, the Finsler
`N`-weighted Ricci lower bound `HasWeightedRicciNLowerBound` is equivalent to the classical
Riemannian Ricci lower bound `K * ‖y‖² ≤ Ric(y, y)` (independent of `N`). -/
theorem hasWeightedRicciNLowerBound_riemannian_iff (N K : ℝ) :
    HasWeightedRicciNLowerBound n (riemannianFinsler n) (TauCeti.riemannianVolume (𝓡 n) M) N K ↔
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * ‖y‖ ^ 2 ≤
          (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  simp only [hasWeightedRicciNLowerBound_iff, riemannianFinsler_apply,
    weightedRicciN_riemannianVolume]

/-- On a smooth Riemannian manifold with its Riemannian volume measure, the Finsler
`∞`-weighted Ricci lower bound `HasWeightedRicciInftyLowerBound` is equivalent to the
classical Riemannian Ricci lower bound `K * ‖y‖² ≤ Ric(y, y)`. -/
theorem hasWeightedRicciInftyLowerBound_riemannian_iff (K : ℝ) :
    HasWeightedRicciInftyLowerBound n (riemannianFinsler n)
        (TauCeti.riemannianVolume (𝓡 n) M) K ↔
      ∀ (x : M) (y : TangentSpace (𝓡 n) x), y ≠ 0 →
        K * ‖y‖ ^ 2 ≤
          (CovariantDerivative.leviCivitaConnection (𝓡 n) M).ricciTensor x y y := by
  simp only [hasWeightedRicciInftyLowerBound_iff, riemannianFinsler_apply,
    weightedRicciInfty_riemannianVolume]

end ManifoldWeightedRicci

/-- On the unit round sphere `Sⁿ ⊆ E` (`dim E = n + 1`) equipped with its normalized
Riemannian volume measure, `HasWeightedRicciInftyLowerBound` holds with curvature bound `n - 1`
and `weightedRicciInfty` equals `(n - 1) * ‖y‖²` everywhere. -/
theorem hasWeightedRicciInftyLowerBound_sphere_riemannian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)] :
    HasWeightedRicciInftyLowerBound n (riemannianFinsler n (M := sphere (0 : E) 1))
        (normalizedRiemannianVolume n (sphere (0 : E) 1)) ((n : ℝ) - 1) ∧
      ∀ (x : sphere (0 : E) 1) (y : TangentSpace (𝓡 n) x),
        weightedRicciInfty n (riemannianFinsler n)
            (normalizedRiemannianVolume n (sphere (0 : E) 1)) x y =
          ((n : ℝ) - 1) * ‖y‖ ^ 2 := by
  refine ⟨hasWeightedRicciInftyLowerBound_sphere, fun x y ↦ ?_⟩
  rw [weightedRicciInfty_sphere, riemannianFinsler_apply]

end LaplacianAndWeightedRicci

section NormalComparisonSummary

/-- **Generalized `(α, β)` Normal Comparison and Busemann--Hausdorff Volume Density Summary.**
For any `n ≥ 2`, positive-definite matrix `A`, drift covector `b`, and regular generalized
`(α, β)` profile `Φ`, `alphaBetaNorm A b (Φ q)` is a Minkowski norm whose Busemann--Hausdorff
volume density factor splits as `alphaBetaBHVolumeFactor n √q (Φ q) * √A.det`, and for every
`A`-unit covector `νBar`, the rescaled covector `ψ⁻¹ • νBar` is `F*`-unit with explicit
Legendre-inverse normal decomposition `ψ • nBar + ψ_r • B_top`. -/
theorem genAlphaBeta_normal_and_busemannHausdorff_comparison
    {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsRegularGenAlphaBetaProfile Φ (covectorNormSq A b)) :
    IsMinkowskiNorm (alphaBetaNorm A b (Φ (covectorNormSq A b))) ∧
      busemannHausdorffSigma (alphaBetaNorm A b (Φ (covectorNormSq A b))) =
        alphaBetaBHVolumeFactor n √(covectorNormSq A b) (Φ (covectorNormSq A b)) * √A.det ∧
      ∀ {νBar : EuclideanSpace ℝ (Fin n)}, covectorNormSq A νBar = 1 →
        let q := covectorNormSq A b
        let B := WithLp.toLp 2 (A⁻¹.mulVec b.ofLp)
        let nBar := WithLp.toLp 2 (A⁻¹.mulVec νBar.ofLp)
        let r := ⟪νBar, B⟫
        let B_top := B - r • nBar
        let ψ := genAlphaBetaDualProfile Φ q r
        let ψ_r := deriv (genAlphaBetaDualProfile Φ q) r
        dualNorm (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar) = 1 ∧
          legendreInv (alphaBetaNorm A b (Φ q)) (ψ⁻¹ • νBar) = ψ • nBar + ψ_r • B_top :=
  ⟨isMinkowskiNorm_alphaBetaNorm_of_isRegularGenAlphaBetaProfile hA b hΦ,
    busemannHausdorffSigma_genAlphaBeta hn hA b hΦ,
    fun hν ↦ ⟨conormal_comparison hA b hΦ hν, normal_comparison hA b hΦ hν⟩⟩

/-- **Busemann--Hausdorff Normal Comparison and Rigidity Witness.** Combines a concrete
non-Riemannian 2D Randers specialization of `genAlphaBeta_normal_and_busemannHausdorff_comparison`
(with `A = 1`, `b = (1/2) e₀`, `Φ _ s = 1 + s`, `νBar = e₀`) with the general all-normal
Busemann--Hausdorff rigidity theorem identifying any Minkowski norm of constant dual-sphere
Busemann--Hausdorff ratio with `riemannianNorm A`. -/
private theorem busemannHausdorff_normal_comparison_witness :
    (let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let νBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let F := alphaBetaNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) b (fun s ↦ 1 + s)
    let ψ := genAlphaBetaDualProfile (fun _ s ↦ 1 + s) (covectorNormSq 1 b) ⟪νBar, b⟫
    IsMinkowskiNorm F ∧
      busemannHausdorffSigma F =
        alphaBetaBHVolumeFactor 2 √(covectorNormSq 1 b) (fun s ↦ 1 + s) *
          √(1 : Matrix (Fin 2) (Fin 2) ℝ).det ∧
      dualNorm F (ψ⁻¹ • νBar) = 1) ∧
    (∀ {n : ℕ} (_ : 2 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ} (_ : IsMinkowskiNorm F)
        {A : Matrix (Fin n) (Fin n) ℝ} (_ : A.PosDef),
      (∀ νBar : EuclideanSpace ℝ (Fin n), covectorNormSq A νBar = 1 →
        (busemannHausdorffSigma F / √A.det) * dualNorm F νBar = 1) →
      ∀ y : EuclideanSpace ℝ (Fin n), F y = riemannianNorm A y) := by
  refine ⟨?_, fun {_} hn {_} hF {_} hA hvol y ↦
    all_normal_rigidity_exact_busemannHausdorff hn hF hA hvol y⟩
  dsimp only
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let νBar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hq_val : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) b = 1 / 4 := by
    rw [covectorNormSq_one_single]
    norm_num
  have hΦ : IsRegularGenAlphaBetaProfile (fun _ s ↦ 1 + s) (covectorNormSq 1 b) :=
    isRegularGenAlphaBetaProfile_randers (by rw [hq_val]; norm_num) (by rw [hq_val]; norm_num)
  have hν : covectorNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) νBar = 1 := by
    rw [covectorNormSq_one_single]
    norm_num
  obtain ⟨hMink, hBH, hcomp⟩ := genAlphaBeta_normal_and_busemannHausdorff_comparison
    (n := 2) le_rfl Matrix.PosDef.one b hΦ
  have hconorm := (hcomp hν).1
  have hB : WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹.mulVec b.ofLp) = b := by
    ext i
    simp
  rw [hB] at hconorm
  exact ⟨hMink, hBH, hconorm⟩

end NormalComparisonSummary

end PaperLib.FinslerGeometry

/-! ### 4. Carnot--Heisenberg Pansu Differentiability, Metric, and Sub-Laplacian Bridges -/

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

/-- **Carnot--Rademacher Perturbation Theorem.** For any Carnot group `G`, any Carnot
homomorphism `L : CarnotHom G (Multiplicative (EuclideanSpace ℝ (Fin n)))`, and any Lipschitz
perturbation `g : G → Multiplicative (EuclideanSpace ℝ (Fin n))`, the product `y ↦ L y * g y` is
Pansu differentiable almost everywhere with respect to `HomogeneousGroup.haarMeasure G`. -/
theorem ae_pansuDifferentiableWithinAt_of_carnotHom_perturbation
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {n : ℕ} [Fact (1 ≤ n)]
    (L : CarnotHom G (Multiplicative (EuclideanSpace ℝ (Fin n))))
    {K : ℝ≥0} {g : G → Multiplicative (EuclideanSpace ℝ (Fin n))} (hg : LipschitzWith K g) :
    ∀ᵐ x : G ∂HomogeneousGroup.haarMeasure G,
      PansuDifferentiableWithinAt (fun y ↦ L y * g y) univ x := by
  have hLip : LipschitzWith (L.nnOpNorm + K) (fun y ↦ L y * g y) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hL : dist (L x) (L y) ≤ (L.nnOpNorm : ℝ) * dist x y := L.lipschitzWith.dist_le_mul x y
    have hg' : dist (g x) (g y) ≤ (K : ℝ) * dist x y := hg.dist_le_mul x y
    have hdist : dist (L x * g x) (L y * g y) ≤ dist (L x) (L y) + dist (g x) (g y) := by
      change dist (Multiplicative.toAdd (L x) + Multiplicative.toAdd (g x))
          (Multiplicative.toAdd (L y) + Multiplicative.toAdd (g y)) ≤
        dist (Multiplicative.toAdd (L x)) (Multiplicative.toAdd (L y)) +
          dist (Multiplicative.toAdd (g x)) (Multiplicative.toAdd (g y))
      exact (dist_triangle _ (Multiplicative.toAdd (L y) + Multiplicative.toAdd (g x)) _).trans
        (add_le_add (by simp [dist_add_right]) (by simp [dist_add_left]))
    calc dist (L x * g x) (L y * g y)
        ≤ dist (L x) (L y) + dist (g x) (g y) := hdist
      _ ≤ (L.nnOpNorm : ℝ) * dist x y + (K : ℝ) * dist x y := add_le_add hL hg'
      _ = ((L.nnOpNorm + K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
  exact ae_pansuDifferentiableWithinAt_of_lipschitzWith hLip

/-- **Heisenberg Pansu--Rademacher Theorem.** Every Lipschitz map from `HeisenbergGroupN 1` into
any Carnot group `G` (including `HeisenbergGroupN 1` and
`Multiplicative (EuclideanSpace ℝ (Fin n))`) is Pansu differentiable almost everywhere with respect
to Haar measure. -/
theorem ae_pansuDifferentiableWithinAt_heisenberg
    {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {K : ℝ≥0} {f : HeisenbergGroupN 1 → G} (hf : LipschitzWith K f) :
    ∀ᵐ x : HeisenbergGroupN 1 ∂HomogeneousGroup.haarMeasure (HeisenbergGroupN 1),
      PansuDifferentiableWithinAt f univ x :=
  ae_pansuDifferentiableWithinAt_of_lipschitzWith hf

private lemma witness_p1 {n : ℕ} [Fact (1 ≤ n)]
    (L : CarnotHom (HeisenbergGroupN 1) (Multiplicative (EuclideanSpace ℝ (Fin n))))
    {K : ℝ≥0} {g : HeisenbergGroupN 1 → Multiplicative (EuclideanSpace ℝ (Fin n))}
    (hg : LipschitzWith K g) :
    ∀ᵐ x : HeisenbergGroupN 1 ∂HomogeneousGroup.haarMeasure (HeisenbergGroupN 1),
      PansuDifferentiableWithinAt (fun y ↦ L y * g y) univ x :=
  ae_pansuDifferentiableWithinAt_of_carnotHom_perturbation L hg

private lemma witness_p2 (v : EuclideanSpace ℝ (Fin 2))
    (s : Set (Multiplicative (EuclideanSpace ℝ (Fin 1))))
    (u₀ : Multiplicative (EuclideanSpace ℝ (Fin 1))) :
    PansuDifferentiableWithinAt
      (CarnotHom.horizontalLine (G := HeisenbergGroupN 1) v) s u₀ :=
  pansuDifferentiableWithinAt_carnotHom
    (CarnotHom.horizontalLine (G := HeisenbergGroupN 1) v) s u₀

private lemma witness_p3 (v : EuclideanSpace ℝ (Fin 2)) :
    (CarnotHom.horizontalLine (G := HeisenbergGroupN 1) v).opNorm = ‖v‖ := by
  simp

/-- **Heisenberg--Euclidean Pansu Differentiability Witness.** Combines Haar-a.e. Pansu
differentiability of Lipschitz-perturbed Carnot homomorphisms from `HeisenbergGroupN 1` into
`Multiplicative (EuclideanSpace ℝ (Fin n))` with everywhere Pansu differentiability and
exact operator norm `‖v‖` of horizontal lines `CarnotHom.horizontalLine v`. -/
private theorem ae_pansuDifferentiableWithinAt_heisenberg_euclidean_witness
    {n : ℕ} [Fact (1 ≤ n)]
    (L : CarnotHom (HeisenbergGroupN 1) (Multiplicative (EuclideanSpace ℝ (Fin n))))
    {K : ℝ≥0} {g : HeisenbergGroupN 1 → Multiplicative (EuclideanSpace ℝ (Fin n))}
    (hg : LipschitzWith K g) (v : EuclideanSpace ℝ (Fin 2)) :
    (∀ᵐ x : HeisenbergGroupN 1 ∂HomogeneousGroup.haarMeasure (HeisenbergGroupN 1),
      PansuDifferentiableWithinAt (fun y ↦ L y * g y) univ x) ∧
    (∀ (s : Set (Multiplicative (EuclideanSpace ℝ (Fin 1))))
        (u₀ : Multiplicative (EuclideanSpace ℝ (Fin 1))),
      PansuDifferentiableWithinAt
        (CarnotHom.horizontalLine (G := HeisenbergGroupN 1) v) s u₀) ∧
    (CarnotHom.horizontalLine (G := HeisenbergGroupN 1) v).opNorm = ‖v‖ :=
  ⟨witness_p1 L hg, witness_p2 v, witness_p3 v⟩

/-- **Heisenberg Sub-Riemannian Metric, Dimension, and Hölder Comparison.** Bundles the global
bi-Lipschitz equivalence between `TauCeti.Nil.WithSubRiemannianMetric` and the Korányi gauge
metric, Assouad dimension `4`, local `(1/2)`-Hölder continuity of the Euclidean-to-CC map on
closed balls, and the Ball--Box failure of local Lipschitzness in vertical directions. -/
theorem heisenberg_withSubRiemannianMetric_comparison :
    BiLipschitzWith 6 3 TauCeti.Nil.toWithKoranyi ∧
      Metric.assouadDim (univ : Set TauCeti.Nil.WithSubRiemannianMetric) = 4 ∧
      (∀ R : ℝ≥0, HolderOnWith ⟨4 * √(R : ℝ) + 4 * √(1 + (R : ℝ)), by positivity⟩
        (1 / 2 : ℝ≥0)
        (fun r : ℝ × ℝ × ℝ ↦ TauCeti.Nil.toSubRiemannian (TauCeti.Nil.toProd.symm r))
        (Metric.closedBall (0 : ℝ × ℝ × ℝ) R)) ∧
      (∀ (p : TauCeti.Nil) (K : ℝ≥0) {δ : ℝ}, 0 < δ →
        ∃ q : TauCeti.Nil, dist (TauCeti.Nil.toProd q) (TauCeti.Nil.toProd p) < δ ∧
          ENNReal.ofReal ((K : ℝ) * dist (TauCeti.Nil.toProd q) (TauCeti.Nil.toProd p)) <
            p.subRiemannianEDist q) :=
  ⟨TauCeti.Nil.biLipschitzWith_toWithKoranyi,
    TauCeti.Nil.assouadDim_univ_withSubRiemannianMetric,
    TauCeti.Nil.holderOnWith_closedBall_toSubRiemannian,
    fun p K _ hδ ↦ TauCeti.Nil.not_locallyLipschitz_subRiemannianEDist p K hδ⟩

end PaperLib.CarnotGroup

namespace PaperLib.SubLaplacian

open _root_.SubLaplacian

/-- **Sub-Laplacian Sign Comparison.** Connects the sum-of-squares
`PaperLib.CarnotGroup.subLaplacian` on `HeisenbergGroupN 1` (`+∑`, nonnegative at local minima and
integrating with `-∫ ⟪∇_H u, ∇_H φ⟫`)
with `HeisenbergGroupN.subLaplacian` and the geometer's `SubLaplacian.subLaplacian` (`-∑` on `ℝ`,
negating the 1D Carnot sub-Laplacian on `Multiplicative (EuclideanSpace ℝ (Fin 1))`). -/
theorem subLaplacian_heisenberg_sign_comparison (f : HeisenbergGroupN 1 → ℝ)
    (η : HeisenbergGroupN 1) :
    PaperLib.CarnotGroup.subLaplacian (G := HeisenbergGroupN 1) f η =
        HeisenbergGroupN.subLaplacian f η ∧
      HeisenbergGroupN.subLaplacian f η =
        HeisenbergGroupN.leftFieldX 0 (HeisenbergGroupN.leftFieldX 0 f) η +
          HeisenbergGroupN.leftFieldY 0 (HeisenbergGroupN.leftFieldY 0 f) η ∧
      (ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)
          (HeisenbergGroupN.equivProd η) →
        IsLocalMin f η →
          0 ≤ PaperLib.CarnotGroup.subLaplacian (G := HeisenbergGroupN 1) f η) ∧
      (∀ (u : ℝ → ℝ) (x : ℝ), Differentiable ℝ u → DifferentiableAt ℝ (deriv u) x →
        SubLaplacian.subLaplacian 𝓘(ℝ, ℝ)
            (fun (_ : Fin 1) y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm 1) u x =
          -PaperLib.CarnotGroup.subLaplacian (G := Multiplicative (EuclideanSpace ℝ (Fin 1)))
            (fun z ↦ u ((Multiplicative.toAdd z) 0))
            (Multiplicative.ofAdd (EuclideanSpace.single 0 x))) := by
  refine ⟨PaperLib.CarnotGroup.subLaplacian_heisenbergGroupNOne f η, ?_, ?_, ?_⟩
  · rw [HeisenbergGroupN.subLaplacian_def, Fin.sum_univ_one]
  · intro hf hmin
    rw [PaperLib.CarnotGroup.subLaplacian_heisenbergGroupNOne]
    exact HeisenbergGroupN.subLaplacian_nonneg_of_isLocalMin hf hmin
  · intro u x hu1 hu2
    rw [subLaplacian_const_one_real, PaperLib.CarnotGroup.subLaplacian_def]
    dsimp only [_root_.CarnotGroup.horDim]
    rw [Fin.sum_univ_one]
    have hd1 : ∀ z : Multiplicative (EuclideanSpace ℝ (Fin 1)),
        PaperLib.CarnotGroup.horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin 1))) 0
          (fun w ↦ u ((Multiplicative.toAdd w) 0)) z =
          deriv u ((Multiplicative.toAdd z) 0) := by
      intro z
      rw [PaperLib.CarnotGroup.horDeriv_multiplicativeEuclideanSpace]
      have harg : (fun τ : ℝ ↦
          u ((Multiplicative.toAdd (Multiplicative.ofAdd
            (Multiplicative.toAdd z + τ • EuclideanSpace.single (0 : Fin 1) 1)) :
              EuclideanSpace ℝ (Fin 1)) 0)) =
          fun τ : ℝ ↦ u ((Multiplicative.toAdd z) 0 + τ) := by
        ext τ
        simp
      rw [harg]
      have hline : HasDerivAt (fun τ : ℝ ↦ (Multiplicative.toAdd z) 0 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add ((Multiplicative.toAdd z) 0)
      have hu' : HasDerivAt u (deriv u ((Multiplicative.toAdd z) 0))
          ((Multiplicative.toAdd z) 0 + 0) := by
        simpa using (hu1 ((Multiplicative.toAdd z) 0)).hasDerivAt
      simpa [Function.comp_def] using (hu'.comp 0 hline).deriv
    have hd2 :
        PaperLib.CarnotGroup.horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin 1))) 0
          (PaperLib.CarnotGroup.horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin 1))) 0
            (fun w ↦ u ((Multiplicative.toAdd w) 0)))
          (Multiplicative.ofAdd (EuclideanSpace.single 0 x)) = deriv (deriv u) x := by
      have hfun :
          PaperLib.CarnotGroup.horDeriv (G := Multiplicative (EuclideanSpace ℝ (Fin 1))) 0
            (fun w ↦ u ((Multiplicative.toAdd w) 0)) =
            fun z ↦ deriv u ((Multiplicative.toAdd z) 0) := funext hd1
      rw [hfun, PaperLib.CarnotGroup.horDeriv_multiplicativeEuclideanSpace]
      have harg : (fun τ : ℝ ↦
          deriv u ((Multiplicative.toAdd (Multiplicative.ofAdd
            (Multiplicative.toAdd (Multiplicative.ofAdd (EuclideanSpace.single (0 : Fin 1) x)) +
              τ • EuclideanSpace.single (0 : Fin 1) 1)) :
              EuclideanSpace ℝ (Fin 1)) 0)) =
          fun τ : ℝ ↦ deriv u (x + τ) := by
        ext τ
        simp
      rw [harg]
      have hline : HasDerivAt (fun τ : ℝ ↦ x + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add x
      have hu2' : HasDerivAt (deriv u) (deriv (deriv u) x) (x + 0) := by
        simpa using hu2.hasDerivAt
      simpa [Function.comp_def] using (hu2'.comp 0 hline).deriv
    rw [hd2]

/-- **Heisenberg Frame, Metric Completion, and Integration-by-Parts Sign Witness.** At every
`x : Fin 3 → ℝ`, the completed Heisenberg Riemannian metric `(a * aᵀ)⁺ + n * nᵀ` is positive
definite and renders `Matrix.heisenbergFrame x` orthonormal and orthogonal to
`Matrix.heisenbergNormal x`, matching `HeisenbergGroupN 1` (`horDim = 2`, `dim = 3`,
`homDim = 4`) and contrasting the positive `SubLaplacian.integral_subLaplacian_mul_eq` sign
with the negative `PaperLib.CarnotGroup.setIntegral_mul_subLaplacian_eq_neg` sign. -/
private theorem subLaplacian_heisenbergFrame_witness (x : Fin 3 → ℝ)
    {u φ : ℝ → ℝ} (hu : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 u)
    (hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ) (hφc : HasCompactSupport φ) :
    ((Matrix.heisenbergFrame x * (Matrix.heisenbergFrame x).transpose).pinv +
        Matrix.heisenbergNormal x * (Matrix.heisenbergNormal x).transpose).PosDef ∧
      (Matrix.heisenbergFrame x).transpose *
        ((Matrix.heisenbergFrame x * (Matrix.heisenbergFrame x).transpose).pinv +
          Matrix.heisenbergNormal x * (Matrix.heisenbergNormal x).transpose) *
        Matrix.heisenbergFrame x = 1 ∧
      (Matrix.heisenbergFrame x).transpose * Matrix.heisenbergNormal x = 0 ∧
      (∀ v : Fin 3 → ℝ,
        (Matrix.heisenbergFrame x * (Matrix.heisenbergFrame x).transpose).mulVec v =
          ((Matrix.heisenbergFrame x).transpose.mulVec v) 0 • (Matrix.heisenbergFrame x).col 0 +
          ((Matrix.heisenbergFrame x).transpose.mulVec v) 1 •
            (Matrix.heisenbergFrame x).col 1) ∧
      _root_.CarnotGroup.horDim (HeisenbergGroupN 1) = 2 ∧
      HomogeneousGroup.dim (HeisenbergGroupN 1) = 3 ∧
      HomogeneousGroup.homDim (HeisenbergGroupN 1) = 4 ∧
      (let _ : IsContinuousRiemannianBundle ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
      let X : Fin 1 → (y : ℝ) → TangentSpace 𝓘(ℝ, ℝ) y :=
        fun _ y ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm 1
      ∫ y : ℝ, subLaplacian 𝓘(ℝ, ℝ) X u y * φ y ∂TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ =
        ∫ y : ℝ, ⟪horizGradAt 𝓘(ℝ, ℝ) X u y, horizGradAt 𝓘(ℝ, ℝ) X φ y⟫
          ∂TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ) := by
  refine ⟨Matrix.heisenbergMetric_posDef x, Matrix.heisenbergFrame_orthonormal x,
    Matrix.heisenbergFrame_transpose_mul_heisenbergNormal x,
    fun v ↦ Matrix.heisenbergFrame_horizontalGrad x v,
    PaperLib.CarnotGroup.horDim_heisenbergGroupNOne,
    PaperLib.CarnotGroup.dim_heisenbergGroupNOne,
    _root_.CarnotGroup.homDim_heisenbergGroupNOne, ?_⟩
  dsimp only
  have : IsContinuousRiemannianBundle ℝ (fun y : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℝ)) (n := ω)
  have hX : ∀ k : Fin 1, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent 1
      (T% (fun y : ℝ ↦ (tangentSpaceCastModel 𝓘(ℝ, ℝ) y).symm (1 : ℝ))) := fun _ ↦
    (contMDiff_vectorSpace_iff_contDiff (n := 1)).mpr contDiff_const
  exact integral_subLaplacian_mul_eq hX hu hφ hφc

end PaperLib.SubLaplacian
