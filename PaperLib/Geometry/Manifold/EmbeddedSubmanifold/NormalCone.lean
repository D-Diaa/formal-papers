/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Tangent Cones, Normal Cones, and Normal Regularity of Embedded Submanifolds

This module connects `PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic` with
`PaperLib.Optimization.VariationalAnalysis` for smooth embedded submanifolds `M ⊆ E` in a real
normed, Banach, or finite-dimensional inner-product space `E`:

1. **Curve-velocity tangent vectors and Bouligand tangent cones**: defines
   `Manifold.curveTangentSet r M p` (velocities `deriv γ 0` of `C^r` curves in `M` with
   `γ 0 = p`) and proves that for a `C^r` (`1 ≤ r`) slice-charted or embedded submanifold `M ⊆ E`,
   `curveTangentSet r' M p = posTangentConeAt M p = tangentConeAt ℝ M p = Submodule.span ℝ ...`
   (matching `submanifoldTangentSubspace 𝓘(ℝ, E) M p`).
2. **Fréchet, norm-limiting, and weak-* Mordukhovich normal cones**: proves that at `p ∈ M`:
   - `VariationalAnalysis.frechetNormalCone M p` is the dual annihilator of the tangent space;
   - `VariationalAnalysis.limitingNormalCone M p = VariationalAnalysis.frechetNormalCone M p`, so
     `VariationalAnalysis.IsNormallyRegularAt M p` holds;
   - when `E` is complete (e.g. finite-dimensional),
     `VariationalAnalysis.mordukhovichNormalCone M p = VariationalAnalysis.frechetNormalCone M p`
     so `VariationalAnalysis.IsWeakStarNormallyRegularAt M p` holds.
3. **Inner-product formulas**: in a real inner-product space,
   `VariationalAnalysis.innerLimitingNormalCone M p` and
   `VariationalAnalysis.innerFrechetNormalCone M p` equal
   `(Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ`.
4. **Local submersions and regular level sets**: when `M` is locally cut out near `p` by a `C^r`
   map `g : E → G` (`1 ≤ r`) with `Surjective (fderiv ℝ g p)`, the tangent space is
   `LinearMap.ker (fderiv ℝ g p).toLinearMap`, the dual normal cones equal
   `Set.range (adjointCLM (fderiv ℝ g p))`, and the Hilbert normal cones equal
   `Set.range (fderiv ℝ g p).adjoint`.
5. **First-order optimality, spheres, subspaces, and witnesses**: Fermat rules for local minima
   and maxima on embedded submanifolds, exact tangent/normal descriptions for spheres and linear
   subspaces, and `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Manifold.curveTangentSet`, `Manifold.curveTangentSet_def`, `Manifold.mem_curveTangentSet_iff`,
  `Manifold.span_tangentConeAt_eq_submanifoldTangentSubspace`,
  `Manifold.curveTangentSet_eq_span_tangentConeAt_of_sliceChart`,
  `Manifold.IsEmbeddedSubmanifold.curveTangentSet_eq_span_tangentConeAt`,
  `Manifold.IsEmbeddedSubmanifold.posTangentConeAt_eq_span_tangentConeAt`,
  `Manifold.IsEmbeddedSubmanifold.tangentConeAt_eq_span_tangentConeAt`.
- `Manifold.IsEmbeddedSubmanifold.mem_frechetNormalCone_iff`,
  `Manifold.IsEmbeddedSubmanifold.limitingNormalCone_eq_frechetNormalCone`,
  `Manifold.IsEmbeddedSubmanifold.isNormallyRegularAt`,
  `Manifold.IsEmbeddedSubmanifold.mordukhovichNormalCone_eq_frechetNormalCone`,
  `Manifold.IsEmbeddedSubmanifold.isWeakStarNormallyRegularAt`.
- `Manifold.IsEmbeddedSubmanifold.innerFrechetNormalCone_eq_orthogonal`,
  `Manifold.IsEmbeddedSubmanifold.innerLimitingNormalCone_eq_orthogonal`.
- `Manifold.isNormallyRegularAt_of_local_submersion`,
  `Manifold.frechetNormalCone_eq_range_adjointCLM_of_local_submersion`,
  `Manifold.innerLimitingNormalCone_eq_range_adjoint_of_local_submersion`,
  `Manifold.isNormallyRegularAt_preimage_regularValue`,
  `Manifold.innerLimitingNormalCone_preimage_regularValue`.
- `Manifold.hasFDerivAt_apply_eq_zero_of_isLocalMinOn`,
  `Manifold.hasFDerivAt_apply_eq_zero_of_isLocalMaxOn`,
  `Manifold.hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMinOn`,
  `Manifold.hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMaxOn`.
- `Manifold.isEmbeddedSubmanifold_sphere`, `Manifold.isNormallyRegularAt_sphere`,
  `Manifold.innerLimitingNormalCone_sphere`, `Manifold.isEmbeddedSubmanifold_submodule`,
  `Manifold.not_isEmbeddedSubmanifold_coordAxesSet`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set VariationalAnalysis
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology

namespace Manifold

/-! ### Curve-velocity tangent set, general cone inclusions, and localization -/

section CurveTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `C^r` curve-velocity tangent set to `M : Set E` at `p : E`, consisting of all vectors
`v : E` realized as `deriv γ 0` for a curve `γ : ℝ → E` that is `C^r` on `(-ε, ε)` (`ε > 0`),
stays in `M` on `(-ε, ε)`, and passes through `γ 0 = p`. -/
def curveTangentSet (r : ℕ∞ω) (M : Set E) (p : E) : Set E :=
  {v : E | ∃ ε > (0 : ℝ), ∃ γ : ℝ → E,
    ContDiffOn ℝ r γ (Set.Ioo (-ε) ε) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧
    γ 0 = p ∧ deriv γ 0 = v}

/-- Definitional unfolding of `Manifold.curveTangentSet`. -/
theorem curveTangentSet_def (r : ℕ∞ω) (M : Set E) (p : E) :
    curveTangentSet r M p =
      {v : E | ∃ ε > (0 : ℝ), ∃ γ : ℝ → E,
        ContDiffOn ℝ r γ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧
        γ 0 = p ∧ deriv γ 0 = v} := rfl

/-- Membership characterization for `Manifold.curveTangentSet`. -/
@[simp, grind =]
theorem mem_curveTangentSet_iff {r : ℕ∞ω} {M : Set E} {p v : E} :
    v ∈ curveTangentSet r M p ↔
      ∃ ε > (0 : ℝ), ∃ γ : ℝ → E,
        ContDiffOn ℝ r γ (Set.Ioo (-ε) ε) ∧
        (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ M) ∧
        γ 0 = p ∧ deriv γ 0 = v := Iff.rfl

/-- Zero lies in `curveTangentSet r M p` if and only if `p ∈ M`. -/
@[grind =]
theorem zero_mem_curveTangentSet_iff (r : ℕ∞ω) (M : Set E) (p : E) :
    (0 : E) ∈ curveTangentSet r M p ↔ p ∈ M := by
  constructor
  · rintro ⟨ε, hε, γ, -, hγM, hγ0, -⟩
    exact hγ0 ▸ hγM 0 ⟨neg_lt_zero.2 hε, hε⟩
  · intro hp
    exact ⟨1, one_pos, fun _ ↦ p, contDiffOn_const, fun _ _ ↦ hp, rfl, deriv_const 0 p⟩

/-- Outside `M`, `curveTangentSet r M p` is empty. -/
theorem curveTangentSet_of_notMem {r : ℕ∞ω} {M : Set E} {p : E} (hp : p ∉ M) :
    curveTangentSet r M p = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hε, _, _, hγM, hγ0, _⟩ ↦
    hp (hγ0 ▸ hγM 0 ⟨neg_lt_zero.2 hε, hε⟩)

/-- Monotonicity of `curveTangentSet` with respect to the underlying set. -/
theorem curveTangentSet_mono_set (r : ℕ∞ω) {M₁ M₂ : Set E} (hM : M₁ ⊆ M₂) (p : E) :
    curveTangentSet r M₁ p ⊆ curveTangentSet r M₂ p := by
  rintro v ⟨ε, hε, γ, hγ_cd, hγM, hγ0, hγv⟩
  exact ⟨ε, hε, γ, hγ_cd, fun t ht ↦ hM (hγM t ht), hγ0, hγv⟩

/-- Antitonicity of `curveTangentSet` with respect to curve regularity `r`. -/
theorem curveTangentSet_antitone_regularity {r₁ r₂ : ℕ∞ω} (hr : r₁ ≤ r₂) (M : Set E) (p : E) :
    curveTangentSet r₂ M p ⊆ curveTangentSet r₁ M p := by
  rintro v ⟨ε, hε, γ, hγ_cd, hγM, hγ0, hγv⟩
  exact ⟨ε, hε, γ, hγ_cd.of_le hr, hγM, hγ0, hγv⟩

/-- Intersecting `M` with an open neighborhood `U` of `p` preserves `curveTangentSet r M p`. -/
theorem curveTangentSet_inter_isOpen (r : ℕ∞ω) {M U : Set E} (hU : IsOpen U) {p : E}
    (hpU : p ∈ U) :
    curveTangentSet r (M ∩ U) p = curveTangentSet r M p := by
  refine Subset.antisymm (curveTangentSet_mono_set r inter_subset_left p) ?_
  rintro v ⟨ε, hε, γ, hγ_cd, hγM, hγ0, hγv⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hcont : ContinuousAt γ 0 := hγ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1
    (hcont.preimage_mem_nhds (by simpa only [hγ0] using hU.mem_nhds hpU))
  let η : ℝ := min ε δ
  have hη_sub : Set.Ioo (-η) η ⊆ Set.Ioo (-ε) ε := fun t ht ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε δ)) ht.1, lt_of_lt_of_le ht.2 (min_le_left ε δ)⟩
  refine ⟨η, lt_min hε hδ, γ, hγ_cd.mono hη_sub, fun t ht ↦ ⟨hγM t (hη_sub ht), hδ_sub ?_⟩,
    hγ0, hγv⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε δ)) ht.1,
    lt_of_lt_of_le ht.2 (min_le_right ε δ)⟩

/-- If `γ : ℝ → E` has derivative `v` at `0`, satisfies `γ 0 = p`, and remains in `M` on a
right neighborhood `𝓝[>] 0`, then `v ∈ posTangentConeAt M p`. -/
theorem mem_posTangentConeAt_of_hasDerivAt {γ : ℝ → E} {M : Set E} {p v : E}
    (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = p) (hM : ∀ᶠ t in 𝓝[>] 0, γ t ∈ M) :
    v ∈ posTangentConeAt M p := by
  refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hM ?_
  refine ((hasDerivAt_iff_tendsto_slope.1 hγ).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_module, sub_zero, hγ0]

/-- Every `C^r` curve tangent vector (`1 ≤ r`) lies in `posTangentConeAt M p`. -/
theorem curveTangentSet_subset_posTangentConeAt {r : ℕ∞ω} (hr : 1 ≤ r) (M : Set E) (p : E) :
    curveTangentSet r M p ⊆ posTangentConeAt M p := by
  rintro v ⟨ε, hε, γ, hγ_cd, hγM, hγ0, hγv⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hdiff : DifferentiableAt ℝ γ 0 :=
    ((hγ_cd.of_le hr).contDiffAt (isOpen_Ioo.mem_nhds h0)).differentiableAt (by simp)
  exact mem_posTangentConeAt_of_hasDerivAt (hγv ▸ hdiff.hasDerivAt) hγ0
    (Filter.mem_of_superset (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0)) fun t ht ↦ hγM t ht)

/-- `posTangentConeAt M p` is contained in `tangentConeAt ℝ M p`. -/
theorem posTangentConeAt_subset_tangentConeAt (M : Set E) (p : E) :
    posTangentConeAt M p ⊆ tangentConeAt ℝ M p := by
  intro v hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨ι, l, hl, c, d, hd₀, hds, hcd⟩
  exact mem_tangentConeAt_of_seq l (fun i ↦ (c i : ℝ)) d hd₀ hds hcd

/-- On a normed space `E`, `Submodule.span ℝ (tangentConeAt ℝ M p)` agrees definitionally with
`submanifoldTangentSubspace 𝓘(ℝ, E) M p`. -/
theorem span_tangentConeAt_eq_submanifoldTangentSubspace (M : Set E) (p : E) :
    Submodule.span ℝ (tangentConeAt ℝ M p) = submanifoldTangentSubspace 𝓘(ℝ, E) M p := by
  rw [submanifoldTangentSubspace_eq_span_mtangentConeAt, TauCeti.mtangentConeAt_eq_tangentConeAt]

/-- Every `C^r` curve tangent vector (`1 ≤ r`) lies in `Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem curveTangentSet_subset_span_tangentConeAt {r : ℕ∞ω} (hr : 1 ≤ r)
    (M : Set E) (p : E) :
    curveTangentSet r M p ⊆ (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) :=
  (curveTangentSet_subset_posTangentConeAt hr M p).trans <|
    (posTangentConeAt_subset_tangentConeAt M p).trans Submodule.subset_span

/-- Intersecting `M` with an open neighborhood `U` of `p` preserves `frechetNormalCone M p`. -/
theorem frechetNormalCone_inter_isOpen {M U : Set E} (hU : IsOpen U) {p : E} (hpU : p ∈ U) :
    frechetNormalCone (M ∩ U) p = frechetNormalCone M p := by
  have hnhds : 𝓝[M ∩ U] p = 𝓝[M] p :=
    nhdsWithin_eq_iff_eventuallyEqSet.2
      (Filter.mem_of_superset (hU.mem_nhds hpU) fun x hx ↦ by simp [hx])
  ext ξ
  simp only [mem_frechetNormalCone_iff, mem_inter_iff, hpU, and_true, hnhds]

/-- Intersecting `M` with an open neighborhood `U` of `p` preserves `limitingNormalCone M p`. -/
theorem limitingNormalCone_inter_isOpen {M U : Set E} (hU : IsOpen U) {p : E} (hpU : p ∈ U) :
    limitingNormalCone (M ∩ U) p = limitingNormalCone M p := by
  refine Subset.antisymm ?_ ?_ <;>
  · rintro ξ ⟨u, η, hmem, hu, hη⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (hU.mem_nhds hpU))
    refine ⟨fun n ↦ u (n + N), fun n ↦ η (n + N), fun n ↦ ?_,
      hu.comp (tendsto_add_atTop_nat N), hη.comp (tendsto_add_atTop_nat N)⟩
    have hloc := frechetNormalCone_inter_isOpen (M := M) hU (hN _ (Nat.le_add_left N n))
    exact hloc ▸ hmem (n + N)

/-- Intersecting `M` with an open neighborhood `U` of `p` preserves `IsNormallyRegularAt M p`. -/
theorem isNormallyRegularAt_inter_isOpen_iff {M U : Set E} (hU : IsOpen U) {p : E} (hpU : p ∈ U) :
    IsNormallyRegularAt (M ∩ U) p ↔ IsNormallyRegularAt M p := by
  simp only [isNormallyRegularAt_iff, mem_inter_iff, hpU, and_true,
    limitingNormalCone_inter_isOpen hU hpU, frechetNormalCone_inter_isOpen hU hpU]

omit [NormedSpace ℝ E] in
/-- Every locally closed subset `M ⊆ E` is closed inside some closed ball around any `p ∈ M`. -/
theorem exists_pos_isClosed_inter_closedBall_of_isLocallyClosed {M : Set E}
    (hM : IsLocallyClosed M) {p : E} (hp : p ∈ M) :
    ∃ ρ > (0 : ℝ), IsClosed (M ∩ Metric.closedBall p ρ) := by
  obtain ⟨U, V, hU, hV, rfl⟩ := hM
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU p hp.1
  refine ⟨r / 2, half_pos hr, ?_⟩
  have hsub : Metric.closedBall p (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have heq : (U ∩ V) ∩ Metric.closedBall p (r / 2) = V ∩ Metric.closedBall p (r / 2) := by
    ext x
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hsub h.2, h.1⟩, h.2⟩⟩
  rw [heq]
  exact hV.inter Metric.isClosed_closedBall

end CurveTangent

/-! ### Slice-chart and embedded-submanifold tangent space equivalences -/

section SliceChartTangent

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma fderiv_chart_equiv {r : ℕ∞ω} (hr : 1 ≤ r)
    {e : OpenPartialHomeomorph E (F × G)} {x : E} (hx : x ∈ e.source)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ (F × G) ∧
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have he_diff : DifferentiableAt ℝ e x :=
    ((contMDiffOn_iff_contDiffOn.1 (he.of_le hr)).contDiffAt
      (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hes_diff : DifferentiableAt ℝ e.symm (e x) :=
    ((contMDiffOn_iff_contDiffOn.1 (hesymm.of_le hr)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have hright : HasFDerivAt (fun z ↦ e (e.symm z)) (ContinuousLinearMap.id ℝ (F × G)) (e x) :=
    (hasFDerivAt_id (e x)).congr_of_eventuallyEq
      (e.eventually_right_inverse (e.map_source hx))
  have hleft : HasFDerivAt (fun z ↦ e.symm (e z)) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx)
  have he_at : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by
    rw [e.left_inv hx]; exact he_diff.hasFDerivAt
  exact ⟨(he_at.comp (e x) hes_diff.hasFDerivAt).unique hright,
    (hes_diff.hasFDerivAt.comp x he_diff.hasFDerivAt).unique hleft⟩

private lemma span_tangentConeAt_eq_ker_snd_fderiv_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    Submodule.span ℝ (tangentConeAt ℝ M p) =
      LinearMap.ker ((ContinuousLinearMap.snd ℝ F G).comp (fderiv ℝ e p)).toLinearMap := by
  have hsub := submanifoldTangentSubspace_eq_ker_snd_mfderiv hr hp hpM hslice he hesymm
  rw [← span_tangentConeAt_eq_submanifoldTangentSubspace] at hsub
  ext v
  change v ∈ Submodule.span ℝ (tangentConeAt ℝ M p) ↔ (fderiv ℝ e p v).2 = 0
  have hmem : v ∈ Submodule.span ℝ (tangentConeAt ℝ M p) ↔
      ((ContinuousLinearMap.snd ℝ F G).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F × G) e p)) v = 0 := by
    rw [hsub]; rfl
  rw [hmem]
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F × G) e p v).2 = 0 ↔ (fderiv ℝ e p v).2 = 0
  rw [mfderiv_eq_fderiv]
  rfl

/-- In a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, every vector in
`Submodule.span ℝ (tangentConeAt ℝ M p)` is realized as `deriv γ 0` of a `C^r` curve staying in
`M` on `(-ε, ε)`. -/
theorem span_tangentConeAt_subset_curveTangentSet_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) ⊆ curveTangentSet r M p := by
  intro v hv
  change v ∈ Submodule.span ℝ (tangentConeAt ℝ M p) at hv
  rw [span_tangentConeAt_eq_ker_snd_fderiv_of_sliceChart hr hp hpM hslice he hesymm] at hv
  have hes_diff : DifferentiableAt ℝ e.symm (e p) :=
    ((contMDiffOn_iff_contDiffOn.1 (hesymm.of_le hr)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  have hcomp_id := (fderiv_chart_equiv hr hp he hesymm).2
  let q₀ : F × G := fderiv ℝ e p v
  have hq₀_snd : q₀.2 = 0 := hv
  have hep_snd : (e p).2 = 0 := ((TauCeti.isSliceChart_iff.1 hslice p hp).1 hpM).2
  let α : ℝ → F × G := fun t ↦ e p + t • q₀
  have hpre : α ⁻¹' e.target ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [α] using e.open_target.mem_nhds (e.map_source hp))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hpre
  let γ : ℝ → E := fun t ↦ e.symm (α t)
  have hIoo_sub : Set.Ioo (-δ) δ ⊆ α ⁻¹' e.target := fun t ht ↦ hδ_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hγ_cd : ContDiffOn ℝ r γ (Set.Ioo (-δ) δ) :=
    (contMDiffOn_iff_contDiffOn.1 hesymm).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn hIoo_sub
  have hγM : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ M := fun t ht ↦ by
    have hαt : α t ∈ e.target := hIoo_sub ht
    rw [TauCeti.isSliceChart_iff.1 hslice (γ t) (e.map_target hαt)]
    refine ⟨mem_univ _, ?_⟩
    change (e (e.symm (α t))).2 = 0
    rw [e.right_inv hαt]
    simp [α, hep_snd, hq₀_snd]
  have hγ0 : γ 0 = p := by simp [γ, α, e.left_inv hp]
  have hα_deriv : HasDerivAt α q₀ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const q₀).const_add (e p)
    simpa only [id_eq, one_smul] using h
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hα0 : α 0 = e p := by simp [α]
    have hes_at : HasFDerivAt e.symm (fderiv ℝ e.symm (e p)) (α 0) := by
      rw [hα0]; exact hes_diff.hasFDerivAt
    have hval : (fderiv ℝ e.symm (e p)) q₀ = v := by
      change ((fderiv ℝ e.symm (e p)).comp (fderiv ℝ e p)) v = v
      rw [hcomp_id, ContinuousLinearMap.id_apply]
    have hcomp : HasDerivAt γ (fderiv ℝ e.symm (e p) q₀) 0 := hes_at.comp_hasDerivAt 0 hα_deriv
    rwa [hval] at hcomp
  exact ⟨δ, hδ, γ, hγ_cd, hγM, hγ0, hγ_deriv.deriv⟩

/-- In a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, `curveTangentSet r M p`, `posTangentConeAt M p`,
and `tangentConeAt ℝ M p` all coincide with `Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem curveTangentSet_eq_span_tangentConeAt_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    curveTangentSet r M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) ∧
    posTangentConeAt M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) ∧
    tangentConeAt ℝ M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) := by
  have hsub := span_tangentConeAt_subset_curveTangentSet_of_sliceChart hr hp hpM hslice he hesymm
  have hc_sub := curveTangentSet_subset_posTangentConeAt hr M p
  have hp_sub := posTangentConeAt_subset_tangentConeAt M p
  have ht_sub : tangentConeAt ℝ M p ⊆ (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) :=
    Submodule.subset_span
  exact ⟨Subset.antisymm (hc_sub.trans (hp_sub.trans ht_sub)) hsub,
    Subset.antisymm (hp_sub.trans ht_sub) (hsub.trans hc_sub),
    Subset.antisymm ht_sub (hsub.trans (hc_sub.trans hp_sub))⟩

end SliceChartTangent

section EmbeddedTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and any `1 ≤ r' ≤ r`, the `C^{r'}`
curve-velocity tangent set at `p ∈ M` equals `(Submodule.span ℝ (tangentConeAt ℝ M p) : Set E)`. -/
theorem IsEmbeddedSubmanifold.curveTangentSet_eq_span_tangentConeAt
    {r r' : ℕ∞ω} (hr' : 1 ≤ r') (hrr' : r' ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    curveTangentSet r' M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact (curveTangentSet_eq_span_tangentConeAt_of_sliceChart hr' hpsrc hp hsc
    (he.of_le hrr') (hesymm.of_le hrr')).1

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`), `posTangentConeAt M p` equals
`(Submodule.span ℝ (tangentConeAt ℝ M p) : Set E)`. -/
theorem IsEmbeddedSubmanifold.posTangentConeAt_eq_span_tangentConeAt
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    posTangentConeAt M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact (curveTangentSet_eq_span_tangentConeAt_of_sliceChart hr hpsrc hp hsc he hesymm).2.1

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`), `tangentConeAt ℝ M p` equals
`(Submodule.span ℝ (tangentConeAt ℝ M p) : Set E)`. -/
theorem IsEmbeddedSubmanifold.tangentConeAt_eq_span_tangentConeAt
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    tangentConeAt ℝ M p = (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact (curveTangentSet_eq_span_tangentConeAt_of_sliceChart hr hpsrc hp hsc he hesymm).2.2

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `1 ≤ r' ≤ r`, `curveTangentSet r' M p`
equals `posTangentConeAt M p`. -/
theorem IsEmbeddedSubmanifold.curveTangentSet_eq_posTangentConeAt
    {r r' : ℕ∞ω} (hr' : 1 ≤ r') (hrr' : r' ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    curveTangentSet r' M p = posTangentConeAt M p := by
  rw [hM.curveTangentSet_eq_span_tangentConeAt hr' hrr' hp,
    hM.posTangentConeAt_eq_span_tangentConeAt (hr'.trans hrr') hp]

end EmbeddedTangent

/-! ### Fréchet, limiting, and Mordukhovich normal cones and normal regularity -/

section NormalCones

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- In a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, a continuous linear functional `ξ : StrongDual ℝ E`
lies in `VariationalAnalysis.frechetNormalCone M p` if and only if it annihilates
`Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem mem_frechetNormalCone_iff_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target)
    {ξ : StrongDual ℝ E} :
    ξ ∈ frechetNormalCone M p ↔ ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), ξ v = 0 := by
  have hpos :=
    (curveTangentSet_eq_span_tangentConeAt_of_sliceChart hr hp hpM hslice he hesymm).2.1
  constructor
  · intro hξ v hv
    have hv_pos : v ∈ posTangentConeAt M p := hpos.symm ▸ hv
    have hneg_pos : -v ∈ posTangentConeAt M p :=
      hpos.symm ▸ (Submodule.span ℝ (tangentConeAt ℝ M p)).neg_mem hv
    have h1 : ξ v ≤ 0 := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv_pos
    have h2 : ξ (-v) ≤ 0 := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hneg_pos
    rw [ξ.map_neg] at h2
    linarith
  · intro hξ
    refine ⟨hpM, fun ε hε ↦ ?_⟩
    have he_diff : DifferentiableAt ℝ e p :=
      ((contMDiffOn_iff_contDiffOn.1 (he.of_le hr)).contDiffAt
        (e.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hcomp_id := (fderiv_chart_equiv hr hp he hesymm).1
    let A : E →L[ℝ] F × G := fderiv ℝ e p
    let B : (F × G) →L[ℝ] E := fderiv ℝ e.symm (e p)
    let P : E →L[ℝ] G := (ContinuousLinearMap.snd ℝ F G).comp A
    let S : G →L[ℝ] E := B.comp (ContinuousLinearMap.inr ℝ F G)
    let η : StrongDual ℝ G := ξ.comp S
    have hP_ker : ∀ u : E, u - S (P u) ∈ Submodule.span ℝ (tangentConeAt ℝ M p) := fun u ↦ by
      rw [span_tangentConeAt_eq_ker_snd_fderiv_of_sliceChart hr hp hpM hslice he hesymm,
        LinearMap.mem_ker]
      change (A (u - B (0, (A u).2))).2 = 0
      rw [map_sub]
      change (A u).2 - ((A.comp B) (0, (A u).2)).2 = 0
      rw [hcomp_id, ContinuousLinearMap.id_apply]
      simp
    have hξ_factor : ∀ u : E, ξ u = η (P u) := fun u ↦ by
      change ξ u = ξ (S (P u))
      rw [← sub_eq_zero, ← ξ.map_sub]
      exact hξ (u - S (P u)) (hP_ker u)
    have he_fderiv' : HasFDerivAt e A p := he_diff.hasFDerivAt
    have hη_pos : 0 < ‖η‖ + 1 := by positivity
    have hbound :=
      (he_fderiv'.isLittleO.bound (div_pos hε hη_pos)).filter_mono (nhdsWithin_le_nhds (s := M))
    have hnhds : e.source ∈ 𝓝[M] p := nhdsWithin_le_nhds (e.open_source.mem_nhds hp)
    filter_upwards [hbound, hnhds, self_mem_nhdsWithin] with y hy_err hy_src hyM
    have hep_snd : (e p).2 = 0 := ((TauCeti.isSliceChart_iff.1 hslice p hp).1 hpM).2
    have hey_snd : (e y).2 = 0 := ((TauCeti.isSliceChart_iff.1 hslice y hy_src).1 hyM).2
    have hP_diff : P (y - p) = -(e y - e p - A (y - p)).2 := by simp [P, hep_snd, hey_snd]
    calc
      ξ (y - p) = η (P (y - p)) := hξ_factor (y - p)
      _ ≤ ‖η (P (y - p))‖ := Real.le_norm_self _
      _ ≤ ‖η‖ * ‖P (y - p)‖ := η.le_opNorm _
      _ = ‖η‖ * ‖(e y - e p - A (y - p)).2‖ := by rw [hP_diff, norm_neg]
      _ ≤ ‖η‖ * ‖e y - e p - A (y - p)‖ :=
        mul_le_mul_of_nonneg_left (norm_snd_le _) (norm_nonneg η)
      _ ≤ ‖η‖ * ((ε / (‖η‖ + 1)) * ‖y - p‖) :=
        mul_le_mul_of_nonneg_left hy_err (norm_nonneg η)
      _ ≤ ε * ‖y - p‖ := by
        have hfrac : ‖η‖ * (ε / (‖η‖ + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hη_pos]; nlinarith [norm_nonneg η]
        nlinarith [norm_nonneg (y - p)]

private lemma sliceChart_tangent_transport
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target)
    {u : ℕ → E} (hu : Tendsto u atTop (𝓝 p)) (huM : ∀ n, u n ∈ M)
    {v : E} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ M p)) :
    ∃ w : ℕ → E, Tendsto w atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, w n ∈ Submodule.span ℝ (tangentConeAt ℝ M (u n)) := by
  have he_cont : ContinuousAt e p :=
    (contMDiffOn_iff_contDiffOn.1 he).continuousOn.continuousAt (e.open_source.mem_nhds hp)
  have hes_fderiv_cont : ContinuousOn (fderiv ℝ e.symm) e.target :=
    (contMDiffOn_iff_contDiffOn.1 hesymm).continuousOn_fderiv_of_isOpen e.open_target hr
  let B : E → ((F × G) →L[ℝ] E) := fun x ↦ fderiv ℝ e.symm (e x)
  have hB_cont : ContinuousAt B p :=
    (hes_fderiv_cont.continuousAt (e.open_target.mem_nhds (e.map_source hp))).comp he_cont
  let q₀ : F × G := fderiv ℝ e p v
  have hq₀_snd : q₀.2 = 0 := by
    rwa [span_tangentConeAt_eq_ker_snd_fderiv_of_sliceChart hr hp hpM hslice he hesymm] at hv
  let w : ℕ → E := fun n ↦ B (u n) q₀
  refine ⟨w, ?_, ?_⟩
  · have happly : Tendsto (fun n ↦ B (u n) q₀) atTop (𝓝 (B p q₀)) :=
      ((ContinuousLinearMap.apply ℝ E q₀).continuous.tendsto (B p)).comp (hB_cont.tendsto.comp hu)
    have hBp : B p q₀ = v := by
      change ((fderiv ℝ e.symm (e p)).comp (fderiv ℝ e p)) v = v
      rw [(fderiv_chart_equiv hr hp he hesymm).2, ContinuousLinearMap.id_apply]
    rwa [hBp] at happly
  · filter_upwards [hu.eventually (e.open_source.mem_nhds hp)] with n hn_src
    rw [span_tangentConeAt_eq_ker_snd_fderiv_of_sliceChart hr hn_src (huM n) hslice he hesymm]
    change (((fderiv ℝ e (u n)).comp (fderiv ℝ e.symm (e (u n)))) q₀).2 = 0
    rw [(fderiv_chart_equiv hr hn_src he hesymm).1, ContinuousLinearMap.id_apply]
    exact hq₀_snd

/-- In a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`,
`VariationalAnalysis.limitingNormalCone M p = VariationalAnalysis.frechetNormalCone M p`. -/
theorem limitingNormalCone_eq_frechetNormalCone_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    limitingNormalCone M p = frechetNormalCone M p := by
  refine Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone M p)
  intro ξ hξ
  rcases mem_limitingNormalCone_iff.1 hξ with ⟨u, η, hmem, hu, hη⟩
  rw [mem_frechetNormalCone_iff_of_sliceChart hr hp hpM hslice he hesymm]
  intro v hv
  obtain ⟨w, hw_lim, hw_tan⟩ :=
    sliceChart_tangent_transport hr hp hpM hslice he hesymm hu (fun n ↦ (hmem n).1) hv
  have hpair_lim : Tendsto (fun n ↦ η n (w n)) atTop (𝓝 (ξ v)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (ξ, v)).comp (hη.prodMk_nhds hw_lim)
  have hev_zero : ∀ᶠ n in atTop, η n (w n) = 0 := by
    filter_upwards [hu.eventually (e.open_source.mem_nhds hp), hw_tan] with n hn_src hwn
    exact (mem_frechetNormalCone_iff_of_sliceChart hr hn_src (hmem n).1 hslice he hesymm).1
      (hmem n) (w n) hwn
  exact tendsto_nhds_unique hpair_lim
    (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))

/-- In a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, `M` is normally regular at `p`. -/
theorem isNormallyRegularAt_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    IsNormallyRegularAt M p :=
  ⟨hpM, limitingNormalCone_eq_frechetNormalCone_of_sliceChart hr hp hpM hslice he hesymm⟩

private lemma apply_le_of_mem_epsNormalSet_of_mem_posTangentConeAt
    {ε : ℝ} {M : Set E} {u v : E} {η : StrongDual ℝ E}
    (hη : η ∈ epsNormalSet ε M u) (hv : v ∈ posTangentConeAt M u) :
    η v ≤ ε * ‖v‖ := by
  rcases mem_epsNormalSet_iff.1 hη with ⟨-, -, hineq⟩
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  refine le_of_forall_pos_le_add fun r hr_pos ↦ ?_
  let δ : ℝ := r / (‖v‖ + 1)
  have hxd : Tendsto (fun i ↦ u + d i) l (𝓝[M] u) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  have hev : ∀ᶠ i in l, η (d i) ≤ (ε + δ) * ‖d i‖ := by
    filter_upwards [hxd.eventually (hineq δ (div_pos hr_pos (by positivity)))] with i hi
    simpa using hi
  have hsc : ∀ᶠ i in l, η ((c i : ℝ) • d i) ≤ (ε + δ) * ‖(c i : ℝ) • d i‖ := by
    filter_upwards [hev] with i hi
    have hc : 0 ≤ (c i : ℝ) := (c i).coe_nonneg
    rw [η.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc, ← mul_assoc,
      mul_comm (ε + δ) (c i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hc
  have hle := le_of_tendsto_of_tendsto (η.continuous.tendsto v |>.comp hcd)
    (tendsto_const_nhds.mul (continuous_norm.tendsto v |>.comp hcd)) hsc
  have hbound : δ * ‖v‖ ≤ r := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  linarith

/-- In a real Banach space `E`, in a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, the weak-*
Mordukhovich normal cone equals the Fréchet normal cone. -/
theorem mordukhovichNormalCone_eq_frechetNormalCone_of_sliceChart [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    mordukhovichNormalCone M p = frechetNormalCone M p := by
  refine Subset.antisymm ?_ (frechetNormalCone_subset_mordukhovichNormalCone M p)
  intro ξ hξ
  rcases mem_mordukhovichNormalCone_iff.1 hξ with
    ⟨-, u, ε, η, -, hε, huM, hu, hmem, hweak⟩
  rw [mem_frechetNormalCone_iff_of_sliceChart hr hp hpM hslice he hesymm]
  intro v hv
  have hpt : ∀ x : E, Tendsto (fun n ↦ η n x) atTop (𝓝 (ξ x)) := fun x ↦
    (WeakDual.eval_continuous (𝕜 := ℝ) x).tendsto (WeakDual.toStrongDual.symm ξ) |>.comp hweak
  obtain ⟨C, hC⟩ := banach_steinhaus fun x ↦ by
    obtain ⟨Cₓ, hCₓ⟩ := ((continuous_norm.tendsto (ξ x)).comp (hpt x)).bddAbove_range
    exact ⟨Cₓ, fun n ↦ hCₓ ⟨n, rfl⟩⟩
  obtain ⟨w, hw_lim, hw_tan⟩ := sliceChart_tangent_transport hr hp hpM hslice he hesymm hu huM hv
  have hpair_lim : Tendsto (fun n ↦ η n (w n)) atTop (𝓝 (ξ v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ n, ‖η n (w n) - ξ v‖ ≤ C * ‖w n - v‖ + ‖η n v - ξ v‖ := fun n ↦ by
      rw [show η n (w n) - ξ v = η n (w n - v) + (η n v - ξ v) by rw [map_sub]; ring]
      exact (norm_add_le _ _).trans (add_le_add
        (((η n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) le_rfl)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
    simpa only [mul_zero, add_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.1 hw_lim).const_mul C).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hpt v))
  have hev_bound : ∀ᶠ n in atTop, ‖η n (w n)‖ ≤ ε n * ‖w n‖ := by
    filter_upwards [hu.eventually (e.open_source.mem_nhds hp), hw_tan] with n hn_src hwn
    have hpos :=
      (curveTangentSet_eq_span_tangentConeAt_of_sliceChart hr hn_src (huM n) hslice he hesymm).2.1
    have hwn' : w n ∈ (Submodule.span ℝ (tangentConeAt ℝ M (u n)) : Set E) := hwn
    have hneg' : -(w n) ∈ (Submodule.span ℝ (tangentConeAt ℝ M (u n)) : Set E) :=
      (Submodule.span ℝ (tangentConeAt ℝ M (u n))).neg_mem hwn
    have h1 := apply_le_of_mem_epsNormalSet_of_mem_posTangentConeAt (hmem n) (hpos.symm ▸ hwn')
    have h2 := apply_le_of_mem_epsNormalSet_of_mem_posTangentConeAt (hmem n) (hpos.symm ▸ hneg')
    rw [map_neg, norm_neg] at h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, h1⟩
  have hzero_lim : Tendsto (fun n ↦ η n (w n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_bound
      (by simpa only [Function.comp_apply, zero_mul] using
        hε.mul ((continuous_norm.tendsto v).comp hw_lim))
  exact tendsto_nhds_unique hpair_lim hzero_lim

/-- In a real Banach space `E`, in a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`, `M` is weak-*
normally regular at `p`. -/
theorem isWeakStarNormallyRegularAt_of_sliceChart [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    IsWeakStarNormallyRegularAt M p :=
  ⟨hpM, mordukhovichNormalCone_eq_frechetNormalCone_of_sliceChart hr hp hpM hslice he hesymm⟩

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`, `ξ ∈ frechetNormalCone M p`
if and only if `ξ` annihilates `Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem IsEmbeddedSubmanifold.mem_frechetNormalCone_iff
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) {ξ : StrongDual ℝ E} :
    ξ ∈ frechetNormalCone M p ↔ ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), ξ v = 0 := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact mem_frechetNormalCone_iff_of_sliceChart hr hpsrc hp hsc he hesymm

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`, `frechetNormalCone M p`
coincides with the Fréchet normal cone to `Submodule.span ℝ (tangentConeAt ℝ M p)` at `0`. -/
theorem IsEmbeddedSubmanifold.frechetNormalCone_eq_frechetNormalCone_tangentSubspace
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    frechetNormalCone M p =
      frechetNormalCone (Submodule.span ℝ (tangentConeAt ℝ M p) : Set E) 0 := by
  ext ξ
  rw [hM.mem_frechetNormalCone_iff hr hp, mem_frechetNormalCone_submodule_iff]
  simp only [Submodule.zero_mem, true_and]

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`,
`limitingNormalCone M p = frechetNormalCone M p`. -/
theorem IsEmbeddedSubmanifold.limitingNormalCone_eq_frechetNormalCone
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    limitingNormalCone M p = frechetNormalCone M p := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact limitingNormalCone_eq_frechetNormalCone_of_sliceChart hr hpsrc hp hsc he hesymm

/-- Every `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) is normally regular at every `p ∈ M`. -/
theorem IsEmbeddedSubmanifold.isNormallyRegularAt
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    IsNormallyRegularAt M p :=
  ⟨hp, hM.limitingNormalCone_eq_frechetNormalCone hr hp⟩

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`,
`ξ ∈ limitingNormalCone M p` if and only if `ξ` annihilates
`Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem IsEmbeddedSubmanifold.mem_limitingNormalCone_iff
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) {ξ : StrongDual ℝ E} :
    ξ ∈ limitingNormalCone M p ↔ ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), ξ v = 0 := by
  rw [hM.limitingNormalCone_eq_frechetNormalCone hr hp]
  exact hM.mem_frechetNormalCone_iff hr hp

/-- In a real Banach space `E`, for a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`,
`mordukhovichNormalCone M p = frechetNormalCone M p`. -/
theorem IsEmbeddedSubmanifold.mordukhovichNormalCone_eq_frechetNormalCone [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    mordukhovichNormalCone M p = frechetNormalCone M p := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact mordukhovichNormalCone_eq_frechetNormalCone_of_sliceChart hr hpsrc hp hsc he hesymm

/-- In a real Banach space `E`, every `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) is weak-*
normally regular at every `p ∈ M`. -/
theorem IsEmbeddedSubmanifold.isWeakStarNormallyRegularAt [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    IsWeakStarNormallyRegularAt M p :=
  ⟨hp, hM.mordukhovichNormalCone_eq_frechetNormalCone hr hp⟩

/-- In a real Banach space `E`, for a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) and `p ∈ M`,
`ξ ∈ mordukhovichNormalCone M p` iff `ξ` annihilates `Submodule.span ℝ (tangentConeAt ℝ M p)`. -/
theorem IsEmbeddedSubmanifold.mem_mordukhovichNormalCone_iff [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) {ξ : StrongDual ℝ E} :
    ξ ∈ mordukhovichNormalCone M p ↔
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), ξ v = 0 := by
  rw [hM.mordukhovichNormalCone_eq_frechetNormalCone hr hp]
  exact hM.mem_frechetNormalCone_iff hr hp

/-- Every `C^r` embedded submanifold `M ⊆ E` is closed inside some closed ball around `p ∈ M`. -/
theorem IsEmbeddedSubmanifold.exists_pos_isClosed_inter_closedBall
    {r : ℕ∞ω} {d : ℕ} {M : Set E} (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M)
    {p : E} (hp : p ∈ M) :
    ∃ ρ > (0 : ℝ), IsClosed (M ∩ Metric.closedBall p ρ) :=
  exists_pos_isClosed_inter_closedBall_of_isLocallyClosed hM.isLocallyClosed hp

end NormalCones

/-! ### Inner-product space formulas -/

section InnerProduct

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- In a real inner-product space, in a `C^r` (`1 ≤ r`) slice chart at `p ∈ M`,
`v ∈ innerFrechetNormalCone M p` iff `v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ`. -/
theorem mem_innerFrechetNormalCone_iff_of_sliceChart
    {r : ℕ∞ω} (hr : 1 ≤ r) {M : Set E} {p v : E} {e : OpenPartialHomeomorph E (F × G)}
    (hp : p ∈ e.source) (hpM : p ∈ M)
    (hslice : TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set G)) M)
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F × G) r e e.source)
    (hesymm : ContMDiffOn 𝓘(ℝ, F × G) 𝓘(ℝ, E) r e.symm e.target) :
    v ∈ innerFrechetNormalCone M p ↔ v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ := by
  rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff_of_sliceChart hr hp hpM hslice he
    hesymm, Submodule.mem_orthogonal']
  rfl

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) in a real inner-product space,
`v ∈ innerFrechetNormalCone M p` iff `v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ`. -/
theorem IsEmbeddedSubmanifold.mem_innerFrechetNormalCone_iff
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p v : E} (hp : p ∈ M) :
    v ∈ innerFrechetNormalCone M p ↔ v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ := by
  obtain ⟨e, hpsrc, hsc, he, hesymm⟩ := (isEmbeddedSubmanifold_def 𝓘(ℝ, E) r d M).1 hM |>.2 p hp
  exact mem_innerFrechetNormalCone_iff_of_sliceChart hr hpsrc hp hsc he hesymm

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) in a real inner-product space,
`innerFrechetNormalCone M p = ((Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ : Set E)`. -/
theorem IsEmbeddedSubmanifold.innerFrechetNormalCone_eq_orthogonal
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    innerFrechetNormalCone M p = ((Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ : Set E) := by
  ext v; exact hM.mem_innerFrechetNormalCone_iff hr hp

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) in a real inner-product space,
`innerLimitingNormalCone M p = innerFrechetNormalCone M p`. -/
theorem IsEmbeddedSubmanifold.innerLimitingNormalCone_eq_innerFrechetNormalCone
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    innerLimitingNormalCone M p = innerFrechetNormalCone M p := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    hM.limitingNormalCone_eq_frechetNormalCone hr hp]

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) in a real inner-product space,
`v ∈ innerLimitingNormalCone M p` iff `v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ`. -/
theorem IsEmbeddedSubmanifold.mem_innerLimitingNormalCone_iff
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p v : E} (hp : p ∈ M) :
    v ∈ innerLimitingNormalCone M p ↔ v ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ := by
  rw [hM.innerLimitingNormalCone_eq_innerFrechetNormalCone hr hp]
  exact hM.mem_innerFrechetNormalCone_iff hr hp

/-- For a `C^r` embedded submanifold `M ⊆ E` (`1 ≤ r`) in a real inner-product space,
`innerLimitingNormalCone M p = ((Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ : Set E)`. -/
theorem IsEmbeddedSubmanifold.innerLimitingNormalCone_eq_orthogonal
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M) :
    innerLimitingNormalCone M p = ((Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ : Set E) := by
  ext v; exact hM.mem_innerLimitingNormalCone_iff hr hp

end InnerProduct

/-! ### Local submersions and regular level sets -/

section LocalSubmersion

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- If `M ⊆ E` is locally cut out near `p ∈ M` as `{z ∈ U | g z = 0}` by a `C^r` map `g : E → G`
(`1 ≤ r`) with `Surjective (fderiv ℝ g p)`, then there is an open neighborhood `W ⊆ U` of `p` such
that `M ∩ W` is a `(finrank ℝ E - finrank ℝ G)`-dimensional `C^r` embedded submanifold of `E`. -/
theorem exists_isEmbeddedSubmanifold_inter_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    ∃ W : Set E, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - Module.finrank ℝ G) (M ∩ W) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ G
  have hfin_le : Module.finrank ℝ G ≤ Module.finrank ℝ E := by
    have h := (fderiv ℝ g p).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
    omega
  obtain ⟨R, hR⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hsurj
  have hcomp_id : (fderiv ℝ g p).comp R = ContinuousLinearMap.id ℝ G := by
    ext v; exact hR v
  let Fmap : E → (G →L[ℝ] G) := fun x ↦ (fderiv ℝ g x).comp R
  have hF_cont : ContinuousOn Fmap U :=
    ((ContinuousLinearMap.compL ℝ G E G).flip R).continuous.comp_continuousOn
      (hg.continuousOn_fderiv_of_isOpen hU hr)
  let W : Set E := U ∩ Fmap ⁻¹' {T : G →L[ℝ] G | T.IsInvertible}
  have hW_open : IsOpen W :=
    hF_cont.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hpW : p ∈ W := ⟨hpU, by
    change ((fderiv ℝ g p).comp R).IsInvertible
    rw [hcomp_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ G, rfl⟩⟩
  let d : ℕ := Module.finrank ℝ E - Module.finrank ℝ G
  have hdim_cod : Module.finrank ℝ G = Module.finrank ℝ (Fin (Module.finrank ℝ E - d) → ℝ) := by
    rw [Module.finrank_fin_fun]; dsimp only [d]; omega
  let eG : G ≃L[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    (LinearEquiv.ofFinrankEq G (Fin (Module.finrank ℝ E - d) → ℝ) hdim_cod).toContinuousLinearEquiv
  let g' : E → (Fin (Module.finrank ℝ E - d) → ℝ) := fun z ↦ eG (g z)
  have hg'_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) r g' W := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (eG.contDiff.contDiffOn (s := Set.univ)).comp (hg.mono inter_subset_left)
      (fun _ _ ↦ mem_univ _)
  have hMW_eq : (M ∩ W) ∩ W = {z ∈ W | g' z = 0} := by
    ext z
    constructor
    · rintro ⟨⟨hzM, hzW⟩, -⟩
      have hzMU : z ∈ M ∩ U := ⟨hzM, hzW.1⟩
      rw [hMU] at hzMU
      exact ⟨hzW, by simp [g', hzMU.2]⟩
    · rintro ⟨hzW, hgz⟩
      have hzMU : z ∈ M ∩ U := hMU ▸ ⟨hzW.1, eG.injective (by simpa [g'] using hgz)⟩
      exact ⟨⟨hzMU.1, hzW⟩, hzW⟩
  refine ⟨W, hW_open, hpW, inter_subset_left,
    isEmbeddedSubmanifold_of_local_submersion hr (Nat.sub_le _ _) fun y hy ↦ ?_⟩
  refine ⟨W, g', hW_open, hy.2, hg'_cd, hMW_eq, ?_⟩
  have hsurj_y : Surjective (fderiv ℝ g y) := fun v ↦ by
    obtain ⟨w, hw⟩ := hy.2.2.surjective v
    exact ⟨R w, hw⟩
  have hg_diff : DifferentiableAt ℝ g y :=
    ((hg.of_le hr).contDiffAt (hU.mem_nhds hy.2.1)).differentiableAt (by simp)
  have hg'_mf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin (Module.finrank ℝ E - d) → ℝ) g' y =
      (eG : G →L[ℝ] Fin (Module.finrank ℝ E - d) → ℝ).comp (fderiv ℝ g y) :=
    (eG.toContinuousLinearMap.hasFDerivAt.comp y hg_diff.hasFDerivAt).hasMFDerivAt.mfderiv
  rw [hg'_mf]
  exact eG.surjective.comp hsurj_y

/-- If `M ⊆ E` is locally cut out near `p ∈ M` as `{z ∈ U | g z = 0}` by a `C^r` map `g : E → G`
(`1 ≤ r`) with `Surjective (fderiv ℝ g p)`, then
`Submodule.span ℝ (tangentConeAt ℝ M p) = LinearMap.ker (fderiv ℝ g p).toLinearMap`. -/
theorem span_tangentConeAt_eq_ker_fderiv_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U) (hpM : p ∈ M)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    Submodule.span ℝ (tangentConeAt ℝ M p) = LinearMap.ker (fderiv ℝ g p).toLinearMap := by
  have hker := submanifoldTangentSubspace_eq_ker_mfderiv_of_local_submersion hr hU hpU hpM
    (contMDiffOn_iff_contDiffOn.2 hg) hMU fun w ↦ by
      obtain ⟨v, hv⟩ := hsurj w
      exact ⟨v, by rw [mfderiv_eq_fderiv]; exact hv⟩
  rw [← span_tangentConeAt_eq_submanifoldTangentSubspace] at hker
  ext v
  change v ∈ Submodule.span ℝ (tangentConeAt ℝ M p) ↔ fderiv ℝ g p v = 0
  have hmem : v ∈ Submodule.span ℝ (tangentConeAt ℝ M p) ↔
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g p) v = 0 := by rw [hker]; rfl
  rw [hmem]
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g p v = 0 ↔ fderiv ℝ g p v = 0
  rw [mfderiv_eq_fderiv]
  rfl

/-- Under a `C^r` local submersion (`1 ≤ r`) cutting out `M` near `p ∈ M`, both
`curveTangentSet r M p` and `posTangentConeAt M p` equal
`LinearMap.ker (fderiv ℝ g p).toLinearMap`. -/
theorem curveTangentSet_eq_ker_fderiv_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U) (hpM : p ∈ M)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    curveTangentSet r M p = (LinearMap.ker (fderiv ℝ g p).toLinearMap : Set E) ∧
    posTangentConeAt M p = (LinearMap.ker (fderiv ℝ g p).toLinearMap : Set E) := by
  obtain ⟨W, hW, hpW, -, hMW⟩ :=
    exists_isEmbeddedSubmanifold_inter_of_local_submersion hr hU hpU hg hMU hsurj
  have hspan : Submodule.span ℝ (tangentConeAt ℝ (M ∩ W) p) =
      LinearMap.ker (fderiv ℝ g p).toLinearMap := by
    rw [span_tangentConeAt_eq_submanifoldTangentSubspace,
      submanifoldTangentSubspace_inter_isOpen hW hpW,
      ← span_tangentConeAt_eq_submanifoldTangentSubspace]
    exact span_tangentConeAt_eq_ker_fderiv_of_local_submersion hr hU hpU hpM hg hMU hsurj
  refine ⟨?_, ?_⟩
  · rw [← curveTangentSet_inter_isOpen r hW hpW,
      hMW.curveTangentSet_eq_span_tangentConeAt hr le_rfl ⟨hpM, hpW⟩, hspan]
  · rw [posTangentConeAt, ← tangentConeAt_inter_nhds (hW.mem_nhds hpW),
      ← posTangentConeAt, hMW.posTangentConeAt_eq_span_tangentConeAt hr ⟨hpM, hpW⟩, hspan]

/-- Under a `C^r` local submersion (`1 ≤ r`) cutting out `M` near `p ∈ M`, `M` is normally
regular and weak-* normally regular at `p`. -/
theorem isNormallyRegularAt_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U) (hpM : p ∈ M)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    IsNormallyRegularAt M p ∧ IsWeakStarNormallyRegularAt M p := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, hW, hpW, -, hMW⟩ :=
    exists_isEmbeddedSubmanifold_inter_of_local_submersion hr hU hpU hg hMU hsurj
  have hloc : M ∩ W =ᶠ[𝓝 p] M := by
    filter_upwards [hW.mem_nhds hpW] with x hx; simp [hx]
  refine ⟨(isNormallyRegularAt_inter_isOpen_iff hW hpW).1 (hMW.isNormallyRegularAt hr ⟨hpM, hpW⟩),
    hpM, ?_⟩
  rw [← mordukhovichNormalCone_eq_of_eventuallyEq_nhds hloc,
    ← frechetNormalCone_inter_isOpen hW hpW]
  exact hMW.mordukhovichNormalCone_eq_frechetNormalCone hr ⟨hpM, hpW⟩

/-- Under a `C^r` local submersion (`1 ≤ r`) cutting out `M` near `p ∈ M`, `frechetNormalCone M p`,
`limitingNormalCone M p`, and `mordukhovichNormalCone M p` all equal
`Set.range (adjointCLM (fderiv ℝ g p))`. -/
theorem frechetNormalCone_eq_range_adjointCLM_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U) (hpM : p ∈ M)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    frechetNormalCone M p = Set.range (adjointCLM (fderiv ℝ g p)) ∧
    limitingNormalCone M p = Set.range (adjointCLM (fderiv ℝ g p)) ∧
    mordukhovichNormalCone M p = Set.range (adjointCLM (fderiv ℝ g p)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ G
  obtain ⟨W, hW, hpW, -, hMW⟩ :=
    exists_isEmbeddedSubmanifold_inter_of_local_submersion hr hU hpU hg hMU hsurj
  have hfr : frechetNormalCone M p = Set.range (adjointCLM (fderiv ℝ g p)) := by
    ext ξ
    rw [← frechetNormalCone_inter_isOpen hW hpW, hMW.mem_frechetNormalCone_iff hr ⟨hpM, hpW⟩,
      span_tangentConeAt_eq_submanifoldTangentSubspace,
      submanifoldTangentSubspace_inter_isOpen hW hpW,
      ← span_tangentConeAt_eq_submanifoldTangentSubspace,
      span_tangentConeAt_eq_ker_fderiv_of_local_submersion hr hU hpU hpM hg hMU hsurj,
      mem_range_adjointCLM_iff_ker_le hsurj]
    rfl
  obtain ⟨hreg, hwreg⟩ := isNormallyRegularAt_of_local_submersion hr hU hpU hpM hg hMU hsurj
  exact ⟨hfr, hreg.2.trans hfr, hwreg.2.trans hfr⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ G] in
private lemma preimage_sub_eq_zero_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} {p : E} {g : E → G} {c : G}
    (hU : IsOpen U) (hpU : p ∈ U) (hg : ContDiffOn ℝ r g U) (hsurj : Surjective (fderiv ℝ g p)) :
    ContDiffOn ℝ r (fun z ↦ g z - c) U ∧
    (g ⁻¹' {c}) ∩ U = {z ∈ U | g z - c = 0} ∧
    fderiv ℝ (fun z ↦ g z - c) p = fderiv ℝ g p ∧
    Surjective (fderiv ℝ (fun z ↦ g z - c) p) := by
  have hdiff : DifferentiableAt ℝ g p :=
    ((hg.of_le hr).contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hfderiv : fderiv ℝ (fun z ↦ g z - c) p = fderiv ℝ g p :=
    (hdiff.hasFDerivAt.sub_const c).fderiv
  refine ⟨hg.sub contDiffOn_const, ?_, hfderiv, by rwa [hfderiv]⟩
  ext z; simp [sub_eq_zero, and_comm]

/-- Regular level set normal regularity: at `p ∈ g ⁻¹' {c}` where `g : E → G` is `C^r` (`1 ≤ r`)
on an open neighborhood `U` of `p` and `Surjective (fderiv ℝ g p)`, `g ⁻¹' {c}` is both normally
regular and weak-* normally regular at `p`. -/
theorem isNormallyRegularAt_preimage_regularValue
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} {p : E} {g : E → G} {c : G}
    (hU : IsOpen U) (hpU : p ∈ U) (hgp : g p = c)
    (hg : ContDiffOn ℝ r g U) (hsurj : Surjective (fderiv ℝ g p)) :
    IsNormallyRegularAt (g ⁻¹' {c}) p ∧ IsWeakStarNormallyRegularAt (g ⁻¹' {c}) p := by
  obtain ⟨hg', hMU, -, hsurj'⟩ := preimage_sub_eq_zero_submersion hr hU hpU hg hsurj
  exact isNormallyRegularAt_of_local_submersion hr hU hpU hgp hg' hMU hsurj'

/-- Exact dual normal cones `Set.range (adjointCLM (fderiv ℝ g p))` for a regular fiber `g ⁻¹' {c}`
at `p`. -/
theorem limitingNormalCone_preimage_regularValue
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} {p : E} {g : E → G} {c : G}
    (hU : IsOpen U) (hpU : p ∈ U) (hgp : g p = c)
    (hg : ContDiffOn ℝ r g U) (hsurj : Surjective (fderiv ℝ g p)) :
    limitingNormalCone (g ⁻¹' {c}) p = Set.range (adjointCLM (fderiv ℝ g p)) := by
  obtain ⟨hg', hMU, hfderiv, hsurj'⟩ := preimage_sub_eq_zero_submersion hr hU hpU hg hsurj
  simpa [hfderiv] using
    (frechetNormalCone_eq_range_adjointCLM_of_local_submersion hr hU hpU hgp hg' hMU hsurj').2.1

end LocalSubmersion

section LocalSubmersionInner

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- In finite-dimensional real inner-product spaces, under a `C^r` local submersion (`1 ≤ r`)
cutting out `M` near `p ∈ M`, both `innerFrechetNormalCone M p` and `innerLimitingNormalCone M p`
equal `(LinearMap.ker (fderiv ℝ g p).toLinearMap)ᗮ = Set.range (fderiv ℝ g p).adjoint`. -/
theorem innerLimitingNormalCone_eq_range_adjoint_of_local_submersion
    {r : ℕ∞ω} (hr : 1 ≤ r) {M U : Set E} {p : E} {g : E → G}
    (hU : IsOpen U) (hpU : p ∈ U) (hpM : p ∈ M)
    (hg : ContDiffOn ℝ r g U) (hMU : M ∩ U = {z ∈ U | g z = 0})
    (hsurj : Surjective (fderiv ℝ g p)) :
    innerFrechetNormalCone M p = Set.range (fderiv ℝ g p).adjoint ∧
    innerLimitingNormalCone M p = Set.range (fderiv ℝ g p).adjoint := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ G
  obtain ⟨W, hW, hpW, -, hMW⟩ :=
    exists_isEmbeddedSubmanifold_inter_of_local_submersion hr hU hpU hg hMU hsurj
  have horth :
      ((Submodule.span ℝ (tangentConeAt ℝ (M ∩ W) p))ᗮ : Set E) =
        Set.range (fderiv ℝ g p).adjoint := by
    rw [span_tangentConeAt_eq_submanifoldTangentSubspace,
      submanifoldTangentSubspace_inter_isOpen hW hpW,
      ← span_tangentConeAt_eq_submanifoldTangentSubspace,
      span_tangentConeAt_eq_ker_fderiv_of_local_submersion hr hU hpU hpM hg hMU hsurj]
    have hker := (fderiv ℝ g p).toLinearMap.orthogonal_ker
    rw [LinearMap.adjoint_eq_toCLM_adjoint] at hker
    have hclm : (fderiv ℝ g p).toLinearMap.toContinuousLinearMap = fderiv ℝ g p := by ext; rfl
    rw [hclm] at hker
    change (((fderiv ℝ g p).ker)ᗮ : Set E) = Set.range (fderiv ℝ g p).adjoint
    rw [hker]
    rfl
  have hfr : innerFrechetNormalCone M p = Set.range (fderiv ℝ g p).adjoint := by
    ext v
    rw [mem_innerFrechetNormalCone_iff, ← frechetNormalCone_inter_isOpen hW hpW,
      ← mem_innerFrechetNormalCone_iff, hMW.mem_innerFrechetNormalCone_iff hr ⟨hpM, hpW⟩, ← horth]
    rfl
  have hlim : innerLimitingNormalCone M p = Set.range (fderiv ℝ g p).adjoint := by
    ext v
    rw [mem_innerLimitingNormalCone_iff,
      (isNormallyRegularAt_of_local_submersion hr hU hpU hpM hg hMU hsurj).1.2,
      ← mem_innerFrechetNormalCone_iff, hfr]
  exact ⟨hfr, hlim⟩

/-- In finite-dimensional real inner-product spaces, for a regular level set `g ⁻¹' {c}` of a `C^r`
map `g : E → G` (`1 ≤ r`) at `p` with `g p = c` and `Surjective (fderiv ℝ g p)`,
`innerLimitingNormalCone (g ⁻¹' {c}) p = Set.range (fderiv ℝ g p).adjoint`. -/
theorem innerLimitingNormalCone_preimage_regularValue
    {r : ℕ∞ω} (hr : 1 ≤ r) {U : Set E} {p : E} {g : E → G} {c : G}
    (hU : IsOpen U) (hpU : p ∈ U) (hgp : g p = c)
    (hg : ContDiffOn ℝ r g U) (hsurj : Surjective (fderiv ℝ g p)) :
    innerLimitingNormalCone (g ⁻¹' {c}) p = Set.range (fderiv ℝ g p).adjoint := by
  obtain ⟨hg', hMU, hfderiv, hsurj'⟩ := preimage_sub_eq_zero_submersion hr hU hpU hg hsurj
  simpa [hfderiv] using
    (innerLimitingNormalCone_eq_range_adjoint_of_local_submersion hr hU hpU hgp hg' hMU hsurj').2

end LocalSubmersionInner

/-! ### First-order optimality on smooth embedded submanifolds -/

section Optimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order optimality for local minima on an embedded submanifold (`HasFDerivAt`)**. -/
theorem hasFDerivAt_apply_eq_zero_of_isLocalMinOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} {φ' : StrongDual ℝ E}
    (hmin : IsLocalMinOn φ M p) (hφ : HasFDerivAt φ φ' p) :
    (∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), φ' v = 0) ∧
      φ' ∈ limitingNormalCone M p ∧ (-φ') ∈ limitingNormalCone M p := by
  have hneg : -φ' ∈ frechetNormalCone M p :=
    neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt hp hmin hφ
  have hvan : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), φ' v = 0 := fun v hv ↦ by
    have h0 := (hM.mem_frechetNormalCone_iff hr hp).1 hneg v hv
    change -(φ' v) = 0 at h0
    linarith
  have hpos : φ' ∈ frechetNormalCone M p := (hM.mem_frechetNormalCone_iff hr hp).2 hvan
  exact ⟨hvan, frechetNormalCone_subset_limitingNormalCone M p hpos,
    frechetNormalCone_subset_limitingNormalCone M p hneg⟩

/-- **First-order optimality for local minima on an embedded submanifold (`fderiv`)**. -/
theorem fderiv_apply_eq_zero_of_isLocalMinOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} (hmin : IsLocalMinOn φ M p) (hφ : DifferentiableAt ℝ φ p) :
    (∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), fderiv ℝ φ p v = 0) ∧
      fderiv ℝ φ p ∈ limitingNormalCone M p ∧ (-fderiv ℝ φ p) ∈ limitingNormalCone M p :=
  hasFDerivAt_apply_eq_zero_of_isLocalMinOn hr hM hp hmin hφ.hasFDerivAt

/-- **First-order optimality for local maxima on an embedded submanifold (`HasFDerivAt`)**. -/
theorem hasFDerivAt_apply_eq_zero_of_isLocalMaxOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} {φ' : StrongDual ℝ E}
    (hmax : IsLocalMaxOn φ M p) (hφ : HasFDerivAt φ φ' p) :
    (∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), φ' v = 0) ∧
      φ' ∈ limitingNormalCone M p ∧ (-φ') ∈ limitingNormalCone M p := by
  have hres := hasFDerivAt_apply_eq_zero_of_isLocalMinOn hr hM hp (IsLocalMaxOn.neg hmax) hφ.neg
  refine ⟨fun v hv ↦ by simpa using hres.1 v hv, ?_, ?_⟩
  · simpa using hres.2.2
  · simpa using hres.2.1

/-- **First-order optimality for local maxima on an embedded submanifold (`fderiv`)**. -/
theorem fderiv_apply_eq_zero_of_isLocalMaxOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} (hmax : IsLocalMaxOn φ M p) (hφ : DifferentiableAt ℝ φ p) :
    (∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ M p), fderiv ℝ φ p v = 0) ∧
      fderiv ℝ φ p ∈ limitingNormalCone M p ∧ (-fderiv ℝ φ p) ∈ limitingNormalCone M p :=
  hasFDerivAt_apply_eq_zero_of_isLocalMaxOn hr hM hp hmax hφ.hasFDerivAt

end Optimality

section OptimalityInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Gradient optimality for local minima on an embedded submanifold (`HasGradientAt`)**. -/
theorem hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMinOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} {g : E} (hmin : IsLocalMinOn φ M p) (hφ : HasGradientAt φ g p) :
    g ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ ∧ g ∈ innerLimitingNormalCone M p := by
  have hres := hasFDerivAt_apply_eq_zero_of_isLocalMinOn hr hM hp hmin hφ.hasFDerivAt
  have hmem : g ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    simpa [InnerProductSpace.toDual_apply_apply] using hres.1 v hv
  exact ⟨hmem, (hM.mem_innerLimitingNormalCone_iff hr hp).2 hmem⟩

/-- **Gradient optimality for local minima on an embedded submanifold (`gradient`)**. -/
theorem gradient_mem_innerLimitingNormalCone_of_isLocalMinOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} (hmin : IsLocalMinOn φ M p) (hφ : DifferentiableAt ℝ φ p) :
    gradient φ p ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ ∧
      gradient φ p ∈ innerLimitingNormalCone M p :=
  hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMinOn hr hM hp hmin hφ.hasGradientAt

/-- **Gradient optimality for local maxima on an embedded submanifold (`HasGradientAt`)**. -/
theorem hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMaxOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} {g : E} (hmax : IsLocalMaxOn φ M p) (hφ : HasGradientAt φ g p) :
    g ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ ∧ g ∈ innerLimitingNormalCone M p := by
  have hres := hasFDerivAt_apply_eq_zero_of_isLocalMaxOn hr hM hp hmax hφ.hasFDerivAt
  have hmem : g ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    simpa [InnerProductSpace.toDual_apply_apply] using hres.1 v hv
  exact ⟨hmem, (hM.mem_innerLimitingNormalCone_iff hr hp).2 hmem⟩

/-- **Gradient optimality for local maxima on an embedded submanifold (`gradient`)**. -/
theorem gradient_mem_innerLimitingNormalCone_of_isLocalMaxOn
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {M : Set E}
    (hM : IsEmbeddedSubmanifold 𝓘(ℝ, E) r d M) {p : E} (hp : p ∈ M)
    {φ : E → ℝ} (hmax : IsLocalMaxOn φ M p) (hφ : DifferentiableAt ℝ φ p) :
    gradient φ p ∈ (Submodule.span ℝ (tangentConeAt ℝ M p))ᗮ ∧
      gradient φ p ∈ innerLimitingNormalCone M p :=
  hasGradientAt_mem_innerLimitingNormalCone_of_isLocalMaxOn hr hM hp hmax hφ.hasGradientAt

end OptimalityInner

/-! ### Canonical examples: spheres and linear subspaces -/

section CanonicalExamples

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma sphere_eq_preimage_norm_sq (c : E) {R : ℝ} (hR : 0 ≤ R) :
    Metric.sphere c R = (fun x : E ↦ ‖x - c‖ ^ 2) ⁻¹' {R ^ 2} := by
  ext x
  simp only [Metric.mem_sphere, dist_eq_norm, mem_preimage, mem_singleton_iff]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (x - c), sq_nonneg (‖x - c‖ - R)]⟩

omit [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_norm_sub_sq (c p : E) :
    HasFDerivAt (fun x : E ↦ ‖x - c‖ ^ 2) ((2 : ℝ) • innerSL ℝ (p - c)) p := by
  have hsub : HasFDerivAt (fun x : E ↦ x - c) (ContinuousLinearMap.id ℝ E) p :=
    (hasFDerivAt_id p).sub_const c
  have hcomp := (hasStrictFDerivAt_norm_sq (p - c)).hasFDerivAt.comp p hsub
  have hfn : (fun x : E ↦ ‖x‖ ^ 2) ∘ (fun x : E ↦ x - c) = fun x : E ↦ ‖x - c‖ ^ 2 := rfl
  have hderiv : (2 • innerSL ℝ (p - c)).comp (ContinuousLinearMap.id ℝ E) =
      (2 : ℝ) • innerSL ℝ (p - c) := by ext v; simp
  rw [hfn, hderiv] at hcomp
  exact hcomp

private lemma sphere_mem_nontrivial_finrank {c p : E} {R : ℝ} (hR : 0 < R)
    (hp : p ∈ Metric.sphere c R) :
    1 ≤ Module.finrank ℝ E := by
  have hp_ne : p - c ≠ 0 := by
    intro h0
    have hnorm : ‖p - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
    rw [h0, norm_zero] at hnorm
    exact hR.ne hnorm
  have : Nontrivial E := ⟨⟨p - c, 0, hp_ne⟩⟩
  exact Module.finrank_pos

omit [FiniteDimensional ℝ E] in
private lemma sphere_surjective_fderiv {c x : E} {R : ℝ} (hR : 0 < R)
    (hx : ‖x - c‖ ^ 2 = R ^ 2) :
    Surjective ((2 : ℝ) • innerSL ℝ (x - c)) := by
  refine LinearMap.surjective_of_ne_zero (f := ((2 : ℝ) • innerSL ℝ (x - c)).toLinearMap) ?_
  intro hzero
  have hval := DFunLike.congr_fun hzero (x - c)
  change (2 : ℝ) * ⟪x - c, x - c⟫ = 0 at hval
  rw [real_inner_self_eq_norm_sq, hx] at hval
  nlinarith [sq_pos_of_pos hR]

/-- Every sphere `Metric.sphere c R` (`R > 0`) in a nontrivial finite-dimensional real
inner-product space `E` is a `(finrank ℝ E - 1)`-dimensional `C^r` embedded submanifold for every
regularity `r : ℕ∞ω`. -/
theorem isEmbeddedSubmanifold_sphere (r : ℕ∞ω) (c : E) {R : ℝ} (hR : 0 < R)
    (hdim : 1 ≤ Module.finrank ℝ E) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ E - 1) (Metric.sphere c R) := by
  have hr : 1 ≤ max r 1 := le_max_right r 1
  refine isEmbeddedSubmanifold_mono_regularity (le_max_left r 1) ?_
  rw [sphere_eq_preimage_norm_sq c hR.le]
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (max r 1) (fun x : E ↦ ‖x - c‖ ^ 2) := by
    rw [contMDiff_iff_contDiff]
    exact (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x - c‖ ^ 2) (R ^ 2) := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, (hasFDerivAt_norm_sub_sq c x).fderiv]
    exact sphere_surjective_fderiv hR hx
  simpa only [Module.finrank_self] using
    isEmbeddedSubmanifold_preimage_regularValue hr hg
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ)) (x := R ^ 2)) hreg (by simpa using hdim)

/-- At every point `p ∈ Metric.sphere c R` (`R > 0`) in a finite-dimensional real inner-product
space, the tangent subspace `Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere c R) p)` equals
`(Submodule.span ℝ {p - c})ᗮ`. -/
theorem span_tangentConeAt_sphere (c : E) {R : ℝ} (hR : 0 < R)
    {p : E} (hp : p ∈ Metric.sphere c R) :
    Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere c R) p) =
      (Submodule.span ℝ ({p - c} : Set E))ᗮ := by
  have hnorm : ‖p - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hp
  have hg_cd : ContDiffOn ℝ 1 (fun x : E ↦ ‖x - c‖ ^ 2 - R ^ 2) Set.univ :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).contDiffOn
  have hMU : Metric.sphere c R ∩ Set.univ = {z ∈ Set.univ | ‖z - c‖ ^ 2 - R ^ 2 = 0} := by
    rw [inter_univ, sphere_eq_preimage_norm_sq c hR.le]
    ext z; simp [sub_eq_zero]
  have hfderiv : fderiv ℝ (fun x : E ↦ ‖x - c‖ ^ 2 - R ^ 2) p = (2 : ℝ) • innerSL ℝ (p - c) :=
    ((hasFDerivAt_norm_sub_sq c p).sub_const (R ^ 2)).fderiv
  have hsurj : Surjective (fderiv ℝ (fun x : E ↦ ‖x - c‖ ^ 2 - R ^ 2) p) := by
    rw [hfderiv]; exact sphere_surjective_fderiv hR (by rw [hnorm])
  rw [span_tangentConeAt_eq_ker_fderiv_of_local_submersion le_rfl isOpen_univ (mem_univ p) hp
    hg_cd hMU hsurj, hfderiv]
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul,
    innerSL_apply_apply, mul_eq_zero, or_iff_right (by norm_num),
    Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- At every point `p ∈ Metric.sphere c R` (`R > 0`), the `C^r` curve-velocity tangent set
(`1 ≤ r`) coincides with `(Submodule.span ℝ {p - c})ᗮ`. -/
theorem curveTangentSet_sphere {r : ℕ∞ω} (hr : 1 ≤ r) (c : E) {R : ℝ} (hR : 0 < R)
    {p : E} (hp : p ∈ Metric.sphere c R) :
    curveTangentSet r (Metric.sphere c R) p =
      ((Submodule.span ℝ ({p - c} : Set E))ᗮ : Set E) := by
  rw [(isEmbeddedSubmanifold_sphere r c hR
    (sphere_mem_nontrivial_finrank hR hp)).curveTangentSet_eq_span_tangentConeAt hr le_rfl hp,
    span_tangentConeAt_sphere c hR hp]

/-- Every sphere `Metric.sphere c R` (`R > 0`) in a finite-dimensional real inner-product space
is normally regular and weak-* normally regular at every `p ∈ Metric.sphere c R`. -/
theorem isNormallyRegularAt_sphere (c : E) {R : ℝ} (hR : 0 < R)
    {p : E} (hp : p ∈ Metric.sphere c R) :
    IsNormallyRegularAt (Metric.sphere c R) p ∧
    IsWeakStarNormallyRegularAt (Metric.sphere c R) p := by
  have := FiniteDimensional.completeSpace ℝ E
  have hM := isEmbeddedSubmanifold_sphere 1 c hR (sphere_mem_nontrivial_finrank hR hp)
  exact ⟨hM.isNormallyRegularAt le_rfl hp, hM.isWeakStarNormallyRegularAt le_rfl hp⟩

/-- At every point `p ∈ Metric.sphere c R` (`R > 0`), both `innerFrechetNormalCone` and
`innerLimitingNormalCone` equal `Submodule.span ℝ {p - c}`. -/
theorem innerLimitingNormalCone_sphere (c : E) {R : ℝ} (hR : 0 < R)
    {p : E} (hp : p ∈ Metric.sphere c R) :
    innerLimitingNormalCone (Metric.sphere c R) p =
      (Submodule.span ℝ ({p - c} : Set E) : Set E) ∧
    innerFrechetNormalCone (Metric.sphere c R) p =
      (Submodule.span ℝ ({p - c} : Set E) : Set E) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hM := isEmbeddedSubmanifold_sphere 1 c hR (sphere_mem_nontrivial_finrank hR hp)
  have horth :
      ((Submodule.span ℝ (tangentConeAt ℝ (Metric.sphere c R) p))ᗮ : Set E) =
        (Submodule.span ℝ ({p - c} : Set E) : Set E) := by
    rw [span_tangentConeAt_sphere c hR hp]
    congr 1
    exact (Submodule.span ℝ ({p - c} : Set E)).orthogonal_orthogonal
  exact ⟨hM.innerLimitingNormalCone_eq_orthogonal le_rfl hp |>.trans horth,
    hM.innerFrechetNormalCone_eq_orthogonal le_rfl hp |>.trans horth⟩

end Sphere

section SubmoduleExample

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every linear subspace `W : Submodule ℝ E` of a finite-dimensional real normed space `E` is a
`(finrank ℝ W)`-dimensional `C^r` embedded submanifold of `E` for every `r : ℕ∞ω`. -/
theorem isEmbeddedSubmanifold_submodule (r : ℕ∞ω) (W : Submodule ℝ E) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E) r (Module.finrank ℝ W) (W : Set E) := by
  let d : ℕ := Module.finrank ℝ W
  have hd_le : d ≤ Module.finrank ℝ E := Submodule.finrank_le W
  obtain ⟨L, hL⟩ := W.exists_isCompl
  have hdim_L : Module.finrank ℝ L = Module.finrank ℝ E - d := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hL
    dsimp only [d]; omega
  let eW : W ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofFinrankEq W (Fin d → ℝ) (by simp [d])).toContinuousLinearEquiv
  let eL : L ≃L[ℝ] (Fin (Module.finrank ℝ E - d) → ℝ) :=
    (LinearEquiv.ofFinrankEq L (Fin (Module.finrank ℝ E - d) → ℝ)
      (by simp [hdim_L])).toContinuousLinearEquiv
  let prodEq : (W × L) ≃ₗ[ℝ] E := W.prodEquivOfIsCompl L hL
  let φ_lin : E ≃L[ℝ] ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    (prodEq.symm.toContinuousLinearEquiv).trans (eW.prodCongr eL)
  let e : OpenPartialHomeomorph E ((Fin d → ℝ) × (Fin (Module.finrank ℝ E - d) → ℝ)) :=
    φ_lin.toHomeomorph.toOpenPartialHomeomorph
  refine isEmbeddedSubmanifold_of_sliceCharts (F := Fin d → ℝ)
    (G := Fin (Module.finrank ℝ E - d) → ℝ) (by simp [d]) (by simp [d]; omega)
    fun y _ ↦ ⟨e, mem_univ y, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z _ ↦ ?_
    change z ∈ W ↔ (eW (prodEq.symm z).1, eL (prodEq.symm z).2) ∈
      Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and, map_eq_zero_iff _ eL.injective]
    exact (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W L hL).symm
  · rw [contMDiffOn_iff_contDiffOn]; exact φ_lin.contDiff.contDiffOn
  · rw [contMDiffOn_iff_contDiffOn]; exact φ_lin.symm.contDiff.contDiffOn

end SubmoduleExample

end CanonicalExamples

/-! ### `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- **Positive `[Nontrivial]` witness for normal regularity and normal cones**: on any nontrivial
finite-dimensional real inner-product space `E`, `Metric.sphere 0 1` contains a point `p ≠ 0` at
which it is normally regular, weak-* normally regular, and satisfies
`p ∈ innerLimitingNormalCone (Metric.sphere 0 1) p`. -/
theorem exists_nontrivial_isNormallyRegularAt_embeddedSubmanifold
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    ∃ (M : Set E) (p : E),
      p ∈ M ∧ IsNormallyRegularAt M p ∧ IsWeakStarNormallyRegularAt M p ∧
      p ∈ innerLimitingNormalCone M p ∧ p ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let p : E := ‖v‖⁻¹ • v
  have hp_norm : ‖p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  have hp_mem : p ∈ Metric.sphere (0 : E) 1 := by simpa [Metric.mem_sphere, dist_zero_right]
  obtain ⟨hreg, hwreg⟩ := isNormallyRegularAt_sphere 0 one_pos hp_mem
  refine ⟨Metric.sphere 0 1, p, hp_mem, hreg, hwreg, ?_, ?_⟩
  · rw [(innerLimitingNormalCone_sphere 0 one_pos hp_mem).1, sub_zero]
    exact Submodule.subset_span (mem_singleton p)
  · intro h0; rw [h0, norm_zero] at hp_norm; norm_num at hp_norm

/-- Concrete 2D `[Nontrivial]` positive and negative witness on the unit circle in
`EuclideanSpace ℝ (Fin 2)` at `p₀ = (1, 0)`. -/
theorem sphere_eucl2_tangent_and_normal_witness :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let p₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let t₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsNormallyRegularAt S p₀ ∧
      t₀ ∈ curveTangentSet ⊤ S p₀ ∧
      p₀ ∉ curveTangentSet 1 S p₀ ∧
      p₀ ∈ innerLimitingNormalCone S p₀ := by
  intro S p₀ t₀
  have hp_norm : ‖p₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hp₀ : p₀ ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp_norm
  have hinner : ⟪p₀ - 0, t₀⟫ = 0 := by
    rw [sub_zero, EuclideanSpace.inner_single_left]; simp [t₀]
  have hnorm_p₀ : ⟪p₀ - 0, p₀⟫ = 1 := by
    rw [sub_zero, real_inner_self_eq_norm_sq, hp_norm, one_pow]
  refine ⟨(isNormallyRegularAt_sphere 0 one_pos hp₀).1, ?_, ?_, ?_⟩
  · rw [curveTangentSet_sphere (by simp) 0 one_pos hp₀, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hinner
  · rw [curveTangentSet_sphere le_rfl 0 one_pos hp₀, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, hnorm_p₀]
    norm_num
  · rw [(innerLimitingNormalCone_sphere 0 one_pos hp₀).1, sub_zero]
    exact Submodule.subset_span (mem_singleton p₀)

/-- **Negative `[Nontrivial]` witness against normal regularity of nonsmooth sets**: because
`VariationalAnalysis.coordAxesSet` is not normally regular at `0`, it is not a `C^r` embedded
submanifold of `EuclideanSpace ℝ (Fin 2)` for any `1 ≤ r` and any dimension `d : ℕ`. -/
theorem not_isEmbeddedSubmanifold_coordAxesSet {r : ℕ∞ω} (hr : 1 ≤ r) (d : ℕ) :
    ¬ IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) r d coordAxesSet := fun hM ↦
  not_isNormallyRegularAt_coordAxesSet_zero (hM.isNormallyRegularAt hr zero_mem_coordAxesSet)

/-- **Corner witness on `[0, ∞) ⊆ ℝ`**: at `0`, `curveTangentSet 1 (Set.Ici 0) 0 = {0}`,
`posTangentConeAt (Set.Ici 0) 0 = Set.Ici 0`, `span ℝ (tangentConeAt ℝ (Set.Ici 0) 0) = ⊤`,
and `(-1 : ℝ) ∈ innerFrechetNormalCone (Set.Ici 0) 0` while `(-1 : ℝ) ∉ ⊤ᗮ`. -/
theorem ici_zero_real_cone_separation_witness :
    curveTangentSet 1 (Set.Ici (0 : ℝ)) 0 = {0} ∧
      posTangentConeAt (Set.Ici (0 : ℝ)) 0 = Set.Ici 0 ∧
      Submodule.span ℝ (tangentConeAt ℝ (Set.Ici (0 : ℝ)) 0) = ⊤ ∧
      (-1 : ℝ) ∈ innerFrechetNormalCone (Set.Ici (0 : ℝ)) 0 ∧
      (-1 : ℝ) ∉ ((Submodule.span ℝ (tangentConeAt ℝ (Set.Ici (0 : ℝ)) 0) :
        Submodule ℝ ℝ)ᗮ : Set ℝ) := by
  have hcurve : curveTangentSet 1 (Set.Ici (0 : ℝ)) 0 = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ((zero_mem_curveTangentSet_iff 1 (Set.Ici (0 : ℝ)) 0).2 le_rfl))
    rintro v ⟨ε, hε, γ, _, hγM, hγ0, hγv⟩
    have hmin : IsLocalMin γ 0 := Filter.Eventually.mono
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hε, hε⟩) fun t ht ↦ by
        change γ 0 ≤ γ t; rw [hγ0]; exact hγM t ht
    rw [mem_singleton_iff, ← hγv]
    exact IsLocalMin.deriv_eq_zero hmin
  have hpos : posTangentConeAt (Set.Ici (0 : ℝ)) 0 = Set.Ici 0 := by
    ext v; rw [posTangentConeAt]
    constructor
    · intro hv
      rcases exists_fun_of_mem_tangentConeAt hv with ⟨ι, l, hl, c, d, -, hds, hcd⟩
      refine isClosed_Ici.mem_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
      have hd0 : 0 ≤ d n := by simpa using hn
      exact smul_nonneg (c n).coe_nonneg hd0
    · intro hv
      exact mem_posTangentConeAt_of_hasDerivAt (v := v)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
          simpa using mul_nonneg (le_of_lt ht) hv)
  have hsub : Submodule.span ℝ (tangentConeAt ℝ (Set.Ici (0 : ℝ)) 0) = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have h1 : (1 : ℝ) ∈ tangentConeAt ℝ (Set.Ici (0 : ℝ)) 0 :=
      posTangentConeAt_subset_tangentConeAt _ _ (hpos.symm ▸ zero_le_one)
    rw [show x = x • (1 : ℝ) by simp]
    exact Submodule.smul_mem _ x (Submodule.subset_span h1)
  refine ⟨hcurve, hpos, hsub, ?_, ?_⟩
  · rw [mem_innerFrechetNormalCone_iff, mem_frechetNormalCone_iff]
    refine ⟨le_rfl, fun ε hε ↦ Filter.Eventually.mono self_mem_nhdsWithin fun y (hy : 0 ≤ y) ↦ ?_⟩
    simpa [innerSL_apply_apply] using
      show -(y - 0) ≤ ε * ‖y - 0‖ by linarith [mul_nonneg hε.le (norm_nonneg (y - 0))]
  · rw [hsub, Submodule.top_orthogonal_eq_bot, SetLike.mem_coe, Submodule.mem_bot]
    norm_num

end Witnesses

end Manifold
