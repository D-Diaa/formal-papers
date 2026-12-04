module

public import PaperLib.Geometry.Diffeomorphism.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Restriction
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend

import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Diffeomorphism.Composition
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Weak Whitney Continuity of Regularity Lowering and Chart Extensions

Weak Whitney continuity of regularity lowering on bundled `C^n` map spaces and diffeomorphism
groups, algebraic and regularity compatibility of `Diffeomorph.chartExtend`, the compact-support
iterated-derivative convergence criterion for `ContMDiffMap.weakWhitneyTopology` on normed spaces,
open-cover locality of weak Whitney convergence for manifold-valued maps and continuity of
`Diffeomorph.chartExtend` in `Diffeomorph.weakWhitneyTopology`, global target identification for
stereographic extended charts of unit spheres, and explicit positive and negative weak Whitney
convergence witnesses on the unit circle in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ContMDiffMap.ofLe`, `Diffeomorph.toContMDiffMap_ofLe`, `ContMDiffMap.continuous_ofLe`,
  `ContMDiffMap.continuous_ofLe_manifoldWeakWhitney`, `Diffeomorph.tendsto_weakWhitney_iff`,
  `Diffeomorph.continuous_ofLe`, `Diffeomorph.continuous_ofLeHom`, `Diffeomorph.tendsto_ofLe`:
  regularity lowering `C^n⟮I, M; J, N⟯ → C^m⟮I, M; J, N⟯` (`m ≤ n`), compatibility with
  `Diffeomorph.ofLe`, and continuity / filter convergence in the weak Whitney topologies.
- `Diffeomorph.ofLe_chartExtend`, `Diffeomorph.chartExtend_refl`, `Diffeomorph.chartExtend_trans`,
  `Diffeomorph.chartExtend_mul`: compatibility of `Diffeomorph.chartExtend` with regularity
  lowering, identity, composition, and group multiplication.
- `ContMDiffMap.tendsto_weakWhitney_iff_forall_isCompact`,
  `ContMDiffMap.tendsto_weakWhitney_iff_forall_isCompact_of_eq_outside`,
  `ContMDiffMap.tendsto_manifoldWeakWhitney_iff_forall_isCompact_of_eq_outside`:
  norm-uniform compact convergence characterization of `ContMDiffMap.weakWhitneyTopology` and
  reduction to a single compact support `K` when `f a` agrees with `g` outside `K`.
- `ContMDiffMap.tendsto_manifoldWeakWhitney_of_forall_restrict`,
  `ContMDiffMap.continuous_iff_forall_continuous_restrict_manifoldWeakWhitney`,
  `Diffeomorph.tendsto_chartExtend`, `Diffeomorph.tendsto_chartExtend_manifoldWeakWhitney`,
  `Diffeomorph.tendsto_chartExtend_of_iteratedFDeriv`, `Diffeomorph.tendsto_chartExtend_refl`,
  `Diffeomorph.tendsto_chartExtend_refl_of_iteratedFDeriv`,
  `Diffeomorph.tendsto_chartExtend_trans_self`,
  `Diffeomorph.tendsto_chartExtend_trans_self_of_iteratedFDeriv`:
  open-cover locality for manifold-valued weak Whitney convergence and weak Whitney convergence of
  extensions through an extended chart.
- `Metric.extChartAt_sphere_source`, `Metric.extChartAt_sphere_target_eq_univ`,
  `Metric.interior_extChartAt_sphere_target_eq_univ`: source and global target of stereographic
  extended charts on unit spheres.
- `Diffeomorph.sphereChartPerturbSeq`, `Diffeomorph.sphereChartPerturbSeq_ne_refl`,
  `Diffeomorph.tendsto_sphereChartPerturbSeq_refl`,
  `Diffeomorph.not_tendsto_const_sphereChartPerturbSeq_zero_refl`,
  `Diffeomorph.exists_ne_refl_tendsto_weakWhitney_sphere`,
  `Diffeomorph.exists_ne_refl_not_tendsto_const_weakWhitney_sphere`,
  `Diffeomorph.instNontrivialDiffeomorphSphere`: nontrivial positive and negative weak Whitney
  convergence witnesses on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped Manifold ContDiff

/-! ### 1. Regularity Lowering on `ContMDiffMap` and Weak Whitney Continuity -/

namespace ContMDiffMap

section RegularityLowering

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H H' H'' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {k m n : ℕ∞ω}

/-- Lower the differentiability order of `f : C^n⟮I, M; J, N⟯` to `C^m` for `m ≤ n`. -/
def ofLe (f : C^n⟮I, M; J, N⟯) (hmn : m ≤ n) : C^m⟮I, M; J, N⟯ :=
  ⟨f, f.contMDiff.of_le hmn⟩

/-- Explicit constructor unfolding of `ContMDiffMap.ofLe`. -/
theorem ofLe_def (f : C^n⟮I, M; J, N⟯) (hmn : m ≤ n) :
    f.ofLe hmn = ⟨f, f.contMDiff.of_le hmn⟩ := rfl

/-- Evaluating `f.ofLe hmn` at `x` agrees with `f x`. -/
@[simp, grind =] theorem ofLe_apply (f : C^n⟮I, M; J, N⟯) (hmn : m ≤ n) (x : M) :
    f.ofLe hmn x = f x := rfl

/-- Regularity lowering preserves the underlying function `⇑f`. -/
@[simp] theorem coe_ofLe (f : C^n⟮I, M; J, N⟯) (hmn : m ≤ n) : ⇑(f.ofLe hmn) = ⇑f := rfl

/-- Lowering regularity along `le_rfl` leaves `f` unchanged. -/
@[simp] theorem ofLe_rfl (f : C^n⟮I, M; J, N⟯) : f.ofLe le_rfl = f := rfl

/-- Iterated regularity lowering along `k ≤ m ≤ n` composes to `f.ofLe (hkm.trans hmn)`. -/
theorem ofLe_ofLe (f : C^n⟮I, M; J, N⟯) (hkm : k ≤ m) (hmn : m ≤ n) :
    (f.ofLe hmn).ofLe hkm = f.ofLe (hkm.trans hmn) := rfl

/-- Lowering the regularity of `ContMDiffMap.id` gives `ContMDiffMap.id`. -/
@[simp] theorem ofLe_id (hmn : m ≤ n) :
    (ContMDiffMap.id : C^n⟮I, M; I, M⟯).ofLe hmn = ContMDiffMap.id := rfl

/-- Regularity lowering distributes over `ContMDiffMap.comp`. -/
theorem ofLe_comp (g : C^n⟮J, N; K, P⟯) (f : C^n⟮I, M; J, N⟯) (hmn : m ≤ n) :
    (g.comp f).ofLe hmn = (g.ofLe hmn).comp (f.ofLe hmn) := rfl

/-- Regularity lowering `f ↦ f.ofLe hmn` on `C^n⟮I, M; J, N⟯` is injective. -/
theorem ofLe_injective (hmn : m ≤ n) : Injective (fun f : C^n⟮I, M; J, N⟯ ↦ f.ofLe hmn) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

/-- On normed spaces equipped with `ContMDiffMap.weakWhitneyTopology`, regularity lowering along
`m ≤ n` is continuous. -/
theorem continuous_ofLe (hmn : m ≤ n) :
    Continuous (fun f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ ↦ f.ofLe hmn) :=
  continuous_weakWhitney_iff.mpr fun r hr ↦
    (continuous_iteratedFDerivContinuousMap r (hr.trans hmn)).congr fun f ↦
      ContinuousMap.ext fun x ↦ by simp

/-- Filter convergence under regularity lowering in `ContMDiffMap.weakWhitneyTopology` on normed
spaces. -/
theorem tendsto_ofLe_weakWhitney {α : Type*} {l : Filter α}
    {f : α → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} {g : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯}
    (hmn : m ≤ n) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun a ↦ (f a).ofLe hmn) l (𝓝 (g.ofLe hmn)) :=
  ((continuous_ofLe hmn).tendsto g).comp hf

end RegularityLowering

section ManifoldRegularityLowering

open scoped TauCeti.ManifoldWeakWhitney

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {m n : ℕ∞ω} [IsManifold I m M] [IsManifold I n M] [IsManifold J m N] [IsManifold J n N]

/-- Pulling back a `C^m` chart jet test along `ContMDiffMap.ofLe` yields the same chart jet test on
`C^n` maps. -/
@[simp] theorem preimage_ofLe_chartJetSet (hmn : m ≤ n) (x : M) (y : N) (r : ℕ)
    (K : Set (extChartAt I x).target) (V : Set (E [×r]→L[𝕜] F)) :
    (fun f : C^n⟮I, M; J, N⟯ ↦ f.ofLe hmn) ⁻¹' chartJetSet x y r K V =
      chartJetSet x y r K V := by
  ext f
  simp only [mem_preimage, mem_chartJetSet, coe_ofLe]

/-- Regularity lowering `C^n⟮I, M; J, N⟯ → C^m⟮I, M; J, N⟯` along `m ≤ n` is continuous for the
manifold weak Whitney topologies. -/
theorem continuous_ofLe_manifoldWeakWhitney (hmn : m ≤ n) :
    Continuous (fun f : C^n⟮I, M; J, N⟯ ↦ f.ofLe hmn) :=
  continuous_manifoldWeakWhitney_iff.mpr fun x y r hr K hK V hV ↦ by
    rw [preimage_ofLe_chartJetSet]
    exact isOpen_chartJetSet x y r (hr.trans hmn) hK hV

/-- Filter convergence under regularity lowering in the manifold weak Whitney topology. -/
theorem tendsto_ofLe_manifoldWeakWhitney {α : Type*} {l : Filter α}
    {f : α → C^n⟮I, M; J, N⟯} {g : C^n⟮I, M; J, N⟯} (hmn : m ≤ n) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun a ↦ (f a).ofLe hmn) l (𝓝 (g.ofLe hmn)) :=
  ((continuous_ofLe_manifoldWeakWhitney hmn).tendsto g).comp hf

end ManifoldRegularityLowering

end ContMDiffMap

namespace Diffeomorph

section RegularityLoweringWeakWhitney

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {m n : ℕ∞ω}

/-- Regularity lowering of diffeomorphisms commutes with forgetting to `ContMDiffMap`. -/
@[simp] theorem toContMDiffMap_ofLe (f : M ≃ₘ^n⟮I, J⟯ N) (hmn : m ≤ n) :
    (f.ofLe hmn).toContMDiffMap = f.toContMDiffMap.ofLe hmn := by
  ext x
  simp

open scoped TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

/-- Filter convergence in `Diffeomorph.weakWhitneyTopology` on a compact source manifold is
equivalent to convergence of the underlying bundled `C^n` maps in
`ContMDiffMap.manifoldWeakWhitneyTopology`. -/
theorem tendsto_weakWhitney_iff [CompactSpace M] [IsManifold I n M] [IsManifold J n N]
    {α : Type*} {l : Filter α} {f : α → M ≃ₘ^n⟮I, J⟯ N} {g : M ≃ₘ^n⟮I, J⟯ N} :
    Tendsto f l (𝓝 g) ↔ Tendsto (fun a ↦ (f a).toContMDiffMap) l (𝓝 g.toContMDiffMap) :=
  isEmbedding_toContMDiffMap.tendsto_nhds_iff

/-- On a compact manifold `M`, regularity lowering `(M ≃ₘ^n⟮I, J⟯ N) → (M ≃ₘ^m⟮I, J⟯ N)` along
`m ≤ n` is continuous for `Diffeomorph.weakWhitneyTopology`. -/
theorem continuous_ofLe [CompactSpace M] [IsManifold I m M] [IsManifold I n M]
    [IsManifold J m N] [IsManifold J n N] (hmn : m ≤ n) :
    Continuous (fun f : M ≃ₘ^n⟮I, J⟯ N ↦ f.ofLe hmn) := by
  rw [continuous_weakWhitney_iff]
  exact ((ContMDiffMap.continuous_ofLe_manifoldWeakWhitney hmn).comp
    continuous_toContMDiffMap).congr fun f ↦ (toContMDiffMap_ofLe f hmn).symm

/-- On a compact manifold `M`, the forgetful group homomorphism
`Diffeomorph.ofLeHom hmn : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)` is continuous for
`Diffeomorph.weakWhitneyTopology`. -/
theorem continuous_ofLeHom [CompactSpace M] [IsManifold I m M] [IsManifold I n M] (hmn : m ≤ n) :
    Continuous (ofLeHom hmn : (M ≃ₘ^n⟮I, I⟯ M) →* (M ≃ₘ^m⟮I, I⟯ M)) :=
  continuous_ofLe hmn

/-- Filter convergence under regularity lowering in `Diffeomorph.weakWhitneyTopology`. -/
theorem tendsto_ofLe [CompactSpace M] [IsManifold I m M] [IsManifold I n M]
    [IsManifold J m N] [IsManifold J n N] {α : Type*} {l : Filter α}
    {f : α → M ≃ₘ^n⟮I, J⟯ N} {g : M ≃ₘ^n⟮I, J⟯ N} (hmn : m ≤ n) (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun a ↦ (f a).ofLe hmn) l (𝓝 (g.ofLe hmn)) :=
  ((continuous_ofLe hmn).tendsto g).comp hf

end RegularityLoweringWeakWhitney

/-! ### 2. Algebraic and Regularity Compatibility of `Diffeomorph.chartExtend` -/

section ChartExtendAlgebra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {m n : ℕ∞ω} {K : Set E}

/-- Regularity lowering commutes with `Diffeomorph.chartExtend`. -/
theorem ofLe_chartExtend [IsManifold I m M] [IsManifold I n M]
    (φ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (x : M) (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x).target) (hφ : ∀ p ∉ K, φ p = p) (hmn : m ≤ n) :
    (φ.chartExtend x hK hKt hφ).ofLe hmn = (φ.ofLe hmn).chartExtend x hK hKt hφ := by
  ext z
  exact (congrFun (coe_chartExtend (φ := φ) (x := x) (hK := hK) (hKt := hKt) (hφ := hφ)) z).trans
    (congrFun (coe_chartExtend (φ := φ.ofLe hmn) (x := x) (hK := hK) (hKt := hKt) (hφ := hφ))
      z).symm

/-- Extending `Diffeomorph.refl` on the model space through an extended chart gives
`Diffeomorph.refl` on the manifold. -/
@[simp] theorem chartExtend_refl [IsManifold I n M] (x : M) (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x).target) :
    (Diffeomorph.refl 𝓘(𝕜, E) E n).chartExtend x hK hKt (fun _ _ ↦ rfl) =
      Diffeomorph.refl I M n := by
  ext z
  exact (congrFun (coe_chartExtend (φ := Diffeomorph.refl 𝓘(𝕜, E) E n)
    (x := x) (hK := hK) (hKt := hKt) (hφ := fun _ _ ↦ rfl)) z).trans
    (congrFun (TauCeti.chartExtend_id (I := I) (x := x)) z)

/-- `Diffeomorph.chartExtend` commutes with `Diffeomorph.trans` for model-space diffeomorphisms
supported in the same compact subset `K` of `interior (extChartAt I x).target`. -/
theorem chartExtend_trans [IsManifold I n M]
    (φ ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (x : M) (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x).target)
    (hφ : ∀ p ∉ K, φ p = p) (hψ : ∀ p ∉ K, ψ p = p) :
    (φ.chartExtend x hK hKt hφ).trans (ψ.chartExtend x hK hKt hψ) =
      (φ.trans ψ).chartExtend x hK hKt
        (fun p hp ↦ by simp only [coe_trans, Function.comp_apply, hφ p hp, hψ p hp]) := by
  ext z
  have hcomp := congrFun
    (TauCeti.chartExtend_comp (f := ψ) (hKt.trans interior_subset) hφ
      (φ.injective.mapsTo_of_eq_self hφ)) z
  simpa only [coe_trans, coe_chartExtend, Function.comp_apply] using hcomp

/-- `Diffeomorph.chartExtend` preserves group multiplication (`f * g = g.trans f`) for model-space
diffeomorphisms supported in `K`. -/
theorem chartExtend_mul [IsManifold I n M]
    (φ ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (x : M) (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x).target)
    (hφ : ∀ p ∉ K, φ p = p) (hψ : ∀ p ∉ K, ψ p = p) :
    φ.chartExtend x hK hKt hφ * ψ.chartExtend x hK hKt hψ =
      (φ * ψ).chartExtend x hK hKt
        (fun p hp ↦ by simp only [mul_apply, hψ p hp, hφ p hp]) :=
  chartExtend_trans ψ φ x hK hKt hψ hφ

end ChartExtendAlgebra

end Diffeomorph

/-! ### 3. Compact-Support Criterion for `ContMDiffMap.weakWhitneyTopology` on Normed Spaces -/

namespace ContMDiffMap

section ModelSpaceCompactSupport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω}

/-- Convergence in `ContMDiffMap.weakWhitneyTopology` on normed spaces is equivalent to uniform
convergence of `iteratedFDeriv 𝕜 m` on every compact subset of `E` for all `m ≤ n`. -/
theorem tendsto_weakWhitney_iff_forall_isCompact {α : Type*} {l : Filter α}
    {f : α → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} {g : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} :
    Tendsto f l (𝓝 g) ↔ ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ L : Set E, IsCompact L →
      ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ L, ‖iteratedFDeriv 𝕜 m (f a) p - iteratedFDeriv 𝕜 m g p‖ < ε := by
  rw [tendsto_weakWhitney_iff]
  refine forall₂_congr fun m hm ↦ ?_
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  refine forall₂_congr fun L _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun a ↦ ?_)
  refine forall₂_congr fun p _ ↦ ?_
  simp only [iteratedFDerivContinuousMap_apply, dist_eq_norm, norm_sub_rev]

/-- **Compact-support convergence criterion for `ContMDiffMap.weakWhitneyTopology`**: if `K : Set E`
is compact and every `f a` agrees with `g` outside `K`, then `f` tends to `g` in
`ContMDiffMap.weakWhitneyTopology` along `l` if and only if every iterated Fréchet derivative of
order `m ≤ n` converges uniformly on `K`. -/
theorem tendsto_weakWhitney_iff_forall_isCompact_of_eq_outside {α : Type*} {l : Filter α}
    {K : Set E} (hK : IsCompact K)
    {f : α → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} {g : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯}
    (heq : ∀ a, ∀ p ∉ K, f a p = g p) :
    Tendsto f l (𝓝 g) ↔ ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ K,
      ‖iteratedFDeriv 𝕜 m (f a) p - iteratedFDeriv 𝕜 m g p‖ < ε := by
  rw [tendsto_weakWhitney_iff_forall_isCompact]
  refine ⟨fun h m hm ε hε ↦ h m hm K hK ε hε, fun h m hm L _ ε hε ↦ ?_⟩
  filter_upwards [h m hm ε hε] with a ha p _
  by_cases hpK : p ∈ K
  · exact ha p hpK
  · have hev : (f a : E → F) =ᶠ[𝓝 p] g :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hpK) (heq a)
    rw [(hev.iteratedFDeriv 𝕜 m).eq_of_nhds, sub_self, norm_zero]
    exact hε

section ScopedManifoldWeakWhitney

open scoped TauCeti.ManifoldWeakWhitney

/-- Version of `ContMDiffMap.tendsto_weakWhitney_iff_forall_isCompact_of_eq_outside` phrased in
`ContMDiffMap.manifoldWeakWhitneyTopology` under `open scoped TauCeti.ManifoldWeakWhitney`. -/
theorem tendsto_manifoldWeakWhitney_iff_forall_isCompact_of_eq_outside {α : Type*} {l : Filter α}
    {K : Set E} (hK : IsCompact K)
    {f : α → C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯} {g : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯}
    (heq : ∀ a, ∀ p ∉ K, f a p = g p) :
    Tendsto f l (𝓝 g) ↔ ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ K,
      ‖iteratedFDeriv 𝕜 m (f a) p - iteratedFDeriv 𝕜 m g p‖ < ε := by
  rw [manifoldWeakWhitneyTopology_self]
  exact tendsto_weakWhitney_iff_forall_isCompact_of_eq_outside hK heq

end ScopedManifoldWeakWhitney

end ModelSpaceCompactSupport

end ContMDiffMap

/-! ### 4. Open-Cover Locality and Weak Whitney Convergence of `Diffeomorph.chartExtend` -/

namespace ContMDiffMap

section OpenCoverLocality

open scoped TauCeti.ManifoldWeakWhitney

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

private theorem eventually_forall_of_isCompact_prod_nhds {α Y : Type*} [TopologicalSpace Y]
    {l : Filter α} {C : Set Y} (hC : IsCompact C) {P : α → Y → Prop}
    (hP : ∀ y ∈ C, ∀ᶠ q : α × Y in l ×ˢ 𝓝 y, P q.1 q.2) :
    ∀ᶠ a in l, ∀ y ∈ C, P a y := by
  simp only [← eventually_iSup, ← hC.prod_nhdsSet_eq_biSup] at hP
  exact hP.curry.mono fun _ h ↦ h.self_of_nhdsSet

private theorem iteratedFDerivWithin_extChartAt_eq_restrict_taylorComp
    (f : C^n⟮I, M; J, N⟯) (U : Opens M) (x : M) (u : U) (y : N) {z : E}
    (hz : z ∈ (extChartAt I x).target) (hu : (extChartAt I x).symm z ∈ U)
    (hus : (extChartAt I x).symm z ∈ (extChartAt I (u : M)).source)
    (hfz : f ((extChartAt I x).symm z) ∈ (extChartAt J y).source) {m : ℕ} (hm : (m : ℕ∞ω) ≤ n) :
    iteratedFDerivWithin 𝕜 m (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
        (extChartAt I x).target z =
      (ftaylorSeriesWithin 𝕜 (extChartAt J y ∘ ContMDiffMap.restrict f U ∘ (extChartAt I u).symm)
          (extChartAt I u).target (extChartAt I (u : M) ((extChartAt I x).symm z))).taylorComp
        (ftaylorSeriesWithin 𝕜 (extChartAt I (u : M) ∘ (extChartAt I x).symm)
          (extChartAt I x).target z) m := by
  have hv : extChartAt I (u : M) ((extChartAt I x).symm z) ∈ (extChartAt I u).target := by
    rw [U.extChartAt_target_eq u]
    exact ⟨(extChartAt I (u : M)).map_source hus, by
      simpa only [mem_preimage, (extChartAt I (u : M)).left_inv hus, SetLike.mem_coe] using hu⟩
  have h := iteratedFDerivWithin_extChartAt_comp f (ContMDiffMap.id : C^n⟮I, M; I, M⟯)
    hz hus hfz hm
  have hid : ContMDiffMap.comp f (ContMDiffMap.id : C^n⟮I, M; I, M⟯) = f := by ext w; rfl
  have hidcoe : ((ContMDiffMap.id : C^n⟮I, M; I, M⟯) : M → M) = _root_.id := rfl
  rw [hid, hidcoe] at h
  simp only [Function.id_comp, id_eq] at h
  have hft := ftaylorSeriesWithin_restrict_extChartAt (I := I) (extChartAt J y ∘ f) U u hv
  have hfn1 : ((extChartAt J y ∘ f) ∘ Subtype.val) ∘ (extChartAt I u).symm =
      extChartAt J y ∘ ContMDiffMap.restrict f U ∘ (extChartAt I u).symm := by
    ext v
    simp only [Function.comp_apply, restrict_apply]
  have hfn2 : (extChartAt J y ∘ f) ∘ (extChartAt I (u : M)).symm =
      extChartAt J y ∘ f ∘ (extChartAt I (u : M)).symm := rfl
  rw [hfn1, hfn2] at hft
  rw [h, ← hft]

/-- **Open-cover locality of weak Whitney convergence**: when the source model `E` is locally
compact and `U : ι → Opens M` covers `M`, a family `g : α → C^n⟮I, M; J, N⟯` into any `C^n` manifold
`N` converges in `ContMDiffMap.manifoldWeakWhitneyTopology` to `g₀` as soon as every restriction
`ContMDiffMap.restrict (g a) (U i)` converges to `ContMDiffMap.restrict g₀ (U i)`. -/
theorem tendsto_manifoldWeakWhitney_of_forall_restrict [LocallyCompactSpace E]
    {ι : Type*} (U : ι → Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    {α : Type*} {l : Filter α} {g : α → C^n⟮I, M; J, N⟯} {g₀ : C^n⟮I, M; J, N⟯}
    (hg : ∀ i, Tendsto (fun a ↦ ContMDiffMap.restrict (g a) (U i)) l
      (𝓝 (ContMDiffMap.restrict g₀ (U i)))) :
    Tendsto g l (𝓝 g₀) := by
  refine tendsto_manifoldWeakWhitney_iff.mpr fun x y m hm C hC V hV h₀ ↦ ?_
  simp only [mem_chartJetSet]
  refine eventually_forall_of_isCompact_prod_nhds hC fun w hw ↦ ?_
  set z : E := w.1
  have hz : z ∈ (extChartAt I x).target := w.2
  obtain ⟨i, hi⟩ := hU ((extChartAt I x).symm z)
  let u : U i := ⟨(extChartAt I x).symm z, hi⟩
  let τ : E → E := fun v ↦ extChartAt I (u : M) ((extChartAt I x).symm v)
  have hus : (extChartAt I x).symm z ∈ (extChartAt I (u : M)).source :=
    mem_extChartAt_source (u : M)
  have hv₀ : τ z ∈ (extChartAt I u).target := by
    rw [(U i).extChartAt_target_eq u]
    exact ⟨(extChartAt I (u : M)).map_source hus, by
      simpa only [τ, mem_preimage, (extChartAt I (u : M)).left_inv hus, SetLike.mem_coe] using hi⟩
  have hcoe₀ : ((extChartAt I u).symm (τ z) : M) = (extChartAt I x).symm z := by
    rw [(U i).coe_extChartAt_symm_apply u hv₀]
    exact (extChartAt I (u : M)).left_inv hus
  have hg₀_src :
      ContMDiffMap.restrict g₀ (U i) ((extChartAt I u).symm (τ z)) ∈ (extChartAt J y).source := by
    rw [restrict_apply, hcoe₀]
    exact ((mem_chartJetSet.mp h₀) w hw).1
  have hτ : Tendsto τ (𝓝[(extChartAt I x).target] z) (𝓝[(extChartAt I u).target] (τ z)) :=
    (U i).tendsto_extChartAt_restrict x u hz hi hus
  set l' := l ×ˢ 𝓝[(extChartAt I x).target] z
  have hprod : Tendsto (fun q : α × E ↦ (ContMDiffMap.restrict (g q.1) (U i), τ q.2)) l'
      (𝓝 (ContMDiffMap.restrict g₀ (U i)) ×ˢ 𝓝[(extChartAt I u).target] (τ z)) :=
    (hg i).prodMap hτ
  have hφ := continuousOn_extChartAt_symm (I := I) x z hz
  have hU_ev : ∀ᶠ q : α × E in l', (extChartAt I x).symm q.2 ∈ U i :=
    tendsto_snd.eventually (hφ.eventually ((U i).isOpen.mem_nhds hi))
  have hS_ev : ∀ᶠ q : α × E in l', (extChartAt I x).symm q.2 ∈ (extChartAt I (u : M)).source :=
    tendsto_snd.eventually
      (hφ.eventually ((isOpen_extChartAt_source (I := I) (u : M)).mem_nhds hus))
  have hT_ev : ∀ᶠ q : α × E in l', q.2 ∈ (extChartAt I x).target :=
    tendsto_snd.eventually self_mem_nhdsWithin
  have hsrc : ∀ᶠ q : α × E in l', g q.1 ((extChartAt I x).symm q.2) ∈ (extChartAt J y).source := by
    filter_upwards [hU_ev, hS_ev,
      hprod.eventually (eventually_mem_extChartAt_source hv₀ hg₀_src)] with q hqU hqS hqsrc
    have hvq : τ q.2 ∈ (extChartAt I u).target := by
      rw [(U i).extChartAt_target_eq u]
      exact ⟨(extChartAt I (u : M)).map_source hqS, by
        simpa only [τ, mem_preimage, (extChartAt I (u : M)).left_inv hqS,
          SetLike.mem_coe] using hqU⟩
    have hcoeq : ((extChartAt I u).symm (τ q.2) : M) = (extChartAt I x).symm q.2 := by
      rw [(U i).coe_extChartAt_symm_apply u hvq]
      exact (extChartAt I (u : M)).left_inv hqS
    simpa only [restrict_apply, hcoeq] using hqsrc
  have hjg (k : ℕ) (hk : k ≤ m) :=
    (tendsto_iteratedFDerivWithin_extChartAt hv₀ hg₀_src
      ((Nat.cast_le.mpr hk).trans hm)).comp hprod
  have hjp (k : ℕ) (hk : k ≤ m) :
      Tendsto (fun q : α × E ↦ ftaylorSeriesWithin 𝕜
        (extChartAt I (u : M) ∘ (extChartAt I x).symm) (extChartAt I x).target q.2 k) l'
        (𝓝 (ftaylorSeriesWithin 𝕜 (extChartAt I (u : M) ∘ (extChartAt I x).symm)
          (extChartAt I x).target z k)) :=
    (TauCeti.continuousWithinAt_ftaylorSeriesWithin_extChartAt_comp_symm x u hz hus (k := k)
      ((Nat.cast_le.mpr hk).trans hm)).tendsto.comp tendsto_snd
  have hfdb : ∀ᶠ q : α × E in l',
      (ftaylorSeriesWithin 𝕜
          (extChartAt J y ∘ ContMDiffMap.restrict (g q.1) (U i) ∘ (extChartAt I u).symm)
          (extChartAt I u).target (τ q.2)).taylorComp
        (ftaylorSeriesWithin 𝕜 (extChartAt I (u : M) ∘ (extChartAt I x).symm)
          (extChartAt I x).target q.2) m =
      iteratedFDerivWithin 𝕜 m (extChartAt J y ∘ g q.1 ∘ (extChartAt I x).symm)
        (extChartAt I x).target q.2 := by
    filter_upwards [hT_ev, hU_ev, hS_ev, hsrc] with q hqT hqU hqS hqsrc
    exact (iteratedFDerivWithin_extChartAt_eq_restrict_taylorComp (g q.1) (U i) x u y
      hqT hqU hqS hqsrc hm).symm
  have hlim := (Filter.Tendsto.taylorComp hjg fun k _ hk ↦ hjp k hk).congr' hfdb
  have hV_nhds : V ∈ 𝓝 (iteratedFDerivWithin 𝕜 m (extChartAt J y ∘ g₀ ∘ (extChartAt I x).symm)
      (extChartAt I x).target z) :=
    hV.mem_nhds ((mem_chartJetSet.mp h₀) w hw).2
  rw [iteratedFDerivWithin_extChartAt_eq_restrict_taylorComp g₀ (U i) x u y hz hi hus
    ((mem_chartJetSet.mp h₀) w hw).1 hm] at hV_nhds
  exact (tendsto_id.prodMap (map_nhds_subtype_val w).le).eventually
    (hsrc.and (hlim.eventually_mem hV_nhds))

/-- Continuity into `ContMDiffMap.manifoldWeakWhitneyTopology` for arbitrary target manifolds is
local with respect to every open cover of `M`. -/
theorem continuous_iff_forall_continuous_restrict_manifoldWeakWhitney [LocallyCompactSpace E]
    {ι : Type*} (U : ι → Opens M) (hU : ∀ x : M, ∃ i, x ∈ U i)
    {P : Type*} [TopologicalSpace P] {g : P → C^n⟮I, M; J, N⟯} :
    Continuous g ↔ ∀ i, Continuous (fun p ↦ ContMDiffMap.restrict (g p) (U i)) :=
  ⟨fun hg i ↦ (continuous_restrict (U i)).comp hg, fun hg ↦
    continuous_iff_continuousAt.mpr fun p₀ ↦
      tendsto_manifoldWeakWhitney_of_forall_restrict U hU fun i ↦ (hg i).continuousAt (x := p₀)⟩

end OpenCoverLocality

end ContMDiffMap

namespace Diffeomorph

section ChartExtendWeakWhitney

private theorem isInducing_comp_subtypeVal_opens {𝕜 E F H X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace X] [ChartedSpace H X]
    {n : ℕ∞ω} [IsManifold I n X] (W : Opens F) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (M := X) (J := 𝓘(𝕜, F)) (N := W)
      (n := n)
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (M := X) (J := 𝓘(𝕜, F)) (N := F)
      (n := n)
    IsInducing (fun h : C^n⟮I, X; 𝓘(𝕜, F), W⟯ ↦
      ContMDiffMap.comp (⟨Subtype.val, contMDiff_subtype_val⟩ : C^n⟮𝓘(𝕜, F), W; 𝓘(𝕜, F), F⟯)
        h) := by
  open scoped TauCeti.ManifoldWeakWhitney in
  set ι : C^n⟮𝓘(𝕜, F), W; 𝓘(𝕜, F), F⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩
  have hpre (x : X) (w : W) (m : ℕ) (C : Set (extChartAt I x).target) (V : Set (E [×m]→L[𝕜] F)) :
      (fun h : C^n⟮I, X; 𝓘(𝕜, F), W⟯ ↦ ContMDiffMap.comp ι h) ⁻¹'
        ContMDiffMap.chartJetSet x (w : F) m C V = ContMDiffMap.chartJetSet x w m C V := by
    ext h
    have hsrc (q : W) : q ∈ (extChartAt 𝓘(𝕜, F) w).source := by
      simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
    have hcoe : (extChartAt 𝓘(𝕜, F) w : W → F) = Subtype.val := by
      ext q; simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
    simp only [mem_preimage, ContMDiffMap.mem_chartJetSet, hsrc, true_and, hcoe,
      extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_univ]
    rfl
  have hpreF (x : X) (y : F) (m : ℕ) (hm : (m : ℕ∞ω) ≤ n) (C : Set (extChartAt I x).target)
      (hC : IsCompact C) (V : Set (E [×m]→L[𝕜] F)) (hV : IsOpen V) :
      IsOpen ((fun h : C^n⟮I, X; 𝓘(𝕜, F), W⟯ ↦ ContMDiffMap.comp ι h) ⁻¹'
        ContMDiffMap.chartJetSet x y m C V) := by
    rcases isEmpty_or_nonempty C^n⟮I, X; 𝓘(𝕜, F), W⟯ with hEmp | hNe
    · exact isOpen_iff_forall_mem_open.mpr fun h ↦ hEmp.elim h
    · obtain ⟨h₀⟩ := hNe
      let w₀ : W := h₀ x
      have hyw : ContMDiffMap.chartJetSet (J := 𝓘(𝕜, F)) (n := n) x y m C V =
          ContMDiffMap.chartJetSet (J := 𝓘(𝕜, F)) (n := n) x (w₀ : F) m C V := by
        rw [ContMDiffMap.chartJetSet_self_target _ _ _ hm,
          ContMDiffMap.chartJetSet_self_target _ _ _ hm]
      rw [hyw, hpre x w₀]
      exact ContMDiffMap.isOpen_chartJetSet x w₀ m hm hC hV
  refine ⟨le_antisymm (ContMDiffMap.continuous_manifoldWeakWhitney_iff.mpr hpreF).le_induced ?_⟩
  rw [← continuous_id_iff_le]
  let _ : TopologicalSpace C^n⟮I, X; 𝓘(𝕜, F), W⟯ :=
    TopologicalSpace.induced (fun h : C^n⟮I, X; 𝓘(𝕜, F), W⟯ ↦ ContMDiffMap.comp ι h)
      ContMDiffMap.manifoldWeakWhitneyTopology
  refine ContMDiffMap.continuous_manifoldWeakWhitney_iff.mpr fun x w m hm C hC V hV ↦ ?_
  change IsOpen (ContMDiffMap.chartJetSet x w m C V)
  rw [← hpre]
  exact isOpen_induced (ContMDiffMap.isOpen_chartJetSet (J := 𝓘(𝕜, F)) x (w : F) m hm hC hV)

private theorem tendsto_toContMDiffMap_chartExtend
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {n : ℕ∞ω} [IsManifold I n M]
    {α : Type*} {l : Filter α} {x₀ : M} {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} {ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E}
    (hφ : ∀ a, ∀ p ∉ K, φ a p = p) (hψ : ∀ p ∉ K, ψ p = p)
    (hlim : Tendsto (fun a ↦ (φ a).toContMDiffMap) l (𝓝 ψ.toContMDiffMap)) :
    let _ := ContMDiffMap.manifoldWeakWhitneyTopology (I := I) (M := M) (J := I) (N := M) (n := n)
    Tendsto (fun a ↦ ((φ a).chartExtend x₀ hK hKt (hφ a)).toContMDiffMap) l
      (𝓝 (ψ.chartExtend x₀ hK hKt hψ).toContMDiffMap) := by
  open scoped TauCeti.ManifoldWeakWhitney in
  have hlim' : Tendsto (fun a ↦ (φ a).toContMDiffMap) l (𝓝 ψ.toContMDiffMap) := by
    rwa [ContMDiffMap.manifoldWeakWhitneyTopology_self]
  have hKt' : K ⊆ (extChartAt I x₀).target := hKt.trans interior_subset
  let W₀ : Opens E := ⟨interior (extChartAt I x₀).target, isOpen_interior⟩
  let U₁ : Opens M :=
    ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' (W₀ : Set E),
      isOpen_extChartAt_preimage' x₀ W₀.isOpen⟩
  have hL : IsClosed ((extChartAt I x₀).symm '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt')).isClosed
  let U₂ : Opens M := ⟨((extChartAt I x₀).symm '' K)ᶜ, hL.isOpen_compl⟩
  let cover : Bool → Opens M
    | true => U₁
    | false => U₂
  have hcover (z : M) : ∃ b, z ∈ cover b := by
    by_cases hzK : z ∈ (extChartAt I x₀).symm '' K
    · obtain ⟨p, hpK, rfl⟩ := hzK
      refine ⟨true, (extChartAt I x₀).map_target (hKt' hpK), ?_⟩
      change extChartAt I x₀ ((extChartAt I x₀).symm p) ∈ interior (extChartAt I x₀).target
      rw [(extChartAt I x₀).right_inv (hKt' hpK)]
      exact hKt hpK
    · exact ⟨false, hzK⟩
  refine ContMDiffMap.tendsto_manifoldWeakWhitney_of_forall_restrict cover hcover fun b ↦ ?_
  cases b
  · dsimp only [cover]
    have hconst (a : α) :
        ContMDiffMap.restrict (((φ a).chartExtend x₀ hK hKt (hφ a)).toContMDiffMap) U₂ =
          ContMDiffMap.restrict ((ψ.chartExtend x₀ hK hKt hψ).toContMDiffMap) U₂ := by
      ext u
      rw [ContMDiffMap.restrict_apply, ContMDiffMap.restrict_apply]
      change ((φ a).chartExtend x₀ hK hKt (hφ a)) u.1 = (ψ.chartExtend x₀ hK hKt hψ) u.1
      rw [chartExtend_eq_self u.2, chartExtend_eq_self u.2]
    simp only [hconst]
    exact tendsto_const_nhds
  · dsimp only [cover]
    let C₁ : C^n⟮I, U₁; 𝓘(𝕜, E), E⟯ :=
      ⟨fun u ↦ extChartAt I x₀ u.1, fun u ↦
        (contMDiffAt_extChartAt' (by
          have hu := u.2.1; rwa [← extChartAt_source (I := I)])).comp u
          (contMDiff_subtype_val u)⟩
    let S₀ : C^n⟮𝓘(𝕜, E), W₀; I, M⟯ :=
      ⟨fun w ↦ (extChartAt I x₀).symm w.1, fun w ↦
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          (mem_interior_iff_mem_nhds.mp w.2)).comp w (contMDiff_subtype_val w)⟩
    have hmaps (θ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (hθ : ∀ p ∉ K, θ p = p) (u : U₁) :
        θ (C₁ u) ∈ W₀ := by
      by_cases hpK : C₁ u ∈ K
      · exact hKt (θ.injective.mapsTo_of_eq_self hθ hpK)
      · rw [hθ _ hpK]
        exact u.2.2
    let liftW (θ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (hθ : ∀ p ∉ K, θ p = p) :
        C^n⟮I, U₁; 𝓘(𝕜, E), W₀⟯ :=
      ⟨fun u ↦ ⟨θ (C₁ u), hmaps θ hθ u⟩,
        (TauCeti.ContMDiff.subtypeVal_comp_iff W₀ _).mp (θ.contMDiff.comp C₁.contMDiff)⟩
    have hind := isInducing_comp_subtypeVal_opens (I := I) (X := U₁) (n := n) W₀
    have hlift : Tendsto (fun a ↦ liftW (φ a) (hφ a)) l (𝓝 (liftW ψ hψ)) := by
      rw [hind.tendsto_nhds_iff]
      exact (ContMDiffMap.continuous_comp_manifoldWeakWhitney.tendsto
        (ψ.toContMDiffMap, C₁)).comp (hlim'.prodMk_nhds tendsto_const_nhds)
    have hpost := (ContMDiffMap.continuous_comp_manifoldWeakWhitney.tendsto
      (S₀, liftW ψ hψ)).comp (tendsto_const_nhds.prodMk_nhds hlift)
    have hid_ext (θ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E) (hθ : ∀ p ∉ K, θ p = p) :
        ContMDiffMap.comp S₀ (liftW θ hθ) =
          ContMDiffMap.restrict ((θ.chartExtend x₀ hK hKt hθ).toContMDiffMap) U₁ := by
      ext u
      rw [ContMDiffMap.comp_apply, ContMDiffMap.restrict_apply]
      change (extChartAt I x₀).symm (θ (extChartAt I x₀ u.1)) =
        (θ.chartExtend x₀ hK hKt hθ) u.1
      rw [congrFun coe_chartExtend u.1, TauCeti.chartExtend_of_mem u.2.1]
    simpa only [Function.comp_def, hid_ext] using hpost

open scoped TauCeti.DiffeomorphWeakWhitney

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H H' : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

/-- **Weak Whitney continuity of `Diffeomorph.chartExtend`**: on a compact Hausdorff `C^n` manifold
`M` with locally compact model space `E`, if a family `φ a` of `C^n` diffeomorphisms of `E` fixing
the complement of a compact set `K ⊆ interior (extChartAt I x₀).target` converges in
`ContMDiffMap.weakWhitneyTopology` to `ψ` (also fixing `Kᶜ`), then `(φ a).chartExtend x₀ hK hKt`
converges to `ψ.chartExtend x₀ hK hKt` in `Diffeomorph.weakWhitneyTopology`. -/
theorem tendsto_chartExtend {α : Type*} {l : Filter α} (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} {ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E}
    (hφ : ∀ a, ∀ p ∉ K, φ a p = p) (hψ : ∀ p ∉ K, ψ p = p)
    (hlim : Tendsto (fun a ↦ (φ a).toContMDiffMap) l (𝓝 ψ.toContMDiffMap)) :
    Tendsto (fun a ↦ (φ a).chartExtend x₀ hK hKt (hφ a)) l
      (𝓝 (ψ.chartExtend x₀ hK hKt hψ)) := by
  open scoped TauCeti.ManifoldWeakWhitney in
  exact isEmbedding_toContMDiffMap.tendsto_nhds_iff.mpr
    (tendsto_toContMDiffMap_chartExtend hK hKt hφ hψ hlim)

section ScopedManifoldAndDiffeomorph

open scoped TauCeti.ManifoldWeakWhitney

/-- Variant of `Diffeomorph.tendsto_chartExtend` with `ContMDiffMap.manifoldWeakWhitneyTopology`
active on `C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, E), E⟯`. -/
theorem tendsto_chartExtend_manifoldWeakWhitney {α : Type*} {l : Filter α} (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} {ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E}
    (hφ : ∀ a, ∀ p ∉ K, φ a p = p) (hψ : ∀ p ∉ K, ψ p = p)
    (hlim : Tendsto (fun a ↦ (φ a).toContMDiffMap) l (𝓝 ψ.toContMDiffMap)) :
    Tendsto (fun a ↦ (φ a).chartExtend x₀ hK hKt (hφ a)) l
      (𝓝 (ψ.chartExtend x₀ hK hKt hψ)) := by
  rw [ContMDiffMap.manifoldWeakWhitneyTopology_self] at hlim
  exact tendsto_chartExtend x₀ hK hKt hφ hψ hlim

end ScopedManifoldAndDiffeomorph

/-- Iterated-derivative criterion for weak Whitney convergence of `Diffeomorph.chartExtend` on the
compact support `K`. -/
theorem tendsto_chartExtend_of_iteratedFDeriv {α : Type*} {l : Filter α} (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} {ψ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E}
    (hφ : ∀ a, ∀ p ∉ K, φ a p = p) (hψ : ∀ p ∉ K, ψ p = p)
    (hderiv : ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ K,
      ‖iteratedFDeriv 𝕜 m (φ a) p - iteratedFDeriv 𝕜 m ψ p‖ < ε) :
    Tendsto (fun a ↦ (φ a).chartExtend x₀ hK hKt (hφ a)) l
      (𝓝 (ψ.chartExtend x₀ hK hKt hψ)) := by
  refine tendsto_chartExtend x₀ hK hKt hφ hψ ?_
  exact (ContMDiffMap.tendsto_weakWhitney_iff_forall_isCompact_of_eq_outside hK
    fun a p hp ↦ (hφ a p hp).trans (hψ p hp).symm).mpr hderiv

/-- Weak Whitney convergence `(φ a).chartExtend → Diffeomorph.refl I M n` when
`(φ a).toContMDiffMap` converges to `(Diffeomorph.refl 𝓘(𝕜, E) E n).toContMDiffMap`. -/
theorem tendsto_chartExtend_refl {α : Type*} {l : Filter α} (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} (hφ : ∀ a, ∀ p ∉ K, φ a p = p)
    (hlim : Tendsto (fun a ↦ (φ a).toContMDiffMap) l
      (𝓝 (Diffeomorph.refl 𝓘(𝕜, E) E n).toContMDiffMap)) :
    Tendsto (fun a ↦ (φ a).chartExtend x₀ hK hKt (hφ a)) l (𝓝 (Diffeomorph.refl I M n)) := by
  have h := tendsto_chartExtend x₀ hK hKt hφ (fun _ _ ↦ rfl) hlim
  rwa [chartExtend_refl] at h

/-- Iterated-derivative criterion for weak Whitney convergence
`(φ a).chartExtend → Diffeomorph.refl I M n` when `φ a → id` in `C^n` uniformly on `K`. -/
theorem tendsto_chartExtend_refl_of_iteratedFDeriv {α : Type*} {l : Filter α} (x₀ : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} (hφ : ∀ a, ∀ p ∉ K, φ a p = p)
    (hderiv : ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ K,
      ‖iteratedFDeriv 𝕜 m (φ a) p - iteratedFDeriv 𝕜 m (id : E → E) p‖ < ε) :
    Tendsto (fun a ↦ (φ a).chartExtend x₀ hK hKt (hφ a)) l (𝓝 (Diffeomorph.refl I M n)) := by
  have h := tendsto_chartExtend_of_iteratedFDeriv (ψ := Diffeomorph.refl 𝓘(𝕜, E) E n)
    x₀ hK hKt hφ (fun _ _ ↦ rfl) hderiv
  rwa [chartExtend_refl] at h

/-- Right-precomposition convergence `((φ a).chartExtend x₀ hK hKt (hφ a)).trans f → f` in
`Diffeomorph.weakWhitneyTopology` when `φ a → refl` on `K`. -/
theorem tendsto_chartExtend_trans_self {α : Type*} {l : Filter α}
    (f : M ≃ₘ^n⟮I, J⟯ N) (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} (hφ : ∀ a, ∀ p ∉ K, φ a p = p)
    (hderiv : ∀ m : ℕ, (m : ℕ∞ω) ≤ n → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∈ K,
      ‖iteratedFDeriv 𝕜 m (φ a) p - iteratedFDeriv 𝕜 m (id : E → E) p‖ < ε) :
    Tendsto (fun a ↦ ((φ a).chartExtend x₀ hK hKt (hφ a)).trans f) l (𝓝 f) := by
  have h1 := tendsto_chartExtend_refl_of_iteratedFDeriv x₀ hK hKt hφ hderiv
  have h2 := (continuous_trans.tendsto (Diffeomorph.refl I M n, f)).comp
    (h1.prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def, refl_trans] using h2

/-- Variant of `Diffeomorph.tendsto_chartExtend_trans_self` directly from weak Whitney convergence
of `(φ a).toContMDiffMap` to `(Diffeomorph.refl 𝓘(𝕜, E) E n).toContMDiffMap`. -/
theorem tendsto_chartExtend_trans_self_of_tendsto {α : Type*} {l : Filter α}
    (f : M ≃ₘ^n⟮I, J⟯ N) (x₀ : M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ interior (extChartAt I x₀).target)
    {φ : α → E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E} (hφ : ∀ a, ∀ p ∉ K, φ a p = p)
    (hlim : Tendsto (fun a ↦ (φ a).toContMDiffMap) l
      (𝓝 (Diffeomorph.refl 𝓘(𝕜, E) E n).toContMDiffMap)) :
    Tendsto (fun a ↦ ((φ a).chartExtend x₀ hK hKt (hφ a)).trans f) l (𝓝 f) := by
  have h1 := tendsto_chartExtend_refl x₀ hK hKt hφ hlim
  have h2 := (continuous_trans.tendsto (Diffeomorph.refl I M n, f)).comp
    (h1.prodMk_nhds tendsto_const_nhds)
  simpa only [Function.comp_def, refl_trans] using h2

end ChartExtendWeakWhitney

end Diffeomorph

/-! ### 5. Stereographic Extended Chart Target of Unit Spheres -/

namespace Metric

section SphereExtChartTarget

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- The preferred stereographic extended chart at `v : Metric.sphere (0 : E) 1` has source
`{-v}ᶜ`. -/
theorem extChartAt_sphere_source (v : sphere (0 : E) 1) :
    (extChartAt (𝓡 n) v).source = {-v}ᶜ := by
  rw [extChartAt_source, chartAt_sphere, stereographic'_source]

/-- The preferred stereographic extended chart at `v : Metric.sphere (0 : E) 1` has global target
`Set.univ : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem extChartAt_sphere_target_eq_univ (v : sphere (0 : E) 1) :
    (extChartAt (𝓡 n) v).target = Set.univ := by
  rw [extChartAt_target, chartAt_sphere, stereographic'_target, preimage_univ, univ_inter,
    modelWithCornersSelf_coe, range_id]

/-- The interior of the preferred stereographic extended chart target at
`v : Metric.sphere (0 : E) 1` is `Set.univ : Set (EuclideanSpace ℝ (Fin n))`, so every compact
subset of `EuclideanSpace ℝ (Fin n)` is admissible for `Diffeomorph.chartExtend`. -/
theorem interior_extChartAt_sphere_target_eq_univ (v : sphere (0 : E) 1) :
    interior (extChartAt (𝓡 n) v).target = Set.univ := by
  rw [extChartAt_sphere_target_eq_univ, interior_univ]

end SphereExtChartTarget

end Metric

/-! ### 6. Nontrivial Positive and Negative Weak Whitney Witnesses on `S¹` -/

namespace Diffeomorph

section SphereWeakWhitneyWitnesses

open scoped TauCeti.DiffeomorphWeakWhitney

/-- Existence of a sequence of non-identity smooth (`C^∞`) diffeomorphisms of the unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, constructed by extending compactly supported
translations via `TauCeti.exists_diffeomorph_family_apply_eq_add` and `Diffeomorph.chartExtend`,
that converges to `Diffeomorph.refl` in `Diffeomorph.weakWhitneyTopology`. -/
theorem exists_sphereChartPerturbSeq :
    ∃ g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ k, g k ≠ Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞) ∧
        Tendsto g atTop
          (𝓝 (Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞)) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 1
  set E₁ := EuclideanSpace ℝ (Fin 1)
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 0 (1 : ℝ), by
      simp [EuclideanSpace.single, PiLp.norm_single]⟩
  obtain ⟨δ, hδ, τ, hτ_smooth, hτ_ball, hτ_zero, hτ_move⟩ :=
    TauCeti.exists_diffeomorph_family_apply_eq_add (0 : E₁) (r := 1) one_pos (n := (⊤ : ℕ∞))
      le_top
  let K : Set E₁ := closedBall (0 : E₁) 1
  have hK : IsCompact K := isCompact_closedBall (0 : E₁) 1
  have hKt : K ⊆ interior (extChartAt (𝓡 1) v₀).target := by
    rw [Metric.interior_extChartAt_sphere_target_eq_univ]
    exact subset_univ K
  have hτK (d : E₁) (p : E₁) (hp : p ∉ K) : τ d p = p :=
    hτ_ball d p fun hpb ↦ hp (ball_subset_closedBall hpb)
  set c : ℝ := min (δ / 2) 1
  have hc0 : 0 < c := lt_min (half_pos hδ) one_pos
  let e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single, PiLp.norm_single]
  let dSeq : ℕ → E₁ := fun k ↦ (c / (k + 1 : ℝ)) • e₁
  refine ⟨fun k ↦ (τ (dSeq k)).chartExtend v₀ hK hKt (hτK (dSeq k)), fun k hEq ↦ ?_, ?_⟩
  · have hck_pos : 0 < c / (k + 1 : ℝ) := div_pos hc0 (by positivity)
    have hck_le : c / (k + 1 : ℝ) ≤ c := div_le_self hc0.le (by linarith)
    have hnorm : ‖dSeq k‖ < δ := by
      rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hck_pos.le]
      exact hck_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hv₀_symm : (extChartAt (𝓡 1) v₀).symm 0 = v₀ := by
      have hleft := (extChartAt (𝓡 1) v₀).left_inv (mem_extChartAt_source v₀)
      rwa [TauCeti.extChartAt_sphere_apply_self v₀] at hleft
    have h0_tgt : (0 : E₁) ∈ (extChartAt (𝓡 1) v₀).target := by
      rw [Metric.extChartAt_sphere_target_eq_univ]
      exact mem_univ _
    have hd_tgt : dSeq k ∈ (extChartAt (𝓡 1) v₀).target := by
      rw [Metric.extChartAt_sphere_target_eq_univ]
      exact mem_univ _
    have happly : (τ (dSeq k)).chartExtend v₀ hK hKt (hτK (dSeq k)) v₀ =
        (extChartAt (𝓡 1) v₀).symm (dSeq k) := by
      calc (τ (dSeq k)).chartExtend v₀ hK hKt (hτK (dSeq k)) v₀
        _ = (τ (dSeq k)).chartExtend v₀ hK hKt (hτK (dSeq k)) ((extChartAt (𝓡 1) v₀).symm 0) :=
            congrArg _ hv₀_symm.symm
        _ = (extChartAt (𝓡 1) v₀).symm (τ (dSeq k) 0) := chartExtend_extChartAt_symm h0_tgt
        _ = (extChartAt (𝓡 1) v₀).symm (dSeq k) := by rw [hτ_move (dSeq k) hnorm, zero_add]
    have hv₀_eq : (extChartAt (𝓡 1) v₀).symm (dSeq k) = v₀ :=
      happly.symm.trans (congrArg (fun f ↦ f v₀) hEq)
    have hd_zero : dSeq k = 0 := by
      calc dSeq k
        _ = extChartAt (𝓡 1) v₀ ((extChartAt (𝓡 1) v₀).symm (dSeq k)) :=
            ((extChartAt (𝓡 1) v₀).right_inv hd_tgt).symm
        _ = extChartAt (𝓡 1) v₀ v₀ := congrArg (extChartAt (𝓡 1) v₀) hv₀_eq
        _ = 0 := TauCeti.extChartAt_sphere_apply_self v₀
    have hnorm0 : ‖dSeq k‖ = 0 := by rw [hd_zero, norm_zero]
    rw [norm_smul, he₁, mul_one, Real.norm_of_nonneg hck_pos.le] at hnorm0
    exact hck_pos.ne' hnorm0
  · open scoped TauCeti.ManifoldWeakWhitney in
    have hfam : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₁)) 𝓘(ℝ, E₁) ∞
        (fun q : E₁ × E₁ ↦ (τ q.1).toContMDiffMap q.2) := by
      have hfam₀ := contMDiff_iff_contDiff.mpr hτ_smooth
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hfam₀
    have hcont : Continuous (fun d : E₁ ↦ (τ d).toContMDiffMap) :=
      hfam.continuous_manifoldWeakWhitney
    have hd_tendsto : Tendsto dSeq atTop (𝓝 (0 : E₁)) := by
      have hsc : Tendsto (fun k : ℕ ↦ c / (k + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [zero_smul] using hsc.smul_const e₁
    have hmap_tendsto : Tendsto (fun k ↦ (τ (dSeq k)).toContMDiffMap) atTop
        (𝓝 (Diffeomorph.refl 𝓘(ℝ, E₁) E₁ ∞).toContMDiffMap) := by
      rw [← congrArg Diffeomorph.toContMDiffMap hτ_zero]
      exact (hcont.tendsto 0).comp hd_tendsto
    rw [ContMDiffMap.manifoldWeakWhitneyTopology_self] at hmap_tendsto
    exact tendsto_chartExtend_refl v₀ hK hKt (fun k ↦ hτK (dSeq k)) hmap_tendsto

/-- Explicit sequence of non-identity smooth diffeomorphisms of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` converging to `Diffeomorph.refl` in
`Diffeomorph.weakWhitneyTopology`. -/
noncomputable def sphereChartPerturbSeq :
    ℕ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  exists_sphereChartPerturbSeq.choose

/-- Explicit definition of `Diffeomorph.sphereChartPerturbSeq`. -/
theorem sphereChartPerturbSeq_def :
    sphereChartPerturbSeq = exists_sphereChartPerturbSeq.choose := rfl

/-- Every term of `Diffeomorph.sphereChartPerturbSeq` is a non-identity smooth diffeomorphism of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
theorem sphereChartPerturbSeq_ne_refl (k : ℕ) :
    sphereChartPerturbSeq k ≠
      Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞ :=
  exists_sphereChartPerturbSeq.choose_spec.1 k

/-- `Diffeomorph.sphereChartPerturbSeq` converges to `Diffeomorph.refl` along `Filter.atTop` in
`Diffeomorph.weakWhitneyTopology`. -/
theorem tendsto_sphereChartPerturbSeq_refl :
    Tendsto sphereChartPerturbSeq atTop
      (𝓝 (Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞)) :=
  exists_sphereChartPerturbSeq.choose_spec.2

/-- **Negative witness**: the constant sequence at `sphereChartPerturbSeq 0` does not converge to
`Diffeomorph.refl` in `Diffeomorph.weakWhitneyTopology`. -/
theorem not_tendsto_const_sphereChartPerturbSeq_zero_refl :
    ¬ Tendsto (fun _ : ℕ ↦ sphereChartPerturbSeq 0) atTop
      (𝓝 (Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞)) :=
  fun h ↦ sphereChartPerturbSeq_ne_refl 0 (tendsto_nhds_unique tendsto_const_nhds h)

/-- **Positive non-vacuity witness**: there exists a sequence of non-identity smooth diffeomorphisms
of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` converging to `Diffeomorph.refl` in
`Diffeomorph.weakWhitneyTopology`. -/
theorem exists_ne_refl_tendsto_weakWhitney_sphere :
    ∃ g : ℕ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ k, g k ≠ Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞) ∧
        Tendsto g atTop
          (𝓝 (Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞)) :=
  ⟨sphereChartPerturbSeq, sphereChartPerturbSeq_ne_refl, tendsto_sphereChartPerturbSeq_refl⟩

/-- **Negative non-tautology witness**: there exists a smooth diffeomorphism of
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` distinct from `Diffeomorph.refl` whose constant
sequence does not converge to `Diffeomorph.refl` in `Diffeomorph.weakWhitneyTopology`. -/
theorem exists_ne_refl_not_tendsto_const_weakWhitney_sphere :
    ∃ g₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      g₀ ≠ Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞ ∧
        ¬ Tendsto (fun _ : ℕ ↦ g₀) atTop
          (𝓝 (Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞)) :=
  ⟨sphereChartPerturbSeq 0, sphereChartPerturbSeq_ne_refl 0,
    not_tendsto_const_sphereChartPerturbSeq_zero_refl⟩

/-- Nontriviality of the smooth diffeomorphism group of the unit circle in
`EuclideanSpace ℝ (Fin 2)`. -/
scoped instance instNontrivialDiffeomorphSphere :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨sphereChartPerturbSeq 0,
    Diffeomorph.refl (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞,
    sphereChartPerturbSeq_ne_refl 0⟩

end SphereWeakWhitneyWitnesses

end Diffeomorph
