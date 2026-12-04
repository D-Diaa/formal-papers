module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.FiberBundle.Separation

import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.FiberBundle.Countable

/-!
# Generalized Inverse Function Theorem Along an Embedded Core

Whenever a map `f : M → N` between metrizable spaces or finite-dimensional Hausdorff
`σ`-compact manifolds intertwines two topological embeddings `i₁ : B → M` and `i₂ : B → N`
(`f ∘ i₁ = i₂`) and is locally invertible at every point `i₁ b`, there exists an open
neighborhood `W` of `range i₁` on which `f` is injective and restricts to a homeomorphism or
`C^r` diffeomorphism onto the open neighborhood `f '' W` of `range i₂`. No ambient retraction
`M → B`, compactness of `B`, or nonemptiness of `M` is assumed.

Specializing to finite-rank real vector bundles over `(M, I)` yields open-neighborhood
`C^r` diffeomorphism theorems for maps identifying zero sections and for maps sending the zero
section onto the product diagonal `M₂ ⊆ M × M`. Universal circle coverings `ℝ → AddCircle p`
demonstrate that injectivity of `i₂` cannot be dropped, while a nonlinear map on the rank-`1`
trivial bundle over `ℝ` witnesses the diagonal corollary without global injectivity or global
local invertibility.

## Main declarations

- `Manifold.exists_isOpen_injOn_subset_of_isLocalHomeomorphAt`,
  `Manifold.exists_isOpen_injOn_of_isLocalHomeomorphAt`:
  topological core inverse theorem on metrizable spaces via convex partition-of-unity radius
  selection and inverse-embedding separation.
- `Manifold.exists_opens_diffeomorph_subset_of_isLocalDiffeomorphAt`,
  `Manifold.exists_opens_diffeomorph_of_isLocalDiffeomorphAt`,
  `Manifold.exists_opens_diffeomorph_of_injective_mfderiv`:
  `C^r` manifold generalized inverse function theorem along an embedded core (handling both
  empty and nonempty manifolds without `[Nonempty M]`) and its differential criterion.
- `Manifold.t2Space_totalSpace`, `Manifold.sigmaCompactSpace_totalSpace`,
  `Manifold.isEmbedding_zeroSection`:
  reusable Hausdorffness, `σ`-compactness, and zero-section embedding lemmas for vector bundles.
- `Manifold.exists_opens_diffeomorph_zeroSection`,
  `Manifold.exists_opens_diffeomorph_zeroSection_of_injective_mfderiv`:
  zero-section core diffeomorphism specialization between vector bundles over `(M, I)`.
- `Manifold.exists_opens_diffeomorph_diagonal`,
  `Manifold.exists_opens_diffeomorph_diagonal_of_injective_mfderiv`:
  diagonal core diffeomorphism specialization from a vector bundle into `M × M`.
- `Manifold.isLocalDiffeomorph_addCircleQuotient`,
  `Manifold.not_exists_isOpen_injOn_addCircleQuotient`,
  `Manifold.not_exists_opens_diffeomorph_addCircleQuotient`,
  `Manifold.diagonalSinMap`, `Manifold.not_injective_diagonalSinMap`,
  `Manifold.not_isLocalDiffeomorph_diagonalSinMap`,
  `Manifold.exists_opens_diffeomorph_diagonalSinMap`:
  covering-map sharpness counterexamples and nonlinear diagonal benchmark witness.
-/

public section

noncomputable section

open Bundle Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Manifold

open TauCeti

/-! ### 1. Topological Core Inverse Theorem -/

section TopologicalCoreInverse

variable {B M N : Type*} [TopologicalSpace B] [TopologicalSpace M] [TopologicalSpace N]
  [MetrizableSpace M] [MetrizableSpace N]

/-- **Topological core inverse theorem inside an ambient open set.** Let `M` and `N` be
metrizable spaces, let `i₁ : B → M` and `i₂ : B → N` be topological embeddings, and let
`O ⊆ M` be an open neighborhood of `range i₁`. If `f : M → N` satisfies `f (i₁ b) = i₂ b` and
is a local homeomorphism on an open neighborhood of each `i₁ b`, then there exists an open
subset `W ⊆ O` containing `range i₁` such that `f '' W` is open, `range i₂ ⊆ f '' W`, and `f`
is both a local homeomorphism and injective on `W`. -/
theorem exists_isOpen_injOn_subset_of_isLocalHomeomorphAt
    {i₁ : B → M} {i₂ : B → N} {f : M → N} {O : Set M}
    (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hcomm : ∀ b, f (i₁ b) = i₂ b)
    (hloc : ∀ b, ∃ U, IsOpen U ∧ i₁ b ∈ U ∧ IsLocalHomeomorphOn f U)
    (hO : IsOpen O) (hi₁O : Set.range i₁ ⊆ O) :
    ∃ W : Set M, W ⊆ O ∧ IsOpen W ∧ Set.range i₁ ⊆ W ∧ IsOpen (f '' W) ∧
      Set.range i₂ ⊆ f '' W ∧ IsLocalHomeomorphOn f W ∧ Set.InjOn f W := by
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let _ : MetricSpace N := TopologicalSpace.metrizableSpaceMetric N
  let _ : PseudoMetrizableSpace B := hi₁.isInducing.pseudoMetrizableSpace
  let _ : PseudoMetricSpace B := TopologicalSpace.pseudoMetrizableSpacePseudoMetric B
  -- Step 1: Select a continuous positive radius `r₀` on the paracompact normal space `B`.
  let T : B → Set ℝ := fun b ↦
    {r | 0 < r ∧ Metric.ball (i₁ b) (3 * r) ⊆ O ∧
      IsLocalHomeomorphOn f (Metric.ball (i₁ b) (3 * r)) ∧
      Set.InjOn f (Metric.ball (i₁ b) (3 * r))}
  have hT_conv (b : B) : Convex ℝ (T b) := by
    refine OrdConnected.convex ⟨?_⟩
    rintro r₁ ⟨hr₁, -⟩ r₂ ⟨-, hsub₂, hloc₂, hinj₂⟩ r ⟨hr₁r, hrr₂⟩
    have hball : Metric.ball (i₁ b) (3 * r) ⊆ Metric.ball (i₁ b) (3 * r₂) :=
      Metric.ball_subset_ball (by linarith)
    exact ⟨hr₁.trans_le hr₁r, hball.trans hsub₂, hloc₂.mono hball, hinj₂.mono hball⟩
  have hT_local (b₀ : B) : ∃ c : ℝ, ∀ᶠ b in 𝓝 b₀, c ∈ T b := by
    obtain ⟨U, -, hbU, hfU⟩ := hloc b₀
    obtain ⟨e, hbe, hfe⟩ := hfU (i₁ b₀) hbU
    have hS_open : IsOpen (e.source ∩ O) := e.open_source.inter hO
    have hbS : i₁ b₀ ∈ e.source ∩ O := ⟨hbe, hi₁O ⟨b₀, rfl⟩⟩
    obtain ⟨ρ, hρ, hballS⟩ := Metric.isOpen_iff.mp hS_open (i₁ b₀) hbS
    have hc : 0 < ρ / 4 := by positivity
    refine ⟨ρ / 4, ?_⟩
    filter_upwards [(hi₁.continuous.tendsto b₀).eventually (Metric.ball_mem_nhds (i₁ b₀) hc)]
      with b (hb : dist (i₁ b) (i₁ b₀) < ρ / 4)
    have hball_sub : Metric.ball (i₁ b) (3 * (ρ / 4)) ⊆ e.source ∩ O := fun z hz ↦ by
      apply hballS
      rw [Metric.mem_ball] at hz ⊢
      have htri := dist_triangle z (i₁ b) (i₁ b₀)
      linarith
    have he_loc : IsLocalHomeomorphOn f e.source := fun x hx ↦ ⟨e, hx, hfe⟩
    have he_inj : Set.InjOn f e.source := hfe ▸ e.injOn
    exact ⟨hc, hball_sub.trans inter_subset_right,
      he_loc.mono (hball_sub.trans inter_subset_left),
      he_inj.mono (hball_sub.trans inter_subset_left)⟩
  obtain ⟨r₀, hr₀⟩ := exists_continuous_forall_mem_convex_of_local_const hT_conv hT_local
  have hr₀_pos (b : B) : 0 < r₀ b := (hr₀ b).1
  have hr₀_subO (b : B) : Metric.ball (i₁ b) (3 * r₀ b) ⊆ O := (hr₀ b).2.1
  have hr₀_loc (b : B) : IsLocalHomeomorphOn f (Metric.ball (i₁ b) (3 * r₀ b)) := (hr₀ b).2.2.1
  have hr₀_inj (b : B) : Set.InjOn f (Metric.ball (i₁ b) (3 * r₀ b)) := (hr₀ b).2.2.2
  -- Step 2: Use the inverse topological embedding of `i₂` to separate distant base points.
  have hε_exists (b : B) : ∃ ε : ℝ, 0 < ε ∧ ∀ b' : B, dist (i₂ b') (i₂ b) < 2 * ε →
      dist (i₁ b') (i₁ b) < r₀ b ∧ r₀ b' < 2 * r₀ b := by
    let A : Set B := {b' | dist (i₁ b') (i₁ b) < r₀ b ∧ r₀ b' < 2 * r₀ b}
    have hA_open : IsOpen A :=
      (isOpen_lt (hi₁.continuous.dist continuous_const) continuous_const).inter
        (isOpen_lt r₀.continuous continuous_const)
    have hbA : b ∈ A := by
      simp only [A, mem_ofPred_eq, dist_self]
      exact ⟨hr₀_pos b, by linarith [hr₀_pos b]⟩
    obtain ⟨V, hV_open, hVA⟩ := hi₂.isInducing.isOpen_iff.mp hA_open
    have hi₂bV : i₂ b ∈ V := by
      have : b ∈ i₂ ⁻¹' V := hVA.symm ▸ hbA
      exact this
    obtain ⟨η, hη, hballV⟩ := Metric.isOpen_iff.mp hV_open (i₂ b) hi₂bV
    refine ⟨η / 2, half_pos hη, fun b' hb' ↦ ?_⟩
    have hb'V : i₂ b' ∈ V := by
      apply hballV
      rw [Metric.mem_ball]
      linarith
    have hb'A : b' ∈ A := hVA ▸ hb'V
    exact hb'A
  choose ε hε_pos hε_sep using hε_exists
  -- Step 3: Shrink source balls via continuity of `f` at each `i₁ b`.
  have hδ_exists (b : B) : ∃ δ : ℝ, 0 < δ ∧ δ < r₀ b ∧
      ∀ x ∈ Metric.ball (i₁ b) δ, dist (f x) (i₂ b) < ε b := by
    have h3pos : 0 < 3 * r₀ b := by linarith [hr₀_pos b]
    have hcont : ContinuousAt f (i₁ b) :=
      (hr₀_loc b).continuousAt (Metric.mem_ball_self h3pos)
    have hpre : f ⁻¹' Metric.ball (i₂ b) (ε b) ∈ 𝓝 (i₁ b) := by
      rw [← hcomm b]
      exact hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ (hε_pos b))
    obtain ⟨δ₀, hδ₀, hball_pre⟩ := Metric.mem_nhds_iff.mp hpre
    refine ⟨min δ₀ (r₀ b / 2), lt_min hδ₀ (half_pos (hr₀_pos b)),
      (min_le_right _ _).trans_lt (half_lt_self (hr₀_pos b)), fun x hx ↦ ?_⟩
    exact hball_pre (Metric.ball_subset_ball (min_le_left _ _) hx)
  choose δ hδ_pos hδ_lt hδ_map using hδ_exists
  let W : Set M := ⋃ b : B, Metric.ball (i₁ b) (δ b)
  have hW_subO : W ⊆ O := iUnion_subset fun b ↦
    (Metric.ball_subset_ball (by linarith [hδ_lt b, hr₀_pos b])).trans (hr₀_subO b)
  have hW_open : IsOpen W := isOpen_iUnion fun b ↦ Metric.isOpen_ball
  have hi₁W : Set.range i₁ ⊆ W := by
    rintro _ ⟨b, rfl⟩
    exact mem_iUnion.mpr ⟨b, Metric.mem_ball_self (hδ_pos b)⟩
  have hW_loc : IsLocalHomeomorphOn f W := fun x hx ↦ by
    obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
    exact hr₀_loc b x (Metric.ball_subset_ball (by linarith [hδ_lt b, hr₀_pos b]) hxb)
  have hfW_open : IsOpen (f '' W) := hW_loc.isOpen_image hW_open
  have hi₂W : Set.range i₂ ⊆ f '' W := by
    rintro _ ⟨b, rfl⟩
    exact ⟨i₁ b, hi₁W ⟨b, rfl⟩, hcomm b⟩
  -- Prove injectivity by comparing `ε b₁` and `ε b₂` to place both points in one `3 r₀`-ball.
  have hpatch : ∀ b₁ b₂ : B, ∀ x₁ ∈ Metric.ball (i₁ b₁) (δ b₁),
      ∀ x₂ ∈ Metric.ball (i₁ b₂) (δ b₂), f x₁ = f x₂ → ε b₂ ≤ ε b₁ → x₁ = x₂ := by
    intro b₁ b₂ x₁ hx₁ x₂ hx₂ hfx hle
    have hdN : dist (i₂ b₂) (i₂ b₁) < 2 * ε b₁ := by
      have h₁ : dist (f x₁) (i₂ b₁) < ε b₁ := hδ_map b₁ x₁ hx₁
      have h₂ : dist (i₂ b₂) (f x₁) < ε b₂ := by
        rw [hfx, dist_comm]
        exact hδ_map b₂ x₂ hx₂
      have htri := dist_triangle (i₂ b₂) (f x₁) (i₂ b₁)
      linarith
    obtain ⟨hdM, hr₀_bound⟩ := hε_sep b₁ b₂ hdN
    have hx₁_ball : x₁ ∈ Metric.ball (i₁ b₁) (3 * r₀ b₁) :=
      Metric.ball_subset_ball (by linarith [hδ_lt b₁, hr₀_pos b₁]) hx₁
    have hx₂_ball : x₂ ∈ Metric.ball (i₁ b₁) (3 * r₀ b₁) := by
      rw [Metric.mem_ball] at hx₂ ⊢
      have htri := dist_triangle x₂ (i₁ b₂) (i₁ b₁)
      have hδ₂ : δ b₂ < r₀ b₂ := hδ_lt b₂
      linarith
    exact hr₀_inj b₁ hx₁_ball hx₂_ball hfx
  have hW_inj : Set.InjOn f W := by
    intro x₁ hx₁ x₂ hx₂ hfx
    obtain ⟨b₁, hxb₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨b₂, hxb₂⟩ := mem_iUnion.mp hx₂
    rcases le_total (ε b₂) (ε b₁) with hle | hle
    · exact hpatch b₁ b₂ x₁ hxb₁ x₂ hxb₂ hfx hle
    · exact (hpatch b₂ b₁ x₂ hxb₂ x₁ hxb₁ hfx.symm hle).symm
  exact ⟨W, hW_subO, hW_open, hi₁W, hfW_open, hi₂W, hW_loc, hW_inj⟩

/-- **Topological core inverse theorem.** Let `M` and `N` be metrizable spaces and let
`i₁ : B → M` and `i₂ : B → N` be topological embeddings. If `f : M → N` satisfies
`f (i₁ b) = i₂ b` and is a local homeomorphism on an open neighborhood of each `i₁ b`, then
there exists an open neighborhood `W ⊆ M` of `range i₁` whose image `f '' W` is an open
neighborhood of `range i₂` and on which `f` is both a local homeomorphism and injective. -/
theorem exists_isOpen_injOn_of_isLocalHomeomorphAt
    {i₁ : B → M} {i₂ : B → N} {f : M → N}
    (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hcomm : ∀ b, f (i₁ b) = i₂ b)
    (hloc : ∀ b, ∃ U, IsOpen U ∧ i₁ b ∈ U ∧ IsLocalHomeomorphOn f U) :
    ∃ W : Set M, IsOpen W ∧ Set.range i₁ ⊆ W ∧ IsOpen (f '' W) ∧
      Set.range i₂ ⊆ f '' W ∧ IsLocalHomeomorphOn f W ∧ Set.InjOn f W := by
  obtain ⟨W, -, hW_open, hi₁W, hfW_open, hi₂W, hW_loc, hW_inj⟩ :=
    exists_isOpen_injOn_subset_of_isLocalHomeomorphAt hi₁ hi₂ hcomm hloc isOpen_univ
      (subset_univ _)
  exact ⟨W, hW_open, hi₁W, hfW_open, hi₂W, hW_loc, hW_inj⟩

end TopologicalCoreInverse

/-! ### 2. Smooth Manifold Core Inverse Theorem -/

section ManifoldCoreInverse

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [SigmaCompactSpace M] [T2Space M]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [SigmaCompactSpace N] [T2Space N]
  {B : Type*} [TopologicalSpace B] {r : WithTop ℕ∞}

/-- **Smooth manifold generalized inverse function theorem inside an ambient open set.** If
`f : M → N` between finite-dimensional Hausdorff `σ`-compact manifolds intertwines topological
embeddings `i₁ : B → M` and `i₂ : B → N`, `O ⊆ M` is an open neighborhood of `range i₁`, and
`f` is a `C^r` local diffeomorphism at `i₁ b` for every `b : B`, then there exist open
submanifolds `W ⊆ O` containing `range i₁` and `V = f '' W` containing `range i₂` together
with a `C^r` diffeomorphism `φ : W ≃ₘ^r⟮I, J⟯ V` agreeing with `f`. No `[Nonempty M]`
assumption is required. -/
theorem exists_opens_diffeomorph_subset_of_isLocalDiffeomorphAt
    {i₁ : B → M} {i₂ : B → N} {f : M → N} {O : Set M}
    (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hcomm : ∀ b, f (i₁ b) = i₂ b)
    (hloc : ∀ b, IsLocalDiffeomorphAt I J r f (i₁ b))
    (hO : IsOpen O) (hi₁O : Set.range i₁ ⊆ O) :
    ∃ (W : Opens M) (V : Opens N),
      (W : Set M) ⊆ O ∧ Set.range i₁ ⊆ (W : Set M) ∧ Set.range i₂ ⊆ (V : Set N) ∧
      (V : Set N) = f '' (W : Set M) ∧
      ∃ φ : W ≃ₘ^r⟮I, J⟯ V, ∀ w : W, (φ w : N) = f w.1 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty B := Function.isEmpty i₁
    have hW_empty : IsEmpty (⊥ : Opens M) := ⟨fun w ↦ w.2⟩
    have hV_empty : IsEmpty (⊥ : Opens N) := ⟨fun v ↦ v.2⟩
    refine ⟨⊥, ⊥, empty_subset _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨b, -⟩
      exact isEmptyElim b
    · rintro _ ⟨b, -⟩
      exact isEmptyElim b
    · exact Set.image_empty f |>.symm
    · let φ : (⊥ : Opens M) ≃ₘ^r⟮I, J⟯ (⊥ : Opens N) :=
        { toEquiv := Equiv.equivOfIsEmpty (⊥ : Opens M) (⊥ : Opens N)
          contMDiff_toFun := fun w ↦ isEmptyElim w
          contMDiff_invFun := fun v ↦ isEmptyElim v }
      exact ⟨φ, fun w ↦ isEmptyElim w⟩
  · have _ : MetrizableSpace M := Manifold.metrizableSpace I M
    have _ : MetrizableSpace N := Manifold.metrizableSpace J N
    let L : Set M := {x | IsLocalDiffeomorphAt I J r f x}
    have hL_open : IsOpen L := isOpen_iff_mem_nhds.mpr fun _ hx ↦ hx.eventually
    have hL_diffeo : IsLocalDiffeomorphOn I J r f L := fun x ↦ x.2
    have hL_homeo : IsLocalHomeomorphOn f L := hL_diffeo.isLocalHomeomorphOn
    have hi₁_LO : Set.range i₁ ⊆ L ∩ O := by
      rintro _ ⟨b, rfl⟩
      exact ⟨hloc b, hi₁O ⟨b, rfl⟩⟩
    obtain ⟨W₀, hW₀_LO, hW₀_open, hi₁W₀, -, hi₂W₀, -, hW₀_inj⟩ :=
      exists_isOpen_injOn_subset_of_isLocalHomeomorphAt hi₁ hi₂ hcomm
        (fun b ↦ ⟨L, hL_open, hloc b, hL_homeo⟩) (hL_open.inter hO) hi₁_LO
    have hW₀_diffeo : IsLocalDiffeomorphOn I J r f W₀ := fun x ↦ hW₀_LO x.2 |>.1
    let Φ := hW₀_diffeo.partialDiffeomorphOfInjOn hW₀_open hW₀_inj
    have hsrc : Φ.source = W₀ := hW₀_diffeo.partialDiffeomorphOfInjOn_source hW₀_open hW₀_inj
    have htgt : Φ.target = f '' W₀ :=
      hW₀_diffeo.partialDiffeomorphOfInjOn_target hW₀_open hW₀_inj
    let W : Opens M := ⟨Φ.source, Φ.open_source⟩
    let V : Opens N := ⟨Φ.target, Φ.open_target⟩
    refine ⟨W, V, ?_, ?_, ?_, ?_, Φ.toDiffeomorphSourceTarget, fun w ↦ ?_⟩
    · change Φ.source ⊆ O
      rw [hsrc]
      exact hW₀_LO.trans inter_subset_right
    · change Set.range i₁ ⊆ Φ.source
      rwa [hsrc]
    · change Set.range i₂ ⊆ Φ.target
      rwa [htgt]
    · change Φ.target = f '' Φ.source
      rw [htgt, hsrc]
    · rw [Φ.toDiffeomorphSourceTarget_apply_coe,
        hW₀_diffeo.coe_partialDiffeomorphOfInjOn hW₀_open hW₀_inj]

/-- **Smooth manifold generalized inverse function theorem along an embedded core.** If
`f : M → N` between finite-dimensional Hausdorff `σ`-compact manifolds intertwines topological
embeddings `i₁ : B → M` and `i₂ : B → N` and is a `C^r` local diffeomorphism at `i₁ b` for
every `b : B`, then there exist open submanifolds `W ⊆ M` containing `range i₁` and
`V = f '' W ⊆ N` containing `range i₂` together with a `C^r` diffeomorphism
`φ : W ≃ₘ^r⟮I, J⟯ V` induced by `f`. -/
theorem exists_opens_diffeomorph_of_isLocalDiffeomorphAt
    {i₁ : B → M} {i₂ : B → N} {f : M → N}
    (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hcomm : ∀ b, f (i₁ b) = i₂ b)
    (hloc : ∀ b, IsLocalDiffeomorphAt I J r f (i₁ b)) :
    ∃ (W : Opens M) (V : Opens N),
      Set.range i₁ ⊆ (W : Set M) ∧ Set.range i₂ ⊆ (V : Set N) ∧
      (V : Set N) = f '' (W : Set M) ∧
      ∃ φ : W ≃ₘ^r⟮I, J⟯ V, ∀ w : W, (φ w : N) = f w.1 := by
  obtain ⟨W, V, -, hi₁W, hi₂V, hVeq, φ, hφ⟩ :=
    exists_opens_diffeomorph_subset_of_isLocalDiffeomorphAt hi₁ hi₂ hcomm hloc
      isOpen_univ (subset_univ _)
  exact ⟨W, V, hi₁W, hi₂V, hVeq, φ, hφ⟩

/-- **Differential criterion for the manifold core inverse theorem.** Between finite-dimensional
Hausdorff `σ`-compact `C^r` manifolds (`1 ≤ r`) of equal model dimension with `M` boundaryless,
if `f : M → N` is `C^r` on an open neighborhood `O` of `range i₁`, satisfies `f (i₁ b) = i₂ b`,
and has injective differential `mfderiv I J f (i₁ b)` for every `b : B`, then `f` restricts to
a `C^r` diffeomorphism between open neighborhoods `W ⊆ O` of `range i₁` and `V = f '' W` of
`range i₂`. -/
theorem exists_opens_diffeomorph_of_injective_mfderiv
    [IsManifold I r M] [IsManifold J r N] [BoundarylessManifold I M]
    {i₁ : B → M} {i₂ : B → N} {f : M → N} {O : Set M}
    (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hcomm : ∀ b, f (i₁ b) = i₂ b)
    (hf : ContMDiffOn I J r f O) (hO : IsOpen O) (hi₁O : Set.range i₁ ⊆ O) (hr : 1 ≤ r)
    (hdim : Module.finrank ℝ EM = Module.finrank ℝ EN)
    (hinj : ∀ b, Function.Injective (mfderiv I J f (i₁ b))) :
    ∃ (W : Opens M) (V : Opens N),
      (W : Set M) ⊆ O ∧ Set.range i₁ ⊆ (W : Set M) ∧ Set.range i₂ ⊆ (V : Set N) ∧
      (V : Set N) = f '' (W : Set M) ∧
      ∃ φ : W ≃ₘ^r⟮I, J⟯ V, ∀ w : W, (φ w : N) = f w.1 :=
  exists_opens_diffeomorph_subset_of_isLocalDiffeomorphAt hi₁ hi₂ hcomm
    (fun b ↦ isLocalDiffeomorphAt_of_injective_mfderiv hf hO (hi₁O ⟨b, rfl⟩)
      BoundarylessManifold.isInteriorPoint hr (hinj b) hdim)
    hO hi₁O

end ManifoldCoreInverse

/-! ### 3. Vector Bundle Zero-Section and Diagonal Specializations -/

section VectorBundleTopology

/-- The total space of a fiber bundle with Hausdorff base and Hausdorff model fiber is
Hausdorff. -/
theorem t2Space_totalSpace {B : Type*} (F : Type*) (E : B → Type*)
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [T2Space B] [T2Space F] :
    T2Space (TotalSpace F E) :=
  inferInstance

/-- The total space of a finite-rank real fiber bundle over a finite-dimensional `σ`-compact
charted space `(M, I)` is `σ`-compact. -/
theorem sigmaCompactSpace_totalSpace
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [SigmaCompactSpace M]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : M → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] :
    SigmaCompactSpace (TotalSpace F E) := by
  have _ : LocallyCompactSpace HM := I.locallyCompactSpace
  have _ : SecondCountableTopology HM := I.secondCountableTopology
  have _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact HM M
  have _ : LocallyCompactSpace (ModelProd HM F) := (I.prod 𝓘(ℝ, F)).locallyCompactSpace
  have _ : LocallyCompactSpace (TotalSpace F E) :=
    ChartedSpace.locallyCompactSpace (ModelProd HM F) (TotalSpace F E)
  exact inferInstance

/-- The zero section of any topological vector bundle over a nontrivially normed field is a
topological embedding. -/
theorem isEmbedding_zeroSection (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (E : B → Type*) [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] :
    Topology.IsEmbedding (Bundle.zeroSection F E) :=
  Function.LeftInverse.isEmbedding (fun _ ↦ rfl) (FiberBundle.continuous_proj F E)
    (Bundle.Trivialization.continuous_zeroSection 𝕜)

end VectorBundleTopology

section VectorBundleSpecializations

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [SigmaCompactSpace M] [T2Space M]
  {r : WithTop ℕ∞}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : M → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]

/-- **Zero-section core diffeomorphism for vector bundles.** Let `E₁` and `E₂` be finite-rank
real vector bundles over a finite-dimensional Hausdorff `σ`-compact manifold `(M, I)`. If
`f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂` maps the zero section of `E₁` pointwise to the zero
section of `E₂` and is a `C^r` local diffeomorphism at every zero vector, then `f` restricts to
a `C^r` diffeomorphism between open neighborhoods `W` of `range (zeroSection F₁ E₁)` and
`V = f '' W` of `range (zeroSection F₂ E₂)`. -/
theorem exists_opens_diffeomorph_zeroSection
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {E₂ : M → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂}
    (hcomm : ∀ x : M, f (Bundle.zeroSection F₁ E₁ x) = Bundle.zeroSection F₂ E₂ x)
    (hloc : ∀ x : M,
      IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) r f
        (Bundle.zeroSection F₁ E₁ x)) :
    ∃ (W : Opens (TotalSpace F₁ E₁)) (V : Opens (TotalSpace F₂ E₂)),
      Set.range (Bundle.zeroSection F₁ E₁) ⊆ (W : Set (TotalSpace F₁ E₁)) ∧
      Set.range (Bundle.zeroSection F₂ E₂) ⊆ (V : Set (TotalSpace F₂ E₂)) ∧
      (V : Set (TotalSpace F₂ E₂)) = f '' (W : Set (TotalSpace F₁ E₁)) ∧
      ∃ φ : W ≃ₘ^r⟮I.prod 𝓘(ℝ, F₁), I.prod 𝓘(ℝ, F₂)⟯ V,
        ∀ w : W, (φ w : TotalSpace F₂ E₂) = f w.1 := by
  have _ : SigmaCompactSpace (TotalSpace F₁ E₁) := sigmaCompactSpace_totalSpace I F₁ E₁
  have _ : SigmaCompactSpace (TotalSpace F₂ E₂) := sigmaCompactSpace_totalSpace I F₂ E₂
  exact exists_opens_diffeomorph_of_isLocalDiffeomorphAt
    (isEmbedding_zeroSection ℝ F₁ E₁) (isEmbedding_zeroSection ℝ F₂ E₂) hcomm hloc

/-- **Differential form of the zero-section core diffeomorphism.** For finite-rank real `C^r`
vector bundles (`1 ≤ r`) of equal rank over a finite-dimensional Hausdorff `σ`-compact `C^r`
manifold `(M, I)` with boundaryless model `I`, a `C^r` map fixing the zero sections whose
differential is injective along the zero section restricts to a `C^r` diffeomorphism between
open neighborhoods of the zero sections. -/
theorem exists_opens_diffeomorph_zeroSection_of_injective_mfderiv
    [IsManifold I r M] [I.Boundaryless] [ContMDiffVectorBundle r F₁ E₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {E₂ : M → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, TopologicalSpace (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle r F₂ E₂ I]
    {f : TotalSpace F₁ E₁ → TotalSpace F₂ E₂}
    (hf : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) r f) (hr : 1 ≤ r)
    (hcomm : ∀ x : M, f (Bundle.zeroSection F₁ E₁ x) = Bundle.zeroSection F₂ E₂ x)
    (hdim : Module.finrank ℝ F₁ = Module.finrank ℝ F₂)
    (hinj : ∀ x : M,
      Function.Injective
        (mfderiv (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) f (Bundle.zeroSection F₁ E₁ x))) :
    ∃ (W : Opens (TotalSpace F₁ E₁)) (V : Opens (TotalSpace F₂ E₂)),
      Set.range (Bundle.zeroSection F₁ E₁) ⊆ (W : Set (TotalSpace F₁ E₁)) ∧
      Set.range (Bundle.zeroSection F₂ E₂) ⊆ (V : Set (TotalSpace F₂ E₂)) ∧
      (V : Set (TotalSpace F₂ E₂)) = f '' (W : Set (TotalSpace F₁ E₁)) ∧
      ∃ φ : W ≃ₘ^r⟮I.prod 𝓘(ℝ, F₁), I.prod 𝓘(ℝ, F₂)⟯ V,
        ∀ w : W, (φ w : TotalSpace F₂ E₂) = f w.1 := by
  have hdim_tot : Module.finrank ℝ (EM × F₁) = Module.finrank ℝ (EM × F₂) := by
    simp [Module.finrank_prod, hdim]
  refine exists_opens_diffeomorph_zeroSection hcomm fun x ↦ ?_
  exact isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint hr (hinj x) hdim_tot

/-- **Diagonal core diffeomorphism from a vector bundle.** Let `E₁` be a finite-rank real
vector bundle over a finite-dimensional Hausdorff `σ`-compact manifold `(M, I)`. If
`f : TotalSpace F₁ E₁ → M × M` sends each zero vector `zeroSection F₁ E₁ x` to `(x, x)` and is
a `C^r` local diffeomorphism there, then `f` restricts to a `C^r` diffeomorphism between an
open neighborhood `W` of `range (zeroSection F₁ E₁)` and an open neighborhood `V = f '' W` of
the diagonal `{(x, x) | x : M}` in `M × M`. -/
theorem exists_opens_diffeomorph_diagonal
    {f : TotalSpace F₁ E₁ → M × M}
    (hcomm : ∀ x : M, f (Bundle.zeroSection F₁ E₁ x) = (x, x))
    (hloc : ∀ x : M,
      IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F₁)) (I.prod I) r f
        (Bundle.zeroSection F₁ E₁ x)) :
    ∃ (W : Opens (TotalSpace F₁ E₁)) (V : Opens (M × M)),
      Set.range (Bundle.zeroSection F₁ E₁) ⊆ (W : Set (TotalSpace F₁ E₁)) ∧
      Set.range (fun x : M ↦ (x, x)) ⊆ (V : Set (M × M)) ∧
      (V : Set (M × M)) = f '' (W : Set (TotalSpace F₁ E₁)) ∧
      ∃ φ : W ≃ₘ^r⟮I.prod 𝓘(ℝ, F₁), I.prod I⟯ V,
        ∀ w : W, (φ w : M × M) = f w.1 := by
  have _ : SigmaCompactSpace (TotalSpace F₁ E₁) := sigmaCompactSpace_totalSpace I F₁ E₁
  have hdiag : Topology.IsEmbedding (fun x : M ↦ (x, x)) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_id)
  exact exists_opens_diffeomorph_of_isLocalDiffeomorphAt
    (isEmbedding_zeroSection ℝ F₁ E₁) hdiag hcomm hloc

/-- **Differential form of the diagonal core diffeomorphism.** If `E₁` has fiber dimension equal
to `finrank ℝ EM` over a finite-dimensional Hausdorff `σ`-compact `C^r` manifold `(M, I)`
(`1 ≤ r`) with boundaryless model `I`, and `f : TotalSpace F₁ E₁ → M × M` is `C^r`, maps
`zeroSection F₁ E₁ x` to `(x, x)`, and has injective differential along the zero section, then
`f` restricts to a `C^r` diffeomorphism between open neighborhoods of the zero section and the
diagonal. -/
theorem exists_opens_diffeomorph_diagonal_of_injective_mfderiv
    [IsManifold I r M] [I.Boundaryless] [ContMDiffVectorBundle r F₁ E₁ I]
    {f : TotalSpace F₁ E₁ → M × M}
    (hf : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod I) r f) (hr : 1 ≤ r)
    (hcomm : ∀ x : M, f (Bundle.zeroSection F₁ E₁ x) = (x, x))
    (hdim : Module.finrank ℝ F₁ = Module.finrank ℝ EM)
    (hinj : ∀ x : M,
      Function.Injective
        (mfderiv (I.prod 𝓘(ℝ, F₁)) (I.prod I) f (Bundle.zeroSection F₁ E₁ x))) :
    ∃ (W : Opens (TotalSpace F₁ E₁)) (V : Opens (M × M)),
      Set.range (Bundle.zeroSection F₁ E₁) ⊆ (W : Set (TotalSpace F₁ E₁)) ∧
      Set.range (fun x : M ↦ (x, x)) ⊆ (V : Set (M × M)) ∧
      (V : Set (M × M)) = f '' (W : Set (TotalSpace F₁ E₁)) ∧
      ∃ φ : W ≃ₘ^r⟮I.prod 𝓘(ℝ, F₁), I.prod I⟯ V,
        ∀ w : W, (φ w : M × M) = f w.1 := by
  have hdim_tot : Module.finrank ℝ (EM × F₁) = Module.finrank ℝ (EM × EM) := by
    simp [Module.finrank_prod, hdim]
  refine exists_opens_diffeomorph_diagonal hcomm fun x ↦ ?_
  exact isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint hr (hinj x) hdim_tot

end VectorBundleSpecializations

/-! ### 4. Sharpness Counterexample and Nonlinear Diagonal Benchmark -/

section SharpnessAndBenchmark

/-- For every positive period `p > 0`, the universal covering quotient `ℝ → AddCircle p` is a
`C^r` local diffeomorphism at every point of `ℝ`, satisfying all hypotheses of the core inverse
theorem with `i₁ = id` and `i₂ = (↑)` except injectivity of `i₂`. -/
theorem isLocalDiffeomorph_addCircleQuotient (p : ℝ) [Fact (0 < p)] (r : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) r ((↑) : ℝ → AddCircle p) :=
  AddCircle.isLocalDiffeomorph_coe p r

/-- **Necessity of target-core injectivity (topological form).** For any positive period `p > 0`,
although `((↑) : ℝ → AddCircle p)` is a smooth local diffeomorphism at every point of
`range (id : ℝ → ℝ)`, there exists no open neighborhood `W ⊆ ℝ` of `range id` on which it is
injective. -/
theorem not_exists_isOpen_injOn_addCircleQuotient (p : ℝ) [Fact (0 < p)] :
    ¬ ∃ W : Set ℝ, IsOpen W ∧ Set.range (id : ℝ → ℝ) ⊆ W ∧
        Set.InjOn ((↑) : ℝ → AddCircle p) W := by
  rintro ⟨W, -, hW, hinj⟩
  have h0 : (0 : ℝ) ∈ W := hW ⟨0, rfl⟩
  have hp : p ∈ W := hW ⟨p, rfl⟩
  have heq : ((0 : ℝ) : AddCircle p) = (p : AddCircle p) := by
    rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]
  exact (Fact.out : 0 < p).ne (hinj h0 hp heq)

/-- **Necessity of target-core injectivity (diffeomorphism form).** For any positive period
`p > 0`, the covering quotient `ℝ → AddCircle p` admits no open neighborhood `W` of `range id`
restricting to a `C^r` diffeomorphism onto an open subset of `AddCircle p`. -/
theorem not_exists_opens_diffeomorph_addCircleQuotient (p : ℝ) [Fact (0 < p)] (r : ℕ∞ω) :
    ¬ ∃ (W : Opens ℝ) (V : Opens (AddCircle p)),
        Set.range (id : ℝ → ℝ) ⊆ (W : Set ℝ) ∧
        ∃ φ : W ≃ₘ^r⟮𝓘(ℝ), 𝓘(ℝ)⟯ V, ∀ w : W, (φ w : AddCircle p) = (w.1 : AddCircle p) := by
  rintro ⟨W, _, hW, φ, hφ⟩
  refine not_exists_isOpen_injOn_addCircleQuotient p ⟨W, W.isOpen, hW, ?_⟩
  intro x hx y hy hxy
  have hφxy : φ ⟨x, hx⟩ = φ ⟨y, hy⟩ := Subtype.ext (by rw [hφ, hφ, hxy])
  exact congrArg Subtype.val (φ.injective hφxy)

/-- Nonlinear benchmark map `(x, v) ↦ (x + sin v, x - sin v)` on `ℝ × ℝ`, sending the core
`ℝ × {0}` onto the diagonal of `ℝ × ℝ`. -/
def diagonalSinMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + Real.sin p.2, p.1 - Real.sin p.2)

/-- Unfolded formula for `diagonalSinMap`. -/
theorem diagonalSinMap_def (p : ℝ × ℝ) :
    diagonalSinMap p = (p.1 + Real.sin p.2, p.1 - Real.sin p.2) := by
  rfl

@[simp, grind =]
theorem diagonalSinMap_apply (x v : ℝ) :
    diagonalSinMap (x, v) = (x + Real.sin v, x - Real.sin v) := by
  rfl

/-- Along the core `v = 0`, `diagonalSinMap` maps `(x, 0)` to the diagonal `(x, x)`. -/
@[grind =]
theorem diagonalSinMap_zero (x : ℝ) :
    diagonalSinMap (x, 0) = (x, x) := by
  simp

/-- `diagonalSinMap` is not globally injective on `ℝ × ℝ`. -/
theorem not_injective_diagonalSinMap : ¬ Function.Injective diagonalSinMap := by
  intro hinj
  have h0 : diagonalSinMap (0, 0) = (0, 0) := by simp
  have hπ : diagonalSinMap (0, Real.pi) = (0, 0) := by simp
  have heq : ((0 : ℝ), (0 : ℝ)) = (0, Real.pi) := hinj (h0.trans hπ.symm)
  exact Real.pi_ne_zero (congrArg Prod.snd heq).symm

/-- `diagonalSinMap` is not a global local diffeomorphism on `ℝ × ℝ` (its differential
degenerates along `v = π / 2`). -/
theorem not_isLocalDiffeomorph_diagonalSinMap :
    ¬ IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ diagonalSinMap := by
  intro hloc
  obtain ⟨U, hU, hinj⟩ := (hloc (0, Real.pi / 2)).exists_mem_nhds_injOn
  have hcont : Continuous fun t : ℝ ↦ ((0 : ℝ), t) :=
    continuous_const.prodMk continuous_id
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hU)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hm : ((0 : ℝ), Real.pi / 2 - ε) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : Real.pi / 2 - ε - Real.pi / 2 = -ε := by ring
    rw [h1, abs_neg, abs_of_pos hε]
    exact half_lt_self hδ
  have hp : ((0 : ℝ), Real.pi / 2 + ε) ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : Real.pi / 2 + ε - Real.pi / 2 = ε := by ring
    rw [h1, abs_of_pos hε]
    exact half_lt_self hδ
  have hsin : Real.sin (Real.pi / 2 - ε) = Real.sin (Real.pi / 2 + ε) := by
    rw [Real.sin_pi_div_two_sub, add_comm, Real.sin_add_pi_div_two]
  have hfeq : diagonalSinMap (0, Real.pi / 2 - ε) = diagonalSinMap (0, Real.pi / 2 + ε) := by
    rw [diagonalSinMap_apply, diagonalSinMap_apply, hsin]
  have heq := congrArg Prod.snd (hinj hm hp hfeq)
  dsimp only at heq
  linarith

/-- Despite failing global injectivity and global local invertibility, `diagonalSinMap`
restricts to a `C^∞` diffeomorphism between an open neighborhood of `ℝ × {0}` and an open
neighborhood of the diagonal in `ℝ × ℝ`. -/
theorem exists_opens_diffeomorph_diagonalSinMap :
    ∃ (W V : Opens (ℝ × ℝ)),
      Set.range (fun x : ℝ ↦ (x, (0 : ℝ))) ⊆ (W : Set (ℝ × ℝ)) ∧
      Set.range (fun x : ℝ ↦ (x, x)) ⊆ (V : Set (ℝ × ℝ)) ∧
      (V : Set (ℝ × ℝ)) = diagonalSinMap '' (W : Set (ℝ × ℝ)) ∧
      ∃ φ : W ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ V,
        ∀ w : W, (φ w : ℝ × ℝ) = diagonalSinMap w.1 := by
  have hi₁ : Topology.IsEmbedding (fun x : ℝ ↦ (x, (0 : ℝ))) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_const)
  have hi₂ : Topology.IsEmbedding (fun x : ℝ ↦ (x, x)) :=
    Function.LeftInverse.isEmbedding (fun _ ↦ rfl) continuous_fst
      (continuous_id.prodMk continuous_id)
  have hf_smooth : ContDiff ℝ ∞ diagonalSinMap :=
    (contDiff_fst.add (Real.contDiff_sin.comp contDiff_snd)).prodMk
      (contDiff_fst.sub (Real.contDiff_sin.comp contDiff_snd))
  have hinj (x : ℝ) :
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) diagonalSinMap (x, 0)) := by
    have hsin : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.sin q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, (0 : ℝ)) := by
      have h0 := HasDerivAt.comp_hasFDerivAt (x, (0 : ℝ)) (Real.hasDerivAt_sin 0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      rwa [Real.cos_zero, one_smul] at h0
    have hderiv : HasFDerivAt diagonalSinMap
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, (0 : ℝ)) :=
      (hasFDerivAt_fst.add hsin).prodMk (hasFDerivAt_fst.sub hsin)
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ huv
    have h₁ : u₁ + v₁ = u₂ + v₂ := congrArg Prod.fst huv
    have h₂ : u₁ - v₁ = u₂ - v₂ := congrArg Prod.snd huv
    exact Prod.ext (by linarith) (by linarith)
  obtain ⟨W, V, -, hi₁W, hi₂V, hVeq, φ, hφ⟩ :=
    exists_opens_diffeomorph_of_injective_mfderiv hi₁ hi₂ diagonalSinMap_zero
      hf_smooth.contMDiff.contMDiffOn isOpen_univ (subset_univ _) (by simp) rfl hinj
  exact ⟨W, V, hi₁W, hi₂V, hVeq, φ, hφ⟩

end SharpnessAndBenchmark

end Manifold
