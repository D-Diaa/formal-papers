/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Basic
public import TauCeti.Analysis.Normed.Module.Compactoid
public import TauCeti.Analysis.Normed.Operator.Compactoid

/-!
# Non-Archimedean Locally Convex Spaces, Compactoids, and Compact Linear Maps

Reusable non-archimedean locally convex foundations over a normed field `K`, bridging `TauCeti`'s
normed-space compactoid and scalar lattice-gauge APIs to general topological vector spaces:

- `LocallyConvex.Nonarchimedean.IsNonarchimedeanLattice`,
  `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex`, permanence under ultrametric
  seminorms, continuous linear equivalences, submodules, products, and quotients, and the
  ultrametric seminorm characterization `isNonarchimedeanLocallyConvex_iff_exists_withSeminorms`.
- `LocallyConvex.Nonarchimedean.IsCompactoid`, finite-family deduplication
  `exists_finset_span_unitBall`, exact agreement with `TauCeti.IsCompactoidSet`
  (`isCompactoid_iff_isCompactoidSet`), closure rules, proper-field total-boundedness equivalence
  (`isCompactoid_iff_totallyBounded`, `isCompactoid_subtype_iff`), and relative compactoids
  (`IsCompactoidRel`, `isCompactoidRel_iff_isCompactoid_latticeGauge`).
- `ContinuousLinearMap.IsCompactMap`, exact agreement with `HasCompactoidImage`
  (`isCompactMap_iff_hasCompactoidImage`), two-sided operator-ideal closure, proper-field
  `IsCompactMap.codRestrict`, and finite-dimensional `IsCompactMap.of_finite_codomain`.

## Main declarations

- `LocallyConvex.Nonarchimedean.IsNonarchimedeanLattice`,
  `LocallyConvex.Nonarchimedean.IsNonarchimedeanLocallyConvex`,
  `LocallyConvex.Nonarchimedean.isNonarchimedeanLocallyConvex_iff_exists_withSeminorms`
- `LocallyConvex.Nonarchimedean.exists_finset_span_unitBall`,
  `LocallyConvex.Nonarchimedean.IsCompactoid`,
  `LocallyConvex.Nonarchimedean.isCompactoid_iff_isCompactoidSet`,
  `LocallyConvex.Nonarchimedean.isCompactoid_iff_totallyBounded`,
  `LocallyConvex.Nonarchimedean.isCompactoid_of_isInducing`,
  `LocallyConvex.Nonarchimedean.isCompactoid_subtype_iff`,
  `LocallyConvex.Nonarchimedean.IsCompactoidRel`,
  `LocallyConvex.Nonarchimedean.isCompactoidRel_iff_isCompactoid_latticeGauge`
- `ContinuousLinearMap.IsCompactMap`,
  `ContinuousLinearMap.isCompactMap_iff_hasCompactoidImage`,
  `ContinuousLinearMap.IsCompactMap.codRestrict`,
  `ContinuousLinearMap.IsCompactMap.prodMap`,
  `ContinuousLinearMap.IsCompactMap.of_finite_codomain`
-/

@[expose] public section

universe u

open Filter Set Topology UniformSpace
open scoped Pointwise Uniformity NNReal

namespace LocallyConvex.Nonarchimedean

/-! ### Non-archimedean lattices and locally convex spaces -/

/-- A subset `L` of a `K`-vector space `E` is a *non-archimedean lattice* (an `𝒪_K`-submodule of
`E`) if it contains `0`, is closed under addition, and is stable under scalars of norm `≤ 1`. -/
def IsNonarchimedeanLattice (K : Type*) [NormedField K] {E : Type*} [AddCommGroup E] [Module K E]
    (L : Set E) : Prop :=
  (0 : E) ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) ∧
    ∀ a : K, ‖a‖ ≤ 1 → ∀ x ∈ L, a • x ∈ L

section Lattice

variable {K E F : Type*} [NormedField K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

theorem isNonarchimedeanLattice_def {L : Set E} :
    IsNonarchimedeanLattice K L =
      ((0 : E) ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) ∧
        ∀ a : K, ‖a‖ ≤ 1 → ∀ x ∈ L, a • x ∈ L) := rfl

theorem isNonarchimedeanLattice_iff {L : Set E} :
    IsNonarchimedeanLattice K L ↔
      (0 : E) ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, x + y ∈ L) ∧
        ∀ a : K, ‖a‖ ≤ 1 → ∀ x ∈ L, a • x ∈ L :=
  Iff.rfl

namespace IsNonarchimedeanLattice

theorem zero_mem {L : Set E} (hL : IsNonarchimedeanLattice K L) : (0 : E) ∈ L := hL.1

theorem add_mem {L : Set E} (hL : IsNonarchimedeanLattice K L) {x y : E}
    (hx : x ∈ L) (hy : y ∈ L) : x + y ∈ L := hL.2.1 x hx y hy

theorem smul_mem {L : Set E} (hL : IsNonarchimedeanLattice K L) {a : K} (ha : ‖a‖ ≤ 1)
    {x : E} (hx : x ∈ L) : a • x ∈ L := hL.2.2 a ha x hx

theorem neg_mem {L : Set E} (hL : IsNonarchimedeanLattice K L) {x : E} (hx : x ∈ L) :
    -x ∈ L := by
  simpa using hL.smul_mem (a := (-1 : K)) (by simp) hx

theorem sub_mem {L : Set E} (hL : IsNonarchimedeanLattice K L) {x y : E}
    (hx : x ∈ L) (hy : y ∈ L) : x - y ∈ L := by
  rw [sub_eq_add_neg]; exact hL.add_mem hx (hL.neg_mem hy)

theorem balanced {L : Set E} (hL : IsNonarchimedeanLattice K L) : Balanced K L :=
  fun _ ha _ ⟨_, hx, h⟩ ↦ h ▸ hL.smul_mem ha hx

theorem add_subset {L : Set E} (hL : IsNonarchimedeanLattice K L) : L + L ⊆ L := by
  rintro _ ⟨x, hx, y, hy, rfl⟩; exact hL.add_mem hx hy

theorem inter {L₁ L₂ : Set E} (h₁ : IsNonarchimedeanLattice K L₁)
    (h₂ : IsNonarchimedeanLattice K L₂) : IsNonarchimedeanLattice K (L₁ ∩ L₂) :=
  ⟨⟨h₁.zero_mem, h₂.zero_mem⟩,
    fun _ hx _ hy ↦ ⟨h₁.add_mem hx.1 hy.1, h₂.add_mem hx.2 hy.2⟩,
    fun _ ha _ hx ↦ ⟨h₁.smul_mem ha hx.1, h₂.smul_mem ha hx.2⟩⟩

theorem preimage {L : Set F} (hL : IsNonarchimedeanLattice K L) (f : E →ₗ[K] F) :
    IsNonarchimedeanLattice K (f ⁻¹' L) :=
  ⟨by simpa using hL.zero_mem, fun _ hx _ hy ↦ by simpa using hL.add_mem hx hy,
    fun _ ha _ hx ↦ by simpa using hL.smul_mem ha hx⟩

theorem image {L : Set E} (hL : IsNonarchimedeanLattice K L) (f : E →ₗ[K] F) :
    IsNonarchimedeanLattice K (f '' L) :=
  ⟨⟨0, hL.zero_mem, map_zero f⟩,
    by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
       exact ⟨x + y, hL.add_mem hx hy, map_add f x y⟩,
    by rintro a ha _ ⟨x, hx, rfl⟩; exact ⟨a • x, hL.smul_mem ha hx, map_smul f a x⟩⟩

theorem smul {L : Set E} (hL : IsNonarchimedeanLattice K L) (c : K) :
    IsNonarchimedeanLattice K (c • L) := by
  have heq : c • L = (c • (LinearMap.id : E →ₗ[K] E)) '' L := by ext x; simp
  rw [heq]; exact hL.image _

theorem prod {L₁ : Set E} {L₂ : Set F} (h₁ : IsNonarchimedeanLattice K L₁)
    (h₂ : IsNonarchimedeanLattice K L₂) : IsNonarchimedeanLattice K (L₁ ×ˢ L₂) :=
  ⟨⟨h₁.zero_mem, h₂.zero_mem⟩,
    fun _ hx _ hy ↦ ⟨h₁.add_mem hx.1 hy.1, h₂.add_mem hx.2 hy.2⟩,
    fun _ ha _ hx ↦ ⟨h₁.smul_mem ha hx.1, h₂.smul_mem ha hx.2⟩⟩

end IsNonarchimedeanLattice

@[simp]
theorem isNonarchimedeanLattice_univ : IsNonarchimedeanLattice K (Set.univ : Set E) :=
  ⟨trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

theorem isNonarchimedeanLattice_pi {ι : Type*} {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, Module K (G i)]
    {s : Set ι} {L : ∀ i, Set (G i)} (hL : ∀ i ∈ s, IsNonarchimedeanLattice K (L i)) :
    IsNonarchimedeanLattice K (s.pi L) :=
  ⟨fun i hi ↦ (hL i hi).zero_mem,
    fun _ hx _ hy i hi ↦ (hL i hi).add_mem (hx i hi) (hy i hi),
    fun _ ha _ hx i hi ↦ (hL i hi).smul_mem ha (hx i hi)⟩

/-- Open balls around `0` for an ultrametric seminorm are non-archimedean lattices. -/
theorem isNonarchimedeanLattice_seminorm_ball {p : Seminorm K E} (hp : IsNonarchimedean p)
    {r : ℝ} (hr : 0 < r) : IsNonarchimedeanLattice K (p.ball 0 r) := by
  refine ⟨by simp [hr], fun x hx y hy ↦ ?_, fun a ha x hx ↦ ?_⟩
  · rw [Seminorm.mem_ball_zero] at hx hy ⊢; exact (hp x y).trans_lt (max_lt hx hy)
  · rw [Seminorm.mem_ball_zero] at hx ⊢; rw [map_smul_eq_mul]
    exact (mul_le_of_le_one_left (apply_nonneg p x) ha).trans_lt hx

/-- Open balls around `0` in an ultrametric seminormed space are non-archimedean lattices. -/
theorem isNonarchimedeanLattice_ball {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    [NormedSpace K G] {r : ℝ} (hr : 0 < r) :
    IsNonarchimedeanLattice K (Metric.ball (0 : G) r) := by
  refine ⟨Metric.mem_ball_self hr, fun x hx y hy ↦ ?_, fun a ha x hx ↦ ?_⟩
  · rw [mem_ball_zero_iff] at hx hy ⊢
    exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  · rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_smul_le a x).trans_lt <| (mul_le_of_le_one_left (norm_nonneg x) ha).trans_lt hx

/-- Finite-dimensional coordinate spaces `Fin d → K` over an ultrametric normed field are
ultrametric. -/
theorem isUltrametricDist_pi_fin [IsUltrametricDist K] (d : ℕ) :
    IsUltrametricDist (Fin d → K) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ ?_
  rw [Pi.norm_def, Pi.norm_def, Pi.norm_def]; norm_cast; refine Finset.sup_le fun i _ ↦ ?_
  have h1 : ‖x i + y i‖₊ ≤ max ‖x i‖₊ ‖y i‖₊ := by
    exact_mod_cast IsUltrametricDist.norm_add_le_max (x i) (y i)
  exact h1.trans (max_le_max (Finset.le_sup (f := fun j ↦ ‖x j‖₊) (Finset.mem_univ i))
    (Finset.le_sup (f := fun j ↦ ‖y j‖₊) (Finset.mem_univ i)))

end Lattice

/-- A topological `K`-vector space `E` is *non-archimedean locally convex* if the open
non-archimedean lattices form a basis of neighborhoods of `0`. -/
def IsNonarchimedeanLocallyConvex (K E : Type*) [NormedField K] [AddCommGroup E] [Module K E]
    [TopologicalSpace E] : Prop :=
  (𝓝 (0 : E)).HasBasis (fun L ↦ IsOpen L ∧ IsNonarchimedeanLattice K L) id

section LocallyConvexProps

variable {K E F : Type*} [NormedField K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

theorem isNonarchimedeanLocallyConvex_def :
    IsNonarchimedeanLocallyConvex K E =
      (𝓝 (0 : E)).HasBasis (fun L ↦ IsOpen L ∧ IsNonarchimedeanLattice K L) id := rfl

@[simp, grind =]
theorem isNonarchimedeanLocallyConvex_iff :
    IsNonarchimedeanLocallyConvex K E ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ L : Set E,
        IsOpen L ∧ IsNonarchimedeanLattice K L ∧ L ⊆ U := by
  rw [IsNonarchimedeanLocallyConvex, hasBasis_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U ↦ ⟨fun hU ↦ ?_, fun ⟨_, ⟨hLo, hLl⟩, hLU⟩ ↦
    Filter.mem_of_superset (hLo.mem_nhds hLl.zero_mem) hLU⟩⟩
  · obtain ⟨L, ⟨hLo, hLl⟩, hLU⟩ := (h U).1 hU; exact ⟨L, hLo, hLl, hLU⟩
  · obtain ⟨L, hLo, hLl, hLU⟩ := h U hU; exact ⟨L, ⟨hLo, hLl⟩, hLU⟩

namespace IsNonarchimedeanLocallyConvex

/-- Every ultrametric seminormed `K`-space is non-archimedean locally convex. -/
theorem of_ultrametric {G : Type*} [SeminormedAddCommGroup G] [IsUltrametricDist G]
    [NormedSpace K G] : IsNonarchimedeanLocallyConvex K G := by
  rw [isNonarchimedeanLocallyConvex_iff]
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨Metric.ball 0 r, Metric.isOpen_ball, isNonarchimedeanLattice_ball hr, hrU⟩

/-- Non-archimedean local convexity is preserved by topological linear equivalences. -/
theorem of_continuousLinearEquiv (hE : IsNonarchimedeanLocallyConvex K E) (e : E ≃L[K] F) :
    IsNonarchimedeanLocallyConvex K F := by
  rw [isNonarchimedeanLocallyConvex_iff] at hE ⊢
  intro U hU
  obtain ⟨L, hLo, hLl, hLU⟩ := hE _ (e.continuous.tendsto' 0 0 (map_zero e) hU)
  exact ⟨e.symm ⁻¹' L, hLo.preimage e.symm.continuous, hLl.preimage e.symm.toLinearMap,
    fun y hy ↦ by simpa using hLU hy⟩

/-- Every submodule of a non-archimedean locally convex space is non-archimedean locally convex. -/
theorem submodule (hE : IsNonarchimedeanLocallyConvex K E) (M : Submodule K E) :
    IsNonarchimedeanLocallyConvex K M := by
  rw [isNonarchimedeanLocallyConvex_iff] at hE ⊢
  intro U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨L, hLo, hLl, hLV⟩ := hE V hV
  exact ⟨M.subtype ⁻¹' L, hLo.preimage continuous_subtype_val, hLl.preimage M.subtype,
    (Set.preimage_mono hLV).trans hVU⟩

/-- The binary product of non-archimedean locally convex spaces is non-archimedean locally
convex. -/
theorem prod (hE : IsNonarchimedeanLocallyConvex K E) (hF : IsNonarchimedeanLocallyConvex K F) :
    IsNonarchimedeanLocallyConvex K (E × F) := by
  rw [isNonarchimedeanLocallyConvex_iff] at hE hF ⊢
  intro U hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨V, hV, W, hW, hVW⟩ := hU
  obtain ⟨L₁, hL₁o, hL₁l, hL₁V⟩ := hE V hV
  obtain ⟨L₂, hL₂o, hL₂l, hL₂W⟩ := hF W hW
  exact ⟨L₁ ×ˢ L₂, hL₁o.prod hL₂o, hL₁l.prod hL₂l,
    (Set.prod_mono hL₁V hL₂W).trans hVW⟩

/-- Any product of non-archimedean locally convex spaces is non-archimedean locally convex. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module K (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsNonarchimedeanLocallyConvex K (G i)) :
    IsNonarchimedeanLocallyConvex K (∀ i, G i) := by
  classical
  rw [isNonarchimedeanLocallyConvex_iff]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨s, hs, t, ht, hst⟩ := hU
  choose L hLo hLl hLt using fun i ↦ (isNonarchimedeanLocallyConvex_iff.1 (hG i)) (t i) (ht i)
  exact ⟨s.pi L, isOpen_set_pi hs fun i _ ↦ hLo i, isNonarchimedeanLattice_pi fun i _ ↦ hLl i,
    (Set.pi_mono fun i _ ↦ hLt i).trans hst⟩

/-- The quotient of a non-archimedean locally convex topological additive group by any submodule is
non-archimedean locally convex. -/
theorem quotient [IsTopologicalAddGroup E] (hE : IsNonarchimedeanLocallyConvex K E)
    (M : Submodule K E) : IsNonarchimedeanLocallyConvex K (E ⧸ M) := by
  rw [isNonarchimedeanLocallyConvex_iff] at hE ⊢
  intro U hU
  obtain ⟨L, hLo, hLl, hLU⟩ :=
    hE _ ((continuous_quot_mk (r := (Submodule.quotientRel M).r)).tendsto (0 : E) hU)
  refine ⟨M.mkQ '' L, M.isOpenMap_mkQ L hLo, hLl.image M.mkQ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hLU hx

/-- Any topology generated by a family of ultrametric seminorms is non-archimedean locally
convex. -/
theorem of_withSeminorms {ι : Type*} {p : SeminormFamily K E ι}
    (hp : WithSeminorms p) (hna : ∀ i, IsNonarchimedean (p i)) :
    IsNonarchimedeanLocallyConvex K E := by
  rw [isNonarchimedeanLocallyConvex_iff]
  intro U hU
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := hp.hasBasis_zero_ball.mem_iff.1 hU
  refine ⟨⋂ i ∈ s, (p i).ball 0 r, isOpen_biInter_finset fun i _ ↦ ?_, ?_, ?_⟩
  · have heq : (p i).ball 0 r = p i ⁻¹' Set.Iio r := by ext x; simp
    rw [heq]; exact isOpen_Iio.preimage (hp.continuous_seminorm i)
  · refine ⟨by simp [hr], fun x hx y hy ↦ ?_, fun a ha x hx ↦ ?_⟩
    · simp only [Set.mem_iInter] at hx hy ⊢
      exact fun i hi ↦ (isNonarchimedeanLattice_seminorm_ball (hna i) hr).add_mem (hx i hi)
        (hy i hi)
    · simp only [Set.mem_iInter] at hx ⊢
      exact fun i hi ↦ (isNonarchimedeanLattice_seminorm_ball (hna i) hr).smul_mem ha (hx i hi)
  · rwa [← Seminorm.ball_finset_sup_eq_iInter (p : ι → Seminorm K E) s 0 hr]

end IsNonarchimedeanLocallyConvex

end LocallyConvexProps

/-- Over a nontrivially normed field, a topological `K`-vector space is non-archimedean locally
convex if and only if its topology is generated by a family of ultrametric seminorms (constructed
via `TauCeti.latticeGaugeSeminorm`). -/
theorem isNonarchimedeanLocallyConvex_iff_exists_withSeminorms {K : Type*} {E : Type u}
    [NontriviallyNormedField K] [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul K E] :
    IsNonarchimedeanLocallyConvex K E ↔
      ∃ (ι : Type u) (p : SeminormFamily K E ι),
        WithSeminorms p ∧ ∀ i, IsNonarchimedean (p i) := by
  refine ⟨fun hE ↦ ?_, fun ⟨_, _, hp, hna⟩ ↦ .of_withSeminorms hp hna⟩
  let ι : Type u := {L : Set E // IsOpen L ∧ IsNonarchimedeanLattice K L}
  let p : SeminormFamily K E ι := fun L ↦
    TauCeti.latticeGaugeSeminorm K L.2.2.balanced L.2.2.add_subset
      (absorbent_nhds_zero (L.2.1.mem_nhds L.2.2.zero_mem))
  refine ⟨ι, p, ?_, fun L ↦ by
    rw [TauCeti.coe_latticeGaugeSeminorm]
    exact TauCeti.isNonarchimedean_latticeGauge L.2.2.balanced L.2.2.add_subset
      (absorbent_nhds_zero (L.2.1.mem_nhds L.2.2.zero_mem))⟩
  rw [p.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun L ↦ Filter.tendsto_iff_comap.1 ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨c, hc₀, hcε⟩ := NormedField.exists_norm_lt K hε
    have hc : c ≠ 0 := norm_pos_iff.1 hc₀
    filter_upwards [(set_smul_mem_nhds_zero_iff hc).2 (L.2.1.mem_nhds L.2.2.zero_mem)] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg (p L) x),
      TauCeti.coe_latticeGaugeSeminorm]
    exact (TauCeti.latticeGauge_le_norm hc hx).trans_lt hcε
  · intro U hU
    obtain ⟨L, hLo, hLl, hLU⟩ := isNonarchimedeanLocallyConvex_iff.1 hE U hU
    refine Filter.mem_iInf_of_mem ⟨L, hLo, hLl⟩ <| Filter.mem_comap.2
      ⟨Set.Iio 1, Iio_mem_nhds one_pos, fun x hx ↦ hLU ?_⟩
    change (p ⟨L, hLo, hLl⟩) x < 1 at hx; rw [TauCeti.coe_latticeGaugeSeminorm] at hx
    exact TauCeti.mem_of_latticeGauge_lt_one hLl.balanced
      (absorbent_nhds_zero (hLo.mem_nhds hLl.zero_mem)) hx

/-! ### Compactoid subsets in general topological vector spaces -/

/-- Purely algebraic deduplication: over any normed field `K`, any finite family `v : Fin n → E`
can be replaced by a `Finset E` whose unit-ball combinations contain those of `v`. -/
theorem exists_finset_span_unitBall {K E : Type*} [NormedField K] [AddCommGroup E]
    [Module K E] {n : ℕ} (v : Fin n → E) :
    ∃ F : Finset E, ∀ a : Fin n → K, (∀ i, ‖a i‖ ≤ 1) →
      ∃ c : E → K, (∀ w ∈ F, ‖c w‖ ≤ 1) ∧
        ∑ w ∈ F, c w • w = ∑ i, a i • v i := by
  classical
  by_cases htriv : ∀ x : K, ‖x‖ ≤ 1
  · refine ⟨Finset.univ.image v, fun a _ ↦
      ⟨fun w ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ v i = w), a i,
        fun _ _ ↦ htriv _, ?_⟩⟩
    calc ∑ w ∈ Finset.univ.image v,
          (∑ i ∈ Finset.univ.filter (fun i ↦ v i = w), a i) • w
        = ∑ w ∈ Finset.univ.image v,
            ∑ i ∈ Finset.univ.filter (fun i ↦ v i = w), a i • v i :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
      _ = ∑ i : Fin n, a i • v i :=
          Finset.sum_fiberwise_of_maps_to
            (fun i _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ i)) _
  · push Not at htriv
    obtain ⟨π, hπ⟩ := htriv
    have hπ₀ : π ≠ 0 := by rintro rfl; norm_num at hπ
    induction n with
    | zero => exact ⟨∅, fun _ _ ↦ ⟨fun _ ↦ 0, by simp, by simp⟩⟩
    | succ n ih =>
      obtain ⟨F, hF⟩ := ih (v ∘ Fin.castSucc)
      by_cases hw : v (Fin.last n) = 0
      · refine ⟨F, fun a ha ↦ ?_⟩
        obtain ⟨c, hc, hsum⟩ := hF (a ∘ Fin.castSucc) (fun i ↦ ha i.castSucc)
        exact ⟨c, hc, by rw [Fin.sum_univ_castSucc, hw, smul_zero, add_zero]; exact hsum⟩
      · have hinj : Function.Injective (fun k : ℕ ↦ π ^ k • v (Fin.last n)) :=
          fun j k hjk ↦ by
            have hpow : π ^ j = π ^ k := smul_left_injective K hw hjk
            have hnorm : ‖π‖ ^ j = ‖π‖ ^ k := by
              simpa only [norm_pow] using congrArg norm hpow
            exact (StrictMono.injective (pow_right_strictMono₀ hπ)) hnorm
        obtain ⟨_, ⟨k, rfl⟩, hkF⟩ :=
          ((Set.infinite_range_of_injective hinj).sdiff F.finite_toSet).nonempty
        set w' : E := π ^ k • v (Fin.last n)
        have hw'F : w' ∉ F := hkF
        refine ⟨insert w' F, fun a ha ↦ ?_⟩
        obtain ⟨c, hc, hsum⟩ := hF (a ∘ Fin.castSucc) (fun i ↦ ha i.castSucc)
        refine ⟨Function.update c w' (a (Fin.last n) * (π ^ k)⁻¹), fun u hu ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.1 hu with rfl | huF
          · simp only [Function.update_self, norm_mul, norm_inv, norm_pow]
            have hinv : (‖π‖ ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hπ.le)
            calc ‖a (Fin.last n)‖ * (‖π‖ ^ k)⁻¹ ≤ 1 * 1 :=
                  mul_le_mul (ha (Fin.last n)) hinv (inv_nonneg.2 (by positivity)) zero_le_one
              _ = 1 := one_mul 1
          · rw [Function.update_of_ne (by rintro rfl; exact hw'F huF)]; exact hc u huF
        · rw [Finset.sum_insert hw'F, Function.update_self]
          have hrest : ∑ u ∈ F, Function.update c w' (a (Fin.last n) * (π ^ k)⁻¹) u • u =
              ∑ u ∈ F, c u • u :=
            Finset.sum_congr rfl fun u hu ↦ by
              rw [Function.update_of_ne (by rintro rfl; exact hw'F hu)]
          rw [hrest, hsum, Fin.sum_univ_castSucc, add_comm]
          congr 1
          simp only [w', smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπ₀), mul_one]

/-- A subset `S` of a topological `K`-vector space `E` is *compactoid* if for every `U ∈ 𝓝 0`,
there exists `F : Finset E` such that every `x ∈ S` writes as `x = u + ∑ v ∈ F, c v • v`
with `u ∈ U` and `‖c v‖ ≤ 1` for all `v ∈ F`. -/
def IsCompactoid (K : Type*) [NormedField K] {E : Type*} [AddCommGroup E] [Module K E]
    [TopologicalSpace E] (S : Set E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ F : Finset E, ∀ x ∈ S,
    ∃ u ∈ U, ∃ c : E → K, (∀ v ∈ F, ‖c v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, c v • v

section CompactoidProps

variable {K E F : Type*} [NormedField K]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]

theorem isCompactoid_def {S : Set E} :
    IsCompactoid K S =
      (∀ U ∈ 𝓝 (0 : E), ∃ F : Finset E, ∀ x ∈ S,
        ∃ u ∈ U, ∃ c : E → K,
          (∀ v ∈ F, ‖c v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, c v • v) := rfl

theorem isCompactoid_iff {S : Set E} :
    IsCompactoid K S ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ F : Finset E, ∀ x ∈ S,
        ∃ u ∈ U, ∃ c : E → K,
          (∀ v ∈ F, ‖c v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, c v • v := Iff.rfl

/-- Equivalent indexed-family formulation of `IsCompactoid`. -/
theorem isCompactoid_iff_fin {S : Set E} :
    IsCompactoid K S ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ (n : ℕ) (v : Fin n → E), ∀ x ∈ S,
        ∃ a : Fin n → K, (∀ i, ‖a i‖ ≤ 1) ∧ x - ∑ i, a i • v i ∈ U := by
  refine ⟨fun hS U hU ↦ ?_, fun hS U hU ↦ ?_⟩
  · obtain ⟨F, hF⟩ := hS U hU
    refine ⟨F.card, fun k ↦ (F.equivFin.symm k : E), fun x hx ↦ ?_⟩
    obtain ⟨u, hu, c, hc, hxeq⟩ := hF x hx
    refine ⟨fun k ↦ c (F.equivFin.symm k), fun k ↦ hc _ (F.equivFin.symm k).2, ?_⟩
    have hsum : ∑ k : Fin F.card, c (F.equivFin.symm k) • (F.equivFin.symm k : E) =
        ∑ v ∈ F, c v • v := by
      rw [Equiv.sum_comp F.equivFin.symm (fun v : F ↦ c v • (v : E)),
        Finset.sum_coe_sort F (fun v ↦ c v • v)]
    rw [hsum, hxeq, add_sub_cancel_right]; exact hu
  · obtain ⟨n, v, hv⟩ := hS U hU
    obtain ⟨F, hF⟩ := exists_finset_span_unitBall (K := K) v
    refine ⟨F, fun x hx ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := hv x hx
    obtain ⟨c, hc, hsum⟩ := hF a ha
    exact ⟨x - ∑ i, a i • v i, hxa, c, hc, by rw [hsum, sub_add_cancel]⟩

/-- On any seminormed `K`-space, `IsCompactoid K S` coincides with
`TauCeti.IsCompactoidSet K S`. -/
theorem isCompactoid_iff_isCompactoidSet {G : Type*} [SeminormedAddCommGroup G] [NormedSpace K G]
    {S : Set G} : IsCompactoid K S ↔ TauCeti.IsCompactoidSet K S := by
  rw [isCompactoid_iff_fin, TauCeti.isCompactoidSet_iff_forall_mem_nhds]

namespace IsCompactoid

theorem mono {S T : Set E} (hT : IsCompactoid K T) (hST : S ⊆ T) : IsCompactoid K S :=
  fun U hU ↦ (hT U hU).imp fun _ hF x hx ↦ hF x (hST hx)

theorem union {S T : Set E} (hS : IsCompactoid K S) (hT : IsCompactoid K T) :
    IsCompactoid K (S ∪ T) := by
  classical
  intro U hU
  obtain ⟨F₁, hF₁⟩ := hS U hU; obtain ⟨F₂, hF₂⟩ := hT U hU
  refine ⟨F₁ ∪ F₂, fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · obtain ⟨u, hu, c, hc, rfl⟩ := hF₁ x hx
    refine ⟨u, hu, fun v ↦ if v ∈ F₁ then c v else 0, fun v _ ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hv
      · exact hc v hv
      · simp
    · congr 1; rw [← Finset.sum_subset Finset.subset_union_left]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      · intro v _ hv; simp [hv]
  · obtain ⟨u, hu, c, hc, rfl⟩ := hF₂ x hx
    refine ⟨u, hu, fun v ↦ if v ∈ F₂ then c v else 0, fun v _ ↦ ?_, ?_⟩
    · dsimp only; split_ifs with hv
      · exact hc v hv
      · simp
    · congr 1; rw [← Finset.sum_subset Finset.subset_union_right]
      · exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
      · intro v _ hv; simp [hv]

/-- The pointwise sum of two compactoid subsets of a topological additive group is compactoid. -/
theorem add [IsTopologicalAddGroup E] {S T : Set E} (hS : IsCompactoid K S)
    (hT : IsCompactoid K T) : IsCompactoid K (S + T) := by
  rw [isCompactoid_iff_fin] at hS hT ⊢
  intro U hU
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU
  obtain ⟨m, v, hv⟩ := hS V hV; obtain ⟨n, w, hw⟩ := hT V hV
  refine ⟨m + n, Fin.append v w, ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hv x hx; obtain ⟨b, hb, hyb⟩ := hw y hy
  refine ⟨Fin.append a b, fun i ↦ Fin.addCases (by simpa using ha) (by simpa using hb) i, ?_⟩
  rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  have heq : x + y - (∑ i, a i • v i + ∑ i, b i • w i) =
      (x - ∑ i, a i • v i) + (y - ∑ i, b i • w i) := by abel
  rw [heq]; exact hVV _ hxa _ hyb

/-- The image of a compactoid set under a continuous linear map is compactoid. -/
theorem image {S : Set E} (hS : IsCompactoid K S) (f : E →L[K] F) : IsCompactoid K (f '' S) := by
  rw [isCompactoid_iff_fin] at hS ⊢
  intro U hU
  obtain ⟨n, v, hv⟩ := hS _ (f.continuous.tendsto' 0 0 (map_zero f) hU)
  refine ⟨n, fun i ↦ f (v i), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hv x hx
  refine ⟨a, ha, ?_⟩
  have heq : f x - ∑ i, a i • f (v i) = f (x - ∑ i, a i • v i) := by
    simp [map_sub, map_sum, map_smul]
  rw [heq]; exact hxa

/-- A scalar multiple of a compactoid set is compactoid. -/
theorem smul [ContinuousConstSMul K E] {S : Set E} (hS : IsCompactoid K S) (c : K) :
    IsCompactoid K (c • S) := by
  rw [← Set.image_smul]; exact hS.image (c • ContinuousLinearMap.id K E)

/-- The closure of a compactoid subset of a topological additive group is compactoid. -/
theorem closure [IsTopologicalAddGroup E] {S : Set E} (hS : IsCompactoid K S) :
    IsCompactoid K (closure S) := by
  intro U hU
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU
  have hW : V ∩ (-V) ∈ 𝓝 (0 : E) := Filter.inter_mem hV (neg_mem_nhds_zero E hV)
  obtain ⟨F, hF⟩ := hS _ hW
  refine ⟨F, fun x hx ↦ ?_⟩
  have hnhds : (fun z ↦ z - x) ⁻¹' (V ∩ (-V)) ∈ 𝓝 x :=
    (continuous_sub_right x).continuousAt.preimage_mem_nhds (by rw [sub_self]; exact hW)
  obtain ⟨y, hyx, hyS⟩ := mem_closure_iff_nhds.1 hx _ hnhds
  obtain ⟨u, hu, c, hc, hy_eq⟩ := hF y hyS
  refine ⟨(x - y) + u, hVV _ ?_ _ hu.1, c, hc, by rw [hy_eq]; abel⟩
  have : -(y - x) ∈ V := by simpa using hyx.2
  simpa [neg_sub] using this

end IsCompactoid

@[simp]
theorem isCompactoid_empty : IsCompactoid K (∅ : Set E) :=
  fun _ _ ↦ ⟨∅, fun _ h ↦ h.elim⟩

@[simp]
theorem isCompactoid_closure_iff [IsTopologicalAddGroup E] {S : Set E} :
    IsCompactoid K (closure S) ↔ IsCompactoid K S :=
  ⟨fun h ↦ h.mono subset_closure, IsCompactoid.closure⟩

/-- Every finite subset is compactoid. -/
theorem _root_.Set.Finite.isCompactoid {S : Set E} (hS : S.Finite) : IsCompactoid K S := by
  classical
  intro U hU
  refine ⟨hS.toFinset, fun x hx ↦
    ⟨0, mem_of_mem_nhds hU, Pi.single x 1, fun v _ ↦ ?_, ?_⟩⟩
  · rcases eq_or_ne v x with rfl | hne <;> simp [*]
  · rw [Finset.sum_eq_single_of_mem x (hS.mem_toFinset.2 hx) (fun v _ hne ↦ by simp [hne])]; simp

/-- Every totally bounded subset of a uniform `K`-vector space is compactoid. -/
theorem _root_.TotallyBounded.isCompactoid {G : Type*} [AddCommGroup G] [Module K G]
    [UniformSpace G] [IsUniformAddGroup G] {S : Set G} (hS : TotallyBounded S) :
    IsCompactoid K S := by
  classical
  intro U hU
  have hU' : {p : G × G | p.2 - p.1 ∈ -U} ∈ 𝓤 G := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.2 ⟨-U, neg_mem_nhds_zero G hU, fun _ h ↦ h⟩
  obtain ⟨t, ht, hcov⟩ := hS _ hU'
  refine ⟨ht.toFinset, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  have hmem : x - y ∈ U := by
    have : -(y - x) ∈ U := by simpa using hxy
    simpa [neg_sub] using this
  refine ⟨x - y, hmem, Pi.single y 1, fun v _ ↦ ?_, ?_⟩
  · rcases eq_or_ne v y with rfl | hne <;> simp [*]
  · rw [Finset.sum_eq_single_of_mem y (ht.mem_toFinset.2 hy) (fun v _ hne ↦ by simp [hne])]; simp

/-- Over a proper normed field (such as `ℚ_[p]`), every compactoid subset of a uniform `K`-vector
space is totally bounded. -/
theorem IsCompactoid.totallyBounded [ProperSpace K] {G : Type*} [AddCommGroup G] [Module K G]
    [UniformSpace G] [IsUniformAddGroup G] [ContinuousSMul K G] {S : Set G}
    (hS : IsCompactoid K S) : TotallyBounded S := by
  intro d hd
  rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hd
  obtain ⟨U, hU, hUd⟩ := hd
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hU
  obtain ⟨F, hF⟩ := hS (-V) (neg_mem_nhds_zero G hV)
  let φ : (F → K) → G := fun c ↦ ∑ v : F, c v • (v : G)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun v _ ↦ (continuous_apply v).smul continuous_const
  have hcpt : IsCompact (φ '' Set.univ.pi (fun _ : F ↦ Metric.closedBall (0 : K) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).image hφ_cont
  have hV' : {p : G × G | p.2 - p.1 ∈ V} ∈ 𝓤 G := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.mem_comap.2 ⟨V, hV, fun _ h ↦ h⟩
  obtain ⟨t, ht, hcov⟩ := hcpt.totallyBounded _ hV'
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  obtain ⟨u, hu, c, hc, rfl⟩ := hF x hx
  have hmem : ∑ v ∈ F, c v • v ∈
      φ '' Set.univ.pi (fun _ : F ↦ Metric.closedBall (0 : K) 1) :=
    ⟨fun v : F ↦ c v, fun v _ ↦ mem_closedBall_zero_iff.2 (hc v v.2),
      Finset.sum_coe_sort F fun v ↦ c v • v⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 (hcov hmem)
  refine Set.mem_iUnion₂.2 ⟨y, hy, hUd ?_⟩
  change y - (u + ∑ v ∈ F, c v • v) ∈ U
  have heq : y - (u + ∑ v ∈ F, c v • v) = (y - ∑ v ∈ F, c v • v) + (-u) := by abel
  rw [heq]; exact hVV _ hzy _ (by simpa using hu)

/-- Over a proper normed field, a subset of a uniform `K`-vector space is compactoid if and only if
it is totally bounded. -/
theorem isCompactoid_iff_totallyBounded [ProperSpace K] {G : Type*} [AddCommGroup G] [Module K G]
    [UniformSpace G] [IsUniformAddGroup G] [ContinuousSMul K G] {S : Set G} :
    IsCompactoid K S ↔ TotallyBounded S :=
  ⟨IsCompactoid.totallyBounded, TotallyBounded.isCompactoid⟩

/-- Over a proper normed field, compactoidness descends along any topologically inducing continuous
linear map between topological `K`-vector spaces. -/
theorem isCompactoid_of_isInducing [ProperSpace K] [IsTopologicalAddGroup E] [ContinuousSMul K E]
    [IsTopologicalAddGroup F] [ContinuousSMul K F]
    {f : E →L[K] F} (hf : Topology.IsInducing f) {S : Set E}
    (hS : IsCompactoid K (f '' S)) : IsCompactoid K S := by
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have huf : IsUniformInducing f := by
    rw [isUniformInducing_iff_uniformSpace]; ext s
    change s ∈ Filter.comap (Prod.map f f) (𝓤 F) ↔ s ∈ 𝓤 E
    rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap]
    have hcomp : (fun p : F × F ↦ p.2 - p.1) ∘ Prod.map f f =
        f ∘ (fun p : E × E ↦ p.2 - p.1) := by ext ⟨x, y⟩; simp [map_sub]
    rw [hcomp, ← Filter.comap_comap]
    have hnhds : Filter.comap f (𝓝 (0 : F)) = 𝓝 (0 : E) := by
      simpa [map_zero] using (hf.nhds_eq_comap (0 : E)).symm
    rw [hnhds]
  rw [isCompactoid_iff_totallyBounded] at hS ⊢
  exact (totallyBounded_image_iff huf).1 hS

/-- **Subspace corestriction**: over a proper normed field, a subset of a submodule `F₀` is
compactoid in `F₀` if and only if its image in `F` is compactoid. -/
theorem isCompactoid_subtype_iff [ProperSpace K] [IsTopologicalAddGroup F] [ContinuousSMul K F]
    (F₀ : Submodule K F) {S : Set F₀} :
    IsCompactoid K S ↔ IsCompactoid K ((Subtype.val : F₀ → F) '' S) :=
  ⟨fun h ↦ h.image F₀.subtypeL,
    isCompactoid_of_isInducing (f := F₀.subtypeL) Topology.IsInducing.subtypeVal⟩

end CompactoidProps

/-! ### Relative compactoids -/

/-- A subset `L₂` of `E` is *compactoid relative to `L₁`* if for every nonzero scalar `c : K`,
there exists `F : Finset E` such that every `x ∈ L₂` writes as `x = u + ∑ v ∈ F, a v • v` with
`u ∈ c • L₁` and `‖a v‖ ≤ 1` for all `v ∈ F`. -/
def IsCompactoidRel (K : Type*) [NormedField K] {E : Type*} [AddCommGroup E] [Module K E]
    (L₂ L₁ : Set E) : Prop :=
  ∀ c : K, c ≠ 0 → ∃ F : Finset E, ∀ x ∈ L₂,
    ∃ u ∈ c • L₁, ∃ a : E → K,
      (∀ v ∈ F, ‖a v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, a v • v

theorem isCompactoidRel_def {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    {L₂ L₁ : Set E} :
    IsCompactoidRel K L₂ L₁ =
      (∀ c : K, c ≠ 0 → ∃ F : Finset E, ∀ x ∈ L₂,
        ∃ u ∈ c • L₁, ∃ a : E → K,
          (∀ v ∈ F, ‖a v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, a v • v) := rfl

@[simp, grind =]
theorem isCompactoidRel_iff {K E : Type*} [NormedField K] [AddCommGroup E] [Module K E]
    {L₂ L₁ : Set E} :
    IsCompactoidRel K L₂ L₁ ↔
      ∀ c : K, c ≠ 0 → ∃ F : Finset E, ∀ x ∈ L₂,
        ∃ u ∈ c • L₁, ∃ a : E → K,
          (∀ v ∈ F, ‖a v‖ ≤ 1) ∧ x = u + ∑ v ∈ F, a v • v := Iff.rfl

/-- **Exact bridge to the `L₁`-seminorm topology**: for an absorbent lattice `L₁` over a
nontrivially normed field, `IsCompactoidRel K L₂ L₁` holds if and only if `L₂` is compactoid in
the seminorm topology defined by `TauCeti.latticeGaugeSeminorm K L₁`. -/
theorem isCompactoidRel_iff_isCompactoid_latticeGauge {K E : Type*} [NontriviallyNormedField K]
    [AddCommGroup E] [Module K E] {L₁ L₂ : Set E} (hL₁ : IsNonarchimedeanLattice K L₁)
    (habs : Absorbent K L₁) :
    IsCompactoidRel K L₂ L₁ ↔
      let p := TauCeti.latticeGaugeSeminorm K hL₁.balanced hL₁.add_subset habs
      @IsCompactoid K _ E _ _
        p.toSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace L₂ := by
  let p := TauCeti.latticeGaugeSeminorm K hL₁.balanced hL₁.add_subset habs
  let _ : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  refine ⟨fun hrel ↦ isCompactoid_iff.2 fun U hU ↦ ?_, fun hcpt c hc ↦ ?_⟩
  · obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨c, hc₀, hcr⟩ := NormedField.exists_norm_lt K hr
    have hc : c ≠ 0 := norm_pos_iff.1 hc₀
    obtain ⟨F, hF⟩ := hrel c hc
    refine ⟨F, fun x hx ↦ ?_⟩; obtain ⟨u, hu, a, ha, rfl⟩ := hF x hx
    refine ⟨u, hrU ?_, a, ha, rfl⟩
    rw [mem_ball_zero_iff]; change p u < r; rw [TauCeti.coe_latticeGaugeSeminorm]
    exact (TauCeti.latticeGauge_le_norm hc hu).trans_lt hcr
  · obtain ⟨F, hF⟩ := isCompactoid_iff.1 hcpt _ (Metric.ball_mem_nhds 0 (norm_pos_iff.2 hc))
    refine ⟨F, fun x hx ↦ ?_⟩; obtain ⟨u, hu, a, ha, rfl⟩ := hF x hx
    rw [mem_ball_zero_iff] at hu; change p u < ‖c‖ at hu
    rw [TauCeti.coe_latticeGaugeSeminorm] at hu
    obtain ⟨d, _, hdu, hdc⟩ := (TauCeti.latticeGauge_lt_iff habs).1 hu
    exact ⟨u, hL₁.balanced.smul_mono hdc.le hdu, a, ha, rfl⟩

end LocallyConvex.Nonarchimedean

/-! ### Compact continuous linear maps -/

namespace ContinuousLinearMap

open LocallyConvex.Nonarchimedean

section Basic

variable {K D E F G : Type*} [NormedField K]
  [AddCommGroup D] [Module K D] [TopologicalSpace D]
  [AddCommGroup E] [Module K E] [TopologicalSpace E]
  [AddCommGroup F] [Module K F] [TopologicalSpace F]
  [AddCommGroup G] [Module K G] [TopologicalSpace G]

/-- A continuous linear map `f : E →L[K] F` between topological `K`-vector spaces is *compact* if
it maps some neighborhood of `0` in `E` to a compactoid subset of `F`. -/
def IsCompactMap (f : E →L[K] F) : Prop :=
  ∃ U ∈ 𝓝 (0 : E), IsCompactoid K (f '' U)

theorem isCompactMap_def {f : E →L[K] F} :
    f.IsCompactMap = (∃ U ∈ 𝓝 (0 : E), IsCompactoid K (f '' U)) := rfl

theorem isCompactMap_iff {f : E →L[K] F} :
    f.IsCompactMap ↔ ∃ U ∈ 𝓝 (0 : E), IsCompactoid K (f '' U) := Iff.rfl

@[simp]
theorem isCompactMap_zero : (0 : E →L[K] F).IsCompactMap :=
  ⟨Set.univ, Filter.univ_mem,
    (Set.finite_singleton (0 : F)).isCompactoid.mono (by rintro _ ⟨_, _, rfl⟩; rfl)⟩

theorem IsCompactMap.add [IsTopologicalAddGroup F] {f g : E →L[K] F}
    (hf : f.IsCompactMap) (hg : g.IsCompactMap) : (f + g).IsCompactMap := by
  obtain ⟨U, hU, hfU⟩ := hf; obtain ⟨V, hV, hgV⟩ := hg
  refine ⟨U ∩ V, Filter.inter_mem hU hV, (hfU.add hgV).mono ?_⟩
  rintro _ ⟨x, ⟨hxU, hxV⟩, rfl⟩
  exact Set.add_mem_add (Set.mem_image_of_mem f hxU) (Set.mem_image_of_mem g hxV)

theorem IsCompactMap.smul [ContinuousConstSMul K F] {f : E →L[K] F}
    (hf : f.IsCompactMap) (c : K) : (c • f).IsCompactMap := by
  obtain ⟨U, hU, hfU⟩ := hf
  refine ⟨U, hU, (hfU.smul c).mono ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact Set.smul_mem_smul_set (Set.mem_image_of_mem f hx)

theorem IsCompactMap.neg [IsTopologicalAddGroup F] [ContinuousConstSMul K F] {f : E →L[K] F}
    (hf : f.IsCompactMap) : (-f).IsCompactMap := by simpa using hf.smul (-1 : K)

@[simp]
theorem isCompactMap_neg_iff [IsTopologicalAddGroup F] [ContinuousConstSMul K F] {f : E →L[K] F} :
    (-f).IsCompactMap ↔ f.IsCompactMap :=
  ⟨fun h ↦ by simpa using h.neg, IsCompactMap.neg⟩

theorem IsCompactMap.sub [IsTopologicalAddGroup F] [ContinuousConstSMul K F] {f g : E →L[K] F}
    (hf : f.IsCompactMap) (hg : g.IsCompactMap) : (f - g).IsCompactMap := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsCompactMap.comp_left {f : E →L[K] F} (hf : f.IsCompactMap) (g : F →L[K] G) :
    (g.comp f).IsCompactMap := by
  obtain ⟨U, hU, hfU⟩ := hf
  exact ⟨U, hU, by rw [coe_comp, Set.image_comp]; exact hfU.image g⟩

theorem IsCompactMap.comp_right {f : E →L[K] F} (hf : f.IsCompactMap) (h : D →L[K] E) :
    (f.comp h).IsCompactMap := by
  obtain ⟨U, hU, hfU⟩ := hf
  refine ⟨h ⁻¹' U, h.continuous.tendsto' 0 0 (map_zero h) hU, ?_⟩
  rw [coe_comp, Set.image_comp]; exact hfU.mono (Set.image_mono (Set.image_preimage_subset _ _))

/-- Over a proper normed field, corestricting a compact map to any submodule containing its range
yields a compact map. -/
theorem IsCompactMap.codRestrict [ProperSpace K] [IsTopologicalAddGroup F] [ContinuousSMul K F]
    {f : E →L[K] F} (hf : f.IsCompactMap) (F₀ : Submodule K F) (hF₀ : ∀ x, f x ∈ F₀) :
    (f.codRestrict F₀ hF₀).IsCompactMap := by
  obtain ⟨U, hU, hfU⟩ := hf
  refine ⟨U, hU, (isCompactoid_subtype_iff F₀).2 ?_⟩
  have heq : (Subtype.val : F₀ → F) '' (f.codRestrict F₀ hF₀ '' U) = f '' U := by
    rw [← Set.image_comp]; rfl
  rwa [heq]

/-- The product of two compact continuous linear maps is compact. -/
theorem IsCompactMap.prodMap [IsTopologicalAddGroup F] [IsTopologicalAddGroup G]
    {f₁ : D →L[K] F} {f₂ : E →L[K] G}
    (hf₁ : f₁.IsCompactMap) (hf₂ : f₂.IsCompactMap) :
    (f₁.prodMap f₂).IsCompactMap := by
  have heq : f₁.prodMap f₂ =
      (ContinuousLinearMap.inl K F G).comp (f₁.comp (ContinuousLinearMap.fst K D E)) +
      (ContinuousLinearMap.inr K F G).comp (f₂.comp (ContinuousLinearMap.snd K D E)) := by
    ext x <;> simp
  rw [heq]; exact ((hf₁.comp_right _).comp_left _).add ((hf₂.comp_right _).comp_left _)

end Basic

/-- Between seminormed spaces over a nontrivially normed field,
`f.IsCompactMap` is equivalent to `f.HasCompactoidImage`. -/
theorem isCompactMap_iff_hasCompactoidImage {K E F : Type*} [NontriviallyNormedField K]
    [SeminormedAddCommGroup E] [NormedSpace K E] [SeminormedAddCommGroup F] [NormedSpace K F]
    {f : E →L[K] F} : f.IsCompactMap ↔ f.HasCompactoidImage := by
  rw [hasCompactoidImage_iff]
  refine ⟨fun ⟨U, hU, hfU⟩ ↦ ?_, fun hf ↦
    ⟨Metric.closedBall 0 1, Metric.closedBall_mem_nhds 0 one_pos,
      isCompactoid_iff_isCompactoidSet.2 hf⟩⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨c, hc₀, hcr⟩ := NormedField.exists_norm_lt K hr
  have hc : c ≠ 0 := norm_pos_iff.1 hc₀
  have hsub : c • Metric.closedBall (0 : E) 1 ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩; refine hrU ?_
    rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hx
    exact (norm_smul_le c x).trans_lt <| (mul_le_of_le_one_right (norm_nonneg c) hx).trans_lt hcr
  have hcpt : IsCompactoid K (c • (f '' Metric.closedBall (0 : E) 1)) := by
    refine hfU.mono ?_; rw [← image_smul_set f c]; exact Set.image_mono hsub
  have hunit : IsCompactoid K (f '' Metric.closedBall (0 : E) 1) := by
    have := hcpt.smul c⁻¹; rwa [inv_smul_smul₀ hc] at this
  exact isCompactoid_iff_isCompactoidSet.1 hunit

/-- Every continuous linear map into a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field is compact. -/
theorem IsCompactMap.of_finite_codomain {K E F : Type*} [NontriviallyNormedField K]
    [CompleteSpace K] [AddCommGroup E] [Module K E] [TopologicalSpace E]
    [AddCommGroup F] [Module K F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul K F] [T2Space F] [Module.Finite K F] (f : E →L[K] F) :
    f.IsCompactMap := by
  let e : F ≃L[K] (Fin (Module.finrank K F) → K) :=
    (Module.finBasis K F).equivFun.toContinuousLinearEquiv
  let B : Set (Fin (Module.finrank K F) → K) := Metric.closedBall 0 1
  have hB_cpt : IsCompactoid K B := by
    rw [isCompactoid_iff_fin]; intro U hU
    refine ⟨Module.finrank K F, fun i ↦ Pi.single i (1 : K), fun y hy ↦
      ⟨y, fun i ↦ (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 hy), ?_⟩⟩
    have hsum : ∑ i : Fin (Module.finrank K F), y i • Pi.single i (1 : K) = y := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, sub_self]; exact mem_of_mem_nhds hU
  have hV_nhds : e ⁻¹' B ∈ 𝓝 (0 : F) :=
    e.continuous.tendsto' 0 0 (map_zero e) (Metric.closedBall_mem_nhds 0 one_pos)
  refine ⟨f ⁻¹' (e ⁻¹' B), f.continuous.tendsto' 0 0 (map_zero f) hV_nhds,
    (hB_cpt.image e.symm.toContinuousLinearMap).mono ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact ⟨e (f x), hx, e.symm_apply_apply (f x)⟩

end ContinuousLinearMap
