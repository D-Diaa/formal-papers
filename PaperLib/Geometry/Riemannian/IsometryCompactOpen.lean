module

public import PaperLib.Topology.Homeomorph.CompactOpen
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Topology.Algebra.Group.Connected

/-!
# Bilateral Compact-Open Topology on Riemannian Isometry Groups

This module equips the space of Riemannian isometries `TauCeti.RiemannianIsometry I J M N` and
the full Riemannian isometry group `TauCeti.Isom I M` of a not-necessarily-compact Riemannian
manifold `(I, M)` with the bilateral compact-open topology induced from
`Homeomorph.bilateralCompactOpen` on `M ≃ₜ N` (`PaperLib.Topology.Homeomorph.CompactOpen`).

Unlike the weak Whitney diffeomorphism topology in
`TauCeti.Geometry.Manifold.Riemannian.Isometry.Topology` (which assumes `[CompactSpace M]`), the
bilateral compact-open topology makes `TauCeti.Isom I M` a Hausdorff topological group with
continuous evaluation action on every locally compact Hausdorff Riemannian manifold `(I, M)`,
including non-compact homogeneous manifolds and Lie groups.

We define `Manifold.isometryIdentityComponent I M` as the identity connected component
`Subgroup.connectedComponentOfOne (TauCeti.Isom I M)` under this topology, and prove that for any
preconnected locally compact Hausdorff group `G` acting isometrically on itself by left
translations with finite isotropy subgroup at `1`, the left-translation homomorphism
`L : G →* TauCeti.Isom I G` is both an open and a closed topological embedding whose range equals
`Manifold.isometryIdentityComponent I G`.

## Main declarations

* `Manifold.isometryToHomeomorph`, `Manifold.isEmbedding_isometryToHomeomorph`,
  `Manifold.continuous_isometryCompactOpen_iff`: forgetful topological embedding
  `RiemannianIsometry I J M N → (M ≃ₜ N)`.
* `Manifold.isometryToHomeomorphHom`, `Manifold.isometryToHomeomorphHom_injective`: injective group
  homomorphism `TauCeti.Isom I M →* (M ≃ₜ M)`.
* `Manifold.isometryCompactOpenTopology`, `Manifold.t2Space_isometryCompactOpen`,
  `Manifold.continuousEval_isometryCompactOpen`: bilateral compact-open `TopologicalSpace`,
  Hausdorffness, and joint evaluation continuity on `TauCeti.RiemannianIsometry I J M N`.
* `Manifold.isTopologicalGroup_isomCompactOpen`, `Manifold.continuousSMul_isomCompactOpen`:
  topological group structure and continuous action of `TauCeti.Isom I M` when
  `[LocallyCompactPair M M]`.
* `Manifold.isometryIdentityComponent`, `Manifold.one_mem_isometryIdentityComponent_euclideanSpace`:
  the connected component of the identity in `TauCeti.Isom I M`.
* `Manifold.isEmbedding_mulLeftIsom`, `Manifold.isClopen_range_mulLeftIsom`,
  `Manifold.range_eq_isometryIdentityComponent_of_finite_stabilizer`,
  `Manifold.exists_isClosed_subgroup_orbit_eq_of_le_isometryIdentityComponent`: for a preconnected
  locally compact Hausdorff group `G` with left-invariant metric and finite stabilizer at `1`, left
  translations form a clopen subgroup equal to `Manifold.isometryIdentityComponent I G`.
-/

public section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold

section BilateralTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- Forgetful map sending a Riemannian isometry to its underlying homeomorphism `M ≃ₜ N`. -/
def isometryToHomeomorph (Φ : TauCeti.RiemannianIsometry I J M N) : M ≃ₜ N :=
  Φ.toDiffeomorph.toHomeomorph

theorem isometryToHomeomorph_def (Φ : TauCeti.RiemannianIsometry I J M N) :
    isometryToHomeomorph Φ = Φ.toDiffeomorph.toHomeomorph := by
  rfl

@[simp]
theorem isometryToHomeomorph_apply (Φ : TauCeti.RiemannianIsometry I J M N) (x : M) :
    isometryToHomeomorph Φ x = Φ x := by
  rfl

@[simp]
theorem isometryToHomeomorph_symm_apply (Φ : TauCeti.RiemannianIsometry I J M N) (y : N) :
    (isometryToHomeomorph Φ).symm y = Φ.symm y := by
  rw [isometryToHomeomorph_def, ← Diffeomorph.symm_toHomeomorph,
    ← TauCeti.RiemannianIsometry.symm_toDiffeomorph]
  rfl

/-- `isometryToHomeomorph` is injective since a Riemannian isometry is determined by its
underlying map. -/
theorem isometryToHomeomorph_injective :
    Injective (isometryToHomeomorph (I := I) (J := J) (M := M) (N := N)) := by
  intro Φ Ψ h
  ext x
  exact DFunLike.congr_fun h x

/-- The bilateral compact-open topology on `TauCeti.RiemannianIsometry I J M N`, induced from
`Homeomorph.bilateralCompactOpen` on `M ≃ₜ N`. -/
@[instance_reducible]
def isometryCompactOpenTopology : TopologicalSpace (TauCeti.RiemannianIsometry I J M N) :=
  TopologicalSpace.induced isometryToHomeomorph Homeomorph.bilateralCompactOpen

scoped[Manifold.IsometryCompactOpen] attribute [instance]
  Manifold.isometryCompactOpenTopology

open scoped Manifold.IsometryCompactOpen

/-- `isometryToHomeomorph` is a topological embedding for the bilateral compact-open topology. -/
theorem isEmbedding_isometryToHomeomorph :
    IsEmbedding (isometryToHomeomorph (I := I) (J := J) (M := M) (N := N)) :=
  isometryToHomeomorph_injective.isEmbedding_induced

/-- Continuity into `TauCeti.RiemannianIsometry I J M N` is equivalent to continuity into `M ≃ₜ N`
equipped with the bilateral compact-open topology. -/
theorem continuous_isometryCompactOpen_iff {X : Type*} [TopologicalSpace X]
    {f : X → TauCeti.RiemannianIsometry I J M N} :
    Continuous f ↔ Continuous (fun x ↦ isometryToHomeomorph (f x)) :=
  isEmbedding_isometryToHomeomorph.continuous_iff

/-- Hausdorffness of `M` and `N` passes to `TauCeti.RiemannianIsometry I J M N`. -/
theorem t2Space_isometryCompactOpen [T2Space M] [T2Space N] :
    T2Space (TauCeti.RiemannianIsometry I J M N) :=
  isEmbedding_isometryToHomeomorph.t2Space

scoped[Manifold.IsometryCompactOpen] attribute [instance]
  Manifold.t2Space_isometryCompactOpen

/-- When `(M, N)` is a locally compact pair, joint evaluation `(Φ, x) ↦ Φ x` is continuous. -/
theorem continuousEval_isometryCompactOpen [LocallyCompactPair M N] :
    ContinuousEval (TauCeti.RiemannianIsometry I J M N) M N :=
  ContinuousEval.of_continuous_forget isEmbedding_isometryToHomeomorph.continuous

scoped[Manifold.IsometryCompactOpen] attribute [instance]
  Manifold.continuousEval_isometryCompactOpen

end BilateralTopology

section IsometryGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

open scoped Manifold.IsometryCompactOpen

variable (I M) in
/-- Injective group homomorphism forgetting the metric and smooth structure from `TauCeti.Isom I M`
to the homeomorphism group `M ≃ₜ M`. -/
def isometryToHomeomorphHom : TauCeti.Isom I M →* (M ≃ₜ M) :=
  Diffeomorph.toHomeomorphHom.comp TauCeti.RiemannianIsometry.toDiff

@[simp]
theorem isometryToHomeomorphHom_apply (Φ : TauCeti.Isom I M) :
    isometryToHomeomorphHom I M Φ = isometryToHomeomorph Φ := by
  rw [isometryToHomeomorphHom, MonoidHom.comp_apply, Diffeomorph.toHomeomorphHom_apply,
    TauCeti.RiemannianIsometry.toDiff_apply, isometryToHomeomorph_def]

/-- `isometryToHomeomorphHom` is injective. -/
theorem isometryToHomeomorphHom_injective :
    Injective (isometryToHomeomorphHom I M) := by
  intro Φ Ψ h
  apply isometryToHomeomorph_injective
  simpa using h

/-- On any Riemannian manifold satisfying `[LocallyCompactPair M M]`, `TauCeti.Isom I M` is a
topological group under the bilateral compact-open topology. -/
theorem isTopologicalGroup_isomCompactOpen [LocallyCompactPair M M] :
    IsTopologicalGroup (TauCeti.Isom I M) := by
  apply Topology.IsInducing.isTopologicalGroup (isometryToHomeomorphHom I M)
  have hfun : (isometryToHomeomorphHom I M : TauCeti.Isom I M → (M ≃ₜ M)) =
      isometryToHomeomorph := funext isometryToHomeomorphHom_apply
  rw [hfun]
  exact (isEmbedding_isometryToHomeomorph (I := I) (J := I) (M := M) (N := M)).isInducing

scoped[Manifold.IsometryCompactOpen] attribute [instance]
  Manifold.isTopologicalGroup_isomCompactOpen

/-- The action of `TauCeti.Isom I M` on `M` is jointly continuous when
`[LocallyCompactPair M M]`. -/
theorem continuousSMul_isomCompactOpen [LocallyCompactPair M M] :
    ContinuousSMul (TauCeti.Isom I M) M :=
  ⟨continuous_eval⟩

scoped[Manifold.IsometryCompactOpen] attribute [instance]
  Manifold.continuousSMul_isomCompactOpen

variable (I M) in
/-- The connected component of the identity $\mathrm{Iso}_o(M)$ of the Riemannian isometry group
`TauCeti.Isom I M` equipped with the bilateral compact-open topology. -/
def isometryIdentityComponent [LocallyCompactPair M M] : Subgroup (TauCeti.Isom I M) :=
  Subgroup.connectedComponentOfOne (TauCeti.Isom I M)

theorem isometryIdentityComponent_def [LocallyCompactPair M M] :
    isometryIdentityComponent I M = Subgroup.connectedComponentOfOne (TauCeti.Isom I M) := by
  rfl

@[simp]
theorem mem_isometryIdentityComponent_iff [LocallyCompactPair M M] {Φ : TauCeti.Isom I M} :
    Φ ∈ isometryIdentityComponent I M ↔ Φ ∈ connectedComponent (1 : TauCeti.Isom I M) := by
  rw [isometryIdentityComponent_def, Subgroup.mem_connectedComponentOfOne_iff]

end IsometryGroup

section LieGroupFiniteIsotropy

open scoped Manifold.IsometryCompactOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [IsTopologicalGroup G]
  [LocallyCompactPair G G]
  [RiemannianBundle (fun x : G ↦ TangentSpace I x)]

/-- A left-translation homomorphism `L : G →* TauCeti.Isom I G` satisfying `L g x = g * x` is a
topological embedding into the bilateral compact-open topology, with continuous left inverse
`Φ ↦ Φ • 1`. -/
theorem isEmbedding_mulLeftIsom (L : G →* TauCeti.Isom I G)
    (hL : ∀ g x : G, L g x = g * x) :
    IsEmbedding L := by
  have hcont : Continuous L := by
    rw [continuous_isometryCompactOpen_iff]
    have heq : (fun g : G ↦ isometryToHomeomorph (L g)) =
        (MulAction.toHomeomorphContinuousMonoidHom G G : G → (G ≃ₜ G)) := by
      ext g x
      rw [isometryToHomeomorph_apply, MulAction.toHomeomorphContinuousMonoidHom_apply,
        Homeomorph.smul_apply, smul_eq_mul, hL]
    rw [heq]
    exact (MulAction.toHomeomorphContinuousMonoidHom G G).continuous
  have hleft : LeftInverse (fun Φ : TauCeti.Isom I G ↦ Φ • (1 : G)) L := fun g ↦ by
    change L g • (1 : G) = g
    rw [TauCeti.RiemannianIsometry.smul_def, hL, mul_one]
  exact hleft.isEmbedding (continuous_id.smul continuous_const) hcont

variable [T2Space G]

/-- If the stabilizer of `1 : G` in `TauCeti.Isom I G` is finite, then the range of a
left-translation homomorphism `L : G →* TauCeti.Isom I G` is both open and closed. -/
theorem isClopen_range_mulLeftIsom (L : G →* TauCeti.Isom I G)
    (hL : ∀ g x : G, L g x = g * x)
    (hfin : (MulAction.stabilizer (TauCeti.Isom I G) (1 : G) : Set (TauCeti.Isom I G)).Finite) :
    IsClopen (L.range : Set (TauCeti.Isom I G)) := by
  have hcontL : Continuous L := (isEmbedding_mulLeftIsom L hL).continuous
  let S := MulAction.stabilizer (TauCeti.Isom I G) (1 : G)
  have _ : Finite S := hfin.to_subtype
  have _ : DiscreteTopology S := Finite.instDiscreteTopology
  have hmemS : ∀ Φ : TauCeti.Isom I G, (L (Φ • (1 : G)))⁻¹ * Φ ∈ S := by
    intro Φ
    rw [MulAction.mem_stabilizer_iff, TauCeti.RiemannianIsometry.smul_def,
      ← map_inv, TauCeti.RiemannianIsometry.mul_apply, hL, TauCeti.RiemannianIsometry.smul_def,
      inv_mul_cancel]
  let ret : TauCeti.Isom I G → S := fun Φ ↦ ⟨(L (Φ • (1 : G)))⁻¹ * Φ, hmemS Φ⟩
  have hcont_ret : Continuous ret :=
    Continuous.subtype_mk
      (((hcontL.comp (continuous_id.smul continuous_const)).inv).mul continuous_id) hmemS
  have hpre : (L.range : Set (TauCeti.Isom I G)) = ret ⁻¹' {(1 : S)} := by
    ext Φ
    simp only [SetLike.mem_coe, MonoidHom.mem_range, mem_preimage, mem_singleton_iff,
      Subtype.ext_iff, Subgroup.coe_one, ret]
    constructor
    · rintro ⟨g, rfl⟩
      have hg1 : L g • (1 : G) = g := by
        rw [TauCeti.RiemannianIsometry.smul_def, hL, mul_one]
      rw [hg1, inv_mul_cancel]
    · intro h1
      exact ⟨Φ • (1 : G), inv_mul_eq_one.mp h1⟩
  rw [hpre]
  exact ⟨(isClosed_discrete {(1 : S)}).preimage hcont_ret,
    (isOpen_discrete {(1 : S)}).preimage hcont_ret⟩

/-- For a preconnected locally compact Hausdorff topological group `G` carrying a Riemannian
metric whose stabilizer at `1` in `TauCeti.Isom I G` is finite, a left-translation homomorphism
`L : G →* TauCeti.Isom I G` has range equal to `Manifold.isometryIdentityComponent I G`. -/
theorem range_eq_isometryIdentityComponent_of_finite_stabilizer [PreconnectedSpace G]
    (L : G →* TauCeti.Isom I G) (hL : ∀ g x : G, L g x = g * x)
    (hfin : (MulAction.stabilizer (TauCeti.Isom I G) (1 : G) : Set (TauCeti.Isom I G)).Finite) :
    L.range = isometryIdentityComponent I G := by
  rw [isometryIdentityComponent_def]
  refine MonoidHom.range_eq_connectedComponentOfOne (isEmbedding_mulLeftIsom L hL).continuous
    (isClopen_range_mulLeftIsom L hL hfin).2 ?_
  simp

/-- Under the hypotheses of `range_eq_isometryIdentityComponent_of_finite_stabilizer`, closed
subgroups `K` of `TauCeti.Isom I G` with `K ≤ isometryIdentityComponent I G` pull back via `L` to
closed subgroups of `G` with identical orbits. -/
theorem exists_isClosed_subgroup_orbit_eq_of_le_isometryIdentityComponent [PreconnectedSpace G]
    (L : G →* TauCeti.Isom I G) (hL : ∀ g x : G, L g x = g * x)
    (hfin : (MulAction.stabilizer (TauCeti.Isom I G) (1 : G) : Set (TauCeti.Isom I G)).Finite)
    {K : Subgroup (TauCeti.Isom I G)} (hK_le : K ≤ isometryIdentityComponent I G)
    (hK_closed : IsClosed (K : Set (TauCeti.Isom I G))) (p₀ : G) :
    IsClosed ((K.comap L : Subgroup G) : Set G) ∧
      MulAction.orbit K p₀ = {q : G | ∃ g ∈ K.comap L, g * p₀ = q} := by
  have hemb := isEmbedding_mulLeftIsom L hL
  have hrange := range_eq_isometryIdentityComponent_of_finite_stabilizer L hL hfin
  refine ⟨hK_closed.preimage hemb.continuous, ?_⟩
  ext q
  simp only [MulAction.mem_orbit_iff, Subgroup.mem_comap, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨Φ, hΦK⟩, rfl⟩
    have hΦrange : Φ ∈ L.range := by
      rw [hrange]
      exact hK_le hΦK
    obtain ⟨g, rfl⟩ := hΦrange
    exact ⟨g, hΦK, (hL g p₀).symm⟩
  · rintro ⟨g, hgK, rfl⟩
    refine ⟨⟨L g, hgK⟩, ?_⟩
    exact hL g p₀

/-- Non-vacuity sanity check: Euclidean `n`-space is locally compact and Hausdorff, so its
Riemannian isometry group carries the bilateral compact-open topological group structure and
identity component subgroup. -/
theorem one_mem_isometryIdentityComponent_euclideanSpace (n : ℕ) :
    (1 : TauCeti.Isom 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) ∈
      isometryIdentityComponent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (isometryIdentityComponent 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).one_mem

end LieGroupFiniteIsotropy

end Manifold

end
