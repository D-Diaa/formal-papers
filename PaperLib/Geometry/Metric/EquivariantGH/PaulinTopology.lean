/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Paulin's Equivariant Gromov–Hausdorff Topology

This module develops Paulin's equivariant Gromov–Hausdorff topology on bundled isometric left
actions of a group $\Gamma$ on metric spaces, together with equivariant isometry and homothety
equivalence relations and their quotient topologies.

## Main declarations

* `PaperLib.Metric.IsometricAction`, `PaperLib.Metric.instMetricSpaceCarrier`,
  `PaperLib.Metric.IsometricAction.act`, `PaperLib.Metric.IsometricAction.ofAction`,
  `PaperLib.Metric.IsometricAction.trivial`: bundled isometric left $\Gamma$-actions on metric
  spaces and basic constructors.
* `PaperLib.Metric.IsEquivApprox`, `PaperLib.Metric.IsEquivApprox.dist_lt`,
  `PaperLib.Metric.IsEquivApprox.mono_eps`, `PaperLib.Metric.IsEquivApprox.anti_finset`,
  `PaperLib.Metric.IsEquivApprox.diag`, `PaperLib.Metric.IsEquivApprox.symm`,
  `PaperLib.Metric.IsEquivApprox.restrict`, `PaperLib.Metric.IsEquivApprox.comp`:
  Paulin's closed $P$-equivariant $\varepsilon$-approximations between subsets.
* `PaperLib.Metric.equivGHNbhd`, `PaperLib.Metric.paulinTopology`,
  `PaperLib.Metric.instTopologicalSpaceIsometricAction`,
  `PaperLib.Metric.isOpen_paulinTopology_iff`, `PaperLib.Metric.isOpen_equivGHNbhd`,
  `PaperLib.Metric.equivGHNbhd_mem_nhds`, `PaperLib.Metric.mem_nhds_paulinTopology_iff`:
  Paulin neighborhoods $V(P, K, \varepsilon)$ and the equivariant Gromov–Hausdorff topology on
  `PaperLib.Metric.IsometricAction Γ`.
* `PaperLib.Metric.IsEquivIsometric`, `PaperLib.Metric.equivIsometricSetoid`,
  `PaperLib.Metric.IsEquivIsometric.mem_equivGHNbhd_iff`,
  `PaperLib.Metric.IsEquivIsometric.nhds_eq`,
  `PaperLib.Metric.IsEquivHomothetic`, `PaperLib.Metric.equivHomotheticSetoid`,
  `PaperLib.Metric.EquivGHQuotient`, `PaperLib.Metric.ProjEquivGHQuotient`,
  `PaperLib.Metric.EquivGHQuotient.toProj`:
  equivariant isometry and homothety setoids, neighborhood invariance, and topological quotients.
* `PaperLib.Metric.realTranslationAction`, `PaperLib.Metric.tendsto_realTranslationAction_zero`,
  `PaperLib.Metric.not_isEquivHomothetic_trivial_realTranslation`,
  `PaperLib.Metric.not_isEquivIsometric_trivial_realTranslation`,
  `PaperLib.Metric.isEquivHomothetic_realTranslation_scale`,
  `PaperLib.Metric.isEquivHomothetic_realTranslation_one_two`,
  `PaperLib.Metric.not_isEquivIsometric_realTranslation_one_two`: concrete witnesses for
  convergence to the trivial action and separation of trivial, isometric, and homothetic actions
  of $\mathbb{Z}$.
-/

public section

universe u v

open Set
open scoped Topology

namespace PaperLib.Metric

/-! ### Bundled Isometric Group Actions -/

/-- A metric space equipped with an isometric left action of a group `Γ`, bundled as a group
homomorphism into the self-isometry group `Carrier ≃ᵢ Carrier`. -/
structure IsometricAction (Γ : Type u) [Group Γ] where
  /-- The underlying metric space carrier. -/
  Carrier : Type v
  /-- The metric space structure on `Carrier`. -/
  instMetricSpace : MetricSpace Carrier
  /-- The group homomorphism realizing the isometric left action of `Γ` on `Carrier`. -/
  hom : Γ →* (Carrier ≃ᵢ Carrier)

/-- Canonical `MetricSpace` instance on the carrier of a bundled `IsometricAction`. -/
instance instMetricSpaceCarrier {Γ : Type u} [Group Γ] (A : IsometricAction.{u, v} Γ) :
    MetricSpace A.Carrier :=
  A.instMetricSpace

section BasicAction

variable {Γ : Type u} [Group Γ]

/-- Apply the group element `γ : Γ` to a point `x : A.Carrier` via the isometric action `A`. -/
def IsometricAction.act (A : IsometricAction.{u, v} Γ) (γ : Γ) (x : A.Carrier) : A.Carrier :=
  A.hom γ x

/-- Definitional equality for `PaperLib.Metric.IsometricAction.act`. -/
theorem IsometricAction.act_def (A : IsometricAction.{u, v} Γ) :
    A.act = fun γ x ↦ A.hom γ x := by
  rfl

@[simp]
theorem IsometricAction.act_apply (A : IsometricAction.{u, v} Γ) (γ : Γ) (x : A.Carrier) :
    A.act γ x = A.hom γ x := by
  rfl

/-- The identity element of `Γ` acts trivially on `A.Carrier`. -/
theorem IsometricAction.act_one (A : IsometricAction.{u, v} Γ) (x : A.Carrier) :
    A.act 1 x = x := by
  simp

/-- Multiplication in `Γ` corresponds to composition of actions on `A.Carrier`. -/
theorem IsometricAction.act_mul (A : IsometricAction.{u, v} Γ) (γ₁ γ₂ : Γ) (x : A.Carrier) :
    A.act (γ₁ * γ₂) x = A.act γ₁ (A.act γ₂ x) := by
  simp [IsometryEquiv.mul_apply]

/-- Every element of `Γ` acts by an isometry on `A.Carrier`. -/
theorem IsometricAction.dist_act (A : IsometricAction.{u, v} Γ) (γ : Γ) (x y : A.Carrier) :
    dist (A.act γ x) (A.act γ y) = dist x y := by
  exact (A.hom γ).dist_eq x y

end BasicAction

section BasicActionConstructors

/-- Construct a bundled `IsometricAction` from a `MulAction` satisfying `IsIsometricSMul`. -/
@[expose]
def IsometricAction.ofAction (Γ : Type u) [Group Γ] (X : Type v) [MetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] : IsometricAction.{u, v} Γ where
  Carrier := X
  instMetricSpace := inferInstance
  hom :=
    { toFun := fun γ ↦
        { toEquiv := MulAction.toPerm γ
          isometry_toFun := isometry_smul X γ }
      map_one' := by
        ext x
        exact one_smul Γ x
      map_mul' := fun γ₁ γ₂ ↦ by
        ext x
        exact mul_smul γ₁ γ₂ x }

/-- Definitional equality for the carrier of `PaperLib.Metric.IsometricAction.ofAction`. -/
theorem IsometricAction.ofAction_carrier (Γ : Type u) [Group Γ] (X : Type v) [MetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] :
    (IsometricAction.ofAction Γ X).Carrier = X :=
  rfl

@[simp]
theorem IsometricAction.ofAction_hom_apply {Γ : Type u} [Group Γ] (X : Type v) [MetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (γ : Γ) (x : X) :
    (IsometricAction.ofAction Γ X).hom γ x = γ • x :=
  rfl

/-- Evaluating `IsometricAction.act` on `IsometricAction.ofAction` recovers scalar multiplication.
-/
theorem IsometricAction.ofAction_act {Γ : Type u} [Group Γ] (X : Type v) [MetricSpace X]
    [MulAction Γ X] [IsIsometricSMul Γ X] (γ : Γ) (x : X) :
    (IsometricAction.ofAction Γ X).act γ x = γ • x := by
  rfl

/-- The trivial isometric action of `Γ` on the one-point metric space `PUnit`. -/
@[expose]
def IsometricAction.trivial (Γ : Type u) [Group Γ] : IsometricAction.{u, v} Γ where
  Carrier := PUnit.{v + 1}
  instMetricSpace := inferInstance
  hom := 1

/-- Definitional equality for the carrier of `PaperLib.Metric.IsometricAction.trivial`. -/
theorem IsometricAction.trivial_carrier (Γ : Type u) [Group Γ] :
    (IsometricAction.trivial.{u, v} Γ).Carrier = PUnit.{v + 1} :=
  rfl

@[simp]
theorem IsometricAction.trivial_hom (Γ : Type u) [Group Γ] (γ : Γ) :
    (IsometricAction.trivial.{u, v} Γ).hom γ = 1 :=
  rfl

/-- The trivial action fixes every point of `PUnit`. -/
theorem IsometricAction.trivial_act (Γ : Type u) [Group Γ] (γ : Γ) (x : PUnit.{v + 1}) :
    (IsometricAction.trivial.{u, v} Γ).act γ x = x := by
  rfl

end BasicActionConstructors

/-! ### Paulin's $P$-Equivariant $\varepsilon$-Approximations -/

section EquivApprox

variable {Γ : Type u} [Group Γ]

/-- A closed relation `R ⊆ K ×ˢ K'` is a `P`-equivariant `ε`-approximation between subsets
`K ⊆ A.Carrier` and `K' ⊆ B.Carrier` if it projects surjectively onto `K` and `K'` and distorts
distances under all pairs `γ, η ∈ insert 1 (P : Set Γ)` strictly less than `ε`:
`|dist (A.hom γ p.1) (A.hom η q.1) - dist (B.hom γ p.2) (B.hom η q.2)| < ε`. -/
def IsEquivApprox {A B : IsometricAction.{u, v} Γ} (P : Finset Γ) (K : Set A.Carrier)
    (K' : Set B.Carrier) (ε : ℝ) (R : Set (A.Carrier × B.Carrier)) : Prop :=
  IsClosed R ∧
    R ⊆ K ×ˢ K' ∧
    (∀ x ∈ K, ∃ x' ∈ K', (x, x') ∈ R) ∧
    (∀ x' ∈ K', ∃ x ∈ K, (x, x') ∈ R) ∧
    ∀ γ ∈ insert (1 : Γ) (P : Set Γ), ∀ η ∈ insert (1 : Γ) (P : Set Γ),
      ∀ p ∈ R, ∀ q ∈ R,
        |dist (A.hom γ p.1) (A.hom η q.1) - dist (B.hom γ p.2) (B.hom η q.2)| < ε

/-- Characterization of `PaperLib.Metric.IsEquivApprox`. -/
theorem isEquivApprox_iff {A B : IsometricAction.{u, v} Γ} {P : Finset Γ} {K : Set A.Carrier}
    {K' : Set B.Carrier} {ε : ℝ} {R : Set (A.Carrier × B.Carrier)} :
    IsEquivApprox P K K' ε R ↔
      IsClosed R ∧
        R ⊆ K ×ˢ K' ∧
        (∀ x ∈ K, ∃ x' ∈ K', (x, x') ∈ R) ∧
        (∀ x' ∈ K', ∃ x ∈ K, (x, x') ∈ R) ∧
        ∀ γ ∈ insert (1 : Γ) (P : Set Γ), ∀ η ∈ insert (1 : Γ) (P : Set Γ),
          ∀ p ∈ R, ∀ q ∈ R,
            |dist (A.hom γ p.1) (A.hom η q.1) - dist (B.hom γ p.2) (B.hom η q.2)| < ε := by
  rfl

/-- Evaluating a `P`-equivariant `ε`-approximation at `γ = 1, η = 1` bounds pairwise metric
distortion strictly below `ε`. -/
theorem IsEquivApprox.dist_lt {A B : IsometricAction.{u, v} Γ} {P : Finset Γ} {K : Set A.Carrier}
    {K' : Set B.Carrier} {ε : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (h : IsEquivApprox P K K' ε R) {p q : A.Carrier × B.Carrier} (hp : p ∈ R) (hq : q ∈ R) :
    |dist p.1 q.1 - dist p.2 q.2| < ε := by
  simpa using h.2.2.2.2 1 (Set.mem_insert 1 _) 1 (Set.mem_insert 1 _) p hp q hq

/-- Increasing the distortion tolerance preserves `IsEquivApprox`. -/
theorem IsEquivApprox.mono_eps {A B : IsometricAction.{u, v} Γ} {P : Finset Γ} {K : Set A.Carrier}
    {K' : Set B.Carrier} {ε₁ ε₂ : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (h : IsEquivApprox P K K' ε₁ R) (hε : ε₁ ≤ ε₂) :
    IsEquivApprox P K K' ε₂ R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun γ hγ η hη p hp q hq ↦ lt_of_lt_of_le (h.2.2.2.2 γ hγ η hη p hp q hq) hε⟩

/-- Shrinking the finite subset `P` of `Γ` preserves `IsEquivApprox`. -/
theorem IsEquivApprox.anti_finset {A B : IsometricAction.{u, v} Γ} {P₁ P₂ : Finset Γ}
    {K : Set A.Carrier} {K' : Set B.Carrier} {ε : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (h : IsEquivApprox P₂ K K' ε R) (hP : P₁ ⊆ P₂) :
    IsEquivApprox P₁ K K' ε R :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun γ hγ η hη ↦
    h.2.2.2.2 γ (Set.insert_subset_insert (Finset.coe_subset.mpr hP) hγ)
      η (Set.insert_subset_insert (Finset.coe_subset.mpr hP) hη)⟩

/-- On a compact subset `K ⊆ A.Carrier`, the diagonal relation `{(x, x) | x ∈ K}` is a
`P`-equivariant `ε`-approximation from `A` to `A` for every `P : Finset Γ` and `ε > 0`. -/
theorem IsEquivApprox.diag {A : IsometricAction.{u, v} Γ} (P : Finset Γ) {K : Set A.Carrier}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    IsEquivApprox P K K ε ((fun x ↦ (x, x)) '' K) := by
  refine ⟨(hK.image (continuous_id.prodMk continuous_id)).isClosed, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx, hx⟩
  · intro x hx
    exact ⟨x, hx, x, hx, rfl⟩
  · intro x hx
    exact ⟨x, hx, x, hx, rfl⟩
  · rintro γ _ η _ _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
    simpa using hε

/-- Reversing the pairs of a `P`-equivariant `ε`-approximation yields a `P`-equivariant
`ε`-approximation in the opposite direction. -/
theorem IsEquivApprox.symm {A B : IsometricAction.{u, v} Γ} {P : Finset Γ} {K : Set A.Carrier}
    {K' : Set B.Carrier} {ε : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (h : IsEquivApprox P K K' ε R) :
    IsEquivApprox P K' K ε (Prod.swap '' R) := by
  have himg : Prod.swap '' R = Prod.swap ⁻¹' R := by
    ext ⟨y, x⟩
    simp
  refine ⟨by rw [himg]; exact h.1.preimage continuous_swap, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨(h.2.1 hxy).2, (h.2.1 hxy).1⟩
  · intro y hy
    rcases h.2.2.2.1 y hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, (x, y), hxy, rfl⟩
  · intro x hx
    rcases h.2.2.1 x hx with ⟨y, hy, hxy⟩
    exact ⟨y, hy, (x, y), hxy, rfl⟩
  · rintro γ hγ η hη _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa [abs_sub_comm] using h.2.2.2.2 γ hγ η hη p hp q hq

/-- Restricting a `P₂`-equivariant `ε₂`-approximation on `K₂` to a compact subset `K₁ ⊆ K₂`
yields a compact image `K₁' ⊆ B.Carrier` and a `P₁`-equivariant `ε₁`-approximation whenever
`P₁ ⊆ P₂` and `ε₂ ≤ ε₁`. -/
theorem IsEquivApprox.restrict {A B : IsometricAction.{u, v} Γ} {P₁ P₂ : Finset Γ}
    {K₁ K₂ : Set A.Carrier} {K' : Set B.Carrier} {ε₁ ε₂ : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (h : IsEquivApprox P₂ K₂ K' ε₂ R) (hP : P₁ ⊆ P₂) (hKsub : K₁ ⊆ K₂) (hK₁ : IsCompact K₁)
    (hK' : IsCompact K') (hε : ε₂ ≤ ε₁) :
    ∃ K₁' : Set B.Carrier, IsCompact K₁' ∧
      IsEquivApprox P₁ K₁ K₁' ε₁ (R ∩ (K₁ ×ˢ K₁')) := by
  let S : Set (A.Carrier × B.Carrier) := R ∩ (K₁ ×ˢ univ)
  have hS_closed : IsClosed S := h.1.inter (hK₁.isClosed.prod isClosed_univ)
  have hS_sub : S ⊆ K₁ ×ˢ K' := by
    rintro p ⟨hpR, hpK₁, _⟩
    exact ⟨hpK₁, (h.2.1 hpR).2⟩
  have hS_compact : IsCompact S := (hK₁.prod hK').of_isClosed_subset hS_closed hS_sub
  let K₁' : Set B.Carrier := Prod.snd '' S
  have hK₁' : IsCompact K₁' := hS_compact.image continuous_snd
  refine ⟨K₁', hK₁', h.1.inter (hK₁.isClosed.prod hK₁'.isClosed), inter_subset_right, ?_, ?_, ?_⟩
  · intro x hx
    rcases h.2.2.1 x (hKsub hx) with ⟨x', _, hxx'⟩
    have hxS : (x, x') ∈ S := ⟨hxx', hx, trivial⟩
    have hx'K₁' : x' ∈ K₁' := ⟨(x, x'), hxS, rfl⟩
    exact ⟨x', hx'K₁', hxx', hx, hx'K₁'⟩
  · rintro x' ⟨p, ⟨hpR, hpK₁, _⟩, rfl⟩
    have hp2 : p.2 ∈ K₁' := ⟨p, ⟨hpR, hpK₁, trivial⟩, rfl⟩
    exact ⟨p.1, hpK₁, hpR, hpK₁, hp2⟩
  · intro γ hγ η hη p hp q hq
    have hγ' : γ ∈ insert (1 : Γ) (P₂ : Set Γ) :=
      Set.insert_subset_insert (Finset.coe_subset.mpr hP) hγ
    have hη' : η ∈ insert (1 : Γ) (P₂ : Set Γ) :=
      Set.insert_subset_insert (Finset.coe_subset.mpr hP) hη
    exact lt_of_lt_of_le (h.2.2.2.2 γ hγ' η hη' p hp.1 q hq.1) hε

/-- Relational composition of two `P`-equivariant approximations between compact subsets is a
`P`-equivariant approximation with summed distortion tolerance. -/
theorem IsEquivApprox.comp {A B C : IsometricAction.{u, v} Γ} {P : Finset Γ}
    {K : Set A.Carrier} {K' : Set B.Carrier} {K'' : Set C.Carrier} {ε₁ ε₂ : ℝ}
    {R₁ : Set (A.Carrier × B.Carrier)} {R₂ : Set (B.Carrier × C.Carrier)}
    (hK : IsCompact K) (hK' : IsCompact K') (hK'' : IsCompact K'')
    (h₁ : IsEquivApprox P K K' ε₁ R₁) (h₂ : IsEquivApprox P K' K'' ε₂ R₂) :
    IsEquivApprox P K K'' (ε₁ + ε₂)
      {p : A.Carrier × C.Carrier | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂} := by
  let R : Set (A.Carrier × C.Carrier) := {p | ∃ y, (p.1, y) ∈ R₁ ∧ (y, p.2) ∈ R₂}
  have hR₁_compact : IsCompact R₁ := (hK.prod hK').of_isClosed_subset h₁.1 h₁.2.1
  have hR₂_compact : IsCompact R₂ := (hK'.prod hK'').of_isClosed_subset h₂.1 h₂.2.1
  let M : Set ((A.Carrier × B.Carrier) × (B.Carrier × C.Carrier)) :=
    (R₁ ×ˢ R₂) ∩ {q | q.1.2 = q.2.1}
  have hM_closed_diag : IsClosed {q : (A.Carrier × B.Carrier) × (B.Carrier × C.Carrier) |
      q.1.2 = q.2.1} :=
    isClosed_eq (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hM_compact : IsCompact M := (hR₁_compact.prod hR₂_compact).inter_right hM_closed_diag
  have hR_eq : R = (fun q : (A.Carrier × B.Carrier) × (B.Carrier × C.Carrier) ↦
      (q.1.1, q.2.2)) '' M := by
    ext ⟨x, z⟩
    constructor
    · rintro ⟨y, hxy, hyz⟩
      exact ⟨((x, y), (y, z)), ⟨⟨hxy, hyz⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨x', y₁⟩, ⟨y₂, z'⟩⟩, ⟨⟨h1, h2⟩, hy⟩, heq⟩
      cases heq
      dsimp at hy
      subst hy
      exact ⟨y₁, h1, h2⟩
  have hR_closed : IsClosed R := by
    rw [hR_eq]
    exact (hM_compact.image
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).isClosed
  refine ⟨hR_closed, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
    exact ⟨(h₁.2.1 hxy).1, (h₂.2.1 hyz).2⟩
  · intro x hx
    rcases h₁.2.2.1 x hx with ⟨y, hy, hxy⟩
    rcases h₂.2.2.1 y hy with ⟨z, hz, hyz⟩
    exact ⟨z, hz, y, hxy, hyz⟩
  · intro z hz
    rcases h₂.2.2.2.1 z hz with ⟨y, hy, hyz⟩
    rcases h₁.2.2.2.1 y hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, y, hxy, hyz⟩
  · rintro γ hγ η hη ⟨x₁, z₁⟩ ⟨y₁, hxy₁, hyz₁⟩ ⟨x₂, z₂⟩ ⟨y₂, hxy₂, hyz₂⟩
    have hd₁ : |dist (A.hom γ x₁) (A.hom η x₂) - dist (B.hom γ y₁) (B.hom η y₂)| < ε₁ :=
      h₁.2.2.2.2 γ hγ η hη (x₁, y₁) hxy₁ (x₂, y₂) hxy₂
    have hd₂ : |dist (B.hom γ y₁) (B.hom η y₂) - dist (C.hom γ z₁) (C.hom η z₂)| < ε₂ :=
      h₂.2.2.2.2 γ hγ η hη (y₁, z₁) hyz₁ (y₂, z₂) hyz₂
    calc
      |dist (A.hom γ x₁) (A.hom η x₂) - dist (C.hom γ z₁) (C.hom η z₂)|
          = |(dist (A.hom γ x₁) (A.hom η x₂) - dist (B.hom γ y₁) (B.hom η y₂)) +
              (dist (B.hom γ y₁) (B.hom η y₂) - dist (C.hom γ z₁) (C.hom η z₂))| := by ring_nf
      _ ≤ |dist (A.hom γ x₁) (A.hom η x₂) - dist (B.hom γ y₁) (B.hom η y₂)| +
            |dist (B.hom γ y₁) (B.hom η y₂) - dist (C.hom γ z₁) (C.hom η z₂)| := abs_add_le _ _
      _ < ε₁ + ε₂ := add_lt_add hd₁ hd₂

private theorem isEquivApprox_exists_shrink {A B : IsometricAction.{u, v} Γ} {P : Finset Γ}
    {K : Set A.Carrier} {K' : Set B.Carrier} {ε : ℝ} {R : Set (A.Carrier × B.Carrier)}
    (hK : IsCompact K) (hK' : IsCompact K') (hε : 0 < ε) (h : IsEquivApprox P K K' ε R) :
    ∃ δ : ℝ, 0 < δ ∧ IsEquivApprox P K K' (ε - δ) R := by
  by_cases hR : R.Nonempty
  · classical
    have hR_compact : IsCompact R := (hK.prod hK').of_isClosed_subset h.1 h.2.1
    let Q : Finset Γ := insert 1 P
    have hQQ : (Q ×ˢ Q).Nonempty :=
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_insert_self 1 P, Finset.mem_insert_self 1 P⟩⟩
    let f : Γ × Γ → (A.Carrier × B.Carrier) × (A.Carrier × B.Carrier) → ℝ :=
      fun g pq ↦ |dist (A.hom g.1 pq.1.1) (A.hom g.2 pq.2.1) -
        dist (B.hom g.1 pq.1.2) (B.hom g.2 pq.2.2)|
    have hf_cont : ∀ g : Γ × Γ, Continuous (f g) := fun g ↦
      ((continuous_dist.comp
          (((A.hom g.1).continuous.comp (continuous_fst.comp continuous_fst)).prodMk
            ((A.hom g.2).continuous.comp (continuous_fst.comp continuous_snd)))).sub
        (continuous_dist.comp
          (((B.hom g.1).continuous.comp (continuous_snd.comp continuous_fst)).prodMk
            ((B.hom g.2).continuous.comp (continuous_snd.comp continuous_snd))))).abs
    have hpair : ∀ g ∈ Q ×ˢ Q, ∃ m < ε,
        ∀ pq ∈ R ×ˢ R, f g pq ≤ m := by
      intro g hg
      have hg1 : g.1 ∈ insert (1 : Γ) (P : Set Γ) := by
        simpa [Q] using (Finset.mem_product.mp hg).1
      have hg2 : g.2 ∈ insert (1 : Γ) (P : Set Γ) := by
        simpa [Q] using (Finset.mem_product.mp hg).2
      rcases (hR_compact.prod hR_compact).exists_isMaxOn (hR.prod hR)
          (hf_cont g).continuousOn with
        ⟨m, hm, hm_max⟩
      exact ⟨f g m, h.2.2.2.2 g.1 hg1 g.2 hg2 m.1 hm.1 m.2 hm.2, fun pq hpq ↦ hm_max hpq⟩
    choose val hval_lt hval_max using fun g (hg : g ∈ Q ×ˢ Q) ↦ hpair g hg
    let M : ℝ := (Q ×ˢ Q).attach.sup' (Finset.attach_nonempty_iff.mpr hQQ) (fun g ↦ val g.1 g.2)
    have hM_lt : M < ε := by
      rw [Finset.sup'_lt_iff]
      intro g _
      exact hval_lt g.1 g.2
    refine ⟨(ε - M) / 2, by linarith, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro γ hγ η hη p hp q hq
    have hmem : (γ, η) ∈ Q ×ˢ Q := by
      refine Finset.mem_product.mpr ⟨?_, ?_⟩ <;> simpa [Q] using ‹_›
    have hle_val : f (γ, η) (p, q) ≤ val (γ, η) hmem := hval_max (γ, η) hmem (p, q) ⟨hp, hq⟩
    have hval_le_M : val (γ, η) hmem ≤ M :=
      Finset.le_sup' (fun g : {x // x ∈ Q ×ˢ Q} ↦ val g.1 g.2) (Finset.mem_attach _ ⟨(γ, η), hmem⟩)
    dsimp only [f] at hle_val
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hR
    refine ⟨ε / 2, by linarith, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
    intro _ _ _ _ p hp
    simp [hR] at hp

end EquivApprox

/-! ### Paulin Neighborhoods and Equivariant Gromov–Hausdorff Topology -/

section PaulinTopology

variable {Γ : Type u} [Group Γ]

/-- The Paulin equivariant Gromov–Hausdorff basic neighborhood $V(P, K, \varepsilon)$ of an
isometric action `A`, consisting of all isometric actions `B` admitting a compact subset
`K' ⊆ B.Carrier` and a `P`-equivariant `ε`-approximation `R` between `K` and `K'`. -/
def equivGHNbhd (A : IsometricAction.{u, v} Γ) (P : Finset Γ) (K : Set A.Carrier) (ε : ℝ) :
    Set (IsometricAction.{u, v} Γ) :=
  {B | ∃ K' : Set B.Carrier, IsCompact K' ∧ ∃ R, IsEquivApprox P K K' ε R}

/-- Definitional equality for `PaperLib.Metric.equivGHNbhd`. -/
theorem equivGHNbhd_def (A : IsometricAction.{u, v} Γ) (P : Finset Γ) (K : Set A.Carrier)
    (ε : ℝ) :
    equivGHNbhd A P K ε =
      {B | ∃ K' : Set B.Carrier, IsCompact K' ∧ ∃ R, IsEquivApprox P K K' ε R} := by
  rfl

/-- Membership characterization for `PaperLib.Metric.equivGHNbhd`. -/
theorem mem_equivGHNbhd_iff {A B : IsometricAction.{u, v} Γ} {P : Finset Γ} {K : Set A.Carrier}
    {ε : ℝ} :
    B ∈ equivGHNbhd A P K ε ↔
      ∃ K' : Set B.Carrier, IsCompact K' ∧ ∃ R, IsEquivApprox P K K' ε R := by
  rfl

/-- Every isometric action `A` lies in its own Paulin neighborhood `equivGHNbhd A P K ε` whenever
`K` is compact and `0 < ε`. -/
theorem self_mem_equivGHNbhd (A : IsometricAction.{u, v} Γ) (P : Finset Γ) {K : Set A.Carrier}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    A ∈ equivGHNbhd A P K ε :=
  ⟨K, hK, (fun x ↦ (x, x)) '' K, IsEquivApprox.diag P hK hε⟩

/-- Paulin neighborhoods are monotone in the distortion tolerance `ε`. -/
theorem equivGHNbhd_mono_eps (A : IsometricAction.{u, v} Γ) (P : Finset Γ) (K : Set A.Carrier)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    equivGHNbhd A P K ε₁ ⊆ equivGHNbhd A P K ε₂ := by
  rintro B ⟨K', hK', R, hR⟩
  exact ⟨K', hK', R, hR.mono_eps hε⟩

/-- Paulin neighborhoods are antitone in the finite group subset `P`. -/
theorem equivGHNbhd_anti_finset (A : IsometricAction.{u, v} Γ) {P₁ P₂ : Finset Γ}
    (hP : P₁ ⊆ P₂) (K : Set A.Carrier) (ε : ℝ) :
    equivGHNbhd A P₂ K ε ⊆ equivGHNbhd A P₁ K ε := by
  rintro B ⟨K', hK', R, hR⟩
  exact ⟨K', hK', R, hR.anti_finset hP⟩

/-- Paulin neighborhoods are antitone in the compact subset `K`. -/
theorem equivGHNbhd_anti_compact (A : IsometricAction.{u, v} Γ) (P : Finset Γ)
    {K₁ K₂ : Set A.Carrier} (hKsub : K₁ ⊆ K₂) (hK₁ : IsCompact K₁) (ε : ℝ) :
    equivGHNbhd A P K₂ ε ⊆ equivGHNbhd A P K₁ ε := by
  rintro B ⟨K', hK', R, hR⟩
  rcases hR.restrict Subset.rfl hKsub hK₁ hK' le_rfl with ⟨K₁', hK₁', hR₁⟩
  exact ⟨K₁', hK₁', R ∩ (K₁ ×ˢ K₁'), hR₁⟩

/-- Refining parameters to `P₁ ∪ P₂`, `K₁ ∪ K₂`, and `min ε₁ ε₂` produces a Paulin neighborhood
contained in the intersection of two Paulin neighborhoods. -/
theorem equivGHNbhd_inter_subset [DecidableEq Γ] (A : IsometricAction.{u, v} Γ) (P₁ P₂ : Finset Γ)
    {K₁ K₂ : Set A.Carrier} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (ε₁ ε₂ : ℝ) :
    equivGHNbhd A (P₁ ∪ P₂) (K₁ ∪ K₂) (min ε₁ ε₂) ⊆
      equivGHNbhd A P₁ K₁ ε₁ ∩ equivGHNbhd A P₂ K₂ ε₂ := by
  rintro B ⟨K', hK', R, hR⟩
  constructor
  · rcases hR.restrict Finset.subset_union_left subset_union_left hK₁ hK' (min_le_left _ _) with
      ⟨K₁', hK₁', hR₁⟩
    exact ⟨K₁', hK₁', R ∩ (K₁ ×ˢ K₁'), hR₁⟩
  · rcases hR.restrict Finset.subset_union_right subset_union_right hK₂ hK' (min_le_right _ _) with
      ⟨K₂', hK₂', hR₂⟩
    exact ⟨K₂', hK₂', R ∩ (K₂ ×ˢ K₂'), hR₂⟩

end PaulinTopology

/-- Paulin's equivariant Gromov–Hausdorff topology on bundled isometric `Γ`-actions: a set `U` is
open iff every `A ∈ U` admits a Paulin neighborhood `equivGHNbhd A P K ε ⊆ U` with `K` compact
and `0 < ε`. -/
@[instance_reducible]
def paulinTopology (Γ : Type u) [Group Γ] : TopologicalSpace (IsometricAction.{u, v} Γ) where
  IsOpen U :=
    ∀ A ∈ U, ∃ (P : Finset Γ) (K : Set A.Carrier) (ε : ℝ),
      IsCompact K ∧ 0 < ε ∧ equivGHNbhd A P K ε ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨∅, ∅, 1, isCompact_empty, zero_lt_one, subset_univ _⟩
  isOpen_inter U V hU hV A hA := by
    classical
    rcases hU A hA.1 with ⟨P₁, K₁, ε₁, hK₁, hε₁, hsub₁⟩
    rcases hV A hA.2 with ⟨P₂, K₂, ε₂, hK₂, hε₂, hsub₂⟩
    refine ⟨P₁ ∪ P₂, K₁ ∪ K₂, min ε₁ ε₂, hK₁.union hK₂, lt_min hε₁ hε₂, ?_⟩
    exact (equivGHNbhd_inter_subset A P₁ P₂ hK₁ hK₂ ε₁ ε₂).trans (inter_subset_inter hsub₁ hsub₂)
  isOpen_sUnion S hS A hA := by
    rcases mem_sUnion.mp hA with ⟨U, hUS, hAU⟩
    rcases hS U hUS A hAU with ⟨P, K, ε, hK, hε, hsub⟩
    exact ⟨P, K, ε, hK, hε, hsub.trans (subset_sUnion_of_mem hUS)⟩

section PaulinTopologyProps

variable {Γ : Type u} [Group Γ]

/-- Canonical `TopologicalSpace` instance on `PaperLib.Metric.IsometricAction Γ`, given by
Paulin's equivariant Gromov–Hausdorff topology. -/
instance instTopologicalSpaceIsometricAction : TopologicalSpace (IsometricAction.{u, v} Γ) :=
  paulinTopology Γ

/-- Definitional equality identifying `instTopologicalSpaceIsometricAction` with `paulinTopology`.
-/
theorem instTopologicalSpaceIsometricAction_def :
    (instTopologicalSpaceIsometricAction : TopologicalSpace (IsometricAction.{u, v} Γ)) =
      paulinTopology Γ := by
  rfl

/-- Characterization of open sets in Paulin's equivariant Gromov–Hausdorff topology. -/
theorem isOpen_paulinTopology_iff {U : Set (IsometricAction.{u, v} Γ)} :
    IsOpen U ↔
      ∀ A ∈ U, ∃ (P : Finset Γ) (K : Set A.Carrier) (ε : ℝ),
        IsCompact K ∧ 0 < ε ∧ equivGHNbhd A P K ε ⊆ U := by
  rfl

/-- Every basic Paulin neighborhood `equivGHNbhd A P K ε` with compact `K` and `0 < ε` is open in
Paulin's topology. -/
theorem isOpen_equivGHNbhd (A : IsometricAction.{u, v} Γ) (P : Finset Γ) {K : Set A.Carrier}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (equivGHNbhd A P K ε) := by
  intro B hB
  rcases hB with ⟨K', hK', R₁, hR₁⟩
  rcases isEquivApprox_exists_shrink hK hK' hε hR₁ with ⟨δ, hδ, hR₁'⟩
  refine ⟨P, K', δ, hK', hδ, ?_⟩
  rintro C ⟨K'', hK'', R₂, hR₂⟩
  have hcomp := hR₁'.comp hK hK' hK'' hR₂
  rw [sub_add_cancel] at hcomp
  exact ⟨K'', hK'', _, hcomp⟩

/-- Every basic Paulin neighborhood `equivGHNbhd A P K ε` with compact `K` and `0 < ε` is a
neighborhood of `A` in Paulin's topology. -/
theorem equivGHNbhd_mem_nhds (A : IsometricAction.{u, v} Γ) (P : Finset Γ) {K : Set A.Carrier}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    equivGHNbhd A P K ε ∈ 𝓝 A :=
  (isOpen_equivGHNbhd A P hK hε).mem_nhds (self_mem_equivGHNbhd A P hK hε)

/-- Any set containing a Paulin neighborhood `equivGHNbhd A P K ε` with compact `K` and `0 < ε` is
a neighborhood of `A`. -/
theorem mem_nhds_of_equivGHNbhd_subset {A : IsometricAction.{u, v} Γ} {P : Finset Γ}
    {K : Set A.Carrier} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {U : Set (IsometricAction.{u, v} Γ)} (hsub : equivGHNbhd A P K ε ⊆ U) :
    U ∈ 𝓝 A :=
  Filter.mem_of_superset (equivGHNbhd_mem_nhds A P hK hε) hsub

/-- Characterization of neighborhoods in Paulin's equivariant Gromov–Hausdorff topology: the basic
sets `equivGHNbhd A P K ε` (`IsCompact K`, `0 < ε`) form a neighborhood basis at `A`. -/
theorem mem_nhds_paulinTopology_iff {A : IsometricAction.{u, v} Γ}
    {U : Set (IsometricAction.{u, v} Γ)} :
    U ∈ 𝓝 A ↔
      ∃ (P : Finset Γ) (K : Set A.Carrier) (ε : ℝ),
        IsCompact K ∧ 0 < ε ∧ equivGHNbhd A P K ε ⊆ U := by
  constructor
  · intro hU
    rcases _root_.mem_nhds_iff.mp hU with ⟨V, hVU, hVopen, hAV⟩
    rcases hVopen A hAV with ⟨P, K, ε, hK, hε, hsub⟩
    exact ⟨P, K, ε, hK, hε, hsub.trans hVU⟩
  · rintro ⟨P, K, ε, hK, hε, hsub⟩
    exact mem_nhds_of_equivGHNbhd_subset hK hε hsub

end PaulinTopologyProps

/-! ### Equivariant Isometry, Homothety, and Quotient Topologies -/

section EquivIsometricSection

variable {Γ : Type u} [Group Γ]

/-- Two isometric `Γ`-actions `A` and `B` are equivariantly isometric if there exists a
`Γ`-equivariant isometric equivalence `A.Carrier ≃ᵢ B.Carrier`. -/
def IsEquivIsometric (A B : IsometricAction.{u, v} Γ) : Prop :=
  ∃ f : A.Carrier ≃ᵢ B.Carrier, ∀ γ x, f (A.hom γ x) = B.hom γ (f x)

/-- Characterization of `PaperLib.Metric.IsEquivIsometric`. -/
theorem isEquivIsometric_iff {A B : IsometricAction.{u, v} Γ} :
    IsEquivIsometric A B ↔
      ∃ f : A.Carrier ≃ᵢ B.Carrier, ∀ γ x, f (A.hom γ x) = B.hom γ (f x) := by
  rfl

/-- Equivariant isometry is reflexive. -/
theorem IsEquivIsometric.refl (A : IsometricAction.{u, v} Γ) : IsEquivIsometric A A :=
  ⟨IsometryEquiv.refl A.Carrier, fun _ _ ↦ rfl⟩

/-- Equivariant isometry is symmetric. -/
theorem IsEquivIsometric.symm {A B : IsometricAction.{u, v} Γ} (h : IsEquivIsometric A B) :
    IsEquivIsometric B A := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.symm, fun γ y ↦ ?_⟩
  apply f.injective
  rw [f.apply_symm_apply, hf, f.apply_symm_apply]

/-- Equivariant isometry is transitive. -/
theorem IsEquivIsometric.trans {A B C : IsometricAction.{u, v} Γ}
    (h₁ : IsEquivIsometric A B) (h₂ : IsEquivIsometric B C) :
    IsEquivIsometric A C := by
  rcases h₁ with ⟨f, hf⟩
  rcases h₂ with ⟨g, hg⟩
  refine ⟨f.trans g, fun γ x ↦ ?_⟩
  simp [hf, hg]

end EquivIsometricSection

/-- The equivalence relation of equivariant isometry on `PaperLib.Metric.IsometricAction Γ`. -/
def equivIsometricSetoid (Γ : Type u) [Group Γ] : Setoid (IsometricAction.{u, v} Γ) where
  r := IsEquivIsometric
  iseqv := ⟨IsEquivIsometric.refl, IsEquivIsometric.symm, IsEquivIsometric.trans⟩

/-- Definitional equality for `PaperLib.Metric.equivIsometricSetoid`. -/
theorem equivIsometricSetoid_def (Γ : Type u) [Group Γ] :
    (equivIsometricSetoid.{u, v} Γ).r = IsEquivIsometric := by
  rfl

section EquivRelations

variable {Γ : Type u} [Group Γ]

@[simp]
theorem equivIsometricSetoid_r_iff {A B : IsometricAction.{u, v} Γ} :
    (equivIsometricSetoid.{u, v} Γ).r A B ↔ IsEquivIsometric A B := by
  rfl

private theorem isEquivApprox_map_right {A B₁ B₂ : IsometricAction.{u, v} Γ}
    (f : B₁.Carrier ≃ᵢ B₂.Carrier) (hf : ∀ γ x, f (B₁.hom γ x) = B₂.hom γ (f x))
    {P : Finset Γ} {K : Set A.Carrier} {K' : Set B₁.Carrier} {ε : ℝ}
    {R : Set (A.Carrier × B₁.Carrier)} (hR : IsEquivApprox P K K' ε R) :
    IsEquivApprox P K (f '' K') ε ((Prod.map id f) '' R) := by
  let g : A.Carrier × B₂.Carrier → A.Carrier × B₁.Carrier := Prod.map id f.symm
  have himg : (Prod.map id f) '' R = g ⁻¹' R := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y'⟩, hmem, heq⟩
      cases heq
      simpa [g] using hmem
    · intro hmem
      refine ⟨(x, f.symm y), hmem, ?_⟩
      simp
  have hclosed : IsClosed ((Prod.map id f) '' R) := by
    rw [himg]
    exact hR.1.preimage (continuous_fst.prodMk (f.symm.continuous.comp continuous_snd))
  refine ⟨hclosed, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, y⟩, hmem, rfl⟩
    exact ⟨(hR.2.1 hmem).1, y, (hR.2.1 hmem).2, rfl⟩
  · intro x hx
    rcases hR.2.2.1 x hx with ⟨y, hy, hxy⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, (x, y), hxy, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases hR.2.2.2.1 y hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx, (x, y), hxy, rfl⟩
  · rintro γ hγ η hη _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa [← hf, f.dist_eq] using hR.2.2.2.2 γ hγ η hη p hp q hq

/-- Equivariantly isometric actions belong to the exact same Paulin neighborhoods. -/
theorem IsEquivIsometric.mem_equivGHNbhd_iff {A B₁ B₂ : IsometricAction.{u, v} Γ}
    (h : IsEquivIsometric B₁ B₂) {P : Finset Γ} {K : Set A.Carrier} {ε : ℝ} :
    B₁ ∈ equivGHNbhd A P K ε ↔ B₂ ∈ equivGHNbhd A P K ε := by
  constructor
  · rintro ⟨K', hK', R, hR⟩
    rcases h with ⟨f, hf⟩
    exact ⟨f '' K', hK'.image f.continuous, _, isEquivApprox_map_right f hf hR⟩
  · rintro ⟨K', hK', R, hR⟩
    rcases h.symm with ⟨f, hf⟩
    exact ⟨f '' K', hK'.image f.continuous, _, isEquivApprox_map_right f hf hR⟩

private theorem isEquivApprox_map_left {A₁ A₂ B : IsometricAction.{u, v} Γ}
    (f : A₁.Carrier ≃ᵢ A₂.Carrier) (hf : ∀ γ x, f (A₁.hom γ x) = A₂.hom γ (f x))
    {P : Finset Γ} {K : Set A₁.Carrier} {K' : Set B.Carrier} {ε : ℝ}
    {R : Set (A₁.Carrier × B.Carrier)} (hR : IsEquivApprox P K K' ε R) :
    IsEquivApprox P (f '' K) K' ε ((Prod.map f id) '' R) := by
  let g : A₂.Carrier × B.Carrier → A₁.Carrier × B.Carrier := Prod.map f.symm id
  have himg : (Prod.map f id) '' R = g ⁻¹' R := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y'⟩, hmem, heq⟩
      cases heq
      simpa [g] using hmem
    · intro hmem
      refine ⟨(f.symm x, y), hmem, ?_⟩
      simp
  have hclosed : IsClosed ((Prod.map f id) '' R) := by
    rw [himg]
    exact hR.1.preimage ((f.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  refine ⟨hclosed, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨x, y⟩, hmem, rfl⟩
    exact ⟨⟨x, (hR.2.1 hmem).1, rfl⟩, (hR.2.1 hmem).2⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hR.2.2.1 x hx with ⟨y, hy, hxy⟩
    exact ⟨y, hy, (x, y), hxy, rfl⟩
  · intro y hy
    rcases hR.2.2.2.1 y hy with ⟨x, hx, hxy⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (x, y), hxy, rfl⟩
  · rintro γ hγ η hη _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa [← hf, f.dist_eq] using hR.2.2.2.2 γ hγ η hη p hp q hq

/-- Pushing forward a compact subset `K` along a `Γ`-equivariant isometry `f : A₁ ≃ᵢ A₂` leaves
the Paulin neighborhood unchanged. -/
theorem equivGHNbhd_image_of_equivIsometry {A₁ A₂ : IsometricAction.{u, v} Γ}
    (f : A₁.Carrier ≃ᵢ A₂.Carrier) (hf : ∀ γ x, f (A₁.hom γ x) = A₂.hom γ (f x))
    (P : Finset Γ) (K : Set A₁.Carrier) (ε : ℝ) :
    equivGHNbhd A₂ P (f '' K) ε = equivGHNbhd A₁ P K ε := by
  ext B
  constructor
  · rintro ⟨K', hK', R, hR⟩
    have hfsymm : ∀ γ y, f.symm (A₂.hom γ y) = A₁.hom γ (f.symm y) := by
      intro γ y
      apply f.injective
      rw [f.apply_symm_apply, hf, f.apply_symm_apply]
    have hR' := isEquivApprox_map_left f.symm hfsymm hR
    have hKeq : f.symm '' (f '' K) = K := by
      ext x
      simp
    rw [hKeq] at hR'
    exact ⟨K', hK', _, hR'⟩
  · rintro ⟨K', hK', R, hR⟩
    exact ⟨K', hK', _, isEquivApprox_map_left f hf hR⟩

/-- Equivariantly isometric actions have identical neighborhood filters in Paulin's topology. -/
theorem IsEquivIsometric.nhds_eq {A B : IsometricAction.{u, v} Γ} (h : IsEquivIsometric A B) :
    𝓝 A = 𝓝 B := by
  ext U
  rw [mem_nhds_paulinTopology_iff, mem_nhds_paulinTopology_iff]
  constructor
  · rintro ⟨P, K, ε, hK, hε, hsub⟩
    rcases h with ⟨f, hf⟩
    refine ⟨P, f '' K, ε, hK.image f.continuous, hε, ?_⟩
    rwa [equivGHNbhd_image_of_equivIsometry f hf]
  · rintro ⟨P, K, ε, hK, hε, hsub⟩
    rcases h.symm with ⟨f, hf⟩
    refine ⟨P, f '' K, ε, hK.image f.continuous, hε, ?_⟩
    rwa [equivGHNbhd_image_of_equivIsometry f hf]

/-- Two isometric `Γ`-actions `A` and `B` are equivariantly homothetic if there exist a
`Γ`-equivariant bijection `f : A.Carrier ≃ B.Carrier` and a scaling factor `r > 0` such that
`dist (f x) (f y) = r * dist x y` for all `x, y`. -/
def IsEquivHomothetic (A B : IsometricAction.{u, v} Γ) : Prop :=
  ∃ (f : A.Carrier ≃ B.Carrier) (r : ℝ), 0 < r ∧
    (∀ x y, dist (f x) (f y) = r * dist x y) ∧
    ∀ γ x, f (A.hom γ x) = B.hom γ (f x)

/-- Characterization of `PaperLib.Metric.IsEquivHomothetic`. -/
theorem isEquivHomothetic_iff {A B : IsometricAction.{u, v} Γ} :
    IsEquivHomothetic A B ↔
      ∃ (f : A.Carrier ≃ B.Carrier) (r : ℝ), 0 < r ∧
        (∀ x y, dist (f x) (f y) = r * dist x y) ∧
        ∀ γ x, f (A.hom γ x) = B.hom γ (f x) := by
  rfl

/-- Equivariant homothety is reflexive. -/
theorem IsEquivHomothetic.refl (A : IsometricAction.{u, v} Γ) : IsEquivHomothetic A A :=
  ⟨Equiv.refl A.Carrier, 1, zero_lt_one, fun _ _ ↦ by simp, fun _ _ ↦ rfl⟩

/-- Equivariant homothety is symmetric. -/
theorem IsEquivHomothetic.symm {A B : IsometricAction.{u, v} Γ} (h : IsEquivHomothetic A B) :
    IsEquivHomothetic B A := by
  rcases h with ⟨f, r, hr, hdist, hequiv⟩
  refine ⟨f.symm, r⁻¹, inv_pos.mpr hr, fun x y ↦ ?_, fun γ y ↦ ?_⟩
  · have hxy := hdist (f.symm x) (f.symm y)
    simp only [Equiv.apply_symm_apply] at hxy
    have hr0 : r ≠ 0 := hr.ne'
    calc
      dist (f.symm x) (f.symm y) = r⁻¹ * (r * dist (f.symm x) (f.symm y)) := by
        rw [inv_mul_cancel_left₀ hr0]
      _ = r⁻¹ * dist x y := by rw [← hxy]
  · apply f.injective
    rw [f.apply_symm_apply, hequiv, f.apply_symm_apply]

/-- Equivariant homothety is transitive. -/
theorem IsEquivHomothetic.trans {A B C : IsometricAction.{u, v} Γ}
    (h₁ : IsEquivHomothetic A B) (h₂ : IsEquivHomothetic B C) :
    IsEquivHomothetic A C := by
  rcases h₁ with ⟨f, r₁, hr₁, hdist₁, hequiv₁⟩
  rcases h₂ with ⟨g, r₂, hr₂, hdist₂, hequiv₂⟩
  refine ⟨f.trans g, r₂ * r₁, mul_pos hr₂ hr₁, fun x y ↦ ?_, fun γ x ↦ ?_⟩
  · simp [hdist₂, hdist₁, mul_assoc]
  · simp [hequiv₁, hequiv₂]

/-- Every equivariant isometry is an equivariant homothety with scaling factor `1`. -/
theorem IsEquivIsometric.isEquivHomothetic {A B : IsometricAction.{u, v} Γ}
    (h : IsEquivIsometric A B) :
    IsEquivHomothetic A B := by
  rcases h with ⟨f, hf⟩
  exact ⟨f.toEquiv, 1, zero_lt_one, fun x y ↦ by simp [f.dist_eq], hf⟩

end EquivRelations

/-- The equivalence relation of equivariant homothety on `PaperLib.Metric.IsometricAction Γ`. -/
def equivHomotheticSetoid (Γ : Type u) [Group Γ] : Setoid (IsometricAction.{u, v} Γ) where
  r := IsEquivHomothetic
  iseqv := ⟨IsEquivHomothetic.refl, IsEquivHomothetic.symm, IsEquivHomothetic.trans⟩

/-- Definitional equality for `PaperLib.Metric.equivHomotheticSetoid`. -/
theorem equivHomotheticSetoid_def (Γ : Type u) [Group Γ] :
    (equivHomotheticSetoid.{u, v} Γ).r = IsEquivHomothetic := by
  rfl

/-- Equivariant homothety coarsens equivariant isometry. -/
theorem equivIsometricSetoid_le_equivHomotheticSetoid (Γ : Type u) [Group Γ] :
    equivIsometricSetoid.{u, v} Γ ≤ equivHomotheticSetoid.{u, v} Γ :=
  fun _ _ h ↦ h.isEquivHomothetic

section Quotients

variable {Γ : Type u} [Group Γ]

@[simp]
theorem equivHomotheticSetoid_r_iff {A B : IsometricAction.{u, v} Γ} :
    (equivHomotheticSetoid.{u, v} Γ).r A B ↔ IsEquivHomothetic A B := by
  rfl

/-- The equivariant isometry setoid restricted to a family `S` of isometric `Γ`-actions. -/
def equivIsometricSubtypeSetoid (S : Set (IsometricAction.{u, v} Γ)) : Setoid S :=
  Setoid.comap Subtype.val (equivIsometricSetoid.{u, v} Γ)

/-- Definitional equality for `PaperLib.Metric.equivIsometricSubtypeSetoid`. -/
theorem equivIsometricSubtypeSetoid_def (S : Set (IsometricAction.{u, v} Γ)) :
    (equivIsometricSubtypeSetoid S).r = fun A B ↦ IsEquivIsometric A.1 B.1 := by
  rfl

@[simp]
theorem equivIsometricSubtypeSetoid_r_iff {S : Set (IsometricAction.{u, v} Γ)} {A B : S} :
    (equivIsometricSubtypeSetoid S).r A B ↔ IsEquivIsometric A.1 B.1 := by
  rfl

/-- The equivariant homothety setoid restricted to a family `S` of isometric `Γ`-actions. -/
def equivHomotheticSubtypeSetoid (S : Set (IsometricAction.{u, v} Γ)) : Setoid S :=
  Setoid.comap Subtype.val (equivHomotheticSetoid.{u, v} Γ)

/-- Definitional equality for `PaperLib.Metric.equivHomotheticSubtypeSetoid`. -/
theorem equivHomotheticSubtypeSetoid_def (S : Set (IsometricAction.{u, v} Γ)) :
    (equivHomotheticSubtypeSetoid S).r = fun A B ↦ IsEquivHomothetic A.1 B.1 := by
  rfl

@[simp]
theorem equivHomotheticSubtypeSetoid_r_iff {S : Set (IsometricAction.{u, v} Γ)} {A B : S} :
    (equivHomotheticSubtypeSetoid S).r A B ↔ IsEquivHomothetic A.1 B.1 := by
  rfl

/-- The quotient of a family `S` of isometric `Γ`-actions by equivariant isometry, equipped with
the quotient topology induced from Paulin's equivariant Gromov–Hausdorff topology. -/
@[expose]
def EquivGHQuotient (S : Set (IsometricAction.{u, v} Γ)) : Type (max u (v + 1)) :=
  Quotient (equivIsometricSubtypeSetoid S)

/-- Definitional equality for `PaperLib.Metric.EquivGHQuotient`. -/
theorem equivGHQuotient_def (S : Set (IsometricAction.{u, v} Γ)) :
    EquivGHQuotient S = Quotient (equivIsometricSubtypeSetoid S) :=
  rfl

/-- Canonical quotient topology on `PaperLib.Metric.EquivGHQuotient S`. -/
instance instTopologicalSpaceEquivGHQuotient (S : Set (IsometricAction.{u, v} Γ)) :
    TopologicalSpace (EquivGHQuotient S) :=
  instTopologicalSpaceQuotient (s := equivIsometricSubtypeSetoid S)

/-- Canonical projection from `S` onto its equivariant isometry quotient `EquivGHQuotient S`. -/
def EquivGHQuotient.mk {S : Set (IsometricAction.{u, v} Γ)} (A : S) : EquivGHQuotient S :=
  Quotient.mk (equivIsometricSubtypeSetoid S) A

/-- Definitional equality for `PaperLib.Metric.EquivGHQuotient.mk`. -/
theorem EquivGHQuotient.mk_def (S : Set (IsometricAction.{u, v} Γ)) :
    (EquivGHQuotient.mk (S := S)) = Quotient.mk (equivIsometricSubtypeSetoid S) := by
  rfl

@[simp]
theorem EquivGHQuotient.mk_eq_mk_iff {S : Set (IsometricAction.{u, v} Γ)} {A B : S} :
    EquivGHQuotient.mk A = EquivGHQuotient.mk B ↔ IsEquivIsometric A.1 B.1 := by
  exact Quotient.eq (r := equivIsometricSubtypeSetoid S)

/-- The quotient map `EquivGHQuotient.mk` is surjective. -/
theorem EquivGHQuotient.surjective_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Function.Surjective (EquivGHQuotient.mk (S := S)) :=
  Quotient.mk_surjective

/-- The quotient map `EquivGHQuotient.mk` is a topological quotient map. -/
theorem EquivGHQuotient.isQuotientMap_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Topology.IsQuotientMap (EquivGHQuotient.mk (S := S)) := by
  rw [Topology.isQuotientMap_iff]
  exact ⟨⟨rfl⟩, Quotient.mk_surjective⟩

/-- The quotient map `EquivGHQuotient.mk` is continuous. -/
theorem EquivGHQuotient.continuous_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Continuous (EquivGHQuotient.mk (S := S)) :=
  (EquivGHQuotient.isQuotientMap_mk S).continuous

/-- Lift an equivariant-isometry-invariant function on `S` to `EquivGHQuotient S`. -/
def EquivGHQuotient.lift {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivIsometric A.1 B.1 → f A = f B) :
    EquivGHQuotient S → β :=
  Quotient.lift f (fun A B h ↦ hf A B (equivIsometricSubtypeSetoid_r_iff.mp h))

/-- Definitional equality for `PaperLib.Metric.EquivGHQuotient.lift`. -/
theorem EquivGHQuotient.lift_def {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivIsometric A.1 B.1 → f A = f B) :
    EquivGHQuotient.lift f hf =
      Quotient.lift f (fun A B h ↦ hf A B (equivIsometricSubtypeSetoid_r_iff.mp h)) := by
  rfl

@[simp]
theorem EquivGHQuotient.lift_mk {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivIsometric A.1 B.1 → f A = f B) (A : S) :
    EquivGHQuotient.lift f hf (EquivGHQuotient.mk A) = f A := by
  rfl

/-- Induction principle for `PaperLib.Metric.EquivGHQuotient S`. -/
theorem EquivGHQuotient.ind {S : Set (IsometricAction.{u, v} Γ)}
    {p : EquivGHQuotient S → Prop} (h : ∀ A : S, p (EquivGHQuotient.mk A))
    (q : EquivGHQuotient S) : p q :=
  Quotient.ind h q

/-- The projective quotient of a family `S` of isometric `Γ`-actions by equivariant homothety,
equipped with the quotient topology induced from Paulin's equivariant Gromov–Hausdorff topology.
-/
@[expose]
def ProjEquivGHQuotient (S : Set (IsometricAction.{u, v} Γ)) : Type (max u (v + 1)) :=
  Quotient (equivHomotheticSubtypeSetoid S)

/-- Definitional equality for `PaperLib.Metric.ProjEquivGHQuotient`. -/
theorem projEquivGHQuotient_def (S : Set (IsometricAction.{u, v} Γ)) :
    ProjEquivGHQuotient S = Quotient (equivHomotheticSubtypeSetoid S) :=
  rfl

/-- Canonical quotient topology on `PaperLib.Metric.ProjEquivGHQuotient S`. -/
instance instTopologicalSpaceProjEquivGHQuotient (S : Set (IsometricAction.{u, v} Γ)) :
    TopologicalSpace (ProjEquivGHQuotient S) :=
  instTopologicalSpaceQuotient (s := equivHomotheticSubtypeSetoid S)

/-- Canonical projection from `S` onto its projective quotient `ProjEquivGHQuotient S`. -/
def ProjEquivGHQuotient.mk {S : Set (IsometricAction.{u, v} Γ)} (A : S) :
    ProjEquivGHQuotient S :=
  Quotient.mk (equivHomotheticSubtypeSetoid S) A

/-- Definitional equality for `PaperLib.Metric.ProjEquivGHQuotient.mk`. -/
theorem ProjEquivGHQuotient.mk_def (S : Set (IsometricAction.{u, v} Γ)) :
    (ProjEquivGHQuotient.mk (S := S)) = Quotient.mk (equivHomotheticSubtypeSetoid S) := by
  rfl

@[simp]
theorem ProjEquivGHQuotient.mk_eq_mk_iff {S : Set (IsometricAction.{u, v} Γ)} {A B : S} :
    ProjEquivGHQuotient.mk A = ProjEquivGHQuotient.mk B ↔ IsEquivHomothetic A.1 B.1 := by
  exact Quotient.eq (r := equivHomotheticSubtypeSetoid S)

/-- The quotient map `ProjEquivGHQuotient.mk` is surjective. -/
theorem ProjEquivGHQuotient.surjective_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Function.Surjective (ProjEquivGHQuotient.mk (S := S)) :=
  Quotient.mk_surjective

/-- The quotient map `ProjEquivGHQuotient.mk` is a topological quotient map. -/
theorem ProjEquivGHQuotient.isQuotientMap_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Topology.IsQuotientMap (ProjEquivGHQuotient.mk (S := S)) := by
  rw [Topology.isQuotientMap_iff]
  exact ⟨⟨rfl⟩, Quotient.mk_surjective⟩

/-- The quotient map `ProjEquivGHQuotient.mk` is continuous. -/
theorem ProjEquivGHQuotient.continuous_mk (S : Set (IsometricAction.{u, v} Γ)) :
    Continuous (ProjEquivGHQuotient.mk (S := S)) :=
  (ProjEquivGHQuotient.isQuotientMap_mk S).continuous

/-- Lift an equivariant-homothety-invariant function on `S` to `ProjEquivGHQuotient S`. -/
def ProjEquivGHQuotient.lift {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivHomothetic A.1 B.1 → f A = f B) :
    ProjEquivGHQuotient S → β :=
  Quotient.lift f (fun A B h ↦ hf A B (equivHomotheticSubtypeSetoid_r_iff.mp h))

/-- Definitional equality for `PaperLib.Metric.ProjEquivGHQuotient.lift`. -/
theorem ProjEquivGHQuotient.lift_def {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivHomothetic A.1 B.1 → f A = f B) :
    ProjEquivGHQuotient.lift f hf =
      Quotient.lift f (fun A B h ↦ hf A B (equivHomotheticSubtypeSetoid_r_iff.mp h)) := by
  rfl

@[simp]
theorem ProjEquivGHQuotient.lift_mk {S : Set (IsometricAction.{u, v} Γ)} {β : Type*}
    (f : S → β) (hf : ∀ A B : S, IsEquivHomothetic A.1 B.1 → f A = f B) (A : S) :
    ProjEquivGHQuotient.lift f hf (ProjEquivGHQuotient.mk A) = f A := by
  rfl

/-- Induction principle for `PaperLib.Metric.ProjEquivGHQuotient S`. -/
theorem ProjEquivGHQuotient.ind {S : Set (IsometricAction.{u, v} Γ)}
    {p : ProjEquivGHQuotient S → Prop} (h : ∀ A : S, p (ProjEquivGHQuotient.mk A))
    (q : ProjEquivGHQuotient S) : p q :=
  Quotient.ind h q

/-- Canonical projection from the equivariant isometry quotient `EquivGHQuotient S` onto the
projective homothety quotient `ProjEquivGHQuotient S`. -/
def EquivGHQuotient.toProj {S : Set (IsometricAction.{u, v} Γ)} :
    EquivGHQuotient S → ProjEquivGHQuotient S :=
  EquivGHQuotient.lift (ProjEquivGHQuotient.mk (S := S))
    (fun _ _ h ↦ ProjEquivGHQuotient.mk_eq_mk_iff.mpr h.isEquivHomothetic)

/-- Definitional equality for `PaperLib.Metric.EquivGHQuotient.toProj`. -/
theorem EquivGHQuotient.toProj_def (S : Set (IsometricAction.{u, v} Γ)) :
    (EquivGHQuotient.toProj (S := S)) =
      EquivGHQuotient.lift (ProjEquivGHQuotient.mk (S := S))
        (fun _ _ h ↦ ProjEquivGHQuotient.mk_eq_mk_iff.mpr h.isEquivHomothetic) := by
  rfl

@[simp]
theorem EquivGHQuotient.toProj_mk {S : Set (IsometricAction.{u, v} Γ)} (A : S) :
    EquivGHQuotient.toProj (EquivGHQuotient.mk A) = ProjEquivGHQuotient.mk A := by
  rfl

/-- The canonical projection `EquivGHQuotient S → ProjEquivGHQuotient S` is surjective. -/
theorem EquivGHQuotient.surjective_toProj (S : Set (IsometricAction.{u, v} Γ)) :
    Function.Surjective (EquivGHQuotient.toProj (S := S)) := by
  intro q
  refine ProjEquivGHQuotient.ind (p := fun q ↦ ∃ a, EquivGHQuotient.toProj a = q)
    (fun A ↦ ⟨EquivGHQuotient.mk A, rfl⟩) q

/-- The canonical projection `EquivGHQuotient S → ProjEquivGHQuotient S` is continuous. -/
theorem EquivGHQuotient.continuous_toProj (S : Set (IsometricAction.{u, v} Γ)) :
    Continuous (EquivGHQuotient.toProj (S := S)) :=
  continuous_quot_lift _ (ProjEquivGHQuotient.continuous_mk S)

/-- The canonical projection `EquivGHQuotient S → ProjEquivGHQuotient S` is a topological
quotient map. -/
theorem EquivGHQuotient.isQuotientMap_toProj (S : Set (IsometricAction.{u, v} Γ)) :
    Topology.IsQuotientMap (EquivGHQuotient.toProj (S := S)) :=
  Topology.IsQuotientMap.of_comp (EquivGHQuotient.continuous_mk S)
    (EquivGHQuotient.continuous_toProj S) (ProjEquivGHQuotient.isQuotientMap_mk S)

end Quotients

/-! ### Non-Degenerate Concrete Witnesses -/

section ConcreteWitnesses

/-- Translation action of `Multiplicative ℤ` on `ℝ` with step size `s : ℝ`, sending
`Multiplicative.ofAdd n` to `x ↦ x + s * n`. -/
@[expose]
def realTranslationAction (s : ℝ) : IsometricAction.{0, 0} (Multiplicative ℤ) where
  Carrier := ℝ
  instMetricSpace := inferInstance
  hom :=
    { toFun := fun n ↦
        { toEquiv := Equiv.addRight (s * ((Multiplicative.toAdd n : ℤ) : ℝ))
          isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
            simp [Real.dist_eq] }
      map_one' := by
        ext x
        simp
      map_mul' := fun m n ↦ by
        ext x
        simp [IsometryEquiv.mul_apply, mul_add]
        ring }

/-- Definitional equality for the carrier of `PaperLib.Metric.realTranslationAction`. -/
theorem realTranslationAction_carrier (s : ℝ) :
    (realTranslationAction s).Carrier = ℝ :=
  rfl

@[simp]
theorem realTranslationAction_hom_apply (s : ℝ) (n : Multiplicative ℤ) (x : ℝ) :
    (realTranslationAction s).hom n x = x + s * ((Multiplicative.toAdd n : ℤ) : ℝ) :=
  rfl

/-- As the translation step `s` tends to `0`, the real translation action
`realTranslationAction s` of `Multiplicative ℤ` converges to the trivial one-point action
`IsometricAction.trivial (Multiplicative ℤ)` in Paulin's equivariant Gromov–Hausdorff topology. -/
theorem tendsto_realTranslationAction_zero :
    Filter.Tendsto realTranslationAction (𝓝 (0 : ℝ))
      (𝓝 (IsometricAction.trivial.{0, 0} (Multiplicative ℤ))) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  rcases mem_nhds_paulinTopology_iff.mp hU with ⟨P, K, ε, _, hε, hsub⟩
  by_cases hKempty : K = ∅
  · subst hKempty
    refine Filter.Eventually.of_forall fun s ↦ hsub ⟨∅, isCompact_empty, ∅, ?_⟩
    refine ⟨isClosed_empty, empty_subset _, ?_, ?_, ?_⟩
    · intro _ hx
      simp at hx
    · intro _ hx
      simp at hx
    · intro _ _ _ _ _ hp
      simp at hp
  · have hKnonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKempty
    let Q : Finset (Multiplicative ℤ) := insert 1 P
    have hQQ : (Q ×ˢ Q).Nonempty :=
      ⟨(1, 1), Finset.mem_product.mpr ⟨Finset.mem_insert_self 1 P, Finset.mem_insert_self 1 P⟩⟩
    let gap : Multiplicative ℤ × Multiplicative ℤ → ℝ := fun g ↦
      |((Multiplicative.toAdd g.1 : ℤ) : ℝ) - ((Multiplicative.toAdd g.2 : ℤ) : ℝ)|
    let M : ℝ := (Q ×ˢ Q).sup' hQQ gap
    have hM_nonneg : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' gap hQQ.choose_spec)
    let δ : ℝ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    filter_upwards [_root_.Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    have hs_abs : |s| < δ := by simpa [Real.dist_eq] using hs
    refine hsub ⟨{(0 : ℝ)}, isCompact_singleton, {(PUnit.unit, (0 : ℝ))}, ?_⟩
    refine ⟨isClosed_singleton, ?_, ?_, ?_, ?_⟩
    · rintro p rfl
      refine ⟨?_, rfl⟩
      rcases hKnonempty with ⟨x, hx⟩
      cases x
      exact hx
    · intro x hx
      cases x
      exact ⟨(0 : ℝ), rfl, rfl⟩
    · rintro y rfl
      refine ⟨PUnit.unit, ?_, rfl⟩
      rcases hKnonempty with ⟨x, hx⟩
      cases x
      exact hx
    · rintro γ hγ η hη p hp q hq
      rcases hp with rfl
      rcases hq with rfl
      have hmem : (γ, η) ∈ Q ×ˢ Q := by
        refine Finset.mem_product.mpr ⟨?_, ?_⟩ <;> simpa [Q] using ‹_›
      have hle_M : gap (γ, η) ≤ M := Finset.le_sup' gap hmem
      have hdist_triv :
          dist ((IsometricAction.trivial.{0, 0} (Multiplicative ℤ)).hom γ PUnit.unit)
            ((IsometricAction.trivial.{0, 0} (Multiplicative ℤ)).hom η PUnit.unit) = 0 := by
        simp
      have hdist_trans :
          dist ((realTranslationAction s).hom γ (0 : ℝ))
            ((realTranslationAction s).hom η (0 : ℝ)) =
            |s| * gap (γ, η) := by
        change dist ((0 : ℝ) + s * ((Multiplicative.toAdd γ : ℤ) : ℝ))
          ((0 : ℝ) + s * ((Multiplicative.toAdd η : ℤ) : ℝ)) = |s| * gap (γ, η)
        rw [zero_add, zero_add, Real.dist_eq, ← mul_sub, abs_mul]
      rw [hdist_triv, hdist_trans, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (abs_nonneg s) (abs_nonneg _))]
      calc
        |s| * gap (γ, η)
            ≤ |s| * M := mul_le_mul_of_nonneg_left hle_M (abs_nonneg s)
        _ ≤ |s| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg s)
        _ < δ * (M + 1) := mul_lt_mul_of_pos_right hs_abs (by linarith)
        _ = ε := div_mul_cancel₀ ε (by linarith)

/-- The trivial action of `Multiplicative ℤ` on `PUnit` is not equivariantly homothetic to the
unit translation action on `ℝ`. -/
theorem not_isEquivHomothetic_trivial_realTranslation :
    ¬ IsEquivHomothetic (IsometricAction.trivial.{0, 0} (Multiplicative ℤ))
      (realTranslationAction 1) := by
  rintro ⟨f, _, _, _, _⟩
  change PUnit ≃ ℝ at f
  have h01 : f.symm (0 : ℝ) = f.symm (1 : ℝ) := Subsingleton.elim _ _
  have : (0 : ℝ) = 1 := f.symm.injective h01
  norm_num at this

/-- The trivial action of `Multiplicative ℤ` on `PUnit` is not equivariantly isometric to the
unit translation action on `ℝ`. -/
theorem not_isEquivIsometric_trivial_realTranslation :
    ¬ IsEquivIsometric (IsometricAction.trivial.{0, 0} (Multiplicative ℤ))
      (realTranslationAction 1) :=
  fun h ↦ not_isEquivHomothetic_trivial_realTranslation h.isEquivHomothetic

/-- Scaling `ℝ` by any positive factor `r > 0` gives an equivariant homothety between the unit
translation action and the step-`r` translation action of `Multiplicative ℤ`. -/
theorem isEquivHomothetic_realTranslation_scale {r : ℝ} (hr : 0 < r) :
    IsEquivHomothetic (realTranslationAction 1) (realTranslationAction r) := by
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨(Equiv.mulLeft₀ r hr0 : ℝ ≃ ℝ), r, hr, fun (x y : ℝ) ↦ ?_, fun n (x : ℝ) ↦ ?_⟩
  · change dist (r * x) (r * y) = r * dist x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hr]
  · change r * (x + 1 * ((Multiplicative.toAdd n : ℤ) : ℝ)) =
      r * x + r * ((Multiplicative.toAdd n : ℤ) : ℝ)
    ring

/-- Scaling `ℝ` by `2` gives an equivariant homothety between the step-`1` and step-`2`
translation actions of `Multiplicative ℤ`. -/
theorem isEquivHomothetic_realTranslation_one_two :
    IsEquivHomothetic (realTranslationAction 1) (realTranslationAction 2) :=
  isEquivHomothetic_realTranslation_scale (by norm_num)

/-- The step-`1` and step-`2` translation actions of `Multiplicative ℤ` on `ℝ` are not
equivariantly isometric, witnessing that equivariant homothety is strictly coarser than
equivariant isometry. -/
theorem not_isEquivIsometric_realTranslation_one_two :
    ¬ IsEquivIsometric (realTranslationAction 1) (realTranslationAction 2) := by
  rintro ⟨f, hf⟩
  let g : ℝ → ℝ := f
  have hstep : g 1 = g 0 + 2 := by
    have h0 := hf (Multiplicative.ofAdd (1 : ℤ)) (0 : ℝ)
    change g ((0 : ℝ) + 1 * ((1 : ℤ) : ℝ)) = g 0 + 2 * ((1 : ℤ) : ℝ) at h0
    simpa using h0
  have hd : dist (g 1) (g 0) = dist (1 : ℝ) (0 : ℝ) := f.dist_eq (1 : ℝ) (0 : ℝ)
  rw [hstep, Real.dist_eq, Real.dist_eq] at hd
  norm_num at hd

end ConcreteWitnesses

end PaperLib.Metric
