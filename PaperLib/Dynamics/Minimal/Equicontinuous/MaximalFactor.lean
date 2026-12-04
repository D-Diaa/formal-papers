module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses

import PaperLib.Dynamics.Minimal.Factor

/-!
# Maximal Equicontinuous Factors and the Singleton-Fiber Criterion

This module develops the universal property of the maximal equicontinuous factor of a topological
group or monoid action, proves its uniqueness up to equivariant homeomorphism, and establishes the
singleton-fiber criterion characterizing maximal equicontinuous factors of compact minimal group
actions without requiring a uniform structure on the source space:
1. Universal predicates `MulAction.IsMaximalEquicontinuousFactor` and
   `AddAction.IsMaximalEquicontinuousFactor` for continuous surjective equivariant maps
   $\pi : X \to Y$ onto compact Hausdorff equicontinuous targets through which every continuous
   equivariant map into a compact Hausdorff equicontinuous target factors uniquely, together with
   canonical factor descent (`MulAction.IsMaximalEquicontinuousFactor.desc`).
2. Reflexivity (`MulAction.isMaximalEquicontinuousFactor_id`), persistence of minimality, and
   uniqueness up to equivariant homeomorphism
   (`MulAction.homeomorphOfIsMaximalEquicontinuousFactor`).
3. **Singleton-fiber criterion**
   (`MulAction.isMaximalEquicontinuousFactor_of_exists_singleton_fiber`,
   `AddAction.isMaximalEquicontinuousFactor_of_exists_singleton_fiber`): if $G$ is a group acting
   minimally on a compact topological space $X$ and $\pi : X \to Y$ is a continuous surjective
   $G$-equivariant map onto a compact Hausdorff equicontinuous $G$-space $Y$ admitting at least one
   singleton fiber $\pi^{-1}(\{\pi(x_0)\}) = \{x_0\}$, then $(Y, \pi)$ is the maximal
   equicontinuous factor of $(X, G)$.
4. Concrete positive and negative witnesses on irrational circle rotations, showing sharpness of
   the singleton-fiber hypothesis when collapsing `UnitAddCircle` to `Unit`.

## Main declarations

- `MulAction.IsMaximalEquicontinuousFactor`, `AddAction.IsMaximalEquicontinuousFactor`,
  `MulAction.IsMaximalEquicontinuousFactor.desc`, `AddAction.IsMaximalEquicontinuousFactor.desc`:
  universal property and canonical factor descent of maximal equicontinuous factors.
- `MulAction.isMaximalEquicontinuousFactor_id`, `AddAction.isMaximalEquicontinuousFactor_id`,
  `MulAction.homeomorphOfIsMaximalEquicontinuousFactor`,
  `AddAction.homeomorphOfIsMaximalEquicontinuousFactor`: identity maximal equicontinuous factor and
  uniqueness up to equivariant homeomorphism.
- `MulAction.isMaximalEquicontinuousFactor_of_subsingleton_preimage`,
  `AddAction.isMaximalEquicontinuousFactor_of_subsingleton_preimage`,
  `MulAction.isMaximalEquicontinuousFactor_of_exists_singleton_fiber`,
  `AddAction.isMaximalEquicontinuousFactor_of_exists_singleton_fiber`: singleton-fiber criterion
  for compact minimal group actions.
- `Dynamics.isMaximalEquicontinuousFactor_id_circleRotAddAction`,
  `Dynamics.not_isMaximalEquicontinuousFactor_unit_circleRotAddAction`,
  `AddAction.exists_nontrivial_isMaximalEquicontinuousFactor`,
  `MulAction.exists_nontrivial_isMaximalEquicontinuousFactor`,
  `AddAction.exists_nontrivial_not_isMaximalEquicontinuousFactor`,
  `MulAction.exists_nontrivial_not_isMaximalEquicontinuousFactor`: concrete and `[Nontrivial]`
  separation witnesses.
-/

public section

universe w u v

open Filter Function Set UniformSpace
open scoped Uniformity Topology Pointwise

/-! ### Section 1: Universal Property of the Maximal Equicontinuous Factor -/

namespace MulAction

/-- A continuous surjective $G$-equivariant map $\pi : X \to Y$ into a uniform $G$-space $Y$ is a
*maximal equicontinuous factor* of $(X, G)$ if $Y$ is compact, Hausdorff, and equicontinuous, and
every continuous $G$-equivariant map $f : X \to Z$ into a compact Hausdorff equicontinuous
$G$-space $Z$ factors uniquely through $\pi$ via a continuous $G$-equivariant map $Y \to Z$. -/
@[to_additive
  /-- A continuous surjective $G$-equivariant map $\pi : X \to Y$ into a uniform additive $G$-space
  $Y$ is a *maximal equicontinuous factor* of $(X, G)$ if $Y$ is compact, Hausdorff, and
  equicontinuous, and every continuous $G$-equivariant map $f : X \to Z$ into a compact Hausdorff
  equicontinuous additive $G$-space $Z$ factors uniquely through $\pi$ via a continuous
  $G$-equivariant map $Y \to Z$. -/]
def IsMaximalEquicontinuousFactor (G : Type w) [Monoid G] {X : Type u} {Y : Type v}
    [TopologicalSpace X] [UniformSpace Y] [MulAction G X] [MulAction G Y] (π : X → Y) : Prop :=
  CompactSpace Y ∧ T2Space Y ∧ IsEquicontinuous G Y ∧ Continuous π ∧ Surjective π ∧
    (∀ (g : G) (x : X), π (g • x) = g • π x) ∧
    ∀ (Z : Type (max u v)) [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
      [IsEquicontinuous G Z] (f : X → Z),
      Continuous f → (∀ (g : G) (x : X), f (g • x) = g • f x) →
        ∃! factor : Y → Z,
          Continuous factor ∧ (∀ (g : G) (y : Y), factor (g • y) = g • factor y) ∧
            factor ∘ π = f

section BasicAPI

variable {G : Type w} [Monoid G] {X : Type u} {Y : Type v}
  [TopologicalSpace X] [UniformSpace Y] [MulAction G X] [MulAction G Y] {π : X → Y}

/-- Logical characterization of `MulAction.IsMaximalEquicontinuousFactor`. -/
@[to_additive
  /-- Logical characterization of `AddAction.IsMaximalEquicontinuousFactor`. -/]
theorem isMaximalEquicontinuousFactor_iff :
    IsMaximalEquicontinuousFactor G π ↔
      CompactSpace Y ∧ T2Space Y ∧ IsEquicontinuous G Y ∧ Continuous π ∧ Surjective π ∧
        (∀ (g : G) (x : X), π (g • x) = g • π x) ∧
        ∀ (Z : Type (max u v)) [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
          [IsEquicontinuous G Z] (f : X → Z),
          Continuous f → (∀ (g : G) (x : X), f (g • x) = g • f x) →
            ∃! factor : Y → Z,
              Continuous factor ∧ (∀ (g : G) (y : Y), factor (g • y) = g • factor y) ∧
                factor ∘ π = f :=
  Iff.rfl

variable (G π) in
/-- Definitional unfolding of `MulAction.IsMaximalEquicontinuousFactor`. -/
@[to_additive /-- Definitional unfolding of `AddAction.IsMaximalEquicontinuousFactor`. -/]
theorem isMaximalEquicontinuousFactor_def :
    IsMaximalEquicontinuousFactor G π =
      (CompactSpace Y ∧ T2Space Y ∧ IsEquicontinuous G Y ∧ Continuous π ∧ Surjective π ∧
        (∀ (g : G) (x : X), π (g • x) = g • π x) ∧
        ∀ (Z : Type (max u v)) [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
          [IsEquicontinuous G Z] (f : X → Z),
          Continuous f → (∀ (g : G) (x : X), f (g • x) = g • f x) →
            ∃! factor : Y → Z,
              Continuous factor ∧ (∀ (g : G) (y : Y), factor (g • y) = g • factor y) ∧
                factor ∘ π = f) :=
  propext isMaximalEquicontinuousFactor_iff

/-- The target space $Y$ of a maximal equicontinuous factor is equicontinuous. -/
@[to_additive
  /-- The target space $Y$ of an additive maximal equicontinuous factor is equicontinuous. -/]
theorem IsMaximalEquicontinuousFactor.isEquicontinuous
    (h : IsMaximalEquicontinuousFactor G π) : IsEquicontinuous G Y :=
  h.2.2.1

/-- Because $Y$ is compact, the target of a maximal equicontinuous factor is uniformly
equicontinuous. -/
@[to_additive
  /-- Because $Y$ is compact, the target of an additive maximal equicontinuous factor is uniformly
  equicontinuous. -/]
theorem IsMaximalEquicontinuousFactor.isUniformEquicontinuous
    (h : IsMaximalEquicontinuousFactor G π) : IsUniformEquicontinuous G Y :=
  have := h.1
  have := h.isEquicontinuous
  (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := Y)).mp inferInstance

/-- Every maximal equicontinuous factor map $\pi : X \to Y$ is continuous. -/
@[to_additive
  /-- Every additive maximal equicontinuous factor map $\pi : X \to Y$ is continuous. -/]
theorem IsMaximalEquicontinuousFactor.continuous
    (h : IsMaximalEquicontinuousFactor G π) : Continuous π :=
  h.2.2.2.1

/-- Every maximal equicontinuous factor map $\pi : X \to Y$ is surjective. -/
@[to_additive
  /-- Every additive maximal equicontinuous factor map $\pi : X \to Y$ is surjective. -/]
theorem IsMaximalEquicontinuousFactor.surjective
    (h : IsMaximalEquicontinuousFactor G π) : Surjective π :=
  h.2.2.2.2.1

/-- Every maximal equicontinuous factor map $\pi : X \to Y$ is $G$-equivariant. -/
@[to_additive
  /-- Every additive maximal equicontinuous factor map $\pi : X \to Y$ is $G$-equivariant. -/]
theorem IsMaximalEquicontinuousFactor.map_smul
    (h : IsMaximalEquicontinuousFactor G π) (g : G) (x : X) : π (g • x) = g • π x :=
  h.2.2.2.2.2.1 g x

/-- Universal factorization property of `MulAction.IsMaximalEquicontinuousFactor`. -/
@[to_additive
  /-- Universal factorization property of `AddAction.IsMaximalEquicontinuousFactor`. -/]
theorem IsMaximalEquicontinuousFactor.existsUnique_factor
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    ∃! factor : Y → Z,
      Continuous factor ∧ (∀ (g : G) (y : Y), factor (g • y) = g • factor y) ∧ factor ∘ π = f :=
  h.2.2.2.2.2.2 Z f hfc hfeq

/-- Canonical continuous $G$-equivariant map $Y \to Z$ descending a continuous $G$-equivariant map
$f : X \to Z$ into a compact Hausdorff equicontinuous target along a maximal equicontinuous factor
$\pi : X \to Y$. -/
@[to_additive
  /-- Canonical continuous $G$-equivariant map $Y \to Z$ descending a continuous $G$-equivariant
  map $f : X \to Z$ into a compact Hausdorff equicontinuous target along an additive maximal
  equicontinuous factor $\pi : X \to Y$. -/]
noncomputable def IsMaximalEquicontinuousFactor.desc
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) : Y → Z :=
  (h.existsUnique_factor hfc hfeq).choose

/-- Continuity of the canonical factor map `MulAction.IsMaximalEquicontinuousFactor.desc`. -/
@[to_additive
  /-- Continuity of the canonical factor map `AddAction.IsMaximalEquicontinuousFactor.desc`. -/]
theorem IsMaximalEquicontinuousFactor.continuous_desc
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Continuous (h.desc hfc hfeq) :=
  (h.existsUnique_factor hfc hfeq).choose_spec.1.1

/-- Equivariance of the canonical factor map `MulAction.IsMaximalEquicontinuousFactor.desc`. -/
@[to_additive
  /-- Equivariance of the canonical factor map `AddAction.IsMaximalEquicontinuousFactor.desc`. -/]
theorem IsMaximalEquicontinuousFactor.desc_smul
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) (g : G) (y : Y) :
    h.desc hfc hfeq (g • y) = g • h.desc hfc hfeq y :=
  (h.existsUnique_factor hfc hfeq).choose_spec.1.2.1 g y

/-- Composition identity `(h.desc hfc hfeq) ∘ π = f`. -/
@[to_additive (attr := simp, grind =)
  /-- Composition identity `(h.desc hfc hfeq) ∘ π = f`. -/]
theorem IsMaximalEquicontinuousFactor.desc_comp
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    h.desc hfc hfeq ∘ π = f :=
  (h.existsUnique_factor hfc hfeq).choose_spec.1.2.2

/-- Pointwise evaluation of `MulAction.IsMaximalEquicontinuousFactor.desc` on $\pi(x)$. -/
@[to_additive (attr := simp)
  /-- Pointwise evaluation of `AddAction.IsMaximalEquicontinuousFactor.desc` on $\pi(x)$. -/]
theorem IsMaximalEquicontinuousFactor.desc_apply_pi
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    h.desc hfc hfeq (π x) = f x :=
  congrFun (h.desc_comp hfc hfeq) x

/-- Uniqueness of `MulAction.IsMaximalEquicontinuousFactor.desc`: any map $k : Y \to Z$ satisfying
$k \circ \pi = f$ equals `h.desc hfc hfeq`. -/
@[to_additive
  /-- Uniqueness of `AddAction.IsMaximalEquicontinuousFactor.desc`: any map $k : Y \to Z$
  satisfying $k \circ \pi = f$ equals `h.desc hfc hfeq`. -/]
theorem IsMaximalEquicontinuousFactor.eq_desc
    (h : IsMaximalEquicontinuousFactor G π)
    {Z : Type (max u v)} [UniformSpace Z] [CompactSpace Z] [T2Space Z] [MulAction G Z]
    [IsEquicontinuous G Z] {f : X → Z} (hfc : Continuous f)
    (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x) {k : Y → Z} (hk : k ∘ π = f) :
    k = h.desc hfc hfeq := by
  funext y
  obtain ⟨x, rfl⟩ := h.surjective y
  exact (congrFun hk x).trans (h.desc_apply_pi hfc hfeq x).symm

/-- If the action of $G$ on $X$ is minimal, then the target $Y$ of any maximal equicontinuous
factor $\pi : X \to Y$ is also minimal. -/
@[to_additive
  /-- If the additive action of $G$ on $X$ is minimal, then the target $Y$ of any maximal
  equicontinuous factor $\pi : X \to Y$ is also minimal. -/]
theorem IsMaximalEquicontinuousFactor.isMinimal [IsMinimal G X]
    (h : IsMaximalEquicontinuousFactor G π) : IsMinimal G Y :=
  IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := id)
    h.continuous h.surjective h.map_smul

end BasicAPI

/-! ### Section 2: Identity Factor and Uniqueness up to Equivariant Homeomorphism -/

section Uniqueness

/-- Any compact Hausdorff equicontinuous $G$-space $X$ is its own maximal equicontinuous factor via
the identity map $\mathrm{id}_X : X \to X$. -/
@[to_additive
  /-- Any compact Hausdorff equicontinuous additive $G$-space $X$ is its own maximal equicontinuous
  factor via the identity map $\mathrm{id}_X : X \to X$. -/]
theorem isMaximalEquicontinuousFactor_id (G : Type w) [Monoid G] {X : Type u}
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X] [IsEquicontinuous G X] :
    IsMaximalEquicontinuousFactor G (id : X → X) := by
  refine ⟨inferInstance, inferInstance, inferInstance, continuous_id, surjective_id,
    fun _ _ ↦ rfl, ?_⟩
  intro Z _ _ _ _ _ f hfc hfeq
  exact ⟨f, ⟨hfc, hfeq, rfl⟩, fun k ⟨_, _, hk⟩ ↦ hk⟩

/-- **Uniqueness of the maximal equicontinuous factor**: any two maximal equicontinuous factors
$(Y_1, \pi_1)$ and $(Y_2, \pi_2)$ of $(X, G)$ are canonically $G$-equivariantly homeomorphic via
the unique homeomorphism $e : Y_1 \simeq_t Y_2$ satisfying $e \circ \pi_1 = \pi_2$. -/
@[to_additive
  /-- **Uniqueness of the maximal equicontinuous factor** (additive form): any two maximal
  equicontinuous factors $(Y_1, \pi_1)$ and $(Y_2, \pi_2)$ of $(X, G)$ are canonically
  $G$-equivariantly homeomorphic via the unique homeomorphism $e : Y_1 \simeq_t Y_2$ satisfying
  $e \circ \pi_1 = \pi_2$. -/]
noncomputable def homeomorphOfIsMaximalEquicontinuousFactor {G : Type w} [Monoid G]
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [UniformSpace Y₁] [UniformSpace Y₂]
    [MulAction G X] [MulAction G Y₁] [MulAction G Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsMaximalEquicontinuousFactor G π₁)
    (h₂ : IsMaximalEquicontinuousFactor G π₂) : Y₁ ≃ₜ Y₂ := by
  have _ : CompactSpace Y₁ := h₁.1
  have _ : T2Space Y₁ := h₁.2.1
  have _ : IsEquicontinuous G Y₁ := h₁.isEquicontinuous
  have _ : CompactSpace Y₂ := h₂.1
  have _ : T2Space Y₂ := h₂.2.1
  have _ : IsEquicontinuous G Y₂ := h₂.isEquicontinuous
  refine
    { toFun := h₁.desc h₂.continuous h₂.map_smul
      invFun := h₂.desc h₁.continuous h₁.map_smul
      left_inv := fun y₁ ↦ by
        obtain ⟨x, rfl⟩ := h₁.surjective y₁
        rw [h₁.desc_apply_pi, h₂.desc_apply_pi]
      right_inv := fun y₂ ↦ by
        obtain ⟨x, rfl⟩ := h₂.surjective y₂
        rw [h₂.desc_apply_pi, h₁.desc_apply_pi]
      continuous_toFun := h₁.continuous_desc h₂.continuous h₂.map_smul
      continuous_invFun := h₂.continuous_desc h₁.continuous h₁.map_smul }

/-- `MulAction.homeomorphOfIsMaximalEquicontinuousFactor` intertwines the factor projections
$\pi_1$ and $\pi_2$. -/
@[to_additive (attr := simp)
  /-- `AddAction.homeomorphOfIsMaximalEquicontinuousFactor` intertwines the factor projections
  $\pi_1$ and $\pi_2$. -/]
theorem homeomorphOfIsMaximalEquicontinuousFactor_apply_pi {G : Type w} [Monoid G]
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [UniformSpace Y₁] [UniformSpace Y₂]
    [MulAction G X] [MulAction G Y₁] [MulAction G Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsMaximalEquicontinuousFactor G π₁)
    (h₂ : IsMaximalEquicontinuousFactor G π₂) (x : X) :
    homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂ (π₁ x) = π₂ x := by
  have _ : CompactSpace Y₂ := h₂.1
  have _ : T2Space Y₂ := h₂.2.1
  have _ : IsEquicontinuous G Y₂ := h₂.isEquicontinuous
  exact h₁.desc_apply_pi h₂.continuous h₂.map_smul x

/-- The inverse of `MulAction.homeomorphOfIsMaximalEquicontinuousFactor` sends $\pi_2(x)$ to
$\pi_1(x)$. -/
@[to_additive (attr := simp)
  /-- The inverse of `AddAction.homeomorphOfIsMaximalEquicontinuousFactor` sends $\pi_2(x)$ to
  $\pi_1(x)$. -/]
theorem homeomorphOfIsMaximalEquicontinuousFactor_symm_apply_pi {G : Type w} [Monoid G]
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [UniformSpace Y₁] [UniformSpace Y₂]
    [MulAction G X] [MulAction G Y₁] [MulAction G Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsMaximalEquicontinuousFactor G π₁)
    (h₂ : IsMaximalEquicontinuousFactor G π₂) (x : X) :
    (homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂).symm (π₂ x) = π₁ x := by
  have _ : CompactSpace Y₁ := h₁.1
  have _ : T2Space Y₁ := h₁.2.1
  have _ : IsEquicontinuous G Y₁ := h₁.isEquicontinuous
  exact h₂.desc_apply_pi h₁.continuous h₁.map_smul x

/-- `MulAction.homeomorphOfIsMaximalEquicontinuousFactor` is $G$-equivariant. -/
@[to_additive
  /-- `AddAction.homeomorphOfIsMaximalEquicontinuousFactor` is $G$-equivariant. -/]
theorem homeomorphOfIsMaximalEquicontinuousFactor_smul {G : Type w} [Monoid G]
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [UniformSpace Y₁] [UniformSpace Y₂]
    [MulAction G X] [MulAction G Y₁] [MulAction G Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsMaximalEquicontinuousFactor G π₁)
    (h₂ : IsMaximalEquicontinuousFactor G π₂) (g : G) (y₁ : Y₁) :
    homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂ (g • y₁) =
      g • homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂ y₁ := by
  have _ : CompactSpace Y₂ := h₂.1
  have _ : T2Space Y₂ := h₂.2.1
  have _ : IsEquicontinuous G Y₂ := h₂.isEquicontinuous
  exact h₁.desc_smul h₂.continuous h₂.map_smul g y₁

/-- Uniqueness of the comparison map between two maximal equicontinuous factors: any map
$k : Y_1 \to Y_2$ satisfying $k \circ \pi_1 = \pi_2$ coincides with
`MulAction.homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂`. -/
@[to_additive
  /-- Uniqueness of the comparison map between two additive maximal equicontinuous factors: any map
  $k : Y_1 \to Y_2$ satisfying $k \circ \pi_1 = \pi_2$ coincides with
  `AddAction.homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂`. -/]
theorem eq_homeomorphOfIsMaximalEquicontinuousFactor {G : Type w} [Monoid G]
    {X Y₁ Y₂ : Type u} [TopologicalSpace X] [UniformSpace Y₁] [UniformSpace Y₂]
    [MulAction G X] [MulAction G Y₁] [MulAction G Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsMaximalEquicontinuousFactor G π₁)
    (h₂ : IsMaximalEquicontinuousFactor G π₂) {k : Y₁ → Y₂} (hk : k ∘ π₁ = π₂) :
    k = homeomorphOfIsMaximalEquicontinuousFactor h₁ h₂ := by
  funext y₁
  obtain ⟨x, rfl⟩ := h₁.surjective y₁
  exact (congrFun hk x).trans (homeomorphOfIsMaximalEquicontinuousFactor_apply_pi h₁ h₂ x).symm

end Uniqueness

/-! ### Section 3: Singleton-Fiber Criterion for Compact Minimal Group Actions -/

section SingletonFiberCriterion

/-- Private fiber-constancy helper: if $G$ acts minimally on a compact space $X$, $\pi : X \to Y$
is a continuous surjective $G$-equivariant map onto a Hausdorff space $Y$ with a singleton fiber at
$x_0$, and $f : X \to Z$ is a continuous $G$-equivariant map into a compact Hausdorff equicontinuous
$G$-space $Z$, then $f$ is constant on every fiber of $\pi$. -/
@[to_additive]
private lemma eq_on_fiber_of_singleton_fiber {G : Type w} [Group G]
    {X : Type u} {Y : Type v} {Z : Type*}
    [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [UniformSpace Z] [CompactSpace Z] [T2Space Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    [IsMinimal G X] [IsEquicontinuous G Z]
    {π : X → Y} (hπc : Continuous π) (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {x₀ : X} (hx₀ : π ⁻¹' {π x₀} = {x₀})
    {f : X → Z} (hfc : Continuous f) (hfeq : ∀ (g : G) (x : X), f (g • x) = g • f x)
    {x₁ x₂ : X} (hπ12 : π x₁ = π x₂) : f x₁ = f x₂ := by
  have _ : IsUniformEquicontinuous G Z :=
    (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := Z)).mp inferInstance
  refine IsDistal.eq_of_proximal (M := G) (proximal_iff.mpr fun V hV ↦ ?_)
  obtain ⟨V', hV', hsymm, hcomp⟩ := comp_symm_of_uniformity hV
  have hnhds : f ⁻¹' {w : Z | (f x₀, w) ∈ V'} ∈ 𝓝 x₀ :=
    hfc.continuousAt (mem_nhds_left (f x₀) hV')
  obtain ⟨U, hU_sub, hUo, hx₀U⟩ := mem_nhds_iff.mp hnhds
  let W : Set Y := (π '' Uᶜ)ᶜ
  have hWo : IsOpen W := (hUo.isClosed_compl.isCompact.image hπc).isClosed.isOpen_compl
  have hx₀W : x₀ ∈ π ⁻¹' W := by
    rintro ⟨z, hzUc, hzx₀⟩
    have hz_mem : z ∈ π ⁻¹' {π x₀} := hzx₀
    rw [hx₀, mem_singleton_iff] at hz_mem
    exact hzUc (hz_mem ▸ hx₀U)
  have hpre_sub : π ⁻¹' W ⊆ U := fun x hxW ↦
    by_contra fun hxU ↦ hxW ⟨x, hxU, rfl⟩
  obtain ⟨g, hg⟩ := (hWo.preimage hπc).exists_smul_mem G x₁ ⟨x₀, hx₀W⟩
  have hg₁ : g • x₁ ∈ U := hpre_sub hg
  have hg₂ : g • x₂ ∈ U := by
    refine hpre_sub ?_
    change π (g • x₂) ∈ W
    rw [hπeq g x₂, ← hπ12, ← hπeq g x₁]
    exact hg
  have hf₁ : (f x₀, f (g • x₁)) ∈ V' := hU_sub hg₁
  have hf₂ : (f x₀, f (g • x₂)) ∈ V' := hU_sub hg₂
  refine ⟨g, ?_⟩
  rw [← hfeq g x₁, ← hfeq g x₂]
  exact hcomp ⟨f x₀, hsymm hf₁, hf₂⟩

/-- **Singleton-fiber criterion** (subsingleton-preimage form): if a group $G$ acts minimally on a
compact topological space $X$, and $\pi : X \to Y$ is a continuous surjective $G$-equivariant map
onto a compact Hausdorff equicontinuous $G$-space $Y$ admitting at least one point $y_0 \in Y$
whose fiber $\pi^{-1}(\{y_0\})$ has at most one element, then $\pi$ is a maximal equicontinuous
factor of $(X, G)$. Notice that no `UniformSpace` or `T2Space` structure is required on $X$. -/
@[to_additive
  /-- **Singleton-fiber criterion** (additive subsingleton-preimage form): if an additive group $G$
  acts minimally on a compact topological space $X$, and $\pi : X \to Y$ is a continuous surjective
  $G$-equivariant map onto a compact Hausdorff equicontinuous additive $G$-space $Y$ admitting at
  least one point $y_0 \in Y$ whose fiber $\pi^{-1}(\{y_0\})$ has at most one element, then $\pi$
  is a maximal equicontinuous factor of $(X, G)$. -/]
theorem isMaximalEquicontinuousFactor_of_subsingleton_preimage {G : Type w} [Group G]
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X]
    [UniformSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction G X] [MulAction G Y] [IsMinimal G X] [IsEquicontinuous G Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (hfiber : ∃ y₀ : Y, (π ⁻¹' {y₀}).Subsingleton) :
    IsMaximalEquicontinuousFactor G π := by
  obtain ⟨y₀, hy₀⟩ := hfiber
  obtain ⟨x₀, rfl⟩ := hπs y₀
  have hx₀ : π ⁻¹' {π x₀} = {x₀} :=
    Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (hy₀ hx rfl))
      (singleton_subset_iff.mpr rfl)
  have hquot : Topology.IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  refine ⟨inferInstance, inferInstance, inferInstance, hπc, hπs, hπeq, ?_⟩
  intro Z _ _ _ _ _ f hfc hfeq
  have hconst : ∀ x₁ x₂ : X, π x₁ = π x₂ → f x₁ = f x₂ := fun x₁ x₂ h12 ↦
    eq_on_fiber_of_singleton_fiber hπc hπeq hx₀ hfc hfeq h12
  let factor : Y → Z := fun y ↦ f (hπs y).choose
  have hcomp : factor ∘ π = f := funext fun x ↦
    hconst (hπs (π x)).choose x (hπs (π x)).choose_spec
  have hfactor_cont : Continuous factor := hquot.continuous_iff.mpr (hcomp ▸ hfc)
  have hfactor_eq : ∀ (g : G) (y : Y), factor (g • y) = g • factor y := fun g y ↦ by
    obtain ⟨x, rfl⟩ := hπs y
    calc
      factor (g • π x) = factor (π (g • x)) := by rw [← hπeq g x]
      _ = f (g • x) := congrFun hcomp (g • x)
      _ = g • f x := hfeq g x
      _ = g • factor (π x) := congrArg (g • ·) (congrFun hcomp x).symm
  refine ⟨factor, ⟨hfactor_cont, hfactor_eq, hcomp⟩, fun k ⟨_, _, hk⟩ ↦ ?_⟩
  funext y
  obtain ⟨x, rfl⟩ := hπs y
  exact (congrFun hk x).trans (congrFun hcomp x).symm

/-- **Singleton-fiber criterion for maximal equicontinuous factors**: if a group $G$ acts minimally
on a compact topological space $X$, and $\pi : X \to Y$ is a continuous surjective $G$-equivariant
map onto a compact Hausdorff equicontinuous $G$-space $Y$ admitting a point $x_0 \in X$ with
singleton fiber $\pi^{-1}(\{\pi(x_0)\}) = \{x_0\}$, then $\pi$ is a maximal equicontinuous factor
of $(X, G)$. -/
@[to_additive
  /-- **Singleton-fiber criterion for maximal equicontinuous factors** (additive form): if an
  additive group $G$ acts minimally on a compact topological space $X$, and $\pi : X \to Y$ is a
  continuous surjective $G$-equivariant map onto a compact Hausdorff equicontinuous additive
  $G$-space $Y$ admitting a point $x_0 \in X$ with singleton fiber
  $\pi^{-1}(\{\pi(x_0)\}) = \{x_0\}$, then $\pi$ is a maximal equicontinuous factor of $(X, G)$. -/]
theorem isMaximalEquicontinuousFactor_of_exists_singleton_fiber {G : Type w} [Group G]
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X]
    [UniformSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction G X] [MulAction G Y] [IsMinimal G X] [IsEquicontinuous G Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Surjective π)
    (hπeq : ∀ (g : G) (x : X), π (g • x) = g • π x)
    (hfiber : ∃ x₀ : X, π ⁻¹' {π x₀} = {x₀}) :
    IsMaximalEquicontinuousFactor G π := by
  obtain ⟨x₀, hx₀⟩ := hfiber
  exact isMaximalEquicontinuousFactor_of_subsingleton_preimage hπc hπs hπeq
    ⟨π x₀, hx₀ ▸ subsingleton_singleton⟩

end SingletonFiberCriterion

end MulAction

/-! ### Section 4: Concrete Circle Rotation and `[Nontrivial]` Separation Witnesses -/

namespace Dynamics

/-- For every rotation angle $\alpha \in \mathbb{R} / \mathbb{Z}$, the identity map on
`UnitAddCircle` is a maximal equicontinuous factor of `Dynamics.circleRotAddAction α`. -/
theorem isMaximalEquicontinuousFactor_id_circleRotAddAction (α : UnitAddCircle) :
    @AddAction.IsMaximalEquicontinuousFactor ℤ _ UnitAddCircle UnitAddCircle _ _
      (circleRotAddAction α) (circleRotAddAction α) id := by
  let _ : AddAction ℤ UnitAddCircle := circleRotAddAction α
  have _ : AddAction.IsUniformEquicontinuous ℤ UnitAddCircle :=
    isUniformEquicontinuous_circleRotAddAction α
  exact AddAction.isMaximalEquicontinuousFactor_id ℤ

/-- **Sharpness of the singleton-fiber hypothesis**: for any $\alpha \in \mathbb{R} / \mathbb{Z}$,
collapsing `UnitAddCircle` to `Unit` is continuous, surjective, and $\mathbb{Z}$-equivariant onto a
compact Hausdorff equicontinuous target (and minimal on the source when $\alpha$ is irrational),
yet is **not** a maximal equicontinuous factor because $\mathrm{id}_{\mathbb{R}/\mathbb{Z}}$ cannot
factor through `Unit`. -/
theorem not_isMaximalEquicontinuousFactor_unit_circleRotAddAction (α : UnitAddCircle) :
    ¬ @AddAction.IsMaximalEquicontinuousFactor ℤ _ UnitAddCircle Unit _ _
      (circleRotAddAction α) (Flow.id ℤ Unit).toAddAction (fun _ ↦ ()) := by
  let _ : AddAction ℤ UnitAddCircle := circleRotAddAction α
  let _ : AddAction ℤ Unit := (Flow.id ℤ Unit).toAddAction
  have _ : AddAction.IsUniformEquicontinuous ℤ UnitAddCircle :=
    isUniformEquicontinuous_circleRotAddAction α
  intro hmax
  obtain ⟨factor, ⟨_, _, hcomp⟩, _⟩ :=
    hmax.existsUnique_factor (Z := UnitAddCircle) (f := id) continuous_id (fun _ _ ↦ rfl)
  have hsub : Subsingleton UnitAddCircle :=
    ⟨fun x y ↦ by
      have hx := congrFun hcomp x
      have hy := congrFun hcomp y
      exact hx.symm.trans hy⟩
  exact not_subsingleton UnitAddCircle hsub

end Dynamics

section ExistentialWitnesses

open scoped Dynamics

/-- Positive `[Nontrivial]` (and `Infinite`) non-vacuity witness for
`AddAction.IsMaximalEquicontinuousFactor` on a minimal compact Hausdorff dynamical system. -/
theorem AddAction.exists_nontrivial_isMaximalEquicontinuousFactor :
    ∃ (G X Y : Type) (_ : AddCommGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Infinite X) (_ : Nontrivial X)
      (_ : UniformSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (_ : Nontrivial Y)
      (_ : AddAction G X) (_ : AddAction G Y) (π : X → Y),
      AddAction.IsMinimal G X ∧ AddAction.IsMaximalEquicontinuousFactor G π := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  refine ⟨ℤ, UnitAddCircle, UnitAddCircle, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Dynamics.circleRotAddAction α, Dynamics.circleRotAddAction α, id,
    Dynamics.isMinimal_circleRotAddAction irrational_sqrt_two,
    Dynamics.isMaximalEquicontinuousFactor_id_circleRotAddAction α⟩

/-- Positive `[Nontrivial]` (and `Infinite`) non-vacuity witness for
`MulAction.IsMaximalEquicontinuousFactor` on a minimal compact Hausdorff dynamical system. -/
theorem MulAction.exists_nontrivial_isMaximalEquicontinuousFactor :
    ∃ (G X Y : Type) (_ : CommGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Infinite X) (_ : Nontrivial X)
      (_ : UniformSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (_ : Nontrivial Y)
      (_ : MulAction G X) (_ : MulAction G Y) (π : X → Y),
      MulAction.IsMinimal G X ∧ MulAction.IsMaximalEquicontinuousFactor G π := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let _ : AddAction ℤ UnitAddCircle := Dynamics.circleRotAddAction α
  have _ : AddAction.IsMinimal ℤ UnitAddCircle :=
    Dynamics.isMinimal_circleRotAddAction irrational_sqrt_two
  have _ : AddAction.IsUniformEquicontinuous ℤ UnitAddCircle :=
    Dynamics.isUniformEquicontinuous_circleRotAddAction α
  have hmin : MulAction.IsMinimal (Multiplicative ℤ) UnitAddCircle :=
    ⟨fun x ↦ by rw [Multiplicative.mulAction_orbit]; exact AddAction.dense_orbit ℤ x⟩
  exact ⟨Multiplicative ℤ, UnitAddCircle, UnitAddCircle, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, id, hmin,
    MulAction.isMaximalEquicontinuousFactor_id (Multiplicative ℤ)⟩

/-- Negative `[Nontrivial]` sharpness witness for `AddAction.IsMaximalEquicontinuousFactor`: a
continuous surjective equivariant factor map from an infinite minimal compact Hausdorff
$\mathbb{Z}$-space onto a compact Hausdorff equicontinuous target that fails to be maximal
equicontinuous. -/
theorem AddAction.exists_nontrivial_not_isMaximalEquicontinuousFactor :
    ∃ (G X Y : Type) (_ : AddCommGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Infinite X) (_ : Nontrivial X)
      (_ : UniformSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : AddAction G X) (_ : AddAction G Y) (π : X → Y),
      AddAction.IsMinimal G X ∧ AddAction.IsEquicontinuous G Y ∧
        Continuous π ∧ Surjective π ∧ (∀ (g : G) (x : X), π (g +ᵥ x) = g +ᵥ π x) ∧
        ¬ AddAction.IsMaximalEquicontinuousFactor G π := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let _ : AddAction ℤ UnitAddCircle := Dynamics.circleRotAddAction α
  let _ : AddAction ℤ Unit := (Flow.id ℤ Unit).toAddAction
  have hEqUnit : AddAction.IsUniformEquicontinuous ℤ Unit :=
    AddAction.isUniformEquicontinuous_of_lipschitz_one fun _ _ _ ↦ le_rfl
  exact ⟨ℤ, UnitAddCircle, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Dynamics.circleRotAddAction α, (Flow.id ℤ Unit).toAddAction, fun _ ↦ (),
    Dynamics.isMinimal_circleRotAddAction irrational_sqrt_two, hEqUnit.toIsEquicontinuous,
    continuous_const, fun u ↦ ⟨0, Subsingleton.elim () u⟩, fun _ _ ↦ rfl,
    Dynamics.not_isMaximalEquicontinuousFactor_unit_circleRotAddAction α⟩

/-- Negative `[Nontrivial]` sharpness witness for `MulAction.IsMaximalEquicontinuousFactor`. -/
theorem MulAction.exists_nontrivial_not_isMaximalEquicontinuousFactor :
    ∃ (G X Y : Type) (_ : CommGroup G) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : T2Space X) (_ : Infinite X) (_ : Nontrivial X)
      (_ : UniformSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : MulAction G X) (_ : MulAction G Y) (π : X → Y),
      MulAction.IsMinimal G X ∧ MulAction.IsEquicontinuous G Y ∧
        Continuous π ∧ Surjective π ∧ (∀ (g : G) (x : X), π (g • x) = g • π x) ∧
        ¬ MulAction.IsMaximalEquicontinuousFactor G π := by
  let α : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let _ : AddAction ℤ UnitAddCircle := Dynamics.circleRotAddAction α
  let _ : AddAction ℤ Unit := (Flow.id ℤ Unit).toAddAction
  have _ : AddAction.IsMinimal ℤ UnitAddCircle :=
    Dynamics.isMinimal_circleRotAddAction irrational_sqrt_two
  have _ : AddAction.IsUniformEquicontinuous ℤ UnitAddCircle :=
    Dynamics.isUniformEquicontinuous_circleRotAddAction α
  have _ : AddAction.IsUniformEquicontinuous ℤ Unit :=
    AddAction.isUniformEquicontinuous_of_lipschitz_one fun _ _ _ ↦ le_rfl
  have hmin : MulAction.IsMinimal (Multiplicative ℤ) UnitAddCircle :=
    ⟨fun x ↦ by rw [Multiplicative.mulAction_orbit]; exact AddAction.dense_orbit ℤ x⟩
  refine ⟨Multiplicative ℤ, UnitAddCircle, Unit, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun _ ↦ (), hmin, inferInstance,
    continuous_const, fun u ↦ ⟨0, Subsingleton.elim () u⟩, fun _ _ ↦ rfl, fun hmax ↦ ?_⟩
  obtain ⟨factor, ⟨_, _, hcomp⟩, _⟩ :=
    hmax.existsUnique_factor (Z := UnitAddCircle) (f := id) continuous_id (fun _ _ ↦ rfl)
  have hsub : Subsingleton UnitAddCircle :=
    ⟨fun x y ↦ (congrFun hcomp x).symm.trans (congrFun hcomp y)⟩
  exact not_subsingleton UnitAddCircle hsub

end ExistentialWitnesses

end
