module

public import Mathlib.Topology.Algebra.MulAction

import Mathlib.Tactic.FinCases

/-!
# Binary Monoid and Group Actions, Bi-Invariant Subsets, and Orbits

This module develops the foundational theory of binary monoid and group actions $\alpha \colon G
\times X \times X \to X$, where the first spatial coordinate $x_1 \in X$ parametrizes a left
$G$-action on the second coordinate $x_2 \in X$:

1. **Binary actions, continuity, and currying**: the bundled structure `PaperLib.BinaryMulAction`
   for a monoid $G$ acting on a type $X$, joint continuity `PaperLib.BinaryMulAction.IsContinuous`,
   pullback along monoid homomorphisms `PaperLib.BinaryMulAction.compHom`, curried left actions
   `PaperLib.BinaryMulAction.curry`, inverse construction `PaperLib.BinaryMulAction.ofCurry`,
   canonical equivalence
   `PaperLib.BinaryMulAction.curryEquiv : BinaryMulAction G X ≃ (X → MulAction G X)`, translation
   bijections `PaperLib.BinaryMulAction.toEquiv` for groups, and continuous currying
   `PaperLib.BinaryMulAction.continuousSMul_curry` with translation homeomorphisms
   `PaperLib.BinaryMulAction.toHomeomorph`.
2. **Binary images, bi-invariant subsets, and binary subspaces**: elemental, subset, full, and
   pointwise binary images (`elemImage`, `setImage`, `fullImage`, `pointImage`), bi-invariance
   `PaperLib.BinaryMulAction.IsBiInvariant` ($G(A, A) = A$), closure under arbitrary and binary
   intersections (`isBiInvariant_iInter`, `isBiInvariant_sInter`, `isBiInvariant_inter`), and
   binary subspace restrictions (`PaperLib.BinaryMulAction.restrict`).
3. **Binary orbits and recursive orbit stages**: the minimal bi-invariant subset `orbit α x`
   containing $x$, recursive orbit stages `orbitStage α x n` ($G^n(x, x)$), finite generation
   `PaperLib.BinaryMulAction.IsFinitelyGeneratedOrbit`, stabilization upon reaching a bi-invariant
   stage, and the recursive union formula $[x] = \bigcup_{i=1}^\infty G^i(x, x)$.
4. **Distributivity and orbit partition**: `PaperLib.BinaryMulAction.IsDistributive` and the
   theorem that for any distributive binary action of a group $G$, each single-step image $G(x, x)$
   is bi-invariant, $[x] = G(x, x)$ is finitely generated at stage $1$, and the binary orbits
   partition $X$, together with concrete examples on `Equiv.Perm Bool`, `Bool`, and `Fin 3`.

## Main definitions

- `PaperLib.BinaryMulAction`: bundled binary monoid action `G → X → X → X`.
- `PaperLib.BinaryMulAction.IsContinuous`, `PaperLib.BinaryMulAction.compHom`: joint continuity
  and monoid-homomorphism pullback.
- `PaperLib.BinaryMulAction.curry`, `PaperLib.BinaryMulAction.ofCurry`,
  `PaperLib.BinaryMulAction.curryEquiv`, `PaperLib.BinaryMulAction.toEquiv`,
  `PaperLib.BinaryMulAction.toHomeomorph`: currying equivalence, translation bijections, and
  homeomorphisms.
- `PaperLib.BinaryMulAction.elemImage`, `PaperLib.BinaryMulAction.setImage`,
  `PaperLib.BinaryMulAction.fullImage`, `PaperLib.BinaryMulAction.pointImage`,
  `PaperLib.BinaryMulAction.IsBiInvariant`, `PaperLib.BinaryMulAction.restrict`: binary images,
  bi-invariant subsets, and binary subspaces.
- `PaperLib.BinaryMulAction.orbit`, `PaperLib.BinaryMulAction.orbitStage`,
  `PaperLib.BinaryMulAction.IsFinitelyGeneratedOrbit`, `PaperLib.BinaryMulAction.IsDistributive`:
  binary orbits, recursive orbit stages, finite generation, and distributivity.
- `PaperLib.BinaryMulAction.trivialProj`, `PaperLib.BinaryMulAction.permBoolLeft`,
  `PaperLib.BinaryMulAction.permBoolFinThree`: concrete distributive and non-distributive examples.

## Main results

- `PaperLib.BinaryMulAction.ext`, `PaperLib.BinaryMulAction.IsContinuous.compHom`,
  `PaperLib.BinaryMulAction.continuousSMul_curry`: extensionality, homomorphism pullback, and
  continuous currying.
- `PaperLib.BinaryMulAction.isBiInvariant_iInter`, `PaperLib.BinaryMulAction.isBiInvariant_sInter`,
  `PaperLib.BinaryMulAction.isBiInvariant_inter`, `PaperLib.BinaryMulAction.IsContinuous.restrict`:
  intersection closure of bi-invariant subsets and continuity of subspace restrictions.
- `PaperLib.BinaryMulAction.orbit_eq_iUnion_orbitStage_succ`,
  `PaperLib.BinaryMulAction.isFinitelyGeneratedOrbit_iff_exists_isBiInvariant`,
  `PaperLib.BinaryMulAction.isFinitelyGeneratedOrbit_iff_exists_nat`: stabilization and recursive
  union characterization of binary orbits.
- `PaperLib.BinaryMulAction.fullImage_pointImage_eq_of_isDistributive`,
  `PaperLib.BinaryMulAction.isBiInvariant_pointImage_of_isDistributive`,
  `PaperLib.BinaryMulAction.orbit_eq_pointImage_of_isDistributive`,
  `PaperLib.BinaryMulAction.isFinitelyGeneratedOrbit_of_isDistributive`,
  `PaperLib.BinaryMulAction.orbit_eq_of_mem_orbit_of_isDistributive`,
  `PaperLib.BinaryMulAction.orbit_disjoint_or_eq_of_isDistributive`: distributivity implies
  stage-1 bi-invariance and orbit partition.
- `PaperLib.BinaryMulAction.not_isDistributive_permBoolFinThree`,
  `PaperLib.BinaryMulAction.not_isBiInvariant_permBoolFinThree_pointImage_zero`,
  `PaperLib.BinaryMulAction.orbit_permBoolFinThree_zero`: non-distributive multi-stage orbit
  separation on `Fin 3`.

## References

- P. S. Gevorgyan, *On binary G-spaces*, Mathematical Notes 96 (2014), no. 3–4, 600–602,
  DOI `10.1134/s0001434614090351`.
- P. S. Gevorgyan, *Groups of binary operations and binary G-spaces*, Topology and its Applications
  201 (2016), 18–28, DOI `10.1016/j.topol.2015.12.024`.
- P. S. Gevorgyan and A. A. Nazaryan, *On Orbits and Bi-invariant Subsets of Binary G-Spaces*,
  Mathematical Notes 109 (2021), no. 1–2, 38–45, DOI `10.1134/s0001434621010053`.
- P. Dehornoy, *Braids and Self-Distributivity*, Progress in Mathematics 192, Birkhäuser, 2000,
  DOI `10.1007/978-3-0348-8442-6`.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163,
  Springer, 1996, DOI `10.1007/978-1-4612-0731-3`.
- N. Bourbaki, *Algebra I. Chapters 1–3*, Elements of Mathematics, Springer, 1998.
-/

public section

namespace PaperLib

/-- A *binary monoid action* of a monoid $G$ on a type $X$ is a map `act : G → X → X → X`
such that for each fixed first coordinate $x_1 \in X$, $(g, x_2) \mapsto \alpha(g, x_1, x_2)$
is a left $G$-action on $X$. -/
@[ext]
structure BinaryMulAction (G X : Type*) [Monoid G] where
  /-- The underlying binary action map `(g, x₁, x₂) ↦ α(g, x₁, x₂)`. -/
  act : G → X → X → X
  /-- Multiplicativity in `G` with the first spatial coordinate held fixed. -/
  mul_act : ∀ (g h : G) (x₁ x₂ : X), act (g * h) x₁ x₂ = act g x₁ (act h x₁ x₂)
  /-- The monoid identity acts as projection onto the second spatial coordinate. -/
  one_act : ∀ x₁ x₂ : X, act 1 x₁ x₂ = x₂

attribute [simp, grind =] BinaryMulAction.one_act

namespace BinaryMulAction

/-! ### Continuity and Homomorphism Pullback -/

section ContinuityAndHom

/-- A binary action `α : BinaryMulAction G X` on topological spaces is *continuous* if
`(g, x₁, x₂) ↦ α.act g x₁ x₂` is jointly continuous on `G × X × X`. -/
def IsContinuous {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    (α : BinaryMulAction G X) : Prop :=
  Continuous fun p : G × X × X ↦ α.act p.1 p.2.1 p.2.2

/-- Definitional unfolding of `α.IsContinuous`. -/
theorem isContinuous_def {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    (α : BinaryMulAction G X) :
    α.IsContinuous ↔ Continuous fun p : G × X × X ↦ α.act p.1 p.2.1 p.2.2 := Iff.rfl

/-- Equivalence characterization of `α.IsContinuous`. -/
theorem isContinuous_iff {G X : Type*} [Monoid G] [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} :
    α.IsContinuous ↔ Continuous fun p : G × X × X ↦ α.act p.1 p.2.1 p.2.2 := Iff.rfl

/-- Pull back a binary action `α : BinaryMulAction G X` along `f : H →* G`. -/
@[expose]
def compHom {H G X : Type*} [Monoid H] [Monoid G] (α : BinaryMulAction G X) (f : H →* G) :
    BinaryMulAction H X where
  act h x₁ x₂ := α.act (f h) x₁ x₂
  mul_act g h x₁ x₂ := by rw [map_mul, α.mul_act]
  one_act x₁ x₂ := by rw [map_one, α.one_act]

/-- Evaluating `(α.compHom f).act h x₁ x₂` returns `α.act (f h) x₁ x₂`. -/
@[simp, grind =]
theorem compHom_act {H G X : Type*} [Monoid H] [Monoid G] (α : BinaryMulAction G X)
    (f : H →* G) (h : H) (x₁ x₂ : X) : (α.compHom f).act h x₁ x₂ = α.act (f h) x₁ x₂ := rfl

/-- Pulling back a continuous binary action along a continuous monoid homomorphism preserves
continuity. -/
theorem IsContinuous.compHom {H G X : Type*} [Monoid H] [Monoid G]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} (hα : α.IsContinuous) {f : H →* G} (hf : Continuous f) :
    (α.compHom f).IsContinuous :=
  (isContinuous_iff.mp hα).comp ((hf.comp continuous_fst).prodMk continuous_snd)

end ContinuityAndHom

/-! ### Currying Correspondence, Group Bijections, and Homeomorphisms -/

section Currying

variable {G X : Type*} [Monoid G]

/-- Fixing the first coordinate `x₁ : X` turns a binary monoid action `α` into a left unary
`MulAction G X` on the second coordinate. -/
@[expose, instance_reducible]
def curry (α : BinaryMulAction G X) (x₁ : X) : MulAction G X where
  smul g x₂ := α.act g x₁ x₂
  one_smul x₂ := α.one_act x₁ x₂
  mul_smul g h x₂ := α.mul_act g h x₁ x₂

/-- Scalar multiplication under the curried action `α.curry x₁` evaluates to `α.act g x₁ x₂`. -/
@[simp, grind =_]
theorem curry_smul (α : BinaryMulAction G X) (x₁ : X) (g : G) (x₂ : X) :
    @SMul.smul G X (α.curry x₁).toSMul g x₂ = α.act g x₁ x₂ := rfl

/-- Assemble a binary monoid action `BinaryMulAction G X` from an `X`-indexed family of left
monoid actions `X → MulAction G X`. -/
@[expose]
def ofCurry (actFamily : X → MulAction G X) : BinaryMulAction G X where
  act g x₁ x₂ := @SMul.smul G X (actFamily x₁).toSMul g x₂
  mul_act g h x₁ x₂ := (actFamily x₁).mul_smul g h x₂
  one_act x₁ x₂ := (actFamily x₁).one_smul x₂

/-- Evaluating `(ofCurry actFamily).act g x₁ x₂` applies the `x₁`-th action in `actFamily`. -/
@[simp, grind =]
theorem ofCurry_act (actFamily : X → MulAction G X) (g : G) (x₁ x₂ : X) :
    (ofCurry actFamily).act g x₁ x₂ = @SMul.smul G X (actFamily x₁).toSMul g x₂ := rfl

end Currying

section CurryEquiv

/-- Canonical bijection between binary monoid actions of `G` on `X` and `X`-indexed families of
left monoid actions `X → MulAction G X`. -/
@[expose]
def curryEquiv (G X : Type*) [Monoid G] : BinaryMulAction G X ≃ (X → MulAction G X) where
  toFun α := α.curry
  invFun actFamily := ofCurry actFamily
  left_inv _ := BinaryMulAction.ext rfl
  right_inv _ := funext fun _ ↦ MulAction.ext rfl

/-- Forward application of `curryEquiv G X` yields `α.curry`. -/
@[simp, grind =]
theorem curryEquiv_apply {G X : Type*} [Monoid G] (α : BinaryMulAction G X) :
    curryEquiv G X α = α.curry := rfl

/-- Inverse application of `curryEquiv G X` yields `ofCurry actFamily`. -/
@[simp, grind =]
theorem curryEquiv_symm_apply {G X : Type*} [Monoid G] (actFamily : X → MulAction G X) :
    (curryEquiv G X).symm actFamily = ofCurry actFamily := rfl

end CurryEquiv

section GroupCurrying

variable {G X : Type*} [Group G]

/-- Inverse cancellation on the left for a binary group action:
`α.act g⁻¹ x₁ (α.act g x₁ x₂) = x₂`. -/
@[simp, grind =]
theorem inv_act_act (α : BinaryMulAction G X) (g : G) (x₁ x₂ : X) :
    α.act g⁻¹ x₁ (α.act g x₁ x₂) = x₂ := by
  rw [← α.mul_act, inv_mul_cancel, α.one_act]

/-- Inverse cancellation on the right for a binary group action:
`α.act g x₁ (α.act g⁻¹ x₁ x₂) = x₂`. -/
@[simp, grind =]
theorem act_inv_act (α : BinaryMulAction G X) (g : G) (x₁ x₂ : X) :
    α.act g x₁ (α.act g⁻¹ x₁ x₂) = x₂ := by
  rw [← α.mul_act, mul_inv_cancel, α.one_act]

/-- For a binary group action `α` and fixed `(g, x₁)`, translation `x₂ ↦ α.act g x₁ x₂` is a
bijection `X ≃ X` with inverse `y ↦ α.act g⁻¹ x₁ y`. -/
@[expose]
def toEquiv (α : BinaryMulAction G X) (g : G) (x₁ : X) : X ≃ X where
  toFun := α.act g x₁
  invFun := α.act g⁻¹ x₁
  left_inv := α.inv_act_act g x₁
  right_inv := α.act_inv_act g x₁

/-- Forward evaluation of `α.toEquiv g x₁` at `x₂` is `α.act g x₁ x₂`. -/
@[simp, grind =]
theorem toEquiv_apply (α : BinaryMulAction G X) (g : G) (x₁ x₂ : X) :
    α.toEquiv g x₁ x₂ = α.act g x₁ x₂ := rfl

/-- Inverse evaluation of `α.toEquiv g x₁` at `x₂` is `α.act g⁻¹ x₁ x₂`. -/
@[simp, grind =]
theorem toEquiv_symm_apply (α : BinaryMulAction G X) (g : G) (x₁ x₂ : X) :
    (α.toEquiv g x₁).symm x₂ = α.act g⁻¹ x₁ x₂ := rfl

/-- The translation bijection at the identity `1 : G` is `Equiv.refl X`. -/
@[simp, grind =]
theorem toEquiv_one (α : BinaryMulAction G X) (x₁ : X) : α.toEquiv 1 x₁ = Equiv.refl X := by
  ext x₂; simp

/-- Translation bijections compose contravariantly in `Equiv.trans`:
`α.toEquiv (g * h) x₁ = (α.toEquiv h x₁).trans (α.toEquiv g x₁)`. -/
@[simp, grind =]
theorem toEquiv_mul (α : BinaryMulAction G X) (g h : G) (x₁ : X) :
    α.toEquiv (g * h) x₁ = (α.toEquiv h x₁).trans (α.toEquiv g x₁) := by
  ext x₂; simp [α.mul_act]

end GroupCurrying

section TopologicalCurrying

variable {G X : Type*} [TopologicalSpace G] [TopologicalSpace X]

/-- If `α` is continuous, each curried left `G`-action `α.curry x₁` is jointly continuous. -/
theorem continuousSMul_curry [Monoid G] {α : BinaryMulAction G X} (hα : α.IsContinuous)
    (x₁ : X) : @ContinuousSMul G X (α.curry x₁).toSMul _ _ :=
  @ContinuousSMul.mk G X (α.curry x₁).toSMul _ _
    ((isContinuous_iff.mp hα).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

/-- When `G` is a group acting continuously and binarily on `X`, each translation
`x₂ ↦ α.act g x₁ x₂` is a self-homeomorphism `X ≃ₜ X`. -/
@[expose]
def toHomeomorph [Group G] (α : BinaryMulAction G X) (hα : α.IsContinuous) (g : G) (x₁ : X) :
    X ≃ₜ X where
  toEquiv := α.toEquiv g x₁
  continuous_toFun :=
    (isContinuous_iff.mp hα).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  continuous_invFun :=
    (isContinuous_iff.mp hα).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- Forward evaluation of `α.toHomeomorph hα g x₁` at `x₂` is `α.act g x₁ x₂`. -/
@[simp, grind =]
theorem toHomeomorph_apply [Group G] (α : BinaryMulAction G X) (hα : α.IsContinuous)
    (g : G) (x₁ x₂ : X) : α.toHomeomorph hα g x₁ x₂ = α.act g x₁ x₂ := rfl

/-- Inverse evaluation of `α.toHomeomorph hα g x₁` at `x₂` is `α.act g⁻¹ x₁ x₂`. -/
@[simp, grind =]
theorem toHomeomorph_symm_apply [Group G] (α : BinaryMulAction G X) (hα : α.IsContinuous)
    (g : G) (x₁ x₂ : X) : (α.toHomeomorph hα g x₁).symm x₂ = α.act g⁻¹ x₁ x₂ := rfl

end TopologicalCurrying

/-! ### Binary Images, Bi-Invariant Subsets, and Binary Subspaces -/

section BinaryImages

variable {G X : Type*} [Monoid G]

/-- The elemental binary image $g(A, B) := \{\alpha(g, a, b) \mid a \in A,\; b \in B\}$. -/
def elemImage (α : BinaryMulAction G X) (g : G) (A B : Set X) : Set X :=
  {y | ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y}

/-- Definitional unfolding of `α.elemImage g A B`. -/
theorem elemImage_def (α : BinaryMulAction G X) (g : G) (A B : Set X) :
    α.elemImage g A B = {y | ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y} := by rfl

/-- Membership characterization for `α.elemImage g A B`. -/
@[grind =]
theorem mem_elemImage_iff {α : BinaryMulAction G X} {g : G} {A B : Set X} {y : X} :
    y ∈ α.elemImage g A B ↔ ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y := by rfl

/-- The subset binary image $K(A, B) := \{\alpha(g, a, b) \mid g \in K,\; a \in A,\; b \in B\}$. -/
def setImage (α : BinaryMulAction G X) (K : Set G) (A B : Set X) : Set X :=
  {y | ∃ g ∈ K, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y}

/-- Definitional unfolding of `α.setImage K A B`. -/
theorem setImage_def (α : BinaryMulAction G X) (K : Set G) (A B : Set X) :
    α.setImage K A B = {y | ∃ g ∈ K, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y} := by rfl

/-- Membership characterization for `α.setImage K A B`. -/
@[grind =]
theorem mem_setImage_iff {α : BinaryMulAction G X} {K : Set G} {A B : Set X} {y : X} :
    y ∈ α.setImage K A B ↔ ∃ g ∈ K, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y := by rfl

/-- The full binary image $G(A, B) := \{\alpha(g, a, b) \mid g \in G,\; a \in A,\; b \in B\}$. -/
def fullImage (α : BinaryMulAction G X) (A B : Set X) : Set X :=
  {y | ∃ g : G, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y}

/-- Definitional unfolding of `α.fullImage A B`. -/
theorem fullImage_def (α : BinaryMulAction G X) (A B : Set X) :
    α.fullImage A B = {y | ∃ g : G, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y} := by rfl

/-- Membership characterization for `α.fullImage A B`. -/
@[grind =]
theorem mem_fullImage_iff {α : BinaryMulAction G X} {A B : Set X} {y : X} :
    y ∈ α.fullImage A B ↔ ∃ g : G, ∃ a ∈ A, ∃ b ∈ B, α.act g a b = y := by rfl

/-- The pointwise binary image $G(x_1, x_2) := \{\alpha(g, x_1, x_2) \mid g \in G\}$. -/
def pointImage (α : BinaryMulAction G X) (x₁ x₂ : X) : Set X :=
  {y | ∃ g : G, α.act g x₁ x₂ = y}

/-- Definitional unfolding of `α.pointImage x₁ x₂`. -/
theorem pointImage_def (α : BinaryMulAction G X) (x₁ x₂ : X) :
    α.pointImage x₁ x₂ = {y | ∃ g : G, α.act g x₁ x₂ = y} := by rfl

/-- Membership characterization for `α.pointImage x₁ x₂`. -/
@[grind =]
theorem mem_pointImage_iff {α : BinaryMulAction G X} {x₁ x₂ y : X} :
    y ∈ α.pointImage x₁ x₂ ↔ ∃ g : G, α.act g x₁ x₂ = y := Iff.rfl

/-- Restricting the group set to `Set.univ` in `α.setImage` recovers `α.fullImage`. -/
@[simp, grind =]
theorem setImage_univ (α : BinaryMulAction G X) (A B : Set X) :
    α.setImage Set.univ A B = α.fullImage A B := by
  ext y; simp [mem_setImage_iff, mem_fullImage_iff]

/-- The pointwise binary image $G(x_1, x_2)$ equals the full binary image $G(\{x_1\}, \{x_2\})$. -/
theorem pointImage_eq_fullImage_singleton (α : BinaryMulAction G X) (x₁ x₂ : X) :
    α.pointImage x₁ x₂ = α.fullImage {x₁} {x₂} := by
  ext y; simp [mem_pointImage_iff, mem_fullImage_iff]

/-- Elemental binary images for `g ∈ K` are contained in `α.setImage K A B`. -/
theorem elemImage_subset_setImage (α : BinaryMulAction G X) {g : G} {K : Set G} (hg : g ∈ K)
    (A B : Set X) : α.elemImage g A B ⊆ α.setImage K A B := by
  rintro y ⟨a, ha, b, hb, rfl⟩; exact ⟨g, hg, a, ha, b, hb, rfl⟩

/-- Any subset binary image `α.setImage K A B` is contained in `α.fullImage A B`. -/
theorem setImage_subset_fullImage (α : BinaryMulAction G X) (K : Set G) (A B : Set X) :
    α.setImage K A B ⊆ α.fullImage A B := by
  rintro y ⟨g, _, a, ha, b, hb, rfl⟩; exact ⟨g, a, ha, b, hb, rfl⟩

/-- Full binary images are monotone in both subset arguments. -/
theorem fullImage_mono (α : BinaryMulAction G X) {A₁ A₂ B₁ B₂ : Set X}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : α.fullImage A₁ B₁ ⊆ α.fullImage A₂ B₂ := by
  rintro y ⟨g, a, ha, b, hb, rfl⟩; exact ⟨g, a, hA ha, b, hB hb, rfl⟩

end BinaryImages

section BiInvariant

variable {G X : Type*} [Monoid G]

/-- A subset $A \subseteq X$ is *bi-invariant* with respect to `α` if $G(A, A) = A$. -/
def IsBiInvariant (α : BinaryMulAction G X) (A : Set X) : Prop := α.fullImage A A = A

/-- Definitional unfolding of `α.IsBiInvariant A`. -/
theorem isBiInvariant_def (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔ α.fullImage A A = A := Iff.rfl

/-- Every subset $A \subseteq X$ is contained in its own binary image $G(A, A)$. -/
theorem subset_fullImage (α : BinaryMulAction G X) (A : Set X) : A ⊆ α.fullImage A A :=
  fun a ha ↦ ⟨1, a, ha, a, ha, α.one_act a a⟩

/-- A subset $A \subseteq X$ is bi-invariant if and only if $G(A, A) \subseteq A$. -/
theorem isBiInvariant_iff_fullImage_subset (α : BinaryMulAction G X) (A : Set X) :
    α.IsBiInvariant A ↔ α.fullImage A A ⊆ A :=
  ⟨fun h ↦ h.le, fun h ↦ h.antisymm (α.subset_fullImage A)⟩

/-- A subset $A \subseteq X$ is bi-invariant if and only if $\alpha(g, a_1, a_2) \in A$ for all
$g \in G$ and $a_1, a_2 \in A$. -/
@[grind =]
theorem isBiInvariant_iff {α : BinaryMulAction G X} {A : Set X} :
    α.IsBiInvariant A ↔ ∀ g : G, ∀ a₁ ∈ A, ∀ a₂ ∈ A, α.act g a₁ a₂ ∈ A := by
  rw [isBiInvariant_iff_fullImage_subset]
  exact ⟨fun h g a₁ ha₁ a₂ ha₂ ↦ h ⟨g, a₁, ha₁, a₂, ha₂, rfl⟩,
    fun h _ ⟨g, a₁, ha₁, a₂, ha₂, hy⟩ ↦ hy ▸ h g a₁ ha₁ a₂ ha₂⟩

/-- Every element $x \in X$ belongs to $G(x, x)$. -/
theorem mem_pointImage_self (α : BinaryMulAction G X) (x : X) : x ∈ α.pointImage x x :=
  ⟨1, α.one_act x x⟩

/-- Whenever $A \subseteq X$ is nonempty, $B \subseteq G(A, B)$ for every $B \subseteq X$. -/
theorem subset_fullImage_of_nonempty (α : BinaryMulAction G X) {A B : Set X} (hA : A.Nonempty) :
    B ⊆ α.fullImage A B := by
  intro b hb; obtain ⟨a, ha⟩ := hA; exact ⟨1, a, ha, b, hb, α.one_act a b⟩

/-- The empty subset is bi-invariant. -/
theorem isBiInvariant_empty (α : BinaryMulAction G X) : α.IsBiInvariant (∅ : Set X) :=
  isBiInvariant_iff.mpr fun _ _ ha₁ ↦ False.elim ha₁

/-- The full set `Set.univ` is bi-invariant. -/
theorem isBiInvariant_univ (α : BinaryMulAction G X) : α.IsBiInvariant (Set.univ : Set X) :=
  isBiInvariant_iff.mpr fun _ _ _ _ _ ↦ Set.mem_univ _

/-- An arbitrary indexed intersection of bi-invariant subsets is bi-invariant. -/
theorem isBiInvariant_iInter (α : BinaryMulAction G X) {ι : Sort*} {A : ι → Set X}
    (hA : ∀ i, α.IsBiInvariant (A i)) : α.IsBiInvariant (⋂ i, A i) := by
  rw [isBiInvariant_iff]
  intro g a₁ ha₁ a₂ ha₂
  rw [Set.mem_iInter] at ha₁ ha₂ ⊢
  exact fun i ↦ isBiInvariant_iff.mp (hA i) g a₁ (ha₁ i) a₂ (ha₂ i)

/-- The intersection of any collection of bi-invariant subsets is bi-invariant. -/
theorem isBiInvariant_sInter (α : BinaryMulAction G X) {S : Set (Set X)}
    (hS : ∀ A ∈ S, α.IsBiInvariant A) : α.IsBiInvariant (⋂₀ S) := by
  rw [isBiInvariant_iff]
  intro g a₁ ha₁ a₂ ha₂
  rw [Set.mem_sInter] at ha₁ ha₂ ⊢
  exact fun A hA ↦ isBiInvariant_iff.mp (hS A hA) g a₁ (ha₁ A hA) a₂ (ha₂ A hA)

/-- The binary intersection of two bi-invariant subsets is bi-invariant. -/
theorem isBiInvariant_inter (α : BinaryMulAction G X) {A B : Set X}
    (hA : α.IsBiInvariant A) (hB : α.IsBiInvariant B) : α.IsBiInvariant (A ∩ B) := by
  rw [isBiInvariant_iff]
  rintro g a₁ ⟨ha₁A, ha₁B⟩ a₂ ⟨ha₂A, ha₂B⟩
  exact ⟨isBiInvariant_iff.mp hA g a₁ ha₁A a₂ ha₂A, isBiInvariant_iff.mp hB g a₁ ha₁B a₂ ha₂B⟩

/-- Restrict a binary action `α` to a bi-invariant subset `A ⊆ X`. -/
@[expose]
def restrict (α : BinaryMulAction G X) {A : Set X} (hA : α.IsBiInvariant A) :
    BinaryMulAction G A where
  act g x₁ x₂ := ⟨α.act g x₁.1 x₂.1, isBiInvariant_iff.mp hA g x₁.1 x₁.2 x₂.1 x₂.2⟩
  mul_act g h x₁ x₂ := Subtype.ext (α.mul_act g h x₁.1 x₂.1)
  one_act x₁ x₂ := Subtype.ext (α.one_act x₁.1 x₂.1)

/-- Coercing `(α.restrict hA).act g x₁ x₂` to `X` yields `α.act g x₁.1 x₂.1`. -/
@[simp, grind =]
theorem coe_restrict_act (α : BinaryMulAction G X) {A : Set X} (hA : α.IsBiInvariant A)
    (g : G) (x₁ x₂ : A) : ((α.restrict hA).act g x₁ x₂ : X) = α.act g x₁.1 x₂.1 := rfl

/-- Restricting a continuous binary action to a bi-invariant subspace yields a continuous
binary action. -/
theorem IsContinuous.restrict [TopologicalSpace G] [TopologicalSpace X]
    {α : BinaryMulAction G X} (hα : α.IsContinuous) {A : Set X} (hA : α.IsBiInvariant A) :
    (α.restrict hA).IsContinuous := by
  rw [isContinuous_iff] at hα ⊢
  have hmap : Continuous fun p : G × A × A ↦ (p.1, p.2.1.1, p.2.2.1) :=
    continuous_fst.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact (hα.comp hmap).subtype_mk _

end BiInvariant

/-! ### Binary Orbits and Recursive Orbit Stages -/

section Orbits

variable {G X : Type*} [Monoid G]

/-- The *binary orbit* $[x]$ of $x \in X$: the smallest bi-invariant subset containing $x$. -/
def orbit (α : BinaryMulAction G X) (x : X) : Set X :=
  ⋂₀ {A : Set X | α.IsBiInvariant A ∧ x ∈ A}

/-- Definitional unfolding of `α.orbit x`. -/
theorem orbit_def (α : BinaryMulAction G X) (x : X) :
    α.orbit x = ⋂₀ {A : Set X | α.IsBiInvariant A ∧ x ∈ A} := by rfl

/-- The recursive *orbit stages* $G^n(x, x)$ defined by $G^0(x, x) := \{x\}$ and
$G^{n+1}(x, x) := G(G^n(x, x), G^n(x, x))$. -/
def orbitStage (α : BinaryMulAction G X) (x : X) : ℕ → Set X
  | 0 => {x}
  | n + 1 => α.fullImage (α.orbitStage x n) (α.orbitStage x n)

/-- Stage $0$ of the recursive orbit of $x$ is $\{x\}$. -/
@[simp, grind =]
theorem orbitStage_zero (α : BinaryMulAction G X) (x : X) : α.orbitStage x 0 = {x} := by rfl

/-- Stage $n + 1$ of the recursive orbit of $x$ is $G(G^n(x, x), G^n(x, x))$. -/
theorem orbitStage_succ (α : BinaryMulAction G X) (x : X) (n : ℕ) :
    α.orbitStage x (n + 1) = α.fullImage (α.orbitStage x n) (α.orbitStage x n) := by rfl

/-- Stage $1$ of the recursive orbit of $x$ is the single-step image $G(x, x)$. -/
@[simp, grind =]
theorem orbitStage_one (α : BinaryMulAction G X) (x : X) :
    α.orbitStage x 1 = α.pointImage x x := by
  rw [orbitStage_succ, orbitStage_zero, ← pointImage_eq_fullImage_singleton]

/-- The binary orbit $[x]$ is *finitely generated* if $[x] = G^n(x, x)$ for some $n \ge 1$. -/
def IsFinitelyGeneratedOrbit (α : BinaryMulAction G X) (x : X) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n

/-- Definitional unfolding of `α.IsFinitelyGeneratedOrbit x`. -/
theorem isFinitelyGeneratedOrbit_def (α : BinaryMulAction G X) (x : X) :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n := Iff.rfl

/-- Equivalence characterization of `α.IsFinitelyGeneratedOrbit x`. -/
theorem isFinitelyGeneratedOrbit_iff {α : BinaryMulAction G X} {x : X} :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, 1 ≤ n ∧ α.orbit x = α.orbitStage x n := Iff.rfl

/-- The binary orbit `α.orbit x` is bi-invariant. -/
theorem isBiInvariant_orbit (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (α.orbit x) :=
  α.isBiInvariant_sInter fun _ hA ↦ hA.1

/-- Every element $x \in X$ belongs to its binary orbit $[x]$. -/
@[simp]
theorem mem_orbit_self (α : BinaryMulAction G X) (x : X) : x ∈ α.orbit x :=
  Set.mem_sInter.mpr fun _ hA ↦ hA.2

/-- The single-step image $G(x, x)$ is contained in the binary orbit $[x]$. -/
theorem pointImage_subset_orbit (α : BinaryMulAction G X) (x : X) :
    α.pointImage x x ⊆ α.orbit x := by
  rintro y ⟨g, rfl⟩
  exact isBiInvariant_iff.mp (α.isBiInvariant_orbit x) g x (α.mem_orbit_self x)
    x (α.mem_orbit_self x)

/-- The binary orbit $[x]$ is contained in every bi-invariant subset $A \subseteq X$ containing
$x$. -/
theorem orbit_subset_of_isBiInvariant (α : BinaryMulAction G X) {x : X} {A : Set X}
    (hA : α.IsBiInvariant A) (hx : x ∈ A) :
    α.orbit x ⊆ A :=
  Set.sInter_subset_of_mem ⟨hA, hx⟩

/-- Every orbit stage $G^n(x, x)$ contains $x$. -/
@[simp]
theorem mem_orbitStage_self (α : BinaryMulAction G X) (x : X) (n : ℕ) :
    x ∈ α.orbitStage x n := by
  induction n with
  | zero => exact Set.mem_singleton x
  | succ n ih => exact ⟨1, x, ih, x, ih, α.one_act x x⟩

/-- Each orbit stage is contained in the next: $G^n(x, x) \subseteq G^{n+1}(x, x)$. -/
theorem orbitStage_subset_succ (α : BinaryMulAction G X) (x : X) (n : ℕ) :
    α.orbitStage x n ⊆ α.orbitStage x (n + 1) :=
  α.subset_fullImage (α.orbitStage x n)

/-- Orbit stages are monotone with respect to `≤`: if $m \le n$, then
$G^m(x, x) \subseteq G^n(x, x)$. -/
theorem orbitStage_mono (α : BinaryMulAction G X) (x : X) {m n : ℕ} (hmn : m ≤ n) :
    α.orbitStage x m ⊆ α.orbitStage x n := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (α.orbitStage_subset_succ x _)

/-- The sequence `n ↦ α.orbitStage x n` is monotone under set inclusion. -/
theorem monotone_orbitStage (α : BinaryMulAction G X) (x : X) : Monotone (α.orbitStage x) :=
  fun _ _ hmn ↦ α.orbitStage_mono x hmn

/-- If stage $G^n(x, x)$ is bi-invariant, then $G^k(x, x) = G^n(x, x)$ for all $k \ge n$. -/
theorem orbitStage_eq_of_isBiInvariant (α : BinaryMulAction G X) {x : X} {n k : ℕ}
    (hn : α.IsBiInvariant (α.orbitStage x n)) (hnk : n ≤ k) :
    α.orbitStage x k = α.orbitStage x n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, orbitStage_succ, ih (Nat.le_add_right n j)]; exact hn

/-- The positive-index stage union $\bigcup_{i=0}^\infty G^{i+1}(x, x)$ equals
$\bigcup_{i=0}^\infty G^i(x, x)$. -/
theorem iUnion_orbitStage_succ_eq_iUnion (α : BinaryMulAction G X) (x : X) :
    (⋃ i : ℕ, α.orbitStage x (i + 1)) = ⋃ i : ℕ, α.orbitStage x i := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ Set.subset_iUnion _ (i + 1))
    (Set.iUnion_subset fun i ↦ (α.orbitStage_subset_succ x i).trans
      (Set.subset_iUnion (fun j ↦ α.orbitStage x (j + 1)) i))

/-- If stage $G^n(x, x)$ is bi-invariant, then $\bigcup_{i=0}^\infty G^i(x, x) = G^n(x, x)$. -/
theorem iUnion_orbitStage_eq_of_isBiInvariant (α : BinaryMulAction G X) {x : X} {n : ℕ}
    (hn : α.IsBiInvariant (α.orbitStage x n)) :
    (⋃ i : ℕ, α.orbitStage x i) = α.orbitStage x n := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ ?_) (Set.subset_iUnion (α.orbitStage x) n)
  rcases le_total i n with hin | hni
  · exact α.orbitStage_mono x hin
  · rw [α.orbitStage_eq_of_isBiInvariant hn hni]

/-- If stage $G^n(x, x)$ is bi-invariant, then $\bigcup_{i=0}^\infty G^{i+1}(x, x) = G^n(x, x)$. -/
theorem iUnion_orbitStage_succ_eq_of_isBiInvariant (α : BinaryMulAction G X) {x : X} {n : ℕ}
    (hn : α.IsBiInvariant (α.orbitStage x n)) :
    (⋃ i : ℕ, α.orbitStage x (i + 1)) = α.orbitStage x n := by
  rw [iUnion_orbitStage_succ_eq_iUnion, α.iUnion_orbitStage_eq_of_isBiInvariant hn]

/-- The union $U = \bigcup_{i=0}^\infty G^{i+1}(x, x)$ is bi-invariant. -/
theorem isBiInvariant_iUnion_orbitStage_succ (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (⋃ i : ℕ, α.orbitStage x (i + 1)) := by
  rw [isBiInvariant_iff]
  intro g a₁ ha₁ a₂ ha₂
  obtain ⟨p, hp⟩ := Set.mem_iUnion.mp ha₁
  obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ha₂
  have hp' := α.orbitStage_mono x (Nat.add_le_add_right (le_max_left p q) 1) hp
  have hq' := α.orbitStage_mono x (Nat.add_le_add_right (le_max_right p q) 1) hq
  exact Set.mem_iUnion.mpr ⟨max p q + 1, ⟨g, a₁, hp', a₂, hq', rfl⟩⟩

/-- The full union $\bigcup_{i=0}^\infty G^i(x, x)$ is bi-invariant. -/
theorem isBiInvariant_iUnion_orbitStage (α : BinaryMulAction G X) (x : X) :
    α.IsBiInvariant (⋃ i : ℕ, α.orbitStage x i) := by
  rw [← α.iUnion_orbitStage_succ_eq_iUnion x]; exact α.isBiInvariant_iUnion_orbitStage_succ x

/-- Every orbit stage $G^n(x, x)$ is contained in the binary orbit $[x]$. -/
theorem orbitStage_subset_orbit (α : BinaryMulAction G X) (x : X) (n : ℕ) :
    α.orbitStage x n ⊆ α.orbit x := by
  induction n with
  | zero => rw [orbitStage_zero, Set.singleton_subset_iff]; exact α.mem_orbit_self x
  | succ n ih =>
    rw [orbitStage_succ]
    exact (α.fullImage_mono ih ih).trans
      ((α.isBiInvariant_iff_fullImage_subset (α.orbit x)).mp (α.isBiInvariant_orbit x))

/-- Recursive union formula for binary orbits: $[x] = \bigcup_{i=0}^\infty G^{i+1}(x, x)$. -/
theorem orbit_eq_iUnion_orbitStage_succ (α : BinaryMulAction G X) (x : X) :
    α.orbit x = ⋃ i : ℕ, α.orbitStage x (i + 1) :=
  (α.orbit_subset_of_isBiInvariant (α.isBiInvariant_iUnion_orbitStage_succ x)
    (Set.mem_iUnion.mpr ⟨0, α.mem_orbitStage_self x 1⟩)).antisymm
    (Set.iUnion_subset fun i ↦ α.orbitStage_subset_orbit x (i + 1))

/-- Recursive union formula indexed from $0$: $[x] = \bigcup_{i=0}^\infty G^i(x, x)$. -/
theorem orbit_eq_iUnion_orbitStage (α : BinaryMulAction G X) (x : X) :
    α.orbit x = ⋃ i : ℕ, α.orbitStage x i := by
  rw [α.orbit_eq_iUnion_orbitStage_succ, α.iUnion_orbitStage_succ_eq_iUnion]

/-- An element $y \in X$ lies in $[x]$ iff it belongs to some orbit stage $G^n(x, x)$. -/
theorem mem_orbit_iff_exists_orbitStage (α : BinaryMulAction G X) {x y : X} :
    y ∈ α.orbit x ↔ ∃ n : ℕ, y ∈ α.orbitStage x n := by
  rw [α.orbit_eq_iUnion_orbitStage, Set.mem_iUnion]

/-- $[x]$ is finitely generated iff $G^n(x, x)$ is bi-invariant for some $n \ge 1$. -/
theorem isFinitelyGeneratedOrbit_iff_exists_isBiInvariant (α : BinaryMulAction G X) (x : X) :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, 1 ≤ n ∧ α.IsBiInvariant (α.orbitStage x n) := by
  constructor
  · rintro ⟨n, hn, heq⟩; exact ⟨n, hn, heq ▸ α.isBiInvariant_orbit x⟩
  · rintro ⟨n, hn, hbi⟩; refine ⟨n, hn, ?_⟩
    rw [α.orbit_eq_iUnion_orbitStage_succ, α.iUnion_orbitStage_succ_eq_of_isBiInvariant hbi]

/-- Finite generation of $[x]$ is equivalent to $[x] = G^n(x, x)$ for some $n : \mathbb{N}$. -/
theorem isFinitelyGeneratedOrbit_iff_exists_nat (α : BinaryMulAction G X) (x : X) :
    α.IsFinitelyGeneratedOrbit x ↔ ∃ n : ℕ, α.orbit x = α.orbitStage x n := by
  constructor
  · rintro ⟨n, _, hn⟩; exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    rcases n with _ | n
    · have hbi : α.IsBiInvariant (α.orbitStage x 0) := hn ▸ α.isBiInvariant_orbit x
      refine ⟨1, le_rfl, ?_⟩
      rw [hn, (α.orbitStage_eq_of_isBiInvariant hbi (Nat.zero_le 1)).symm]
    · exact ⟨n + 1, Nat.succ_pos n, hn⟩

/-- $[x]$ is finitely generated iff $G^n(x, x) = G^{n+1}(x, x)$ for some $n \ge 1$. -/
theorem isFinitelyGeneratedOrbit_iff_exists_orbitStage_eq_succ (α : BinaryMulAction G X) (x : X) :
    α.IsFinitelyGeneratedOrbit x ↔
      ∃ n : ℕ, 1 ≤ n ∧ α.orbitStage x n = α.orbitStage x (n + 1) := by
  rw [α.isFinitelyGeneratedOrbit_iff_exists_isBiInvariant]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [isBiInvariant_def, ← orbitStage_succ, eq_comm]

/-- $[x]$ is infinitely generated iff $G^n(x, x) \neq G^{n+1}(x, x)$ for every $n \ge 1$. -/
theorem not_isFinitelyGeneratedOrbit_iff_forall_ne (α : BinaryMulAction G X) (x : X) :
    ¬ α.IsFinitelyGeneratedOrbit x ↔
      ∀ n : ℕ, 1 ≤ n → α.orbitStage x n ≠ α.orbitStage x (n + 1) := by
  rw [α.isFinitelyGeneratedOrbit_iff_exists_orbitStage_eq_succ]; push Not; rfl

end Orbits

/-! ### Distributivity and Orbit Partition -/

section Distributivity

/-- A binary action `α : BinaryMulAction G X` is *distributive* if
$g(h(x, x'), h(x, x'')) = h(x, g(x', x''))$ for all $g, h \in G$ and $x, x', x'' \in X$. -/
def IsDistributive {G X : Type*} [Monoid G] (α : BinaryMulAction G X) : Prop :=
  ∀ (g h : G) (x x' x'' : X),
    α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'')

/-- Definitional unfolding of `α.IsDistributive`. -/
theorem isDistributive_def {G X : Type*} [Monoid G] (α : BinaryMulAction G X) :
    α.IsDistributive ↔ ∀ (g h : G) (x x' x'' : X),
      α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'') := Iff.rfl

/-- Equivalence characterization of `α.IsDistributive`. -/
theorem isDistributive_iff {G X : Type*} [Monoid G] {α : BinaryMulAction G X} :
    α.IsDistributive ↔ ∀ (g h : G) (x x' x'' : X),
      α.act g (α.act h x x') (α.act h x x'') = α.act h x (α.act g x' x'') := Iff.rfl

variable {G X : Type*} [Group G]

/-- Under a distributive binary group action, $G(G(x, x), G(x, x')) = G(x, x')$ for all
$x, x' \in X$. -/
theorem fullImage_pointImage_eq_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) (x x' : X) :
    α.fullImage (α.pointImage x x) (α.pointImage x x') = α.pointImage x x' := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨g, a, ⟨h, rfl⟩, b, ⟨k, rfl⟩, rfl⟩
    refine ⟨h * (g * (h⁻¹ * k)), ?_⟩
    calc
      α.act (h * (g * (h⁻¹ * k))) x x'
        = α.act h x (α.act g x (α.act (h⁻¹ * k) x x')) := by rw [α.mul_act, α.mul_act]
      _ = α.act g (α.act h x x) (α.act h x (α.act (h⁻¹ * k) x x')) := (hα g h x x _).symm
      _ = α.act g (α.act h x x) (α.act k x x') := by rw [← α.mul_act, mul_inv_cancel_left]
  · rintro y ⟨g, rfl⟩
    exact ⟨g, x, α.mem_pointImage_self x, x', ⟨1, α.one_act x x'⟩, rfl⟩

/-- Under a distributive binary group action, every single-step image $G(x, x)$ is
bi-invariant. -/
theorem isBiInvariant_pointImage_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) (x : X) :
    α.IsBiInvariant (α.pointImage x x) :=
  fullImage_pointImage_eq_of_isDistributive hα x x

/-- Under a distributive binary group action, the binary orbit $[x]$ equals $G(x, x)$. -/
theorem orbit_eq_pointImage_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) (x : X) :
    α.orbit x = α.pointImage x x :=
  (α.orbit_subset_of_isBiInvariant
      (isBiInvariant_pointImage_of_isDistributive hα x) (α.mem_pointImage_self x)).antisymm
    (α.pointImage_subset_orbit x)

/-- Under a distributive binary group action, every binary orbit $[x]$ is finitely generated
at stage $1$. -/
theorem isFinitelyGeneratedOrbit_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) (x : X) :
    α.IsFinitelyGeneratedOrbit x :=
  ⟨1, le_rfl, by rw [orbitStage_one, orbit_eq_pointImage_of_isDistributive hα x]⟩

/-- Under a distributive binary group action, membership $y \in [x]$ implies $[y] = [x]$. -/
theorem orbit_eq_of_mem_orbit_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) {x y : X} (hy : y ∈ α.orbit x) :
    α.orbit y = α.orbit x := by
  refine Set.Subset.antisymm (α.orbit_subset_of_isBiInvariant (α.isBiInvariant_orbit x) hy) ?_
  rw [orbit_eq_pointImage_of_isDistributive hα x] at hy ⊢
  rw [orbit_eq_pointImage_of_isDistributive hα y]
  obtain ⟨g₀, rfl⟩ := hy
  rintro z ⟨g, rfl⟩
  refine ⟨g₀⁻¹ * g, ?_⟩
  calc
    α.act (g₀⁻¹ * g) (α.act g₀ x x) (α.act g₀ x x)
      = α.act g₀ x (α.act (g₀⁻¹ * g) x x) := hα (g₀⁻¹ * g) g₀ x x x
    _ = α.act g x x := by rw [← α.mul_act, mul_inv_cancel_left]

/-- Under a distributive binary group action, any two binary orbits $[x]$ and $[x']$ are either
disjoint or equal. -/
theorem orbit_disjoint_or_eq_of_isDistributive {α : BinaryMulAction G X}
    (hα : α.IsDistributive) (x x' : X) :
    Disjoint (α.orbit x) (α.orbit x') ∨ α.orbit x = α.orbit x' := by
  by_cases h : Disjoint (α.orbit x) (α.orbit x')
  · exact Or.inl h
  · obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.mp h
    exact Or.inr ((orbit_eq_of_mem_orbit_of_isDistributive hα hz₁).symm.trans
      (orbit_eq_of_mem_orbit_of_isDistributive hα hz₂))

end Distributivity

/-! ### Concrete Examples and Separation Witnesses -/

section Examples

/-- The trivial projection binary action `(g, x₁, x₂) ↦ x₂` of a monoid `G` on `X`. -/
@[expose]
def trivialProj (G X : Type*) [Monoid G] : BinaryMulAction G X where
  act _ _ x₂ := x₂
  mul_act _ _ _ _ := rfl
  one_act _ _ := rfl

/-- Evaluating `trivialProj G X` returns the second coordinate `x₂`. -/
@[simp, grind =]
theorem trivialProj_act (G X : Type*) [Monoid G] (g : G) (x₁ x₂ : X) :
    (trivialProj G X).act g x₁ x₂ = x₂ := rfl

/-- `trivialProj G X` is continuous for any topologies on `G` and `X`. -/
theorem isContinuous_trivialProj (G X : Type*) [Monoid G] [TopologicalSpace G]
    [TopologicalSpace X] : (trivialProj G X).IsContinuous :=
  continuous_snd.comp continuous_snd

/-- `trivialProj G X` is distributive. -/
theorem isDistributive_trivialProj (G X : Type*) [Monoid G] :
    (trivialProj G X).IsDistributive := fun _ _ _ _ _ ↦ rfl

/-- Nontrivial continuous distributive binary action of `Equiv.Perm Bool` on `Bool` given by
`act g x₁ x₂ := g x₂`. -/
@[expose]
def permBoolLeft : BinaryMulAction (Equiv.Perm Bool) Bool where
  act g _ x₂ := g x₂
  mul_act _ _ _ _ := rfl
  one_act _ _ := rfl

/-- Evaluating `permBoolLeft.act g x₁ x₂` returns `g x₂`. -/
@[simp, grind =]
theorem permBoolLeft_act (g : Equiv.Perm Bool) (x₁ x₂ : Bool) :
    permBoolLeft.act g x₁ x₂ = g x₂ := rfl

private lemma permBool_eq_one_of_false {g : Equiv.Perm Bool} (h : g false = false) : g = 1 := by
  ext b; cases b
  · exact h
  · cases hgt : g true
    · exact absurd (g.injective (hgt.trans h.symm)) Bool.false_ne_true.symm
    · rfl

private lemma permBool_eq_swap_of_true {g : Equiv.Perm Bool} (h : g false = true) :
    g = Equiv.swap false true := by
  ext b; cases b
  · exact h
  · cases hgt : g true
    · rfl
    · exact absurd (g.injective (hgt.trans h.symm)) Bool.false_ne_true.symm

/-- `permBoolLeft` is continuous when `Equiv.Perm Bool` carries the discrete topology. -/
theorem isContinuous_permBoolLeft :
    let _ : TopologicalSpace (Equiv.Perm Bool) := ⊥
    permBoolLeft.IsContinuous := by
  let _ : TopologicalSpace (Equiv.Perm Bool) := ⊥
  have : DiscreteTopology (Equiv.Perm Bool) := ⟨rfl⟩
  exact continuous_of_discreteTopology

/-- `permBoolLeft` is distributive because `Equiv.Perm Bool` is abelian. -/
theorem isDistributive_permBoolLeft : permBoolLeft.IsDistributive := by
  intro g h _ _ x''
  change g (h x'') = h (g x'')
  cases hg : g false <;> cases hh : h false
  · rw [permBool_eq_one_of_false hg, permBool_eq_one_of_false hh]
  · rw [permBool_eq_one_of_false hg]; rfl
  · rw [permBool_eq_one_of_false hh]; rfl
  · rw [permBool_eq_swap_of_true hg, permBool_eq_swap_of_true hh]

/-- Concrete non-distributive binary group action of `Equiv.Perm Bool` on `Fin 3`, acting at
first coordinate `0` by swapping `0 ↔ 1`, at `1` by swapping `1 ↔ 2`, and trivially at `2`. -/
@[expose]
def permBoolFinThree : BinaryMulAction (Equiv.Perm Bool) (Fin 3) where
  act g x₁ x₂ :=
    if g false = false then x₂
    else match x₁ with
      | 0 => if x₂ = 0 then 1 else if x₂ = 1 then 0 else 2
      | 1 => if x₂ = 1 then 2 else if x₂ = 2 then 1 else 0
      | 2 => x₂
  mul_act g h x₁ x₂ := by
    cases hg : g false
    · obtain rfl := permBool_eq_one_of_false hg; simp
    · obtain rfl := permBool_eq_swap_of_true hg
      cases hh : h false
      · obtain rfl := permBool_eq_one_of_false hh; simp
      · obtain rfl := permBool_eq_swap_of_true hh
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        fin_cases x₁ <;> fin_cases x₂ <;> decide
  one_act _ _ := by simp

/-- Evaluating `permBoolFinThree.act g x₁ x₂`. -/
@[simp, grind =]
theorem permBoolFinThree_act (g : Equiv.Perm Bool) (x₁ x₂ : Fin 3) :
    permBoolFinThree.act g x₁ x₂ =
      if g false = false then x₂
      else match x₁ with
        | 0 => if x₂ = 0 then 1 else if x₂ = 1 then 0 else 2
        | 1 => if x₂ = 1 then 2 else if x₂ = 2 then 1 else 0
        | 2 => x₂ := rfl

/-- Negative distributivity witness: `permBoolFinThree` fails distributivity at
`(g, h, x, x', x'') = (Equiv.swap false true, Equiv.swap false true, 0, 1, 1)`. -/
theorem not_isDistributive_permBoolFinThree : ¬ permBoolFinThree.IsDistributive := by
  intro hdist
  have hval := hdist (Equiv.swap false true) (Equiv.swap false true) 0 1 1
  simp only [permBoolFinThree_act, Equiv.swap_apply_left] at hval
  exact absurd hval (by decide)

/-- Negative bi-invariance witness: `{0} : Set (Fin 3)` is not bi-invariant under
`permBoolFinThree`. -/
theorem not_isBiInvariant_permBoolFinThree_singleton_zero :
    ¬ permBoolFinThree.IsBiInvariant ({0} : Set (Fin 3)) := by
  intro hbi
  have hmem := isBiInvariant_iff.mp hbi (Equiv.swap false true) 0 rfl 0 rfl
  simp only [permBoolFinThree_act, Equiv.swap_apply_left, Set.mem_singleton_iff] at hmem
  exact absurd hmem (by decide)

/-- The single-step image `permBoolFinThree.pointImage 0 0` equals `{0, 1}`. -/
theorem pointImage_permBoolFinThree_zero :
    permBoolFinThree.pointImage 0 0 = ({0, 1} : Set (Fin 3)) := by
  ext y
  simp only [mem_pointImage_iff, permBoolFinThree_act, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩; cases hg : g false <;> decide
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨Equiv.swap false true, by simp⟩

/-- Negative single-step bi-invariance witness: `G(0, 0) = {0, 1}` is not bi-invariant under
`permBoolFinThree` because `(swap)(1, 1) = 2 ∉ {0, 1}`. -/
theorem not_isBiInvariant_permBoolFinThree_pointImage_zero :
    ¬ permBoolFinThree.IsBiInvariant (permBoolFinThree.pointImage 0 0) := by
  rw [pointImage_permBoolFinThree_zero, isBiInvariant_iff]; push Not
  refine ⟨Equiv.swap false true, 1, by simp, 1, by simp, ?_⟩
  simp only [permBoolFinThree_act, Equiv.swap_apply_left, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  decide

/-- Stage $2$ of the binary orbit of `0` under `permBoolFinThree` equals `Set.univ`. -/
theorem orbitStage_permBoolFinThree_zero_two :
    permBoolFinThree.orbitStage 0 2 = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [orbitStage_succ, orbitStage_one, pointImage_permBoolFinThree_zero, mem_fullImage_iff]
  fin_cases y
  · exact ⟨1, 0, by simp, 0, by simp, by simp⟩
  · exact ⟨1, 0, by simp, 1, by simp, by simp⟩
  · exact ⟨Equiv.swap false true, 1, by simp, 1, by simp, by simp⟩

/-- The binary orbit `[0]` under `permBoolFinThree` equals `Set.univ`, strictly containing the
stage-1 image `{0, 1}` and stabilizing at stage `2`. -/
theorem orbit_permBoolFinThree_zero : permBoolFinThree.orbit 0 = Set.univ := by
  refine Set.eq_univ_of_univ_subset ?_
  rw [← orbitStage_permBoolFinThree_zero_two]
  exact permBoolFinThree.orbitStage_subset_orbit 0 2

end Examples

end BinaryMulAction

end PaperLib
