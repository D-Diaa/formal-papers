module

public import PaperLib.Topology.Algebra.BinaryAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Orbit Spaces of Distributive Binary Group Actions

This module develops the orbit theory of distributive binary actions of groups. For any binary
`G`-space `X`, the minimal bi-invariant subset `PaperLib.minimalBiInvariant G x` containing `x`
contains the diagonal orbit `PaperLib.binaryOrbit G x = {bact g x x | g : G}`. When `G` is a group
and the binary action is distributive, `binaryOrbit G x` is itself `G`-bi-invariant
(`PaperLib.isBiInvariant_binaryOrbit`), so it coincides with `minimalBiInvariant G x` and
partitions `X` into equivalence classes under `PaperLib.binaryOrbitRel G X`.

The resulting quotient `PaperLib.BinaryOrbitQuotient G X` (written $X \mid G$), equipped with the
quotient topology, makes the orbit projection `PaperLib.binaryOrbitProj G X` an open quotient map
(`PaperLib.isOpenQuotientMap_binaryOrbitProj`), without assuming continuous inversion on `G`. Every
continuous bi-equivariant map descends functorially to a continuous map
`PaperLib.BinaryActionHom.orbitMap` between orbit spaces. When `G` is commutative and acts binarily
and distributively, the diagonal formula `g • x := bact g x x` defines a left unary `MulAction`
`PaperLib.BinaryAction.binaryDiagMulAction` whose quotient space `MulAction.orbitRel.Quotient G X`
is canonically homeomorphic to `PaperLib.BinaryOrbitQuotient G X`.

## Main definitions

- `PaperLib.minimalBiInvariant`, `PaperLib.binaryOrbit`: minimal bi-invariant subsets and
  diagonal orbits $G(x, x)$.
- `PaperLib.binaryOrbitRel`, `PaperLib.BinaryOrbitQuotient`, `PaperLib.binaryOrbitProj`: the orbit
  equivalence relation, orbit quotient space $X \mid G$, and quotient projection $\pi_X$.
- `PaperLib.BinaryAction.diagHomeomorph`: diagonal translation homeomorphisms on distributive
  continuous binary `G`-spaces.
- `PaperLib.BinaryActionHom.orbitMap`: functorial descent of continuous bi-equivariant maps to
  orbit spaces.
- `PaperLib.BinaryAction.binaryDiagMulAction`, `PaperLib.binaryOrbitQuotientHomeomorphDiagQuotient`:
  diagonal unary action for commutative distributive groups and canonical homeomorphism
  $X \mid G \simeq_t X / G$.
- `PaperLib.binaryOrbitQuotientAffineCenterReal`: affine-centered real orbit-space witness.

## Main results

- `PaperLib.mem_binaryOrbit_iff`, `PaperLib.isBiInvariant_binaryOrbit`,
  `PaperLib.binaryOrbit_eq_minimalBiInvariant`, `PaperLib.binaryOrbit_eq_iff`: orbit partition
  theorem for distributive binary group actions.
- `PaperLib.isOpenMap_binaryOrbitProj`, `PaperLib.isQuotientMap_binaryOrbitProj`,
  `PaperLib.isOpenQuotientMap_binaryOrbitProj`: open-quotient property of the orbit projection.
- `PaperLib.BinaryActionHom.orbitMap_id`, `PaperLib.BinaryActionHom.orbitMap_comp`: functoriality
  of induced maps on orbit spaces.
- `PaperLib.BinaryAction.continuousSMul_binaryDiagMulAction`: joint continuity of the diagonal
  unary action for commutative distributive groups.
- `PaperLib.binaryOrbit_affineCenter`, `PaperLib.not_isBiInvariant_binaryOrbit_of_not_distributive`:
  affine-centered singleton-orbit example and sharpness witness showing distributivity is essential.

## References

- P. S. Gevorgyan and A. A. Nazaryan, *On Orbits and Bi-invariant Subsets of Binary G-Spaces*,
  Mathematical Notes 109 (2021), no. 1–2, 38–45, DOI `10.1134/s0001434621010053`.
- P. S. Gevorgyan, *On Orbit Spaces of Distributive Binary G-Spaces*, Mathematical Notes 112 (2022),
  no. 1–2, 177–182, DOI `10.1134/s0001434622070215`.
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics 46,
  Academic Press, New York, 1972, DOI `10.1016/s0079-8169(08)x6007-6`.
- T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Walter de Gruyter,
  Berlin, 1987, DOI `10.1515/9783110858372`.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966.
-/

public section

namespace PaperLib

open BinaryAction Set Topology

section MinimalAndDiagonal

/-- The **minimal $G$-bi-invariant subset** of `X` containing `x`, defined as the intersection of
all $G$-bi-invariant subsets of `X` that contain `x`. -/
@[expose]
def minimalBiInvariant (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (x : X) : Set X :=
  ⋂₀ {A : Set X | x ∈ A ∧ IsBiInvariant G A}

/-- The **diagonal orbit** `G(x, x) = {bact g x x | g : G}` of `x : X` under a binary action of
`G`. -/
@[expose]
def binaryOrbit (G : Type*) [Monoid G] {X : Type*} [BinaryAction G X] (x : X) : Set X :=
  {y : X | ∃ g : G, y = bact g x x}

/-- Every diagonal orbit of an affine-centered binary action `affineCenter G M` is a singleton
`{x}`. -/
theorem binaryOrbit_affineCenter (G M : Type*) [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] (x : M) :
    @binaryOrbit G _ M (BinaryAction.affineCenter G M) x = {x} := by
  ext y
  simp [binaryOrbit]

section

variable {G : Type*} [Monoid G] {X : Type*} [BinaryAction G X]

/-- Explicit intersection characterization of `minimalBiInvariant`. -/
theorem minimalBiInvariant_def (x : X) :
    minimalBiInvariant G x = ⋂₀ {A : Set X | x ∈ A ∧ IsBiInvariant G A} :=
  rfl

@[simp]
theorem mem_minimalBiInvariant {x y : X} :
    y ∈ minimalBiInvariant G x ↔ ∀ A : Set X, x ∈ A → IsBiInvariant G A → y ∈ A := by
  simp [minimalBiInvariant_def]

/-- Every point lies in its own minimal bi-invariant subset. -/
theorem mem_minimalBiInvariant_self (x : X) : x ∈ minimalBiInvariant G x :=
  mem_minimalBiInvariant.2 fun _ hx _ ↦ hx

/-- The minimal bi-invariant subset containing `x` is `G`-bi-invariant. -/
theorem isBiInvariant_minimalBiInvariant (x : X) :
    IsBiInvariant G (minimalBiInvariant G x) := by
  intro g a a' ha ha'
  rw [mem_minimalBiInvariant] at ha ha' ⊢
  intro A hx hA
  exact hA g (ha A hx hA) (ha' A hx hA)

/-- Any `G`-bi-invariant subset containing `x` contains `minimalBiInvariant G x`. -/
theorem minimalBiInvariant_subset {A : Set X} {x : X} (hx : x ∈ A) (hA : IsBiInvariant G A) :
    minimalBiInvariant G x ⊆ A :=
  fun _ hy ↦ mem_minimalBiInvariant.1 hy A hx hA

/-- Explicit set-comprehension characterization of `binaryOrbit`. -/
theorem binaryOrbit_def (x : X) : binaryOrbit G x = {y : X | ∃ g : G, y = bact g x x} :=
  rfl

/-- Characterization of membership in the diagonal orbit `binaryOrbit G x`. -/
theorem mem_binaryOrbit_iff {x y : X} : y ∈ binaryOrbit G x ↔ ∃ g : G, y = bact g x x :=
  Iff.rfl

/-- Every point belongs to its own diagonal orbit. -/
theorem mem_binaryOrbit_self (x : X) : x ∈ binaryOrbit G x :=
  ⟨1, (one_bact x x).symm⟩

/-- The diagonal orbit `binaryOrbit G x` coincides with the binary saturation of `{x}`. -/
theorem binaryOrbit_eq_binarySaturation_singleton (x : X) :
    binaryOrbit G x = binarySaturation G {x} := by
  ext y
  simp [binaryOrbit_def, binarySaturation_def]

/-- The diagonal orbit `binaryOrbit G x` is always contained in `minimalBiInvariant G x`. -/
theorem binaryOrbit_subset_minimalBiInvariant (x : X) :
    binaryOrbit G x ⊆ minimalBiInvariant G x := by
  rintro y ⟨g, rfl⟩
  exact isBiInvariant_minimalBiInvariant x g
    (mem_minimalBiInvariant_self x) (mem_minimalBiInvariant_self x)

end

end MinimalAndDiagonal

section DistributiveOrbits

section

variable {G : Type*} [Group G] {X : Type*} [BinaryAction G X] [IsDistributiveBinaryAction G X]

/-- In a distributive binary `G`-space, applying `bact g⁻¹` diagonally to `bact g x x` returns
`x`. -/
@[simp]
theorem bact_inv_diag_bact_diag (g : G) (x : X) :
    bact g⁻¹ (bact g x x) (bact g x x) = x := by
  rw [bact_dist, bact_inv_bact]

/-- In a distributive binary `G`-space, each diagonal orbit `binaryOrbit G x` is
`G`-bi-invariant. -/
theorem isBiInvariant_binaryOrbit (x : X) : IsBiInvariant G (binaryOrbit G x) := by
  rintro k y z ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
  refine ⟨g₁ * k * (g₁⁻¹ * g₂), ?_⟩
  have hrep : bact g₂ x x = bact g₁ x (bact (g₁⁻¹ * g₂) x x) := by
    rw [← mul_bact, mul_inv_cancel_left]
  rw [hrep, bact_dist, ← mul_bact, ← mul_bact, mul_assoc]

/-- In a distributive binary `G`-space, the diagonal orbit `binaryOrbit G x` equals the minimal
bi-invariant subset `minimalBiInvariant G x`. -/
theorem binaryOrbit_eq_minimalBiInvariant (x : X) :
    binaryOrbit G x = minimalBiInvariant G x :=
  Subset.antisymm (binaryOrbit_subset_minimalBiInvariant x)
    (minimalBiInvariant_subset (mem_binaryOrbit_self x) (isBiInvariant_binaryOrbit x))

/-- Symmetry of diagonal orbit membership: `y ∈ binaryOrbit G x` implies `x ∈ binaryOrbit G y`. -/
theorem mem_binaryOrbit_comm {x y : X} (h : y ∈ binaryOrbit G x) : x ∈ binaryOrbit G y := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g⁻¹, (bact_inv_diag_bact_diag g x).symm⟩

/-- Transitivity of diagonal orbit membership. -/
theorem binaryOrbit_eq_of_mem {x y : X} (h : y ∈ binaryOrbit G x) :
    binaryOrbit G y = binaryOrbit G x := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨g, rfl⟩
    exact isBiInvariant_binaryOrbit x g h h
  · have hx : x ∈ binaryOrbit G y := mem_binaryOrbit_comm h
    rintro z ⟨g, rfl⟩
    exact isBiInvariant_binaryOrbit y g hx hx

/-- Two points in a distributive binary `G`-space have the same diagonal orbit if and only if one
lies in the orbit of the other. -/
theorem binaryOrbit_eq_iff {x y : X} :
    binaryOrbit G x = binaryOrbit G y ↔ y ∈ binaryOrbit G x :=
  ⟨fun h ↦ h ▸ mem_binaryOrbit_self y, fun h ↦ (binaryOrbit_eq_of_mem h).symm⟩

end

/-- The orbit equivalence relation on a distributive binary `G`-space `X`. -/
@[expose]
def binaryOrbitRel (G X : Type*) [Group G] [BinaryAction G X] [IsDistributiveBinaryAction G X] :
    Setoid X where
  r x y := y ∈ binaryOrbit G x
  iseqv :=
    { refl := mem_binaryOrbit_self
      symm := mem_binaryOrbit_comm
      trans := fun hxy hyz ↦ by
        rwa [← binaryOrbit_eq_of_mem hxy] }

@[simp]
theorem binaryOrbitRel_apply {G X : Type*} [Group G] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] (x y : X) :
    binaryOrbitRel G X x y ↔ y ∈ binaryOrbit G x :=
  Iff.rfl

/-- The **orbit space** $X \mid G$ of a distributive binary `G`-space `X`. -/
abbrev BinaryOrbitQuotient (G X : Type*) [Group G] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] :=
  Quotient (binaryOrbitRel G X)

end DistributiveOrbits

section OrbitTopology

/-- The natural quotient projection $\pi_X : X \to X \mid G$ onto the binary orbit space. -/
@[expose]
def binaryOrbitProj (G X : Type*) [Group G] [TopologicalSpace X] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] : C(X, BinaryOrbitQuotient G X) :=
  ⟨Quotient.mk (binaryOrbitRel G X), continuous_quotient_mk'⟩

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X]
  [BinaryAction G X] [IsDistributiveBinaryAction G X]

/-- Evaluation of `binaryOrbitProj` as a quotient class. -/
theorem binaryOrbitProj_apply (x : X) :
    binaryOrbitProj G X x = Quotient.mk (binaryOrbitRel G X) x :=
  rfl

/-- Surjectivity of the binary orbit projection. -/
theorem surjective_binaryOrbitProj : Function.Surjective (binaryOrbitProj G X) :=
  Quot.mk_surjective

/-- Characterization of equality in `BinaryOrbitQuotient G X`. -/
theorem binaryOrbitProj_eq_iff {x y : X} :
    binaryOrbitProj G X x = binaryOrbitProj G X y ↔ ∃ g : G, y = bact g x x :=
  Quotient.eq (r := binaryOrbitRel G X)

@[simp]
theorem binaryOrbitProj_bact_diag (g : G) (x : X) :
    binaryOrbitProj G X (bact g x x) = binaryOrbitProj G X x :=
  binaryOrbitProj_eq_iff.2 ⟨g⁻¹, (bact_inv_diag_bact_diag g x).symm⟩

/-- The orbit projection $\pi_X : X \to X \mid G$ is a topological quotient map. -/
theorem isQuotientMap_binaryOrbitProj : IsQuotientMap (binaryOrbitProj G X) :=
  isQuotientMap_quotient_mk'

end OrbitTopology

section OpenQuotient

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace G] [TopologicalSpace X]
  [BinaryAction G X] [ContinuousBinaryAction G X] [IsDistributiveBinaryAction G X]

/-- In a distributive continuous binary `G`-space, the diagonal translation `x ↦ bact g x x` is
a homeomorphism with inverse `x ↦ bact g⁻¹ x x`, without requiring continuous inversion on `G`. -/
@[expose]
def BinaryAction.diagHomeomorph (g : G) : X ≃ₜ X where
  toFun x := bact g x x
  invFun x := bact g⁻¹ x x
  left_inv x := bact_inv_diag_bact_diag g x
  right_inv x := by
    have h := bact_inv_diag_bact_diag g⁻¹ x
    rwa [inv_inv] at h
  continuous_toFun := continuous_diag_bact_left g
  continuous_invFun := continuous_diag_bact_left g⁻¹

@[simp]
theorem BinaryAction.diagHomeomorph_apply (g : G) (x : X) :
    diagHomeomorph (G := G) g x = bact g x x :=
  rfl

@[simp]
theorem BinaryAction.diagHomeomorph_symm_apply (g : G) (x : X) :
    (diagHomeomorph (G := G) g).symm x = bact g⁻¹ x x :=
  rfl

/-- Preimage of the orbit saturation of `U : Set X` equals the union of diagonal translates
`diagHomeomorph g '' U`. -/
theorem preimage_image_binaryOrbitProj (U : Set X) :
    binaryOrbitProj G X ⁻¹' (binaryOrbitProj G X '' U) =
      ⋃ g : G, diagHomeomorph (G := G) g '' U := by
  ext y
  simp only [mem_preimage, mem_image, binaryOrbitProj_eq_iff, mem_iUnion, diagHomeomorph_apply]
  constructor
  · rintro ⟨x, hxU, g, rfl⟩
    exact ⟨g, x, hxU, rfl⟩
  · rintro ⟨g, x, hxU, rfl⟩
    exact ⟨x, hxU, g, rfl⟩

/-- The orbit projection $\pi_X : X \to X \mid G$ of a distributive continuous binary `G`-space
is an open map. -/
theorem isOpenMap_binaryOrbitProj : IsOpenMap (binaryOrbitProj G X) := by
  intro U hU
  rw [isOpen_coinduced]
  change IsOpen (binaryOrbitProj G X ⁻¹' (binaryOrbitProj G X '' U))
  rw [preimage_image_binaryOrbitProj]
  exact isOpen_iUnion fun g ↦ (diagHomeomorph (G := G) g).isOpenMap U hU

/-- The orbit projection $\pi_X : X \to X \mid G$ is an open quotient map. -/
theorem isOpenQuotientMap_binaryOrbitProj : IsOpenQuotientMap (binaryOrbitProj G X) :=
  ⟨surjective_binaryOrbitProj, (binaryOrbitProj G X).continuous, isOpenMap_binaryOrbitProj⟩

end OpenQuotient

section OrbitMap

namespace BinaryActionHom

variable {G : Type*} [Group G] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
  [IsDistributiveBinaryAction G X] [IsDistributiveBinaryAction G Y]
  [IsDistributiveBinaryAction G Z]

/-- The continuous map $f^* : X \mid G \to Y \mid G$ on binary orbit spaces induced by a
continuous bi-equivariant map `f : BinaryActionHom G X Y`. -/
@[expose]
def orbitMap (f : BinaryActionHom G X Y) :
    C(BinaryOrbitQuotient G X, BinaryOrbitQuotient G Y) where
  toFun := Quotient.map' f fun x y hxy ↦ by
    rcases hxy with ⟨g, rfl⟩
    exact ⟨g, f.map_bact g x x⟩
  continuous_toFun := f.continuous.quotient_map' _

@[simp]
theorem orbitMap_mk (f : BinaryActionHom G X Y) (x : X) :
    f.orbitMap (Quotient.mk (binaryOrbitRel G X) x) = Quotient.mk (binaryOrbitRel G Y) (f x) :=
  rfl

/-- Applying `orbitMap` commutes with the projections `binaryOrbitProj`. -/
theorem orbitMap_apply_proj (f : BinaryActionHom G X Y) (x : X) :
    f.orbitMap (binaryOrbitProj G X x) = binaryOrbitProj G Y (f x) :=
  rfl

/-- Composition form of the naturality of `BinaryActionHom.orbitMap`. -/
theorem orbitMap_comp_proj (f : BinaryActionHom G X Y) :
    f.orbitMap.comp (binaryOrbitProj G X) = (binaryOrbitProj G Y).comp f.toContinuousMap :=
  rfl

@[simp]
theorem orbitMap_id :
    (id G X).orbitMap = ContinuousMap.id (BinaryOrbitQuotient G X) := by
  ext ⟨x⟩
  rfl

@[simp]
theorem orbitMap_comp (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y) :
    (g.comp f).orbitMap = g.orbitMap.comp f.orbitMap := by
  ext ⟨x⟩
  rfl

/-- Uniqueness of the orbit-space map induced by `f`. -/
theorem orbitMap_unique (f : BinaryActionHom G X Y)
    {φ : C(BinaryOrbitQuotient G X, BinaryOrbitQuotient G Y)}
    (hφ : ∀ x : X, φ (binaryOrbitProj G X x) = binaryOrbitProj G Y (f x)) :
    φ = f.orbitMap := by
  ext ⟨x⟩
  exact hφ x

end BinaryActionHom

end OrbitMap

section CommutativeDiagonal

/-- For a commutative group `G` acting binarily and distributively on `X`, the diagonal formula
`g • x := bact g x x` defines a left unary `MulAction G X`. -/
@[expose, implicit_reducible]
def BinaryAction.binaryDiagMulAction (G X : Type*) [CommGroup G] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] : MulAction G X where
  smul g x := bact g x x
  one_smul x := one_bact x x
  mul_smul g h x := by
    change bact (g * h) x x = bact g (bact h x x) (bact h x x)
    rw [bact_dist g h x x x, ← mul_bact, mul_comm h g]

@[simp]
theorem BinaryAction.binaryDiagMulAction_smul (G X : Type*) [CommGroup G] [BinaryAction G X]
    [IsDistributiveBinaryAction G X] (g : G) (x : X) :
    @SMul.smul G X (binaryDiagMulAction G X).toSMul g x = bact g x x :=
  rfl

/-- Joint continuity of the diagonal unary action `binaryDiagMulAction` for a continuous
distributive binary action of a commutative group. -/
theorem BinaryAction.continuousSMul_binaryDiagMulAction (G X : Type*) [CommGroup G]
    [TopologicalSpace G] [TopologicalSpace X] [BinaryAction G X] [ContinuousBinaryAction G X]
    [IsDistributiveBinaryAction G X] :
    @ContinuousSMul G X (binaryDiagMulAction G X).toSMul _ _ :=
  let _ := binaryDiagMulAction G X
  ⟨continuous_diag_bact⟩

/-- For a commutative group `G` and distributive binary `G`-space `X`, the binary orbit space
$X \mid G$ is canonically homeomorphic to the unary orbit quotient $X / G$ of
`BinaryAction.binaryDiagMulAction G X`. -/
@[expose]
def binaryOrbitQuotientHomeomorphDiagQuotient (G X : Type*) [CommGroup G] [TopologicalSpace X]
    [BinaryAction G X] [IsDistributiveBinaryAction G X] :
    BinaryOrbitQuotient G X ≃ₜ
      @MulAction.orbitRel.Quotient G X _ (binaryDiagMulAction G X) where
  toFun := @Quotient.map' X X (binaryOrbitRel G X)
    (@MulAction.orbitRel G X _ (binaryDiagMulAction G X)) (fun x ↦ x)
    fun x y ⟨g, hg⟩ ↦ ⟨g⁻¹, by
      change bact g⁻¹ y y = x
      rw [hg, bact_inv_diag_bact_diag]⟩
  invFun := @Quotient.map' X X (@MulAction.orbitRel G X _ (binaryDiagMulAction G X))
    (binaryOrbitRel G X) (fun x ↦ x)
    fun x y ⟨g, hg⟩ ↦ ⟨g⁻¹, by
      have hg' : bact g y y = x := hg
      rw [← hg', bact_inv_diag_bact_diag]⟩
  left_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  right_inv x := Quotient.inductionOn' x fun _ ↦ rfl
  continuous_toFun := (continuous_id : Continuous (fun x : X ↦ x)).quotient_map' _
  continuous_invFun := (continuous_id : Continuous (fun x : X ↦ x)).quotient_map' _

@[simp]
theorem binaryOrbitQuotientHomeomorphDiagQuotient_mk (G X : Type*) [CommGroup G]
    [TopologicalSpace X] [BinaryAction G X] [IsDistributiveBinaryAction G X] (x : X) :
    binaryOrbitQuotientHomeomorphDiagQuotient G X (Quotient.mk (binaryOrbitRel G X) x) =
      @Quotient.mk X (@MulAction.orbitRel G X _ (binaryDiagMulAction G X)) x :=
  rfl

@[simp]
theorem binaryOrbitQuotientHomeomorphDiagQuotient_symm_mk (G X : Type*) [CommGroup G]
    [TopologicalSpace X] [BinaryAction G X] [IsDistributiveBinaryAction G X] (x : X) :
    (binaryOrbitQuotientHomeomorphDiagQuotient G X).symm
        (@Quotient.mk X (@MulAction.orbitRel G X _ (binaryDiagMulAction G X)) x) =
      Quotient.mk (binaryOrbitRel G X) x :=
  rfl

end CommutativeDiagonal

section Witnesses

/-- In the non-unary distributive binary `ℝˣ`-space `(ℝ, affineCenter ℝˣ ℝ)`, every orbit is a
singleton and the binary orbit space `ℝ | ℝˣ` is homeomorphic to `ℝ`. -/
@[expose]
noncomputable def binaryOrbitQuotientAffineCenterReal :
    @BinaryOrbitQuotient ℝˣ ℝ _ (BinaryAction.affineCenter ℝˣ ℝ)
      (BinaryAction.isDistributiveBinaryAction_affineCenter ℝˣ ℝ) ≃ₜ ℝ :=
  let _ := BinaryAction.affineCenter ℝˣ ℝ
  let _ := BinaryAction.isDistributiveBinaryAction_affineCenter ℝˣ ℝ
  { toFun := Quotient.lift (fun x ↦ x) fun x y ⟨u, hy⟩ ↦ by
      simpa [BinaryAction.bact_affineCenter] using hy.symm
    invFun := Quotient.mk (binaryOrbitRel ℝˣ ℝ)
    left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
    right_inv _ := rfl
    continuous_toFun := continuous_id.quotient_lift _
    continuous_invFun := continuous_quotient_mk' }

@[simp]
theorem binaryOrbitQuotientAffineCenterReal_mk (x : ℝ) :
    binaryOrbitQuotientAffineCenterReal
      (@Quotient.mk ℝ (@binaryOrbitRel ℝˣ ℝ _ (BinaryAction.affineCenter ℝˣ ℝ)
        (BinaryAction.isDistributiveBinaryAction_affineCenter ℝˣ ℝ)) x) = x :=
  rfl

@[simp]
theorem binaryOrbitQuotientAffineCenterReal_symm_apply (x : ℝ) :
    binaryOrbitQuotientAffineCenterReal.symm x =
      @Quotient.mk ℝ (@binaryOrbitRel ℝˣ ℝ _ (BinaryAction.affineCenter ℝˣ ℝ)
        (BinaryAction.isDistributiveBinaryAction_affineCenter ℝˣ ℝ)) x :=
  rfl

private def nonDistributiveBact (g : ℤˣ) (x x' : Fin 3) : Fin 3 :=
  if g = 1 then x'
  else if x = 0 then (if x' = 0 then 1 else if x' = 1 then 0 else x')
  else if x = 1 then (if x' = 0 then 2 else if x' = 2 then 0 else x')
  else x'

/-- Sharpness witness: distributivity cannot be dropped from `isBiInvariant_binaryOrbit`. There
exists a finite group `G = ℤˣ` acting binarily (non-distributively) on `Fin 3` such that
`binaryOrbit G 0` is not `G`-bi-invariant. -/
theorem not_isBiInvariant_binaryOrbit_of_not_distributive :
    ∃ (inst : BinaryAction ℤˣ (Fin 3)),
      ¬ @IsDistributiveBinaryAction ℤˣ (Fin 3) _ inst ∧
      ¬ @IsBiInvariant ℤˣ _ (Fin 3) inst (@binaryOrbit ℤˣ _ (Fin 3) inst 0) := by
  let inst : BinaryAction ℤˣ (Fin 3) :=
    { bact := nonDistributiveBact
      one_bact' := fun x x' ↦ by simp [nonDistributiveBact]
      mul_bact' := fun g h x x' ↦ by
        rcases Int.units_eq_one_or g with rfl | rfl <;>
          rcases Int.units_eq_one_or h with rfl | rfl <;>
          (revert x x'; decide) }
  refine ⟨inst, fun hdist ↦ ?_, fun hbi ↦ ?_⟩
  · have h := @IsDistributiveBinaryAction.bact_dist ℤˣ (Fin 3) _ inst hdist (-1) (-1) 0 0 1
    revert h
    decide
  · have h0 : (0 : Fin 3) ∈ @binaryOrbit ℤˣ _ (Fin 3) inst 0 :=
      @mem_binaryOrbit_self ℤˣ _ (Fin 3) inst 0
    have h1 : (1 : Fin 3) ∈ @binaryOrbit ℤˣ _ (Fin 3) inst 0 :=
      ⟨(-1 : ℤˣ), by decide⟩
    have hmem := hbi (-1 : ℤˣ) h1 h0
    rcases hmem with ⟨g, hg⟩
    rcases Int.units_eq_one_or g with rfl | rfl <;> revert hg <;> decide

end Witnesses

end PaperLib
