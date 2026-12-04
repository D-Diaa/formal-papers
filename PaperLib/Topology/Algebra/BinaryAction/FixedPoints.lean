module

public import PaperLib.Topology.Algebra.BinaryAction.Basic

/-!
# Fixed Points of Binary Group Actions

This module develops the theory of $H$-fixed point subsets and subspaces for binary actions of a
monoid or group `G`. For a subset `H : Set G` (in particular, a subgroup `H : Subgroup G`), the
$H$-fixed point set `PaperLib.binaryFixedPoints G H X` consists of all `x' : X` such that
`PaperLib.BinaryAction.bact h x x' = x'` for every `h ∈ H` and every base point `x : X`.

When `X` is Hausdorff and carries a continuous binary action, `PaperLib.binaryFixedPoints G H X` is
closed (`PaperLib.isClosed_binaryFixedPoints`). Under distributivity it is $G$-bi-invariant and
defines a binary $G$-subspace `PaperLib.binaryFixedPointSubspace G H X`. Any surjective
bi-equivariant map `f : X → Y` sends `X^H` into `Y^H`
(`PaperLib.IsBiEquivariant.mapsTo_binaryFixedPoints`), inducing a bi-equivariant continuous map
`PaperLib.BinaryActionHom.fixedPointMap` between $H$-fixed point subspaces. Without surjectivity,
even continuous bi-equivariant inclusions need not preserve $H$-fixed points, as shown on the
affine-centered real line (`PaperLib.not_mapsTo_binaryFixedPoints_of_not_surjective`).

## Main definitions

- `PaperLib.binaryFixedPoints`: the $H$-fixed point set $X^H$.
- `PaperLib.binaryFixedPointSubspace`: bundled binary `G`-subspace structure on $X^H$ under
  distributivity.
- `PaperLib.BinaryActionHom.fixedPointMap`: restricted bi-equivariant map $f^H : X^H \to Y^H$ for
  a surjective continuous bi-equivariant map.

## Main results

- `PaperLib.mem_binaryFixedPoints_iff`: universal characterization of membership in $X^H$.
- `PaperLib.isClosed_binaryFixedPoints`: closedness of $X^H$ in a Hausdorff continuous binary
  `G`-space.
- `PaperLib.isBiInvariant_binaryFixedPoints`: $G$-bi-invariance of $X^H$ under distributivity.
- `PaperLib.IsBiEquivariant.mapsTo_binaryFixedPoints`,
  `PaperLib.IsBiEquivariant.image_binaryFixedPoints_subset`,
  `PaperLib.IsBiEquivariant.isDistributiveBinaryAction_of_surjective`: pushforward of $H$-fixed
  points and transfer of distributivity under surjective bi-equivariant maps.
- `PaperLib.BinaryActionHom.fixedPointMap_id`, `PaperLib.BinaryActionHom.fixedPointMap_comp`:
  functoriality of $f^H : X^H \to Y^H$.
- `PaperLib.mem_binaryFixedPoints_ofMulAction_of_diag`: under a unary-induced binary action,
  diagonal $H$-fixedness suffices for full $H$-fixedness.
- `PaperLib.not_mapsTo_binaryFixedPoints_of_not_surjective`: sharpness witness showing surjectivity
  is essential for fixed-point preservation.

## References

- P. S. Gevorgyan and A. A. Nazaryan, *On Orbits and Bi-invariant Subsets of Binary G-Spaces*,
  Mathematical Notes 109 (2021), no. 1–2, 38–45, DOI `10.1134/s0001434621010053`.
- P. S. Gevorgyan, *Groups of binary operations and binary G-spaces*, Topology and its Applications
  201 (2016), 18–28, DOI `10.1016/j.topol.2015.12.024`.
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, New York, 1972,
  DOI `10.1016/s0079-8169(08)x6007-6`.
- T. tom Dieck, *Transformation Groups*, Walter de Gruyter, Berlin, 1987,
  DOI `10.1515/9783110858372`.
- R. Engelking, *General Topology*, Sigma Series in Pure Mathematics 6, 2nd ed., Heldermann Verlag,
  Berlin, 1989, ISBN `3-88538-006-4`.
-/

public section

namespace PaperLib

open BinaryAction Set

section FixedPointSet

/-- The **$H$-fixed point set** `X^H = {x' : X | ∀ h ∈ H, ∀ x : X, bact h x x' = x'}` of a
binary `G`-space `X` with respect to a subset `H : Set G` (in particular, a subgroup). -/
@[expose]
def binaryFixedPoints (G : Type*) [Monoid G] (H : Set G) (X : Type*) [BinaryAction G X] :
    Set X :=
  {x' : X | ∀ h ∈ H, ∀ x : X, bact h x x' = x'}

/-- Explicit set-comprehension characterization of `binaryFixedPoints`. -/
theorem binaryFixedPoints_def (G : Type*) [Monoid G] (H : Set G) (X : Type*) [BinaryAction G X] :
    binaryFixedPoints G H X = {x' : X | ∀ h ∈ H, ∀ x : X, bact h x x' = x'} :=
  rfl

/-- Membership characterization for `binaryFixedPoints`. -/
theorem mem_binaryFixedPoints_iff {G : Type*} [Monoid G] {H : Set G} {X : Type*}
    [BinaryAction G X] {x' : X} :
    x' ∈ binaryFixedPoints G H X ↔ ∀ h ∈ H, ∀ x : X, bact h x x' = x' :=
  Iff.rfl

/-- Under a continuous binary action on a Hausdorff space `X`, the $H$-fixed point set `X^H`
is closed. -/
theorem isClosed_binaryFixedPoints (G : Type*) [Monoid G] (H : Set G) (X : Type*)
    [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [BinaryAction G X]
    [ContinuousBinaryAction G X] :
    IsClosed (binaryFixedPoints G H X) := by
  have heq : binaryFixedPoints G H X =
      ⋂ (h : H) (x : X), {x' : X | bact h.1 x x' = x'} := by
    ext x'
    simp [mem_binaryFixedPoints_iff]
  rw [heq]
  exact isClosed_iInter fun h ↦ isClosed_iInter fun x ↦
    isClosed_eq (continuous_bact_right h.1 x) continuous_id

/-- Under a distributive binary action, `binaryFixedPoints G H X` is `G`-bi-invariant. -/
theorem isBiInvariant_binaryFixedPoints (G : Type*) [Monoid G] (H : Set G) (X : Type*)
    [BinaryAction G X] [IsDistributiveBinaryAction G X] :
    IsBiInvariant G (binaryFixedPoints G H X) := by
  intro g a a' ha ha' h hH x
  rw [← bact_dist g h x a a', ha h hH x, ha' h hH x]

/-- Under a distributive binary action, `binaryFixedPoints G H X` forms a `BinarySubspace G X`. -/
@[expose]
def binaryFixedPointSubspace (G : Type*) [Monoid G] (H : Set G) (X : Type*)
    [BinaryAction G X] [IsDistributiveBinaryAction G X] : BinarySubspace G X where
  carrier := binaryFixedPoints G H X
  bact_mem' := isBiInvariant_binaryFixedPoints G H X

@[simp]
theorem coe_binaryFixedPointSubspace (G : Type*) [Monoid G] (H : Set G) (X : Type*)
    [BinaryAction G X] [IsDistributiveBinaryAction G X] :
    (binaryFixedPointSubspace G H X : Set X) = binaryFixedPoints G H X :=
  rfl

/-- Membership characterization for `binaryFixedPointSubspace`. -/
theorem mem_binaryFixedPointSubspace_iff {G : Type*} [Monoid G] {H : Set G} {X : Type*}
    [BinaryAction G X] [IsDistributiveBinaryAction G X] {x' : X} :
    x' ∈ binaryFixedPointSubspace G H X ↔ ∀ h ∈ H, ∀ x : X, bact h x x' = x' :=
  Iff.rfl

/-- Every point of a space equipped with the trivial binary action is `H`-fixed. -/
@[simp]
theorem binaryFixedPoints_trivial (G : Type*) [Monoid G] (H : Set G) (X : Type*) :
    @binaryFixedPoints G _ H X (BinaryAction.trivial G X) = Set.univ := by
  ext x'
  simp [binaryFixedPoints_def]

/-- Characterization of `H`-fixed points for a unary-induced binary action. -/
theorem mem_binaryFixedPoints_ofMulAction_iff {G : Type*} [Monoid G] {H : Set G} {X : Type*}
    [MulAction G X] [Nonempty X] {x' : X} :
    x' ∈ @binaryFixedPoints G _ H X (BinaryAction.ofMulAction G X) ↔ ∀ h ∈ H, h • x' = x' := by
  refine ⟨fun hx h hh ↦ ?_, fun hx h hh _ ↦ hx h hh⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact hx h hh x₀

/-- For a unary-induced binary action, diagonal `H`-fixedness (`∀ h ∈ H, bact h y y = y`)
implies full `H`-fixedness (`y ∈ X^H`). -/
theorem mem_binaryFixedPoints_ofMulAction_of_diag {G : Type*} [Monoid G] {H : Set G} {X : Type*}
    [MulAction G X] {y : X}
    (hy : ∀ h ∈ H, @bact G X _ (BinaryAction.ofMulAction G X) h y y = y) :
    y ∈ @binaryFixedPoints G _ H X (BinaryAction.ofMulAction G X) :=
  fun h hh _ ↦ hy h hh

end FixedPointSet

section SurjectivePushforward

/-- A surjective bi-equivariant map `f : X → Y` carries `X^H` into `Y^H`. -/
theorem IsBiEquivariant.mapsTo_binaryFixedPoints {G : Type*} [Monoid G] (H : Set G)
    {X Y : Type*} [BinaryAction G X] [BinaryAction G Y] {f : X → Y}
    (hf : IsBiEquivariant G f) (hsurj : Function.Surjective f) :
    Set.MapsTo f (binaryFixedPoints G H X) (binaryFixedPoints G H Y) := by
  intro x' hx' h hh y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [← hf h x x', hx' h hh x]

/-- Image inclusion form of `IsBiEquivariant.mapsTo_binaryFixedPoints`. -/
theorem IsBiEquivariant.image_binaryFixedPoints_subset {G : Type*} [Monoid G] (H : Set G)
    {X Y : Type*} [BinaryAction G X] [BinaryAction G Y] {f : X → Y}
    (hf : IsBiEquivariant G f) (hsurj : Function.Surjective f) :
    f '' binaryFixedPoints G H X ⊆ binaryFixedPoints G H Y :=
  (hf.mapsTo_binaryFixedPoints H hsurj).image_subset

/-- A surjective bi-equivariant map transfers distributivity from domain to codomain. -/
theorem IsBiEquivariant.isDistributiveBinaryAction_of_surjective {G : Type*} [Monoid G]
    {X Y : Type*} [BinaryAction G X] [BinaryAction G Y] [IsDistributiveBinaryAction G X]
    {f : X → Y} (hf : IsBiEquivariant G f) (hsurj : Function.Surjective f) :
    IsDistributiveBinaryAction G Y where
  bact_dist g h y y' y'' := by
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨x', rfl⟩ := hsurj y'
    obtain ⟨x'', rfl⟩ := hsurj y''
    rw [← hf h x x', ← hf h x x'', ← hf g (bact h x x') (bact h x x''), bact_dist,
      ← hf g x' x'', ← hf h x (bact g x' x'')]

namespace BinaryActionHom

variable {G : Type*} [Monoid G] {X Y Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [BinaryAction G X] [BinaryAction G Y] [BinaryAction G Z]
  [IsDistributiveBinaryAction G X] [IsDistributiveBinaryAction G Y]
  [IsDistributiveBinaryAction G Z]

/-- The induced continuous bi-equivariant map `f^H : X^H → Y^H` between $H$-fixed point
subspaces of distributive binary `G`-spaces, for a surjective `f : BinaryActionHom G X Y`. -/
@[expose]
def fixedPointMap (H : Set G) (f : BinaryActionHom G X Y) (hsurj : Function.Surjective f) :
    BinaryActionHom G (binaryFixedPointSubspace G H X) (binaryFixedPointSubspace G H Y) :=
  BinarySubspace.codRestrict (f.comp (binaryFixedPointSubspace G H X).subtype)
    (binaryFixedPointSubspace G H Y) fun x ↦
    f.isBiEquivariant.mapsTo_binaryFixedPoints H hsurj x.2

@[simp]
theorem coe_fixedPointMap_apply (H : Set G) (f : BinaryActionHom G X Y)
    (hsurj : Function.Surjective f) (x : binaryFixedPointSubspace G H X) :
    ((f.fixedPointMap H hsurj x : binaryFixedPointSubspace G H Y) : Y) = f x :=
  rfl

@[simp]
theorem fixedPointMap_id (H : Set G) :
    (id G X).fixedPointMap H Function.surjective_id = id G (binaryFixedPointSubspace G H X) := by
  ext x
  rfl

@[simp]
theorem fixedPointMap_comp (H : Set G) (g : BinaryActionHom G Y Z) (f : BinaryActionHom G X Y)
    (hg : Function.Surjective g) (hf : Function.Surjective f) :
    (g.comp f).fixedPointMap H (hg.comp hf) =
      (g.fixedPointMap H hg).comp (f.fixedPointMap H hf) := by
  ext x
  rfl

end BinaryActionHom

end SurjectivePushforward

section Sharpness

/-- Surjectivity is essential for fixed-point pushforward: the continuous `ℤˣ`-bi-equivariant
zero-point inclusion `PUnit → ℝ` into `(ℝ, affineCenter ℤˣ ℝ)` fails to map `PUnit^{univ}` into
`ℝ^{univ}` (which is empty). -/
theorem not_mapsTo_binaryFixedPoints_of_not_surjective :
    let _ := BinaryAction.trivial ℤˣ PUnit
    let _ := BinaryAction.affineCenter ℤˣ ℝ
    ∃ (f : BinaryActionHom ℤˣ PUnit ℝ),
      ¬ Set.MapsTo f (binaryFixedPoints ℤˣ Set.univ PUnit) (binaryFixedPoints ℤˣ Set.univ ℝ) := by
  let _ := BinaryAction.trivial ℤˣ PUnit
  let _ := BinaryAction.affineCenter ℤˣ ℝ
  refine ⟨{ toContinuousMap := ContinuousMap.const PUnit (0 : ℝ)
            map_bact' := fun u _ _ ↦ by
              simp [BinaryAction.bact_affineCenter, BinaryAction.bact_trivial] }, fun h ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ binaryFixedPoints ℤˣ Set.univ ℝ :=
    h (show PUnit.unit ∈ binaryFixedPoints ℤˣ Set.univ PUnit from fun _ _ _ ↦ rfl)
  have heq := h0 (-1 : ℤˣ) (Set.mem_univ _) 1
  simp only [bact_affineCenter, Units.smul_def, Units.val_neg, Units.val_one] at heq
  norm_num at heq

end Sharpness

end PaperLib
