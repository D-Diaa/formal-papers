/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homotopy.OrbitCategory

/-!
# Isovariant Maps, Isotropy Strata, and Fixed-Point Complements

This module develops *isovariant* homotopy theory for topological $G$-spaces, where equivariant maps
and homotopies preserve exact point stabilizers ($G_{f(x)} = G_x$ and $G_{F(t, x)} = G_x$). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). We establish the four-way `List.TFAE` characterization of isovariance, automatic
isovariance into free $G$-spaces, closure of bundled continuous isovariant maps
(`PaperLib.IsovariantMap`), homotopies (`PaperLib.IsovariantHomotopy`,
`PaperLib.IsovariantHomotopic`), homotopy classes (`PaperLib.IsovariantHomotopyClasses`), and
homotopy equivalences (`PaperLib.IsovariantHomotopyEquiv`), functorial restrictions to exact
isotropy strata $X_{(H)}$ (`PaperLib.MulAction.isotropyStratum`) and fixed-point complements
$X \setminus X^H$ (`PaperLib.MulAction.fixedPointCompl`), and `[Nontrivial]` separating witnesses
under sign reflection of $\mathbb{Z}/2\mathbb{Z}$ on $\mathbb{R}$.

## Main definitions

* `PaperLib.MulAction.IsIsovariant`, `PaperLib.EquivariantMap.IsIsovariant`: unbundled and bundled
  isovariance predicates requiring $G_{f(x)} = G_x$.
* `PaperLib.IsovariantMap`, `PaperLib.IsovariantHomotopy`, `PaperLib.IsovariantHomotopic`,
  `PaperLib.IsovariantHomotopyClasses`, `PaperLib.IsovariantHomotopyEquiv`: bundled continuous
  $G$-isovariant maps, homotopies, homotopy relation, homotopy classes, and homotopy equivalences.
* `PaperLib.MulAction.isotropyStratum`, `PaperLib.IsovariantMap.isotropyStratumMap`,
  `PaperLib.IsovariantHomotopy.isotropyStratumHomotopy`,
  `PaperLib.IsovariantHomotopyEquiv.isotropyStratumHomotopyEquiv`: exact isotropy strata $X_{(H)}$
  and induced functorial restrictions.
* `PaperLib.MulAction.fixedPointCompl`, `PaperLib.IsovariantMap.fixedPointComplMap`,
  `PaperLib.IsovariantHomotopy.fixedPointComplHomotopy`,
  `PaperLib.IsovariantHomotopyEquiv.fixedPointComplHomotopyEquiv`: fixed-point complements
  $X \setminus X^H$ and induced functorial restrictions.
* `PaperLib.MulAction.SignReflectReal.scaleTwoHomeomorph`,
  `PaperLib.MulAction.SignReflectReal.constZeroEquivariantMap`,
  `PaperLib.MulAction.SignReflectReal.constZeroEquivariantHomotopyEquiv`,
  `PaperLib.MulAction.SignReflectReal.negIsovariantMap`: separating witnesses on `SignReflectReal`.

## Main results

* `PaperLib.EquivariantMap.stabilizer_le`, `PaperLib.EquivariantMap.isIsovariant_iff_smul_eq_iff`,
  `PaperLib.EquivariantMap.isIsovariant_iff_injOn_orbit`,
  `PaperLib.EquivariantMap.isIsovariant_iff_mem_fixedPoints_iff`,
  `PaperLib.EquivariantMap.isIsovariant_tfae`: four-way characterization of isovariance.
* `PaperLib.EquivariantHomeomorph.isIsovariant`,
  `PaperLib.EquivariantMap.isIsovariant_of_isFreeAction`,
  `PaperLib.EquivariantMap.toIsovariantMapOfFree`,
  `PaperLib.EquivariantHomotopy.toIsovariantHomotopyOfFree`: automatic isovariance for
  equivariant homeomorphisms and maps or homotopies into free $G$-spaces.
* `PaperLib.IsovariantHomotopyClasses.equivOfHomotopyEquivLeft`,
  `PaperLib.IsovariantHomotopyClasses.equivOfHomotopyEquivRight`: induced class bijections.
* `PaperLib.MulAction.SignReflectReal.isBredonWeakEquiv_constZero`,
  `PaperLib.MulAction.SignReflectReal.not_isIsovariant_constZero`,
  `PaperLib.MulAction.SignReflectReal.nonempty_equivariantHomotopyEquiv_fixedPoints_top`,
  `PaperLib.MulAction.SignReflectReal.isEmpty_isovariantHomotopyEquiv_fixedPoints_top`,
  `PaperLib.MulAction.SignReflectReal.not_isovariantHomotopic_id_neg`,
  `PaperLib.MulAction.exists_nontrivial_isIsovariant`,
  `PaperLib.MulAction.exists_nontrivial_not_isIsovariant`: `[Nontrivial]` separating witnesses.

## References

* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, Walter de Gruyter,
  Berlin, 1987, Ch. I (§1) and Ch. II (§1), ISBN 3-11-009745-1.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 0, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

isovariant map, isovariant homotopy, isotropy stratum, fixed-point complement, group action
-/

open Topology
open _root_.MulAction (SignReflectReal stabilizer mem_stabilizer_iff orbit fixedPoints
  mem_fixedPoints_subgroup_iff_le_stabilizer)
open _root_.MulAction.SignReflectReal (homeomorphReal smul_val)
open scoped unitInterval ContinuousMap

public section

namespace PaperLib

/-! ### 1. Isovariant Maps, Four-Way Characterization, and Free-Target Automaticity -/

namespace MulAction

section Unbundled

variable (G : Type*) {X Y Z : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- An unbundled map `f : X → Y` between `G`-sets is `G`-isovariant if it is `G`-equivariant and
preserves exact stabilizer subgroups (`G_{f(x)} = G_x` for all `x : X`). -/
def IsIsovariant (f : X → Y) : Prop :=
  (∀ (g : G) (x : X), f (g • x) = g • f x) ∧
    ∀ x : X, stabilizer G (f x) = stabilizer G x

/-- Unfolding characterization of unbundled `PaperLib.MulAction.IsIsovariant G f`. -/
@[grind =]
theorem isIsovariant_iff {f : X → Y} :
    IsIsovariant G f ↔
      (∀ (g : G) (x : X), f (g • x) = g • f x) ∧
        ∀ x : X, stabilizer G (f x) = stabilizer G x :=
  Iff.rfl

variable {G}

namespace IsIsovariant

/-- The identity map on `X` is `G`-isovariant. -/
theorem id : IsIsovariant G (_root_.id : X → X) := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- Composition of `G`-isovariant maps is `G`-isovariant. -/
theorem comp {g : Y → Z} {f : X → Y}
    (hg : IsIsovariant G g) (hf : IsIsovariant G f) : IsIsovariant G (g ∘ f) :=
  ⟨fun a x ↦ by simp only [Function.comp_apply, hf.1 a x, hg.1 a (f x)],
    fun x ↦ (hg.2 (f x)).trans (hf.2 x)⟩

end IsIsovariant

end Unbundled

end MulAction

section EquivariantCharacterizations

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

namespace EquivariantMap

/-- Every `G`-equivariant map `f : EquivariantMap G X Y` satisfies `G_x ≤ G_{f(x)}`. -/
theorem stabilizer_le (f : EquivariantMap G X Y) (x : X) :
    stabilizer G x ≤ stabilizer G (f x) := by
  intro g hg
  rw [mem_stabilizer_iff] at hg ⊢
  rw [← f.map_smul, hg]

/-- A bundled `G`-equivariant continuous map `f : EquivariantMap G X Y` is isovariant if it
preserves exact stabilizers `MulAction.stabilizer G (f x) = MulAction.stabilizer G x` everywhere. -/
@[expose]
def IsIsovariant (f : EquivariantMap G X Y) : Prop :=
  ∀ x : X, stabilizer G (f x) = stabilizer G x

/-- Unfolding characterization of `PaperLib.EquivariantMap.IsIsovariant f`. -/
@[grind =]
theorem isIsovariant_iff (f : EquivariantMap G X Y) :
    IsIsovariant f ↔ ∀ x : X, stabilizer G (f x) = stabilizer G x :=
  Iff.rfl

/-- Bridge between `PaperLib.EquivariantMap.IsIsovariant` and unbundled
`PaperLib.MulAction.IsIsovariant`. -/
theorem isIsovariant_iff_mulAction (f : EquivariantMap G X Y) :
    IsIsovariant f ↔ MulAction.IsIsovariant G f :=
  ⟨fun hf ↦ ⟨f.map_smul, hf⟩, fun hf ↦ hf.2⟩

/-- Pointwise fixing characterization of isovariance: `f` is isovariant if and only if
`g • f x = f x ↔ g • x = x` for all `g : G` and `x : X`. -/
theorem isIsovariant_iff_smul_eq_iff (f : EquivariantMap G X Y) :
    IsIsovariant f ↔ ∀ (g : G) (x : X), g • f x = f x ↔ g • x = x := by
  rw [isIsovariant_iff]
  refine ⟨fun hf g x ↦ ?_, fun hf x ↦ ?_⟩
  · simpa only [mem_stabilizer_iff] using SetLike.ext_iff.mp (hf x) g
  · ext g
    simpa only [mem_stabilizer_iff] using hf g x

/-- Orbit-injectivity characterization of isovariance: `f` is isovariant if and only if `f` is
injective on every orbit `MulAction.orbit G x`. -/
theorem isIsovariant_iff_injOn_orbit (f : EquivariantMap G X Y) :
    IsIsovariant f ↔ ∀ x : X, Set.InjOn f (orbit G x) := by
  rw [isIsovariant_iff_smul_eq_iff]
  refine ⟨fun hf x y₁ hy₁ y₂ hy₂ hfg ↦ ?_, fun hinj g x ↦ ⟨fun hgfx ↦ ?_, fun hgx ↦ ?_⟩⟩
  · rcases hy₁ with ⟨g₁, rfl⟩
    rcases hy₂ with ⟨g₂, rfl⟩
    have hfix : (g₂⁻¹ * g₁) • f x = f x := by
      rw [mul_smul, inv_smul_eq_iff, ← f.map_smul, ← f.map_smul, hfg]
    have hx : (g₂⁻¹ * g₁) • x = x := (hf (g₂⁻¹ * g₁) x).mp hfix
    rwa [mul_smul, inv_smul_eq_iff] at hx
  · exact hinj x ⟨g, rfl⟩ ⟨1, one_smul G x⟩ (by rw [f.map_smul, hgfx])
  · rw [← f.map_smul, hgx]

/-- Subgroup fixed-point characterization of isovariance: `f` is isovariant if and only if
`f x ∈ Y^H ↔ x ∈ X^H` for every subgroup `H ≤ G` and every `x : X`. -/
theorem isIsovariant_iff_mem_fixedPoints_iff (f : EquivariantMap G X Y) :
    IsIsovariant f ↔
      ∀ (H : Subgroup G) (x : X),
        f x ∈ fixedPoints H Y ↔ x ∈ fixedPoints H X := by
  rw [isIsovariant_iff]
  refine ⟨fun hf H x ↦ ?_, fun hfp x ↦ le_antisymm ?_ (stabilizer_le f x)⟩
  · rw [mem_fixedPoints_subgroup_iff_le_stabilizer,
      mem_fixedPoints_subgroup_iff_le_stabilizer, hf x]
  · have hmem : f x ∈ fixedPoints (stabilizer G (f x)) Y :=
      mem_fixedPoints_subgroup_iff_le_stabilizer.mpr le_rfl
    exact mem_fixedPoints_subgroup_iff_le_stabilizer.mp ((hfp _ x).mp hmem)

/-- Four-way `List.TFAE` characterization of isovariance for `f : EquivariantMap G X Y`. -/
theorem isIsovariant_tfae (f : EquivariantMap G X Y) :
    List.TFAE
      [IsIsovariant f,
        ∀ (g : G) (x : X), g • f x = f x ↔ g • x = x,
        ∀ x : X, Set.InjOn f (orbit G x),
        ∀ (H : Subgroup G) (x : X),
          f x ∈ fixedPoints H Y ↔ x ∈ fixedPoints H X] := by
  refine List.tfae_of_forall (b := IsIsovariant f) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isIsovariant_iff_smul_eq_iff f).symm
  · exact (isIsovariant_iff_injOn_orbit f).symm
  · exact (isIsovariant_iff_mem_fixedPoints_iff f).symm

namespace IsIsovariant

/-- The identity `EquivariantMap` on `X` is isovariant. -/
protected theorem id : EquivariantMap.IsIsovariant (_root_.EquivariantMap.id G X) :=
  fun _ ↦ rfl

/-- Isovariance of `EquivariantMap`s is closed under composition. -/
theorem comp {g : EquivariantMap G Y Z} {f : EquivariantMap G X Y}
    (hg : EquivariantMap.IsIsovariant g) (hf : EquivariantMap.IsIsovariant f) :
    EquivariantMap.IsIsovariant (g.comp f) :=
  fun x ↦ (hg (f x)).trans (hf x)

end IsIsovariant

/-- Automatic isovariance into a free `G`-space: if `IsFreeAction G Y` holds, then every
`f : EquivariantMap G X Y` is automatically isovariant. -/
theorem isIsovariant_of_isFreeAction (f : EquivariantMap G X Y)
    (hfree : IsFreeAction G Y) : IsIsovariant f := by
  rw [isIsovariant_iff_smul_eq_iff]
  intro g x
  refine ⟨fun hgf ↦ ?_, fun hgx ↦ by rw [← f.map_smul, hgx]⟩
  rw [hfree.eq_one_of_smul_eq hgf, one_smul]

end EquivariantMap

namespace EquivariantHomeomorph

/-- Every `EquivariantHomeomorph` is automatically isovariant. -/
theorem isIsovariant (e : EquivariantHomeomorph G X Y) :
    EquivariantMap.IsIsovariant e.toEquivariantMap :=
  TauCeti.MulAction.stabilizer_eq_of_injective e.toEquivariantMap e.toHomeomorph.injective
    e.toEquivariantMap.map_smul

end EquivariantHomeomorph

end EquivariantCharacterizations

/-! ### 2. Bundled Continuous Isovariant Maps -/

/-- A bundled continuous `G`-isovariant map `X → Y`, i.e., an `EquivariantMap G X Y` preserving
exact stabilizers `MulAction.stabilizer G (f x) = MulAction.stabilizer G x` everywhere. -/
structure IsovariantMap (G X Y : Type*) [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] extends EquivariantMap G X Y where
  /-- Exact preservation of point stabilizers under `toEquivariantMap`. -/
  stabilizer_eq' : ∀ x : X, stabilizer G (toEquivariantMap x) = stabilizer G x

namespace IsovariantMap

section Basic

variable {G X Y Z W : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  [MulAction G X] [MulAction G Y] [MulAction G Z] [MulAction G W]

/-- `FunLike` coercion of `PaperLib.IsovariantMap G X Y` to functions `X → Y`. -/
instance instFunLike : FunLike (IsovariantMap G X Y) X Y where
  coe φ := ⇑φ.toEquivariantMap
  coe_injective φ₁ φ₂ h := by
    cases φ₁; cases φ₂; congr
    exact DFunLike.coe_injective h

/-- Every `PaperLib.IsovariantMap` belongs to `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (IsovariantMap G X Y) X Y where
  map_continuous φ := φ.toEquivariantMap.continuous

/-- Every `PaperLib.IsovariantMap` belongs to `MulActionHomClass`. -/
instance instMulActionHomClass : MulActionHomClass (IsovariantMap G X Y) G X Y where
  map_smulₛₗ φ := φ.toEquivariantMap.map_smul

/-- Pointwise extensionality for `PaperLib.IsovariantMap`. -/
@[ext]
theorem ext {φ₁ φ₂ : IsovariantMap G X Y} (h : ∀ x : X, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  DFunLike.ext φ₁ φ₂ h

/-- Coercion of `φ.toEquivariantMap` agrees with coercion of `φ`. -/
@[simp, grind =]
theorem coe_toEquivariantMap (φ : IsovariantMap G X Y) : ⇑φ.toEquivariantMap = ⇑φ := rfl

/-- Evaluating `⟨f, hf⟩` at `x` returns `f x`. -/
@[simp, grind =]
theorem mk_apply (f : _root_.EquivariantMap G X Y)
    (hf : EquivariantMap.IsIsovariant f) (x : X) :
    (⟨f, hf⟩ : IsovariantMap G X Y) x = f x := rfl

/-- Continuity of a bundled `PaperLib.IsovariantMap`. -/
@[fun_prop]
protected theorem continuous (φ : IsovariantMap G X Y) : Continuous φ :=
  φ.toEquivariantMap.continuous

/-- `G`-equivariance of a bundled `PaperLib.IsovariantMap`. -/
@[grind =]
theorem map_smul (φ : IsovariantMap G X Y) (g : G) (x : X) : φ (g • x) = g • φ x :=
  φ.toEquivariantMap.map_smul g x

/-- Exact stabilizer preservation `G_{φ(x)} = G_x` for `φ : PaperLib.IsovariantMap G X Y`. -/
@[simp, grind =]
theorem stabilizer_apply (φ : IsovariantMap G X Y) (x : X) :
    stabilizer G (φ x) = stabilizer G x :=
  φ.stabilizer_eq' x

/-- The underlying `EquivariantMap` of `φ : PaperLib.IsovariantMap G X Y` is isovariant. -/
theorem isIsovariant_toEquivariantMap (φ : IsovariantMap G X Y) :
    EquivariantMap.IsIsovariant φ.toEquivariantMap :=
  φ.stabilizer_eq'

/-- Pointwise fixing equivalence `g • φ x = φ x ↔ g • x = x` for
`φ : PaperLib.IsovariantMap G X Y`. -/
@[simp, grind =]
theorem smul_apply_eq_iff (φ : IsovariantMap G X Y) (g : G) (x : X) :
    g • φ x = φ x ↔ g • x = x :=
  ((EquivariantMap.isIsovariant_iff_smul_eq_iff φ.toEquivariantMap).mp
    φ.isIsovariant_toEquivariantMap) g x

/-- Subgroup fixed-point pullback equivalence `φ x ∈ Y^H ↔ x ∈ X^H`. -/
theorem apply_mem_fixedPoints_iff (φ : IsovariantMap G X Y) (H : Subgroup G) (x : X) :
    φ x ∈ fixedPoints H Y ↔ x ∈ fixedPoints H X :=
  ((EquivariantMap.isIsovariant_iff_mem_fixedPoints_iff φ.toEquivariantMap).mp
    φ.isIsovariant_toEquivariantMap) H x

variable (G X) in
/-- Identity `PaperLib.IsovariantMap` on `X`. -/
protected def id : IsovariantMap G X X :=
  ⟨_root_.EquivariantMap.id G X, EquivariantMap.IsIsovariant.id⟩

/-- Applying `PaperLib.IsovariantMap.id G X` returns the argument unchanged. -/
@[simp, grind =]
theorem id_apply (x : X) : IsovariantMap.id G X x = x := by rfl

/-- The underlying `EquivariantMap` of `PaperLib.IsovariantMap.id G X` is
`EquivariantMap.id G X`. -/
@[simp, grind =]
theorem toEquivariantMap_id :
    (IsovariantMap.id G X).toEquivariantMap = _root_.EquivariantMap.id G X := by rfl

/-- Composition of bundled `PaperLib.IsovariantMap`s. -/
def comp (ψ : IsovariantMap G Y Z) (φ : IsovariantMap G X Y) : IsovariantMap G X Z where
  toEquivariantMap := ψ.toEquivariantMap.comp φ.toEquivariantMap
  stabilizer_eq' := ψ.isIsovariant_toEquivariantMap.comp φ.isIsovariant_toEquivariantMap

/-- Applying `ψ.comp φ` at `x` returns `ψ (φ x)`. -/
@[simp, grind =]
theorem comp_apply (ψ : IsovariantMap G Y Z) (φ : IsovariantMap G X Y) (x : X) :
    ψ.comp φ x = ψ (φ x) := by rfl

/-- Underlying `EquivariantMap` of `ψ.comp φ` is `ψ.toEquivariantMap.comp φ.toEquivariantMap`. -/
@[simp, grind =]
theorem toEquivariantMap_comp (ψ : IsovariantMap G Y Z) (φ : IsovariantMap G X Y) :
    (ψ.comp φ).toEquivariantMap = ψ.toEquivariantMap.comp φ.toEquivariantMap := by rfl

/-- Right identity law for composition of `PaperLib.IsovariantMap`s. -/
@[simp, grind =]
theorem comp_id (φ : IsovariantMap G X Y) :
    φ.comp (IsovariantMap.id G X) = φ := by ext; rfl

/-- Left identity law for composition of `PaperLib.IsovariantMap`s. -/
@[simp, grind =]
theorem id_comp (φ : IsovariantMap G X Y) :
    (IsovariantMap.id G Y).comp φ = φ := by ext; rfl

/-- Associativity of composition of `PaperLib.IsovariantMap`s. -/
theorem comp_assoc (χ : IsovariantMap G Z W) (ψ : IsovariantMap G Y Z) (φ : IsovariantMap G X Y) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by rfl

end Basic

end IsovariantMap

section BundledUpgrades

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y]

namespace EquivariantHomeomorph

/-- Viewing an `EquivariantHomeomorph` as a bundled `PaperLib.IsovariantMap`. -/
def toIsovariantMap (e : EquivariantHomeomorph G X Y) : IsovariantMap G X Y :=
  ⟨e.toEquivariantMap, isIsovariant e⟩

/-- Coercion of `e.toIsovariantMap` agrees with coercion of `e`. -/
@[simp, grind =]
theorem coe_toIsovariantMap (e : EquivariantHomeomorph G X Y) : ⇑(toIsovariantMap e) = ⇑e := by
  rfl

/-- Underlying `EquivariantMap` of `e.toIsovariantMap` is `e.toEquivariantMap`. -/
@[simp, grind =]
theorem toEquivariantMap_toIsovariantMap (e : EquivariantHomeomorph G X Y) :
    (toIsovariantMap e).toEquivariantMap = e.toEquivariantMap := by rfl

/-- `e.symm.toIsovariantMap` is a left inverse to `e.toIsovariantMap`. -/
@[simp, grind =]
theorem symm_toIsovariantMap_comp (e : EquivariantHomeomorph G X Y) :
    (toIsovariantMap e.symm).comp (toIsovariantMap e) = IsovariantMap.id G X := by
  ext; simp

/-- `e.symm.toIsovariantMap` is a right inverse to `e.toIsovariantMap`. -/
@[simp, grind =]
theorem toIsovariantMap_comp_symm (e : EquivariantHomeomorph G X Y) :
    (toIsovariantMap e).comp (toIsovariantMap e.symm) = IsovariantMap.id G Y := by
  ext; simp

end EquivariantHomeomorph

namespace EquivariantMap

/-- Promoting an `EquivariantMap` into a free `G`-space `Y` directly to a
`PaperLib.IsovariantMap`. -/
def toIsovariantMapOfFree (f : _root_.EquivariantMap G X Y) (hfree : IsFreeAction G Y) :
    IsovariantMap G X Y :=
  ⟨f, isIsovariant_of_isFreeAction f hfree⟩

/-- Coercion of `toIsovariantMapOfFree f hfree` agrees with `f`. -/
@[simp, grind =]
theorem coe_toIsovariantMapOfFree (f : _root_.EquivariantMap G X Y)
    (hfree : IsFreeAction G Y) :
    ⇑(toIsovariantMapOfFree f hfree) = ⇑f := by rfl

/-- Underlying `EquivariantMap` of `toIsovariantMapOfFree f hfree` is `f`. -/
@[simp, grind =]
theorem toEquivariantMap_toIsovariantMapOfFree (f : _root_.EquivariantMap G X Y)
    (hfree : IsFreeAction G Y) :
    (toIsovariantMapOfFree f hfree).toEquivariantMap = f := by rfl

end EquivariantMap

end BundledUpgrades

/-! ### 3. Isovariant Homotopies, Homotopy Classes, and Homotopy Equivalences -/

/-- A bundled `G`-isovariant homotopy between `φ₀, φ₁ : PaperLib.IsovariantMap G X Y`, i.e., a
`G`-equivariant homotopy `F : I × X → Y` satisfying `G_{F(t, x)} = G_x` for all `(t, x) ∈ I × X`. -/
structure IsovariantHomotopy {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction G Y] (φ₀ φ₁ : IsovariantMap G X Y)
    extends EquivariantHomotopy φ₀.toEquivariantMap φ₁.toEquivariantMap where
  /-- Exact preservation of point stabilizers at every time `t ∈ I`. -/
  stabilizer_eq' : ∀ (t : I) (x : X), stabilizer G (toEquivariantHomotopy (t, x)) = stabilizer G x

namespace IsovariantHomotopy

section Basic

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- `FunLike` coercion of `PaperLib.IsovariantHomotopy φ₀ φ₁` to functions `I × X → Y`. -/
instance instFunLike {φ₀ φ₁ : IsovariantMap G X Y} :
    FunLike (IsovariantHomotopy φ₀ φ₁) (I × X) Y where
  coe F := ⇑F.toEquivariantHomotopy
  coe_injective F₁ F₂ h := by
    cases F₁; cases F₂; congr
    exact DFunLike.coe_injective h

/-- Pointwise extensionality for `PaperLib.IsovariantHomotopy`. -/
@[ext]
theorem ext {φ₀ φ₁ : IsovariantMap G X Y} {F₁ F₂ : IsovariantHomotopy φ₀ φ₁}
    (h : ∀ p : I × X, F₁ p = F₂ p) : F₁ = F₂ :=
  DFunLike.ext F₁ F₂ h

/-- Coercion of `F.toEquivariantHomotopy` agrees with coercion of `F`. -/
@[simp, grind =]
theorem coe_toEquivariantHomotopy {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) : ⇑F.toEquivariantHomotopy = ⇑F := rfl

/-- Joint continuity of `F : PaperLib.IsovariantHomotopy φ₀ φ₁` on `I × X`. -/
@[fun_prop]
protected theorem continuous {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁) :
    Continuous F :=
  F.toEquivariantHomotopy.continuous

/-- At time `t = 0`, a `PaperLib.IsovariantHomotopy` reduces to `φ₀`. -/
@[simp, grind =]
theorem apply_zero {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (x : X) : F (0, x) = φ₀ x :=
  F.toEquivariantHomotopy.apply_zero x

/-- At time `t = 1`, a `PaperLib.IsovariantHomotopy` reduces to `φ₁`. -/
@[simp, grind =]
theorem apply_one {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (x : X) : F (1, x) = φ₁ x :=
  F.toEquivariantHomotopy.apply_one x

/-- Every slice of a `PaperLib.IsovariantHomotopy` is `G`-equivariant. -/
@[simp, grind =]
theorem map_smul {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (t : I) (g : G) (x : X) : F (t, g • x) = g • F (t, x) :=
  F.toEquivariantHomotopy.map_smul t g x

/-- Exact stabilizer preservation `G_{F(t, x)} = G_x` at every time `t : I`. -/
@[simp, grind =]
theorem stabilizer_apply {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (t : I) (x : X) :
    stabilizer G (F (t, x)) = stabilizer G x :=
  F.stabilizer_eq' t x

/-- Subgroup fixed-point pullback equivalence `F (t, x) ∈ Y^H ↔ x ∈ X^H` at every time `t : I`. -/
theorem apply_mem_fixedPoints_iff {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (H : Subgroup G) (t : I) (x : X) :
    F (t, x) ∈ fixedPoints H Y ↔ x ∈ fixedPoints H X := by
  rw [mem_fixedPoints_subgroup_iff_le_stabilizer,
    mem_fixedPoints_subgroup_iff_le_stabilizer, F.stabilizer_apply]

/-- Constant `PaperLib.IsovariantHomotopy` from `φ` to `φ`. -/
def refl (φ : IsovariantMap G X Y) : IsovariantHomotopy φ φ :=
  ⟨_root_.EquivariantHomotopy.refl φ.toEquivariantMap, fun _ x ↦ φ.stabilizer_apply x⟩

/-- Constant `PaperLib.IsovariantHomotopy` evaluates to `φ p.2`. -/
@[simp, grind =]
theorem refl_apply (φ : IsovariantMap G X Y) (p : I × X) : refl φ p = φ p.2 := by rfl

/-- Time-reversed `PaperLib.IsovariantHomotopy` from `φ₁` to `φ₀`. -/
def symm {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁) :
    IsovariantHomotopy φ₁ φ₀ :=
  ⟨F.toEquivariantHomotopy.symm, fun t x ↦ F.stabilizer_eq' (unitInterval.symm t) x⟩

/-- Evaluation of `F.symm` at `(t, x)` equals `F (unitInterval.symm t, x)`. -/
@[simp, grind =]
theorem symm_apply {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (p : I × X) : F.symm p = F (unitInterval.symm p.1, p.2) := by rfl

/-- Reversing a `PaperLib.IsovariantHomotopy` twice returns the original homotopy. -/
@[simp, grind =]
theorem symm_symm {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁) :
    F.symm.symm = F := by ext; simp

/-- Concatenation of `PaperLib.IsovariantHomotopy`s `F₁ : φ₀ ~ φ₁` and `F₂ : φ₁ ~ φ₂`. -/
@[expose] noncomputable def trans {φ₀ φ₁ φ₂ : IsovariantMap G X Y} (F₁ : IsovariantHomotopy φ₀ φ₁)
    (F₂ : IsovariantHomotopy φ₁ φ₂) : IsovariantHomotopy φ₀ φ₂ where
  toEquivariantHomotopy := F₁.toEquivariantHomotopy.trans F₂.toEquivariantHomotopy
  stabilizer_eq' t x := by
    change stabilizer G
      ((F₁.toEquivariantHomotopy.toHomotopy.trans F₂.toEquivariantHomotopy.toHomotopy) (t, x)) =
      stabilizer G x
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F₁.stabilizer_eq' _ x
    · exact F₂.stabilizer_eq' _ x

/-- Postcomposition of `F : PaperLib.IsovariantHomotopy φ₀ φ₁` with
`ψ : PaperLib.IsovariantMap G Y Z` on the left. -/
def compLeft {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁)
    (ψ : IsovariantMap G Y Z) : IsovariantHomotopy (ψ.comp φ₀) (ψ.comp φ₁) :=
  ⟨F.toEquivariantHomotopy.compLeft ψ.toEquivariantMap,
    fun t x ↦ (ψ.stabilizer_apply (F (t, x))).trans (F.stabilizer_apply t x)⟩

/-- Evaluation of `F.compLeft ψ` at `(t, x)` equals `ψ (F (t, x))`. -/
@[simp, grind =]
theorem compLeft_apply {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (ψ : IsovariantMap G Y Z) (p : I × X) :
    F.compLeft ψ p = ψ (F p) := by rfl

/-- Precomposition of `F : PaperLib.IsovariantHomotopy φ₀ φ₁` with
`ψ : PaperLib.IsovariantMap G X Y` on the right. -/
def compRight {φ₀ φ₁ : IsovariantMap G Y Z} (F : IsovariantHomotopy φ₀ φ₁)
    (ψ : IsovariantMap G X Y) : IsovariantHomotopy (φ₀.comp ψ) (φ₁.comp ψ) :=
  ⟨F.toEquivariantHomotopy.compRight ψ.toEquivariantMap,
    fun t x ↦ (F.stabilizer_apply t (ψ x)).trans (ψ.stabilizer_apply x)⟩

/-- Evaluation of `F.compRight ψ` at `(t, x)` equals `F (t, ψ x)`. -/
@[simp, grind =]
theorem compRight_apply {φ₀ φ₁ : IsovariantMap G Y Z}
    (F : IsovariantHomotopy φ₀ φ₁) (ψ : IsovariantMap G X Y) (p : I × X) :
    F.compRight ψ p = F (p.1, ψ p.2) := by rfl

end Basic

end IsovariantHomotopy

namespace EquivariantHomotopy

/-- Automatic isovariance of homotopies into a free `G`-space: if `IsFreeAction G Y` holds, every
`EquivariantHomotopy f₀ f₁` promotes directly to a `PaperLib.IsovariantHomotopy`. -/
def toIsovariantHomotopyOfFree {G X Y : Type*} [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {f₀ f₁ : _root_.EquivariantMap G X Y} (F : _root_.EquivariantHomotopy f₀ f₁)
    (hfree : IsFreeAction G Y) :
    IsovariantHomotopy (EquivariantMap.toIsovariantMapOfFree f₀ hfree)
      (EquivariantMap.toIsovariantMapOfFree f₁ hfree) where
  toEquivariantHomotopy := F
  stabilizer_eq' t x := by
    let Ft : _root_.EquivariantMap G X Y :=
      { toContinuousMap :=
          ⟨fun z ↦ F (t, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
        map_smul' := fun g z ↦ F.map_smul t g z }
    exact (EquivariantMap.isIsovariant_of_isFreeAction Ft hfree) x

/-- Coercion of `toIsovariantHomotopyOfFree F hfree` agrees with coercion of `F`. -/
@[simp, grind =]
theorem coe_toIsovariantHomotopyOfFree {G X Y : Type*}
    [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    {f₀ f₁ : _root_.EquivariantMap G X Y} (F : _root_.EquivariantHomotopy f₀ f₁)
    (hfree : IsFreeAction G Y) :
    ⇑(toIsovariantHomotopyOfFree F hfree) = ⇑F := by rfl

end EquivariantHomotopy

/-- Two bundled continuous isovariant maps `φ₀, φ₁ : PaperLib.IsovariantMap G X Y` are
`G`-isovariantly homotopic if there exists a `PaperLib.IsovariantHomotopy φ₀ φ₁`. -/
@[expose] def IsovariantHomotopic {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (φ₀ φ₁ : IsovariantMap G X Y) : Prop :=
  Nonempty (IsovariantHomotopy φ₀ φ₁)

namespace IsovariantHomotopic

section Basic

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Reflexivity of `PaperLib.IsovariantHomotopic`. -/
@[refl]
theorem refl (φ : IsovariantMap G X Y) : IsovariantHomotopic φ φ :=
  ⟨IsovariantHomotopy.refl φ⟩

/-- Symmetry of `PaperLib.IsovariantHomotopic`. -/
@[symm]
theorem symm {φ₀ φ₁ : IsovariantMap G X Y} (h : IsovariantHomotopic φ₀ φ₁) :
    IsovariantHomotopic φ₁ φ₀ :=
  h.map IsovariantHomotopy.symm

/-- Transitivity of `PaperLib.IsovariantHomotopic`. -/
@[trans]
theorem trans {φ₀ φ₁ φ₂ : IsovariantMap G X Y} (h₁ : IsovariantHomotopic φ₀ φ₁)
    (h₂ : IsovariantHomotopic φ₁ φ₂) : IsovariantHomotopic φ₀ φ₂ :=
  h₁.map2 IsovariantHomotopy.trans h₂

/-- Postcomposition of `PaperLib.IsovariantHomotopic` with `ψ : PaperLib.IsovariantMap G Y Z`
on the left. -/
theorem comp_left {φ₀ φ₁ : IsovariantMap G X Y} (h : IsovariantHomotopic φ₀ φ₁)
    (ψ : IsovariantMap G Y Z) : IsovariantHomotopic (ψ.comp φ₀) (ψ.comp φ₁) :=
  h.map (·.compLeft ψ)

/-- Precomposition of `PaperLib.IsovariantHomotopic` with `ψ : PaperLib.IsovariantMap G X Y`
on the right. -/
theorem comp_right {φ₀ φ₁ : IsovariantMap G Y Z} (h : IsovariantHomotopic φ₀ φ₁)
    (ψ : IsovariantMap G X Y) : IsovariantHomotopic (φ₀.comp ψ) (φ₁.comp ψ) :=
  h.map (·.compRight ψ)

/-- Forgetting stabilizer equality sends `PaperLib.IsovariantHomotopic` to
`EquivariantHomotopic`. -/
theorem toEquivariantHomotopic {φ₀ φ₁ : IsovariantMap G X Y} (h : IsovariantHomotopic φ₀ φ₁) :
    EquivariantHomotopic φ₀.toEquivariantMap φ₁.toEquivariantMap :=
  h.map (·.toEquivariantHomotopy)

variable (G X Y) in
/-- `PaperLib.IsovariantHomotopic` is an equivalence relation on `PaperLib.IsovariantMap G X Y`. -/
theorem equivalence :
    Equivalence (IsovariantHomotopic (G := G) (X := X) (Y := Y)) :=
  ⟨refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end Basic

end IsovariantHomotopic

namespace IsovariantMap

/-- Setoid on `PaperLib.IsovariantMap G X Y` induced by `PaperLib.IsovariantHomotopic`. -/
@[expose] def homotopicSetoid (G X Y : Type*) [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Setoid (IsovariantMap G X Y) :=
  ⟨IsovariantHomotopic, IsovariantHomotopic.equivalence G X Y⟩

end IsovariantMap

/-- Quotient `[X, Y]^G_{isov}` of bundled continuous `G`-isovariant maps modulo `G`-isovariant
homotopy. -/
@[expose] def IsovariantHomotopyClasses (G X Y : Type*) [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Type _ :=
  Quotient (IsovariantMap.homotopicSetoid G X Y)

namespace IsovariantHomotopyClasses

section Basic

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- The `G`-isovariant homotopy class `[φ]` of `φ : PaperLib.IsovariantMap G X Y`. -/
@[expose] def mk (φ : IsovariantMap G X Y) : IsovariantHomotopyClasses G X Y :=
  Quotient.mk (IsovariantMap.homotopicSetoid G X Y) φ

/-- Quotient induction principle for `PaperLib.IsovariantHomotopyClasses`. -/
theorem ind {motive : IsovariantHomotopyClasses G X Y → Prop}
    (h : ∀ φ : IsovariantMap G X Y, motive (mk φ)) (c : IsovariantHomotopyClasses G X Y) :
    motive c :=
  Quotient.ind h c

/-- Two representatives define the same isovariant homotopy class iff they are isovariantly
homotopic. -/
@[simp, grind =]
theorem mk_eq_mk_iff {φ₀ φ₁ : IsovariantMap G X Y} :
    mk φ₀ = mk φ₁ ↔ IsovariantHomotopic φ₀ φ₁ :=
  Quotient.eq

/-- Precomposition `[Y, Z]^G_{isov} → [X, Z]^G_{isov}` along
`φ : PaperLib.IsovariantMap G X Y`. -/
def precomp (φ : IsovariantMap G X Y) (c : IsovariantHomotopyClasses G Y Z) :
    IsovariantHomotopyClasses G X Z :=
  Quotient.map' (s₁ := IsovariantMap.homotopicSetoid G Y Z)
    (s₂ := IsovariantMap.homotopicSetoid G X Z)
    (fun ψ : IsovariantMap G Y Z ↦ ψ.comp φ) (fun _ _ h ↦ h.comp_right φ) c

/-- Precomposition on representatives applies `ψ.comp φ`. -/
@[simp, grind =]
theorem precomp_mk (φ : IsovariantMap G X Y) (ψ : IsovariantMap G Y Z) :
    precomp φ (mk ψ) = mk (ψ.comp φ) := by rfl

/-- Precomposition with the identity `PaperLib.IsovariantMap` is the identity on homotopy
classes. -/
@[simp, grind =]
theorem precomp_id (c : IsovariantHomotopyClasses G X Y) :
    precomp (IsovariantMap.id G X) c = c := by
  induction c using ind with | h _ => simp

/-- Postcomposition `[X, Y]^G_{isov} → [X, Z]^G_{isov}` along
`ψ : PaperLib.IsovariantMap G Y Z`. -/
def postcomp (ψ : IsovariantMap G Y Z) (c : IsovariantHomotopyClasses G X Y) :
    IsovariantHomotopyClasses G X Z :=
  Quotient.map' (s₁ := IsovariantMap.homotopicSetoid G X Y)
    (s₂ := IsovariantMap.homotopicSetoid G X Z)
    (fun φ : IsovariantMap G X Y ↦ ψ.comp φ) (fun _ _ h ↦ h.comp_left ψ) c

/-- Postcomposition on representatives applies `ψ.comp φ`. -/
@[simp, grind =]
theorem postcomp_mk (ψ : IsovariantMap G Y Z) (φ : IsovariantMap G X Y) :
    postcomp ψ (mk φ) = mk (ψ.comp φ) := by rfl

/-- Postcomposition with the identity `PaperLib.IsovariantMap` is the identity on homotopy
classes. -/
@[simp, grind =]
theorem postcomp_id (c : IsovariantHomotopyClasses G X Y) :
    postcomp (IsovariantMap.id G Y) c = c := by
  induction c using ind with | h _ => simp

end Basic

end IsovariantHomotopyClasses

/-- A bundled `G`-isovariant homotopy equivalence between topological `G`-spaces `X` and `Y`. -/
structure IsovariantHomotopyEquiv (G X Y : Type*) [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] where
  /-- Forward continuous `G`-isovariant map `X → Y`. -/
  toFun : IsovariantMap G X Y
  /-- Inverse continuous `G`-isovariant map `Y → X`. -/
  invFun : IsovariantMap G Y X
  /-- `invFun.comp toFun` is `G`-isovariantly homotopic to `PaperLib.IsovariantMap.id G X`. -/
  left_inv : IsovariantHomotopic (invFun.comp toFun) (IsovariantMap.id G X)
  /-- `toFun.comp invFun` is `G`-isovariantly homotopic to `PaperLib.IsovariantMap.id G Y`. -/
  right_inv : IsovariantHomotopic (toFun.comp invFun) (IsovariantMap.id G Y)

namespace IsovariantHomotopyEquiv

section Basic

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

/-- Coercion of `PaperLib.IsovariantHomotopyEquiv G X Y` to functions `X → Y`. -/
instance instCoeFun : CoeFun (IsovariantHomotopyEquiv G X Y) (fun _ ↦ X → Y) :=
  ⟨fun e ↦ ⇑e.toFun⟩

variable (G X) in
/-- Reflexive `PaperLib.IsovariantHomotopyEquiv` on `X`. -/
def refl : IsovariantHomotopyEquiv G X X :=
  ⟨IsovariantMap.id G X, IsovariantMap.id G X,
    IsovariantHomotopic.refl _, IsovariantHomotopic.refl _⟩

/-- Forward map of `PaperLib.IsovariantHomotopyEquiv.refl G X` is `PaperLib.IsovariantMap.id G X`.
-/
@[simp, grind =]
theorem refl_toFun : (refl G X).toFun = IsovariantMap.id G X := by rfl

/-- Inverse map of `PaperLib.IsovariantHomotopyEquiv.refl G X` is `PaperLib.IsovariantMap.id G X`.
-/
@[simp, grind =]
theorem refl_invFun : (refl G X).invFun = IsovariantMap.id G X := by rfl

/-- Applying `PaperLib.IsovariantHomotopyEquiv.refl G X` returns the argument unchanged. -/
@[grind =]
theorem refl_apply (x : X) : IsovariantHomotopyEquiv.refl G X x = x := by rfl

/-- Symmetry of `PaperLib.IsovariantHomotopyEquiv`. -/
def symm (e : IsovariantHomotopyEquiv G X Y) : IsovariantHomotopyEquiv G Y X :=
  ⟨e.invFun, e.toFun, e.right_inv, e.left_inv⟩

/-- Forward map of `e.symm` is `e.invFun`. -/
@[simp, grind =]
theorem symm_toFun (e : IsovariantHomotopyEquiv G X Y) :
    e.symm.toFun = e.invFun := by rfl

/-- Inverse map of `e.symm` is `e.toFun`. -/
@[simp, grind =]
theorem symm_invFun (e : IsovariantHomotopyEquiv G X Y) :
    e.symm.invFun = e.toFun := by rfl

/-- Double symmetry of a `PaperLib.IsovariantHomotopyEquiv` returns the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : IsovariantHomotopyEquiv G X Y) : e.symm.symm = e := by rfl

/-- Transitivity (composition) of `PaperLib.IsovariantHomotopyEquiv`s. -/
def trans (e₁ : IsovariantHomotopyEquiv G X Y) (e₂ : IsovariantHomotopyEquiv G Y Z) :
    IsovariantHomotopyEquiv G X Z where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv := by
    have h₁ :
        IsovariantHomotopic ((e₁.invFun.comp e₂.invFun).comp (e₂.toFun.comp e₁.toFun))
          (e₁.invFun.comp ((e₂.invFun.comp e₂.toFun).comp e₁.toFun)) :=
      IsovariantHomotopic.refl _
    have h₂ := (e₂.left_inv.comp_right e₁.toFun).comp_left e₁.invFun
    rw [IsovariantMap.id_comp] at h₂
    exact (h₁.trans h₂).trans e₁.left_inv
  right_inv := by
    have h₁ :
        IsovariantHomotopic ((e₂.toFun.comp e₁.toFun).comp (e₁.invFun.comp e₂.invFun))
          (e₂.toFun.comp ((e₁.toFun.comp e₁.invFun).comp e₂.invFun)) :=
      IsovariantHomotopic.refl _
    have h₂ := (e₁.right_inv.comp_right e₂.invFun).comp_left e₂.toFun
    rw [IsovariantMap.id_comp] at h₂
    exact (h₁.trans h₂).trans e₂.right_inv

/-- Forward map of `e₁.trans e₂` is `e₂.toFun.comp e₁.toFun`. -/
@[simp, grind =]
theorem trans_toFun (e₁ : IsovariantHomotopyEquiv G X Y)
    (e₂ : IsovariantHomotopyEquiv G Y Z) : (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := by rfl

/-- Inverse map of `e₁.trans e₂` is `e₁.invFun.comp e₂.invFun`. -/
@[simp, grind =]
theorem trans_invFun (e₁ : IsovariantHomotopyEquiv G X Y)
    (e₂ : IsovariantHomotopyEquiv G Y Z) : (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := by
  rfl

/-- Applying `e₁.trans e₂` evaluates `e₂ (e₁ x)`. -/
@[grind =]
theorem trans_apply (e₁ : IsovariantHomotopyEquiv G X Y)
    (e₂ : IsovariantHomotopyEquiv G Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- Viewing an `EquivariantHomeomorph` as a `PaperLib.IsovariantHomotopyEquiv`. -/
def ofEquivariantHomeomorph (e : _root_.EquivariantHomeomorph G X Y) :
    IsovariantHomotopyEquiv G X Y where
  toFun := EquivariantHomeomorph.toIsovariantMap e
  invFun := EquivariantHomeomorph.toIsovariantMap e.symm
  left_inv := (EquivariantHomeomorph.symm_toIsovariantMap_comp e).symm ▸
    IsovariantHomotopic.refl _
  right_inv := (EquivariantHomeomorph.toIsovariantMap_comp_symm e).symm ▸
    IsovariantHomotopic.refl _

/-- Forward map of `ofEquivariantHomeomorph e` is `e.toIsovariantMap`. -/
@[simp, grind =]
theorem ofEquivariantHomeomorph_toFun (e : _root_.EquivariantHomeomorph G X Y) :
    (ofEquivariantHomeomorph e).toFun = EquivariantHomeomorph.toIsovariantMap e := by rfl

/-- Inverse map of `ofEquivariantHomeomorph e` is `e.symm.toIsovariantMap`. -/
@[simp, grind =]
theorem ofEquivariantHomeomorph_invFun (e : _root_.EquivariantHomeomorph G X Y) :
    (ofEquivariantHomeomorph e).invFun = EquivariantHomeomorph.toIsovariantMap e.symm := by rfl

/-- Forgetting stabilizer preservation sends a `PaperLib.IsovariantHomotopyEquiv` to an
`EquivariantHomotopyEquiv`. -/
def toEquivariantHomotopyEquiv (e : IsovariantHomotopyEquiv G X Y) :
    EquivariantHomotopyEquiv G X Y :=
  ⟨e.toFun.toEquivariantMap, e.invFun.toEquivariantMap,
    e.left_inv.toEquivariantHomotopic, e.right_inv.toEquivariantHomotopic⟩

/-- Forward map of `e.toEquivariantHomotopyEquiv` is `e.toFun.toEquivariantMap`. -/
@[simp, grind =]
theorem toEquivariantHomotopyEquiv_toFun (e : IsovariantHomotopyEquiv G X Y) :
    e.toEquivariantHomotopyEquiv.toFun = e.toFun.toEquivariantMap := by rfl

/-- Inverse map of `e.toEquivariantHomotopyEquiv` is `e.invFun.toEquivariantMap`. -/
@[simp, grind =]
theorem toEquivariantHomotopyEquiv_invFun (e : IsovariantHomotopyEquiv G X Y) :
    e.toEquivariantHomotopyEquiv.invFun = e.invFun.toEquivariantMap := by rfl

end Basic

end IsovariantHomotopyEquiv

namespace IsovariantHomotopyClasses

section Equiv

variable {G X X' Y Y' : Type*} [Group G]
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [MulAction G X] [MulAction G X'] [MulAction G Y] [MulAction G Y']

/-- Bijection `[X, Y]^G_{isov} ≃ [X', Y]^G_{isov}` induced by
`e : PaperLib.IsovariantHomotopyEquiv G X X'`. -/
def equivOfHomotopyEquivLeft (e : IsovariantHomotopyEquiv G X X') :
    IsovariantHomotopyClasses G X Y ≃ IsovariantHomotopyClasses G X' Y where
  toFun := precomp e.invFun
  invFun := precomp e.toFun
  left_inv c := by
    induction c using ind with
    | h φ =>
      simp only [precomp_mk, mk_eq_mk_iff]
      have hcomp := e.left_inv.comp_left φ
      rwa [IsovariantMap.comp_id] at hcomp
  right_inv c := by
    induction c using ind with
    | h φ =>
      simp only [precomp_mk, mk_eq_mk_iff]
      have hcomp := e.right_inv.comp_left φ
      rwa [IsovariantMap.comp_id] at hcomp

/-- Applying `equivOfHomotopyEquivLeft e` acts by `precomp e.invFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivLeft_apply (e : IsovariantHomotopyEquiv G X X')
    (c : IsovariantHomotopyClasses G X Y) :
    equivOfHomotopyEquivLeft (Y := Y) e c = precomp e.invFun c := by rfl

/-- Applying `(equivOfHomotopyEquivLeft e).symm` acts by `precomp e.toFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivLeft_symm_apply (e : IsovariantHomotopyEquiv G X X')
    (c : IsovariantHomotopyClasses G X' Y) :
    (equivOfHomotopyEquivLeft (Y := Y) e).symm c = precomp e.toFun c := by rfl

/-- Bijection `[X, Y]^G_{isov} ≃ [X, Y']^G_{isov}` induced by
`e : PaperLib.IsovariantHomotopyEquiv G Y Y'`. -/
def equivOfHomotopyEquivRight (e : IsovariantHomotopyEquiv G Y Y') :
    IsovariantHomotopyClasses G X Y ≃ IsovariantHomotopyClasses G X Y' where
  toFun := postcomp e.toFun
  invFun := postcomp e.invFun
  left_inv c := by
    induction c using ind with
    | h φ =>
      simp only [postcomp_mk, mk_eq_mk_iff]
      have hcomp := e.left_inv.comp_right φ
      rwa [IsovariantMap.id_comp] at hcomp
  right_inv c := by
    induction c using ind with
    | h φ =>
      simp only [postcomp_mk, mk_eq_mk_iff]
      have hcomp := e.right_inv.comp_right φ
      rwa [IsovariantMap.id_comp] at hcomp

/-- Applying `equivOfHomotopyEquivRight e` acts by `postcomp e.toFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivRight_apply (e : IsovariantHomotopyEquiv G Y Y')
    (c : IsovariantHomotopyClasses G X Y) :
    equivOfHomotopyEquivRight (X := X) e c = postcomp e.toFun c := by rfl

/-- Applying `(equivOfHomotopyEquivRight e).symm` acts by `postcomp e.invFun`. -/
@[simp, grind =]
theorem equivOfHomotopyEquivRight_symm_apply (e : IsovariantHomotopyEquiv G Y Y')
    (c : IsovariantHomotopyClasses G X Y') :
    (equivOfHomotopyEquivRight (X := X) e).symm c = postcomp e.invFun c := by rfl

end Equiv

end IsovariantHomotopyClasses

/-! ### 4. Isotropy Strata and Fixed-Point Complements -/

namespace MulAction

section StrataAndComplements

variable {G : Type*} [Group G]

/-- Exact isotropy stratum `X_{(H)} := {x ∈ X | stabilizer G x = H}` of a subgroup `H ≤ G`. -/
def isotropyStratum (X : Type*) [MulAction G X] (H : Subgroup G) : Set X :=
  {x : X | stabilizer G x = H}

/-- Membership characterization for the exact isotropy stratum `PaperLib.MulAction.isotropyStratum`.
-/
@[simp, grind =]
theorem mem_isotropyStratum_iff {X : Type*} [MulAction G X] {H : Subgroup G}
    {x : X} : x ∈ isotropyStratum X H ↔ stabilizer G x = H :=
  Iff.rfl

/-- Fixed-point complement `X \ X^H := (MulAction.fixedPoints H X)ᶜ` of a subgroup `H ≤ G`. -/
def fixedPointCompl (X : Type*) [MulAction G X] (H : Subgroup G) : Set X :=
  (fixedPoints H X)ᶜ

/-- Membership characterization for the fixed-point complement `PaperLib.MulAction.fixedPointCompl`.
-/
@[simp, grind =]
theorem mem_fixedPointCompl_iff {X : Type*} [MulAction G X] {H : Subgroup G}
    {x : X} : x ∈ fixedPointCompl X H ↔ x ∉ fixedPoints H X :=
  Iff.rfl

end StrataAndComplements

end MulAction

section StrataAndComplementFunctors

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]

private def restrictSubtypeMap (S : Set X) (T : Set Y) (φ : IsovariantMap G X Y)
    (hmaps : Set.MapsTo φ S T) : C(S, T) where
  toFun x := ⟨φ x.1, hmaps x.2⟩
  continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _

private def restrictSubtypeHomotopy (S : Set X) (T : Set Y) {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁)
    (h₀ : Set.MapsTo φ₀ S T) (h₁ : Set.MapsTo φ₁ S T)
    (hF : ∀ (t : I) (x : S), F (t, x.1) ∈ T) :
    (restrictSubtypeMap S T φ₀ h₀).Homotopy (restrictSubtypeMap S T φ₁ h₁) where
  toFun p := ⟨F (p.1, p.2.1), hF p.1 p.2⟩
  continuous_toFun :=
    (F.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (F.apply_zero x.1)
  map_one_left x := Subtype.ext (F.apply_one x.1)

private theorem restrictSubtypeMap_homotopic_id (S : Set X) (T : Set Y)
    (φ : IsovariantMap G X Y) (ψ : IsovariantMap G Y X)
    (hφ : Set.MapsTo φ S T) (hψ : Set.MapsTo ψ T S)
    (h : IsovariantHomotopic (ψ.comp φ) (IsovariantMap.id G X))
    (hF : ∀ (F : IsovariantHomotopy (ψ.comp φ) (IsovariantMap.id G X))
      (t : I) (x : S), F (t, x.1) ∈ S) :
    ((restrictSubtypeMap T S ψ hψ).comp (restrictSubtypeMap S T φ hφ)).Homotopic
      (ContinuousMap.id S) :=
  h.map fun F ↦ by
    have hcomp :
        (restrictSubtypeMap T S ψ hψ).comp (restrictSubtypeMap S T φ hφ) =
          restrictSubtypeMap S S (ψ.comp φ) (hψ.comp hφ) := by ext; rfl
    have hid :
        ContinuousMap.id S = restrictSubtypeMap S S (IsovariantMap.id G X) (Set.mapsTo_id S) := by
      ext; rfl
    rw [hcomp, hid]
    exact restrictSubtypeHomotopy S S F (hψ.comp hφ) (Set.mapsTo_id S) (hF F)

private def restrictSubtypeHomotopyEquiv (S : Set X) (T : Set Y)
    (e : IsovariantHomotopyEquiv G X Y)
    (hto : Set.MapsTo e.toFun S T) (hinv : Set.MapsTo e.invFun T S)
    (hleft : ∀ (F : IsovariantHomotopy (e.invFun.comp e.toFun) (IsovariantMap.id G X))
      (t : I) (x : S), F (t, x.1) ∈ S)
    (hright : ∀ (F : IsovariantHomotopy (e.toFun.comp e.invFun) (IsovariantMap.id G Y))
      (t : I) (y : T), F (t, y.1) ∈ T) : S ≃ₕ T where
  toFun := restrictSubtypeMap S T e.toFun hto
  invFun := restrictSubtypeMap T S e.invFun hinv
  left_inv := restrictSubtypeMap_homotopic_id S T e.toFun e.invFun hto hinv e.left_inv hleft
  right_inv := restrictSubtypeMap_homotopic_id T S e.invFun e.toFun hinv hto e.right_inv hright

namespace IsovariantMap

/-- Every `φ : PaperLib.IsovariantMap G X Y` maps each exact isotropy stratum `X_{(H)}` into
`Y_{(H)}`. -/
theorem mapsTo_isotropyStratum (φ : IsovariantMap G X Y) (H : Subgroup G) :
    Set.MapsTo φ (MulAction.isotropyStratum X H) (MulAction.isotropyStratum Y H) := by
  intro x hx
  rw [MulAction.mem_isotropyStratum_iff, φ.stabilizer_apply]
  exact hx

/-- Continuous restriction `X_{(H)} → Y_{(H)}` of `φ : PaperLib.IsovariantMap G X Y` to exact
isotropy strata. -/
def isotropyStratumMap (φ : IsovariantMap G X Y) (H : Subgroup G) :
    C(MulAction.isotropyStratum X H, MulAction.isotropyStratum Y H) :=
  restrictSubtypeMap _ _ φ (φ.mapsTo_isotropyStratum H)

/-- Coercion formula for `φ.isotropyStratumMap H x` equals `φ x.1`. -/
@[simp, grind =]
theorem coe_isotropyStratumMap_apply (φ : IsovariantMap G X Y)
    (H : Subgroup G) (x : MulAction.isotropyStratum X H) :
    ((φ.isotropyStratumMap H x : MulAction.isotropyStratum Y H) : Y) = φ x.1 := by rfl

/-- Stratum restriction of `PaperLib.IsovariantMap.id G X` is the identity continuous map. -/
@[simp, grind =]
theorem isotropyStratumMap_id (H : Subgroup G) :
    (IsovariantMap.id G X).isotropyStratumMap H = ContinuousMap.id _ := by ext; rfl

/-- Stratum restriction is functorial with respect to composition of `PaperLib.IsovariantMap`s. -/
@[simp, grind =]
theorem isotropyStratumMap_comp (ψ : IsovariantMap G Y Z)
    (φ : IsovariantMap G X Y) (H : Subgroup G) :
    (ψ.comp φ).isotropyStratumMap H = (ψ.isotropyStratumMap H).comp (φ.isotropyStratumMap H) := by
  ext; rfl

end IsovariantMap

namespace IsovariantHomotopy

/-- Every `F : PaperLib.IsovariantHomotopy φ₀ φ₁` preserves exact isotropy strata at every time
`t : I`. -/
theorem apply_mem_isotropyStratum {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) (t : I) (x : MulAction.isotropyStratum X H) :
    F (t, x.1) ∈ MulAction.isotropyStratum Y H := by
  rw [MulAction.mem_isotropyStratum_iff, F.stabilizer_apply]
  exact x.2

/-- Continuous homotopy on exact isotropy strata `X_{(H)} → Y_{(H)}` induced by a
`PaperLib.IsovariantHomotopy`. -/
def isotropyStratumHomotopy {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) :
    (φ₀.isotropyStratumMap H).Homotopy (φ₁.isotropyStratumMap H) :=
  restrictSubtypeHomotopy _ _ F (φ₀.mapsTo_isotropyStratum H) (φ₁.mapsTo_isotropyStratum H)
    (F.apply_mem_isotropyStratum H)

/-- Coercion formula for `F.isotropyStratumHomotopy H (t, x)` equals `F (t, x.1)`. -/
@[simp, grind =]
theorem coe_isotropyStratumHomotopy_apply
    {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) (t : I)
    (x : MulAction.isotropyStratum X H) :
    ((F.isotropyStratumHomotopy H (t, x) : MulAction.isotropyStratum Y H) : Y) = F (t, x.1) := by
  rfl

end IsovariantHomotopy

namespace IsovariantHomotopic

/-- `PaperLib.IsovariantHomotopic` maps induce homotopic maps on exact isotropy strata. -/
theorem isotropyStratumMap_homotopic {φ₀ φ₁ : IsovariantMap G X Y}
    (h : IsovariantHomotopic φ₀ φ₁) (H : Subgroup G) :
    (φ₀.isotropyStratumMap H).Homotopic (φ₁.isotropyStratumMap H) :=
  h.map (·.isotropyStratumHomotopy H)

end IsovariantHomotopic

namespace IsovariantHomotopyEquiv

/-- Homotopy equivalence `X_{(H)} ≃ₕ Y_{(H)}` on exact isotropy strata induced by a
`PaperLib.IsovariantHomotopyEquiv`. -/
def isotropyStratumHomotopyEquiv (e : IsovariantHomotopyEquiv G X Y)
    (H : Subgroup G) : MulAction.isotropyStratum X H ≃ₕ MulAction.isotropyStratum Y H :=
  restrictSubtypeHomotopyEquiv _ _ e (e.toFun.mapsTo_isotropyStratum H)
    (e.invFun.mapsTo_isotropyStratum H) (fun F ↦ F.apply_mem_isotropyStratum H)
    (fun F ↦ F.apply_mem_isotropyStratum H)

/-- Forward map of `e.isotropyStratumHomotopyEquiv H` is `e.toFun.isotropyStratumMap H`. -/
@[simp, grind =]
theorem isotropyStratumHomotopyEquiv_toFun
    (e : IsovariantHomotopyEquiv G X Y) (H : Subgroup G) :
    (e.isotropyStratumHomotopyEquiv H).toFun = e.toFun.isotropyStratumMap H := by rfl

/-- Inverse map of `e.isotropyStratumHomotopyEquiv H` is `e.invFun.isotropyStratumMap H`. -/
@[simp, grind =]
theorem isotropyStratumHomotopyEquiv_invFun
    (e : IsovariantHomotopyEquiv G X Y) (H : Subgroup G) :
    (e.isotropyStratumHomotopyEquiv H).invFun = e.invFun.isotropyStratumMap H := by rfl

end IsovariantHomotopyEquiv

namespace IsovariantMap

/-- Every `φ : PaperLib.IsovariantMap G X Y` maps each fixed-point complement `X \ X^H` into
`Y \ Y^H`. -/
theorem mapsTo_fixedPointCompl (φ : IsovariantMap G X Y) (H : Subgroup G) :
    Set.MapsTo φ (MulAction.fixedPointCompl X H) (MulAction.fixedPointCompl Y H) := by
  intro x hx
  rw [MulAction.mem_fixedPointCompl_iff, φ.apply_mem_fixedPoints_iff H]
  exact hx

/-- Continuous restriction `φ^{\setminus H} : X \ X^H → Y \ Y^H` of
`φ : PaperLib.IsovariantMap G X Y` to fixed-point complements. -/
def fixedPointComplMap (φ : IsovariantMap G X Y) (H : Subgroup G) :
    C(MulAction.fixedPointCompl X H, MulAction.fixedPointCompl Y H) :=
  restrictSubtypeMap _ _ φ (φ.mapsTo_fixedPointCompl H)

/-- Coercion formula for `φ.fixedPointComplMap H x` equals `φ x.1`. -/
@[simp, grind =]
theorem coe_fixedPointComplMap_apply (φ : IsovariantMap G X Y)
    (H : Subgroup G) (x : MulAction.fixedPointCompl X H) :
    ((φ.fixedPointComplMap H x : MulAction.fixedPointCompl Y H) : Y) = φ x.1 := by rfl

/-- Complement restriction of `PaperLib.IsovariantMap.id G X` is the identity continuous map. -/
@[simp, grind =]
theorem fixedPointComplMap_id (H : Subgroup G) :
    (IsovariantMap.id G X).fixedPointComplMap H = ContinuousMap.id _ := by ext; rfl

/-- Complement restriction is functorial with respect to composition of
`PaperLib.IsovariantMap`s. -/
@[simp, grind =]
theorem fixedPointComplMap_comp (ψ : IsovariantMap G Y Z)
    (φ : IsovariantMap G X Y) (H : Subgroup G) :
    (ψ.comp φ).fixedPointComplMap H = (ψ.fixedPointComplMap H).comp (φ.fixedPointComplMap H) := by
  ext; rfl

end IsovariantMap

namespace IsovariantHomotopy

/-- Every `F : PaperLib.IsovariantHomotopy φ₀ φ₁` preserves fixed-point complements at every time
`t : I`. -/
theorem apply_mem_fixedPointCompl {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) (t : I) (x : MulAction.fixedPointCompl X H) :
    F (t, x.1) ∈ MulAction.fixedPointCompl Y H := by
  rw [MulAction.mem_fixedPointCompl_iff, F.apply_mem_fixedPoints_iff H]
  exact x.2

/-- Continuous homotopy `φ₀^{\setminus H} ~ φ₁^{\setminus H}` on fixed-point complements induced
by `F : PaperLib.IsovariantHomotopy φ₀ φ₁`. -/
def fixedPointComplHomotopy {φ₀ φ₁ : IsovariantMap G X Y}
    (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) :
    (φ₀.fixedPointComplMap H).Homotopy (φ₁.fixedPointComplMap H) :=
  restrictSubtypeHomotopy _ _ F (φ₀.mapsTo_fixedPointCompl H) (φ₁.mapsTo_fixedPointCompl H)
    (F.apply_mem_fixedPointCompl H)

/-- Coercion formula for `F.fixedPointComplHomotopy H (t, x)` equals `F (t, x.1)`. -/
@[simp, grind =]
theorem coe_fixedPointComplHomotopy_apply
    {φ₀ φ₁ : IsovariantMap G X Y} (F : IsovariantHomotopy φ₀ φ₁) (H : Subgroup G) (t : I)
    (x : MulAction.fixedPointCompl X H) :
    ((F.fixedPointComplHomotopy H (t, x) : MulAction.fixedPointCompl Y H) : Y) = F (t, x.1) := by
  rfl

end IsovariantHomotopy

namespace IsovariantHomotopic

/-- `PaperLib.IsovariantHomotopic` maps induce homotopic maps on fixed-point complements. -/
theorem fixedPointComplMap_homotopic {φ₀ φ₁ : IsovariantMap G X Y}
    (h : IsovariantHomotopic φ₀ φ₁) (H : Subgroup G) :
    (φ₀.fixedPointComplMap H).Homotopic (φ₁.fixedPointComplMap H) :=
  h.map (·.fixedPointComplHomotopy H)

end IsovariantHomotopic

namespace IsovariantHomotopyEquiv

/-- Homotopy equivalence `X \ X^H ≃ₕ Y \ Y^H` on fixed-point complements induced by a
`PaperLib.IsovariantHomotopyEquiv`. -/
def fixedPointComplHomotopyEquiv (e : IsovariantHomotopyEquiv G X Y)
    (H : Subgroup G) : MulAction.fixedPointCompl X H ≃ₕ MulAction.fixedPointCompl Y H :=
  restrictSubtypeHomotopyEquiv _ _ e (e.toFun.mapsTo_fixedPointCompl H)
    (e.invFun.mapsTo_fixedPointCompl H) (fun F ↦ F.apply_mem_fixedPointCompl H)
    (fun F ↦ F.apply_mem_fixedPointCompl H)

/-- Forward map of `e.fixedPointComplHomotopyEquiv H` is `e.toFun.fixedPointComplMap H`. -/
@[simp, grind =]
theorem fixedPointComplHomotopyEquiv_toFun
    (e : IsovariantHomotopyEquiv G X Y) (H : Subgroup G) :
    (e.fixedPointComplHomotopyEquiv H).toFun = e.toFun.fixedPointComplMap H := by rfl

/-- Inverse map of `e.fixedPointComplHomotopyEquiv H` is `e.invFun.fixedPointComplMap H`. -/
@[simp, grind =]
theorem fixedPointComplHomotopyEquiv_invFun
    (e : IsovariantHomotopyEquiv G X Y) (H : Subgroup G) :
    (e.fixedPointComplHomotopyEquiv H).invFun = e.invFun.fixedPointComplMap H := by rfl

end IsovariantHomotopyEquiv

end StrataAndComplementFunctors

/-! ### 5. Separating Nontrivial Witnesses on Real Sign Reflection -/

namespace MulAction

namespace SignReflectReal

/-- Scaling `x ↦ 2 * x` on `MulAction.SignReflectReal` as a
`Multiplicative (ZMod 2)`-equivariant homeomorphism. -/
noncomputable def scaleTwoHomeomorph :
    _root_.EquivariantHomeomorph (Multiplicative (ZMod 2)) SignReflectReal SignReflectReal where
  toHomeomorph :=
    { toFun := fun x ↦ ⟨2 * x.val⟩
      invFun := fun x ↦ ⟨x.val / 2⟩
      left_inv := fun x ↦
        _root_.MulAction.SignReflectReal.ext (mul_div_cancel_left₀ x.val two_ne_zero)
      right_inv := fun x ↦
        _root_.MulAction.SignReflectReal.ext (mul_div_cancel₀ x.val two_ne_zero)
      continuous_toFun := homeomorphReal.symm.continuous.comp
        (continuous_const.mul homeomorphReal.continuous)
      continuous_invFun := homeomorphReal.symm.continuous.comp
        (homeomorphReal.continuous.div_const 2) }
  map_smul' g x := _root_.MulAction.SignReflectReal.ext (by
    change 2 * (zmod2Sign g * x.val) = zmod2Sign g * (2 * x.val)
    ring)

/-- Scaling `scaleTwoHomeomorph x` multiplies the underlying coordinate by `2`. -/
@[simp, grind =]
theorem scaleTwoHomeomorph_val (x : SignReflectReal) :
    (scaleTwoHomeomorph x).val = 2 * x.val := by rfl

/-- Scaling `x ↦ 2 * x` on `MulAction.SignReflectReal` is a
`PaperLib.IsovariantHomotopyEquiv`. -/
@[expose] noncomputable def scaleTwoIsovariantHomotopyEquiv :
    IsovariantHomotopyEquiv (Multiplicative (ZMod 2)) SignReflectReal SignReflectReal :=
  IsovariantHomotopyEquiv.ofEquivariantHomeomorph scaleTwoHomeomorph

/-- Constant map `x ↦ 0` on `MulAction.SignReflectReal` as a
`Multiplicative (ZMod 2)`-equivariant map. -/
def constZeroEquivariantMap :
    _root_.EquivariantMap (Multiplicative (ZMod 2)) SignReflectReal SignReflectReal :=
  _root_.EquivariantMap.constOfFixed (Multiplicative (ZMod 2)) SignReflectReal ⟨0⟩
    (fun g ↦ _root_.MulAction.SignReflectReal.ext (mul_zero (zmod2Sign g)))

/-- Constant map `constZeroEquivariantMap x` evaluates to `⟨0⟩`. -/
@[simp, grind =]
theorem constZeroEquivariantMap_apply (x : SignReflectReal) :
    constZeroEquivariantMap x = ⟨0⟩ := by rfl

/-- Straight-line `Multiplicative (ZMod 2)`-equivariant homotopy `F(t, x) = (1 - t) x` from
`EquivariantMap.id` to `constZeroEquivariantMap` on `MulAction.SignReflectReal`. -/
@[expose] def idToConstZeroHomotopy :
    _root_.EquivariantHomotopy (_root_.EquivariantMap.id (Multiplicative (ZMod 2)) SignReflectReal)
      constZeroEquivariantMap where
  toHomotopy :=
    { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) * p.2.val⟩
      continuous_toFun := homeomorphReal.symm.continuous.comp
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (homeomorphReal.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ _root_.MulAction.SignReflectReal.ext (by simp)
      map_one_left := fun x ↦ _root_.MulAction.SignReflectReal.ext (by simp) }
  prop' t g x := _root_.MulAction.SignReflectReal.ext (by
    change (1 - (t : ℝ)) * (zmod2Sign g * x.val) = zmod2Sign g * ((1 - (t : ℝ)) * x.val)
    ring)

/-- The constant map `constZeroEquivariantMap` on `MulAction.SignReflectReal` is an
`EquivariantHomotopyEquiv`. -/
@[expose] def constZeroEquivariantHomotopyEquiv :
    EquivariantHomotopyEquiv (Multiplicative (ZMod 2)) SignReflectReal SignReflectReal :=
  ⟨constZeroEquivariantMap, _root_.EquivariantMap.id (Multiplicative (ZMod 2)) SignReflectReal,
    ⟨idToConstZeroHomotopy.symm⟩, ⟨idToConstZeroHomotopy.symm⟩⟩

/-- The constant map `constZeroEquivariantMap` on `MulAction.SignReflectReal` is a Bredon weak
equivalence. -/
theorem isBredonWeakEquiv_constZero : constZeroEquivariantMap.IsBredonWeakEquiv :=
  constZeroEquivariantHomotopyEquiv.isBredonWeakEquiv

/-- Despite being an `EquivariantHomotopyEquiv` and a Bredon weak equivalence,
`constZeroEquivariantMap` on `MulAction.SignReflectReal` is *not* isovariant. -/
theorem not_isIsovariant_constZero : ¬ EquivariantMap.IsIsovariant constZeroEquivariantMap := by
  rw [EquivariantMap.isIsovariant_iff_smul_eq_iff]
  intro h
  have hfix : Multiplicative.ofAdd (1 : ZMod 2) • constZeroEquivariantMap ⟨1⟩ =
      constZeroEquivariantMap ⟨1⟩ :=
    _root_.MulAction.SignReflectReal.ext
      (by rw [constZeroEquivariantMap_apply, smul_val]; exact mul_zero _)
  have h1 := congrArg SignReflectReal.val ((h (Multiplicative.ofAdd (1 : ZMod 2)) ⟨1⟩).mp hfix)
  rw [smul_val, zmod2Sign_gen] at h1
  norm_num at h1

/-- Trivial `Multiplicative (ZMod 2)`-action on global fixed points
`MulAction.fixedPoints ⊤ MulAction.SignReflectReal`. -/
instance instMulActionFixedPointsTop :
    _root_.MulAction (Multiplicative (ZMod 2))
      (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal) where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma zero_mem_fixedPoints_top :
    (⟨0⟩ : SignReflectReal) ∈
      fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal :=
  fun g ↦ _root_.MulAction.SignReflectReal.ext (mul_zero (zmod2Sign (g : Multiplicative (ZMod 2))))

/-- `MulAction.SignReflectReal` and its global fixed-point subspace `{0}` are
`Multiplicative (ZMod 2)`-equivariantly homotopy equivalent. -/
theorem nonempty_equivariantHomotopyEquiv_fixedPoints_top :
    Nonempty
      (EquivariantHomotopyEquiv (Multiplicative (ZMod 2)) SignReflectReal
        (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal)) := by
  let z₀ : fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal :=
    ⟨⟨0⟩, zero_mem_fixedPoints_top⟩
  let toZero : _root_.EquivariantMap (Multiplicative (ZMod 2)) SignReflectReal
      (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal) :=
    _root_.EquivariantMap.constOfFixed _ _ z₀ (fun _ ↦ rfl)
  let inclZero : _root_.EquivariantMap (Multiplicative (ZMod 2))
      (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal)
      SignReflectReal :=
    { toContinuousMap := ⟨Subtype.val, continuous_subtype_val⟩
      map_smul' := fun g z ↦ (z.2 ⟨g, Subgroup.mem_top g⟩).symm }
  have hcomp_left : inclZero.comp toZero = constZeroEquivariantMap := by ext; rfl
  have hcomp_right :
      toZero.comp inclZero =
        _root_.EquivariantMap.id (Multiplicative (ZMod 2))
          (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal) := by
    ext z
    have hfix :=
      congrArg SignReflectReal.val (z.2 ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_top _⟩)
    rw [Subgroup.smul_def, smul_val, zmod2Sign_gen] at hfix
    change (0 : ℝ) = z.1.val
    linarith
  exact ⟨⟨toZero, inclZero, hcomp_left ▸ ⟨idToConstZeroHomotopy.symm⟩,
    hcomp_right ▸ EquivariantHomotopic.refl _⟩⟩

/-- Despite being `Multiplicative (ZMod 2)`-equivariantly homotopy equivalent,
`MulAction.SignReflectReal` and `{0}` admit *no* `PaperLib.IsovariantHomotopyEquiv`. -/
theorem isEmpty_isovariantHomotopyEquiv_fixedPoints_top :
    IsEmpty
      (IsovariantHomotopyEquiv (Multiplicative (ZMod 2)) SignReflectReal
        (fixedPoints (⊤ : Subgroup (Multiplicative (ZMod 2))) SignReflectReal)) := by
  refine ⟨fun e ↦ ?_⟩
  let H : Subgroup (Multiplicative (ZMod 2)) := ⊤
  let hEq := e.fixedPointComplHomotopyEquiv H
  have hx : (⟨1⟩ : SignReflectReal) ∈ fixedPointCompl SignReflectReal H := by
    rw [mem_fixedPointCompl_iff]
    intro hmem
    have hfix := congrArg SignReflectReal.val
      (hmem ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_top _⟩)
    rw [Subgroup.smul_def, smul_val, zmod2Sign_gen] at hfix
    norm_num at hfix
  exact (hEq.toFun ⟨⟨1⟩, hx⟩).2 fun _ ↦ rfl

/-- Negation `x ↦ -x` on `MulAction.SignReflectReal` as a `Multiplicative (ZMod 2)`-isovariant
map. -/
def negIsovariantMap :
    IsovariantMap (Multiplicative (ZMod 2)) SignReflectReal SignReflectReal where
  toEquivariantMap :=
    { toContinuousMap :=
        ⟨fun x ↦ ⟨-x.val⟩, homeomorphReal.symm.continuous.comp homeomorphReal.continuous.neg⟩
      map_smul' := fun g x ↦ _root_.MulAction.SignReflectReal.ext (by
        change -(zmod2Sign g * x.val) = zmod2Sign g * (-x.val)
        ring) }
  stabilizer_eq' x :=
    TauCeti.MulAction.stabilizer_eq_of_injective
      (fun y : SignReflectReal ↦ (⟨-y.val⟩ : SignReflectReal))
      (fun _ _ h ↦ _root_.MulAction.SignReflectReal.ext
        (neg_inj.mp (congrArg SignReflectReal.val h)))
      (fun g y ↦ _root_.MulAction.SignReflectReal.ext (by
        change -(zmod2Sign g * y.val) = zmod2Sign g * (-y.val)
        ring))
      x

/-- Negation `negIsovariantMap x` negates the underlying real coordinate. -/
@[simp, grind =]
theorem negIsovariantMap_val (x : SignReflectReal) :
    (negIsovariantMap x).val = -x.val := by rfl

/-- Negative `[Nontrivial]` witness for `PaperLib.IsovariantHomotopic`: on
`MulAction.SignReflectReal`, the identity `PaperLib.IsovariantMap.id` and negation
`negIsovariantMap` are *not* `Multiplicative (ZMod 2)`-isovariantly homotopic, since any isovariant
homotopy would join `1` to `-1` in `ℝ` without passing through `0`, contradicting the intermediate
value theorem. -/
theorem not_isovariantHomotopic_id_neg :
    ¬ IsovariantHomotopic
      (IsovariantMap.id (G := Multiplicative (ZMod 2)) SignReflectReal) negIsovariantMap := by
  rintro ⟨H⟩
  -- Step 1: Extract the continuous path traced by `1 : ℝ` under the homotopy `H`.
  let f : ℝ → ℝ := fun r ↦ (H (Set.projIcc (0 : ℝ) 1 zero_le_one r, ⟨1⟩)).val
  have hf_cont : Continuous f :=
    homeomorphReal.continuous.comp <| H.continuous.comp <|
      continuous_projIcc.prodMk continuous_const
  have hf0 : f 0 = 1 := by
    change (H (Set.projIcc (0 : ℝ) 1 zero_le_one 0, ⟨1⟩)).val = 1
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := Set.projIcc_left zero_le_one
    rw [h0, H.apply_zero, IsovariantMap.id_apply]
  have hf1 : f 1 = -1 := by
    change (H (Set.projIcc (0 : ℝ) 1 zero_le_one 1, ⟨1⟩)).val = -1
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := Set.projIcc_right zero_le_one
    rw [h1, H.apply_one, negIsovariantMap_val]
  -- Step 2: Apply the intermediate value theorem to find a time where the path crosses `0`.
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hf0, hf1]; norm_num
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn h0_mem
  have ht0 : (H (Set.projIcc (0 : ℝ) 1 zero_le_one t, ⟨1⟩)).val = 0 := ht
  -- Step 3: Exact stabilizer preservation at `t` forces `-1` to fix `⟨1⟩`, contradiction.
  have hstab := H.stabilizer_apply (Set.projIcc (0 : ℝ) 1 zero_le_one t) ⟨1⟩
  have hfix : Multiplicative.ofAdd (1 : ZMod 2) ∈
      stabilizer (Multiplicative (ZMod 2))
        (H (Set.projIcc (0 : ℝ) 1 zero_le_one t, ⟨1⟩)) := by
    rw [mem_stabilizer_iff]
    exact _root_.MulAction.SignReflectReal.ext (by rw [smul_val, ht0, mul_zero])
  rw [hstab, mem_stabilizer_iff] at hfix
  have h1 := congrArg SignReflectReal.val hfix
  rw [smul_val, zmod2Sign_gen] at h1
  norm_num at h1

end SignReflectReal

/-- Non-vacuity witness: there exist a `[Nontrivial]` group `G`, a `[Nontrivial]` topological
`G`-space `X`, and an isovariant map `f : EquivariantMap G X X` (`x ↦ 2x` on
`MulAction.SignReflectReal`). -/
theorem exists_nontrivial_isIsovariant :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : _root_.MulAction G X)
      (f : _root_.EquivariantMap G X X),
      Nontrivial G ∧ Nontrivial X ∧ EquivariantMap.IsIsovariant f :=
  ⟨Multiplicative (ZMod 2), SignReflectReal, inferInstance, inferInstance, inferInstance,
    SignReflectReal.scaleTwoHomeomorph.toEquivariantMap,
    nontrivial_zmod2, inferInstance,
    EquivariantHomeomorph.isIsovariant SignReflectReal.scaleTwoHomeomorph⟩

/-- Non-tautology witness: there exist a `[Nontrivial]` group `G`, a `[Nontrivial]` topological
`G`-space `X`, and an `EquivariantMap` (`x ↦ 0` on `MulAction.SignReflectReal`) that is an
`EquivariantHomotopyEquiv` and a Bredon weak equivalence yet satisfies
`¬ PaperLib.EquivariantMap.IsIsovariant f`. -/
theorem exists_nontrivial_not_isIsovariant :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : _root_.MulAction G X)
      (f : _root_.EquivariantMap G X X),
      Nontrivial G ∧ Nontrivial X ∧ f.IsBredonWeakEquiv ∧ ¬ EquivariantMap.IsIsovariant f :=
  ⟨Multiplicative (ZMod 2), SignReflectReal, inferInstance, inferInstance, inferInstance,
    SignReflectReal.constZeroEquivariantMap,
    nontrivial_zmod2, inferInstance,
    SignReflectReal.isBredonWeakEquiv_constZero,
    SignReflectReal.not_isIsovariant_constZero⟩

end MulAction

end PaperLib

end
