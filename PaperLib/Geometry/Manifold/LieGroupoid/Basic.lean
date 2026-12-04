module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.Submersion.Basic

import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Lie Groupoids, Regularity, and Isotropy Groupoids

This module develops the foundational definitions and algebraic-geometric properties of Lie
groupoids over real smooth manifolds, following Mackenzie (2005) and Moerdijk--Mrčun (2003):

1. `LieGroupoid`: a smooth groupoid `G ⇉ M` consisting of smooth real manifolds `G` (arrows) and
   `M` (objects) with smooth source `src : G → M`, target `tgt : G → M`, unit `unit : M → G`,
   inversion `inv : G → G`, and multiplication `mul : G → G → G` smooth on the composable locus
   `{(g, h) ∈ G × G | src g = tgt h}`, such that `src` and `tgt` are smooth submersions and the
   groupoid identities hold for composable pairs `(g, h)` with `src g = tgt h` (so
   `src (mul g h) = src h` and `tgt (mul g h) = tgt g`).
2. Derived groupoid identities (`unit_injective`, `src_surjective`, `tgt_surjective`, `inv_inv`,
   `inv_unit`, `inv_mul`, `mul_left_cancel`, `mul_right_cancel`, `eq_unit_of_mul_self`) and the
   canonical `CategoryTheory.Groupoid M` bridge `toCategoryGroupoid`.
3. `IsRegular`, `isotropyGroup`, `isotropySet`, and `isotropyLieGroupoid`: constant-rank
   anchor `(tgt, src) : G → M × M`, vertex isotropy groups `src⁻¹(p) ∩ tgt⁻¹(p)`, the isotropy
   bundle `I_G = {g ∈ G | src g = tgt g}`, and its induced Lie groupoid structure.
4. Canonical constructors `ofLieGroup` (a smooth Lie group as a one-object Lie groupoid) and `pair`
   (the pair Lie groupoid `M × M ⇉ M`), together with non-degenerate witnesses.

## Main declarations

* `LieGroupoid`: smooth groupoid structure on manifolds `G` and `M`.
* `LieGroupoid.Composable`: the composable arrow locus `{(g, h) ∈ G × G | src g = tgt h}`.
* `LieGroupoid.toCategoryGroupoid`: `CategoryTheory.Groupoid M` induced by a Lie groupoid.
* `LieGroupoid.IsRegular`: constant-rank condition for the anchor `(tgt, src) : G → M × M`.
* `LieGroupoid.isotropyGroup`, `LieGroupoid.isotropySet`, `LieGroupoid.isotropyLieGroupoid`:
  vertex isotropy groups and isotropy Lie groupoids.
* `LieGroupoid.ofLieGroup`, `LieGroupoid.pair`: Lie group and pair Lie groupoid constructors.
-/

public section

open Function Manifold Module Set Topology
open scoped ContDiff LieGroup Manifold

universe u v w z u₁ u₂

/-! ### Core structure of a Lie groupoid -/

/-- A Lie groupoid `G ⇉ M` over real smooth manifolds `M` (base/objects) and `G` (arrows),
equipped with smooth source `src`, target `tgt`, unit `unit`, inversion `inv`, and multiplication
`mul` smooth on the composable locus `{(g, h) ∈ G × G | src g = tgt h}`, with `src` and `tgt`
smooth submersions. Composable pairs `(g, h)` satisfy `src g = tgt h`, with `src (mul g h) = src h`
and `tgt (mul g h) = tgt g`. -/
structure LieGroupoid {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (G : Type z) [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G] where
  /-- The source map `α : G → M`. -/
  src : G → M
  /-- The target map `β : G → M`. -/
  tgt : G → M
  /-- The unit section `1 : M → G`. -/
  unit : M → G
  /-- The inversion map `ι : G → G`. -/
  inv : G → G
  /-- Partial multiplication `m : G × G → G`, specified on composable pairs `src g = tgt h`. -/
  mul : G → G → G
  /-- Source of a unit arrow: `src (unit x) = x`. -/
  src_unit (x : M) : src (unit x) = x
  /-- Target of a unit arrow: `tgt (unit x) = x`. -/
  tgt_unit (x : M) : tgt (unit x) = x
  /-- Source of a composite arrow: `src (mul g h) = src h` when `src g = tgt h`. -/
  src_mul {g h : G} (hgh : src g = tgt h) : src (mul g h) = src h
  /-- Target of a composite arrow: `tgt (mul g h) = tgt g` when `src g = tgt h`. -/
  tgt_mul {g h : G} (hgh : src g = tgt h) : tgt (mul g h) = tgt g
  /-- Right unit law: `mul g (unit (src g)) = g`. -/
  mul_unit_right (g : G) : mul g (unit (src g)) = g
  /-- Left unit law: `mul (unit (tgt g)) g = g`. -/
  mul_unit_left (g : G) : mul (unit (tgt g)) g = g
  /-- Associativity of multiplication on composable triples. -/
  mul_assoc {g h k : G} (hgh : src g = tgt h) (hhk : src h = tgt k) :
    mul (mul g h) k = mul g (mul h k)
  /-- Source of an inverse arrow: `src (inv g) = tgt g`. -/
  src_inv (g : G) : src (inv g) = tgt g
  /-- Target of an inverse arrow: `tgt (inv g) = src g`. -/
  tgt_inv (g : G) : tgt (inv g) = src g
  /-- Right inverse law: `mul g (inv g) = unit (tgt g)`. -/
  mul_inv_right (g : G) : mul g (inv g) = unit (tgt g)
  /-- Left inverse law: `mul (inv g) g = unit (src g)`. -/
  mul_inv_left (g : G) : mul (inv g) g = unit (src g)
  /-- Smoothness of the source map. -/
  contMDiff_src : ContMDiff IG IM ∞ src
  /-- Smoothness of the target map. -/
  contMDiff_tgt : ContMDiff IG IM ∞ tgt
  /-- Smoothness of the unit map. -/
  contMDiff_unit : ContMDiff IM IG ∞ unit
  /-- Smoothness of the inversion map. -/
  contMDiff_inv : ContMDiff IG IG ∞ inv
  /-- Smoothness of multiplication restricted to composable pairs. -/
  contMDiffOn_mul :
    ContMDiffOn (IG.prod IG) IG ∞ (fun p : G × G ↦ mul p.1 p.2) {p : G × G | src p.1 = tgt p.2}
  /-- The source map is a smooth submersion. -/
  isSubmersion_src : Manifold.IsSubmersion IG IM ∞ src
  /-- The target map is a smooth submersion. -/
  isSubmersion_tgt : Manifold.IsSubmersion IG IM ∞ tgt

attribute [simp] LieGroupoid.src_unit LieGroupoid.tgt_unit LieGroupoid.src_mul
  LieGroupoid.tgt_mul LieGroupoid.mul_unit_right LieGroupoid.mul_unit_left
  LieGroupoid.src_inv LieGroupoid.tgt_inv LieGroupoid.mul_inv_right LieGroupoid.mul_inv_left

namespace LieGroupoid

section BasicTheory

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {M : Type w} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {G : Type z} [TopologicalSpace G] [ChartedSpace HG G] [IsManifold IG ∞ G]
  (LG : LieGroupoid IM IG M G)

/-- The composable arrow locus `G₂ = {(g, h) ∈ G × G | src g = tgt h}`. -/
@[expose] def Composable : Set (G × G) := {p : G × G | LG.src p.1 = LG.tgt p.2}

/-- Membership characterization for `LieGroupoid.Composable`. -/
@[simp] theorem mem_composable_iff (p : G × G) : p ∈ LG.Composable ↔ LG.src p.1 = LG.tgt p.2 :=
  Iff.rfl

/-- The unit section `unit : M → G` is injective. -/
theorem unit_injective : Function.Injective LG.unit := fun x y h ↦ by
  simpa using congrArg LG.src h

/-- The source map `src : G → M` is surjective. -/
theorem src_surjective : Function.Surjective LG.src := fun x ↦ ⟨LG.unit x, LG.src_unit x⟩

/-- The target map `tgt : G → M` is surjective. -/
theorem tgt_surjective : Function.Surjective LG.tgt := fun x ↦ ⟨LG.unit x, LG.tgt_unit x⟩

/-- Left cancellation for composable arrows: if `src g = tgt h₁ = tgt h₂` and
`mul g h₁ = mul g h₂`, then `h₁ = h₂`. -/
theorem mul_left_cancel {g h₁ h₂ : G} (hgh₁ : LG.src g = LG.tgt h₁)
    (hgh₂ : LG.src g = LG.tgt h₂) (heq : LG.mul g h₁ = LG.mul g h₂) : h₁ = h₂ := by
  have h1 : LG.mul (LG.inv g) (LG.mul g h₁) = LG.mul (LG.inv g) (LG.mul g h₂) :=
    congrArg (LG.mul (LG.inv g)) heq
  rw [← LG.mul_assoc (by simp) hgh₁, ← LG.mul_assoc (by simp) hgh₂,
    LG.mul_inv_left, hgh₁, LG.mul_unit_left, ← hgh₁, hgh₂, LG.mul_unit_left] at h1
  exact h1

/-- Right cancellation for composable arrows: if `src g₁ = src g₂ = tgt h` and
`mul g₁ h = mul g₂ h`, then `g₁ = g₂`. -/
theorem mul_right_cancel {g₁ g₂ h : G} (hg₁h : LG.src g₁ = LG.tgt h)
    (hg₂h : LG.src g₂ = LG.tgt h) (heq : LG.mul g₁ h = LG.mul g₂ h) : g₁ = g₂ := by
  have h1 : LG.mul (LG.mul g₁ h) (LG.inv h) = LG.mul (LG.mul g₂ h) (LG.inv h) :=
    congrArg (fun x ↦ LG.mul x (LG.inv h)) heq
  rw [LG.mul_assoc hg₁h (by simp), LG.mul_assoc hg₂h (by simp),
    LG.mul_inv_right, ← hg₁h, LG.mul_unit_right, hg₁h, ← hg₂h, LG.mul_unit_right] at h1
  exact h1

/-- Involution property of inversion: `inv (inv g) = g`. -/
@[simp] theorem inv_inv (g : G) : LG.inv (LG.inv g) = g := by
  refine LG.mul_left_cancel (g := LG.inv g) (by simp) (by simp) ?_
  rw [LG.mul_inv_right, LG.mul_inv_left, LG.tgt_inv]

/-- Inversion fixes unit arrows: `inv (unit x) = unit x`. -/
@[simp] theorem inv_unit (x : M) : LG.inv (LG.unit x) = LG.unit x := by
  refine LG.mul_left_cancel (g := LG.unit x) (by simp) (by simp) ?_
  have h1 : LG.mul (LG.unit x) (LG.inv (LG.unit x)) = LG.unit x := by
    rw [LG.mul_inv_right, LG.tgt_unit]
  have h2 : LG.mul (LG.unit x) (LG.unit x) = LG.unit x := by
    simpa using LG.mul_unit_right (LG.unit x)
  exact h1.trans h2.symm

/-- Anti-multiplicativity of inversion on composable pairs:
`inv (mul g h) = mul (inv h) (inv g)` when `src g = tgt h`. -/
theorem inv_mul {g h : G} (hgh : LG.src g = LG.tgt h) :
    LG.inv (LG.mul g h) = LG.mul (LG.inv h) (LG.inv g) := by
  have hc1 : LG.src (LG.inv h) = LG.tgt (LG.inv g) := by rw [LG.src_inv, LG.tgt_inv, hgh]
  have hc2 : LG.src h = LG.tgt (LG.mul (LG.inv h) (LG.inv g)) := by
    rw [LG.tgt_mul hc1, LG.tgt_inv]
  have hc3 : LG.src (LG.mul g h) = LG.tgt (LG.mul (LG.inv h) (LG.inv g)) := by
    rw [LG.src_mul hgh, hc2]
  refine LG.mul_left_cancel (g := LG.mul g h) (by simp [hgh]) hc3 ?_
  rw [LG.mul_inv_right, LG.tgt_mul hgh]
  calc
    LG.unit (LG.tgt g) = LG.mul g (LG.inv g) := (LG.mul_inv_right g).symm
    _ = LG.mul g (LG.mul (LG.unit (LG.tgt (LG.inv g))) (LG.inv g)) := by rw [LG.mul_unit_left]
    _ = LG.mul g (LG.mul (LG.unit (LG.tgt h)) (LG.inv g)) := by rw [LG.tgt_inv, hgh]
    _ = LG.mul g (LG.mul (LG.mul h (LG.inv h)) (LG.inv g)) := by rw [LG.mul_inv_right]
    _ = LG.mul g (LG.mul h (LG.mul (LG.inv h) (LG.inv g))) := by
        rw [LG.mul_assoc (by simp) (by simp [hgh])]
    _ = LG.mul (LG.mul g h) (LG.mul (LG.inv h) (LG.inv g)) := (LG.mul_assoc hgh hc2).symm

/-- An idempotent arrow `mul g g = g` (with `src g = tgt g`) is a unit arrow. -/
theorem eq_unit_of_mul_self {g : G} (hgg : LG.src g = LG.tgt g) (hidem : LG.mul g g = g) :
    g = LG.unit (LG.src g) := by
  refine LG.mul_left_cancel (g := g) hgg (by simp) ?_
  rw [hidem, LG.mul_unit_right]

/-- A Lie groupoid `G ⇉ M` induces a `CategoryTheory.Groupoid M` whose morphisms `x ⟶ y` are
arrows `g : G` with `src g = x` and `tgt g = y`, composed via `f ≫ k = mul k f`. -/
@[expose, instance_reducible]
def toCategoryGroupoid : CategoryTheory.Groupoid M where
  Hom x y := {g : G // LG.src g = x ∧ LG.tgt g = y}
  id x := ⟨LG.unit x, LG.src_unit x, LG.tgt_unit x⟩
  comp {x y z} f k := ⟨LG.mul k.1 f.1,
    by rw [LG.src_mul (k.2.1.trans f.2.2.symm), f.2.1],
    by rw [LG.tgt_mul (k.2.1.trans f.2.2.symm), k.2.2]⟩
  id_comp f := Subtype.ext (by
    change LG.mul f.1 (LG.unit _) = f.1
    have hs : LG.unit (LG.src f.1) = LG.unit _ := congrArg LG.unit f.2.1
    rw [← hs, LG.mul_unit_right])
  comp_id f := Subtype.ext (by
    change LG.mul (LG.unit _) f.1 = f.1
    have ht : LG.unit (LG.tgt f.1) = LG.unit _ := congrArg LG.unit f.2.2
    rw [← ht, LG.mul_unit_left])
  assoc f k l := Subtype.ext (
    (LG.mul_assoc (l.2.1.trans k.2.2.symm) (k.2.1.trans f.2.2.symm)).symm)
  inv f := ⟨LG.inv f.1, by simp [f.2.2], by simp [f.2.1]⟩
  inv_comp f := Subtype.ext (by
    change LG.mul f.1 (LG.inv f.1) = LG.unit _
    rw [LG.mul_inv_right, f.2.2])
  comp_inv f := Subtype.ext (by
    change LG.mul (LG.inv f.1) f.1 = LG.unit _
    rw [LG.mul_inv_left, f.2.1])

/-! ### Regular Lie groupoids and isotropy groupoids -/

/-- A Lie groupoid `G ⇉ M` is regular if its anchor `(tgt, src) : G → M × M` has constant rank
across all arrows `g ∈ G`. -/
@[expose] def IsRegular : Prop :=
  ∃ r : ℕ, ∀ g : G,
    Module.finrank ℝ
      (LinearMap.range
        ((mfderiv IG (IM.prod IM) (fun x : G ↦ (LG.tgt x, LG.src x)) g :
          TangentSpace IG g →L[ℝ] TangentSpace (IM.prod IM) (LG.tgt g, LG.src g)) :
          TangentSpace IG g →ₗ[ℝ] TangentSpace (IM.prod IM) (LG.tgt g, LG.src g))) = r

/-- The isotropy locus `I_G = {g ∈ G | src g = tgt g}` of a Lie groupoid. -/
@[expose] def isotropySet : Set G := {g : G | LG.src g = LG.tgt g}

/-- Membership characterization for `LieGroupoid.isotropySet`. -/
@[simp] theorem mem_isotropySet_iff (g : G) : g ∈ LG.isotropySet ↔ LG.src g = LG.tgt g :=
  Iff.rfl

/-- The isotropy locus `I_G = {g ∈ G | src g = tgt g}` is closed when `M` is Hausdorff. -/
theorem isClosed_isotropySet [T2Space M] : IsClosed LG.isotropySet :=
  isClosed_eq LG.contMDiff_src.continuous LG.contMDiff_tgt.continuous

/-- The vertex isotropy group `I_p = {g ∈ G | src g = p ∧ tgt g = p}` at `p ∈ M`, equipped with
its canonical group structure. -/
@[expose] def isotropyGroup (p : M) : Type z := {g : G // LG.src g = p ∧ LG.tgt g = p}

instance instGroupIsotropyGroup (p : M) : Group (LG.isotropyGroup p) where
  mul a b := ⟨LG.mul a.1 b.1,
    by rw [LG.src_mul (a.2.1.trans b.2.2.symm), b.2.1],
    by rw [LG.tgt_mul (a.2.1.trans b.2.2.symm), a.2.2]⟩
  one := ⟨LG.unit p, LG.src_unit p, LG.tgt_unit p⟩
  inv a := ⟨LG.inv a.1, by simp [a.2.2], by simp [a.2.1]⟩
  mul_assoc a b c := Subtype.ext (
    LG.mul_assoc (a.2.1.trans b.2.2.symm) (b.2.1.trans c.2.2.symm))
  one_mul a := Subtype.ext (by
    change LG.mul (LG.unit p) a.1 = a.1
    have ht : LG.unit (LG.tgt a.1) = LG.unit p := congrArg LG.unit a.2.2
    rw [← ht, LG.mul_unit_left])
  mul_one a := Subtype.ext (by
    change LG.mul a.1 (LG.unit p) = a.1
    have hs : LG.unit (LG.src a.1) = LG.unit p := congrArg LG.unit a.2.1
    rw [← hs, LG.mul_unit_right])
  inv_mul_cancel a := Subtype.ext (by
    change LG.mul (LG.inv a.1) a.1 = LG.unit p
    rw [LG.mul_inv_left, a.2.1])

/-- When the isotropy locus `I_G = {g ∈ G | src g = tgt g}` is modeled by a smooth manifold `IG₀`
via a topological embedding `ι : IG₀ → G` with range `I_G` such that the restricted source map is
a smooth submersion and restricted multiplication is smooth on composable pairs, `IG₀ ⇉ M` carries
a canonical Lie groupoid structure. -/
noncomputable def isotropyLieGroupoid
    {EI HI : Type u₁} [NormedAddCommGroup EI] [NormedSpace ℝ EI]
    [TopologicalSpace HI] (II : ModelWithCorners ℝ EI HI)
    {IG₀ : Type u₂} [TopologicalSpace IG₀] [ChartedSpace HI IG₀] [IsManifold II ∞ IG₀]
    (emb : IG₀ → G) (hemb_inj : Function.Injective emb)
    (hemb_range : Set.range emb = LG.isotropySet)
    (hemb_smooth : ContMDiff II IG ∞ emb)
    (lift : G → IG₀)
    (hemb_lift : ∀ {g : G}, g ∈ LG.isotropySet → emb (lift g) = g)
    (hcont_lift : ContMDiffOn IG II ∞ lift LG.isotropySet)
    (hsubm_src : Manifold.IsSubmersion II IM ∞ (LG.src ∘ emb)) :
    LieGroupoid IM II M IG₀ where
  src u := LG.src (emb u)
  tgt u := LG.tgt (emb u)
  unit x := lift (LG.unit x)
  inv u := lift (LG.inv (emb u))
  mul u v := lift (LG.mul (emb u) (emb v))
  src_unit x := by
    rw [hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit]), LG.src_unit]
  tgt_unit x := by
    rw [hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit]), LG.tgt_unit]
  src_mul {u v} huv := by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hv : LG.src (emb v) = LG.tgt (emb v) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self v
    have hmul_iso : LG.mul (emb u) (emb v) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_mul huv, LG.tgt_mul huv, ← hu, huv, hv]
    rw [hemb_lift hmul_iso, LG.src_mul huv]
  tgt_mul {u v} huv := by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hv : LG.src (emb v) = LG.tgt (emb v) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self v
    have hmul_iso : LG.mul (emb u) (emb v) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_mul huv, LG.tgt_mul huv, ← hu, huv, hv]
    rw [hemb_lift hmul_iso, LG.tgt_mul huv]
  mul_unit_right u := hemb_inj (by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have h1 : emb (lift (LG.unit (LG.src (emb u)))) = LG.unit (LG.src (emb u)) :=
      hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit])
    have hmul_iso : LG.mul (emb u) (emb (lift (LG.unit (LG.src (emb u))))) ∈ LG.isotropySet := by
      rw [h1, LG.mul_unit_right]; exact hu
    rw [hemb_lift hmul_iso, h1, LG.mul_unit_right])
  mul_unit_left u := hemb_inj (by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have h1 : emb (lift (LG.unit (LG.tgt (emb u)))) = LG.unit (LG.tgt (emb u)) :=
      hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit])
    have hmul_iso : LG.mul (emb (lift (LG.unit (LG.tgt (emb u))))) (emb u) ∈ LG.isotropySet := by
      rw [h1, LG.mul_unit_left]; exact hu
    rw [hemb_lift hmul_iso, h1, LG.mul_unit_left])
  mul_assoc {u v w} huv hvw := hemb_inj (by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hv : LG.src (emb v) = LG.tgt (emb v) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self v
    have hw : LG.src (emb w) = LG.tgt (emb w) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self w
    have huv_iso : LG.mul (emb u) (emb v) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_mul huv, LG.tgt_mul huv, ← hu, huv, hv]
    have hvw_iso : LG.mul (emb v) (emb w) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_mul hvw, LG.tgt_mul hvw, ← hv, hvw, hw]
    have h1 : emb (lift (LG.mul (emb u) (emb v))) = LG.mul (emb u) (emb v) := hemb_lift huv_iso
    have h2 : emb (lift (LG.mul (emb v) (emb w))) = LG.mul (emb v) (emb w) := hemb_lift hvw_iso
    have hl_iso : LG.mul (emb (lift (LG.mul (emb u) (emb v)))) (emb w) ∈ LG.isotropySet := by
      rw [h1, mem_isotropySet_iff]
      have hc : LG.src (LG.mul (emb u) (emb v)) = LG.tgt (emb w) := by
        rw [LG.src_mul huv]; exact hvw
      rw [LG.src_mul hc, LG.tgt_mul hc, LG.tgt_mul huv, ← hu, huv]
      exact hw.trans (hvw.symm.trans hv)
    have hr_iso : LG.mul (emb u) (emb (lift (LG.mul (emb v) (emb w)))) ∈ LG.isotropySet := by
      rw [h2, mem_isotropySet_iff]
      have hc : LG.src (emb u) = LG.tgt (LG.mul (emb v) (emb w)) := by
        rw [LG.tgt_mul hvw]; exact huv
      rw [LG.src_mul hc, LG.tgt_mul hc, LG.src_mul hvw, ← hu, huv]
      exact hw.trans (hvw.symm.trans hv)
    rw [hemb_lift hl_iso, h1, hemb_lift hr_iso, h2, LG.mul_assoc huv hvw])
  src_inv u := by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hinv_iso : LG.inv (emb u) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_inv, LG.tgt_inv, hu]
    rw [hemb_lift hinv_iso, LG.src_inv]
  tgt_inv u := by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hinv_iso : LG.inv (emb u) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_inv, LG.tgt_inv, hu]
    rw [hemb_lift hinv_iso, LG.tgt_inv]
  mul_inv_right u := hemb_inj (by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hinv_iso : LG.inv (emb u) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_inv, LG.tgt_inv, hu]
    have h1 : emb (lift (LG.inv (emb u))) = LG.inv (emb u) := hemb_lift hinv_iso
    have hmul_iso : LG.mul (emb u) (emb (lift (LG.inv (emb u)))) ∈ LG.isotropySet := by
      rw [h1, LG.mul_inv_right]; exact by simp only [mem_isotropySet_iff, src_unit, tgt_unit]
    rw [hemb_lift hmul_iso, h1, LG.mul_inv_right,
      hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit])])
  mul_inv_left u := hemb_inj (by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    have hinv_iso : LG.inv (emb u) ∈ LG.isotropySet := by
      rw [mem_isotropySet_iff, LG.src_inv, LG.tgt_inv, hu]
    have h1 : emb (lift (LG.inv (emb u))) = LG.inv (emb u) := hemb_lift hinv_iso
    have hmul_iso : LG.mul (emb (lift (LG.inv (emb u)))) (emb u) ∈ LG.isotropySet := by
      rw [h1, LG.mul_inv_left]; exact by simp only [mem_isotropySet_iff, src_unit, tgt_unit]
    rw [hemb_lift hmul_iso, h1, LG.mul_inv_left,
      hemb_lift (by simp only [mem_isotropySet_iff, src_unit, tgt_unit])])
  contMDiff_src := LG.contMDiff_src.comp hemb_smooth
  contMDiff_tgt := LG.contMDiff_tgt.comp hemb_smooth
  contMDiff_unit := hcont_lift.comp_contMDiff LG.contMDiff_unit fun x ↦ by
    simp only [mem_isotropySet_iff, src_unit, tgt_unit]
  contMDiff_inv := hcont_lift.comp_contMDiff (LG.contMDiff_inv.comp hemb_smooth) fun u ↦ by
    have hu : LG.src (emb u) = LG.tgt (emb u) := by
      rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
    rw [mem_isotropySet_iff, LG.src_inv, LG.tgt_inv, hu]
  contMDiffOn_mul := by
    have hmap : Set.MapsTo (fun p : IG₀ × IG₀ ↦ LG.mul (emb p.1) (emb p.2))
        {p : IG₀ × IG₀ | LG.src (emb p.1) = LG.tgt (emb p.2)} LG.isotropySet := by
      intro p hp
      have hu : LG.src (emb p.1) = LG.tgt (emb p.1) := by
        rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self p.1
      have hv : LG.src (emb p.2) = LG.tgt (emb p.2) := by
        rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self p.2
      rw [mem_isotropySet_iff, LG.src_mul hp, LG.tgt_mul hp, ← hu, hp, hv]
    have hmul_comp : ContMDiffOn (II.prod II) IG ∞
        (fun p : IG₀ × IG₀ ↦ LG.mul (emb p.1) (emb p.2))
        {p : IG₀ × IG₀ | LG.src (emb p.1) = LG.tgt (emb p.2)} :=
      LG.contMDiffOn_mul.comp (hemb_smooth.prodMap hemb_smooth).contMDiffOn
        fun p hp ↦ hp
    exact hcont_lift.comp hmul_comp hmap
  isSubmersion_src := hsubm_src
  isSubmersion_tgt := by
    have heq : (fun u : IG₀ ↦ LG.tgt (emb u)) = (fun u : IG₀ ↦ LG.src (emb u)) := by
      funext u
      have hu : LG.src (emb u) = LG.tgt (emb u) := by
        rw [← mem_isotropySet_iff, ← hemb_range]; exact Set.mem_range_self u
      exact hu.symm
    rw [heq]; exact hsubm_src

end BasicTheory

/-! ### Canonical Lie groupoid constructors -/

section Constructors

/-- Any smooth real Lie group `𝔊` is a Lie groupoid over the one-point manifold `Fin 0 → ℝ`. -/
@[expose] def ofLieGroup
    {EG HG : Type u₁} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (𝔊 : Type u₂) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊]
    [Group 𝔊] [LieGroup IG ∞ 𝔊] :
    LieGroupoid 𝓘(ℝ, Fin 0 → ℝ) IG (Fin 0 → ℝ) 𝔊 where
  src _ := 0
  tgt _ := 0
  unit _ := 1
  inv g := g⁻¹
  mul g h := g * h
  src_unit _ := Subsingleton.elim _ _
  tgt_unit _ := Subsingleton.elim _ _
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right g := mul_one g
  mul_unit_left g := one_mul g
  mul_assoc _ _ := _root_.mul_assoc _ _ _
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right g := mul_inv_cancel g
  mul_inv_left g := inv_mul_cancel g
  contMDiff_src := contMDiff_const
  contMDiff_tgt := contMDiff_const
  contMDiff_unit := contMDiff_const
  contMDiff_inv := _root_.contMDiff_inv IG ∞
  contMDiffOn_mul := (contMDiff_mul IG ∞).contMDiffOn
  isSubmersion_src := by
    refine Manifold.IsSubmersionOfComplement.isSubmersion (F := EG)
      (Manifold.isSubmersionOfComplement_iff.2 fun g ↦ ?_)
    let eqv : EG ≃L[ℝ] ((Fin 0 → ℝ) × EG) :=
      { toFun := fun v ↦ (0, v)
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
    exact Manifold.IsSubmersionAtOfComplement.mk_of_charts eqv (chartAt HG g)
      (chartAt (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
      (mem_chart_source HG g) (mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
      (IsManifold.chart_mem_maximalAtlas g)
      (IsManifold.chart_mem_maximalAtlas (0 : Fin 0 → ℝ))
      (fun _ _ ↦ mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ)) (fun _ _ ↦ rfl)
  isSubmersion_tgt := by
    refine Manifold.IsSubmersionOfComplement.isSubmersion (F := EG)
      (Manifold.isSubmersionOfComplement_iff.2 fun g ↦ ?_)
    let eqv : EG ≃L[ℝ] ((Fin 0 → ℝ) × EG) :=
      { toFun := fun v ↦ (0, v)
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
    exact Manifold.IsSubmersionAtOfComplement.mk_of_charts eqv (chartAt HG g)
      (chartAt (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
      (mem_chart_source HG g) (mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ))
      (IsManifold.chart_mem_maximalAtlas g)
      (IsManifold.chart_mem_maximalAtlas (0 : Fin 0 → ℝ))
      (fun _ _ ↦ mem_chart_source (Fin 0 → ℝ) (0 : Fin 0 → ℝ)) (fun _ _ ↦ rfl)

/-- The pair Lie groupoid `M × M ⇉ M` over any smooth real manifold `M`, with `src (x, y) = x`,
`tgt (x, y) = y`, `unit x = (x, x)`, `inv (x, y) = (y, x)`, and
`mul (x₁, y₁) (x₂, y₂) = (x₂, y₁)`. -/
@[expose] def pair
    {EM HM : Type u₁} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    (M : Type u₂) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] :
    LieGroupoid IM (IM.prod IM) M (M × M) where
  src p := p.1
  tgt p := p.2
  unit x := (x, x)
  inv p := (p.2, p.1)
  mul p q := (q.1, p.2)
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right _ := rfl
  mul_unit_left _ := rfl
  mul_assoc _ _ := rfl
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right _ := rfl
  mul_inv_left _ := rfl
  contMDiff_src := contMDiff_fst
  contMDiff_tgt := contMDiff_snd
  contMDiff_unit := contMDiff_id.prodMk contMDiff_id
  contMDiff_inv := contMDiff_snd.prodMk contMDiff_fst
  contMDiffOn_mul := ((contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_snd.comp contMDiff_fst)).contMDiffOn
  isSubmersion_src := Manifold.isSubmersion_fst (I := IM) (J := IM)
  isSubmersion_tgt := by
    refine Manifold.IsSubmersionOfComplement.isSubmersion (F := EM)
      (Manifold.isSubmersionOfComplement_iff.2 fun p ↦ ?_)
    refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt continuous_snd.continuousAt
      (ContinuousLinearEquiv.prodComm ℝ EM EM)
      (chartAt (ModelProd HM HM) p)
      (chartAt HM p.2)
      (mem_chart_source _ p)
      (mem_chart_source _ p.2)
      (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas p.2)
      (fun v hv ↦ ?_)
    rw [← extChartAt, ← extChartAt] at *
    rw [extChartAt_prod] at hv ⊢
    exact (extChartAt IM p.2).right_inv hv.2

/-- Non-degenerate witness: the pair Lie groupoid `ℝ × ℝ ⇉ ℝ` is regular of constant anchor
rank `2`. -/
theorem exists_regular_pair_witness :
    ∃ (LG : LieGroupoid 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ℝ (ℝ × ℝ)), LG.IsRegular := by
  refine ⟨pair 𝓘(ℝ, ℝ) ℝ, 2, fun p ↦ ?_⟩
  let φ := Diffeomorph.prodComm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞
  have hsurj : Function.Surjective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ p) := by
    refine Function.LeftInverse.surjective (g :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ.symm (φ p)) fun v ↦ ?_
    have hcomp_deriv := mfderiv_comp (φ p)
      (φ.contMDiff.mdifferentiableAt (by simp))
      (φ.symm.contMDiff.mdifferentiableAt (by simp))
    have hcomp : (φ ∘ φ.symm) = id := funext φ.right_inv
    have hv := DFunLike.congr_fun hcomp_deriv v
    rw [ContinuousLinearMap.comp_apply, hcomp, mfderiv_id, ContinuousLinearMap.id_apply] at hv
    have hleft : φ.symm (φ p) = p := φ.left_inv p
    cases hleft
    exact hv.symm
  have hrange : LinearMap.range
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ p :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (φ p)) :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (φ p)) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  change Module.finrank ℝ
    (LinearMap.range
      ((mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ p :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (φ p)) :
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →ₗ[ℝ]
          TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (φ p))) = 2
  rw [hrange, finrank_top]
  change Module.finrank ℝ (ℝ × ℝ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

end Constructors

end LieGroupoid
