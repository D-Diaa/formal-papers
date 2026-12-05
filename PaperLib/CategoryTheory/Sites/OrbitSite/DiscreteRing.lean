module

public import PaperLib.CategoryTheory.Sites.OrbitSite.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.Topology.Algebra.MulAction

import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Discrete Group Actions, Commutative $G$-Rings, and Structure Sheaves on the Orbit Site

This module develops discrete group actions (`CategoryTheory.IsDiscreteAction`), commutative-ring
directed colimits over cofinal open subgroups (`CategoryTheory.CommRingOrbitColimit`), the category
`CategoryTheory.DiscreteCommRingCat` of commutative rings with discrete semiring $G$-actions, and
Artin's equivalence (`CategoryTheory.discreteCommRingEquivSheaf`) between `DiscreteCommRingCat G`
and sheaves of commutative rings on $(\mathcal{O}_G, J_{\mathrm{at}})$:

1. **Discrete group actions (`CategoryTheory.IsDiscreteAction`)**:
   An action of a topological group $G$ on $A$ is discrete when every stabilizer
   $\mathrm{Stab}_G(a)$ is open in $G$, equivalently (when $A$ has the discrete topology and $G$
   is a topological group) when the action map $G \times A \to A$ is continuous
   (`CategoryTheory.isDiscreteAction_iff_continuous`).
2. **Commutative-ring colimits over cofinal open subgroups**:
   `CommRingOrbitColimit ℱ` equips `OrbitColimit (ℱ ⋙ forget CommRingCat)` with a commutative ring
   structure and a discrete `MulSemiringAction` of $G$, satisfying
   $\mathcal{F}(G/H) \hookrightarrow (\mathrm{colim}\, \mathcal{F})^H$ as an equality when
   $\mathcal{F}$ is a sheaf for `OrbitObj.atomicTopology`.
3. **Artin's equivalence for discrete commutative $G$-rings**:
   The forward functor `discreteCommRingToSheaf` sends $A$ to $G/H \mapsto A^H$, the backward
   functor `sheafToDiscreteCommRing` takes the directed colimit $\varinjlim_{H \in \mathcal{H}}
   \mathcal{F}(G/H)$, and `discreteCommRingUnitIso` and `discreteCommRingCounitIso` assemble into
   `discreteCommRingEquivSheaf`.
4. **Non-vacuity witness**:
   Coordinate swap on $\mathbb{Z} \times \mathbb{Z}$ under
   $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ gives a nontrivial `DiscreteCommRingCat` object
   (`SwapIntPair`) with strictly smaller fixed subring at $\top$ than at $\bot$
   (`exists_nontrivial_discreteCommRing_swap`).

## Main declarations

- `CategoryTheory.IsDiscreteAction`, `CategoryTheory.isDiscreteAction_iff`,
  `CategoryTheory.isDiscreteAction_iff_continuousSMul`,
  `CategoryTheory.isDiscreteAction_iff_continuous`,
  `CategoryTheory.IsDiscreteAction.exists_le_stabilizer`,
  `CategoryTheory.IsDiscreteAction.exists_mem_fixedPoints`,
  `CategoryTheory.OrbitColimit.instIsDiscreteAction`.
- `CategoryTheory.CommRingOrbitColimit`.
- `CategoryTheory.DiscreteCommRingCat`, `CategoryTheory.OrbitSite.commRingPresheaf`,
  `CategoryTheory.OrbitSite.commRingSheaf`, `CategoryTheory.discreteCommRingToSheaf`,
  `CategoryTheory.sheafToDiscreteCommRing`, `CategoryTheory.discreteCommRingEquivSheaf`.
- `CategoryTheory.SwapIntPair`, `CategoryTheory.exists_nontrivial_discreteCommRing_swap`.
-/

@[expose] public section

universe w u

namespace CategoryTheory

open Opposite

/-! ### 1. Discrete Group Actions -/

section IsDiscreteAction

/-- A group action of a topological group `G` on `A` is *discrete* if the stabilizer of every
element `a : A` is an open subgroup of `G`. -/
class IsDiscreteAction (G : Type u) (A : Type w) [Group G] [TopologicalSpace G]
    [MulAction G A] : Prop where
  /-- Every point stabilizer `MulAction.stabilizer G a` is open in `G`. -/
  isOpen_stabilizer : ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G)

/-- Unfolding characterization of `CategoryTheory.IsDiscreteAction`. -/
@[grind =]
theorem isDiscreteAction_iff {G : Type u} {A : Type w} [Group G] [TopologicalSpace G]
    [MulAction G A] :
    IsDiscreteAction G A ↔ ∀ a : A, IsOpen (MulAction.stabilizer G a : Set G) :=
  ⟨fun h ↦ h.isOpen_stabilizer, fun h ↦ ⟨h⟩⟩

/-- Every discrete topological group acts discretely on any `G`-set. -/
instance instIsDiscreteActionOfDiscreteTopology {G : Type u} {A : Type w} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [MulAction G A] :
    IsDiscreteAction G A where
  isOpen_stabilizer a := isOpen_discrete (MulAction.stabilizer G a : Set G)

section EquivContinuous

variable {G : Type u} {A : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G A]

/-- When `A` carries the discrete topology and `G` is a topological group, `IsDiscreteAction G A`
is equivalent to `ContinuousSMul G A`. -/
theorem isDiscreteAction_iff_continuousSMul [TopologicalSpace A] [DiscreteTopology A] :
    IsDiscreteAction G A ↔ ContinuousSMul G A := by
  rw [isDiscreteAction_iff, continuousSMul_iff_stabilizer_isOpen]

/-- When `A` carries the discrete topology and `G` is a topological group, `IsDiscreteAction G A`
is equivalent to joint continuity of `fun p : G × A ↦ p.1 • p.2`. -/
theorem isDiscreteAction_iff_continuous [TopologicalSpace A] [DiscreteTopology A] :
    IsDiscreteAction G A ↔ Continuous (fun p : G × A ↦ p.1 • p.2) := by
  rw [isDiscreteAction_iff_continuousSMul]
  exact ⟨fun h ↦ h.continuous_smul, fun h ↦ ⟨h⟩⟩

end EquivContinuous

namespace IsDiscreteAction

variable {G : Type u} {A : Type w} [Group G] [TopologicalSpace G]
  {ℋ : Set (Subgroup G)} [IsCofinalOpenSubgroups ℋ] [MulAction G A] [hA : IsDiscreteAction G A]

/-- Under a discrete action and a cofinal system `ℋ` of open subgroups, every `a : A` is stabilized
by some `H : OrbitObj G ℋ`. -/
theorem exists_le_stabilizer (a : A) :
    ∃ H : OrbitObj G ℋ, H.subgroup ≤ MulAction.stabilizer G a :=
  OrbitObj.exists_le_of_isOpen (MulAction.stabilizer G a) (hA.isOpen_stabilizer a)

/-- Under a discrete action and a cofinal system `ℋ` of open subgroups, every `a : A` belongs to
the fixed-point set of `H.subgroup` for some `H : OrbitObj G ℋ`. -/
theorem exists_mem_fixedPoints (a : A) :
    ∃ H : OrbitObj G ℋ, a ∈ MulAction.fixedPoints H.subgroup A := by
  obtain ⟨H, hH⟩ := exists_le_stabilizer (ℋ := ℋ) a
  exact ⟨H, fun ⟨h, hh⟩ ↦ hH hh⟩

end IsDiscreteAction

/-- The canonical `G`-action on `OrbitColimit P` is discrete. -/
instance OrbitColimit.instIsDiscreteAction {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {ℋ : Set (Subgroup G)} [IsCofinalOpenSubgroups ℋ]
    (P : (OrbitObj G ℋ)ᵒᵖ ⥤ Type w) :
    IsDiscreteAction G (OrbitColimit P) where
  isOpen_stabilizer a := by
    induction a using OrbitColimit.induction_on with
    | h H x =>
      exact Subgroup.isOpen_mono (OrbitColimit.le_stabilizer_mk P H x)
        (IsCofinalOpenSubgroups.isOpen_mem H.subgroup H.mem)

end IsDiscreteAction

/-! ### 2. Directed Colimit of Commutative Ring Presheaves -/

section CommRingOrbitColimit

variable {G : Type u} [Group G] [TopologicalSpace G] {ℋ : Set (Subgroup G)}
  [IsCofinalOpenSubgroups ℋ]

/-- Directed colimit of a `CommRingCat`-valued presheaf over `OrbitObj G ℋ`. -/
structure CommRingOrbitColimit (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) : Type (max u w) where
  /-- Construct an element of `CommRingOrbitColimit ℱ` from an `OrbitColimit` element. -/
  of ::
  /-- Underlying element in the set-theoretic directed colimit. -/
  val : OrbitColimit (ℱ ⋙ forget CommRingCat.{w})

namespace CommRingOrbitColimit

/-- Extensionality for `CommRingOrbitColimit ℱ` via the underlying `OrbitColimit` value. -/
@[ext]
theorem ext {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} {a b : CommRingOrbitColimit ℱ}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

/-- Canonical insertion `ℱ(G/H) → CommRingOrbitColimit ℱ`. -/
def mk {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ) (x : ℱ.obj (op H)) :
    CommRingOrbitColimit ℱ :=
  ⟨OrbitColimit.mk (ℱ ⋙ forget CommRingCat.{w}) H x⟩

/-- Induction principle for `CommRingOrbitColimit ℱ`. -/
theorem induction_on {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}}
    {motive : CommRingOrbitColimit ℱ → Prop} (a : CommRingOrbitColimit ℱ)
    (h : ∀ (H : OrbitObj G ℋ) (x : ℱ.obj (op H)), motive (mk H x)) :
    motive a := by
  rcases a with ⟨v⟩
  induction v using OrbitColimit.induction_on with
  | h H x => exact h H x

/-- Equality criterion for `CommRingOrbitColimit.mk`. -/
theorem mk_eq_mk_iff {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} {H₁ H₂ : OrbitObj G ℋ}
    {x₁ : ℱ.obj (op H₁)} {x₂ : ℱ.obj (op H₂)} :
    mk H₁ x₁ = mk H₂ x₂ ↔
      ∃ (L : OrbitObj G ℋ) (h₁ : L.subgroup ≤ H₁.subgroup) (h₂ : L.subgroup ≤ H₂.subgroup),
        ℱ.map (OrbitObj.inclHom h₁).op x₁ = ℱ.map (OrbitObj.inclHom h₂).op x₂ := by
  refine ⟨fun h ↦ (OrbitColimit.mk_eq_mk_iff _).mp (congrArg val h), fun h ↦ ?_⟩
  exact ext ((OrbitColimit.mk_eq_mk_iff (ℱ ⋙ forget CommRingCat.{w})).mpr h)

/-- Restricting along `inclHom` does not change the element in `CommRingOrbitColimit ℱ`. -/
@[simp]
theorem mk_inclHom {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} {L H : OrbitObj G ℋ}
    (h : L.subgroup ≤ H.subgroup) (x : ℱ.obj (op H)) :
    mk L (ℱ.map (OrbitObj.inclHom h).op x) = mk H x :=
  ext (OrbitColimit.mk_inclHom (ℱ ⋙ forget CommRingCat.{w}) h x)

/-- Common subgroup representative for two elements of `CommRingOrbitColimit ℱ`. -/
theorem exists_rep_pair {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (a b : CommRingOrbitColimit ℱ) :
    ∃ (L : OrbitObj G ℋ) (x y : ℱ.obj (op L)), a = mk L x ∧ b = mk L y := by
  obtain ⟨L, x, y, hx, hy⟩ := OrbitColimit.exists_rep_pair (ℱ ⋙ forget CommRingCat.{w}) a.val b.val
  exact ⟨L, x, y, ext hx, ext hy⟩

/-- Common subgroup representative for three elements of `CommRingOrbitColimit ℱ`. -/
theorem exists_rep_triple {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}}
    (a b c : CommRingOrbitColimit ℱ) :
    ∃ (L : OrbitObj G ℋ) (x y z : ℱ.obj (op L)),
      a = mk L x ∧ b = mk L y ∧ c = mk L z := by
  obtain ⟨L, x, y, z, hx, hy, hz⟩ :=
    OrbitColimit.exists_rep_triple (ℱ ⋙ forget CommRingCat.{w}) a.val b.val c.val
  exact ⟨L, x, y, z, ext hx, ext hy, ext hz⟩

omit [TopologicalSpace G] [IsCofinalOpenSubgroups ℋ] in
private theorem add_compat (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w})
    {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x y : ℱ.obj (op H)) :
    (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op (x + y) =
      (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op x +
        (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op y :=
  map_add (ℱ.map (OrbitObj.inclHom h).op).hom x y

omit [TopologicalSpace G] [IsCofinalOpenSubgroups ℋ] in
private theorem mul_compat (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w})
    {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x y : ℱ.obj (op H)) :
    (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op (x * y) =
      (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op x *
        (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op y :=
  map_mul (ℱ.map (OrbitObj.inclHom h).op).hom x y

omit [TopologicalSpace G] [IsCofinalOpenSubgroups ℋ] in
private theorem neg_compat (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w})
    {L H : OrbitObj G ℋ} (h : L.subgroup ≤ H.subgroup) (x : ℱ.obj (op H)) :
    (ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op (-x) =
      -((ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op x) :=
  map_neg (ℱ.map (OrbitObj.inclHom h).op).hom x

noncomputable instance instZero (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    Zero (CommRingOrbitColimit ℱ) where
  zero := ⟨OrbitColimit.const (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ ↦ 0)⟩

noncomputable instance instOne (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    One (CommRingOrbitColimit ℱ) where
  one := ⟨OrbitColimit.const (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ ↦ 1)⟩

noncomputable instance instAdd (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    Add (CommRingOrbitColimit ℱ) where
  add a b := ⟨OrbitColimit.lift₂ (fun _ x y ↦ x + y) a.val b.val⟩

noncomputable instance instMul (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    Mul (CommRingOrbitColimit ℱ) where
  mul a b := ⟨OrbitColimit.lift₂ (fun _ x y ↦ x * y) a.val b.val⟩

noncomputable instance instNeg (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    Neg (CommRingOrbitColimit ℱ) where
  neg a := ⟨OrbitColimit.lift (fun H x ↦ OrbitColimit.mk (ℱ ⋙ forget CommRingCat.{w}) H (-x))
    (fun {L H} h x ↦ by
      change OrbitColimit.mk (ℱ ⋙ forget CommRingCat.{w}) L
          (-((ℱ ⋙ forget CommRingCat.{w}).map (OrbitObj.inclHom h).op x)) =
        OrbitColimit.mk (ℱ ⋙ forget CommRingCat.{w}) H (-x)
      rw [← neg_compat ℱ h x]
      exact OrbitColimit.mk_inclHom (ℱ ⋙ forget CommRingCat.{w}) h (-x)) a.val⟩

/-- Zero in `CommRingOrbitColimit ℱ` is represented by `0` at any `H : OrbitObj G ℋ`. -/
@[simp]
theorem mk_zero {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ) :
    mk H (0 : ℱ.obj (op H)) = 0 :=
  ext (OrbitColimit.const_eq_mk (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ ↦ 0)
    (fun {_ _} h ↦ map_zero (ℱ.map (OrbitObj.inclHom h).op).hom) H).symm

/-- One in `CommRingOrbitColimit ℱ` is represented by `1` at any `H : OrbitObj G ℋ`. -/
@[simp]
theorem mk_one {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ) :
    mk H (1 : ℱ.obj (op H)) = 1 :=
  ext (OrbitColimit.const_eq_mk (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ ↦ 1)
    (fun {_ _} h ↦ map_one (ℱ.map (OrbitObj.inclHom h).op).hom) H).symm

/-- Addition in `CommRingOrbitColimit ℱ` computes levelwise on common representatives. -/
@[simp]
theorem mk_add {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ)
    (x y : ℱ.obj (op H)) :
    mk H (x + y) = mk H x + mk H y :=
  ext (OrbitColimit.lift₂_mk (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ x y ↦ x + y)
    (add_compat ℱ) H x y).symm

/-- Multiplication in `CommRingOrbitColimit ℱ` computes levelwise on common representatives. -/
@[simp]
theorem mk_mul {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ)
    (x y : ℱ.obj (op H)) :
    mk H (x * y) = mk H x * mk H y :=
  ext (OrbitColimit.lift₂_mk (P := ℱ ⋙ forget CommRingCat.{w}) (fun _ x y ↦ x * y)
    (mul_compat ℱ) H x y).symm

/-- Negation in `CommRingOrbitColimit ℱ` computes levelwise. -/
@[simp]
theorem mk_neg {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ)
    (x : ℱ.obj (op H)) :
    mk H (-x) = -mk H x := rfl

/-- Commutative ring structure on `CommRingOrbitColimit ℱ`. -/
noncomputable instance instCommRing (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    CommRing (CommRingOrbitColimit ℱ) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by
    obtain ⟨L, x, y, z, rfl, rfl, rfl⟩ := exists_rep_triple a b c
    simp only [← mk_add, add_assoc]
  zero_add a := by
    induction a using induction_on with
    | h H x => rw [← mk_zero H, ← mk_add, zero_add]
  add_zero a := by
    induction a using induction_on with
    | h H x => rw [← mk_zero H, ← mk_add, add_zero]
  neg_add_cancel a := by
    induction a using induction_on with
    | h H x => rw [← mk_neg, ← mk_add, neg_add_cancel, mk_zero]
  add_comm a b := by
    obtain ⟨L, x, y, rfl, rfl⟩ := exists_rep_pair a b
    simp only [← mk_add, add_comm]
  mul_assoc a b c := by
    obtain ⟨L, x, y, z, rfl, rfl, rfl⟩ := exists_rep_triple a b c
    simp only [← mk_mul, mul_assoc]
  one_mul a := by
    induction a using induction_on with
    | h H x => rw [← mk_one H, ← mk_mul, one_mul]
  mul_one a := by
    induction a using induction_on with
    | h H x => rw [← mk_one H, ← mk_mul, mul_one]
  zero_mul a := by
    induction a using induction_on with
    | h H x => rw [← mk_zero H, ← mk_mul, zero_mul, mk_zero]
  mul_zero a := by
    induction a using induction_on with
    | h H x => rw [← mk_zero H, ← mk_mul, mul_zero, mk_zero]
  left_distrib a b c := by
    obtain ⟨L, x, y, z, rfl, rfl, rfl⟩ := exists_rep_triple a b c
    simp only [← mk_add, ← mk_mul, left_distrib]
  right_distrib a b c := by
    obtain ⟨L, x, y, z, rfl, rfl, rfl⟩ := exists_rep_triple a b c
    simp only [← mk_add, ← mk_mul, right_distrib]
  mul_comm a b := by
    obtain ⟨L, x, y, rfl, rfl⟩ := exists_rep_pair a b
    simp only [← mk_mul, mul_comm]

/-- Canonical insertion `mk H : ℱ(G/H) →+* CommRingOrbitColimit ℱ` as a `RingHom`. -/
noncomputable def mkHom {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ) :
    ℱ.obj (op H) →+* CommRingOrbitColimit ℱ where
  toFun := mk H
  map_one' := mk_one H
  map_mul' := mk_mul H
  map_zero' := mk_zero H
  map_add' := mk_add H

section GroupAction

variable [IsTopologicalGroup G]

/-- `SMul G (CommRingOrbitColimit ℱ)` inherited from `OrbitColimit`. -/
noncomputable instance instSMul (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    SMul G (CommRingOrbitColimit ℱ) where
  smul g a := ⟨g • a.val⟩

/-- Formula for `g • CommRingOrbitColimit.mk H x`. -/
theorem smul_mk {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (g : G) {H L : OrbitObj G ℋ}
    (hg : ∀ l ∈ L.subgroup, g⁻¹ * l * (g⁻¹)⁻¹ ∈ H.subgroup) (x : ℱ.obj (op H)) :
    g • mk H x = mk L (ℱ.map (OrbitObj.ofConj g⁻¹ hg).op x) :=
  ext (OrbitColimit.smul_mk (ℱ ⋙ forget CommRingCat.{w}) g hg x)

/-- Left `MulSemiringAction` of `G` on `CommRingOrbitColimit ℱ`. -/
noncomputable instance instMulSemiringAction (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    MulSemiringAction G (CommRingOrbitColimit ℱ) where
  one_smul a := ext (one_smul G a.val)
  mul_smul g₁ g₂ a := ext (mul_smul g₁ g₂ a.val)
  smul_zero g := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change g • (0 : CommRingOrbitColimit ℱ) = 0
    conv_lhs => rw [← mk_zero H]
    rw [smul_mk g hg, map_zero, mk_zero]
  smul_add g a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := exists_rep_pair a b
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change g • (mk H x + mk H y) = g • mk H x + g • mk H y
    rw [← mk_add, smul_mk g hg, map_add, mk_add, smul_mk g hg, smul_mk g hg]
  smul_one g := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change g • (1 : CommRingOrbitColimit ℱ) = 1
    conv_lhs => rw [← mk_one H]
    rw [smul_mk g hg, map_one, mk_one]
  smul_mul g a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := exists_rep_pair a b
    obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
    change g • (mk H x * mk H y) = g • mk H x * g • mk H y
    rw [← mk_mul, smul_mk g hg, map_mul, mk_mul, smul_mk g hg, smul_mk g hg]

/-- Every `h ∈ H.subgroup` fixes `CommRingOrbitColimit.mk H x`. -/
theorem smul_mk_of_mem {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} {H : OrbitObj G ℋ} {h : G}
    (hh : h ∈ H.subgroup) (x : ℱ.obj (op H)) :
    h • mk H x = mk H x :=
  ext (OrbitColimit.smul_mk_of_mem (ℱ ⋙ forget CommRingCat.{w}) hh x)

/-- The canonical `G`-action on `CommRingOrbitColimit ℱ` is discrete. -/
instance instIsDiscreteAction (ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}) :
    IsDiscreteAction G (CommRingOrbitColimit ℱ) where
  isOpen_stabilizer a := by
    have hstab : (MulAction.stabilizer G a : Set G) = (MulAction.stabilizer G a.val : Set G) := by
      ext g
      exact CommRingOrbitColimit.ext_iff
    rw [hstab]
    exact IsDiscreteAction.isOpen_stabilizer a.val

/-- For a sheaf `ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat`, `CommRingOrbitColimit.mk H` is injective.
-/
theorem mk_injective {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{u}}
    (hℱ : Presheaf.IsSheaf (OrbitObj.atomicTopology G ℋ) ℱ) (H : OrbitObj G ℋ) :
    Function.Injective (mk (ℱ := ℱ) H) := by
  have hℱt : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) (ℱ ⋙ forget CommRingCat.{u}) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (OrbitObj.atomicTopology G ℋ) ℱ (forget _) hℱ
  intro x₁ x₂ h
  exact OrbitColimit.mk_injective hℱt H (congrArg val h)

/-- Every `CommRingOrbitColimit.mk H x` belongs to `FixedPoints.subring`. -/
theorem mk_mem_fixedPoints {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (H : OrbitObj G ℋ)
    (x : ℱ.obj (op H)) :
    mk H x ∈ FixedPoints.subring (CommRingOrbitColimit ℱ) H.subgroup := fun ⟨_, hh⟩ ↦
  smul_mk_of_mem hh x

/-- For a sheaf `ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat`, every `H`-fixed element of
`CommRingOrbitColimit ℱ` is represented at level `H`. -/
theorem exists_mk_eq_of_mem_fixedPoints {ℱ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{u}}
    (hℱ : Presheaf.IsSheaf (OrbitObj.atomicTopology G ℋ) ℱ) (H : OrbitObj G ℋ)
    {a : CommRingOrbitColimit ℱ}
    (ha : a ∈ FixedPoints.subring (CommRingOrbitColimit ℱ) H.subgroup) :
    ∃ x : ℱ.obj (op H), mk H x = a := by
  have hℱt : Presieve.IsSheaf (OrbitObj.atomicTopology G ℋ) (ℱ ⋙ forget CommRingCat.{u}) := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf (OrbitObj.atomicTopology G ℋ) ℱ (forget _) hℱ
  have ha' : a.val ∈ MulAction.fixedPoints H.subgroup
      (OrbitColimit (ℱ ⋙ forget CommRingCat.{u})) :=
    fun h ↦ congrArg val (ha h)
  obtain ⟨x, hx⟩ := OrbitColimit.exists_mk_eq_of_mem_fixedPoints hℱt H ha'
  exact ⟨x, ext hx⟩

/-- Functorial `G`-equivariant `RingHom` induced by `α : ℱ₁ ⟶ ℱ₂`. -/
noncomputable def map {ℱ₁ ℱ₂ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (α : ℱ₁ ⟶ ℱ₂) :
    CommRingOrbitColimit ℱ₁ →+*[G] CommRingOrbitColimit ℱ₂ where
  toFun a := ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w})) a.val⟩
  map_zero' := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    rw [← mk_zero H, ← mk_zero H]
    apply ext
    change OrbitColimit.map _ (OrbitColimit.mk _ H 0) = OrbitColimit.mk _ H 0
    rw [OrbitColimit.map_mk]
    exact congrArg (OrbitColimit.mk _ H) (map_zero (α.app (op H)).hom)
  map_one' := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    rw [← mk_one H, ← mk_one H]
    apply ext
    change OrbitColimit.map _ (OrbitColimit.mk _ H 1) = OrbitColimit.mk _ H 1
    rw [OrbitColimit.map_mk]
    exact congrArg (OrbitColimit.mk _ H) (map_one (α.app (op H)).hom)
  map_add' a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := exists_rep_pair a b
    rw [← mk_add]
    change (⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
        (OrbitColimit.mk _ H (x + y))⟩ : CommRingOrbitColimit ℱ₂) =
      ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
          (OrbitColimit.mk _ H x)⟩ +
        ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
          (OrbitColimit.mk _ H y)⟩
    rw [OrbitColimit.map_mk, OrbitColimit.map_mk, OrbitColimit.map_mk]
    exact (congrArg (mk H) (map_add (α.app (op H)).hom x y)).trans (mk_add H _ _)
  map_mul' a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := exists_rep_pair a b
    rw [← mk_mul]
    change (⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
        (OrbitColimit.mk _ H (x * y))⟩ : CommRingOrbitColimit ℱ₂) =
      ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
          (OrbitColimit.mk _ H x)⟩ *
        ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))
          (OrbitColimit.mk _ H y)⟩
    rw [OrbitColimit.map_mk, OrbitColimit.map_mk, OrbitColimit.map_mk]
    exact (congrArg (mk H) (map_mul (α.app (op H)).hom x y)).trans (mk_mul H _ _)
  map_smul' g a := by
    change (⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w})) (g • a.val)⟩ :
        CommRingOrbitColimit ℱ₂) =
      g • ⟨OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w})) a.val⟩
    exact ext
      ((OrbitColimit.map (Functor.whiskerRight α (forget CommRingCat.{w}))).map_smul g a.val)

/-- Evaluating `CommRingOrbitColimit.map α` on `mk H x`. -/
@[simp]
theorem map_mk {ℱ₁ ℱ₂ : (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{w}} (α : ℱ₁ ⟶ ℱ₂) (H : OrbitObj G ℋ)
    (x : ℱ₁.obj (op H)) :
    map α (mk H x) = mk H (α.app (op H) x) := rfl

end GroupAction

end CommRingOrbitColimit

end CommRingOrbitColimit

/-! ### 3. The Category `DiscreteCommRingCat` and Structure Sheaves -/

section DiscreteCommRingCat

/-- The category of commutative rings equipped with a discrete `MulSemiringAction` of `G`. -/
structure DiscreteCommRingCat (G : Type u) [Group G] [TopologicalSpace G] where
  _mkInternal ::
  /-- Underlying commutative ring carrier. -/
  carrier : Type u
  [commRing : CommRing carrier]
  [mulSemiringAction : MulSemiringAction G carrier]
  [isDiscreteAction : IsDiscreteAction G carrier]

attribute [instance] DiscreteCommRingCat.commRing DiscreteCommRingCat.mulSemiringAction
  DiscreteCommRingCat.isDiscreteAction

initialize_simps_projections DiscreteCommRingCat (-commRing, -mulSemiringAction)

namespace DiscreteCommRingCat

variable {G : Type u} [Group G] [TopologicalSpace G]

instance : CoeSort (DiscreteCommRingCat G) (Type u) :=
  ⟨DiscreteCommRingCat.carrier⟩

attribute [coe] DiscreteCommRingCat.carrier

/-- Construct an object in `DiscreteCommRingCat G` from a commutative ring with discrete `G`-action.
-/
abbrev of (A : Type u) [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A] :
    DiscreteCommRingCat G :=
  ⟨A⟩

theorem coe_of (A : Type u) [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A] :
    ((of A : DiscreteCommRingCat G) : Type u) = A := rfl

theorem of_carrier (A : DiscreteCommRingCat G) : (of A : DiscreteCommRingCat G) = A := rfl

/-- Morphisms in `DiscreteCommRingCat G` are `G`-equivariant ring homomorphisms. -/
@[ext]
structure Hom (A B : DiscreteCommRingCat G) where
  _mkInternal ::
  /-- Underlying `G`-equivariant ring homomorphism. -/
  hom' : A →+*[G] B

instance : Category (DiscreteCommRingCat G) where
  Hom A B := Hom A B
  id A := ⟨MulSemiringActionHom.id G⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory.{u} (DiscreteCommRingCat G) (fun A B ↦ A →+*[G] B) where
  hom := Hom.hom'
  ofHom f := ⟨f⟩

/-- Underlying `G`-equivariant ring homomorphism of a morphism in `DiscreteCommRingCat G`. -/
abbrev Hom.hom {A B : DiscreteCommRingCat G} (f : Hom A B) : A →+*[G] B :=
  ConcreteCategory.hom (C := DiscreteCommRingCat G) f

/-- Lift a `MulSemiringActionHom` to a morphism in `DiscreteCommRingCat G`. -/
abbrev ofHom {A B : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A]
    [CommRing B] [MulSemiringAction G B] [IsDiscreteAction G B] (f : A →+*[G] B) :
    (of A : DiscreteCommRingCat G) ⟶ of B :=
  ConcreteCategory.ofHom (C := DiscreteCommRingCat G) f

@[simp]
theorem hom_id {A : DiscreteCommRingCat G} : (𝟙 A : A ⟶ A).hom = MulSemiringActionHom.id G := rfl

theorem id_apply (A : DiscreteCommRingCat G) (a : A) : (𝟙 A : A ⟶ A) a = a := by simp

@[simp]
theorem hom_comp {A B C : DiscreteCommRingCat G} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

theorem comp_apply {A B C : DiscreteCommRingCat G} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := by simp

@[ext]
theorem hom_ext {A B : DiscreteCommRingCat G} {f g : A ⟶ B} (hf : f.hom = g.hom) : f = g :=
  Hom.ext hf

@[simp]
theorem hom_ofHom {A B : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A]
    [CommRing B] [MulSemiringAction G B] [IsDiscreteAction G B] (f : A →+*[G] B) :
    (ofHom (G := G) f).hom = f := rfl

@[simp]
theorem ofHom_hom {A B : DiscreteCommRingCat G} (f : A ⟶ B) : ofHom f.hom = f := rfl

@[simp]
theorem ofHom_id {A : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A] :
    ofHom (G := G) (MulSemiringActionHom.id G) = 𝟙 (of A : DiscreteCommRingCat G) := rfl

@[simp]
theorem ofHom_comp {A B C : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A]
    [CommRing B] [MulSemiringAction G B] [IsDiscreteAction G B]
    [CommRing C] [MulSemiringAction G C] [IsDiscreteAction G C]
    (f : A →+*[G] B) (g : B →+*[G] C) :
    ofHom (G := G) (g.comp f) = ofHom (G := G) f ≫ ofHom (G := G) g := rfl

theorem ofHom_apply {A B : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A]
    [CommRing B] [MulSemiringAction G B] [IsDiscreteAction G B] (f : A →+*[G] B) (a : A) :
    ofHom (G := G) f a = f a := rfl

instance : Inhabited (DiscreteCommRingCat G) :=
  let _ : MulSemiringAction G PUnit :=
    { smul := fun _ _ ↦ PUnit.unit
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl
      smul_add := fun _ _ _ ↦ rfl
      smul_one := fun _ ↦ rfl
      smul_mul := fun _ _ _ ↦ rfl }
  let _ : IsDiscreteAction G PUnit :=
    ⟨fun x ↦ by
      have huniv : (MulAction.stabilizer G x : Set G) = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ rfl
      rw [huniv]
      exact isOpen_univ⟩
  ⟨⟨PUnit⟩⟩

/-- Construct an isomorphism in `DiscreteCommRingCat G` from a `G`-equivariant `RingEquiv`. -/
@[simps!]
def isoOfRingEquiv {A B : Type u} [CommRing A] [MulSemiringAction G A] [IsDiscreteAction G A]
    [CommRing B] [MulSemiringAction G B] [IsDiscreteAction G B] (e : A ≃+* B)
    (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    (of A : DiscreteCommRingCat G) ≅ of B where
  hom := ofHom
    { toRingHom := e.toRingHom
      map_smul' := fun g a ↦ he g a }
  inv := ofHom
    { toRingHom := e.symm.toRingHom
      map_smul' := fun g b ↦ by
        apply e.injective
        change e (e.symm (g • b)) = e (g • e.symm b)
        rw [e.apply_symm_apply, he, e.apply_symm_apply] }
  hom_inv_id := by
    ext x
    change e.symm (e x) = x
    simp
  inv_hom_id := by
    ext x
    change e (e.symm x) = x
    simp

end DiscreteCommRingCat

end DiscreteCommRingCat

namespace OrbitSite

section StructurePresheaf

variable (G : Type u) [Group G] (ℋ : Set (Subgroup G))

/-- Restriction ring homomorphism `A^K →+* A^H` induced by a morphism `φ : H ⟶ K` in `OrbitObj G ℋ`,
acting by `a ↦ g⁻¹ • a` when `φ = ofConj g hg`. -/
def fixedRingMap {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (φ : H ⟶ K) :
    FixedPoints.subring A K.subgroup →+* FixedPoints.subring A H.subgroup where
  toFun a :=
    ⟨OrbitObj.cosetSmulVal (φ ((1 : G) : G ⧸ H.subgroup)) ⟨a.1, a.2⟩,
      OrbitObj.cosetSmulVal_apply_one_mem_fixedPoints φ ⟨a.1, a.2⟩⟩
  map_one' := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    simp [smul_one]
  map_mul' a b := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    simp
  map_zero' := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    simp [smul_zero]
  map_add' a b := Subtype.ext <| by
    obtain ⟨g, _, rfl⟩ := OrbitObj.exists_ofConj_eq φ
    simp [smul_add]

/-- Underlying value of `OrbitSite.fixedRingMap` along `OrbitObj.ofConj g hg` is `g⁻¹ • a.1`. -/
@[simp]
theorem coe_fixedRingMap_ofConj {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (a : FixedPoints.subring A K.subgroup) :
    ((fixedRingMap G ℋ (OrbitObj.ofConj g hg) a : FixedPoints.subring A H.subgroup) : A) =
      g⁻¹ • a.1 := by
  change OrbitObj.cosetSmulVal (OrbitObj.ofConj g hg ((1 : G) : G ⧸ H.subgroup)) ⟨a.1, a.2⟩ = _
  simp

/-- Underlying value of `OrbitSite.fixedRingMap` along `OrbitObj.inclHom h` is `a.1`. -/
@[simp]
theorem coe_fixedRingMap_inclHom {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (h : H.subgroup ≤ K.subgroup) (a : FixedPoints.subring A K.subgroup) :
    ((fixedRingMap G ℋ (OrbitObj.inclHom h) a : FixedPoints.subring A H.subgroup) : A) = a.1 := by
  change OrbitObj.cosetSmulVal (OrbitObj.inclHom h ((1 : G) : G ⧸ H.subgroup)) ⟨a.1, a.2⟩ = a.1
  simp

/-- The structure presheaf `G/H ↦ A^H` of commutative rings on `OrbitObj G ℋ`. -/
def commRingPresheaf (A : Type u) [CommRing A] [MulSemiringAction G A] :
    (OrbitObj G ℋ)ᵒᵖ ⥤ CommRingCat.{u} where
  obj H := CommRingCat.of (FixedPoints.subring A H.unop.subgroup)
  map f := CommRingCat.ofHom (fixedRingMap G ℋ f.unop)
  map_id H := by
    ext a
    change OrbitObj.cosetSmulVal ((𝟙 H.unop : H.unop ⟶ H.unop) ((1 : G) : G ⧸ _)) ⟨a.1, a.2⟩ = a.1
    rw [OrbitObj.id_apply, OrbitObj.cosetSmulVal_mk, one_smul]
  map_comp {H K L} f₁ f₂ := by
    ext a
    change OrbitObj.cosetSmulVal ((f₂.unop ≫ f₁.unop) ((1 : G) : G ⧸ _)) ⟨a.1, a.2⟩ =
      OrbitObj.cosetSmulVal (f₂.unop ((1 : G) : G ⧸ _))
        ⟨OrbitObj.cosetSmulVal (f₁.unop ((1 : G) : G ⧸ _)) ⟨a.1, a.2⟩,
          OrbitObj.cosetSmulVal_apply_one_mem_fixedPoints f₁.unop ⟨a.1, a.2⟩⟩
    exact OrbitObj.cosetSmulVal_comp f₂.unop f₁.unop ⟨a.1, a.2⟩

/-- Object value of `OrbitSite.commRingPresheaf G ℋ A` at `op H` is `CommRingCat.of (A^H)`. -/
@[grind =]
theorem commRingPresheaf_obj (A : Type u) [CommRing A] [MulSemiringAction G A]
    (H : OrbitObj G ℋ) :
    (commRingPresheaf G ℋ A).obj (op H) =
      CommRingCat.of (FixedPoints.subring A H.subgroup) := rfl

/-- Evaluation of `(commRingPresheaf G ℋ A).map (OrbitObj.ofConj g hg).op` on `a`. -/
@[simp]
theorem coe_commRingPresheaf_map_ofConj {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (g : G) (hg : ∀ h ∈ H.subgroup, g * h * g⁻¹ ∈ K.subgroup)
    (a : (commRingPresheaf G ℋ A).obj (op K)) :
    ((commRingPresheaf G ℋ A).map (OrbitObj.ofConj g hg).op a).1 = g⁻¹ • a.1 :=
  coe_fixedRingMap_ofConj G ℋ g hg a

/-- Evaluation of `(commRingPresheaf G ℋ A).map (OrbitObj.inclHom h).op` on `a`. -/
@[simp]
theorem coe_commRingPresheaf_map_inclHom {A : Type u} [CommRing A] [MulSemiringAction G A]
    {H K : OrbitObj G ℋ} (h : H.subgroup ≤ K.subgroup)
    (a : (commRingPresheaf G ℋ A).obj (op K)) :
    ((commRingPresheaf G ℋ A).map (OrbitObj.inclHom h).op a).1 = a.1 :=
  coe_fixedRingMap_inclHom G ℋ h a

end StructurePresheaf

section StructureSheaf

variable (G : Type u) [Group G] [TopologicalSpace G] (ℋ : Set (Subgroup G))

/-- For any commutative ring `A` with a `MulSemiringAction` of a topological group `G` and cofinal
open subgroups `ℋ`, the presheaf `commRingPresheaf G ℋ A` is a sheaf for the atomic topology. -/
theorem isSheaf_commRingPresheaf [IsTopologicalGroup G] [IsCofinalOpenSubgroups ℋ]
    (A : Type u) [CommRing A] [MulSemiringAction G A] :
    Presheaf.IsSheaf (OrbitObj.atomicTopology G ℋ) (commRingPresheaf G ℋ A) := by
  rw [OrbitObj.atomicTopology_def, Presheaf.isSheaf_atomic_iff_commRingCat]
  intro H K f
  obtain ⟨g, hg, rfl⟩ := OrbitObj.exists_ofConj_eq f
  constructor
  · intro a₁ a₂ heq
    apply Subtype.ext
    have hval := congrArg Subtype.val heq
    rw [coe_commRingPresheaf_map_ofConj, coe_commRingPresheaf_map_ofConj] at hval
    exact smul_left_cancel g⁻¹ hval
  · intro y hy
    have hfixed : g • y.1 ∈ FixedPoints.subring A K.subgroup := by
      rintro ⟨k, hk⟩
      let t := g⁻¹ * k⁻¹ * g
      have htopen : IsOpen ((H.subgroup.map (MulAut.conj t⁻¹).toMonoidHom : Subgroup G) : Set G) :=
        IsCofinalOpenSubgroups.isOpen_map_conj (IsCofinalOpenSubgroups.isOpen_mem H.subgroup H.mem)
          t⁻¹
      obtain ⟨W, hW⟩ := OrbitObj.exists_le_of_isOpen (ℋ := ℋ)
        (H.subgroup ⊓ H.subgroup.map (MulAut.conj t⁻¹).toMonoidHom)
        ((IsCofinalOpenSubgroups.isOpen_mem H.subgroup H.mem).inter htopen)
      have hWH : W.subgroup ≤ H.subgroup := hW.trans inf_le_left
      have ht : ∀ w ∈ W.subgroup, t * w * t⁻¹ ∈ H.subgroup := by
        intro w hw
        obtain ⟨h, hh, heq⟩ := Subgroup.mem_map.mp (hW hw).2
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at heq
        rw [← heq]
        simpa [mul_assoc] using hh
      let u : W ⟶ H := OrbitObj.inclHom hWH
      let v : W ⟶ H := OrbitObj.ofConj t ht
      have huv : u ≫ OrbitObj.ofConj g hg = v ≫ OrbitObj.ofConj g hg := by
        rw [OrbitObj.inclHom_comp_ofConj, OrbitObj.ofConj_comp, OrbitObj.ofConj_eq_iff]
        have hgt : g * (g * t)⁻¹ = k := by
          simp only [t, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
          rw [mul_inv_cancel_left]
        rw [hgt]
        exact hk
      have hyuv := congrArg Subtype.val (hy u v huv)
      dsimp only [u, v] at hyuv
      rw [coe_commRingPresheaf_map_inclHom, coe_commRingPresheaf_map_ofConj] at hyuv
      have htinv : t⁻¹ = g⁻¹ * k * g := by simp [t, mul_inv_rev, mul_assoc]
      rw [htinv] at hyuv
      calc (k : G) • (g • y.1)
          = (k * g) • y.1 := (mul_smul k g y.1).symm
        _ = (g * (g⁻¹ * k * g)) • y.1 := by rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
        _ = g • ((g⁻¹ * k * g) • y.1) := mul_smul g _ _
        _ = g • y.1 := by rw [← hyuv]
    refine ⟨⟨g • y.1, hfixed⟩, Subtype.ext ?_⟩
    exact (coe_commRingPresheaf_map_ofConj G ℋ g hg ⟨g • y.1, hfixed⟩).trans (inv_smul_smul g y.1)

/-- The structure sheaf `G/H ↦ A^H` in `Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}`. -/
def commRingSheaf [IsTopologicalGroup G] [IsCofinalOpenSubgroups ℋ]
    (A : Type u) [CommRing A] [MulSemiringAction G A] :
    Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u} where
  obj := commRingPresheaf G ℋ A
  property := isSheaf_commRingPresheaf G ℋ A

/-- Underlying presheaf of `OrbitSite.commRingSheaf G ℋ A` is `OrbitSite.commRingPresheaf G ℋ A`.
-/
@[simp]
theorem commRingSheaf_obj [IsTopologicalGroup G] [IsCofinalOpenSubgroups ℋ]
    (A : Type u) [CommRing A] [MulSemiringAction G A] :
    (commRingSheaf G ℋ A).obj = commRingPresheaf G ℋ A := rfl

end StructureSheaf

end OrbitSite

/-! ### 4. Artin's Equivalence for Discrete Commutative $G$-Rings -/

section Equivalence

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ℋ : Set (Subgroup G)) [IsCofinalOpenSubgroups ℋ]

/-- Forward functor $\phi : \mathbf{DiscreteCommRing}_G \to \mathrm{Sh}(\mathcal{O}_G,
J_{\mathrm{at}}, \mathbf{CommRing})$ sending `A` to `G/H ↦ A^H`. -/
def discreteCommRingToSheaf :
    DiscreteCommRingCat.{u} G ⥤ Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u} where
  obj A := OrbitSite.commRingSheaf G ℋ A
  map {A B} f :=
    { hom :=
        { app H := CommRingCat.ofHom
            { toFun := fun a ↦ ⟨f a.1, fun ⟨h, hh⟩ ↦ by
                have ha : (h : G) • a.1 = a.1 := a.2 ⟨h, hh⟩
                calc (h : G) • f a.1 = f ((h : G) • a.1) := (f.hom.map_smul h a.1).symm
                  _ = f a.1 := by rw [ha]⟩
              map_one' := Subtype.ext (map_one f.hom)
              map_mul' := fun _ _ ↦ Subtype.ext (map_mul f.hom _ _)
              map_zero' := Subtype.ext (map_zero f.hom)
              map_add' := fun _ _ ↦ Subtype.ext (map_add f.hom _ _) }
          naturality H K φ := by
            ext a
            apply Subtype.ext
            obtain ⟨g, hg, hφ⟩ := OrbitObj.exists_ofConj_eq φ.unop
            have hφ' : φ = (OrbitObj.ofConj g hg).op := Quiver.Hom.unop_inj hφ
            subst hφ'
            refine (congrArg f (OrbitSite.coe_commRingPresheaf_map_ofConj G ℋ g hg a)).trans ?_
            refine (f.hom.map_smul g⁻¹ a.1).trans ?_
            exact (OrbitSite.coe_commRingPresheaf_map_ofConj G ℋ g hg ⟨f a.1, _⟩).symm } }
  map_id A := by
    ext H a
    apply Subtype.ext
    rfl
  map_comp f g := by
    ext H a
    apply Subtype.ext
    rfl

/-- Evaluating `(discreteCommRingToSheaf G ℋ).obj A` at `op H` yields `CommRingCat.of (A^H)`. -/
@[grind =]
theorem discreteCommRingToSheaf_obj_obj (A : DiscreteCommRingCat.{u} G) (H : OrbitObj G ℋ) :
    ((discreteCommRingToSheaf G ℋ).obj A).obj.obj (op H) =
      CommRingCat.of (FixedPoints.subring A H.subgroup) := rfl

/-- Evaluating a morphism `(discreteCommRingToSheaf G ℋ).map f` at `op H` and `a : A^H`. -/
@[simp]
theorem discreteCommRingToSheaf_map_hom_app {A B : DiscreteCommRingCat.{u} G} (f : A ⟶ B)
    (H : OrbitObj G ℋ) (a : FixedPoints.subring A H.subgroup) :
    (((discreteCommRingToSheaf G ℋ).map f).hom.app (op H) a).1 = f a.1 := rfl

/-- Backward functor $\psi : \mathrm{Sh}(\mathcal{O}_G, J_{\mathrm{at}}, \mathbf{CommRing}) \to
\mathbf{DiscreteCommRing}_G$ taking the directed colimit $\varinjlim_{H \in \mathcal{H}}
\mathcal{F}(G/H)$. -/
noncomputable def sheafToDiscreteCommRing :
    Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u} ⥤ DiscreteCommRingCat.{u} G where
  obj ℱ := DiscreteCommRingCat.of (CommRingOrbitColimit ℱ.obj)
  map α := DiscreteCommRingCat.ofHom (CommRingOrbitColimit.map α.hom)
  map_id ℱ := by
    ext a
    induction a using CommRingOrbitColimit.induction_on with
    | h H x =>
      rw [DiscreteCommRingCat.ofHom_apply, CommRingOrbitColimit.map_mk]
      rfl
  map_comp α β := by
    ext a
    induction a using CommRingOrbitColimit.induction_on with
    | h H x =>
      simp only [DiscreteCommRingCat.hom_comp, DiscreteCommRingCat.hom_ofHom,
        MulSemiringActionHom.comp_apply, CommRingOrbitColimit.map_mk]
      rfl

/-- Evaluating `(sheafToDiscreteCommRing G ℋ).map α` on `CommRingOrbitColimit.mk H x`. -/
@[simp]
theorem sheafToDiscreteCommRing_map_mk
    {ℱ₁ ℱ₂ : Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}} (α : ℱ₁ ⟶ ℱ₂)
    (H : OrbitObj G ℋ) (x : ℱ₁.obj.obj (op H)) :
    (sheafToDiscreteCommRing G ℋ).map α (CommRingOrbitColimit.mk H x) =
      CommRingOrbitColimit.mk H (α.hom.app (op H) x) := rfl

/-- Canonical `G`-equivariant ring homomorphism `colim (A^H) →+*[G] A`. -/
noncomputable def unitInvHom (A : DiscreteCommRingCat.{u} G) :
    CommRingOrbitColimit (OrbitSite.commRingPresheaf G ℋ A) →+*[G] A where
  toFun a :=
    OrbitColimit.lift (fun (H : OrbitObj G ℋ) (x : FixedPoints.subring A H.subgroup) ↦ x.1)
      (fun {L H} h (x : FixedPoints.subring A H.subgroup) ↦
        OrbitSite.coe_commRingPresheaf_map_inclHom G ℋ h x) a.val
  map_one' := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    rw [← CommRingOrbitColimit.mk_one H]
    rfl
  map_mul' a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := CommRingOrbitColimit.exists_rep_pair a b
    rw [← CommRingOrbitColimit.mk_mul]
    rfl
  map_zero' := by
    let H := Classical.arbitrary (OrbitObj G ℋ)
    rw [← CommRingOrbitColimit.mk_zero H]
    rfl
  map_add' a b := by
    obtain ⟨H, x, y, rfl, rfl⟩ := CommRingOrbitColimit.exists_rep_pair a b
    rw [← CommRingOrbitColimit.mk_add]
    rfl
  map_smul' g a := by
    induction a using CommRingOrbitColimit.induction_on with
    | h H x =>
      obtain ⟨L, hg⟩ := OrbitObj.exists_le_conj_inv_mem H g
      rw [CommRingOrbitColimit.smul_mk g hg]
      change ((OrbitSite.commRingPresheaf G ℋ A).map (OrbitObj.ofConj g⁻¹ hg).op x).1 = g • x.1
      rw [OrbitSite.coe_commRingPresheaf_map_ofConj, inv_inv]

/-- Evaluating `unitInvHom` on `CommRingOrbitColimit.mk H x`. -/
theorem unitInvHom_mk (A : DiscreteCommRingCat.{u} G) (H : OrbitObj G ℋ)
    (x : FixedPoints.subring A H.subgroup) :
    unitInvHom G ℋ A (CommRingOrbitColimit.mk H x) = x.1 := rfl

/-- `unitInvHom` is bijective whenever `A` has a discrete `G`-action. -/
theorem unitInvHom_bijective (A : DiscreteCommRingCat.{u} G) :
    Function.Bijective (unitInvHom G ℋ A) := by
  constructor
  · intro a b hab
    obtain ⟨L, x, y, rfl, rfl⟩ := CommRingOrbitColimit.exists_rep_pair a b
    have hxy : (x : FixedPoints.subring A L.subgroup).1 =
        (y : FixedPoints.subring A L.subgroup).1 := hab
    exact congrArg (CommRingOrbitColimit.mk L) (Subtype.ext hxy)
  · intro a
    obtain ⟨H, ha⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a
    exact ⟨CommRingOrbitColimit.mk H ⟨a, ha⟩, rfl⟩

/-- Componentwise unit isomorphism `A ≅ ψ(φ(A))` in `DiscreteCommRingCat G`. -/
noncomputable def discreteCommRingUnitApp (A : DiscreteCommRingCat.{u} G) :
    A ≅ (sheafToDiscreteCommRing G ℋ).obj ((discreteCommRingToSheaf G ℋ).obj A) :=
  let e : CommRingOrbitColimit (OrbitSite.commRingPresheaf G ℋ A) ≃+* A :=
    RingEquiv.ofBijective (unitInvHom G ℋ A).toRingHom (unitInvHom_bijective G ℋ A)
  DiscreteCommRingCat.isoOfRingEquiv e.symm fun g a ↦ by
    apply e.injective
    change e (e.symm (g • a)) = e (g • e.symm a)
    rw [e.apply_symm_apply]
    change g • a = unitInvHom G ℋ A (g • e.symm a)
    rw [(unitInvHom G ℋ A).map_smul]
    exact congrArg (g • ·) (e.apply_symm_apply a).symm

private theorem discreteCommRingUnitApp_hom_mk (A : DiscreteCommRingCat.{u} G) (H : OrbitObj G ℋ)
    (x : FixedPoints.subring A H.subgroup) :
    (discreteCommRingUnitApp G ℋ A).hom x.1 = CommRingOrbitColimit.mk H x := by
  apply (unitInvHom_bijective G ℋ A).1
  change unitInvHom G ℋ A ((discreteCommRingUnitApp G ℋ A).hom x.1) =
    unitInvHom G ℋ A (CommRingOrbitColimit.mk H x)
  have hcancel : unitInvHom G ℋ A ((discreteCommRingUnitApp G ℋ A).hom x.1) = x.1 :=
    (RingEquiv.ofBijective (unitInvHom G ℋ A).toRingHom
      (unitInvHom_bijective G ℋ A)).apply_symm_apply x.1
  rw [hcancel, unitInvHom_mk]

/-- Unit isomorphism $\mathrm{Id} \cong \psi \circ \phi$ for discrete commutative $G$-rings. -/
noncomputable def discreteCommRingUnitIso :
    𝟭 (DiscreteCommRingCat.{u} G) ≅
      discreteCommRingToSheaf G ℋ ⋙ sheafToDiscreteCommRing G ℋ :=
  NatIso.ofComponents (discreteCommRingUnitApp G ℋ) fun {A B} f ↦ by
    ext a
    let a₀ : A := a
    obtain ⟨H, ha⟩ := IsDiscreteAction.exists_mem_fixedPoints (ℋ := ℋ) a₀
    apply (unitInvHom_bijective G ℋ B).1
    let x₀ : FixedPoints.subring A H.subgroup := ⟨a₀, ha⟩
    let fx₀ : FixedPoints.subring B H.subgroup := ⟨f a₀, fun ⟨h, hh⟩ ↦ by
      calc (h : G) • f a₀ = f ((h : G) • a₀) := (f.hom.map_smul h a₀).symm
        _ = f a₀ := congrArg f (ha ⟨h, hh⟩)⟩
    have h1 : (discreteCommRingUnitApp G ℋ A).hom x₀.1 = CommRingOrbitColimit.mk H x₀ :=
      discreteCommRingUnitApp_hom_mk G ℋ A H x₀
    have h2 : (discreteCommRingUnitApp G ℋ B).hom fx₀.1 = CommRingOrbitColimit.mk H fx₀ :=
      discreteCommRingUnitApp_hom_mk G ℋ B H fx₀
    have h3 : (sheafToDiscreteCommRing G ℋ).map ((discreteCommRingToSheaf G ℋ).map f)
        (CommRingOrbitColimit.mk H x₀) = CommRingOrbitColimit.mk H fx₀ := rfl
    change unitInvHom G ℋ B ((discreteCommRingUnitApp G ℋ B).hom fx₀.1) =
      unitInvHom G ℋ B
        ((sheafToDiscreteCommRing G ℋ).map ((discreteCommRingToSheaf G ℋ).map f)
          ((discreteCommRingUnitApp G ℋ A).hom x₀.1))
    rw [h1, h2, h3]

/-- Canonical section insertion `ℱ(G/H) →+* (colim ℱ)^H`. -/
noncomputable def counitInvApp (ℱ : Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u})
    (H : (OrbitObj G ℋ)ᵒᵖ) :
    ℱ.obj.obj H ⟶ ((discreteCommRingToSheaf G ℋ).obj
      ((sheafToDiscreteCommRing G ℋ).obj ℱ)).obj.obj H :=
  CommRingCat.ofHom
    { toFun := fun x ↦ ⟨CommRingOrbitColimit.mk H.unop x,
        CommRingOrbitColimit.mk_mem_fixedPoints H.unop x⟩
      map_one' := Subtype.ext (CommRingOrbitColimit.mk_one H.unop)
      map_mul' := fun x y ↦ Subtype.ext (CommRingOrbitColimit.mk_mul H.unop x y)
      map_zero' := Subtype.ext (CommRingOrbitColimit.mk_zero H.unop)
      map_add' := fun x y ↦ Subtype.ext (CommRingOrbitColimit.mk_add H.unop x y) }

/-- `counitInvApp` is bijective whenever `ℱ` is a sheaf for the atomic orbit topology. -/
theorem counitInvApp_bijective
    (ℱ : Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}) (H : (OrbitObj G ℋ)ᵒᵖ) :
    Function.Bijective (counitInvApp G ℋ ℱ H) := by
  constructor
  · intro x₁ x₂ h
    exact CommRingOrbitColimit.mk_injective ℱ.property H.unop (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    obtain ⟨x, hx⟩ := CommRingOrbitColimit.exists_mk_eq_of_mem_fixedPoints ℱ.property H.unop ha
    exact ⟨x, Subtype.ext hx⟩

/-- Componentwise counit isomorphism `φ(ψ(ℱ)) ≅ ℱ` in `Sheaf (atomicTopology G ℋ) CommRingCat`.
-/
noncomputable def discreteCommRingCounitApp
    (ℱ : Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}) :
    (discreteCommRingToSheaf G ℋ).obj ((sheafToDiscreteCommRing G ℋ).obj ℱ) ≅ ℱ :=
  let natInv : ℱ.obj ≅ ((discreteCommRingToSheaf G ℋ).obj
      ((sheafToDiscreteCommRing G ℋ).obj ℱ)).obj :=
    NatIso.ofComponents
      (fun H ↦
        (RingEquiv.ofBijective (counitInvApp G ℋ ℱ H).hom
          (counitInvApp_bijective G ℋ ℱ H)).toCommRingCatIso)
      fun {H K} φ ↦ by
        change ℱ.obj.map φ ≫ counitInvApp G ℋ ℱ K =
          counitInvApp G ℋ ℱ H ≫
            ((discreteCommRingToSheaf G ℋ).obj ((sheafToDiscreteCommRing G ℋ).obj ℱ)).obj.map φ
        ext x
        apply Subtype.ext
        obtain ⟨g, hg, hφ⟩ := OrbitObj.exists_ofConj_eq φ.unop
        have hφ' : φ = (OrbitObj.ofConj g hg).op := Quiver.Hom.unop_inj hφ
        subst hφ'
        have hg' : ∀ l ∈ K.unop.subgroup, (g⁻¹)⁻¹ * l * ((g⁻¹)⁻¹)⁻¹ ∈ H.unop.subgroup := by
          simpa using hg
        refine Eq.trans ?_ (OrbitSite.coe_commRingPresheaf_map_ofConj G ℋ g hg
          (⟨CommRingOrbitColimit.mk H.unop x,
            CommRingOrbitColimit.mk_mem_fixedPoints H.unop x⟩ :
            (OrbitSite.commRingPresheaf G ℋ (CommRingOrbitColimit ℱ.obj)).obj
              (op H.unop))).symm
        change CommRingOrbitColimit.mk K.unop (ℱ.obj.map (OrbitObj.ofConj g hg).op x) =
          g⁻¹ • CommRingOrbitColimit.mk H.unop x
        rw [CommRingOrbitColimit.smul_mk g⁻¹ hg' x]
        have heq_mor : OrbitObj.ofConj (g⁻¹)⁻¹ hg' = OrbitObj.ofConj g hg := by
          apply OrbitObj.hom_ext_one; simp
        rw [heq_mor]
  (ObjectProperty.isoMk _ natInv).symm

/-- Counit isomorphism $\phi \circ \psi \cong \mathrm{Id}$ for sheaves of commutative rings on
the atomic orbit site. -/
noncomputable def discreteCommRingCounitIso :
    sheafToDiscreteCommRing G ℋ ⋙ discreteCommRingToSheaf G ℋ ≅
      𝟭 (Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}) :=
  NatIso.ofComponents (discreteCommRingCounitApp G ℋ) fun {ℱ₁ ℱ₂} α ↦ by
    rw [← cancel_epi (discreteCommRingCounitApp G ℋ ℱ₁).inv, ← Category.assoc,
      Iso.inv_hom_id_assoc, ← cancel_mono (discreteCommRingCounitApp G ℋ ℱ₂).inv,
      Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext H x
    apply Subtype.ext
    change CommRingOrbitColimit.mk H.unop (α.hom.app H x) =
      CommRingOrbitColimit.mk H.unop (α.hom.app H x)
    rfl

/-- **Artin's Equivalence for Discrete Commutative $G$-Rings**: the category
`DiscreteCommRingCat G` is equivalent to the category of `CommRingCat`-valued sheaves on the
atomic orbit site `(OrbitObj G ℋ, OrbitObj.atomicTopology G ℋ)`. -/
noncomputable def discreteCommRingEquivSheaf :
    DiscreteCommRingCat.{u} G ≌ Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u} where
  functor := discreteCommRingToSheaf G ℋ
  inverse := sheafToDiscreteCommRing G ℋ
  unitIso := discreteCommRingUnitIso G ℋ
  counitIso := discreteCommRingCounitIso G ℋ
  functor_unitIso_comp A := by
    change (discreteCommRingToSheaf G ℋ).map (discreteCommRingUnitApp G ℋ A).hom ≫
      (discreteCommRingCounitApp G ℋ ((discreteCommRingToSheaf G ℋ).obj A)).hom = 𝟙 _
    rw [← cancel_mono (discreteCommRingCounitApp G ℋ ((discreteCommRingToSheaf G ℋ).obj A)).inv,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    ext H x
    apply Subtype.ext
    change (discreteCommRingUnitApp G ℋ A).hom x.1 = CommRingOrbitColimit.mk H.unop x
    exact discreteCommRingUnitApp_hom_mk G ℋ A H.unop x

/-- Forward functor of `discreteCommRingEquivSheaf` is `discreteCommRingToSheaf`. -/
@[grind =]
theorem discreteCommRingEquivSheaf_functor :
    (discreteCommRingEquivSheaf G ℋ).functor = discreteCommRingToSheaf G ℋ := rfl

/-- Inverse functor of `discreteCommRingEquivSheaf` is `sheafToDiscreteCommRing`. -/
@[grind =]
theorem discreteCommRingEquivSheaf_inverse :
    (discreteCommRingEquivSheaf G ℋ).inverse = sheafToDiscreteCommRing G ℋ := rfl

/-- Unit of `discreteCommRingEquivSheaf` evaluated on `x ∈ A^H` gives `mk H x`. -/
@[grind =]
theorem discreteCommRingEquivSheaf_unit_apply_coe (A : DiscreteCommRingCat.{u} G)
    (H : OrbitObj G ℋ) (x : FixedPoints.subring A H.subgroup) :
    (discreteCommRingEquivSheaf G ℋ).unitIso.hom.app A x.1 =
      CommRingOrbitColimit.mk H x :=
  discreteCommRingUnitApp_hom_mk G ℋ A H x

/-- Inverse of the counit of `discreteCommRingEquivSheaf` inserts `x` into `CommRingOrbitColimit`.
-/
@[grind =]
theorem discreteCommRingEquivSheaf_counit_inv_apply_coe
    (ℱ : Sheaf (OrbitObj.atomicTopology G ℋ) CommRingCat.{u}) (H : OrbitObj G ℋ)
    (x : ℱ.obj.obj (op H)) :
    (((discreteCommRingEquivSheaf G ℋ).counitIso.inv.app ℱ).hom.app (op H) x).1 =
      CommRingOrbitColimit.mk H x := rfl

end Equivalence

/-! ### 5. Non-Vacuity Witness -/

section NonVacuity

/-- The commutative ring `ℤ × ℤ` equipped with the coordinate-swapping action of
`Multiplicative (ZMod 2)` as a concrete intended-domain witness for `DiscreteCommRingCat`. -/
@[ext]
structure SwapIntPair where
  /-- First integer coordinate. -/
  fst : ℤ
  /-- Second integer coordinate. -/
  snd : ℤ

namespace SwapIntPair

instance : Zero SwapIntPair := ⟨⟨0, 0⟩⟩

instance : One SwapIntPair := ⟨⟨1, 1⟩⟩

instance : Add SwapIntPair := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

instance : Neg SwapIntPair := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

instance : Sub SwapIntPair := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

instance : Mul SwapIntPair := ⟨fun p q ↦ ⟨p.fst * q.fst, p.snd * q.snd⟩⟩

instance instCommRing : CommRing SwapIntPair where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc _ _ _ := SwapIntPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SwapIntPair.ext (zero_add _) (zero_add _)
  add_zero _ := SwapIntPair.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := SwapIntPair.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SwapIntPair.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := SwapIntPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := SwapIntPair.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := SwapIntPair.ext (one_mul _) (one_mul _)
  mul_one _ := SwapIntPair.ext (mul_one _) (mul_one _)
  zero_mul _ := SwapIntPair.ext (zero_mul _) (zero_mul _)
  mul_zero _ := SwapIntPair.ext (mul_zero _) (mul_zero _)
  left_distrib _ _ _ := SwapIntPair.ext (left_distrib _ _ _) (left_distrib _ _ _)
  right_distrib _ _ _ := SwapIntPair.ext (right_distrib _ _ _) (right_distrib _ _ _)
  mul_comm _ _ := SwapIntPair.ext (mul_comm _ _) (mul_comm _ _)

/-- `SwapIntPair` is `[Nontrivial]`. -/
instance instNontrivial : Nontrivial SwapIntPair :=
  ⟨⟨⟨0, 0⟩, ⟨1, 1⟩, fun h ↦ zero_ne_one (congrArg fst h)⟩⟩

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

instance instMulSemiringAction : MulSemiringAction (Multiplicative (ZMod 2)) SwapIntPair where
  smul g p := if g.toAdd = 0 then p else ⟨p.snd, p.fst⟩
  one_smul p := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then p else ⟨p.snd, p.fst⟩) = p
    simp
  mul_smul g₁ g₂ p := by
    change (if (g₁ * g₂).toAdd = 0 then p else ⟨p.snd, p.fst⟩) =
      if g₁.toAdd = 0 then (if g₂.toAdd = 0 then p else ⟨p.snd, p.fst⟩)
      else ⟨(if g₂.toAdd = 0 then p else ⟨p.snd, p.fst⟩).snd,
        (if g₂.toAdd = 0 then p else ⟨p.snd, p.fst⟩).fst⟩
    rcases zmod2_cases g₁.toAdd with h1 | h1 <;> rcases zmod2_cases g₂.toAdd with h2 | h2 <;>
      simp [toAdd_mul, h1, h2]
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    have hone : (1 : ZMod 2) ≠ 0 := by decide
    simp [htwo, hone]
  smul_zero g := by
    change (if g.toAdd = 0 then (0 : SwapIntPair) else ⟨(0 : SwapIntPair).snd,
      (0 : SwapIntPair).fst⟩) = 0
    split_ifs <;> rfl
  smul_add g p q := by
    change (if g.toAdd = 0 then p + q else ⟨(p + q).snd, (p + q).fst⟩) =
      (if g.toAdd = 0 then p else ⟨p.snd, p.fst⟩) +
        (if g.toAdd = 0 then q else ⟨q.snd, q.fst⟩)
    split_ifs <;> rfl
  smul_one g := by
    change (if g.toAdd = 0 then (1 : SwapIntPair) else ⟨(1 : SwapIntPair).snd,
      (1 : SwapIntPair).fst⟩) = 1
    split_ifs <;> rfl
  smul_mul g p q := by
    change (if g.toAdd = 0 then p * q else ⟨(p * q).snd, (p * q).fst⟩) =
      (if g.toAdd = 0 then p else ⟨p.snd, p.fst⟩) *
        (if g.toAdd = 0 then q else ⟨q.snd, q.fst⟩)
    split_ifs <;> rfl

/-- Evaluating the coordinate-swap action of `Multiplicative (ZMod 2)` on `SwapIntPair`. -/
@[simp]
theorem smul_def (g : Multiplicative (ZMod 2)) (p : SwapIntPair) :
    g • p = if g.toAdd = 0 then p else ⟨p.snd, p.fst⟩ := rfl

end SwapIntPair

/-- Non-vacuity witness: `SwapIntPair` with coordinate swap under `Multiplicative (ZMod 2)`
forms a `[Nontrivial]` `DiscreteCommRingCat` object whose structure sheaf has a strictly larger
ring of sections at `⊥` than at `⊤`. -/
theorem exists_nontrivial_discreteCommRing_swap :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (ℋ : Set (Subgroup G)) (_ : IsCofinalOpenSubgroups ℋ)
      (A : DiscreteCommRingCat.{0} G) (Hbot Htop : OrbitObj G ℋ),
      Nontrivial G ∧ Nontrivial A ∧
        ∃ a : FixedPoints.subring A Hbot.subgroup, a.1 ∉ FixedPoints.subring A Htop.subgroup := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : IsCofinalOpenSubgroups (Set.univ : Set (Subgroup (Multiplicative (ZMod 2)))) :=
    isCofinalOpenSubgroups_univ_of_discreteTopology _
  let Hbot : OrbitObj (Multiplicative (ZMod 2)) Set.univ := ⟨⊥, trivial⟩
  let Htop : OrbitObj (Multiplicative (ZMod 2)) Set.univ := ⟨⊤, trivial⟩
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance, Set.univ,
    inferInstance, DiscreteCommRingCat.of (G := Multiplicative (ZMod 2)) SwapIntPair, Hbot, Htop,
    ?_, inferInstance, ?_⟩
  · exact ⟨⟨1, Multiplicative.ofAdd (1 : ZMod 2), by decide⟩⟩
  · refine ⟨⟨⟨1, 0⟩, fun ⟨h, hh⟩ ↦ by
      rw [Subgroup.mem_bot] at hh
      subst hh
      exact one_smul _ _⟩, fun hmem ↦ ?_⟩
    have hswap := congrArg SwapIntPair.fst
      (hmem ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_top _⟩)
    change ((Multiplicative.ofAdd (1 : ZMod 2)) • (⟨1, 0⟩ : SwapIntPair)).fst = 1 at hswap
    rw [SwapIntPair.smul_def] at hswap
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    simp [hne] at hswap

end NonVacuity

end CategoryTheory
