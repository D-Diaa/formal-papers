module

public import PaperLib.Order.BooleanAlgebra.SemiBoolean
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.LatticeIntervals

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Nearlattices, Distributive Nearlattices, Homomorphisms, and Subalgebras

This module develops the foundational theory of *nearlattices* and *distributive nearlattices* in
their upper (join-top) presentation, integrating directly with Abbott's `SemiBooleanAlgebra`
hierarchy without typeclass diamonds.

A **nearlattice** is a join-semilattice with greatest element $\top$ (`[SemilatticeSup A]` and
`[OrderTop A]`) in which any two elements sharing a common lower bound possess a greatest lower
bound (`IsGLB`). A **distributive nearlattice** additionally satisfies binary join-distributivity
over existing greatest lower bounds: whenever $m = \inf\{x, y\}$, $z \sqcup m = \inf\{z \sqcup x,
z \sqcup y\}$. Equivalently, every principal upset $\uparrow a = \mathrm{Set.Ici}\ a$ carries a
compatible `Lattice` (respectively `DistribLattice`) structure, while `PaperLib.IsSemiBoolean`
characterizes those join-top semilattices whose principal upsets carry compatible `BooleanAlgebra`
structures.

## Main declarations

- `PaperLib.IsNearlattice`, `PaperLib.IsDistribNearlattice`, `PaperLib.IsSemiBoolean`:
  `Prop`-valued typeclasses for nearlattices, distributive nearlattices, and semi-Boolean join-top
  semilattices, with global diamond-free instances from `Lattice`, `DistribLattice`, and
  `SemiBooleanAlgebra`.
- `PaperLib.isNearlattice_iff_exists_lattice_Ici`,
  `PaperLib.isDistribNearlattice_iff_exists_distribLattice_Ici`,
  `PaperLib.isSemiBoolean_iff_exists_semiBooleanAlgebra`: principal-upset characterizations and
  canonical `@[instance_reducible]` structures `PaperLib.IsNearlattice.iciLattice`,
  `PaperLib.IsDistribNearlattice.iciDistribLattice`, and
  `PaperLib.IsSemiBoolean.toSemiBooleanAlgebra`.
- `PaperLib.IsNearlattice.exists_isGLB_pair_iff_bddBelow`,
  `PaperLib.IsNearlattice.exists_isGLB_of_finite_bddBelow`,
  `PaperLib.IsNearlattice.exists_isGLB_iff_bddBelow`,
  `PaperLib.IsNearlattice.exists_isGLB_iff_bddBelow_of_finite`,
  `PaperLib.IsDistribNearlattice.sup_isGLB_comm`,
  `PaperLib.IsDistribNearlattice.sup_isGLB_finite`,
  `PaperLib.IsDistribNearlattice.sup_isGLB_finite_comm`: partial binary and finite `IsGLB`
  calculus.
- `PaperLib.SupTopHom`, `PaperLib.SupTopHomClass`, `PaperLib.NearlatticeHom`,
  `PaperLib.NearlatticeEquiv`: morphisms and order isomorphisms of nearlattices, preservation of
  binary and finite meets (`PaperLib.NearlatticeHom.map_isGLB`,
  `PaperLib.NearlatticeHom.map_isGLB_finite`), injectivity order-reflection
  (`PaperLib.NearlatticeHom.le_iff_le_of_injective`), `PaperLib.NearlatticeHom.ofLatticeTopHom`,
  and `PaperLib.NearlatticeEquiv.ofBijective`.
- `PaperLib.NearlatticeSubalgebra`: subalgebras closed under $\top$, $\sqcup$, and existing binary
  meets, their `CompleteLattice` structure ($\top = \mathrm{univ}$, $\bot = \{\top\}$,
  $\sqcap = \cap$), induced `PaperLib.IsNearlattice` and `PaperLib.IsDistribNearlattice` instances,
  `PaperLib.NearlatticeSubalgebra.subtypeHom`, and
  `PaperLib.NearlatticeSubalgebra.isGLB_subtype_iff`.
- `PaperLib.CoatomFan`, `PaperLib.DiamondLattice`: concrete domain separation witnesses separating
  `PaperLib.IsSemiBoolean` from `BooleanAlgebra` (no least element),
  `PaperLib.IsDistribNearlattice` from `PaperLib.IsSemiBoolean` (`Fin 3`), and
  `PaperLib.IsNearlattice` from `PaperLib.IsDistribNearlattice` ($M_3$).

## References

- W. H. Cornish and R. C. Hickman, *Weakly distributive semilattices*, Acta Math. Acad. Sci.
  Hungar. **32** (1978), 5–16, DOI `10.1007/bf01902195`.
- R. Hickman, *Join algebras*, Comm. Algebra **8** (1980), 1653–1685.
- A. S. A. Noor and W. H. Cornish, *Multipliers on a nearlattice*, Czechoslovak Math. J. **36**
  (1986), 415–427.
- J. C. Abbott, *Semi-boolean algebra*, Mat. Vesnik **4(19)** (1967), 177–198.
- I. Chajda and M. Kolařík, *Nearlattices*, Discrete Math. **308** (2008; online 2007),
  DOI `10.1016/j.disc.2007.09.009`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, ISBN 0-521-78451-4, DOI `10.1017/cbo9780511809088`.
-/

public section

namespace PaperLib

/-! ### Helper lemmas for binary and finite greatest lower bounds -/

section GLBHelpers
variable {α : Type*} [Preorder α]

private lemma isGLB_pair_left {x y m : α} (hm : IsGLB {x, y} m) : m ≤ x :=
  hm.1 (Set.mem_insert x {y})

private lemma isGLB_pair_right {x y m : α} (hm : IsGLB {x, y} m) : m ≤ y :=
  hm.1 (Set.mem_insert_of_mem x rfl)

private lemma le_of_isGLB_pair {w x y m : α} (hm : IsGLB {x, y} m) (hwx : w ≤ x) (hwy : w ≤ y) :
    w ≤ m :=
  hm.2 fun _ hz ↦ hz.elim (fun h ↦ h ▸ hwx) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hwy)

private lemma isGLB_pair_iff_le {x y m : α} :
    IsGLB {x, y} m ↔ m ≤ x ∧ m ≤ y ∧ ∀ ⦃w : α⦄, w ≤ x → w ≤ y → w ≤ m :=
  ⟨fun hm ↦ ⟨isGLB_pair_left hm, isGLB_pair_right hm, fun _ ↦ le_of_isGLB_pair hm⟩,
   fun ⟨hmx, hmy, hglb⟩ ↦
     ⟨fun _ hz ↦ hz.elim (fun h ↦ h ▸ hmx) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hmy),
      fun _ hw ↦ hglb (hw (Set.mem_insert x {y})) (hw (Set.mem_insert_of_mem x rfl))⟩⟩

private lemma isGLB_insert_of_isGLB {x m₀ m : α} {s : Set α} (hs : IsGLB s m₀)
    (hm : IsGLB {x, m₀} m) : IsGLB (insert x s) m :=
  ⟨fun _ hy ↦ hy.elim (fun h ↦ h ▸ isGLB_pair_left hm)
     (fun h ↦ (isGLB_pair_right hm).trans (hs.1 h)),
   fun _ hw ↦ le_of_isGLB_pair hm (hw (Set.mem_insert x s))
     (hs.2 fun _ hy ↦ hw (Set.mem_insert_of_mem x hy))⟩

private lemma isGLB_pair_of_isGLB_insert {x m₀ m : α} {s : Set α} (hs : IsGLB s m₀)
    (hm : IsGLB (insert x s) m) : IsGLB {x, m₀} m :=
  isGLB_pair_iff_le.mpr
    ⟨hm.1 (Set.mem_insert x s), hs.2 fun _ hy ↦ hm.1 (Set.mem_insert_of_mem x hy),
     fun _ hwx hwm₀ ↦ hm.2 fun _ hy ↦
       hy.elim (fun h ↦ h ▸ hwx) (fun h ↦ hwm₀.trans (hs.1 h))⟩
end GLBHelpers

private theorem distribLattice_ext_le {α : Type*} {D₁ D₂ : DistribLattice α}
    (h : ∀ x y : α, @LE.le α D₁.toLE x y ↔ @LE.le α D₂.toLE x y) : D₁ = D₂ := by
  have hl : D₁.toLattice = D₂.toLattice := Lattice.ext h
  cases D₁; cases D₂; dsimp at hl; subst hl; rfl

/-! ### `IsNearlattice`, `IsDistribNearlattice`, `IsSemiBoolean`, and principal upsets -/

/-- A **nearlattice** (in its join-top presentation) is a join-semilattice with greatest element
$\top$ in which every pair of elements bounded below by a common element possesses a greatest lower
bound (`IsGLB`). -/
class IsNearlattice (A : Type*) [SemilatticeSup A] [OrderTop A] : Prop where
  /-- Any two elements sharing a lower bound in `A` possess a greatest lower bound. -/
  exists_isGLB_of_le : ∀ ⦃a x y : A⦄, a ≤ x → a ≤ y → ∃ m : A, IsGLB {x, y} m

/-- A **distributive nearlattice** is a nearlattice in which binary joins distribute over all
existing binary greatest lower bounds: whenever $m = \inf\{x, y\}$, $z \sqcup m =
\inf\{z \sqcup x, z \sqcup y\}$ for all $z \in A$. -/
class IsDistribNearlattice (A : Type*) [SemilatticeSup A] [OrderTop A] : Prop
    extends IsNearlattice A where
  /-- Binary join from the left distributes over every existing binary greatest lower bound. -/
  sup_isGLB : ∀ ⦃x y m : A⦄, IsGLB {x, y} m → ∀ z : A, IsGLB {z ⊔ x, z ⊔ y} (z ⊔ m)

/-- `IsSemiBoolean A` asserts that every principal upset $\uparrow a = \mathrm{Set.Ici}\ a$ of a
join-semilattice `A` with $\top$ admits a `BooleanAlgebra` structure whose order agrees with the
ambient partial order on `A`. -/
class IsSemiBoolean (A : Type*) [SemilatticeSup A] [OrderTop A] : Prop where
  /-- Existence of an order-compatible `BooleanAlgebra` structure on each `Set.Ici a`. -/
  exists_booleanAlgebra_Ici :
    ∀ a : A, ∃ inst : BooleanAlgebra (Set.Ici a),
      ∀ x y : Set.Ici a, @LE.le _ inst.toLE x y ↔ x.1 ≤ y.1

namespace IsNearlattice
section PrincipalUpset
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsNearlattice A]

/-- The canonical `Lattice` structure on the principal upset `Set.Ici a` of a nearlattice `A`,
sharing `Subtype.partialOrder` and `Set.Ici.semilatticeSup` definitionally. -/
@[expose, instance_reducible]
noncomputable def iciLattice (a : A) : Lattice (Set.Ici a) where
  __ := (inferInstance : SemilatticeSup (Set.Ici a))
  inf x y :=
    ⟨(exists_isGLB_of_le x.2 y.2).choose,
     (exists_isGLB_of_le x.2 y.2).choose_spec.2 fun _ hz ↦
       hz.elim (fun h ↦ h ▸ x.2) (fun h ↦ Set.mem_singleton_iff.mp h ▸ y.2)⟩
  inf_le_left x y := (exists_isGLB_of_le x.2 y.2).choose_spec.1 (Set.mem_insert _ _)
  inf_le_right x y := (exists_isGLB_of_le x.2 y.2).choose_spec.1 (Set.mem_insert_of_mem _ rfl)
  le_inf _ y z hxy hxz :=
    (exists_isGLB_of_le y.2 z.2).choose_spec.2 fun _ hu ↦
      hu.elim (fun h ↦ h ▸ hxy) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxz)

/-- The order of `IsNearlattice.iciLattice a` coincides with the ambient order on `A`. -/
theorem iciLattice_le_iff {a : A} (x y : Set.Ici a) :
    @LE.le _ (iciLattice a).toLE x y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Binary join in `IsNearlattice.iciLattice a` coincides with the ambient join on `A`. -/
@[simp, grind =] theorem iciLattice_coe_sup {a : A} (x y : Set.Ici a) :
    (@Max.max _ (iciLattice a).toMax x y).1 = x.1 ⊔ y.1 := rfl

/-- Binary meet in `IsNearlattice.iciLattice a` computes the ambient GLB in `A`. -/
@[simp] theorem isGLB_iciLattice_coe_inf {a : A} (x y : Set.Ici a) :
    IsGLB {x.1, y.1} (@Min.min _ (iciLattice a).toMin x y).1 :=
  (exists_isGLB_of_le x.2 y.2).choose_spec

end PrincipalUpset
end IsNearlattice

/-- Every lattice with greatest element $\top$ is a nearlattice. -/
instance instIsNearlatticeOfLattice {L : Type*} [Lattice L] [OrderTop L] : IsNearlattice L where
  exists_isGLB_of_le _ _ _ _ _ := ⟨_, isGLB_pair⟩

namespace IsNearlattice

/-- On a lattice with $\top$, `iciLattice a` coincides with the standard `Lattice (Set.Ici a)`. -/
@[simp, grind =] theorem iciLattice_eq {L : Type*} [Lattice L] [OrderTop L] (a : L) :
    IsNearlattice.iciLattice a = (inferInstance : Lattice (Set.Ici a)) :=
  Lattice.ext fun _ _ ↦ Iff.rfl

end IsNearlattice

/-- **Principal-upset characterization of nearlattices**: a join-semilattice `A` with $\top$ is a
nearlattice if and only if every principal upset `Set.Ici a` admits a `Lattice` structure whose
order agrees with the ambient order on `A`. -/
theorem isNearlattice_iff_exists_lattice_Ici {A : Type*} [SemilatticeSup A] [OrderTop A] :
    IsNearlattice A ↔
      ∀ a : A, ∃ inst : Lattice (Set.Ici a),
        ∀ x y : Set.Ici a, @LE.le _ inst.toLE x y ↔ x.1 ≤ y.1 := by
  refine ⟨fun h a ↦ ⟨@IsNearlattice.iciLattice A _ _ h a, fun _ _ ↦ Iff.rfl⟩, fun h ↦ ⟨?_⟩⟩
  intro a x y hax hay
  obtain ⟨inst, hle⟩ := h a
  let ux : Set.Ici a := ⟨x, hax⟩
  let uy : Set.Ici a := ⟨y, hay⟩
  let um : Set.Ici a := @Min.min _ inst.toMin ux uy
  refine ⟨um.1, isGLB_pair_iff_le.mpr ⟨(hle um ux).mp (@inf_le_left _ inst.toSemilatticeInf ux uy),
    (hle um uy).mp (@inf_le_right _ inst.toSemilatticeInf ux uy), fun w hwx hwy ↦ ?_⟩⟩
  let uw : Set.Ici a := ⟨a ⊔ w, le_sup_left⟩
  exact le_sup_right.trans <| (hle uw um).mp <|
    @le_inf _ inst.toSemilatticeInf uw ux uy
      ((hle uw ux).mpr (sup_le hax hwx)) ((hle uw uy).mpr (sup_le hay hwy))

namespace IsDistribNearlattice
section PrincipalUpset
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsDistribNearlattice A]

/-- The canonical `DistribLattice` structure on the principal upset `Set.Ici a` of a distributive
nearlattice `A`, sharing `Subtype.partialOrder`, `Set.Ici.semilatticeSup`, and
`IsNearlattice.iciLattice` definitionally. -/
@[expose, instance_reducible]
noncomputable def iciDistribLattice (a : A) : DistribLattice (Set.Ici a) where
  __ := IsNearlattice.iciLattice a
  le_sup_inf x y z := by
    have hsup := IsDistribNearlattice.sup_isGLB (IsNearlattice.isGLB_iciLattice_coe_inf y z) x.1
    exact ((IsNearlattice.isGLB_iciLattice_coe_inf (x ⊔ y) (x ⊔ z)).unique hsup).le

/-- The underlying `Lattice` of `iciDistribLattice a` is definitionally `iciLattice a`. -/
theorem iciDistribLattice_toLattice (a : A) :
    (iciDistribLattice a).toLattice = IsNearlattice.iciLattice a := rfl

/-- The order of `IsDistribNearlattice.iciDistribLattice a` agrees with the ambient order on `A`. -/
theorem iciDistribLattice_le_iff {a : A} (x y : Set.Ici a) :
    @LE.le _ (iciDistribLattice a).toLE x y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Binary join in `iciDistribLattice a` agrees with the ambient join on `A`. -/
@[grind =] theorem iciDistribLattice_coe_sup {a : A} (x y : Set.Ici a) :
    (@Max.max _ (iciDistribLattice a).toMax x y).1 = x.1 ⊔ y.1 := rfl

/-- Binary meet in `iciDistribLattice a` computes the ambient greatest lower bound in `A`. -/
theorem isGLB_iciDistribLattice_coe_inf {a : A} (x y : Set.Ici a) :
    IsGLB {x.1, y.1} (@Min.min _ (iciDistribLattice a).toMin x y).1 :=
  IsNearlattice.isGLB_iciLattice_coe_inf x y

end PrincipalUpset
end IsDistribNearlattice

/-- Every distributive lattice with greatest element $\top$ is a distributive nearlattice. -/
instance instIsDistribNearlatticeOfDistribLattice {L : Type*} [DistribLattice L] [OrderTop L] :
    IsDistribNearlattice L where
  sup_isGLB {_ _ _} hm z := by rw [hm.unique isGLB_pair, sup_inf_left]; exact isGLB_pair

namespace IsDistribNearlattice

/-- On a distributive lattice with $\top$, `iciDistribLattice a` equals the interval instance. -/
@[simp, grind =] theorem iciDistribLattice_eq {L : Type*} [DistribLattice L] [OrderTop L] (a : L) :
    IsDistribNearlattice.iciDistribLattice a = (inferInstance : DistribLattice (Set.Ici a)) :=
  distribLattice_ext_le fun _ _ ↦ Iff.rfl

end IsDistribNearlattice

private lemma lattice_coe_sup_of_le_iff {A : Type*} [SemilatticeSup A] {a : A}
    (inst : Lattice (Set.Ici a)) (hle : ∀ u v : Set.Ici a, @LE.le _ inst.toLE u v ↔ u.1 ≤ v.1)
    (u v : Set.Ici a) : (@Max.max _ inst.toMax u v).1 = u.1 ⊔ v.1 :=
  le_antisymm
    (let w : Set.Ici a := ⟨u.1 ⊔ v.1, u.2.trans le_sup_left⟩
     (hle _ w).mp (@sup_le _ inst.toSemilatticeSup u v w
       ((hle u w).mpr le_sup_left) ((hle v w).mpr le_sup_right)))
    (sup_le ((hle u _).mp (@le_sup_left _ inst.toSemilatticeSup u v))
      ((hle v _).mp (@le_sup_right _ inst.toSemilatticeSup u v)))

/-- **Principal-upset characterization of distributive nearlattices**: a join-semilattice `A` with
$\top$ is a distributive nearlattice if and only if every principal upset `Set.Ici a` admits a
`DistribLattice` structure whose order agrees with the ambient order on `A`. -/
theorem isDistribNearlattice_iff_exists_distribLattice_Ici {A : Type*} [SemilatticeSup A]
    [OrderTop A] :
    IsDistribNearlattice A ↔
      ∀ a : A, ∃ inst : DistribLattice (Set.Ici a),
        ∀ x y : Set.Ici a, @LE.le _ inst.toLE x y ↔ x.1 ≤ y.1 := by
  refine ⟨fun h a ↦ ⟨@IsDistribNearlattice.iciDistribLattice A _ _ h a, fun _ _ ↦ Iff.rfl⟩,
    fun h ↦ { toIsNearlattice := isNearlattice_iff_exists_lattice_Ici.mpr fun a ↦
                let ⟨inst, hle⟩ := h a; ⟨inst.toLattice, hle⟩
              sup_isGLB := ?_ }⟩
  intro x y m hm z
  obtain ⟨inst, hle⟩ := h m
  let supI := @Max.max _ inst.toMax
  let infI := @Min.min _ inst.toMin
  have hsup_eq := lattice_coe_sup_of_le_iff inst.toLattice hle
  let ux : Set.Ici m := ⟨x, isGLB_pair_left hm⟩
  let uy : Set.Ici m := ⟨y, isGLB_pair_right hm⟩
  let um : Set.Ici m := ⟨m, le_rfl⟩
  let uz : Set.Ici m := ⟨z ⊔ m, le_sup_right⟩
  have hinf_xy : infI ux uy = um :=
    @le_antisymm _ inst.toPartialOrder _ _
      ((hle _ um).mpr (le_of_isGLB_pair hm
        ((hle _ ux).mp (@inf_le_left _ inst.toSemilatticeInf ux uy))
        ((hle _ uy).mp (@inf_le_right _ inst.toSemilatticeInf ux uy))))
      ((hle um _).mpr (infI ux uy).2)
  have hdist : infI (supI uz ux) (supI uz uy) = supI uz um := by
    dsimp only [supI, infI]; rw [← @sup_inf_left _ inst uz ux uy]; exact congrArg (supI uz) hinf_xy
  have huzx : (supI uz ux).1 = z ⊔ x := by
    rw [hsup_eq, sup_assoc, sup_eq_right.mpr (isGLB_pair_left hm)]
  have huzy : (supI uz uy).1 = z ⊔ y := by
    rw [hsup_eq, sup_assoc, sup_eq_right.mpr (isGLB_pair_right hm)]
  have huzm : (supI uz um).1 = z ⊔ m := by rw [hsup_eq, sup_assoc, sup_idem]
  refine isGLB_pair_iff_le.mpr ⟨?_, ?_, fun w hwx hwy ↦ ?_⟩
  · rw [← huzm, ← huzx, ← hdist]
    exact (hle _ _).mp (@inf_le_left _ inst.toSemilatticeInf (supI uz ux) (supI uz uy))
  · rw [← huzm, ← huzy, ← hdist]
    exact (hle _ _).mp (@inf_le_right _ inst.toSemilatticeInf (supI uz ux) (supI uz uy))
  · let uw : Set.Ici m := ⟨m ⊔ w, le_sup_left⟩
    have huwx : @LE.le _ inst.toLE uw (supI uz ux) :=
      (hle _ _).mpr (huzx.symm ▸ sup_le ((isGLB_pair_left hm).trans le_sup_right) hwx)
    have huwy : @LE.le _ inst.toLE uw (supI uz uy) :=
      (hle _ _).mpr (huzy.symm ▸ sup_le ((isGLB_pair_right hm).trans le_sup_right) hwy)
    have huwm : m ⊔ w ≤ z ⊔ m := by
      rw [← huzm, ← hdist]
      exact (hle _ _).mp (@le_inf _ inst.toSemilatticeInf uw (supI uz ux) (supI uz uy) huwx huwy)
    exact le_sup_right.trans huwm

namespace IsSemiBoolean

/-- Every `[SemilatticeSup A] [OrderTop A] [IsSemiBoolean A]` induces a `SemiBooleanAlgebra A`
sharing `‹SemilatticeSup A›` and `‹OrderTop A›` definitionally. -/
@[expose, instance_reducible]
noncomputable def toSemiBooleanAlgebra {A : Type*} [SemilatticeSup A] [OrderTop A]
    [IsSemiBoolean A] : SemiBooleanAlgebra A where
  __ := (inferInstance : SemilatticeSup A)
  __ := (inferInstance : OrderTop A)
  iciBooleanAlgebra a := (exists_booleanAlgebra_Ici a).choose
  iciBooleanAlgebra_le_iff a := (exists_booleanAlgebra_Ici a).choose_spec

/-- `toSemiBooleanAlgebra.toSemilatticeSup` equals the ambient `SemilatticeSup A` definitionally. -/
theorem toSemiBooleanAlgebra_toSemilatticeSup {A : Type*} [SemilatticeSup A] [OrderTop A]
    [IsSemiBoolean A] : (@toSemiBooleanAlgebra A _ _ _).toSemilatticeSup = ‹SemilatticeSup A› :=
  rfl

/-- `toSemiBooleanAlgebra.toOrderTop` equals the ambient `OrderTop A` definitionally. -/
theorem toSemiBooleanAlgebra_toOrderTop {A : Type*} [SemilatticeSup A] [OrderTop A]
    [IsSemiBoolean A] : (@toSemiBooleanAlgebra A _ _ _).toOrderTop = ‹OrderTop A› := rfl

end IsSemiBoolean

/-- Equivalence between `IsSemiBoolean A` and the existence of an order-compatible bundled
`SemiBooleanAlgebra A` structure on `A`. -/
theorem isSemiBoolean_iff_exists_semiBooleanAlgebra {A : Type*} [instSup : SemilatticeSup A]
    [instTop : OrderTop A] :
    IsSemiBoolean A ↔
      ∃ S : SemiBooleanAlgebra A, ∀ x y : A, @LE.le A S.toLE x y ↔ x ≤ y := by
  refine ⟨fun h ↦ ⟨@IsSemiBoolean.toSemiBooleanAlgebra A instSup instTop h, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  rintro ⟨S, hS⟩
  have hs : instSup = S.toSemilatticeSup := SemilatticeSup.ext fun x y ↦ (hS x y).symm
  subst hs
  exact ⟨fun a ↦ ⟨S.iciBooleanAlgebra a, S.iciBooleanAlgebra_le_iff a⟩⟩

/-- Every bundled `SemiBooleanAlgebra` satisfies `IsSemiBoolean`. -/
instance SemiBooleanAlgebra.instIsSemiBoolean {A : Type*} [SemiBooleanAlgebra A] :
    IsSemiBoolean A where
  exists_booleanAlgebra_Ici a :=
    ⟨SemiBooleanAlgebra.iciBooleanAlgebra a, SemiBooleanAlgebra.iciBooleanAlgebra_le_iff a⟩

/-- Every semi-Boolean join-top semilattice is a distributive nearlattice. -/
instance IsSemiBoolean.instIsDistribNearlattice {A : Type*} [SemilatticeSup A] [OrderTop A]
    [IsSemiBoolean A] : IsDistribNearlattice A :=
  isDistribNearlattice_iff_exists_distribLattice_Ici.mpr fun a ↦
    let ⟨B, hB⟩ := IsSemiBoolean.exists_booleanAlgebra_Ici a; ⟨B.toDistribLattice, hB⟩

/-! ### Partial binary and finite greatest lower bounds (`IsGLB`) -/

namespace IsNearlattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsNearlattice A]

/-- In a nearlattice, `{x, y}` has a greatest lower bound iff it is bounded below. -/
theorem exists_isGLB_pair_iff_bddBelow {x y : A} :
    (∃ m : A, IsGLB {x, y} m) ↔ BddBelow ({x, y} : Set A) :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.1⟩,
   fun ⟨_, ha⟩ ↦ exists_isGLB_of_le (ha (Set.mem_insert x {y})) (ha (Set.mem_insert_of_mem x rfl))⟩

/-- Every finite subset of a nearlattice that is bounded below possesses a greatest lower bound
(with $\inf \emptyset = \top$). -/
theorem exists_isGLB_of_finite_bddBelow {S : Set A} (hS : S.Finite) (hb : BddBelow S) :
    ∃ m : A, IsGLB S m := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, isGLB_empty⟩
  | @insert x s _ _ ih =>
    obtain ⟨a, ha⟩ := hb
    have has : a ∈ lowerBounds s := fun y hy ↦ ha (Set.mem_insert_of_mem x hy)
    obtain ⟨m₀, hm₀⟩ := ih ⟨a, has⟩
    obtain ⟨m, hm⟩ := exists_isGLB_of_le (ha (Set.mem_insert x s)) (hm₀.2 has)
    exact ⟨m, isGLB_insert_of_isGLB hm₀ hm⟩

/-- A finite subset of a nearlattice has a greatest lower bound iff it is bounded below. -/
theorem exists_isGLB_iff_bddBelow {S : Set A} (hS : S.Finite) :
    (∃ m : A, IsGLB S m) ↔ BddBelow S :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm.1⟩, exists_isGLB_of_finite_bddBelow hS⟩

/-- In a finite nearlattice, an arbitrary subset has a GLB iff it is bounded below. -/
theorem exists_isGLB_iff_bddBelow_of_finite [Finite A] {S : Set A} :
    (∃ m : A, IsGLB S m) ↔ BddBelow S :=
  exists_isGLB_iff_bddBelow S.toFinite

end IsNearlattice

namespace IsDistribNearlattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A] [IsDistribNearlattice A]

/-- Right binary join distributes over existing binary GLBs in a distributive nearlattice. -/
theorem sup_isGLB_comm {x y m : A} (hm : IsGLB {x, y} m) (z : A) :
    IsGLB {x ⊔ z, y ⊔ z} (m ⊔ z) := by
  rw [sup_comm x z, sup_comm y z, sup_comm m z]; exact sup_isGLB hm z

/-- Left binary join distributes over the GLB of any finite subset $S \subseteq A$. -/
theorem sup_isGLB_finite {S : Set A} {m : A} (hS : S.Finite) (hm : IsGLB S m) (z : A) :
    IsGLB ((z ⊔ ·) '' S) (z ⊔ m) := by
  induction S, hS using Set.Finite.induction_on generalizing m with
  | empty => rw [Set.image_empty, hm.unique isGLB_empty, sup_top_eq]; exact isGLB_empty
  | @insert x s _ hs ih =>
    obtain ⟨m₀, hm₀⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow hs
      ⟨m, fun y hy ↦ hm.1 (Set.mem_insert_of_mem x hy)⟩
    rw [Set.image_insert_eq]
    exact isGLB_insert_of_isGLB (ih hm₀) (sup_isGLB (isGLB_pair_of_isGLB_insert hm₀ hm) z)

/-- Right binary join distributes over the GLB of any finite subset $S \subseteq A$. -/
theorem sup_isGLB_finite_comm {S : Set A} {m : A} (hS : S.Finite) (hm : IsGLB S m) (z : A) :
    IsGLB ((· ⊔ z) '' S) (m ⊔ z) := by
  have himg : ((· ⊔ z) '' S) = ((z ⊔ ·) '' S) := by ext; simp only [Set.mem_image, sup_comm _ z]
  rw [himg, sup_comm m z]; exact sup_isGLB_finite hS hm z

end IsDistribNearlattice

/-! ### `SupTopHom`, `NearlatticeHom`, and `NearlatticeEquiv` -/

/-- The type of morphisms preserving binary joins $\sqcup$ and greatest element $\top$. -/
@[ext]
structure SupTopHom (A B : Type*) [Max A] [Top A] [Max B] [Top B] extends SupHom A B, TopHom A B

/-- Forget the join-preservation proof of a `SupTopHom`, retaining its underlying `TopHom`. -/
add_decl_doc SupTopHom.toTopHom

/-- `SupTopHomClass F A B` states that `F` is a type of morphisms preserving $\sqcup$ and $\top$. -/
class SupTopHomClass (F : Type*) (A B : outParam Type*) [Max A] [Top A] [Max B] [Top B]
    [FunLike F A B] : Prop where
  /-- Underlying join-homomorphism class. -/
  toSupHomClass : SupHomClass F A B
  /-- Underlying top-homomorphism class. -/
  toTopHomClass : TopHomClass F A B

/-- Every order isomorphism between join-semilattices with $\top$ belongs to `SupTopHomClass`. -/
instance (priority := 100) OrderIsoClass.toSupTopHomClass {F A B : Type*}
    [SemilatticeSup A] [OrderTop A] [SemilatticeSup B] [OrderTop B]
    [EquivLike F A B] [OrderIsoClass F A B] : SupTopHomClass F A B where
  toSupHomClass := inferInstance
  toTopHomClass := inferInstance

namespace SupTopHom
variable {A B C : Type*} [Max A] [Top A] [Max B] [Top B] [Max C] [Top C]

/-- `FunLike` instance for `SupTopHom`. -/
instance instFunLike : FunLike (SupTopHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨_, _⟩, _⟩ := f; obtain ⟨⟨_, _⟩, _⟩ := g; congr

/-- `SupTopHom` satisfies `SupHomClass`. -/
instance instSupHomClass : SupHomClass (SupTopHom A B) A B :=
  { map_sup := fun f ↦ f.map_sup' }

/-- `SupTopHom` satisfies `TopHomClass`. -/
instance instTopHomClass : TopHomClass (SupTopHom A B) A B :=
  { map_top := fun f ↦ f.map_top' }

/-- `SupTopHom` satisfies `SupTopHomClass`. -/
instance instSupTopHomClass : SupTopHomClass (SupTopHom A B) A B :=
  { toSupHomClass := inferInstance, toTopHomClass := inferInstance }

@[simp, grind =] lemma toFun_eq_coe (f : SupTopHom A B) : f.toFun = f := rfl

@[simp, grind =] lemma coe_toSupHom (f : SupTopHom A B) : ⇑f.toSupHom = f := rfl

@[simp, grind =] lemma coe_toTopHom (f : SupTopHom A B) : ⇑f.toTopHom = f := rfl

variable (A) in
/-- Identity `SupTopHom` on `A`. -/
@[expose]
protected def id : SupTopHom A A := ⟨SupHom.id A, rfl⟩

@[simp, grind =] lemma id_apply (a : A) : SupTopHom.id A a = a := rfl

/-- Composition of `SupTopHom` morphisms. -/
@[expose]
def comp (g : SupTopHom B C) (f : SupTopHom A B) : SupTopHom A C :=
  { toSupHom := g.toSupHom.comp f.toSupHom, map_top' := by simp }

@[simp, grind =] lemma comp_apply (g : SupTopHom B C) (f : SupTopHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
end SupTopHom

/-- A **nearlattice homomorphism** from `A` to `B` is a morphism preserving $\sqcup$, $\top$, and
all existing binary greatest lower bounds (`IsGLB {x, y} m`). -/
@[ext]
structure NearlatticeHom (A B : Type*) [SemilatticeSup A] [OrderTop A]
    [SemilatticeSup B] [OrderTop B] extends SupTopHom A B where
  /-- Preservation of all existing binary greatest lower bounds. -/
  map_isGLB' : ∀ ⦃x y m : A⦄, IsGLB {x, y} m → IsGLB {toFun x, toFun y} (toFun m)

namespace NearlatticeHom
section Basic
variable {A B C D : Type*}
  [SemilatticeSup A] [OrderTop A] [SemilatticeSup B] [OrderTop B]
  [SemilatticeSup C] [OrderTop C] [SemilatticeSup D] [OrderTop D]

/-- `FunLike` instance for `NearlatticeHom`. -/
instance instFunLike : FunLike (NearlatticeHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk fs _ => cases g with | mk gs _ =>
    have hfg : fs = gs := DFunLike.coe_injective h
    subst hfg; rfl

/-- `NearlatticeHom` satisfies `SupHomClass`. -/
instance instSupHomClass : SupHomClass (NearlatticeHom A B) A B :=
  { map_sup := fun f ↦ f.map_sup' }

/-- `NearlatticeHom` satisfies `TopHomClass`. -/
instance instTopHomClass : TopHomClass (NearlatticeHom A B) A B :=
  { map_top := fun f ↦ f.map_top' }

/-- `NearlatticeHom` satisfies `SupTopHomClass`. -/
instance instSupTopHomClass : SupTopHomClass (NearlatticeHom A B) A B :=
  { toSupHomClass := inferInstance, toTopHomClass := inferInstance }

@[simp, grind =] lemma toFun_eq_coe (f : NearlatticeHom A B) : f.toFun = f := rfl

@[simp, grind =] lemma coe_toSupTopHom (f : NearlatticeHom A B) : ⇑f.toSupTopHom = f := rfl

@[simp, grind =] lemma coe_toSupHom (f : NearlatticeHom A B) : ⇑f.toSupHom = f := rfl

@[simp, grind =] lemma coe_toTopHom (f : NearlatticeHom A B) : ⇑f.toTopHom = f := rfl

@[simp, grind =] lemma coe_mk (f : SupTopHom A B) (hf) : ⇑(mk f hf) = f := rfl

/-- Every nearlattice homomorphism preserves existing binary greatest lower bounds. -/
theorem map_isGLB (f : NearlatticeHom A B) {x y m : A} (hm : IsGLB {x, y} m) :
    IsGLB {f x, f y} (f m) := f.map_isGLB' hm

/-- Out of a nearlattice `A`, every nearlattice homomorphism preserves the GLB of any finite
subset $S \subseteq A$ (including $S = \emptyset$, where $\inf \emptyset = \top$). -/
theorem map_isGLB_finite [IsNearlattice A] (f : NearlatticeHom A B) {S : Set A} {m : A}
    (hS : S.Finite) (hm : IsGLB S m) : IsGLB (f '' S) (f m) := by
  induction S, hS using Set.Finite.induction_on generalizing m with
  | empty => rw [Set.image_empty, hm.unique isGLB_empty, map_top]; exact isGLB_empty
  | @insert x s _ hs ih =>
    obtain ⟨m₀, hm₀⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow hs
      ⟨m, fun y hy ↦ hm.1 (Set.mem_insert_of_mem x hy)⟩
    rw [Set.image_insert_eq]
    exact isGLB_insert_of_isGLB (ih hm₀) (f.map_isGLB (isGLB_pair_of_isGLB_insert hm₀ hm))

/-- Every injective `NearlatticeHom` reflects and preserves the partial order. -/
theorem le_iff_le_of_injective {f : NearlatticeHom A B} (hf : Function.Injective f) {x y : A} :
    f x ≤ f y ↔ x ≤ y := by rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right]

variable (A) in
/-- Identity nearlattice homomorphism on `A`. -/
@[expose]
protected def id : NearlatticeHom A A :=
  { toSupTopHom := SupTopHom.id A, map_isGLB' := fun {_ _ _} hm ↦ hm }

@[simp, grind =] lemma id_apply (a : A) : NearlatticeHom.id A a = a := rfl

@[simp] lemma coe_id : ⇑(NearlatticeHom.id A) = _root_.id := rfl

/-- Composition of nearlattice homomorphisms. -/
@[expose]
def comp (g : NearlatticeHom B C) (f : NearlatticeHom A B) : NearlatticeHom A C :=
  { toSupTopHom := g.toSupTopHom.comp f.toSupTopHom
    map_isGLB' := fun {_ _ _} hm ↦ g.map_isGLB (f.map_isGLB hm) }

@[simp, grind =] lemma comp_apply (g : NearlatticeHom B C) (f : NearlatticeHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

@[simp] lemma coe_comp (g : NearlatticeHom B C) (f : NearlatticeHom A B) : ⇑(g.comp f) = g ∘ f :=
  rfl

@[simp] lemma comp_id (f : NearlatticeHom A B) : f.comp (NearlatticeHom.id A) = f := by ext; rfl

@[simp] lemma id_comp (f : NearlatticeHom A B) : (NearlatticeHom.id B).comp f = f := by ext; rfl

@[simp] lemma comp_assoc (h : NearlatticeHom C D) (g : NearlatticeHom B C)
    (f : NearlatticeHom A B) : (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl
end Basic

section Lattice
variable {A B : Type*} [Lattice A] [OrderTop A] [Lattice B] [OrderTop B]

/-- Any $\top$-preserving lattice homomorphism between lattices with $\top$ is a
`NearlatticeHom`. -/
@[expose]
def ofLatticeTopHom {F : Type*} [FunLike F A B] [LatticeHomClass F A B] [TopHomClass F A B]
    (f : F) : NearlatticeHom A B where
  toFun := f
  map_sup' := map_sup f
  map_top' := map_top f
  map_isGLB' {_ _ _} hm := by rw [hm.unique isGLB_pair, map_inf]; exact isGLB_pair

@[simp, grind =] lemma ofLatticeTopHom_apply {F : Type*} [FunLike F A B] [LatticeHomClass F A B]
    [TopHomClass F A B] (f : F) (a : A) : ofLatticeTopHom f a = f a := rfl

/-- Between lattices with $\top$, every `NearlatticeHom` preserves binary meets $\sqcap$. -/
@[simp, grind =] theorem map_inf (f : NearlatticeHom A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y :=
  (f.map_isGLB isGLB_pair).unique isGLB_pair

end Lattice
end NearlatticeHom

/-- An isomorphism of nearlattices, bundled as an order isomorphism `A ≃o B`. -/
@[ext]
structure NearlatticeEquiv (A B : Type*) [SemilatticeSup A] [OrderTop A]
    [SemilatticeSup B] [OrderTop B] extends A ≃o B

namespace NearlatticeEquiv
variable {A B C : Type*}
  [SemilatticeSup A] [OrderTop A] [SemilatticeSup B] [OrderTop B]
  [SemilatticeSup C] [OrderTop C]

/-- `EquivLike` instance for `NearlatticeEquiv`. -/
instance instEquivLike : EquivLike (NearlatticeEquiv A B) A B where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk o₁ => cases e₂ with | mk o₂ =>
    exact congrArg mk (DFunLike.coe_injective h₁)

/-- `OrderIsoClass` instance for `NearlatticeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (NearlatticeEquiv A B) A B :=
  { map_le_map_iff := fun e ↦ e.toRelIso.map_rel_iff }

/-- `SupTopHomClass` instance for `NearlatticeEquiv`. -/
instance instSupTopHomClass : SupTopHomClass (NearlatticeEquiv A B) A B where
  toSupHomClass := inferInstance
  toTopHomClass := inferInstance

@[simp, grind =] lemma coe_toOrderIso (e : NearlatticeEquiv A B) : ⇑e.toRelIso = e := rfl

variable (A) in
/-- Identity nearlattice isomorphism on `A`. -/
@[expose]
def refl : NearlatticeEquiv A A := { toEquiv := Equiv.refl A, map_rel_iff' := Iff.rfl }

@[simp, grind =] lemma refl_apply (a : A) : refl A a = a := rfl

/-- Inverse of a `NearlatticeEquiv`. -/
@[expose]
def symm (e : NearlatticeEquiv A B) : NearlatticeEquiv B A :=
  { toEquiv := e.toRelIso.symm.toEquiv, map_rel_iff' := e.toRelIso.symm.map_rel_iff' }

@[simp, grind =] lemma symm_apply_apply (e : NearlatticeEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

@[simp, grind =] lemma apply_symm_apply (e : NearlatticeEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

@[simp] lemma symm_symm (e : NearlatticeEquiv A B) : e.symm.symm = e := rfl

@[simp] lemma refl_symm : (refl A).symm = refl A := rfl

/-- Transitivity (composition) of `NearlatticeEquiv` isomorphisms. -/
@[expose]
def trans (e₁ : NearlatticeEquiv A B) (e₂ : NearlatticeEquiv B C) : NearlatticeEquiv A C :=
  { toEquiv := e₁.toRelIso.toEquiv.trans e₂.toRelIso.toEquiv
    map_rel_iff' := (e₁.toRelIso.trans e₂.toRelIso).map_rel_iff' }

@[simp, grind =] lemma trans_apply (e₁ : NearlatticeEquiv A B) (e₂ : NearlatticeEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

@[simp, grind =] lemma trans_symm_apply (e₁ : NearlatticeEquiv A B) (e₂ : NearlatticeEquiv B C)
    (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Every `NearlatticeEquiv` preserves and reflects `IsGLB` on arbitrary subsets. -/
theorem isGLB_image_iff (e : NearlatticeEquiv A B) {S : Set A} {m : A} :
    IsGLB (e '' S) (e m) ↔ IsGLB S m := by
  refine ⟨fun hm ↦ ⟨fun x hx ↦ (map_le_map_iff e).mp (hm.1 (Set.mem_image_of_mem e hx)),
    fun w hw ↦ (map_le_map_iff e).mp (hm.2 ?_)⟩, fun hm ↦ ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.mono e (hw hx)
  · rintro _ ⟨x, hx, rfl⟩; exact OrderHomClass.mono e (hm.1 hx)
  · have hsymm : e.symm b ∈ lowerBounds S := fun x hx ↦ by
      rw [← (map_le_map_iff e), apply_symm_apply]; exact hb (Set.mem_image_of_mem e hx)
    rw [← apply_symm_apply e b]; exact OrderHomClass.mono e (hm.2 hsymm)

/-- Binary `IsGLB` preservation and reflection under a `NearlatticeEquiv`. -/
@[simp, grind =] theorem map_isGLB_iff (e : NearlatticeEquiv A B) {x y m : A} :
    IsGLB {e x, e y} (e m) ↔ IsGLB {x, y} m := by rw [← Set.image_pair e x y, e.isGLB_image_iff]

/-- Forget the invertibility of a `NearlatticeEquiv`, viewing it as a `NearlatticeHom`. -/
@[expose]
def toNearlatticeHom (e : NearlatticeEquiv A B) : NearlatticeHom A B :=
  { toFun := e, map_sup' := map_sup e, map_top' := map_top e
    map_isGLB' := fun {_ _ _} hm ↦ e.map_isGLB_iff.mpr hm }

@[simp, grind =] lemma toNearlatticeHom_apply (e : NearlatticeEquiv A B) (a : A) :
    e.toNearlatticeHom a = e a := rfl

@[simp] lemma coe_toNearlatticeHom (e : NearlatticeEquiv A B) : ⇑e.toNearlatticeHom = e := rfl

/-- Any bijective `NearlatticeHom` upgrades to a `NearlatticeEquiv`. -/
@[expose]
noncomputable def ofBijective (f : NearlatticeHom A B) (hf : Function.Bijective f) :
    NearlatticeEquiv A B :=
  { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := f.le_iff_le_of_injective hf.1 }

@[simp, grind =] lemma ofBijective_apply (f : NearlatticeHom A B) (hf : Function.Bijective f)
    (a : A) : ofBijective f hf a = f a := rfl

@[simp, grind =] lemma ofBijective_symm_apply_apply (f : NearlatticeHom A B)
    (hf : Function.Bijective f) (a : A) : (ofBijective f hf).symm (f a) = a :=
  (ofBijective f hf).symm_apply_apply a

@[simp, grind =] lemma apply_ofBijective_symm_apply (f : NearlatticeHom A B)
    (hf : Function.Bijective f) (b : B) : f ((ofBijective f hf).symm b) = b :=
  (ofBijective f hf).apply_symm_apply b

@[simp] lemma toNearlatticeHom_ofBijective (f : NearlatticeHom A B) (hf : Function.Bijective f) :
    (ofBijective f hf).toNearlatticeHom = f := by ext; rfl
end NearlatticeEquiv

/-! ### `NearlatticeSubalgebra` -/

/-- A **nearlattice subalgebra** of `A` is a subset containing $\top$, closed under binary joins
$\sqcup$, and closed under all existing binary greatest lower bounds in `A`. -/
@[ext]
structure NearlatticeSubalgebra (A : Type*) [SemilatticeSup A] [OrderTop A] where
  /-- The underlying carrier set of the nearlattice subalgebra. -/
  carrier : Set A
  /-- A nearlattice subalgebra contains the greatest element $\top$. -/
  top_mem' : ⊤ ∈ carrier
  /-- A nearlattice subalgebra is closed under binary joins $\sqcup$. -/
  sup_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⊔ b ∈ carrier
  /-- A nearlattice subalgebra is closed under existing binary greatest lower bounds in `A`. -/
  isGLB_mem' : ∀ ⦃a b m : A⦄, a ∈ carrier → b ∈ carrier → IsGLB {a, b} m → m ∈ carrier

namespace NearlatticeSubalgebra
section Basic
variable {A B : Type*} [SemilatticeSup A] [OrderTop A] [SemilatticeSup B] [OrderTop B]

/-- `SetLike` instance for `NearlatticeSubalgebra`. -/
instance instSetLike : SetLike (NearlatticeSubalgebra A) A where
  coe K := K.carrier
  coe_injective K L h := by cases K; cases L; congr

/-- `PartialOrder` on `NearlatticeSubalgebra A` by set inclusion. -/
instance instPartialOrder : PartialOrder (NearlatticeSubalgebra A) :=
  PartialOrder.ofSetLike (NearlatticeSubalgebra A)

@[simp] lemma mem_carrier {K : NearlatticeSubalgebra A} {x : A} : x ∈ K.carrier ↔ x ∈ K := Iff.rfl

@[simp] lemma mem_mk (s : Set A) (ht hs hm) {x : A} : x ∈ mk s ht hs hm ↔ x ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk (s : Set A) (ht hs hm) : (mk s ht hs hm : Set A) = s := rfl

/-- Every nearlattice subalgebra contains $\top$. -/
@[simp] theorem top_mem (K : NearlatticeSubalgebra A) : (⊤ : A) ∈ K := K.top_mem'

/-- Closure of a nearlattice subalgebra under binary joins $\sqcup$. -/
theorem sup_mem {K : NearlatticeSubalgebra A} {a b : A} (ha : a ∈ K) (hb : b ∈ K) : a ⊔ b ∈ K :=
  K.sup_mem' ha hb

/-- Closure of a nearlattice subalgebra under existing ambient binary greatest lower bounds. -/
theorem isGLB_mem {K : NearlatticeSubalgebra A} {a b m : A} (ha : a ∈ K) (hb : b ∈ K)
    (hm : IsGLB {a, b} m) : m ∈ K := K.isGLB_mem' ha hb hm

/-- In a nearlattice `A`, every subalgebra `K` is closed under finite greatest lower bounds. -/
theorem isGLB_finite_mem [IsNearlattice A] {K : NearlatticeSubalgebra A} {S : Set A} {m : A}
    (hS : S.Finite) (hSK : S ⊆ K) (hm : IsGLB S m) : m ∈ K := by
  induction S, hS using Set.Finite.induction_on generalizing m with
  | empty => rw [hm.unique isGLB_empty]; exact K.top_mem
  | @insert x s _ hs ih =>
    obtain ⟨m₀, hm₀⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow hs
      ⟨m, fun y hy ↦ hm.1 (Set.mem_insert_of_mem x hy)⟩
    exact K.isGLB_mem (hSK (Set.mem_insert x s))
      (ih ((Set.subset_insert x s).trans hSK) hm₀) (isGLB_pair_of_isGLB_insert hm₀ hm)

/-- Induced `SemilatticeSup` structure on the subtype `K` of a `NearlatticeSubalgebra A`. -/
instance instSemilatticeSupCoe (K : NearlatticeSubalgebra A) : SemilatticeSup K :=
  Subtype.semilatticeSup fun _ _ hx hy ↦ K.sup_mem hx hy

/-- Induced `OrderTop` structure on the subtype `K` of a `NearlatticeSubalgebra A`. -/
instance instOrderTopCoe (K : NearlatticeSubalgebra A) : OrderTop K where
  top := ⟨⊤, K.top_mem⟩
  le_top _ := le_top

@[simp, norm_cast, grind =] theorem coe_sup {K : NearlatticeSubalgebra A} (x y : K) :
    ((x ⊔ y : K) : A) = (x : A) ⊔ (y : A) := rfl

@[simp, norm_cast] theorem coe_top (K : NearlatticeSubalgebra A) : ((⊤ : K) : A) = (⊤ : A) := rfl

@[simp] lemma mk_sup_mk {K : NearlatticeSubalgebra A} (a b : A) (ha : a ∈ K) (hb : b ∈ K) :
    (⟨a, ha⟩ ⊔ ⟨b, hb⟩ : K) = ⟨a ⊔ b, K.sup_mem ha hb⟩ := rfl

/-- Any ambient GLB of `(↑) '' T` lying in `K` is also the GLB of `T` inside `K`. -/
theorem isGLB_of_isGLB_coe {K : NearlatticeSubalgebra A} {T : Set K} {x : K}
    (hx : IsGLB (((↑) : K → A) '' T) (x : A)) : IsGLB T x :=
  ⟨fun t ht ↦ hx.1 (Set.mem_image_of_mem Subtype.val ht),
   fun _ hy ↦ hx.2 <| by rintro _ ⟨t, ht, rfl⟩; exact hy ht⟩

/-- Whenever `(↑) '' T` has an ambient GLB in `K`, any GLB of `T` inside `K` is the ambient GLB. -/
theorem isGLB_coe_of_exists_isGLB {K : NearlatticeSubalgebra A} {T : Set K} {x : K}
    (hm : ∃ m ∈ K, IsGLB (((↑) : K → A) '' T) m) (hx : IsGLB T x) :
    IsGLB (((↑) : K → A) '' T) (x : A) := by
  obtain ⟨m, hmK, hmGLB⟩ := hm
  have hmT : IsGLB T ⟨m, hmK⟩ := isGLB_of_isGLB_coe hmGLB
  exact congrArg Subtype.val (hx.unique hmT) ▸ hmGLB

/-- **Subalgebra `IsGLB` reflection and preservation**: whenever `(↑) '' T` admits an ambient GLB
in `K`, `x : K` is the GLB of `T` in `K` iff `(x : A)` is the GLB of `(↑) '' T` in `A`. -/
theorem isGLB_subtype_iff {K : NearlatticeSubalgebra A} {T : Set K} {x : K}
    (hm : ∃ m ∈ K, IsGLB (((↑) : K → A) '' T) m) :
    IsGLB T x ↔ IsGLB (((↑) : K → A) '' T) (x : A) :=
  ⟨isGLB_coe_of_exists_isGLB hm, isGLB_of_isGLB_coe⟩

/-- In a nearlattice `A`, binary GLBs in a subalgebra `K` unconditionally agree with `A`. -/
@[simp, grind =] theorem isGLB_pair_subtype_iff [IsNearlattice A] {K : NearlatticeSubalgebra A}
    {y z x : K} : IsGLB {y, z} x ↔ IsGLB {(y : A), (z : A)} (x : A) := by
  have himg : ({(y : A), (z : A)} : Set A) = ((↑) : K → A) '' {y, z} :=
    (Set.image_pair (Subtype.val : K → A) y z).symm
  refine ⟨fun hx ↦ ?_, fun hx ↦ isGLB_of_isGLB_coe (himg ▸ hx)⟩
  have hxy : x ≤ y := isGLB_pair_left hx
  have hxz : x ≤ z := isGLB_pair_right hx
  obtain ⟨m, hm⟩ := IsNearlattice.exists_isGLB_of_le
    (Subtype.coe_le_coe.mpr hxy) (Subtype.coe_le_coe.mpr hxz)
  rw [himg]; exact isGLB_coe_of_exists_isGLB ⟨m, K.isGLB_mem y.2 z.2 hm, himg ▸ hm⟩ hx

/-- In a nearlattice `A`, finite GLBs in a subalgebra `K` unconditionally agree with `A`. -/
theorem isGLB_finite_subtype_iff [IsNearlattice A] {K : NearlatticeSubalgebra A} {T : Set K}
    {x : K} (hT : T.Finite) : IsGLB T x ↔ IsGLB (((↑) : K → A) '' T) (x : A) := by
  refine ⟨fun hx ↦ ?_, isGLB_of_isGLB_coe⟩
  have hb : BddBelow (((↑) : K → A) '' T) := ⟨x.1, by rintro _ ⟨t, ht, rfl⟩; exact hx.1 ht⟩
  obtain ⟨m, hm⟩ := IsNearlattice.exists_isGLB_of_finite_bddBelow (hT.image Subtype.val) hb
  have hsub : (((↑) : K → A) '' T) ⊆ K := by rintro _ ⟨t, _, rfl⟩; exact t.2
  exact isGLB_coe_of_exists_isGLB ⟨m, K.isGLB_finite_mem (hT.image Subtype.val) hsub hm, hm⟩ hx

/-- Every nearlattice subalgebra of a nearlattice is itself a nearlattice. -/
instance instIsNearlatticeCoe [IsNearlattice A] (K : NearlatticeSubalgebra A) :
    IsNearlattice K where
  exists_isGLB_of_le {_ x y} hax hay := by
    obtain ⟨m, hm⟩ := IsNearlattice.exists_isGLB_of_le
      (Subtype.coe_le_coe.mpr hax) (Subtype.coe_le_coe.mpr hay)
    exact ⟨⟨m, K.isGLB_mem x.2 y.2 hm⟩, isGLB_pair_subtype_iff.mpr hm⟩

/-- Every nearlattice subalgebra of a distributive nearlattice is itself distributive. -/
instance instIsDistribNearlatticeCoe [IsDistribNearlattice A] (K : NearlatticeSubalgebra A) :
    IsDistribNearlattice K where
  sup_isGLB {_ _ _} hm z :=
    isGLB_pair_subtype_iff.mpr (IsDistribNearlattice.sup_isGLB (isGLB_pair_subtype_iff.mp hm) z.1)

/-- Canonical inclusion of a `NearlatticeSubalgebra` into an ambient nearlattice `A`. -/
@[expose]
def subtypeHom [IsNearlattice A] (K : NearlatticeSubalgebra A) : NearlatticeHom K A where
  toFun := Subtype.val
  map_sup' _ _ := rfl
  map_top' := rfl
  map_isGLB' {_ _ _} hm := isGLB_pair_subtype_iff.mp hm

@[simp, grind =] lemma subtypeHom_apply [IsNearlattice A] (K : NearlatticeSubalgebra A) (x : K) :
    K.subtypeHom x = (x : A) := rfl

@[simp, norm_cast] lemma coe_subtypeHom [IsNearlattice A] (K : NearlatticeSubalgebra A) :
    ⇑K.subtypeHom = (Subtype.val : K → A) := rfl

/-- The canonical inclusion homomorphism `K.subtypeHom` is injective. -/
theorem subtypeHom_injective [IsNearlattice A] (K : NearlatticeSubalgebra A) :
    Function.Injective K.subtypeHom := Subtype.coe_injective

/-- Preimage of a nearlattice subalgebra along a `NearlatticeHom`. -/
@[expose]
def comap (f : NearlatticeHom A B) (L : NearlatticeSubalgebra B) : NearlatticeSubalgebra A where
  carrier := f ⁻¹' L
  top_mem' := by simp [map_top]
  sup_mem' {a b} ha hb := by change f (a ⊔ b) ∈ L; rw [map_sup]; exact L.sup_mem ha hb
  isGLB_mem' {_ _ _} ha hb hm := L.isGLB_mem ha hb (f.map_isGLB hm)

@[simp] lemma mem_comap {f : NearlatticeHom A B} {L : NearlatticeSubalgebra B} {a : A} :
    a ∈ L.comap f ↔ f a ∈ L := Iff.rfl

@[simp, norm_cast] lemma coe_comap (f : NearlatticeHom A B) (L : NearlatticeSubalgebra B) :
    (L.comap f : Set A) = f ⁻¹' L := rfl

end Basic

/-! ### Complete lattice structure on `NearlatticeSubalgebra A` -/

section CompleteLattice
variable {A : Type*} [SemilatticeSup A] [OrderTop A]

/-- The greatest nearlattice subalgebra of `A`, with carrier `Set.univ`. -/
instance instTop : Top (NearlatticeSubalgebra A) where
  top := ⟨Set.univ, Set.mem_univ _, fun {_ _} _ _ ↦ Set.mem_univ _,
    fun {_ _ _} _ _ _ ↦ Set.mem_univ _⟩

/-- The least nearlattice subalgebra of `A`, with singleton carrier `{⊤}`. -/
instance instBot : Bot (NearlatticeSubalgebra A) where
  bot := ⟨{⊤}, rfl, by rintro a b rfl rfl; exact sup_idem ⊤,
    by rintro a b m rfl rfl hm; rw [Set.pair_eq_singleton] at hm; exact hm.unique isGLB_singleton⟩

/-- Binary intersection of nearlattice subalgebras. -/
instance instInf : Min (NearlatticeSubalgebra A) where
  min K L := ⟨K ∩ L, ⟨K.top_mem, L.top_mem⟩,
    fun {_ _} ha hb ↦ ⟨K.sup_mem ha.1 hb.1, L.sup_mem ha.2 hb.2⟩,
    fun {_ _ _} ha hb hm ↦ ⟨K.isGLB_mem ha.1 hb.1 hm, L.isGLB_mem ha.2 hb.2 hm⟩⟩

lemma mem_biInter_coe {S : Set (NearlatticeSubalgebra A)} {x : A} :
    x ∈ (⋂ K ∈ S, (K : Set A)) ↔ ∀ K ∈ S, x ∈ K := by rw [Set.mem_iInter₂]; rfl

/-- Arbitrary intersection of nearlattice subalgebras. -/
instance instInfSet : InfSet (NearlatticeSubalgebra A) where
  sInf S := ⟨⋂ K ∈ S, (K : Set A), mem_biInter_coe.mpr fun K _ ↦ K.top_mem,
    fun {_ _} ha hb ↦ mem_biInter_coe.mpr fun K hK ↦
      K.sup_mem (mem_biInter_coe.mp ha K hK) (mem_biInter_coe.mp hb K hK),
    fun {_ _ _} ha hb hm ↦ mem_biInter_coe.mpr fun K hK ↦
      K.isGLB_mem (mem_biInter_coe.mp ha K hK) (mem_biInter_coe.mp hb K hK) hm⟩

/-- `NearlatticeSubalgebra A` is inhabited by the singleton subalgebra `⊥ = {⊤}`. -/
instance instInhabited : Inhabited (NearlatticeSubalgebra A) := ⟨⊥⟩

@[simp, norm_cast, grind =] lemma coe_set_top :
    ((⊤ : NearlatticeSubalgebra A) : Set A) = Set.univ := rfl

@[simp, norm_cast, grind =] lemma coe_set_bot :
    ((⊥ : NearlatticeSubalgebra A) : Set A) = {⊤} := rfl

@[simp, norm_cast, grind =] lemma coe_set_inf (K L : NearlatticeSubalgebra A) :
    ((K ⊓ L : NearlatticeSubalgebra A) : Set A) = (K : Set A) ∩ L := rfl

@[simp, norm_cast, grind =] lemma coe_set_sInf (S : Set (NearlatticeSubalgebra A)) :
    ((sInf S : NearlatticeSubalgebra A) : Set A) = ⋂ K ∈ S, (K : Set A) := rfl

@[simp] lemma mem_top (x : A) : x ∈ (⊤ : NearlatticeSubalgebra A) := Set.mem_univ x

@[simp, grind =] lemma mem_bot {x : A} : x ∈ (⊥ : NearlatticeSubalgebra A) ↔ x = ⊤ := Iff.rfl

@[simp, grind =] lemma mem_inf {K L : NearlatticeSubalgebra A} {x : A} :
    x ∈ K ⊓ L ↔ x ∈ K ∧ x ∈ L := Iff.rfl

@[simp, grind =] lemma mem_sInf {S : Set (NearlatticeSubalgebra A)} {x : A} :
    x ∈ sInf S ↔ ∀ K ∈ S, x ∈ K := mem_biInter_coe

/-- Nearlattice subalgebras of `A` form a complete lattice with `⊤ = Set.univ`, `⊥ = {⊤}`, and
meets given by set-theoretic intersection. -/
instance instCompleteLattice : CompleteLattice (NearlatticeSubalgebra A) where
  bot := ⊥
  bot_le K _ hx := mem_bot.mp hx ▸ K.top_mem
  top := ⊤
  le_top _ x _ := mem_top x
  inf := (· ⊓ ·)
  le_inf _ _ _ hK hL _ hx := ⟨hK hx, hL hx⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (NearlatticeSubalgebra A) fun _ ↦
    ⟨fun _ hK _ hx ↦ mem_sInf.mp hx _ hK, fun _ hL _ hx ↦ mem_sInf.mpr fun _ hK ↦ hL hK hx⟩

end CompleteLattice
end NearlatticeSubalgebra

/-! ### Concrete domain separation witnesses -/

/-- The three-element **coatom fan**, having greatest element `top` and two incomparable minimal
coatoms `left` and `right`: a nontrivial finite semi-Boolean algebra with no least element. -/
inductive CoatomFan : Type
  /-- First minimal coatom. -/ | left : CoatomFan
  /-- Second minimal coatom. -/ | right : CoatomFan
  /-- Greatest element. -/ | top : CoatomFan
  deriving DecidableEq, Repr

namespace CoatomFan

/-- `CoatomFan` is nontrivial (`left ≠ right`). -/
instance instNontrivial : Nontrivial CoatomFan := ⟨⟨left, right, by decide⟩⟩

/-- `SemilatticeSup` structure on `CoatomFan` with `left` and `right` incomparable below `top`. -/
instance instSemilatticeSup : SemilatticeSup CoatomFan where
  le x y := x = y ∨ y = top
  le_refl _ := Or.inl rfl
  le_trans := by rintro (_ | _ | _) (_ | _ | _) (_ | _ | _) (_ | _) (_ | _) <;> simp_all
  le_antisymm := by rintro (_ | _ | _) (_ | _ | _) (_ | _) (_ | _) <;> simp_all
  sup x y := if x = y then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hx hy := by cases x <;> cases y <;> cases z <;> simp_all

/-- Decidable partial order relation on `CoatomFan`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : CoatomFan → CoatomFan → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ y = top))

/-- `OrderTop` structure on `CoatomFan` with greatest element `top`. -/
instance instOrderTop : OrderTop CoatomFan := { top := top, le_top := fun _ ↦ Or.inr rfl }

private def fanImp (x y : CoatomFan) : CoatomFan := if x = y ∨ y = top then top else y

@[instance_reducible]
private def fanImplicationAlgebra : ImplicationAlgebra CoatomFan where
  imp := fanImp
  imp_contraction x y := by cases x <;> cases y <;> rfl
  imp_quasi_comm x y := by cases x <;> cases y <;> rfl
  imp_exchange x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- `CoatomFan` satisfies `IsSemiBoolean` (and hence `IsDistribNearlattice` and `IsNearlattice`). -/
instance instIsSemiBoolean : IsSemiBoolean CoatomFan := by
  refine isSemiBoolean_iff_exists_semiBooleanAlgebra.mpr
    ⟨@ImplicationAlgebra.toSemiBooleanAlgebra _ fanImplicationAlgebra ⟨top⟩, fun x y ↦ ?_⟩
  rw [@ImplicationAlgebra.toSemiBooleanAlgebra_le_iff _ fanImplicationAlgebra ⟨top⟩,
    @ImplicationAlgebra.impLe_iff _ fanImplicationAlgebra]
  change fanImp x y = fanImp y y ↔ x ≤ y; cases x <;> cases y <;> decide

/-- `CoatomFan` possesses no least element (`¬ ∃ b, ∀ x, b ≤ x`). -/
theorem not_exists_le_forall : ¬ ∃ b : CoatomFan, ∀ x : CoatomFan, b ≤ x := by
  rintro ⟨b, hb⟩; have hl := hb left; have hr := hb right
  cases b <;> first | exact absurd hl (by decide) | exact absurd hr (by decide)

end CoatomFan

/-- The three-element chain `Fin 3` is a distributive nearlattice. -/
theorem isDistribNearlattice_fin_three : IsDistribNearlattice (Fin 3) := inferInstance

/-- `Fin 3` does not satisfy `IsSemiBoolean`, separating `IsDistribNearlattice` from
`IsSemiBoolean`. -/
theorem not_isSemiBoolean_fin_three : ¬ IsSemiBoolean (Fin 3) := by
  rw [isSemiBoolean_iff_exists_semiBooleanAlgebra]
  exact SemiBooleanAlgebra.exists_nontrivial_not_semiBooleanAlgebra.2

/-- The five-element modular non-distributive diamond lattice $M_3$. -/
inductive DiamondLattice : Type
  /-- Least element of $M_3$. -/ | bot : DiamondLattice
  /-- First middle atom of $M_3$. -/ | a : DiamondLattice
  /-- Second middle atom of $M_3$. -/ | b : DiamondLattice
  /-- Third middle atom of $M_3$. -/ | c : DiamondLattice
  /-- Greatest element of $M_3$. -/ | top : DiamondLattice
  deriving DecidableEq, Repr

namespace DiamondLattice

/-- `DiamondLattice` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial DiamondLattice := ⟨⟨bot, top, by decide⟩⟩

/-- Lattice structure on $M_3$, where distinct middle atoms join to `top` and meet to `bot`. -/
instance instLattice : Lattice DiamondLattice where
  le x y := x = bot ∨ y = top ∨ x = y
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans := by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) _ _ <;> simp_all
  le_antisymm := by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) _ _ <;> simp_all
  sup x y := if x = bot then y else if y = bot then x else if x = y then x else top
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z hx hy := by
    cases x <;> cases y <;> cases z <;>
      first | decide | exact absurd hx (by decide) | exact absurd hy (by decide)
  inf x y := if x = top then y else if y = top then x else if x = y then x else bot
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z hx hy := by
    cases x <;> cases y <;> cases z <;>
      first | decide | exact absurd hx (by decide) | exact absurd hy (by decide)

/-- `BoundedOrder` (and hence `OrderTop`) structure on $M_3$. -/
instance instBoundedOrder : BoundedOrder DiamondLattice :=
  { top := top, le_top := fun _ ↦ Or.inr (Or.inl rfl), bot := bot, bot_le := fun _ ↦ Or.inl rfl }

/-- $M_3$ is a nearlattice (via its `Lattice` and `OrderTop` instances). -/
theorem isNearlattice : IsNearlattice DiamondLattice := inferInstance

/-- $M_3$ is **not** a distributive nearlattice, separating `IsNearlattice` from
`IsDistribNearlattice`. -/
theorem not_isDistribNearlattice : ¬ IsDistribNearlattice DiamondLattice := by
  intro h
  have hsup := @IsDistribNearlattice.sup_isGLB _ _ _ h b c bot isGLB_pair a
  have hab : a ⊔ b = top := rfl; have hac : a ⊔ c = top := rfl; have habot : a ⊔ bot = a := rfl
  rw [hab, hac, habot, Set.pair_eq_singleton] at hsup
  exact absurd (hsup.unique isGLB_singleton) (by decide)

end DiamondLattice

end PaperLib
