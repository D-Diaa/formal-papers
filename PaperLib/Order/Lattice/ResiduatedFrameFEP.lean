module

public import PaperLib.Order.Lattice.ResiduatedHyperframe
public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.Order.WellQuasiOrder.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Proof-only: expose opaque frame and hyperframe definitions for membership and isomorphism API.
import all PaperLib.Order.Lattice.ResiduatedHyperframe
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Init

/-!
# Pointed Residuated Hyperframes, Partial-Subalgebra Embeddings, and WQO Finiteness

This module develops pointed residuated hyperframes, partial-subalgebra frame embeddings, and
well-quasi-order (WQO) finiteness criteria for Galois algebras of residuated frames under
standard Lean axioms:

1. **Frame and hyperframe membership API**: explicit `@[simp]` membership and relation
   characterizations for `Frame.setMul`, `Frame.setLdiv`, `Frame.setRdiv`, `Frame.rightPolar`,
   `Frame.leftPolar`, `Frame.closure`, `Frame.ofSubset`, `Frame.GaloisAlgebra`,
   `PointedFrame`, `Hyperframe.toFrame`, and `Hyperframe.ofFrame`.
2. **Pointed residuated hyperframes**: `ResiduatedLattice.PointedHyperframe`, associated pointed
   frame `PointedHyperframe.toPointedFrame`, disjunctive lift `PointedHyperframe.ofPointedFrame`,
   and the pointed residuated-lattice isomorphism
   `PointedHyperframe.pointedGaloisIsoOfPointedFrame`.
3. **Partial-subalgebra frames and embeddings**: `PointedFrame.ofSubset` and the injective
   partial-subalgebra embedding `Frame.ofSubsetEmbed` preserving `1`, `*`, `⊓`, `⊔`, `ldiv`,
   `rdiv`, and `zeroPt` wherever defined in the subset `B`.
4. **Abstract WQO finiteness criteria**: `Frame.finite_galoisAlgebra_of_wqo_upward` and
   `Frame.finite_galoisAlgebra_of_wqo_downward` showing that a frame whose basic closed sets
   satisfy an upward or downward WQO monotonicity condition has a finite Galois algebra.
5. **Integral Higman finiteness**: `Frame.finite_galoisAlgebra_ofSubset_of_isIntegral`
   (Galatos--Jipsen), proving finiteness of `(Frame.ofSubset A B).GaloisAlgebra` for finite `B`
   in any integral residuated lattice, together with concrete witnesses.

## Main declarations

* `ResiduatedLattice.PointedHyperframe`, `ResiduatedLattice.PointedHyperframe.toPointedFrame`,
  `ResiduatedLattice.PointedHyperframe.GaloisAlgebra`,
  `ResiduatedLattice.PointedHyperframe.ofPointedFrame`,
  `ResiduatedLattice.PointedHyperframe.pointedGaloisIsoOfPointedFrame`.
* `ResiduatedLattice.PointedFrame.ofSubset`, `ResiduatedLattice.Frame.ofSubsetEmbed`,
  `ResiduatedLattice.Frame.ofSubsetEmbed_injective`,
  `ResiduatedLattice.Frame.ofSubsetEmbed_one`, `ResiduatedLattice.Frame.ofSubsetEmbed_mul`,
  `ResiduatedLattice.Frame.ofSubsetEmbed_inf`, `ResiduatedLattice.Frame.ofSubsetEmbed_sup`,
  `ResiduatedLattice.Frame.ofSubsetEmbed_ldiv`, `ResiduatedLattice.Frame.ofSubsetEmbed_rdiv`,
  `ResiduatedLattice.PointedFrame.ofSubsetEmbed_zeroPt`.
* `ResiduatedLattice.Frame.finite_galoisAlgebra_of_wqo_upward`,
  `ResiduatedLattice.Frame.finite_galoisAlgebra_of_wqo_downward`,
  `ResiduatedLattice.Frame.finite_galoisAlgebra_ofSubset_of_isIntegral`,
  `ResiduatedLattice.finite_galoisAlgebra_ofSubset_nonposIntRL`,
  `ResiduatedLattice.infinite_galoisAlgebra_ofSubset_intRL`.
-/

public section

namespace ResiduatedLattice

open Order

/-! ### Section 1: Membership API for Residuated Frames and Hyperframes -/

section FrameAPI

variable {W W' : Type*} [Monoid W]

/-- Membership characterization for pointwise subset multiplication `Frame.setMul`. -/
@[simp]
theorem Frame.mem_setMul_iff {X Y : Set W} {w : W} :
    w ∈ Frame.setMul X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = w := Iff.rfl

/-- Membership characterization for left subset division `Frame.setLdiv`. -/
@[simp]
theorem Frame.mem_setLdiv_iff {X Z : Set W} {y : W} :
    y ∈ Frame.setLdiv X Z ↔ ∀ x ∈ X, x * y ∈ Z := Iff.rfl

/-- Membership characterization for right subset division `Frame.setRdiv`. -/
@[simp]
theorem Frame.mem_setRdiv_iff {Z Y : Set W} {x : W} :
    x ∈ Frame.setRdiv Z Y ↔ ∀ y ∈ Y, x * y ∈ Z := Iff.rfl

/-- Membership characterization for the right polarity `Frame.rightPolar`. -/
@[simp]
theorem Frame.mem_rightPolar_iff (F : Frame W W') {X : Set W} {z : W'} :
    z ∈ F.rightPolar X ↔ ∀ x ∈ X, F.rel x z := Iff.rfl

/-- Membership characterization for the left polarity `Frame.leftPolar`. -/
@[simp]
theorem Frame.mem_leftPolar_iff (F : Frame W W') {Y : Set W'} {x : W} :
    x ∈ F.leftPolar Y ↔ ∀ z ∈ Y, F.rel x z := Iff.rfl

/-- Membership characterization for the Galois closure `Frame.closure`. -/
@[simp]
theorem Frame.mem_closure_iff (F : Frame W W') {X : Set W} {x : W} :
    x ∈ F.closure X ↔ ∀ z ∈ F.rightPolar X, F.rel x z := Iff.rfl

/-- Relation characterization for the partial-subalgebra frame `Frame.ofSubset`. -/
@[simp]
theorem Frame.ofSubset_rel_iff {A : Type*} [ResiduatedLattice A] (B : Set A)
    (x : Submonoid.closure B) (z : Submonoid.closure B × B × Submonoid.closure B) :
    (Frame.ofSubset A B).rel x z ↔ (z.1 : A) * (x : A) * (z.2.2 : A) ≤ (z.2.1 : A) := Iff.rfl

/-- Membership in the unit element `1` of a frame Galois algebra. -/
@[simp]
theorem Frame.GaloisAlgebra.mem_one_iff {F : Frame W W'} {w : W} :
    w ∈ (1 : F.GaloisAlgebra) ↔ w ∈ F.closure {1} := Iff.rfl

/-- Membership in the meet `X ⊓ Y` of a frame Galois algebra. -/
@[simp]
theorem Frame.GaloisAlgebra.mem_inf_iff {F : Frame W W'} {X Y : F.GaloisAlgebra} {w : W} :
    w ∈ X ⊓ Y ↔ w ∈ X ∧ w ∈ Y := Iff.rfl

/-- Membership in the join `X ⊔ Y` of a frame Galois algebra. -/
@[simp]
theorem Frame.GaloisAlgebra.mem_sup_iff {F : Frame W W'} {X Y : F.GaloisAlgebra} {w : W} :
    w ∈ X ⊔ Y ↔ w ∈ F.closure ((X : Set W) ∪ (Y : Set W)) := Iff.rfl

/-- Membership in the left residual `ldiv X Z` of a frame Galois algebra. -/
@[simp]
theorem Frame.GaloisAlgebra.mem_ldiv_iff {F : Frame W W'} {X Z : F.GaloisAlgebra} {w : W} :
    w ∈ ldiv X Z ↔ ∀ x ∈ X, x * w ∈ Z := Iff.rfl

/-- Membership in the right residual `rdiv Z Y` of a frame Galois algebra. -/
@[simp]
theorem Frame.GaloisAlgebra.mem_rdiv_iff {F : Frame W W'} {Z Y : F.GaloisAlgebra} {w : W} :
    w ∈ rdiv Z Y ↔ ∀ y ∈ Y, w * y ∈ Z := Iff.rfl

/-- Membership in the distinguished constant `zeroPt` of a pointed frame Galois algebra. -/
@[simp]
theorem PointedFrame.mem_zeroPt_iff (PF : PointedFrame W W') {w : W} :
    w ∈ (PaperLib.PointedResiduatedLattice.zeroPt : PF.toFrame.GaloisAlgebra) ↔
      PF.toFrame.rel w PF.zeroElem := by
  change (∀ z ∈ ({PF.zeroElem} : Set W'), PF.toFrame.rel w z) ↔ _
  simp

/-- Nuclear relation characterization for the frame `Hyperframe.toFrame H`. -/
@[simp]
theorem Hyperframe.toFrame_rel_iff (H : Hyperframe W W')
    (p : FreeMonoid (W × W') × W) (q : FreeMonoid (W × W') × W') :
    H.toFrame.rel p q ↔ H.holds (p.1.toList ++ q.1.toList ++ [(p.2, q.2)]) := Iff.rfl

/-- Validity characterization for the disjunctive hyperframe `Hyperframe.ofFrame F`. -/
@[simp]
theorem Hyperframe.ofFrame_holds_iff (F : Frame W W') (h : List (W × W')) :
    (Hyperframe.ofFrame F).holds h ↔ ∃ p ∈ h, F.rel p.1 p.2 := Iff.rfl

end FrameAPI

/-! ### Section 2: Pointed Residuated Hyperframes and Pointed Galois Isomorphism -/

section PointedHyperframes

/-- A pointed residuated hyperframe expands a `Hyperframe` with a distinguished dual element
`zeroElem : W'` interpreting the constant `0`. -/
structure PointedHyperframe (W W' : Type*) [Monoid W] extends Hyperframe W W' where
  /-- Distinguished dual element generating `zeroPt` in the Galois algebra. -/
  zeroElem : W'

namespace PointedHyperframe

variable {W W' : Type*} [Monoid W]

/-- The pointed residuated frame $r(\mathbf{H})$ associated to a pointed hyperframe. -/
@[expose]
def toPointedFrame (PH : PointedHyperframe W W') :
    PointedFrame (FreeMonoid (W × W') × W) (FreeMonoid (W × W') × W') where
  toFrame := PH.toHyperframe.toFrame
  zeroElem := (1, PH.zeroElem)

/-- Definitional projection of `PointedHyperframe.toPointedFrame` onto its underlying frame. -/
@[simp]
theorem toPointedFrame_toFrame (PH : PointedHyperframe W W') :
    PH.toPointedFrame.toFrame = PH.toHyperframe.toFrame := rfl

/-- Definitional value of the distinguished constant of `PointedHyperframe.toPointedFrame`. -/
@[simp]
theorem toPointedFrame_zeroElem (PH : PointedHyperframe W W') :
    PH.toPointedFrame.zeroElem = (1, PH.zeroElem) := rfl

/-- The Galois algebra $\mathbf{H}^+ = (r(\mathbf{H}))^+$ of a pointed residuated hyperframe,
inheriting `PointedResiduatedLattice` from `PointedFrame.instPointedResiduatedLatticeGalois`. -/
abbrev GaloisAlgebra (PH : PointedHyperframe W W') : Type _ :=
  PH.toPointedFrame.toFrame.GaloisAlgebra

/-- Disjunctive pointed hyperframe induced by a pointed residuated frame `PF`. -/
@[expose]
def ofPointedFrame (PF : PointedFrame W W') : PointedHyperframe W W' where
  toHyperframe := Hyperframe.ofFrame PF.toFrame
  zeroElem := PF.zeroElem

/-- Definitional underlying hyperframe of `PointedHyperframe.ofPointedFrame`. -/
@[simp]
theorem ofPointedFrame_toHyperframe (PF : PointedFrame W W') :
    (ofPointedFrame PF).toHyperframe = Hyperframe.ofFrame PF.toFrame := rfl

/-- Definitional distinguished constant of `PointedHyperframe.ofPointedFrame`. -/
@[simp]
theorem ofPointedFrame_zeroElem (PF : PointedFrame W W') :
    (ofPointedFrame PF).zeroElem = PF.zeroElem := rfl

/-- Canonical pointed residuated-lattice isomorphism between the Galois algebra of a pointed
frame `PF` and the Galois algebra of its disjunctive pointed hyperframe `ofPointedFrame PF`. -/
def pointedGaloisIsoOfPointedFrame (PF : PointedFrame W W') :
    PointedResiduatedLattice.Iso PF.toFrame.GaloisAlgebra (ofPointedFrame PF).GaloisAlgebra :=
  { toIso := Hyperframe.galoisIsoOfFrame PF.toFrame
    map_zeroPt' := by
      apply SetLike.ext
      rintro ⟨hc, a⟩
      change ((Hyperframe.ofFrame PF.toFrame).holds hc.toList ∨
        a ∈ PF.toFrame.leftPolar {PF.zeroElem}) ↔
        (hc, a) ∈ (PaperLib.PointedResiduatedLattice.zeroPt : (ofPointedFrame PF).GaloisAlgebra)
      rw [PointedFrame.mem_zeroPt_iff, toPointedFrame_toFrame, toPointedFrame_zeroElem,
        ofPointedFrame_toHyperframe, ofPointedFrame_zeroElem, Hyperframe.toFrame_rel_iff,
        FreeMonoid.toList_one, List.append_nil, Hyperframe.ofFrame_holds_iff,
        Hyperframe.ofFrame_holds_iff, Frame.mem_leftPolar_iff]
      simp only [List.mem_append, List.mem_singleton, Set.mem_singleton_iff, forall_eq]
      constructor
      · rintro (⟨p, hp, hrel⟩ | ha)
        · exact ⟨p, Or.inl hp, hrel⟩
        · exact ⟨(a, PF.zeroElem), Or.inr rfl, ha⟩
      · rintro ⟨p, hp | rfl, hrel⟩
        · exact Or.inl ⟨p, hp, hrel⟩
        · exact Or.inr hrel }

/-- Membership characterization for the forward map of `pointedGaloisIsoOfPointedFrame`. -/
theorem mem_pointedGaloisIsoOfPointedFrame_iff (PF : PointedFrame W W')
    (X : PF.toFrame.GaloisAlgebra) (p : FreeMonoid (W × W') × W) :
    p ∈ (pointedGaloisIsoOfPointedFrame PF).toFun X ↔
      (Hyperframe.ofFrame PF.toFrame).holds p.1.toList ∨ p.2 ∈ X := Iff.rfl

/-- Membership characterization for the inverse map of `pointedGaloisIsoOfPointedFrame`. -/
theorem mem_pointedGaloisIsoOfPointedFrame_symm_iff (PF : PointedFrame W W')
    (S : (ofPointedFrame PF).GaloisAlgebra) (a : W) :
    a ∈ (pointedGaloisIsoOfPointedFrame PF).invFun S ↔
      ((1 : FreeMonoid (W × W')), a) ∈ S := Iff.rfl

end PointedHyperframe

end PointedHyperframes

/-! ### Section 3: `PointedFrame.ofSubset` and Partial-Subalgebra Embedding -/

section SubsetFrame

/-- Pointed partial-subalgebra frame $\mathbf{W}_{\mathbf{A}, B}$ associated to a subset
`B : Set A` containing `zeroPt`. -/
@[expose]
def PointedFrame.ofSubset (A : Type*) [PaperLib.PointedResiduatedLattice A] (B : Set A)
    (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) :
    PointedFrame (Submonoid.closure B) (Submonoid.closure B × B × Submonoid.closure B) where
  toFrame := Frame.ofSubset A B
  zeroElem := (1, ⟨PaperLib.PointedResiduatedLattice.zeroPt, h0⟩, 1)

/-- Underlying residuated frame of `PointedFrame.ofSubset`. -/
@[simp]
theorem PointedFrame.ofSubset_toFrame (A : Type*) [PaperLib.PointedResiduatedLattice A]
    (B : Set A) (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) :
    (PointedFrame.ofSubset A B h0).toFrame = Frame.ofSubset A B := rfl

/-- Distinguished dual element of `PointedFrame.ofSubset`. -/
@[simp]
theorem PointedFrame.ofSubset_zeroElem (A : Type*) [PaperLib.PointedResiduatedLattice A]
    (B : Set A) (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) :
    (PointedFrame.ofSubset A B h0).zeroElem =
      (1, ⟨PaperLib.PointedResiduatedLattice.zeroPt, h0⟩, 1) := rfl

/-- Canonical embedding $b \mapsto \{w \in \langle B \rangle \mid w \le b\}$ of the partial
subalgebra `B` into the Galois algebra `(Frame.ofSubset A B).GaloisAlgebra`. -/
def Frame.ofSubsetEmbed {A : Type*} [ResiduatedLattice A] (B : Set A) (b : B) :
    (Frame.ofSubset A B).GaloisAlgebra :=
  ⟨(Frame.ofSubset A B).leftPolar {((1 : Submonoid.closure B), b, (1 : Submonoid.closure B))},
    (Frame.ofSubset A B).closure_leftPolar _⟩

/-- Membership characterization of `Frame.ofSubsetEmbed B b`. -/
@[simp]
theorem Frame.mem_ofSubsetEmbed_iff {A : Type*} [ResiduatedLattice A] {B : Set A}
    {w : Submonoid.closure B} {b : B} :
    w ∈ Frame.ofSubsetEmbed B b ↔ (w : A) ≤ (b : A) := by
  change (∀ z ∈ ({((1 : Submonoid.closure B), b, (1 : Submonoid.closure B))} : Set _),
    (Frame.ofSubset A B).rel w z) ↔ _
  simp only [Set.mem_singleton_iff, forall_eq, Frame.ofSubset_rel_iff,
    OneMemClass.coe_one, one_mul, mul_one]

/-- Order-embedding characterization of `Frame.ofSubsetEmbed`. -/
@[simp]
theorem Frame.ofSubsetEmbed_le_iff {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B} :
    Frame.ofSubsetEmbed B x ≤ Frame.ofSubsetEmbed B y ↔ (x : A) ≤ (y : A) := by
  rw [Frame.GaloisAlgebra.le_iff]
  constructor
  · intro h
    have hx : (⟨x.1, Submonoid.subset_closure x.2⟩ : Submonoid.closure B) ∈
        Frame.ofSubsetEmbed B x := Frame.mem_ofSubsetEmbed_iff.mpr le_rfl
    exact Frame.mem_ofSubsetEmbed_iff.mp (h hx)
  · intro h w hw
    exact Frame.mem_ofSubsetEmbed_iff.mpr ((Frame.mem_ofSubsetEmbed_iff.mp hw).trans h)

/-- `Frame.ofSubsetEmbed B` is injective. -/
theorem Frame.ofSubsetEmbed_injective {A : Type*} [ResiduatedLattice A] (B : Set A) :
    Function.Injective (Frame.ofSubsetEmbed B) := by
  intro x y h
  exact Subtype.ext (le_antisymm (Frame.ofSubsetEmbed_le_iff.mp h.le)
    (Frame.ofSubsetEmbed_le_iff.mp h.ge))

/-- `Frame.ofSubsetEmbed B` preserves `1` whenever `1 ∈ B`. -/
theorem Frame.ofSubsetEmbed_one {A : Type*} [ResiduatedLattice A] {B : Set A}
    (h1 : (1 : A) ∈ B) : Frame.ofSubsetEmbed B ⟨1, h1⟩ = 1 := by
  apply SetLike.ext
  intro w
  rw [Frame.mem_ofSubsetEmbed_iff, Frame.GaloisAlgebra.mem_one_iff, Frame.mem_closure_iff]
  constructor
  · intro hw z hz
    have h1z := hz 1 rfl
    rw [Frame.ofSubset_rel_iff] at h1z ⊢
    exact (mul_le_mul (mul_le_mul_left hw _) le_rfl).trans h1z
  · intro h
    have hrel : (Frame.ofSubset A B).rel w (1, ⟨1, h1⟩, 1) := by
      apply h
      intro u hu
      subst hu
      rw [Frame.ofSubset_rel_iff]
      simp
    rw [Frame.ofSubset_rel_iff] at hrel
    simpa using hrel

/-- `Frame.ofSubsetEmbed B` preserves multiplication wherever `x * y ∈ B`. -/
theorem Frame.ofSubsetEmbed_mul {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B}
    (h : (x : A) * y ∈ B) :
    Frame.ofSubsetEmbed B ⟨(x : A) * y, h⟩ =
      Frame.ofSubsetEmbed B x * Frame.ofSubsetEmbed B y := by
  apply le_antisymm
  · rw [Frame.GaloisAlgebra.le_iff]
    intro w hw
    have hle : (w : A) ≤ (x : A) * (y : A) := Frame.mem_ofSubsetEmbed_iff.mp hw
    change w ∈ (Frame.ofSubset A B).closure
      (Frame.setMul (Frame.ofSubsetEmbed B x) (Frame.ofSubsetEmbed B y))
    rw [Frame.mem_closure_iff]
    intro z hz
    let x' : Submonoid.closure B := ⟨x.1, Submonoid.subset_closure x.2⟩
    let y' : Submonoid.closure B := ⟨y.1, Submonoid.subset_closure y.2⟩
    have hxy : x' * y' ∈ Frame.setMul (Frame.ofSubsetEmbed B x) (Frame.ofSubsetEmbed B y) :=
      ⟨x', Frame.mem_ofSubsetEmbed_iff.mpr le_rfl,
        y', Frame.mem_ofSubsetEmbed_iff.mpr le_rfl, rfl⟩
    have hrel := hz (x' * y') hxy
    rw [Frame.ofSubset_rel_iff] at hrel ⊢
    exact (mul_le_mul (mul_le_mul_left hle _) le_rfl).trans hrel
  · rw [Frame.GaloisAlgebra.le_iff, Frame.GaloisAlgebra.coe_mul]
    have hcl : (Frame.ofSubset A B).closure (Frame.ofSubsetEmbed B ⟨(x : A) * y, h⟩ : Set _) =
        (Frame.ofSubsetEmbed B ⟨(x : A) * y, h⟩ : Set _) :=
      (Frame.ofSubsetEmbed B ⟨(x : A) * y, h⟩).closure_eq
    rw [← hcl]
    refine (Frame.ofSubset A B).closure_mono ?_
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact Frame.mem_ofSubsetEmbed_iff.mpr
      (mul_le_mul (Frame.mem_ofSubsetEmbed_iff.mp hu) (Frame.mem_ofSubsetEmbed_iff.mp hv))

/-- `Frame.ofSubsetEmbed B` preserves binary meets wherever `x ⊓ y ∈ B`. -/
theorem Frame.ofSubsetEmbed_inf {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B}
    (h : (x : A) ⊓ y ∈ B) :
    Frame.ofSubsetEmbed B ⟨(x : A) ⊓ y, h⟩ =
      Frame.ofSubsetEmbed B x ⊓ Frame.ofSubsetEmbed B y := by
  apply SetLike.ext
  intro w
  simp [le_inf_iff]

/-- `Frame.ofSubsetEmbed B` preserves binary joins wherever `x ⊔ y ∈ B`. -/
theorem Frame.ofSubsetEmbed_sup {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B}
    (h : (x : A) ⊔ y ∈ B) :
    Frame.ofSubsetEmbed B ⟨(x : A) ⊔ y, h⟩ =
      Frame.ofSubsetEmbed B x ⊔ Frame.ofSubsetEmbed B y := by
  apply le_antisymm
  · rw [Frame.GaloisAlgebra.le_iff]
    intro w hw
    have hle : (w : A) ≤ (x : A) ⊔ (y : A) := Frame.mem_ofSubsetEmbed_iff.mp hw
    change w ∈ Frame.ofSubsetEmbed B x ⊔ Frame.ofSubsetEmbed B y
    rw [Frame.GaloisAlgebra.mem_sup_iff, Frame.mem_closure_iff]
    intro z hz
    let x' : Submonoid.closure B := ⟨x.1, Submonoid.subset_closure x.2⟩
    let y' : Submonoid.closure B := ⟨y.1, Submonoid.subset_closure y.2⟩
    have hx := hz x' (Or.inl (Frame.mem_ofSubsetEmbed_iff.mpr le_rfl))
    have hy := hz y' (Or.inr (Frame.mem_ofSubsetEmbed_iff.mpr le_rfl))
    rw [Frame.ofSubset_rel_iff] at hx hy ⊢
    calc
      (z.1 : A) * (w : A) * (z.2.2 : A)
          ≤ (z.1 : A) * ((x : A) ⊔ (y : A)) * (z.2.2 : A) :=
        mul_le_mul (mul_le_mul_left hle _) le_rfl
      _ = (z.1 : A) * (x : A) * (z.2.2 : A) ⊔ (z.1 : A) * (y : A) * (z.2.2 : A) := by
        rw [mul_sup, sup_mul]
      _ ≤ (z.2.1 : A) := sup_le hx hy
  · exact sup_le (Frame.ofSubsetEmbed_le_iff.mpr le_sup_left)
      (Frame.ofSubsetEmbed_le_iff.mpr le_sup_right)

/-- `Frame.ofSubsetEmbed B` preserves left division wherever `ldiv x y ∈ B`. -/
theorem Frame.ofSubsetEmbed_ldiv {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B}
    (h : ldiv (x : A) y ∈ B) :
    Frame.ofSubsetEmbed B ⟨ldiv (x : A) y, h⟩ =
      ldiv (Frame.ofSubsetEmbed B x) (Frame.ofSubsetEmbed B y) := by
  apply SetLike.ext
  intro w
  rw [Frame.mem_ofSubsetEmbed_iff, Frame.GaloisAlgebra.mem_ldiv_iff]
  constructor
  · intro hw u hu
    rw [Frame.mem_ofSubsetEmbed_iff] at hu ⊢
    exact (mul_le_mul hu hw).trans (mul_ldiv_le (x : A) (y : A))
  · intro hmul
    let x' : Submonoid.closure B := ⟨x.1, Submonoid.subset_closure x.2⟩
    have hx : (x : A) * (w : A) ≤ (y : A) :=
      Frame.mem_ofSubsetEmbed_iff.mp (hmul x' (Frame.mem_ofSubsetEmbed_iff.mpr le_rfl))
    exact le_ldiv_iff.mpr hx

/-- `Frame.ofSubsetEmbed B` preserves right division wherever `rdiv x y ∈ B`. -/
theorem Frame.ofSubsetEmbed_rdiv {A : Type*} [ResiduatedLattice A] {B : Set A} {x y : B}
    (h : rdiv (x : A) y ∈ B) :
    Frame.ofSubsetEmbed B ⟨rdiv (x : A) y, h⟩ =
      rdiv (Frame.ofSubsetEmbed B x) (Frame.ofSubsetEmbed B y) := by
  apply SetLike.ext
  intro w
  rw [Frame.mem_ofSubsetEmbed_iff, Frame.GaloisAlgebra.mem_rdiv_iff]
  constructor
  · intro hw u hu
    rw [Frame.mem_ofSubsetEmbed_iff] at hu ⊢
    exact (mul_le_mul hw hu).trans (rdiv_mul_le (y : A) (x : A))
  · intro hmul
    let y' : Submonoid.closure B := ⟨y.1, Submonoid.subset_closure y.2⟩
    have hy : (w : A) * (y : A) ≤ (x : A) :=
      Frame.mem_ofSubsetEmbed_iff.mp (hmul y' (Frame.mem_ofSubsetEmbed_iff.mpr le_rfl))
    exact le_rdiv_iff.mpr hy

/-- `Frame.ofSubsetEmbed B` preserves `zeroPt` in `PointedFrame.ofSubset A B h0`. -/
theorem PointedFrame.ofSubsetEmbed_zeroPt {A : Type*} [PaperLib.PointedResiduatedLattice A]
    (B : Set A) (h0 : (PaperLib.PointedResiduatedLattice.zeroPt : A) ∈ B) :
    (Frame.ofSubsetEmbed B ⟨PaperLib.PointedResiduatedLattice.zeroPt, h0⟩ :
        (PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra) =
      (PaperLib.PointedResiduatedLattice.zeroPt :
        (PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra) := by
  apply SetLike.ext
  intro w
  change w ∈ Frame.ofSubsetEmbed B ⟨PaperLib.PointedResiduatedLattice.zeroPt, h0⟩ ↔
    w ∈ (PaperLib.PointedResiduatedLattice.zeroPt :
      (PointedFrame.ofSubset A B h0).toFrame.GaloisAlgebra)
  rw [Frame.mem_ofSubsetEmbed_iff, PointedFrame.mem_zeroPt_iff, PointedFrame.ofSubset_toFrame,
    PointedFrame.ofSubset_zeroElem, Frame.ofSubset_rel_iff]
  simp

end SubsetFrame

/-! ### Section 4: Abstract WQO Finiteness Theorems for `Frame.GaloisAlgebra` -/

section AbstractWQOFiniteness

variable {W W' : Type*} [Monoid W]

private theorem finite_galoisAlgebra_of_finite_basicClosed (F : Frame W W')
    (hfin : (Set.range (fun z : W' ↦ F.leftPolar {z})).Finite) : Finite F.GaloisAlgebra := by
  classical
  let S := Set.range (fun z : W' ↦ F.leftPolar {z})
  have hFinS : Finite S := hfin.to_subtype
  have : Fintype S := Fintype.ofFinite S
  let φ : F.GaloisAlgebra → (S → Bool) := fun X C ↦ decide ((X : Set W) ⊆ C.1)
  refine Finite.of_injective φ ?_
  intro X Y hXY
  apply Frame.GaloisAlgebra.ext
  have hpol : F.rightPolar X.carrier = F.rightPolar Y.carrier := by
    ext z
    have hval := congr_fun hXY ⟨F.leftPolar {z}, ⟨z, rfl⟩⟩
    have hiff : (X : Set W) ⊆ F.leftPolar {z} ↔ (Y : Set W) ⊆ F.leftPolar {z} := by
      simpa only [φ, decide_eq_decide] using hval
    rw [F.subset_leftPolar_iff_subset_rightPolar, F.subset_leftPolar_iff_subset_rightPolar,
      Set.singleton_subset_iff, Set.singleton_subset_iff] at hiff
    exact hiff
  calc
    X.carrier = F.closure X.carrier := X.closure_eq.symm
    _ = F.leftPolar (F.rightPolar X.carrier) := rfl
    _ = F.leftPolar (F.rightPolar Y.carrier) := by rw [hpol]
    _ = F.closure Y.carrier := rfl
    _ = Y.carrier := Y.closure_eq

/-- Abstract WQO finiteness criterion (upward-closed version): if `rW` and `rW'` are
well-quasi-orders on `W` and `W'` such that every basic closed set `z^◁` is upward-closed for
`rW` and `z ↦ z^◁` is monotone from `rW'` to `⊆`, then `F.GaloisAlgebra` is finite. -/
theorem Frame.finite_galoisAlgebra_of_wqo_upward (F : Frame W W')
    {rW : W → W → Prop} {rW' : W' → W' → Prop}
    (hrW : WellQuasiOrdered rW) (hrW' : WellQuasiOrdered rW')
    (hup : ∀ (z : W') (w₁ w₂ : W), rW w₁ w₂ → F.rel w₁ z → F.rel w₂ z)
    (hmono : ∀ (z₁ z₂ : W'), rW' z₁ z₂ → ∀ w : W, F.rel w z₁ → F.rel w z₂) :
    Finite F.GaloisAlgebra := by
  apply finite_galoisAlgebra_of_finite_basicClosed F
  by_contra hinf
  have : Infinite (Set.range (fun z : W' ↦ F.leftPolar {z})) := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ Set.range (fun z : W' ↦ F.leftPolar {z}) := Infinite.natEmbedding _
  choose z hz using fun n ↦ (emb n).2
  have hz_inj : Function.Injective (fun n ↦ F.leftPolar {z n}) := by
    intro m n hmn
    apply emb.injective
    exact Subtype.ext ((hz m).symm.trans (hmn.trans (hz n)))
  obtain ⟨g, hg⟩ := hrW'.exists_strictMono_subseq z
  have hsub : ∀ {m n : ℕ}, m ≤ n → F.leftPolar {z (g m)} ⊆ F.leftPolar {z (g n)} := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · intro w hw
      rw [Frame.mem_leftPolar_iff] at hw ⊢
      intro z' hz'
      rw [Set.mem_singleton_iff] at hz'
      subst hz'
      exact hmono _ _ (hg hlt) w (hw _ rfl)
  have hex : ∀ n : ℕ, ∃ w : W, F.rel w (z (g (n + 1))) ∧ ¬ F.rel w (z (g n)) := by
    intro n
    have hss : F.leftPolar {z (g n)} ⊂ F.leftPolar {z (g (n + 1))} := by
      refine ssubset_iff_subset_ne.mpr ⟨hsub (Nat.le_succ n), ?_⟩
      intro heq
      have := g.injective (hz_inj heq)
      omega
    obtain ⟨w, hw1, hw2⟩ := Set.exists_of_ssubset hss
    exact ⟨w, hw1 _ rfl, fun h ↦ hw2 (by simpa using h)⟩
  choose w hw1 hw2 using hex
  obtain ⟨i, j, hij, hr⟩ := hrW w
  have hwi_j : F.rel (w i) (z (g j)) :=
    (hsub (Nat.succ_le_of_lt hij) (by simpa using hw1 i)) _ rfl
  exact hw2 j (hup _ _ _ hr hwi_j)

/-- Abstract WQO finiteness criterion (downward-closed version): if `rW` and `rW'` are
well-quasi-orders on `W` and `W'` such that every basic closed set `z^◁` is downward-closed for
`rW` and `z ↦ z^◁` is antitone from `rW'` to `⊆`, then `F.GaloisAlgebra` is finite. -/
theorem Frame.finite_galoisAlgebra_of_wqo_downward (F : Frame W W')
    {rW : W → W → Prop} {rW' : W' → W' → Prop}
    (hrW : WellQuasiOrdered rW) (hrW' : WellQuasiOrdered rW')
    (hdown : ∀ (z : W') (w₁ w₂ : W), rW w₁ w₂ → F.rel w₂ z → F.rel w₁ z)
    (hanti : ∀ (z₁ z₂ : W'), rW' z₁ z₂ → ∀ w : W, F.rel w z₂ → F.rel w z₁) :
    Finite F.GaloisAlgebra := by
  apply finite_galoisAlgebra_of_finite_basicClosed F
  by_contra hinf
  have : Infinite (Set.range (fun z : W' ↦ F.leftPolar {z})) := Set.infinite_coe_iff.mpr hinf
  let emb : ℕ ↪ Set.range (fun z : W' ↦ F.leftPolar {z}) := Infinite.natEmbedding _
  choose z hz using fun n ↦ (emb n).2
  have hz_inj : Function.Injective (fun n ↦ F.leftPolar {z n}) := by
    intro m n hmn
    apply emb.injective
    exact Subtype.ext ((hz m).symm.trans (hmn.trans (hz n)))
  obtain ⟨g, hg⟩ := hrW'.exists_strictMono_subseq z
  have hsub : ∀ {m n : ℕ}, m ≤ n → F.leftPolar {z (g n)} ⊆ F.leftPolar {z (g m)} := by
    intro m n hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · intro w hw
      rw [Frame.mem_leftPolar_iff] at hw ⊢
      intro z' hz'
      rw [Set.mem_singleton_iff] at hz'
      subst hz'
      exact hanti _ _ (hg hlt) w (hw _ rfl)
  have hex : ∀ n : ℕ, ∃ w : W, F.rel w (z (g n)) ∧ ¬ F.rel w (z (g (n + 1))) := by
    intro n
    have hss : F.leftPolar {z (g (n + 1))} ⊂ F.leftPolar {z (g n)} := by
      refine ssubset_iff_subset_ne.mpr ⟨hsub (Nat.le_succ n), ?_⟩
      intro heq
      have := g.injective (hz_inj heq)
      omega
    obtain ⟨w, hw1, hw2⟩ := Set.exists_of_ssubset hss
    exact ⟨w, hw1 _ rfl, fun h ↦ hw2 (by simpa using h)⟩
  choose w hw1 hw2 using hex
  obtain ⟨i, j, hij, hr⟩ := hrW w
  have hwj_i : F.rel (w j) (z (g (i + 1))) :=
    (hsub (Nat.succ_le_of_lt hij) (by simpa using hw1 j)) _ rfl
  exact hw2 i (hdown _ _ _ hr hwj_i)

end AbstractWQOFiniteness

/-! ### Section 5: Integral Higman Finiteness and Witnesses -/

section IntegralFiniteness

private theorem wellQuasiOrdered_eq_of_finite {α : Type*} [Finite α] :
    WellQuasiOrdered (· = · : α → α → Prop) := by
  intro f
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hgt, heq.symm⟩

private theorem exists_list_prod_eq_submonoid {M : Type*} [Monoid M] {B : Set M}
    (w : Submonoid.closure B) :
    ∃ l : List B, (l.map Subtype.val).prod = (w : M) := by
  rcases w with ⟨w, hw⟩
  induction hw using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨lx, hlx⟩ := ihx
    obtain ⟨ly, hly⟩ := ihy
    exact ⟨lx ++ ly, by simp only [List.map_append, List.prod_append, hlx, hly]⟩

private theorem list_prod_le_of_sublist_of_isIntegral {A : Type*} [ResiduatedLattice A]
    (hint : IsIntegral A) {B : Set A} {u v : List B} (h : List.Sublist u v) :
    (v.map Subtype.val).prod ≤ (u.map Subtype.val).prod := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      (a : A) * _ ≤ 1 * _ := mul_le_mul (hint (a : A)) ih
      _ = _ := one_mul _
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul_left ih (a : A)

/-- Galatos--Jipsen finiteness theorem: in any integral residuated lattice `A`, the Galois
algebra of the partial-subalgebra frame `Frame.ofSubset A B` for any finite subset `B` is
finite. -/
theorem Frame.finite_galoisAlgebra_ofSubset_of_isIntegral {A : Type*} [ResiduatedLattice A]
    (hint : IsIntegral A) {B : Set A} (hB : B.Finite) :
    Finite (Frame.ofSubset A B).GaloisAlgebra := by
  have : Finite B := hB.to_subtype
  choose rep hrep using fun w : Submonoid.closure B ↦ exists_list_prod_eq_submonoid w
  let rW : Submonoid.closure B → Submonoid.closure B → Prop :=
    fun w₁ w₂ ↦ List.Sublist (rep w₁) (rep w₂)
  let rW' : (Submonoid.closure B × B × Submonoid.closure B) →
      (Submonoid.closure B × B × Submonoid.closure B) → Prop :=
    fun z₁ z₂ ↦ z₁.2.1 = z₂.2.1 ∧ List.Sublist (rep z₁.1) (rep z₂.1) ∧
      List.Sublist (rep z₁.2.2) (rep z₂.2.2)
  have hrW : WellQuasiOrdered rW :=
    (List.wellQuasiOrdered_sublist (α := B)).onFun rep fun _ _ h ↦ h
  have hrW' : WellQuasiOrdered rW' := by
    have hprod := (wellQuasiOrdered_eq_of_finite (α := B)).prod_rel
      ((List.wellQuasiOrdered_sublist (α := B)).prod_rel (List.wellQuasiOrdered_sublist (α := B)))
    exact hprod.onFun (fun z ↦ (z.2.1, (rep z.1, rep z.2.2))) fun _ _ h ↦ h
  refine Frame.finite_galoisAlgebra_of_wqo_upward (Frame.ofSubset A B) hrW hrW' ?_ ?_
  · intro z w₁ w₂ hr hrel
    rw [Frame.ofSubset_rel_iff] at hrel ⊢
    have hle : (w₂ : A) ≤ (w₁ : A) := by
      rw [← hrep w₂, ← hrep w₁]
      exact list_prod_le_of_sublist_of_isIntegral hint hr
    exact (mul_le_mul (mul_le_mul_left hle _) le_rfl).trans hrel
  · intro z₁ z₂ ⟨hb, h1, h2⟩ w hrel
    rw [Frame.ofSubset_rel_iff] at hrel ⊢
    have hle1 : (z₂.1 : A) ≤ (z₁.1 : A) := by
      rw [← hrep z₂.1, ← hrep z₁.1]
      exact list_prod_le_of_sublist_of_isIntegral hint h1
    have hle2 : (z₂.2.2 : A) ≤ (z₁.2.2 : A) := by
      rw [← hrep z₂.2.2, ← hrep z₁.2.2]
      exact list_prod_le_of_sublist_of_isIntegral hint h2
    rw [← hb]
    exact (mul_le_mul (mul_le_mul_right hle1 _) hle2).trans hrel

/-- Positive witness: in the integral residuated lattice `NonposIntRL`, the partial-subalgebra
frame over the finite subset `{1, -1}` has a finite Galois algebra. -/
theorem finite_galoisAlgebra_ofSubset_nonposIntRL :
    Finite (Frame.ofSubset NonposIntRL ({1, ⟨-1, by decide⟩} : Set NonposIntRL)).GaloisAlgebra :=
  Frame.finite_galoisAlgebra_ofSubset_of_isIntegral NonposIntRL.isIntegral
    (Set.toFinite ({1, ⟨-1, by decide⟩} : Set NonposIntRL))

/-- Negative witness: in the non-integral, non-knotted residuated lattice `IntRL`, the
partial-subalgebra frame over the finite subset `{1, -1}` has an infinite Galois algebra. -/
theorem infinite_galoisAlgebra_ofSubset_intRL :
    Infinite (Frame.ofSubset IntRL ({⟨1⟩, ⟨-1⟩} : Set IntRL)).GaloisAlgebra := by
  let B : Set IntRL := {⟨1⟩, ⟨-1⟩}
  have hmem_all : ∀ k : ℤ, (⟨k⟩ : IntRL) ∈ Submonoid.closure B := by
    intro k
    have hpos : ∀ n : ℕ, (⟨(n : ℤ)⟩ : IntRL) ∈ Submonoid.closure B := by
      intro n
      induction n with
      | zero =>
        change (⟨0⟩ : IntRL) ∈ Submonoid.closure B
        have hone : (1 : IntRL) = ⟨0⟩ := IntRL.ext IntRL.val_one
        rw [← hone]
        exact Submonoid.one_mem _
      | succ n ih =>
        have h1 : (⟨1⟩ : IntRL) ∈ Submonoid.closure B := Submonoid.subset_closure (Or.inl rfl)
        have heq : (⟨((n + 1 : ℕ) : ℤ)⟩ : IntRL) = ⟨(n : ℤ)⟩ * ⟨1⟩ := by
          apply IntRL.ext; simp [IntRL.val_mul]
        rw [heq]
        exact Submonoid.mul_mem _ ih h1
    have hneg : ∀ n : ℕ, (⟨-(n : ℤ)⟩ : IntRL) ∈ Submonoid.closure B := by
      intro n
      induction n with
      | zero =>
        change (⟨0⟩ : IntRL) ∈ Submonoid.closure B
        have hone : (1 : IntRL) = ⟨0⟩ := IntRL.ext IntRL.val_one
        rw [← hone]
        exact Submonoid.one_mem _
      | succ n ih =>
        have hm1 : (⟨-1⟩ : IntRL) ∈ Submonoid.closure B := Submonoid.subset_closure (Or.inr rfl)
        have heq : (⟨-(((n + 1 : ℕ) : ℤ))⟩ : IntRL) = ⟨-(n : ℤ)⟩ * ⟨-1⟩ := by
          apply IntRL.ext; simp [IntRL.val_mul]; omega
        rw [heq]
        exact Submonoid.mul_mem _ ih hm1
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · exact hpos n
    · exact hneg n
  let mkSub : ℤ → Submonoid.closure B := fun k ↦ ⟨⟨k⟩, hmem_all k⟩
  let b1 : B := ⟨⟨1⟩, Or.inl rfl⟩
  let C : ℕ → (Frame.ofSubset IntRL B).GaloisAlgebra := fun n ↦
    ⟨(Frame.ofSubset IntRL B).leftPolar {(mkSub n, b1, 1)},
      (Frame.ofSubset IntRL B).closure_leftPolar _⟩
  refine Infinite.of_injective C ?_
  intro m n hmn
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have hmem_m : mkSub (1 - (m : ℤ)) ∈ C m := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz
    rw [Frame.ofSubset_rel_iff]
    change (((mkSub m : IntRL) * (mkSub (1 - (m : ℤ)) : IntRL) * (1 : IntRL)).val) ≤ 1
    simp [mkSub, IntRL.val_mul]
  have hmem_n : mkSub (1 - (m : ℤ)) ∈ C n := hmn ▸ hmem_m
  have hrel : (Frame.ofSubset IntRL B).rel (mkSub (1 - (m : ℤ))) (mkSub n, b1, 1) :=
    hmem_n _ rfl
  rw [Frame.ofSubset_rel_iff] at hrel
  have hval : (n : ℤ) + (1 - (m : ℤ)) ≤ 1 := by
    change (((mkSub n : IntRL) * (mkSub (1 - (m : ℤ)) : IntRL) * (1 : IntRL)).val) ≤
      (b1 : IntRL).val at hrel
    simpa [mkSub, b1, IntRL.val_mul, IntRL.val_one] using hrel
  omega

end IntegralFiniteness

end ResiduatedLattice
