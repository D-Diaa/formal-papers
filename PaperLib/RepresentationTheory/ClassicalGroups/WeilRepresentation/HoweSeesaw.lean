/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import PaperLib.Algebra.Star.Sesquilinear
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.KudlaUnitarySplitting
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.RaoPerrinCocycle
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryDualPair
public import PaperLib.RepresentationTheory.ClassicalGroups.WeilRepresentation.CoinvariantSeesaw
public import PaperLib.RepresentationTheory.ClassicalGroups.WeilRepresentation.SymplecticOrthSum

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.Ring

/-!
# Abstract Howe Seesaw Duality and Unitary Orthogonal-Sum Seesaws

General algebraic, metaplectic, and representation-theoretic foundations of Howe's dual reductive
pairs and Kudla's seesaw formalism, building on
`PaperLib.RepresentationTheory.ClassicalGroups.WeilRepresentation.CoinvariantSeesaw` and
`PaperLib.RepresentationTheory.ClassicalGroups.WeilRepresentation.SymplecticOrthSum` under
standard Lean axioms.

1. **Dual pairs, seesaw pairs, and metaplectic lifting**: mutual-centralizer predicates
   `PaperLib.WeilRepresentation.IsDualPair` and `PaperLib.WeilRepresentation.DualPair`, Kudla's
   seesaw diagrams `PaperLib.WeilRepresentation.IsSeesawPair` and
   `PaperLib.WeilRepresentation.SeesawPair`, Galois order-reversal, cross-commutation,
   isomorphism transport, exact cocycle-symmetry characterization of metaplectic preimages, and
   constructive failure of centralizers under asymmetric 2-cocycles.
2. **Ambient coinvariant and dual-intertwining seesaw**:
   `PaperLib.WeilRepresentation.DualPair.commute_rep`,
   `PaperLib.WeilRepresentation.SeesawPair.coinvEquiv`, and
   `PaperLib.WeilRepresentation.SeesawPair.dualIntertwiningEquiv`, instantiating the general
   seesaw transfers of `CoinvariantSeesaw` on ambient dual-pair representations.
3. **Unitary orthogonal-sum Howe seesaws and Kudla splitting compatibility**: the canonical unitary
   seesaw pair `(U(V₁) × U(V₂), U(W) × U(W))` and `(U(V₁ ⊕ V₂), Δ U(W))` inside
   `Sp((V₁ ⊕ V₂) ⊗_E W)` without nontriviality side conditions, determinant multiplicativity,
   orthogonal-sum cocycle splitting phases, and diagonal splitting homomorphisms.

## Main definitions

* `PaperLib.WeilRepresentation.IsDualPair`, `PaperLib.WeilRepresentation.DualPair`,
  `PaperLib.WeilRepresentation.IsSeesawPair`, `PaperLib.WeilRepresentation.SeesawPair`:
  reductive dual pairs and seesaw diagrams inside an ambient group.
* `PaperLib.WeilRepresentation.SeesawPair.coinvEquiv`,
  `PaperLib.WeilRepresentation.SeesawPair.dualIntertwiningEquiv`:
  coinvariant and dual-intertwining seesaws on ambient dual-pair representations.
* `PaperLib.WeilRepresentation.orthSumTensorEquiv`, `PaperLib.WeilRepresentation.orthSumSympEquiv`,
  `PaperLib.WeilRepresentation.orthSumUnitaryEmbed`,
  `PaperLib.WeilRepresentation.blockLeftDualEmbed`,
  `PaperLib.WeilRepresentation.prodRightDualEmbed`,
  `PaperLib.WeilRepresentation.unitaryOrthSumSeesawPair`: unitary direct-sum Howe seesaw inside
  the trace symplectic group.
* `PaperLib.WeilRepresentation.mpSectionProd`,
  `PaperLib.WeilRepresentation.kudlaDiagSplittingHom`: metaplectic section products across
  additive dimensions and unitary orthogonal sums.

## Main results

* `PaperLib.WeilRepresentation.isDualPair_comap_mpProj_iff`,
  `PaperLib.WeilRepresentation.exists_dualPair_not_isDualPair_metaplecticPreimage`:
  cocycle-symmetry characterization of metaplectic dual-pair lifting and asymmetric obstruction.
* `PaperLib.WeilRepresentation.centralizer_blockLeftDualEmbed_eq_prodRightDualEmbed`,
  `PaperLib.WeilRepresentation.centralizer_prodRightDualEmbed_eq_blockLeftDualEmbed`,
  `PaperLib.WeilRepresentation.unitaryDetHom_orthSum`,
  `PaperLib.WeilRepresentation.kudlaSplitFactor_orthSum_mul`:
  mutual centralizer theorems and Kudla splitting compatibility for unitary orthogonal-sum seesaws.

## References

* R. Howe, *Transcending Classical Invariant Theory*, J. Amer. Math. Soc. 2 (1989), 535–552.
* S. S. Kudla, *Seesaw dual reductive pairs*, Automorphic Forms of Several Variables (Katata,
  1983), Progr. Math. 46, Birkhäuser, Boston, 1984, 244–268.
* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401.
* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* M. Harris, S. S. Kudla, W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc. 9
  (1996), 941–1004.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

namespace PaperLib

namespace WeilRepresentation

open PaperLib PaperLib.UnitaryDualPairWeil
open scoped TensorProduct

/-! ### 1. Abstract Dual Pairs, Seesaw Diagrams, and Metaplectic Lifting -/

section DualPairsAndSeesaw

/-- A pair of subgroups `(G, H)` in `S` is a **dual pair** when each equals the centralizer of
the other inside `S`. -/
@[expose] def IsDualPair {S : Type*} [Group S] (G H : Subgroup S) : Prop :=
  Subgroup.centralizer (G : Set S) = H ∧ Subgroup.centralizer (H : Set S) = G

theorem IsDualPair.symm {S : Type*} [Group S] {G H : Subgroup S} (hGH : IsDualPair G H) :
    IsDualPair H G :=
  ⟨hGH.2, hGH.1⟩

theorem isDualPair_comm {S : Type*} [Group S] {G H : Subgroup S} :
    IsDualPair G H ↔ IsDualPair H G :=
  ⟨IsDualPair.symm, IsDualPair.symm⟩

theorem IsDualPair.commute {S : Type*} [Group S] {G H : Subgroup S} (hGH : IsDualPair G H)
    {g h : S} (hg : g ∈ G) (hh : h ∈ H) : Commute g h := by
  have hmem : h ∈ Subgroup.centralizer (G : Set S) := hGH.1.symm ▸ hh
  rw [Subgroup.mem_centralizer_iff] at hmem
  exact hmem g hg

theorem IsDualPair.mem_left_iff {S : Type*} [Group S] {G H : Subgroup S} (hGH : IsDualPair G H)
    {g : S} : g ∈ G ↔ ∀ h ∈ H, h * g = g * h := by
  rw [← hGH.2, Subgroup.mem_centralizer_iff]
  rfl

theorem IsDualPair.mem_right_iff {S : Type*} [Group S] {G H : Subgroup S} (hGH : IsDualPair G H)
    {h : S} : h ∈ H ↔ ∀ g ∈ G, g * h = h * g := by
  rw [← hGH.1, Subgroup.mem_centralizer_iff]
  rfl

theorem IsDualPair.center_le_left {S : Type*} [Group S] {G H : Subgroup S}
    (hGH : IsDualPair G H) : Subgroup.center S ≤ G := by
  intro z hz
  rw [hGH.mem_left_iff]
  intro h _
  exact Subgroup.mem_center_iff.mp hz h

theorem IsDualPair.center_le_right {S : Type*} [Group S] {G H : Subgroup S}
    (hGH : IsDualPair G H) : Subgroup.center S ≤ H :=
  hGH.symm.center_le_left

theorem IsDualPair.inf_eq_center_of_sup_eq_top {S : Type*} [Group S] {G H : Subgroup S}
    (hGH : IsDualPair G H) (hsup : G ⊔ H = ⊤) : G ⊓ H = Subgroup.center S := by
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_center_iff]
    intro s
    have hs : s ∈ Subgroup.closure ((G : Set S) ∪ H) := by
      rw [← Subgroup.sup_eq_closure, hsup]
      exact Subgroup.mem_top s
    induction hs using Subgroup.closure_induction with
    | mem u hu =>
        rcases hu with hg | hh
        · exact (hGH.commute hg hx.2).eq
        · exact (hGH.commute hx.1 hh).symm.eq
    | one => simp
    | mul a b _ _ ha hb =>
        calc a * b * x = a * (b * x) := mul_assoc _ _ _
          _ = a * (x * b) := by rw [hb]
          _ = a * x * b := (mul_assoc _ _ _).symm
          _ = x * a * b := by rw [ha]
          _ = x * (a * b) := mul_assoc _ _ _
    | inv a _ ha =>
        calc a⁻¹ * x = a⁻¹ * (x * a * a⁻¹) := by rw [mul_inv_cancel_right]
          _ = a⁻¹ * (a * x * a⁻¹) := by rw [ha]
          _ = x * a⁻¹ := by simp [mul_assoc]
  · exact le_inf hGH.center_le_left hGH.center_le_right

theorem IsDualPair.eq_right_of_isDualPair {S : Type*} [Group S] {G H₁ H₂ : Subgroup S}
    (h₁ : IsDualPair G H₁) (h₂ : IsDualPair G H₂) : H₁ = H₂ :=
  h₁.1.symm.trans h₂.1

theorem IsDualPair.eq_left_of_isDualPair {S : Type*} [Group S] {G₁ G₂ H : Subgroup S}
    (h₁ : IsDualPair G₁ H) (h₂ : IsDualPair G₂ H) : G₁ = G₂ :=
  h₁.2.symm.trans h₂.2

theorem IsDualPair.le_iff_le {S : Type*} [Group S] {G₁ H₁ G₂ H₂ : Subgroup S}
    (h₁ : IsDualPair G₁ H₁) (h₂ : IsDualPair G₂ H₂) : G₁ ≤ G₂ ↔ H₂ ≤ H₁ := by
  constructor
  · intro hle x hx
    rw [← h₁.1]
    rw [← h₂.1] at hx
    exact Subgroup.centralizer_le (fun y hy ↦ hle hy) hx
  · intro hle x hx
    rw [← h₂.2]
    rw [← h₁.2] at hx
    exact Subgroup.centralizer_le (fun y hy ↦ hle hy) hx

theorem isDualPair_center_top (S : Type*) [Group S] :
    IsDualPair (Subgroup.center S) (⊤ : Subgroup S) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subgroup.mem_top, iff_true]
    intro z hz
    exact (Subgroup.mem_center_iff.mp hz x).symm
  · ext x
    simp only [Subgroup.coe_top, Subgroup.centralizer_univ]

theorem isDualPair_top_center (S : Type*) [Group S] :
    IsDualPair (⊤ : Subgroup S) (Subgroup.center S) :=
  (isDualPair_center_top S).symm

theorem IsDualPair.map {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    {G H : Subgroup S₁} (hGH : IsDualPair G H) :
    IsDualPair (G.map e.toMonoidHom) (H.map e.toMonoidHom) := by
  have centralizer_map (K : Subgroup S₁) :
      Subgroup.centralizer ((K.map e.toMonoidHom : Subgroup S₂) : Set S₂) =
        (Subgroup.centralizer (K : Set S₁)).map e.toMonoidHom := by
    ext y
    simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_map, SetLike.mem_coe,
      MulEquiv.coe_toMonoidHom]
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      intro k hk
      apply e.injective
      simpa [map_mul] using hy (e k) ⟨k, hk, rfl⟩
    · rintro ⟨x, hx, rfl⟩ _ ⟨k, hk, rfl⟩
      simpa [map_mul] using congrArg e (hx k hk)
  exact ⟨(centralizer_map G).trans (congrArg (Subgroup.map e.toMonoidHom) hGH.1),
    (centralizer_map H).trans (congrArg (Subgroup.map e.toMonoidHom) hGH.2)⟩

/-- Strict subgroup replacement on one side breaks the mutual-centralizer property. -/
theorem not_isDualPair_of_strict_sub_left {S : Type*} [Group S] {G₀ G₁ H : Subgroup S}
    (hGH : IsDualPair G₁ H) (hlt : G₀ < G₁) : ¬ IsDualPair G₀ H := by
  intro h₀
  exact hlt.ne (h₀.eq_left_of_isDualPair hGH)

/-- A bundled reductive dual pair `(left, right)` of mutual centralizers inside `S`. -/
@[ext] structure DualPair (S : Type*) [Group S] where
  /-- The left member of the dual pair. -/
  left : Subgroup S
  /-- The right member of the dual pair. -/
  right : Subgroup S
  /-- The centralizer of `left` is `right`. -/
  centralizer_left_eq : Subgroup.centralizer (left : Set S) = right
  /-- The centralizer of `right` is `left`. -/
  centralizer_right_eq : Subgroup.centralizer (right : Set S) = left

theorem DualPair.isDualPair {S : Type*} [Group S] (P : DualPair S) :
    IsDualPair P.left P.right :=
  ⟨P.centralizer_left_eq, P.centralizer_right_eq⟩

/-- Swap the two members of a dual pair. -/
@[expose] def DualPair.symm {S : Type*} [Group S] (P : DualPair S) : DualPair S where
  left := P.right
  right := P.left
  centralizer_left_eq := P.centralizer_right_eq
  centralizer_right_eq := P.centralizer_left_eq

@[simp]
theorem DualPair.symm_left {S : Type*} [Group S] (P : DualPair S) :
    P.symm.left = P.right := rfl

@[simp]
theorem DualPair.symm_right {S : Type*} [Group S] (P : DualPair S) :
    P.symm.right = P.left := rfl

@[simp]
theorem DualPair.symm_symm {S : Type*} [Group S] (P : DualPair S) :
    P.symm.symm = P := rfl

theorem DualPair.commute {S : Type*} [Group S] (P : DualPair S) {g h : S}
    (hg : g ∈ P.left) (hh : h ∈ P.right) : Commute g h :=
  P.isDualPair.commute hg hh

/-- The canonical `(center S, ⊤)` dual pair in any group `S`. -/
@[expose] def DualPair.centerTopPair (S : Type*) [Group S] : DualPair S where
  left := Subgroup.center S
  right := ⊤
  centralizer_left_eq := (isDualPair_center_top S).1
  centralizer_right_eq := (isDualPair_center_top S).2

/-- The canonical `(⊤, center S)` dual pair in any group `S`. -/
@[expose] def DualPair.topCenterPair (S : Type*) [Group S] : DualPair S :=
  (DualPair.centerTopPair S).symm

/-- Transport a dual pair along a group isomorphism `e : S₁ ≃* S₂`. -/
@[expose] def DualPair.map {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (P : DualPair S₁) : DualPair S₂ where
  left := P.left.map e.toMonoidHom
  right := P.right.map e.toMonoidHom
  centralizer_left_eq := (P.isDualPair.map e).1
  centralizer_right_eq := (P.isDualPair.map e).2

@[simp]
theorem DualPair.map_left {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (P : DualPair S₁) : (P.map e).left = P.left.map e.toMonoidHom := rfl

@[simp]
theorem DualPair.map_right {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (P : DualPair S₁) : (P.map e).right = P.right.map e.toMonoidHom := rfl

/-- Two dual pairs `(G₁, H₁)` and `(G₂, H₂)` in `S` form a **seesaw pair** when `G₁ ≤ G₂`
(equivalently `H₂ ≤ H₁`). -/
@[expose] def IsSeesawPair {S : Type*} [Group S] (G₁ H₁ G₂ H₂ : Subgroup S) : Prop :=
  IsDualPair G₁ H₁ ∧ IsDualPair G₂ H₂ ∧ G₁ ≤ G₂

theorem isSeesawPair_iff_right_le {S : Type*} [Group S] {G₁ H₁ G₂ H₂ : Subgroup S} :
    IsSeesawPair G₁ H₁ G₂ H₂ ↔ IsDualPair G₁ H₁ ∧ IsDualPair G₂ H₂ ∧ H₂ ≤ H₁ := by
  refine ⟨fun ⟨h₁, h₂, hle⟩ ↦ ⟨h₁, h₂, (h₁.le_iff_le h₂).mp hle⟩,
    fun ⟨h₁, h₂, hle⟩ ↦ ⟨h₁, h₂, (h₁.le_iff_le h₂).mpr hle⟩⟩

theorem IsSeesawPair.right_le {S : Type*} [Group S] {G₁ H₁ G₂ H₂ : Subgroup S}
    (h : IsSeesawPair G₁ H₁ G₂ H₂) : H₂ ≤ H₁ :=
  (isSeesawPair_iff_right_le.mp h).2.2

theorem IsSeesawPair.commute_cross {S : Type*} [Group S] {G₁ H₁ G₂ H₂ : Subgroup S}
    (h : IsSeesawPair G₁ H₁ G₂ H₂) {g₁ h₂ : S} (hg₁ : g₁ ∈ G₁) (hh₂ : h₂ ∈ H₂) :
    Commute g₁ h₂ :=
  h.2.1.commute (h.2.2 hg₁) hh₂

theorem IsSeesawPair.flip {S : Type*} [Group S] {G₁ H₁ G₂ H₂ : Subgroup S}
    (h : IsSeesawPair G₁ H₁ G₂ H₂) : IsSeesawPair H₂ G₂ H₁ G₁ :=
  ⟨h.2.1.symm, h.1.symm, h.right_le⟩

/-- A bundled **seesaw dual pair** in `S` consisting of a `lower` dual pair `(G₁, H₁)` and an
`upper` dual pair `(G₂, H₂)` linked by `lower.left ≤ upper.left` (whence `upper.right ≤
lower.right`). -/
@[ext] structure SeesawPair (S : Type*) [Group S] where
  /-- The dual pair with smaller left group and larger right group. -/
  lower : DualPair S
  /-- The dual pair with larger left group and smaller right group. -/
  upper : DualPair S
  /-- Inclusion of the left-hand groups `G₁ ≤ G₂`. -/
  left_le : lower.left ≤ upper.left

theorem SeesawPair.isSeesawPair {S : Type*} [Group S] (D : SeesawPair S) :
    IsSeesawPair D.lower.left D.lower.right D.upper.left D.upper.right :=
  ⟨D.lower.isDualPair, D.upper.isDualPair, D.left_le⟩

theorem SeesawPair.right_le {S : Type*} [Group S] (D : SeesawPair S) :
    D.upper.right ≤ D.lower.right :=
  D.isSeesawPair.right_le

theorem SeesawPair.commute_cross {S : Type*} [Group S] (D : SeesawPair S) {g₁ h₂ : S}
    (hg₁ : g₁ ∈ D.lower.left) (hh₂ : h₂ ∈ D.upper.right) : Commute g₁ h₂ :=
  D.isSeesawPair.commute_cross hg₁ hh₂

/-- Flip a seesaw pair across its two towers: `(H₂, G₂)` becomes `lower` and `(H₁, G₁)` becomes
`upper`. -/
@[expose] def SeesawPair.flip {S : Type*} [Group S] (D : SeesawPair S) : SeesawPair S where
  lower := D.upper.symm
  upper := D.lower.symm
  left_le := D.right_le

@[simp]
theorem SeesawPair.flip_lower {S : Type*} [Group S] (D : SeesawPair S) :
    D.flip.lower = D.upper.symm := rfl

@[simp]
theorem SeesawPair.flip_upper {S : Type*} [Group S] (D : SeesawPair S) :
    D.flip.upper = D.lower.symm := rfl

@[simp]
theorem SeesawPair.flip_flip {S : Type*} [Group S] (D : SeesawPair S) :
    D.flip.flip = D := by
  ext <;> rfl

/-- The degenerate seesaw pair `(P, P)` associated to a single dual pair. -/
@[expose] def DualPair.reflSeesaw {S : Type*} [Group S] (P : DualPair S) : SeesawPair S where
  lower := P
  upper := P
  left_le := le_rfl

/-- Compose two compatible seesaw pairs sharing the middle dual pair. -/
@[expose] def SeesawPair.trans {S : Type*} [Group S] (D₁ D₂ : SeesawPair S)
    (h : D₁.upper = D₂.lower) : SeesawPair S where
  lower := D₁.lower
  upper := D₂.upper
  left_le := D₁.left_le.trans (h ▸ D₂.left_le)

/-- Transport a seesaw pair along a group isomorphism `e : S₁ ≃* S₂`. -/
@[expose] def SeesawPair.map {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (D : SeesawPair S₁) : SeesawPair S₂ where
  lower := D.lower.map e
  upper := D.upper.map e
  left_le := Subgroup.map_mono D.left_le

@[simp]
theorem SeesawPair.map_lower {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (D : SeesawPair S₁) : (D.map e).lower = D.lower.map e := rfl

@[simp]
theorem SeesawPair.map_upper {S₁ S₂ : Type*} [Group S₁] [Group S₂] (e : S₁ ≃* S₂)
    (D : SeesawPair S₁) : (D.map e).upper = D.upper.map e := rfl

/-! #### Metaplectic Lifting and Cocycle Symmetry -/

/-- Two elements of a metaplectic central extension `MetaplecticExt c` commute if and only if
their base projections commute and the 2-cocycle `c` is symmetric on their base projections. -/
theorem commute_metaplecticExt_iff {G : Type*} [Group G] {c : TwoCocycle G}
    (x y : MetaplecticExt c) :
    Commute x y ↔ Commute x.base y.base ∧ c x.base y.base = c y.base x.base := by
  constructor
  · intro hxy
    have hmul : x * y = y * x := hxy.eq
    refine ⟨?_, ?_⟩
    · have hbase := congrArg MetaplecticExt.base hmul
      rw [Commute, SemiconjBy]
      simpa [metaplecticExt_mul_base] using hbase
    · have hph := congrArg MetaplecticExt.phase hmul
      simp only [metaplecticExt_mul_phase] at hph
      have hcomm : x.phase * y.phase = y.phase * x.phase := mul_comm _ _
      rw [hcomm] at hph
      exact mul_left_cancel hph
  · rintro ⟨hbase, hcoc⟩
    apply MetaplecticExt.ext
    · simpa [metaplecticExt_mul_base] using hbase.eq
    · simp only [metaplecticExt_mul_phase, hcoc, mul_comm x.phase y.phase]

theorem commute_metaplecticExt_of {G : Type*} [Group G] {c : TwoCocycle G}
    {x y : MetaplecticExt c} (hbase : Commute x.base y.base)
    (hcoc : c x.base y.base = c y.base x.base) : Commute x y :=
  (commute_metaplecticExt_iff x y).mpr ⟨hbase, hcoc⟩

/-- The metaplectic preimages of a dual pair `(G, H)` in `MetaplecticExt c` form a dual pair if
and only if the 2-cocycle `c` is symmetric on `G × H`. -/
theorem isDualPair_comap_mpProj_iff {S : Type*} [Group S] {G H : Subgroup S}
    (hGH : IsDualPair G H) (c : TwoCocycle S) :
    IsDualPair (G.comap (mpProj c)) (H.comap (mpProj c)) ↔
      ∀ g ∈ G, ∀ h ∈ H, c g h = c h g := by
  constructor
  · intro hlift g hg h hh
    have hcomm : Commute (⟨g, 1⟩ : MetaplecticExt c) ⟨h, 1⟩ :=
      hlift.commute (by simpa [mpProj_apply] using hg) (by simpa [mpProj_apply] using hh)
    exact ((commute_metaplecticExt_iff _ _).mp hcomm).2
  · intro hsymm
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_comap, SetLike.mem_coe, mpProj_apply]
      constructor
      · intro hx
        rw [hGH.mem_right_iff]
        intro g hg
        exact ((commute_metaplecticExt_iff ⟨g, 1⟩ x).mp (hx ⟨g, 1⟩ (by simpa [mpProj_apply]))).1.eq
      · intro hx y hy
        exact (commute_metaplecticExt_of (hGH.commute hy hx) (hsymm y.base hy x.base hx)).eq
    · ext x
      simp only [Subgroup.mem_centralizer_iff, Subgroup.mem_comap, SetLike.mem_coe, mpProj_apply]
      constructor
      · intro hx
        rw [hGH.mem_left_iff]
        intro h hh
        exact ((commute_metaplecticExt_iff ⟨h, 1⟩ x).mp (hx ⟨h, 1⟩ (by simpa [mpProj_apply]))).1.eq
      · intro hx y hy
        exact (commute_metaplecticExt_of (hGH.commute hx hy).symm
          (hsymm x.base hx y.base hy).symm).eq

/-- Lift a dual pair `P` in `S` to `MetaplecticExt c` when `c` is symmetric on
`P.left × P.right`. -/
noncomputable def DualPair.metaplecticPreimage {S : Type*} [Group S] (P : DualPair S)
    (c : TwoCocycle S) (hsymm : ∀ g ∈ P.left, ∀ h ∈ P.right, c g h = c h g) :
    DualPair (MetaplecticExt c) where
  left := P.left.comap (mpProj c)
  right := P.right.comap (mpProj c)
  centralizer_left_eq := ((isDualPair_comap_mpProj_iff P.isDualPair c).mpr hsymm).1
  centralizer_right_eq := ((isDualPair_comap_mpProj_iff P.isDualPair c).mpr hsymm).2

@[simp]
theorem DualPair.metaplecticPreimage_left {S : Type*} [Group S] (P : DualPair S)
    (c : TwoCocycle S) (hsymm : ∀ g ∈ P.left, ∀ h ∈ P.right, c g h = c h g) :
    (P.metaplecticPreimage c hsymm).left = P.left.comap (mpProj c) := by rfl

@[simp]
theorem DualPair.metaplecticPreimage_right {S : Type*} [Group S] (P : DualPair S)
    (c : TwoCocycle S) (hsymm : ∀ g ∈ P.left, ∀ h ∈ P.right, c g h = c h g) :
    (P.metaplecticPreimage c hsymm).right = P.right.comap (mpProj c) := by rfl

/-- Lift a seesaw pair `D` in `S` to `MetaplecticExt c` when `c` is symmetric on both pairs. -/
noncomputable def SeesawPair.metaplecticPreimage {S : Type*} [Group S] (D : SeesawPair S)
    (c : TwoCocycle S)
    (hlower : ∀ g ∈ D.lower.left, ∀ h ∈ D.lower.right, c g h = c h g)
    (hupper : ∀ g ∈ D.upper.left, ∀ h ∈ D.upper.right, c g h = c h g) :
    SeesawPair (MetaplecticExt c) where
  lower := D.lower.metaplecticPreimage c hlower
  upper := D.upper.metaplecticPreimage c hupper
  left_le := Subgroup.comap_mono D.left_le

@[simp]
theorem SeesawPair.metaplecticPreimage_lower {S : Type*} [Group S] (D : SeesawPair S)
    (c : TwoCocycle S)
    (hlower : ∀ g ∈ D.lower.left, ∀ h ∈ D.lower.right, c g h = c h g)
    (hupper : ∀ g ∈ D.upper.left, ∀ h ∈ D.upper.right, c g h = c h g) :
    (D.metaplecticPreimage c hlower hupper).lower = D.lower.metaplecticPreimage c hlower := by rfl

@[simp]
theorem SeesawPair.metaplecticPreimage_upper {S : Type*} [Group S] (D : SeesawPair S)
    (c : TwoCocycle S)
    (hlower : ∀ g ∈ D.lower.left, ∀ h ∈ D.lower.right, c g h = c h g)
    (hupper : ∀ g ∈ D.upper.left, ∀ h ∈ D.upper.right, c g h = c h g) :
    (D.metaplecticPreimage c hlower hupper).upper = D.upper.metaplecticPreimage c hupper := by rfl

/-- Any asymmetry of a 2-cocycle `c` across a dual pair `(G, H)` prevents the metaplectic
preimages from forming a dual pair in `MetaplecticExt c`. -/
theorem not_isDualPair_comap_mpProj_of_asymmetric_cocycle {S : Type*} [Group S]
    {G H : Subgroup S} (hGH : IsDualPair G H) (c : TwoCocycle S)
    (hasym : ∃ g ∈ G, ∃ h ∈ H, c g h ≠ c h g) :
    ¬ IsDualPair (G.comap (mpProj c)) (H.comap (mpProj c)) := by
  rw [isDualPair_comap_mpProj_iff hGH c]
  push Not
  exact hasym

/-- Explicit abelian dual pair `(⊤, ⊤)` on `Multiplicative (ZMod 2 × ZMod 2)` with an
asymmetric bicharacter 2-cocycle whose metaplectic preimage fails to be a dual pair. -/
theorem exists_dualPair_not_isDualPair_metaplecticPreimage :
    ∃ (S : Type) (_ : CommGroup S) (P : DualPair S) (c : TwoCocycle S),
      (∀ x y z : S, c (x * y) z = c x z * c y z) ∧
      (∀ x y z : S, c x (y * z) = c x y * c x z) ∧
      ¬ IsDualPair (P.left.comap (mpProj c)) (P.right.comap (mpProj c)) := by
  let cFun : Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2) → ℂˣ :=
    fun x y ↦ if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd y).2 = 1
      then (-1 : ℂˣ) else 1
  have hcL : ∀ x y z, cFun (x * y) z = cFun x z * cFun y z := by
    intro x y z
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = y :=
      ⟨Multiplicative.toAdd y, rfl⟩
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = z :=
      ⟨Multiplicative.toAdd z, rfl⟩
    have zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    dsimp only [cFun]
    rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases y₁ with rfl | rfl <;>
      rcases zmod2_cases z₂ with rfl | rfl <;> simp [h11, h01]
  have hcR : ∀ x y z, cFun x (y * z) = cFun x y * cFun x z := by
    intro x y z
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = x :=
      ⟨Multiplicative.toAdd x, rfl⟩
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = y :=
      ⟨Multiplicative.toAdd y, rfl⟩
    obtain ⟨⟨z₁, z₂⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = z :=
      ⟨Multiplicative.toAdd z, rfl⟩
    have zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    dsimp only [cFun]
    rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    rcases zmod2_cases x₁ with rfl | rfl <;> rcases zmod2_cases y₂ with rfl | rfl <;>
      rcases zmod2_cases z₂ with rfl | rfl <;> simp [h11, h01]
  let c : TwoCocycle (Multiplicative (ZMod 2 × ZMod 2)) :=
    { toFun := cFun
      one_left' := fun y ↦ by simp [cFun]
      one_right' := fun x ↦ by simp [cFun]
      cocycle' := fun x y z ↦ by
        rw [hcL x y z, hcR x y z]
        ac_rfl }
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), inferInstance,
    DualPair.centerTopPair (Multiplicative (ZMod 2 × ZMod 2)), c, hcL, hcR, ?_⟩
  apply not_isDualPair_comap_mpProj_of_asymmetric_cocycle
    (isDualPair_center_top (Multiplicative (ZMod 2 × ZMod 2))) c
  refine ⟨Multiplicative.ofAdd (1, 0), ?_, Multiplicative.ofAdd (0, 1), trivial, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro g
    exact mul_comm g _
  · simp [c, cFun]

end DualPairsAndSeesaw

/-! ### 2. Coinvariant and Intertwining Seesaw on Ambient Dual Pairs -/

section AmbientSeesawBridge

variable {S k Ω U₁ U₂ : Type*} [Group S] [CommRing k]
  [AddCommGroup Ω] [Module k Ω] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup U₂] [Module k U₂]

/-- Members of an ambient dual pair induce commuting representations on any `S`-module `Ω`. -/
theorem DualPair.commute_rep (P : DualPair S) (ω : Representation k S Ω)
    (g : P.left) (h : P.right) :
    Commute ((ω.comp P.left.subtype) g) ((ω.comp P.right.subtype) h) :=
  (P.commute g.2 h.2).map ω

/-- **Ambient Coinvariant Seesaw Isomorphism** attached to a bundled `SeesawPair S` and an
ambient representation `ω` of `S`. -/
noncomputable def SeesawPair.coinvEquiv (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂) :
    Representation.Coinvariants
        (Representation.tprod
          ((bigThetaCoinv ((ω.comp D.upper.left.subtype).comp (Subgroup.inclusion D.left_le))
            (ω.comp D.lower.right.subtype)
            (fun g₁ h₁ ↦ (D.lower.commute g₁.2 h₁.2).map ω) π₁).comp
            (Subgroup.inclusion D.right_le)) σ₂) ≃ₗ[k]
      Representation.Coinvariants
        (Representation.tprod
          ((bigThetaCoinv ((ω.comp D.lower.right.subtype).comp (Subgroup.inclusion D.right_le))
            (ω.comp D.upper.left.subtype)
            (fun h₂ g₂ ↦ ((D.upper.commute g₂.2 h₂.2).map ω).symm) σ₂).comp
            (Subgroup.inclusion D.left_le)) π₁) :=
  seesawCoinvEquiv (Subgroup.inclusion D.left_le) (Subgroup.inclusion D.right_le)
    (ω.comp D.upper.left.subtype) (ω.comp D.lower.right.subtype)
    (fun g₁ h₁ ↦ (D.lower.commute g₁.2 h₁.2).map ω)
    (fun g₂ h₂ ↦ (D.upper.commute g₂.2 h₂.2).map ω) π₁ σ₂

@[simp]
theorem SeesawPair.coinvEquiv_apply_mk (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂)
    (v : Ω) (u₁ : U₁) (u₂ : U₂) :
    D.coinvEquiv ω π₁ σ₂
        (Representation.Coinvariants.mk _
          (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₁) ⊗ₜ[k] u₂)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₂) ⊗ₜ[k] u₁) :=
  seesawCoinvEquiv_apply_mk _ _ _ _ _ _ π₁ σ₂ v u₁ u₂

@[simp]
theorem SeesawPair.coinvEquiv_symm_apply_mk (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂)
    (v : Ω) (u₁ : U₁) (u₂ : U₂) :
    (D.coinvEquiv ω π₁ σ₂).symm
        (Representation.Coinvariants.mk _
          (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₂) ⊗ₜ[k] u₁)) =
      Representation.Coinvariants.mk _
        (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₁) ⊗ₜ[k] u₂) :=
  seesawCoinvEquiv_symm_apply_mk _ _ _ _ _ _ π₁ σ₂ v u₁ u₂

/-- **Ambient Dual-Intertwining Seesaw Isomorphism** attached to a bundled `SeesawPair S` and
an ambient representation `ω` of `S`. -/
noncomputable def SeesawPair.dualIntertwiningEquiv (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂) :
    Representation.IntertwiningMap
        ((bigThetaCoinv ((ω.comp D.upper.left.subtype).comp (Subgroup.inclusion D.left_le))
          (ω.comp D.lower.right.subtype)
          (fun g₁ h₁ ↦ (D.lower.commute g₁.2 h₁.2).map ω) π₁).comp
          (Subgroup.inclusion D.right_le)) σ₂.dual ≃ₗ[k]
      Representation.IntertwiningMap
        ((bigThetaCoinv ((ω.comp D.lower.right.subtype).comp (Subgroup.inclusion D.right_le))
          (ω.comp D.upper.left.subtype)
          (fun h₂ g₂ ↦ ((D.upper.commute g₂.2 h₂.2).map ω).symm) σ₂).comp
          (Subgroup.inclusion D.left_le)) π₁.dual :=
  seesawDualIntertwiningEquiv (Subgroup.inclusion D.left_le) (Subgroup.inclusion D.right_le)
    (ω.comp D.upper.left.subtype) (ω.comp D.lower.right.subtype)
    (fun g₁ h₁ ↦ (D.lower.commute g₁.2 h₁.2).map ω)
    (fun g₂ h₂ ↦ (D.upper.commute g₂.2 h₂.2).map ω) π₁ σ₂

@[simp]
theorem SeesawPair.dualIntertwiningEquiv_apply (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂)
    (Φ : Representation.IntertwiningMap
      ((bigThetaCoinv ((ω.comp D.upper.left.subtype).comp (Subgroup.inclusion D.left_le))
        (ω.comp D.lower.right.subtype)
        (fun g₁ h₁ ↦ (D.lower.commute g₁.2 h₁.2).map ω) π₁).comp
        (Subgroup.inclusion D.right_le)) σ₂.dual)
    (v : Ω) (u₂ : U₂) (u₁ : U₁) :
    D.dualIntertwiningEquiv ω π₁ σ₂ Φ
        (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₂)) u₁ =
      Φ (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₁)) u₂ :=
  seesawDualIntertwiningEquiv_apply _ _ _ _ _ _ π₁ σ₂ Φ v u₂ u₁

@[simp]
theorem SeesawPair.dualIntertwiningEquiv_symm_apply (D : SeesawPair S) (ω : Representation k S Ω)
    (π₁ : Representation k D.lower.left U₁) (σ₂ : Representation k D.upper.right U₂)
    (Ψ : Representation.IntertwiningMap
      ((bigThetaCoinv ((ω.comp D.lower.right.subtype).comp (Subgroup.inclusion D.right_le))
        (ω.comp D.upper.left.subtype)
        (fun h₂ g₂ ↦ ((D.upper.commute g₂.2 h₂.2).map ω).symm) σ₂).comp
        (Subgroup.inclusion D.left_le)) π₁.dual)
    (v : Ω) (u₁ : U₁) (u₂ : U₂) :
    (D.dualIntertwiningEquiv ω π₁ σ₂).symm Ψ
        (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₁)) u₂ =
      Ψ (Representation.Coinvariants.mk _ (v ⊗ₜ[k] u₂)) u₁ :=
  seesawDualIntertwiningEquiv_symm_apply _ _ _ _ _ _ π₁ σ₂ Ψ v u₁ u₂

end AmbientSeesawBridge

/-! ### 3. Unitary Orthogonal-Sum Howe Seesaw and Kudla Splitting Compatibility -/

section UnitaryOrthSumHoweSeesaw

/-- Canonical `E`-linear distribution equivalence `(V₁ × V₂) ⊗_E W ≃ₗ[E] (V₁ ⊗_E W) × (V₂ ⊗_E W)`.
-/
def orthSumTensorEquiv (E V₁ V₂ W : Type*) [CommSemiring E] [AddCommMonoid V₁] [Module E V₁]
    [AddCommMonoid V₂] [Module E V₂] [AddCommMonoid W] [Module E W] :
    (V₁ × V₂) ⊗[E] W ≃ₗ[E] (V₁ ⊗[E] W) × (V₂ ⊗[E] W) :=
  TensorProduct.prodLeft E E V₁ V₂ W

section SesqOrthSumEmbed

variable {F E V₁ V₂ W : Type*} [CommRing F] [CommRing E] [Algebra F E] [StarRing E]
  [AddCommGroup V₁] [Module F V₁] [Module E V₁] [IsScalarTower F E V₁]
  [AddCommGroup V₂] [Module F V₂] [Module E V₂] [IsScalarTower F E V₂]
  [AddCommGroup W] [Module E W]

/-- Orthogonal direct sum of nondegenerate sesquilinear forms is nondegenerate. -/
theorem nondegenerate_orthSumSesq {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate) :
    (LinearMap.orthSumSesq hV₁ hV₂).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext
    · exact hnd₁.1 x.1 fun y₁ ↦ by simpa [LinearMap.orthSumSesq_apply] using hx (y₁, 0)
    · exact hnd₂.1 x.2 fun y₂ ↦ by simpa [LinearMap.orthSumSesq_apply] using hx (0, y₂)
  · ext
    · exact hnd₁.2 y.1 fun x₁ ↦ by simpa [LinearMap.orthSumSesq_apply] using hy (x₁, 0)
    · exact hnd₂.2 y.2 fun x₂ ↦ by simpa [LinearMap.orthSumSesq_apply] using hy (0, x₂)

omit [StarRing E] in
@[simp]
theorem orthSumTensorEquiv_tmul (v₁ : V₁) (v₂ : V₂) (w : W) :
    orthSumTensorEquiv E V₁ V₂ W ((v₁, v₂) ⊗ₜ[E] w) = (v₁ ⊗ₜ[E] w, v₂ ⊗ₜ[E] w) :=
  TensorProduct.prodLeft_tmul E E V₁ V₂ W v₁ v₂ w

theorem tensorSesqForm_orthSumTensorEquiv (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E)
    (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) (x y : (V₁ × V₂) ⊗[E] W) :
    tensorSesqForm (LinearMap.orthSumSesq hV₁ hV₂) hW x y =
      LinearMap.orthSumSesq (tensorSesqForm hV₁ hW) (tensorSesqForm hV₂ hW)
        (orthSumTensorEquiv E V₁ V₂ W x) (orthSumTensorEquiv E V₁ V₂ W y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul v w =>
      induction y using TensorProduct.inductionOn with
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul v' w' =>
          rcases v with ⟨v₁, v₂⟩
          rcases v' with ⟨v₁', v₂'⟩
          simp [tensorSesqForm_tmul, LinearMap.orthSumSesq_apply, add_mul]

theorem traceSympForm_orthSumTensorEquiv (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (x y : (V₁ × V₂) ⊗[E] W) :
    traceSympForm tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW x y =
      orthSumBilin (traceSympForm tr hstar hV₁ hW) (traceSympForm tr hstar hV₂ hW)
        (orthSumTensorEquiv E V₁ V₂ W x) (orthSumTensorEquiv E V₁ V₂ W y) := by
  rw [traceSympForm_apply, tensorSesqForm_orthSumTensorEquiv]
  simp [traceSympForm_apply, LinearMap.orthSumSesq_apply, map_add]

/-- Group isomorphism identifying `Sp((V₁ ⊕ V₂) ⊗_E W)` with `Sp((V₁ ⊗_E W) ⊕ (V₂ ⊗_E W))`. -/
def orthSumSympEquiv (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    sympIsometrySubgroup (traceSympForm tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW) ≃*
      sympIsometrySubgroup
        (orthSumBilin (traceSympForm tr hstar hV₁ hW) (traceSympForm tr hstar hV₂ hW)) :=
  sympIsometrySubgroupCongr _ _ ((orthSumTensorEquiv E V₁ V₂ W).restrictScalars F)
    (fun x y ↦ by
      simpa only [LinearEquiv.restrictScalars_apply] using
        (traceSympForm_orthSumTensorEquiv tr hstar hV₁ hV₂ hW x y).symm)

@[simp]
theorem orthSumSympEquiv_apply_tensor (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (g : sympIsometrySubgroup (traceSympForm tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW))
    (y : (V₁ × V₂) ⊗[E] W) :
    (orthSumSympEquiv tr hstar hV₁ hV₂ hW g).1 (orthSumTensorEquiv E V₁ V₂ W y) =
      orthSumTensorEquiv E V₁ V₂ W (g.1 y) := by
  simp [orthSumSympEquiv, LinearEquiv.restrictScalars_apply]

omit [StarRing E] in
private theorem symp_orthSum_eq_of_tmul
    {ω₁ : LinearMap.BilinForm F (V₁ ⊗[E] W)} {ω₂ : LinearMap.BilinForm F (V₂ ⊗[E] W)}
    {g₁ g₂ : sympIsometrySubgroup (orthSumBilin ω₁ ω₂)}
    (h : ∀ (v₁ : V₁) (v₂ : V₂) (w : W),
      g₁.1 (orthSumTensorEquiv E V₁ V₂ W ((v₁, v₂) ⊗ₜ[E] w)) =
        g₂.1 (orthSumTensorEquiv E V₁ V₂ W ((v₁, v₂) ⊗ₜ[E] w))) :
    g₁ = g₂ := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := (orthSumTensorEquiv E V₁ V₂ W).surjective x
  induction y using TensorProduct.inductionOn with
  | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]
  | tmul v w => exact h v.1 v.2 w

/-- Product-unitary embedding `U(V₁, hV₁) × U(V₂, hV₂) →* U(V₁ × V₂, hV₁ ⊕ hV₂)`. -/
def orthSumUnitaryEmbed (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) :
    hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup →*
      (LinearMap.orthSumSesq hV₁ hV₂).unitaryIsometrySubgroup where
  toFun p := ⟨p.1.1.prodCongr p.2.1,
    LinearMap.prodCongr_mem_unitaryIsometrySubgroup_orthSumSesq p.1.2 p.2.2⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := Subtype.ext <| LinearEquiv.ext fun ⟨_, _⟩ ↦ rfl

@[simp]
theorem orthSumUnitaryEmbed_apply (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E)
    (p : hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup) (v : V₁ × V₂) :
    (orthSumUnitaryEmbed hV₁ hV₂ p).1 v = (p.1.1 v.1, p.2.1 v.2) := by rfl

theorem orthSumUnitaryEmbed_injective (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E)
    (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) : Function.Injective (orthSumUnitaryEmbed hV₁ hV₂) := by
  rintro ⟨g₁, g₂⟩ ⟨g₁', g₂'⟩ h
  ext x
  · exact congrArg (fun k : (LinearMap.orthSumSesq hV₁ hV₂).unitaryIsometrySubgroup ↦
      (k.1 (x, 0)).1) h
  · exact congrArg (fun k : (LinearMap.orthSumSesq hV₁ hV₂).unitaryIsometrySubgroup ↦
      (k.1 (0, x)).2) h

/-- Block embedding of `U(V₁) × U(V₂)` into `Sp((V₁ ⊕ V₂) ⊗_E W)`. -/
def blockLeftDualEmbed (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup →*
      sympIsometrySubgroup (traceSympForm tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW) :=
  (leftDualEmbed tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW).comp
    (orthSumUnitaryEmbed hV₁ hV₂)

/-- Product embedding of `U(W) × U(W)` into `Sp((V₁ ⊕ V₂) ⊗_E W)` acting separately on `V₁ ⊗ W`
and `V₂ ⊗ W`. -/
def prodRightDualEmbed (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    hW.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup →*
      sympIsometrySubgroup (traceSympForm tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW) :=
  (orthSumSympEquiv tr hstar hV₁ hV₂ hW).symm.toMonoidHom.comp
    ((sympProdEmbed (traceSympForm tr hstar hV₁ hW) (traceSympForm tr hstar hV₂ hW)).comp
      (MonoidHom.prodMap (rightDualEmbed tr hstar hV₁ hW) (rightDualEmbed tr hstar hV₂ hW)))

theorem orthSumSympEquiv_blockLeftDualEmbed (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (p : hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup) :
    orthSumSympEquiv tr hstar hV₁ hV₂ hW
        (blockLeftDualEmbed tr hstar hV₁ hV₂ hW p) =
      sympProdEmbed (traceSympForm tr hstar hV₁ hW) (traceSympForm tr hstar hV₂ hW)
        (leftDualEmbed tr hstar hV₁ hW p.1, leftDualEmbed tr hstar hV₂ hW p.2) := by
  refine symp_orthSum_eq_of_tmul fun v₁ v₂ w ↦ ?_
  rw [orthSumSympEquiv_apply_tensor]
  simp [blockLeftDualEmbed, leftDualEmbed_tmul, sympProdEmbed_apply]

theorem orthSumSympEquiv_prodRightDualEmbed (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (q : hW.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) :
    orthSumSympEquiv tr hstar hV₁ hV₂ hW
        (prodRightDualEmbed tr hstar hV₁ hV₂ hW q) =
      sympProdEmbed (traceSympForm tr hstar hV₁ hW) (traceSympForm tr hstar hV₂ hW)
        (rightDualEmbed tr hstar hV₁ hW q.1, rightDualEmbed tr hstar hV₂ hW q.2) := by
  rcases q with ⟨q₁, q₂⟩
  simp [prodRightDualEmbed]

theorem prodRightDualEmbed_diag (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (h : hW.unitaryIsometrySubgroup) :
    prodRightDualEmbed tr hstar hV₁ hV₂ hW (h, h) =
      rightDualEmbed tr hstar (LinearMap.orthSumSesq hV₁ hV₂) hW h := by
  apply (orthSumSympEquiv tr hstar hV₁ hV₂ hW).injective
  rw [orthSumSympEquiv_prodRightDualEmbed]
  refine symp_orthSum_eq_of_tmul fun v₁ v₂ w ↦ ?_
  rw [orthSumSympEquiv_apply_tensor]
  simp [rightDualEmbed_tmul, sympProdEmbed_apply]

theorem commute_blockLeftDualEmbed_prodRightDualEmbed (tr : E →ₗ[F] F)
    (hstar : ∀ a : F, star (algebraMap F E a) = algebraMap F E a)
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (p : hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup)
    (q : hW.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) :
    Commute (blockLeftDualEmbed tr hstar hV₁ hV₂ hW p)
      (prodRightDualEmbed tr hstar hV₁ hV₂ hW q) := by
  rw [Commute, SemiconjBy]
  apply (orthSumSympEquiv tr hstar hV₁ hV₂ hW).injective
  rw [map_mul, map_mul, orthSumSympEquiv_blockLeftDualEmbed, orthSumSympEquiv_prodRightDualEmbed]
  have h1 := commute_leftDualEmbed_rightDualEmbed tr hstar hV₁ hW p.1 q.1
  have h2 := commute_leftDualEmbed_rightDualEmbed tr hstar hV₂ hW p.2 q.2
  rw [← map_mul, ← map_mul]
  exact congrArg (sympProdEmbed _ _) (Prod.ext h1.eq h2.eq)

end SesqOrthSumEmbed

section UnitarySeesawCentralizers

variable {F E V₁ V₂ W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup V₁] [Module F V₁] [Module E V₁] [IsScalarTower F E V₁]
  [AddCommGroup V₂] [Module F V₂] [Module E V₂] [IsScalarTower F E V₂]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

private def unitaryNegOne {V : Type*} [AddCommGroup V] [Module E V] (hV : V →ₗ⋆[E] V →ₗ[E] E) :
    hV.unitaryIsometrySubgroup :=
  ⟨LinearEquiv.neg E, fun x y ↦ by simp⟩

omit [Module F W] [IsScalarTower F E W] in
/-- **Left-to-right mutual centralizer for orthogonal sums (unconditional on dimension)**:
the centralizer of `U(V₁) × U(V₂)` inside `Sp((V₁ ⊕ V₂) ⊗_E W)` equals `U(W) × U(W)`. -/
theorem centralizer_blockLeftDualEmbed_eq_prodRightDualEmbed
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) [FiniteDimensional E V₁]
    [FiniteDimensional E V₂] {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    {ε : E} (hhV₁ : ∀ x y : V₁, star (hV₁ x y) = ε * hV₁ y x)
    (hhV₂ : ∀ x y : V₂, star (hV₂ x y) = ε * hV₂ y x) (hε : star ε * ε = 1)
    (hndV₁ : hV₁.Nondegenerate) (hndV₂ : hV₂.Nondegenerate) (hW : W →ₗ⋆[E] W →ₗ[E] E) :
    Subgroup.centralizer
        (Set.range (blockLeftDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW)) =
      (prodRightDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  let e := orthSumSympEquiv Q.tr Q.star_algebraMap hV₁ hV₂ hW
  let ω₁ := traceSympForm Q.tr Q.star_algebraMap hV₁ hW
  let ω₂ := traceSympForm Q.tr Q.star_algebraMap hV₂ hW
  refine le_antisymm ?_ (fun _ ⟨q, hq⟩ _ ⟨p, hp⟩ ↦
    hq ▸ hp ▸ (commute_blockLeftDualEmbed_prodRightDualEmbed
      Q.tr Q.star_algebraMap hV₁ hV₂ hW p q).eq)
  intro g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hsign : e (blockLeftDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW (unitaryNegOne hV₁, 1)) =
      sympSignInvolution ω₁ ω₂ := by
    rw [orthSumSympEquiv_blockLeftDualEmbed]
    refine symp_orthSum_eq_of_tmul fun v₁ v₂ w ↦ ?_
    simp [sympProdEmbed_apply, sympSignInvolution_apply, leftDualEmbed_tmul, unitaryNegOne,
      TensorProduct.neg_tmul]
  have hcomm_sign : Commute (e g) (sympSignInvolution ω₁ ω₂) := by
    rw [← hsign]
    exact (Commute.symm (hg _ ⟨(unitaryNegOne hV₁, 1), rfl⟩)).map e.toMonoidHom
  obtain ⟨⟨k₁, k₂⟩, hk⟩ := (mem_range_sympProdEmbed_iff_commute_involution ω₁ ω₂ (e g)).mpr
    hcomm_sign
  have hk1 :
      k₁ ∈ Subgroup.centralizer (Set.range (leftDualEmbed Q.tr Q.star_algebraMap hV₁ hW)) := by
    rintro _ ⟨u₁, rfl⟩
    have hpt := congrArg e (hg _ ⟨(u₁, 1), rfl⟩)
    rw [map_mul, map_mul, orthSumSympEquiv_blockLeftDualEmbed, ← hk, ← map_mul, ← map_mul] at hpt
    exact congrArg Prod.fst (sympProdEmbed_injective ω₁ ω₂ hpt)
  have hk2 :
      k₂ ∈ Subgroup.centralizer (Set.range (leftDualEmbed Q.tr Q.star_algebraMap hV₂ hW)) := by
    rintro _ ⟨u₂, rfl⟩
    have hpt := congrArg e (hg _ ⟨(1, u₂), rfl⟩)
    rw [map_mul, map_mul, orthSumSympEquiv_blockLeftDualEmbed, ← hk, ← map_mul, ← map_mul] at hpt
    exact congrArg Prod.snd (sympProdEmbed_injective ω₁ ω₂ hpt)
  rw [centralizer_leftDualEmbed_eq_rightDualEmbed Q h2 hhV₁ hε hndV₁ hW] at hk1
  rw [centralizer_leftDualEmbed_eq_rightDualEmbed Q h2 hhV₂ hε hndV₂ hW] at hk2
  obtain ⟨h₁, hh₁⟩ := hk1
  obtain ⟨h₂, hh₂⟩ := hk2
  refine ⟨(h₁, h₂), e.injective ?_⟩
  rw [orthSumSympEquiv_prodRightDualEmbed, ← hk, hh₁, hh₂]

omit [Module F W] [IsScalarTower F E W] in
/-- **Right-to-left mutual centralizer for orthogonal sums (unconditional on dimension)**:
the centralizer of `U(W) × U(W)` inside `Sp((V₁ ⊕ V₂) ⊗_E W)` equals `U(V₁) × U(V₂)`. -/
theorem centralizer_prodRightDualEmbed_eq_blockLeftDualEmbed
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E)
    (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    {ε : E} (hhW : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1)
    (hndW : hW.Nondegenerate) :
    Subgroup.centralizer
        (Set.range (prodRightDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW)) =
      (blockLeftDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  let e := orthSumSympEquiv Q.tr Q.star_algebraMap hV₁ hV₂ hW
  let ω₁ := traceSympForm Q.tr Q.star_algebraMap hV₁ hW
  let ω₂ := traceSympForm Q.tr Q.star_algebraMap hV₂ hW
  refine le_antisymm ?_ (fun _ ⟨p, hp⟩ _ ⟨q, hq⟩ ↦
    hp ▸ hq ▸ (commute_blockLeftDualEmbed_prodRightDualEmbed
      Q.tr Q.star_algebraMap hV₁ hV₂ hW p q).symm.eq)
  intro g hg
  rw [Subgroup.mem_centralizer_iff] at hg
  have hsign : e (prodRightDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW (unitaryNegOne hW, 1)) =
      sympSignInvolution ω₁ ω₂ := by
    rw [orthSumSympEquiv_prodRightDualEmbed]
    refine symp_orthSum_eq_of_tmul fun v₁ v₂ w ↦ ?_
    simp [sympProdEmbed_apply, sympSignInvolution_apply, rightDualEmbed_tmul, unitaryNegOne,
      TensorProduct.tmul_neg]
  have hcomm_sign : Commute (e g) (sympSignInvolution ω₁ ω₂) := by
    rw [← hsign]
    exact (Commute.symm (hg _ ⟨(unitaryNegOne hW, 1), rfl⟩)).map e.toMonoidHom
  obtain ⟨⟨k₁, k₂⟩, hk⟩ := (mem_range_sympProdEmbed_iff_commute_involution ω₁ ω₂ (e g)).mpr
    hcomm_sign
  have hk1 :
      k₁ ∈ Subgroup.centralizer (Set.range (rightDualEmbed Q.tr Q.star_algebraMap hV₁ hW)) := by
    rintro _ ⟨h₁, rfl⟩
    have hpt := congrArg e (hg _ ⟨(h₁, 1), rfl⟩)
    rw [map_mul, map_mul, orthSumSympEquiv_prodRightDualEmbed, ← hk, ← map_mul, ← map_mul] at hpt
    exact congrArg Prod.fst (sympProdEmbed_injective ω₁ ω₂ hpt)
  have hk2 :
      k₂ ∈ Subgroup.centralizer (Set.range (rightDualEmbed Q.tr Q.star_algebraMap hV₂ hW)) := by
    rintro _ ⟨h₂, rfl⟩
    have hpt := congrArg e (hg _ ⟨(1, h₂), rfl⟩)
    rw [map_mul, map_mul, orthSumSympEquiv_prodRightDualEmbed, ← hk, ← map_mul, ← map_mul] at hpt
    exact congrArg Prod.snd (sympProdEmbed_injective ω₁ ω₂ hpt)
  rw [centralizer_rightDualEmbed_eq_leftDualEmbed Q h2 hV₁ hhW hε hndW] at hk1
  rw [centralizer_rightDualEmbed_eq_leftDualEmbed Q h2 hV₂ hhW hε hndW] at hk2
  obtain ⟨u₁, hu₁⟩ := hk1
  obtain ⟨u₂, hu₂⟩ := hk2
  refine ⟨(u₁, u₂), e.injective ?_⟩
  rw [orthSumSympEquiv_blockLeftDualEmbed, ← hk, hu₁, hu₂]

omit [Module F W] [IsScalarTower F E W] in
/-- Bundled single unitary dual pair `(U(V), U(W))` inside `Sp(V ⊗_E W)`. -/
theorem isDualPair_leftDualEmbed_rightDualEmbed (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    [FiniteDimensional E V₁] [FiniteDimensional E W]
    {hV : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E} {ε₁ ε₂ : E}
    (hhV : ∀ x y : V₁, star (hV x y) = ε₁ * hV y x) (hε₁ : star ε₁ * ε₁ = 1)
    (hhW : ∀ x y : W, star (hW x y) = ε₂ * hW y x) (hε₂ : star ε₂ * ε₂ = 1)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    IsDualPair (leftDualEmbed Q.tr Q.star_algebraMap hV hW).range
      (rightDualEmbed Q.tr Q.star_algebraMap hV hW).range :=
  ⟨centralizer_leftDualEmbed_eq_rightDualEmbed Q h2 hhV hε₁ hndV hW,
    centralizer_rightDualEmbed_eq_leftDualEmbed Q h2 hV hhW hε₂ hndW⟩

omit [Module F W] [IsScalarTower F E W] in
/-- The pair `(U(V₁) × U(V₂), U(W) × U(W))` forms a dual pair inside `Sp((V₁ ⊕ V₂) ⊗_E W)`. -/
theorem isDualPair_blockLeftDualEmbed_prodRightDualEmbed (Q : QuadraticStarExtension F E)
    (h2 : (2 : F) ≠ 0) [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E W]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}
    {ε₁ ε₂ : E} (hhV₁ : ∀ x y : V₁, star (hV₁ x y) = ε₁ * hV₁ y x)
    (hhV₂ : ∀ x y : V₂, star (hV₂ x y) = ε₁ * hV₂ y x) (hε₁ : star ε₁ * ε₁ = 1)
    (hhW : ∀ x y : W, star (hW x y) = ε₂ * hW y x) (hε₂ : star ε₂ * ε₂ = 1)
    (hndV₁ : hV₁.Nondegenerate) (hndV₂ : hV₂.Nondegenerate) (hndW : hW.Nondegenerate) :
    IsDualPair (blockLeftDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range
      (prodRightDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range :=
  ⟨centralizer_blockLeftDualEmbed_eq_prodRightDualEmbed
      Q h2 hhV₁ hhV₂ hε₁ hndV₁ hndV₂ hW,
    centralizer_prodRightDualEmbed_eq_blockLeftDualEmbed
      Q h2 hV₁ hV₂ hhW hε₂ hndW⟩

/-- **Canonical Unitary Orthogonal-Sum Seesaw Pair**: links the dual pair
`(U(V₁) × U(V₂), U(W) × U(W))` (`lower`) to `(U(V₁ ⊕ V₂), Δ U(W))` (`upper`) inside
`Sp((V₁ ⊕ V₂) ⊗_E W)` without nontriviality side conditions. -/
def unitaryOrthSumSeesawPair (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    [FiniteDimensional E V₁] [FiniteDimensional E V₂] [FiniteDimensional E W]
    (hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E) (hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E) (hW : W →ₗ⋆[E] W →ₗ[E] E)
    {ε₁ ε₂ : E} (hhV₁ : ∀ x y : V₁, star (hV₁ x y) = ε₁ * hV₁ y x)
    (hhV₂ : ∀ x y : V₂, star (hV₂ x y) = ε₁ * hV₂ y x) (hε₁ : star ε₁ * ε₁ = 1)
    (hhW : ∀ x y : W, star (hW x y) = ε₂ * hW y x) (hε₂ : star ε₂ * ε₂ = 1)
    (hndV₁ : hV₁.Nondegenerate) (hndV₂ : hV₂.Nondegenerate) (hndW : hW.Nondegenerate) :
    SeesawPair
      (sympIsometrySubgroup (traceSympForm Q.tr Q.star_algebraMap
        (LinearMap.orthSumSesq hV₁ hV₂) hW)) where
  lower :=
    { left := (blockLeftDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range
      right := (prodRightDualEmbed Q.tr Q.star_algebraMap hV₁ hV₂ hW).range
      centralizer_left_eq := (isDualPair_blockLeftDualEmbed_prodRightDualEmbed
        Q h2 hhV₁ hhV₂ hε₁ hhW hε₂ hndV₁ hndV₂ hndW).1
      centralizer_right_eq := (isDualPair_blockLeftDualEmbed_prodRightDualEmbed
        Q h2 hhV₁ hhV₂ hε₁ hhW hε₂ hndV₁ hndV₂ hndW).2 }
  upper :=
    { left := (leftDualEmbed Q.tr Q.star_algebraMap (LinearMap.orthSumSesq hV₁ hV₂) hW).range
      right := (rightDualEmbed Q.tr Q.star_algebraMap (LinearMap.orthSumSesq hV₁ hV₂) hW).range
      centralizer_left_eq := (isDualPair_leftDualEmbed_rightDualEmbed Q h2
        (fun x y ↦ by simp [LinearMap.orthSumSesq_apply, hhV₁ x.1 y.1, hhV₂ x.2 y.2, mul_add])
        hε₁ hhW hε₂ (nondegenerate_orthSumSesq hndV₁ hndV₂) hndW).1
      centralizer_right_eq := (isDualPair_leftDualEmbed_rightDualEmbed Q h2
        (fun x y ↦ by simp [LinearMap.orthSumSesq_apply, hhV₁ x.1 y.1, hhV₂ x.2 y.2, mul_add])
        hε₁ hhW hε₂ (nondegenerate_orthSumSesq hndV₁ hndV₂) hndW).2 }
  left_le := by
    rintro _ ⟨p, rfl⟩
    exact ⟨orthSumUnitaryEmbed hV₁ hV₂ p, rfl⟩

end UnitarySeesawCentralizers

/-- Product of Kudla splitting characters adds parity indices. -/
theorem isSplittingChar_mul {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    {ωEF : Fˣ →* ℂˣ} {m₁ m₂ : ℕ} {χ₁ χ₂ : Eˣ →* ℂˣ}
    (h₁ : IsSplittingChar ωEF m₁ χ₁) (h₂ : IsSplittingChar ωEF m₂ χ₂) :
    IsSplittingChar ωEF (m₁ + m₂) (χ₁ * χ₂) := fun a ↦ by
  simp only [MonoidHom.mul_apply, h₁ a, h₂ a, pow_add]

section KudlaSplittingOrthSum

variable {F E V₁ V₂ W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
  [AddCommGroup W] [Module E W]

/-- Determinant multiplicativity under orthogonal-sum embedding:
`det (g₁ ⊕ g₂) = det g₁ * det g₂`. -/
theorem unitaryDetHom_orthSum [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    (p : hV₁.unitaryIsometrySubgroup × hV₂.unitaryIsometrySubgroup) :
    unitaryDetHom (nondegenerate_orthSumSesq hnd₁ hnd₂) (orthSumUnitaryEmbed hV₁ hV₂ p) =
      unitaryDetHom hnd₁ p.1 * unitaryDetHom hnd₂ p.2 := by
  apply Subtype.ext
  rw [coe_unitaryDetHom, Submonoid.coe_mul, coe_unitaryDetHom, coe_unitaryDetHom]
  change (p.1.1.prodCongr p.2.1).toLinearMap.det = p.1.1.toLinearMap.det * p.2.1.toLinearMap.det
  rw [LinearEquiv.coe_prodCongr, LinearMap.det_prodMap]

/-- The unitary Rao 2-cocycle multiplies across additive dimension splits `m₁ + m₂`. -/
theorem unitaryRaoCocycle_add_dim (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (m₁ m₂ : ℕ) {hW : W →ₗ⋆[E] W →ₗ[E] E}
    [FiniteDimensional E W] (hndW : hW.Nondegenerate) :
    unitaryRaoCocycle Q h2 ωEF (m₁ + m₂) hndW =
      unitaryRaoCocycle Q h2 ωEF m₁ hndW * unitaryRaoCocycle Q h2 ωEF m₂ hndW := by
  ext g₁ g₂
  simp only [unitaryRaoCocycle_apply, TwoCocycle.mul_apply, pow_add]

/-- Product of metaplectic central extensions `MetaplecticExt c₁ × MetaplecticExt c₂ →*
MetaplecticExt (c₁.comap fst * c₂.comap snd)`. -/
def mpSectionProd {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (c₁ : TwoCocycle G₁) (c₂ : TwoCocycle G₂) :
    MetaplecticExt c₁ × MetaplecticExt c₂ →*
      MetaplecticExt (c₁.comap (MonoidHom.fst G₁ G₂) * c₂.comap (MonoidHom.snd G₁ G₂)) where
  toFun p := ⟨(p.1.base, p.2.base), p.1.phase * p.2.phase⟩
  map_one' := MetaplecticExt.ext rfl (by simp [metaplecticExt_one_phase])
  map_mul' p q := MetaplecticExt.ext rfl <| by
    simp only [Prod.fst_mul, Prod.snd_mul, metaplecticExt_mul_phase, TwoCocycle.mul_apply,
      TwoCocycle.comap_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
    ac_rfl

@[simp]
theorem mpSectionProd_base {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (c₁ : TwoCocycle G₁) (c₂ : TwoCocycle G₂) (p : MetaplecticExt c₁ × MetaplecticExt c₂) :
    (mpSectionProd c₁ c₂ p).base = (p.1.base, p.2.base) := by rfl

@[simp]
theorem mpSectionProd_phase {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (c₁ : TwoCocycle G₁) (c₂ : TwoCocycle G₂) (p : MetaplecticExt c₁ × MetaplecticExt c₂) :
    (mpSectionProd c₁ c₂ p).phase = p.1.phase * p.2.phase := by rfl

/-- Diagonal Kudla splitting homomorphism for a split ambient space of dimension `m₁ + m₂`. -/
noncomputable def kudlaDiagSplittingHom (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {m₁ m₂ : ℕ} {χ₁ χ₂ : Eˣ →* ℂˣ}
    (hχ₁ : IsSplittingChar ωEF m₁ χ₁) (hχ₂ : IsSplittingChar ωEF m₂ χ₂)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} [FiniteDimensional E W] (hndW : hW.Nondegenerate) :
    hW.unitaryIsometrySubgroup →*
      MetaplecticExt (unitaryRaoCocycle Q h2 ωEF (m₁ + m₂) hndW) where
  toFun g := ⟨g, (kudlaSplitFactor Q χ₁ hndW g)⁻¹ * (kudlaSplitFactor Q χ₂ hndW g)⁻¹⟩
  map_one' := MetaplecticExt.ext rfl (by simp)
  map_mul' g₁ g₂ := MetaplecticExt.ext rfl <| by
    simp only [metaplecticExt_mul_phase, unitaryRaoCocycle_add_dim, TwoCocycle.mul_apply,
      kudlaSplitFactor_mul Q h2 hχ₁ hndW g₁ g₂, kudlaSplitFactor_mul Q h2 hχ₂ hndW g₁ g₂,
      mul_inv_rev, inv_inv]
    ac_rfl

@[simp]
theorem kudlaDiagSplittingHom_apply (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {m₁ m₂ : ℕ} {χ₁ χ₂ : Eˣ →* ℂˣ}
    (hχ₁ : IsSplittingChar ωEF m₁ χ₁) (hχ₂ : IsSplittingChar ωEF m₂ χ₂)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} [FiniteDimensional E W] (hndW : hW.Nondegenerate)
    (g : hW.unitaryIsometrySubgroup) :
    kudlaDiagSplittingHom Q h2 hχ₁ hχ₂ hndW g =
      ⟨g, (kudlaSplitFactor Q χ₁ hndW g)⁻¹ * (kudlaSplitFactor Q χ₂ hndW g)⁻¹⟩ := by rfl

@[simp]
theorem mpProj_comp_kudlaDiagSplittingHom (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {m₁ m₂ : ℕ} {χ₁ χ₂ : Eˣ →* ℂˣ}
    (hχ₁ : IsSplittingChar ωEF m₁ χ₁) (hχ₂ : IsSplittingChar ωEF m₂ χ₂)
    {hW : W →ₗ⋆[E] W →ₗ[E] E} [FiniteDimensional E W] (hndW : hW.Nondegenerate) :
    (mpProj _).comp (kudlaDiagSplittingHom Q h2 hχ₁ hχ₂ hndW) = MonoidHom.id _ :=
  MonoidHom.ext fun _ ↦ mpProj_apply _ _

/-- Pullback of `unitaryRaoCocycle` on `U(V₁ ⊕ V₂)` to `U(V₁) × U(V₂)` evaluated at the two
orthogonal factors `(g₁, 1)` and `(1, g₂)`. -/
theorem unitaryRaoCocycle_orthSum_inl_inr (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (n : ℕ) [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    (g₁ : hV₁.unitaryIsometrySubgroup) (g₂ : hV₂.unitaryIsometrySubgroup) :
    unitaryRaoCocycle Q h2 ωEF n (nondegenerate_orthSumSesq hnd₁ hnd₂)
        (orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1)) (orthSumUnitaryEmbed hV₁ hV₂ (1, g₂)) =
      (ωEF (hilbert90BaseUnit Q h2 (unitaryDetHom hnd₁ g₁) (unitaryDetHom hnd₂ g₂))) ^ n := by
  rw [unitaryRaoCocycle_apply, unitaryDetHom_orthSum hnd₁ hnd₂, unitaryDetHom_orthSum hnd₁ hnd₂,
    map_one, map_one, mul_one, one_mul]

/-- Explicit orthogonal-sum splitting cocycle identity for `kudlaSplitFactor` on `U(V₁) × U(V₂)`
inside `U(V₁ ⊕ V₂)`. -/
theorem kudlaSplitFactor_orthSum_mul (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {n : ℕ} {χW : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF n χW)
    [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    (g₁ : hV₁.unitaryIsometrySubgroup) (g₂ : hV₂.unitaryIsometrySubgroup) :
    kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
        (orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂)) =
      kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1)) *
        kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (1, g₂)) *
        ((ωEF (hilbert90BaseUnit Q h2 (unitaryDetHom hnd₁ g₁) (unitaryDetHom hnd₂ g₂))) ^ n)⁻¹ := by
  have hmul : orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂) =
      orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1) * orthSumUnitaryEmbed hV₁ hV₂ (1, g₂) := by
    rw [← map_mul]; simp
  rw [hmul, kudlaSplitFactor_mul Q h2 hχ (nondegenerate_orthSumSesq hnd₁ hnd₂),
    unitaryRaoCocycle_orthSum_inl_inr]

/-- When `n = dim W` is even and `ωEF` is quadratic, `kudlaSplitFactor` is strictly multiplicative
across `U(V₁) × U(V₂)`. -/
theorem kudlaSplitFactor_orthSum_mul_of_even (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} (hsq : ∀ a : Fˣ, (ωEF a) ^ 2 = 1) {n : ℕ} (hn : Even n)
    {χW : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF n χW)
    [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    (g₁ : hV₁.unitaryIsometrySubgroup) (g₂ : hV₂.unitaryIsometrySubgroup) :
    kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
        (orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂)) =
      kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1)) *
        kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (1, g₂)) := by
  obtain ⟨k, rfl⟩ := hn
  rw [kudlaSplitFactor_orthSum_mul Q h2 hχ hnd₁ hnd₂ g₁ g₂, ← two_mul, pow_mul, hsq, one_pow,
    inv_one, mul_one]

/-- When either `det g₁ = 1` or `det g₂ = 1`, `kudlaSplitFactor` is strictly multiplicative across
`U(V₁) × U(V₂)`. -/
theorem kudlaSplitFactor_orthSum_mul_of_det_one (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {n : ℕ} {χW : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF n χW)
    [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    {g₁ : hV₁.unitaryIsometrySubgroup} {g₂ : hV₂.unitaryIsometrySubgroup}
    (hdet : unitaryDetHom hnd₁ g₁ = 1 ∨ unitaryDetHom hnd₂ g₂ = 1) :
    kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
        (orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂)) =
      kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1)) *
        kudlaSplitFactor Q χW (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (1, g₂)) := by
  rw [kudlaSplitFactor_orthSum_mul Q h2 hχ hnd₁ hnd₂ g₁ g₂]
  rcases hdet with h1 | h1
  · rw [h1, hilbert90BaseUnit_one_left, map_one, one_pow, inv_one, mul_one]
  · rw [h1, hilbert90BaseUnit_one_right, map_one, one_pow, inv_one, mul_one]

/-- Homomorphism compatibility of `kudlaSplittingHom` with orthogonal block decomposition. -/
theorem kudlaSplittingHom_orthSum_mul (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {n : ℕ} {χW : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF n χW)
    [FiniteDimensional E V₁] [FiniteDimensional E V₂]
    {hV₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {hV₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (hnd₁ : hV₁.Nondegenerate) (hnd₂ : hV₂.Nondegenerate)
    (g₁ : hV₁.unitaryIsometrySubgroup) (g₂ : hV₂.unitaryIsometrySubgroup) :
    kudlaSplittingHom Q h2 hχ (nondegenerate_orthSumSesq hnd₁ hnd₂)
        (orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂)) =
      kudlaSplittingHom Q h2 hχ (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1)) *
        kudlaSplittingHom Q h2 hχ (nondegenerate_orthSumSesq hnd₁ hnd₂)
          (orthSumUnitaryEmbed hV₁ hV₂ (1, g₂)) := by
  have hmul : orthSumUnitaryEmbed hV₁ hV₂ (g₁, g₂) =
      orthSumUnitaryEmbed hV₁ hV₂ (g₁, 1) * orthSumUnitaryEmbed hV₁ hV₂ (1, g₂) := by
    rw [← map_mul]; simp
  rw [hmul, map_mul]

end KudlaSplittingOrthSum

section FiniteFieldSeesawExamples

private def unitLineForm {E : Type*} [CommRing E] [StarRing E] (c : E) :
    E →ₗ⋆[E] E →ₗ[E] E where
  toFun x :=
    { toFun := fun y ↦ c * star x * y
      map_add' := fun y₁ y₂ ↦ by ring
      map_smul' := fun r y ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    simp only [star_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' r x := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply, star_mul]
    ring

private theorem unitLineForm_apply {E : Type*} [CommRing E] [StarRing E] (c x y : E) :
    unitLineForm c x y = c * star x * y := rfl

private theorem monoidHom_mpProj_ne_one {G : Type*} [Group G] {c : TwoCocycle G}
    {f : G →* MetaplecticExt c} (hf : (mpProj c).comp f = MonoidHom.id G)
    {g : G} (hg : g ≠ 1) : f ≠ 1 := by
  intro h1
  have hfg : ((mpProj c).comp f) g = ((mpProj c).comp 1) g :=
    congrArg (fun φ ↦ (mpProj c).comp φ g) h1
  rw [hf, MonoidHom.id_apply, MonoidHom.comp_apply, MonoidHom.one_apply,
    mpProj_apply, metaplecticExt_one_base] at hfg
  exact hg hfg

private theorem exists_unitLine_seesaw_strict_and_splitting_nontrivial
    {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {ωEF : Fˣ →* ℂˣ} {χ : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF 1 χ) :
    let hV : E →ₗ⋆[E] E →ₗ[E] E := unitLineForm Q.delta
    let hW : E →ₗ⋆[E] E →ₗ[E] E := unitLineForm (1 : E)
    ∃ (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
      (hhV : ∀ x y : E, star (hV x y) = (-1 : E) * hV y x)
      (hhW : ∀ x y : E, star (hW x y) = (1 : E) * hW y x),
      (unitaryOrthSumSeesawPair Q h2 hV hV hW hhV hhV
          (by rw [star_neg, star_one, neg_mul_neg, one_mul])
          hhW (by rw [star_one, one_mul]) hndV hndV hndW).lower.left <
        (unitaryOrthSumSeesawPair Q h2 hV hV hW hhV hhV
          (by rw [star_neg, star_one, neg_mul_neg, one_mul])
          hhW (by rw [star_one, one_mul]) hndV hndV hndW).upper.left ∧
      kudlaDiagSplittingHom Q h2 hχ hχ hndW ≠ 1 := by
  intro hV hW
  have hhV : ∀ x y : E, star (hV x y) = (-1 : E) * hV y x := fun x y ↦ by
    change star (unitLineForm Q.delta x y) = (-1 : E) * unitLineForm Q.delta y x
    rw [unitLineForm_apply, unitLineForm_apply, star_mul, star_mul, star_star, Q.star_delta]
    ring
  have hhW : ∀ x y : E, star (hW x y) = (1 : E) * hW y x := fun x y ↦ by
    change star (unitLineForm (1 : E) x y) = (1 : E) * unitLineForm (1 : E) y x
    rw [unitLineForm_apply, unitLineForm_apply, one_mul, one_mul, star_mul, star_star]
    ring
  have hndV : hV.Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hx1 := hx (1 : E)
      change unitLineForm Q.delta x 1 = 0 at hx1
      rw [unitLineForm_apply, mul_one, mul_eq_zero] at hx1
      rcases hx1 with hd | hs
      · exact False.elim (Q.delta_ne_zero hd)
      · exact star_eq_zero.mp hs
    · have hy1 := hy (1 : E)
      change unitLineForm Q.delta 1 y = 0 at hy1
      rw [unitLineForm_apply, star_one, mul_one, mul_eq_zero] at hy1
      rcases hy1 with hd | hy0
      · exact False.elim (Q.delta_ne_zero hd)
      · exact hy0
  have hndW : hW.Nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hx1 := hx (1 : E)
      change unitLineForm (1 : E) x 1 = 0 at hx1
      rw [unitLineForm_apply, one_mul, mul_one, star_eq_zero] at hx1
      exact hx1
    · have hy1 := hy (1 : E)
      change unitLineForm (1 : E) 1 y = 0 at hy1
      rw [unitLineForm_apply, star_one, one_mul, one_mul] at hy1
      exact hy1
  refine ⟨hndV, hndW, hhV, hhW, ?_, ?_⟩
  · let D := unitaryOrthSumSeesawPair Q h2 hV hV hW hhV hhV
      (by rw [star_neg, star_one, neg_mul_neg, one_mul])
      hhW (by rw [star_one, one_mul]) hndV hndV hndW
    refine lt_of_le_of_ne D.left_le ?_
    intro heq
    let swapV : (LinearMap.orthSumSesq hV hV).unitaryIsometrySubgroup :=
      ⟨LinearEquiv.prodComm E E E, fun x y ↦ by
        rw [LinearMap.orthSumSesq_apply, LinearMap.orthSumSesq_apply,
          LinearEquiv.prodComm_apply, LinearEquiv.prodComm_apply]
        exact add_comm _ _⟩
    have hmem : leftDualEmbed Q.tr Q.star_algebraMap (LinearMap.orthSumSesq hV hV) hW swapV ∈
        D.lower.left := by
      rw [heq]
      exact ⟨swapV, rfl⟩
    obtain ⟨⟨g₁, g₂⟩, hg⟩ := hmem
    have hpt := congrArg (fun k : sympIsometrySubgroup
        (traceSympForm Q.tr Q.star_algebraMap (LinearMap.orthSumSesq hV hV) hW) ↦
      k.1 (((1 : E), (0 : E)) ⊗ₜ[E] (1 : E))) hg
    rw [blockLeftDualEmbed, MonoidHom.comp_apply, leftDualEmbed_tmul,
      orthSumUnitaryEmbed_apply, leftDualEmbed_tmul] at hpt
    have hproj : ((g₁.1 (1 : E), (0 : E)) ⊗ₜ[E] (1 : E)) =
        (((0 : E), (1 : E)) ⊗ₜ[E] (1 : E)) := by
      simpa [swapV] using hpt
    let p : (E × E) ⊗[E] E →ₗ[E] E :=
      TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun w ↦ v.2 * w
              map_add' := fun _ _ ↦ mul_add _ _ _
              map_smul' := fun r _ ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring }
          map_add' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [add_mul]
          map_smul' := fun _ _ ↦ by apply LinearMap.ext; intro _; simp [smul_eq_mul, mul_assoc] }
    have hp := congrArg p hproj
    simp only [p, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, zero_mul,
      one_mul] at hp
    exact one_ne_zero hp.symm
  · refine monoidHom_mpProj_ne_one
      (mpProj_comp_kudlaDiagSplittingHom Q h2 hχ hχ hndW)
      (g := ⟨LinearEquiv.neg E, fun x y ↦ by simp⟩) ?_
    intro hneg
    have hpt := congrArg (fun k : hW.unitaryIsometrySubgroup ↦ k.1 (1 : E)) hneg
    change (-1 : E) = 1 at hpt
    have hsum : (2 : E) = 0 := by
      calc (2 : E) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + (-1 : E) := congrArg (1 + ·) hpt.symm
        _ = 0 := add_neg_cancel 1
    exact h2 ((algebraMap F E).injective (by rw [map_ofNat, hsum, map_zero]))

example :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let h2 : (2 : ZMod 3) ≠ 0 := by decide
    let hV : E₉ →ₗ⋆[E₉] E₉ →ₗ[E₉] E₉ := unitLineForm Q₉.delta
    let hW : E₉ →ₗ⋆[E₉] E₉ →ₗ[E₉] E₉ := unitLineForm (1 : E₉)
    ∃ (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
      (hhV : ∀ x y : E₉, star (hV x y) = (-1 : E₉) * hV y x)
      (hhW : ∀ x y : E₉, star (hW x y) = (1 : E₉) * hW y x),
      (unitaryOrthSumSeesawPair Q₉ h2 hV hV hW hhV hhV
          (by rw [star_neg, star_one, neg_mul_neg, one_mul])
          hhW (by rw [star_one, one_mul]) hndV hndV hndW).lower.left <
        (unitaryOrthSumSeesawPair Q₉ h2 hV hV hW hhV hhV
          (by rw [star_neg, star_one, neg_mul_neg, one_mul])
          hhW (by rw [star_one, one_mul]) hndV hndV hndW).upper.left ∧
      kudlaDiagSplittingHom Q₉ h2 isSplittingChar_fin9 isSplittingChar_fin9 hndW ≠ 1 := by
  let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
  exact exists_unitLine_seesaw_strict_and_splitting_nontrivial
    (quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)) (by decide)
    isSplittingChar_fin9

end FiniteFieldSeesawExamples

end UnitaryOrthSumHoweSeesaw

end WeilRepresentation

end PaperLib
