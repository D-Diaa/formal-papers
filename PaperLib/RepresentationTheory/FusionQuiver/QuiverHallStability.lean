module

public import PaperLib.RepresentationTheory.HallAlgebra.Defs
public import PaperLib.RepresentationTheory.HallAlgebra.EulerForm
public import PaperLib.RepresentationTheory.Quiver.Quotient
public import Mathlib.CategoryTheory.Skeletal
public import TauCeti.RepresentationTheory.Quiver.EulerForm
public import TauCeti.RepresentationTheory.Quiver.Representation.Basic
public import TauCeti.RepresentationTheory.Quiver.Representation.DimensionVector
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional
public import TauCeti.RepresentationTheory.Quiver.Representation.HomDifferential
public import TauCeti.RepresentationTheory.Quiver.Representation.Simple
public import TauCeti.RepresentationTheory.Quiver.Representation.Subrepresentation

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Basic
import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.Classification

/-!
# Quiver Ringel–Hall Algebras and Elementary Simple Relations

Develops finitary and Euler-twisted Ringel–Hall algebras on canonical `Mathlib`, `TauCeti`, and
`PaperLib` quiver-representation carriers under standard Lean axioms:
1. Finitary Ringel–Hall algebra (`HallAlgebra.FinDimQuiverIsoClass`, `HallAlgebra.quiverHallCount`,
   `HallAlgebra.quiverRingelHallAlgebra`, `HallAlgebra.QuiverBridgelandAlg`,
   `HallAlgebra.QuiverRingelAlg`, and `HallAlgebra.quiverBridgelandToRingelAlgEquiv`).
2. Euler-twisted Ringel–Hall algebra (`HallAlgebra.QuiverTwistedHallAlg`), simple commutativity
   (`HallAlgebra.quiverHallBasis_simple_mul_comm`, `HallAlgebra.twistedHallBasis_simple_mul_comm`),
   and simple square relations (`HallAlgebra.quiverHallBasis_simple_mul_sq`,
   `HallAlgebra.twistedHallBasis_simple_mul_sq`).

All declarations are proved under standard Lean axioms. Indecomposable `A₂` extension classes,
`A₂` quantum Serre relations, and the non-degenerate finite-field witness continue in
`PaperLib.RepresentationTheory.FusionQuiver.QuiverHallSerre`.
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators ZeroObject

/-! ### 1. Finitary Ringel–Hall Algebra of `TauCeti.QuiverRep` -/

namespace HallAlgebra
universe u v w t

section FinitaryHallAlgebra
variable (k : Type u) (Q : Type v) [Field k] [_root_.Quiver.{w} Q]

/-- Isomorphism-class index type for pointwise finite-dimensional representations of `Q`. -/
abbrev FinDimQuiverIsoClass : Type (max u v w (t + 1)) :=
  Skeleton (ObjectProperty.FullSubcategory (IsFinDim.{u, v, w, t} k Q))

namespace FinDimQuiverIsoClass
variable {k Q}
/-- Canonical representative of an isomorphism class `M : FinDimQuiverIsoClass k Q`. -/
def repOf (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : QuiverRep.{u, v, w, t} k Q :=
  ((fromSkeleton _).obj M).obj

/-- Definitional unfolding of `FinDimQuiverIsoClass.repOf`. -/
theorem repOf_def (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    M.repOf = ((fromSkeleton _).obj M).obj := (rfl)

/-- The canonical representative `M.repOf` is pointwise finite-dimensional. -/
theorem repOf_isFinDim (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : IsFinDim k Q M.repOf :=
  ((fromSkeleton _).obj M).property

/-- Vertexwise `FiniteDimensional` instance for `M.repOf`. -/
instance instFiniteDimensionalRepOf (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) (a : Paths Q) :
    FiniteDimensional k (M.repOf.obj a) := isFinDim_iff.mp M.repOf_isFinDim a

/-- Projection of a finite-dimensional representation to its isomorphism class. -/
def isoClassOf {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) :
    FinDimQuiverIsoClass.{u, v, w, t} k Q :=
  toSkeleton (⟨M, hM⟩ : ObjectProperty.FullSubcategory _)

/-- Definitional unfolding of `FinDimQuiverIsoClass.isoClassOf`. -/
theorem isoClassOf_def {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) :
    isoClassOf hM = toSkeleton (⟨M, hM⟩ : ObjectProperty.FullSubcategory _) := (rfl)

/-- Two finite-dimensional representations give the same isomorphism class iff isomorphic. -/
@[simp] theorem isoClassOf_eq_iff {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    isoClassOf hM = isoClassOf hN ↔ Nonempty (M ≅ N) := by
  rw [isoClassOf_def, isoClassOf_def, toSkeleton_eq_toSkeleton_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e⟩, fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ e⟩⟩

/-- Taking the isomorphism class of `M.repOf` recovers `M`. -/
@[simp] theorem isoClassOf_repOf (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    isoClassOf M.repOf_isFinDim = M := toSkeleton_fromSkeleton_obj M

/-- Every representation `M` is isomorphic to `(isoClassOf hM).repOf`. -/
theorem nonempty_repOf_isoClassOf_iso {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) :
    Nonempty ((isoClassOf hM).repOf ≅ M) :=
  ⟨(ObjectProperty.ι _).mapIso
    (fromSkeletonToSkeletonIso (⟨M, hM⟩ : ObjectProperty.FullSubcategory _))⟩

/-- Equality `M = isoClassOf hN` holds iff `M.repOf` is isomorphic to `N`. -/
theorem eq_isoClassOf_iff {M : FinDimQuiverIsoClass.{u, v, w, t} k Q}
    {N : QuiverRep.{u, v, w, t} k Q} (hN : IsFinDim k Q N) :
    M = isoClassOf hN ↔ Nonempty (M.repOf ≅ N) := by
  have h := isoClassOf_eq_iff M.repOf_isFinDim hN; rwa [M.isoClassOf_repOf] at h

variable (k Q) in
/-- The isomorphism class of the zero representation. -/
def zeroClass : FinDimQuiverIsoClass.{u, v, w, t} k Q :=
  isoClassOf (M := (0 : QuiverRep.{u, v, w, t} k Q)) (ObjectProperty.prop_zero _)

/-- Definitional unfolding of `FinDimQuiverIsoClass.zeroClass`. -/
theorem zeroClass_def : zeroClass.{u, v, w, t} k Q =
    isoClassOf (M := (0 : QuiverRep.{u, v, w, t} k Q)) (ObjectProperty.prop_zero _) := (rfl)

/-- The canonical representative of `zeroClass` is a zero object. -/
theorem isZero_repOf_zeroClass : IsZero (zeroClass.{u, v, w, t} k Q).repOf :=
  (isZero_zero _).of_iso (nonempty_repOf_isoClassOf_iso (ObjectProperty.prop_zero _)).some

/-- Dimension vector of an isomorphism class `M : FinDimQuiverIsoClass k Q`. -/
def dimVec (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : Q → ℕ := dimVector M.repOf

/-- Definitional unfolding of `FinDimQuiverIsoClass.dimVec`. -/
theorem dimVec_def (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    M.dimVec = dimVector M.repOf := (rfl)

/-- Evaluation of `FinDimQuiverIsoClass.dimVec` at a vertex. -/
@[simp] theorem dimVec_apply (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) (a : Q) :
    M.dimVec a = dimVector M.repOf a := (rfl)

/-- `dimVec` evaluates `(isoClassOf hM).dimVec` as `dimVector M`. -/
@[simp] theorem dimVec_isoClassOf {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) :
    (isoClassOf hM).dimVec = dimVector M :=
  dimVector_eq_of_iso (nonempty_repOf_isoClassOf_iso hM).some

/-- The zero class has dimension vector `0`. -/
@[simp] theorem dimVec_zeroClass : (zeroClass.{u, v, w, t} k Q).dimVec = 0 := by
  rw [zeroClass_def, dimVec_isoClassOf, dimVector_zero]

/-- An isomorphism class equals `zeroClass` iff its dimension vector vanishes. -/
theorem eq_zeroClass_iff_dimVec_eq_zero (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    M = zeroClass k Q ↔ M.dimVec = 0 := by
  rw [zeroClass_def, eq_isoClassOf_iff]
  exact ⟨fun ⟨e⟩ ↦ by rw [dimVec_def, dimVector_eq_of_iso e, dimVector_zero], fun h ↦
    ⟨(isZero_of_dimVector_eq_zero (fun a ↦ isFinDim_iff.mp M.repOf_isFinDim ((Paths.of Q).obj a))
      h).iso (isZero_zero _)⟩⟩
end FinDimQuiverIsoClass

section Finiteness
variable {k Q}
/-- Morphisms between finite-dimensional representations form a finite set over finite `k, Q`. -/
theorem quiverHom_finite [Finite k] [Finite Q] {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) : Finite (M ⟶ N) :=
  let _ := QuiverRep.finiteDimensional_hom hM hN; Module.finite_of_finite k

/-- Isomorphisms between finite-dimensional representations form a finite set over finite `k, Q`. -/
theorem quiverIso_finite [Finite k] [Finite Q] {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) : Finite (M ≅ N) :=
  let _ := quiverHom_finite hM hN; Finite.of_injective Iso.hom Iso.ext

/-- Finite-dimensional representations have finitely many subrepresentations over finite `k, Q`. -/
theorem quiverSubrep_finite [Finite k] [Finite Q] {M : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) : Finite (QuiverSubrep M) :=
  let _ (a : Q) : Finite (Submodule k (M.obj a)) :=
    let _ : FiniteDimensional k (M.obj (a : Paths Q)) := isFinDim_iff.mp hM a
    let _ : Finite (M.obj (a : Paths Q)) := Module.finite_of_finite k
    Finite.of_injective (fun S : Submodule k (M.obj a) ↦ (S : Set (M.obj a))) SetLike.coe_injective
  Finite.of_injective QuiverSubrep.toSubmodule fun _ _ h ↦ QuiverSubrep.ext (congr_fun h)

/-- Over finite `k`, `Q`, and arrow sets, `QuiverRep.HomArrow M N` is finite. -/
theorem homArrow_finite [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    {M N : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) :
    Finite (QuiverRep.HomArrow M N) :=
  let _ (i j : Q) : Finite (QuiverRep.vertexSpace k Q M i →ₗ[k] QuiverRep.vertexSpace k Q N j) :=
    let _ : FiniteDimensional k (QuiverRep.vertexSpace k Q M i) := isFinDim_iff.mp hM _
    let _ : FiniteDimensional k (QuiverRep.vertexSpace k Q N j) := isFinDim_iff.mp hN _
    Module.finite_of_finite k
  Pi.finite
end Finiteness

section AutAndHallCount
variable {k Q}
/-- Cardinality of the automorphism group of a finite-dimensional isomorphism class. -/
def quiverAutCard (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : ℕ := Nat.card (M.repOf ≅ M.repOf)

/-- Definitional unfolding of `HallAlgebra.quiverAutCard`. -/
theorem quiverAutCard_def (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverAutCard M = Nat.card (M.repOf ≅ M.repOf) := (rfl)

/-- `quiverAutCard` can be computed using any representative `M₀` of `M`. -/
theorem quiverAutCard_eq_natCard {M : FinDimQuiverIsoClass.{u, v, w, t} k Q}
    {M₀ : QuiverRep.{u, v, w, t} k Q} (hM₀ : IsFinDim k Q M₀)
    (h : FinDimQuiverIsoClass.isoClassOf hM₀ = M) : quiverAutCard M = Nat.card (M₀ ≅ M₀) := by
  rw [quiverAutCard_def]; obtain ⟨e⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hM₀).mp h.symm
  exact Nat.card_congr ⟨fun f ↦ e.symm ≪≫ f ≪≫ e, fun g ↦ e ≪≫ g ≪≫ e.symm,
    fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩

/-- Every finite-dimensional class over finite `k, Q` has positive automorphism cardinality. -/
theorem quiverAutCard_pos [Finite k] [Finite Q] (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    0 < quiverAutCard M :=
  let _ := quiverIso_finite M.repOf_isFinDim M.repOf_isFinDim
  let _ : Nonempty (M.repOf ≅ M.repOf) := ⟨Iso.refl _⟩; Nat.card_pos

/-- The zero isomorphism class has automorphism group cardinality `1`. -/
@[simp] theorem quiverAutCard_zeroClass :
    quiverAutCard (FinDimQuiverIsoClass.zeroClass.{u, v, w, t} k Q) = 1 := by
  rw [quiverAutCard_eq_natCard (ObjectProperty.prop_zero _)
    (FinDimQuiverIsoClass.zeroClass_def.{u, v, w, t}).symm]
  have : Subsingleton ((0 : QuiverRep.{u, v, w, t} k Q) ≅ 0) :=
    ⟨fun _ _ ↦ Iso.ext ((isZero_zero _).eq_of_src _ _)⟩
  exact Nat.card_unique

private def mapIsoToQuiverRep {M M' : QuiverRep.{u, v, w, t} k Q} (e : M ≅ M')
    (X : QuiverSubrep M) : X.toQuiverRep ≅ (QuiverSubrep.mapIso e X).toQuiverRep :=
  NatIso.ofComponents (fun a ↦ ((e.app a).toLinearEquiv.submoduleMap (X.toSubmodule a)).toModuleIso)
    fun {_ _} p ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality p)) x.1

private def mapIsoQuotientRep {M M' : QuiverRep.{u, v, w, t} k Q} (e : M ≅ M')
    (X : QuiverSubrep M) : X.quotientRep ≅ (QuiverSubrep.mapIso e X).quotientRep :=
  let X' := QuiverSubrep.mapIso e X
  have h1 : (mapIsoToQuiverRep e X).hom ≫ X'.ι = X.ι ≫ e.hom := NatTrans.ext (funext fun a ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦
      (X'.ι_app_apply a _).trans (congrArg (e.hom.app a).hom (X.ι_app_apply a x).symm))
  have h2 : (mapIsoToQuiverRep e X).inv ≫ X.ι = X'.ι ≫ e.inv := NatTrans.ext (funext fun a ↦
    ModuleCat.hom_ext <| LinearMap.ext fun y ↦
      (X.ι_app_apply a _).trans (congrArg (e.inv.app a).hom (X'.ι_app_apply a y).symm))
  { hom := X.descQ (e.hom ≫ X'.mkQ) (by rw [QuiverRep.le_kerSubrep_iff_comp_eq_zero,
      ← Category.assoc, ← h1, Category.assoc, QuiverSubrep.ι_comp_mkQ, comp_zero])
    inv := X'.descQ (e.inv ≫ X.mkQ) (by rw [QuiverRep.le_kerSubrep_iff_comp_eq_zero,
      ← Category.assoc, ← h2, Category.assoc, QuiverSubrep.ι_comp_mkQ, comp_zero])
    hom_inv_id := by rw [← cancel_epi X.mkQ, ← Category.assoc, QuiverSubrep.mkQ_comp_descQ,
      Category.assoc, QuiverSubrep.mkQ_comp_descQ, ← Category.assoc, e.hom_inv_id]; simp
    inv_hom_id := by rw [← cancel_epi X'.mkQ, ← Category.assoc, QuiverSubrep.mkQ_comp_descQ,
      Category.assoc, QuiverSubrep.mkQ_comp_descQ, ← Category.assoc, e.inv_hom_id]; simp [X'] }

/-- Ringel–Hall number `F^L_{M, N}` counting `X ≤ L₀` with `X ≅ N₀` and `L₀ / X ≅ M₀`. -/
def quiverHallCount (M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q) : ℕ :=
  Nat.card { X : QuiverSubrep L.repOf //
    Nonempty (X.quotientRep ≅ M.repOf) ∧ Nonempty (X.toQuiverRep ≅ N.repOf) }

/-- Definitional unfolding of `HallAlgebra.quiverHallCount`. -/
theorem quiverHallCount_def (M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCount M N L = Nat.card { X : QuiverSubrep L.repOf //
      Nonempty (X.quotientRep ≅ M.repOf) ∧ Nonempty (X.toQuiverRep ≅ N.repOf) } := (rfl)

/-- `quiverHallCount` can be computed using arbitrary representatives `M₀, N₀, L₀`. -/
theorem quiverHallCount_eq_natCard {M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q}
    {M₀ N₀ L₀ : QuiverRep.{u, v, w, t} k Q} (hM₀ : IsFinDim k Q M₀) (hN₀ : IsFinDim k Q N₀)
    (hL₀ : IsFinDim k Q L₀) (hM : FinDimQuiverIsoClass.isoClassOf hM₀ = M)
    (hN : FinDimQuiverIsoClass.isoClassOf hN₀ = N) (hL : FinDimQuiverIsoClass.isoClassOf hL₀ = L) :
    quiverHallCount M N L = Nat.card { X : QuiverSubrep L₀ //
      Nonempty (X.quotientRep ≅ M₀) ∧ Nonempty (X.toQuiverRep ≅ N₀) } := by
  rw [quiverHallCount_def]
  obtain ⟨eM⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hM₀).mp hM.symm
  obtain ⟨eN⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hN₀).mp hN.symm
  obtain ⟨eL⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hL₀).mp hL.symm
  exact (Nat.card_congr ⟨fun X ↦ ⟨QuiverSubrep.mapIso eL.symm X.1,
      ⟨(mapIsoQuotientRep eL.symm X.1).symm ≪≫ X.2.1.some ≪≫ eM.symm⟩,
      ⟨(mapIsoToQuiverRep eL.symm X.1).symm ≪≫ X.2.2.some ≪≫ eN.symm⟩⟩,
    fun Y ↦ ⟨QuiverSubrep.mapIso eL Y.1, ⟨(mapIsoQuotientRep eL Y.1).symm ≪≫ Y.2.1.some ≪≫ eM⟩,
      ⟨(mapIsoToQuiverRep eL Y.1).symm ≪≫ Y.2.2.some ≪≫ eN⟩⟩,
    fun X ↦ Subtype.ext ((QuiverSubrep.mapIso eL).apply_symm_apply X.1),
    fun Y ↦ Subtype.ext ((QuiverSubrep.mapIso eL).symm_apply_apply Y.1)⟩).symm

/-- Dimension-vector additivity whenever `quiverHallCount M N L ≠ 0`. -/
theorem dimVec_eq_add_of_quiverHallCount_ne_zero {M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q}
    (h : quiverHallCount M N L ≠ 0) : L.dimVec = M.dimVec + N.dimVec := by
  obtain ⟨X, ⟨eM⟩, ⟨eN⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  ext a; simp only [Pi.add_apply, FinDimQuiverIsoClass.dimVec_apply,
    X.dimVector_eq_add_quotientRep a, dimVector_eq_of_iso eM, dimVector_eq_of_iso eN, add_comm]

/-- Left unitality of `zeroClass` for `quiverHallCount`: `F^L_{0, N} = 1` iff `L = N`. -/
theorem quiverHallCount_zero_left (N L : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCount (FinDimQuiverIsoClass.zeroClass k Q) N L =
      @ite _ (L = N) (Classical.propDecidable _) 1 0 := by
  classical
  have htop (X : QuiverSubrep L.repOf)
      (hX : Nonempty (X.quotientRep ≅ (FinDimQuiverIsoClass.zeroClass k Q).repOf)) : X = ⊤ :=
    (QuiverSubrep.isIso_ι_iff X).mp (X.shortExact_quotient.isIso_f_iff.mpr
      (FinDimQuiverIsoClass.isZero_repOf_zeroClass.of_iso hX.some))
  by_cases hLN : L = N
  · simp only [hLN, ↓reduceIte]; subst hLN
    have h1 : IsIso (⊤ : QuiverSubrep L.repOf).ι := (QuiverSubrep.isIso_ι_iff _).mpr rfl
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun X Y ↦ Subtype.ext ((htop X.1 X.2.1).trans
      (htop Y.1 Y.2.1).symm)⟩, ⟨⊤, ⟨((⊤ : QuiverSubrep L.repOf).shortExact_quotient.isIso_f_iff.mp
      h1).iso FinDimQuiverIsoClass.isZero_repOf_zeroClass⟩, ⟨asIso (⊤ : QuiverSubrep L.repOf).ι⟩⟩⟩
  · simp only [hLN, ↓reduceIte]
    rw [quiverHallCount_def, Nat.card_eq_zero]; refine Or.inl ⟨fun X ↦ hLN ?_⟩
    have : IsIso X.1.ι := (QuiverSubrep.isIso_ι_iff _).mpr (htop X.1 X.2.1)
    rw [← L.isoClassOf_repOf, ← N.isoClassOf_repOf, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨(asIso X.1.ι).symm ≪≫ X.2.2.some⟩

/-- Right unitality of `zeroClass` for `quiverHallCount`: `F^L_{M, 0} = 1` iff `L = M`. -/
theorem quiverHallCount_zero_right (M L : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCount M (FinDimQuiverIsoClass.zeroClass k Q) L =
      @ite _ (L = M) (Classical.propDecidable _) 1 0 := by
  classical
  have hbot (X : QuiverSubrep L.repOf)
      (hX : Nonempty (X.toQuiverRep ≅ (FinDimQuiverIsoClass.zeroClass k Q).repOf)) : X = ⊥ :=
    (QuiverSubrep.ι_eq_zero_iff X).mp
      ((FinDimQuiverIsoClass.isZero_repOf_zeroClass.of_iso hX.some).eq_of_src _ _)
  by_cases hLM : L = M
  · simp only [hLM, ↓reduceIte]; subst hLM
    have hz : IsZero (⊥ : QuiverSubrep L.repOf).toQuiverRep :=
      QuiverSubrep.isZero_toQuiverRep rfl
    have : IsIso (⊥ : QuiverSubrep L.repOf).mkQ :=
      (⊥ : QuiverSubrep L.repOf).shortExact_quotient.isIso_g_iff.mpr hz
    exact Nat.card_eq_one_iff_unique.mpr ⟨⟨fun X Y ↦ Subtype.ext ((hbot X.1 X.2.2).trans
      (hbot Y.1 Y.2.2).symm)⟩, ⟨⊥, ⟨(asIso (⊥ : QuiverSubrep L.repOf).mkQ).symm⟩,
      ⟨hz.iso FinDimQuiverIsoClass.isZero_repOf_zeroClass⟩⟩⟩
  · simp only [hLM, ↓reduceIte]
    rw [quiverHallCount_def, Nat.card_eq_zero]; refine Or.inl ⟨fun X ↦ hLM ?_⟩
    have : IsIso X.1.mkQ := X.1.shortExact_quotient.isIso_g_iff.mpr
      (FinDimQuiverIsoClass.isZero_repOf_zeroClass.of_iso X.2.2.some)
    rw [← L.isoClassOf_repOf, ← M.isoClassOf_repOf, FinDimQuiverIsoClass.isoClassOf_eq_iff]
    exact ⟨(asIso X.1.mkQ) ≪≫ X.2.1.some⟩

private theorem isFinDim_arrowExtension {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) (c : QuiverRep.HomArrow M N) :
    IsFinDim k Q (QuiverRep.arrowExtension M N c) :=
  (IsFinDim.isExtensionClosed k Q).prop_X₂
    ((ExactStructure.abelian_conflation _).mpr (QuiverRep.arrowExtensionComplex_shortExact M N c))
    hN hM

private theorem exists_arrowExtension_of_quiverHallCount_pos'
    {M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q} {M₀ N₀ : QuiverRep.{u, v, w, t} k Q}
    (hM₀ : IsFinDim k Q M₀) (hN₀ : IsFinDim k Q N₀) (hM : FinDimQuiverIsoClass.isoClassOf hM₀ = M)
    (hN : FinDimQuiverIsoClass.isoClassOf hN₀ = N) (h : 0 < quiverHallCount M N L) :
    ∃ c : QuiverRep.HomArrow M₀ N₀,
      L = FinDimQuiverIsoClass.isoClassOf (isFinDim_arrowExtension hM₀ hN₀ c) := by
  obtain ⟨eM⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hM₀).mp hM.symm
  obtain ⟨eN⟩ := (FinDimQuiverIsoClass.eq_isoClassOf_iff hN₀).mp hN.symm
  obtain ⟨X, ⟨eQ⟩, ⟨eS⟩⟩ := (Nat.card_pos_iff.mp h).1
  let S := ShortComplex.mk ((eN.symm ≪≫ eS.symm).hom ≫ X.ι) (X.mkQ ≫ (eQ ≪≫ eM).hom) (by simp)
  have hS : S.ShortExact := (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
    (eN.symm ≪≫ eS.symm) (Iso.refl L.repOf) (eQ ≪≫ eM).symm (by simp [S]) (by simp [S]))).mpr
    X.shortExact_quotient
  obtain ⟨c, e, _, _⟩ := QuiverRep.exists_arrowExtension_iso_fixing_ends hS
  exact ⟨c, (FinDimQuiverIsoClass.eq_isoClassOf_iff _).mpr ⟨e.symm⟩⟩

/-- Over finite `k`, `Q`, and arrows, only finitely many `L` satisfy `quiverHallCount M N L ≠ 0`. -/
theorem quiverHallCount_finite_support [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    { L : FinDimQuiverIsoClass.{u, v, w, t} k Q | quiverHallCount M N L ≠ 0 }.Finite := by
  have := homArrow_finite M.repOf_isFinDim N.repOf_isFinDim
  refine (Set.finite_range (fun c : QuiverRep.HomArrow M.repOf N.repOf ↦
    FinDimQuiverIsoClass.isoClassOf
      (isFinDim_arrowExtension M.repOf_isFinDim N.repOf_isFinDim c))).subset fun L hL ↦ ?_
  obtain ⟨c, rfl⟩ := exists_arrowExtension_of_quiverHallCount_pos' M.repOf_isFinDim
    N.repOf_isFinDim M.isoClassOf_repOf N.isoClassOf_repOf (Nat.pos_of_ne_zero hL)
  exact ⟨c, rfl⟩

section FiniteCoeffs
variable (R : Type*) [CommRing R] [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
/-- Finite-support Bridgeland structure constants `M, N ↦ ∑ L, F^L_{M, N} [L]` valued in `R`. -/
def quiverHallCoeff (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    FinDimQuiverIsoClass.{u, v, w, t} k Q →₀ R :=
  Finsupp.onFinset (quiverHallCount_finite_support M N).toFinset
    (fun L ↦ (quiverHallCount M N L : R))
    fun _ hL ↦ (Set.Finite.mem_toFinset _).mpr fun h0 ↦ hL (by simp [h0])

/-- Coefficientwise evaluation of `HallAlgebra.quiverHallCoeff`. -/
@[simp] theorem quiverHallCoeff_apply (M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCoeff R M N L = (quiverHallCount M N L : R) := (rfl)

/-- Left unitality for `quiverHallCoeff`: `F_{0, N} = δ_N`. -/
@[simp] theorem quiverHallCoeff_zero_left (N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCoeff R (FinDimQuiverIsoClass.zeroClass k Q) N = Finsupp.single N 1 := by
  classical
  ext L; rcases eq_or_ne L N with rfl | h <;> simp [quiverHallCount_zero_left, *]

/-- Right unitality for `quiverHallCoeff`: `F_{M, 0} = δ_M`. -/
@[simp] theorem quiverHallCoeff_zero_right (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallCoeff R M (FinDimQuiverIsoClass.zeroClass k Q) = Finsupp.single M 1 := by
  classical
  ext L; rcases eq_or_ne L M with rfl | h <;> simp [quiverHallCount_zero_right, *]
end FiniteCoeffs

private lemma mem_comap_iff {M M' : QuiverRep.{u, v, w, t} k Q} (f : M ⟶ M')
    (N' : QuiverSubrep M') (a : Q) (x : M.obj a) :
    x ∈ (QuiverSubrep.comap f N').toSubmodule a ↔ (f.app a).hom x ∈ N'.toSubmodule a := by
  rw [QuiverSubrep.toSubmodule_comap]; rfl

private theorem map_ι_comap_ι_of_le {M : QuiverRep.{u, v, w, t} k Q} {A C : QuiverSubrep M}
    (hAC : A ≤ C) : QuiverSubrep.map C.ι (QuiverSubrep.comap C.ι A) = A := by
  ext a x; rw [QuiverSubrep.toSubmodule_map, Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (mem_comap_iff C.ι A a y).mp hy, fun hx ↦ ⟨⟨x, hAC a hx⟩,
    (mem_comap_iff C.ι A a _).mpr ((C.ι_app_apply a _).symm ▸ hx), C.ι_app_apply a _⟩⟩

private theorem comap_ι_map_ι {M : QuiverRep.{u, v, w, t} k Q} (C : QuiverSubrep M)
    (D : QuiverSubrep C.toQuiverRep) : QuiverSubrep.comap C.ι (QuiverSubrep.map C.ι D) = D := by
  ext a x; rw [mem_comap_iff, QuiverSubrep.toSubmodule_map, Submodule.mem_map]
  exact ⟨fun ⟨_, hy, hyx⟩ ↦
    ((ModuleCat.mono_iff_injective (C.ι.app ((Paths.of Q).obj a))).mp inferInstance) hyx ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

private def subrepOfLEIsoComap {M : QuiverRep.{u, v, w, t} k Q} {A C : QuiverSubrep M}
    (hAC : A ≤ C) : A.toQuiverRep ≅ (QuiverSubrep.comap C.ι A).toQuiverRep :=
  let f : A.toQuiverRep ⟶ (QuiverSubrep.comap C.ι A).toQuiverRep :=
    { app := fun a ↦ ModuleCat.ofHom
        { toFun := fun x ↦ ⟨⟨x.1, hAC a x.2⟩,
            (mem_comap_iff C.ι A a ⟨x.1, hAC a x.2⟩).mpr ((C.ι_app_apply a _).symm ▸ x.2)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      naturality := fun {a _} p ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
        Subtype.ext <| (A.coe_toQuiverRep_map_apply p x).trans
          ((C.coe_toQuiverRep_map_apply p ⟨x.1, hAC a x.2⟩).symm.trans (congrArg Subtype.val
            ((QuiverSubrep.comap C.ι A).coe_toQuiverRep_map_apply p ⟨_, _⟩).symm)) }
  have : IsIso f := QuiverRep.isIso_of_bijective f fun a ↦
    ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1.1) h), fun y ↦
      ⟨⟨y.1.1, (C.ι_app_apply a _).symm ▸ (mem_comap_iff C.ι A a y.1).mp y.2⟩, rfl⟩⟩
  asIso f

private def comapQuotientIsoMap {M : QuiverRep.{u, v, w, t} k Q} {A C : QuiverSubrep M} :
    (QuiverSubrep.comap C.ι A).quotientRep ≅ (QuiverSubrep.map A.mkQ C).toQuiverRep :=
  let f : C.toQuiverRep ⟶ A.quotientRep := C.ι ≫ A.mkQ
  have hker : QuiverRep.kerSubrep f = QuiverSubrep.comap C.ι A := by
    rw [QuiverRep.kerSubrep_def, QuiverSubrep.comap_comp, ← QuiverRep.kerSubrep_def,
      QuiverSubrep.kerSubrep_mkQ]
  have him : QuiverRep.imSubrep f = QuiverSubrep.map A.mkQ C := by
    rw [QuiverRep.imSubrep_def]; ext a y
    simp only [QuiverSubrep.toSubmodule_map, Submodule.mem_map]
    exact ⟨fun ⟨x, _, hy⟩ ↦ ⟨x.1, x.2, hy ▸
        (congrArg (A.mkQ.app ((Paths.of Q).obj a)).hom (C.ι_app_apply a x)).symm⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨⟨z, hz⟩, trivial,
        hy ▸ congrArg (A.mkQ.app ((Paths.of Q).obj a)).hom (C.ι_app_apply a ⟨z, hz⟩)⟩⟩
  (by rw [← hker] : _ ≅ (QuiverRep.kerSubrep f).quotientRep) ≪≫ QuiverRep.quotientKerIsoIm f ≪≫
    (by rw [← him])

private theorem card_sigma_fiberwise {α β : Type*} [Finite α] {B : α → Type*} [∀ a, Finite (B a)]
    (S : Finset β) (f : α → β) (hf : ∀ a, f a ∈ S) (w F : β → ℕ)
    (hB : ∀ a, Nat.card (B a) = w (f a)) (hF : ∀ y ∈ S, Nat.card { a : α // f a = y } = F y) :
    Nat.card (Σ a : α, B a) = ∑ y ∈ S, w y * F y := by
  classical
  have : Fintype α := .ofFinite _; have (a : α) : Fintype (B a) := .ofFinite _
  have hF' (y : β) (hy : y ∈ S) : (Finset.univ.filter (fun a ↦ f a = y)).card = F y := by
    have : Fintype { a : α // f a = y } := .ofFinite _
    rw [← hF y hy, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun a ↦ ⟨a.1, (Finset.mem_filter.mp a.2).2⟩,
      fun a ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp only [← Nat.card_eq_fintype_card, hB]
  rw [← Finset.sum_fiberwise_of_maps_to (t := S) (fun a _ ↦ hf a) (fun a ↦ w (f a))]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ congrArg w (Finset.mem_filter.mp ha).2,
    Finset.sum_const, smul_eq_mul, hF' y hy, mul_comm]

/-- Three-step filtration identity on Hall counts:
`∑ Y, F^Y_{M, N} * F^L_{Y, K} = ∑ Z, F^Z_{N, K} * F^L_{M, Z}`. -/
theorem quiverHallCount_assoc [Finite k] [Finite Q]
    (M N K L : FinDimQuiverIsoClass.{u, v, w, t} k Q) (S₁ S₂ : Finset (FinDimQuiverIsoClass k Q))
    (hS₁ : ∀ A : QuiverSubrep L.repOf, Nonempty (A.toQuiverRep ≅ K.repOf) →
      FinDimQuiverIsoClass.isoClassOf (A.isFinDim_quotientRep L.repOf_isFinDim) ∈ S₁)
    (hS₂ : ∀ C : QuiverSubrep L.repOf, Nonempty (C.quotientRep ≅ M.repOf) →
      FinDimQuiverIsoClass.isoClassOf (C.isFinDim_toQuiverRep L.repOf_isFinDim) ∈ S₂) :
    (∑ Y ∈ S₁, quiverHallCount M N Y * quiverHallCount Y K L) =
      ∑ Z ∈ S₂, quiverHallCount N K Z * quiverHallCount M Z L := by
  have _ := quiverSubrep_finite L.repOf_isFinDim
  let Flags := { p : QuiverSubrep L.repOf × QuiverSubrep L.repOf // p.1 ≤ p.2 ∧
    Nonempty (p.2.quotientRep ≅ M.repOf) ∧
    Nonempty ((QuiverSubrep.comap p.2.ι p.1).quotientRep ≅ N.repOf) ∧
    Nonempty (p.1.toQuiverRep ≅ K.repOf) }
  let ASub := { A : QuiverSubrep L.repOf // Nonempty (A.toQuiverRep ≅ K.repOf) }
  let CSub := { C : QuiverSubrep L.repOf // Nonempty (C.quotientRep ≅ M.repOf) }
  let LeftT := Σ A : ASub, { B : QuiverSubrep A.1.quotientRep //
    Nonempty (B.quotientRep ≅ M.repOf) ∧ Nonempty (B.toQuiverRep ≅ N.repOf) }
  let RightT := Σ C : CSub, { D : QuiverSubrep C.1.toQuiverRep //
    Nonempty (D.quotientRep ≅ N.repOf) ∧ Nonempty (D.toQuiverRep ≅ K.repOf) }
  have _ (A : ASub) := quiverSubrep_finite (A.1.isFinDim_quotientRep L.repOf_isFinDim)
  have _ (C : CSub) := quiverSubrep_finite (C.1.isFinDim_toQuiverRep L.repOf_isFinDim)
  have hLeft : Nat.card Flags = Nat.card LeftT := Nat.card_congr
    ⟨fun ⟨⟨A, C⟩, hAC, hCM, hCN, hAK⟩ ↦ ⟨⟨A, hAK⟩, ⟨QuiverSubrep.map A.mkQ C,
        ⟨QuiverSubrep.thirdIso hAC ≪≫ hCM.some⟩, ⟨comapQuotientIsoMap.symm ≪≫ hCN.some⟩⟩⟩,
      fun ⟨⟨A, hAK⟩, ⟨B, hBM, hBN⟩⟩ ↦
        have hle : A ≤ QuiverSubrep.comap A.mkQ B := (QuiverSubrep.kerSubrep_mkQ A).symm.le.trans
          ((QuiverRep.kerSubrep_def A.mkQ).le.trans ((QuiverSubrep.comap A.mkQ).monotone bot_le))
        ⟨⟨A, QuiverSubrep.comap A.mkQ B⟩, hle,
          ⟨(QuiverSubrep.thirdIso hle).symm ≪≫ ((A.map_mkQ_comap_mkQ B).symm ▸ hBM).some⟩,
          ⟨comapQuotientIsoMap ≪≫ ((A.map_mkQ_comap_mkQ B).symm ▸ hBN).some⟩, hAK⟩,
      fun ⟨⟨_, _⟩, hAC, _, _, _⟩ ↦
        Subtype.ext (Prod.ext rfl (QuiverSubrep.comap_mkQ_map_mkQ_of_le hAC)),
      fun ⟨⟨A, _⟩, ⟨_, _, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (A.map_mkQ_comap_mkQ _)))⟩
  have hRight : Nat.card Flags = Nat.card RightT := Nat.card_congr
    ⟨fun ⟨⟨A, C⟩, hAC, hCM, hCN, hAK⟩ ↦ ⟨⟨C, hCM⟩,
        ⟨QuiverSubrep.comap C.ι A, hCN, ⟨(subrepOfLEIsoComap hAC).symm ≪≫ hAK.some⟩⟩⟩,
      fun ⟨⟨C, hCM⟩, ⟨D, hDN, hDK⟩⟩ ↦
        have hAC : QuiverSubrep.map C.ι D ≤ C := fun a _ hy ↦ by
          obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp ((QuiverSubrep.toSubmodule_map C.ι D a) ▸ hy)
          exact (C.ι_app_apply a x).symm ▸ x.2
        ⟨⟨QuiverSubrep.map C.ι D, C⟩, hAC, hCM, (comap_ι_map_ι C D).symm ▸ hDN,
          ⟨subrepOfLEIsoComap hAC ≪≫ ((comap_ι_map_ι C D).symm ▸ hDK).some⟩⟩,
      fun ⟨⟨_, _⟩, hAC, _, _, _⟩ ↦ Subtype.ext (Prod.ext (map_ι_comap_ι_of_le hAC) rfl),
      fun ⟨⟨C, _⟩, ⟨_, _, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq (Subtype.ext (comap_ι_map_ι C _)))⟩
  let fY (A : ASub) := FinDimQuiverIsoClass.isoClassOf (A.1.isFinDim_quotientRep L.repOf_isFinDim)
  let fZ (C : CSub) := FinDimQuiverIsoClass.isoClassOf (C.1.isFinDim_toQuiverRep L.repOf_isFinDim)
  have hLS : Nat.card LeftT = ∑ Y ∈ S₁, quiverHallCount M N Y * quiverHallCount Y K L :=
    card_sigma_fiberwise S₁ fY (fun A ↦ hS₁ A.1 A.2) (quiverHallCount M N)
      (fun Y ↦ quiverHallCount Y K L)
      (fun A ↦ (quiverHallCount_eq_natCard M.repOf_isFinDim N.repOf_isFinDim
        (A.1.isFinDim_quotientRep L.repOf_isFinDim) M.isoClassOf_repOf N.isoClassOf_repOf rfl).symm)
      fun Y _ ↦ (quiverHallCount_def Y K L).symm ▸ Nat.card_congr
        ⟨fun x ↦ ⟨x.1.1, ⟨((FinDimQuiverIsoClass.eq_isoClassOf_iff _).mp x.2.symm).some.symm⟩,
            x.1.2⟩,
          fun x ↦ ⟨⟨x.1, x.2.2⟩,
            (FinDimQuiverIsoClass.eq_isoClassOf_iff _).mpr ⟨x.2.1.some.symm⟩ |>.symm⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hRS : Nat.card RightT = ∑ Z ∈ S₂, quiverHallCount N K Z * quiverHallCount M Z L :=
    card_sigma_fiberwise S₂ fZ (fun C ↦ hS₂ C.1 C.2) (quiverHallCount N K)
      (fun Z ↦ quiverHallCount M Z L)
      (fun C ↦ (quiverHallCount_eq_natCard N.repOf_isFinDim K.repOf_isFinDim
        (C.1.isFinDim_toQuiverRep L.repOf_isFinDim) N.isoClassOf_repOf K.isoClassOf_repOf rfl).symm)
      fun Z _ ↦ (quiverHallCount_def M Z L).symm ▸ Nat.card_congr
        ⟨fun x ↦ ⟨x.1.1, x.1.2,
            ⟨((FinDimQuiverIsoClass.eq_isoClassOf_iff _).mp x.2.symm).some.symm⟩⟩,
          fun x ↦ ⟨⟨x.1, x.2.1⟩,
            (FinDimQuiverIsoClass.eq_isoClassOf_iff _).mpr ⟨x.2.2.some.symm⟩ |>.symm⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact hLS.symm.trans (hLeft.symm.trans (hRight.trans hRS))

section BundledHallAlgebra
variable (R : Type*) [CommRing R] [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]

private lemma finsupp_eq_sum_single {I : Type*} (x : I →₀ R) (S : Finset I) (hS : x.support ⊆ S) :
    x = ∑ Y ∈ S, Finsupp.single Y (x Y) := by
  classical
  ext Z; simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with hZ; · rfl
  by_contra h0; exact hZ (hS (Finsupp.mem_support_iff.mpr h0))

private lemma bilinOfCoeff_sum_single_left {I : Type*} (c : I → I → I →₀ R)
    (x : I →₀ R) (K L : I) (S : Finset I) (hS : x.support ⊆ S) :
    bilinOfCoeff c x (Finsupp.single K 1) L = ∑ Y ∈ S, x Y * c Y K L := by
  conv_lhs => rw [finsupp_eq_sum_single R x S hS]
  simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, Finsupp.coe_finsetSum,
    bilinOfCoeff_single_single, mul_one, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

private lemma bilinOfCoeff_sum_single_right {I : Type*} (c : I → I → I →₀ R)
    (M : I) (y : I →₀ R) (L : I) (S : Finset I) (hS : y.support ⊆ S) :
    bilinOfCoeff c (Finsupp.single M 1) y L = ∑ Z ∈ S, y Z * c M Z L := by
  conv_lhs => rw [finsupp_eq_sum_single R y S hS]
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, bilinOfCoeff_single_single,
    one_mul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Associativity of the Bridgeland structure constants `quiverHallCoeff`. -/
theorem quiverHallCoeff_assoc (M N K : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    bilinOfCoeff (quiverHallCoeff R (k := k) (Q := Q)) (quiverHallCoeff R M N)
        (Finsupp.single K 1) =
      bilinOfCoeff (quiverHallCoeff R (k := k) (Q := Q)) (Finsupp.single M 1)
        (quiverHallCoeff R N K) := by
  classical
  ext L; have _ := quiverSubrep_finite L.repOf_isFinDim
  have : Fintype (QuiverSubrep L.repOf) := .ofFinite _
  let S₁ := (quiverHallCount_finite_support M N).toFinset ∪ Finset.univ.image
    fun A : { A : QuiverSubrep L.repOf // Nonempty (A.toQuiverRep ≅ K.repOf) } ↦
      FinDimQuiverIsoClass.isoClassOf (A.1.isFinDim_quotientRep L.repOf_isFinDim)
  let S₂ := (quiverHallCount_finite_support N K).toFinset ∪ Finset.univ.image
    fun C : { C : QuiverSubrep L.repOf // Nonempty (C.quotientRep ≅ M.repOf) } ↦
      FinDimQuiverIsoClass.isoClassOf (C.1.isFinDim_toQuiverRep L.repOf_isFinDim)
  have h1 : (quiverHallCoeff R M N).support ⊆ S₁ := fun Y hY ↦ Finset.mem_union_left _
    ((Set.Finite.mem_toFinset _).mpr fun h0 ↦ Finsupp.mem_support_iff.mp hY (by simp [h0]))
  have h2 : (quiverHallCoeff R N K).support ⊆ S₂ := fun Z hZ ↦ Finset.mem_union_left _
    ((Set.Finite.mem_toFinset _).mpr fun h0 ↦ Finsupp.mem_support_iff.mp hZ (by simp [h0]))
  rw [bilinOfCoeff_sum_single_left R _ _ K L S₁ h1, bilinOfCoeff_sum_single_right R _ M _ L S₂ h2]
  simp only [quiverHallCoeff_apply]
  have hnat := quiverHallCount_assoc M N K L S₁ S₂
    (fun A hA ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_univ _, rfl⟩))
    (fun C hC ↦ Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨C, hC⟩, Finset.mem_univ _, rfl⟩))
  simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (fun n : ℕ ↦ (n : R)) hnat

variable (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, t} k Q, IsUnit (quiverAutCard M : R))
/-- Bridgeland structure constants and automorphism orders satisfy `IsRingelHallStructure`. -/
theorem isRingelHallStructure_quiver :
    IsRingelHallStructure (FinDimQuiverIsoClass.zeroClass k Q)
      (quiverHallCoeff R (k := k) (Q := Q)) (fun M ↦ (autUnit M).unit) :=
  ⟨by ext; simp, quiverHallCoeff_zero_left R, quiverHallCoeff_zero_right R, quiverHallCoeff_assoc R⟩

/-- Bundled finitary `RingelHallAlgebra` of finite-dimensional representations of `Q` over `k`. -/
def quiverRingelHallAlgebra : RingelHallAlgebra R (FinDimQuiverIsoClass.{u, v, w, t} k Q) where
  zeroObj := FinDimQuiverIsoClass.zeroClass k Q; hallCoeff := quiverHallCoeff R (k := k) (Q := Q)
  autOrder := fun M ↦ (autUnit M).unit
  autOrder_zeroObj := (isRingelHallStructure_quiver R autUnit).autOrder_zeroObj
  hallCoeff_zero_left := quiverHallCoeff_zero_left R
  hallCoeff_zero_right := quiverHallCoeff_zero_right R
  hallCoeff_assoc := quiverHallCoeff_assoc R

/-- Zero object of `HallAlgebra.quiverRingelHallAlgebra`. -/
@[simp] theorem quiverRingelHallAlgebra_zeroObj :
    (quiverRingelHallAlgebra R autUnit).zeroObj = FinDimQuiverIsoClass.zeroClass k Q := (rfl)

/-- Structure constants of `HallAlgebra.quiverRingelHallAlgebra`. -/
@[simp] theorem quiverRingelHallAlgebra_hallCoeff :
    (quiverRingelHallAlgebra R autUnit).hallCoeff = quiverHallCoeff R (k := k) (Q := Q) := (rfl)

/-- Automorphism orders of `HallAlgebra.quiverRingelHallAlgebra`. -/
@[simp] theorem quiverRingelHallAlgebra_autOrder (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    (quiverRingelHallAlgebra R autUnit).autOrder M = (autUnit M).unit := (rfl)

/-- Untwisted Bridgeland Hall algebra `(quiverRingelHallAlgebra R autUnit).BridgelandAlg`. -/
abbrev QuiverBridgelandAlg := (quiverRingelHallAlgebra R autUnit).BridgelandAlg

/-- Untwisted Ringel Hall algebra `(quiverRingelHallAlgebra R autUnit).RingelAlg`. -/
abbrev QuiverRingelAlg := (quiverRingelHallAlgebra R autUnit).RingelAlg

/-- Riedtmann–Peng algebra isomorphism between `QuiverBridgelandAlg` and `QuiverRingelAlg`. -/
def quiverBridgelandToRingelAlgEquiv :
    QuiverBridgelandAlg R autUnit ≃ₐ[R] QuiverRingelAlg R autUnit :=
  (quiverRingelHallAlgebra R autUnit).bridgelandToRingelAlgEquiv

/-- Definitional unfolding of `HallAlgebra.quiverBridgelandToRingelAlgEquiv`. -/
theorem quiverBridgelandToRingelAlgEquiv_def : quiverBridgelandToRingelAlgEquiv R autUnit =
    (quiverRingelHallAlgebra R autUnit).bridgelandToRingelAlgEquiv := (rfl)
end BundledHallAlgebra

section FieldHallAlgebra
variable (R : Type*) [Field R] [CharZero R] [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
/-- Over a characteristic-zero field `R` (e.g. `ℚ`, `ℝ`), every `quiverAutCard M` is a unit. -/
def quiverRingelHallAlgebraOfField :
    RingelHallAlgebra R (FinDimQuiverIsoClass.{u, v, w, t} k Q) :=
  quiverRingelHallAlgebra R fun M ↦ Ne.isUnit (Nat.cast_ne_zero.mpr (quiverAutCard_pos M).ne')

/-- Definitional unfolding of `HallAlgebra.quiverRingelHallAlgebraOfField`. -/
theorem quiverRingelHallAlgebraOfField_def :
    quiverRingelHallAlgebraOfField.{u, v, w, t} (k := k) (Q := Q) R = quiverRingelHallAlgebra R
      fun M ↦ Ne.isUnit (Nat.cast_ne_zero.mpr (quiverAutCard_pos M).ne') := (rfl)
end FieldHallAlgebra
end AutAndHallCount
end FinitaryHallAlgebra

/-! ### 2. Euler-Twisted Ringel–Hall Algebra and Elementary Simple Relations -/

section TwistedHallAlgebra
section TwistedCoeff
variable {k : Type u} {Q : Type v} [Field k] [Finite k] [_root_.Quiver.{w} Q]
  [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (R : Type*) [CommRing R] (v : Rˣ)
/-- Euler-form twist of the Bridgeland Hall structure constants by `v ^ ⟨dim M, dim N⟩`. -/
def twistedHallCoeff (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    FinDimQuiverIsoClass.{u, v, w, t} k Q →₀ R :=
  ((v ^ (eulerForm Q (natCastDimVecHom Q M.dimVec)
    (natCastDimVecHom Q N.dimVec)) : Rˣ) : R) • quiverHallCoeff R M N

/-- Definitional unfolding of `HallAlgebra.twistedHallCoeff`. -/
theorem twistedHallCoeff_def (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    twistedHallCoeff R v M N = ((v ^ (eulerForm Q (natCastDimVecHom Q M.dimVec)
      (natCastDimVecHom Q N.dimVec)) : Rˣ) : R) • quiverHallCoeff R M N := (rfl)

/-- Coefficientwise evaluation of `HallAlgebra.twistedHallCoeff`. -/
@[simp] theorem twistedHallCoeff_apply (M N L : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    twistedHallCoeff R v M N L = ((v ^ (eulerForm Q (natCastDimVecHom Q M.dimVec)
      (natCastDimVecHom Q N.dimVec)) : Rˣ) : R) * (quiverHallCount M N L : R) := (rfl)

/-- Left unitality of `zeroClass` for `twistedHallCoeff`. -/
@[simp] theorem twistedHallCoeff_zero_left (N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    twistedHallCoeff R v (FinDimQuiverIsoClass.zeroClass k Q) N = Finsupp.single N 1 := by
  simp [twistedHallCoeff_def]

/-- Right unitality of `zeroClass` for `twistedHallCoeff`. -/
@[simp] theorem twistedHallCoeff_zero_right (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    twistedHallCoeff R v M (FinDimQuiverIsoClass.zeroClass k Q) = Finsupp.single M 1 := by
  simp [twistedHallCoeff_def]

/-- Associativity of the Euler-twisted structure constants `twistedHallCoeff`. -/
theorem twistedHallCoeff_assoc (M N K : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    bilinOfCoeff (twistedHallCoeff R v (k := k) (Q := Q))
        (twistedHallCoeff R v M N) (Finsupp.single K 1) =
      bilinOfCoeff (twistedHallCoeff R v (k := k) (Q := Q))
        (Finsupp.single M 1) (twistedHallCoeff R v N K) := by
  classical
  ext L; let d (X : FinDimQuiverIsoClass k Q) := natCastDimVecHom Q X.dimVec
  let c : R := ((v ^ (eulerForm Q (d M) (d N) + eulerForm Q (d M) (d K) +
    eulerForm Q (d N) (d K)) : Rˣ) : R)
  have hs (A B : FinDimQuiverIsoClass k Q) :
      (quiverHallCoeff R A B).support ⊆ (quiverHallCount_finite_support A B).toFinset :=
    fun Y hY ↦ (Set.Finite.mem_toFinset _).mpr fun h0 ↦ Finsupp.mem_support_iff.mp hY (by simp [h0])
  have h1 : bilinOfCoeff (twistedHallCoeff R v (k := k) (Q := Q))
      (twistedHallCoeff R v M N) (Finsupp.single K 1) L = c * bilinOfCoeff
        (quiverHallCoeff R (k := k) (Q := Q)) (quiverHallCoeff R M N) (Finsupp.single K 1) L := by
    rw [twistedHallCoeff_def, map_smul, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      bilinOfCoeff_sum_single_left R _ _ K L _ (hs M N),
      bilinOfCoeff_sum_single_left R _ _ K L _ (hs M N), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    by_cases hY : quiverHallCount M N Y = 0; · simp [hY]
    have heY : eulerForm Q (d Y) (d K) = eulerForm Q (d M) (d K) + eulerForm Q (d N) (d K) := by
      simp only [d]; rw [dimVec_eq_add_of_quiverHallCount_ne_zero hY, map_add, map_add,
        LinearMap.add_apply]
    simp only [d, c, twistedHallCoeff_apply, quiverHallCoeff_apply, heY, zpow_add, Units.val_mul]
    ring
  have h2 : bilinOfCoeff (twistedHallCoeff R v (k := k) (Q := Q))
      (Finsupp.single M 1) (twistedHallCoeff R v N K) L = c * bilinOfCoeff
        (quiverHallCoeff R (k := k) (Q := Q)) (Finsupp.single M 1) (quiverHallCoeff R N K) L := by
    rw [twistedHallCoeff_def, LinearMap.map_smul, Finsupp.smul_apply, smul_eq_mul,
      bilinOfCoeff_sum_single_right R _ M _ L _ (hs N K),
      bilinOfCoeff_sum_single_right R _ M _ L _ (hs N K), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    by_cases hZ : quiverHallCount N K Z = 0; · simp [hZ]
    have heZ : eulerForm Q (d M) (d Z) = eulerForm Q (d M) (d N) + eulerForm Q (d M) (d K) := by
      simp only [d]; rw [dimVec_eq_add_of_quiverHallCount_ne_zero hZ, map_add, LinearMap.map_add]
    simp only [d, c, twistedHallCoeff_apply, quiverHallCoeff_apply, heZ, zpow_add, Units.val_mul]
    ring
  rw [h1, h2, quiverHallCoeff_assoc]

/-- Bilinear Euler-twisted Hall multiplication on `FinDimQuiverIsoClass k Q →₀ R`. -/
def twistedHallMul (x y : FinDimQuiverIsoClass.{u, v, w, t} k Q →₀ R) :
    FinDimQuiverIsoClass.{u, v, w, t} k Q →₀ R := bilinOfCoeff (twistedHallCoeff R v) x y

/-- Definitional unfolding of `HallAlgebra.twistedHallMul`. -/
theorem twistedHallMul_def (x y : FinDimQuiverIsoClass.{u, v, w, t} k Q →₀ R) :
    twistedHallMul R v x y = bilinOfCoeff (twistedHallCoeff R v) x y := (rfl)

/-- Action of `twistedHallMul` on single-supported elements. -/
@[simp] theorem twistedHallMul_single_single (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q)
    (a b : R) : twistedHallMul R v (Finsupp.single M a) (Finsupp.single N b) =
      (a * b) • twistedHallCoeff R v M N := bilinOfCoeff_single_single _ M N a b
end TwistedCoeff

/-- Bundled `RingelHallAlgebra` whose structure constants are `twistedHallCoeff R v`. -/
def quiverTwistedRingelHallAlgebra (R : Type*) [CommRing R] (v : Rˣ) (k : Type u) (Q : Type v)
    [Field k] [Finite k] [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    RingelHallAlgebra R (FinDimQuiverIsoClass.{u, v, w, t} k Q) where
  zeroObj := FinDimQuiverIsoClass.zeroClass k Q; hallCoeff := twistedHallCoeff R v
  autOrder := fun _ ↦ 1; autOrder_zeroObj := rfl
  hallCoeff_zero_left := twistedHallCoeff_zero_left R v
  hallCoeff_zero_right := twistedHallCoeff_zero_right R v
  hallCoeff_assoc := twistedHallCoeff_assoc R v

/-- Zero object of `HallAlgebra.quiverTwistedRingelHallAlgebra`. -/
@[simp] theorem quiverTwistedRingelHallAlgebra_zeroObj (R : Type*) [CommRing R] (v : Rˣ)
    (k : Type u) (Q : Type v) [Field k] [Finite k] [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    (quiverTwistedRingelHallAlgebra.{u, v, w, t} R v k Q).zeroObj =
      FinDimQuiverIsoClass.zeroClass k Q := (rfl)

/-- Structure constants of `HallAlgebra.quiverTwistedRingelHallAlgebra`. -/
@[simp] theorem quiverTwistedRingelHallAlgebra_hallCoeff (R : Type*) [CommRing R] (v : Rˣ)
    (k : Type u) (Q : Type v) [Field k] [Finite k] [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] :
    (quiverTwistedRingelHallAlgebra.{u, v, w, t} R v k Q).hallCoeff = twistedHallCoeff R v := (rfl)

/-- Automorphism orders of `HallAlgebra.quiverTwistedRingelHallAlgebra`. -/
@[simp] theorem quiverTwistedRingelHallAlgebra_autOrder (R : Type*) [CommRing R] (v : Rˣ)
    (k : Type u) (Q : Type v) [Field k] [Finite k] [_root_.Quiver.{w} Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    (quiverTwistedRingelHallAlgebra.{u, v, w, t} R v k Q).autOrder M = 1 := (rfl)

/-- Euler-twisted Ringel–Hall algebra `[M] * [N] = v ^ ⟨dim M, dim N⟩ • ∑ L, F^L_{M, N} [L]`. -/
abbrev QuiverTwistedHallAlg (R : Type*) [CommRing R] (v : Rˣ) (k : Type u) (Q : Type v)
    [Field k] [Finite k] [_root_.Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :=
  (quiverTwistedRingelHallAlgebra.{u, v, w, t} R v k Q).BridgelandAlg

section BasisElements
variable {k : Type u} {Q : Type v} [Field k] [Finite k] [_root_.Quiver.{w} Q] (R : Type*)
  [CommRing R]
/-- Standard basis element `[M]` in `QuiverTwistedHallAlg R v k Q`. -/
def twistedHallBasis [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (v : Rˣ)
    (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : QuiverTwistedHallAlg.{u, v, w, t} R v k Q :=
  ⟨Finsupp.single M 1⟩

/-- Unfolds `(twistedHallBasis R v M).coeff`. -/
@[simp] theorem coeff_twistedHallBasis [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (v : Rˣ)
    (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    (twistedHallBasis R v M).coeff = Finsupp.single M 1 := (rfl)

/-- Multiplication of basis elements in `QuiverTwistedHallAlg`. -/
@[simp] theorem twistedHallBasis_mul [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] (v : Rˣ)
    (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    twistedHallBasis R v M * twistedHallBasis R v N = ⟨twistedHallCoeff R v M N⟩ := by
  ext L; simp [RingelHallAlgebra.hallMul_single_single]

/-- Standard basis element `[M]` in `QuiverBridgelandAlg R autUnit`. -/
def quiverHallBasis [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, t} k Q, IsUnit (quiverAutCard M : R))
    (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) : QuiverBridgelandAlg R autUnit :=
  ⟨Finsupp.single M 1⟩

/-- Unfolds `(quiverHallBasis R autUnit M).coeff`. -/
@[simp] theorem coeff_quiverHallBasis [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, t} k Q, IsUnit (quiverAutCard M : R))
    (M : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    (quiverHallBasis R autUnit M).coeff = Finsupp.single M 1 := (rfl)

/-- Multiplication of basis elements in `QuiverBridgelandAlg`. -/
@[simp] theorem quiverHallBasis_mul [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, t} k Q, IsUnit (quiverAutCard M : R))
    (M N : FinDimQuiverIsoClass.{u, v, w, t} k Q) :
    quiverHallBasis R autUnit M * quiverHallBasis R autUnit N = ⟨quiverHallCoeff R M N⟩ := by
  ext L; simp [RingelHallAlgebra.hallMul_single_single]
end BasisElements
end TwistedHallAlgebra

section SimpleAndSerre
variable {k : Type u} {Q : Type v} [Field k] [_root_.Quiver.{w} Q]

/-- Binary biproducts preserve pointwise finite-dimensionality of quiver representations. -/
theorem isFinDim_biprod {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N) : IsFinDim k Q (M ⊞ N) :=
  (IsFinDim.isExtensionClosed k Q).prop_X₂
    ((ExactStructure.abelian_conflation _).mpr
      (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact) hM hN

/-- Every simple representation `simpleRep k Q i` is pointwise finite-dimensional. -/
theorem isFinDim_simpleRep (i : Q) : IsFinDim k Q (simpleRep k Q i) :=
  isFinDim_iff.mpr fun a ↦ finiteDimensional_simpleRep_obj i a

/-- Isomorphism class `[S_i]` of the simple representation at vertex `i`. -/
def simpleIsoClass (i : Q) : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf (isFinDim_simpleRep i)

/-- Definitional unfolding of `HallAlgebra.simpleIsoClass`. -/
theorem simpleIsoClass_def (i : Q) :
    simpleIsoClass (k := k) i = FinDimQuiverIsoClass.isoClassOf (isFinDim_simpleRep i) := (rfl)

/-- Dimension vector of `simpleIsoClass i` is the unit basis vector at `i`. -/
@[simp] theorem dimVec_simpleIsoClass [DecidableEq Q] (i : Q) :
    (simpleIsoClass (k := k) i).dimVec = Pi.single i 1 := by
  rw [simpleIsoClass_def, FinDimQuiverIsoClass.dimVec_isoClassOf, dimVector_simpleRep]

/-- Distinct vertices yield distinct simple isomorphism classes. -/
theorem simpleIsoClass_injective : Function.Injective (simpleIsoClass (k := k) (Q := Q)) :=
  fun _ _ hij ↦ by_contra fun hne ↦
    not_nonempty_simpleRep_iso hne ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mp hij)

/-- Direct-sum finite-dimensionality of `simpleRep k Q i ⊞ simpleRep k Q j`. -/
theorem isFinDim_simpleBiprod (i j : Q) : IsFinDim k Q (simpleRep k Q i ⊞ simpleRep k Q j) :=
  isFinDim_biprod (isFinDim_simpleRep i) (isFinDim_simpleRep j)

/-- Isomorphism class `[S_i ⊕ S_j]` of the direct sum of two simple representations. -/
def simpleBiprodIsoClass (i j : Q) : FinDimQuiverIsoClass.{u, v, w, u} k Q :=
  FinDimQuiverIsoClass.isoClassOf (isFinDim_simpleBiprod i j)

/-- Definitional unfolding of `HallAlgebra.simpleBiprodIsoClass`. -/
theorem simpleBiprodIsoClass_def (i j : Q) : simpleBiprodIsoClass (k := k) i j =
    FinDimQuiverIsoClass.isoClassOf (isFinDim_simpleBiprod i j) := (rfl)

/-- Symmetry of `simpleBiprodIsoClass` in `i` and `j`. -/
theorem simpleBiprodIsoClass_comm (i j : Q) :
    simpleBiprodIsoClass (k := k) i j = simpleBiprodIsoClass (k := k) j i :=
  (FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨biprod.braiding _ _⟩

/-- Automorphism group cardinality of `[S_i]` equals `|k| - 1`. -/
theorem quiverAutCard_simpleIsoClass (i : Q) :
    quiverAutCard (simpleIsoClass (k := k) i) = Nat.card k - 1 := by
  rw [simpleIsoClass_def, quiverAutCard_eq_natCard (isFinDim_simpleRep i) rfl, ← Nat.card_units k]
  refine Nat.card_congr ⟨fun e ↦ Units.mk0 (simpleRepSelfEquiv k i
      ((e.hom.app ((Paths.of Q).obj i)).hom (simpleRepGenerator k i))) fun h0 ↦ ?_,
    fun u ↦ ⟨u.1 • 𝟙 _, u⁻¹.1 • 𝟙 _, by ext a : 3; simp, by ext a : 3; simp⟩, fun e ↦ ?_,
    fun u ↦ Units.ext <| by simp⟩
  · have hinv : ((e.hom ≫ e.inv).app ((Paths.of Q).obj i)).hom (simpleRepGenerator k i) =
        simpleRepGenerator k i := by simp
    obtain ⟨c, hc⟩ := exists_eq_smul_simpleRepGenerator k
      ((e.hom.app ((Paths.of Q).obj i)).hom (simpleRepGenerator k i))
    have hc0 : c = 0 := by simpa [hc] using h0
    rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, hc, hc0,
      zero_smul, map_zero] at hinv
    exact simpleRepGenerator_ne_zero k i hinv.symm
  · ext : 1; let c := simpleRepSelfEquiv k i
      ((e.hom.app ((Paths.of Q).obj i)).hom (simpleRepGenerator k i))
    refine (sub_eq_zero.mp ((simpleRep_hom_eq_zero_iff _).mpr (ModuleCat.hom_ext <|
      LinearMap.ext fun x ↦ ?_))).symm
    obtain ⟨r, rfl⟩ := exists_eq_smul_simpleRepGenerator k x
    obtain ⟨c', hc'⟩ := exists_eq_smul_simpleRepGenerator k
      ((e.hom.app ((Paths.of Q).obj i)).hom (simpleRepGenerator k i))
    have hcc' : c = c' := by simp [c, hc']
    change (e.hom.app ((Paths.of Q).obj i)).hom (r • simpleRepGenerator k i) -
      c • (r • simpleRepGenerator k i) = 0
    rw [map_smul, hc', hcc', smul_comm, sub_self]

private def splittingIsoBiprod {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {S : ShortComplex C} (s : S.Splitting) : S.X₂ ≅ S.X₁ ⊞ S.X₃ :=
  ⟨biprod.lift s.r S.g, biprod.desc S.f s.s, by simp [s.id],
    by ext <;> simp [s.f_r, s.s_g, s.s_r, S.zero]⟩

private lemma dimVector_toQuiverRep_apply {M : QuiverRep.{u, v, w, t} k Q} (X : QuiverSubrep M)
    (a : Q) : dimVector X.toQuiverRep a = Module.finrank k (X.toSubmodule a) :=
  (dimVector_apply _ a).trans (LinearEquiv.finrank_eq (eqToIso (X.toQuiverRep_obj a)).toLinearEquiv)

private lemma dimVector_quotientRep_apply {M : QuiverRep.{u, v, w, t} k Q} (hM : IsFinDim k Q M)
    (X : QuiverSubrep M) (a : Q) :
    dimVector X.quotientRep a = dimVector M a - Module.finrank k (X.toSubmodule a) := by
  have : FiniteDimensional k (M.obj ((Paths.of Q).obj a)) := isFinDim_iff.mp hM _
  have h := X.dimVector_eq_add_quotientRep a; rw [dimVector_toQuiverRep_apply] at h; omega

/-- Subrepresentations realizing a disjoint `(M, N)` quotient-subobject pair in `L` are unique. -/
theorem subrep_unique_of_disjoint {M N L : QuiverRep.{u, v, w, t} k Q}
    (hL : IsFinDim k Q L) (hMN : ∀ a : Q, dimVector M a = 0 ∨ dimVector N a = 0) :
    Subsingleton { X : QuiverSubrep L //
      Nonempty (X.quotientRep ≅ M) ∧ Nonempty (X.toQuiverRep ≅ N) } :=
  ⟨fun X Y ↦ Subtype.ext (QuiverSubrep.ext fun a ↦ by
    have : FiniteDimensional k (L.obj a) := isFinDim_iff.mp hL ((Paths.of Q).obj a)
    rcases hMN a with hM | hN
    · have htop (Z : QuiverSubrep L) (hZ : Nonempty (Z.quotientRep ≅ M)) : Z.toSubmodule a = ⊤ :=
        Submodule.eq_top_of_finrank_eq <| by
          have hq := dimVector_quotientRep_apply hL Z a
          rw [congr_fun (dimVector_eq_of_iso hZ.some) a, hM] at hq
          have hle : Module.finrank k (Z.toSubmodule a) ≤ dimVector L a :=
            (dimVector_apply L a).symm ▸ Submodule.finrank_le (Z.toSubmodule a)
          have heq : Module.finrank k (Z.toSubmodule a) = dimVector L a := by omega
          exact heq.trans (dimVector_apply L a)
      rw [htop X.1 X.2.1, htop Y.1 Y.2.1]
    · have hbot (Z : QuiverSubrep L) (hZ : Nonempty (Z.toQuiverRep ≅ N)) : Z.toSubmodule a = ⊥ :=
        Submodule.finrank_eq_zero.mp <| by
          rw [← dimVector_toQuiverRep_apply, congr_fun (dimVector_eq_of_iso hZ.some) a, hN]
      rw [hbot X.1 X.2.2, hbot Y.1 Y.2.2])⟩

/-- Every biproduct `M ⊞ N` admits a subrepresentation isomorphic to `N` with quotient `M`. -/
theorem exists_subrep_biprod (M N : QuiverRep.{u, v, w, t} k Q) :
    ∃ X : QuiverSubrep (M ⊞ N), Nonempty (X.quotientRep ≅ M) ∧ Nonempty (X.toQuiverRep ≅ N) := by
  let X := QuiverRep.kerSubrep (biprod.fst : M ⊞ N ⟶ M)
  have : IsIso (QuiverRep.imSubrep (biprod.fst : M ⊞ N ⟶ M)).ι :=
    (QuiverSubrep.isIso_ι_iff _).mpr ((QuiverRep.epi_iff_imSubrep_eq_top _).mp inferInstance)
  let q : X.quotientRep ≅ M :=
    QuiverRep.quotientKerIsoIm _ ≪≫ asIso (QuiverRep.imSubrep (biprod.fst : M ⊞ N ⟶ M)).ι
  have hmq : X.mkQ ≫ q.hom = biprod.fst := QuiverRep.mkQ_quotientKerIsoIm_hom_ι _
  have hinr0 : (biprod.inr : N ⟶ M ⊞ N) ≫ X.mkQ = 0 := by
    rw [← cancel_mono q.hom, Category.assoc, hmq, zero_comp, biprod.inr_fst]
  let h : N ⟶ X.toQuiverRep := X.shortExact_quotient.exact.lift biprod.inr hinr0
  have hhι : h ≫ X.ι = biprod.inr := X.shortExact_quotient.exact.lift_f _ _
  have hι0 : X.ι ≫ (biprod.fst : M ⊞ N ⟶ M) = 0 := by
    rw [← hmq, ← Category.assoc, QuiverSubrep.ι_comp_mkQ, zero_comp]
  refine ⟨X, ⟨q⟩, ⟨⟨X.ι ≫ biprod.snd, h, ?_, by rw [← Category.assoc, hhι, biprod.inr_snd]⟩⟩⟩
  rw [← cancel_mono X.ι, Category.assoc, Category.assoc, hhι, Category.id_comp]
  have ht := congrArg (X.ι ≫ ·)
    (biprod.total : (biprod.fst : M ⊞ N ⟶ M) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)
  rwa [Preadditive.comp_add, ← Category.assoc, hι0, zero_comp, zero_add, ← Category.assoc,
    Category.comp_id] at ht

private theorem subsingleton_of_isZero_module {M : ModuleCat.{t, u} k} (h : IsZero M) :
    Subsingleton M :=
  ⟨fun x y ↦ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 M) 0)) x).trans
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 M) 0)) y).symm⟩

private theorem iso_of_map_eq_zero_of_dimVector_eq {M N : QuiverRep.{u, v, w, t} k Q}
    (hM : IsFinDim k Q M) (hN : IsFinDim k Q N)
    (hm : ∀ {a b : Q} (e : a ⟶ b), M.map e.toPath = 0)
    (hn : ∀ {a b : Q} (e : a ⟶ b), N.map e.toPath = 0)
    (hdim : ∀ a : Q, dimVector M a = dimVector N a) : Nonempty (M ≅ N) := by
  have _ (a : Q) : FiniteDimensional k (M.obj a) := isFinDim_iff.mp hM _
  have _ (a : Q) : FiniteDimensional k (N.obj a) := isFinDim_iff.mp hN _
  let φ (a : Q) : M.obj a ≃ₗ[k] N.obj a := LinearEquiv.ofFinrankEq _ _
    ((dimVector_apply M a).symm.trans ((hdim a).trans (dimVector_apply N a)))
  exact ⟨Paths.liftNatIso (fun a ↦ (φ a).toModuleIso) fun {a b} e ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun x ↦ by
      have h1 : (M.map e.toPath).hom x = 0 := by rw [hm e]; rfl
      have h2 : (N.map e.toPath).hom ((φ a) x) = 0 := by rw [hn e]; rfl
      change ((φ b).toModuleIso.hom).hom ((M.map e.toPath).hom x) =
        (N.map e.toPath).hom (((φ a).toModuleIso.hom).hom x)
      rw [h1, map_zero]; exact h2.symm⟩

private theorem quotientRep_map_toPath_eq_zero {L : QuiverRep.{u, v, w, t} k Q}
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0) (X : QuiverSubrep L)
    {a b : Q} (e : a ⟶ b) : X.quotientRep.map e.toPath = 0 := by
  rw [X.quotientRep_map_toPath]; refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hy : (L.map e.toPath).hom y = 0 := by rw [hzero e]; rfl
  change Submodule.Quotient.mk ((L.map e.toPath).hom y) = (0 : L.obj b ⧸ X.toSubmodule b)
  rw [hy]; exact Submodule.Quotient.mk_zero _

private theorem toQuiverRep_map_toPath_eq_zero {L : QuiverRep.{u, v, w, t} k Q}
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0) (X : QuiverSubrep L)
    {a b : Q} (e : a ⟶ b) : X.toQuiverRep.map e.toPath = 0 :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <|
    (X.coe_toQuiverRep_map_apply e.toPath x).trans (by rw [hzero e]; rfl)

private theorem homArrow_subsingleton_simple (i j : Q) [IsEmpty (i ⟶ j)] :
    Subsingleton ((simpleIsoClass (k := k) i).repOf.HomArrow (simpleIsoClass (k := k) j).repOf) :=
  ⟨fun _ _ ↦ funext fun a ↦ funext fun b ↦ funext fun e ↦ LinearMap.ext fun x ↦ by
    by_cases ha : a = i
    · subst a; by_cases hb : b = j
      · exact False.elim (IsEmpty.false (hb ▸ e))
      · exact (subsingleton_of_isZero_module ((isZero_simpleRep_obj hb).of_iso
          ((FinDimQuiverIsoClass.nonempty_repOf_isoClassOf_iso _).some.app
            ((Paths.of Q).obj b)))).elim _ _
    · have hx : x = 0 := (subsingleton_of_isZero_module ((isZero_simpleRep_obj ha).of_iso
        ((FinDimQuiverIsoClass.nonempty_repOf_isoClassOf_iso _).some.app
          ((Paths.of Q).obj a)))).elim x 0
      rw [hx, map_zero, map_zero]⟩

private theorem quiverHallCount_eq_zero_of_homArrow_subsingleton
    {M N : FinDimQuiverIsoClass.{u, v, w, u} k Q} (hs : Subsingleton (M.repOf.HomArrow N.repOf))
    {L : FinDimQuiverIsoClass.{u, v, w, u} k Q}
    (hL : L ≠ FinDimQuiverIsoClass.isoClassOf
      (isFinDim_biprod N.repOf_isFinDim M.repOf_isFinDim)) : quiverHallCount M N L = 0 := by
  by_contra h0
  obtain ⟨c, rfl⟩ := exists_arrowExtension_of_quiverHallCount_pos' M.repOf_isFinDim
    N.repOf_isFinDim M.isoClassOf_repOf N.isoClassOf_repOf (Nat.pos_of_ne_zero h0)
  rw [Subsingleton.elim c 0] at hL
  obtain ⟨sp⟩ := (M.repOf.nonempty_splitting_arrowExtensionComplex_iff N.repOf 0).mpr ⟨0, by simp⟩
  exact hL ((FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨splittingIsoBiprod sp⟩)

private theorem isoClassOf_biprod_simple (i j : Q) :
    FinDimQuiverIsoClass.isoClassOf (isFinDim_biprod (simpleIsoClass (k := k) j).repOf_isFinDim
      (simpleIsoClass (k := k) i).repOf_isFinDim) = simpleBiprodIsoClass i j :=
  (FinDimQuiverIsoClass.isoClassOf_eq_iff _ _).mpr ⟨biprod.mapIso
    (FinDimQuiverIsoClass.nonempty_repOf_isoClassOf_iso _).some
    (FinDimQuiverIsoClass.nonempty_repOf_isoClassOf_iso _).some ≪≫ biprod.braiding _ _⟩

/-- Arrow maps vanish on `M ⊞ N` whenever they vanish on both `M` and `N`. -/
theorem biprod_map_toPath_eq_zero {M N : QuiverRep.{u, v, w, t} k Q} {a b : Q} (e : a ⟶ b)
    (hM : M.map e.toPath = 0) (hN : N.map e.toPath = 0) : (M ⊞ N).map e.toPath = 0 := by
  have ht := congrArg (fun f : M ⊞ N ⟶ M ⊞ N ↦ f.app ((Paths.of Q).obj a))
    (biprod.total : (biprod.fst : M ⊞ N ⟶ M) ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _)
  simp only [NatTrans.app_add, NatTrans.comp_app, NatTrans.id_app] at ht
  change (𝟙 ((M ⊞ N).obj ((Paths.of Q).obj a)) ≫ (M ⊞ N).map ((Paths.of Q).map e)) = 0
  rw [← ht, Preadditive.add_comp, Category.assoc, Category.assoc,
    ← (biprod.inl : M ⟶ M ⊞ N).naturality, ← (biprod.inr : N ⟶ M ⊞ N).naturality]
  have hM' : M.map ((Paths.of Q).map e) = 0 := hM
  have hN' : N.map ((Paths.of Q).map e) = 0 := hN
  rw [hM', hN']; simp

/-- Hall number `F^L_{S_i, S_j} = δ_{L, [S_i ⊕ S_j]}` when `i ≠ j` and no arrow `i ⟶ j`. -/
theorem quiverHallCount_simple_of_isEmpty
    {i j : Q} (hij : i ≠ j) [IsEmpty (i ⟶ j)]
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass i) (simpleIsoClass j) L =
      @ite _ (L = simpleBiprodIsoClass i j) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hL : L = simpleBiprodIsoClass i j
  · simp only [hL, ↓reduceIte]; subst hL
    rw [quiverHallCount_eq_natCard (isFinDim_simpleRep i) (isFinDim_simpleRep j)
      (isFinDim_simpleBiprod i j) (simpleIsoClass_def i).symm (simpleIsoClass_def j).symm
      (simpleBiprodIsoClass_def i j).symm]
    obtain ⟨X, hX⟩ := exists_subrep_biprod (simpleRep k Q i) (simpleRep k Q j)
    refine Nat.card_eq_one_iff_unique.mpr ⟨(subrep_unique_of_disjoint
      (isFinDim_simpleBiprod (k := k) i j) fun a ↦ ?_), ⟨⟨X, hX⟩⟩⟩
    rw [dimVector_simpleRep, dimVector_simpleRep]
    rcases eq_or_ne a i with rfl | hne
    · simp [hij]
    · simp [hne]
  · simp only [hL, ↓reduceIte]
    exact quiverHallCount_eq_zero_of_homArrow_subsingleton (homArrow_subsingleton_simple i j)
      ((isoClassOf_biprod_simple (k := k) i j).symm ▸ hL)

private def subrepOfVertexData (L : QuiverRep.{u, v, w, u} k Q) (v : Q)
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0)
    (T : ∀ a : Q, a ≠ v → Submodule k (L.obj a)) (H : Submodule k (L.obj v)) : QuiverSubrep L where
  toSubmodule a := by classical exact if h : a = v then h ▸ H else T a h
  map_mem {a b} p {x} hx := by
    cases p with
    | nil => simpa [QuiverRep.map_nil_apply] using hx
    | cons q e =>
      have hc : (L.map (q.cons e)).hom x = (L.map e.toPath).hom ((L.map q).hom x) :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (L.map_comp q e.toPath)) x
      have he : (L.map e.toPath).hom ((L.map q).hom x) = 0 := by rw [hzero e]; rfl
      rw [hc.trans he]; exact zero_mem _

private lemma subrepOfVertexData_toSubmodule_self (L : QuiverRep.{u, v, w, u} k Q) (v : Q)
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0)
    (T : ∀ a : Q, a ≠ v → Submodule k (L.obj a)) (H : Submodule k (L.obj v)) :
    (subrepOfVertexData L v hzero T H).toSubmodule v = H := by
  dsimp only [subrepOfVertexData]
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma subrepOfVertexData_toSubmodule_of_ne (L : QuiverRep.{u, v, w, u} k Q) (v : Q)
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0)
    (T : ∀ a : Q, a ≠ v → Submodule k (L.obj a)) (H : Submodule k (L.obj v))
    {a : Q} (ha : a ≠ v) : (subrepOfVertexData L v hzero T H).toSubmodule a = T a ha := by
  dsimp only [subrepOfVertexData]
  split_ifs with h
  · exact absurd h ha
  · rfl

/-- Rank-one subrepresentations at a `2`-dimensional vertex have cardinality `|k| + 1`. -/
theorem card_subrep_rank_two_at [Finite k] (L : QuiverRep.{u, v, w, u} k Q) (v : Q)
    (hzero : ∀ {a b : Q} (e : a ⟶ b), L.map e.toPath = 0)
    (hdim2 : Module.finrank k (L.obj v) = 2) (T : ∀ a : Q, a ≠ v → Submodule k (L.obj a)) :
    Nat.card { X : QuiverSubrep L // Module.finrank k (X.toSubmodule v) = 1 ∧
      ∀ a (ha : a ≠ v), X.toSubmodule a = T a ha } = Nat.card k + 1 := by
  classical
  have : FiniteDimensional k (L.obj v) := Module.finite_of_finrank_pos (by omega)
  rw [← Projectivization.card_of_finrank_two k (L.obj v) hdim2,
    Nat.card_congr (Projectivization.equivSubmodule k (L.obj v))]
  exact Nat.card_congr ⟨fun X ↦ ⟨X.1.toSubmodule v, X.2.1⟩, fun H ↦ ⟨subrepOfVertexData L v hzero
      T H.1, by rw [subrepOfVertexData_toSubmodule_self]; exact H.2,
      fun a ha ↦ subrepOfVertexData_toSubmodule_of_ne L v hzero T H.1 ha⟩,
    fun X ↦ Subtype.ext (QuiverSubrep.ext fun a ↦ by
      rcases eq_or_ne a v with rfl | ha
      · exact subrepOfVertexData_toSubmodule_self L a hzero T (X.1.toSubmodule a)
      · exact (subrepOfVertexData_toSubmodule_of_ne L v hzero T (X.1.toSubmodule v) ha).trans
          (X.2.2 a ha).symm),
    fun H ↦ Subtype.ext (subrepOfVertexData_toSubmodule_self L v hzero T H.1)⟩

/-- Hall number `F^L_{S_i, S_i} = (|k| + 1) δ_{L, [S_i ⊕ S_i]}` when `IsEmpty (i ⟶ i)`. -/
theorem quiverHallCount_simple_self [Finite k] (i : Q) [IsEmpty (i ⟶ i)]
    (L : FinDimQuiverIsoClass.{u, v, w, u} k Q) :
    quiverHallCount (simpleIsoClass i) (simpleIsoClass i) L =
      @ite _ (L = simpleBiprodIsoClass i i) (Classical.propDecidable _) (Nat.card k + 1) 0 := by
  classical
  by_cases hL : L = simpleBiprodIsoClass i i
  · simp only [hL, ↓reduceIte]; subst hL; let S₂ := simpleRep k Q i ⊞ simpleRep k Q i
    have hS₂ := isFinDim_simpleBiprod (k := k) i i
    rw [quiverHallCount_eq_natCard (isFinDim_simpleRep i) (isFinDim_simpleRep i) hS₂
      (simpleIsoClass_def i).symm (simpleIsoClass_def i).symm (simpleBiprodIsoClass_def i i).symm]
    have hzero : ∀ {a b : Q} (e : a ⟶ b), S₂.map e.toPath = 0 := fun e ↦
      biprod_map_toPath_eq_zero e (simpleRep_map_toPath i e) (simpleRep_map_toPath i e)
    have hdv := dimVector_biprod (simpleRep k Q i) (simpleRep k Q i)
      (finiteDimensional_simpleRep_obj i) (finiteDimensional_simpleRep_obj i)
    have hdim2 : Module.finrank k (S₂.obj i) = 2 := by
      have hi := congr_fun hdv i
      rw [Pi.add_apply, dimVector_simpleRep, Pi.single_eq_same, dimVector_apply] at hi
      exact hi
    have hsub (a : Q) (ha : a ≠ i) : Subsingleton (S₂.obj a) :=
      have : FiniteDimensional k (S₂.obj a) := isFinDim_iff.mp hS₂ _
      (Module.finrank_zero_iff (R := k)).mp <| by
        have ha' := congr_fun hdv a
        rw [Pi.add_apply, dimVector_simpleRep, Pi.single_eq_of_ne ha, dimVector_apply] at ha'
        exact ha'
    rw [← card_subrep_rank_two_at S₂ i hzero hdim2 (fun _ _ ↦ ⊥)]
    refine Nat.card_congr ⟨fun X ↦ ⟨X.1, ?_, fun a ha ↦ (Submodule.eq_bot_iff _).mpr
        fun x _ ↦ @Subsingleton.elim _ (hsub a ha) x 0⟩, fun X ↦ ⟨X.1, ?_, ?_⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
    · have hc := congr_fun (dimVector_eq_of_iso X.2.2.some) i
      rwa [dimVector_toQuiverRep_apply, dimVector_simpleRep, Pi.single_eq_same] at hc
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_quotientRep hS₂)
        (isFinDim_simpleRep i) (quotientRep_map_toPath_eq_zero hzero X.1)
        (simpleRep_map_toPath i) fun a ↦ ?_
      rw [dimVector_quotientRep_apply hS₂, congr_fun hdv a, Pi.add_apply, dimVector_simpleRep]
      rcases eq_or_ne a i with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep S₂).toSubmodule a) = 1 := X.2.1
        rw [hx]; simp
      · have hx : (↑X : QuiverSubrep S₂).toSubmodule a = ⊥ := X.2.2 a ha
        rw [hx]; simp [ha]
    · refine iso_of_map_eq_zero_of_dimVector_eq (X.1.isFinDim_toQuiverRep hS₂)
        (isFinDim_simpleRep i) (toQuiverRep_map_toPath_eq_zero hzero X.1)
        (simpleRep_map_toPath i) fun a ↦ ?_
      rw [dimVector_toQuiverRep_apply, dimVector_simpleRep]
      rcases eq_or_ne a i with rfl | ha
      · have hx : Module.finrank k ↥((↑X : QuiverSubrep S₂).toSubmodule a) = 1 := X.2.1
        rw [hx]; simp
      · have hx : (↑X : QuiverSubrep S₂).toSubmodule a = ⊥ := X.2.2 a ha
        rw [hx]; simp [ha]
  · simp only [hL, ↓reduceIte]
    exact quiverHallCount_eq_zero_of_homArrow_subsingleton (homArrow_subsingleton_simple i i)
      ((isoClassOf_biprod_simple (k := k) i i).symm ▸ hL)

/-- Commutation of non-adjacent simple generators in `QuiverBridgelandAlg`. -/
theorem quiverHallBasis_simple_mul_comm [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (R : Type*) [CommRing R]
    (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, u} k Q, IsUnit (quiverAutCard M : R))
    {i j : Q} (hij : i ≠ j) [IsEmpty (i ⟶ j)] [IsEmpty (j ⟶ i)] :
    quiverHallBasis R autUnit (simpleIsoClass i) * quiverHallBasis R autUnit (simpleIsoClass j) =
      quiverHallBasis R autUnit (simpleIsoClass j) *
        quiverHallBasis R autUnit (simpleIsoClass i) := by
  classical
  ext L; simp only [quiverHallBasis_mul, quiverHallCoeff_apply,
    quiverHallCount_simple_of_isEmpty hij, quiverHallCount_simple_of_isEmpty hij.symm]
  by_cases h : L = simpleBiprodIsoClass i j <;> simp [h, simpleBiprodIsoClass_comm i j]

private lemma eulerForm_single_single_natCast [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [DecidableEq Q] (i j : Q) :
    eulerForm Q (natCastDimVecHom Q (Pi.single i 1)) (natCastDimVecHom Q (Pi.single j 1)) =
      (if i = j then 1 else 0) - (Fintype.card (i ⟶ j) : ℤ) := by
  have cs (a : Q) : natCastDimVecHom Q (Pi.single a 1) = Pi.single a (1 : ℤ) := by
    ext x; rcases eq_or_ne x a with rfl | hx <;> simp [*]
  rw [cs i, cs j, eulerForm_single_single Q i j]

/-- Commutation of non-adjacent simple generators in `QuiverTwistedHallAlg`. -/
theorem twistedHallBasis_simple_mul_comm [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) {i j : Q} (hij : i ≠ j)
    [IsEmpty (i ⟶ j)] [IsEmpty (j ⟶ i)] :
    twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) j) =
      twistedHallBasis R v (simpleIsoClass (k := k) j) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) := by
  classical
  ext L; simp only [twistedHallBasis_mul, twistedHallCoeff_apply, dimVec_simpleIsoClass,
    eulerForm_single_single_natCast, hij, hij.symm, ↓reduceIte, Fintype.card_eq_zero,
    Nat.cast_zero, sub_self, zpow_zero, Units.val_one, one_mul,
    quiverHallCount_simple_of_isEmpty hij, quiverHallCount_simple_of_isEmpty hij.symm]
  by_cases h : L = simpleBiprodIsoClass (k := k) i j <;> simp [h, simpleBiprodIsoClass_comm i j]

/-- Square formula `[S_i]^2 = (|k| + 1) • [S_i ⊕ S_i]` in `QuiverBridgelandAlg`. -/
theorem quiverHallBasis_simple_mul_sq [Finite k] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)]
    (R : Type*) [CommRing R]
    (autUnit : ∀ M : FinDimQuiverIsoClass.{u, v, w, u} k Q, IsUnit (quiverAutCard M : R))
    (i : Q) [IsEmpty (i ⟶ i)] :
    quiverHallBasis R autUnit (simpleIsoClass i) * quiverHallBasis R autUnit (simpleIsoClass i) =
      (Nat.card k + 1 : R) • quiverHallBasis R autUnit (simpleBiprodIsoClass i i) := by
  classical
  ext L
  rw [quiverHallBasis_mul, RingelHallAlgebra.BridgelandAlg.coeff_smul, coeff_quiverHallBasis,
    quiverHallCoeff_apply, quiverHallCount_simple_self i, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  rcases eq_or_ne L (simpleBiprodIsoClass i i) with rfl | h <;> simp [*, eq_comm]

/-- Square formula `[S_i]^2 = v (|k| + 1) • [S_i ⊕ S_i]` in `QuiverTwistedHallAlg`. -/
theorem twistedHallBasis_simple_mul_sq [Finite k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (R : Type*) [CommRing R] (v : Rˣ) (i : Q) [IsEmpty (i ⟶ i)] :
    twistedHallBasis R v (simpleIsoClass (k := k) i) *
        twistedHallBasis R v (simpleIsoClass (k := k) i) =
      ((v : R) * (Nat.card k + 1 : R)) •
        twistedHallBasis R v (simpleBiprodIsoClass (k := k) i i) := by
  classical
  ext L
  rw [twistedHallBasis_mul, RingelHallAlgebra.BridgelandAlg.coeff_smul, coeff_twistedHallBasis,
    twistedHallCoeff_apply, dimVec_simpleIsoClass, eulerForm_single_single_natCast,
    quiverHallCount_simple_self i, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  simp only [↓reduceIte, Fintype.card_eq_zero, Nat.cast_zero, sub_zero, zpow_one]
  rcases eq_or_ne L (simpleBiprodIsoClass (k := k) i i) with rfl | h <;> simp [*, eq_comm]

end SimpleAndSerre
end HallAlgebra
