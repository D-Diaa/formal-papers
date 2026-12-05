module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import PaperLib.Combinatorics.RibbonGraph.PlaneMap
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Basic

import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula

/-!
# Root-Dart Generator Equivalences and Spherical / Planar Map Classification Quotients

This module constructs the canonical `Type 0` classification quotients
`CombinatorialMap.SphericalGraphClass n` and `CombinatorialMap.PlanarGraphClass n` (`n ≥ 1`) on
top of `PaperLib.RootedMap.RootedOrientableMapClass 0 n`:

1. **Root-dart operations (`rotStep`, `edgeRevStep`, `faceStep`, `mirrorStep`)**: well-defined
   moves on `PaperLib.RootedMap.PointedRibbonGraph` and
   `PaperLib.RootedMap.RootedOrientableMapClass 0 n`, generating the spherical step relation
   `SphericalGen` and the planar step relation `PlanarGen`.
2. **Classification quotients (`SphericalGraphClass n`, `PlanarGraphClass n`)**: quotient types
   modulo the equivalence closures `sphericalClassSetoid n` and `planarClassSetoid n`, together
   with the surjective outer-face forgetful map
   `PlanarGraphClass.forgetOuterFace : PlanarGraphClass n → SphericalGraphClass n`.
3. **Generator characterizations (`sphericalRel_iff_areUnorientedIso`,
   `planarRel_iff_planarIso`)**: exact equivalence between generator-step equivalence on
   `RootedOrientableMapClass 0 n` and unoriented isomorphism of spherical and planar graphs.

## Main declarations

* `PaperLib.RootedMap.PointedRibbonGraph.rotStep`,
  `PaperLib.RootedMap.PointedRibbonGraph.edgeRevStep`,
  `PaperLib.RootedMap.PointedRibbonGraph.faceStep`,
  `PaperLib.RootedMap.PointedRibbonGraph.mirrorStep`,
  `PaperLib.RootedMap.RootedOrientableMapClass.rotStep`,
  `PaperLib.RootedMap.RootedOrientableMapClass.edgeRevStep`,
  `PaperLib.RootedMap.RootedOrientableMapClass.faceStep`,
  `PaperLib.RootedMap.RootedOrientableMapClass.mirrorStep`:
  root-dart moves and orientation reversal on pointed and rooted maps.
* `PaperLib.RootedMap.RootedOrientableMapClass.SphericalGen`,
  `PaperLib.RootedMap.RootedOrientableMapClass.PlanarGen`:
  generator relations for spherical and planar equivalence.
* `CombinatorialMap.SphericalGraphClass`, `CombinatorialMap.PlanarGraphClass`,
  `CombinatorialMap.PlanarGraphClass.forgetOuterFace`,
  `CombinatorialMap.PlanarGraphClass.forgetOuterFace_surjective`:
  canonical `Type 0` classification quotients.
* `CombinatorialMap.sphericalRel_iff_areUnorientedIso`,
  `CombinatorialMap.planarRel_iff_planarIso`:
  generator characterizations of spherical and planar isomorphism.
-/

@[expose] public section

open Equiv Equiv.Perm

universe u

/-! ### 1. Root-Dart Operations on `PointedRibbonGraph` and `RootedOrientableMapClass` -/

namespace PaperLib.RootedMap.PointedRibbonGraph

/-- Pointed-map step along `rot`. -/
def rotStep (P : PointedRibbonGraph.{u}) : PointedRibbonGraph.{u} where
  map := P.map
  root := P.map.rot P.root

@[simp] theorem rotStep_map (P : PointedRibbonGraph.{u}) : P.rotStep.map = P.map := rfl

@[simp] theorem rotStep_root (P : PointedRibbonGraph.{u}) : P.rotStep.root = P.map.rot P.root := rfl

/-- Pointed-map step along `edgeRev`. -/
def edgeRevStep (P : PointedRibbonGraph.{u}) : PointedRibbonGraph.{u} where
  map := P.map
  root := P.map.edgeRev P.root

@[simp] theorem edgeRevStep_map (P : PointedRibbonGraph.{u}) : P.edgeRevStep.map = P.map := rfl

@[simp] theorem edgeRevStep_root (P : PointedRibbonGraph.{u}) :
    P.edgeRevStep.root = P.map.edgeRev P.root := rfl

/-- Pointed-map step along `facePerm`. -/
def faceStep (P : PointedRibbonGraph.{u}) : PointedRibbonGraph.{u} where
  map := P.map
  root := P.map.facePerm P.root

@[simp] theorem faceStep_map (P : PointedRibbonGraph.{u}) : P.faceStep.map = P.map := rfl

@[simp] theorem faceStep_root (P : PointedRibbonGraph.{u}) :
    P.faceStep.root = P.map.facePerm P.root := rfl

/-- Pointed-map orientation-reversal step `(M, d) ↦ (PaperLib.RibbonGraph.mirror M, M.rot d)`. -/
def mirrorStep (P : PointedRibbonGraph.{u}) : PointedRibbonGraph.{u} where
  map := PaperLib.RibbonGraph.mirror P.map
  root := P.map.rot P.root

@[simp] theorem mirrorStep_map (P : PointedRibbonGraph.{u}) :
    P.mirrorStep.map = PaperLib.RibbonGraph.mirror P.map := rfl

@[simp] theorem mirrorStep_root (P : PointedRibbonGraph.{u}) :
    P.mirrorStep.root = P.map.rot P.root := rfl

/-- Pointed isomorphism induced along `rotStep`. -/
def Iso.rotStep {P Q : PointedRibbonGraph.{u}} (f : P.Iso Q) :
    P.rotStep.Iso Q.rotStep where
  toIso := f.toIso
  map_root := by
    change f.toIso.dart (P.map.rot P.root) = Q.map.rot Q.root
    rw [f.toIso.map_rot, f.map_root]

/-- Pointed isomorphism induced along `edgeRevStep`. -/
def Iso.edgeRevStep {P Q : PointedRibbonGraph.{u}} (f : P.Iso Q) :
    P.edgeRevStep.Iso Q.edgeRevStep where
  toIso := f.toIso
  map_root := by
    change f.toIso.dart (P.map.edgeRev P.root) = Q.map.edgeRev Q.root
    rw [f.toIso.map_edgeRev, f.map_root]

/-- Pointed isomorphism induced along `faceStep`. -/
def Iso.faceStep {P Q : PointedRibbonGraph.{u}} (f : P.Iso Q) :
    P.faceStep.Iso Q.faceStep where
  toIso := f.toIso
  map_root := by
    change f.toIso.dart (P.map.facePerm P.root) = Q.map.facePerm Q.root
    rw [f.toIso.map_facePerm, f.map_root]

/-- Pointed isomorphism induced along `mirrorStep`. -/
def Iso.mirrorStep {P Q : PointedRibbonGraph.{u}} (f : P.Iso Q) :
    P.mirrorStep.Iso Q.mirrorStep where
  toIso := PaperLib.RibbonGraph.Iso.mirror f.toIso
  map_root := by
    change (PaperLib.RibbonGraph.Iso.mirror f.toIso).dart (P.map.rot P.root) = Q.map.rot Q.root
    rw [PaperLib.RibbonGraph.Iso.mirror_dart_apply, f.toIso.map_rot, f.map_root]

end PaperLib.RootedMap.PointedRibbonGraph

section RootedSteps

open TauCeti PaperLib.RootedMap

namespace PaperLib.RootedMap.RootedOrientableMapClass

/-- Lift an isomorphism-respecting operation on connected genus-zero `n`-edge pointed ribbon
graphs to `RootedOrientableMapClass 0 n`. -/
noncomputable def liftRootedOp (n : ℕ) (hn : 0 < n)
    (op : PointedRibbonGraph.{0} → PointedRibbonGraph.{0})
    (hinv : ∀ P : PointedRibbonGraph.{0},
      (P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) →
      ((op P).map.IsConnected ∧ (op P).map.genus = 0 ∧ (op P).map.edgeCount = n))
    (hresp : ∀ {P Q : PointedRibbonGraph.{0}}, P.Iso Q → (op P).Iso (op Q)) :
    RootedOrientableMapClass 0 n → RootedOrientableMapClass 0 n :=
  fun x ↦
    let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
    e (Quotient.liftOn (e.symm x)
      (fun P ↦ Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨op P.1, hinv P.1 P.2⟩)
      fun _ _ ⟨f⟩ ↦ Quotient.sound ⟨hresp f⟩)

private lemma liftRootedOp_mk (n : ℕ) (hn : 0 < n)
    (op : PointedRibbonGraph.{0} → PointedRibbonGraph.{0})
    (hinv : ∀ P : PointedRibbonGraph.{0},
      (P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) →
      ((op P).map.IsConnected ∧ (op P).map.genus = 0 ∧ (op P).map.edgeCount = n))
    (hresp : ∀ {P Q : PointedRibbonGraph.{0}}, P.Iso Q → (op P).Iso (op Q))
    (P : PointedRibbonGraph.{0})
    (hP : P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) :
    liftRootedOp n hn op hinv hresp
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn (Quotient.mk _ ⟨P, hP⟩)) =
      PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
        (Quotient.mk _ ⟨op P, hinv P hP⟩) := by
  dsimp only [liftRootedOp]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Vertex-rotation step on `RootedOrientableMapClass 0 n`. -/
noncomputable def rotStep {n : ℕ} (hn : 0 < n) :
    RootedOrientableMapClass 0 n → RootedOrientableMapClass 0 n :=
  liftRootedOp n hn PointedRibbonGraph.rotStep (fun _ h ↦ h) (fun f ↦ f.rotStep)

/-- Edge-reversal step on `RootedOrientableMapClass 0 n`. -/
noncomputable def edgeRevStep {n : ℕ} (hn : 0 < n) :
    RootedOrientableMapClass 0 n → RootedOrientableMapClass 0 n :=
  liftRootedOp n hn PointedRibbonGraph.edgeRevStep (fun _ h ↦ h) (fun f ↦ f.edgeRevStep)

/-- Face-rotation step on `RootedOrientableMapClass 0 n`. -/
noncomputable def faceStep {n : ℕ} (hn : 0 < n) :
    RootedOrientableMapClass 0 n → RootedOrientableMapClass 0 n :=
  liftRootedOp n hn PointedRibbonGraph.faceStep (fun _ h ↦ h) (fun f ↦ f.faceStep)

/-- Orientation-reversal step on `RootedOrientableMapClass 0 n`. -/
noncomputable def mirrorStep {n : ℕ} (hn : 0 < n) :
    RootedOrientableMapClass 0 n → RootedOrientableMapClass 0 n :=
  liftRootedOp n hn PointedRibbonGraph.mirrorStep
    (fun P h ↦ ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff P.map).mpr h.1,
      (PaperLib.RibbonGraph.genus_mirror P.map).trans h.2.1,
      (PaperLib.RibbonGraph.edgeCount_mirror P.map).trans h.2.2⟩)
    (fun f ↦ f.mirrorStep)

/-- Generator step relation for spherical isomorphism on `RootedOrientableMapClass 0 n`. -/
def SphericalGen {n : ℕ} (hn : 0 < n)
    (x y : RootedOrientableMapClass 0 n) : Prop :=
  y = x.rotStep hn ∨ y = x.edgeRevStep hn ∨ y = x.mirrorStep hn

/-- Generator step relation for planar isomorphism on `RootedOrientableMapClass 0 n`. -/
def PlanarGen {n : ℕ} (hn : 0 < n)
    (x y : RootedOrientableMapClass 0 n) : Prop :=
  y = x.faceStep hn ∨ y = x.mirrorStep hn

end PaperLib.RootedMap.RootedOrientableMapClass

private lemma rotStep_mk (n : ℕ) (hn : 0 < n) (P : PointedRibbonGraph.{0})
    (hP : P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) :
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P, hP⟩)).rotStep hn =
    PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P.rotStep, hP⟩) :=
  PaperLib.RootedMap.RootedOrientableMapClass.liftRootedOp_mk n hn _ _ _ P hP

private lemma edgeRevStep_mk (n : ℕ) (hn : 0 < n) (P : PointedRibbonGraph.{0})
    (hP : P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) :
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P, hP⟩)).edgeRevStep hn =
    PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P.edgeRevStep, hP⟩) :=
  PaperLib.RootedMap.RootedOrientableMapClass.liftRootedOp_mk n hn _ _ _ P hP

private lemma faceStep_mk (n : ℕ) (hn : 0 < n) (P : PointedRibbonGraph.{0})
    (hP : P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) :
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P, hP⟩)).faceStep hn =
    PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P.faceStep, hP⟩) :=
  PaperLib.RootedMap.RootedOrientableMapClass.liftRootedOp_mk n hn _ _ _ P hP

private lemma mirrorStep_mk (n : ℕ) (hn : 0 < n) (P : PointedRibbonGraph.{0})
    (hP : P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n) :
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P, hP⟩)).mirrorStep hn =
    PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ ⟨P.mirrorStep,
        ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff P.map).mpr hP.1,
         (PaperLib.RibbonGraph.genus_mirror P.map).trans hP.2.1,
         (PaperLib.RibbonGraph.edgeCount_mirror P.map).trans hP.2.2⟩⟩) :=
  PaperLib.RootedMap.RootedOrientableMapClass.liftRootedOp_mk n hn _ _ _ P hP

/-! ### 2. Classification Quotients and Generator Characterizations -/

namespace CombinatorialMap

/-- Underlying relation for spherical isomorphism on `RootedOrientableMapClass 0 n`. -/
def sphericalRel (n : ℕ) (x y : RootedOrientableMapClass 0 n) : Prop :=
  if hn : 0 < n then Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn) x y else True

/-- Underlying relation for planar isomorphism on `RootedOrientableMapClass 0 n`. -/
def planarRel (n : ℕ) (x y : RootedOrientableMapClass 0 n) : Prop :=
  if hn : 0 < n then Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn) x y else True

/-- Setoid of spherical isomorphism classes on `RootedOrientableMapClass 0 n`. -/
def sphericalClassSetoid (n : ℕ) : Setoid (RootedOrientableMapClass 0 n) where
  r := sphericalRel n
  iseqv :=
    ⟨fun x ↦ by unfold sphericalRel; split_ifs; exact Relation.EqvGen.refl x,
     fun h ↦ by unfold sphericalRel at h ⊢; split_ifs at h ⊢; exact Relation.EqvGen.symm _ _ h,
     fun h₁ h₂ ↦ by
       unfold sphericalRel at h₁ h₂ ⊢
       split_ifs at h₁ h₂ ⊢
       exact Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- Setoid of planar isomorphism classes on `RootedOrientableMapClass 0 n`. -/
def planarClassSetoid (n : ℕ) : Setoid (RootedOrientableMapClass 0 n) where
  r := planarRel n
  iseqv :=
    ⟨fun x ↦ by unfold planarRel; split_ifs; exact Relation.EqvGen.refl x,
     fun h ↦ by unfold planarRel at h ⊢; split_ifs at h ⊢; exact Relation.EqvGen.symm _ _ h,
     fun h₁ h₂ ↦ by
       unfold planarRel at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢; exact Relation.EqvGen.trans _ _ _ h₁ h₂⟩

theorem sphericalClassSetoid_r {n : ℕ} (hn : 0 < n)
    (x y : RootedOrientableMapClass 0 n) :
    (sphericalClassSetoid n).r x y ↔
      Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn) x y := by
  change sphericalRel n x y ↔ _
  unfold sphericalRel
  split_ifs
  rfl

theorem planarClassSetoid_r {n : ℕ} (hn : 0 < n)
    (x y : RootedOrientableMapClass 0 n) :
    (planarClassSetoid n).r x y ↔
      Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn) x y := by
  change planarRel n x y ↔ _
  unfold planarRel
  split_ifs
  rfl

/-- Canonical type of `n`-edge unoriented spherical graph isomorphism classes. -/
def SphericalGraphClass (n : ℕ) : Type :=
  Quotient (sphericalClassSetoid n)

/-- Canonical type of `n`-edge unoriented planar graph isomorphism classes. -/
def PlanarGraphClass (n : ℕ) : Type :=
  Quotient (planarClassSetoid n)

instance instDecidableEqSphericalGraphClass (n : ℕ)
    [DecidableRel (sphericalClassSetoid n).r] : DecidableEq (SphericalGraphClass n) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (sphericalClassSetoid n).r))

noncomputable instance instFintypeSphericalGraphClass (n : ℕ)
    [DecidableRel (sphericalClassSetoid n).r] : Fintype (SphericalGraphClass n) :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (sphericalClassSetoid n).r))

instance instDecidableEqPlanarGraphClass (n : ℕ)
    [DecidableRel (planarClassSetoid n).r] : DecidableEq (PlanarGraphClass n) :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (planarClassSetoid n).r))

noncomputable instance instFintypePlanarGraphClass (n : ℕ)
    [DecidableRel (planarClassSetoid n).r] : Fintype (PlanarGraphClass n) :=
  @Quotient.fintype _ _ _ (inferInstanceAs (DecidableRel (planarClassSetoid n).r))

private lemma sphericalGen_of_planarGen {n : ℕ} (hn : 0 < n)
    {x y : RootedOrientableMapClass 0 n} (h : RootedOrientableMapClass.PlanarGen hn x y) :
    Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn) x y := by
  let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
  obtain ⟨q, rfl⟩ := e.surjective x
  induction q using Quotient.inductionOn with
  | _ P =>
    rcases P with ⟨P, hP⟩
    rcases h with rfl | rfl
    · rw [faceStep_mk n hn P hP]
      have hrot_inv : P.map.facePerm P.root = (P.map.rot⁻¹) (P.map.edgeRev P.root) := by
        rw [P.map.facePerm_eq_rot_inv_mul_edgeRev, Perm.mul_apply]
      obtain ⟨k, hk_pos, hk⟩ := P.map.rot.injective.mem_periodicPts (P.map.edgeRev P.root)
      change (P.map.rot ^ k) (P.map.edgeRev P.root) = P.map.edgeRev P.root at hk
      have hinv_eq : P.map.rot⁻¹ (P.map.edgeRev P.root) =
          (P.map.rot ^ (k - 1)) (P.map.edgeRev P.root) := by
        apply P.map.rot.injective
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, ← Perm.mul_apply, ← pow_succ',
          Nat.sub_add_cancel hk_pos, hk]
      have hstep1 : Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn)
          (e (Quotient.mk _ ⟨P, hP⟩)) (e (Quotient.mk _ ⟨P.edgeRevStep, hP⟩)) :=
        Relation.EqvGen.rel _ _ (Or.inr (Or.inl (edgeRevStep_mk n hn P hP).symm))
      have hpow : ∀ m : ℕ, ∀ Q : PointedRibbonGraph.{0},
          ∀ hQ : Q.map.IsConnected ∧ Q.map.genus = 0 ∧ Q.map.edgeCount = n,
          Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn)
            (e (Quotient.mk _ ⟨Q, hQ⟩))
            (e (Quotient.mk _ ⟨⟨Q.map, (Q.map.rot ^ m) Q.root⟩, hQ⟩)) := by
        intro m Q hQ
        induction m with
        | zero => simp [Relation.EqvGen.refl]
        | succ m ih =>
          refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl ?_))
          rw [rotStep_mk n hn ⟨Q.map, (Q.map.rot ^ m) Q.root⟩ hQ]
          congr 1
          apply Quotient.sound
          refine ⟨{
            toIso := {
              dart := Equiv.refl _
              map_rot := fun _ ↦ rfl
              map_edgeRev := fun _ ↦ rfl }
            map_root := by
              change (Q.map.rot ^ m) (Q.map.rot Q.root) = Q.map.rot ((Q.map.rot ^ m) Q.root)
              clear ih
              induction m with
              | zero => rfl
              | succ m ihm =>
                rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ← ihm,
                  ← Perm.mul_apply, ← pow_succ'] }⟩
      refine Relation.EqvGen.trans _ _ _ hstep1 ?_
      have h2 := hpow (k - 1) P.edgeRevStep hP
      convert h2 using 2
      apply Quotient.sound
      refine ⟨{
        toIso := {
          dart := Equiv.refl _
          map_rot := fun _ ↦ rfl
          map_edgeRev := fun _ ↦ rfl }
        map_root := hrot_inv.trans hinv_eq }⟩
    · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

/-- Forgetful projection from planar graph classes to spherical graph classes (`n ≥ 1`). -/
def PlanarGraphClass.forgetOuterFace {n : ℕ} (hn : 0 < n) :
    PlanarGraphClass n → SphericalGraphClass n :=
  Quotient.lift (fun x ↦ Quotient.mk (sphericalClassSetoid n) x) fun x y h ↦ by
    change (planarClassSetoid n).r x y at h
    rw [planarClassSetoid_r hn] at h
    apply Quotient.sound
    change (sphericalClassSetoid n).r x y
    rw [sphericalClassSetoid_r hn]
    induction h with
    | rel a b hab => exact sphericalGen_of_planarGen hn hab
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact Relation.EqvGen.symm a b ih
    | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2

@[simp]
theorem PlanarGraphClass.forgetOuterFace_mk {n : ℕ} (hn : 0 < n)
    (x : RootedOrientableMapClass 0 n) :
    PlanarGraphClass.forgetOuterFace hn (Quotient.mk (planarClassSetoid n) x) =
      Quotient.mk (sphericalClassSetoid n) x :=
  rfl

theorem PlanarGraphClass.forgetOuterFace_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (PlanarGraphClass.forgetOuterFace hn) :=
  Quotient.ind fun x ↦ ⟨Quotient.mk (planarClassSetoid n) x, rfl⟩

private lemma dual_monodromy_mem_closure {M : PaperLib.RibbonGraph.{u}} (w : M.monodromyGroup) :
    (w : Perm M.D) ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)) := by
  have hmem : (w : Perm M.D) ∈ M.monodromyGroup := w.2
  exact M.monodromyGroup_def ▸ hmem

private lemma eqvGen_sphericalGen_of_connected {n : ℕ} (hn : 0 < n)
    (M : PaperLib.RibbonGraph.{0}) (hconn : M.IsConnected) (hg : M.genus = 0) (he : M.edgeCount = n)
    (d₀ d : M.D) :
    Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn)
      (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
        (Quotient.mk _ ⟨⟨M, d₀⟩, hconn, hg, he⟩))
      (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
        (Quotient.mk _ ⟨⟨M, d⟩, hconn, hg, he⟩)) := by
  obtain ⟨w', hw_mem, hw⟩ :
      ∃ w' ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)), w' d₀ = d := by
    obtain ⟨w, hw⟩ := (M.isConnected_iff.mp hconn).2.exists_smul_eq d₀ d
    exact ⟨w.1, dual_monodromy_mem_closure w, hw⟩
  rw [← hw]
  clear hw
  induction hw_mem using Subgroup.closure_induction generalizing d₀ with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Relation.EqvGen.rel _ _
        (Or.inl (rotStep_mk n hn ⟨M, d₀⟩ ⟨hconn, hg, he⟩).symm)
    · exact Relation.EqvGen.rel _ _
        (Or.inr (Or.inl (edgeRevStep_mk n hn ⟨M, d₀⟩ ⟨hconn, hg, he⟩).symm))
  | one => simp [Relation.EqvGen.refl]
  | mul x y _ _ hx hy =>
    rw [Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ (hy d₀) (hx (y d₀))
  | inv x _ hx =>
    have h1 := hx (x⁻¹ d₀)
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at h1
    exact Relation.EqvGen.symm _ _ h1

private lemma pointed_out_areUnorientedIso {n : ℕ} (hn : 0 < n)
    (P : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    ((PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn).symm
      (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
        (Quotient.mk _ P))).out.1.map.AreUnorientedIso P.1.map := by
  have hq : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n)
      ((PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn).symm
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
          (Quotient.mk _ P))).out = Quotient.mk _ P := by
    rw [Quotient.out_eq, Equiv.symm_apply_apply]
  obtain ⟨f⟩ := Quotient.exact hq
  exact Or.inl ⟨f.toIso⟩

private lemma areUnorientedIso_of_eqvGen_sphericalGen {n : ℕ} (hn : 0 < n)
    {a b : RootedOrientableMapClass 0 n}
    (h : Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn) a b) :
    let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
    (e.symm a).out.1.map.AreUnorientedIso (e.symm b).out.1.map := by
  let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
  induction h with
  | refl _ => exact PaperLib.RibbonGraph.AreUnorientedIso.refl _
  | symm _ _ _ ih => exact PaperLib.RibbonGraph.AreUnorientedIso.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact PaperLib.RibbonGraph.AreUnorientedIso.trans ih1 ih2
  | rel a b hab =>
    obtain ⟨⟨pa, hpa⟩, ha⟩ : ∃ pa : {P : PointedRibbonGraph.{0} //
        P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n},
        (e.symm a).out = pa := ⟨(e.symm a).out, rfl⟩
    obtain ⟨⟨pb, hpb⟩, hb⟩ : ∃ pb : {P : PointedRibbonGraph.{0} //
        P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n},
        (e.symm b).out = pb := ⟨(e.symm b).out, rfl⟩
    have ha' : a = e (Quotient.mk _ ⟨pa, hpa⟩) := by rw [← ha, Quotient.out_eq, e.apply_symm_apply]
    have hb' : b = e (Quotient.mk _ ⟨pb, hpb⟩) := by rw [← hb, Quotient.out_eq, e.apply_symm_apply]
    rw [ha', hb'] at hab
    change (e.symm a).out.1.map.AreUnorientedIso (e.symm b).out.1.map
    rw [ha, hb]
    change pa.map.AreUnorientedIso pb.map
    rcases hab with hrot | hedge | hmir
    · have h1 : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨pb, hpb⟩ =
          Quotient.mk _ ⟨pa.rotStep, hpa⟩ := e.injective <| by
        rw [hrot, rotStep_mk n hn pa hpa]
      obtain ⟨f⟩ := Quotient.exact h1
      exact Or.inl ⟨f.toIso.symm⟩
    · have h1 : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨pb, hpb⟩ =
          Quotient.mk _ ⟨pa.edgeRevStep, hpa⟩ := e.injective <| by
        rw [hedge, edgeRevStep_mk n hn pa hpa]
      obtain ⟨f⟩ := Quotient.exact h1
      exact Or.inl ⟨f.toIso.symm⟩
    · have hmir_inv : pa.mirrorStep.map.IsConnected ∧
          pa.mirrorStep.map.genus = 0 ∧ pa.mirrorStep.map.edgeCount = n :=
        ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff pa.map).mpr hpa.1,
         (PaperLib.RibbonGraph.genus_mirror pa.map).trans hpa.2.1,
         (PaperLib.RibbonGraph.edgeCount_mirror pa.map).trans hpa.2.2⟩
      have h1 : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨pb, hpb⟩ =
          Quotient.mk _ ⟨pa.mirrorStep, hmir_inv⟩ := e.injective <| by
        rw [hmir, mirrorStep_mk n hn pa hpa]
      obtain ⟨f⟩ := Quotient.exact h1
      exact (PaperLib.RibbonGraph.areUnorientedIso_mirror_left _ _).mp (Or.inl ⟨f.toIso.symm⟩)

/-- Characterization of spherical isomorphism in terms of generator steps on
`RootedOrientableMapClass 0 n`. -/
theorem sphericalRel_iff_areUnorientedIso {n : ℕ} (hn : 0 < n)
    (P Q : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    (sphericalClassSetoid n).r
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn (Quotient.mk _ P))
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn (Quotient.mk _ Q)) ↔
      P.1.map.AreUnorientedIso Q.1.map := by
  let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
  rw [sphericalClassSetoid_r hn]
  constructor
  · intro h
    exact (pointed_out_areUnorientedIso hn P).symm.trans
      ((areUnorientedIso_of_eqvGen_sphericalGen hn h).trans (pointed_out_areUnorientedIso hn Q))
  · rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    · have hroot : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n)
          ⟨⟨P.1.map, f.symm.dart Q.1.root⟩, P.2⟩ = Quotient.mk _ Q :=
        Quotient.sound ⟨{
          toIso := f
          map_root := by
            change f.dart (f.symm.dart Q.1.root) = Q.1.root
            rw [f.symm_dart_apply, f.dart.apply_symm_apply] }⟩
      rw [← hroot]
      exact eqvGen_sphericalGen_of_connected hn P.1.map P.2.1 P.2.2.1 P.2.2.2
        P.1.root (f.symm.dart Q.1.root)
    · have hmir_inv : P.1.mirrorStep.map.IsConnected ∧
          P.1.mirrorStep.map.genus = 0 ∧ P.1.mirrorStep.map.edgeCount = n :=
        ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff P.1.map).mpr P.2.1,
         (PaperLib.RibbonGraph.genus_mirror P.1.map).trans P.2.2.1,
         (PaperLib.RibbonGraph.edgeCount_mirror P.1.map).trans P.2.2.2⟩
      have hmir_step : Relation.EqvGen (RootedOrientableMapClass.SphericalGen hn)
          (e (Quotient.mk _ P))
          (e (Quotient.mk _ ⟨P.1.mirrorStep, hmir_inv⟩)) :=
        Relation.EqvGen.rel _ _ (Or.inr (Or.inr (mirrorStep_mk n hn P.1 P.2).symm))
      let g : (PaperLib.RibbonGraph.mirror P.1.map).Iso Q.1.map := f.ofMirrorTarget
      have hroot : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n)
          ⟨⟨PaperLib.RibbonGraph.mirror P.1.map, g.symm.dart Q.1.root⟩, hmir_inv⟩ =
          Quotient.mk _ Q :=
        Quotient.sound ⟨{
          toIso := g
          map_root := by
            change g.dart (g.symm.dart Q.1.root) = Q.1.root
            rw [g.symm_dart_apply, g.dart.apply_symm_apply] }⟩
      refine Relation.EqvGen.trans _ _ _ hmir_step ?_
      rw [← hroot]
      exact eqvGen_sphericalGen_of_connected hn (PaperLib.RibbonGraph.mirror P.1.map)
        hmir_inv.1 hmir_inv.2.1 hmir_inv.2.2 (P.1.map.rot P.1.root) (g.symm.dart Q.1.root)

/-- Convert a connected genus-zero pointed ribbon graph into a `PlanarGraph` whose outer face is
incident to the root dart. -/
def pointedToPlanarGraph {n : ℕ}
    (P : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) : PlanarGraph.{0} where
  toSpherical := ⟨P.1.map, (P.1.map.isPlanar_iff).mpr ⟨P.2.1, P.2.2.1⟩⟩
  outerFace := P.1.map.faceOf P.1.root

@[simp]
theorem pointedToPlanarGraph_toSpherical_map {n : ℕ}
    (P : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    (pointedToPlanarGraph P).toSpherical.map = P.1.map :=
  rfl

@[simp]
theorem pointedToPlanarGraph_outerFace {n : ℕ}
    (P : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    (pointedToPlanarGraph P).outerFace = P.1.map.faceOf P.1.root :=
  rfl

private lemma pointed_toPlanarGraph_out_iso {n : ℕ} (hn : 0 < n)
    (P : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    PlanarGraph.Iso
      (pointedToPlanarGraph
        ((PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn).symm
          (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
            (Quotient.mk _ P))).out)
      (pointedToPlanarGraph P) := by
  have hq : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n)
      ((PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn).symm
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
          (Quotient.mk _ P))).out = Quotient.mk _ P := by
    rw [Quotient.out_eq, Equiv.symm_apply_apply]
  obtain ⟨f⟩ := Quotient.exact hq
  let Q := ((PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn).symm
    (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
      (Quotient.mk _ P))).out
  let f' : Q.1.map.Iso P.1.map := f.toIso
  have hf' : f'.dart Q.1.root = P.1.root := f.map_root
  refine Or.inl ⟨f', ?_⟩
  change f'.faceEquiv (Q.1.map.faceOf Q.1.root) = P.1.map.faceOf P.1.root
  rw [f'.faceEquiv_faceOf, hf']

private lemma planarIso_of_eqvGen_planarGen {n : ℕ} (hn : 0 < n)
    {a b : RootedOrientableMapClass 0 n}
    (h : Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn) a b) :
    let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
    PlanarGraph.Iso (pointedToPlanarGraph (e.symm a).out)
      (pointedToPlanarGraph (e.symm b).out) := by
  let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
  induction h with
  | refl _ => exact PlanarGraph.Iso.refl _
  | symm _ _ _ ih => exact PlanarGraph.Iso.symm ih
  | trans _ _ _ _ _ ih1 ih2 => exact PlanarGraph.Iso.trans ih1 ih2
  | rel a b hab =>
    obtain ⟨⟨pa, hpa⟩, ha⟩ : ∃ pa : {P : PointedRibbonGraph.{0} //
        P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n},
        (e.symm a).out = pa := ⟨(e.symm a).out, rfl⟩
    obtain ⟨⟨pb, hpb⟩, hb⟩ : ∃ pb : {P : PointedRibbonGraph.{0} //
        P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n},
        (e.symm b).out = pb := ⟨(e.symm b).out, rfl⟩
    have ha' : a = e (Quotient.mk _ ⟨pa, hpa⟩) := by rw [← ha, Quotient.out_eq, e.apply_symm_apply]
    have hb' : b = e (Quotient.mk _ ⟨pb, hpb⟩) := by rw [← hb, Quotient.out_eq, e.apply_symm_apply]
    rw [ha', hb'] at hab
    change PlanarGraph.Iso (pointedToPlanarGraph (e.symm a).out)
      (pointedToPlanarGraph (e.symm b).out)
    rw [ha, hb]
    rcases hab with hface | hmir
    · have h1 : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨pb, hpb⟩ =
          Quotient.mk _ ⟨pa.faceStep, hpa⟩ := e.injective <| by
        rw [hface, faceStep_mk n hn pa hpa]
      obtain ⟨f⟩ := Quotient.exact h1
      let f' : pb.map.Iso pa.map := f.toIso
      have hf' : f'.dart pb.root = pa.map.facePerm pa.root := f.map_root
      refine Or.inl ⟨f'.symm, ?_⟩
      change f'.symm.faceEquiv (pa.map.faceOf pa.root) = pb.map.faceOf pb.root
      rw [← pa.map.faceOf_facePerm pa.root, f'.symm.faceEquiv_faceOf]
      congr 1
      exact f'.dart.injective (by rw [f'.symm_dart_apply, f'.dart.apply_symm_apply, hf'])
    · have hmir_inv : pa.mirrorStep.map.IsConnected ∧
          pa.mirrorStep.map.genus = 0 ∧ pa.mirrorStep.map.edgeCount = n :=
        ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff pa.map).mpr hpa.1,
         (PaperLib.RibbonGraph.genus_mirror pa.map).trans hpa.2.1,
         (PaperLib.RibbonGraph.edgeCount_mirror pa.map).trans hpa.2.2⟩
      have h1 : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n) ⟨pb, hpb⟩ =
          Quotient.mk _ ⟨pa.mirrorStep, hmir_inv⟩ := e.injective <| by
        rw [hmir, mirrorStep_mk n hn pa hpa]
      obtain ⟨f⟩ := Quotient.exact h1
      let f' : pb.map.Iso (PaperLib.RibbonGraph.mirror pa.map) := f.toIso
      have hf' : f'.dart pb.root = pa.map.rot pa.root := f.map_root
      refine PlanarGraph.Iso.symm (Or.inr ⟨f', ?_⟩)
      change PaperLib.RibbonGraph.mirrorFaceEquiv pa.map (f'.faceEquiv (pb.map.faceOf pb.root)) =
        pa.map.faceOf pa.root
      rw [f'.faceEquiv_faceOf, hf']
      let dr : pa.map.D := pa.map.rot pa.root
      have hmir1 : PaperLib.RibbonGraph.mirrorFaceEquiv pa.map
          ((PaperLib.RibbonGraph.mirror pa.map).faceOf dr) =
          pa.map.faceOf (pa.map.rot⁻¹ dr) :=
        PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv pa.map dr
      rw [hmir1]
      dsimp only [dr]
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

/-- Characterization of planar isomorphism in terms of generator steps on
`RootedOrientableMapClass 0 n`. -/
theorem planarRel_iff_planarIso {n : ℕ} (hn : 0 < n)
    (P Q : {P : PointedRibbonGraph.{0} //
      P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n}) :
    (planarClassSetoid n).r
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn (Quotient.mk _ P))
        (PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn (Quotient.mk _ Q)) ↔
      PlanarGraph.Iso (pointedToPlanarGraph P) (pointedToPlanarGraph Q) := by
  let e := PointedRibbonGraph.equivRootedOrientableMapClass.{0} 0 hn
  rw [planarClassSetoid_r hn]
  constructor
  · intro h
    exact (pointed_toPlanarGraph_out_iso hn P).symm.trans
      ((planarIso_of_eqvGen_planarGen hn h).trans (pointed_toPlanarGraph_out_iso hn Q))
  · intro h
    have hdir : ∀ (R S : {P : PointedRibbonGraph.{0} //
        P.map.IsConnected ∧ P.map.genus = 0 ∧ P.map.edgeCount = n})
        (f : R.1.map.Iso S.1.map),
        f.faceEquiv (R.1.map.faceOf R.1.root) = S.1.map.faceOf S.1.root →
        Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn)
          (e (Quotient.mk _ R)) (e (Quotient.mk _ S)) := by
      intro R S f hf
      rw [f.faceEquiv_faceOf, S.1.map.faceOf_eq_faceOf_iff] at hf
      obtain ⟨k, _, hk⟩ := hf.exists_pos_pow_eq_of_mem_periodicPts
        (S.1.map.facePerm.injective.mem_periodicPts (f.dart R.1.root))
      have hpow_face : ∀ (m : ℕ) (x : R.1.map.D),
          Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn)
            (e (Quotient.mk _ ⟨⟨R.1.map, x⟩, R.2⟩))
            (e (Quotient.mk _ ⟨⟨R.1.map, (R.1.map.facePerm ^ m) x⟩, R.2⟩)) := by
        intro m x
        induction m with
        | zero => simp [Relation.EqvGen.refl]
        | succ m ih =>
          refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl ?_))
          rw [faceStep_mk n hn ⟨R.1.map, (R.1.map.facePerm ^ m) x⟩ R.2]
          congr 1
          apply Quotient.sound
          refine ⟨{
            toIso := {
              dart := Equiv.refl _
              map_rot := fun _ ↦ rfl
              map_edgeRev := fun _ ↦ rfl }
            map_root := by
              change (R.1.map.facePerm ^ m) (R.1.map.facePerm x) =
                R.1.map.facePerm ((R.1.map.facePerm ^ m) x)
              clear ih
              induction m with
              | zero => rfl
              | succ m ihm =>
                rw [pow_succ', Perm.mul_apply, Perm.mul_apply, ← ihm,
                  ← Perm.mul_apply, ← pow_succ'] }⟩
      have hmap_pow : ∀ m : ℕ,
          f.dart ((R.1.map.facePerm ^ m) R.1.root) = (S.1.map.facePerm ^ m) (f.dart R.1.root) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, f.map_facePerm, ih]
      have hroot : Quotient.mk (PointedRibbonGraph.pointedTypeSetoid.{0} 0 n)
          ⟨⟨R.1.map, (R.1.map.facePerm ^ k) R.1.root⟩, R.2⟩ = Quotient.mk _ S :=
        Quotient.sound ⟨{ toIso := f, map_root := (hmap_pow k).trans hk }⟩
      have hsteps := hpow_face k R.1.root
      rwa [hroot] at hsteps
    rcases h with ⟨f, hf⟩ | ⟨f, hf⟩
    · exact hdir P Q f hf
    · let f' : P.1.map.Iso (PaperLib.RibbonGraph.mirror Q.1.map) := f
      have hf' : PaperLib.RibbonGraph.mirrorFaceEquiv Q.1.map
          (f'.faceEquiv (P.1.map.faceOf P.1.root)) = Q.1.map.faceOf Q.1.root := hf
      have hmir_inv : P.1.mirrorStep.map.IsConnected ∧
          P.1.mirrorStep.map.genus = 0 ∧ P.1.mirrorStep.map.edgeCount = n :=
        ⟨(PaperLib.RibbonGraph.isConnected_mirror_iff P.1.map).mpr P.2.1,
         (PaperLib.RibbonGraph.genus_mirror P.1.map).trans P.2.2.1,
         (PaperLib.RibbonGraph.edgeCount_mirror P.1.map).trans P.2.2.2⟩
      have hmir_step : Relation.EqvGen (RootedOrientableMapClass.PlanarGen hn)
          (e (Quotient.mk _ P))
          (e (Quotient.mk _ ⟨P.1.mirrorStep, hmir_inv⟩)) :=
        Relation.EqvGen.rel _ _ (Or.inr (mirrorStep_mk n hn P.1 P.2).symm)
      let g : (PaperLib.RibbonGraph.mirror P.1.map).Iso Q.1.map := f'.ofMirrorTarget
      let dr : (PaperLib.RibbonGraph.mirror P.1.map).D := P.1.map.rot P.1.root
      have hg_face : g.faceEquiv ((PaperLib.RibbonGraph.mirror P.1.map).faceOf dr) =
          Q.1.map.faceOf Q.1.root := by
        rw [g.faceEquiv_faceOf]
        change Q.1.map.faceOf (f'.dart (P.1.map.rot P.1.root)) = Q.1.map.faceOf Q.1.root
        rw [← hf', f'.faceEquiv_faceOf]
        let fd : Q.1.map.D := f'.dart P.1.root
        have hmir : PaperLib.RibbonGraph.mirrorFaceEquiv Q.1.map
            ((PaperLib.RibbonGraph.mirror Q.1.map).faceOf (f'.dart P.1.root)) =
            Q.1.map.faceOf (Q.1.map.rot⁻¹ fd) :=
          PaperLib.RibbonGraph.mirrorFaceEquiv_faceOf_rot_inv Q.1.map fd
        rw [hmir]
        congr 1
        have hm := f'.map_rot P.1.root
        change f'.dart (P.1.map.rot P.1.root) = Q.1.map.rot⁻¹ fd at hm
        exact hm
      exact Relation.EqvGen.trans _ _ _ hmir_step (hdir ⟨P.1.mirrorStep, hmir_inv⟩ Q g hg_face)

end CombinatorialMap

end RootedSteps
