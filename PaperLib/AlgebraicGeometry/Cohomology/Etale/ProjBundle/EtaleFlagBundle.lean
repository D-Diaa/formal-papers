/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
public import TauCeti.AlgebraicGeometry.Grassmannian.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper

import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.RingTheory.FittingIdeal.Content
import TauCeti.RingTheory.Grassmannian.ClosedCondition

/-!
# Equivariant Full Flag Scheme Towers, Stabilization, and the Étale Splitting Principle
Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) we build: (1) the proper
`GL_N(R)`-equivariant flag tower `Spec R = F_0 ← F_1 = G(1, R^N) ← ⋯ ← F_N = Fl(R^N)` with
`T_N(R)`-fixed section `s_std`; (2) the `GL_{N₁} × GL_{N₂}`-equivariant pair-flag morphism,
hyperplane immersion, open stabilization complement `U_stab ⊆ ℙ^N_R`, and glued chart retraction;
(3) equivariant Kummer exactness, flat Tate twists, stabilization, Whitney sum, splitting principle,
torus restriction, and concrete ground realizations (`N = 1, 2, 3`, `r = 3, 5`).
## References
* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958).
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé XV, LNM **305**, Springer, 1973.
* A. Grothendieck et al., *SGA 5*, Exposé VII, LNM **589**, Springer, 1977.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres*, Invent. Math. **55** (1979).
-/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open Scheme.IdealSheafData HomogeneousLocalization TopologicalSpace TauCeti TauCeti.SymmetricAlgebra
open Module.Grassmannian PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
open scoped TensorProduct BigOperators
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleFlagBundle
universe u
/-- A group action on a scheme `X` by scheme automorphisms (`\label{def:efb-action}`). -/
abbrev SchemeAction (H : Type u) [Group H] (X : Scheme.{u}) : Type u := H →* Aut X
/-- Structural morphism `ℙ^{N-1}_R ⟶ Spec R` (`\label{def:efb-action}`). -/
abbrev projToSpecR (R : Type u) [CommRing R] (N : ℕ) : projSpaceScheme R N ⟶ Spec (.of R) :=
    TauCeti.SymmetricAlgebra.projToSpec R (Fin N → R)
private abbrev coordSym (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) :=
  _root_.SymmetricAlgebra.ι R (Fin N → R) (Pi.single i 1)
private abbrev basicOpenSym (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) :=
  Proj.basicOpen (SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)) (coordSym R N i)
local notation "Sym[" R ", " N "]" => _root_.SymmetricAlgebra R (Fin N → R)
local notation "Gr[" R ", " N "]" => SymmetricAlgebra.homogeneousSubmodule R (Fin N → R)
local notation "Aw[" R ", " N ", " i "]" => HomogeneousLocalization.Away (Gr[R, N]) (coordSym R N i)
local notation "cS[" R ", " N ", " i "]" => coordSym R N i
private theorem cMem (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) : cS[R, N, i] ∈ Gr[R, N] 1 :=
    SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _
local notation "awayι[" R ", " N ", " i "]" =>
  Proj.awayι (Gr[R, N]) (cS[R, N, i]) (cMem R N i) one_pos
local notation "sp[" f "]" => Spec.map (CommRingCat.ofHom f)
local notation "gMap[" R ", " L "]" => SymmetricAlgebra.gradedMap R L
private theorem span_std (R : Type u) [CommRing R] (N : ℕ) :
    Submodule.span R (Set.range (fun i : Fin N ↦ Pi.single i (1 : R))) = ⊤ := top_unique fun v _ ↦
  (show v = ∑ i, v i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]) ▸
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
/-- Explicit linear equivalence `R^N ≃ₗ[R] R^N` of `g ∈ GL (Fin N) R` (`\label{def:efb-action}`). -/
@[expose] def glLinEquiv (R : Type u) [CommRing R] (N : ℕ) : GL (Fin N) R →* ((Fin N → R) ≃ₗ[R] (Fin
    N → R)) where
  toFun g := LinearEquiv.ofLinearMap (Matrix.toLin' g.1) (Matrix.toLin' g⁻¹.1)
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])
    (LinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec])
  map_one' := LinearEquiv.ext Matrix.one_mulVec
  map_mul' g h := LinearEquiv.ext fun v ↦ (Matrix.mulVec_mulVec v g.1 h.1).symm
/-- Evaluation of `glLinEquiv` (`\label{lem:efb-action}`). -/
@[simp] theorem glLinEquiv_apply (R : Type u) [CommRing R] (N : ℕ) (g : GL (Fin N) R)
    (v : Fin N → R) : glLinEquiv R N g v = Matrix.mulVec g.1 v := rfl
/-- Canonical `GL_N(R)`-action on `ℙ^{N-1}_R = Proj(Sym_R(R^N))` (`\label{def:efb-action}`). -/
@[expose] def glProjSchemeAction (R : Type u) [CommRing R] (N : ℕ) : SchemeAction (GL (Fin N) R)
    (projSpaceScheme R N) := (Proj.symmetricAlgebraAut R (M := Fin N → R)).comp (glLinEquiv R N)
/-! ### 1. Functor-of-Points Representability and Closed Loci over `Spec R` -/
section RepSchemes
private structure Rep (R : Type u) [CommRing R] (X : Scheme.{u}) (pX : X ⟶ Spec (.of R))
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A], Type u) where
  map : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B],
    (A →ₐ[R] B) → F A → F B
  eqv : ∀ (A : Type u) [CommRing A] [Algebra R A],
    F A ≃ { h : Spec (.of A) ⟶ X // h ≫ pX = sp[algebraMap R A] }
  nat : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : F A), (eqv B (map f x)).1 = sp[(f : A →+* B)] ≫ (eqv A x).1
private def grRep (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (k : ℕ) : Rep
    R (scheme R M k) (toSpec R M k) (fun A _ _ ↦ G(k, A ⊗[R] M; A)) where
  map f N := map f N; eqv A _ _ := schemeHomEquiv R M k A
  nat f N := by rw [coe_schemeHomEquiv_apply, coe_schemeHomEquiv_apply]; exact toSchemeHom_map f N
section RepAPI
variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} {pX : X ⟶ Spec (.of R)}
  {pY : Y ⟶ Spec (.of R)} {F G : ∀ (A : Type u) [CommRing A] [Algebra R A], Type u}
private def Rep.toHom (r : Rep R X pX F) {A : Type u} [CommRing A] [Algebra R A] (x : F A) :
    Spec (.of A) ⟶ X := (r.eqv A x).1
@[reassoc (attr := simp)] private theorem rOver (r : Rep R X pX F) {A : Type u} [CommRing A]
    [Algebra R A] (x : F A) : r.toHom x ≫ pX = sp[algebraMap R A] := (r.eqv A x).2
private theorem rInj (r : Rep R X pX F) {A : Type u} [CommRing A] [Algebra R A] :
    Function.Injective (r.toHom (A := A)) := fun _ _ h ↦ (r.eqv A).injective (Subtype.ext h)
private theorem rNat (r : Rep R X pX F) {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (x : F A) :
    r.toHom (r.map f x) = sp[(f : A →+* B)] ≫ r.toHom x := r.nat f x
@[simp] private theorem rSymm (r : Rep R X pX F) {A : Type u} [CommRing A] [Algebra R A]
    (h : { h : Spec (.of A) ⟶ X // h ≫ pX = sp[algebraMap R A] }) :
    r.toHom ((r.eqv A).symm h) = h.1 := congrArg Subtype.val ((r.eqv A).apply_symm_apply h)
private def Rep.equiv (r : Rep R X pX F) (e : ∀ (A : Type u) [CommRing A] [Algebra R A], F A ≃ G A)
    (mG : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B], (A →ₐ[R] B) → G A
    → G B) (he : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R]
    B) (y : G A), (e B).symm (mG f y) = r.map f ((e A).symm y)) : Rep R X pX G :=
  ⟨mG, fun A _ _ ↦ (e A).symm.trans (r.eqv A), fun f y ↦ by
    change r.toHom ((e _).symm (mG f y)) = _; rw [he, rNat]; rfl⟩
private theorem repExt (rX : Rep R X pX F) {f g : X ⟶ Y}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] (x : F A), rX.toHom x ≫ f = rX.toHom x ≫ g) :
    f = g := Scheme.hom_ext_of_forall_spec fun A a ↦ by
  let : Algebra R A := (Spec.preimage (a ≫ pX)).hom.toAlgebra
  have hx : rX.toHom ((rX.eqv A).symm ⟨a, (Spec.map_preimage _).symm⟩) = a := rSymm rX _
  rw [← hx]; exact h A _
private structure NatM (rX : Rep R X pX F) (rY : Rep R Y pY G) where
  fn : ∀ (A : Type u) [CommRing A] [Algebra R A], F A → G A
  nat : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : F A), fn B (rX.map f x) = rY.map f (fn A x)
private def natAff {rX : Rep R X pX F} {rY : Rep R Y pY G} (m : NatM rX rY) {A : CommRingCat.{u}} (a
    : Spec A ⟶ X) : Spec A ⟶ Y :=
  let : Algebra R A := (Spec.preimage (a ≫ pX)).hom.toAlgebra
  rY.toHom (m.fn A ((rX.eqv A).symm ⟨a, (Spec.map_preimage _).symm⟩))
private theorem natAff_eq {rX : Rep R X pX F} {rY : Rep R Y pY G} (m : NatM rX rY) {A : Type u}
    [CommRing A] [i₁ : Algebra R A] (x : F A) : natAff m (rX.toHom x) = rY.toHom (m.fn A x) := by
  let h₁ := @Rep.toHom _ _ _ _ _ rX A _ i₁ x
  let i₂ : Algebra R A := (Spec.preimage (h₁ ≫ pX)).hom.toAlgebra
  let idA : @AlgHom R A A _ _ _ i₁ i₂ := @AlgHom.mk R A A _ _ _ i₁ i₂ (RingHom.id A) fun r ↦
    congrArg (fun θ : CommRingCat.of R ⟶ .of A ↦ θ.hom r) <| Spec.map_injective
      ((@rOver _ _ _ _ _ rX A _ i₁ x).symm.trans (Spec.map_preimage _).symm)
  have hid : sp[(idA : A →+* A)] = 𝟙 (Spec (.of A)) := Spec.map_id _
  have hpt : (@Rep.eqv _ _ _ _ _ rX A _ i₂).symm ⟨h₁, (Spec.map_preimage _).symm⟩ =
      @Rep.map _ _ _ _ _ rX A A _ i₁ _ i₂ idA x := @rInj _ _ _ _ _ rX A _ i₂ _ _ <| by
    rw [@rSymm _ _ _ _ _ rX A _ i₂, @rNat _ _ _ _ _ rX A A _ i₁ _ i₂ idA, hid, Category.id_comp]
  change @Rep.toHom _ _ _ _ _ rY A _ i₂ (@NatM.fn _ _ _ _ _ _ _ _ rX rY m A _ i₂ _) = _
  rw [hpt, @NatM.nat _ _ _ _ _ _ _ _ rX rY m A A _ i₁ _ i₂ idA x,
    @rNat _ _ _ _ _ rY A A _ i₁ _ i₂ idA, hid, Category.id_comp]
private theorem natAff_nat {rX : Rep R X pX F} {rY : Rep R Y pY G} (m : NatM rX rY) {A B :
    CommRingCat.{u}} (φ : Spec B ⟶ Spec A) (a : _ ⟶ X) : natAff m (φ ≫ a) = φ ≫ natAff m a := by
  let : Algebra R A := (Spec.preimage (a ≫ pX)).hom.toAlgebra
  let xa := (rX.eqv A).symm ⟨a, (Spec.map_preimage _).symm⟩
  have hxa : rX.toHom xa = a := rSymm rX _; let ψ := Spec.preimage φ; have hψ := Spec.map_preimage φ
  let : Algebra R B := (Spec.preimage (a ≫ pX) ≫ ψ).hom.toAlgebra
  let f : A →ₐ[R] B := { ψ.hom with commutes' := fun _ ↦ rfl }
  rw [show φ ≫ a = rX.toHom (rX.map f xa) by rw [rNat, hxa]; exact congrArg (· ≫ a) hψ.symm,
    natAff_eq, m.nat, rNat, ← hxa, natAff_eq]; exact congrArg (· ≫ _) hψ
private def homOfNat {rX : Rep R X pX F} {rY : Rep R Y pY G} (m : NatM rX rY) : X ⟶ Y :=
    Scheme.homOfAffinePoints (natAff m) (natAff_nat m)
private theorem toHom_nat {rX : Rep R X pX F} {rY : Rep R Y pY G} (m : NatM rX rY) {A : Type u}
    [CommRing A] [Algebra R A] (x : F A) : rX.toHom x ≫ homOfNat m = rY.toHom (m.fn A x) :=
    (Scheme.comp_homOfAffinePoints _ (natAff_nat m) (rX.toHom x)).trans (natAff_eq m x)
@[reassoc (attr := simp)] private theorem homOfNat_over {rX : Rep R X pX F} {rY : Rep R Y pY G}
    (m : NatM rX rY) : homOfNat m ≫ pY = pX :=
  repExt rX fun _ _ _ _ ↦ by rw [← Category.assoc, toHom_nat, rOver, rOver]
private def actOfFun (rX : Rep R X pX F) {K : Type u} [Group K] (act : K → NatM rX rX) (hone : ∀ (A
    : Type u) [CommRing A] [Algebra R A] (x : F A), (act 1).fn A x = x) (hmul : ∀ (g₁ g₂ : K) (A :
    Type u) [CommRing A] [Algebra R A] (x : F A), (act (g₁ * g₂)).fn A x = (act g₁).fn A ((act
    g₂).fn A x)) : SchemeAction K X :=
  have hc : ∀ g₁ g₂, homOfNat (act g₂) ≫ homOfNat (act g₁) = homOfNat (act (g₁ * g₂)) :=
    fun _ _ ↦ repExt rX fun _ _ _ _ ↦ by
      rw [← Category.assoc, toHom_nat, toHom_nat, toHom_nat, hmul]
  have h1 : homOfNat (act 1) = 𝟙 X :=
    repExt rX fun _ _ _ _ ↦ by rw [toHom_nat, hone, Category.comp_id]
  { toFun := fun g ↦ Aut.of ⟨homOfNat (act g), homOfNat (act g⁻¹),
      (hc g⁻¹ g).trans (by rw [inv_mul_cancel, h1]), (hc g g⁻¹).trans (by rw [mul_inv_cancel, h1])⟩
    map_one' := Aut.ext <| Iso.ext h1
    map_mul' := fun g₁ g₂ ↦ Aut.ext <| Iso.ext (hc g₁ g₂).symm }
private def pbRep (rX : Rep R X pX F) (rY : Rep R Y pY G) : Rep R (pullback pX pY) (pullback.fst pX
    pY ≫ pX) (fun A _ _ ↦ F A × G A) where
  map f p := (rX.map f p.1, rY.map f p.2)
  eqv A _ _ := ⟨fun p ↦ ⟨pullback.lift (rX.toHom p.1) (rY.toHom p.2) ((rOver rX p.1).trans
      (rOver rY p.2).symm), by rw [← Category.assoc, pullback.lift_fst, rOver]⟩,
    fun h ↦ ((rX.eqv A).symm ⟨h.1 ≫ pullback.fst pX pY, (Category.assoc ..).trans h.2⟩,
      (rY.eqv A).symm ⟨h.1 ≫ pullback.snd pX pY, by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]; exact h.2⟩),
    fun _ ↦ Prod.ext (rInj rX <| (rSymm rX _).trans (pullback.lift_fst ..))
      (rInj rY <| (rSymm rY _).trans (pullback.lift_snd ..)),
    fun _ ↦ Subtype.ext <| pullback.hom_ext
      ((pullback.lift_fst ..).trans (rSymm rX _)) ((pullback.lift_snd ..).trans (rSymm rY _))⟩
  nat f p := pullback.hom_ext
    (by simp only [Equiv.coe_fn_mk, pullback.lift_fst, Category.assoc]; exact rX.nat f p.1)
    (by simp only [Equiv.coe_fn_mk, pullback.lift_snd, Category.assoc]; exact rY.nat f p.2)
private structure IdCond (r : Rep R X pX F) where
  id : ∀ (A : Type u) [CommRing A] [Algebra R A], F A → Ideal A
  nat : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : F A), id B (r.map f x) = Ideal.map f (id A x)
@[instance_reducible]
private def sA (pX : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ pX.appLE ⊤ U fun _ _ ↦ trivial).hom.toAlgebra
private def aPt (r : Rep R X pX F) {U : X.Opens} (hU : IsAffineOpen U) : @F Γ(X, U) _ (sA pX U) :=
  let _ := sA pX U
  (r.eqv Γ(X, U)).symm ⟨hU.fromSpec, by rw [IsAffineOpen.fromSpec_comp_eq_SpecMap]; rfl⟩
private theorem toHom_aPt (r : Rep R X pX F) {U : X.Opens} (hU : IsAffineOpen U) : @Rep.toHom _ _ _
    _ _ r Γ(X, U) _ (sA pX U) (aPt r hU) = hU.fromSpec :=
  let _ := sA pX U; rSymm r _
private def closedId {r : Rep R X pX F} (c : IdCond r) : X.IdealSheafData where
  ideal U := @IdCond.id _ _ _ _ _ r c Γ(X, U.1) _ (sA pX U.1) (aPt r U.2)
  map_ideal_basicOpen U f :=
    let _ := sA pX U.1; let _ := sA pX (X.basicOpen f)
    let rf : Γ(X, U.1) →ₐ[R] Γ(X, X.basicOpen f) :=
      { toRingHom := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
        commutes' := fun a ↦ congrArg (fun θ : Γ(Spec (.of R), ⊤) ⟶ _ ↦
          θ.hom ((Scheme.ΓSpecIso (.of R)).inv.hom a))
          (pX.appLE_map (U := ⊤) (fun _ _ ↦ trivial) (homOfLE (X.basicOpen_le f)).op) }
    (c.nat rf (aPt r U.2)).symm.trans <| congrArg (c.id _) <| rInj r <|
      (rNat r rf (aPt r U.2)).trans <| (congrArg (_ ≫ ·) (toHom_aPt r U.2)).trans <|
        (Eq.trans (by change sp[(X.presheaf.map (homOfLE _).op).hom] ≫ _ = _
                      rw [CommRingCat.ofHom_hom]; exact U.2.map_fromSpec (X.affineBasicOpen f).2 _)
          (toHom_aPt r (X.affineBasicOpen f).2).symm)
private theorem comap_closedId {r : Rep R X pX F} (c : IdCond r) {A : Type u} [CommRing A] [Algebra
    R A] (x : F A) : (closedId c).comap (r.toHom x) = ofIdealTop ((c.id A x).map (Scheme.ΓSpecIso
    (.of A)).inv.hom) := by
  let s : Set A := {a | ∃ (U : X.Opens) (_ : IsAffineOpen U),
    Set.range (sp[algebraMap A (Localization.Away a)] ≫ r.toHom x) ⊆ U}
  refine ext_of_comap_openCover (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of A)
      (fun a : s ↦ a.1) (by
        rw [Subtype.range_coe]; by_contra hne; obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hne
        obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ (r.toHom x ⟨m, hm.isPrime⟩)) isOpen_univ
        obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
          |>.exists_subset_of_mem_open (a := (⟨m, hm.isPrime⟩ : Spec (.of A)))
            (u := r.toHom x ⁻¹' U) hpU (U.2.preimage (r.toHom x).continuous)
        exact (PrimeSpectrum.mem_basicOpen _ _).1 hpa
          (hsm (Ideal.subset_span ⟨U, hU, fun _ ⟨q, hq⟩ ↦
            hq ▸ hsub ((PrimeSpectrum.localization_away_comap_range _ a).le ⟨q, rfl⟩)⟩)))).openCover
    fun a ↦ ?_
  obtain ⟨U, hU, hxU⟩ := a.2; let B := Localization.Away a.1
  let ι : A →ₐ[R] B := IsScalarTower.toAlgHom R A B
  have hι : sp[algebraMap A B] ≫ r.toHom x = r.toHom (r.map ι x) := (rNat r ι x).symm
  obtain ⟨φ₀, hφ₀⟩ := Spec.map_surjective (IsOpenImmersion.lift hU.fromSpec (r.toHom (r.map ι x))
    (by rw [hU.range_fromSpec, ← hι]; exact hxU))
  have hfac : Spec.map φ₀ ≫ hU.fromSpec = r.toHom (r.map ι x) := hφ₀ ▸ IsOpenImmersion.lift_fac ..
  let _ := sA pX U
  have hφR : CommRingCat.ofHom (algebraMap R Γ(X, U)) ≫ φ₀ = CommRingCat.ofHom (algebraMap R B) :=
    Spec.map_injective <| by
      rw [Spec.map_comp, ← show hU.fromSpec ≫ pX = sp[algebraMap R Γ(X, U)] by
        rw [IsAffineOpen.fromSpec_comp_eq_SpecMap]; rfl, reassoc_of% hfac, rOver]
  let φ : Γ(X, U) →ₐ[R] B :=
    { φ₀.hom with commutes' := fun t ↦ congrArg (fun θ : CommRingCat.of R ⟶ .of B ↦ θ.hom t) hφR }
  have hpt : r.map φ (aPt r hU) = r.map ι x := rInj r <| by
    rw [rNat, toHom_aPt]; change sp[φ₀.hom] ≫ _ = _; rw [CommRingCat.ofHom_hom]; exact hfac
  rw [← comap_comp]; change (closedId c).comap (sp[algebraMap A B] ≫ r.toHom x) =
    (ofIdealTop _).comap sp[algebraMap A B]
  rw [hι, ← hfac, comap_comp, comap_fromSpec_eq_ofIdealTop, comap_ofIdealTop_map_ΓSpecIso_inv,
    comap_ofIdealTop_map_ΓSpecIso_inv]
  exact congrArg (fun J : Ideal B ↦ ofIdealTop (J.map (Scheme.ΓSpecIso (.of B)).inv.hom))
    ((hpt ▸ c.nat φ (aPt r hU)).symm.trans (c.nat ι x))
private def closedRep {r : Rep R X pX F} (c : IdCond r) : Rep R (closedId c).subscheme ((closedId
    c).subschemeι ≫ pX) (fun A _ _ ↦ { x : F A // c.id A x = ⊥ }) where
  map f x := ⟨r.map f x.1, by rw [c.nat, x.2, Ideal.map_bot]⟩
  eqv A _ _ :=
    let J := closedId c
    have hiff : ∀ x : F A, J ≤ (r.toHom x).ker ↔ c.id A x = ⊥ := fun x ↦ by
      rw [← map_bot, le_map_iff_comap_le, le_bot_iff, comap_closedId c x, ofIdealTop_eq_bot_iff]
      exact Ideal.map_eq_bot_iff_of_injective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).1
    have hinc : ∀ (x : F A) (hx : J ≤ (r.toHom x).ker),
        ((r.toHom x).toImage ≫ inclusion hx) ≫ J.subschemeι = r.toHom x :=
      fun _ _ ↦ by rw [Category.assoc, inclusion_subschemeι, Scheme.Hom.toImage_imageι]
    ⟨fun x ↦ ⟨(r.toHom x.1).toImage ≫ inclusion ((hiff x.1).2 x.2),
        by rw [← Category.assoc, hinc, rOver]⟩,
     fun h ↦ ⟨(r.eqv A).symm ⟨h.1 ≫ J.subschemeι, by rw [Category.assoc, h.2]⟩,
        by rw [← hiff, rSymm]; exact (ker_subschemeι J).ge.trans (Scheme.Hom.le_ker_comp _ _)⟩,
     fun x ↦ Subtype.ext <| rInj r <| (rSymm r _).trans (hinc x.1 _),
     fun _ ↦ Subtype.ext <| (cancel_mono J.subschemeι).1 <| (hinc _ _).trans (rSymm r _)⟩
  nat f x := (cancel_mono (closedId c).subschemeι).1 <| by
    simp only [Equiv.coe_fn_mk, Category.assoc, inclusion_subschemeι, Scheme.Hom.toImage_imageι]
    exact rNat r f x.1
end RepAPI
end RepSchemes
/-! ### 2. Equivariant Full Flag Scheme Tower, Pair-Flag Embedding, and `𝔸¹`-Stabilization -/
section FlagSchemeTower
variable (R : Type u) [CommRing R]
private abbrev bcGL (N : ℕ) (g : GL (Fin N) R) (A : Type u) [CommRing A] [Algebra R A] :=
    (glLinEquiv R N g).baseChange R A (Fin N → R) (Fin N → R)
private theorem grCongr_sub {A M₁ M₂ : Type u} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] {k : ℕ} (e : M₁ ≃ₗ[A] M₂) (Q : G(k, M₁; A)) :
    (e.grassmannianCongr Q).toSubmodule = Q.toSubmodule.map e.toLinearMap :=
    LinearEquiv.toSubmodule_grassmannianCongr_apply ..
section IncId
variable {M : Type u} [AddCommGroup M] [Module R M] {A B : Type u} [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B] {k₁ k₂ : ℕ}
private def incId (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) : Ideal A :=
    (N₂.toSubmodule.map N₁.toSubmodule.mkQ).minorsIdeal 1
private theorem incId_bot (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) : incId R N₁ N₂ = ⊥ ↔
    N₂.toSubmodule ≤ N₁.toSubmodule := by
  have := N₁.projective_quotient
  rw [incId, ← le_bot_iff, Submodule.minorsIdeal_one_le_iff_le_smul_top, Submodule.bot_smul,
    Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
private theorem incId_map (f : A →ₐ[R] B) (N₁ : G(k₁, A ⊗[R] M; A)) (N₂ : G(k₂, A ⊗[R] M; A)) :
    incId R (map f N₁) (map f N₂) = Ideal.map f (incId R N₁ N₂) := by
  algebraize [f.toRingHom]; have hf : IsScalarTower.toAlgHom R A B = f := AlgHom.ext fun _ ↦ rfl
  have := N₁.projective_quotient; let Q₁ := (A ⊗[R] M) ⧸ N₁.toSubmodule
  let eQ : ((B ⊗[R] M) ⧸ (map f N₁).toSubmodule) ≃ₗ[B] B ⊗[A] Q₁ :=
    (Submodule.quotEquivOfEq _ _ ((map_toAlgHom_toSubmodule (B := B) N₁).symm.trans
      (congrArg (fun g ↦ (map g N₁).toSubmodule) hf)).symm).trans
      ((baseChangeMkQ B N₁.toSubmodule).quotKerEquivOfSurjective (baseChangeMkQ_surjective _))
  have hinv : ∀ S : Submodule B _, (S.map eQ.toLinearMap).minorsIdeal 1 = S.minorsIdeal 1 := fun S ↦
    le_antisymm (Submodule.minorsIdeal_one_le_iff.2 fun φ _ ⟨_, hx, h⟩ ↦
      h ▸ (φ.comp eQ.toLinearMap).apply_mem_minorsIdeal_one hx)
      (Submodule.minorsIdeal_one_le_iff.2 fun φ _ hx ↦ by
        simpa using (φ.comp eQ.symm.toLinearMap).apply_mem_minorsIdeal_one
          (Submodule.mem_map_of_mem (f := eQ.toLinearMap) hx))
  have hmk : ∀ z, eQ ((map f N₁).toSubmodule.mkQ (f.toLinearMap.rTensor M z)) =
      (1 : B) ⊗ₜ[A] N₁.toSubmodule.mkQ z := fun z ↦ by
    dsimp only [eQ, LinearEquiv.trans_apply]; rw [Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    have h := baseChangeMkQ_rTensor (B := B) N₁.toSubmodule z; rwa [hf] at h
  rw [incId, incId, ← hinv, show ((map f N₂).toSubmodule.map (map f N₁).toSubmodule.mkQ).map
      eQ.toLinearMap = Submodule.span B (TensorProduct.mk A B Q₁ 1 ''
        (N₂.toSubmodule.map N₁.toSubmodule.mkQ : Set _)) by
    rw [map_toSubmodule_eq_span f N₂, Submodule.map_span, Submodule.map_span]; congr 1; ext y
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
    exact ⟨fun ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, h⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, (hmk z).symm.trans h⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (hmk z).trans h⟩⟩]
  exact (TensorProduct.isBaseChange A Q₁ B).minorsIdeal_one_span_image _
end IncId
/-- A `k`-step partial flag in `A ⊗_R R^N` (`\label{def:efb-flag}`). -/
@[expose] def FlagData (N k : ℕ) (A : Type u) [CommRing A] [Algebra R A] : Type u :=
  { f : ∀ j : Fin k, G(j.1 + 1, A ⊗[R] (Fin N → R); A) //
    ∀ (j : Fin k) (h : j.1 + 1 < k), (f ⟨j.1 + 1, h⟩).toSubmodule ≤ (f j).toSubmodule }
private def FlagData.map {N k : ℕ} {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R
    B] (φ : A →ₐ[R] B) (x : FlagData R N k A) : FlagData R N k B :=
  ⟨fun j ↦ Module.Grassmannian.map φ (x.1 j), fun j h ↦ by
    rw [map_toSubmodule_eq_span, map_toSubmodule_eq_span]
    exact Submodule.span_mono (Set.image_mono (x.2 j h))⟩
private structure FlagPack (N k : ℕ) where
  scheme : Scheme.{u}
  toSpec : scheme ⟶ Spec (.of R)
  rep : Rep R scheme toSpec (FlagData R N k)
  map_eq : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B)
    (x : FlagData R N k A), rep.map f x = FlagData.map R f x
  proper : IsProper toSpec
private def flagStepEq (N k : ℕ) (A : Type u) [CommRing A] [Algebra R A] : { p : FlagData R N (k +
    1) A × G(k + 2, A ⊗[R] (Fin N → R); A) // incId R (p.1.1 ⟨k, Nat.lt_succ_self k⟩) p.2 = ⊥ } ≃
    FlagData R N (k + 2) A where
  toFun p := ⟨fun j ↦ if hj : j.1 < k + 1 then p.1.1.1 ⟨j.1, hj⟩ else
      (show k + 2 = j.1 + 1 by omega) ▸ p.1.2, fun ⟨jv, _⟩ h ↦ by
    dsimp only at h ⊢; by_cases hj1 : jv + 1 < k + 1
    · simp only [hj1, show jv < k + 1 by omega, ↓reduceDIte]; exact p.1.1.2 ⟨jv, by omega⟩ hj1
    · obtain rfl : jv = k := by omega
      simp only [Nat.lt_succ_self, lt_self_iff_false, ↓reduceDIte]; exact (incId_bot R _ _).1 p.2⟩
  invFun x := ⟨(⟨fun j ↦ x.1 ⟨j.1, by omega⟩, fun j h ↦ x.2 ⟨j.1, by omega⟩ (by dsimp; omega)⟩,
      x.1 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩),
    (incId_bot R _ _).2 (x.2 ⟨k, by omega⟩ (Nat.lt_succ_self (k + 1)))⟩
  left_inv _ := Subtype.ext <| Prod.ext (Subtype.ext <| funext fun j ↦ by simp [j.isLt]) (by simp)
  right_inv _ := Subtype.ext <| funext fun ⟨jv, _⟩ ↦ by
    by_cases hj : jv < k + 1
    · simp [hj]
    · obtain rfl : jv = k + 1 := (by omega); simp
private def flagPack (N : ℕ) : (k : ℕ) → FlagPack R N k
  | 0 => ⟨Spec (.of R), 𝟙 _,
      { map := fun f ↦ FlagData.map R f
        eqv := fun A _ _ ↦ ⟨fun _ ↦ ⟨sp[algebraMap R A], Category.comp_id _⟩,
          fun _ ↦ ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩,
          fun _ ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j),
          fun h ↦ Subtype.ext ((Category.comp_id h.1).symm.trans h.2).symm⟩
        nat := fun {A B} _ _ _ _ f _ ↦ by
          change sp[algebraMap R B] = sp[(f : A →+* B)] ≫ sp[algebraMap R A]; rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ (f.commutes r).symm)) },
      fun _ _ ↦ rfl, inferInstanceAs (IsProper (𝟙 (Spec (.of R))))⟩
  | 1 => ⟨scheme R (Fin N → R) 1, toSpec R (Fin N → R) 1, (grRep R (Fin N → R) 1).equiv
      (fun _ _ _ ↦ ⟨fun p ↦ ⟨fun j ↦ (show 1 = j.1 + 1 by omega) ▸ p,
          fun _ h ↦ absurd h (by omega)⟩,
        fun x ↦ x.1 ⟨0, Nat.zero_lt_one⟩, fun _ ↦ rfl,
        fun _ ↦ Subtype.ext (funext fun j ↦ by fin_cases j; rfl)⟩)
      (fun f ↦ FlagData.map R f) (fun _ _ ↦ rfl), fun _ _ ↦ rfl, isProper_toSpec⟩
  | k + 2 =>
    let prev := flagPack N (k + 1); let prodRep := pbRep prev.rep (grRep R (Fin N → R) (k + 2))
    let cond : IdCond prodRep := ⟨fun _ _ _ p ↦ incId R (p.1.1 ⟨k, Nat.lt_succ_self k⟩) p.2,
      fun f p ↦ by
        change incId R ((prev.rep.map f p.1).1 ⟨k, Nat.lt_succ_self k⟩) (map f p.2) = _
        rw [prev.map_eq]; exact incId_map R f _ p.2⟩
    have := prev.proper; have : IsProper (toSpec R (Fin N → R) (k + 2)) := isProper_toSpec
    ⟨(closedId cond).subscheme,
      (closedId cond).subschemeι ≫ pullback.fst prev.toSpec _ ≫ prev.toSpec,
      (closedRep cond).equiv (flagStepEq R N k) (fun f ↦ FlagData.map R f) (fun f y ↦
        Subtype.ext <| Prod.ext (by
          change (⟨fun j ↦ map f (y.1 ⟨j.1, by omega⟩), _⟩ : FlagData R N (k + 1) _) =
            prev.rep.map f _
          rw [prev.map_eq]; rfl) rfl), fun _ _ ↦ rfl, inferInstance⟩
/-- Positive-step partial flag scheme `F_{k+1}(R^N)` (`\label{def:efb-flag-tower}`). -/
def flagSchemePos (N k : ℕ) : Scheme.{u} := (flagPack R N (k + 1)).scheme
/-- **The `k`-step Partial Flag Scheme `F_k(R^N)`** (`\label{def:efb-flag-tower}`). -/
@[expose] def flagScheme (N : ℕ) : ℕ → Scheme.{u} | 0 => Spec (.of R) | k + 1 => flagSchemePos R N k
/-- Structure morphism `F_k(R^N) ⟶ Spec R` (`\label{def:efb-flag-tower}`). -/
def flagToSpec (N : ℕ) : (k : ℕ) → flagScheme R N k ⟶ Spec (.of R)
  | 0 => 𝟙 (Spec (.of R)) | k + 1 => (flagPack R N (k + 1)).toSpec
private def fRep (N : ℕ) : (k : ℕ) → Rep R (flagScheme R N k) (flagToSpec R N k) (FlagData R N k)
  | 0 => (flagPack R N 0).rep | k + 1 => (flagPack R N (k + 1)).rep
private theorem fRep_map (N : ℕ) : ∀ (k : ℕ) {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (x : FlagData R N k A),
    (fRep R N k).map f x = FlagData.map R f x
  | 0, _, _, _, _, _, _, f, x => (flagPack R N 0).map_eq f x
  | k + 1, _, _, _, _, _, _, f, x => (flagPack R N (k + 1)).map_eq f x
private def fTruncM (N k m : ℕ) (h : k ≤ m) : NatM (fRep R N m) (fRep R N k) where
  fn _ _ _ x := ⟨fun j ↦ x.1 ⟨j.1, by omega⟩, fun j hj ↦ x.2 ⟨j.1, by omega⟩ (by dsimp; omega)⟩
  nat f x := Subtype.ext <| funext fun j ↦
    (congrArg (fun d : FlagData R N m _ ↦ d.1 ⟨j.1, by omega⟩) (fRep_map R N m f x)).trans
      (congrArg (fun d : FlagData R N k _ ↦ d.1 j) (fRep_map R N k f
        ⟨fun i ↦ x.1 ⟨i.1, by omega⟩, fun i hi ↦ x.2 ⟨i.1, by omega⟩ (by dsimp; omega)⟩)).symm
/-- Canonical flag-truncation projection `F_m(R^N) ⟶ F_k(R^N)` (`\label{def:efb-flag-tower}`). -/
def flagTrunc (N k m : ℕ) (h : k ≤ m) : flagScheme R N m ⟶ flagScheme R N k := homOfNat (fTruncM R N
    k m h)
/-- Single-step flag projection `F_{k+1}(R^N) ⟶ F_k(R^N)` (`\label{def:efb-flag-tower}`). -/
abbrev flagStepProj (N k : ℕ) : flagScheme R N (k + 1) ⟶ flagScheme R N k := flagTrunc R N k (k + 1)
    (Nat.le_succ k)
/-- `flagTrunc` commutes with `flagToSpec` (`\label{lem:efb-flag-tower}`). -/
@[reassoc (attr := simp)] theorem flagTrunc_toSpec (N k m : ℕ) (h : k ≤ m) : flagTrunc R N k m h ≫
    flagToSpec R N k = flagToSpec R N m := homOfNat_over (fTruncM R N k m h)
@[simp] private theorem flagTrunc_id (N k : ℕ) : flagTrunc R N k k le_rfl = 𝟙 (flagScheme R N k) :=
  repExt (fRep R N k) fun _ _ _ _ ↦ by rw [flagTrunc, toHom_nat, Category.comp_id]; rfl
/-- Truncating to step `0` recovers `flagToSpec` (`\label{lem:efb-flag-tower}`). -/
@[simp] theorem flagTrunc_zero (N m : ℕ) : flagTrunc R N 0 m (Nat.zero_le m) = flagToSpec R N m :=
  (Category.comp_id _).symm.trans (flagTrunc_toSpec R N 0 m (Nat.zero_le m))
/-- Composition law for flag truncations (`\label{lem:efb-flag-tower}`). -/
@[reassoc (attr := simp)] theorem flagTrunc_comp (N k m n : ℕ) (h₁ : k ≤ m) (h₂ : m ≤ n) :
    flagTrunc R N m n h₂ ≫ flagTrunc R N k m h₁ = flagTrunc R N k n (h₁.trans h₂) :=
  repExt (fRep R N n) fun _ _ _ _ ↦ by
    rw [← Category.assoc, flagTrunc, toHom_nat, flagTrunc, toHom_nat, flagTrunc, toHom_nat]; rfl
/-- Properness of `flagToSpec R N k` (`\label{thm:efb-flag-tower}`). -/
theorem isProper_flagToSpec (N : ℕ) : ∀ k, IsProper (flagToSpec R N k)
  | 0 => (flagPack R N 0).proper | k + 1 => (flagPack R N (k + 1)).proper
private theorem rTensor_map_span {M₁ M₂ A B : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup
    M₂] [Module R M₂] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (L : M₁
    →ₗ[R] M₂) (S : Submodule A (A ⊗[R] M₁)) : Submodule.span B (f.toLinearMap.rTensor M₂ '' (S.map
    (L.baseChange A) : Set _)) = (Submodule.span B (f.toLinearMap.rTensor M₁ '' (S : Set _))).map
    (L.baseChange B) := by
  have hL : ∀ u : A ⊗[R] M₁, f.toLinearMap.rTensor M₂ (L.baseChange A u) =
      L.baseChange B (f.toLinearMap.rTensor M₁ u) := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ hx hy => simp [map_add, hx, hy]
  rw [Submodule.map_span]; congr 1; ext w
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, (hL u).symm.trans h⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨_, ⟨u, hu, rfl⟩, (hL u).trans h⟩⟩
private def glFlagDataAct (N k : ℕ) (g : GL (Fin N) R) {A : Type u} [CommRing A] [Algebra R A] (x :
    FlagData R N k A) : FlagData R N k A :=
  ⟨fun j ↦ (bcGL R N g A).grassmannianCongr (x.1 j), fun j h ↦ by
    rw [grCongr_sub, grCongr_sub]; exact Submodule.map_mono (x.2 j h)⟩
private def glActM (N k : ℕ) (g : GL (Fin N) R) : NatM (fRep R N k) (fRep R N k) where
  fn _ _ _ := glFlagDataAct R N k g
  nat f x := by
    rw [fRep_map, fRep_map]; refine Subtype.ext <| funext fun j ↦ Module.Grassmannian.ext ?_
    change ((bcGL R N g _).grassmannianCongr (map f (x.1 j))).toSubmodule =
      (map f ((bcGL R N g _).grassmannianCongr (x.1 j))).toSubmodule
    rw [grCongr_sub, map_toSubmodule_eq_span, map_toSubmodule_eq_span, grCongr_sub]
    exact (rTensor_map_span R f (glLinEquiv R N g).toLinearMap (x.1 j).toSubmodule).symm
private theorem glAct_one (N k : ℕ) {A : Type u} [CommRing A] [Algebra R A] (x : FlagData R N k A) :
    glFlagDataAct R N k 1 x = x := Subtype.ext <| funext fun j ↦ Module.Grassmannian.ext <| by
  change ((bcGL R N 1 A).grassmannianCongr (x.1 j)).toSubmodule = _
  rw [grCongr_sub, show (bcGL R N 1 A).toLinearMap = LinearMap.id from
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp [bcGL, LinearEquiv.baseChange],
    Submodule.map_id]
private theorem glAct_mul (N k : ℕ) (g₁ g₂ : GL (Fin N) R) {A : Type u} [CommRing A] [Algebra R A]
    (x : FlagData R N k A) : glFlagDataAct R N k (g₁ * g₂) x = glFlagDataAct R N k g₁ (glFlagDataAct
    R N k g₂ x) := Subtype.ext <| funext fun j ↦ Module.Grassmannian.ext <| by
    change ((bcGL R N (g₁ * g₂) A).grassmannianCongr (x.1 j)).toSubmodule =
      ((bcGL R N g₁ A).grassmannianCongr ((bcGL R N g₂ A).grassmannianCongr (x.1 j))).toSubmodule
    rw [grCongr_sub, grCongr_sub, grCongr_sub, ← Submodule.map_comp,
      show (bcGL R N (g₁ * g₂) A).toLinearMap =
          (bcGL R N g₁ A).toLinearMap ∘ₗ (bcGL R N g₂ A).toLinearMap from
        TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by simp [bcGL, LinearEquiv.baseChange]]
/-- Positive-step `GL_N(R)`-action on `F_{k+1}(R^N)` (`\label{def:efb-gl-action}`). -/
def glFlagActionPos (N k : ℕ) : SchemeAction (GL (Fin N) R) (flagSchemePos R N k) :=
  actOfFun (fRep R N (k + 1)) (glActM R N (k + 1)) (fun _ _ _ ↦ glAct_one R N (k + 1))
    (fun g₁ g₂ _ _ _ ↦ glAct_mul R N (k + 1) g₁ g₂)
/-- **Canonical `GL_N(R)`-Action on `F_k(R^N)`** (`\label{def:efb-gl-action}`). -/
@[expose] def glFlagAction (N : ℕ) : (k : ℕ) → SchemeAction (GL (Fin N) R) (flagScheme R N k)
  | 0 => 1 | k + 1 => glFlagActionPos R N k
private theorem toHom_glAct (N k : ℕ) (g : GL (Fin N) R) {A : Type u} [CommRing A] [Algebra R A] (x
    : FlagData R N k A) : (fRep R N k).toHom x ≫ (glFlagAction R N k g).asIso.hom = (fRep R N
    k).toHom (glFlagDataAct R N k g x) := by
  cases k with
  | zero =>
    simp only [glFlagAction, MonoidHom.one_apply, Aut.one_asIso, Iso.refl_hom, Category.comp_id]
    exact congrArg (fRep R N 0).toHom (Subtype.ext <| funext fun j ↦ Fin.elim0 j)
  | succ k => unfold glFlagAction glFlagActionPos actOfFun
              dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Aut.of, Aut.asIso]; exact toHom_nat ..
/-- `flagTrunc R N k m h` is strictly `GL_N(R)`-equivariant (`\label{thm:efb-gl-action}`). -/
theorem flagTrunc_equivariant (N k m : ℕ) (h : k ≤ m) (g : GL (Fin N) R) : (glFlagAction R N m
    g).asIso.hom ≫ flagTrunc R N k m h = flagTrunc R N k m h ≫ (glFlagAction R N k g).asIso.hom :=
  repExt (fRep R N m) fun _ _ _ _ ↦ by
    rw [← Category.assoc, ← Category.assoc, toHom_glAct, flagTrunc, toHom_nat, toHom_nat,
      toHom_glAct]; rfl
/-- `glFlagAction` fixes `flagToSpec` (`\label{thm:efb-gl-action}`). -/
@[reassoc (attr := simp)] theorem glFlagAction_toSpec (N k : ℕ) (g : GL (Fin N) R) :
    (glFlagAction R N k g).asIso.hom ≫ flagToSpec R N k = flagToSpec R N k := by
  have h := flagTrunc_equivariant R N 0 k (Nat.zero_le k) g; rw [flagTrunc_zero] at h
  change _ = flagToSpec R N k ≫ (1 : Aut (Spec (.of R))).asIso.hom at h
  rwa [Aut.one_asIso, Iso.refl_hom, Category.comp_id] at h
/-- Diagonal torus embedding `T_N(R) = (Rˣ)^N →* GL_N(R)` (`\label{def:efb-std-flag}`). -/
def diagTorusHom (N : ℕ) : (Fin N → Rˣ) →* GL (Fin N) R where
  toFun t := Units.mkOfMulEqOne (Matrix.diagonal fun i ↦ (t i : R))
    (Matrix.diagonal fun i ↦ (((t i)⁻¹ : Rˣ) : R)) (by simp [Matrix.diagonal_mul_diagonal])
  map_one' := Units.ext (by simp [Matrix.diagonal_one])
  map_mul' _ _ := Units.ext (by simp [Matrix.diagonal_mul_diagonal])
/-- Underlying matrix of `diagTorusHom` (`\label{lem:efb-std-flag}`). -/
@[simp] theorem diagTorusHom_val (N : ℕ) (t : Fin N → Rˣ) : (diagTorusHom R N t).1 = Matrix.diagonal
    fun i ↦ (t i : R) := by simp [diagTorusHom]
private abbrev stdMap (N j : ℕ) (hj : j ≤ N) :=
  (⟨⟨fun (v : Fin N → R) (i : Fin j) ↦ v ⟨i.1, by omega⟩, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ : (Fin N → R) →ₗ[R] (Fin j → R)).liftBaseChange R
/-- The standard `k`-step flag in `R^N` (`k ≤ N`) (`\label{def:efb-std-flag}`). -/
@[expose] def stdFlagPoint (N k : ℕ) (hk : k ≤ N) : FlagData R N k R :=
  let pfx (m : ℕ) (hm : m ≤ N) : (Fin N → R) →ₗ[R] (Fin m → R) :=
    ⟨⟨fun v i ↦ v ⟨i.1, by omega⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  ⟨fun j ↦ ofSurjective ((pfx (j.1 + 1) (by omega)).liftBaseChange R)
      ((leftInverse_fintypeLinearCombination
        (x := fun i : Fin (j.1 + 1) ↦ (1 : R) ⊗ₜ[R] Pi.single (⟨i.1, by omega⟩ : Fin N) (1 : R))
        (fun _ ↦ funext fun _ ↦ by simp [pfx, Pi.single_apply, Fin.ext_iff])).surjective)
      (Module.rankAtStalk_fin_fun (j.1 + 1)),
    fun j h z hz ↦ by
      rw [toSubmodule_ofSurjective, LinearMap.mem_ker] at hz ⊢; refine funext fun i ↦ ?_
      have heq : ∀ w, (pfx (j.1 + 1) (by omega)).liftBaseChange R w i =
          (pfx ((j.1 + 1) + 1) (by omega)).liftBaseChange R w ⟨i.1, by omega⟩ := fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul _ _ => rfl | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
      exact (heq z).trans (congrFun hz ⟨i.1, by dsimp; omega⟩)⟩
/-- **Canonical Standard Flag Section `s_std : Spec R ⟶ F_k(R^N)`** (`\label{def:efb-std-flag}`). -/
def stdFlagSection (N k : ℕ) (hk : k ≤ N) : Spec (.of R) ⟶ flagScheme R N k := (fRep R N k).toHom
    (stdFlagPoint R N k hk)
/-- `stdFlagSection` is a section of `flagToSpec` (`\label{thm:efb-std-flag}`). -/
@[reassoc (attr := simp)] theorem stdFlagSection_toSpec (N k : ℕ) (hk : k ≤ N) :
    stdFlagSection R N k hk ≫ flagToSpec R N k = 𝟙 (Spec (.of R)) := by
  rw [stdFlagSection, rOver]; exact Spec.map_id _
/-- `stdFlagSection` commutes with `flagTrunc` (`\label{thm:efb-std-flag}`). -/
@[reassoc (attr := simp)] theorem stdFlagSection_comp_trunc (N k m : ℕ) (h : k ≤ m) (hm : m ≤ N) :
    stdFlagSection R N m hm ≫ flagTrunc R N k m h = stdFlagSection R N k (h.trans hm) := by
  rw [stdFlagSection, flagTrunc, toHom_nat]; rfl
/-- **Torus Invariance of `stdFlagSection`** (`\label{thm:efb-std-flag}`). -/
theorem stdFlagSection_torus_fixed (N k : ℕ) (hk : k ≤ N) (t : Fin N → Rˣ) : stdFlagSection R N k hk
    ≫ (glFlagAction R N k (diagTorusHom R N t)).asIso.hom = stdFlagSection R N k hk := by
  rw [stdFlagSection, toHom_glAct]; congr 1; refine Subtype.ext <| funext fun j ↦
    Module.Grassmannian.ext ?_
  let e := bcGL R N (diagTorusHom R N t) R
  have hact : ∀ w (i : Fin (j.1 + 1)), stdMap R N (j.1 + 1) (by omega) (e w) i =
      (t ⟨i.1, by omega⟩ : R) * stdMap R N (j.1 + 1) (by omega) w i := fun w i ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      change (a • fun i : Fin (j.1 + 1) ↦ (Matrix.mulVec (Matrix.diagonal fun m ↦ (t m : R)) v)
        ⟨i.1, by omega⟩) i = (t ⟨i.1, by omega⟩ : R) * (a • fun i : Fin (j.1 + 1) ↦ v ⟨i.1, by
          omega⟩) i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]; ring
    | add _ _ h₁ h₂ => simp only [map_add, Pi.add_apply, h₁, h₂, mul_add]
  change (e.grassmannianCongr ((stdFlagPoint R N k hk).1 j)).toSubmodule = _
  rw [grCongr_sub]; ext z; simp only [stdFlagPoint, toSubmodule_ofSurjective, Submodule.mem_map,
    LinearMap.mem_ker]
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ funext fun i ↦ hwz ▸ (hact w i).trans (by simp [congrFun hw i]),
    fun hz ↦ ⟨e.symm z, funext fun i ↦ (Units.isUnit (t ⟨i.1, by omega⟩)).mul_right_eq_zero.mp <| by
      have h0 := congrFun hz i; rwa [← e.apply_symm_apply z, hact (e.symm z) i] at h0,
      e.apply_symm_apply z⟩⟩
/-- Scalar matrices `u • I_N` act trivially on `F_k(R^N)` (`\label{thm:efb-gl-action}`). -/
theorem glFlagAction_scalar_eq_one (N k : ℕ) (u : Rˣ) : glFlagAction R N k (diagTorusHom R N fun _ ↦
    u) = 1 := Aut.ext <| Iso.ext <| repExt (fRep R N k) fun A _ _ x ↦ by
  rw [toHom_glAct, Aut.one_asIso, Iso.refl_hom, Category.comp_id]; congr 1
  refine Subtype.ext <| funext fun j ↦ Module.Grassmannian.ext ?_
  have hsm : ∀ z : A ⊗[R] (Fin N → R), bcGL R N (diagTorusHom R N fun _ ↦ u) A z = algebraMap R A u
      • z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a v =>
      change a ⊗ₜ[R] Matrix.mulVec (Matrix.diagonal fun _ ↦ (u : R)) v = algebraMap R A u • (a ⊗ₜ[R]
        v)
      rw [algebraMap_smul, ← TensorProduct.tmul_smul]; congr 1; ext i; simp [Matrix.mulVec_diagonal]
    | add _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  change ((bcGL R N _ A).grassmannianCongr (x.1 j)).toSubmodule = _; rw [grCongr_sub]; ext z
  exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ (hsm w).symm ▸ (x.1 j).toSubmodule.smul_mem _ hw, fun hz ↦
    ⟨algebraMap R A (u⁻¹ : Rˣ) • z, (x.1 j).toSubmodule.smul_mem _ hz, (hsm _).trans (by
      rw [← mul_smul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
        one_smul])⟩⟩
/-- Block-diagonal `GL_{N₁}(R) × GL_{N₂}(R) →* GL_{N₁+N₂}(R)` (`\label{def:efb-pair-flag}`). -/
def blockDiagGL (N₁ N₂ : ℕ) : GL (Fin N₁) R × GL (Fin N₂) R →* GL (Fin (N₁ + N₂)) R where
  toFun p := Units.map (Matrix.reindexAlgEquiv R R finSumFinEquiv).toMulEquiv.toMonoidHom
    (Units.mkOfMulEqOne (Matrix.fromBlocks p.1.1 0 0 p.2.1) (Matrix.fromBlocks p.1⁻¹.1 0 0 p.2⁻¹.1)
      (by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]))
  map_one' := Units.ext <| by simp [Matrix.fromBlocks_one]
  map_mul' _ _ := Units.ext <| by simp [Units.coe_map, ← map_mul, Matrix.fromBlocks_multiply]
/-- Underlying matrix of `blockDiagGL` (`\label{lem:efb-pair-flag}`). -/
@[simp] theorem blockDiagGL_val (N₁ N₂ : ℕ) (p : GL (Fin N₁) R × GL (Fin N₂) R) : (blockDiagGL R N₁
    N₂ p).1 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1.1 0 0 p.2.1) := by
  simp [blockDiagGL]
private def eProd (N₁ N₂ : ℕ) : (Fin (N₁ + N₂) → R) ≃ₗ[R] (Fin N₁ → R) × (Fin N₂ → R) where
  toFun w := (fun i ↦ w (Fin.castAdd N₂ i), fun j ↦ w (Fin.natAdd N₁ j))
  invFun p := Fin.append p.1 p.2; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  right_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
private def eA (N₁ N₂ : ℕ) (A : Type u) [CommRing A] [Algebra R A] : A ⊗[R] (Fin (N₁ + N₂) → R)
    ≃ₗ[A] (A ⊗[R] (Fin N₁ → R)) × (A ⊗[R] (Fin N₂ → R)) := ((eProd R N₁ N₂).baseChange R A _
    _).trans (TensorProduct.prodRight R A A _ _)
private theorem blockDiagGL_eProd (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) (w : Fin (N₁ + N₂)
    → R) : eProd R N₁ N₂ (glLinEquiv R (N₁ + N₂) (blockDiagGL R N₁ N₂ g) w) = (glLinEquiv R N₁ g.1
    (eProd R N₁ N₂ w).1, glLinEquiv R N₂ g.2 (eProd R N₁ N₂ w).2) := by
  have hL : ∀ i : Fin N₁, (finSumFinEquiv (m := N₁) (n := N₂)).symm (Fin.castAdd N₂ i) = .inl i :=
    fun _ ↦ (finSumFinEquiv (m := N₁) (n := N₂)).symm_apply_eq.mpr rfl
  have hR : ∀ j : Fin N₂, (finSumFinEquiv (m := N₁) (n := N₂)).symm (Fin.natAdd N₁ j) = .inr j :=
    fun _ ↦ (finSumFinEquiv (m := N₁) (n := N₂)).symm_apply_eq.mpr rfl
  refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_) <;>
  · simp only [eProd, glLinEquiv_apply, blockDiagGL, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, MulEquiv.coe_toMonoidHom,
      Units.val_mkOfMulEqOne, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finSumFinEquiv (m := N₁) (n := N₂)), Fintype.sum_sum_type]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hL, hR]
private theorem prodMap_sub {A M₁ M₂ : Type u} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e₁ : M₁ ≃ₗ[A] M₁) (e₂ : M₂ ≃ₗ[A] M₂) (S₁ : Submodule A M₁) (S₂
    : Submodule A M₂) : (S₁.prod S₂).map (e₁.prodCongr e₂).toLinearMap = (S₁.map
    e₁.toLinearMap).prod (S₂.map e₂.toLinearMap) := by
  ext ⟨u, v⟩; simp only [Submodule.mem_map, Submodule.mem_prod, LinearEquiv.coe_coe,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2⟩ ↦ ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩,
    fun ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩ ↦ ⟨⟨a, b⟩, ⟨ha, hb⟩, h1, h2⟩⟩
section PairAux
variable {N₁ N₂ : ℕ} {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
private theorem eA_map_gr {k : ℕ} (f : A →ₐ[R] B) (Q : G(k, A ⊗[R] (Fin (N₁ + N₂) → R); A)) : (map f
    Q).toSubmodule.map (eA R N₁ N₂ B).toLinearMap = Submodule.span B (Prod.map
    (f.toLinearMap.rTensor _) (f.toLinearMap.rTensor _) '' (Q.toSubmodule.map (eA R N₁ N₂
    A).toLinearMap : Set _)) := by
  have hT : ∀ z, eA R N₁ N₂ B (f.toLinearMap.rTensor _ z) =
      (f.toLinearMap.rTensor _ (eA R N₁ N₂ A z).1, f.toLinearMap.rTensor _ (eA R N₁ N₂ A z).2) :=
    fun z ↦ by induction z using TensorProduct.inductionOn with
      | tmul _ _ => rfl | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  rw [map_toSubmodule_eq_span, Submodule.map_span]; congr 1; ext w
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, (hT z).symm.trans h⟩,
    fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨_, ⟨z, hz, rfl⟩, (hT z).trans h⟩⟩
private theorem eA_blockDiag_comm (g : GL (Fin N₁) R × GL (Fin N₂) R) : (eA R N₁ N₂ A).toLinearMap
    ∘ₗ (bcGL R (N₁ + N₂) (blockDiagGL R N₁ N₂ g) A).toLinearMap = ((bcGL R N₁ g.1 A).prodCongr (bcGL
    R N₂ g.2 A)).toLinearMap ∘ₗ (eA R N₁ N₂ A).toLinearMap :=
  LinearMap.ext fun z ↦ by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, eA, bcGL,
        LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, TensorProduct.prodRight_tmul,
        LinearEquiv.prodCongr_apply, blockDiagGL_eProd]
    | add _ _ h₁ h₂ =>
      simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢; exact congrArg₂ (· + ·) h₁ h₂
private theorem span_prod_rT {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] (f : A →ₐ[R] B) (S₁ : Submodule A (A ⊗[R] M₁)) (S₂ : Submodule A (A ⊗[R] M₂)) :
    Submodule.span B (Prod.map (f.toLinearMap.rTensor M₁) (f.toLinearMap.rTensor M₂) '' (S₁.prod S₂
    : Set _)) = (Submodule.span B (f.toLinearMap.rTensor M₁ '' (S₁ : Set _))).prod (Submodule.span B
    (f.toLinearMap.rTensor M₂ '' (S₂ : Set _))) := by
  let P := Submodule.span B (Prod.map (f.toLinearMap.rTensor M₁) (f.toLinearMap.rTensor M₂) ''
    (S₁.prod S₂ : Set _))
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨⟨u, v⟩, ⟨hu, hv⟩, h⟩ ↦
      h ▸ ⟨Submodule.subset_span ⟨u, hu, rfl⟩, Submodule.subset_span ⟨v, hv, rfl⟩⟩)
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  have h1 : (x, (0 : B ⊗[R] M₂)) ∈ P :=
    (Submodule.span_mono (show LinearMap.inl B _ _ '' (f.toLinearMap.rTensor M₁ '' (S₁ : Set _)) ⊆
      _ by rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨(u, 0), ⟨hu, zero_mem _⟩, by simp⟩))
      (by rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem (f := LinearMap.inl B _ _) hx)
  have h2 : ((0 : B ⊗[R] M₁), y) ∈ P :=
    (Submodule.span_mono (show LinearMap.inr B _ _ '' (f.toLinearMap.rTensor M₂ '' (S₂ : Set _)) ⊆
      _ by rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨(0, v), ⟨zero_mem _, hv⟩, by simp⟩))
      (by rw [← Submodule.map_span]; exact Submodule.mem_map_of_mem (f := LinearMap.inr B _ _) hy)
  exact (by simpa using add_mem h1 h2 : (x, y) ∈ P)
private theorem rTensor_top_span {M : Type u} [AddCommGroup M] [Module R M] (f : A →ₐ[R] B) :
    Submodule.span B (f.toLinearMap.rTensor M '' ((⊤ : Submodule A (A ⊗[R] M)) : Set _)) = ⊤ :=
  top_unique fun y _ ↦ by induction y using TensorProduct.inductionOn with
    | tmul b v => exact (show b ⊗ₜ[R] v = b • f.toLinearMap.rTensor M ((1 : A) ⊗ₜ[R] v) by
        simp [TensorProduct.smul_tmul']) ▸
        Submodule.smul_mem _ b (Submodule.subset_span ⟨_, trivial, rfl⟩)
    | add _ _ h₁ h₂ => exact add_mem (h₁ trivial) (h₂ trivial)
private theorem eA_ofSurj {k : ℕ} {Q : Type u} [AddCommGroup Q] [Module A Q] [Module.Projective A Q]
    [Module.Finite A Q] (L : (A ⊗[R] (Fin N₁ → R)) × (A ⊗[R] (Fin N₂ → R)) →ₗ[A] Q) (hL :
    Function.Surjective L) (hr : ∀ p : PrimeSpectrum A, Module.rankAtStalk Q p = k) : ((eA R N₁ N₂
    A).symm.grassmannianCongr (ofSurjective L hL hr)).toSubmodule.map (eA R N₁ N₂ A).toLinearMap =
    LinearMap.ker L := by
  rw [grCongr_sub, ← Submodule.map_comp, show (eA R N₁ N₂ A).toLinearMap ∘ₗ
    (eA R N₁ N₂ A).symm.toLinearMap = LinearMap.id from LinearMap.ext fun _ ↦ by simp,
    Submodule.map_id, toSubmodule_ofSurjective]
private def liftLeftQ {k : ℕ} (Q : G(k, A ⊗[R] (Fin N₁ → R); A)) : G(k, A ⊗[R] (Fin (N₁ + N₂) → R);
    A) :=
  have := Q.projective_quotient; have := Q.finite_quotient
  (eA R N₁ N₂ A).symm.grassmannianCongr <| ofSurjective (Q.toSubmodule.mkQ ∘ₗ LinearMap.fst A _ _)
    ((Submodule.mkQ_surjective _).comp Prod.fst_surjective) (fun x ↦ Q.rankAtStalk_eq x)
private theorem liftLeftQ_eA {k : ℕ} (Q : G(k, A ⊗[R] (Fin N₁ → R); A)) : (liftLeftQ R (N₂ := N₂)
    Q).toSubmodule.map (eA R N₁ N₂ A).toLinearMap = Q.toSubmodule.prod ⊤ :=
  have := Q.projective_quotient; have := Q.finite_quotient
  by rw [liftLeftQ, eA_ofSurj]; ext ⟨u, v⟩; simp [Submodule.mem_prod]
private theorem liftLeftQ_map {k : ℕ} (f : A →ₐ[R] B) (Q : G(k, A ⊗[R] (Fin N₁ → R); A)) : liftLeftQ
    R (N₂ := N₂) (map f Q) = map f (liftLeftQ R (N₂ := N₂) Q) :=
  Module.Grassmannian.ext <| Submodule.map_injective_of_injective (eA R N₁ N₂ B).injective <| by
    rw [liftLeftQ_eA, eA_map_gr, liftLeftQ_eA, span_prod_rT, rTensor_top_span,
      map_toSubmodule_eq_span f Q]
private theorem liftLeftQ_glAct {k : ℕ} (g : GL (Fin N₁) R × GL (Fin N₂) R)
    (Q : G(k, A ⊗[R] (Fin N₁ → R); A)) :
    liftLeftQ R (N₂ := N₂) ((bcGL R N₁ g.1 A).grassmannianCongr Q) =
      (bcGL R (N₁ + N₂) (blockDiagGL R N₁ N₂ g) A).grassmannianCongr (liftLeftQ R (N₂ := N₂) Q) :=
  Module.Grassmannian.ext <| Submodule.map_injective_of_injective (eA R N₁ N₂ A).injective <| by
    rw [liftLeftQ_eA, grCongr_sub, grCongr_sub, ← Submodule.map_comp, eA_blockDiag_comm R g,
      Submodule.map_comp, liftLeftQ_eA, prodMap_sub, Submodule.map_top, LinearEquiv.range]
private def pairPt (p : FlagData R N₁ N₁ A × FlagData R N₂ N₂ A) (j : Fin (N₁ + N₂)) : G(j.1 + 1, A
    ⊗[R] (Fin (N₁ + N₂) → R); A) := if hj : j.1 < N₁ then liftLeftQ R (p.1.1 ⟨j.1, hj⟩) else
    have := (p.2.1 ⟨j.1 - N₁, by omega⟩).projective_quotient
    have := (p.2.1 ⟨j.1 - N₁, by omega⟩).finite_quotient
    (eA R N₁ N₂ A).symm.grassmannianCongr <| ofSurjective
      ((tensorFinLinearEquiv R A N₁).toLinearMap.prodMap
        (p.2.1 ⟨j.1 - N₁, by omega⟩).toSubmodule.mkQ)
      ((tensorFinLinearEquiv R A N₁).surjective.prodMap (Submodule.mkQ_surjective _))
      (fun x ↦ by rw [Module.rankAtStalk_prod, Pi.add_apply, Module.rankAtStalk_fin_fun N₁ x,
        (p.2.1 ⟨j.1 - N₁, by omega⟩).rankAtStalk_eq x]; dsimp only; omega)
private theorem pairPt_eA (p : FlagData R N₁ N₁ A × FlagData R N₂ N₂ A) (j : Fin (N₁ + N₂)) : (∀ hj
    : j.1 < N₁, (pairPt R p j).toSubmodule.map (eA R N₁ N₂ A).toLinearMap = (p.1.1 ⟨j.1,
    hj⟩).toSubmodule.prod ⊤) ∧ (∀ hj : ¬ j.1 < N₁, (pairPt R p j).toSubmodule.map (eA R N₁ N₂
    A).toLinearMap = (⊥ : Submodule A _).prod (p.2.1 ⟨j.1 - N₁, by omega⟩).toSubmodule) :=
  ⟨fun hj ↦ by simp only [pairPt, hj, ↓reduceDIte, liftLeftQ_eA], fun hj ↦ by
    have := (p.2.1 ⟨j.1 - N₁, by omega⟩).projective_quotient
    have := (p.2.1 ⟨j.1 - N₁, by omega⟩).finite_quotient
    simp only [pairPt, hj, ↓reduceDIte]
    exact (eA_ofSurj R _ _ _).trans (by ext ⟨u, v⟩; simp [Submodule.mem_prod])⟩
private def pairData (p : FlagData R N₁ N₁ A × FlagData R N₂ N₂ A) : FlagData R (N₁ + N₂) (N₁ + N₂)
    A := ⟨pairPt R p, fun j h ↦ by
    rw [← Submodule.map_le_map_iff_of_injective (eA R N₁ N₂ A).injective]
    by_cases hj1 : j.1 + 1 < N₁
    · rw [(pairPt_eA R p _).1 hj1, (pairPt_eA R p j).1 (by omega)]
      exact Submodule.prod_mono (p.1.2 ⟨j.1, by omega⟩ hj1) le_rfl
    · by_cases hj : j.1 < N₁
      · rw [(pairPt_eA R p _).2 hj1, (pairPt_eA R p j).1 hj]
        exact Submodule.prod_mono bot_le le_top
      · rw [(pairPt_eA R p _).2 hj1, (pairPt_eA R p j).2 hj]; refine Submodule.prod_mono le_rfl ?_
        have hlt : j.1 - N₁ + 1 < N₂ := by omega
        rw [show (⟨j.1 + 1 - N₁, by omega⟩ : Fin N₂) = ⟨j.1 - N₁ + 1, hlt⟩ from
          Fin.ext (by dsimp; omega)]; exact p.2.2 ⟨j.1 - N₁, by omega⟩ hlt⟩
end PairAux
private abbrev pRep (N₁ N₂ : ℕ) := pbRep (fRep R N₁ N₁) (fRep R N₂ N₂)
private def pairDataM (N₁ N₂ : ℕ) : NatM (pRep R N₁ N₂) (fRep R (N₁ + N₂) (N₁ + N₂)) where
  fn _ _ _ := pairData R
  nat {A B} _ _ _ _ f p := by
    change pairData R ((fRep R N₁ N₁).map f p.1, (fRep R N₂ N₂).map f p.2) = _
    rw [fRep_map, fRep_map, fRep_map]; refine Subtype.ext <| funext fun j ↦ ?_
    by_cases hj : j.1 < N₁
    · simp only [pairData, FlagData.map, pairPt, hj, ↓reduceDIte]; exact liftLeftQ_map R f _
    · refine Module.Grassmannian.ext <|
        Submodule.map_injective_of_injective (eA R N₁ N₂ _).injective ?_
      change (pairPt R (FlagData.map R f p.1, FlagData.map R f p.2) j).toSubmodule.map _ =
        (map f (pairPt R p j)).toSubmodule.map _
      rw [eA_map_gr, (pairPt_eA R _ j).2 hj, (pairPt_eA R p j).2 hj, span_prod_rT]
      have hbot : Submodule.span B (f.toLinearMap.rTensor (Fin N₁ → R) ''
          ((⊥ : Submodule A (A ⊗[R] (Fin N₁ → R))) : Set _)) = ⊥ :=
        bot_unique <| Submodule.span_le.mpr <| by
          rintro _ ⟨w, h, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_bot] at h
          rw [h, map_zero]; exact zero_mem _
      rw [hbot]; exact congrArg (⊥ : Submodule B _).prod (map_toSubmodule_eq_span f _)
/-- **Pair-Flag Map** `Fl(R^{N₁}) ×_S Fl(R^{N₂}) ⟶ Fl(R^{N₁+N₂})` (`\label{def:efb-pair-flag}`). -/
def pairFlagEmbed (N₁ N₂ : ℕ) : pullback (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂) ⟶ flagScheme R
    (N₁ + N₂) (N₁ + N₂) := homOfNat (pairDataM R N₁ N₂)
/-- `pairFlagEmbed` lies over `Spec R` (`\label{lem:efb-pair-flag}`). -/
@[reassoc (attr := simp)] theorem pairFlagEmbed_toSpec (N₁ N₂ : ℕ) : pairFlagEmbed R N₁ N₂ ≫
    flagToSpec R (N₁ + N₂) (N₁ + N₂) = pullback.fst (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂) ≫
    flagToSpec R N₁ N₁ := homOfNat_over (pairDataM R N₁ N₂)
private def pairActM (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) : NatM (pRep R N₁ N₂) (pRep R
    N₁ N₂) where
  fn _ _ _ p := (glFlagDataAct R N₁ N₁ g.1 p.1, glFlagDataAct R N₂ N₂ g.2 p.2)
  nat f p := Prod.ext ((glActM R N₁ N₁ g.1).nat f p.1) ((glActM R N₂ N₂ g.2).nat f p.2)
/-- Product action on `Fl(R^{N₁}) ×_S Fl(R^{N₂})` (`\label{def:efb-pair-flag}`). -/
def pairFlagAction (N₁ N₂ : ℕ) : SchemeAction (GL (Fin N₁) R × GL (Fin N₂) R) (pullback (flagToSpec
    R N₁ N₁) (flagToSpec R N₂ N₂)) := actOfFun (pRep R N₁ N₂) (pairActM R N₁ N₂)
  (fun _ _ _ p ↦ Prod.ext (glAct_one R N₁ N₁ p.1) (glAct_one R N₂ N₂ p.2)) (fun g₁ g₂ _ _ _ p ↦
    Prod.ext (glAct_mul R N₁ N₁ g₁.1 g₂.1 p.1) (glAct_mul R N₂ N₂ g₁.2 g₂.2 p.2))
private theorem toHom_pairAct (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) {A : Type u} [CommRing
    A] [Algebra R A] (p : FlagData R N₁ N₁ A × FlagData R N₂ N₂ A) : (pRep R N₁ N₂).toHom p ≫
    (pairFlagAction R N₁ N₂ g).asIso.hom = (pRep R N₁ N₂).toHom ((pairActM R N₁ N₂ g).fn A p) := by
  unfold pairFlagAction actOfFun; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk, Aut.of, Aut.asIso]
  exact toHom_nat ..
/-- First projection of `Fl(R^{N₁}) ×_S Fl(R^{N₂})` is equivariant (`\label{lem:efb-pair-flag}`). -/
theorem pairFlag_fst_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) : (pairFlagAction R
    N₁ N₂ g).asIso.hom ≫ pullback.fst (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂) = pullback.fst _ _ ≫
    (glFlagAction R N₁ N₁ g.1).asIso.hom := repExt (pRep R N₁ N₂) fun _ _ _ _ ↦ by
  rw [← Category.assoc, toHom_pairAct, ← Category.assoc]
  change pullback.lift .. ≫ pullback.fst _ _ = (pullback.lift .. ≫ pullback.fst _ _) ≫ _
  rw [pullback.lift_fst, pullback.lift_fst, toHom_glAct]; rfl
/-- Second projection of `pairFlagEquiv` is equivariant (`\label{lem:efb-pair-flag}`). -/
theorem pairFlag_snd_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) : (pairFlagAction R
    N₁ N₂ g).asIso.hom ≫ pullback.snd (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂) = pullback.snd _ _ ≫
    (glFlagAction R N₂ N₂ g.2).asIso.hom := repExt (pRep R N₁ N₂) fun _ _ _ _ ↦ by
  rw [← Category.assoc, toHom_pairAct, ← Category.assoc]
  change pullback.lift .. ≫ pullback.snd _ _ = (pullback.lift .. ≫ pullback.snd _ _) ≫ _
  rw [pullback.lift_snd, pullback.lift_snd, toHom_glAct]; rfl
/-- **`GL_{N₁}(R) × GL_{N₂}(R)`-Equivariance of `pairFlagEmbed`** (`\label{thm:efb-pair-flag}`). -/
theorem pairFlagEmbed_equivariant (N₁ N₂ : ℕ) (g : GL (Fin N₁) R × GL (Fin N₂) R) : (pairFlagAction
    R N₁ N₂ g).asIso.hom ≫ pairFlagEmbed R N₁ N₂ = pairFlagEmbed R N₁ N₂ ≫ (glFlagAction R (N₁ + N₂)
    (N₁ + N₂) (blockDiagGL R N₁ N₂ g)).asIso.hom := repExt (pRep R N₁ N₂) fun A _ _ p ↦ by
    rw [← Category.assoc, ← Category.assoc, toHom_pairAct, pairFlagEmbed, toHom_nat, toHom_nat,
      toHom_glAct]; congr 1; refine Subtype.ext <| funext fun j ↦ ?_
    by_cases hj : j.1 < N₁
    · simp only [pairDataM, pairActM, pairData, glFlagDataAct, pairPt, hj, ↓reduceDIte]
      exact liftLeftQ_glAct R g _
    · refine Module.Grassmannian.ext <|
        Submodule.map_injective_of_injective (eA R N₁ N₂ A).injective ?_
      change (pairPt R _ j).toSubmodule.map _ = ((bcGL R (N₁ + N₂) (blockDiagGL R N₁ N₂ g)
        A).grassmannianCongr (pairPt R p j)).toSubmodule.map _
      rw [grCongr_sub, ← Submodule.map_comp, eA_blockDiag_comm R g, Submodule.map_comp,
        (pairPt_eA R _ j).2 hj, (pairPt_eA R p j).2 hj, prodMap_sub, Submodule.map_bot]
      change (⊥ : Submodule A _).prod ((bcGL R N₂ g.2 A).grassmannianCongr _).toSubmodule = _
      rw [grCongr_sub]
/-- Top-left block stabilization embedding `GL_N(R) →* GL_{N+1}(R)` (`\label{def:efb-stab}`). -/
@[expose] def blockTopLeftGL (N : ℕ) : GL (Fin N) R →* GL (Fin (N + 1)) R :=
  (blockDiagGL R N 1).comp (MonoidHom.prod (MonoidHom.id _) 1)
/-- Evaluation of `blockTopLeftGL` (`\label{lem:efb-stab}`). -/
@[simp] theorem blockTopLeftGL_apply (N : ℕ) (g : GL (Fin N) R) :
    blockTopLeftGL R N g = blockDiagGL R N 1 (g, 1) := rfl
private def padG1M (N : ℕ) : NatM (fRep R N 1) (fRep R (N + 1) 1) where
  fn _ _ _ x := ⟨fun j ↦ (show 1 = j.1 + 1 by omega) ▸ liftLeftQ R (N₂ := 1)
    (x.1 ⟨0, Nat.zero_lt_one⟩), fun _ h ↦ absurd h (by omega)⟩
  nat f x := by
    rw [fRep_map R N 1]; refine Eq.trans ?_ (fRep_map R (N + 1) 1 f _).symm
    exact Subtype.ext <| funext fun j ↦ by fin_cases j; exact liftLeftQ_map R f _
/-- **Hyperplane Immersion `F_1(R^N) ↪ F_1(R^{N+1})`** (`\label{def:efb-stab}`). -/
def flagHyperplaneEmbed (N : ℕ) : flagScheme R N 1 ⟶ flagScheme R (N + 1) 1 := homOfNat (padG1M R N)
@[reassoc (attr := simp)] private theorem flagHyperplaneEmbed_toSpec (N : ℕ) : flagHyperplaneEmbed R
    N ≫ flagToSpec R (N + 1) 1 = flagToSpec R N 1 := homOfNat_over (padG1M R N)
/-- `flagHyperplaneEmbed` is `GL_N(R)`-equivariant (`\label{thm:efb-stab}`). -/
theorem flagHyperplaneEmbed_equivariant (N : ℕ) (g : GL (Fin N) R) : (glFlagAction R N 1
    g).asIso.hom ≫ flagHyperplaneEmbed R N = flagHyperplaneEmbed R N ≫ (glFlagAction R (N + 1) 1
    (blockTopLeftGL R N g)).asIso.hom := repExt (fRep R N 1) fun _ _ _ _ ↦ by
    rw [← Category.assoc, ← Category.assoc, toHom_glAct, flagHyperplaneEmbed, toHom_nat, toHom_nat,
      toHom_glAct]; congr 1
    exact Subtype.ext <| funext fun j ↦ by fin_cases j; exact liftLeftQ_glAct R (g, 1) _
private abbrev bFst1 (N : ℕ) : (Fin (N + 1) → R) →ₗ[R] (Fin N → R) :=
  ⟨⟨fun v i ↦ v (Fin.castAdd 1 i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
private def bInl1 (N : ℕ) := (eProd R N 1).symm.toLinearMap ∘ₗ LinearMap.inl R (Fin N → R) (Fin 1 →
    R)
private theorem bFst1_bInl1 (N : ℕ) : bFst1 R N ∘ₗ bInl1 R N = LinearMap.id :=
  LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [bInl1, eProd]
private theorem blockTopLeft_mv (N : ℕ) (g : GL (Fin N) R) (w : Fin (N + 1) → R) : (∀ i : Fin N,
    glLinEquiv R (N + 1) (blockTopLeftGL R N g) w i.castSucc = glLinEquiv R N g (bFst1 R N w) i) ∧
    glLinEquiv R (N + 1) (blockTopLeftGL R N g) w (Fin.last N) = w (Fin.last N) :=
  have h := blockDiagGL_eProd R N 1 (g, 1) w
  ⟨fun i ↦ congrFun (congrArg Prod.fst h) i, by
    rw [show Fin.last N = Fin.natAdd N (0 : Fin 1) from Fin.ext (by simp)]
    simpa [eProd, blockTopLeftGL] using congrFun (congrArg Prod.snd h) 0⟩
/-- The infinity morphism `p_∞ = [0 : ⋯ : 0 : 1] : Spec R ⟶ ℙ^N_R` (`\label{def:efb-stab}`). -/
@[expose] def projInfinitySection (N : ℕ) : Spec (.of R) ⟶ projSpaceScheme R (N + 1) :=
  let ev : (Fin (N + 1) → R) →ₗ[R] R := ⟨⟨fun v ↦ v (Fin.last N), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  sp[Away.lift (Gr[R, N + 1]) (_root_.SymmetricAlgebra.lift ev).toRingHom (by
    change IsUnit (_root_.SymmetricAlgebra.lift ev (_root_.SymmetricAlgebra.ι R _ _))
    rw [_root_.SymmetricAlgebra.lift_ι_apply]; simp [ev])] ≫
    Proj.awayι (Gr[R, N + 1]) (_root_.SymmetricAlgebra.ι R (Fin (N + 1) → R) (Pi.single
      (Fin.last N) 1)) (SymmetricAlgebra.ι_mem_homogeneousSubmodule R _ _) one_pos
/-- **Open Stabilization Complement `U_stab = ⋃_{i < N} D_+(X_i)`** (`\label{def:efb-stab}`). -/
@[expose] def projStabComplement (N : ℕ) : (projSpaceScheme R (N + 1)).Opens :=
  ⨆ i : Fin N, Proj.basicOpen (Gr[R, N + 1])
    (_root_.SymmetricAlgebra.ι R (Fin (N + 1) → R) (Pi.single i.castSucc 1))
local notation "Us[" R ", " N "]" => projStabComplement R N
private theorem gMap_bFst_c (N : ℕ) (i : Fin N) : gMap[R, bFst1 R N] (cS[R, N + 1, i.castSucc]) =
    cS[R, N, i] := by
  rw [SymmetricAlgebra.gradedMap_apply, coordSym, SymmetricAlgebra.map_apply_ι]
  congr 1; ext j; simp [bFst1, Pi.single_apply, Fin.ext_iff]
/-- Hyperplane morphism `ℙ^{N-1}_R ⟶ ℙ^N_R` (`X_N = 0`) (`\label{def:efb-stab}`). -/
@[expose] def projHyperplaneEmbed (N : ℕ) : projSpaceScheme R N ⟶ projSpaceScheme R (N + 1) :=
  let p : (Fin (N + 1) → R) →ₗ[R] (Fin N → R) :=
    ⟨⟨fun v i ↦ v (Fin.castAdd 1 i), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  Proj.map gMap[R, p] (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (by
    simpa [Function.Surjective, SymmetricAlgebra.gradedMap_apply] using
      SymmetricAlgebra.map_surjective R p (Function.LeftInverse.surjective
        (g := fun v ↦ Fin.append v (0 : Fin 1 → R)) fun v ↦ funext fun i ↦ by
          simp [p, Fin.append_left])))
/-- **`GL_N(R)`-Equivariant Hyperplane Section `ℙ^{N-1}_R ⟶ U_stab`** (`\label{def:efb-stab}`). -/
@[expose] def projHyperplaneSection (N : ℕ) : projSpaceScheme R N ⟶ (Us[R, N]).toScheme :=
  IsOpenImmersion.lift (Us[R, N]).ι (projHyperplaneEmbed R N) (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (by
      rw [iSup_basicOpen_ι_eq_top R (Fin N → R) _ (span_std R N)]
      trivial : x ∈ (⨆ i : Fin N, basicOpenSym R N i : (projSpaceScheme R N).Opens))
    have hpre : projHyperplaneEmbed R N ⁻¹ᵁ basicOpenSym R (N + 1) i.castSucc =
        basicOpenSym R N i := by
      rw [projHyperplaneEmbed, basicOpenSym, Proj.map_preimage_basicOpen, gMap_bFst_c]
    exact Opens.mem_iSup.mpr ⟨i, (SetLike.ext_iff.mp hpre x).mpr hi⟩)
/-- `projHyperplaneSection` lifts `projHyperplaneEmbed` (`\label{lem:efb-stab}`). -/
@[reassoc (attr := simp)] theorem projHyperplaneSection_comp_ι (N : ℕ) :
    projHyperplaneSection R N ≫ (Us[R, N]).ι = projHyperplaneEmbed R N :=
  IsOpenImmersion.lift_fac ..
/-- `glProjAction` under `blockTopLeftGL` preserves `U_stab` (`\label{lem:efb-stab}`). -/
theorem glProjAction_blockTopLeft_preserves_stab (N : ℕ) (g : GL (Fin N) R) :
    Set.range ((Us[R, N]).ι ≫ (glProjSchemeAction R (N + 1) (blockTopLeftGL R N g)).asIso.hom) ⊆
      (Us[R, N] : Set _) := by
  rintro _ ⟨x, rfl⟩; obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2; by_contra hnot
  let φ := glLinEquiv R (N + 1) (blockTopLeftGL R N g)
  have hv : Pi.single i.castSucc (1 : R) = ∑ j, g.1 j i • φ.symm (Pi.single j.castSucc 1) :=
    φ.injective <| by
      rw [map_sum]; simp only [map_smul, LinearEquiv.apply_symm_apply]; ext m
      refine Fin.lastCases (by rw [(blockTopLeft_mv R N g _).2]; simp [Finset.sum_apply,
        Fin.castSucc_ne_last]) (fun k ↦ by rw [(blockTopLeft_mv R N g _).1]; simp [glLinEquiv_apply,
          bFst1, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply, show ∀ x : Fin N,
          Fin.castAdd 1 x = i.castSucc ↔ x = i from fun _ ↦ by simp [Fin.ext_iff]]) m
  have hmem : ∀ j : Fin N, SymmetricAlgebra.map R φ.symm.toLinearMap
      (cS[R, N + 1, j.castSucc]) ∈ x.1.asHomogeneousIdeal := fun j ↦ by
    by_contra h; exact hnot (Opens.mem_iSup.mpr ⟨j, (SetLike.ext_iff.mp (by
      simp [glProjSchemeAction, Proj.symmetricAlgebraAut_apply, basicOpenSym,
        Proj.map_preimage_basicOpen, SymmetricAlgebra.gradedMap_apply, φ] :
      (glProjSchemeAction R (N + 1) (blockTopLeftGL R N g)).asIso.hom ⁻¹ᵁ basicOpenSym R (N + 1)
        j.castSucc = Proj.basicOpen (Gr[R, N + 1]) (SymmetricAlgebra.map R φ.symm.toLinearMap
          (cS[R, N + 1, j.castSucc]))) x.1).2 h⟩)
  have heq : _root_.SymmetricAlgebra.ι R (Fin (N + 1) → R) (Pi.single i.castSucc 1) =
      ∑ j, g.1 j i • SymmetricAlgebra.map R φ.symm.toLinearMap (cS[R, N + 1, j.castSucc]) := by
    rw [hv, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, coordSym, SymmetricAlgebra.map_apply_ι]; rfl
  exact hi (heq ▸ Submodule.sum_mem _ fun j _ ↦ by
    rw [Algebra.smul_def]; exact x.1.asHomogeneousIdeal.toIdeal.mul_mem_left _ (hmem j))
/-- **Canonical `GL_N(R)`-Action on `U_stab`** (`\label{def:efb-stab}`). -/
def glProjStabComplementAction (N : ℕ) : SchemeAction (GL (Fin N) R) (Us[R, N]).toScheme :=
  let liftG (g : GL (Fin N) R) := IsOpenImmersion.lift (Us[R, N]).ι
    ((Us[R, N]).ι ≫ (glProjSchemeAction R (N + 1) (blockTopLeftGL R N g)).asIso.hom)
    (by rw [Scheme.Opens.range_ι]; exact glProjAction_blockTopLeft_preserves_stab R N g)
  have hmul : ∀ g₁ g₂, liftG g₁ ≫ liftG g₂ = liftG (g₂ * g₁) := fun g₁ g₂ ↦
    (cancel_mono (Us[R, N]).ι).1 <| by
      simp only [liftG, Category.assoc, IsOpenImmersion.lift_fac]
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, ← Iso.trans_hom,
        ← Aut.mul_asIso, ← map_mul, ← map_mul]
  have hone : liftG 1 = 𝟙 _ := (cancel_mono (Us[R, N]).ι).1 <| by
    simp only [liftG, IsOpenImmersion.lift_fac, map_one, Aut.one_asIso, Iso.refl_hom,
      Category.comp_id, Category.id_comp]
  { toFun := fun g ↦ Aut.of ⟨liftG g, liftG g⁻¹, (hmul g g⁻¹).trans (by rw [inv_mul_cancel, hone]),
      (hmul g⁻¹ g).trans (by rw [mul_inv_cancel, hone])⟩
    map_one' := Aut.ext <| Iso.ext hone
    map_mul' := fun _ _ ↦ Aut.ext <| Iso.ext (hmul _ _).symm }
/-- Open immersion `U_stab ↪ ℙ^N_R` is `GL_N(R)`-equivariant (`\label{thm:efb-stab}`). -/
theorem projStabComplement_ι_equivariant (N : ℕ) (g : GL (Fin N) R) : (glProjStabComplementAction R
    N g).asIso.hom ≫ (Us[R, N]).ι = (Us[R, N]).ι ≫ (glProjSchemeAction R (N + 1) (blockTopLeftGL R N
    g)).asIso.hom := IsOpenImmersion.lift_fac ..
/-- `projHyperplaneSection` is `GL_N(R)`-equivariant (`\label{thm:efb-stab}`). -/
theorem projHyperplaneSection_equivariant (N : ℕ) (g : GL (Fin N) R) : (glProjSchemeAction R N
    g).asIso.hom ≫ projHyperplaneSection R N = projHyperplaneSection R N ≫
    (glProjStabComplementAction R N g).asIso.hom :=
  (cancel_mono (Us[R, N]).ι).1 <| by
    rw [Category.assoc, Category.assoc, projHyperplaneSection_comp_ι,
      projStabComplement_ι_equivariant, ← Category.assoc, projHyperplaneSection_comp_ι]
    simp only [glProjSchemeAction, MonoidHom.coe_comp, Function.comp_apply,
      Proj.symmetricAlgebraAut_apply, Proj.symmetricAlgebraMapIso_hom, projHyperplaneEmbed,
      ← Proj.map_comp, SymmetricAlgebra.gradedMap_comp]
    congr 2; refine LinearMap.ext fun w ↦ funext fun i ↦ ?_
    change (g⁻¹.1.mulVec (bFst1 R N w)) i = (blockTopLeftGL R N g)⁻¹.1.mulVec w (Fin.castAdd 1 i)
    rw [show Fin.castAdd 1 i = i.castSucc from Fin.ext rfl, ← map_inv]
    exact ((blockTopLeft_mv R N g⁻¹ w).1 i).symm
private def stabChF (N : ℕ) (i : Fin N) :
    Spec (.of Aw[R, N + 1, i.castSucc]) ⟶ (Us[R, N]).toScheme :=
  IsOpenImmersion.lift (Us[R, N]).ι awayι[R, N + 1, i.castSucc] (by
    rw [Scheme.Opens.range_ι]
    exact (SetLike.coe_set_eq.mpr (Proj.opensRange_awayι _ _ _ one_pos)).subset.trans
      (le_iSup (fun j : Fin N ↦ basicOpenSym R (N + 1) j.castSucc) i))
private theorem stabChF_comp_ι (N : ℕ) (i : Fin N) :
    stabChF R N i ≫ (Us[R, N]).ι = awayι[R, N + 1, i.castSucc] := IsOpenImmersion.lift_fac ..
private def stabCov (N : ℕ) : (Us[R, N]).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers (Fin N) (fun i ↦ Spec (.of Aw[R, N + 1, i.castSucc])) (stabChF R N)
    (map_prop := fun _ ↦ by unfold stabChF; infer_instance) fun x ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
      obtain ⟨y, hy⟩ := (SetLike.ext_iff.mp (Proj.opensRange_awayι _ _ _ one_pos) x.1).mpr hi
      exact ⟨i, y, (Us[R, N]).ι.isOpenEmbedding.injective <|
        (Scheme.Hom.comp_apply _ _ y).symm.trans
          ((congrArg (fun f ↦ f y) (stabChF_comp_ι R N i)).trans hy)⟩
private theorem gMap_bInl_c (N : ℕ) (i : Fin N) :
    gMap[R, bInl1 R N] (cS[R, N, i]) = cS[R, N + 1, i.castSucc] := by
  rw [SymmetricAlgebra.gradedMap_apply, coordSym, SymmetricAlgebra.map_apply_ι]; congr 1
  exact funext fun j ↦ Fin.addCases (fun _ ↦ by simp [bInl1, eProd, Pi.single_apply, Fin.ext_iff])
    (fun k ↦ by fin_cases k; simp [bInl1, eProd, Fin.ext_iff, Nat.ne_of_gt i.isLt]) j
private def stabHom (N : ℕ) (i : Fin N) : Aw[R, N, i] →+* Aw[R, N + 1, i.castSucc] :=
  HomogeneousLocalization.map gMap[R, bInl1 R N] (by
    rintro _ ⟨n, rfl⟩; exact ⟨n, by dsimp only; rw [map_pow, gMap_bInl_c]⟩)
private theorem awCompStab (N : ℕ) (i j a b : Fin N) (hab : cS[R, N, i] * cS[R, N, j] = cS[R, N, a]
    * cS[R, N, b]) (hab' : cS[R, N + 1, i.castSucc] * cS[R, N + 1, j.castSucc] =
    cS[R, N + 1, a.castSucc] * cS[R, N + 1, b.castSucc]) : (awayMap (Gr[R, N + 1]) (cMem R (N + 1)
    b.castSucc) hab').comp (stabHom R N a) = (HomogeneousLocalization.map gMap[R, bInl1 R N]
      (by rintro _ ⟨n, rfl⟩; exact ⟨n, by dsimp only; rw [map_pow, map_mul, gMap_bInl_c,
        gMap_bInl_c]⟩) : Away (Gr[R, N]) (cS[R, N, i] * cS[R, N, j]) →+* Away (Gr[R, N + 1])
      (cS[R, N + 1, i.castSucc] * cS[R, N + 1, j.castSucc])).comp
      (awayMap (Gr[R, N]) (cMem R N b) hab) := by
  ext z; obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective (Gr[R, N]) (cMem R N a) z
  have h1 : stabHom R N a (Away.mk (Gr[R, N]) (cMem R N a) n s hs) = Away.mk (Gr[R, N + 1])
      (cMem R (N + 1) a.castSucc) n (gMap[R, bInl1 R N] s) (gMap[R, bInl1 R N].map_mem hs) := by
    apply val_injective; simp only [stabHom, Away.mk, map_mk, val_mk]
    exact congrArg _ (Subtype.ext (by dsimp only; rw [map_pow, gMap_bInl_c]))
  have h2 : awayMap (Gr[R, N]) (cMem R N b) hab (Away.mk (Gr[R, N]) (cMem R N a) n s hs) =
      Away.mk (Gr[R, N]) (SetLike.mul_mem_graded (cMem R N i) (cMem R N j)) n (s * cS[R, N, b] ^ n)
        (by rw [show n • (1 + 1) = n • 1 + n • 1 by ring]
            exact SetLike.mul_mem_graded hs (SetLike.pow_mem_graded n (cMem R N b))) :=
    val_injective _ (by rw [awayMap_mk, Away.val_mk])
  simp only [RingHom.comp_apply]; rw [h1, awayMap_mk, h2]
  simp only [Away.mk, map_mk, val_mk, map_mul, map_pow, gMap_bInl_c]
/-- **Canonical Glued Chart Projection `U_stab ⟶ ℙ^{N-1}_R`** (`\label{def:efb-stab}`). -/
def projStabProj (N : ℕ) : (Us[R, N]).toScheme ⟶ projSpaceScheme R N :=
  (stabCov R N).glueMorphisms (fun i ↦ sp[stabHom R N i] ≫ awayι[R, N, i]) fun (i j : Fin N) ↦ by
    let aᵢ := awayι[R, N + 1, i.castSucc]; let aⱼ := awayι[R, N + 1, j.castSucc]
    let fᵢ := stabChF R N i; let fⱼ := stabChF R N j
    let e := Proj.pullbackAwayιIso (Gr[R, N + 1]) (cMem R (N + 1) i.castSucc) one_pos
      (cMem R (N + 1) j.castSucc) one_pos rfl
    let p : pullback fᵢ fⱼ ⟶ pullback aᵢ aⱼ := pullback.lift (pullback.fst fᵢ fⱼ) (pullback.snd _ _)
      (by dsimp only [aᵢ, aⱼ, fᵢ, fⱼ]; rw [← stabChF_comp_ι R N i, ← stabChF_comp_ι R N j,
        ← Category.assoc, ← Category.assoc, pullback.condition])
    have hf : (p ≫ e.hom) ≫ e.inv ≫ pullback.fst aᵢ aⱼ = pullback.fst fᵢ fⱼ := by simp [p]
    have hs : (p ≫ e.hom) ≫ e.inv ≫ pullback.snd aᵢ aⱼ = pullback.snd fᵢ fⱼ := by simp [p]
    change pullback.fst fᵢ fⱼ ≫ (sp[stabHom R N i] ≫ awayι[R, N, i]) =
      pullback.snd fᵢ fⱼ ≫ (sp[stabHom R N j] ≫ awayι[R, N, j])
    rw [← hf, ← hs]; simp only [Category.assoc]; refine congrArg (p ≫ ·) (congrArg (e.hom ≫ ·) ?_)
    rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, awCompStab R N i j i j rfl rfl,
      awCompStab R N i j j i (mul_comm _ _) (mul_comm _ _), CommRingCat.ofHom_comp,
      CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
/-- `projHyperplaneSection` is a right inverse of `projStabProj` (`\label{thm:efb-stab}`). -/
theorem projHyperplaneSection_comp_projStabProj (N : ℕ) :
    projHyperplaneSection R N ≫ projStabProj R N = 𝟙 (projSpaceScheme R N) := by
  refine (Scheme.Cover.mkOfCovers (Fin N) (fun i ↦ Spec (.of Aw[R, N, i])) (fun i ↦ awayι[R, N, i])
    fun x ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (by
        rw [iSup_basicOpen_ι_eq_top R (Fin N → R) _ (span_std R N)]; trivial :
          x ∈ (⨆ i : Fin N, basicOpenSym R N i : (projSpaceScheme R N).Opens))
      exact ⟨i, (SetLike.ext_iff.mp (Proj.opensRange_awayι _ _ _ one_pos) x).mpr hi⟩).hom_ext _ _
    fun (i : Fin N) ↦ ?_
  let hm : Aw[R, N + 1, i.castSucc] →+* Aw[R, N, i] := HomogeneousLocalization.map
    gMap[R, bFst1 R N] (by rintro _ ⟨n, rfl⟩; exact ⟨n, by dsimp only; rw [map_pow, gMap_bFst_c]⟩)
  have hchart : awayι[R, N, i] ≫ projHyperplaneSection R N = sp[hm] ≫ stabChF R N i :=
    (cancel_mono (Us[R, N]).ι).1 <| by
      rw [Category.assoc, projHyperplaneSection_comp_ι, Category.assoc, stabChF_comp_ι]
      exact (show ∀ (g : Sym[R, N]) (hg : g ∈ Gr[R, N] 1)
          (h : gMap[R, bFst1 R N] (cS[R, N + 1, i.castSucc]) = g),
          Proj.awayι (Gr[R, N]) g hg one_pos ≫ projHyperplaneEmbed R N =
          sp[(HomogeneousLocalization.map gMap[R, bFst1 R N] (by rintro _ ⟨n, rfl⟩; exact ⟨n, by
            dsimp only; rw [map_pow, h]⟩) : Aw[R, N + 1, i.castSucc] →+* Away (Gr[R, N]) g)] ≫
          awayι[R, N + 1, i.castSucc] from by
            rintro _ _ rfl
            exact Proj.awayι_comp_map gMap[R, bFst1 R N] _ one_pos _ (cMem R (N + 1) i.castSucc))
        (cS[R, N, i]) (cMem R N i) (gMap_bFst_c R N i)
  have hS : sp[hm] ≫ sp[stabHom R N i] = 𝟙 _ := (Spec.map_comp ..).symm.trans <| by
    rw [← CommRingCat.ofHom_comp, show hm.comp (stabHom R N i) = RingHom.id _ by
      ext z; obtain ⟨n, s, hs, rfl⟩ := Away.mk_surjective (Gr[R, N]) (cMem R N i) z
      have hcomp : ∀ w : Sym[R, N], gMap[R, bFst1 R N] (gMap[R, bInl1 R N] w) = w := fun w ↦
        congrArg (fun f : Gr[R, N] →+*ᵍ Gr[R, N] ↦ f w) (show gMap[R, bFst1 R N].comp
          gMap[R, bInl1 R N] = GradedRingHom.id _ by
            rw [SymmetricAlgebra.gradedMap_comp, bFst1_bInl1, SymmetricAlgebra.gradedMap_id])
      change (hm (stabHom R N i (Away.mk (Gr[R, N]) (cMem R N i) n s hs))).val = _
      simp only [hm, stabHom, Away.mk, map_mk, val_mk, RingHom.id_apply, hcomp]]
    exact Spec.map_id _
  have hgl : (stabCov R N).f i ≫ projStabProj R N = sp[stabHom R N i] ≫ awayι[R, N, i] :=
    (stabCov R N).ι_glueMorphisms _ _ i
  change awayι[R, N, i] ≫ projHyperplaneSection R N ≫ projStabProj R N = awayι[R, N, i] ≫ 𝟙 _
  rw [← Category.assoc, hchart, Category.assoc]
  exact (congrArg (sp[hm] ≫ ·) hgl).trans
    (by rw [← Category.assoc, hS, Category.id_comp, Category.comp_id])
end FlagSchemeTower
/-! ### 3. Equivariant Étale Stabilization, Splitting Principle, Torus Restriction & Whitney Sum -/
section EquivChernTheory
/-- Invertibility of `r` in `R` transfers to `Γ(F_k(R^N), ⊤)` (`\label{lem:efb-etale}`). -/
theorem isUnit_flagGlobalSections (R : Type u) [CommRing R] (N k r : ℕ) (hr : IsUnit (r : R)) :
    IsUnit (r : Γ(flagScheme R N k, ⊤)) := by
  simpa only [map_natCast] using
    hr.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (flagToSpec R N k).appTop).hom
/-- **`GL_N(R)`-Equivariant Kummer Sequence on `F_k(R^N)`** (`\label{thm:efb-etale-kummer}`). -/
theorem shortExact_equivEtaleKummer_flagScheme (R : Type u) [CommRing R] (N k r : ℕ)
    (hr : IsUnit (r : R)) : (equivEtaleKummerShortComplex (GL (Fin N) R) (flagScheme R N k)
      (glFlagAction R N k) r).ShortExact :=
  shortExact_equivEtaleKummerSequence _ _ _ r (isUnit_flagGlobalSections R N k r hr)
/-- **Stalkwise Flatness of Étale Tate Twists on `F_k(R^N)`** (`\label{thm:efb-etale-tate}`). -/
theorem isStalkwiseFlat_tateTwist_flagScheme (R : Type u) [CommRing R] (N k r m : ℕ)
    (hr : IsUnit (r : R)) :
    IsStalkwiseFlat (ZModULift.{u} r) (tateTwistEtaleSheaf (flagScheme R N k) r m) :=
  isStalkwiseFlat_tateTwistEtaleSheaf (flagScheme R N k) r (isUnit_flagGlobalSections R N k r hr) m
/-- A scheme equipped with a discrete group action (`\label{def:efb-pkg}`). -/
structure EquivScheme where
  /-- Acting discrete group. -/
  grp : Type u
  /-- Group instance on `grp`. -/
  [instGroup : Group grp]
  /-- Underlying scheme. -/
  scheme : Scheme.{u}
  /-- Group action homomorphism `grp →* Aut scheme`. -/
  act : SchemeAction grp scheme
attribute [instance] EquivScheme.instGroup
/-- An equivariant morphism `(φ, f)` between `EquivScheme`s (`\label{def:efb-pkg}`). -/
@[ext] structure EquivHom (A B : EquivScheme.{u}) where
  /-- Group homomorphism `φ : A.grp →* B.grp`. -/
  homGrp : A.grp →* B.grp
  /-- Scheme morphism `f : A.scheme ⟶ B.scheme`. -/
  homScheme : A.scheme ⟶ B.scheme
  /-- Equivariance `A.act g ≫ f = f ≫ B.act (φ g)`. -/
  comm : ∀ g, (A.act g).asIso.hom ≫ homScheme = homScheme ≫ (B.act (homGrp g)).asIso.hom
/-- Identity equivariant morphism (`\label{def:efb-pkg}`). -/
@[expose] def EquivHom.id (A : EquivScheme.{u}) : EquivHom A A :=
  ⟨MonoidHom.id _, 𝟙 _, fun _ ↦ by simp⟩
/-- Composition of equivariant morphisms (`\label{def:efb-pkg}`). -/
@[expose] def EquivHom.comp {A B D : EquivScheme.{u}} (u : EquivHom A B) (v : EquivHom B D) :
    EquivHom A D := ⟨v.homGrp.comp u.homGrp, u.homScheme ≫ v.homScheme, fun g ↦ by
  rw [← Category.assoc, u.comm g, Category.assoc, v.comm (u.homGrp g), Category.assoc]; rfl⟩
/-- `Spec R` with trivial `H`-action (`\label{def:efb-pkg}`). -/
abbrev specEquiv (R : Type u) [CommRing R] (H : Type u) [Group H] : EquivScheme.{u} := ⟨H, Spec (.of
    R), 1⟩
/-- `F_k(R^N)` with its canonical `GL_N(R)`-action (`\label{def:efb-pkg}`). -/
abbrev flagEquiv (R : Type u) [CommRing R] (N k : ℕ) : EquivScheme.{u} := ⟨GL (Fin N) R, flagScheme
    R N k, glFlagAction R N k⟩
/-- `F_1(R^{N+1})` with restricted `GL_N(R)`-action via `blockTopLeftGL` (`\label{def:efb-pkg}`). -/
abbrev stabEquiv (R : Type u) [CommRing R] (N : ℕ) : EquivScheme.{u} := ⟨GL (Fin N) R, flagScheme R
    (N + 1) 1, (glFlagAction R (N + 1) 1).comp (blockTopLeftGL R N)⟩
/-- `Fl(R^{N₁}) ×_S Fl(R^{N₂})` with its product action (`\label{def:efb-pkg}`). -/
abbrev pairFlagEquiv (R : Type u) [CommRing R] (N₁ N₂ : ℕ) : EquivScheme.{u} := ⟨GL (Fin N₁) R × GL
    (Fin N₂) R, pullback (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂), pairFlagAction R N₁ N₂⟩
/-- Group-restriction morphism on `Spec R` (`\label{def:efb-pkg}`). -/
@[expose] def EquivHom.ofGroup (R : Type u) [CommRing R] {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) : EquivHom (specEquiv R H₁) (specEquiv R H₂) := ⟨φ, 𝟙 _, fun _ ↦ by simp⟩
/-- Equivariant flag truncation `F_m(R^N) ⟶ F_k(R^N)` (`\label{def:efb-pkg}`). -/
@[expose] def flagTruncHom (R : Type u) [CommRing R] (N k m : ℕ) (h : k ≤ m) : EquivHom (flagEquiv R
    N m) (flagEquiv R N k) := ⟨MonoidHom.id _, flagTrunc R N k m h, flagTrunc_equivariant R N k m h⟩
/-- Equivariant structure morphism `Fl(R^{N₁}) ×_S Fl(R^{N₂}) ⟶ Spec R` (`\label{def:efb-pkg}`). -/
@[expose] def pairFlagBaseHom (R : Type u) [CommRing R] (N₁ N₂ : ℕ) : EquivHom (pairFlagEquiv R N₁
    N₂) (specEquiv R (GL (Fin N₁) R × GL (Fin N₂) R)) :=
  ⟨MonoidHom.id _, pullback.fst (flagToSpec R N₁ N₁) (flagToSpec R N₂ N₂) ≫ flagToSpec R N₁ N₁,
    fun g ↦ by rw [← pairFlagEmbed_toSpec, ← Category.assoc, pairFlagEmbed_equivariant,
      Category.assoc, glFlagAction_toSpec]; simp⟩
/-- Equivariant hyperplane immersion `F_1(R^N) ↪ F_1(R^{N+1})` (`\label{def:efb-pkg}`). -/
@[expose] def flagHyperplaneHom (R : Type u) [CommRing R] (N : ℕ) :
    EquivHom (flagEquiv R N 1) (stabEquiv R N) :=
  ⟨MonoidHom.id _, flagHyperplaneEmbed R N, flagHyperplaneEmbed_equivariant R N⟩
/-- Equivariant restriction `stabEquiv R N ⟶ flagEquiv R (N + 1) 1` (`\label{def:efb-pkg}`). -/
@[expose] def stabRestrictHom (R : Type u) [CommRing R] (N : ℕ) : EquivHom (stabEquiv R N)
    (flagEquiv R (N + 1) 1) := ⟨blockTopLeftGL R N, 𝟙 _, fun _ ↦ by simp⟩
/-- Equivariant projection `stabEquiv R N ⟶ specEquiv R (GL_N)` (`\label{def:efb-pkg}`). -/
@[expose] def stabStepHom (R : Type u) [CommRing R] (N : ℕ) : EquivHom (stabEquiv R N)
    (specEquiv R (GL (Fin N) R)) := ⟨MonoidHom.id _, flagStepProj R (N + 1) 0,
  fun g ↦ flagTrunc_equivariant R (N + 1) 0 1 (Nat.le_succ 0) (blockTopLeftGL R N g)⟩
/-- **Equivariant Projective-Bundle Cohomology Package** (`\label{def:efb-pkg}`): contravariant
equivariant cohomology on `EquivScheme` with Grothendieck projective-bundle bases, 1-step quotient
factorization, hyperplane Gysin annihilation, torus character restriction, and pair-flag roots. -/
structure EquivProjCohomPkg (R : Type u) [CommRing R] where
  /-- Equivariant cohomology commutative ring `H^*_H(X)` as an object of `CommRingCat`. -/
  cohom : EquivScheme.{u} → CommRingCat.{u}
  /-- Contravariant ring pullback along an equivariant morphism. -/
  pullback : ∀ {A B : EquivScheme.{u}}, EquivHom A B → (cohom B →+* cohom A)
  /-- Pullback along the identity equivariant morphism is the identity. -/
  pullback_id : ∀ A : EquivScheme.{u}, pullback (EquivHom.id A) = RingHom.id (cohom A)
  /-- Contravariant composition law for equivariant pullbacks. -/
  pullback_comp : ∀ {A B D : EquivScheme.{u}} (u : EquivHom A B) (v : EquivHom B D),
    pullback (u.comp v) = (pullback u).comp (pullback v)
  /-- Tautological first Chern class `ξ_k ∈ H^*_{GL_N}(F_{k+1}(R^N))` (`k < N`). -/
  tautClass : ∀ (N k : ℕ) (_ : k < N), cohom (flagEquiv R N (k + 1))
  /-- Projective-bundle basis theorem for `flagStepProj R N k : F_{k+1} ⟶ F_k` (`rank = N - k`). -/
  step_projBasis : ∀ (N k : ℕ) (hk : k < N), IsProjBundleBasis
    (pullback (flagTruncHom R N k (k + 1) (Nat.le_succ k))) (tautClass N k hk) (N - k)
  /-- One-step tautological quotient factorization `c_t(Q_k) = (1 + ξ_k t) · c_t(Q_{k+1})`. -/
  tautQuot_totalPoly : ∀ (N k : ℕ) (hk : k + 1 < N),
    (1 + Polynomial.C (tautClass N k (by omega)) * Polynomial.X) *
        chernTotalPoly (grothendieckChern (step_projBasis N (k + 1) hk)) (N - (k + 1)) =
      (chernTotalPoly (grothendieckChern (step_projBasis N k (by omega))) (N - k)).map
        (pullback (flagTruncHom R N k (k + 1) (Nat.le_succ k)))
  /-- Restricted rank-`(N+1)` projective-bundle basis on `F_1(R^{N+1})` under `blockTopLeftGL`. -/
  stab_projBasis : ∀ (N : ℕ), IsProjBundleBasis (pullback (stabStepHom R N))
    (pullback (stabRestrictHom R N) (tautClass (N + 1) 0 (Nat.succ_pos N))) (N + 1)
  /-- Restriction of `𝒪_{F_1(R^{N+1})}(1)` to the hyperplane `F_1(R^N)` is `𝒪_{F_1(R^N)}(1)`. -/
  hyperplane_tautClass : ∀ (N : ℕ) (hN : 0 < N),
    pullback ((flagHyperplaneHom R N).comp (stabRestrictHom R N))
      (tautClass (N + 1) 0 (Nat.succ_pos N)) = tautClass N 0 hN
  /-- Gysin annihilation: classes on `F_1(R^{N+1})` vanishing on `F_1(R^N)` are killed by `ξ'`. -/
  stab_gysin_annihilate : ∀ (N : ℕ) (α : cohom (stabEquiv R N)),
    pullback (flagHyperplaneHom R N) α = 0 →
      pullback (stabRestrictHom R N) (tautClass (N + 1) 0 (Nat.succ_pos N)) * α = 0
  /-- First Chern class of the `j`-th diagonal character of `T_N(R)`. -/
  torusChar : ∀ (N : ℕ), Fin N → cohom (specEquiv R (Fin N → Rˣ))
  /-- Standard flag section pulls `ξ_j` back to the `j`-th diagonal torus character. -/
  stdFlag_tautClass : ∀ (N : ℕ) (j : Fin N),
    pullback ⟨diagTorusHom R N, stdFlagSection R N (j.1 + 1) (by omega),
      fun t ↦ by simp [stdFlagSection_torus_fixed]⟩ (tautClass N j.1 j.isLt) = torusChar N j
  /-- Pair-flag pullback maps the `N₁ + N₂` split roots of `Fl(R^{N₁+N₂})` to the two factors. -/
  pairFlag_root : ∀ (N₁ N₂ : ℕ) (j : Fin (N₁ + N₂)), pullback ((⟨blockDiagGL R N₁ N₂,
      pairFlagEmbed R N₁ N₂, pairFlagEmbed_equivariant R N₁ N₂⟩ : EquivHom (pairFlagEquiv R N₁ N₂)
      _).comp (flagTruncHom R (N₁ + N₂) (j.1 + 1) (N₁ + N₂) j.isLt)) (tautClass (N₁ + N₂) j.1
      j.isLt) = if hj : j.1 < N₁ then pullback ((⟨MonoidHom.fst _ _, Limits.pullback.fst _ _,
      pairFlag_fst_equivariant R N₁ N₂⟩ : EquivHom (pairFlagEquiv R N₁ N₂) _).comp (flagTruncHom R
      N₁ (j.1 + 1) N₁ hj)) (tautClass N₁ j.1 hj) else pullback ((⟨MonoidHom.snd _ _,
      Limits.pullback.snd _ _, pairFlag_snd_equivariant R N₁ N₂⟩ : EquivHom (pairFlagEquiv R N₁ N₂)
      _).comp (flagTruncHom R N₂ (j.1 - N₁ + 1) N₂ (by omega))) (tautClass N₂ (j.1 - N₁) (by omega))
  /-- Injectivity of equivariant pullback along `Fl(R^{N₁}) ×_S Fl(R^{N₂}) ⟶ Spec R`. -/
  pairFlag_pullback_injective : ∀ (N₁ N₂ : ℕ),
    Function.Injective (pullback (pairFlagBaseHom R N₁ N₂))
section PackageTheorems
open Polynomial
variable {R : Type u} [CommRing R] (P : EquivProjCohomPkg R)
/-- Restriction `H^*_{H₂}(Spec R) →+* H^*_{H₁}(Spec R)` (`\label{def:efb-pkg}`). -/
abbrev EquivProjCohomPkg.res {H₁ H₂ : Type u} [Group H₁] [Group H₂] (φ : H₁ →* H₂) :
    P.cohom (specEquiv R H₂) →+* P.cohom (specEquiv R H₁) := P.pullback (EquivHom.ofGroup R φ)
/-- Flag-tower pullback `H^*_{GL_N}(F_k) →+* H^*_{GL_N}(F_m)` (`\label{def:efb-pkg}`). -/
abbrev EquivProjCohomPkg.flagPull (N k m : ℕ) (h : k ≤ m) :
    P.cohom (flagEquiv R N k) →+* P.cohom (flagEquiv R N m) := P.pullback (flagTruncHom R N k m h)
/-- **Universal Equivariant Chern Class `c_k(E_N)`** (`\label{def:efb-chern}`). -/
def chernClass (N k : ℕ) : P.cohom (specEquiv R (GL (Fin N) R)) :=
  if hN : 0 < N then grothendieckChern (P.step_projBasis N 0 hN) k else if k = 0 then 1 else 0
/-- Positive-rank evaluation of `chernClass` (`\label{lem:efb-chern}`). -/
theorem chernClass_of_pos {N : ℕ} (hN : 0 < N) (k : ℕ) : chernClass P N k = grothendieckChern
    (P.step_projBasis N 0 hN) k := by unfold chernClass; simp only [hN, ↓reduceDIte]; rfl
/-- `chernClass P N 0 = 1` (`\label{lem:efb-chern}`). -/
@[simp] theorem chernClass_zero (N : ℕ) : chernClass P N 0 = 1 := by
  unfold chernClass; split_ifs with hN h0; exacts [grothendieckChern_zero _, rfl, absurd rfl h0]
/-- `chernClass P N k = 0` for `k > N` (`\label{lem:efb-chern}`). -/
theorem chernClass_eq_zero_of_lt {N k : ℕ} (hk : N < k) : chernClass P N k = 0 := by
  unfold chernClass; split_ifs with hN hk0
  exacts [grothendieckChern_eq_zero_of_lt (P.step_projBasis N 0 hN) (by simpa using hk),
    by omega, rfl]
/-- Composite pullback along `Spec R ← Fl(R^N)` (`\label{def:efb-tower-pkg}`). -/
abbrev flagFullPullback (N : ℕ) : P.cohom (specEquiv R (GL (Fin N) R)) →+* P.cohom (flagEquiv R N N)
    := P.flagPull N 0 N (Nat.zero_le N)
/-- The `j`-th split Chern root `x_j ∈ H^*_{GL_N(R)}(Fl(R^N))` (`\label{def:efb-tower-pkg}`). -/
@[expose] def flagSplitRoot (N : ℕ) (j : Fin N) : P.cohom (flagEquiv R N N) :=
  P.flagPull N (j.1 + 1) N j.isLt (P.tautClass N j.1 j.isLt)
/-- Unfolding of `flagSplitRoot` (`\label{lem:efb-chern}`). -/
@[simp] theorem flagSplitRoot_eq (N : ℕ) (j : Fin N) :
    flagSplitRoot P N j = P.flagPull N (j.1 + 1) N j.isLt (P.tautClass N j.1 j.isLt) := rfl
private theorem pb_comp {A B D : EquivScheme.{u}} (u : EquivHom A B) (v : EquivHom B D) {w :
    EquivHom A D} (hg : v.homGrp.comp u.homGrp = w.homGrp) (hs : u.homScheme ≫ v.homScheme =
    w.homScheme) : (P.pullback u).comp (P.pullback v) = P.pullback w := (P.pullback_comp u
    v).symm.trans (congrArg P.pullback (EquivHom.ext hg hs))
private theorem flagPull_id (N k : ℕ) : P.flagPull N k k le_rfl = RingHom.id _ := by
  rw [EquivProjCohomPkg.flagPull, show flagTruncHom R N k k le_rfl = EquivHom.id (flagEquiv R N k)
    from EquivHom.ext rfl (flagTrunc_id R N k), P.pullback_id]
private theorem flagTruncPullback_inj (N : ℕ) : ∀ (k m : ℕ) (h : k ≤ m) (_ : m ≤ N),
    Function.Injective (P.flagPull N k m h) := fun k m ↦ by
  induction m with
  | zero =>
    intro _ _; obtain rfl : k = 0 := by omega
    rw [flagPull_id]; exact Function.injective_id
  | succ m ih =>
    intro h hm; by_cases hkm : k = m + 1
    · subst hkm; rw [flagPull_id]; exact Function.injective_id
    · intro a b hab; refine ih (by omega) (by omega)
        ((P.step_projBasis N m (by omega)).injective_of_pos (by omega) ?_)
      have hc := pb_comp P (flagTruncHom R N m (m + 1) (Nat.le_succ m))
        (flagTruncHom R N k m (by omega)) (w := flagTruncHom R N k (m + 1) h) rfl (flagTrunc_comp
          ..)
      exact (RingHom.congr_fun hc a).trans (hab.trans (RingHom.congr_fun hc b).symm)
/-- **(c1) Splitting Principle: Full Flag Pullback Injectivity** (`\label{thm:efb-splitting}`). -/
theorem flagPullback_injective (N : ℕ) : Function.Injective (flagFullPullback P N) :=
  flagTruncPullback_inj P N 0 N (Nat.zero_le N) le_rfl
/-- **(a) Equivariant Rank Stabilization `c_k(E ⊕ 𝒪_S) = c_k(E)`** (`\label{thm:efb-stab}`). -/
theorem chernClass_stabilize (N : ℕ) (hN : 0 < N) (k : ℕ) : P.res (blockTopLeftGL R N) (chernClass P
    (N + 1) k) = chernClass P N k := by
  have hN1 := Nat.succ_pos N; simp only [chernClass, hN1, hN, ↓reduceDIte]
  have hcomm : (P.pullback (stabRestrictHom R N)).comp (P.flagPull (N + 1) 0 1 (Nat.le_succ 0)) =
      (P.pullback (stabStepHom R N)).comp (P.res (blockTopLeftGL R N)) :=
    (P.pullback_comp ..).symm.trans <| (congrArg P.pullback <| EquivHom.ext (by ext; rfl) (by
      simp only [EquivHom.comp, stabRestrictHom, stabStepHom, flagTruncHom, EquivHom.ofGroup,
        Category.id_comp]; exact (Category.comp_id (flagTrunc R (N + 1) 0 1 (Nat.le_succ 0) :
        flagScheme R (N + 1) 1 ⟶ Spec (.of R))).symm)).trans (P.pullback_comp ..)
  have hξ : P.pullback (flagHyperplaneHom R N) (P.pullback (stabRestrictHom R N)
      (P.tautClass (N + 1) 0 hN1)) = P.tautClass N 0 hN :=
    (RingHom.congr_fun (P.pullback_comp ..).symm _).trans (P.hyperplane_tautClass N hN)
  have hπ := pb_comp P (flagHyperplaneHom R N) (stabStepHom R N)
    (w := flagTruncHom R N 0 1 (Nat.le_succ 0)) rfl (by simp [flagHyperplaneHom, stabStepHom,
      flagTruncHom])
  exact (grothendieckChern_pullback (P.step_projBasis (N + 1) 0 hN1) (P.stab_projBasis N)
    (P.res (blockTopLeftGL R N)) (P.pullback (stabRestrictHom R N)) hcomm rfl k).trans <|
    congrFun (grothendieckChern_stabilize (P.stab_projBasis N) (grothendieckChern_zero _)
      (fun _ hj ↦ grothendieckChern_eq_zero_of_lt (P.step_projBasis N 0 hN) (by simpa using hj))
      (P.stab_gysin_annihilate N _ (by
        rw [map_add, map_pow, hξ, map_sum, Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_mul, map_mul, map_pow, map_neg, map_one,
            show P.pullback (flagHyperplaneHom R N) (P.pullback (stabStepHom R N) _) = _ from
              RingHom.congr_fun hπ _, map_pow, hξ]]
        exact grothendieckChern_relation (P.step_projBasis N 0 hN)))) k
/-- **(a') Top Chern Class Vanishing**: `c_{N+1}(E ⊕ 𝒪_S) = 0` (`\label{thm:efb-stab}`). -/
theorem chernClass_stabilize_top_zero (N : ℕ) (hN : 0 < N) : P.res (blockTopLeftGL R N) (chernClass
    P (N + 1) (N + 1)) = 0 := (chernClass_stabilize P N hN (N + 1)).trans (chernClass_eq_zero_of_lt
    P (Nat.lt_succ_self N))
/-- **(c2) Splitting Principle: Total Chern Factorization** (`\label{thm:efb-splitting}`). -/
theorem flagSplitting_totalPoly (N : ℕ) : (chernTotalPoly (chernClass P N) N).map (flagFullPullback
    P N) = ∏ j : Fin N, (1 + C (flagSplitRoot P N j) * X) := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · ext d; rw [map_chernTotalPoly, coeff_chernTotalPoly]
    cases d with | zero => simp [chernClass_zero] | succ _ => simp [coeff_one]
  · let flt (k : ℕ) := Finset.univ.filter (fun j : Fin N ↦ k ≤ j.1)
    suffices hrec : ∀ (m k : ℕ) (hk : k < N) (_ : N - k = m),
        (chernTotalPoly (grothendieckChern (P.step_projBasis N k hk)) (N - k)).map
          (P.flagPull N k N (Nat.le_of_lt hk)) = ∏ j ∈ flt k, (1 + C (flagSplitRoot P N j) * X) by
      rw [show chernClass P N = grothendieckChern (P.step_projBasis N 0 hpos) from
        funext fun _ ↦ by simp only [chernClass, hpos, ↓reduceDIte]; rfl,
        show Finset.univ = flt 0 by ext; simp [flt]]; exact hrec N 0 hpos (Nat.sub_zero N)
    intro m; induction m with
    | zero => intro _ _ _; omega
    | succ m ih =>
      intro k hk hrem; rcases Nat.eq_zero_or_pos m with rfl | hm
      · obtain rfl : N = k + 1 := by omega
        rw [show flt k = {⟨k, hk⟩} by ext j; simp [flt, Fin.ext_iff]; omega, Finset.prod_singleton,
          congrArg (chernTotalPoly _) (Nat.add_sub_cancel_left k 1), map_chernTotalPoly]
        ext d; rw [coeff_chernTotalPoly]; rcases d with _ | _ | d
        · simp [grothendieckChern_zero]
        · have hb := P.step_projBasis (k + 1) k hk; rw [show k + 1 - k = 1 by omega] at hb
          simp [grothendieckChern_rankOne hb, flagSplitRoot, flagPull_id, coeff_one]
        · simp [coeff_one]
      · have hk1 : k + 1 < N := by omega
        rw [show P.flagPull N k N (Nat.le_of_lt hk) = (P.flagPull N (k + 1) N hk).comp
              (P.flagPull N k (k + 1) (Nat.le_succ k)) from (pb_comp P (flagTruncHom R N (k + 1) N
              hk) (flagTruncHom R N k (k + 1) (Nat.le_succ k)) (w := flagTruncHom R N k N
              (Nat.le_of_lt hk)) rfl (flagTrunc_comp ..)).symm, ← Polynomial.map_map,
          ← P.tautQuot_totalPoly N k hk1, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_one, Polynomial.map_mul, map_C, map_X, ih (k + 1) hk1 (by omega),
          show flt k = insert ⟨k, hk⟩ (flt (k + 1)) by ext j; simp [flt, Fin.ext_iff]; omega,
          Finset.prod_insert (by simp [flt])]; rfl
/-- **(c3) Elementary Symmetric Chern Expansion** (`\label{thm:efb-splitting}`). -/
theorem flagSplitting_esymm (N k : ℕ) : flagFullPullback P N (chernClass P N k) = MvPolynomial.aeval
    (flagSplitRoot P N) (MvPolynomial.esymm (Fin N) ℤ k) :=
  map_eq_esymm_of_chernTotalPoly (flagFullPullback P N)
    (fun _ hj ↦ chernClass_eq_zero_of_lt P hj) (flagSplitting_totalPoly P N) k
/-- **(c4) Restriction of Equivariant Chern Classes to `T_N(R)`** (`\label{thm:efb-torus}`). -/
theorem torusRestriction_chern (N k : ℕ) : P.res (diagTorusHom R N) (chernClass P N k) =
    MvPolynomial.aeval (P.torusChar N) (MvPolynomial.esymm (Fin N) ℤ k) := by
  let sN : EquivHom (specEquiv R (Fin N → Rˣ)) (flagEquiv R N N) :=
    ⟨diagTorusHom R N, stdFlagSection R N N le_rfl, fun t ↦ by simp [stdFlagSection_torus_fixed]⟩
  have h1 : (P.pullback sN).comp (flagFullPullback P N) = P.res (diagTorusHom R N) :=
    pb_comp P sN (flagTruncHom R N 0 N (Nat.zero_le N)) (w := EquivHom.ofGroup R (diagTorusHom R N))
      rfl (by simp only [sN, flagTruncHom, EquivHom.ofGroup, flagTrunc_zero]
              exact stdFlagSection_toSpec ..)
  rw [← RingHom.congr_fun h1 (chernClass P N k), RingHom.comp_apply, flagSplitting_esymm P N k,
    MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
    show (P.pullback sN).comp (algebraMap ℤ _) = algebraMap ℤ _ from RingHom.ext fun _ ↦ by simp]
  congr 1; funext j; rw [flagSplitRoot]
  exact (RingHom.congr_fun (pb_comp P sN (flagTruncHom R N (j.1 + 1) N j.isLt)
    (w := ⟨diagTorusHom R N, stdFlagSection R N (j.1 + 1) (by omega),
      fun t ↦ by simp [stdFlagSection_torus_fixed]⟩) rfl
    (stdFlagSection_comp_trunc R N (j.1 + 1) N j.isLt le_rfl)) _).trans (P.stdFlag_tautClass N j)
private theorem res_chern_zero {H : Type u} [Group H] {M : ℕ} (φ : H →* GL (Fin M) R) (j : ℕ)
    (hj : M < j) : P.res φ (chernClass P M j) = 0 := by simp [chernClass_eq_zero_of_lt P hj]
/-- **(b) Equivariant Whitney Sum Formula** (`\label{thm:efb-whitney}`). -/
theorem whitneySum_chern (N₁ N₂ k : ℕ) : P.res (blockDiagGL R N₁ N₂) (chernClass P (N₁ + N₂) k) = ∑
    p ∈ Finset.antidiagonal k, P.res (MonoidHom.fst _ _) (chernClass P N₁ p.1) * P.res
    (MonoidHom.snd _ _) (chernClass P N₂ p.2) := by
  let f := P.pullback (pairFlagBaseHom R N₁ N₂)
  have hmap : ∀ (M : ℕ) (u : EquivHom (pairFlagEquiv R N₁ N₂) (flagEquiv R M M))
      (hgb : u.homScheme ≫ flagToSpec R M M = (pairFlagBaseHom R N₁ N₂).homScheme),
      (chernTotalPoly (fun j ↦ P.res u.homGrp (chernClass P M j)) M).map f =
        ∏ j : Fin M, (1 + C (P.pullback u (flagSplitRoot P M j)) * X) := fun M u hgb ↦ by
    have hsp := congrArg (Polynomial.map (P.pullback u)) (flagSplitting_totalPoly P M)
    rw [Polynomial.map_map, Polynomial.map_prod] at hsp
    have hcomp : (P.pullback u).comp (flagFullPullback P M) = f.comp (P.res u.homGrp) :=
      (P.pullback_comp u (flagTruncHom R M 0 M (Nat.zero_le M))).symm.trans <|
        (congrArg P.pullback (show u.comp (flagTruncHom R M 0 M (Nat.zero_le M)) =
          (pairFlagBaseHom R N₁ N₂).comp (EquivHom.ofGroup R u.homGrp) from EquivHom.ext rfl
          (by simp only [EquivHom.comp, flagTruncHom, EquivHom.ofGroup, flagTrunc_zero,
            Category.comp_id]; exact hgb))).trans
        (P.pullback_comp (pairFlagBaseHom R N₁ N₂) (EquivHom.ofGroup R u.homGrp))
    rw [← map_chernTotalPoly, Polynomial.map_map, ← hcomp, hsp]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  refine whitneySum_of_splitting f (P.pairFlag_pullback_injective N₁ N₂) (res_chern_zero P _)
    (res_chern_zero P _) (res_chern_zero P _)
    (hmap N₁ ⟨MonoidHom.fst _ _, pullback.fst _ _, pairFlag_fst_equivariant R N₁ N₂⟩ rfl)
    (hmap N₂ ⟨MonoidHom.snd _ _, pullback.snd _ _, pairFlag_snd_equivariant R N₁ N₂⟩
      pullback.condition.symm)
    ((hmap _ ⟨blockDiagGL R N₁ N₂, pairFlagEmbed R N₁ N₂, pairFlagEmbed_equivariant R N₁ N₂⟩
      (pairFlagEmbed_toSpec R N₁ N₂)).trans <| Finset.prod_congr rfl fun j _ ↦ ?_) k
  congr 3; have hLH := (RingHom.congr_fun (P.pullback_comp ..).symm _).trans (P.pairFlag_root N₁ N₂
    j)
  by_cases hj : j.1 < N₁
  · simp only [hj, ↓reduceDIte] at hLH; simp only [Function.comp_apply, (finSumFinEquiv (m := N₁)
      (n := N₂)).symm_apply_eq.mpr (Fin.ext rfl : j = finSumFinEquiv (.inl ⟨j.1, hj⟩)),
      Sum.elim_inl]
    exact hLH.trans (RingHom.congr_fun (P.pullback_comp ..) _)
  · simp only [hj, ↓reduceDIte] at hLH; simp only [Function.comp_apply, (finSumFinEquiv (m := N₁)
      (n := N₂)).symm_apply_eq.mpr (Fin.ext (by dsimp; omega) : j = finSumFinEquiv (.inr ⟨j.1 - N₁,
        by omega⟩)), Sum.elim_inr]
    exact hLH.trans (RingHom.congr_fun (P.pullback_comp ..) _)
/-- **(b') Whitney Sum Formula in Total Chern Polynomial Form** (`\label{thm:efb-whitney}`). -/
theorem whitneySum_totalPoly (N₁ N₂ : ℕ) : (chernTotalPoly (chernClass P (N₁ + N₂)) (N₁ + N₂)).map
    (P.res (blockDiagGL R N₁ N₂)) = (chernTotalPoly (chernClass P N₁) N₁).map (P.res (MonoidHom.fst
    _ _)) * (chernTotalPoly (chernClass P N₂) N₂).map (P.res (MonoidHom.snd _ _)) := by
  ext k; rw [map_chernTotalPoly, map_chernTotalPoly, map_chernTotalPoly, coeff_mul,
    coeff_chernTotalPoly_eq (res_chern_zero P _), whitneySum_chern P N₁ N₂ k]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [coeff_chernTotalPoly_eq (res_chern_zero P _), coeff_chernTotalPoly_eq (res_chern_zero P _)]
end PackageTheorems
end EquivChernTheory
/-! ### 4. Concrete Ground Realizations (`N = 1, 2, 3`, `r = 3, 5`) -/
section GroundRealizations
/-- **Concrete Ground Realizations (`N = 1, 2, 3`, `r = 3, 5`)** (`\label{prop:efb-ground}`). -/
theorem ground_flagTower_realizations :
    let R₃ := Localization.Away (3 : ℤ); let R₅ := Localization.Away (5 : ℤ)
    (IsProper (flagToSpec R₃ 1 1) ∧ IsProper (flagToSpec R₃ 2 2) ∧ IsProper (flagToSpec R₃ 3 3)) ∧
    (projHyperplaneSection R₃ 2 ≫ projStabProj R₃ 2 = 𝟙 (projSpaceScheme R₃ 2)) ∧
    (equivEtaleKummerShortComplex (GL (Fin 3) R₃) (flagScheme R₃ 3 3) (glFlagAction R₃ 3 3)
      3).ShortExact ∧ (equivEtaleKummerShortComplex (GL (Fin 3) R₅) (flagScheme R₅ 3 3)
      (glFlagAction R₅ 3 3) 5).ShortExact ∧
    IsStalkwiseFlat (ZModULift.{0} 5) (tateTwistEtaleSheaf (flagScheme R₅ 2 2) 5 2) :=
  have hu : ∀ n : ℕ, IsUnit ((n : ℕ) : Localization.Away (n : ℤ)) := fun n ↦ by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : ℤ)) (n : ℤ)
  ⟨⟨isProper_flagToSpec _ 1 1, isProper_flagToSpec _ 2 2, isProper_flagToSpec _ 3 3⟩,
    projHyperplaneSection_comp_projStabProj _ 2, shortExact_equivEtaleKummer_flagScheme _ 3 3 3
    (hu 3), shortExact_equivEtaleKummer_flagScheme _ 3 3 5 (hu 5),
    isStalkwiseFlat_tateTwist_flagScheme _ 2 2 5 2 (hu 5)⟩
/-- **Grothendieck-Chern Realizations (`N = 1, 2, 3`)** (`\label{prop:efb-ground-chern}`). -/
theorem ground_borelChern_N1_N2_N3 :
    let π (n : ℕ) : ZMod 5 →+* (Fin n → ZMod 5) := RingHom.pi fun _ ↦ RingHom.id _
    ∃ (h₁ : IsProjBundleBasis (RingHom.id (ZMod 3)) (1 : ZMod 3) 1)
      (h₂ : IsProjBundleBasis (π 2) ![1, 2] 2) (h₂s : IsProjBundleBasis (π 3) ![0, 1, 2] 3)
      (h₃ : IsProjBundleBasis (π 3) ![1, 2, 4] 3),
      grothendieckChern h₁ 1 = (1 : ZMod 3) ∧ grothendieckChern h₁ 1 ≠ 0 ∧
      grothendieckChern h₂ 1 = (3 : ZMod 5) ∧ grothendieckChern h₂ 2 = (2 : ZMod 5) ∧
      grothendieckChern h₂s 2 = grothendieckChern h₂ 2 ∧ grothendieckChern h₂s 3 = 0 ∧
      grothendieckChern h₃ 1 = (2 : ZMod 5) ∧ grothendieckChern h₃ 3 = (3 : ZMod 5) := by
  intro π
  have h₁ : IsProjBundleBasis (RingHom.id (ZMod 3)) (1 : ZMod 3) 1 :=
    Function.bijective_iff_has_inverse.mpr ⟨fun x _ ↦ x,
      fun _ ↦ funext fun i ↦ by fin_cases i; simp, fun _ ↦ by simp⟩
  have hv : ∀ {n : ℕ} (ξ : Fin n → ZMod 5) (W : Matrix (Fin n) (Fin n) (ZMod 5)),
      Matrix.of (fun i j : Fin n ↦ ξ i ^ j.1) * W = 1 ∧
        W * Matrix.of (fun i j : Fin n ↦ ξ i ^ j.1) = 1 → IsProjBundleBasis (π n) ξ n :=
    fun {n} ξ W ⟨hR, hL⟩ ↦
      have hfe : (fun c : Fin n → ZMod 5 ↦ ∑ j : Fin n, π n (c j) * ξ ^ j.1) =
          Matrix.mulVec (Matrix.of fun i j : Fin n ↦ ξ i ^ j.1) := funext fun _ ↦ funext fun _ ↦ by
        simp [π, Matrix.mulVec, dotProduct, mul_comm]
      show Function.Bijective _ from hfe.symm ▸ Function.bijective_iff_has_inverse.mpr ⟨W.mulVec,
        fun _ ↦ by rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec],
        fun _ ↦ by rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]⟩
  have h₂ := hv ![1, 2] !![2, 4; 4, 1]
    (by constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl))
  have h₂s := hv ![0, 1, 2] !![1, 0, 0; 1, 2, 2; 3, 4, 3]
    (by constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl))
  have h₃ := hv ![1, 2, 4] !![1, 3, 2; 3, 0, 2; 2, 2, 1]
    (by constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> rfl))
  let d₂ : ℕ → ZMod 5 | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0
  let d₃ : ℕ → ZMod 5 | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | _ => 0
  have hd₂ : grothendieckChern h₂ = d₂ := (grothendieckChern_unique h₂ rfl
    (fun k hk ↦ by rcases k with _ | _ | _ | k <;> first | omega | rfl) (funext fun i ↦ by
      rw [show Finset.Icc 1 2 = {1, 2} from rfl]; fin_cases i <;> simp [π, d₂] <;> rfl)).symm
  have hd₂s : grothendieckChern h₂s = d₂ := (grothendieckChern_unique h₂s rfl
    (fun k hk ↦ by rcases k with _ | _ | _ | k <;> first | omega | rfl) (funext fun i ↦ by
      rw [show Finset.Icc 1 3 = {1, 2, 3} from rfl]; fin_cases i <;> simp [π, d₂] <;> rfl)).symm
  have hd₃ : grothendieckChern h₃ = d₃ := (grothendieckChern_unique h₃ rfl
    (fun k hk ↦ by rcases k with _ | _ | _ | _ | k <;> first | omega | rfl) (funext fun i ↦ by
      rw [show Finset.Icc 1 3 = {1, 2, 3} from rfl]; fin_cases i <;> simp [π, d₃] <;> rfl)).symm
  have h1 : grothendieckChern h₁ 1 = (1 : ZMod 3) := grothendieckChern_rankOne h₁
  refine ⟨h₁, h₂, h₂s, h₃, h1, ?_, by rw [hd₂]; rfl, by rw [hd₂]; rfl, by rw [hd₂, hd₂s],
    by rw [hd₂s]; rfl, by rw [hd₃]; rfl, by rw [hd₃]; rfl⟩
  rw [h1]; intro h; have hz := congrArg ZMod.val h; change 1 = 0 at hz; omega
end GroundRealizations
end PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleFlagBundle
